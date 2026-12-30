module FinScSpaceTime.Dynamics.RootCodec

import FinScBox
import FinScSpaceTime.Time.Horizon
import FinScSpaceTime.Time.Stream
import FinScSpaceTime.Dynamics.Evolution

%default total

--------------------------------------------------------------------------------
-- 1. FIVE DISJOINT PHYSICAL COMPONENTS INSIDE `Configuration` (`RecBox BoxInt`)
--    Zero synthetic integer tags; distinguished solely by multiset nesting:
--      1. Site Polarity            : self-describing antisymmetric operator-axes (`isSiteKey`)
--      2. Directed Radiation Flux  : `{ wrapRecBox posA : +1, wrapRecBox posB : -1 }` (`mkEdgeKey`)
--      3. Retarded Causal Load     : `mkSignedWrapKey 1 loadM` (`wrapRecBox (wrapRecBox loadM)`)
--      4. Proper-Time Pacing       : `mkSignedWrapKey (-1) thrM` (`wrapRecBox { thrM : -1 }`)
--      5. Bound-Matter Residue     : `{ wrapRecBox pos : +1, { internal : -2 } : +2 }` (`mkMatterKey`)
--------------------------------------------------------------------------------

||| Pure signed wrapped channel key `wrapRecBox { m : w }` inside `Configuration`.
public export
mkSignedWrapKey : BoxInt -> Configuration -> Configuration
mkSignedWrapKey w m = wrapRecBox (singletonRecBox m w)

public export
unpackSignedWrapEntry : Configuration -> Maybe (Configuration, BoxInt)
unpackSignedWrapEntry entry = do
  inner  <- extractWrapRecBox entry
  (m, w) <- extractRecBoxSingleton inner
  if m == emptyRecBox then Nothing else Just (m, w)

||| Decoder for pure signed wrapped keys `mkSignedWrapKey w m`.
public export
unpackSignedWrapKey : BoxInt -> Configuration -> Maybe Configuration
unpackSignedWrapKey expectedW entry = do
  (m, w) <- unpackSignedWrapEntry entry
  if w == expectedW then Just m else Nothing

||| Localized bound-matter residue key `{ wrapRecBox pos : +1, { internal : -2 } : +2 }` at spatial site `pos`.
public export
mkMatterKey : (pos, internal : Configuration) -> Configuration
mkMatterKey pos internal =
  wrapRecBox (wrapRecBox pos) <+> scaleM 2 (wrapRecBox (singletonRecBox internal (MkBoxInt (-2))))

||| O(1) structural decoder for localized bound-matter residue keys `mkMatterKey`.
public export
unpackMatterKey : Configuration -> Maybe (Configuration, Configuration)
unpackMatterKey = extractSignedPair (MkBoxInt 1) (MkBoxInt 2) (MkBoxInt 1) (MkBoxInt (-2))

--------------------------------------------------------------------------------
-- 2. ZERO-TAG ZERO-COPY ROOT CODEC (`EvolutionState <-> Configuration`)
--------------------------------------------------------------------------------

public export
hasBalancedPartner : (oppK : Configuration) -> (mult : BoxInt) -> Configuration -> Bool
hasBalancedPartner oppK mult root =
  let expOpp = negWeight mult
  in not (boxIsZero expOpp) && lookupRecBox oppK root == expOpp

||| Packs diagonal sites (`a == b -> a`) and off-diagonal edges (`mkEdgeKey a b`),
||| optionally keeping only upper-triangle `a < b` when packing symmetric load/throttle channels.
public export
packNestedEntries :
  (symOnly : Bool) ->
  Box (Box BoxInt Configuration) Configuration ->
  Configuration
packNestedEntries symOnly =
  foldNestedBox
    (\a, b, w, acc =>
       if a == b then setRecBox a w acc
       else if not symOnly || a < b then setRecBox (mkEdgeKey a b) w acc
       else acc)
    emptyRecBox

public export
unpackRecBoxToSymBox : Configuration -> Box (Box BoxInt Configuration) Configuration
unpackRecBoxToSymBox =
  foldRecBox
    (\entry, mult, acc =>
       if isSiteKey entry
         then setNestedBox entry entry mult acc
         else case unpackEdgeKey entry of
                Just (a, b) => addAtMirroredEdge id a b mult acc
                Nothing     => acc)
    BoxLeaf

||| Packs `Fin 4` `EvolutionState` (polarity, load, throttle, and bound-matter residue) cleanly
||| into ONE zero-sum `Configuration` root alongside any foreign `kept` entries with ZERO synthetic tags.
public export
packEvolutionStateToRoot : Configuration -> EvolutionState -> Configuration
packEvolutionStateToRoot kept =
  foldBox
    (\chan, m, acc =>
       case chan of
         FZ => acc <+> packNestedEntries False m
         FS FZ =>
           let packed = packNestedEntries True m
           in if isEmptyRecBox packed
                then acc
                else acc <+> balancedDipoleRecBox (mkSignedWrapKey 1 packed) (mkSignedWrapKey 1 (-packed))
         FS (FS FZ) =>
           let packed = packNestedEntries True m
           in if isEmptyRecBox packed
                then acc
                else acc <+> balancedDipoleRecBox (mkSignedWrapKey (-1) packed) (mkSignedWrapKey (-1) (-packed))
         FS (FS (FS _)) =>
           foldNestedBox (\pos, pay, w, a2 => addAtKeyRecBox (mkMatterKey pos pay) w a2) acc m)
    kept

||| Direct single-pass decoder from `root : Configuration` to `(foreignKept, EvolutionState)`
||| decoding all 4 channels (polarity/flux, load, throttle, and `mkMatterKey` bound matter) in one traversal.
public export
unpackRootToEvolutionState : Configuration -> (Configuration, EvolutionState)
unpackRootToEvolutionState root =
  let (kept, pol, ld, thr, mat) =
        foldRecBox (\entry, mult, (kAcc, pAcc, lAcc, tAcc, mAcc) =>
                     if isSiteKey entry
                       then (kAcc, addAtNestedBox entry entry mult pAcc, lAcc, tAcc, mAcc)
                       else case unpackEdgeKey entry of
                              Just (a, b) =>
                                if compare a b == LT
                                  then (kAcc, addAtMirroredEdge negWeight a b mult pAcc, lAcc, tAcc, mAcc)
                                  else (kAcc, pAcc, lAcc, tAcc, mAcc)
                              Nothing =>
                                case unpackSignedWrapEntry entry of
                                  Just (symM, MkBoxInt 1) =>
                                    (kAcc, pAcc, if mult == MkBoxInt 1 then lAcc <+> unpackRecBoxToSymBox symM else lAcc, tAcc, mAcc)
                                  Just (symM, MkBoxInt (-1)) =>
                                    (kAcc, pAcc, lAcc, if mult == MkBoxInt 1 then tAcc <+> unpackRecBoxToSymBox symM else tAcc, mAcc)
                                  _ =>
                                    case unpackMatterKey entry of
                                      Just (posM, payM) =>
                                        (kAcc, pAcc, lAcc, tAcc, addAtNestedBox posM payM mult mAcc)
                                      Nothing =>
                                        (addAtKeyRecBox entry mult kAcc, pAcc, lAcc, tAcc, mAcc))
                  (emptyRecBox, BoxLeaf, BoxLeaf, BoxLeaf, BoxLeaf)
                  root
  in (kept, mkFullEvolutionState pol ld thr mat)

||| Projects a `Configuration` root directly to its 4-channel `EvolutionState`.
public export
rootEvolutionState : Configuration -> EvolutionState
rootEvolutionState = snd . unpackRootToEvolutionState

||| Extracts and superposes localized bound-matter residue payloads at native site `targetPos` via `O(log N)` `lookupBox`.
public export
lookupMatterAt : (targetPos : Configuration) -> Configuration -> Configuration
lookupMatterAt targetPos root =
  foldMapBox (\pay, w => scaleM w pay) (lookupBox targetPos (matterBox (rootEvolutionState root)))

||| Verifies explicitly that every active edge pair, load dipole, and throttle dipole
||| inside `root` appears with its canonical opposing partner.
public export
verifyRootBalancedDipoles : Configuration -> Bool
verifyRootBalancedDipoles root =
  allRecBox (\entry, mult =>
              isSiteKey entry ||
              case unpackEdgeKey entry of
                Just (a, b) => hasBalancedPartner (mkEdgeKey b a) mult root
                Nothing =>
                  case unpackSignedWrapEntry entry of
                    Just (symM, w) =>
                      if w == MkBoxInt 1 || w == MkBoxInt (-1)
                        then (mult == MkBoxInt 1 || mult == MkBoxInt (-1)) &&
                             hasBalancedPartner (mkSignedWrapKey w (-symM)) mult root
                        else True
                    Nothing => True)
           root

||| Single-pass active streaming peel work on `root : Configuration`:
||| causal load dipoles and throttle dipoles charge ONLY their outer boundary quanta (`1` per pole).
public export
rootActivePeelWork : Configuration -> Nat
rootActivePeelWork =
  foldRecBox
    (\k, w, acc =>
       let mag = weightMagnitude w
       in case unpackSignedWrapEntry k of
            Just (_, s) =>
              if s == MkBoxInt 1 || s == MkBoxInt (-1)
                then acc + mag
                else acc + mag * S (fastPeelWorkRecBox k)
            Nothing => acc + mag * S (fastPeelWorkRecBox k))
    0

||| Sums `abs mult` of localized bound-matter residue grouped by internal axis via `contractLNested`.
public export
matterResidueByAxis : Configuration -> Box BoxInt Configuration
matterResidueByAxis = stateMatterByAxis . rootEvolutionState

||| Total rest-mass self-quadrance `2 * (matter <.> matter)` carried by localized bound-matter residue.
public export
matterResidueQuadrance : Configuration -> BoxInt
matterResidueQuadrance = stateMatterQuadrance . rootEvolutionState

||| Total conserved quadrance (`stateQuadrance st + stateMatterQuadrance st`) from a single root unpack.
public export
universeTotalQuadrance : Configuration -> BoxInt
universeTotalQuadrance = stateTotalQuadrance . rootEvolutionState

||| All emergent spatial axis atoms active across field polarity, bound-matter sites, and internal axes.
public export
rootEmergentAxes : Configuration -> Box BoxInt Configuration
rootEmergentAxes root =
  let st = rootEvolutionState root
  in supportBox
       (activeAxisAtomsOf 0 (polarityBox st) <+>
        stateMatterByAxis st <+>
        foldMapBox (\pos, _ => siteAxisAtoms pos) (matterBox st))

||| Pure `0D -> 1D` vacuum split (`0 = +amp - amp`) from `(amp : BoxInt)` alone:
||| derives the primary dipole operator-axis `ax0` from `twoKeyDiag [] [[]]` and separates `+amp` at `[]`, `-amp` at `wrapRecBox ax0`.
public export
vacuumSplitRoot0D : (amp : BoxInt) -> Configuration
vacuumSplitRoot0D amp =
  if boxIsZero amp
    then emptyRecBox
    else let dVac = twoKeyDiag vacKey0 vacKey1
             ax0  = packAxisOp (coupledSkewLeft pairVacKey vacKey0 vacKey1 dVac)
         in packEvolutionStateToRoot emptyRecBox (seedDipoleSites emptyRecBox (wrapRecBox ax0) amp)

||| Multi-sweep closed Universe dispatcher unpacking `root` once, running `steps` sweeps on `Fin 4` `EvolutionState`, and repacking once.
public export
stepUniverseStepsRoot : (minDim, steps : Nat) -> Configuration -> Configuration
stepUniverseStepsRoot _      Z     root = root
stepUniverseStepsRoot minDim steps root =
  let (kept0, st0) = unpackRootToEvolutionState root
      stF          = iterateN steps (fst . stepDynamics minDim) st0
  in packEvolutionStateToRoot kept0 stF

||| Single-unpack multi-sweep runner returning `(finalRoot, initTotalQ, maxTotalQ, accumulatedWork)`.
public export
stepUniverseStepsTelRoot : (minDim, steps : Nat) -> Configuration -> (Configuration, BoxInt, BoxInt, Nat)
stepUniverseStepsTelRoot minDim steps root =
  let (kept0, st0)      = unpackRootToEvolutionState root
      initQ             = stateTotalQuadrance st0
      (stF, maxQ, work) =
        iterateN steps
          (\(s, mx, wk) =>
             let (s1, _) = stepDynamics minDim s
                 q1      = stateTotalQuadrance s1
                 nMx     = if q1 > mx then q1 else mx
             in (s1, nMx, wk + stateActiveWork s1))
          (st0, initQ, 0)
  in (packEvolutionStateToRoot kept0 stF, initQ, maxQ, work)

||| Intrinsic support-bounded `0D` cosmological epoch (`selfBoundOfRecBox` on `castSupportRecBox root`)
||| unpacking once, evolving under `stepDynamics 0` (`1` yield per active tick), and repacking once.
public export
freezeUniverseEpoch0D : Configuration -> SolidifiedStream Configuration
freezeUniverseEpoch0D root =
  let supp              = the (RecBox MultisetBit) (castSupportRecBox root)
      (yBound, sBudget) = selfBoundOfRecBox supp
      (kept0, st0)      = unpackRootToEvolutionState root
      rawRes            =
        freezeStateStreamWith yBound sBudget
          (\st =>
             let (st1, (yS, sS)) = stepDynamics 0 st
             in if yS == 0
                  then if sS == 0 then (StreamDone, 0, 0) else (StreamSkip, 0, sS)
                  else (StreamYield st1, 1, sS))
          st0
  in (packEvolutionStateToRoot kept0 (residueState rawRes), freezeReason rawRes, streamStats rawRes)

--------------------------------------------------------------------------------
-- 3. COMPILE-TIME QTT 0 DISJOINT-COMPONENT & ZERO-SUM THEOREMS
--------------------------------------------------------------------------------

public export
checkTagFreePackUnpackRoundTrip : Bool
checkTagFreePackUnpackRoundTrip =
  let actDp = seedBoundDipole [2, 1, 3] [2, 1, 4] 3
      p0    = mkRecBoxCoord [0, 0, 0]
      p1    = mkRecBoxCoord [1, 0, 1]
      edgeF = setMirroredEdge negWeight p1 p0 (MkBoxInt 5) BoxLeaf
      loadB = diagEmbedNested (singletonBox p0 (MkBoxInt 16)) <+> setMirroredEdge id p1 p0 (MkBoxInt 25) BoxLeaf
      thrB  = setMirroredEdge id p0 p1 (MkBoxInt 11) BoxLeaf <+>
              setMirroredEdge id p0 (mkRecBoxCoord [0, 1, 1]) (MkBoxInt (-23)) BoxLeaf
      st0   = mkEvolutionState (polarityBox actDp <+> edgeF) loadB thrB
      root0 = packEvolutionStateToRoot emptyRecBox st0
      st1   = rootEvolutionState root0
  in (totalMassRecBox root0 == 0) &&
     verifyRootBalancedDipoles root0 &&
     isSymNested (loadBox st1) &&
     (boxNonZeroCount (activeAxisAtomsOf 2 (polarityBox st1)) == 3) &&
     (boxNonZeroCount (activeUnitAxesOf 2 (polarityBox st1)) == 6) &&
     (polarityBox st1 == polarityBox st0) &&
     (loadBox st1 == loadBox st0) &&
     (throttleBox st1 == throttleBox st0)

public export
0 prfFiveUniverseComponentsDisjoint :
  (let sampleDipole = sampleUnitPairRecBox
       site = mkRecBoxCoord [-1, 2, -3]
       edge = mkEdgeKey emptyRecBox (wrapRecBox (axisAtom 2))
       load = mkSignedWrapKey 1 sampleDipole
       thr  = mkSignedWrapKey (-1) sampleDipole
       mat  = mkMatterKey (mkRecBoxCoord [-5, 0, 2]) (scalarKeyRecBox 2)
   in isSiteKey site && isNothing (unpackEdgeKey site) && isNothing (unpackSignedWrapEntry site) && isNothing (unpackMatterKey site) &&
      not (isSiteKey edge) && isNothing (unpackSignedWrapEntry edge) && isNothing (unpackMatterKey edge) &&
      not (isSiteKey load) && isNothing (unpackEdgeKey load) && (unpackSignedWrapKey 1 load == Just sampleDipole) && isNothing (unpackSignedWrapKey (-1) load) && isNothing (unpackMatterKey load) &&
      not (isSiteKey thr)  && isNothing (unpackEdgeKey thr)  && (unpackSignedWrapKey (-1) thr == Just sampleDipole) && isNothing (unpackSignedWrapKey 1 thr) && isNothing (unpackMatterKey thr) &&
      not (isSiteKey mat)  && isNothing (unpackEdgeKey mat)  && isNothing (unpackSignedWrapEntry mat)) = True
prfFiveUniverseComponentsDisjoint = Refl

public export
0 prfLoadThrottleMatterRoundTrips :
  (let pos = mkRecBoxCoord [-8, 7, -3]
       kL  = mkSignedWrapKey 1 sampleUnitPairRecBox
       kT  = mkSignedWrapKey (-1) sampleUnitPairRecBox
       kM  = mkMatterKey pos sampleUnitPairRecBox
   in (unpackSignedWrapKey 1 kL == Just sampleUnitPairRecBox) &&
      (unpackSignedWrapKey (-1) kT == Just sampleUnitPairRecBox) &&
      (lookupMatterAt pos (wrapRecBox kM) == sampleUnitPairRecBox)) = True
prfLoadThrottleMatterRoundTrips = Refl

public export
0 prfTagFreeActiveVertexZeroSum :
  (let root0 = packEvolutionStateToRoot emptyRecBox (seedBoundDipole [0, 0] [0, 1] 10)
   in totalMassRecBox root0 == 0) = True
prfTagFreeActiveVertexZeroSum = Refl
