module FinScSpaceTime.Dynamics.Universe

import Control.App
import FinScBox
import FinScSpaceTime.Time.Horizon
import FinScSpaceTime.Time.Stream
import FinScSpaceTime.Dynamics.Evolution

%default total

--------------------------------------------------------------------------------
-- 1. LINEAR CLOSED UNIVERSE HANDLE (`ClosedBox s`, `Universe`, `PureObservation`)
--------------------------------------------------------------------------------

export
data ClosedBox : (s : Type) -> Type where
  MkClosedBox : (state : s) -> ClosedBox s

||| The canonical closed `QTT 1` universe handle over `Configuration`.
public export
Universe : Type
Universe = ClosedBox Configuration

||| Boots a linear `ClosedBox s` from an initial state.
export
bootClosedWith : s -> App1 e (ClosedBox s)
bootClosedWith s0 = App1.pure1 (MkClosedBox s0)

||| Applies a blind local state transition inside `ClosedBox s`.
export
updateClosedWith : (s -> s) -> (1 u : ClosedBox s) -> App1 e (ClosedBox s)
updateClosedWith fn (MkClosedBox s) = App1.pure1 (MkClosedBox (fn s))

||| Compile-time non-interference witness for read-only inspection of a linear state `1 uIn`:
||| returns `1 uOut`, unrestricted projection `val : out`, and erased `0 same : uOut = uIn`.
public export
data PureObservation : {0 a : Type} -> (0 uIn : a) -> (out : Type) -> Type where
  MkPureObs : (1 uOut : a) -> (val : out) -> (0 same : uOut = uIn) -> PureObservation uIn out

||| Universal non-perturbing external projection on `ClosedBox s` carrying `0 same : uOut = uIn`.
export
observeClosedPure : (s -> out) -> (1 u : ClosedBox s) -> App1 e (PureObservation u out)
observeClosedPure proj (MkClosedBox s) =
  let val = proj s
  in App1.pure1 (MkPureObs (MkClosedBox s) val Refl)

||| Consumes the linear `ClosedBox s` once (`One -> Any`), returning the quenched final state `s`.
export
closeClosed0D : (1 u : ClosedBox s) -> App1 {u = Any} e s
closeClosed0D (MkClosedBox s) = App1.pure s

--------------------------------------------------------------------------------
-- 2. FIVE DISJOINT PHYSICAL COMPONENTS INSIDE `Configuration` (`RecBox BoxInt`)
--    Zero synthetic integer tags; distinguished solely by multiset nesting:
--      1. Site Polarity            : self-describing antisymmetric operator-axes (`isSiteKey`)
--      2. Directed Radiation Flux  : `{ wrapRecBox posA : +1, wrapRecBox posB : -1 }` (`mkEdgeKey`)
--      3. Retarded Causal Load     : `mkSignedWrapKey 1 loadM` (`wrapRecBox (wrapRecBox loadM)`)
--      4. Proper-Time Pacing       : `mkSignedWrapKey (-1) thrM` (`wrapRecBox { thrM : -1 }`)
--      5. Bound-Matter Residue     : `{ wrapRecBox pos : +1, { internal : -2 } : +2 }` (`mkMatterKey`)
--------------------------------------------------------------------------------

||| Symmetric root-storage channel wrap weight (`1 / loadBox -> +1`, `2 / throttleBox -> -1`, `0 / polarityBox -> Nothing`).
public export
symChannelWrapSign : Fin 3 -> Maybe BoxInt
symChannelWrapSign FZ      = Nothing
symChannelWrapSign (FS FZ) = Just (MkBoxInt 1)
symChannelWrapSign _       = Just (MkBoxInt (-1))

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

||| Extracts and superposes localized bound-matter residue payloads at native site `targetPos : Configuration`
||| (respecting multiplicity weights `w` so opposing entries obey `[] = +[] - []`).
public export
lookupMatterAt : (targetPos : Configuration) -> Configuration -> Configuration
lookupMatterAt targetPos =
  foldMapRecBox
    (\entry, w =>
       case unpackMatterKey entry of
         Just (posM, pay) => if posM == targetPos then scaleM w pay else emptyRecBox
         Nothing          => emptyRecBox)

--------------------------------------------------------------------------------
-- 3. ZERO-TAG ZERO-COPY ROOT CODEC (`EvolutionState <-> Configuration`)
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

||| Packs `EvolutionState` cleanly into ONE zero-sum `Configuration` root alongside `kept`
||| (bound-matter residue) with ZERO synthetic tags.
public export
packEvolutionStateToRoot : Configuration -> EvolutionState -> Configuration
packEvolutionStateToRoot kept =
  foldBox
    (\chan, m, acc =>
       case symChannelWrapSign chan of
         Just w  =>
           let packed = packNestedEntries True m
           in if isEmptyRecBox packed
                then acc
                else acc <+> balancedDipoleRecBox (mkSignedWrapKey w packed) (mkSignedWrapKey w (-packed))
         Nothing => acc <+> packNestedEntries False m)
    kept

||| Direct single-pass decoder from `root : Configuration` to `(keptMatter, EvolutionState)`
||| updating only the single target channel per entry.
public export
unpackRootToEvolutionState : Configuration -> (Configuration, EvolutionState)
unpackRootToEvolutionState root =
  let (kept, pol, ld, thr) =
        foldRecBox (\entry, mult, (kAcc, pAcc, lAcc, tAcc) =>
                     if isSiteKey entry
                       then (kAcc, addAtNestedBox entry entry mult pAcc, lAcc, tAcc)
                       else case unpackEdgeKey entry of
                              Just (a, b) =>
                                if compare a b == LT
                                  then (kAcc, addAtMirroredEdge negWeight a b mult pAcc, lAcc, tAcc)
                                  else (kAcc, pAcc, lAcc, tAcc)
                              Nothing =>
                                case unpackSignedWrapEntry entry of
                                  Just (symM, MkBoxInt 1) =>
                                    (kAcc, pAcc, if mult == MkBoxInt 1 then lAcc <+> unpackRecBoxToSymBox symM else lAcc, tAcc)
                                  Just (symM, MkBoxInt (-1)) =>
                                    (kAcc, pAcc, lAcc, if mult == MkBoxInt 1 then tAcc <+> unpackRecBoxToSymBox symM else tAcc)
                                  _ =>
                                    (addAtKeyRecBox entry mult kAcc, pAcc, lAcc, tAcc))
                  (emptyRecBox, BoxLeaf, BoxLeaf, BoxLeaf)
                  root
  in (kept, mkEvolutionState pol ld thr)

||| Projects a `Configuration` root directly to its 3-channel `EvolutionState`.
public export
rootEvolutionState : Configuration -> EvolutionState
rootEvolutionState = snd . unpackRootToEvolutionState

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

||| Sums `abs mult` of localized bound-matter residue (`mkMatterKey`) grouped by internal axis `pay`.
public export
matterResidueByAxis : Configuration -> Box BoxInt Configuration
matterResidueByAxis =
  foldRecBox
    (\entry, mult, acc =>
       case unpackMatterKey entry of
         Just (_, pay) => addAtKeyBox pay (abs mult) acc
         Nothing       => acc)
    BoxLeaf

||| Total rest-mass self-quadrance `sum (2 * w^2)` carried by localized bound-matter residue in `root`.
public export
matterResidueQuadrance : Configuration -> BoxInt
matterResidueQuadrance =
  foldRecBox
    (\entry, mult, acc =>
       case unpackMatterKey entry of
         Just _  => acc + 2 * mult * mult
         Nothing => acc)
    0

||| Total conserved quadrance (`stateQuadrance (rootEvolutionState root) + matterResidueQuadrance root`).
public export
universeTotalQuadrance : Configuration -> BoxInt
universeTotalQuadrance root =
  let (kept, st) = unpackRootToEvolutionState root
  in stateQuadrance st + matterResidueQuadrance kept

||| Rest-mass gravitational load source `2 * mult^2` at `(pos, pos)` for bound-matter residue.
public export
matterLoadSource : Configuration -> Box (Box BoxInt Configuration) Configuration
matterLoadSource =
  foldRecBox
    (\entry, mult, acc =>
       case unpackMatterKey entry of
         Just (pos, _) => if isSiteKey pos then addAtNestedBox pos pos (2 * mult * mult) acc else acc
         Nothing       => acc)
    BoxLeaf

||| All emergent spatial axis atoms active across field polarity, bound-matter sites, and internal axes.
public export
rootEmergentAxes : Configuration -> Box BoxInt Configuration
rootEmergentAxes root =
  let (kept, st) = unpackRootToEvolutionState root
      fromPol    = activeAxisAtomsOf 0 (polarityBox st)
      fromRelAx  = matterResidueByAxis kept
      fromRelPos = foldRecBox
                     (\entry, _, acc =>
                        case unpackMatterKey entry of
                          Just (pos, _) => acc <+> siteAxisAtoms pos
                          Nothing       => acc)
                     BoxLeaf
                     kept
  in supportBox (fromPol <+> fromRelAx <+> fromRelPos)

||| Exothermic (`dQ_res <= dQ_act`) binary `tdiv2Box` bound-matter condensation across
||| opposing site dipoles (`pA * pB < 0`) and congested edge flux (`|u| >= 2`) once `3+1D` closes.
public export
condenseBoundMatter :
  Configuration ->
  Configuration ->
  Configuration ->
  Box (Box BoxInt Configuration) Configuration ->
  Configuration ->
  (Box (Box BoxInt Configuration) Configuration, Configuration)
condenseBoundMatter axKey posA posB pol0 kept0 =
  let keyA  = mkMatterKey posA axKey
      keyB  = mkMatterKey posB axKey
      curPA = lookupNestedBox posA posA pol0
      curPB = lookupNestedBox posB posB pol0
      (pol1, kept1) =
        if curPA * curPB < 0
          then let magA  = abs curPA
                   magB  = abs curPB
                   dpMag = tdiv2Box (if magA <= magB then magA else magB)
               in if dpMag <= 0
                    then (pol0, kept0)
                    else let dp    = if curPA > 0 then dpMag else negate dpMag
                             nPA   = curPA - dp
                             nPB   = curPB + dp
                             dQAct = 2 * (curPA * curPA + curPB * curPB) - 2 * (nPA * nPA + nPB * nPB)
                             wA    = lookupRecBox keyA kept0
                             wB    = lookupRecBox keyB kept0
                             dQRes = 2 * ((wA + dp) * (wA + dp) - wA * wA) +
                                     2 * ((wB - dp) * (wB - dp) - wB * wB)
                         in if dQRes <= dQAct
                              then ( setNestedBox posB posB nPB (setNestedBox posA posA nPA pol0)
                                   , kept0 <+> scaleM dp (balancedDipoleRecBox keyA keyB) )
                              else (pol0, kept0)
          else (pol0, kept0)
      curU = lookupNestedBox posA posB pol1
  in if abs curU >= 2
       then let du    = tdiv2Box curU
                remU  = curU - du
                dQAct = curU * curU - remU * remU
                wA    = lookupRecBox keyA kept1
                wB    = lookupRecBox keyB kept1
                dQRes = 2 * ((wA + du) * (wA + du) - wA * wA) +
                        2 * ((wB - du) * (wB - du) - wB * wB)
            in if dQRes <= dQAct
                 then ( setMirroredEdge negWeight posA posB remU pol1
                      , kept1 <+> scaleM du (balancedDipoleRecBox keyA keyB) )
                 else (pol1, kept1)
       else (pol1, kept1)

||| Multi-sweep closed Universe dispatcher unpacking `root` once, running `steps` sweeps, and repacking once.
public export
stepUniverseStepsRoot : (minDim, steps : Nat) -> Configuration -> Configuration
stepUniverseStepsRoot _      Z     root = root
stepUniverseStepsRoot minDim steps root =
  let (kept0, st0) = unpackRootToEvolutionState root
      (stF, keptF) = iterateN steps
                       (\(s, k) =>
                          let (s1, k1, _) = stepDynamicsWithHook minDim (matterLoadSource k) condenseBoundMatter (s, k)
                          in (s1, k1))
                       (st0, kept0)
  in packEvolutionStateToRoot keptF stF

||| Single-unpack multi-sweep runner returning `(finalRoot, initTotalQ, maxTotalQ, accumulatedWork)`.
public export
stepUniverseStepsTelRoot : (minDim, steps : Nat) -> Configuration -> (Configuration, BoxInt, BoxInt, Nat)
stepUniverseStepsTelRoot minDim steps root =
  let (kept0, st0) = unpackRootToEvolutionState root
      initQ        = stateQuadrance st0 + matterResidueQuadrance kept0
      (stF, keptF, maxQ, work) =
        iterateN steps
          (\(s, k, mx, wk) =>
             let (s1, k1, _) = stepDynamicsWithHook minDim (matterLoadSource k) condenseBoundMatter (s, k)
                 q1          = stateQuadrance s1 + matterResidueQuadrance k1
                 nMx         = if q1 > mx then q1 else mx
             in (s1, k1, nMx, wk + stateActiveWork s1))
          (st0, kept0, initQ, 0)
  in (packEvolutionStateToRoot keptF stF, initQ, maxQ, work)

||| Self-bounded parameter-free epoch freeze-out: projects `root` onto its unsigned `RecBox MultisetBit`
||| support (`castSupportRecBox`), derives `(yieldBound, stepBudget)` intrinsically via `selfBoundOfRecBox`,
||| evolves under `freezeStateStreamWith`, and solidifies into `SolidifiedStream Configuration`.
public export
freezeUniverseEpoch0D : Configuration -> SolidifiedStream Configuration
freezeUniverseEpoch0D root =
  let supp              = the (RecBox MultisetBit) (castSupportRecBox root)
      (yBound, sBudget) = selfBoundOfRecBox supp
      (kept0, st0)      = unpackRootToEvolutionState root
      rawRes            =
        freezeStateStreamWith yBound sBudget
          (\(st, kept) =>
             let (st1, kept1, (yS, sS)) =
                   stepDynamicsWithHook 0 (matterLoadSource kept) condenseBoundMatter (st, kept)
             in if yS == 0
                  then if sS == 0 then (StreamDone, 0, 0) else (StreamSkip, 0, sS)
                  else (StreamYield (st1, kept1), 1, sS))
          (st0, kept0)
      (stF, keptF)      = rawRes.residueState
  in MkSolidifiedStream (packEvolutionStateToRoot keptF stF) rawRes.freezeReason rawRes.streamStats

--------------------------------------------------------------------------------
-- 4. LINEAR `App1` UNIVERSE OPERATIONS (`Universe = ClosedBox Configuration`)
--------------------------------------------------------------------------------

||| Boots the closed Universe cleanly from the 0D vacuum root `[]`.
export
bootUniverse : App1 e Universe
bootUniverse = bootClosedWith emptyRecBox

||| Pure `0D -> 1D` vacuum split (`0 = +amp - amp`) from `(amp : BoxInt)` alone:
||| derives the primary dipole operator-axis `ax0` from `twoKeyDiag [] [[]]` and separates `+amp` at `[]`, `-amp` at `wrapRecBox ax0`.
public export
vacuumSplitRoot0D : (amp : BoxInt) -> Configuration
vacuumSplitRoot0D amp =
  if boxIsZero amp
    then emptyRecBox
    else let dVac = twoKeyDiag vacKey0 vacKey1
             ax0  = packAxisOp (coupledDipoleGen pairVacKey vacKey0 vacKey1 dVac)
         in packEvolutionStateToRoot emptyRecBox (seedDipoleSites emptyRecBox (wrapRecBox ax0) amp)

||| Linear `App1` `0D -> 1D` vacuum split taking only `(amp : BoxInt)` (zero coordinate vectors or `minDim`).
export
splitVacuum0D : (amp : BoxInt) -> (1 u : Universe) -> App1 e Universe
splitVacuum0D amp =
  updateClosedWith (\root => root <+> vacuumSplitRoot0D amp)

||| Splits a balanced `+1` and `-1` bound-matter pair carrying `internal` payload at `posA` and `posB`.
export
splitMatterFromVacuum :
  (posA, posB, internal : Configuration) ->
  (1 u : Universe) ->
  App1 e Universe
splitMatterFromVacuum posA posB internal =
  let delta = balancedDipoleRecBox (mkMatterKey posA internal) (mkMatterKey posB internal)
  in updateClosedWith (\root => root <+> delta)

||| Superposes an arbitrary balanced zero-sum `EvolutionState` directly into `root : Configuration`.
export
injectUniverseState : EvolutionState -> (1 u : Universe) -> App1 e Universe
injectUniverseState delta =
  updateClosedWith (\root => packEvolutionStateToRoot root delta)

export
stepUniverseSteps : (minDim, steps : Nat) -> (1 u : Universe) -> App1 e Universe
stepUniverseSteps minDim steps =
  updateClosedWith (stepUniverseStepsRoot minDim steps)

export
stepUniverse : (minDim : Nat) -> (1 u : Universe) -> App1 e Universe
stepUniverse minDim = stepUniverseSteps minDim 1

export
stepUniverseSteps0D : (steps : Nat) -> (1 u : Universe) -> App1 e Universe
stepUniverseSteps0D = stepUniverseSteps 0

export
stepUniverse0D : (1 u : Universe) -> App1 e Universe
stepUniverse0D = stepUniverseSteps0D 1

||| Advances the closed linear `0D` Universe by one self-bounded support-derived epoch (zero external `steps : Nat`).
export
stepUniverseEpoch0D : (1 u : Universe) -> App1 e Universe
stepUniverseEpoch0D =
  updateClosedWith (\root => (freezeUniverseEpoch0D root).residueState)

--------------------------------------------------------------------------------
-- 5. COMPILE-TIME QTT 0 DISJOINT-COMPONENT & ZERO-SUM THEOREMS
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
