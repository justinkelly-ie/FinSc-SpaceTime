module FinScSpaceTime.Dynamics.HereditaryUniverse

import Control.App
import FinScBox
import FinScSpaceTime.Time.Horizon
import FinScSpaceTime.Time.Stream
import FinScSpaceTime.Dynamics.Evolution
import FinScSpaceTime.Dynamics.ClosedUniverse

%default total

--------------------------------------------------------------------------------
-- 1. DISJOINT STRUCTURAL SHAPES INSIDE ONE `Configuration` (`(RecBox BoxInt)`)
--    Five mutually disjoint structural shapes with ZERO synthetic integer tags:
--      1. Active D-Dim Vertex       : self-describing antisymmetric operator-axes (`isSiteKey`)
--      2. Active Directed Edge      : `{ wrapRecBox posA : +1, wrapRecBox posB : -1 }` (`mkEdgeKey`)
--      3. Causal Load Dipole        : `mkSignedWrapKey 1 loadM` (`wrapRecBox (wrapRecBox loadM)`)
--      4. Throttle Balance Dipole   : `mkSignedWrapKey (-1) thrM` (`wrapRecBox { thrM : -1 }`)
--      5. Localized Sub-Config      : `{ wrapRecBox pos : +1, { pay : -2 } : +2 }` (`mkLocalizedKey`)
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

||| Pure localized sub-configuration key `{ wrapRecBox pos : +1, { payload : -2 } : +2 }` over any `Configuration` site `pos`.
public export
mkLocalizedKey : (pos, payload : Configuration) -> Configuration
mkLocalizedKey pos payload =
  wrapRecBox (wrapRecBox pos) <+> scaleM 2 (wrapRecBox (singletonRecBox payload (MkBoxInt (-2))))

||| Decoder for pure localized sub-configuration keys `mkLocalizedKey` in O(1) outer dispatch.
public export
unpackLocalizedKey : Configuration -> Maybe (Configuration, Configuration)
unpackLocalizedKey = extractSignedPair (MkBoxInt 1) (MkBoxInt 2) (MkBoxInt 1) (MkBoxInt (-2))

||| Extracts and superposes localized sub-configuration payloads at native site key `targetPos : Configuration`
||| (respecting multiplicity weights `w` so opposing entries obey `[] = +[] - []`).
public export
lookupLocalizedAt : (targetPos : Configuration) -> Configuration -> Configuration
lookupLocalizedAt targetPos =
  foldMapRecBox
    (\entry, w =>
       case unpackLocalizedKey entry of
         Just (posM, pay) => if posM == targetPos then scaleM w pay else emptyRecBox
         Nothing          => emptyRecBox)

--------------------------------------------------------------------------------
-- 2. ZERO-TAG ZERO-COPY HEREDITARY ROOT CODEC (`EvolutionState <-> Configuration`)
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
  Box (Box BoxInt (RecBox BoxInt)) (RecBox BoxInt) ->
  Configuration
packNestedEntries symOnly =
  foldNestedBox
    (\a, b, w, acc =>
       if a == b then setRecBox a w acc
       else if not symOnly || a < b then setRecBox (mkEdgeKey a b) w acc
       else acc)
    emptyRecBox

public export
unpackRecBoxToSymBox : Configuration -> Box (Box BoxInt (RecBox BoxInt)) (RecBox BoxInt)
unpackRecBoxToSymBox =
  foldRecBox
    (\entry, mult, acc =>
       if isSiteKey entry
         then setNestedBox entry entry mult acc
         else case unpackEdgeKey entry of
                Just (a, b) => addAtMirroredEdge id a b mult acc
                Nothing     => acc)
    BoxLeaf

||| Packs `EvolutionState (RecBox BoxInt)` cleanly into ONE zero-sum `Configuration` root
||| with ZERO synthetic tags and `O(1)` zero-copy sealing across `Fin 3` channels.
public export
packEvolutionStateToRoot : Configuration -> EvolutionState (RecBox BoxInt) -> Configuration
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

||| Embeds any coordinate-basis `EvolutionState k` into one canonical zero-sum `Configuration` root
||| alongside `kept` via `ax.toSiteRecBox` and `packEvolutionStateToRoot`.
public export
embedEvolutionStateToRoot : Ord k => AxisBasis k -> Configuration -> EvolutionState k -> Configuration
embedEvolutionStateToRoot ax kept st =
  let liftBox : Box (Box BoxInt k) k -> Box (Box BoxInt Configuration) Configuration
      liftBox = foldNestedBox (\a, b, w, acc => addAtNestedBox (ax.toSiteRecBox a) (ax.toSiteRecBox b) w acc) BoxLeaf
      recSt   = mkEvolutionState (liftBox (polarityBox st)) (liftBox (loadBox st)) (liftBox (throttleBox st))
  in packEvolutionStateToRoot kept recSt

||| Direct single-pass decoder from `root : Configuration` to `(keptNonField, EvolutionState (RecBox BoxInt))`
||| updating only the single target channel per entry (zero per-entry `EvolutionState` / `unionBox` overhead).
public export
unpackRootToEvolutionState : Configuration -> (Configuration, EvolutionState (RecBox BoxInt))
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

||| Projects a Model B `Configuration` root directly to its 3-channel `EvolutionState (RecBox BoxInt)`.
public export
rootEvolutionState : Configuration -> EvolutionState (RecBox BoxInt)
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

||| Single-pass active streaming peel work on `root : Configuration` (zero intermediate `partitionRecBox` trees):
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

||| Sums `abs mult` of Shape 5 `mkLocalizedKey` frozen relics grouped by their stamped axis `pay`.
public export
relicL1ByAxis : Configuration -> Box BoxInt Configuration
relicL1ByAxis =
  foldRecBox
    (\entry, mult, acc =>
       case unpackLocalizedKey entry of
         Just (_, pay) => addAtKeyBox pay (abs mult) acc
         Nothing       => acc)
    BoxLeaf

||| Total site self-quadrance `sum (2 * w^2)` carried by Shape 5 `mkLocalizedKey` frozen relics in `root`.
public export
relicSelfQuadrance : Configuration -> BoxInt
relicSelfQuadrance =
  foldRecBox
    (\entry, mult, acc =>
       case unpackLocalizedKey entry of
         Just _  => acc + 2 * mult * mult
         Nothing => acc)
    0

||| Rest-mass gravitational load source `2 * mult^2` at `(pos, pos)` for Shape 5 `mkLocalizedKey` relics.
public export
relicQuadranceBox : Configuration -> Box (Box BoxInt Configuration) Configuration
relicQuadranceBox =
  foldRecBox
    (\entry, mult, acc =>
       case unpackLocalizedKey entry of
         Just (pos, _) => if isSiteKey pos then addAtNestedBox pos pos (2 * mult * mult) acc else acc
         Nothing       => acc)
    BoxLeaf

||| All emergent spatial axis atoms active across field polarity, Shape 5 relic sites, and stamped relic axes.
public export
rootEmergentAxes : Configuration -> Box BoxInt Configuration
rootEmergentAxes root =
  let (kept, st) = unpackRootToEvolutionState root
      fromPol    = activeAxisAtomsOf (recBoxBasis 0) (polarityBox st)
      fromRelAx  = relicL1ByAxis kept
      fromRelPos = foldRecBox
                     (\entry, _, acc =>
                        case unpackLocalizedKey entry of
                          Just (pos, _) => acc <+> siteAxisAtoms pos
                          Nothing       => acc)
                     BoxLeaf
                     kept
  in supportBox (fromPol <+> fromRelAx <+> fromRelPos)

||| Exothermic (`dQ_rel <= dQ_act`) binary `tdiv2Box` Shape 5 condensation across both
||| opposing site dipoles (`pA * pB < 0`) and congested edge flux (`|u| >= 2`) once `3+1D` closes.
public export
condenseClosedBondShape5 :
  Configuration ->
  Configuration ->
  Configuration ->
  Box (Box BoxInt Configuration) Configuration ->
  Configuration ->
  (Box (Box BoxInt Configuration) Configuration, Configuration)
condenseClosedBondShape5 axKey posA posB pol0 kept0 =
  let keyA  = mkLocalizedKey posA axKey
      keyB  = mkLocalizedKey posB axKey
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
                             dQRel = 2 * ((wA + dp) * (wA + dp) - wA * wA) +
                                     2 * ((wB - dp) * (wB - dp) - wB * wB)
                         in if dQRel <= dQAct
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
                dQRel = 2 * ((wA + du) * (wA + du) - wA * wA) +
                        2 * ((wB - du) * (wB - du) - wB * wB)
            in if dQRel <= dQAct
                 then ( setMirroredEdge negWeight posA posB remU pol1
                      , kept1 <+> scaleM du (balancedDipoleRecBox keyA keyB) )
                 else (pol1, kept1)
       else (pol1, kept1)

||| Model B multi-sweep closed dispatcher unpacking `root` once, running `steps` sweeps, and repacking once.
public export
stepHereditaryStepsRoot : (minDim, steps : Nat) -> Configuration -> Configuration
stepHereditaryStepsRoot _      Z     root = root
stepHereditaryStepsRoot minDim steps root =
  let (kept0, st0) = unpackRootToEvolutionState root
      (stF, keptF) = iterateN steps
                       (\(s, k) =>
                          let (s1, k1, _) = stepDynamicsWithHook (recBoxBasis minDim) (relicQuadranceBox k) condenseClosedBondShape5 (s, k)
                          in (s1, k1))
                       (st0, kept0)
  in packEvolutionStateToRoot keptF stF

||| Self-bounded parameter-free epoch freeze-out: projects `root` onto its unsigned `RecBox MultisetBit`
||| support (`castSupportRecBox`), derives `(yieldBound, stepBudget)` intrinsically via `selfBoundOfRecBox`,
||| evolves under `freezeStateStreamWith`, and solidifies into `SolidifiedStream Configuration`.
public export
freezeHereditaryEpoch0D : Configuration -> SolidifiedStream Configuration
freezeHereditaryEpoch0D root =
  let supp              = the (RecBox MultisetBit) (castSupportRecBox root)
      (yBound, sBudget) = selfBoundOfRecBox supp
      (kept0, st0)      = unpackRootToEvolutionState root
      rawRelic          =
        freezeStateStreamWith yBound sBudget
          (\(st, kept) =>
             let (st1, kept1, (yS, sS)) =
                   stepDynamicsWithHook emptyAxisBasis (relicQuadranceBox kept) condenseClosedBondShape5 (st, kept)
             in if yS == 0
                  then if sS == 0 then (StreamDone, 0, 0) else (StreamSkip, 0, sS)
                  else (StreamYield (st1, kept1), 1, sS))
          (st0, kept0)
      (stF, keptF)      = rawRelic.relicState
  in MkSolidifiedStream (packEvolutionStateToRoot keptF stF) rawRelic.freezeReason rawRelic.streamStats

||| Advances a closed linear `0D` universe by one self-bounded support-derived epoch (zero external `steps : Nat`).
export
stepHereditaryEpoch0D :
  (1 u : ClosedBox () Configuration) ->
  App1 e (ClosedBox () Configuration)
stepHereditaryEpoch0D =
  updateClosedWith (\_, root => (freezeHereditaryEpoch0D root).relicState)

export
stepHereditarySteps :
  (minDim, steps : Nat) ->
  (1 u : ClosedBox () Configuration) ->
  App1 e (ClosedBox () Configuration)
stepHereditarySteps minDim steps =
  updateClosedWith (\_, root => stepHereditaryStepsRoot minDim steps root)

export
stepHereditary :
  (minDim : Nat) ->
  (1 u : ClosedBox () Configuration) ->
  App1 e (ClosedBox () Configuration)
stepHereditary minDim = stepHereditarySteps minDim 1

export
stepHereditarySteps0D :
  (steps : Nat) ->
  (1 u : ClosedBox () Configuration) ->
  App1 e (ClosedBox () Configuration)
stepHereditarySteps0D = stepHereditarySteps 0

export
stepHereditary0D :
  (1 u : ClosedBox () Configuration) ->
  App1 e (ClosedBox () Configuration)
stepHereditary0D = stepHereditarySteps0D 1

public export
checkTagFreePackUnpackRoundTrip : Bool
checkTagFreePackUnpackRoundTrip =
  let actDp = seedBoundDipole (recBoxBasis 3) [2, 1, 3] [2, 1, 4] 3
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
     (boxNonZeroCount (activeAxisAtomsOf (recBoxBasis 2) (polarityBox st1)) == 3) &&
     (boxNonZeroCount (activeUnitAxesOf (recBoxBasis 2) (polarityBox st1)) == 6) &&
     (polarityBox st1 == polarityBox st0) &&
     (loadBox st1 == loadBox st0) &&
     (throttleBox st1 == throttleBox st0)

--------------------------------------------------------------------------------
-- 3. MODEL B: CLOSED OPAQUE 0D `Configuration` COMPUTE (`ClosedBox () Configuration`)
--------------------------------------------------------------------------------

||| Boots Model B cleanly from the 0D vacuum root `[]`.
export
bootHereditary0D : App1 e (ClosedBox () Configuration)
bootHereditary0D = bootClosedWith () emptyRecBox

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
splitVacuum0D :
  (amp : BoxInt) ->
  (1 u : ClosedBox () Configuration) ->
  App1 e (ClosedBox () Configuration)
splitVacuum0D amp =
  updateClosedWith (\_, root => root <+> vacuumSplitRoot0D amp)

||| Splits a balanced `+1` and `-1` subsystem pair carrying `payload` at native `Configuration` sites `posA` and `posB`.
export
splitHereditaryFromVacuum :
  (posA, posB : Configuration) ->
  (payload    : Configuration) ->
  (1 u        : ClosedBox () Configuration) ->
  App1 e (ClosedBox () Configuration)
splitHereditaryFromVacuum posA posB payload =
  let delta = balancedDipoleRecBox (mkLocalizedKey posA payload) (mkLocalizedKey posB payload)
  in updateClosedWith (\_, root => root <+> delta)

||| Superposes an arbitrary balanced zero-sum `EvolutionState (RecBox BoxInt)` directly into `root : Configuration`.
export
injectHereditaryState :
  EvolutionState (RecBox BoxInt) ->
  (1 u : ClosedBox () Configuration) ->
  App1 e (ClosedBox () Configuration)
injectHereditaryState delta =
  updateClosedWith (\_, root => packEvolutionStateToRoot root delta)

||| Superposes any coordinate-basis balanced `EvolutionState k` directly into `root : Configuration`.
export
injectHereditaryStateFrom :
  Ord k =>
  AxisBasis k ->
  EvolutionState k ->
  (1 u : ClosedBox () Configuration) ->
  App1 e (ClosedBox () Configuration)
injectHereditaryStateFrom ax delta =
  updateClosedWith (\_, root => embedEvolutionStateToRoot ax root delta)

--------------------------------------------------------------------------------
-- 4. COMPILE-TIME QTT 0 DISJOINT-SHAPE & ZERO-SUM THEOREMS
--------------------------------------------------------------------------------

public export
0 prfFiveShapesDisjoint :
  (let sampleDipole = sampleUnitPairRecBox
       site = mkRecBoxCoord [-1, 2, -3]
       edge = mkEdgeKey emptyRecBox (wrapRecBox (axisAtom 2))
       load = mkSignedWrapKey 1 sampleDipole
       thr  = mkSignedWrapKey (-1) sampleDipole
       loc  = mkLocalizedKey (mkRecBoxCoord [-5, 0, 2]) (scalarKeyRecBox 2)
   in isSiteKey site && isNothing (unpackEdgeKey site) && isNothing (unpackSignedWrapEntry site) && isNothing (unpackLocalizedKey site) &&
      not (isSiteKey edge) && isNothing (unpackSignedWrapEntry edge) && isNothing (unpackLocalizedKey edge) &&
      not (isSiteKey load) && isNothing (unpackEdgeKey load) && (unpackSignedWrapKey 1 load == Just sampleDipole) && isNothing (unpackSignedWrapKey (-1) load) && isNothing (unpackLocalizedKey load) &&
      not (isSiteKey thr)  && isNothing (unpackEdgeKey thr)  && (unpackSignedWrapKey (-1) thr == Just sampleDipole) && isNothing (unpackSignedWrapKey 1 thr) && isNothing (unpackLocalizedKey thr) &&
      not (isSiteKey loc)  && isNothing (unpackEdgeKey loc)  && isNothing (unpackSignedWrapEntry loc)) = True
prfFiveShapesDisjoint = Refl

public export
0 prfLoadThrottleLocalizedRoundTrips :
  (let pos = mkRecBoxCoord [-8, 7, -3]
       kL  = mkSignedWrapKey 1 sampleUnitPairRecBox
       kT  = mkSignedWrapKey (-1) sampleUnitPairRecBox
       kM  = mkLocalizedKey pos sampleUnitPairRecBox
   in (unpackSignedWrapKey 1 kL == Just sampleUnitPairRecBox) &&
      (unpackSignedWrapKey (-1) kT == Just sampleUnitPairRecBox) &&
      (lookupLocalizedAt pos (wrapRecBox kM) == sampleUnitPairRecBox)) = True
prfLoadThrottleLocalizedRoundTrips = Refl

public export
0 prfTagFreeActiveVertexZeroSum :
  (let root0 = packEvolutionStateToRoot emptyRecBox (seedBoundDipole (recBoxBasis 2) [0, 0] [0, 1] 10)
   in totalMassRecBox root0 == 0) = True
prfTagFreeActiveVertexZeroSum = Refl
