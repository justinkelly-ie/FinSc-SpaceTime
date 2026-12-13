module FinScSpaceTime.Dynamics.HereditaryUniverse

import Control.App
import FinScBox
import FinScSpaceTime.Dynamics.Evolution
import FinScSpaceTime.Dynamics.ClosedUniverse

%default total

--------------------------------------------------------------------------------
-- 1. DISJOINT STRUCTURAL SHAPES INSIDE ONE `Configuration` (`(RecBox BoxInt)`)
--    Five mutually disjoint structural shapes with ZERO synthetic integer tags:
--      1. Active D-Dim Vertex       : positive scalar axis atoms `{ [] : i }` (`isSiteKey`)
--      2. Active Directed Edge      : `{ wrapRecBox posA : +1, wrapRecBox posB : -1 }` (`mkEdgeKey`)
--      3. Causal Load Dipole        : `mkSignedWrapKey 1 loadM` (`wrapRecBox (wrapRecBox loadM)`)
--      4. Throttle Balance Dipole   : `mkSignedWrapKey (-1) thrM` (`wrapRecBox { thrM : -1 }`)
--      5. Localized Sub-Config      : `{ wrapRecBox pos : +1, { pay : -2 } : +2 }` (`mkLocalizedKey`)
--------------------------------------------------------------------------------

||| Symmetric root-storage channel wrap weight (`LoadChan -> +1`, `ThrottleChan -> -1`).
public export
symChannelWrapSign : StateChannel -> Maybe BoxInt
symChannelWrapSign LoadChan     = Just (MkBoxInt 1)
symChannelWrapSign ThrottleChan = Just (MkBoxInt (-1))
symChannelWrapSign PolChan      = Nothing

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
||| with ZERO synthetic tags and `O(1)` zero-copy sealing across `StateChannel`.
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

||| Counts active streaming peel work on `root : Configuration`:
||| causal load dipoles and throttle dipoles charge ONLY their outer boundary quanta (`1` per pole).
public export
rootActivePeelWork : Configuration -> Nat
rootActivePeelWork root =
  let (dipoles, active) =
        partitionRecBox
          (\k => case unpackSignedWrapEntry k of
                   Just (_, w) => w == MkBoxInt 1 || w == MkBoxInt (-1)
                   Nothing     => False)
          root
  in totalL1RecBox dipoles + fastPeelWorkRecBox active

||| Model B multi-sweep closed dispatcher unpacking `root` once, running `steps` sweeps, and repacking once.
public export
stepHereditaryStepsWithRoot : (minDim, steps : Nat) -> DynamicsParams -> Configuration -> Configuration
stepHereditaryStepsWithRoot _      Z     _      root = root
stepHereditaryStepsWithRoot minDim steps params root =
  let (kept, st0) = unpackRootToEvolutionState root
      stF         = stepDynamicsStepsWith (recBoxBasis minDim) steps params st0
  in packEvolutionStateToRoot kept stF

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
  updateClosedWith (\_, root => root <+> packEvolutionStateToRoot emptyRecBox delta)

||| Evaluates `steps` blind local evolution sweeps directly inside `root : Configuration`.
export
stepHereditaryStepsWith :
  (minDim, steps : Nat) ->
  DynamicsParams ->
  (1 u : ClosedBox () Configuration) ->
  App1 e (ClosedBox () Configuration)
stepHereditaryStepsWith minDim steps params =
  updateClosedWith (\_, root => stepHereditaryStepsWithRoot minDim steps params root)

||| Blind local evolution step directly inside `root : Configuration` under explicit `DynamicsParams` and `minDim`.
export
stepHereditaryWith :
  (minDim : Nat) ->
  DynamicsParams ->
  (1 u : ClosedBox () Configuration) ->
  App1 e (ClosedBox () Configuration)
stepHereditaryWith minDim = stepHereditaryStepsWith minDim 1

||| Peels a local zero-sum fraction `1 / relicDiv` of opposing dipole polarity (`pA * pB < 0`)
||| on congested active links (`linkLoadSum >= lagDiv`) out of active `Pol` into inert Shape 5
||| `mkLocalizedKey` relics stamped with the axis `axKey`, preserving `totalMassRecBox == 0`
||| and strictly reducing active quadrance.
public export
relicCooledBonds :
  (minDim   : Nat) ->
  (relicDiv : BoxInt) ->
  DynamicsParams ->
  (Configuration, EvolutionState Configuration) ->
  (Configuration, EvolutionState Configuration)
relicCooledBonds minDim relicDiv params (kept0, st) =
  if relicDiv <= 0 || params.dpLagDiv <= 0 || isZero st
    then (kept0, st)
    else
      let pol0    = polarityBox st
          loadM   = loadBox st
          axesBox = activeAxisAtomsOf (recBoxBasis minDim) pol0
          (keptF, polF) =
            foldBox
              (\axKey, _, acc =>
                 let stepDir = wrapRecBox axKey
                 in foldNestedBox
                      (\a, b, _, (kAcc, pAcc) =>
                         if a /= b
                           then (kAcc, pAcc)
                           else
                             let posB = a <+> stepDir
                                 pA   = lookupNestedBox a a pAcc
                                 pB   = lookupNestedBox posB posB pAcc
                             in if (pA * pB < 0) && (linkLoadSum loadM a posB >= params.dpLagDiv)
                                  then
                                    let magA  = abs pA
                                        magB  = abs pB
                                        m     = if magA <= magB then magA else magB
                                        dpMag = tdivPosBox m relicDiv
                                    in if dpMag <= 0
                                         then (kAcc, pAcc)
                                         else
                                           let dp     = if pA > 0 then dpMag else negate dpMag
                                               pNext  = setNestedBox posB posB (pB + dp)
                                                          (setNestedBox a a (pA - dp) pAcc)
                                               rDelta = scaleM dp
                                                          (balancedDipoleRecBox
                                                             (mkLocalizedKey a axKey)
                                                             (mkLocalizedKey posB axKey))
                                           in (kAcc <+> rDelta, pNext)
                                  else (kAcc, pAcc))
                      acc
                      pol0)
              (kept0, pol0)
              axesBox
      in (keptF, mkEvolutionState polF loadM (throttleBox st))

public export
stepHereditaryRelicRoot : (minDim : Nat) -> (relicDiv : BoxInt) -> DynamicsParams -> Configuration -> Configuration
stepHereditaryRelicRoot minDim relicDiv params root =
  let (kept0, st0)  = unpackRootToEvolutionState root
      st1           = fst (stepDynamicsWith (recBoxBasis minDim) params st0)
      (kept1, st1') = relicCooledBonds minDim relicDiv params (kept0, st1)
  in packEvolutionStateToRoot kept1 st1'

||| Blind local evolution step with Shape 5 flow relicing (`1 / relicDiv`) directly inside `ClosedBox () Configuration`.
export
stepHereditaryRelicWith :
  (minDim   : Nat) ->
  (relicDiv : BoxInt) ->
  DynamicsParams ->
  (1 u : ClosedBox () Configuration) ->
  App1 e (ClosedBox () Configuration)
stepHereditaryRelicWith minDim relicDiv params =
  updateClosedWith (\_, root => stepHereditaryRelicRoot minDim relicDiv params root)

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
