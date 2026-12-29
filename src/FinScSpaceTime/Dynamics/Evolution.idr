module FinScSpaceTime.Dynamics.Evolution

import FinScBox
import FinScSpaceTime.Time.Horizon
import FinScSpaceTime.Time.Stream
import public FinScSpaceTime.Geometry.Affine

%default total

--------------------------------------------------------------------------------
-- 1. EVOLUTION STATE & DERIVED QUADRANCE / MATTER REDUCTIONS
--------------------------------------------------------------------------------

||| Four-channel nested evolution state over `Configuration` as one `Fin 4`-indexed parent-child `Box`:
||| - `0` (`polarityBox`) : active antisymmetric flux + diagonal polarity
||| - `1` (`loadBox`)     : symmetric retarded 1-hop interaction load
||| - `2` (`throttleBox`) : symmetric pacing accumulator (historically Bresenham pacing)
||| - `3` (`matterBox`)   : localized bound-matter residue (`pos -> internal -> BoxInt`)
||| Inherits `Eq`, `Ord`, `Show`, `Semigroup`, `Monoid`, `ZeroGroup`, and `MultisetAlgebra BoxInt`.
public export
EvolutionState : Type
EvolutionState = Box (Box (Box BoxInt Configuration) Configuration) (Fin 4)

public export
polarityBox, loadBox, throttleBox, matterBox : EvolutionState -> Box (Box BoxInt Configuration) Configuration
polarityBox = lookupBox FZ
loadBox     = lookupBox (FS FZ)
throttleBox = lookupBox (FS (FS FZ))
matterBox   = lookupBox (FS (FS (FS FZ)))

public export
mkFullEvolutionState :
  (pol, load, thr, mat : Box (Box BoxInt Configuration) Configuration) ->
  EvolutionState
mkFullEvolutionState pol load thr mat = fromSeqBox {n = 4} [pol, load, thr, mat]

public export
mkEvolutionState : (pol, load, thr : Box (Box BoxInt Configuration) Configuration) -> EvolutionState
mkEvolutionState pol load thr = mkFullEvolutionState pol load thr BoxLeaf

||| Sterling recognition predicate certifying canonical AVL, zero-pruning, and symmetry invariants across all 4 channels.
public export
isCanonicalEvolutionState : EvolutionState -> Bool
isCanonicalEvolutionState =
  allBox (\chan, m =>
            isCanonicalNestedBox m &&
            case chan of
              FZ             => isAntisymNested (offDiagNested m)
              FS (FS (FS _)) => True
              _              => isSymNested m)

||| Total active-field quadrance `2 * sum p(a)^2 + sum_{a < b} u_{ab}^2` computed from `quadranceOf pol`.
public export
stateQuadrance : EvolutionState -> BoxInt
stateQuadrance st =
  let (diagQ, offQ) = partitionDiagOffNested (quadranceOf (polarityBox st))
  in totalMassBox (diagNested diagQ) + tdiv2Box (totalMassBox (contractRNested offQ))

||| Total rest-mass self-quadrance `2 * (matter <.> matter)` carried by localized bound-matter residue.
public export
stateMatterQuadrance : EvolutionState -> BoxInt
stateMatterQuadrance st = 2 * (matterBox st <.> matterBox st)

||| Bound-matter L1 residue magnitudes grouped by internal operator-axis (`contractLNested`).
public export
stateMatterByAxis : EvolutionState -> Box BoxInt Configuration
stateMatterByAxis st = contractLNested (mapPruneNestedBox abs (matterBox st))

||| Rest-mass gravitational load source `2 * (row <.> row)` at `(pos, pos)` derived directly from `matterBox`.
public export
stateMatterLoadSource : EvolutionState -> Box (Box BoxInt Configuration) Configuration
stateMatterLoadSource st =
  diagEmbedNested (mapPruneWithKeyBox (\pos, row => if isSiteKey pos then 2 * (row <.> row) else 0) (matterBox st))

public export
statePolarityNet : EvolutionState -> BoxInt
statePolarityNet st = traceNested (polarityBox st)

public export
stateFluxNet : EvolutionState -> BoxInt
stateFluxNet st = totalMassBox (contractRNested (offDiagNested (polarityBox st)))

public export
stateMatterNet : EvolutionState -> BoxInt
stateMatterNet st = totalMassBox (contractRNested (matterBox st))

||| Total global signed sum across site polarity, directed flux, and bound-matter channels.
public export
stateNetSum : EvolutionState -> BoxInt
stateNetSum st = statePolarityNet st + stateFluxNet st + stateMatterNet st

public export
stateFluxAntisym : EvolutionState -> Bool
stateFluxAntisym st = isAntisymNested (offDiagNested (polarityBox st))

public export
stateLoadSym : EvolutionState -> Bool
stateLoadSym st = isSymNested (loadBox st)

public export
stateActiveWork : EvolutionState -> Nat
stateActiveWork st =
  nestedNodeCount (polarityBox st) + nestedNodeCount (loadBox st) + nestedNodeCount (throttleBox st)

--------------------------------------------------------------------------------
-- 2. BALANCED ZERO-SUM EXCITATIONS & BOUND DIPOLES (ND OVER `Space n`)
--------------------------------------------------------------------------------

||| Ring- and coordinate-polymorphic balanced diagonal dipole `+{pPos : amp} - {pNeg : amp}`.
public export
dipolePolarityBox : (Ord k, ZeroGroup r) => (pPos, pNeg : k) -> (amp : r) -> Box (Box r k) k
dipolePolarityBox pPos pNeg amp =
  subBox (singletonNestedBox pPos pPos amp) (singletonNestedBox pNeg pNeg amp)

public export
seedDipoleSites : (pPos, pNeg : Configuration) -> (amp : BoxInt) -> EvolutionState
seedDipoleSites pPos pNeg amp =
  singletonBox FZ (dipolePolarityBox pPos pNeg amp)

||| Seeds an oscillating bound polarity dipole (`+amp` at `posVec`, `-amp` at `negVec`).
public export
seedBoundDipole : {n : Nat} -> (posVec, negVec : Space n) -> (amp : BoxInt) -> EvolutionState
seedBoundDipole posVec negVec amp =
  seedDipoleSites (mkRecBoxCoord posVec) (mkRecBoxCoord negVec) amp

||| Balanced zero-sum 4-layer directed pulse propagating along `+X` with envelope along `transAxis`.
public export
seedDirectedPulse :
  {n : Nat} ->
  (center : Space (S n)) ->
  (transAxis : Fin (S n)) ->
  (amp : BoxInt) ->
  EvolutionState
seedDirectedPulse center@(x0 :: rest) transAxis amp =
  let t0        = indexSpace transAxis center
      baseTrans = ZeroZ :: rest
      halfA     = tdiv2Box amp
      mkTrans   = \t => mkRecBoxCoord (replaceSpace transAxis t baseTrans)
      tEnv      = fromListBox
                    [ (mkTrans (t0 - 1), halfA), (mkTrans t0, amp)
                    , (mkTrans (t0 + 1), amp),   (mkTrans (t0 + 2), halfA)
                    ]
      e1        = mkRecBoxCoord (the (Space 1) [x0 - 2])
      e2        = mkRecBoxCoord (the (Space 1) [x0 - 1])
      e3        = mkRecBoxCoord (the (Space 1) [x0])
      e4        = mkRecBoxCoord (the (Space 1) [x0 + 1])
      e5        = mkRecBoxCoord (the (Space 1) [x0 + 2])
      rowPol    = fromListMirroredNested negWeight
                  [ (e2, e2, MkBoxInt (-1))
                  , (e4, e4, MkBoxInt 1)
                  , (e1, e2, MkBoxInt (-2))
                  , (e2, e3, MkBoxInt (-2))
                  , (e3, e4, MkBoxInt 2)
                  , (e4, e5, MkBoxInt 2)
                  ]
  in singletonBox FZ (shiftConvolveNested rowPol tEnv)

||| Seeds a balanced zero-sum antisymmetric directed-edge flux link `srcVec -> dstVec` with weight `u`.
public export
seedEdgeFlux : {n : Nat} -> (srcVec, dstVec : Space n) -> (u : BoxInt) -> EvolutionState
seedEdgeFlux srcVec dstVec u =
  singletonBox FZ (setMirroredEdge negWeight (mkRecBoxCoord srcVec) (mkRecBoxCoord dstVec) u BoxLeaf)

--------------------------------------------------------------------------------
-- 3. PARAMETER-FREE SIMPLEX RETARDED LOAD & MUTUAL INTERIOR PACING
--------------------------------------------------------------------------------

||| Causal 1-hop symmetric quadrance nested `Box` source derived directly from `qM = quadranceOf pol`.
public export
activeQuadranceSource : Ord k => Box (Box BoxInt k) k -> Box (Box BoxInt k) k
activeQuadranceSource pol =
  let (diagQ, fluxSq) = partitionDiagOffNested (quadranceOf pol)
      incU2           = scaleDivPruneBox 2 1 (contractRNested fluxSq)
  in diagQ <+> diagEmbedNested incU2 <+> fluxSq

||| Canonical start vertex `s` when `(a, b)` spans an undirected step along `stepDir`.
public export
canonLinkStart : GroupCoord k => k -> k -> k -> Maybe k
canonLinkStart stepDir a b =
  if b == combine a stepDir then Just a
  else if a == combine b stepDir then Just b
  else Nothing

public export
linkLoadSum : Ord k => Box (Box BoxInt k) k -> k -> k -> BoxInt
linkLoadSum loadM posA posB =
  lookupNestedBox posA posA loadM + lookupNestedBox posB posB loadM + lookupNestedBox posA posB loadM

||| Mutual retarded bond load `2 * min(retA, retB) + retAB`:
||| strictly `0` at any vacuum frontier (`ret == 0` on either endpoint), guaranteeing `c = 1` frontier expansion.
public export
mutualBondLoad : Ord k => Box (Box BoxInt k) k -> k -> k -> BoxInt
mutualBondLoad retM posA posB =
  2 * min (lookupNestedBox posA posA retM) (lookupNestedBox posB posB retM) +
  lookupNestedBox posA posB retM

||| Simplex coordination-averaged (`1 / (2D + 1)`, `minCut = 1`) retarded load propagation at `c = 1`.
public export
stepRetardedLoadBox :
  Ord k =>
  MonoidCoord k =>
  (unitSt  : Box BoxInt k) ->
  (oldLoad : Box (Box BoxInt k) k) ->
  Box (Box BoxInt k) k
stepRetardedLoadBox unitSt oldLoad =
  let nbrs : BoxInt
      nbrs = cast (boxNonZeroCount unitSt)
  in if isZero oldLoad || nbrs <= 0
       then BoxLeaf
       else mulDivPruneNested 1 (nbrs + 1) 1 (shiftConvolveNested oldLoad unitSt)

collectAxisLinks : Configuration -> Box (Box BoxInt Configuration) Configuration -> Box BoxInt Configuration
collectAxisLinks stepDir pol =
  supportBox $
    foldMapNestedBox
      (\a, b, _ =>
         if a == b
           then singletonBox a (MkBoxInt 1) <+> singletonBox (coordSub a stepDir) (MkBoxInt 1)
           else maybe BoxLeaf (\s => singletonBox s (MkBoxInt 1)) (canonLinkStart stepDir a b))
      pol

applyLinkExchangeTriple :
  QuadraticTriple ->
  (posA, posB : Configuration) ->
  (pA, pB, uOld : BoxInt) ->
  Box (Box BoxInt Configuration) Configuration ->
  Box (Box BoxInt Configuration) Configuration
applyLinkExchangeTriple qt posA posB pA pB uOld pol =
  let (vA, vB, vU) = exchangeQuadraticTriple qt pA pB uOld
      w1           = if vA /= pA then setNestedBox posA posA vA pol else pol
      w2           = if vB /= pB then setNestedBox posB posB vB w1  else w1
  in if vU /= uOld then setMirroredEdge negWeight posA posB vU w2 else w2

applyOrthoRedirect :
  QuadraticTriple ->
  (pos, stepOrtho : Configuration) ->
  Box (Box BoxInt Configuration) Configuration ->
  Box (Box BoxInt Configuration) Configuration
applyOrthoRedirect qt pos stepOrtho pol =
  let posO = combine pos stepOrtho
      pCur = lookupNestedBox pos  pos  pol
      pO   = lookupNestedBox posO posO pol
      uO   = lookupNestedBox pos  posO pol
  in if pCur == pO && boxIsZero uO
       then pol
       else applyLinkExchangeTriple qt pos posO pCur pO uO pol

sweepAxisPass :
  {0 acc : Type} ->
  (stepDir : Configuration) ->
  (linksBox : Box BoxInt Configuration) ->
  (getPol : acc -> Box (Box BoxInt Configuration) Configuration) ->
  (onLink : Configuration -> Configuration -> BoxInt -> BoxInt -> BoxInt -> acc -> acc) ->
  acc ->
  acc
sweepAxisPass stepDir linksBox getPol onLink initAcc =
  foldBox (\posA, _, acc =>
             let posB = combine posA stepDir
                 pol  = getPol acc
                 pA   = lookupNestedBox posA posA pol
                 pB   = lookupNestedBox posB posB pol
                 uOld = lookupNestedBox posA posB pol
             in if pA == pB && boxIsZero uOld
                  then acc
                  else onLink posA posB pA pB uOld acc)
          initAcc
          linksBox

sweepCheckerboard :
  {0 acc : Type} ->
  Box BoxInt Configuration ->
  (getPol : acc -> Box (Box BoxInt Configuration) Configuration) ->
  (onLink : Configuration -> Configuration -> Configuration -> BoxInt -> BoxInt -> BoxInt -> acc -> acc) ->
  acc ->
  acc
sweepCheckerboard axesBox getPol onLink acc0 =
  foldBox (\axKey, _, acc =>
             let stepDir               = wrapRecBox axKey
                 isOddFn               = \pos => isOddBox (lookupRecBox axKey pos)
                 links                 = collectAxisLinks stepDir (getPol acc)
                 (oddLinks, evenLinks) = partitionBox isOddFn links
                 accE                  = sweepAxisPass stepDir evenLinks getPol (onLink axKey) acc
             in sweepAxisPass stepDir oddLinks getPol (onLink axKey) accE)
          acc0
          axesBox

selectSubTickTriple : Nat -> QuadraticTriple -> QuadraticTriple -> QuadraticTriple
selectSubTickTriple cnt baseT fullT =
  if cnt == gohSubTicks then fullT
  else if cnt == 1 then baseT
  else powQuadraticTriple cnt baseT

||| Exothermic (`dQ_res <= dQ_act`) binary `tdiv2Box` bound-matter condensation directly on
||| nested `(polarityBox, matterBox)` across opposing site dipoles (`pA * pB < 0`) and congested flux (`|u| >= 2`).
public export
condenseBoundMatter :
  Configuration ->
  Configuration ->
  Configuration ->
  Box (Box BoxInt Configuration) Configuration ->
  Box (Box BoxInt Configuration) Configuration ->
  (Box (Box BoxInt Configuration) Configuration, Box (Box BoxInt Configuration) Configuration)
condenseBoundMatter axKey posA posB pol0 mat0 =
  let curPA = lookupNestedBox posA posA pol0
      curPB = lookupNestedBox posB posB pol0
      addDip = \d, m =>
        if posA == posB then m
        else addAtNestedBox posB axKey (negate d) (addAtNestedBox posA axKey d m)
      (pol1, mat1) =
        if curPA * curPB < 0
          then let magA  = abs curPA
                   magB  = abs curPB
                   dpMag = tdiv2Box (if magA <= magB then magA else magB)
               in if dpMag <= 0
                    then (pol0, mat0)
                    else let dp    = if curPA > 0 then dpMag else negate dpMag
                             nPA   = curPA - dp
                             nPB   = curPB + dp
                             dQAct = 2 * (curPA * curPA + curPB * curPB) - 2 * (nPA * nPA + nPB * nPB)
                             wA    = lookupNestedBox posA axKey mat0
                             wB    = lookupNestedBox posB axKey mat0
                             dQRes = 2 * ((wA + dp) * (wA + dp) - wA * wA) +
                                     2 * ((wB - dp) * (wB - dp) - wB * wB)
                         in if dQRes <= dQAct
                              then ( setNestedBox posB posB nPB (setNestedBox posA posA nPA pol0)
                                   , addDip dp mat0 )
                              else (pol0, mat0)
          else (pol0, mat0)
      curU = lookupNestedBox posA posB pol1
  in if abs curU >= 2
       then let du    = tdiv2Box curU
                remU  = curU - du
                dQAct = curU * curU - remU * remU
                wA    = lookupNestedBox posA axKey mat1
                wB    = lookupNestedBox posB axKey mat1
                dQRes = 2 * ((wA + du) * (wA + du) - wA * wA) +
                        2 * ((wB - du) * (wB - du) - wB * wB)
            in if dQRes <= dQAct
                 then ( setMirroredEdge negWeight posA posB remU pol1
                      , addDip du mat1 )
                 else (pol1, mat1)
       else (pol1, mat1)

stepDynamicsLink :
  (baseTriple, fullTriple : QuadraticTriple) ->
  (nextDualSweep, nextDipSweep, nextCommSweep : Maybe Configuration) ->
  (condenseClosedSweep : Bool) ->
  (retLoad : Box (Box BoxInt Configuration) Configuration) ->
  (axKey, posA, posB : Configuration) ->
  (pA, pB, uOld : BoxInt) ->
  (Box (Box BoxInt Configuration) Configuration, Box (Box BoxInt Configuration) Configuration, Box (Box BoxInt Configuration) Configuration, Nat, Nat) ->
  (Box (Box BoxInt Configuration) Configuration, Box (Box BoxInt Configuration) Configuration, Box (Box BoxInt Configuration) Configuration, Nat, Nat)
stepDynamicsLink baseTriple fullTriple nextDualSweep nextDipSweep nextCommSweep condenseClosedSweep retLoad axKey posA posB pA pB uOld (polA, thrA, matA, yA, sA) =
  let qLink = 2 * (pA * pA + pB * pB) + uOld * uOld
      cost  = mutualBondLoad retLoad posA posB
      bal   = lookupNestedBox posA posB thrA
      (yCnt, sCnt, newBal) = paceStreamSteps gohSubTicks qLink cost bal
      thr1  = if newBal /= bal then setMirroredEdge id posA posB newBal thrA else thrA
      pol1  = if yCnt == 0
                then polA
                else applyLinkExchangeTriple (selectSubTickTriple yCnt baseTriple fullTriple) posA posB pA pB uOld polA
      (pol2, mat1) =
        if sCnt > 0
          then let nextAxOpt = if pA /= pB
                                 then (if not (boxIsZero uOld) then nextDualSweep else nextDipSweep)
                                 else nextCommSweep
               in case nextAxOpt of
                    Just nextAx =>
                      let stepOrtho = wrapRecBox nextAx
                          qtSkip    = selectSubTickTriple sCnt baseTriple fullTriple
                          pol1a     = applyOrthoRedirect qtSkip posA stepOrtho pol1
                      in (applyOrthoRedirect qtSkip posB stepOrtho pol1a, matA)
                    Nothing =>
                      if condenseClosedSweep
                        then condenseBoundMatter axKey posA posB pol1 matA
                        else (pol1, matA)
          else (pol1, matA)
  in (pol2, thr1, mat1, yA + yCnt, sA + sCnt)

||| Universal parameter-free blind local evolution sweep over `Fin 4` `EvolutionState`:
||| - `m = gohBaseGenerator` (`8`), `subTicks = gohSubTicks` (`4`, `2^2`)
||| - Retarded load propagated via `1 / (2D + 1)` simplex average (`stepRetardedLoadBox`) + `stateMatterLoadSource`
||| - Mutual interior pacing `mutualBondLoad retLoad posA posB` vs `qLink = 2*(pA^2 + pB^2) + u^2`
||| - Uniform operator-algebraic axis emergence (`nextEmergentAxis`) closing via `isAxisAlgebraClosed`
export
stepDynamicsMode :
  (condenseClosed : Bool) ->
  (minDim : Nat) ->
  EvolutionState ->
  (EvolutionState, (Nat, Nat))
stepDynamicsMode condenseClosed minDim st =
  if isZero st
    then (st, (0, 0))
    else
      let pol0          = polarityBox st
          load0         = loadBox st
          thr0          = throttleBox st
          mat0          = matterBox st
          baseTriple    = pythGeneratorTriple gohBaseGenerator
          fullTriple    = powQuadraticTriple gohSubTicks baseTriple
          axesBox       = activeAxisAtomsOf minDim pol0
          unitSt        = activeUnitAxesFromAtoms axesBox
          d2Vac         = twoKeyDiag vacKey0 vacKey1
          j2Vac         = twoKeySkew vacKey0 vacKey1
          nextDualSweep = nextEmergentAxis d2Vac j2Vac axesBox
          isClosedSweep = not (isZero axesBox) && isNothing nextDualSweep
          nextDipSweep  = if isClosedSweep then Nothing else nextEmergentAxis d2Vac BoxLeaf axesBox
          nextCommSweep = if isClosedSweep then Nothing else nextEmergentAxis BoxLeaf BoxLeaf axesBox
          retLoad       = stepRetardedLoadBox unitSt load0
          newLoad       = retLoad <+> activeQuadranceSource pol0 <+> stateMatterLoadSource st
          getPol        : (Box (Box BoxInt Configuration) Configuration, Box (Box BoxInt Configuration) Configuration, Box (Box BoxInt Configuration) Configuration, Nat, Nat) -> Box (Box BoxInt Configuration) Configuration
          getPol (p, _, _, _, _) = p
      in case sweepCheckerboard axesBox getPol
                (stepDynamicsLink baseTriple fullTriple nextDualSweep nextDipSweep nextCommSweep (condenseClosed && isClosedSweep) retLoad)
                (pol0, thr0, mat0, 0, 0) of
           (polF, thrF, matF, yF, sF) => (mkFullEvolutionState polF newLoad thrF matF, (yF, sF))

||| Evaluates one closed-horizon universal evolution step (with exothermic bound-matter condensation once `3+1D` closes).
export
stepClosedDynamics : (minDim : Nat) -> EvolutionState -> (EvolutionState, (Nat, Nat))
stepClosedDynamics = stepDynamicsMode True

||| Evaluates one blind universal evolution step.
export
stepDynamics : (minDim : Nat) -> EvolutionState -> (EvolutionState, (Nat, Nat))
stepDynamics = stepDynamicsMode False

||| Evaluates `steps` consecutive blind universal evolution sweeps over `EvolutionState`.
export
stepDynamicsSteps : (minDim, steps : Nat) -> EvolutionState -> EvolutionState
stepDynamicsSteps minDim steps = iterateN steps (fst . stepDynamics minDim)

||| Single streaming step over `EvolutionState` charging `GohBound` only on `StreamYield`.
export
stepDynamicsStream :
  (minDim : Nat) ->
  EvolutionState ->
  (StreamStep EvolutionState, Nat, Nat)
stepDynamicsStream minDim st =
  let (st1, (yStep, sStep)) = stepDynamics minDim st
  in if yStep == 0
       then if sStep == 0
              then (StreamDone, 0, 0)
              else (StreamSkip, 0, sStep)
       else (StreamYield st1, yStep, sStep)

||| Injects any peeled `Configuration` residue key `k` (directed edge `mkEdgeKey a b` or site key `s`)
||| directly into `EvolutionState` with flux weight `amp`.
public export
injectResidueBond : EvolutionState -> Configuration -> BoxInt -> EvolutionState
injectResidueBond u k amp =
  let (posA, posB) =
        case unpackEdgeKey k of
          Just (a, b) => (a, b)
          Nothing     =>
            let s = projectToSiteRecBox k
            in (s, combine s (wrapRecBox (axisAtom 0)))
  in u <+> singletonBox FZ (setMirroredEdge negWeight posA posB amp BoxLeaf)

||| Coupled two-multiset boundary flow under the universal dynamics law:
||| external reservoir `eSrc : Configuration` peels 1 bond quantum (`qAmp`, quadrance `qAmp^2`) per tick
||| into `u : EvolutionState` via `viewAsAntiBox eSrc`, decoupling into closed evolution once `eSrc == []`.
export
stepCoupledSourceFlow :
  (minDim : Nat) ->
  (qAmp : BoxInt) ->
  (EvolutionState, Configuration) ->
  (StreamStep (EvolutionState, Configuration), Nat, Nat)
stepCoupledSourceFlow minDim qAmp (u, eSrc) =
  let (uIn, nextSrc) =
        case viewAsAntiBox eSrc of
          EmptyVacuum       => (u, emptyRecBox)
          PopBlackBox k rst => (injectResidueBond u k qAmp, rst)
          PopRedBox   k rst => (injectResidueBond u k (negate qAmp), rst)
      (uNext, (yStep, sStep)) = stepDynamics minDim uIn
  in if yStep == 0 && sStep == 0 && nextSrc == emptyRecBox
       then (StreamDone, 0, 0)
       else (StreamYield (uNext, nextSrc), max 1 yStep, sStep)

||| Active bidirectional coupling of two evolving `EvolutionState` universes `(uA, uB)`
||| across any `seam : Box (Box BoxInt Configuration) Configuration` boundary mask (`maskByNestedBox`, zero global oracle).
export
stepCoupledUniversePair :
  (minDim : Nat) ->
  (seam : Box (Box BoxInt Configuration) Configuration) ->
  (qAmp : BoxInt) ->
  (EvolutionState, EvolutionState) ->
  (StreamStep (EvolutionState, EvolutionState), Nat, Nat)
stepCoupledUniversePair minDim seam qAmp (uA, uB) =
  let clampQ   = \w =>
        if w >= qAmp then qAmp
        else if w <= negate qAmp then negate qAmp
        else tdiv2Box w
      deltaPol = mapPruneNestedBox clampQ
                   (maskByNestedBox (subM (polarityBox uA) (polarityBox uB)) seam)
      deltaSt  = singletonBox FZ deltaPol
      (nA, (yA, sA)) = stepDynamics minDim (subM uA deltaSt)
      (nB, (yB, sB)) = stepDynamics minDim (uB <+> deltaSt)
  in if yA + yB == 0 && sA + sB == 0
       then (StreamDone, 0, 0)
       else (StreamYield (nA, nB), max 1 (yA + yB), sA + sB)

--------------------------------------------------------------------------------
-- 4. COMPILE-TIME QTT 0 ALGEBRAIC INVARIANTS
--------------------------------------------------------------------------------

||| Universal symbolic polynomial check (`Z[amp]`): for ANY amplitude `amp`,
||| a distinct-site bound dipole has identically zero net polarity.
public export
checkBoundDipoleZeroNet : Bool
checkBoundDipoleZeroNet =
  let ampP = polyVar {n = 1} FZ
      polP = dipolePolarityBox vacKey0 vacKey1 ampP
  in (traceNested polP == BoxLeaf) &&
     (statePolarityNet (seedDipoleSites vacKey0 vacKey1 10) == 0)

public export
0 prfBoundDipoleZeroNet : FinScSpaceTime.Dynamics.Evolution.checkBoundDipoleZeroNet = True
prfBoundDipoleZeroNet = Refl

||| Universal symbolic polynomial check (`Z[amp]`): for ANY amplitude `amp`,
||| distinct-site dipole quadrance equals `4 * amp^2` with zero off-diagonal flux quadrance.
public export
checkQuadranceBoxTotalMass : Bool
checkQuadranceBoxTotalMass =
  let ampP      = polyVar {n = 1} FZ
      polP      = dipolePolarityBox vacKey0 vacKey1 ampP
      qM        = quadranceOf polP
      expectedQ = fromInteger 4 * ampP * ampP
  in (totalMassBox (contractRNested qM) == expectedQ) &&
     (offDiagNested qM == BoxLeaf) &&
     (stateQuadrance (seedDipoleSites vacKey0 vacKey1 10) == 400)

public export
0 prfQuadranceBoxTotalMass : FinScSpaceTime.Dynamics.Evolution.checkQuadranceBoxTotalMass = True
prfQuadranceBoxTotalMass = Refl

public export
0 prfBondFluxCausesDipoleSplit :
  (let (a1, b1, u1) = FinScBox.QuadraticExchange.exchangeQuadratic 8 0 0 65
   in (a1 == (-8)) && (b1 == 8) && (u1 == 63) &&
      (a1 + b1 == 0) &&
      (2 * (a1 * a1 + b1 * b1) + u1 * u1 == 4225)) = True
prfBondFluxCausesDipoleSplit = Refl

public export
checkGohSubTickSpreadZ4 : Bool
checkGohSubTickSpreadZ4 =
  let MkQuadraticTriple _ b1 r1 = pythGeneratorTriple gohBaseGenerator
      MkQuadraticTriple _ b4 _  = powQuadraticTriple gohSubTicks (pythGeneratorTriple gohBaseGenerator)
  in (spreadZ gohSubTicks == productRecBox (gohDivisorFactors gohSubTicks)) &&
     (evalHomogPoly gohSubTicks (spreadZ gohSubTicks) (4 * b1 * b1) (r1 * r1) == 4 * b4 * b4)

public export
0 prfGohSubTickTriple :
  (let t1 = FinScBox.QuadraticExchange.pythGeneratorTriple FinScSpaceTime.Time.Horizon.gohBaseGenerator
       t4 = FinScBox.QuadraticExchange.powQuadraticTriple FinScSpaceTime.Time.Horizon.gohSubTicks t1
   in FinScBox.QuadraticExchange.isQuadraticTriple t1 &&
      FinScBox.QuadraticExchange.isQuadraticTriple t4 &&
      (FinScSpaceTime.Time.Horizon.gohSubTicks == 4) &&
      (FinScSpaceTime.Time.Horizon.gohBaseGenerator == 8)) = True
prfGohSubTickTriple = Refl

||| Universal symbolic polynomial check verifying Pythagorean generator closure `(m^2 - 1)^2 + (2m)^2 == (m^2 + 1)^2`
||| in `Z[m]` and exact exchange norm preservation `(a d + b u)^2 + (a u - b d)^2 == (a^2 + b^2)(d^2 + u^2)`
||| in `Z[a, b, d, u]`, paired with rounded integer mirror duality.
public export
checkExchangeQuadraticResonance : Bool
checkExchangeQuadraticResonance =
  let mP   = polyVar {n = 1} FZ
      aM   = mP * mP - fromInteger 1
      bM   = fromInteger 2 * mP
      rM   = mP * mP + fromInteger 1
      aP   = polyVar {n = 4} FZ
      bP   = polyVar {n = 4} (FS FZ)
      dP   = polyVar {n = 4} (FS (FS FZ))
      uP   = polyVar {n = 4} (FS (FS (FS FZ)))
      numD = aP * dP + bP * uP
      numU = aP * uP - bP * dP
      (a1, b1, u1) = exchangeQuadratic 8 8 0 24
      (a2, b2, u2) = exchangeQuadratic 8 0 8 (-24)
      q0 = 2 * (8 * 8) + 24 * 24
      q1 = 2 * (a1 * a1 + b1 * b1) + u1 * u1
  in (aM * aM + bM * bM == rM * rM) &&
     (numD * numD + numU * numU == (aP * aP + bP * bP) * (dP * dP + uP * uP)) &&
     (a1 + b1 == 8) && (q1 <= q0) &&
     (a2 == b1) && (b2 == a1) && (u2 == negate u1)

public export
0 prfExchangeQuadraticResonance : FinScSpaceTime.Dynamics.Evolution.checkExchangeQuadraticResonance = True
prfExchangeQuadraticResonance = Refl
