module FinScSpaceTime.Dynamics.Evolution

import FinScBox
import FinScSpaceTime.Time.Horizon
import FinScSpaceTime.Time.Stream
import public FinScSpaceTime.Geometry.Affine
import FinScSpaceTime.Geometry.GohSpread

%default total

--------------------------------------------------------------------------------
-- 1. EVOLUTION STATE & DERIVED QUADRANCE REDUCTIONS
--------------------------------------------------------------------------------

||| Orthogonal state channels keyed inside one nested `Box`:
||| - `PolChan`      : active antisymmetric flux + diagonal polarity
||| - `LoadChan`     : symmetric retarded 1-hop interaction load
||| - `ThrottleChan` : symmetric Bresenham accumulator
public export
data StateChannel = PolChan | LoadChan | ThrottleChan

public export
stateChannelRank : StateChannel -> Nat
stateChannelRank PolChan      = 0
stateChannelRank LoadChan     = 1
stateChannelRank ThrottleChan = 2

public export
Eq StateChannel where
  (==) = eqBy stateChannelRank

public export
Ord StateChannel where
  compare = compareBy stateChannelRank

public export
Show StateChannel where
  show PolChan      = "Pol"
  show LoadChan     = "Load"
  show ThrottleChan = "Thr"

||| Three-channel nested evolution state as one parent-child `Box`:
||| inherits `Eq`, `Ord`, `Show`, `Semigroup`, `Monoid`, `ZeroGroup`, and `MultisetAlgebra BoxInt`.
public export
EvolutionState : Type -> Type
EvolutionState k = Box (Box (Box BoxInt k) k) StateChannel

public export
polarityBox, loadBox, throttleBox : Ord k => EvolutionState k -> Box (Box BoxInt k) k
polarityBox = lookupBox PolChan
loadBox     = lookupBox LoadChan
throttleBox = lookupBox ThrottleChan

public export
mkEvolutionState : Ord k => (pol, load, thr : Box (Box BoxInt k) k) -> EvolutionState k
mkEvolutionState pol load thr = fromListBox [(PolChan, pol), (LoadChan, load), (ThrottleChan, thr)]

||| Sterling recognition predicate certifying canonical AVL, zero-pruning, and symmetry invariants across all 3 channels.
public export
isCanonicalEvolutionState : Ord k => EvolutionState k -> Bool
isCanonicalEvolutionState =
  allBox (\chan, m =>
            isCanonicalNestedBox m &&
            case chan of
              PolChan => isAntisymNested (offDiagNested m)
              _       => isSymNested m)

||| Total quadrance `2 * sum p(a)^2 + sum_{a < b} u_{ab}^2` computed from `quadranceOf pol`.
public export
stateQuadrance : Ord k => EvolutionState k -> BoxInt
stateQuadrance st =
  let (diagQ, offQ) = partitionDiagOffNested (quadranceOf (polarityBox st))
  in totalMassBox (diagNested diagQ) + tdiv2Box (totalMassBox (contractRNested offQ))

public export
statePolarityNet : Ord k => EvolutionState k -> BoxInt
statePolarityNet st = traceNested (polarityBox st)

public export
stateFluxNet : Ord k => EvolutionState k -> BoxInt
stateFluxNet st = totalMassBox (contractRNested (offDiagNested (polarityBox st)))

||| Total global signed sum `statePolarityNet st + stateFluxNet st` of an `EvolutionState k`.
public export
stateNetSum : Ord k => EvolutionState k -> BoxInt
stateNetSum st = statePolarityNet st + stateFluxNet st

public export
stateFluxAntisym : Ord k => EvolutionState k -> Bool
stateFluxAntisym st = isAntisymNested (offDiagNested (polarityBox st))

public export
stateLoadSym : Ord k => EvolutionState k -> Bool
stateLoadSym st = isSymNested (loadBox st)

public export
stateActiveWork : EvolutionState k -> Nat
stateActiveWork = foldBox (\_, chanBox, acc => acc + nestedNodeCount chanBox) 0

--------------------------------------------------------------------------------
-- 2. BALANCED ZERO-SUM EXCITATIONS & BOUND DIPOLES (ND OVER `Vect n`)
--------------------------------------------------------------------------------

public export
seedDipoleSites : Ord k => (pPos, pNeg : k) -> (amp : BoxInt) -> EvolutionState k
seedDipoleSites pPos pNeg amp =
  singletonBox PolChan (subM (singletonNestedBox pPos pPos amp) (singletonNestedBox pNeg pNeg amp))

||| Seeds an oscillating bound polarity dipole (`+amp` at `posVec`, `-amp` at `negVec`).
public export
seedBoundDipole : {n : Nat} -> Ord k => AxisBasis k -> (posVec, negVec : Space n) -> (amp : BoxInt) -> EvolutionState k
seedBoundDipole ax posVec negVec amp =
  seedDipoleSites (mkCoord ax posVec) (mkCoord ax negVec) amp

||| Balanced zero-sum 4-layer directed pulse propagating along `+X` with envelope along `transAxis`.
public export
seedDirectedPulse :
  {n : Nat} ->
  MonoidCoord k =>
  AxisBasis k ->
  (center : Space (S n)) ->
  (transAxis : Fin (S n)) ->
  (amp : BoxInt) ->
  EvolutionState k
seedDirectedPulse ax center@(x0 :: rest) transAxis amp =
  let t0        = indexSpace transAxis center
      baseTrans = ZeroZ :: rest
      halfA     = tdiv2Box amp
      mkTrans   = \t => mkCoord ax (replaceSpace transAxis t baseTrans)
      tEnv      = fromListBox
                    [ (mkTrans (t0 - 1), halfA), (mkTrans t0, amp)
                    , (mkTrans (t0 + 1), amp),   (mkTrans (t0 + 2), halfA)
                    ]
      e1        = mkCoord ax (the (Space 1) [x0 - 2])
      e2        = mkCoord ax (the (Space 1) [x0 - 1])
      e3        = mkCoord ax (the (Space 1) [x0])
      e4        = mkCoord ax (the (Space 1) [x0 + 1])
      e5        = mkCoord ax (the (Space 1) [x0 + 2])
      rowPol    = fromListMirroredNested negWeight
                  [ (e2, e2, MkBoxInt (-1))
                  , (e4, e4, MkBoxInt 1)
                  , (e1, e2, MkBoxInt (-2))
                  , (e2, e3, MkBoxInt (-2))
                  , (e3, e4, MkBoxInt 2)
                  , (e4, e5, MkBoxInt 2)
                  ]
  in singletonBox PolChan (shiftConvolveNested rowPol tEnv)

||| Seeds a balanced zero-sum antisymmetric directed-edge flux link `srcVec -> dstVec` with weight `u`.
public export
seedEdgeFlux : {n : Nat} -> Ord k => AxisBasis k -> (srcVec, dstVec : Space n) -> (u : BoxInt) -> EvolutionState k
seedEdgeFlux ax srcVec dstVec u =
  singletonBox PolChan (setMirroredEdge negWeight (mkCoord ax srcVec) (mkCoord ax dstVec) u BoxLeaf)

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

||| Universal parameter-free blind local evolution sweep with optional closed-horizon skip hook:
||| - `m = gohBaseGenerator` (`8`), `subTicks = gohSubTicks` (`4`, `2^2`)
||| - Retarded load propagated via `1 / (2D + 1)` simplex average (`stepRetardedLoadBox`)
||| - Mutual interior pacing `mutualBondLoad retLoad posA posB` vs `qLink = 2*(pA^2 + pB^2) + u^2`
||| - Uniform operator-algebraic axis emergence (`nextEmergentAxis`) closing via `isAxisAlgebraClosed`
export
stepDynamicsWithHook :
  {0 r : Type} ->
  GroupCoord k =>
  AxisBasis k ->
  (extraLoadSrc : Box (Box BoxInt k) k) ->
  (onClosedSkip : Configuration -> k -> k -> Box (Box BoxInt k) k -> r -> (Box (Box BoxInt k) k, r)) ->
  (EvolutionState k, r) ->
  (EvolutionState k, r, (Nat, Nat))
stepDynamicsWithHook ax extraLoadSrc onClosedSkip (st, aux0) =
  if isZero st && isZero extraLoadSrc
    then (st, aux0, (0, 0))
    else
      let pol0       = polarityBox st
          load0      = loadBox st
          thr0       = throttleBox st
          baseTriple = pythGeneratorTriple gohBaseGenerator
          fullTriple = powQuadraticTriple gohSubTicks baseTriple
          axesBox    = activeAxisAtomsOf ax pol0
          unitSt     = activeUnitAxesFromAtoms ax axesBox
          d2Vac         = twoKeyDiag vacKey0 vacKey1
          j2Vac         = twoKeySkew vacKey0 vacKey1
          nextDualSweep = if ax.allowEmergentAxes then nextEmergentAxis d2Vac j2Vac axesBox else Nothing
          isClosedSweep = ax.allowEmergentAxes && not (isZero axesBox) && isNothing nextDualSweep
          nextDipSweep  = if not ax.allowEmergentAxes || isClosedSweep then Nothing else nextEmergentAxis d2Vac BoxLeaf axesBox
          nextCommSweep = if not ax.allowEmergentAxes || isClosedSweep then Nothing else nextEmergentAxis BoxLeaf BoxLeaf axesBox
          retLoad    = stepRetardedLoadBox unitSt load0
          newLoad    = retLoad <+> activeQuadranceSource pol0 <+> extraLoadSrc
          initAcc    : (Box (Box BoxInt k) k, Box (Box BoxInt k) k, r, Nat, Nat)
          initAcc    = (pol0, thr0, aux0, 0, 0)
          getPol     : (Box (Box BoxInt k) k, Box (Box BoxInt k) k, r, Nat, Nat) -> Box (Box BoxInt k) k
          getPol (p, _, _, _, _) = p
      in case sweepCheckerboard ax axesBox getPol
                (\axKey, posA, posB, pA, pB, uOld, (polA, thrA, auxA, yA, sA) =>
                   let qLink = 2 * (pA * pA + pB * pB) + uOld * uOld
                       cost  = mutualBondLoad retLoad posA posB
                       bal   = lookupNestedBox posA posB thrA
                       (yCnt, sCnt, newBal) = paceStreamSteps gohSubTicks qLink cost bal
                       thr1  = if newBal /= bal then setMirroredEdge id posA posB newBal thrA else thrA
                       pol1  = if yCnt == 0
                                 then polA
                                 else let qt = if yCnt == gohSubTicks then fullTriple
                                               else if yCnt == 1 then baseTriple
                                               else powQuadraticTriple yCnt baseTriple
                                      in applyLinkExchangeTriple qt posA posB pA pB uOld polA
                       (pol2, aux1) =
                         if sCnt > 0 && ax.allowEmergentAxes
                           then let nextAxOpt = if pA /= pB
                                                  then (if not (boxIsZero uOld) then nextDualSweep else nextDipSweep)
                                                  else nextCommSweep
                                in case nextAxOpt of
                                     Just nextAx =>
                                       let stepOrtho = ax.axisStep nextAx
                                           qtSkip    = if sCnt == gohSubTicks then fullTriple
                                                       else if sCnt == 1 then baseTriple
                                                       else powQuadraticTriple sCnt baseTriple
                                           pol1a     = applyOrthoRedirect qtSkip posA stepOrtho pol1
                                       in (applyOrthoRedirect qtSkip posB stepOrtho pol1a, auxA)
                                     Nothing =>
                                       if isClosedSweep
                                         then onClosedSkip axKey posA posB pol1 auxA
                                         else (pol1, auxA)
                           else (pol1, auxA)
                   in (pol2, thr1, aux1, yA + yCnt, sA + sCnt))
                initAcc of
           (polF, thrF, auxF, yF, sF) => (mkEvolutionState polF newLoad thrF, auxF, (yF, sF))
  where
    collectAxisLinks : k -> Box (Box BoxInt k) k -> Box BoxInt k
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
      (posA, posB : k) ->
      (pA, pB, uOld : BoxInt) ->
      Box (Box BoxInt k) k ->
      Box (Box BoxInt k) k
    applyLinkExchangeTriple qt posA posB pA pB uOld pol =
      let (vA, vB, vU) = exchangeQuadraticTriple qt pA pB uOld
          w1           = if vA /= pA then setNestedBox posA posA vA pol else pol
          w2           = if vB /= pB then setNestedBox posB posB vB w1  else w1
      in if vU /= uOld then setMirroredEdge negWeight posA posB vU w2 else w2

    applyOrthoRedirect :
      QuadraticTriple ->
      (pos, stepOrtho : k) ->
      Box (Box BoxInt k) k ->
      Box (Box BoxInt k) k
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
      (stepDir : k) ->
      (linksBox : Box BoxInt k) ->
      (getPol : acc -> Box (Box BoxInt k) k) ->
      (onLink : k -> k -> BoxInt -> BoxInt -> BoxInt -> acc -> acc) ->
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
      AxisBasis k ->
      Box BoxInt (RecBox BoxInt) ->
      (getPol : acc -> Box (Box BoxInt k) k) ->
      (onLink : RecBox BoxInt -> k -> k -> BoxInt -> BoxInt -> BoxInt -> acc -> acc) ->
      acc ->
      acc
    sweepCheckerboard ax axesBox getPol onLink acc0 =
      foldBox (\axKey, _, acc =>
                 let stepDir              = ax.axisStep axKey
                     isOddFn              = ax.isOddAxis axKey
                     links                = collectAxisLinks stepDir (getPol acc)
                     (oddLinks, evenLinks) = partitionBox isOddFn links
                     accE                 = sweepAxisPass stepDir evenLinks getPol (onLink axKey) acc
                 in sweepAxisPass stepDir oddLinks getPol (onLink axKey) accE)
              acc0
              axesBox

||| Evaluates one blind universal evolution step.
export
stepDynamics : GroupCoord k => AxisBasis k -> EvolutionState k -> (EvolutionState k, (Nat, Nat))
stepDynamics ax st =
  let (st1, _, ys) = stepDynamicsWithHook ax BoxLeaf (\_, _, _, p, u => (p, u)) (st, ())
  in (st1, ys)

||| Evaluates `steps` consecutive blind universal evolution sweeps over `EvolutionState k`.
export
stepDynamicsSteps : GroupCoord k => AxisBasis k -> Nat -> EvolutionState k -> EvolutionState k
stepDynamicsSteps ax steps = iterateN steps (fst . stepDynamics ax)

||| Single streaming step over `EvolutionState k` charging `GohBound` only on `StreamYield`.
export
stepDynamicsStream :
  GroupCoord k =>
  AxisBasis k ->
  EvolutionState k ->
  (StreamStep (EvolutionState k), Nat, Nat)
stepDynamicsStream ax st =
  let (st1, (yStep, sStep)) = stepDynamics ax st
  in if yStep == 0
       then if sStep == 0
              then (StreamDone, 0, 0)
              else (StreamSkip, 0, sStep)
       else (StreamYield st1, yStep, sStep)

||| Injects any peeled `Configuration` relic key `k` (directed edge `mkEdgeKey a b` or site key `s`)
||| directly over `AxisBasis k` with flux weight `amp` — preserving negative coordinates and 3D/ND axes.
public export
injectRelicBond : GroupCoord k => AxisBasis k -> EvolutionState k -> Configuration -> BoxInt -> EvolutionState k
injectRelicBond ax u k amp =
  let (posA, posB) =
        case unpackEdgeKey k of
          Just (a, b) => (ax.fromSiteRecBox a, ax.fromSiteRecBox b)
          Nothing     =>
            let s = ax.fromSiteRecBox (projectToSiteRecBox k)
            in (s, combine s (ax.axisStep (axisAtom 0)))
  in u <+> singletonBox PolChan (setMirroredEdge negWeight posA posB amp BoxLeaf)

||| Coupled two-multiset boundary flow under the universal dynamics law:
||| external reservoir `eSrc : Configuration` peels 1 bond quantum (`qAmp`, quadrance `qAmp^2`) per tick
||| into `u : EvolutionState k` via `viewAsAntiBox eSrc`, decoupling into closed evolution once `eSrc == []`.
export
stepCoupledSourceFlow :
  GroupCoord k =>
  AxisBasis k ->
  (qAmp : BoxInt) ->
  (EvolutionState k, Configuration) ->
  (StreamStep (EvolutionState k, Configuration), Nat, Nat)
stepCoupledSourceFlow ax qAmp (u, eSrc) =
  let (uIn, nextSrc) =
        case viewAsAntiBox eSrc of
          EmptyVacuum       => (u, emptyRecBox)
          PopBlackBox k rst => (injectRelicBond ax u k qAmp, rst)
          PopRedBox   k rst => (injectRelicBond ax u k (negate qAmp), rst)
      (uNext, (yStep, sStep)) = stepDynamics ax uIn
  in if yStep == 0 && sStep == 0 && nextSrc == emptyRecBox
       then (StreamDone, 0, 0)
       else (StreamYield (uNext, nextSrc), max 1 yStep, sStep)

||| Active bidirectional coupling of two evolving `EvolutionState k` universes `(uA, uB)`
||| across any `seam : Box (Box BoxInt k) k` boundary mask (`maskByNestedBox`, zero global oracle).
export
stepCoupledUniversePair :
  GroupCoord k =>
  AxisBasis k ->
  (seam : Box (Box BoxInt k) k) ->
  (qAmp : BoxInt) ->
  (EvolutionState k, EvolutionState k) ->
  (StreamStep (EvolutionState k, EvolutionState k), Nat, Nat)
stepCoupledUniversePair ax seam qAmp (uA, uB) =
  let clampQ   = \w =>
        if w >= qAmp then qAmp
        else if w <= negate qAmp then negate qAmp
        else tdiv2Box w
      deltaPol = mapPruneNestedBox clampQ
                   (maskByNestedBox (subM (polarityBox uA) (polarityBox uB)) seam)
      deltaSt  = singletonBox PolChan deltaPol
      (nA, (yA, sA)) = stepDynamics ax (subM uA deltaSt)
      (nB, (yB, sB)) = stepDynamics ax (uB <+> deltaSt)
  in if yA + yB == 0 && sA + sB == 0
       then (StreamDone, 0, 0)
       else (StreamYield (nA, nB), max 1 (yA + yB), sA + sB)

--------------------------------------------------------------------------------
-- 4. COMPILE-TIME QTT 0 ALGEBRAIC INVARIANTS
--------------------------------------------------------------------------------

public export
0 prfBoundDipoleZeroNet :
  FinScSpaceTime.Dynamics.Evolution.statePolarityNet
    (FinScSpaceTime.Dynamics.Evolution.seedBoundDipole (FinScSpaceTime.Geometry.Affine.spaceBasis {n = 2}) [0, 0] [0, 1] 10) = 0
prfBoundDipoleZeroNet = Refl

public export
0 prfQuadranceBoxTotalMass :
  (let dp = FinScSpaceTime.Dynamics.Evolution.seedBoundDipole (FinScSpaceTime.Geometry.Affine.spaceBasis {n = 2}) [0, 0] [0, 1] 10
       qM = FinScSpaceTime.Geometry.Affine.quadranceOf (FinScSpaceTime.Dynamics.Evolution.polarityBox dp)
   in (FinScBox.Box.totalMassBox (FinScBox.NestedBox.contractRNested qM) == MkBoxInt 400) &&
      (FinScSpaceTime.Dynamics.Evolution.stateQuadrance dp == 400)) = True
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

public export
0 prfExchangeQuadraticResonance :
  (let (a1, b1, u1) = FinScBox.QuadraticExchange.exchangeQuadratic 8 8 0 24
       (a2, b2, u2) = FinScBox.QuadraticExchange.exchangeQuadratic 8 0 8 (-24)
       q0 = 2 * (8 * 8) + 24 * 24
       q1 = 2 * (a1 * a1 + b1 * b1) + u1 * u1
   in (a1 + b1 == 8) && (q1 <= q0) &&
      (a2 == b1) && (b2 == a1) && (u2 == negate u1)) = True
prfExchangeQuadraticResonance = Refl
