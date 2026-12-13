module FinScSpaceTime.Dynamics.Evolution

import FinScBox
import FinScSpaceTime.Time.Horizon
import FinScSpaceTime.Time.Stream
import public FinScSpaceTime.Geometry.Affine

%default total

--------------------------------------------------------------------------------
-- 1. DYNAMICS PARAMETERS, EVOLUTION STATE & DERIVED QUADRANCE REDUCTIONS
--------------------------------------------------------------------------------

public export
data StepMode
  = ModeLinear
  | ModeFactor Nat Nat
  | ModeNucleate Nat Nat

public export
Eq StepMode where
  ModeLinear         == ModeLinear         = True
  (ModeFactor a b)   == (ModeFactor c d)   = a == c && b == d
  (ModeNucleate a b) == (ModeNucleate c d) = a == c && b == d
  _                  == _                  = False

public export
Show StepMode where
  show ModeLinear         = "ModeLinear"
  show (ModeFactor a b)   = "ModeFactor(" ++ show a ++ ", " ++ show b ++ ")"
  show (ModeNucleate a b) = "ModeNucleate(" ++ show a ++ ", " ++ show b ++ ")"

||| Parameter bundle governing local quadratic exchange, 1-hop load propagation, and Bresenham throttling:
||| - `dpMode`       : `ModeLinear` (`dpLagDiv = 0`) or `ModeFactor outerPasses innerTicks`
||| - `dpGenM0`      : Base Pythagorean generator `m_0 >= 2` (canonical `7` -> `(48, 14, 50)`)
||| - `dpLagDiv`     : Interaction-load threshold divisor (`<= 0` disables load accumulation)
||| - `dpLoadCutDiv` : Causal load truncation divisor relative to `dpLagDiv` (canonical `16`)
||| - `dpDecayNum`   : 1-hop retarded load retention numerator (canonical `7`)
||| - `dpDecayDen`   : 1-hop retarded load retention denominator (canonical `32`)
||| - `dpLinkCoup`   : Off-diagonal link-quadrance load coupling weight (canonical `1`)
public export
record DynamicsParams where
  constructor MkDynamicsParams
  dpMode       : StepMode
  dpGenM0      : BoxInt
  dpLagDiv     : BoxInt
  dpLoadCutDiv : BoxInt
  dpDecayNum   : BoxInt
  dpDecayDen   : BoxInt
  dpLinkCoup   : BoxInt

public export
Eq DynamicsParams where
  a == b =
    a.dpMode == b.dpMode &&
    a.dpGenM0 == b.dpGenM0 &&
    a.dpLagDiv == b.dpLagDiv &&
    a.dpLoadCutDiv == b.dpLoadCutDiv &&
    a.dpDecayNum == b.dpDecayNum &&
    a.dpDecayDen == b.dpDecayDen &&
    a.dpLinkCoup == b.dpLinkCoup

public export
Show DynamicsParams where
  show p =
    "DynamicsParams(mode=" ++ show p.dpMode ++
    ", m0=" ++ show p.dpGenM0 ++
    ", lagDiv=" ++ show p.dpLagDiv ++
    ", cutDiv=" ++ show p.dpLoadCutDiv ++
    ", decay=" ++ show p.dpDecayNum ++ "/" ++ show p.dpDecayDen ++
    ", coup=" ++ show p.dpLinkCoup ++ ")"

||| Sterling recognition predicate certifying non-degenerate Pythagorean generator `dpGenM0 >= 2`,
||| positive cutoff/decay denominators (`dpLoadCutDiv > 0`, `0 <= dpDecayNum <= dpDecayDen`, `dpDecayDen > 0`),
||| non-negative link coupling (`dpLinkCoup >= 0`), and positive pass counts on `ModeFactor`.
public export
isValidDynamicsParams : DynamicsParams -> Bool
isValidDynamicsParams p =
  p.dpGenM0 >= 2 &&
  p.dpLoadCutDiv > 0 &&
  p.dpDecayDen > 0 &&
  p.dpDecayNum >= 0 &&
  p.dpDecayNum <= p.dpDecayDen &&
  p.dpLinkCoup >= 0 &&
  (case p.dpMode of
     ModeLinear               => True
     ModeFactor   (S _) (S _) => True
     ModeNucleate (S _) (S _) => True
     _                        => False)

public export
canonDynamicsParams : StepMode -> DynamicsParams
canonDynamicsParams ModeLinear =
  MkDynamicsParams ModeLinear 7 0 16 7 32 0
canonDynamicsParams mode =
  MkDynamicsParams mode 7 6000000 16 7 32 1

||| Blind local evolution state over any discrete coordinate basis `k` using nested `Box`es:
||| - `polarityBox` : diagonal site polarity + antisymmetric edge flux (`M[b][a] = -M[a][b]`)
||| - `loadBox`     : causal 1-hop retarded interaction load (`M[b][a] = +M[a][b]`) propagating at `c = 1`
||| - `throttleBox` : sparse integer Bresenham pacing accumulator (`M[b][a] = +M[a][b]`, pruned at `0`)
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
-- 4. BALANCED ZERO-SUM EXCITATIONS & BOUND DIPOLES (ND OVER `Vect n`)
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
-- 5. CAUSAL 1-HOP INTERACTION LOAD & ENDOGENOUS BRESENHAM THROTTLING
--------------------------------------------------------------------------------

||| Causal 1-hop symmetric quadrance nested `Box` source derived directly from `qM = quadranceOf pol`.
public export
activeQuadranceSource :
  Ord k =>
  Bool ->
  (linkCoup : BoxInt) ->
  (pol : Box (Box BoxInt k) k) ->
  Box (Box BoxInt k) k
activeQuadranceSource False _        _   = BoxLeaf
activeQuadranceSource True  linkCoup pol =
  let (diagQ, fluxSq) = partitionDiagOffNested (quadranceOf pol)
      incU2           = scaleDivPruneBox 2 1 (contractRNested fluxSq)
      siteSrc         = diagQ <+> diagEmbedNested incU2
      linkSrc         = if linkCoup <= 0 then BoxLeaf else scaleM linkCoup fluxSq
  in siteSrc <+> linkSrc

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

export
stepCausalLoadBox :
  Ord k =>
  MonoidCoord k =>
  (unitSt : Box BoxInt k) ->
  (lagDiv, loadCutDiv, decayNum, decayDen : BoxInt) ->
  (actSrcM : Box (Box BoxInt k) k) ->
  (oldLoad : Box (Box BoxInt k) k) ->
  Box (Box BoxInt k) k
stepCausalLoadBox unitSt lagDiv loadCutDiv decayNum decayDen actSrcM oldLoad =
  if lagDiv <= 0
    then BoxLeaf
    else
      let rawMin  = tdivPosBox lagDiv loadCutDiv
          minCut  = if rawMin < 1 then 1 else rawMin
          nbrs    : BoxInt
          nbrs    = cast (boxNonZeroCount unitSt)
          effNum  = if nbrs > 0 then 4 * decayNum else decayNum
          effDen  = if nbrs > 0 then nbrs * decayDen else decayDen
          decayed = if isZero oldLoad || effDen <= 0 || boxIsZero effNum
                      then BoxLeaf
                      else mulDivPruneNested effNum effDen minCut
                             (shiftConvolveNested oldLoad unitSt)
      in decayed <+> pruneMinNested minCut actSrcM

||| Local 1-hop axis atoms incident to `pos` in `pol` (strictly local, zero global scan).
public export
incidentAxisAtoms : Ord k => AxisBasis k -> k -> Box (Box BoxInt k) k -> Box BoxInt (RecBox BoxInt)
incidentAxisAtoms ax pos pol =
  supportBox $
    siteAxisAtoms (ax.toSiteRecBox pos) <+>
    foldMapBox (\nbr, _ => siteAxisAtoms (ax.toSiteRecBox nbr)) (lookupBox pos pol)

||| Smallest positive axis atom `axisAtom d` (`d : Nat`) absent from `axes` (total by pigeonhole bound).
public export
firstMissingAxis : Box BoxInt (RecBox BoxInt) -> RecBox BoxInt
firstMissingAxis axes = go (boxNonZeroCount axes) 0
  where
    go : Nat -> Nat -> RecBox BoxInt
    go Z     d = axisAtom d
    go (S k) d =
      let axD = axisAtom d
      in if boxIsZero (lookupBox axD axes) then axD else go k (S d)

||| Blind local `StreamSkip`/`StreamYield` evolution stepper parameterized by `(outerPasses, innerTicks)`.
export
stepDynamicsCore :
  GroupCoord k =>
  AxisBasis k ->
  (nucleate : Bool) ->
  (outerPasses, innerTicks : Nat) ->
  (lagDiv, loadCutDiv, decayNum, decayDen, linkCoup, m0 : BoxInt) ->
  EvolutionState k ->
  (EvolutionState k, (Nat, Nat))
stepDynamicsCore ax nucleate outerPasses innerTicks lagDiv loadCutDiv decayNum decayDen linkCoup m0 st =
  if isZero st
    then (st, (0, 0))
    else
      let pol0       = polarityBox st
          load0      = loadBox st
          thr0       = throttleBox st
          kInt       = max 1 (cast (outerPasses * innerTicks))
          mSub       = if lagDiv > 0 then kInt * m0 else m0
          baseTriple = pythGeneratorTriple mSub
          fullTriple = powQuadraticTriple innerTicks baseTriple
          paceBudget = if lagDiv > 0 && m0 > 0 then m0 * lagDiv else 0
          axesBox    = activeAxisAtomsOf ax pol0
          unitSt     = activeUnitAxesFromAtoms ax axesBox
          actSrc0    = activeQuadranceSource (lagDiv > 0) linkCoup pol0
          newLoad    = stepCausalLoadBox unitSt lagDiv loadCutDiv decayNum decayDen actSrc0 load0
          onePass    : (Box (Box BoxInt k) k, Box (Box BoxInt k) k, Nat, Nat) ->
                       (Box (Box BoxInt k) k, Box (Box BoxInt k) k, Nat, Nat)
          onePass =
            sweepCheckerboard ax axesBox (\(polA, _, _, _) => polA)
              (\axKey, posA, posB, pA, pB, uOld, (polA, thrA, yA, sA) =>
                 let rawC  = if lagDiv <= 0 then 0 else linkLoadSum newLoad posA posB
                     cost  = if rawC < lagDiv then 0 else rawC
                     bal   = lookupNestedBox posA posB thrA
                     (yCnt, sCnt, newBal) = paceStreamSteps innerTicks paceBudget cost bal
                     thr1  = if newBal /= bal then setMirroredEdge id posA posB newBal thrA else thrA
                     pol1  = if yCnt == 0
                               then if nucleate && ax.allowEmergentAxes && sCnt > 0
                                      then let localAxes = setBox axKey (MkBoxInt 1)
                                                             (incidentAxisAtoms ax posA pol0 <+> incidentAxisAtoms ax posB pol0)
                                               stepOrtho = ax.axisStep (firstMissingAxis localAxes)
                                               qtSkip    = if sCnt == innerTicks then fullTriple
                                                           else if sCnt == 1 then baseTriple
                                                           else powQuadraticTriple sCnt baseTriple
                                               polA1     = applyOrthoRedirect qtSkip posA stepOrtho polA
                                           in applyOrthoRedirect qtSkip posB stepOrtho polA1
                                      else polA
                               else let qt = if yCnt == innerTicks then fullTriple
                                             else if yCnt == 1 then baseTriple
                                             else powQuadraticTriple yCnt baseTriple
                                    in applyLinkExchangeTriple qt posA posB pA pB uOld polA
                 in (pol1, thr1, yA + yCnt, sA + sCnt))
      in case iterateN outerPasses onePass (pol0, thr0, 0, 0) of
           (polF, thrF, yF, sF) => (mkEvolutionState polF newLoad thrF, (yF, sF))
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
      let res = exchangeQuadraticTriple qt pA pB uOld
          w1  = if res.valA /= pA then setNestedBox posA posA res.valA pol else pol
          w2  = if res.valB /= pB then setNestedBox posB posB res.valB w1  else w1
      in if res.valU /= uOld then setMirroredEdge negWeight posA posB res.valU w2 else w2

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

||| Evaluates one blind evolution step under explicit `DynamicsParams`.
export
stepDynamicsWith :
  GroupCoord k =>
  AxisBasis k ->
  DynamicsParams ->
  EvolutionState k ->
  (EvolutionState k, (Nat, Nat))
stepDynamicsWith ax p st =
  case p.dpMode of
    ModeLinear         => stepDynamicsCore ax False 1  1  0          p.dpLoadCutDiv p.dpDecayNum p.dpDecayDen 0            p.dpGenM0 st
    ModeFactor   oP iT => stepDynamicsCore ax False oP iT p.dpLagDiv p.dpLoadCutDiv p.dpDecayNum p.dpDecayDen p.dpLinkCoup p.dpGenM0 st
    ModeNucleate oP iT => stepDynamicsCore ax True  oP iT p.dpLagDiv p.dpLoadCutDiv p.dpDecayNum p.dpDecayDen p.dpLinkCoup p.dpGenM0 st

||| Evaluates `steps` consecutive blind evolution sweeps over `EvolutionState k`.
export
stepDynamicsStepsWith :
  GroupCoord k =>
  AxisBasis k ->
  Nat ->
  DynamicsParams ->
  EvolutionState k ->
  EvolutionState k
stepDynamicsStepsWith ax steps p = iterateN steps (fst . stepDynamicsWith ax p)

||| Single streaming step over `EvolutionState k` charging `GohBound` only on `StreamYield`.
export
stepDynamicsStreamWith :
  GroupCoord k =>
  AxisBasis k ->
  DynamicsParams ->
  EvolutionState k ->
  (StreamStep (EvolutionState k), Nat, Nat)
stepDynamicsStreamWith ax params st =
  let (st1, (yStep, sStep)) = stepDynamicsWith ax params st
  in if yStep == 0
       then if sStep == 0
              then (StreamDone, 0, 0)
              else (StreamSkip, 0, sStep)
       else (StreamYield st1, yStep, sStep)

||| Injects any peeled `Configuration` relic key `k` (directed edge `mkEdgeKey a b` or site key `s`)
||| directly over `AxisBasis k` with flux weight `amp` — preserving negative coordinates and 3D/ND axes
||| with zero `(Nat, Nat, Nat)` tuple conversion.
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

||| Coupled two-multiset boundary flow parameterized by `DynamicsParams`:
||| external reservoir `eSrc : Configuration` peels 1 bond quantum (`qAmp`, quadrance `qAmp^2`) per tick
||| into `u : EvolutionState k` via `viewAsAntiBox eSrc`, decoupling into closed evolution once `eSrc == []`.
export
stepCoupledSourceFlow :
  GroupCoord k =>
  AxisBasis k ->
  DynamicsParams ->
  (qAmp : BoxInt) ->
  (EvolutionState k, Configuration) ->
  (StreamStep (EvolutionState k, Configuration), Nat, Nat)
stepCoupledSourceFlow ax params qAmp (u, eSrc) =
  let (uIn, nextSrc) =
        case viewAsAntiBox eSrc of
          EmptyVacuum       => (u, emptyRecBox)
          PopBlackBox k rst => (injectRelicBond ax u k qAmp, rst)
          PopRedBox   k rst => (injectRelicBond ax u k (negate qAmp), rst)
      (uNext, (yStep, sStep)) = stepDynamicsWith ax params uIn
  in if yStep == 0 && sStep == 0 && nextSrc == emptyRecBox
       then (StreamDone, 0, 0)
       else (StreamYield (uNext, nextSrc), max 1 yStep, sStep)

||| Active bidirectional coupling of two evolving `EvolutionState k` universes `(uA, uB)` under `DynamicsParams`
||| across any `seam : Box (Box BoxInt k) k` boundary mask (`maskByNestedBox`, zero global oracle).
export
stepCoupledUniversePair :
  GroupCoord k =>
  AxisBasis k ->
  DynamicsParams ->
  (seam : Box (Box BoxInt k) k) ->
  (qAmp : BoxInt) ->
  (EvolutionState k, EvolutionState k) ->
  (StreamStep (EvolutionState k, EvolutionState k), Nat, Nat)
stepCoupledUniversePair ax params seam qAmp (uA, uB) =
  let clampQ   = \w =>
        if w >= qAmp then qAmp
        else if w <= negate qAmp then negate qAmp
        else tdiv2Box w
      deltaPol = mapPruneNestedBox clampQ
                   (maskByNestedBox (subM (polarityBox uA) (polarityBox uB)) seam)
      deltaSt  = singletonBox PolChan deltaPol
      (nA, (yA, sA)) = stepDynamicsWith ax params (subM uA deltaSt)
      (nB, (yB, sB)) = stepDynamicsWith ax params (uB <+> deltaSt)
  in if yA + yB == 0 && sA + sB == 0
       then (StreamDone, 0, 0)
       else (StreamYield (nA, nB), max 1 (yA + yB), sA + sB)

--------------------------------------------------------------------------------
-- 6. COMPILE-TIME QTT 0 ALGEBRAIC INVARIANTS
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
  (let r  = FinScBox.QuadraticExchange.exchangeQuadratic 7 0 0 50
       a1 = r.valA
       b1 = r.valB
       u1 = r.valU
   in (a1 == (-7)) && (b1 == 7) && (u1 == 48) &&
      (a1 + b1 == 0) &&
      (2 * (a1 * a1 + b1 * b1) + u1 * u1 == 2500)) = True
prfBondFluxCausesDipoleSplit = Refl

public export
0 prfExchangeQuadraticParam7 :
  (let r  = FinScBox.QuadraticExchange.exchangeQuadratic 7 100 (-43) 80
       a1 = r.valA
       b1 = r.valB
       u1 = r.valU
       q0 = 2 * (100 * 100 + (-43) * (-43)) + 80 * 80
       q1 = 2 * (a1 * a1 + b1 * b1) + u1 * u1
   in (a1 + b1 == 57) && (q1 <= q0)) = True
prfExchangeQuadraticParam7 = Refl

public export
0 prfExchangeQuadraticResonance :
  (let r1 = FinScBox.QuadraticExchange.exchangeQuadratic 7 7 0 24
       r2 = FinScBox.QuadraticExchange.exchangeQuadratic 7 0 7 (-24)
       a1 = r1.valA
       b1 = r1.valB
       u1 = r1.valU
       q0 = 2 * (7 * 7) + 24 * 24
       q1 = 2 * (a1 * a1 + b1 * b1) + u1 * u1
   in (a1 + b1 == 7) && (q1 <= q0) &&
      (r2.valA == r1.valB) && (r2.valB == r1.valA) && (r2.valU == negate u1)) = True
prfExchangeQuadraticResonance = Refl
