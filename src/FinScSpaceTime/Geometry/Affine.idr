module FinScSpaceTime.Geometry.Affine

import FinScBox

%default total

--------------------------------------------------------------------------------
-- 1. TIMELESS CONFIGURATION, EMERGENT AXIS ATOMS & DIRECTED EDGE KEYS
--------------------------------------------------------------------------------

||| Timeless snapshot of a spatial multiset configuration (`(RecBox BoxInt)`).
public export
Configuration : Type
Configuration = (RecBox BoxInt)

||| Canonical positive scalar axis atom `{ [] : i + 1 }` (`0 -> X`, `1 -> Y`, `2 -> Z`, ...).
public export
axisAtom : Nat -> RecBox BoxInt
axisAtom i = scalarKeyRecBox (cast (S i))

||| If `k` is a positive scalar axis atom `{ [] : i }` (`i >= 1`), returns `Just i`.
public export
axisAtomIndex : (RecBox BoxInt) -> Maybe Nat
axisAtomIndex m = do
  w <- extractScalarKeyRecBox m
  if w > 0 then Just (boxToNat w) else Nothing

public export
atomToFin : {n : Nat} -> (RecBox BoxInt) -> Maybe (Fin n)
atomToFin k =
  case axisAtomIndex k of
    Just i  => natToFin (minus i 1) n
    Nothing => Nothing

||| True iff `k` is an emergent positive scalar axis atom `{ [] : i }` (`i >= 1`).
public export
isAxisAtom : (RecBox BoxInt) -> Bool
isAxisAtom k =
  case axisAtomIndex k of
    Just _  => True
    Nothing => False

||| True iff every key in `m` is an emergent spatial axis atom `{ [] : i }` (`i >= 1`, including `[]` at the origin).
public export
isSiteKey : (RecBox BoxInt) -> Bool
isSiteKey = allRecBox (\k, _ => isAxisAtom k)

||| Projects any `Configuration` onto its spatial axis-atom components (`isSiteKey`-preserving, signed, ND).
public export
projectToSiteRecBox : Configuration -> Configuration
projectToSiteRecBox = filterRecBox isAxisAtom

||| Pure directed-edge key `{ wrapRecBox posA : +1, wrapRecBox posB : -1 }` inside `(RecBox BoxInt)`
||| (annihilating to `[]` via `[] = +[] - []` when `posA == posB`).
public export
mkEdgeKey : (posA, posB : (RecBox BoxInt)) -> RecBox BoxInt
mkEdgeKey posA posB = balancedDipoleRecBox (wrapRecBox posA) (wrapRecBox posB)

||| Decoder for pure directed-edge keys `mkEdgeKey posA posB` in O(1) outer dispatch.
public export
unpackEdgeKey : (RecBox BoxInt) -> Maybe ((RecBox BoxInt), (RecBox BoxInt))
unpackEdgeKey m = do
  (a, d) <- extractSignedPair (MkBoxInt 1) (MkBoxInt (-1)) (MkBoxInt 1) (MkBoxInt 1) m
  if isSiteKey a && isSiteKey d && a /= d then Just (a, d) else Nothing

--------------------------------------------------------------------------------
-- 1B. TWO-KEY HEREDITARY COMMUTATOR CLOSURE (`([], [[]])`, 2^2 - 1 = 3 AXES)
--------------------------------------------------------------------------------

public export
commKey0 : Configuration
commKey0 = emptyRecBox

public export
commKey1 : Configuration
commKey1 = wrapRecBox emptyRecBox

public export
twoKeyId, twoKeyDiag, twoKeySwap, twoKeySkew : Ord k => k -> k -> Box (Box BoxInt k) k
twoKeyId   k0 k1 = singletonNestedBox k0 k0 (MkBoxInt 1) <+> singletonNestedBox k1 k1 (MkBoxInt 1)
twoKeyDiag k0 k1 = singletonNestedBox k0 k0 (MkBoxInt 1) <+> singletonNestedBox k1 k1 (MkBoxInt (-1))
twoKeySwap k0 k1 = setMirroredEdge id        k0 k1 (MkBoxInt 1)    BoxLeaf
twoKeySkew k0 k1 = setMirroredEdge negWeight k0 k1 (MkBoxInt (-1)) BoxLeaf

||| Exact half-commutator `tdiv2Box ([A, B])` over any nested `Box` operator space.
public export
halfCommutatorNested : Ord k => Box (Box BoxInt k) k -> Box (Box BoxInt k) k -> Box (Box BoxInt k) k
halfCommutatorNested a b =
  mapPruneNestedBox tdiv2Box (subM (composeNested a b) (composeNested b a))

public export
commId4, commGenX, commGenY, commGenZ :
  Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2)
commId4  = kroneckerNested (twoKeyId FZ (FS FZ)) (twoKeyId FZ (FS FZ))
commGenX = kroneckerNested (negM (twoKeySkew FZ (FS FZ))) (twoKeyDiag FZ (FS FZ))
commGenY = kroneckerNested (twoKeyId FZ (FS FZ)) (twoKeySkew FZ (FS FZ))
commGenZ = kroneckerNested (twoKeySkew FZ (FS FZ)) (twoKeySwap FZ (FS FZ))

public export
axisToCommGen :
  Configuration ->
  Maybe (Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2))
axisToCommGen k =
  if k == axisAtom 0 then Just commGenX
  else if k == axisAtom 1 then Just commGenY
  else if k == axisAtom 2 then Just commGenZ
  else Nothing

public export
commGenToAxis :
  Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2) ->
  Maybe Configuration
commGenToAxis g =
  if g == commGenX || g == negM commGenX then Just (axisAtom 0)
  else if g == commGenY || g == negM commGenY then Just (axisAtom 1)
  else if g == commGenZ || g == negM commGenZ then Just (axisAtom 2)
  else Nothing

||| Computes the next orthogonal generator axis via live `composeNested` commutators over the 2-key basis.
||| Returns `Nothing` once all `2^2 - 1 = 3` spatial generators `{X, Y, Z}` are closed.
public export
nextCommutatorAxis : (hasDualSector : Bool) -> Box BoxInt Configuration -> Maybe Configuration
nextCommutatorAxis hasDualSector activeAxes =
  let gens : List (Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2))
      gens = foldBox (\axK, _, acc => maybe acc (Prelude.(::) `flip` acc) (axisToCommGen axK)) Prelude.Nil activeAxes
  in case gens of
       []   => Nothing
       [g0] =>
         if not hasDualSector
           then Nothing
           else if halfCommutatorNested (twoKeySkew commKey0 commKey1) (twoKeyDiag commKey0 commKey1) ==
                   twoKeySwap commKey0 commKey1
                  then if g0 == commGenX then Just (axisAtom 1) else Just (axisAtom 0)
                  else Nothing
       _    => firstMissingFromComm gens
  where
    firstMissingFromComm :
      List (Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2)) ->
      Maybe Configuration
    firstMissingFromComm []        = Nothing
    firstMissingFromComm (g :: gs) =
      case findMissingPair g gs of
        Just axNew => Just axNew
        Nothing    => firstMissingFromComm gs
      where
        findMissingPair :
          Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2) ->
          List (Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2)) ->
          Maybe Configuration
        findMissingPair _ []        = Nothing
        findMissingPair a (b :: bs) =
          case commGenToAxis (halfCommutatorNested a b) of
            Just axNew =>
              if boxIsZero (lookupBox axNew activeAxes)
                then Just axNew
                else findMissingPair a bs
            Nothing => findMissingPair a bs

--------------------------------------------------------------------------------
-- 2. SPARSE COORDINATE BASES (`Space n` & `(RecBox BoxInt)`)
--------------------------------------------------------------------------------

||| Pure multiset spatial basis shared across `GroupCoord k` coordinates (`Space n` and `(RecBox BoxInt)`).
public export
record AxisBasis (k : Type) where
  constructor MkAxisBasis
  baseAxes          : Box BoxInt (RecBox BoxInt)
  allowEmergentAxes : Bool
  axisStep          : (RecBox BoxInt) -> k
  isOddAxis         : (RecBox BoxInt) -> k -> Bool
  toSiteRecBox        : k -> RecBox BoxInt
  fromSiteRecBox      : (RecBox BoxInt) -> k
  unitAxes          : Box BoxInt k

public export
mkRecBoxCoord : {n : Nat} -> Space n -> Configuration
mkRecBoxCoord =
  foldSpaceWithFin (\i, c, acc => acc <+> scaleM (signedToBoxInt c) (wrapRecBox (axisAtom (finToNat i)))) emptyRecBox

public export
coordAlong : AxisBasis k -> (RecBox BoxInt) -> k -> BoxInt
coordAlong ax axKey pos = lookupRecBox axKey (ax.toSiteRecBox pos)

public export
mkCoord : {n : Nat} -> AxisBasis k -> Space n -> k
mkCoord ax = ax.fromSiteRecBox . mkRecBoxCoord

public export
siteAxisAtoms : (RecBox BoxInt) -> Box BoxInt (RecBox BoxInt)
siteAxisAtoms = foldRecBox (\k, _, acc => if isAxisAtom k then setBox k (MkBoxInt 1) acc else acc) BoxLeaf

||| Unions `ax.baseAxes` with all emergent positive axis atoms `{ [] : i }` present in `pol`.
public export
activeAxisAtomsOf : AxisBasis k -> Box (Box BoxInt k) k -> Box BoxInt (RecBox BoxInt)
activeAxisAtomsOf ax pol =
  if not ax.allowEmergentAxes
    then ax.baseAxes
    else supportBox (ax.baseAxes <+>
                     foldMapNestedBox (\a, b, _ => siteAxisAtoms (ax.toSiteRecBox a) <+> siteAxisAtoms (ax.toSiteRecBox b)) pol)

public export
activeUnitAxesFromAtoms : GroupCoord k => AxisBasis k -> Box BoxInt (RecBox BoxInt) -> Box BoxInt k
activeUnitAxesFromAtoms ax atoms =
  if not ax.allowEmergentAxes || atoms == ax.baseAxes
    then ax.unitAxes
    else unitStencilBox ax.axisStep atoms

public export
activeUnitAxesOf : GroupCoord k => AxisBasis k -> Box (Box BoxInt k) k -> Box BoxInt k
activeUnitAxesOf ax pol =
  if not ax.allowEmergentAxes
    then ax.unitAxes
    else activeUnitAxesFromAtoms ax (activeAxisAtomsOf ax pol)

||| Builds an `AxisBasis k` over any `GroupCoord k`.
public export
mkAxisBasis :
  GroupCoord k =>
  (allowEmergent : Bool) ->
  (axes          : Box BoxInt (RecBox BoxInt)) ->
  (stepFn        : (RecBox BoxInt) -> k) ->
  (oddFn         : (RecBox BoxInt) -> k -> Bool) ->
  (toRec         : k -> RecBox BoxInt) ->
  (fromRec       : RecBox BoxInt -> k) ->
  AxisBasis k
mkAxisBasis allowEmergent axes stepFn oddFn toRec fromRec =
  MkAxisBasis axes allowEmergent stepFn oddFn toRec fromRec (unitStencilBox stepFn axes)

public export
baseAxesN : Nat -> Box BoxInt (RecBox BoxInt)
baseAxesN Z     = BoxLeaf
baseAxesN (S k) = setBox (axisAtom k) (MkBoxInt 1) (baseAxesN k)

||| Dimension-uniform coordinate basis for `Space n` (`1D`, `2D`, `3D`, `ND`).
public export
spaceBasis : {n : Nat} -> AxisBasis (Space n)
spaceBasis {n} =
  mkAxisBasis
    False
    (baseAxesN n)
    (\axKey => maybe (zeroSpace n) unitSpace (atomToFin axKey))
    (\axKey, pos => maybe False (\i => isOddSigned (indexSpace i pos)) (atomToFin axKey))
    mkRecBoxCoord
    (\m => tabulateSpace (\i => cast (lookupRecBox (axisAtom (finToNat i)) m)))

public export
recBoxBasis : Nat -> AxisBasis (RecBox BoxInt)
recBoxBasis dim =
  mkAxisBasis
    True
    (baseAxesN dim)
    wrapRecBox
    (\axKey, pos => isOddBox (lookupRecBox axKey pos))
    id
    projectToSiteRecBox

--------------------------------------------------------------------------------
-- 3. AFFINE DISPLACEMENTS, SYMMETRIC METRIC MAXELS & CHROMOGEOMETRY
--------------------------------------------------------------------------------

||| Free monomial generator `x_i` in the polynomial ring `Box BoxInt (Space n) = Z[x_0, ..., x_{n-1}]`.
public export
polyVar : {n : Nat} -> Fin n -> Box BoxInt (Space n)
polyVar i = singletonBox (unitSpace i) (MkBoxInt 1)

||| Canonical symmetric quadrance nested `Box` of `pol`:
||| diagonal `p(a)` holds `2 * p(a)^2` and off-diagonal `(a, b)` (`a /= b`) holds `u_{ab}^2`.
public export
quadranceOf : Ord k => Box (Box BoxInt k) k -> Box (Box BoxInt k) k
quadranceOf pol =
  let (diagSq, offSq) = partitionDiagOffNested (pol .*. pol)
  in scaleM (MkBoxInt 2) diagSq <+> offSq

||| Bilinear dot product `u^T g v` evaluated over any nested `Box (Box c k) k`.
public export
metricDot : Ord k => MultisetAlgebra c c => Box (Box c k) k -> Box c k -> Box c k -> c
metricDot g u v = u <.> actNestedR g v

||| Metric quadrance `Q_g(v) = v^T g v` over any nested `Box (Box c k) k`.
public export
metricQuadrance : Ord k => MultisetAlgebra c c => Box (Box c k) k -> Box c k -> c
metricQuadrance g v = metricDot g v v

||| Coordinate-free Gram nested `Box` `G_{ij} = <v_i, v_j>_g` (`B * g * B^T`) over any basis rows `basisRows`.
public export
gramMatrix :
  Ord k =>
  Ord a =>
  MultisetAlgebra c c =>
  Box (Box c k) k ->
  Box (Box c k) a ->
  Box (Box c a) a
gramMatrix g basisRows =
  composeNested basisRows (composeNested g (transposeNested basisRows))

||| Dimension-polymorphic Euclidean (Blue) metric `diag(+1, ..., +1)` over `Fin n`.
public export
blueMetric : {n : Nat} -> Box (Box BoxInt (Fin n)) (Fin n)
blueMetric = diagEmbedNested (tabulateFinBox (\_ => 1))

||| Dimension-polymorphic Lorentz / Minkowski (Red) metric `diag(+1, -1, ..., -1)` over `Fin n`.
public export
redMetric : {n : Nat} -> Box (Box BoxInt (Fin n)) (Fin n)
redMetric = diagEmbedNested (tabulateFinBox (\i => case i of FZ => 1; FS _ => -1))

||| Planar Null (Green) metric `[[0, 1], [1, 0]]` (`Q_g = 2 dx dy`).
public export
greenMetric : Box (Box BoxInt (Fin 2)) (Fin 2)
greenMetric = setMirroredEdge id FZ (FS FZ) 1 BoxLeaf

||| Squaring helper keeping polynomial expressions compact.
public export
sq : Num r => r -> r
sq x = x * x

||| Polarized Archimedes' quadrea polynomial:
||| `A(Q1, Q2, Q3) = 4 Q1 Q2 - (Q1 + Q2 - Q3)^2`.
||| Works identically over integer quadrances (`BoxInt`) and free polynomial rings (`Box BoxInt (Space n)`).
public export
archimedesQuadrea : (Num r, Neg r) => r -> r -> r -> r
archimedesQuadrea q1 q2 q3 =
  let d = q1 + q2 - q3
  in fromInteger 4 * q1 * q2 - d * d

||| Archimedes' quadrea of triangle `(0, v1, v2)` under any symmetric nested `Box` metric `g`.
public export
triangleQuadrea : Ord k => Box (Box BoxInt k) k -> (v1, v2 : Box BoxInt k) -> BoxInt
triangleQuadrea g v1 v2 =
  archimedesQuadrea (metricQuadrance g v1) (metricQuadrance g v2) (metricQuadrance g (subM v2 v1))

||| Drops index `FZ` from a `Fin (S n)` `Box` by shifting tail keys `FS i -> i`.
public export
shiftTailFin : {n : Nat} -> ZeroGroup v => Box v (Fin (S n)) -> Box v (Fin n)
shiftTailFin = foldMapBox (\k, w => case k of FZ => BoxLeaf; FS i => singletonBox i w)

||| Intrinsic scaled (`2 * G`) `n x n` symmetric vertex Gram nested `Box` from a symmetric `(S n)`-vertex
||| edge-quadrance `Box (Box BoxInt (Fin (S n))) (Fin (S n))` (`0` = apex, `1..n` = star vertices).
public export
gramFromEdgeQuadrances :
  {n : Nat} ->
  Box (Box BoxInt (Fin (S n))) (Fin (S n)) ->
  Box (Box BoxInt (Fin n)) (Fin n)
gramFromEdgeQuadrances {n} q =
  let q0    = shiftTailFin (lookupBox FZ q)
      edgeM = offDiagNested (mapPruneBox shiftTailFin (shiftTailFin q))
      u     = tabulateFinBox {n} (\_ => MkBoxInt 1)
  in subM ((q0 >< u) <+> (u >< q0)) edgeM

--------------------------------------------------------------------------------
-- 4. COMPILE-TIME `QTT 0` UNIVERSAL AFFINE & CHROMOGEOMETRY PROOFS
--------------------------------------------------------------------------------

public export
0 prfAntisymSingleEdge :
  (let p0 : Space 2
       p0 = [0, 0]
       p1 : Space 2
       p1 = [1, 0]
       e  = FinScBox.NestedBox.setMirroredEdge FinScBox.Interfaces.negWeight p0 p1 (MkBoxInt 12) BoxLeaf
   in (FinScBox.NestedBox.nestedNodeCount e == 2) &&
      (FinScBox.NestedBox.traceNested e == MkBoxInt 0) &&
      (FinScBox.NestedBox.lookupNestedBox p1 p0 e == MkBoxInt (-12))) = True
prfAntisymSingleEdge = Refl

public export
0 prfPureStepShift :
  FinScSpaceTime.Geometry.Affine.mkRecBoxCoord [-8, 7, -3] + wrapRecBox (FinScSpaceTime.Geometry.Affine.axisAtom 0)
  = FinScSpaceTime.Geometry.Affine.mkRecBoxCoord [-7, 7, -3]
prfPureStepShift = Refl

public export
0 prfEdgeKeyRoundTrip :
  (let pA = mkRecBoxCoord [-2, 5, 1]
       pB = mkRecBoxCoord [-1, 5, 1]
       k  = mkEdgeKey pA pB
   in case unpackEdgeKey k of
        Just (a, b) => (a == pA) && (b == pB)
        Nothing     => False) = True
prfEdgeKeyRoundTrip = Refl

||| Universal `QTT 0` equivalence of symmetric and polarized Archimedes forms in `Z[q1, q2, q3]`.
public export
0 prfArchimedesSymmetryUniversal :
  (let q1      = polyVar {n = 3} FZ
       q2      = polyVar {n = 3} (FS FZ)
       q3      = polyVar {n = 3} (FS (FS FZ))
       s       = q1 + q2 + q3
       symForm = s * s - fromInteger 2 * (sq q1 + sq q2 + sq q3)
   in symForm == archimedesQuadrea q1 q2 q3) = True
prfArchimedesSymmetryUniversal = Refl

||| Universal `QTT 0` proof of Wildberger's Triple Quad Formula over all commutative rings:
||| for 3 collinear 1D displacements `d1, d2` (`q1 = d1^2, q2 = d2^2, q3 = (d1 + d2)^2`) in `Z[d1, d2]`,
||| `A(q1, q2, q3) == 0`.
public export
0 prfTripleQuadUniversal :
  (let d1 = polyVar {n = 2} FZ
       d2 = polyVar {n = 2} (FS FZ)
   in archimedesQuadrea (sq d1) (sq d2) (sq (d1 + d2)) == BoxLeaf) = True
prfTripleQuadUniversal = Refl

||| Universal `QTT 0` proof of Wildberger's Chromogeometry Three-Fold Quadrea Theorem
||| in `Z[x1, y1, x2, y2]` for triangle `(0,0), (x1,y1), (x2,y2)`:
||| `A_Blue == -A_Red == -A_Green`.
public export
0 prfThreeFoldQuadreaUniversal :
  (let x1 = polyVar {n = 4} FZ
       y1 = polyVar {n = 4} (FS FZ)
       x2 = polyVar {n = 4} (FS (FS FZ))
       y2 = polyVar {n = 4} (FS (FS (FS FZ)))
       dx = x2 - x1
       dy = y2 - y1
       ab = archimedesQuadrea (sq x2 + sq y2) (sq x1 + sq y1) (sq dx + sq dy)
       ar = archimedesQuadrea (sq x2 - sq y2) (sq x1 - sq y1) (sq dx - sq dy)
       ag = archimedesQuadrea (2 * x2 * y2)   (2 * x1 * y1)   (2 * dx * dy)
   in ((ab + ar) == BoxLeaf) && ((ab + ag) == BoxLeaf)) = True
prfThreeFoldQuadreaUniversal = Refl

public export
0 prfCommutatorClosesAtThree :
  ( (FinScSpaceTime.Geometry.Affine.halfCommutatorNested
       (FinScSpaceTime.Geometry.Affine.twoKeySkew FinScSpaceTime.Geometry.Affine.commKey0 FinScSpaceTime.Geometry.Affine.commKey1)
       (FinScSpaceTime.Geometry.Affine.twoKeyDiag FinScSpaceTime.Geometry.Affine.commKey0 FinScSpaceTime.Geometry.Affine.commKey1) ==
       FinScSpaceTime.Geometry.Affine.twoKeySwap FinScSpaceTime.Geometry.Affine.commKey0 FinScSpaceTime.Geometry.Affine.commKey1) &&
    (FinScBox.NestedBox.composeNested FinScSpaceTime.Geometry.Affine.commGenX FinScSpaceTime.Geometry.Affine.commGenX == FinScBox.Interfaces.negM FinScSpaceTime.Geometry.Affine.commId4) &&
    (FinScBox.NestedBox.composeNested FinScSpaceTime.Geometry.Affine.commGenY FinScSpaceTime.Geometry.Affine.commGenY == FinScBox.Interfaces.negM FinScSpaceTime.Geometry.Affine.commId4) &&
    (FinScBox.NestedBox.composeNested FinScSpaceTime.Geometry.Affine.commGenZ FinScSpaceTime.Geometry.Affine.commGenZ == FinScBox.Interfaces.negM FinScSpaceTime.Geometry.Affine.commId4) &&
    (FinScSpaceTime.Geometry.Affine.halfCommutatorNested FinScSpaceTime.Geometry.Affine.commGenX FinScSpaceTime.Geometry.Affine.commGenY == FinScSpaceTime.Geometry.Affine.commGenZ) &&
    (FinScSpaceTime.Geometry.Affine.halfCommutatorNested FinScSpaceTime.Geometry.Affine.commGenY FinScSpaceTime.Geometry.Affine.commGenZ == FinScSpaceTime.Geometry.Affine.commGenX) &&
    (FinScSpaceTime.Geometry.Affine.halfCommutatorNested FinScSpaceTime.Geometry.Affine.commGenZ FinScSpaceTime.Geometry.Affine.commGenX == FinScSpaceTime.Geometry.Affine.commGenY) &&
    (FinScSpaceTime.Geometry.Affine.nextCommutatorAxis False (FinScSpaceTime.Geometry.Affine.baseAxesN 1) == Nothing) &&
    (FinScSpaceTime.Geometry.Affine.nextCommutatorAxis True  (FinScSpaceTime.Geometry.Affine.baseAxesN 1) == Just (FinScSpaceTime.Geometry.Affine.axisAtom 1)) &&
    (FinScSpaceTime.Geometry.Affine.nextCommutatorAxis True  (FinScSpaceTime.Geometry.Affine.baseAxesN 2) == Just (FinScSpaceTime.Geometry.Affine.axisAtom 2)) &&
    (FinScSpaceTime.Geometry.Affine.nextCommutatorAxis True  (FinScSpaceTime.Geometry.Affine.baseAxesN 3) == Nothing) ) = True
prfCommutatorClosesAtThree = Refl
