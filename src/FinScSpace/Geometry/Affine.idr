module FinScSpace.Geometry.Affine

import FinScBox.BoxInt
import FinScBox.Interfaces
import FinScBox.Box
import FinScBox.HereditaryMSet

%default total

--------------------------------------------------------------------------------
-- 1. TIMELESS CONFIGURATION, EMERGENT AXIS ATOMS & DIRECTED EDGE KEYS
--------------------------------------------------------------------------------

||| Timeless snapshot of a spatial multiset configuration (`PureMultiset`).
public export
Configuration : Type
Configuration = PureMultiset

||| Canonical positive scalar axis atom `{ [] : i + 1 }` (`0 -> X`, `1 -> Y`, `2 -> Z`, ...).
public export
axisAtom : Nat -> PureMultiset
axisAtom i = scalarKeyHMSet (cast (S i))

||| If `k` is a positive scalar axis atom `{ [] : i }` (`i >= 1`), returns `Just i`.
public export
axisAtomIndex : PureMultiset -> Maybe Nat
axisAtomIndex m = do
  w <- extractScalarKeyHMSet m
  if w > 0 then Just (boxToNat w) else Nothing

public export
atomToFin : {n : Nat} -> PureMultiset -> Maybe (Fin n)
atomToFin k =
  case axisAtomIndex k of
    Just i  => natToFin (minus i 1) n
    Nothing => Nothing

||| True iff `k` is an emergent positive scalar axis atom `{ [] : i }` (`i >= 1`).
public export
isAxisAtom : PureMultiset -> Bool
isAxisAtom k =
  case axisAtomIndex k of
    Just _  => True
    Nothing => False

||| True iff every key in `m` is an emergent spatial axis atom `{ [] : i }` (`i >= 1`, including `[]` at the origin).
public export
isSiteKey : PureMultiset -> Bool
isSiteKey = allHMSet (\k, _ => isAxisAtom k)

||| Projects any `Configuration` onto its spatial axis-atom components (`isSiteKey`-preserving, signed, ND).
public export
projectToSiteMSet : Configuration -> Configuration
projectToSiteMSet = filterHMSet isAxisAtom

||| Pure directed-edge key `{ wrapBox posA : +1, wrapBox posB : -1 }` inside `PureMultiset`
||| (annihilating to `[]` via `[] = +[] - []` when `posA == posB`).
public export
mkEdgeKey : (posA, posB : PureMultiset) -> PureMultiset
mkEdgeKey posA posB = balancedDipoleHMSet (wrapBox posA) (wrapBox posB)

||| Decoder for pure directed-edge keys `mkEdgeKey posA posB` in O(1) outer dispatch.
public export
unpackEdgeKey : PureMultiset -> Maybe (PureMultiset, PureMultiset)
unpackEdgeKey m = do
  (a, d) <- extractSignedPair (MkBoxInt 1) (MkBoxInt (-1)) (MkBoxInt 1) (MkBoxInt 1) m
  if isSiteKey a && isSiteKey d && a /= d then Just (a, d) else Nothing

--------------------------------------------------------------------------------
-- 2. SPARSE COORDINATE BASES (`Space n` & `PureMultiset`)
--------------------------------------------------------------------------------

||| Pure multiset spatial basis shared across `GroupCoord k` coordinates (`Space n` and `PureMultiset`).
public export
record AxisBasis (k : Type) where
  constructor MkAxisBasis
  baseAxes          : Box BoxInt PureMultiset
  allowEmergentAxes : Bool
  axisStep          : PureMultiset -> k
  isOddAxis         : PureMultiset -> k -> Bool
  toSiteMSet        : k -> PureMultiset
  fromSiteMSet      : PureMultiset -> k
  unitAxes          : Box BoxInt k

public export
mkPureCoord : {n : Nat} -> Space n -> Configuration
mkPureCoord =
  foldSpaceWithFin (\i, c, acc => acc <+> scaleM (signedToBoxInt c) (wrapBox (axisAtom (finToNat i)))) emptyHMSet

public export
coordAlong : AxisBasis k -> PureMultiset -> k -> BoxInt
coordAlong ax axKey pos = lookupKeyHMSet axKey (ax.toSiteMSet pos)

public export
mkCoord : {n : Nat} -> AxisBasis k -> Space n -> k
mkCoord ax = ax.fromSiteMSet . mkPureCoord

public export
siteAxisAtoms : PureMultiset -> Box BoxInt PureMultiset
siteAxisAtoms = foldHMSet (\k, _, acc => if isAxisAtom k then setBox k (MkBoxInt 1) acc else acc) BoxLeaf

||| Unions `ax.baseAxes` with all emergent positive axis atoms `{ [] : i }` present in `pol`.
public export
activeAxisAtomsOf : AxisBasis k -> Box (Box BoxInt k) k -> Box BoxInt PureMultiset
activeAxisAtomsOf ax pol =
  if not ax.allowEmergentAxes
    then ax.baseAxes
    else supportBox (ax.baseAxes <+>
                     foldMapNestedBox (\a, b, _ => siteAxisAtoms (ax.toSiteMSet a) <+> siteAxisAtoms (ax.toSiteMSet b)) pol)

public export
activeUnitAxesFromAtoms : GroupCoord k => AxisBasis k -> Box BoxInt PureMultiset -> Box BoxInt k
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
  (axes          : Box BoxInt PureMultiset) ->
  (stepFn        : PureMultiset -> k) ->
  (oddFn         : PureMultiset -> k -> Bool) ->
  (toMSet        : k -> PureMultiset) ->
  (fromMSet      : PureMultiset -> k) ->
  AxisBasis k
mkAxisBasis allowEmergent axes stepFn oddFn toMSet fromMSet =
  MkAxisBasis axes allowEmergent stepFn oddFn toMSet fromMSet (unitStencilBox stepFn axes)

public export
baseAxesN : Nat -> Box BoxInt PureMultiset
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
    mkPureCoord
    (\m => tabulateSpace (\i => cast (lookupKeyHMSet (axisAtom (finToNat i)) m)))

public export
pureMSetBasis : Nat -> AxisBasis PureMultiset
pureMSetBasis dim =
  mkAxisBasis
    True
    (baseAxesN dim)
    wrapBox
    (\axKey, pos => isOddBox (lookupKeyHMSet axKey pos))
    id
    projectToSiteMSet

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
metricDot : Ord k => MultisetWeight c => Box (Box c k) k -> Box c k -> Box c k -> c
metricDot g u v = u <.> actNestedR g v

||| Metric quadrance `Q_g(v) = v^T g v` over any nested `Box (Box c k) k`.
public export
metricQuadrance : Ord k => MultisetWeight c => Box (Box c k) k -> Box c k -> c
metricQuadrance g v = metricDot g v v

||| Coordinate-free Gram nested `Box` `G_{ij} = <v_i, v_j>_g` (`B * g * B^T`) over any basis rows `basisRows`.
public export
gramMatrix :
  Ord k =>
  Ord a =>
  MultisetWeight c =>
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
       e  = FinScBox.Box.setMirroredEdge FinScBox.Interfaces.negWeight p0 p1 (MkBoxInt 12) BoxLeaf
   in (FinScBox.Box.nestedNodeCount e == 2) &&
      (FinScBox.Box.traceNested e == MkBoxInt 0) &&
      (FinScBox.Box.lookupNestedBox p1 p0 e == MkBoxInt (-12))) = True
prfAntisymSingleEdge = Refl

public export
0 prfPureStepShift :
  FinScSpace.Geometry.Affine.mkPureCoord [-8, 7, -3] + wrapBox (FinScSpace.Geometry.Affine.axisAtom 0)
  = FinScSpace.Geometry.Affine.mkPureCoord [-7, 7, -3]
prfPureStepShift = Refl

public export
0 prfEdgeKeyRoundTrip :
  (let pA = mkPureCoord [-2, 5, 1]
       pB = mkPureCoord [-1, 5, 1]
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
