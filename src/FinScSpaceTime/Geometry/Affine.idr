module FinScSpaceTime.Geometry.Affine

import FinScBox

%default total

--------------------------------------------------------------------------------
-- 1. TIMELESS CONFIGURATION, OPERATOR-AXES & DIRECTED EDGE KEYS
--------------------------------------------------------------------------------

||| Timeless snapshot of a spatial multiset configuration (`(RecBox BoxInt)`).
public export
Configuration : Type
Configuration = (RecBox BoxInt)

public export
vacKey0, vacKey1 : Configuration
vacKey0 = emptyRecBox
vacKey1 = wrapRecBox emptyRecBox

||| Bijective Rank-2 hereditary pairing `b_1 x b_1 -> P(b_1) = { [], [[]], [[[]]], {[]:1, [[]]:1} }`.
public export
pairVacKey : Configuration -> Configuration -> Configuration
pairVacKey u v = (if isEmptyRecBox u then emptyRecBox else wrapRecBox u) <+> v

public export
vacQ00, vacQ01, vacQ10, vacQ11 : Configuration
vacQ00 = vacKey0
vacQ01 = vacKey1
vacQ10 = wrapRecBox vacKey1
vacQ11 = vacKey1 <+> wrapRecBox vacKey1

public export
isVacPairKey : Configuration -> Bool
isVacPairKey k =
  k == vacQ00 || k == vacQ01 || k == vacQ10 || k == vacQ11

public export
vacId4 : Box (Box BoxInt Configuration) Configuration
vacId4 = coupledTwoKeyId pairVacKey vacKey0 vacKey1

||| Normalizes sign of an antisymmetric operator so its minimum upper-triangle `(r < c)` weight is `+1`.
public export
canonAxisOp : Box (Box BoxInt Configuration) Configuration -> Box (Box BoxInt Configuration) Configuration
canonAxisOp g =
  case extractMinBox (filterNestedBox (\r, c => r < c) g) of
    Nothing => BoxLeaf
    Just (_, row, _) =>
      case extractMinBox row of
        Nothing => BoxLeaf
        Just (_, w, _) => if w < MkBoxInt 0 then negM g else g

||| Packs a canonicalized antisymmetric rotation operator on `P(b_1)` into a 2-edge zero-sum dipole `Configuration`.
public export
packAxisOp : Box (Box BoxInt Configuration) Configuration -> Configuration
packAxisOp g =
  foldNestedBox
    (\r, c, w, acc => if r < c then setRecBox (balancedDipoleRecBox r c) w acc else acc)
    emptyRecBox
    (canonAxisOp g)

||| Fast `O(1)` structural decoder extracting the two disjoint canonical skew planes `((r1, c1, w1), (r2, c2, w2))`
||| on `P(b_1)` (`G^T = -G`, `G^2 = -I_4`, weight `+1` on the plane incident to `vacQ00 = []`).
public export
decodeAxisPlanes : Configuration -> Maybe ((Configuration, Configuration, BoxInt), (Configuration, Configuration, BoxInt))
decodeAxisPlanes (MkRecBox b) = do
  ((e1, w1), (e2, w2)) <- extractBoxPair b
  (r1, c1) <- extractBalancedDipoleRecBox e1
  (r2, c2) <- extractBalancedDipoleRecBox e2
  let signOk = if r1 == vacQ00 then w1 == MkBoxInt 1
               else if r2 == vacQ00 then w2 == MkBoxInt 1
               else False
  if signOk &&
     (abs w1 == MkBoxInt 1) && (abs w2 == MkBoxInt 1) &&
     (r1 < c1) && (r2 < c2) &&
     isVacPairKey r1 && isVacPairKey c1 && isVacPairKey r2 && isVacPairKey c2 &&
     (r1 /= r2) && (r1 /= c2) && (c1 /= r2) && (c1 /= c2)
    then Just ((r1, c1, w1), (r2, c2, w2))
    else Nothing

||| Reconstructs the `4 x 4` antisymmetric operator on `P(b_1)` from a packed operator-axis `Configuration`.
public export
unpackAxisOp : Configuration -> Maybe (Box (Box BoxInt Configuration) Configuration)
unpackAxisOp k = do
  ((r1, c1, w1), (r2, c2, w2)) <- decodeAxisPlanes k
  Just (setMirroredEdge negWeight r2 c2 w2 (setMirroredEdge negWeight r1 c1 w1 BoxLeaf))

||| True iff `k` is a self-describing antisymmetric operator-axis on `P(b_1)` (`O(1)`, zero matrix allocation).
public export
isAxisAtom : Configuration -> Bool
isAxisAtom k =
  case decodeAxisPlanes k of
    Just _  => True
    Nothing => False

public export
emergentAxis0, emergentAxis1, emergentAxis2 : Configuration
emergentAxis0 =
  setRecBox (balancedDipoleRecBox vacQ00 vacQ10) (MkBoxInt 1)
    (singletonRecBox (balancedDipoleRecBox vacQ01 vacQ11) (MkBoxInt (-1)))
emergentAxis1 =
  setRecBox (balancedDipoleRecBox vacQ00 vacQ01) (MkBoxInt 1)
    (singletonRecBox (balancedDipoleRecBox vacQ10 vacQ11) (MkBoxInt 1))
emergentAxis2 =
  setRecBox (balancedDipoleRecBox vacQ00 vacQ11) (MkBoxInt 1)
    (singletonRecBox (balancedDipoleRecBox vacQ10 vacQ01) (MkBoxInt (-1)))

public export
vacGen0, vacGen1, vacGen2 : Box (Box BoxInt Configuration) Configuration
vacGen0 = canonAxisOp (coupledDipoleGen pairVacKey vacKey0 vacKey1 (twoKeyDiag vacKey0 vacKey1))
vacGen1 = canonAxisOp (coupledFluxGen pairVacKey (twoKeyDiag vacKey0 vacKey1) (twoKeySkew vacKey0 vacKey1))
vacGen2 = canonAxisOp (halfCommutatorNested vacGen0 vacGen1)

||| External observer chart mapping `0 -> emergentAxis0`, `1 -> emergentAxis1`, `2 -> emergentAxis2`.
public export
axisAtom : Nat -> Configuration
axisAtom Z             = emergentAxis0
axisAtom (S Z)         = emergentAxis1
axisAtom (S (S Z))     = emergentAxis2
axisAtom (S (S (S _))) = emptyRecBox

||| Inverse external chart index (`1`-based) for `emergentAxis0/1/2`.
public export
axisAtomIndex : Configuration -> Maybe Nat
axisAtomIndex k =
  if k == emergentAxis0 then Just 1
  else if k == emergentAxis1 then Just 2
  else if k == emergentAxis2 then Just 3
  else Nothing

public export
atomToFin : {n : Nat} -> Configuration -> Maybe (Fin n)
atomToFin k =
  case axisAtomIndex k of
    Just i  => natToFin (minus i 1) n
    Nothing => Nothing

||| True iff every key in `m` is an emergent spatial operator-axis (`isAxisAtom k`).
public export
isSiteKey : Configuration -> Bool
isSiteKey = allRecBox (\k, _ => isAxisAtom k)

||| Projects any `Configuration` onto its spatial operator-axis components (`isSiteKey`-preserving, signed, ND).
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
-- 1B. UNIFORM OPERATOR-ALGEBRAIC AXIS EXCITATION & CLOSURE (`P(b_1)`)
--------------------------------------------------------------------------------

||| Uniform operator-algebraic axis excitation from local link operators `(dLink, jLink)` on `b_1`
||| and active operator-axes `activeAxes` via `coupledDipoleGen`, `coupledFluxGen`, and `halfCommutatorNested`.
public export
nextEmergentAxis :
  (dLink, jLink : Box (Box BoxInt Configuration) Configuration) ->
  Box BoxInt Configuration ->
  Maybe Configuration
nextEmergentAxis dLink jLink activeAxes =
  let gs : List (Box (Box BoxInt Configuration) Configuration)
      gs = foldBox (\axK, _, acc => maybe acc (\g => Prelude.(::) g acc) (unpackAxisOp axK)) Prelude.Nil activeAxes
      cands : List (Box (Box BoxInt Configuration) Configuration)
      cands =
        Prelude.(::) (coupledDipoleGen pairVacKey vacKey0 vacKey1 dLink)
          (Prelude.(::) (coupledFluxGen pairVacKey dLink jLink)
            (commPairs gs gs))
  in firstFresh cands
  where
    commPairs :
      List (Box (Box BoxInt Configuration) Configuration) ->
      List (Box (Box BoxInt Configuration) Configuration) ->
      List (Box (Box BoxInt Configuration) Configuration)
    commPairs []        _    = Prelude.Nil
    commPairs (a :: as) allG =
      foldr (\b, acc => Prelude.(::) (halfCommutatorNested a b) acc) (commPairs as allG) allG

    firstFresh : List (Box (Box BoxInt Configuration) Configuration) -> Maybe Configuration
    firstFresh []        = Nothing
    firstFresh (g :: rest) =
      if isZero g
        then firstFresh rest
        else let axCand = packAxisOp g
             in if isAxisAtom axCand && boxIsZero (lookupBox axCand activeAxes)
                  then Just axCand
                  else firstFresh rest

||| Dimension-number-free algebraic closure test: True iff `activeAxes` is non-empty and closed
||| under both dual link excitations `(D_2, J_2)` and pairwise `halfCommutatorNested`.
public export
isAxisAlgebraClosed : Box BoxInt Configuration -> Bool
isAxisAlgebraClosed activeAxes =
  not (isZero activeAxes) &&
  isNothing (nextEmergentAxis (twoKeyDiag vacKey0 vacKey1) (twoKeySkew vacKey0 vacKey1) activeAxes)

||| Unfolds `nextEmergentAxis` from `0D` (`BoxLeaf`) with excess fuel (`8`) until natural algebraic closure (`Nothing`).
public export
emergentAxisOrbit : List Configuration
emergentAxisOrbit = unfoldOrbit 8 BoxLeaf Prelude.Nil
  where
    d2 : Box (Box BoxInt Configuration) Configuration
    d2 = twoKeyDiag vacKey0 vacKey1

    j2 : Box (Box BoxInt Configuration) Configuration
    j2 = twoKeySkew vacKey0 vacKey1

    unfoldOrbit : Nat -> Box BoxInt Configuration -> List Configuration -> List Configuration
    unfoldOrbit Z       _    acc = reverse acc
    unfoldOrbit (S rem) axes acc =
      case nextEmergentAxis d2 j2 axes of
        Nothing  => reverse acc
        Just axN => unfoldOrbit rem (setBox axN (MkBoxInt 1) axes) (Prelude.(::) axN acc)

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

public export
emptyAxisBasis : AxisBasis Configuration
emptyAxisBasis = recBoxBasis 0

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
greenMetric = twoKeySwap FZ (FS FZ)

||| Squaring helper keeping polynomial expressions compact.
public export
sq : Num r => r -> r
sq x = x * x

||| Polarized triangle area-squared polynomial `A(Q1, Q2, Q3) = 4 Q1 Q2 - (Q1 + Q2 - Q3)^2`
||| over integer quadrances (`BoxInt`) or polynomial rings (`Box BoxInt (Space n)`).
||| (Historically: Archimedes' quadrea / Heron-Archimedes formula.)
public export
quadreaPoly : (Num r, Neg r) => r -> r -> r -> r
quadreaPoly q1 q2 q3 =
  let d = q1 + q2 - q3
  in fromInteger 4 * q1 * q2 - d * d

||| Quadrea of triangle `(0, v1, v2)` under any symmetric nested `Box` metric `g`.
public export
triangleQuadrea : Ord k => Box (Box BoxInt k) k -> (v1, v2 : Box BoxInt k) -> BoxInt
triangleQuadrea g v1 v2 =
  quadreaPoly (metricQuadrance g v1) (metricQuadrance g v2) (metricQuadrance g (subM v2 v1))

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

||| Universal `QTT 0` equivalence of symmetric and polarized quadrea forms in `Z[q1, q2, q3]`.
||| (Historically: symmetric vs. polarized Archimedes quadrea identity.)
public export
0 prfQuadreaSymmetryUniversal :
  (let q1      = polyVar {n = 3} FZ
       q2      = polyVar {n = 3} (FS FZ)
       q3      = polyVar {n = 3} (FS (FS FZ))
       s       = q1 + q2 + q3
       symForm = s * s - fromInteger 2 * (sq q1 + sq q2 + sq q3)
   in symForm == quadreaPoly q1 q2 q3) = True
prfQuadreaSymmetryUniversal = Refl

||| Universal `QTT 0` proof of the Triple Quad Formula over all commutative rings:
||| for 3 collinear 1D displacements `d1, d2` (`q1 = d1^2, q2 = d2^2, q3 = (d1 + d2)^2`) in `Z[d1, d2]`,
||| `A(q1, q2, q3) == 0`. (Historically: Wildberger's Rational Trigonometry Triple Quad Formula.)
public export
0 prfTripleQuadUniversal :
  (let d1 = polyVar {n = 2} FZ
       d2 = polyVar {n = 2} (FS FZ)
   in quadreaPoly (sq d1) (sq d2) (sq (d1 + d2)) == BoxLeaf) = True
prfTripleQuadUniversal = Refl

||| Universal `QTT 0` proof of the Three-Fold Quadrea Theorem in `Z[x1, y1, x2, y2]`
||| for triangle `(0,0), (x1,y1), (x2,y2)`: `A_Blue == -A_Red == -A_Green`.
||| (Historically: Wildberger's Chromogeometry Three-Fold Quadrea Theorem.)
public export
0 prfThreeFoldQuadreaUniversal :
  (let x1 = polyVar {n = 4} FZ
       y1 = polyVar {n = 4} (FS FZ)
       x2 = polyVar {n = 4} (FS (FS FZ))
       y2 = polyVar {n = 4} (FS (FS (FS FZ)))
       dx = x2 - x1
       dy = y2 - y1
       ab = quadreaPoly (sq x2 + sq y2) (sq x1 + sq y1) (sq dx + sq dy)
       ar = quadreaPoly (sq x2 - sq y2) (sq x1 - sq y1) (sq dx - sq dy)
       ag = quadreaPoly (2 * x2 * y2)   (2 * x1 * y1)   (2 * dx * dy)
   in ((ab + ar) == BoxLeaf) && ((ab + ag) == BoxLeaf)) = True
prfThreeFoldQuadreaUniversal = Refl

public export
checkEmergentOperatorAxes : Bool
checkEmergentOperatorAxes =
  (packAxisOp vacGen0 == emergentAxis0) &&
  (packAxisOp vacGen1 == emergentAxis1) &&
  (packAxisOp vacGen2 == emergentAxis2) &&
  (emergentAxisOrbit == [emergentAxis0, emergentAxis1, emergentAxis2]) &&
  (unpackAxisOp emergentAxis0 == Just vacGen0) &&
  (unpackAxisOp emergentAxis1 == Just vacGen1) &&
  (unpackAxisOp emergentAxis2 == Just vacGen2) &&
  (composeNested vacGen0 vacGen0 == negM vacId4) &&
  (composeNested vacGen1 vacGen1 == negM vacId4) &&
  (composeNested vacGen2 vacGen2 == negM vacId4) &&
  (canonAxisOp (halfCommutatorNested vacGen0 vacGen1) == vacGen2) &&
  (canonAxisOp (halfCommutatorNested vacGen1 vacGen2) == vacGen0) &&
  (canonAxisOp (halfCommutatorNested vacGen2 vacGen0) == vacGen1) &&
  not (isAxisAlgebraClosed BoxLeaf) &&
  not (isAxisAlgebraClosed (baseAxesN 1)) &&
  not (isAxisAlgebraClosed (baseAxesN 2)) &&
  isAxisAlgebraClosed (baseAxesN 3) &&
  (emergentAxis0 /= emergentAxis1) &&
  (emergentAxis1 /= emergentAxis2) &&
  (emergentAxis0 /= emergentAxis2)

public export
0 prfOperatorAxisRoundTrip :
  (FinScSpaceTime.Geometry.Affine.isAxisAtom (FinScSpaceTime.Geometry.Affine.axisAtom 0) &&
   not (FinScSpaceTime.Geometry.Affine.isAxisAtom FinScBox.RecBox.emptyRecBox)) = True
prfOperatorAxisRoundTrip = Refl
