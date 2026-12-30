module FinScSpaceTime.Geometry.Projective

import FinScBox
import FinScSpaceTime.Geometry.Affine

%default total

--------------------------------------------------------------------------------
-- 1. STERLING PROJECTIVE `Proportion` & METRIC-POLYMORPHIC SPREADS
--------------------------------------------------------------------------------

||| Exact division-free projective ratio `[num : den]` in `P^1(Q)`.
||| Invalid degenerate expression `[0 : 0]` fails `isValidProportion` recognition.
public export
record Proportion where
  constructor MkProportion
  propNum : BoxInt
  propDen : BoxInt

||| Sterling recognition predicate excluding `[0 : 0]`.
public export
isValidProportion : Proportion -> Bool
isValidProportion p = not (boxIsZero p.propNum && boxIsZero p.propDen)

||| Recognition predicate for finite affine ratios `[num : den]` (`den /= 0`).
public export
isAffineRatio : Proportion -> Bool
isAffineRatio p = not (boxIsZero p.propDen)

||| Transitive Sterling equality over `P^1(Q)`:
||| valid proportions compare via cross-multiplication; `[0 : 0]` never equates to a valid proportion.
public export
Eq Proportion where
  p1 == p2 =
    case (isValidProportion p1, isValidProportion p2) of
      (True,  True)  => p1.propNum * p2.propDen == p2.propNum * p1.propDen
      (False, False) => True
      _              => False

public export
Show Proportion where
  show p = "(" ++ show p.propNum ++ " : " ++ show p.propDen ++ ")"

public export
normAffineSign : Proportion -> (BoxInt, BoxInt)
normAffineSign (MkProportion n d) = if d < 0 then (negate n, negate d) else (n, d)

||| Exact division-free affine sum (`[0 : 0]` if either operand is non-affine).
public export
addProportion : Proportion -> Proportion -> Proportion
addProportion p1@(MkProportion n1 d1) p2@(MkProportion n2 d2) =
  if not (isAffineRatio p1 && isAffineRatio p2)
    then MkProportion 0 0
    else if d1 == d2
      then MkProportion (n1 + n2) d1
      else MkProportion (n1 * d2 + n2 * d1) (d1 * d2)

public export
subProportion : Proportion -> Proportion -> Proportion
subProportion p1 (MkProportion n2 d2) = addProportion p1 (MkProportion (negate n2) d2)

||| Exact division-free affine product (`[0 : 0]` if either operand is non-affine).
public export
mulProportion : Proportion -> Proportion -> Proportion
mulProportion p1@(MkProportion n1 d1) p2@(MkProportion n2 d2) =
  if not (isAffineRatio p1 && isAffineRatio p2)
    then MkProportion 0 0
    else MkProportion (n1 * n2) (d1 * d2)

||| Exact division-free affine quotient (`[0 : 0]` if either operand is non-affine or divisor is zero).
public export
divProportion : Proportion -> Proportion -> Proportion
divProportion p1@(MkProportion n1 d1) p2@(MkProportion n2 d2) =
  if not (isAffineRatio p1 && isAffineRatio p2) || boxIsZero n2
    then MkProportion 0 0
    else MkProportion (n1 * d2) (d1 * n2)

public export
cmpAffineProportion : Proportion -> Proportion -> Maybe Ordering
cmpAffineProportion p1 p2 =
  if not (isAffineRatio p1 && isAffineRatio p2)
    then Nothing
    else let (n1, d1) = normAffineSign p1
             (n2, d2) = normAffineSign p2
         in Just (compare (n1 * d2) (n2 * d1))

public export
propLt : Proportion -> Proportion -> Bool
propLt p1 p2 = cmpAffineProportion p1 p2 == Just LT

public export
propLe : Proportion -> Proportion -> Bool
propLe p1 p2 =
  case cmpAffineProportion p1 p2 of
    Just LT => True
    Just EQ => True
    _       => False

public export
propGt : Proportion -> Proportion -> Bool
propGt p1 p2 = propLt p2 p1

public export
propGe : Proportion -> Proportion -> Bool
propGe p1 p2 = propLe p2 p1

||| Total affine `Proportion` constructor mapping `den == 0` safely to `0 : 1`.
public export
safeAffineProp : BoxInt -> BoxInt -> Proportion
safeAffineProp num den = if boxIsZero den then MkProportion 0 1 else MkProportion num den

||| Sterling predicate certifying a finite affine `Proportion` inside `[0, 1]`.
public export
isUnitShare : Proportion -> Bool
isUnitShare p =
  isAffineRatio p && propGe p (MkProportion 0 1) && propLe p (MkProportion 1 1)

gcdBoxLoop : Nat -> BoxInt -> BoxInt -> BoxInt
gcdBoxLoop Z       a b = if boxIsZero b && a > 0 then a else 1
gcdBoxLoop (S rem) a b =
  if boxIsZero b
    then (if a <= 0 then 1 else a)
    else gcdBoxLoop rem b (modBox a b)

||| Normalizes an affine `Proportion` to positive denominator and lowest terms via fueled Euclidean GCD.
public export
reduceProportion : Proportion -> Proportion
reduceProportion p =
  if not (isAffineRatio p)
    then MkProportion 0 0
    else let (n, d) = normAffineSign p
             g      = gcdBoxLoop 512 (abs n) d
         in MkProportion (divBox n g) (divBox d g)

public export
Num Proportion where
  (+) = addProportion
  (*) = mulProportion
  fromInteger n = MkProportion (MkBoxInt n) 1

public export
Neg Proportion where
  negate (MkProportion n d) = if boxIsZero d then MkProportion 0 0 else MkProportion (negate n) d
  (-) = subProportion

||| Rational spread between vectors `u, v` under any symmetric nested `Box` metric `g`:
||| `s_g(u, v) = (Q_g(u) Q_g(v) - (<u, v>_g)^2) / (Q_g(u) * Q_g(v))`.
public export
spreadBetween : Ord k => Box (Box BoxInt k) k -> Box BoxInt k -> Box BoxInt k -> Proportion
spreadBetween g u v =
  let qU = metricQuadrance g u
      qV = metricQuadrance g v
      uv = metricDot g u v
  in MkProportion (qU * qV - uv * uv) (qU * qV)

||| Three vertex spreads `(s1, s2, s3)` opposite sides `(v2 - v1, v2, v1)` under metric `g`.
public export
triangleSpreads : Ord k => Box (Box BoxInt k) k -> (v1, v2 : Box BoxInt k) -> (Proportion, Proportion, Proportion)
triangleSpreads g v1 v2 =
  let v3 = subM v2 v1
  in (spreadBetween g v2 v3, spreadBetween g v1 v3, spreadBetween g v1 v2)

||| Rational cross `c_g(u, v) = (<u, v>_g)^2 / (Q_g(u) * Q_g(v)) = 1 - s_g(u, v)` (`= gamma^2` under `redMetric`).
public export
crossBetween : Ord k => Box (Box BoxInt k) k -> Box BoxInt k -> Box BoxInt k -> Proportion
crossBetween g u v =
  let qU = metricQuadrance g u
      qV = metricQuadrance g v
      uv = metricDot g u v
  in MkProportion (uv * uv) (qU * qV)

||| Intrinsic spread computed purely from triangle quadrances `(q1, q2, q3)` (coordinate-free).
public export
spreadFromQuadrances : (q1, q2, q3 : BoxInt) -> Proportion
spreadFromQuadrances q1 q2 q3 = MkProportion (quadreaPoly q1 q2 q3) (4 * q1 * q2)

||| Exact denominator-cleared test for Wildberger's Triple Spread Law across three affine `Proportion`s.
public export
isTripleSpreadClosed : Proportion -> Proportion -> Proportion -> Bool
isTripleSpreadClosed s1@(MkProportion n1 d1) s2@(MkProportion n2 d2) s3@(MkProportion n3 d3) =
  isAffineRatio s1 && isAffineRatio s2 && isAffineRatio s3 &&
  let a = n1 * d2 * d3
      b = n2 * d1 * d3
      c = n3 * d1 * d2
  in quadreaPoly a b c == 4 * n1 * n2 * n3 * d1 * d2 * d3

--------------------------------------------------------------------------------
-- 2. COMPILE-TIME `QTT 0` UNIVERSAL SPREAD LAW, CROSS LAW & TRIPLE SPREAD LAW
--------------------------------------------------------------------------------

||| Universal `QTT 0` proof of the **Spread Law** and **Cross Law** in arbitrary dimension and
||| under ANY symmetric bilinear metric `g` (`Z[g11, g12, g22]`):
|||   `4 * det(Gram_i) == A(Q1, Q2, Q3)` for all three vertices `i in {1, 2, 3}`,
|||   `(s1 / Q1 == s2 / Q2)` cleared of denominators, and
|||   `(Q1 + Q2 - Q3)^2 == 4 * Q1 * Q2 * (1 - s3)`.
public export
0 prfSpreadAndCrossLawUniversal :
  (let g11   = polyVar {n = 3} FZ
       g12   = polyVar {n = 3} (FS FZ)
       g22   = polyVar {n = 3} (FS (FS FZ))
       q1    = g11
       q2    = g22
       q3    = g11 - 2 * g12 + g22
       n3    = q1 * q2 - sq g12
       n2    = q1 * q3 - sq (g12 - g11)
       n1    = q2 * q3 - sq (g22 - g12)
       quadA = quadreaPoly q1 q2 q3
       cross = q1 + q2 - q3
   in (4 * n1 == quadA) &&
      (4 * n2 == quadA) &&
      (4 * n3 == quadA) &&
      (sq cross == 4 * (q1 * q2 - n3))) = True
prfSpreadAndCrossLawUniversal = Refl

||| Universal `QTT 0` proof of Wildberger's **Triple Spread Law** in BOTH Blue (Euclidean)
||| and Red (Minkowski Special Relativity / Einstein velocity addition) geometries over `Z[u, v]`:
||| `archimedesQuadrea s2 s3 s1 == 4 s1 s2 s3` cleared of common denominator `(1 + sig u^2)(1 + sig v^2)`.
public export
0 prfTripleSpreadBlueAndRedUniversal :
  (let u  = polyVar {n = 2} FZ
       v  = polyVar {n = 2} (FS FZ)
       aB = sq (v - u)
       bB = sq v * (1 + sq u)
       cB = sq u * (1 + sq v)
       aR = negate (sq (v - u))
       bR = negate (sq v) * (1 - sq u)
       cR = negate (sq u) * (1 - sq v)
   in (quadreaPoly bB cB aB == 4 * aB * sq u * sq v) &&
      (quadreaPoly bR cR aR == 4 * aR * sq u * sq v)) = True
prfTripleSpreadBlueAndRedUniversal = Refl

--------------------------------------------------------------------------------
-- 3. COORDINATE-FREE ORTHOGONAL REFLECTIONS & PLANAR DOUBLE-REFLECTION ROTORS
--------------------------------------------------------------------------------

||| Coordinate-free scaled `g`-orthogonal reflection matrix on active domain `dom`:
||| `H_g(u) = Q_g(u) * I_dom - 2 * (u >< g u)` over any `Ord k` (`H_g(u)^2 = Q_g(u)^2 * I_dom`).
||| (Historically: Householder reflection matrix.)
public export
reflectionMatrixOn :
  {0 uDom : Type} ->
  Ord k =>
  ZeroGroup uDom =>
  Box uDom k ->
  Box (Box BoxInt k) k ->
  Box BoxInt k ->
  Box (Box BoxInt k) k
reflectionMatrixOn dom g u =
  let gv = actNestedR g u
      qU = u <.> gv
  in subM (scaleM qU (idNestedOn dom)) (scaleM (MkBoxInt 2) (u >< gv))

||| Matrix-free scaled `g`-orthogonal reflection `v |-> Q_g(u) * v - 2 * <v, u>_g * u` over any `Ord k`.
||| (Historically: Householder reflection.)
public export
reflectVector : Ord k => Box (Box BoxInt k) k -> Box BoxInt k -> Box BoxInt k -> Box BoxInt k
reflectVector g u v =
  let gv = actNestedR g u
      qU = the BoxInt (u <.> gv)
      vg = the BoxInt (v <.> gv)
  in subM (scaleM qU v) (scaleM (MkBoxInt 2 * vg) u)

||| Coordinate-free orientation-preserving planar `SO(g)` / Lorentz rotor matrix `H_g(u2) * H_g(u1)`
||| on active domain `dom` over any `Ord k`, scaling `metricQuadrance g` by `(Q_g(u1) * Q_g(u2))^2`.
||| (Historically: Cartan-Dieudonne double-reflection rotor.)
public export
rotorMatrixOn :
  {0 uDom : Type} ->
  Ord k =>
  ZeroGroup uDom =>
  Box uDom k ->
  Box (Box BoxInt k) k ->
  (u1, u2 : Box BoxInt k) ->
  Box (Box BoxInt k) k
rotorMatrixOn dom g u1 u2 =
  composeNested (reflectionMatrixOn dom g u2) (reflectionMatrixOn dom g u1)

||| Matrix-free coordinate-free planar `SO(g)` / Lorentz rotor action `H_g(u2) (H_g(u1) v)` over any `Ord k`.
||| (Historically: Cartan-Dieudonne double-reflection rotor.)
public export
rotatePlanarVector : Ord k => Box (Box BoxInt k) k -> (u1, u2 : Box BoxInt k) -> Box BoxInt k -> Box BoxInt k
rotatePlanarVector g u1 u2 v = reflectVector g u2 (reflectVector g u1 v)

||| Five-way causal classification of a `2x2` nested `Box` frame.
public export
data CausalLorentzType
  = EllipticSpatialRotation
  | HyperbolicLorentzBoost
  | ParabolicNullRotation
  | InvolutionHalfTurn
  | SingularNullRotor

public export
Eq CausalLorentzType where
  EllipticSpatialRotation == EllipticSpatialRotation = True
  HyperbolicLorentzBoost  == HyperbolicLorentzBoost  = True
  ParabolicNullRotation   == ParabolicNullRotation   = True
  InvolutionHalfTurn      == InvolutionHalfTurn      = True
  SingularNullRotor       == SingularNullRotor       = True
  _                       == _                       = False

public export
Show CausalLorentzType where
  show EllipticSpatialRotation = "EllipticSpatialRotation"
  show HyperbolicLorentzBoost  = "HyperbolicLorentzBoost"
  show ParabolicNullRotation   = "ParabolicNullRotation"
  show InvolutionHalfTurn      = "InvolutionHalfTurn"
  show SingularNullRotor       = "SingularNullRotor"

||| Coordinate-free 5-way causal classification of a 2-key planar operator `(k0, k1) : (k, k)`
||| via discriminant `tr^2 - 4 * det` without division or `Fin 2` hardcoding.
public export
classifyPlaneOn : Ord k => (k, k) -> Box (Box BoxInt k) k -> CausalLorentzType
classifyPlaneOn (k0, k1) m =
  if k0 == k1 then SingularNullRotor
  else
    let dt = detOn (setBox k0 OneBit (singletonBox k1 OneBit)) m
        tr = lookupNestedBox k0 k0 m + lookupNestedBox k1 k1 m
    in if boxIsZero dt then SingularNullRotor
       else if boxIsZero tr then InvolutionHalfTurn
       else if 4 * dt > tr * tr then EllipticSpatialRotation
       else if 4 * dt < tr * tr then HyperbolicLorentzBoost
       else ParabolicNullRotation

--------------------------------------------------------------------------------
-- 4. GENERAL BIPARTITE GRADING, HEREDITARY HYPER-OPS & TRACE INVARIANTS
--------------------------------------------------------------------------------

||| Light-cone coordinate box `{ { [] : t + x } : 1, { [] : t - x } : 1 }` in `(RecBox BoxInt)`.
public export
lightConeRecBox : (t, x : BoxInt) -> RecBox BoxInt
lightConeRecBox t x =
  wrapRecBox (scalarKeyRecBox (t + x)) <+> wrapRecBox (scalarKeyRecBox (t - x))

public export
checkBlueRotorAndReflection : Bool
checkBlueRotorAndReflection =
  let uAll = tabulateFinBox {n = 3} (\_ => MkBoxInt 1)
      u1   = fromSeqBox {n = 3} [1, 0, 0]
      u2   = fromSeqBox {n = 3} [1, -1, 2]
      rotM = rotorMatrixOn uAll blueMetric u1 u2
      v0   = fromSeqBox {n = 3} [3, -2, 5]
      w0   = actNestedR rotM v0
      n1   = metricQuadrance blueMetric u1 * metricQuadrance blueMetric u2
      refl = reflectionMatrixOn uAll blueMetric uAll
  in (w0 == rotatePlanarVector blueMetric u1 u2 v0) &&
     (metricQuadrance blueMetric w0 == n1 * n1 * metricQuadrance blueMetric v0) &&
     isSymNested refl &&
     (actNestedR refl (actNestedR refl v0) == scaleM (MkBoxInt 9) v0) &&
     (reflectVector blueMetric uAll v0 == actNestedR refl v0)

public export
0 prfBlueRotorQuadranceAndReflection :
  FinScSpaceTime.Geometry.Projective.checkBlueRotorAndReflection = True
prfBlueRotorQuadranceAndReflection = Refl

public export
checkRedBoost4D : Bool
checkRedBoost4D =
  let e0 = fromSeqBox {n = 4} [1, 0, 0, 0]
      u2 = fromSeqBox {n = 4} [3, 1, 0, 0]
      wB = rotatePlanarVector (redMetric {n = 4}) e0 u2 e0
  in (wB == fromSeqBox {n = 4} [10, 6, 0, 0]) &&
     (metricQuadrance (redMetric {n = 4}) wB == 64) &&
     (MkProportion (lookupBox (FS FZ) wB) (lookupBox FZ wB) == MkProportion 3 5)

public export
0 prfRedBoostFromPythTriple :
  FinScSpaceTime.Geometry.Projective.checkRedBoost4D = True
prfRedBoostFromPythTriple = Refl

||| Coordinate-free `QTT 0` check on arbitrary `(RecBox BoxInt)` (`BoxNat`-style keys) and `Fin 3` operators:
||| `detOn` multiplicativity, null-swap nilpotency `(S - J)^2 = 0` on any pair `(k0, k1)`, and 5-way causal classification.
public export
0 prfGeneralDetAndPlanarClassification :
  (let k0 = the (RecBox BoxInt) emptyRecBox
       k1 = wrapRecBox k0
       k2 = wrapRecBox k1
       ks = setBox k0 OneBit (setBox k1 OneBit (singletonBox k2 OneBit))
       sK = twoKeySwap k0 k1
       jK = twoKeySkew k0 k1
       nilK = subM sK jK
       mA = fromListNestedBox [(k0, k0, MkBoxInt 2), (k0, k1, MkBoxInt 1), (k1, k1, MkBoxInt 3), (k2, k2, MkBoxInt (-2)), (k2, k0, MkBoxInt 1)]
       mB = fromListNestedBox [(k0, k0, MkBoxInt 1), (k1, k0, MkBoxInt 4), (k1, k1, MkBoxInt 2), (k1, k2, MkBoxInt (-1)), (k2, k2, MkBoxInt 3)]
       mAB = composeNested mB mA
       idK = twoKeyId k0 k1
       opEll = scaleM (MkBoxInt 2) idK <+> jK
       opHyp = scaleM (MkBoxInt 2) idK <+> twoKeyDiag k0 k1
       opPar = scaleM (MkBoxInt 3) idK <+> scaleM (MkBoxInt 2) sK <+> scaleM (MkBoxInt 2) jK
       opInv = jK
       opSng = idK <+> sK
   in (detOn ks mAB == detOn ks mA * detOn ks mB) &&
      (composeNested nilK nilK == BoxLeaf) &&
      (map (classifyPlaneOn (k0, k1)) [opEll, opHyp, opPar, opInv, opSng] ==
        [ EllipticSpatialRotation, HyperbolicLorentzBoost, ParabolicNullRotation
        , InvolutionHalfTurn, SingularNullRotor ]) &&
      (composeNested (twoKeyDiag k0 k1) (twoKeyDiag k0 k1) == idK)) = True
prfGeneralDetAndPlanarClassification = Refl

||| Coordinate-free `Z_2` bipartite sectoring (`filterNestedBox` collapsing to `partitionDiagOffNested`
||| on any 2-key chart), `scaleChildrenRecBox (-1)` child-exponent inversion, and `caretNestedRecBox` null/interior pairing.
public export
checkGeneralZ2AndCaretLaw : Bool
checkGeneralZ2AndCaretLaw =
  let k0 = the (RecBox BoxInt) emptyRecBox
      k1 = wrapRecBox k0
      k2 = wrapRecBox k1
      k3 = wrapRecBox k2
      isEven : (RecBox BoxInt) -> Bool
      isEven k = (k == k0) || (k == k2)
      evenF = \r, c => isEven r == isEven c
      oddF  = \r, c => isEven r /= isEven c
      m1 = fromListNestedBox
             [(k0, k0, MkBoxInt 2), (k0, k1, MkBoxInt (-1)), (k1, k2, MkBoxInt 3), (k2, k2, MkBoxInt 4), (k3, k0, MkBoxInt 1), (k3, k3, MkBoxInt (-2))]
      m2 = fromListNestedBox
             [(k0, k2, MkBoxInt 5), (k1, k0, MkBoxInt 2), (k1, k3, MkBoxInt (-3)), (k2, k1, MkBoxInt 1), (k3, k3, MkBoxInt 3)]
      e1 = filterNestedBox evenF m1
      o1 = filterNestedBox oddF  m1
      e2 = filterNestedBox evenF m2
      o2 = filterNestedBox oddF  m2
      eeOk = filterNestedBox oddF  (composeNested e1 e2) == BoxLeaf
      ooOk = filterNestedBox oddF  (composeNested o1 o2) == BoxLeaf
      eoOk = filterNestedBox evenF (composeNested e1 o2) == BoxLeaf
      oeOk = filterNestedBox evenF (composeNested o1 e2) == BoxLeaf
      p2A = fromListNestedBox [(k0, k0, MkBoxInt 2), (k0, k1, MkBoxInt (-1)), (k1, k0, MkBoxInt 3), (k1, k1, MkBoxInt 5)]
      twoKeyCollapse =
        let (dP, oP) = partitionDiagOffNested p2A
        in (dP == filterNestedBox evenF p2A) && (oP == filterNestedBox oddF p2A)
      x   = wrapRecBox (scalarKeyRecBox 1)
      xIn = scaleChildrenRecBox (-1) x
      sw  = wrapRecBox (scalarKeyRecBox 2) <+> wrapRecBox (scalarKeyRecBox (-3))
      lc0 = lightConeRecBox 3 3
      lc1 = lightConeRecBox 3 2
      n0  = caretNestedRecBox lc0 lc0
      n1  = caretNestedRecBox lc1 lc1
  in eeOk && ooOk && eoOk && oeOk && twoKeyCollapse &&
     (x * xIn == 1) &&
     (scaleChildrenRecBox (-1) (scaleChildrenRecBox (-1) sw) == sw) &&
     (fst n0 /= emptyRecBox) &&
     (fst n1 == emptyRecBox) &&
     (snd n1 == caretRecBox lc1 lc1)

public export
0 prfGeneralZ2AndCaretLaw : FinScSpaceTime.Geometry.Projective.checkGeneralZ2AndCaretLaw = True
prfGeneralZ2AndCaretLaw = Refl

public export
checkProportionFieldOps : Bool
checkProportionFieldOps =
  let a    = MkProportion 2 3
      b    = MkProportion 4 5
      zero = MkProportion 0 1
      bad  = MkProportion 0 0
      red  = reduceProportion (MkProportion (-12) (-18))
  in ((a * b) == MkProportion 8 15) &&
     (((a + b) - b) == a) &&
     ((2 * a) == (a + a)) &&
     (divProportion (a * b) b == a) &&
     (red == a) &&
     (red.propNum == 2) &&
     (red.propDen == 3) &&
     (divProportion a zero == bad) &&
     ((a * bad) == bad)

public export
0 prfProportionFieldOps : FinScSpaceTime.Geometry.Projective.checkProportionFieldOps = True
prfProportionFieldOps = Refl
