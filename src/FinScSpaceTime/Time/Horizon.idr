module FinScSpaceTime.Time.Horizon

import Data.Nat
import FinScBox

%default total

------------------------------------------------------------------------
-- 1. INTRINSIC `GohBound` DERIVATION & SELF-BOUNDING ON `RecBox c`
------------------------------------------------------------------------

||| Full symmetric 1D motion tick `(x^(-1) + 1) * (x^(+1) + 1) = x^(-1) + 2*x^0 + x^(+1)` in `Box BoxInt SignedCoord`.
public export
symmetricMotionTick : Box BoxInt SignedCoord
symmetricMotionTick = (singletonBox (NegZ 0) 1 + 1) * (singletonBox (PosZ 0) 1 + 1)

||| Fundamental binary polarity count (`2`) extracted directly as pure Peano `Nat`
||| from the two opposing non-origin poles (`-1` and `+1`) of `symmetricMotionTick`
||| inside the `Box` algebra—zero `integerToNat` / `assert_total`, pure `Refl` reduction.
public export
elementaryPolarityCount : Nat
elementaryPolarityCount = boxNonZeroCount (filterBox (/= ZeroZ) symmetricMotionTick)

||| Compile-time audit verifying `elementaryPolarityCount` reduces definitionally to `2`.
public export
0 prfElementaryPolarityTwo : FinScSpaceTime.Time.Horizon.elementaryPolarityCount = 2
prfElementaryPolarityTwo = Refl

||| Intrinsic 2-key product sub-tick count (`2 * 2 = 4`) derived from `elementaryPolarityCount`.
public export
gohSubTicks : Nat
gohSubTicks = elementaryPolarityCount * elementaryPolarityCount

||| Intrinsic sub-tick Pythagorean generator `4 * 2 = 8` (`(63, 16, 65)`), subdividing `(3, 4, 5)` (`m = 2`) across `gohSubTicks`.
public export
gohBaseGenerator : BoxInt
gohBaseGenerator = cast (gohSubTicks * elementaryPolarityCount)

public export
0 prfGohSubTicksFour : FinScSpaceTime.Time.Horizon.gohSubTicks = 4
prfGohSubTicksFour = Refl

||| First-class constructivist Goh yield bound (`Nat` capacity alias).
public export
GohBound : Type
GohBound = Nat

||| Shared intrinsic `(yieldBound, stepBudget)` formula from `(treeHeight, nnz, maxDeg)`.
public export
selfBoundFromStats : (treeH, nnz, maxDeg : Nat) -> (GohBound, Nat)
selfBoundFromStats treeH nnz maxDeg =
  let treeBound  = powNatNum elementaryPolarityCount treeH
      cap        = nnz + S maxDeg
      ySteps     = gohBoundNat cap
      stepBudget = ySteps + treeBound + nnz
  in (ySteps, stepBudget)
  where
    gohBoundNat : Nat -> Nat
    gohBoundNat Z     = S Z
    gohBoundNat (S k) = S k + half k + elementaryPolarityCount

||| Uncapped intrinsic self-bound extractor deriving `cap = nnz + S maxDeg` directly from `RecBox c`.
public export
selfBoundOfRecBox : MultisetWeight c => RecBox c -> (GohBound, Nat)
selfBoundOfRecBox m =
  let stats = collectSupportStats m
  in selfBoundFromStats (recBoxTreeHeight m) (suppNnz stats) (suppMaxDeg stats)

||| Uncapped intrinsic self-bound extractor deriving `cap = nnz + S maxDeg` directly from `PolyNumber`.
public export
selfBoundOfPoly : PolyNumber -> (GohBound, Nat)
selfBoundOfPoly p =
  selfBoundFromStats (boxHeight p) (boxNonZeroCount p) (polyDegree p)

------------------------------------------------------------------------
-- 2. TIME HORIZONS OVER THE INTEGER AXIS Z
------------------------------------------------------------------------

||| Exhaustive classification of Time & Scale horizons over the integer axis Z:
public export
data Time : Type where
  ||| 1. Fixed compact interval [low, high] known at compile time
  StaticTime     : (low : BoxInt) -> (high : BoxInt) -> Time
  ||| 2. Forward causal ray [0, cap] governed by runtime `GohBound`
  BoundedTime    : (cap : Nat) -> Time
  ||| 3. Backward UV ray [-cap, 0] governed by runtime `GohBound`
  RetroTime      : (cap : Nat) -> Time
  ||| 4. Sliding causal interval [t - win, t] of fixed width `win`
  WindowedTime   : (win : Nat) -> Time
  ||| 5. Causal ray starting at Tick 0 with no preset upper bound (productive on demand)
  OpenFuture     : Time
  ||| 6. Two-sided stream with no preset lower or upper bound (productive in both directions)
  BilateralTime  : Time

public export
Eq Time where
  (StaticTime l1 h1)     == (StaticTime l2 h2)     = l1 == l2 && h1 == h2
  (BoundedTime c1)       == (BoundedTime c2)       = c1 == c2
  (RetroTime c1)         == (RetroTime c2)         = c1 == c2
  (WindowedTime w1)      == (WindowedTime w2)      = w1 == w2
  OpenFuture             == OpenFuture             = True
  BilateralTime          == BilateralTime          = True
  _                      == _                      = False

public export
Show Time where
  show (StaticTime l h) = "StaticTime(" ++ show l ++ ", " ++ show h ++ ")"
  show (BoundedTime c)  = "BoundedTime(" ++ show c ++ ")"
  show (RetroTime g)    = "RetroTime(" ++ show g ++ ")"
  show (WindowedTime w) = "WindowedTime(" ++ show w ++ ")"
  show OpenFuture       = "OpenFuture"
  show BilateralTime    = "BilateralTime"

||| Sterling recognition predicate certifying `low <= high` on compact `StaticTime low high`.
public export
isValidTime : Time -> Bool
isValidTime (StaticTime low high) = low <= high
isValidTime _                     = True

||| Canonical frozen `StaticTime (- cast g) (cast cap)` horizon at retrograde depth `g` and capacity `cap`.
public export
frozenHorizonTime : (g, cap : Nat) -> Time
frozenHorizonTime g cap = StaticTime (- cast g) (cast cap)

public export
0 prfSolidifiedHorizonValid :
  (FinScSpaceTime.Time.Horizon.isValidTime (FinScSpaceTime.Time.Horizon.frozenHorizonTime 0 0) &&
   FinScSpaceTime.Time.Horizon.isValidTime (FinScSpaceTime.Time.Horizon.frozenHorizonTime 3 10)) = True
prfSolidifiedHorizonValid = Refl
