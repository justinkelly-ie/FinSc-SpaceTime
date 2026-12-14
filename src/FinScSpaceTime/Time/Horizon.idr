module FinScSpaceTime.Time.Horizon

import Data.Nat
import FinScBox

%default total

------------------------------------------------------------------------
-- 1. INTRINSIC `GohBound` DERIVATION & SELF-BOUNDING ON `RecBox c`
------------------------------------------------------------------------

||| Full symmetric motion tick (`(alpha^(-1) + 1) * (alpha^(+1) + 1) = alpha^(-1) + 2*alpha^0 + alpha^(+1)`).
public export
symmetricMotionTick : RecBox BoxInt
symmetricMotionTick = (wrapRecBox (scalarKeyRecBox (-1)) + 1) * (wrapRecBox (scalarKeyRecBox 1) + 1)

||| Fundamental binary polarity count (`2`) extracted directly as pure Peano `Nat`
||| from the two opposing non-origin poles (`-1` and `+1`) of `symmetricMotionTick`
||| inside the multiset algebra—zero `integerToNat` / `assert_total`, pure `Refl` reduction.
public export
elementaryPolarityCount : Nat
elementaryPolarityCount = recBoxNodeCount (filterRecBox (/= emptyRecBox) symmetricMotionTick)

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

||| First-class constructivist Goh yield bound.
public export
record GohBound where
  constructor MkGohBound
  boundSteps : Nat

public export
Eq GohBound where
  (MkGohBound s1) == (MkGohBound s2) = s1 == s2

public export
Show GohBound where
  show (MkGohBound s) = "GohBound(" ++ show s ++ " steps)"

||| Uncapped intrinsic self-bound extractor deriving `cap = nnz + S maxDeg` directly
||| from a `RecBox c` without requiring an external capacity ceiling.
public export
selfBoundOfRecBox : MultisetWeight c => RecBox c -> (GohBound, Nat)
selfBoundOfRecBox m =
  let treeBound  = powNatNum elementaryPolarityCount (recBoxTreeHeight m)
      stats      = collectSupportStats m
      cap        = suppNnz stats + S (suppMaxDeg stats)
      ySteps     = gohBoundNat cap
      stepBudget = ySteps + treeBound + suppNnz stats
  in (MkGohBound ySteps, stepBudget)
  where
    gohBoundNat : Nat -> Nat
    gohBoundNat Z     = S Z
    gohBoundNat (S k) = S k + half k + elementaryPolarityCount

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

------------------------------------------------------------------------
-- 3. SPACETIME ZOOM PROJECTIONS & ZERO-SUM ZOOM-SPEC CODEC
------------------------------------------------------------------------

||| Horizontal Time/Scale zoom (`alpha^shift * m`) assigning horizontal key shift to `Time`.
public export
zoomTime : MultisetWeight c => (shift : RecBox c) -> RecBox c -> RecBox c
zoomTime = shiftKeysRecBox

||| Vertical Space zoom (`wrapRecBox` / `unwrapRecBox`) assigning bracket depth to `Space`.
public export
zoomSpace : (MultisetWeight c, MultisetWeight d) => (shift : RecBox c) -> RecBox d -> RecBox d
zoomSpace = shiftDepthRecBox

||| Applies horizontal `zoomTime timeShift` followed by vertical `zoomSpace spaceShift` (short-circuiting `[]`).
public export
applyZoom : MultisetWeight c => (spaceShift, timeShift : RecBox c) -> RecBox c -> RecBox c
applyZoom spaceShift timeShift m =
  let tShifted = if isEmptyRecBox timeShift then m else zoomTime timeShift m
  in if isEmptyRecBox spaceShift then tShifted else zoomSpace spaceShift tShifted

||| Reverses a zoom transformation by applying `-spaceShift` vertically before `-timeShift` horizontally.
public export
invertZoom : MultisetWeight c => (spaceShift, timeShift : RecBox c) -> RecBox c -> RecBox c
invertZoom spaceShift timeShift m =
  let sUnshifted = if isEmptyRecBox spaceShift then m else zoomSpace (negateRecBox spaceShift) m
  in if isEmptyRecBox timeShift then sUnshifted else zoomTime (negateRecBox timeShift) sUnshifted

||| Packs `(spaceShift, timeShift, payload)` into one 0D zero-sum `RecBox BoxInt`
||| (`{{spaceShift: +1}: +1, {timeShift: +2}: +2, {payload: -3}: -3}`, net sum = 0).
public export
packZoomSpec : (spaceShift, timeShift, payload : RecBox BoxInt) -> RecBox BoxInt
packZoomSpec sShift tShift payload =
  singletonRecBox (singletonRecBox sShift 1) 1 <+>
  singletonRecBox (singletonRecBox tShift 2) 2 <+>
  singletonRecBox (singletonRecBox payload (-3)) (-3)

||| Extracts `(spaceShift, timeShift, payload)` in O(1) top-level dispatch from a `packZoomSpec` multiset.
public export
unpackZoomSpec : RecBox BoxInt -> Maybe (RecBox BoxInt, RecBox BoxInt, RecBox BoxInt)
unpackZoomSpec spec =
  if recBoxNodeCount spec /= 3
    then Nothing
    else
      let (ms, mt, mp) =
            foldRecBox
              (\k, w, (accS, accT, accP) =>
                 if w == 1 then (extractSignedWrap 1 k, accT, accP)
                 else if w == 2 then (accS, extractSignedWrap 2 k, accP)
                 else if w == (-3) then (accS, accT, extractSignedWrap (-3) k)
                 else (accS, accT, accP))
              (Nothing, Nothing, Nothing)
              spec
      in case (ms, mt, mp) of
           (Just s, Just t, Just p) => Just (s, t, p)
           _                        => Nothing

public export
0 prfZoomSpecRoundTrip :
  (let p1 = FinScSpaceTime.Time.Horizon.packZoomSpec
              (FinScBox.RecBox.blackShift 1)
              (FinScBox.RecBox.redShift 2)
              FinScBox.RecBox.sampleUnitPairRecBox
       p0 = FinScSpaceTime.Time.Horizon.packZoomSpec
              FinScBox.RecBox.emptyRecBox
              FinScBox.RecBox.emptyRecBox
              FinScBox.RecBox.emptyRecBox
   in (FinScBox.RecBox.totalMassRecBox p1 == 0) &&
      (FinScBox.RecBox.totalMassRecBox p0 == 0) &&
      (FinScSpaceTime.Time.Horizon.unpackZoomSpec p1 ==
         Just (FinScBox.RecBox.blackShift 1, FinScBox.RecBox.redShift 2, FinScBox.RecBox.sampleUnitPairRecBox)) &&
      (FinScSpaceTime.Time.Horizon.unpackZoomSpec p0 ==
         Just (FinScBox.RecBox.emptyRecBox, FinScBox.RecBox.emptyRecBox, FinScBox.RecBox.emptyRecBox))) = True
prfZoomSpecRoundTrip = Refl

public export
0 prfInvertZoomRoundTrip :
  (FinScSpaceTime.Time.Horizon.invertZoom
     (FinScBox.RecBox.blackShift 1)
     (FinScBox.RecBox.blackShift 2)
     (FinScSpaceTime.Time.Horizon.applyZoom
        (FinScBox.RecBox.blackShift 1)
        (FinScBox.RecBox.blackShift 2)
        FinScBox.RecBox.sampleUnitPairRecBox)
   == FinScBox.RecBox.sampleUnitPairRecBox) = True
prfInvertZoomRoundTrip = Refl
