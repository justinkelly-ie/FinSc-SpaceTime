module FinScSpaceTime.TimeStream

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
0 prfElementaryPolarityTwo : FinScSpaceTime.TimeStream.elementaryPolarityCount = 2
prfElementaryPolarityTwo = Refl

||| First-class constructivist Goh bound indexed directly by model capacity.
public export
record GohBound (0 capacity : Nat) where
  constructor MkGohBound
  boundSteps : Nat

public export
Eq (GohBound cap) where
  (MkGohBound s1) == (MkGohBound s2) = s1 == s2

public export
Show (GohBound cap) where
  show (MkGohBound s) = "GohBound(" ++ show s ++ " steps)"

||| Existential model-indexed `GohBound` envelope for streams whose active capacity is
||| derived dynamically from a `RecBox c` support summary.
public export
data AnyGohBound : Type where
  MkAnyGohBound : (capacity : Nat) -> GohBound capacity -> AnyGohBound

public export
Eq AnyGohBound where
  (MkAnyGohBound c1 b1) == (MkAnyGohBound c2 b2) = c1 == c2 && b1.boundSteps == b2.boundSteps

public export
Show AnyGohBound where
  show (MkAnyGohBound cap gb) = "AnyGohBound(cap=" ++ show cap ++ ", steps=" ++ show gb.boundSteps ++ ")"

||| Uncapped intrinsic self-bound extractor deriving `cap = nnz + S maxDeg` directly
||| from a `RecBox c` without requiring an external capacity ceiling.
public export
selfBoundOfRecBox : MultisetWeight c => RecBox c -> (AnyGohBound, Nat)
selfBoundOfRecBox m =
  let treeBound  = powNatNum elementaryPolarityCount (recBoxTreeHeight m)
      stats      = collectSupportStats m
      cap        = suppNnz stats + S (suppMaxDeg stats)
      ySteps     = gohBoundNat cap
      yieldBound = MkGohBound ySteps
      stepBudget = ySteps + treeBound + suppNnz stats
  in (MkAnyGohBound cap yieldBound, stepBudget)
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

------------------------------------------------------------------------
-- 3. STREAM STEP, TIME STREAM & LOCAL BRESENHAM PACING
------------------------------------------------------------------------

||| What happens at a single tick `n` of a TimeStream:
||| - `StreamDone`  : Stream has naturally terminated (quiescent completion)
||| - `StreamSkip`  : Vacuum annihilation (`[+1, -1] = []`) or silent tick
|||                   (consumes 1 `stepBudget`, 0 `GohBound`)
||| - `StreamYield` : Emits an active multiset term/delta
|||                   (consumes 1 `stepBudget` and `yieldCost` of `GohBound`)
public export
data StreamStep : (a : Type) -> Type where
  StreamDone  : StreamStep a
  StreamSkip  : StreamStep a
  StreamYield : (term : a) -> StreamStep a

public export
Eq a => Eq (StreamStep a) where
  StreamDone      == StreamDone      = True
  StreamSkip      == StreamSkip      = True
  (StreamYield x) == (StreamYield y) = x == y
  _               == _               = False

public export
Show a => Show (StreamStep a) where
  show StreamDone      = "StreamDone"
  show StreamSkip      = "StreamSkip"
  show (StreamYield x) = "StreamYield(" ++ show x ++ ")"

||| A Time-indexed ongoing sequence / stream starting at `startTick`.
||| (Wildberger's `OnSeq` indexed by `Time` with `StreamStep` transitions).
public export
record TimeStream (0 t : Time) (a : Type) where
  constructor MkTimeStream
  startTick : Nat
  stepAt    : Nat -> StreamStep a

||| Local exact integer Bresenham pacing step with base tick budget `budget > 0`,
||| nonnegative local load `load`, and signed pacing balance `bal` (`MkBoxInt 0` at zero load).
public export
paceStreamStep : (budget : BoxInt) -> (load : BoxInt) -> (bal : BoxInt) -> (StreamStep (), BoxInt)
paceStreamStep budget load bal =
  if budget <= 0
    then (StreamYield (), 0)
    else
      let c     = if load < 0 then 0 else load
          nextB = bal + c
      in if nextB <= budget
           then (StreamYield (), if nextB < 0 then 0 else nextB)
           else (StreamSkip, bal - budget)

||| Evaluates `subTicks` consecutive Bresenham pacing steps, returning `(yields, skips, finalBalance)`.
public export
paceStreamSteps : (subTicks : Nat) -> (budget, load, bal : BoxInt) -> (Nat, Nat, BoxInt)
paceStreamSteps Z     _      _    bal = (0, 0, bal)
paceStreamSteps ticks budget load bal =
  if budget <= 0 || (load <= 0 && bal <= 0)
    then (ticks, 0, 0)
    else go ticks bal 0 0
  where
    go : Nat -> BoxInt -> Nat -> Nat -> (Nat, Nat, BoxInt)
    go Z       curB yAcc sAcc = (yAcc, sAcc, curB)
    go (S rem) curB yAcc sAcc =
      case paceStreamStep budget load curB of
        (StreamYield _, nxtB) => go rem nxtB (S yAcc) sAcc
        (StreamSkip,    nxtB) => go rem nxtB yAcc (S sAcc)
        (StreamDone,    nxtB) => go rem nxtB yAcc sAcc

------------------------------------------------------------------------
-- 4. BOUND EXHAUSTION & TIME-HORIZON FREEZE-OUT
------------------------------------------------------------------------

||| Termination classification when a `TimeStream` halts and freezes out into `StaticTime`.
public export
data StreamFreezeReason : Type where
  YieldExhausted     : StreamFreezeReason
  StepHorizonReached : StreamFreezeReason
  NaturalCompletion  : StreamFreezeReason

public export
Eq StreamFreezeReason where
  YieldExhausted     == YieldExhausted     = True
  StepHorizonReached == StepHorizonReached = True
  NaturalCompletion  == NaturalCompletion  = True
  _                  == _                  = False

public export
Show StreamFreezeReason where
  show YieldExhausted     = "YieldExhausted"
  show StepHorizonReached = "StepHorizonReached"
  show NaturalCompletion  = "NaturalCompletion"

||| Canonical frozen `StaticTime (- cast g) (cast cap)` horizon at retrograde depth `g` and capacity `cap`.
public export
frozenHorizonTime : (g, cap : Nat) -> Time
frozenHorizonTime g cap = StaticTime (- cast g) (cast cap)

public export
0 prfSolidifiedHorizonValid :
  (FinScSpaceTime.TimeStream.isValidTime (FinScSpaceTime.TimeStream.frozenHorizonTime 0 0) &&
   FinScSpaceTime.TimeStream.isValidTime (FinScSpaceTime.TimeStream.frozenHorizonTime 3 10)) = True
prfSolidifiedHorizonValid = Refl

||| Certified static relic produced when a dynamic `TimeStream` exhausts its bound
||| or completes at retrograde depth `g` (`RetroTime g`) and capacity `cap` (`BoundedTime cap`).
public export
record SolidifiedStream (0 frozenTime : Time) (0 cap : Nat) (a : Type) where
  constructor MkSolidifiedStream
  relicState     : a
  freezeReason   : StreamFreezeReason
  freezeTick     : Nat
  yieldsConsumed : Nat
  stepsConsumed  : Nat
  remainingYield : GohBound cap
  remainingSteps : Nat

public export
(Eq a) => Eq (SolidifiedStream t cap a) where
  s1 == s2 =
    s1.relicState == s2.relicState &&
    s1.freezeReason == s2.freezeReason &&
    s1.freezeTick == s2.freezeTick &&
    s1.yieldsConsumed == s2.yieldsConsumed &&
    s1.stepsConsumed == s2.stepsConsumed &&
    s1.remainingYield == s2.remainingYield &&
    s1.remainingSteps == s2.remainingSteps

public export
Show a => Show (SolidifiedStream t cap a) where
  show s =
    "SolidifiedStream(state=" ++ show s.relicState ++
    ", reason=" ++ show s.freezeReason ++
    ", tick=" ++ show s.freezeTick ++
    ", yields=" ++ show s.yieldsConsumed ++
    ", steps=" ++ show s.stepsConsumed ++
    ", remYield=" ++ show s.remainingYield ++
    ", remSteps=" ++ show s.remainingSteps ++ ")"

||| Stateful Streaming Freeze-Out Evaluator over an initial state `initA : a` populated at `t = 0`.
public export
freezeStateStreamWith :
  {0 cap     : Nat} ->
  (g          : Nat) ->
  (yieldBound : GohBound cap) ->
  (stepBudget : Nat) ->
  (stepFn     : a -> (StreamStep a, Nat, Nat)) ->
  (initA      : a) ->
  (SolidifiedStream (StaticTime (- cast g) (cast cap)) cap a, Nat)
freezeStateStreamWith g yieldBound stepBudget stepFn initA =
  loop yieldBound.boundSteps stepBudget 0 0 0 0 initA
  where
    loop : (yRem, sRem, currTick, yUsed, sUsed, skAcc : Nat) ->
           (acc : a) ->
           (SolidifiedStream (StaticTime (- cast g) (cast cap)) cap a, Nat)
    loop yRem Z currTick yUsed sUsed skAcc acc =
      (MkSolidifiedStream acc StepHorizonReached currTick yUsed sUsed (MkGohBound yRem) 0, skAcc)
    loop yRem (S sRem) currTick yUsed sUsed skAcc acc =
      case stepFn acc of
        (StreamDone, _, sk) =>
          (MkSolidifiedStream acc NaturalCompletion currTick yUsed sUsed (MkGohBound yRem) (S sRem), skAcc + sk)
        (StreamSkip, _, sk) =>
          loop yRem sRem (S currTick) yUsed (S sUsed) (skAcc + sk) acc
        (StreamYield nxt, yCost, sk) =>
          if yRem < yCost
            then (MkSolidifiedStream acc YieldExhausted currTick yUsed sUsed (MkGohBound yRem) (S sRem), skAcc)
            else loop (minus yRem yCost) sRem (S currTick) (yUsed + yCost) (S sUsed) (skAcc + sk) nxt

||| Decoupled Yield/Step Freeze-Out Evaluator over any `TimeStream t a`.
public export
freezeTimeStreamWith :
  {0 t   : Time} ->
  {0 cap : Nat} ->
  (g          : Nat) ->
  (yieldBound : GohBound cap) ->
  (stepBudget : Nat) ->
  (combine    : a -> a -> a) ->
  (initAcc    : a) ->
  TimeStream t a ->
  SolidifiedStream (StaticTime (- cast g) (cast cap)) cap a
freezeTimeStreamWith g yieldBound stepBudget combine initAcc (MkTimeStream start at) =
  let (r, _) = freezeStateStreamWith g yieldBound stepBudget
                 (\(tk, acc) =>
                    case at tk of
                      StreamDone       => (StreamDone, 0, 0)
                      StreamSkip       => (StreamYield (S tk, acc), 0, 1)
                      StreamYield term => (StreamYield (S tk, combine term acc), 1, 0))
                 (start, initAcc)
  in MkSolidifiedStream (snd r.relicState) r.freezeReason (fst r.relicState)
                        r.yieldsConsumed r.stepsConsumed r.remainingYield r.remainingSteps

------------------------------------------------------------------------
-- 5. SPACETIME ZOOM PROJECTIONS (`zoomTime` & `zoomSpace`)
------------------------------------------------------------------------

||| Horizontal Time/Scale zoom (`alpha^shift * m`) assigning horizontal key shift to `Time`.
public export
zoomTime : MultisetWeight c => (shift : RecBox c) -> RecBox c -> RecBox c
zoomTime = shiftKeysRecBox

||| Vertical Space zoom (`wrapRecBox` / `unwrapRecBox`) assigning bracket depth to `Space`.
public export
zoomSpace : (MultisetWeight c, MultisetWeight d) => (shift : RecBox c) -> RecBox d -> RecBox d
zoomSpace = shiftDepthRecBox
