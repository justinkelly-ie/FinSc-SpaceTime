module FinScSpaceTime.Time.Stream

import Data.Nat
import FinScBox
import public FinScSpaceTime.Time.Horizon

%default total

------------------------------------------------------------------------
-- 1. STREAM STEP, STREAM & GENERIC BOX STREAMING
------------------------------------------------------------------------

||| What happens at a single tick `n` of a `Stream`:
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
record Stream (0 t : Time) (a : Type) where
  constructor MkStream
  startTick : Nat
  stepAt    : Nat -> StreamStep a

||| Streams entries of a `Nat`-keyed `Box a Nat` across ticks `d = 1..n` (`StreamSkip` when `isSkip v`).
public export
streamNatBox : (defVal : a) -> (isSkip : a -> Bool) -> (n : Nat) -> Box a Nat -> Stream OpenFuture a
streamNatBox defVal isSkip n tbl =
  MkStream 1 (\d =>
    if d == 0 || d > n
      then StreamDone
      else let v = lookupWithDefault defVal (compare d) tbl
           in if isSkip v then StreamSkip else StreamYield v)

------------------------------------------------------------------------
-- 2. LOCAL EXACT INTEGER BRESENHAM PACING
------------------------------------------------------------------------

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
-- 3. BOUND EXHAUSTION & TIME-HORIZON FREEZE-OUT
------------------------------------------------------------------------

||| Termination classification when a `Stream` halts and freezes out into a static relic.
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

||| Channels indexing `StreamStats` inside `SolidifiedStream`.
public export
data StreamStatChannel
  = FreezeTick
  | YieldsUsed
  | StepsUsed
  | SkipsUsed
  | RemYield
  | RemSteps

public export
Eq StreamStatChannel where
  FreezeTick == FreezeTick = True
  YieldsUsed == YieldsUsed = True
  StepsUsed  == StepsUsed  = True
  SkipsUsed  == SkipsUsed  = True
  RemYield   == RemYield   = True
  RemSteps   == RemSteps   = True
  _          == _          = False

public export
Ord StreamStatChannel where
  compare a b = compare (rank a) (rank b)
    where
      rank : StreamStatChannel -> Nat
      rank FreezeTick = 0
      rank YieldsUsed = 1
      rank StepsUsed  = 2
      rank SkipsUsed  = 3
      rank RemYield   = 4
      rank RemSteps   = 5

public export
Show StreamStatChannel where
  show FreezeTick = "tick"
  show YieldsUsed = "yields"
  show StepsUsed  = "steps"
  show SkipsUsed  = "skips"
  show RemYield   = "remYield"
  show RemSteps   = "remSteps"

||| Labeled `Box` counters summarizing a frozen `Stream` execution.
public export
StreamStats : Type
StreamStats = Box BoxInt StreamStatChannel

public export
mkStreamStats : (tick, yields, steps, skips, remYield, remSteps : Nat) -> StreamStats
mkStreamStats tk ys st sk ry rs =
  fromListBox
    [ (FreezeTick, cast tk)
    , (YieldsUsed, cast ys)
    , (StepsUsed,  cast st)
    , (SkipsUsed,  cast sk)
    , (RemYield,   cast ry)
    , (RemSteps,   cast rs)
    ]

||| Certified static relic produced when a dynamic `Stream` exhausts its bound or completes.
public export
record SolidifiedStream (a : Type) where
  constructor MkSolidifiedStream
  relicState   : a
  freezeReason : StreamFreezeReason
  streamStats  : StreamStats

public export
Eq a => Eq (SolidifiedStream a) where
  s1 == s2 =
    s1.relicState == s2.relicState &&
    s1.freezeReason == s2.freezeReason &&
    s1.streamStats == s2.streamStats

public export
Show a => Show (SolidifiedStream a) where
  show s =
    "SolidifiedStream(state=" ++ show s.relicState ++
    ", reason=" ++ show s.freezeReason ++
    ", stats=" ++ show s.streamStats ++ ")"

public export
ssFreezeTick, ssYieldsUsed, ssStepsUsed, ssSkipsUsed, ssRemSteps : SolidifiedStream a -> Nat
ssFreezeTick s = boxToNat (lookupBox FreezeTick s.streamStats)
ssYieldsUsed s = boxToNat (lookupBox YieldsUsed s.streamStats)
ssStepsUsed  s = boxToNat (lookupBox StepsUsed  s.streamStats)
ssSkipsUsed  s = boxToNat (lookupBox SkipsUsed  s.streamStats)
ssRemSteps   s = boxToNat (lookupBox RemSteps   s.streamStats)

public export
ssRemYield : SolidifiedStream a -> GohBound
ssRemYield s = MkGohBound (boxToNat (lookupBox RemYield s.streamStats))

||| Stateful Streaming Freeze-Out Evaluator over an initial state `initA : a` populated at `t = 0`.
public export
freezeStateStreamWith :
  (yieldBound : GohBound) ->
  (stepBudget : Nat) ->
  (stepFn     : a -> (StreamStep a, Nat, Nat)) ->
  (initA      : a) ->
  SolidifiedStream a
freezeStateStreamWith yieldBound stepBudget stepFn initA =
  loop yieldBound.boundSteps stepBudget 0 0 0 0 initA
  where
    loop : (yRem, sRem, currTick, yUsed, sUsed, skAcc : Nat) ->
           (acc : a) ->
           SolidifiedStream a
    loop yRem Z currTick yUsed sUsed skAcc acc =
      MkSolidifiedStream acc StepHorizonReached (mkStreamStats currTick yUsed sUsed skAcc yRem 0)
    loop yRem (S sRem) currTick yUsed sUsed skAcc acc =
      case stepFn acc of
        (StreamDone, _, sk) =>
          MkSolidifiedStream acc NaturalCompletion (mkStreamStats currTick yUsed sUsed (skAcc + sk) yRem (S sRem))
        (StreamSkip, _, sk) =>
          loop yRem sRem (S currTick) yUsed (S sUsed) (skAcc + sk) acc
        (StreamYield nxt, yCost, sk) =>
          if yRem < yCost
            then MkSolidifiedStream acc YieldExhausted (mkStreamStats currTick yUsed sUsed skAcc yRem (S sRem))
            else loop (minus yRem yCost) sRem (S currTick) (yUsed + yCost) (S sUsed) (skAcc + sk) nxt

||| Decoupled Yield/Step Freeze-Out Evaluator over any `Stream t a`.
public export
freezeStreamWith :
  {0 t        : Time} ->
  (yieldBound : GohBound) ->
  (stepBudget : Nat) ->
  (combine    : a -> a -> a) ->
  (initAcc    : a) ->
  Stream t a ->
  SolidifiedStream a
freezeStreamWith yieldBound stepBudget combine initAcc (MkStream start at) =
  let r = freezeStateStreamWith yieldBound stepBudget
            (\(tk, acc) =>
               case at tk of
                 StreamDone       => (StreamDone, 0, 0)
                 StreamSkip       => (StreamYield (S tk, acc), 0, 1)
                 StreamYield term => (StreamYield (S tk, combine term acc), 1, 0))
            (start, initAcc)
  in MkSolidifiedStream
       (snd r.relicState)
       r.freezeReason
       (mkStreamStats
          (fst r.relicState)
          (ssYieldsUsed r)
          (ssStepsUsed r)
          (ssSkipsUsed r)
          (ssRemYield r).boundSteps
          (ssRemSteps r))
