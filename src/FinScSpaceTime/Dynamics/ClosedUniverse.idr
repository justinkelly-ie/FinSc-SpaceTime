module FinScSpaceTime.Dynamics.ClosedUniverse

import Control.App
import FinScBox.BoxInt
import FinScBox.Interfaces
import FinScBox.Box
import FinScSpaceTime.Dynamics.Evolution

%default total

--------------------------------------------------------------------------------
-- 1. UNIFIED PARAMETERIZED CLOSED 0D UNIVERSE HANDLE (`ClosedBox ctx s`, `QTT 1`)
--    - Enforces strict linear consumption (`One`, `NoThrow`) for both
--      Model A (`ClosedBox (AxisBasis k) (EvolutionState k)`) and
--      Model B (`ClosedBox () Configuration`).
--    - Evolves blindly with zero walls, zero observer state, and zero codec leaks.
--------------------------------------------------------------------------------

export
data ClosedBox : (ctx : Type) -> (s : Type) -> Type where
  MkClosedBox : (context : ctx) -> (state : s) -> ClosedBox ctx s

||| Boots a linear `ClosedBox ctx s` from an explicit context and initial state.
export
bootClosedWith : ctx -> s -> App1 e (ClosedBox ctx s)
bootClosedWith c s0 = App1.pure1 (MkClosedBox c s0)

||| Applies a blind local state transition inside `ClosedBox ctx s`.
export
updateClosedWith : (ctx -> s -> s) -> (1 u : ClosedBox ctx s) -> App1 e (ClosedBox ctx s)
updateClosedWith fn (MkClosedBox c s) = App1.pure1 (MkClosedBox c (fn c s))

||| Compile-time non-interference witness for read-only inspection of a linear state `1 uIn`:
||| returns `1 uOut`, unrestricted projection `val : out`, and erased `0 same : uOut = uIn`.
public export
data PureObservation : {0 a : Type} -> (0 uIn : a) -> (out : Type) -> Type where
  MkPureObs : (1 uOut : a) -> (val : out) -> (0 same : uOut = uIn) -> PureObservation uIn out

||| Universal non-perturbing external projection on `ClosedBox ctx s` carrying `0 same : uOut = uIn`.
export
observeClosedPure : (s -> out) -> (1 u : ClosedBox ctx s) -> App1 e (PureObservation u out)
observeClosedPure proj (MkClosedBox c s) =
  let val = proj s
  in App1.pure1 (MkPureObs (MkClosedBox c s) val Refl)

||| Consumes the linear `ClosedBox ctx s` once (`One -> Any`), returning the quenched final state `s`.
export
closeClosed0D : (1 u : ClosedBox ctx s) -> App1 {u = Any} e s
closeClosed0D (MkClosedBox _ s) = App1.pure s

--------------------------------------------------------------------------------
-- 2. MODEL A SPECIALIZATIONS (`ClosedBox (AxisBasis k) (EvolutionState k)`)
--------------------------------------------------------------------------------

||| Boots Model A cleanly from the 0D vacuum root `[]` over any coordinate `AxisBasis k`.
export
bootFlatWith : Ord k => AxisBasis k -> App1 e (ClosedBox (AxisBasis k) (EvolutionState k))
bootFlatWith basis = bootClosedWith basis neutral

||| Splits a balanced dipole `+weight` at `posA` and `-weight` at `posB` directly over native coordinates `k`.
export
splitFlatFromVacuum :
  Ord k =>
  (posA, posB : k) ->
  (weight     : BoxInt) ->
  (1 u        : ClosedBox (AxisBasis k) (EvolutionState k)) ->
  App1 e (ClosedBox (AxisBasis k) (EvolutionState k))
splitFlatFromVacuum posA posB weight =
  updateClosedWith (\_, state => state <+> seedDipoleSites posA posB weight)

||| Superposes an arbitrary balanced zero-sum `EvolutionState k` directly into Model A.
export
injectFlatState :
  Ord k =>
  EvolutionState k ->
  (1 u : ClosedBox (AxisBasis k) (EvolutionState k)) ->
  App1 e (ClosedBox (AxisBasis k) (EvolutionState k))
injectFlatState delta = updateClosedWith (\_, state => state <+> delta)

||| Evaluates `steps` blind local evolution sweeps under explicit `DynamicsParams`.
export
stepFlatStepsWith :
  GroupCoord k =>
  Nat ->
  DynamicsParams ->
  (1 u : ClosedBox (AxisBasis k) (EvolutionState k)) ->
  App1 e (ClosedBox (AxisBasis k) (EvolutionState k))
stepFlatStepsWith steps params =
  updateClosedWith (\basis, state => stepDynamicsStepsWith basis steps params state)
