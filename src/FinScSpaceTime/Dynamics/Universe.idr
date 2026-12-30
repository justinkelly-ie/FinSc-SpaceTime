module FinScSpaceTime.Dynamics.Universe

import Control.App
import FinScBox
import FinScSpaceTime.Time.Stream
import FinScSpaceTime.Dynamics.Evolution
import public FinScSpaceTime.Dynamics.RootCodec

%default total

--------------------------------------------------------------------------------
-- LINEAR `App1` CLOSED UNIVERSE HANDLE (`ClosedBox s` & `Universe`)
--------------------------------------------------------------------------------

export
data ClosedBox : (s : Type) -> Type where
  MkClosedBox : (state : s) -> ClosedBox s

||| The canonical closed `QTT 1` universe handle over `EvolutionState`.
public export
Universe : Type
Universe = ClosedBox EvolutionState

||| Boots a linear `ClosedBox s` from an initial state.
export
bootClosedWith : s -> App1 e (ClosedBox s)
bootClosedWith s0 = App1.pure1 (MkClosedBox s0)

||| Applies a blind local state transition inside `ClosedBox s`.
export
updateClosedWith : (s -> s) -> (1 u : ClosedBox s) -> App1 e (ClosedBox s)
updateClosedWith fn (MkClosedBox s) = App1.pure1 (MkClosedBox (fn s))

||| Universal non-perturbing external projection on `ClosedBox s` carrying `0 same : uOut = uIn`.
export
observeClosedPure : (s -> out) -> (1 u : ClosedBox s) -> App1 e (PureObservation u out)
observeClosedPure proj (MkClosedBox s) =
  let val = proj s
  in App1.pure1 (MkPureObs (MkClosedBox s) val Refl)

||| Consumes the linear `ClosedBox s` once (`One -> Any`), returning the quenched final state `s`.
export
closeClosed0D : (1 u : ClosedBox s) -> App1 {u = Any} e s
closeClosed0D (MkClosedBox s) = App1.pure s

||| Boots the closed Universe cleanly from the 0D vacuum state `BoxLeaf`.
export
bootUniverse : App1 e Universe
bootUniverse = bootClosedWith BoxLeaf

||| Linear `App1` `0D -> 1D` vacuum split taking only `(amp : BoxInt)` (zero coordinate vectors or `minDim`).
export
splitVacuum0D : (amp : BoxInt) -> (1 u : Universe) -> App1 e Universe
splitVacuum0D amp =
  updateClosedWith (<+> vacuumSplitState0D amp)

||| Splits a balanced `+1` and `-1` bound-matter pair carrying `internal` payload at `posA` and `posB`.
export
splitMatterFromVacuum :
  (posA, posB, internal : Configuration) ->
  (1 u : Universe) ->
  App1 e Universe
splitMatterFromVacuum posA posB internal =
  updateClosedWith (<+> seedMatterPair posA posB internal)

||| Superposes an arbitrary balanced zero-sum `EvolutionState` directly into `Universe`.
export
injectUniverseState : EvolutionState -> (1 u : Universe) -> App1 e Universe
injectUniverseState delta =
  updateClosedWith (<+> delta)

export
stepUniverseSteps : (minDim, steps : Nat) -> (1 u : Universe) -> App1 e Universe
stepUniverseSteps minDim steps =
  updateClosedWith (iterateN steps (fst . stepDynamics minDim))

export
stepUniverse : (minDim : Nat) -> (1 u : Universe) -> App1 e Universe
stepUniverse minDim = stepUniverseSteps minDim 1

export
stepUniverse0D : (1 u : Universe) -> App1 e Universe
stepUniverse0D = stepUniverseSteps 0 1

||| Advances the closed linear `0D` Universe by one self-bounded support-derived epoch (zero external `steps : Nat`).
export
stepUniverseEpoch0D : (1 u : Universe) -> App1 e Universe
stepUniverseEpoch0D =
  updateClosedWith (residueState . freezeStateEpoch0D)
