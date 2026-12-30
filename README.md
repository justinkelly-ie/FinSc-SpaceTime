---
title: FinSc-SpaceTime README
---

# FinSc-SpaceTime

**Layer 2 Time.{Horizon,Stream}, observer-free rational geometry, and blind local evolution over [`FinSc-Box`](https://github.com/justinkelly-ie/FinSc-Box).**

`FinSc-SpaceTime` unifies `Time.{Horizon, Stream}`, discrete affine/projective geometry, and blind local dynamics into a single observer-free layer, where `Dynamics` imports strictly `FinSc-Box`, `Time.{Horizon, Stream}`, and `Geometry.Affine` (never `Geometry.Projective`):

```text
FinSc-Box (Layer 1: Pure Nested Box, RecBox, PolyNumber + Goh divisors, Space n, QuadraticTriple)
    │
    ▼
FinSc-SpaceTime (Layer 2: Time.{Horizon, Stream}, Geometry.{Affine, Projective} + 4-Channel Dynamics)
    ├──▶ FinSc-Physics (Operator Kernel) ──▶ FinSc-Action-Dynamics (91 Laws & Catalog)
    └──▶ FinSc-Lens (ExternalLens, Horizons, Readouts & Universe Lab)
```

## Modules

- [`Time/Horizon.idr`](src/FinScSpaceTime/Time/Horizon.idr) — Flat `Box BoxInt SignedCoord` `symmetricMotionTick`, intrinsic `GohBound` (`selfBoundOfRecBox`, `selfBoundOfPoly`), `Time` horizons, and `frozenHorizonTime`.
- [`Time/Stream.idr`](src/FinScSpaceTime/Time/Stream.idr) — `StreamStep`, `Stream`, generic `streamNatBox`, `streamGohDivisorFactors` / `freezeGohSpreadStream`, Bresenham `paceStreamStep` / `paceStreamSteps`, labeled `SolidifiedStream` (`Fin 6`-indexed `StreamStats`), and `freezeStateStreamWith` / `freezeStreamWith`.
- [`Geometry/Affine.idr`](src/FinScSpaceTime/Geometry/Affine.idr) — Emergent axis atoms, `AxisBasis k` (`spaceBasis`, `recBoxBasis`), `quadranceOf`, symmetric nested `Box` metric pairings (`blueMetric`, `redMetric`, `greenMetric`), `quadreaPoly`, and universal `QTT 0 Refl` proofs of the Triple Quad Formula and Chromogeometry Three-Fold Quadrea Theorem in `Box BoxInt (Space n)`.
- [`Geometry/Projective.idr`](src/FinScSpaceTime/Geometry/Projective.idr) — Division-free projective `Proportion` (`safeAffineProp`, `isUnitShare`, `Num`/`Neg`), metric-polymorphic `spreadBetween`, universal `QTT 0 Refl` proofs of the Spread Law, Cross Law, and Triple Spread Law, coordinate-free `reflectionMatrixOn`/`reflectVector` and `rotorMatrixOn`/`rotatePlanarVector` covering `SO(n; Q)` and `(1+3)D` `SO(1, 3; Q)`, planar `classifyPlaneOn`, general $\mathbb{Z}_2$ bipartite grading (`filterNestedBox`/`partitionDiagOffNested`), and `RecBox` `caretNestedRecBox` / `scaleChildrenRecBox` laws.
- [`Dynamics/Evolution.idr`](src/FinScSpaceTime/Dynamics/Evolution.idr) — Closed frame-blind parameter-free universal local quadratic exchange (4-channel `EvolutionState`, `stateTotalQuadrance`, `stateEmergentAxes`, `vacuumSplitState0D`, `seedMatterPair`, simplex `1/(2D+1)` retarded `loadBox`, mutual interior Bresenham `throttleBox`, `matterBox` residue channel, uniform operator-axis excitation `nextEmergentAxis` / `isAxisAlgebraClosed`, `condenseBoundMatter`, `stepDynamics`, `stepDynamicsStream`).
- [`Dynamics/RootCodec.idr`](src/FinScSpaceTime/Dynamics/RootCodec.idr) — Pure `Control.App`-free zero-tag 5-component `Configuration` root codec (`packEvolutionStateToRoot`, `packStateToRoot`, `unpackRootToEvolutionState`) and intrinsic support-bounded `freezeStateEpoch0D`.
- [`Dynamics/Universe.idr`](src/FinScSpaceTime/Dynamics/Universe.idr) — Thin linear `App1` `ClosedBox s` / `Universe = ClosedBox EvolutionState` handle (`observeClosedPure`, `bootUniverse`, `splitVacuum0D`, `stepUniverse`, `stepUniverse0D`, `stepUniverseEpoch0D`, `closeClosed0D`).

## Building & Installing

```bash
cd FinSc-Box && idris2 --build finsc-box.ipkg && idris2 --install finsc-box.ipkg
cd ../FinSc-SpaceTime && idris2 --build finsc-spacetime.ipkg && idris2 --install finsc-spacetime.ipkg
```

## License

Released under the MIT License.
