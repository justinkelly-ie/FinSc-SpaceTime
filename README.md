---
title: FinSc-SpaceTime README
---

# FinSc-SpaceTime

**Layer 2 Time.{Horizon,Stream}, observer-free rational geometry, and blind local evolution over [`FinSc-Box`](https://github.com/justinkelly-ie/FinSc-Box).**

`FinSc-SpaceTime` unifies `Time.{Horizon, Stream}`, discrete affine/projective geometry, and blind local dynamics into a single observer-free layer, where `Dynamics` imports only `FinSc-Box`, `Time.{Horizon, Stream}`, `Geometry.Affine`, and `Geometry.GohSpread` (never `Geometry.Projective`):

```text
FinSc-Box (Layer 1: Pure Nested Box, RecBox, PolyNumber, Space n, QuadraticTriple)
    │
    ▼
FinSc-SpaceTime (Layer 2: Time.{Horizon, Stream}, Geometry.{Affine, Projective, GohSpread} + Dynamics)
    │
    ▼
FinSc-Lens (Layer 3: ExternalLens, horizons, projective & frame readouts)
    │
    ▼
FinSc-Physics (Layer 4: Variational, GaugeSpin, Conservation -> Finite-Science shell)
```

## Modules

- [`Time/Horizon.idr`](src/FinScSpaceTime/Time/Horizon.idr) — Intrinsic `GohBound` / `selfBoundOfRecBox`, `Time` horizons, `frozenHorizonTime`, `zoomTime` / `zoomSpace`, `applyZoom` / `invertZoom`, and zero-sum `packZoomSpec` / `unpackZoomSpec`.
- [`Time/Stream.idr`](src/FinScSpaceTime/Time/Stream.idr) — `StreamStep`, `Stream`, generic `streamNatBox`, Bresenham `paceStreamStep` / `paceStreamSteps`, labeled `SolidifiedStream` (`Fin 6`-indexed `StreamStats`), and `freezeStateStreamWith` / `freezeStreamWith`.
- [`Geometry/Affine.idr`](src/FinScSpaceTime/Geometry/Affine.idr) — Emergent axis atoms, `AxisBasis k` (`spaceBasis`, `recBoxBasis`), `quadranceOf`, symmetric nested `Box` metric pairings (`blueMetric`, `redMetric`, `greenMetric`), `archimedesQuadrea`, and universal `QTT 0 Refl` proofs of the Triple Quad Formula and Chromogeometry Three-Fold Quadrea Theorem in `Box BoxInt (Space n)`.
- [`Geometry/Projective.idr`](src/FinScSpaceTime/Geometry/Projective.idr) — Division-free projective `Proportion`, metric-polymorphic `spreadBetween`, universal `QTT 0 Refl` proofs of the Spread Law, Cross Law, and Triple Spread Law, coordinate-free `householderMatrixOn`/`reflectVector` and `rotorMatrixOn`/`rotatePlanarVector` covering `SO(n; Q)` and `(1+3)D` `SO(1, 3; Q)`, planar `classifyPlaneOn`, general $\mathbb{Z}_2$ bipartite grading (`filterNestedBox`/`partitionDiagOffNested`), and `RecBox` `caretNestedRecBox` / `scaleChildrenRecBox` laws.
- [`Geometry/GohSpread.idr`](src/FinScSpaceTime/Geometry/GohSpread.idr) — Rational trigonometry `PolyNumber` instances (`spreadZ`, `gohDivisorBox`, `gohPsiFactor`, `gohDivisorFactors`) with zero `Time` imports.
- [`Dynamics/Evolution.idr`](src/FinScSpaceTime/Dynamics/Evolution.idr) — Frame-blind parameter-free universal local quadratic exchange (`EvolutionState`, simplex `1/(2D+1)` retarded `loadBox`, mutual interior Bresenham `throttleBox`, uniform operator-axis excitation `nextEmergentAxis` / `isAxisAlgebraClosed`, `stepDynamics`, `stepDynamicsStream`, `stepCoupledSourceFlow`, `stepCoupledUniversePair`).
- [`Dynamics/ClosedUniverse.idr`](src/FinScSpaceTime/Dynamics/ClosedUniverse.idr) — Unified linear `App1` `ClosedBox ctx s` handle (`observeClosedPure`) and Model A specializations (`bootFlatWith`, `stepFlatSteps`).
- [`Dynamics/HereditaryUniverse.idr`](src/FinScSpaceTime/Dynamics/HereditaryUniverse.idr) — Zero-tag `Configuration` root codec (`embedEvolutionStateToRoot`), Model B `ClosedBox () Configuration` specializations with automatic exothermic Shape 5 condensation (`stepHereditary`, `stepHereditarySteps`), and intrinsic support-bounded `freezeHereditaryEpoch0D` / `stepHereditaryEpoch0D`.

## Building & Installing

```bash
cd FinSc-Box && idris2 --build finsc-box.ipkg && idris2 --install finsc-box.ipkg
cd ../FinSc-SpaceTime && idris2 --build finsc-spacetime.ipkg && idris2 --install finsc-spacetime.ipkg
```

## License

Released under the MIT License.
