---
title: FinSc-SpaceTime README
---

# FinSc-SpaceTime

**Layer 2 TimeStreams, observer-free rational geometry, and blind local evolution over [`FinSc-Box`](https://github.com/justinkelly-ie/FinSc-Box).**

`FinSc-SpaceTime` unifies `TimeStream`, discrete affine/projective geometry, and blind local dynamics into a single observer-free layer, where `Dynamics` imports only `FinSc-Box`, `TimeStream`, and `Geometry.Affine` (never `Geometry.Projective` or `Geometry.SpreadPoly`):

```text
FinSc-Box (Layer 1: Pure Nested Box, RecBox, PolyNumber, Space n, QuadraticTriple)
    │
    ▼
FinSc-SpaceTime (Layer 2: TimeStream, Geometry.{Affine, Projective, SpreadPoly} + Dynamics)
    │
    ▼
FinSc-Lens (Layer 3: ExternalLens, horizons, projective & frame readouts)
    │
    ▼
FinSc-Physics (Layer 4: Variational, GaugeSpin, Conservation -> Finite-Science shell)
```

## Modules

- [`TimeStream.idr`](src/FinScSpaceTime/TimeStream.idr) — Intrinsic `GohBound` / `AnyGohBound` / `selfBoundOfRecBox`, `Time` horizons, `TimeStream`, Bresenham `paceStreamStep` / `paceStreamSteps`, `SolidifiedStream`, `freezeStateStreamWith` / `freezeTimeStreamWith`, and `zoomTime` / `zoomSpace`.
- [`Geometry/Affine.idr`](src/FinScSpaceTime/Geometry/Affine.idr) — Emergent axis atoms, `AxisBasis k` (`spaceBasis`, `recBoxBasis`), `quadranceOf`, symmetric nested `Box` metric pairings (`blueMetric`, `redMetric`, `greenMetric`), `archimedesQuadrea`, and universal `QTT 0 Refl` proofs of the Triple Quad Formula and Chromogeometry Three-Fold Quadrea Theorem in `Box BoxInt (Space n)`.
- [`Geometry/Projective.idr`](src/FinScSpaceTime/Geometry/Projective.idr) — Division-free projective `Proportion`, metric-polymorphic `spreadBetween`, universal `QTT 0 Refl` proofs of the Spread Law, Cross Law, and Triple Spread Law, unified metric-parameterized frame actions (`SO(3; Q)` under `blueMetric` and `SO(1, 2; Q)` under `redMetric`), coordinate-free `householderMatrixOn`/`reflectVector`, planar `classifyPlaneOn`, general $\mathbb{Z}_2$ bipartite grading (`filterNestedBox`/`partitionDiagOffNested`), and `RecBox` `caretNestedRecBox` / `scaleChildrenRecBox` laws.
- [`Geometry/SpreadPoly.idr`](src/FinScSpaceTime/Geometry/SpreadPoly.idr) — Rational trigonometry `PolyNumber` instances (`spreadZ`, `gohDivisorBox`, `gohPsiFactor`, `gohDivisorFactors`, `streamGohDivisorFactors`).
- [`Dynamics/Evolution.idr`](src/FinScSpaceTime/Dynamics/Evolution.idr) — Frame-blind local quadratic exchange (`EvolutionState`, `DynamicsParams`, causal 1-hop `loadBox`, Bresenham `throttleBox`, `stepDynamicsWith`, `stepDynamicsStreamWith`, `stepCoupledSourceFlow`, `stepCoupledUniversePair`).
- [`Dynamics/ClosedUniverse.idr`](src/FinScSpaceTime/Dynamics/ClosedUniverse.idr) — Unified linear `App1` `ClosedBox ctx s` handle (`observeClosedPure`) and Model A specializations (`bootFlatWith`, `stepFlatStepsWith`).
- [`Dynamics/HereditaryUniverse.idr`](src/FinScSpaceTime/Dynamics/HereditaryUniverse.idr) — Zero-tag `Configuration` root codec and Model B `ClosedBox () Configuration` specializations.

## Building & Installing

```bash
cd FinSc-Box && idris2 --build finsc-box.ipkg && idris2 --install finsc-box.ipkg
cd ../FinSc-SpaceTime && idris2 --build finsc-spacetime.ipkg && idris2 --install finsc-spacetime.ipkg
```

## License

Released under the MIT License.
