---
title: FinSc-Space README
---

# FinSc-Space

**Layer 2 observer-free geometry and blind local evolution over [`FinSc-Box`](https://github.com/justinkelly-ie/FinSc-Box).**

`FinSc-Space` unifies discrete affine/projective geometry with blind local dynamics into a single observer-free layer separated into three directories (`Geometry.Affine`, `Geometry.Projective`, and `Dynamics`), where `Dynamics` imports only `FinSc-Box` and `Geometry.Affine` (never `Geometry.Projective`):

```text
FinSc-Box (Layer 1: Pure Nested Box, HereditaryMSet, Space n, GohBound, QuadraticTriple)
    │
    ▼
FinSc-Space (Layer 2: Geometry.{Affine, Projective} + Dynamics)
    │
    ▼
FinSc-Lens (Layer 3: External non-perturbing horizons, projective & frame readouts)
    │
    ▼
Finite-Science (Layer 4: Multi-observer lab & audit suite)
```

## Modules

- [`Geometry/Affine.idr`](src/FinScSpace/Geometry/Affine.idr) — Emergent axis atoms, `AxisBasis k` (`spaceBasis`, `pureMSetBasis`), `quadranceOf`, symmetric nested `Box` metric pairings (`blueMetric`, `redMetric`, `greenMetric`), `archimedesQuadrea`, and universal `QTT 0 Refl` proofs of the Triple Quad Formula and Chromogeometry Three-Fold Quadrea Theorem in `Box BoxInt (Space n)`.
- [`Geometry/Projective.idr`](src/FinScSpace/Geometry/Projective.idr) — Division-free projective `Proportion`, metric-polymorphic `spreadBetween`, universal `QTT 0 Refl` proofs of the Spread Law, Cross Law, and Triple Spread Law, unified metric-parameterized frame actions (`SO(3; Q)` under `blueMetric` and `SO(1, 2; Q)` under `redMetric`), coordinate-free `householderMatrixOn`/`reflectVector`, planar `classifyPlaneOn`, general $\mathbb{Z}_2$ bipartite grading (`filterNestedBox`/`partitionDiagOffNested`), and `HereditaryMSet` `caretNestedHMSet` / `scaleChildrenHMSet` laws.
- [`Dynamics/Evolution.idr`](src/FinScSpace/Dynamics/Evolution.idr) — Frame-blind local quadratic exchange (`EvolutionState`, `DynamicsParams`, causal 1-hop `loadBox`, Bresenham `throttleBox`, `stepDynamicsWith`, `stepDynamicsStreamWith`, `stepCoupledSourceFlow`, `stepCoupledUniversePair`).
- [`Dynamics/ClosedUniverse.idr`](src/FinScSpace/Dynamics/ClosedUniverse.idr) — Unified linear `App1` `ClosedBox ctx s` handle and Model A specializations (`bootFlatWith`, `stepFlatStepsWith`).
- [`Dynamics/HereditaryUniverse.idr`](src/FinScSpace/Dynamics/HereditaryUniverse.idr) — Zero-tag `Configuration` root codec and Model B `ClosedBox () Configuration` specializations.

## Building & Installing

```bash
cd FinSc-Box && idris2 --build finsc-box.ipkg && idris2 --install finsc-box.ipkg
cd ../FinSc-Space && idris2 --build finsc-space.ipkg && idris2 --install finsc-space.ipkg
```

## License

Released under the MIT License.
