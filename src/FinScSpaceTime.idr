module FinScSpaceTime

import public FinScSpaceTime.Time.Horizon
import public FinScSpaceTime.Time.Stream
import public FinScSpaceTime.Geometry.Affine
import public FinScSpaceTime.Geometry.Projective
import public FinScSpaceTime.Geometry.GohSpread
import public FinScSpaceTime.Dynamics.Evolution
import public FinScSpaceTime.Dynamics.ClosedUniverse
import public FinScSpaceTime.Dynamics.HereditaryUniverse

import FinScBox

%default total

||| Streams irreducible Cigler-Herbig spread polynomial factors `Psi_d(x)` across ticks `d = 1..n`.
public export
streamGohDivisorFactors : (n : Nat) -> Stream OpenFuture PolyNumber
streamGohDivisorFactors n = streamNatBox emptyRecBox isEmptyRecBox n (gohDivisorBox n)
