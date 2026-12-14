module FinScSpaceTime.Geometry.GohSpread

import Data.Nat
import FinScBox
import FinScSpaceTime.Time.Horizon
import FinScSpaceTime.Time.Stream

%default total

------------------------------------------------------------------------
-- RATIONAL TRIGONOMETRY SPREAD POLYNUMBERS & GOH DIVISOR INSTANCES
------------------------------------------------------------------------

||| 3-term Cigler-Herbig scaled spread polynomial recurrence directly in `PolyNumber`:
|||   `Z_{n+3}(x) = (3 - x) * Z_{n+2}(x) + (x - 3) * Z_{n+1}(x) + Z_n(x)`
public export
spreadZ : Nat -> PolyNumber
spreadZ Z                 = emptyRecBox
spreadZ (S Z)             = polyX
spreadZ (S (S Z))         = 4 * polyX - polyX * polyX
spreadZ (S (S (S Z)))     = 9 * polyX - 6 * polyX * polyX + polyX * polyX * polyX
spreadZ (S (S (S (S k)))) =
  go k polyX (4 * polyX - polyX * polyX) (9 * polyX - 6 * polyX * polyX + polyX * polyX * polyX)
  where
    stepSpreadZ : PolyNumber -> PolyNumber -> PolyNumber -> PolyNumber
    stepSpreadZ zn zn1 zn2 = (3 - polyX) * zn2 + (polyX - 3) * zn1 + zn

    go : Nat -> PolyNumber -> PolyNumber -> PolyNumber -> PolyNumber
    go Z       zn zn1 zn2 = stepSpreadZ zn zn1 zn2
    go (S rem) zn zn1 zn2 = go rem zn1 zn2 (stepSpreadZ zn zn1 zn2)

||| Builds the divisor-factor `Box PolyNumber Nat` mapping each divisor `d | n` to `Psi_d(x)`
||| (`gohDivisorBox 0 = BoxLeaf`, `lookupBox n (gohDivisorBox n) = Psi_n(x)`).
public export
gohDivisorBox : Nat -> Box PolyNumber Nat
gohDivisorBox Z = BoxLeaf
gohDivisorBox n =
  let tbl = go n 1 BoxLeaf
  in filterBox (\d => dividesNatPos d n) tbl
  where
    dividesNatPos : Nat -> Nat -> Bool
    dividesNatPos Z _ = False
    dividesNatPos d m = remLoop m m
      where
        remLoop : Nat -> Nat -> Bool
        remLoop _     Z     = True
        remLoop Z     (S _) = False
        remLoop (S f) remM  = if remM < d then False else remLoop f (minus remM d)

    lookupPsi : Nat -> Box PolyNumber Nat -> PolyNumber
    lookupPsi d t = let p = lookupBox d t in if p == emptyRecBox then 1 else p

    stripDivs : Nat -> Nat -> Nat -> PolyNumber -> Box PolyNumber Nat -> PolyNumber
    stripDivs Z       _ _ cur _   = cur
    stripDivs (S rem) d k cur tbl =
      if d >= k then cur
      else let nxt = if dividesNatPos d k then divExactPoly cur (lookupPsi d tbl) else cur
           in stripDivs rem (S d) k nxt tbl

    go : Nat -> Nat -> Box PolyNumber Nat -> Box PolyNumber Nat
    go Z       _ acc = acc
    go (S rem) k acc =
      let psi = stripDivs k 1 k (spreadZ k) acc
      in go rem (S k) (setBox k psi acc)

||| Computes the `n`-th irreducible Cigler-Herbig spread polynomial factor `Psi_n(x)` for any `n >= 1`
||| (`gohPsiFactor 0 = 1`).
public export
gohPsiFactor : Nat -> PolyNumber
gohPsiFactor Z = 1
gohPsiFactor n =
  let p = lookupBox n (gohDivisorBox n)
  in if p == emptyRecBox then 1 else p

||| Multiset `{ Psi_d(x) : 1 | d | n }` of irreducible Cigler-Herbig spread polynomial factors of `Z_n(x)`.
||| Collapsing with `productRecBox` (`*`) recovers `spreadZ n`; `+`, `-`, `.*.` act directly on factors (zero `List`).
public export
gohDivisorFactors : Nat -> RecBox BoxInt
gohDivisorFactors n =
  foldBox (\_, psi, acc => acc <+> wrapRecBox psi) emptyRecBox (gohDivisorBox n)

||| Streams irreducible Cigler-Herbig spread polynomial factors `Psi_d(x)` across ticks `d = 1..n`.
public export
streamGohDivisorFactors : (n : Nat) -> Stream OpenFuture PolyNumber
streamGohDivisorFactors n = streamNatBox n (gohDivisorBox n)

||| Freezes `streamGohDivisorFactors n` via Cauchy multiplication (`*`) under `selfBoundOfRecBox (spreadZ n)`.
public export
freezeGohSpreadStream : (n : Nat) -> (PolyNumber, Nat, Nat, Nat, StreamFreezeReason)
freezeGohSpreadStream n =
  let (yBound, sBudget) = selfBoundOfRecBox (spreadZ n)
      relic = freezeStreamWith yBound sBudget (*) 1 (streamGohDivisorFactors n)
  in (relic.relicState, yBound.boundSteps, ssYieldsUsed relic, ssStepsUsed relic, relic.freezeReason)

||| Compile-time `QTT 0` check verifying `spreadZ` and `gohPsiFactor` instances satisfy `isPolyNumber`.
public export
0 prfGohSpreadIsPolyNumber :
  (isPolyNumber (FinScSpaceTime.Geometry.GohSpread.spreadZ 3) &&
   isPolyNumber (FinScSpaceTime.Geometry.GohSpread.gohPsiFactor 2)) = True
prfGohSpreadIsPolyNumber = Refl
