/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.BinaryGridNatural
public import DeGregorio.Certificates.Residual.Enclosures.LogTableReplay
public import Mathlib.Algebra.Order.Floor.Semifield
import CAS.Numerics.Binary64Grid

/-!
# FloatLib's short logarithm series in natural arithmetic

For an argument `x = XN / XD` in `[1, 2)`, FloatLib's binary-grid logarithm of degree 18 at 144
fractional bits evaluates the odd series in `t = (x - 1) / (x + 1)`. Every grid value in this
evaluation is a natural number, so the natural-number replay `logSeriesNat` gives the same
integers (`logSeries_eq`): the midpoint interval `m` of the polynomial and the upper radius `r`,
with the series enclosure `[2 m.lo - 2 r, 2 m.hi + 2 r]`.
-/

@[expose] public section

namespace DeGregorio.Certificates.Residual.LogTable

open FloatLib.Numerics.Interval CAS.Numerics CAS.Continuum RationalInterval

/-- The grid precision of the short logarithm. -/
abbrev seriesBits : ℕ := 144

/-- The block sum of three scalar-divided powers starting at the odd index `2 start + 1`. -/
def natBlockSum (P0 P1 P2 : ℕ × ℕ) (start : ℕ) : ℕ × ℕ :=
  natAdd (natDivide P0 (2 * (start + 0) + 1))
    (natAdd (natDivide P1 (2 * (start + 1) + 1))
      (natAdd (natDivide P2 (2 * (start + 2) + 1)) (0, 0)))

/-- The odd polynomial of degree 17 in rectangular form, with blocks of three powers of `Q`. -/
def natLogOdd (X Q : ℕ × ℕ) : ℕ × ℕ :=
  let P0 : ℕ × ℕ := (Nat.shiftLeft 1 seriesBits, Nat.shiftLeft 1 seriesBits)
  let P1 := natMul seriesBits P0 Q
  let P2 := natMul seriesBits P1 Q
  let P3 := natMul seriesBits P2 Q
  let r2 := natAdd (natBlockSum P0 P1 P2 (0 + 3 * (0 + 2))) (natMul seriesBits P3 (0, 0))
  let r1 := natAdd (natBlockSum P0 P1 P2 (0 + 3 * (0 + 1))) (natMul seriesBits P3 r2)
  let r0 := natAdd (natBlockSum P0 P1 P2 (0 + 3 * (0 + 0))) (natMul seriesBits P3 r1)
  natMul seriesBits X r0

/-- The enclosure of `t = TN / TD` on the grid. -/
def natEnclosed (TN TD : ℕ) : ℕ × ℕ :=
  (Nat.div (Nat.shiftLeft TN seriesBits) TD, ceilDiv (Nat.shiftLeft TN seriesBits) TD)

/-- The odd polynomial on ordered intervals, with the unit and zero products removed. -/
def natLogOddOrd (X Q : ℕ × ℕ) : ℕ × ℕ :=
  let P0 : ℕ × ℕ := (Nat.shiftLeft 1 seriesBits, Nat.shiftLeft 1 seriesBits)
  let P2 := natMulOrd seriesBits Q Q
  let P3 := natMulOrd seriesBits P2 Q
  let r2 := natBlockSum P0 Q P2 (0 + 3 * (0 + 2))
  let r1 := natAdd (natBlockSum P0 Q P2 (0 + 3 * (0 + 1))) (natMulOrd seriesBits P3 r2)
  let r0 := natAdd (natBlockSum P0 Q P2 (0 + 3 * (0 + 0))) (natMulOrd seriesBits P3 r1)
  natMulOrd seriesBits X r0

/-- The midpoint interval of the series and the upper endpoint of its radius at `t = TN / TD`. -/
def logSeriesNat (TN TD : ℕ) : (ℕ × ℕ) × ℕ :=
  let X := natEnclosed TN TD
  let Q := natSquareOrd seriesBits X
  let R := natMulOrd seriesBits (natPowNineOrd seriesBits Q) X
  (natLogOddOrd X Q,
    ceilDiv (Nat.mul R.2 (Nat.mul TD TD)) (Nat.sub (Nat.mul TD TD) (Nat.mul TN TN)))

private theorem natBlockSum_ordered {P0 P1 P2 : ℕ × ℕ} (h0 : P0.1 ≤ P0.2) (h1 : P1.1 ≤ P1.2)
    (h2 : P2.1 ≤ P2.2) (start : ℕ) :
    (natBlockSum P0 P1 P2 start).1 ≤ (natBlockSum P0 P1 P2 start).2 :=
  natAdd_ordered (natDivide_ordered h0 _)
    (natAdd_ordered (natDivide_ordered h1 _) (natAdd_ordered (natDivide_ordered h2 _) le_rfl))

private theorem natAdd_zero (I : ℕ × ℕ) : natAdd I (0, 0) = I := rfl

private theorem natLogOdd_eq_ord {X Q : ℕ × ℕ} (hX : X.1 ≤ X.2) (hQ : Q.1 ≤ Q.2) :
    natLogOdd X Q = natLogOddOrd X Q := by
  have h0 : (Nat.shiftLeft 1 seriesBits, Nat.shiftLeft 1 seriesBits).1 ≤
      (Nat.shiftLeft 1 seriesBits, Nat.shiftLeft 1 seriesBits).2 := le_rfl
  have h2 := natMulOrd_ordered seriesBits hQ hQ
  have h3 := natMulOrd_ordered seriesBits h2 hQ
  have hb (start : ℕ) := natBlockSum_ordered h0 hQ h2 start
  unfold natLogOdd natLogOddOrd
  simp only
  rw [natMul_unit seriesBits hQ, natMul_eq_ord seriesBits hQ hQ, natMul_eq_ord seriesBits h2 hQ,
    natMul_zero, natAdd_zero, natMul_eq_ord seriesBits h3 (hb _)]
  rw [natMul_eq_ord seriesBits h3 (natAdd_ordered (hb _) (natMulOrd_ordered seriesBits h3 (hb _))),
    natMul_eq_ord seriesBits hX (natAdd_ordered (hb _) (natMulOrd_ordered seriesBits h3
      (natAdd_ordered (hb _) (natMulOrd_ordered seriesBits h3 (hb _)))))]

private theorem natEnclosed_ordered (TN TD : ℕ) : (natEnclosed TN TD).1 ≤ (natEnclosed TN TD).2 :=
  div_le_ceilDiv _ _

private theorem scale_eq_natCast (p : ℕ) : BinaryGrid.scale p = ((Nat.shiftLeft 1 p : ℕ) : ℤ) := by
  rw [BinaryGrid.scale_def, Int.shiftLeft_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  push_cast
  ring

private theorem blockSum_natInterval (P0 P1 P2 P3 : ℕ × ℕ) (start : ℕ) :
    FloatLib.Numerics.Enclosure.BinaryGrid.LogPolynomial.blockSum
        #[natInterval P0, natInterval P1, natInterval P2, natInterval P3] start 3 =
      natInterval (natBlockSum P0 P1 P2 start) := by
  unfold FloatLib.Numerics.Enclosure.BinaryGrid.LogPolynomial.blockSum natBlockSum
  simp only [FloatLib.Numerics.Enclosure.BinaryGrid.LogPolynomial.blockSumAux]
  change BinaryGrid.add (FloatLib.Numerics.Enclosure.BinaryGrid.divideNat (natInterval P0) _)
    (BinaryGrid.add (FloatLib.Numerics.Enclosure.BinaryGrid.divideNat (natInterval P1) _)
      (BinaryGrid.add (FloatLib.Numerics.Enclosure.BinaryGrid.divideNat (natInterval P2) _)
        (natInterval (0, 0)))) = _
  rw [divideNat_natInterval, divideNat_natInterval, divideNat_natInterval, add_natInterval,
    add_natInterval, add_natInterval]

private theorem powerTable_natInterval (Q : ℕ × ℕ) :
    FloatLib.Numerics.Enclosure.BinaryGrid.LogPolynomial.powerTable seriesBits (natInterval Q) 3 =
      #[natInterval (Nat.shiftLeft 1 seriesBits, Nat.shiftLeft 1 seriesBits),
        natInterval (natMul seriesBits (Nat.shiftLeft 1 seriesBits, Nat.shiftLeft 1 seriesBits) Q),
        natInterval (natMul seriesBits (natMul seriesBits
          (Nat.shiftLeft 1 seriesBits, Nat.shiftLeft 1 seriesBits) Q) Q),
        natInterval (natMul seriesBits (natMul seriesBits (natMul seriesBits
          (Nat.shiftLeft 1 seriesBits, Nat.shiftLeft 1 seriesBits) Q) Q) Q)] := by
  have hone : point (BinaryGrid.scale seriesBits) =
      natInterval (Nat.shiftLeft 1 seriesBits, Nat.shiftLeft 1 seriesBits) := by
    rw [scale_eq_natCast]
    rfl
  unfold FloatLib.Numerics.Enclosure.BinaryGrid.LogPolynomial.powerTable
  simp only [FloatLib.Numerics.Enclosure.BinaryGrid.LogPolynomial.powerTableAux, hone,
    mul_natInterval]
  rfl

private theorem logOddPolynomial_natInterval (X Q : ℕ × ℕ) :
    FloatLib.Numerics.Enclosure.BinaryGrid.logOddPolynomial seriesBits (natInterval X)
        (natInterval Q) 0 9 =
      natInterval (natLogOdd X Q) := by
  unfold FloatLib.Numerics.Enclosure.BinaryGrid.logOddPolynomial
  rw [ite_eq_right (by decide), show Nat.sqrt 9 = 3 from Nat.sqrt_eq' 3]
  unfold FloatLib.Numerics.Enclosure.BinaryGrid.LogPolynomial.logOddRectangular
  rw [show max 1 3 = 3 from rfl, show (9 : ℕ) / 3 = 3 from rfl, show (9 : ℕ) % 3 = 0 from rfl,
    powerTable_natInterval]
  have htail (P : Array (FloatLib.Numerics.Interval ℤ)) (start : ℕ) :
      FloatLib.Numerics.Enclosure.BinaryGrid.LogPolynomial.blockSum P start 0 =
        natInterval (0, 0) := rfl
  simp only [FloatLib.Numerics.Enclosure.BinaryGrid.LogPolynomial.blockHorner,
    FloatLib.Numerics.Enclosure.BinaryGrid.Internal.reverseHorner, htail, blockSum_natInterval,
    List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    mul_natInterval, add_natInterval]
  rfl

private theorem logOddRadius_natInterval (X Q : ℕ × ℕ) {TN TD : ℕ} (hT : TN < TD) :
    FloatLib.Numerics.Enclosure.BinaryGrid.logOddRadius seriesBits (natInterval X) (natInterval Q)
        ((TN : ℚ) / TD) 9 =
      natInterval
        ((natMul seriesBits (natPowNine seriesBits Q) X).1 * (TD * TD) / (TD * TD - TN * TN),
          ceilDiv ((natMul seriesBits (natPowNine seriesBits Q) X).2 * (TD * TD))
            (TD * TD - TN * TN)) := by
  have hsq : TN * TN < TD * TD := Nat.mul_self_lt_mul_self hT
  rw [FloatLib.Numerics.Enclosure.BinaryGrid.logOddRadius_def, pow_natInterval_nine,
    abs_natInterval, mul_natInterval]
  apply scaleRat_natInterval _
  have hTD : (0 : ℚ) < TD := by exact_mod_cast (show 0 < TD by omega)
  have hG : ((TD * TD - TN * TN : ℕ) : ℚ) = (TD : ℚ) * TD - TN * TN := by
    rw [Nat.cast_sub hsq.le]
    push_cast
    ring
  have hG' : (TD : ℚ) * TD - TN * TN ≠ 0 := by
    have : ((TN * TN : ℕ) : ℚ) < ((TD * TD : ℕ) : ℚ) := by exact_mod_cast hsq
    push_cast at this
    linarith
  rw [hG, Nat.cast_mul]
  field_simp

/-- **The short series in natural arithmetic.** For `x = XN / XD ≥ 1`, FloatLib's series
enclosure of degree 18 at 144 bits is `[2 m.lo - 2 r, 2 m.hi + 2 r]` for the natural replay
`(m, r) = logSeriesNat (XN - XD) (XN + XD)`. -/
private theorem logSeries_eq {XN XD : ℕ} (hXD : 0 < XD) (hle : XD ≤ XN) :
    FloatLib.Numerics.Enclosure.BinaryGrid.logSeries ((XN : ℚ) / XD) 18 seriesBits =
      ⟨((logSeriesNat (XN - XD) (XN + XD)).1.1 : ℤ) - (logSeriesNat (XN - XD) (XN + XD)).2 +
          (((logSeriesNat (XN - XD) (XN + XD)).1.1 : ℤ) - (logSeriesNat (XN - XD) (XN + XD)).2),
        ((logSeriesNat (XN - XD) (XN + XD)).1.2 : ℤ) + (logSeriesNat (XN - XD) (XN + XD)).2 +
          (((logSeriesNat (XN - XD) (XN + XD)).1.2 : ℤ) +
            (logSeriesNat (XN - XD) (XN + XD)).2)⟩ := by
  have hT : XN - XD < XN + XD := by omega
  have ht : ((XN : ℚ) / XD - 1) / ((XN : ℚ) / XD + 1) =
      ((XN - XD : ℕ) : ℚ) / ((XN + XD : ℕ) : ℚ) := by
    have hXD' : (0 : ℚ) < XD := by exact_mod_cast hXD
    rw [Nat.cast_sub hle, Nat.cast_add]
    field_simp
  rw [FloatLib.Numerics.Enclosure.BinaryGrid.logSeries_def]
  simp only
  have hX := natEnclosed_ordered (XN - XD) (XN + XD)
  have hQ := natSquareOrd_ordered seriesBits hX
  have hE : (Nat.shiftLeft (XN - XD) seriesBits / (XN + XD),
      ceilDiv (Nat.shiftLeft (XN - XD) seriesBits) (XN + XD)) = natEnclosed (XN - XD) (XN + XD) :=
    rfl
  rw [ht, enclose_natCast_div _ _ _, hE, square_natInterval,
    show (18 + 1) / 2 = 9 from rfl,
    logOddPolynomial_natInterval, logOddRadius_natInterval _ _ hT]
  rw [natSquare_eq_ord seriesBits hX, natLogOdd_eq_ord hX hQ, natPowNine_eq_ord seriesBits,
    natMul_eq_ord seriesBits (natPowNineOrd_ordered seriesBits hQ) hX,
    FloatLib.Numerics.Enclosure.BinaryGrid.around_def, BinaryGrid.add_def]
  rfl

/-- FloatLib's short logarithm of `XN / XD ∈ [1, 2)`, on the grid of 144 bits. -/
private theorem shortLogInterval_eq {XN XD : ℕ} (hXD : 0 < XD) (hle : XD ≤ XN) (hlt : XN < 2 * XD)
    {x : ℚ} (hx : 0 < x) (hxe : x = (XN : ℚ) / XD) :
    (shortLogInterval x hx).lo =
        (2 * ((logSeriesNat (XN - XD) (XN + XD)).1.1 : ℚ) -
          2 * (logSeriesNat (XN - XD) (XN + XD)).2) / 2 ^ 144 ∧
      (shortLogInterval x hx).hi =
        (2 * ((logSeriesNat (XN - XD) (XN + XD)).1.2 : ℚ) +
          2 * (logSeriesNat (XN - XD) (XN + XD)).2) / 2 ^ 144 := by
  subst hxe
  have hXD' : (0 : ℚ) < XD := by exact_mod_cast hXD
  have hnot : ¬((XN : ℚ) / XD < 1) := by
    rw [not_lt, le_div_iff₀ hXD', one_mul]
    exact_mod_cast hle
  have hone : XN / XD = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hscale : FloatLib.Numerics.Enclosure.logScale ((XN : ℚ) / XD) = 0 := by
    rw [FloatLib.Numerics.Enclosure.logScale_def, Nat.floor_div_eq_div, hone]
    rfl
  unfold shortLogInterval floatLibLogInterval
  simp only [FloatLib.Numerics.Enclosure.BinaryGrid.log_def,
    FloatLib.Numerics.Enclosure.BinaryGrid.logLarge_def, hnot, ↓reduceIte, hscale,
    logSeries_eq hXD hle, FloatLib.Numerics.Enclosure.BinaryGrid.toRationalInterval,
    FloatLib.Numerics.Interval.map, FloatLib.Numerics.Interval.BinaryGrid.toRat_eq_div]
  constructor <;> push_cast <;> ring

/-! ### The anchored logarithm of `N / D ≥ 1` -/

/-- The binary scale `log₂ ⌊N / D⌋` removed by FloatLib's argument reduction. -/
def natScale (N D : ℕ) : ℕ := Nat.log2 (Nat.div N D)

/-- The denominator `D 2 ^ s` of the reduced argument. -/
def natReducedDen (N D : ℕ) : ℕ := Nat.shiftLeft D (natScale N D)

/-- The anchor index of the reduced argument. -/
def natAnchor (N D : ℕ) : ℕ :=
  Nat.min 32 (Nat.sub (Nat.div (Nat.mul 32 N) (natReducedDen N D)) 32)

/-- The denominator of the argument of the short logarithm, whose numerator is `32 N`. -/
def natShortDen (N D : ℕ) : ℕ := Nat.mul (natReducedDen N D) (Nat.add 32 (natAnchor N D))

/-- The natural replay of the short series at the reduced argument. -/
def natShortSeries (N D : ℕ) : (ℕ × ℕ) × ℕ :=
  logSeriesNat (Nat.sub (Nat.mul 32 N) (natShortDen N D)) (Nat.add (Nat.mul 32 N) (natShortDen N D))

/-- `natAnchor N D` is less than `33`. -/
theorem natAnchor_lt (N D : ℕ) : natAnchor N D < 33 := by
  unfold natAnchor
  change min 32 _ < 33
  omega

/-- A constant nonnegative factor scales the lower endpoint. -/
private theorem const_mul_lo {c : ℚ} (hc : 0 ≤ c) (J : RationalInterval) :
    ((const c).mul J).lo = c * J.lo := by
  have h : c * J.lo ≤ c * J.hi := mul_le_mul_of_nonneg_left J.hle hc
  simp [mul_lo, h]

/-- A constant nonnegative factor scales the upper endpoint. -/
private theorem const_mul_hi {c : ℚ} (hc : 0 ≤ c) (J : RationalInterval) :
    ((const c).mul J).hi = c * J.hi := by
  have h : c * J.lo ≤ c * J.hi := mul_le_mul_of_nonneg_left J.hle hc
  simp [mul_hi, h]

/-- **The anchored logarithm in natural arithmetic.** For `N / D ≥ 1` whose short argument lies
in `[1, 2)`, the anchored interval is the anchor, the short series on the grid of 144 bits, and
the scale times the anchor of `2`. -/
theorem anchoredLogLargeInterval_eq (anchors : Fin 33 → RationalInterval) {N D : ℕ}
    (hD : 0 < D) (hle : natShortDen N D ≤ 32 * N) (hlt : 32 * N < 2 * natShortDen N D)
    {x : ℚ} (hq : 0 < x) (hxe : x = (N : ℚ) / D) :
    (anchoredLogLargeInterval anchors x hq).lo =
        (anchors ⟨natAnchor N D, natAnchor_lt N D⟩).lo +
          (2 * ((natShortSeries N D).1.1 : ℚ) - 2 * (natShortSeries N D).2) / 2 ^ 144 +
            (natScale N D : ℚ) * (anchors 32).lo ∧
      (anchoredLogLargeInterval anchors x hq).hi =
        (anchors ⟨natAnchor N D, natAnchor_lt N D⟩).hi +
          (2 * ((natShortSeries N D).1.2 : ℚ) + 2 * (natShortSeries N D).2) / 2 ^ 144 +
            (natScale N D : ℚ) * (anchors 32).hi := by
  subst hxe
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hscale : FloatLib.Numerics.Enclosure.logScale ((N : ℚ) / D) = natScale N D := by
    unfold natScale
    rw [FloatLib.Numerics.Enclosure.logScale_def, Nat.floor_div_eq_div]
    rfl
  have hden : ((natReducedDen N D : ℕ) : ℚ) = (D : ℚ) * 2 ^ natScale N D := by
    unfold natReducedDen
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
    push_cast
    ring
  have hred : (N : ℚ) / D / 2 ^ natScale N D = (N : ℚ) / (natReducedDen N D : ℕ) := by
    rw [hden, div_div]
  have hfl : ⌊(32 : ℚ) * ((N : ℚ) / D / 2 ^ natScale N D)⌋ =
      (((32 * N) / natReducedDen N D : ℕ) : ℤ) := by
    rw [hred, show (32 : ℚ) * ((N : ℚ) / (natReducedDen N D : ℕ)) =
      ((32 * N : ℕ) : ℚ) / (natReducedDen N D : ℕ) by push_cast; ring,
      Rat.floor_natCast_div_natCast]
    rfl
  have hanchor : logAnchorIndex ((N : ℚ) / D / 2 ^ natScale N D) =
      ⟨natAnchor N D, natAnchor_lt N D⟩ := by
    apply Fin.ext
    change min 32 (⌊32 * ((N : ℚ) / D / 2 ^ natScale N D)⌋.toNat - 32) = natAnchor N D
    rw [hfl, Int.toNat_natCast]
    rfl
  have hshort : (N : ℚ) / D / 2 ^ natScale N D /
      logAnchorArgument ⟨natAnchor N D, natAnchor_lt N D⟩ =
        ((32 * N : ℕ) : ℚ) / (natShortDen N D : ℕ) := by
    rw [hred]
    unfold logAnchorArgument natShortDen
    have hR : (0 : ℚ) < (natReducedDen N D : ℕ) := by
      rw [hden]
      positivity
    simp only [Nat.mul_eq, Nat.add_eq]
    push_cast
    field_simp
  have hx : (0 : ℚ) < (N : ℚ) / D / 2 ^ FloatLib.Numerics.Enclosure.logScale ((N : ℚ) / D) /
      logAnchorArgument (logAnchorIndex ((N : ℚ) / D /
        2 ^ FloatLib.Numerics.Enclosure.logScale ((N : ℚ) / D))) := by
    rw [hscale, hanchor, hshort]
    have h1 : 0 < natShortDen N D := by omega
    have h2 : 0 < 32 * N := by omega
    exact div_pos (by exact_mod_cast h2) (by exact_mod_cast h1)
  have hS := shortLogInterval_eq (XN := 32 * N) (XD := natShortDen N D) (by omega) hle hlt hx
    (by rw [hscale, hanchor, hshort])
  unfold anchoredLogLargeInterval
  simp only [add_lo, add_hi, const_mul_lo (Nat.cast_nonneg _), const_mul_hi (Nat.cast_nonneg _)]
  rw [hS.1, hS.2, hscale, hanchor]
  exact ⟨rfl, rfl⟩

end DeGregorio.Certificates.Residual.LogTable
