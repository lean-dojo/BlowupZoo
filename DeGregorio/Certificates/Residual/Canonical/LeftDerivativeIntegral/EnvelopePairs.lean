/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.PanelArithmetic
public import DeGregorio.Certificates.SlopeResidual.Pairs

/-!
# Integer forms of the divided-profile coefficient envelopes

Centered at the origin, the Hermite coefficients of panel `i` are integer numerators over the
denominators `800 D`, `D` and `D`, where `D` is the denominator of the stored nodal data
(`candidatePanelCoefficients_origin`): with the stored values `a, b` and slopes `da, db` of the
panel ends, `c = 2400 (b - a) - 2 da - db` and `d = 1600 (a - b) + da + db`, the coefficients of
degrees `0`, `2` and `3` are `(800 a - i da + i ^ 2 c - i ^ 3 d) / (800 D)`, `800 (c - 3 i d) / D`
and `640000 d / D`. The envelope inequalities become natural comparisons of these numerators on
pairs of natural numbers (`envelopeCheck`, `envelopeOriginCheck`, `thirdEnvelopeCheck`), and their
soundness lemmas give the rational inequalities back.
-/

@[expose] public section

open CAS.Numerics CAS.Splines
open DeGregorio.Profiles GlobalReplay

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

/-- The Hermite coefficients of degrees `0`, `2` and `3` centered at the origin. -/
private theorem hermite_origin (j a b da db D : ℚ) (hD : D ≠ 0) :
    translatedHermiteCoefficients (j / 800) (1 / 800) (a / D) (b / D) (da / D) (db / D) 0 0 =
        (800 * a - j * da + j ^ 2 * (2400 * (b - a) - 2 * da - db) -
          j ^ 3 * (1600 * (a - b) + da + db)) / (800 * D) ∧
      translatedHermiteCoefficients (j / 800) (1 / 800) (a / D) (b / D) (da / D) (db / D) 0 2 =
        800 * ((2400 * (b - a) - 2 * da - db) - 3 * j * (1600 * (a - b) + da + db)) / D ∧
      translatedHermiteCoefficients (j / 800) (1 / 800) (a / D) (b / D) (da / D) (db / D) 0 3 =
        640000 * (1600 * (a - b) + da + db) / D := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [translatedHermiteCoefficients, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] <;>
    field_simp <;> ring

/-- The numerators of the origin-centered coefficients of panel `i`, on pairs. -/
structure EnvelopePairs where
  /-- `c = 2400 (b - a) - 2 da - db`. -/
  c : ℕ × ℕ
  /-- `d = 1600 (a - b) + da + db`. -/
  d : ℕ × ℕ
  /-- The numerator `800 a - i da + i ^ 2 c - i ^ 3 d` of degree `0`. -/
  n0 : ℕ × ℕ
  /-- The numerator `c - 3 i d` of degree `2`. -/
  n2 : ℕ × ℕ

/-- The numerators of panel `i` from the stored nodal numerators. -/
def envelopePairs (i : ℕ) : EnvelopePairs :=
  let a := valuePair i
  let b := valuePair (i + 1)
  let da := slopePair i
  let db := slopePair (i + 1)
  let c := pairSub (pairSub (pairSmul 2400 (pairSub b a)) (pairSmul 2 da)) db
  let d := pairAdd (pairAdd (pairSmul 1600 (pairSub a b)) da) db
  ⟨c, d, pairSub (pairAdd (pairSub (pairSmul 800 a) (pairSmul i da)) (pairSmul (i * i) c))
      (pairSmul (i * i * i) d),
    pairSub c (pairSmul (3 * i) d)⟩

private theorem candidatePanelCoefficients_origin {i : ℕ} (hi : i < 8000) :
    candidatePanelCoefficients ⟨i, hi⟩ 0 0 =
        (pairValue (envelopePairs i).n0 : ℚ) / (800 * denominator) ∧
      candidatePanelCoefficients ⟨i, hi⟩ 0 2 =
        800 * (pairValue (envelopePairs i).n2 : ℚ) / denominator ∧
      candidatePanelCoefficients ⟨i, hi⟩ 0 3 =
        640000 * (pairValue (envelopePairs i).d : ℚ) / denominator := by
  have hD : (denominator : ℚ) ≠ 0 := by
    have : 0 < denominator := by unfold denominator; norm_num
    exact_mod_cast this.ne'
  obtain ⟨h0, h2, h3⟩ := hermite_origin i (valueInteger i) (valueInteger (i + 1))
    (slopeInteger i) (slopeInteger (i + 1)) denominator hD
  simp only [envelopePairs, pairValue_pairSub, pairValue_pairAdd, pairValue_pairSmul,
    pairValue_valuePair (by omega : i < 8001),
    pairValue_valuePair (by omega : i + 1 < 8001),
    pairValue_slopePair (by omega : i < 8001),
    pairValue_slopePair (by omega : i + 1 < 8001)]
  simp only [candidatePanelCoefficients, candidateValueQ, candidateSlopeQ, panelLeftQ,
    Fin.val_castSucc, Fin.val_succ]
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; push_cast; ring
  · rw [h2]; push_cast; ring
  · rw [h3]; push_cast; ring

/-- The two envelope inequalities of a panel `i ≠ 0`, cleared of denominators, on pairs. -/
def envelopeCheck (i : ℕ) : Bool :=
  let E := envelopePairs i
  Nat.ble (25600 * pairAbs E.n0 + 25600 * (i * i) * pairAbs E.n2 +
      51200 * (i * i * (i + 1)) * pairAbs E.d) (9 * denominator * (i * i)) &&
    Nat.ble (256000000 * pairAbs E.n0 + 256000000 * (i * i * i) * pairAbs E.d)
      (11 * denominator * (i * i * i))

/-- The two envelope inequalities of the panel at the origin, where the divided terms vanish,
cleared of denominators, on pairs. -/
def envelopeOriginCheck : Bool :=
  let E := envelopePairs 0
  Nat.ble (25600 * pairAbs E.c + 51200 * pairAbs E.d) (9 * denominator) &&
    Nat.ble (256000000 * pairAbs E.d) (11 * denominator)

/-- The third-jet envelope of panel `i`, cleared of denominators, on pairs. -/
def thirdEnvelopeCheck (i : ℕ) : Bool :=
  Nat.ble (26880000 * pairAbs (envelopePairs i).d) denominator

private theorem cast_pairAbs_rat (x : ℕ × ℕ) : (pairAbs x : ℚ) = |(pairValue x : ℚ)| := by
  have h : ((pairAbs x : ℤ) : ℚ) = ((|pairValue x| : ℤ) : ℚ) := by rw [cast_pairAbs]
  push_cast at h
  exact h

private theorem nodalDenominator_pos : (0 : ℚ) < denominator := by
  have h : 0 < denominator := by unfold denominator; norm_num
  exact_mod_cast h

private theorem envelope_coefficients_abs {i : ℕ} (hi : i < 8000) :
    |candidatePanelCoefficients ⟨i, hi⟩ 0 0| =
        (pairAbs (envelopePairs i).n0 : ℚ) / (800 * denominator) ∧
      |candidatePanelCoefficients ⟨i, hi⟩ 0 2| =
        800 * (pairAbs (envelopePairs i).n2 : ℚ) / denominator ∧
      |candidatePanelCoefficients ⟨i, hi⟩ 0 3| =
        640000 * (pairAbs (envelopePairs i).d : ℚ) / denominator := by
  obtain ⟨h0, h2, h3⟩ := candidatePanelCoefficients_origin hi
  have hD := nodalDenominator_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, abs_div, abs_of_pos (show (0 : ℚ) < 800 * denominator by positivity),
      cast_pairAbs_rat]
  · rw [h2, abs_div, abs_mul, abs_of_pos hD, cast_pairAbs_rat,
      abs_of_pos (show (0 : ℚ) < 800 by norm_num)]
  · rw [h3, abs_div, abs_mul, abs_of_pos hD, cast_pairAbs_rat,
      abs_of_pos (show (0 : ℚ) < 640000 by norm_num)]

/-- For a panel `0 < i < 8000`, a true `envelopeCheck i` proves the two envelope inequalities of
the coefficients of the candidate panel about `0`, with bounds `9/32` and `11/200`. -/
theorem envelope_of_check {i : ℕ} (hi : i < 8000) (hi0 : i ≠ 0) (h : envelopeCheck i = true) :
    |candidatePanelCoefficients ⟨i, hi⟩ 0 0| / ((i : ℚ) / 800) ^ 2 +
        |candidatePanelCoefficients ⟨i, hi⟩ 0 2| +
        2 * |candidatePanelCoefficients ⟨i, hi⟩ 0 3| * ((i + 1 : ℚ) / 800) ≤ 9 / 32 ∧
      2 * |candidatePanelCoefficients ⟨i, hi⟩ 0 0| / ((i : ℚ) / 800) ^ 3 +
        2 * |candidatePanelCoefficients ⟨i, hi⟩ 0 3| ≤ 11 / 200 := by
  obtain ⟨e0, e2, e3⟩ := envelope_coefficients_abs hi
  have hD := nodalDenominator_pos
  have hDne : (denominator : ℚ) ≠ 0 := hD.ne'
  rw [e0, e2, e3]
  simp only [envelopeCheck, Bool.and_eq_true, Nat.ble_eq] at h
  have hiq : (0 : ℚ) < i := by exact_mod_cast Nat.pos_of_ne_zero hi0
  have hine : (i : ℚ) ≠ 0 := hiq.ne'
  have h1 : 25600 * (pairAbs (envelopePairs i).n0 : ℚ) +
      25600 * ((i : ℚ) * i) * (pairAbs (envelopePairs i).n2 : ℚ) +
      51200 * ((i : ℚ) * i * (i + 1)) * (pairAbs (envelopePairs i).d : ℚ) ≤
        9 * (denominator : ℚ) * (i * i) := by
    exact_mod_cast h.1
  have h2' : 256000000 * (pairAbs (envelopePairs i).n0 : ℚ) +
      256000000 * ((i : ℚ) * i * i) * (pairAbs (envelopePairs i).d : ℚ) ≤
        11 * (denominator : ℚ) * (i * i * i) := by
    exact_mod_cast h.2
  constructor
  · calc _ = (25600 * (pairAbs (envelopePairs i).n0 : ℚ) +
          25600 * ((i : ℚ) * i) * (pairAbs (envelopePairs i).n2 : ℚ) +
          51200 * ((i : ℚ) * i * (i + 1)) * (pairAbs (envelopePairs i).d : ℚ)) /
            (32 * (denominator : ℚ) * (i * i)) := by
          field_simp
          ring
      _ ≤ 9 / 32 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
  · calc _ = (256000000 * (pairAbs (envelopePairs i).n0 : ℚ) +
          256000000 * ((i : ℚ) * i * i) * (pairAbs (envelopePairs i).d : ℚ)) /
            (200 * (denominator : ℚ) * (i * i * i)) := by
          field_simp
          ring
      _ ≤ 11 / 200 := by
        rw [div_le_iff₀ (by positivity)]
        linarith

/-- A true `envelopeOriginCheck` proves the two envelope inequalities of `envelope_of_check` for
the panel `i = 0` at the origin, where the quotients by `(i / 800) ^ 2` and `(i / 800) ^ 3` are
`0`. -/
theorem envelope_of_originCheck (h : envelopeOriginCheck = true) :
    |candidatePanelCoefficients ⟨0, by norm_num⟩ 0 0| / (((0 : ℕ) : ℚ) / 800) ^ 2 +
        |candidatePanelCoefficients ⟨0, by norm_num⟩ 0 2| +
        2 * |candidatePanelCoefficients ⟨0, by norm_num⟩ 0 3| * (((0 : ℕ) + 1 : ℚ) / 800) ≤
          9 / 32 ∧
      2 * |candidatePanelCoefficients ⟨0, by norm_num⟩ 0 0| / (((0 : ℕ) : ℚ) / 800) ^ 3 +
        2 * |candidatePanelCoefficients ⟨0, by norm_num⟩ 0 3| ≤ 11 / 200 := by
  obtain ⟨-, e2, e3⟩ := envelope_coefficients_abs (i := 0) (by norm_num)
  have hD := nodalDenominator_pos
  have hDne : (denominator : ℚ) ≠ 0 := hD.ne'
  have hn2 : pairValue (envelopePairs 0).n2 = pairValue (envelopePairs 0).c := by
    simp only [envelopePairs, pairValue_pairSub, pairValue_pairSmul, Nat.mul_zero,
      Nat.cast_zero, zero_mul, sub_zero]
  have hB : (pairAbs (envelopePairs 0).n2 : ℚ) = pairAbs (envelopePairs 0).c := by
    rw [cast_pairAbs_rat, cast_pairAbs_rat, hn2]
  simp only [envelopeOriginCheck, Bool.and_eq_true, Nat.ble_eq] at h
  have h1 : 25600 * (pairAbs (envelopePairs 0).c : ℚ) +
      51200 * (pairAbs (envelopePairs 0).d : ℚ) ≤ 9 * (denominator : ℚ) := by
    exact_mod_cast h.1
  have h2' : 256000000 * (pairAbs (envelopePairs 0).d : ℚ) ≤ 11 * (denominator : ℚ) := by
    exact_mod_cast h.2
  rw [e2, e3, hB]
  simp only [Nat.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    div_zero, zero_add]
  generalize (pairAbs (envelopePairs 0).c : ℚ) = C at h1 ⊢
  generalize (pairAbs (envelopePairs 0).d : ℚ) = E at h1 h2' ⊢
  constructor
  · calc _ = (25600 * C + 51200 * E) / (32 * (denominator : ℚ)) := by
          field_simp
          ring
      _ ≤ 9 / 32 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
  · calc _ = 256000000 * E / (200 * (denominator : ℚ)) := by
          field_simp
          ring
      _ ≤ 11 / 200 := by
        rw [div_le_iff₀ (by positivity)]
        linarith

/-- For a panel `i < 8000`, a true `thirdEnvelopeCheck i` proves that six times the absolute value
of the cubic coefficient of the candidate panel about `0` is at most `1/7`. -/
theorem thirdEnvelope_of_check {i : ℕ} (hi : i < 8000) (h : thirdEnvelopeCheck i = true) :
    6 * |candidatePanelCoefficients ⟨i, hi⟩ 0 3| ≤ 1 / 7 := by
  obtain ⟨-, -, h3⟩ := candidatePanelCoefficients_origin hi
  have hD := nodalDenominator_pos
  have hDne : (denominator : ℚ) ≠ 0 := hD.ne'
  simp only [thirdEnvelopeCheck, Nat.ble_eq] at h
  have h' : 26880000 * (pairAbs (envelopePairs i).d : ℚ) ≤ denominator := by
    exact_mod_cast h
  rw [h3, abs_div, abs_mul, abs_of_pos hD, ← cast_pairAbs_rat,
    abs_of_pos (show (0 : ℚ) < 640000 by norm_num)]
  calc _ = 26880000 * (pairAbs (envelopePairs i).d : ℚ) / (7 * (denominator : ℚ)) := by
        field_simp
        ring
    _ ≤ 1 / 7 := by
      rw [div_le_iff₀ (by positivity)]
      linarith

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
