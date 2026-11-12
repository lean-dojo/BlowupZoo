/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Pressure.Datum
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Real axis data

The choice of axis data in Section B.1 of the paper: the coefficients `D, A, d, L`, the axial
datum `U∗ = 4η + j`, the functions `H∗, W∗, Z∗` of equation (B.1), and the cutoff `χ` of (B.2).

Two parameter ranges appear. `NaturalAxisRange.Parameters` is the range
`0 < h ≤ 1/100, 0 < j ≤ 1/20` stated in Section B.1, and every qualitative statement is proved
there. `SmallParameters` is the tighter range `h, j ≤ 1/1000` used by some downstream files. It
gives sharper numerical bounds, and its qualitative lemmas are one-line specializations.

## Main definitions

* `D`, `A`, `d`, `L`, `U`, `H`, `W`, `Z`, `chi`: the axis data of (B.1) and (B.2).
* `SmallParameters`, `Parameters`: the two parameter ranges.

## Main results

* `exists_unique_root`: the unique zero `η₀` of `H∗` in `(-j/4, -j/5)`.
* `Z_at_root_lower`: the bound `Z∗(η₀) > j/5`.
* `exists_cutoff_parameters`: the cutoff parameters `δ∗, σ∗` of (B.2).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section B.1: the axis data (B.1), the zero `η₀` of `H∗`, the lower bounds for `−W∗` and `Z∗(η₀)`,
  and the cutoff choice (B.2).
-/
public section

noncomputable section

namespace NavierStokes.NaturalAxisData

open Set
open scoped ContDiff Topology

/-- The similarity drift coefficient `D = 1/2 - h` of Section B.1. -/
@[expose] def D (h : ℝ) : ℝ := 1 / 2 - h
/-- The similarity amplitude exponent `A = 1/2 + h` of Section B.1. -/
@[expose] def A (h : ℝ) : ℝ := 1 / 2 + h
/-- The edge factor `d = 1 - η²`, which vanishes at the two ends of `[-1, 1]`. -/
@[expose] def d (η : ℝ) : ℝ := 1 - η ^ 2
/-- The factor `L = 1 - 2hη²` that multiplies the parameter derivative in the profile equations. -/
@[expose] def L (h η : ℝ) : ℝ := 1 - 2 * h * η ^ 2
/-- The axial velocity datum `U∗ = 4η + j` on the axis, equation (B.1). -/
@[expose] def U (j η : ℝ) : ℝ := 4 * η + j
/-- The transport coefficient `H∗ = Dη + dU∗` of equation (B.1). -/
@[expose] def H (h j η : ℝ) : ℝ := D h * η + d η * U j η
/-- The coefficient `W∗ = 1 - dU∗' - 2DηU∗` of equation (B.1), written with `U∗' = 4`. -/
@[expose] def W (h j η : ℝ) : ℝ := 1 - 4 * d η - 2 * D h * η * U j η
/-- The angular source `Z∗` of equation (B.1) for a pressure datum `P`. -/
@[expose] def Z (h j : ℝ) (P : ℝ → ℝ) (η : ℝ) : ℝ :=
  -A h * (1 - 2 * η * U j η) * U j η - H h j η * 4 -
    d η * deriv P η + 4 * A h * η * P η

/-- The cutoff `χ = H∗² / (H∗² + σ²)` of equation (B.2). -/
@[expose] def chi (h j σ η : ℝ) : ℝ := (H h j η) ^ 2 / ((H h j η) ^ 2 + σ ^ 2)

/-- A tighter parameter range `0 < h, j ≤ 1/1000`, inside the range of Section B.1. -/
structure SmallParameters (h j : ℝ) : Prop where
  /-- The height parameter is positive. -/
  h_pos : 0 < h
  /-- The height parameter is at most one thousandth. -/
  h_le : h ≤ 1 / 1000
  /-- The axis amplitude is positive. -/
  j_pos : 0 < j
  /-- The axis amplitude is at most one thousandth. -/
  j_le : j ≤ 1 / 1000

/-- Under the small parameters, `D` lies in `[0.499, 1/2)`. -/
private theorem D_bounds {h j : ℝ} (p : SmallParameters h j) :
    499 / 1000 ≤ D h ∧ D h < 1 / 2 := by
  unfold D
  constructor <;> linarith [p.h_pos, p.h_le]

/-- Under the small parameters, `D` is positive. -/
theorem D_pos {h j : ℝ} (p : SmallParameters h j) : 0 < D h := by
  linarith [(D_bounds p).1]

/-- The edge factor `d` is nonnegative on `[-1, 1]`. -/
theorem d_nonneg {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1) : 0 ≤ d η := by
  have hp := mul_nonneg (sub_nonneg.mpr hη.2)
    (show 0 ≤ η + 1 by linarith [hη.1])
  unfold d
  nlinarith

/-- Under the small parameters, `L` is positive on `[-1, 1]`. -/
theorem L_pos {h j η : ℝ} (p : SmallParameters h j)
    (hη : η ∈ Icc (-1 : ℝ) 1) : 0 < L h η := by
  have hp := mul_nonneg p.h_pos.le (d_nonneg hη)
  dsimp [d, L] at *
  nlinarith [p.h_le]

/-- Under the small parameters, `-W∗ ≥ 2.991` on `[-1, 1]` (cf. Section B.1). -/
theorem neg_W_lower_bound {h j η : ℝ} (p : SmallParameters h j)
    (hη : η ∈ Icc (-1 : ℝ) 1) : 2991 / 1000 ≤ -W h j η := by
  have hDj : 0 ≤ 2 * D h * j :=
    mul_nonneg (mul_nonneg (by norm_num) (D_pos p).le) p.j_pos.le
  have hDjle : 2 * D h * j ≤ j := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * D h by linarith [(D_bounds p).2]) p.j_pos.le]
  have hηDj : -(2 * D h * j) ≤ 2 * D h * j * η := by cas
  have hhη : h * η ^ 2 ≤ h := by
    have hp := mul_nonneg p.h_pos.le (d_nonneg hη)
    dsimp [d] at hp
    nlinarith
  rw [show -W h j η = 3 - 8 * h * η ^ 2 + 2 * D h * j * η by unfold W U d D; ring]
  nlinarith [p.h_le, p.j_le]

/-- The coefficient `H∗` is a smooth function of `η`. -/
theorem H_contDiff (h j : ℝ) : ContDiff ℝ ∞ (H h j) := by cas

/-- The properties of the pressure datum `Π0` used in Section B.1: smooth,
at most `-1` on `[-1, 1]`, and `ηΠ0' ≥ 0`. The sign condition is weak, so a
vanishing derivative is allowed. -/
structure PressureData (P : ℝ → ℝ) : Prop where
  /-- The axis pressure datum is smooth on the real line. -/
  smooth : ContDiff ℝ ∞ P
  /-- The pressure datum is at most minus one on the closed parameter interval. -/
  negative : ∀ η ∈ Icc (-1 : ℝ) 1, P η ≤ -1
  /-- The pressure derivative has the sign of the parameter on the closed interval. -/
  derivative_sign : ∀ η ∈ Icc (-1 : ℝ) 1, 0 ≤ η * deriv P η

/-- The cutoff `χ` takes values in `[0, 1)` for positive `σ`. -/
theorem chi_bounds (h j : ℝ) {σ : ℝ} (hσ : 0 < σ) (η : ℝ) :
    0 ≤ chi h j σ η ∧ chi h j σ η < 1 := by
  have hsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hden : 0 < (H h j η) ^ 2 + σ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) hsq
  constructor
  · exact div_nonneg (sq_nonneg _) hden.le
  · exact (div_lt_one hden).mpr (lt_add_of_pos_right _ hsq)

/-- The integral pressure datum with ideal prefix `g = B² e^(y/5)`, `a = 1` for
`y ≤ 0` satisfies `PressureData` whenever `B ≥ 2` (compare Lemma A.5). -/
theorem pressureData_of_ideal_prefix {g a : ℝ → ℝ} {cap B : ℝ}
    (hp : PressureDatum.Admissible g a cap) (hB : 2 ≤ B)
    (hg : ∀ y ≤ 0, g y = B ^ 2 * Real.exp ((1 / 5 : ℝ) * y))
    (ha : ∀ y ≤ 0, a y = 1) :
    PressureData (PressureDatum.pressure g a) := by
  have hBpos : 0 < B := by linarith
  have hmass := PressureDatum.exponent_mass_pos_of_ideal_prefix hp hBpos hg ha
  refine ⟨PressureDatum.pressure_contDiff hp, ?_, ?_⟩
  · intro η hη
    have hηsq : η ^ 2 ≤ 1 := by cega
    have hden : 0 < 1 + η ^ 2 := by positivity
    have hi : 1 / 2 ≤ (1 + η ^ 2)⁻¹ := by cega
    have hisq : (1 / 4 : ℝ) ≤ ((1 + η ^ 2)⁻¹) ^ 2 := by nlinarith
    have hBsq : (4 : ℝ) ≤ B ^ 2 := by nlinarith
    have hprod : (1 : ℝ) ≤ B ^ 2 * ((1 + η ^ 2)⁻¹) ^ 2 := by nlinarith
    have hpressure := PressureDatum.pressure_le_of_ideal_prefix hp hg ha η
    nlinarith
  · intro η hη
    rcases lt_trichotomy η 0 with hn | rfl | hpη
    · exact (mul_pos_of_neg_of_neg hn (PressureDatum.deriv_pressure_neg hp hmass hn)).le
    · simp
    · exact (mul_pos hpη (PressureDatum.deriv_pressure_pos hp hmass hpη)).le

end NavierStokes.NaturalAxisData

namespace NavierStokes.NaturalAxisRange

open Set NaturalAxisData
open scoped ContDiff

/-- The parameter range `0 < h ≤ 1/100, 0 < j ≤ 1/20` stated in Section B.1. -/
structure Parameters (h j : ℝ) : Prop where
  /-- The height parameter is positive. -/
  h_pos : 0 < h
  /-- The height parameter is at most one hundredth. -/
  h_le : h ≤ 1 / 100
  /-- The axis amplitude is positive. -/
  j_pos : 0 < j
  /-- The axis amplitude is at most one twentieth. -/
  j_le : j ≤ 1 / 20

/-- The small parameters lie in the range of Section B.1. -/
theorem ofSmall {h j : ℝ} (p : NaturalAxisData.SmallParameters h j) : Parameters h j :=
  ⟨p.h_pos, by linarith [p.h_le], p.j_pos, by linarith [p.j_le]⟩

/-- A small-parameter witness coerces to the range of Section B.1. -/
instance {h j : ℝ} : CoeOut (NaturalAxisData.SmallParameters h j) (Parameters h j) := ⟨ofSmall⟩

/-- On the range of Section B.1, `D` lies in `[0.49, 1/2)`. -/
private theorem D_bounds {h j : ℝ} (p : Parameters h j) :
    49 / 100 ≤ D h ∧ D h < 1 / 2 := by
  unfold D
  constructor <;> linarith [p.h_pos, p.h_le]

/-- On the range of Section B.1, `D` is positive. -/
theorem D_pos {h j : ℝ} (p : Parameters h j) : 0 < D h := by
  linarith [(D_bounds p).1]

/-- On the range of Section B.1, `A` lies in `(1/2, 0.51]`. -/
private theorem A_bounds {h j : ℝ} (p : Parameters h j) :
    1 / 2 < A h ∧ A h ≤ 51 / 100 := by
  unfold A
  constructor <;> linarith [p.h_pos, p.h_le]

/-- On the range of Section B.1, `A` is positive. -/
private theorem A_pos {h j : ℝ} (p : Parameters h j) : 0 < A h := by
  linarith [(A_bounds p).1]

/-- On the range of Section B.1, `L ≥ 0.98` on `[-1, 1]`. -/
private theorem L_lower_bound {h j η : ℝ} (p : Parameters h j)
    (hη : η ∈ Icc (-1 : ℝ) 1) : 49 / 50 ≤ L h η := by
  have hp := mul_nonneg p.h_pos.le (d_nonneg hη)
  dsimp [d, L] at *
  nlinarith [p.h_le]

/-- On the range of Section B.1, `L` is positive on `[-1, 1]`. -/
theorem L_pos {h j η : ℝ} (p : Parameters h j)
    (hη : η ∈ Icc (-1 : ℝ) 1) : 0 < L h η := by
  linarith [L_lower_bound p hη]

/-- `H∗` has exactly one zero `η₀` in `[-1, 1]`, and it lies in `(-j/4, -j/5)` (Section B.1).
Existence is the intermediate value theorem between the test points `-j/4` and `-j/5`. Every zero
is negative, since `H∗ > 0` for `η ≥ 0`, and uniqueness follows from the cross identity
`H∗(x)d(y) - H∗(y)d(x) = (x - y)(D(1 + xy) + 4d(x)d(y))`. -/
theorem exists_unique_root {h j : ℝ} (p : Parameters h j) :
    ∃ η₀ : ℝ, η₀ ∈ Ioo (-j / 4) (-j / 5) ∧ H h j η₀ = 0 ∧
      ∀ η ∈ Icc (-1 : ℝ) 1, H h j η = 0 → η = η₀ := by
  have hleft : H h j (-j / 4) < 0 := by
    rw [show H h j (-j / 4) = -(D h * j) / 4 by unfold H U d; ring]
    have hp := mul_pos (D_pos p) p.j_pos
    linarith
  have hright : 0 < H h j (-j / 5) := by
    rw [show H h j (-j / 5) = (j / 5) * (1 - D h - j ^ 2 / 25) by unfold H U d; ring]
    apply mul_pos (div_pos p.j_pos (by norm_num))
    have hj1 : j ≤ 1 := by linarith [p.j_le]
    have hj2 : j ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hj1) (show 0 ≤ j + 1 by linarith [p.j_pos])]
    nlinarith [(D_bounds p).2]
  have hneg {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1) (hzero : H h j η = 0) : η < 0 := by
    by_contra hn
    rcases eq_or_lt_of_le (le_of_not_gt hn) with heq | hpos
    · subst η
      simp [H, U, d] at hzero
      linarith [p.j_pos]
    · have hU : 0 ≤ U j η := by dsimp [U]; linarith [p.j_pos]
      exact (ne_of_gt (show 0 < H h j η from
        add_pos_of_pos_of_nonneg (mul_pos (D_pos p) hpos) (mul_nonneg (d_nonneg hη) hU))) hzero
  have hab : -j / 4 ≤ -j / 5 := by linarith [p.j_pos]
  obtain ⟨η₀, hη₀, hz⟩ :=
    intermediate_value_Ioo (f := H h j) hab (H_contDiff h j).continuous.continuousOn
      (show (0 : ℝ) ∈ Ioo (H h j (-j / 4)) (H h j (-j / 5)) from ⟨hleft, hright⟩)
  have hI : η₀ ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hη₀.1, hη₀.2, p.j_le, p.j_pos]
  refine ⟨η₀, hη₀, hz, fun x hx hx0 ↦ ?_⟩
  have hxy : 0 < x * η₀ := mul_pos_of_neg_of_neg (hneg hx hx0) (hneg hI hz)
  have hp : 0 < D h * (1 + x * η₀) + 4 * d x * d η₀ :=
    add_pos_of_pos_of_nonneg (mul_pos (D_pos p) (by linarith))
      (mul_nonneg (mul_nonneg (by norm_num) (d_nonneg hx)) (d_nonneg hI))
  have hid : H h j x * d η₀ - H h j η₀ * d x =
      (x - η₀) * (D h * (1 + x * η₀) + 4 * d x * d η₀) := by cas
  rw [hx0, hz] at hid
  have heq := (mul_eq_zero.mp (by linarith : (x - η₀) * _ = 0)).resolve_right (ne_of_gt hp)
  linarith

/-- At a zero of `H∗` in `(-j/4, -j/5)`, a pressure with `P ≤ -1` and `P' ≤ 0` gives `Z∗ > j/5`. -/
theorem Z_at_root_lower {h j η : ℝ} {P : ℝ → ℝ} (p : Parameters h j)
    (hη : η ∈ Ioo (-j / 4) (-j / 5)) (hz : H h j η = 0)
    (hP : P η ≤ -1) (hP' : deriv P η ≤ 0) : j / 5 < Z h j P η := by
  have hηn : η < 0 := by linarith [hη.2, p.j_pos]
  have hI : η ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hη.1, hη.2, p.j_pos, p.j_le]
  have hU : 0 < U j η := by dsimp [U]; linarith [hη.1]
  have hUj : U j η < j / 5 := by dsimp [U]; linarith [hη.2]
  have hrU : -η * U j η ≤ U j η := by cas
  have hfactor : 1 - 2 * η * U j η ≤ 2 := by nlinarith [p.j_le]
  have hadverse : (1 - 2 * η * U j η) * U j η < 2 * j / 5 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hfactor hU.le) (by linarith)
  have hpressure := mul_le_mul_of_nonpos_left hP hηn.le
  have hcore : 2 * j / 5 < -(1 - 2 * η * U j η) * U j η + 4 * η * P η := by grind
  have hderiv : d η * deriv P η ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (d_nonneg hI) hP'
  calc
    j / 5 ≤ A h * (2 * j / 5) := by
      nlinarith [mul_nonneg (show 0 ≤ A h - 1 / 2 by linarith [(A_bounds p).1]) p.j_pos.le]
    _ < A h * (-(1 - 2 * η * U j η) * U j η + 4 * η * P η) :=
      mul_lt_mul_of_pos_left hcore (A_pos p)
    _ ≤ Z h j P η := by
      unfold Z
      rw [hz]
      nlinarith

/-- The cutoff parameters `δ∗ = j/10, σ∗` of (B.2) exist, and the resulting `χ` is smooth. Since
`Z∗(η₀) > j/5` at the unique zero `η₀` of `H∗`, the square `H∗²` has a positive minimum `m` on the
compact set where `|Z∗| ≤ j/10`, and `σ∗ = √m / 20` gives `χ > 0.99` there. -/
theorem exists_cutoff_parameters {h j : ℝ} {P : ℝ → ℝ}
    (p : Parameters h j) (pP : PressureData P) :
    ∃ δ σ : ℝ, 0 < δ ∧ 0 < σ ∧
      (∀ η ∈ Icc (-1 : ℝ) 1, |Z h j P η| ≤ δ → 99 / 100 < chi h j σ η) ∧
      ContDiff ℝ ∞ (chi h j σ) := by
  obtain ⟨η₀, hη₀, hz, huniq⟩ := exists_unique_root p
  have hI : η₀ ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hη₀.1, hη₀.2, p.j_pos, p.j_le]
  have hn : η₀ < 0 := by linarith [hη₀.2, p.j_pos]
  have hP' : deriv P η₀ ≤ 0 := by
    by_contra hp
    exact (not_lt_of_ge (pP.derivative_sign η₀ hI)) (mul_neg_of_neg_of_pos hn (lt_of_not_ge hp))
  have hZpos := Z_at_root_lower p hη₀ hz (pP.negative η₀ hI) hP'
  let K : Set ℝ := Icc (-1) 1 ∩ {η | |Z h j P η| ≤ j / 10}
  have hZc : Continuous (Z h j P) := by
    have hc : Continuous P := pP.smooth.continuous
    have hd : Continuous (deriv P) := pP.smooth.continuous_deriv
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
    unfold Z H U d
    fun_prop
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le hZc.abs continuous_const)
  have hpositive : ∀ η ∈ K, 0 < (H h j η) ^ 2 := by
    refine fun η hη ↦ sq_pos_of_ne_zero fun hzero ↦ ?_
    have hbound : Z h j P η ≤ j / 10 := (le_abs_self _).trans hη.2
    rw [huniq η hη.1 hzero] at hbound
    linarith [p.j_pos]
  obtain ⟨m, hm, hbound⟩ := hK.exists_forall_le'
    ((H_contDiff h j).continuous.pow 2).continuousOn hpositive
  let σ : ℝ := Real.sqrt m / 20
  have hσ : 0 < σ := div_pos (Real.sqrt_pos.mpr hm) (by norm_num)
  have hsq : σ ^ 2 = m / 400 := by grind
  refine ⟨j / 10, σ, div_pos p.j_pos (by norm_num), hσ, fun η hη hZ ↦ ?_, ?_⟩
  · have hH : m ≤ (H h j η) ^ 2 := hbound η ⟨hη, hZ⟩
    have hden : 0 < (H h j η) ^ 2 + σ ^ 2 := by nlinarith [sq_nonneg σ]
    unfold chi
    apply (lt_div_iff₀ hden).mpr
    nlinarith
  · unfold chi
    apply ((H_contDiff h j).pow 2).div (((H_contDiff h j).pow 2).add contDiff_const)
    exact fun η ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hσ))

end NavierStokes.NaturalAxisRange
