/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Schedule
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import CAS.CEGA -- shake: keep: registers the box route for the cosine bound in FW_linear.
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import CAS.Tactic.BoxInequality
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# A design in the admissible range

`DesignParams.AdmissibleInhabited` asks for an admissible design, and its proof builds one by hand,
`designW`. Its step `eta` is Mathlib's smooth step `Real.smoothTransition`, and every other
profile is made from it: the kick bump `eta2W` (a product of a rising and a falling step divided by
its mass), the profile `FW`, equal to `s` for `|s| ≤ 1/2`, and the radial profiles `chi0W`,
`fBumpW`, `HW` and `phi0W`. The masses of the bumps are proved positive and never evaluated, and the
bounds `H2W`, `H1pW`, `H2pW` are read off without a computation. `designW_admissible` checks the
clauses of `Admissible`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore.DesignParams

open BoussinesqBlowup

namespace AdmissibleInhabited

/-- The raw kick bump `η(4y - 1) η(3 - 4y)`, a product of a rising and a falling smooth step. -/
def eta2Raw (y : ℝ) : ℝ := Real.smoothTransition (4 * y - 1) * Real.smoothTransition (3 - 4 * y)

/-- The raw kick bump is nonnegative. -/
private theorem eta2Raw_nonneg (y : ℝ) : 0 ≤ eta2Raw y :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The raw kick bump is at most 1. -/
private theorem eta2Raw_le_one (y : ℝ) : eta2Raw y ≤ 1 := by
  unfold eta2Raw
  have h1 := Real.smoothTransition.le_one (4 * y - 1)
  have h2 := Real.smoothTransition.le_one (3 - 4 * y)
  have h3 := Real.smoothTransition.nonneg (4 * y - 1)
  nlinarith

/-- The raw kick bump is smooth. -/
private theorem eta2Raw_contDiff : ContDiff ℝ ∞ eta2Raw := by
  unfold eta2Raw
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The raw kick bump vanishes for `y ≤ 1/4` and for `y ≥ 3/4`. -/
private theorem eta2Raw_zero {y : ℝ} (hy : y ≤ 1 / 4 ∨ 3 / 4 ≤ y) : eta2Raw y = 0 := by
  unfold eta2Raw
  rcases hy with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [mul_comm, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- The raw kick bump vanishes outside `[1/4, 3/4]`. -/
private theorem eta2Raw_zero' {y : ℝ} (hy : y ∉ Icc (1 / 4 : ℝ) (3 / 4)) : eta2Raw y = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hy
  rcases hy with h | h
  · exact eta2Raw_zero (Or.inl h.le)
  · exact eta2Raw_zero (Or.inr h.le)

/-- The support of the raw kick bump lies in `[1/4, 3/4]`. -/
private theorem eta2Raw_support : Function.support eta2Raw ⊆ Icc (1 / 4 : ℝ) (3 / 4) := by
  intro y hy
  by_contra h
  exact hy (eta2Raw_zero' h)

/-- The raw kick bump is positive on `(3/8, 5/8)`. -/
private theorem eta2Raw_pos {y : ℝ} (hy : y ∈ Ioo (3 / 8 : ℝ) (5 / 8)) : 0 < eta2Raw y := by
  obtain ⟨h1, h2⟩ := hy
  exact mul_pos (Real.smoothTransition.pos_of_pos (by linarith))
    (Real.smoothTransition.pos_of_pos (by linarith))

/-- The raw kick bump has compact support. -/
private theorem eta2Raw_hasCompactSupport : HasCompactSupport eta2Raw :=
  HasCompactSupport.intro (K := Icc (1 / 4 : ℝ) (3 / 4)) isCompact_Icc (fun _ hy ↦ eta2Raw_zero' hy)

/-- The raw kick bump is integrable. -/
private theorem eta2Raw_integrable : Integrable eta2Raw :=
  eta2Raw_contDiff.continuous.integrable_of_hasCompactSupport eta2Raw_hasCompactSupport

/-- The raw kick bump has positive integral. -/
private theorem eta2Raw_integral_pos : 0 < ∫ y, eta2Raw y := by
  rw [integral_pos_iff_support_of_nonneg eta2Raw_nonneg eta2Raw_integrable]
  have hsub : Ioo (3 / 8 : ℝ) (5 / 8) ⊆ Function.support eta2Raw :=
    fun y hy ↦ (eta2Raw_pos hy).ne'
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; norm_num) (measure_mono hsub)

/-- The mass `∫ eta2Raw` of the raw kick bump. -/
def eta2Mass : ℝ := ∫ y, eta2Raw y

/-- The mass of the raw kick bump is positive. -/
private theorem eta2Mass_pos : 0 < eta2Mass := eta2Raw_integral_pos

/-- The kick bump of the witness, the raw bump divided by its mass, so of total mass 1. -/
def eta2W (y : ℝ) : ℝ := eta2Mass⁻¹ * eta2Raw y

/-- The profile of the witness, `arctan (sin s / cos s) · η(4 cos s - 2)`, which is `s` near 0 and
vanishes where `cos s ≤ 1/2`. -/
def FW (s : ℝ) : ℝ :=
  Real.arctan (Real.sin s / Real.cos s) * Real.smoothTransition (4 * Real.cos s - 2)

/-- The witness profile is smooth. -/
private theorem FW_contDiff : ContDiff ℝ ∞ FW := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hc : 1 / 4 < Real.cos s
  · have hne : Real.cos s ≠ 0 := by linarith
    unfold FW
    apply ContDiffAt.mul
    · exact Real.contDiff_arctan.contDiffAt.comp s
        ((Real.contDiff_sin.contDiffAt).div (Real.contDiff_cos.contDiffAt) hne)
    · exact Real.smoothTransition.contDiff.contDiffAt.comp s (by fun_prop)
  · have hev : ∀ᶠ s' in 𝓝 s, FW s' = 0 := by
      have hopen : IsOpen {s' : ℝ | Real.cos s' < 1 / 2} :=
        isOpen_lt Real.continuous_cos continuous_const
      have hmem : s ∈ {s' : ℝ | Real.cos s' < 1 / 2} := by grind
      filter_upwards [hopen.mem_nhds hmem] with s' hs'
      have hs'' : Real.cos s' < 1 / 2 := hs'
      unfold FW
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [hs'']), mul_zero]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

/-- The witness profile is odd. -/
private theorem FW_odd (s : ℝ) : FW (-s) = -FW s := by
  unfold FW
  rw [Real.sin_neg, Real.cos_neg, neg_div, Real.arctan_neg, neg_mul]

/-- The witness profile is `2π` periodic. -/
private theorem FW_periodic : Function.Periodic FW (2 * π) := by
  intro s
  unfold FW
  rw [Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The witness profile equals `s` for `|s| ≤ 1/2`. -/
private theorem FW_linear (s : ℝ) (hs : |s| ≤ 1 / 2) : FW s = s := by
  have hs' := abs_le.1 hs
  have hcos : 3 / 4 ≤ Real.cos s := by cas
  have hpi : -(π / 2) < s ∧ s < π / 2 := by
    constructor <;> linarith [Real.pi_gt_three]
  unfold FW
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan hpi.1 hpi.2]

/-- For a `C¹` function whose derivative vanishes outside `[a, b]`, every value of `|g'|` is at most
its supremum over `[a, b]`. -/
private theorem abs_deriv_le_sSup {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {a b : ℝ} (hab : a ≤ b)
    (hz : ∀ t ∉ Icc a b, deriv g t = 0) (t : ℝ) :
    |deriv g t| ≤ sSup ((fun s ↦ |deriv g s|) '' Icc a b) := by
  have hcont : Continuous fun s ↦ |deriv g s| :=
    (hg.continuous_deriv (le_refl _)).abs
  have hbdd : BddAbove ((fun s ↦ |deriv g s|) '' Icc a b) :=
    (isCompact_Icc.image hcont).bddAbove
  by_cases ht : t ∈ Icc a b
  · exact le_csSup hbdd (mem_image_of_mem _ ht)
  · rw [hz t ht, abs_zero]
    exact le_trans (abs_nonneg (deriv g a))
        (le_csSup hbdd (mem_image_of_mem _ (left_mem_Icc.2 hab)))

/-- The derivative of the smooth step vanishes outside `[0, 1]`. -/
private theorem smoothTransition_deriv_zero (t : ℝ) (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h | h
  · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds h] with s hs
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]
  · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds h] with s hs
      exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
    rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]

/-- The bound `H1'` of the witness, the supremum of `|η'|` over `[0, 1]`. -/
def H1pW : ℝ := sSup ((fun s ↦ |deriv Real.smoothTransition s|) '' Icc (0 : ℝ) 1)

/-- `|η'| ≤ H1pW` everywhere. -/
private theorem smoothTransition_deriv_bound (t : ℝ) : |deriv Real.smoothTransition t| ≤ H1pW :=
  abs_deriv_le_sSup (Real.smoothTransition.contDiff (n := 1)) zero_le_one
    smoothTransition_deriv_zero t

/-- The kick bump is smooth. -/
private theorem eta2W_contDiff : ContDiff ℝ ∞ eta2W := contDiff_const.mul eta2Raw_contDiff

/-- The derivative of the kick bump vanishes outside `[1/4, 3/4]`. -/
private theorem eta2W_deriv_zero (t : ℝ) (ht : t ∉ Icc (1 / 4 : ℝ) (3 / 4)) :
    deriv eta2W t = 0 := by
  have hev : eta2W =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
    change eta2Mass⁻¹ * eta2Raw s = 0
    rw [eta2Raw_zero' (show s ∉ Icc (1 / 4 : ℝ) (3 / 4) from hs), mul_zero]
  rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]

/-- The bound `H2'` of the witness, the supremum of `|η₂'|` over `[1/4, 3/4]`. -/
def H2pW : ℝ := sSup ((fun s ↦ |deriv eta2W s|) '' Icc (1 / 4 : ℝ) (3 / 4))

/-- `|η₂'| ≤ H2pW` everywhere. -/
private theorem eta2W_deriv_bound (t : ℝ) : |deriv eta2W t| ≤ H2pW :=
  abs_deriv_le_sSup (eta2W_contDiff.of_le (by norm_cast)) (by norm_num) eta2W_deriv_zero t

/-- The radial cutoff of the witness, `η(9 - |x|²)`, equal to 1 for `|x| ≤ √8` and to 0 for
`|x| ≥ 3`. -/
def chi0W (x : R2) : ℝ := Real.smoothTransition (9 - ‖x‖ ^ 2)

/-- The envelope bump of the witness, `η((15/16 - |x|²) · 16/11)`, equal to 1 for `|x| ≤ 1/2`. -/
def fBumpW (x : R2) : ℝ := Real.smoothTransition ((15 / 16 - ‖x‖ ^ 2) * (16 / 11))

/-- The stirring stream function of the witness, `|x|²/2 · η(37 - |x|²)`. -/
def HW (x : R2) : ℝ := ‖x‖ ^ 2 / 2 * Real.smoothTransition (37 - ‖x‖ ^ 2)

/-- The raw radial bump `η(1 - 16 |x|²)`, supported in the ball of radius `1/4`. -/
def phi0Raw (x : R2) : ℝ := Real.smoothTransition (1 - 16 * ‖x‖ ^ 2)

/-- `x ↦ |x|²` is smooth. -/
private theorem normSq_contDiff : ContDiff ℝ ∞ (fun x : R2 ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ

/-- The witness cutoff is smooth. -/
private theorem chi0W_contDiff : ContDiff ℝ ∞ chi0W :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub normSq_contDiff)

/-- The witness envelope bump is smooth. -/
private theorem fBumpW_contDiff : ContDiff ℝ ∞ fBumpW :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub normSq_contDiff).mul contDiff_const)

/-- The witness stream function is smooth. -/
private theorem HW_contDiff : ContDiff ℝ ∞ HW :=
  (normSq_contDiff.div_const 2).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub normSq_contDiff))

/-- The raw radial bump is smooth. -/
private theorem phi0Raw_contDiff : ContDiff ℝ ∞ phi0Raw :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul normSq_contDiff))

/-- The witness cutoff vanishes for `|x| ≥ 3`. -/
private theorem chi0W_zero {x : R2} (hx : 3 ≤ ‖x‖) : chi0W x = 0 := by cas

/-- The witness envelope bump vanishes for `|x| ≥ √(15/16)`. -/
private theorem fBumpW_zero {x : R2} (hx : Real.sqrt (15 / 16) ≤ ‖x‖) : fBumpW x = 0 := by
  unfold fBumpW
  have h : 15 / 16 ≤ ‖x‖ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 15 / 16 by norm_num)
    nlinarith [Real.sqrt_nonneg (15 / 16 : ℝ)]
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- The witness stream function vanishes for `|x| ≥ √37`. -/
private theorem HW_zero {x : R2} (hx : Real.sqrt 37 ≤ ‖x‖) : HW x = 0 := by
  unfold HW
  have h : 37 ≤ ‖x‖ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 37 by norm_num)
    nlinarith [Real.sqrt_nonneg (37 : ℝ)]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The raw radial bump vanishes for `|x| ≥ 1/4`. -/
private theorem phi0Raw_zero {x : R2} (hx : 1 / 4 ≤ ‖x‖) : phi0Raw x = 0 := by cas

/-- A function that vanishes for `|x| ≥ r` has its support in the open ball of radius `R > r`. -/
private theorem tsupport_subset_ball_of_zero {g : R2 → ℝ} {r R : ℝ} (hrR : r < R)
    (h : ∀ x : R2, r ≤ ‖x‖ → g x = 0) : tsupport g ⊆ Metric.ball (0 : R2) R := by
  have hs : Function.support g ⊆ Metric.closedBall (0 : R2) r := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h'
    exact hx (h x (le_of_lt (not_le.1 h')))
  exact (closure_minimal hs Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball hrR)

/-- The raw radial bump is nonnegative. -/
private theorem phi0Raw_nonneg (x : R2) : 0 ≤ phi0Raw x := Real.smoothTransition.nonneg _

/-- The raw radial bump is integrable. -/
private theorem phi0Raw_integrable : Integrable phi0Raw := by
  apply phi0Raw_contDiff.continuous.integrable_of_hasCompactSupport
  exact HasCompactSupport.intro (isCompact_closedBall (0 : R2) (1 / 4)) (fun x hx ↦ by
    apply phi0Raw_zero
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le)

/-- The raw radial bump has positive integral. -/
private theorem phi0Raw_integral_pos : 0 < ∫ x, phi0Raw x := by
  rw [integral_pos_iff_support_of_nonneg phi0Raw_nonneg phi0Raw_integrable]
  have hsub : Metric.ball (0 : R2) (1 / 8) ⊆ Function.support phi0Raw := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hx2 : ‖x‖ ^ 2 < 1 / 64 := by nlinarith [norm_nonneg x]
    exact (Real.smoothTransition.pos_of_pos (by nlinarith)).ne'
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : R2) (by norm_num)) (measure_mono hsub)

/-- The mass of the raw radial bump. -/
def phi0Mass : ℝ := ∫ x, phi0Raw x

/-- The mass of the raw radial bump is positive. -/
private theorem phi0Mass_pos : 0 < phi0Mass := phi0Raw_integral_pos

/-- The radial bump of mass 1 of the witness. -/
def phi0W (x : R2) : ℝ := phi0Mass⁻¹ * phi0Raw x

/-- The bound `H2` of the witness, `1 / mass + 2`, an upper bound for the kick bump with room to
spare. -/
def H2W : ℝ := eta2Mass⁻¹ + 2

/-- `H2W ≥ 2`. -/
theorem two_le_H2W : 2 ≤ H2W := by
  have h0 : 0 ≤ eta2Mass⁻¹ := inv_nonneg.2 eta2Mass_pos.le
  unfold H2W; linarith

/-- The witness design: `A0 = 1`, `R0 = 4`, `s0 = 1/2`, `s* = 1 / (100 H2²)`, `Cell = 4`,
`q0 = 200`, `cLam = 3`, `Lambda1 = 6 H2`, with the witness profiles. -/
@[expose] def designW : DesignParams where
  A0 := 1
  chi0 := chi0W
  R0 := 4
  s0 := 1 / 2
  sStar := 1 / (100 * H2W ^ 2)
  F := FW
  fBump := fBumpW
  H := HW
  RH := 7
  eta := Real.smoothTransition
  eta2 := eta2W
  phi0 := phi0W
  Cell := 4
  q0 := 200
  H2 := H2W
  H1p := H1pW
  H2p := H2pW
  cLam := 3
  Lambda1 := 6 * H2W

/-- The witness design is admissible. -/
theorem designW_admissible : designW.Admissible where
  one_le_A0 := le_refl _
  chi0_cutoff := by
    refine ⟨chi0W_contDiff, ?_, ?_, ?_⟩
    · exact HasCompactSupport.intro (isCompact_closedBall (0 : R2) 3) (fun x hx ↦ by
        apply chi0W_zero
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact hx.le)
    · intro x y hxy
      change chi0W x = chi0W y
      simp [chi0W, hxy]
    · intro x hx
      change chi0W x = 1
      unfold chi0W
      apply Real.smoothTransition.one_of_one_le
      nlinarith [norm_nonneg x]
  two_lt_R0 := by norm_num [designW]
  chi0_support := tsupport_subset_ball_of_zero (by norm_num [designW]) (fun x hx ↦ chi0W_zero hx)
  s0_pos := by norm_num [designW]
  s0_lt_one := by norm_num [designW]
  sStar_pos := by
    change (0 : ℝ) < 1 / (100 * H2W ^ 2)
    have := two_le_H2W
    positivity
  sStar_lt_one := by
    change 1 / (100 * H2W ^ 2) < (1 : ℝ)
    have h := two_le_H2W
    rw [div_lt_one (by positivity)]
    nlinarith
  F_smooth := FW_contDiff
  F_odd := FW_odd
  F_periodic := FW_periodic
  F_linear := fun s hs ↦ FW_linear s (by simpa [designW] using hs)
  fBump_smooth := fBumpW_contDiff
  fBump_radial := fun x y hxy ↦ by
    change fBumpW x = fBumpW y
    simp [fBumpW, hxy]
  fBump_range := fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  fBump_core := fun x hx ↦ by
    change fBumpW x = 1
    unfold fBumpW
    apply Real.smoothTransition.one_of_one_le
    nlinarith [norm_nonneg x]
  fBump_support := by
    refine tsupport_subset_ball_of_zero ?_ (fun x hx ↦ fBumpW_zero hx)
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  H_smooth := HW_contDiff
  H_radial := fun x y hxy ↦ by
    change HW x = HW y
    simp [HW, hxy]
  H_core := fun x hx ↦ by
    change HW x = ‖x‖ ^ 2 / 2
    have hx' : ‖x‖ < 5 := by norm_num [designW] at hx; exact hx
    unfold HW
    rw [Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x]), mul_one]
  H_support := by
    refine tsupport_subset_ball_of_zero ?_ (fun x hx ↦ HW_zero hx)
    change Real.sqrt 37 < 7
    rw [show (7 : ℝ) = Real.sqrt
        49 by rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  eta_smooth := Real.smoothTransition.contDiff
  eta_mono := Real.smoothTransition.monotone
  eta_zero := fun t ht ↦ Real.smoothTransition.zero_of_nonpos ht
  eta_one := fun t ht ↦ Real.smoothTransition.one_of_one_le ht
  eta2_smooth := eta2W_contDiff
  eta2_nonneg := fun y ↦ mul_nonneg (inv_nonneg.2 eta2Mass_pos.le) (eta2Raw_nonneg y)
  eta2_support := by
    change tsupport eta2W ⊆ Ioo 0 1
    have hs : Function.support eta2W ⊆ Icc (1 / 4 : ℝ) (3 / 4) := by
      intro y hy
      apply eta2Raw_support
      intro h
      exact hy (by simp [eta2W, h])
    exact (closure_minimal hs isClosed_Icc).trans (Icc_subset_Ioo (by norm_num) (by norm_num))
  eta2_integral := by
    change ∫ y, eta2W y = 1
    unfold eta2W
    rw [integral_const_mul]
    exact inv_mul_cancel₀ eta2Mass_pos.ne'
  eta2_bound := fun y ↦ by
    change |eta2Mass⁻¹ * eta2Raw y| ≤ eta2Mass⁻¹ + 2
    have h0 : 0 ≤ eta2Mass⁻¹ := inv_nonneg.2 eta2Mass_pos.le
    have h1 := eta2Raw_le_one y
    rw [abs_of_nonneg (mul_nonneg h0 (eta2Raw_nonneg y))]
    nlinarith
  one_le_H2 := by
    change (1 : ℝ) ≤ H2W
    linarith [two_le_H2W]
  eta_deriv_bound := smoothTransition_deriv_bound
  eta2_deriv_bound := eta2W_deriv_bound
  phi0_smooth := contDiff_const.mul phi0Raw_contDiff
  phi0_radial := fun x y hxy ↦ by
    change phi0W x = phi0W y
    simp [phi0W, phi0Raw, hxy]
  phi0_support := by
    refine tsupport_subset_ball_of_zero (r := 1 / 4) (by norm_num) (fun x hx ↦ ?_)
    change phi0Mass⁻¹ * phi0Raw x = 0
    rw [phi0Raw_zero hx, mul_zero]
  phi0_integral := by
    change ∫ x, phi0W x = 1
    unfold phi0W
    rw [integral_const_mul]
    exact inv_mul_cancel₀ phi0Mass_pos.ne'
  four_le_Cell := by norm_num [designW]
  q0_large := le_refl _
  cLam_pos := by norm_num [designW]
  Lambda1_pos := by
    change (0 : ℝ) < 6 * H2W
    linarith [two_le_H2W]

end AdmissibleInhabited

/-- An admissible design exists: `designW`. -/
theorem AdmissibleInhabited.proof : AdmissibleInhabited :=
  ⟨DesignParams.AdmissibleInhabited.designW, DesignParams.AdmissibleInhabited.designW_admissible⟩

end AffineCore.DesignParams
