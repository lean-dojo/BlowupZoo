/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.ReductionAdjointDefs
public import NavierStokes.Unforced.Frac.OpIntegrable
public import PDE.Analysis.MeasureTheory.IntervalIntegral

/-!
# Fields that are trigonometric polynomials on circles about the axis

## Motivation

The adjoint representation needs a field with finitely many angular modes. This module defines
the two notions that the proof uses: a field that is a trigonometric polynomial in the angle on
every circle about the axis, and a field that agrees almost everywhere with such a field. It
proves their elementary rules. It serves the step from a cell system to the certificate in the
analogue with fractional dissipation (question `unforced`).

## The idea

A circle about the axis is `θ ↦ (ρ cos θ, ρ sin θ, z)`. For a vector field `F` the horizontal
part is `F₀ + i F₁` and the vertical part is `F₂`. `IsRingTrigSum S F` says that on every
circle both parts are sums `∑ aₙ exp(i n θ)` over `n` in the finite set `S`. The angular mode
`k` of a function is its Fourier coefficient on the circle, and
`∫ exp(i m θ) dθ = 0` over a period for `m ≠ 0`; so the modes outside `S` vanish.
`HasRingRep F` says that `F` agrees almost everywhere with a ring sum, for some finite `S`.
Both notions are stable under sums and real multiples: for two sets of frequencies one passes
to the union.

## Main results

* **definition** `Breakdown.CellCert.GivenFields.IsRingTrigSum`,
  `Breakdown.CellCert.GivenFields.HasRingRep`: the two notions above.
* **general lemma** `Breakdown.CellCert.GivenFields.angularMode_eq_zero_of_trig`: if on the circle
  `(ρ, z)` a complex function is `∑ aₙ exp(i n θ)` over `n ∈ S`, its angular mode `k` at
  `(ρ, z)` vanishes for `k ∉ S`.
* **all** `Breakdown.CellCert.GivenFields.HasRingRep.modes`: a field with a ring
  representation agrees almost everywhere with a field `part` whose horizontal and vertical
  angular modes vanish outside a finite set, for all `ρ` and `z`.
* **general lemma** `Breakdown.CellCert.GivenFields.IsRingTrigSum.mono`,
  `Breakdown.CellCert.GivenFields.IsRingTrigSum.add`,
  `Breakdown.CellCert.GivenFields.IsRingTrigSum.smul`,
  `Breakdown.CellCert.GivenFields.IsRingTrigSum.zero`: a larger set of frequencies is allowed;
  sums and real multiples of ring sums are ring sums; the zero field is one.
* **general lemma** `Breakdown.CellCert.GivenFields.HasRingRep.add`,
  `Breakdown.CellCert.GivenFields.HasRingRep.sub`,
  `Breakdown.CellCert.GivenFields.HasRingRep.smul`,
  `Breakdown.CellCert.GivenFields.HasRingRep.sum`: ring representations are stable under sums,
  differences, real multiples and finite sums.
* **general lemma** `Breakdown.CellCert.GivenFields.weighted_locallyIntegrable`: a measurable field
  `L` on `ℝ³` with `|y| L` in `L²` is locally integrable.

One private lemma computes the integral of `exp(i m θ)` over a period.

## Relations

The module uses `Breakdown.CellCert.Reduction.ringPoint`,
`Breakdown.CellCert.Reduction.angularMode`, `Breakdown.CellCert.Reduction.horizontalPart` and
`Breakdown.CellCert.Reduction.verticalPart` of
`NavierStokes.Unforced.FracCell.StatementDefs`. The definitions are used by
`NavierStokes.Unforced.FracCell.GivenAuxInverseSquareModes`,
`NavierStokes.Unforced.FracCell.GivenAuxInverseSquareOpen`,
`NavierStokes.Unforced.FracCell.GivenAuxRingModeWeak` and
`NavierStokes.Unforced.FracCell.GivenAuxInverseSquare`; the last one uses `HasRingRep.modes`
to obtain the finite set of angular modes.

## What stays open

Nothing: the rules are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

open SteadyCert

def IsRingTrigSum (S : Finset ℤ) (F : Space → Space) : Prop :=
  ∀ ρ z : ℝ, ∃ a b : ℤ → ℂ, ∀ θ : ℝ,
    Reduction.horizontalPart F (Reduction.ringPoint ρ θ z) =
        ∑ n ∈ S, a n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) ∧
      Reduction.verticalPart F (Reduction.ringPoint ρ θ z) =
        ∑ n ∈ S, b n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)

def HasRingRep (F : Space → Space) : Prop :=
  ∃ S : Finset ℤ, ∃ G : Space → Space, (∀ᵐ y ∂volume, G y = F y) ∧ IsRingTrigSum S G

theorem angularMode_eq_zero_of_trig (S : Finset ℤ) (a : ℤ → ℂ) (u : Space → ℂ) (ρ z : ℝ)
    (hu : ∀ θ : ℝ, u (Reduction.ringPoint ρ θ z) = ∑ n ∈ S, a n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I))
    (k : ℤ) (hk : k ∉ S) : Reduction.angularMode u k ρ z = 0 := by
  unfold Reduction.angularMode
  have hpt : ∀ θ : ℝ, Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) * u (Reduction.ringPoint ρ θ z) =
      ∑ n ∈ S, a n * Complex.exp (((n - k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    intro θ
    rw [hu θ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_eq_zero, mul_zero]
    intro n hn
    have hne : n - k ≠ 0 := sub_ne_zero.mpr (fun h => hk (h ▸ hn))
    rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul_neg_pi_pi (n - k) hne, mul_zero]
  · intro n _
    exact (continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable _ _

theorem IsRingTrigSum.mono {S T : Finset ℤ} (hST : S ⊆ T) {F : Space → Space} (hF : IsRingTrigSum S F) :
    IsRingTrigSum T F := by
  classical
  intro ρ z
  obtain ⟨a, b, h⟩ := hF ρ z
  refine ⟨fun n => if n ∈ S then a n else 0, fun n => if n ∈ S then b n else 0, fun θ => ⟨?_, ?_⟩⟩
  · rw [(h θ).1, ← Finset.sum_subset hST (fun n _ hn => by simp [hn])]
    exact Finset.sum_congr rfl fun n hn => by simp [hn]
  · rw [(h θ).2, ← Finset.sum_subset hST (fun n _ hn => by simp [hn])]
    exact Finset.sum_congr rfl fun n hn => by simp [hn]

theorem IsRingTrigSum.add {S : Finset ℤ} {F G : Space → Space} (hF : IsRingTrigSum S F)
    (hG : IsRingTrigSum S G) : IsRingTrigSum S (fun y => F y + G y) := by
  intro ρ z
  obtain ⟨a, b, h⟩ := hF ρ z
  obtain ⟨a', b', h'⟩ := hG ρ z
  refine ⟨fun n => a n + a' n, fun n => b n + b' n, fun θ => ⟨?_, ?_⟩⟩
  · have e1 := (h θ).1
    have e2 := (h' θ).1
    simp only [Reduction.horizontalPart, PiLp.add_apply, Complex.ofReal_add] at e1 e2 ⊢
    simp only [add_mul, Finset.sum_add_distrib, ← e1, ← e2]
    ring
  · have e1 := (h θ).2
    have e2 := (h' θ).2
    simp only [Reduction.verticalPart, PiLp.add_apply, Complex.ofReal_add] at e1 e2 ⊢
    simp only [add_mul, Finset.sum_add_distrib, ← e1, ← e2]

theorem IsRingTrigSum.smul {S : Finset ℤ} {F : Space → Space} (c : ℝ) (hF : IsRingTrigSum S F) :
    IsRingTrigSum S (fun y => c • F y) := by
  intro ρ z
  obtain ⟨a, b, h⟩ := hF ρ z
  refine ⟨fun n => (c : ℂ) * a n, fun n => (c : ℂ) * b n, fun θ => ⟨?_, ?_⟩⟩
  · have e1 := (h θ).1
    have hsum : (∑ n ∈ S, (c : ℂ) * a n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) =
        (c : ℂ) * ∑ n ∈ S, a n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    simp only [Reduction.horizontalPart, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul] at e1 ⊢
    rw [hsum, ← e1]
    ring
  · have e1 := (h θ).2
    have hsum : (∑ n ∈ S, (c : ℂ) * b n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) =
        (c : ℂ) * ∑ n ∈ S, b n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    simp only [Reduction.verticalPart, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul] at e1 ⊢
    rw [hsum, ← e1]

theorem IsRingTrigSum.zero : IsRingTrigSum ∅ (fun _ => 0) := by
  intro ρ z
  refine ⟨fun _ => 0, fun _ => 0, fun θ => ⟨?_, ?_⟩⟩ <;>
    simp [Reduction.horizontalPart, Reduction.verticalPart]

theorem HasRingRep.add {F G : Space → Space} (hF : HasRingRep F) (hG : HasRingRep G) :
    HasRingRep (fun y => F y + G y) := by
  classical
  obtain ⟨S, F', hF', hS⟩ := hF
  obtain ⟨T, G', hG', hT⟩ := hG
  refine ⟨S ∪ T, fun y => F' y + G' y, ?_, (hS.mono Finset.subset_union_left).add (hT.mono Finset.subset_union_right)⟩
  filter_upwards [hF', hG'] with y h1 h2
  rw [h1, h2]

theorem HasRingRep.smul {F : Space → Space} (c : ℝ) (hF : HasRingRep F) : HasRingRep (fun y => c • F y) := by
  obtain ⟨S, F', hF', hS⟩ := hF
  refine ⟨S, fun y => c • F' y, ?_, hS.smul c⟩
  filter_upwards [hF'] with y h1
  rw [h1]

theorem HasRingRep.sub {F G : Space → Space} (hF : HasRingRep F) (hG : HasRingRep G) :
    HasRingRep (fun y => F y - G y) := by
  have h := hF.add (hG.smul (-1))
  simp only [neg_one_smul, ← sub_eq_add_neg] at h
  exact h

theorem HasRingRep.sum {ι : Type*} (s : Finset ι) (f : ι → Space → Space) (hf : ∀ i ∈ s, HasRingRep (f i)) :
    HasRingRep (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, fun _ => 0, Filter.Eventually.of_forall fun y => ?_, IsRingTrigSum.zero⟩
    simp
  | insert i s hi ih =>
    have h := (hf i (Finset.mem_insert_self i s)).add (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))
    simp only [Finset.sum_insert hi]
    exact h

theorem HasRingRep.modes {F : Space → Space} (hF : HasRingRep F) :
    ∃ part : Space → Space, (∀ᵐ y ∂volume, part y = F y) ∧
      ∃ S : Finset ℤ, ∀ n ∉ S, ∀ ρ z : ℝ,
        Reduction.angularMode (Reduction.horizontalPart part) n ρ z = 0 ∧
          Reduction.angularMode (Reduction.verticalPart part) n ρ z = 0 := by
  obtain ⟨S, G, hG, hS⟩ := hF
  refine ⟨G, hG, S, fun n hn ρ z => ?_⟩
  obtain ⟨a, b, h⟩ := hS ρ z
  exact ⟨angularMode_eq_zero_of_trig S a _ ρ z (fun θ => (h θ).1) n hn,
    angularMode_eq_zero_of_trig S b _ ρ z (fun θ => (h θ).2) n hn⟩

theorem weighted_locallyIntegrable {L : Space → Space} (hLm : AEStronglyMeasurable L volume)
    (hw : MemLp (fun y => ‖y‖ • L y) 2 volume) : LocallyIntegrable L volume := by
  have hB : MeasurableSet (Metric.ball (0 : Space) 1) := measurableSet_ball
  have hφm : AEStronglyMeasurable ((Metric.ball (0 : Space) 1).indicator (fun y : Space => ‖y‖⁻¹)) volume :=
    ((measurable_norm.inv).indicator hB).aestronglyMeasurable
  have hφ2 : Integrable (fun y => ‖(Metric.ball (0 : Space) 1).indicator (fun y : Space => ‖y‖⁻¹) y‖ ^ 2) volume := by
    have hI : IntegrableOn (fun z : Space => ‖z‖ ^ (-2 : ℝ)) (Metric.ball (0 : Space) 1) :=
      FracInternal.integrableOn_ball_norm_rpow (by norm_num)
    have heq : (fun y => ‖(Metric.ball (0 : Space) 1).indicator (fun y : Space => ‖y‖⁻¹) y‖ ^ 2) =
        (Metric.ball (0 : Space) 1).indicator (fun z : Space => ‖z‖ ^ (-2 : ℝ)) := by
      funext y
      by_cases hy : y ∈ Metric.ball (0 : Space) 1
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Real.norm_eq_abs, sq_abs,
          Real.rpow_neg (norm_nonneg y), Real.rpow_two, inv_pow]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, norm_zero]
        norm_num
    rw [heq, integrable_indicator_iff hB]
    exact hI
  have hw2 : Integrable (fun y => ‖‖y‖ • L y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw
  have hprod : Integrable (fun y => (Metric.ball (0 : Space) 1).indicator (fun y : Space => ‖y‖⁻¹) y •
      (‖y‖ • L y)) volume := by
    refine Integrable.mono' ((hφ2.add hw2).div_const 2) (hφm.smul hw.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    have h2 := two_mul_le_add_sq ‖(Metric.ball (0 : Space) 1).indicator (fun y : Space => ‖y‖⁻¹) y‖ ‖‖y‖ • L y‖
    simp only [Pi.add_apply]
    linarith
  have hout : LocallyIntegrable ((Metric.ball (0 : Space) 1)ᶜ.indicator L) volume := by
    refine (hw.locallyIntegrable (by norm_num)).mono (hLm.indicator hB.compl)
      (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Metric.ball (0 : Space) 1
    · rw [Set.indicator_of_notMem (show y ∉ (Metric.ball (0 : Space) 1)ᶜ from fun h => h hy), norm_zero]
      exact norm_nonneg _
    · rw [Set.indicator_of_mem hy, norm_smul, Real.norm_eq_abs, abs_norm]
      have h1 : 1 ≤ ‖y‖ := by
        simpa [Metric.mem_ball, dist_zero_right] using hy
      nlinarith [norm_nonneg (L y)]
  have hne : ∀ᵐ y ∂(volume : Measure Space), y ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton 0
  refine (hprod.locallyIntegrable.add hout).mono hLm ?_
  filter_upwards [hne] with y hy0
  refine le_of_eq (congrArg norm ?_)
  show L y = (Metric.ball (0 : Space) 1).indicator (fun y : Space => ‖y‖⁻¹) y • (‖y‖ • L y) +
    (Metric.ball (0 : Space) 1)ᶜ.indicator L y
  by_cases hy : y ∈ Metric.ball (0 : Space) 1
  · rw [Set.indicator_of_notMem (show y ∉ (Metric.ball (0 : Space) 1)ᶜ from fun h => h hy), add_zero, Set.indicator_of_mem hy, smul_smul,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0), one_smul]
  · rw [Set.indicator_of_mem (show y ∈ (Metric.ball (0 : Space) 1)ᶜ from hy), Set.indicator_of_notMem hy,
      zero_smul, zero_add]

end GivenFields

end CellCert

end Breakdown
