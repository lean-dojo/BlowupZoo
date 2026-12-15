module

public import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds
public import BoussinesqBlowup.Boundary.Interfaces.Energy
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import BoussinesqBlowup.Boundary.Stability.GrowingWeights
import Upstream.PDEAtlas.Analysis.Integration.KernelFunctional

/-!
# Comparing the two vorticity weights on an annulus

## Motivation
Can the kernel budget (5.66) be used for an elliptic-weighted source at a shifted pole?

## The idea
Keep the common angular factor. Only two radial powers cost anything on a fixed annulus.
Then the original absolute budget applies directly to the difference kernel.

## Main results
* `exists_functionalWeight_le_ellipticWeight_on_annulus` (all): a uniform weight comparison.
* `integrableOn_mul_annulus_of_kernel_budget` (all): absolute convergence on the annulus.

## Relations
Uses `decayWeight_zero_expand` and `PDE.Analysis.integral_mul_of_cell_bounds`.

## What stays open
The comparison is not uniform as the annulus approaches the origin or infinity.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
namespace Boussinesq.BoundaryBlowup

/-- The functional weight is controlled by the elliptic weight on positive bounded radii,
even when points approach the vertical axis. -/
theorem exists_functionalWeight_le_ellipticWeight_on_annulus {d D : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ quadrant, d ≤ ‖y‖ → ‖y‖ ≤ D →
      functionalWeight y ≤ C * ellipticWeight y := by
  let A := d ^ (-(2 / 5) : ℝ)
  let B := (max D 0) ^ (1 / 16 + 1 / 6 : ℝ)
  have hA : 0 ≤ A := Real.rpow_nonneg hd.le _
  have hB : 0 ≤ B := Real.rpow_nonneg (le_max_right ..) _
  refine ⟨(A + 1) + B / (3/10), by positivity, fun y hy hlo hhi ↦ ?_⟩
  have hr := hd.trans_le hlo
  let angle := |y 0| ^ (-(1/2) : ℝ)
  have ha : 0 ≤ angle := Real.rpow_nonneg (abs_nonneg _) _
  have hrad : ‖y‖ ^ (-(12/5) : ℝ) ≤ A * ‖y‖ ^ (-2 : ℝ) := by
    rw [show -(12/5 : ℝ) = -(2/5) + -2 by norm_num, Real.rpow_add hr]
    gcongr
    exact Real.rpow_le_rpow_of_nonpos hd hlo (by norm_num)
  have hmain : angle * ‖y‖ ^ (-2 : ℝ) ≤ ellipticWeight y := by
    unfold ellipticWeight
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ha
  have he : 0 ≤ ellipticWeight y := by unfold ellipticWeight; positivity
  have hdec : decayWeight 0 y ≤ (A + 1) * ellipticWeight y := by
    have h₁ := mul_le_mul_of_nonneg_left hrad ha
    have h₂ := mul_le_mul_of_nonneg_left hmain hA
    rw [decayWeight_zero_expand]
    unfold ellipticWeight at h₂ ⊢
    dsimp [angle] at h₁ h₂
    nlinarith [mul_nonneg ha (Real.rpow_nonneg hr.le (-2 : ℝ))]
  have htail : 3/10 * ‖y‖ ^ (-(1/6) : ℝ) ≤ ellipticWeight y := by
    unfold ellipticWeight; exact le_add_of_nonneg_left (by positivity)
  have hg : ‖y‖ ^ (1/16 : ℝ) ≤ B / (3/10) * ellipticWeight y := by
    have hpow : ‖y‖ ^ (1/16 + 1/6 : ℝ) ≤ B :=
      Real.rpow_le_rpow hr.le (hhi.trans (le_max_left ..)) (by norm_num)
    have h₁ := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hr.le (-(1/6) : ℝ))
    rw [← Real.rpow_add hr, add_neg_cancel_right] at h₁
    nlinarith [mul_le_mul_of_nonneg_left htail hB]
  apply (max_le (decayWeight_le_growWeight 0 y) (mul_le_of_le_one_left
    (growWeight_pos 0 hy).le (growScale_le_one 0))).trans
  rw [growWeight_zero_eq, add_mul]
  exact add_le_add hdec hg

/-- On any measurable region in a positive bounded annulus, (5.66) suffices for absolute
integrability against a measurable source of finite elliptic norm. -/
theorem integrableOn_mul_annulus_of_kernel_budget {f k : ℝ^2 → ℝ} {c d D : ℝ}
    {S : Set (ℝ^2)} (hS : MeasurableSet S) (hQ : S ⊆ quadrant) (hd : 0 < d)
    (hrad : ∀ y ∈ S, d ≤ ‖y‖ ∧ ‖y‖ ≤ D)
    (hm : AEStronglyMeasurable (fun y ↦ f y * k y) (volume.restrict S))
    (hfin : weightedNorm f ellipticWeight < ⊤)
    (hb : ∫⁻ y in quadrant, ENNReal.ofReal (|k y| / functionalWeight y) ≤ ENNReal.ofReal c) :
    IntegrableOn (fun y ↦ f y * k y) S := by
  obtain ⟨C, hC, hw⟩ := exists_functionalWeight_le_ellipticWeight_on_annulus (D := D) hd
  let M := (weightedNorm f ellipticWeight).toReal
  apply (PDE.Analysis.integral_mul_of_cell_bounds volume (fun _ : Unit ↦ S)
    (fun _ hy ↦ mem_iUnion.mpr ⟨(), hy⟩) hm (fun _ ↦ functionalWeight) (fun _ ↦ C * M)
    (fun _ ↦ c) (fun _ ↦ mul_nonneg hC ENNReal.toReal_nonneg) _
    (fun _ ↦ (lintegral_mono_set hQ).trans hb)).1
  intro _
  apply (ae_restrict_iff' hS).2
  filter_upwards with y hy
  have h := (enorm_le_weightedNorm (f := f) (ρ := ellipticWeight) (hQ hy)).trans
    (ENNReal.ofReal_toReal hfin.ne).ge
  have he : 0 ≤ ellipticWeight y := by unfold ellipticWeight; positivity
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    abs_mul, abs_of_nonneg he] at h
  refine ⟨functionalWeight_pos (hQ hy), ?_⟩
  calc |f y| * functionalWeight y ≤ |f y| * (C * ellipticWeight y) :=
         mul_le_mul_of_nonneg_left (hw _ (hQ hy) (hrad y hy).1 (hrad y hy).2) (abs_nonneg _)
       _ = C * (|f y| * ellipticWeight y) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left h hC

end Boussinesq.BoundaryBlowup
