/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Lp.Smooth.Field.Basic
import Euler.Analysis.Lp.ParameterIntegral
import PDE.Parabolic.Heat.Kernel.Integrability

/-!
# The Gaussian kernel on ℝ³

The kernel `kernel t x = (πt)^{-3/2}·exp(-|x|²/t)` is smooth, positive, integrable, and has
integral one. With this parameterization the heat generator is `Δ/4`. The kernel at `t` is
LeanPDE's heat kernel `HeatEquation.fundamentalSolutionHeat` at time `t / 4`, so its Gaussian
integrability and unit mass come from LeanPDE. Its square has integral at most `(πt)^{-3/2}`,
so Gaussian averaging maps `L²` to bounded functions with `|average t A(x)| ≤ t^{-3/4}·‖A‖₂`.
The average is the Bochner integral `∫ kernel t y·f(x+y) dy`. These estimates feed the
low-frequency part of the logarithmic vorticity bound in §6.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

noncomputable section

namespace Euler.WholeSpaceGaussian

open MeasureTheory InnerProductSpace EulerLpTranslation Filter
open scoped ContDiff ENNReal RealInnerProductSpace

/-- The normalization `(πt)^{-3/2}`. -/
@[expose] def normalization (t : ℝ) : ℝ := (Real.pi * t) ^ (-(3:ℝ) / 2)

/-- The Gaussian `(πt)^{-3/2}·exp(-|x|²/t)`. -/
@[expose] def kernel (t : ℝ) (x : ℝ^3) : ℝ :=
  normalization t * Real.exp (-t⁻¹ * ‖x‖ ^ 2)

/-- The normalization is positive for `t > 0`. -/
theorem normalization_pos {t : ℝ} (ht : 0 < t) : 0 < normalization t :=
  Real.rpow_pos_of_pos (mul_pos Real.pi_pos ht) _

/-- The kernel is positive for `t > 0`. -/
private theorem kernel_pos {t : ℝ} (ht : 0 < t) (x : ℝ^3) : 0 < kernel t x :=
  mul_pos (normalization_pos ht) (Real.exp_pos _)

/-- The kernel is nonnegative for `t > 0`. -/
theorem kernel_nonneg {t : ℝ} (ht : 0 < t) (x : ℝ^3) : 0 ≤ kernel t x :=
  (kernel_pos ht x).le

/-- The kernel is at most its normalization. -/
theorem kernel_le_normalization {t : ℝ} (ht : 0 < t) (x : ℝ^3) :
    kernel t x ≤ normalization t := by
  unfold kernel
  apply mul_le_of_le_one_right (normalization_pos ht).le
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (inv_pos.mpr ht).le) (sq_nonneg ‖x‖))

/-- The kernel is smooth in space. -/
theorem kernel_smooth (t : ℝ) : ContDiff ℝ ∞ (kernel t) := by
  unfold kernel
  have hn : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ ‖x‖ ^ 2) := contDiff_id.norm_sq ℝ
  exact contDiff_const.mul ((contDiff_const.mul hn).exp)

/-- `exp(-b|x|²)` is integrable for `b > 0`. -/
theorem exp_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ^3 ↦ Real.exp (-b * ‖x‖ ^ 2)) := by
  simpa using HeatEquation.integrable_exp_neg_mul_sq_norm_sub_left (n := 3) 0 b hb

/-- The kernel at `t` is LeanPDE's heat kernel at time `t / 4`. -/
private theorem kernel_eq {t : ℝ} (ht : 0 < t) (x : ℝ^3) :
    kernel t x = HeatEquation.fundamentalSolutionHeat (n := 3) x (t / 4) := by
  have ht4 : ¬ t / 4 ≤ 0 := not_le.mpr (by positivity)
  simp only [HeatEquation.fundamentalSolutionHeat, ht4, ↓reduceIte, kernel, normalization]
  rw [show 4 * Real.pi * (t / 4) = Real.pi * t by ring, show 4 * (t / 4) = t by ring]
  congr 2
  ring

/-- The kernel is integrable. -/
theorem kernel_integrable {t : ℝ} (ht : 0 < t) : Integrable (kernel t) :=
  (exp_integrable (inv_pos.mpr ht)).const_mul _

/-- The kernel has integral one. -/
theorem integral_kernel {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ^3, kernel t x) = 1 := by
  simp_rw [kernel_eq ht]
  exact HeatEquation.fundamentalSolutionHeat_integral (n := 3) _ (by positivity)

/-- The square of the kernel is integrable. -/
private theorem kernel_sq_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ^3 ↦ kernel t x ^ 2) := by
  apply ((kernel_integrable ht).const_mul (normalization t)).mono'
    ((kernel_smooth t).continuous.pow 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖kernel t x ^ 2‖ ≤ normalization t * kernel t x
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right (kernel_le_normalization ht x) (kernel_nonneg ht x)

/-- The kernel lies in `L²`. -/
theorem kernel_memLp {t : ℝ} (ht : 0 < t) : MemLp (kernel t) 2 volume :=
  (memLp_two_iff_integrable_sq (kernel_smooth t).continuous.aestronglyMeasurable).2
    (kernel_sq_integrable ht)

/-- `∫ kernel² ≤ (πt)^{-3/2}`. -/
private theorem integral_kernel_sq_le {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ^3, kernel t x ^ 2) ≤ normalization t := by
  calc
    _ ≤ ∫ x : ℝ^3, normalization t * kernel t x :=
      integral_mono (kernel_sq_integrable ht) ((kernel_integrable ht).const_mul _)
        (fun x ↦ by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (kernel_le_normalization ht x) (kernel_nonneg ht x))
    _ = normalization t := by rw [integral_const_mul, integral_kernel ht, mul_one]

/-- `√((πt)^{-3/2}) = (πt)^{-3/4}`. -/
private theorem sqrt_normalization {t : ℝ} (ht : 0 < t) :
    Real.sqrt (normalization t) = (Real.pi * t) ^ (-(3:ℝ) / 4) := by
  rw [Real.sqrt_eq_rpow, normalization, ← Real.rpow_mul (mul_pos Real.pi_pos ht).le]
  norm_num

/-- `√((πt)^{-3/2}) ≤ t^{-3/4}`. -/
private theorem sqrt_normalization_le {t : ℝ} (ht : 0 < t) :
    Real.sqrt (normalization t) ≤ t ^ (-(3:ℝ) / 4) := by
  rw [sqrt_normalization ht]
  apply Real.rpow_le_rpow_of_nonpos ht
  · nlinarith [Real.pi_pos, Real.two_le_pi]
  · norm_num

section Averaging

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Gaussian average `∫ kernel t y·f(x+y) dy`. -/
@[expose] def average (t : ℝ) (f : ℝ^3 → V) (x : ℝ^3) : V :=
  ∫ y : ℝ^3, kernel t y • f (x + y)

/-- The averaging integrand of a bounded continuous function is integrable. -/
theorem average_integrable_of_bound {t : ℝ} (ht : 0 < t)
    (f : ℝ^3 → V) (hf : Continuous f) (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) (x : ℝ^3) :
    Integrable (fun y : ℝ^3 ↦ kernel t y • f (x + y)) := by
  apply ((kernel_integrable ht).mul_const C).mono'
    (((kernel_smooth t).continuous.smul
        (hf.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
  apply Eventually.of_forall
  intro y
  change ‖kernel t y • f (x + y)‖ ≤ kernel t y * C
  rw [norm_smul, Real.norm_of_nonneg (kernel_nonneg ht y)]
  exact mul_le_mul_of_nonneg_left (hb _) (kernel_nonneg ht y)

/-- Cauchy--Schwarz for scalar multiplication, in a form that retains the
ordinary L² norm of a Banach-valued field. -/
theorem norm_integral_smul_le (k : ℝ^3 → ℝ) (f : ℝ^3 → V)
    (hk : MemLp k 2 volume) (hf : MemLp f 2 volume) :
    ‖∫ x : ℝ^3, k x • f x‖ ≤
      Real.sqrt (∫ x : ℝ^3, ‖k x‖ ^ 2) * (eLpNorm f 2 volume).toReal := by
  have hp : (2:ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hk' : MemLp (fun x ↦ ‖k x‖) (ENNReal.ofReal (2:ℝ)) volume := by simpa using hk.norm
  have hf' : MemLp (fun x ↦ ‖f x‖) (ENNReal.ofReal (2:ℝ)) volume := by simpa using hf.norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (Eventually.of_forall (fun x ↦ norm_nonneg (k x)))
    (Eventually.of_forall (fun x ↦ norm_nonneg (f x))) hk' hf'
  have hnorm : (∫ x : ℝ^3, ‖k x‖ * ‖f x‖) ≤
      Real.sqrt (∫ x : ℝ^3, ‖k x‖ ^ 2) * Real.sqrt (∫ x : ℝ^3, ‖f x‖ ^ 2) := by
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h
  have he : Real.sqrt (∫ x : ℝ^3, ‖f x‖ ^ 2) = (eLpNorm f 2 volume).toReal := by
    rw [Euler.LpParameterIntegral.integral_norm_sq_eq volume f hf,
      Real.sqrt_sq ENNReal.toReal_nonneg]
  rw [he] at hnorm
  exact (norm_integral_le_integral_norm _).trans (by simpa only [norm_smul] using hnorm)

/-- The three-dimensional smoothing power t^(-3/4) is proved from the
normalized Gaussian density and the ordinary whole-space L² norm. -/
private theorem average_norm_le_L2 {t : ℝ} (ht : 0 < t) (f : ℝ^3 → V)
    (hf : MemLp f 2 volume) (x : ℝ^3) :
    ‖average t f x‖ ≤ t ^ (-(3:ℝ) / 4) * (eLpNorm f 2 volume).toReal := by
  have hmp := measurePreserving_add_left (volume : Measure ℝ^3) x
  have hs : MemLp (fun y : ℝ^3 ↦ f (x + y)) 2 volume := hf.comp_measurePreserving hmp
  have he : eLpNorm (fun y : ℝ^3 ↦ f (x + y)) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp
  have h := norm_integral_smul_le (kernel t) (fun y : ℝ^3 ↦ f (x + y)) (kernel_memLp ht) hs
  rw [he] at h
  have hk : (∫ y : ℝ^3, ‖kernel t y‖ ^ 2) ≤ normalization t := by
    simpa only [Real.norm_eq_abs, sq_abs] using integral_kernel_sq_le ht
  exact h.trans (mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt hk).trans (sqrt_normalization_le ht)) ENNReal.toReal_nonneg)

/-- `|average t A(x)| ≤ t^{-3/4}·‖A‖₂`. -/
theorem average_smoothField_norm {t : ℝ} (ht : 0 < t) (A : SmoothL2Field V) (x : ℝ^3) :
    ‖average t A.field x‖ ≤ t ^ (-(3:ℝ) / 4) * ‖A.toLp‖ := by
  simpa only [SmoothL2Field.toLp, Lp.norm_toLp] using average_norm_le_L2 ht A.field A.memLp x

end Averaging
end Euler.WholeSpaceGaussian
