module

public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# The source derivative of an odd pair of Cauchy kernels

## Motivation
How fast does moving the source change the kernel after its linear far field is removed?

## The idea
Adding fractions leaves a cubic numerator. Differentiate the fraction with respect to the
source, using separation from the two poles to bound its denominator below.

## Main results
* `Complex.exists_hasDerivAt_oddCauchyRemainder_le` (all separated sources): a fifth-order
  bound on the source derivative with cubic dependence on the center.

## Relations
The complex formulas in `IncompressibleFlow.symmetrizedKernel_gradientKernel_one_eq` and
`IncompressibleFlow.symmetrizedKernel_gradientKernel_zero_eq` use these pairs at a center
and its conjugate. Subtract the linear term before applying the estimate.

## What stays open
This derivative estimate alone does not identify the gradient of a half-plane stream.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology
namespace Complex

/-- The odd difference of two Cauchy kernels, with the term linear in the center removed. -/
def oddCauchyRemainder (center source : ℂ) : ℂ :=
  1 / (center - source) - 1 / (-center - source) + 2 * center / source ^ 2

/-- Outside twice the center radius the corrected kernel has a source derivative of order
five. The common denominator retains the cubic cancellation that termwise bounds would lose. -/
theorem exists_hasDerivAt_oddCauchyRemainder_le {center source : ℂ} (hs : source ≠ 0)
    (hsep : 2 * ‖center‖ ≤ ‖source‖) : ∃ slope : ℂ,
    HasDerivAt (oddCauchyRemainder center) slope source ∧
      ‖slope‖ ≤ 16 * ‖center‖ ^ 3 / ‖source‖ ^ 5 := by
  let den (z : ℂ) := z ^ 2 * (z ^ 2 - center ^ 2)
  have hr := norm_pos_iff.mpr hs
  have hlt : ‖center‖ < ‖source‖ := by linarith
  have hsq : ‖center‖ ^ 2 ≤ ‖source‖ ^ 2 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsep) (show 0 ≤ ‖source‖ + 2 * ‖center‖ by positivity)]
  have hsub : 3 / 4 * ‖source‖ ^ 2 ≤ ‖source ^ 2 - center ^ 2‖ := by
    have h := norm_sub_norm_le (source ^ 2) (center ^ 2)
    simp only [norm_pow] at h; linarith
  have hd : 3 / 4 * ‖source‖ ^ 4 ≤ ‖den source‖ := by
    dsimp only [den]; rw [norm_mul, norm_pow]
    calc _ = ‖source‖ ^ 2 * (3 / 4 * ‖source‖ ^ 2) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
  have hden : den source ≠ 0 :=
    norm_pos_iff.mp ((by positivity : 0 < 3 / 4 * ‖source‖ ^ 4).trans_le hd)
  have hpow := (hasDerivAt_id' source).pow 2
  have hd' := hpow.mul (hpow.sub_const (center ^ 2))
  have hq := (hasDerivAt_const source (-(2 : ℂ) * center ^ 3)).div hd' hden
  have hform : HasDerivAt (fun z : ℂ ↦ 1 / (center - z) - 1 / (-center - z) + 2 * center / z ^ 2)
      (4 * center ^ 3 * source * (2 * source ^ 2 - center ^ 2) / (den source) ^ 2) source := by
    apply HasDerivAt.congr_of_eventuallyEq (f := fun z ↦ -(2 : ℂ) * center ^ 3 / den z)
    · convert hq using 1; simp [den]; ring
    · have hn : ∀ᶠ z : ℂ in 𝓝 source, ‖center‖ < ‖z‖ :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hlt
      filter_upwards [hn] with z hz
      have nz : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hz)
      have h₁ : center - z ≠ 0 := sub_ne_zero.mpr (fun he ↦ hz.ne (congrArg norm he))
      have h₂ : -center - z ≠ 0 := sub_ne_zero.mpr fun he ↦
        hz.ne ((norm_neg _).symm.trans (congrArg norm he))
      have h₃ : z ^ 2 - center ^ 2 ≠ 0 := by
        rw [sq_sub_sq]; exact mul_ne_zero (fun he ↦ h₂ (by linear_combination -he))
          (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h₁)))
      dsimp [den]; field_simp [nz, h₁, h₂, h₃]; ring
  have hupper : ‖2 * source ^ 2 - center ^ 2‖ ≤ 9 / 4 * ‖source‖ ^ 2 := by
    calc _ ≤ ‖(2 : ℂ) * source ^ 2‖ + ‖center ^ 2‖ := norm_sub_le ..
         _ ≤ _ := by rw [norm_mul, norm_pow, norm_pow]; norm_num; linarith
  refine ⟨_, hform, ?_⟩
  rw [norm_div, norm_pow, norm_mul, norm_mul, norm_mul, norm_pow]
  norm_num only [norm_ofNat]
  have hd2 := pow_le_pow_left₀ (by positivity : 0 ≤ 3 / 4 * ‖source‖ ^ 4) hd 2
  apply (div_le_div_iff₀ (by positivity : 0 < ‖den source‖ ^ 2) (by positivity)).mpr
  calc _ ≤ (4 * ‖center‖ ^ 3 * ‖source‖ * (9 / 4 * ‖source‖ ^ 2)) * ‖source‖ ^ 5 := by gcongr
       _ = 16 * ‖center‖ ^ 3 * (3 / 4 * ‖source‖ ^ 4) ^ 2 := by ring
       _ ≤ _ := by gcongr

end Complex
