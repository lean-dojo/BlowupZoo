/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.VelocityMoments
public import PDE.Analysis.Fourier.HilbertTransform.LogPotential.Lipschitz
public import PDE.Analysis.Fourier.HilbertTransform.Velocity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Normalization moments for compact Lipschitz vorticity

Oddness, compact support, and the Hilbert pairing identify the origin and
support-endpoint velocity traces with their principal-value kernels. An odd function that
vanishes on `[L, ∞)` has compact support (`hasCompactSupport_of_odd`); the statements here
assume oddness and that right support.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2.3, the moment formulas for `u_x(0)`, `u_x(L)` and `c_ω` and equation (4.25).
-/

/-!
## The paper boundary moments with derivative jumps

The three coefficient moments and their six-vector boundary form require only
compact Lipschitz vorticity. The velocity enters through `u(0) = 0` and its
derivative, the Hilbert principal value of the vorticity. Endpoint slopes are
unrestricted.
-/

@[expose] public section

namespace DeGregorio

/-- An odd function on `ℝ` that vanishes on `[a, ∞)` vanishes outside `[-a, a]`, so it has
compact support. -/
theorem hasCompactSupport_of_odd {f : ℝ → ℝ} (hodd : Function.Odd f) {a : ℝ}
    (hsupport : ∀ x, a ≤ x → f x = 0) : HasCompactSupport f := by
  apply HasCompactSupport.intro (K := Set.Icc (-a) a) isCompact_Icc
  intro x hx
  by_cases hleft : x < -a
  · have h := hsupport (-x) (le_neg.mp hleft.le)
    rw [hodd x] at h
    exact neg_eq_zero.mp h
  · exact hsupport x (le_of_not_ge fun hright ↦ hx ⟨le_of_not_gt hleft, hright⟩)

end DeGregorio

namespace DeGregorio.LinearStability.VelocityMoments

open MeasureTheory Set PDE.Analysis
open scoped NNReal

noncomputable section

/-- The three basic moments are the velocity coefficients. The endpoint PVs
and the logarithmic mean are proved from the Lipschitz bound, oddness and the support in
`[-L, L]`. -/
theorem coefficient_moments_of_lipschitzWith {L : ℝ} {omega u uX : ℝ → ℝ} {K : ℝ≥0}
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega)
    (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hPV : ∀ x, uX x = hilbertPV omega x)
    (hu : ∀ x, HasDerivAt u (uX x) x) (hu0 : u 0 = 0) :
    (∫ x in Ioo 0 L, g0 x * omega x) = uX 0 ∧
      (∫ x in Ioo 0 L, gc L x * omega x) = -u L / L ∧
      (∫ x in Ioo 0 L, gL L x * omega x) = uX L := by
  have hcompact := hasCompactSupport_of_odd hodd hsupport
  have hzero : omega 0 = 0 := by
    have h := hodd 0
    simp only [neg_zero] at h
    linarith
  have hint0 : Integrable (fun y ↦ omega y / y) := by
    simpa only [zero_sub, div_neg, neg_neg] using
      (integrable_hilbertKernel_of_lipschitzWith_zero homega hcompact hzero).fun_neg
  have hpv0 := hasHilbertPV_zero_odd_support hodd hsupport hint0
  have hintL := integrable_hilbertKernel_of_lipschitzWith_zero homega hcompact
    (hsupport L le_rfl)
  have hpvL := hasHilbertPV_right_odd_support hL hodd hsupport hintL
  have hdu : ∀ x, HasDerivAt u (hilbertPV omega x) x := by
    intro x
    rw [← hPV x]
    exact hu x
  refine ⟨?_, ?_, ?_⟩
  · rw [hPV 0, hpv0.hilbertPV_eq]
    rfl
  · exact (mean_velocity_eq_log_moment_of_lipschitzWith
      hL homega hcompact hodd hsupport hdu hu0).symm
  · rw [hPV L, hpvL.hilbertPV_eq]
    rfl

/-- Equation (4.25) for the concrete six functions. The first factor in each pair
is identified analytically with its velocity coefficient. -/
private theorem sum_paired_moments_eq_boundary_form_of_lipschitzWith {L : ℝ} {omega u uX : ℝ → ℝ}
    {K : ℝ≥0} (omegaBarX chiOrigin chiRight phi : ℝ → ℝ)
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega)
    (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hPV : ∀ x, uX x = hilbertPV omega x)
    (hu : ∀ x, HasDerivAt u (uX x) x) (hu0 : u 0 = 0) :
    (∑ i : Fin 3,
      (∫ x in Ioo 0 L, numerators L omegaBarX chiOrigin chiRight phi (i, false) x * omega x) *
      (∫ x in Ioo 0 L, numerators L omegaBarX chiOrigin chiRight phi (i, true) x * omega x)) =
      uX 0 * (∫ x in Ioo 0 L, g1 omegaBarX chiOrigin phi x * omega x) +
        (-u L / L) * (∫ x in Ioo 0 L, g2 L omegaBarX chiOrigin chiRight phi x * omega x) +
        uX L * (∫ x in Ioo 0 L, g3 L omegaBarX chiRight phi x * omega x) := by
  obtain ⟨h0, hc, hright⟩ := coefficient_moments_of_lipschitzWith
    hL homega hodd hsupport hPV hu hu0
  simp [Fin.sum_univ_three, numerators, h0, hc, hright]

/-- A signed integral trace certificate for these concrete numerators bounds the
velocity boundary form, uniformly in the input. Positivity and the six weighted
`L²` conditions are certificate hypotheses; the velocity moments are proved. -/
theorem exists_boundary_form_bound_of_trace_lt_sixteen_of_lipschitzWith {L : ℝ}
    (omegaBarX chiOrigin chiRight phi R : ℝ → ℝ) (hL : 0 < L)
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 < R x * phi x)
    (hn : ∀ i, MemLp
      (fun x ↦ numerators L omegaBarX chiOrigin chiRight phi i x / √(R x * phi x))
      2 (volume.restrict (Ioo 0 L)))
    (htrace : Matrix.trace
      (pairedMomentMatrix (volume.restrict (Ioo 0 L)) (fun x ↦ R x * phi x)
        (numerators L omegaBarX chiOrigin chiRight phi) momentPairSwap ^ 4) < 16) :
    ∃ C : ℝ, 0 ≤ C ∧ C < 1 ∧ ∀ (omega u uX : ℝ → ℝ) (K : ℝ≥0),
      LipschitzWith K omega → HasCompactSupport omega → Function.Odd omega →
      (∀ y, L ≤ y → omega y = 0) →
      (∀ x, uX x = hilbertPV omega x) →
      (∀ x, HasDerivAt u (uX x) x) → u 0 = 0 →
      MemLp (fun x ↦ omega x * √(R x * phi x)) 2 (volume.restrict (Ioo 0 L)) →
      |uX 0 * (∫ x in Ioo 0 L, g1 omegaBarX chiOrigin phi x * omega x) +
        (-u L / L) * (∫ x in Ioo 0 L, g2 L omegaBarX chiOrigin chiRight phi x * omega x) +
        uX L * (∫ x in Ioo 0 L, g3 L omegaBarX chiRight phi x * omega x)| ≤
          C * ∫ x in Ioo 0 L, omega x ^ 2 * (R x * phi x) := by
  obtain ⟨C, hC, hClt, hbound⟩ :=
    exists_abs_three_moment_products_le_of_trace_lt_sixteen hW hn htrace
  refine ⟨C, hC, hClt, ?_⟩
  intro omega u uX K homega _ hodd hsupport hPV hu hu0 hmem
  have h := hbound omega hmem
  rwa [sum_paired_moments_eq_boundary_form_of_lipschitzWith omegaBarX chiOrigin chiRight phi hL
    homega hodd hsupport hPV hu hu0] at h

end

end DeGregorio.LinearStability.VelocityMoments
end
