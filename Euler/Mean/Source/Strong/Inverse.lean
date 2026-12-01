/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Source.VariationalInverse
public import Euler.Mean.Strong.Inverse

/-!
# The strong mean inverse under the source hypotheses

The strong mean inverse of §3.3 specializes to the source coefficients. The boundary operator uses
the scaled cutoff, so the initial condition (3.25) `z_t(0) = L A z(0)` produces a velocity supported
in `‖ℓ x‖ ≤ 2`, and any continuous representative of it has compact support. The source mean solver
of (3.21) is a strong mean evolution: its coordinates are H² solenoidal fields solving (3.24) with
initial condition (3.25).

## Main results

* `scaledBoundary_zero_outside`: `A z` vanishes on `‖ℓ x‖ > 2`.
* `sourceMeanSolver_strong`: the source mean inverse is a strong mean evolution.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

section

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerMeanSolenoidal

/-- The scaled boundary operator `A z` vanishes almost everywhere on `‖ℓ x‖ > 2`. -/
private theorem scaledBoundary_zero_outside (ℓ : ℝ) (hℓ : 0 < ℓ) (z : L2) :
    ∀ᵐ x ∂volume, 2 < ‖ℓ • x‖ → boundaryOperator (scaledCutoff ℓ hℓ) z x = 0 := by
  have H := (ae_restrict_iff' (isClosed_tsupport (scaledCutoff ℓ hℓ).field).measurableSet.compl).1
    (boundaryOperator_zero_off_support (scaledCutoff ℓ hℓ) z)
  filter_upwards [H] with x hx
  intro hnorm
  apply hx
  intro hm
  exact (not_le_of_gt hnorm) (scaledCutoff_support ℓ hℓ hm)

/-- Every scalar multiple `L • A z` also vanishes almost everywhere on `‖ℓ x‖ > 2`. -/
private theorem scaledBoundary_multiple_zero_outside (ℓ : ℝ) (hℓ : 0 < ℓ) (L : ℝ) (z : L2) :
    ∀ᵐ x ∂volume, 2 < ‖ℓ • x‖ → (L • boundaryOperator (scaledCutoff ℓ hℓ) z : L2) x = 0 := by
  filter_upwards [scaledBoundary_zero_outside ℓ hℓ z,
    Lp.coeFn_smul L (boundaryOperator (scaledCutoff ℓ hℓ) z)] with x hx hs
  intro hnorm
  rw [hs]
  change L • boundaryOperator (scaledCutoff ℓ hℓ) z x = 0
  rw [hx hnorm, smul_zero]

/-- A continuous representative of `L • A z` is supported in `{‖ℓ x‖ ≤ 2}`. -/
theorem scaledBoundary_continuous_support (ℓ : ℝ) (hℓ : 0 < ℓ) (L : ℝ) (z : L2)
    (b : ℝ^3 → ℝ^3) (hb : Continuous b)
    (hrep : b =ᵐ[volume] (L • boundaryOperator (scaledCutoff ℓ hℓ) z : L2)) :
    tsupport b ⊆ {x : ℝ^3 | ‖ℓ • x‖ ≤ 2} := by
  have hU : IsOpen {x : ℝ^3 | 2 < ‖ℓ • x‖} :=
    isOpen_lt continuous_const (continuous_const_smul ℓ).norm
  have hae : b =ᵐ[volume.restrict {x : ℝ^3 | 2 < ‖ℓ • x‖}] 0 := by
    apply (ae_restrict_iff' hU.measurableSet).2
    filter_upwards [hrep, scaledBoundary_multiple_zero_outside ℓ hℓ L z] with x hx hz
    intro hnorm
    exact hx.trans (hz hnorm)
  have hzero := MeasureTheory.Measure.eqOn_open_of_ae_eq hae hU hb.continuousOn
    continuous_const.continuousOn
  apply closure_minimal _ (isClosed_le (continuous_const_smul ℓ).norm continuous_const)
  intro x hx
  by_contra h
  have hnorm : 2 < ‖ℓ • x‖ := lt_of_not_ge h
  exact hx (hzero hnorm)

end EulerMeanBoundary

end

end

section

/-! ## The strong mean inverse under the spatial hypotheses -/

noncomputable section

namespace Euler.MeanSourceInverse

open MeasureTheory Set InnerProductSpace EulerMeanSolenoidal EulerMeanHarmonic EulerMeanBoundary
  Euler.LiftedPressure Euler.TimeLp Euler.MeanVariationalInverse Euler.VolterraConvolution
open scoped NNReal

/-- The source mean inverse is a strong mean evolution whose initial velocity is supported in
`‖ℓ x‖ ≤ 2`. -/
theorem sourceMeanSolver_strong (T : ℝ) (hT : 0 ≤ T) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (M : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) (hM : AEStronglyMeasurable M volume)
    (C : ℝ≥0) (hC : ∀ x, ‖M x‖ ≤ C)
    (Be Bc L r : ℝ) (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc)
    (hL : boundaryLocalizationC1 * Bc ≤ L) (hr : 0 ≤ r) (hrquarter : r ≤ 1 / 4)
    (hext : ∀ x, r ≤ ‖ℓ • x‖ → ∀ v : ℝ^3, -Be * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (hcore : ∀ x, ‖ℓ • x‖ < r → ∀ v : ℝ^3, -Bc * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (FInv F F₁ F₂ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (K : ℝ) (hK : 0 ≤ K)
    (hF0 : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
    (hH : ∀ t z, ⟪H t z, z⟫_ℝ ≤ K*‖z‖^2)
    (hsmall : K*(T^2/2) + Be*T + boundaryLocalizationC2*Bc*r^3*T ≤ 1/2)
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hF₁ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F₁) (F₂ t) (Icc (0 : ℝ) T) t)
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x)
    (hF₁₀ : F₁ ⟨0, le_rfl, hT⟩ = coefficientOperator M hM C hC)
    (hODE : ∀ t, F₂ t = -(H t).comp (F t)) (f : TimeLp T L2) :
    Nonempty (StrongMeanEvolution T hT FInv F F₁ (boundaryOperator (scaledCutoff ℓ hℓ)) L
      (sourceMeanSolver T hT ℓ hℓ M hM C hC Be Bc L r hBe hBc hL hr hrquarter
        hext hcore FInv H K hK hF0 hH hsmall f) f) :=
  meanSolver_strong T hT FInv F F₁ F₂ H (coefficientOperator M hM C hC)
    (boundaryOperator (scaledCutoff ℓ hℓ)) L K (effectiveNegativeBound Be Bc r)
    hK (effectiveNegativeBound_nonneg Be Bc r hBe hBc hr) hF0 hH
    (scaled_mean_boundary_lower_bound ℓ hℓ M hM C hC Be Bc L r hBe hBc hL hr hrquarter hext hcore)
    (smallness_effectiveNegativeBound T K Be Bc r hsmall)
    hF hF₁ hInv hRight hF₁₀ hODE
    (fun z _ ↦ boundaryOperator_solenoidal (scaledCutoff ℓ hℓ) z) f

end Euler.MeanSourceInverse

end

end
