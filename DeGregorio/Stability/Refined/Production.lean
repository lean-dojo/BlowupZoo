/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.DerivativeEstimate
public import PDE.Analysis.Fourier.HilbertTransform.DerivativeCancellation

/-!
# Refined bound for the derivative production

The profile products and damping coefficient are instantiated with the
functions in the spatial linear energy calculation. We prove the
`-1/4 E₁ + 15/2 E₀` bound under the profile certificates, which
`Stability.Refined.Canonical.refined_certificate` supplies for the canonical profile.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Lemma 4.2 and Section 4.4, equations (4.37) to (4.41); supplementary material, Lemma 8.1.
-/

@[expose] public section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology NNReal

noncomputable section

namespace DeGregorio.LinearStability.Refined

/-- The term `II₁ = ⟨u_xx ω̄, ω_x ψ⟩` vanishes, as in the derivation of (4.41), with the paper
weight `ψ` of (4.37). The vorticity derivative may have endpoint jumps. The Hilbert relation on
this derivative is a hypothesis; the weak derivative results provide it. -/
theorem integral_profile_stretching_eq_zero
    {L : ℝ} {omega omegaX uXX omegaBar : ℝ → ℝ}
    (hL : 0 < L) (hp : IsHilbertPair omegaX uXX) (hf : Integrable omegaX)
    (hd : ∀ᵐ x, DifferentiableAt ℝ omegaX x) (heven : Function.Even omegaX)
    (hsupport : ∀ x, L ≤ x → omegaX x = 0)
    (hq : Integrable (fun x ↦ omegaX x / x))
    (hq2 : MemLp (fun x ↦ omegaX x / x) 2 volume)
    (hm : Integrable (fun x ↦ x * omegaX x))
    (hm2 : MemLp (fun x ↦ x * omegaX x) 2 volume)
    (homega : ContinuousOn omega (Icc 0 L))
    (hderiv : ∀ x ∈ Ioo 0 L, HasDerivAt omega (omegaX x) x)
    (hzero : omega 0 = 0) (hzeroL : omega L = 0)
    (hprofile : ∀ x ∈ Ioo 0 L, omegaBar x ≠ 0) :
    (∫ x in Ioo 0 L, uXX x * omegaBar x * omegaX x *
      derivativeEnergyWeight L omegaBar x) = 0 := by
  have h := integral_Ioo_derivative_hilbert_weight_eq_zero hL hp hf hd heven hsupport
    hq hq2 hm hm2 homega hderiv hzero hzeroL
  calc
    _ = -(∫ x in Ioo 0 L, uXX x * omegaX x * (1 / x - x / L ^ 2)) := by
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      change uXX x * omegaBar x * omegaX x * derivativeEnergyWeight L omegaBar x = _
      have hxbar := hprofile x hx
      unfold derivativeEnergyWeight
      field_simp
    _ = 0 := by rw [h, neg_zero]

section Production

variable {L cBar : ℝ} {k : ℝ≥0}
variable {ubar ubarX ubarXX omegaBarXX u omega omegaX omegaXX phi psi psiX AX K KX : ℝ → ℝ}

local notation "A" => (fun x ↦ omegaBarXX x * psi x)
local notation "B" => (fun x ↦ ubarXX x * psi x)
local notation "D₂" => derivativeDampingCoefficient cBar ubar ubarX psi psiX
local notation "W" => boundaryWeight L A AX phi

/-- Lemma 4.2 for the spatial linear derivative production. The six-vector trace
and pointwise profile certificates are hypotheses; the Hardy–Hilbert and velocity
interaction inequalities are derived. -/
theorem derivativeLinearProduction_le_refined
    (hL : 0 < L) (homega : LipschitzWith k omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hregular : ContDiffAt ℝ 2 omega 0) (hderivzero : deriv omega 0 = 0)
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0)
    (hubar : ∀ x ∈ Ioo 0 L, HasDerivAt ubar (ubarX x) x)
    (homegaX : ∀ x ∈ Ioo 0 L, HasDerivAt omegaX (omegaXX x) x)
    (hpsiD : ∀ x ∈ Ioo 0 L, HasDerivAt psi (psiX x) x)
    (hA : ContinuousOn A (Ioo 0 L))
    (hAd : ∀ x ∈ Ioo 0 L, HasDerivWithinAt A (AX x) (Ioi x) x)
    (hK : ContinuousOn K (Ioo 0 L))
    (hKd : ∀ x ∈ Ioo 0 L, HasDerivWithinAt K (KX x) (Ioi x) x)
    (hmono : ∀ x ∈ Ioo 0 L, 0 ≤ KX x)
    (hphi : ∀ x ∈ Ioo 0 L, 0 ≤ phi x) (hpsi : ∀ x ∈ Ioo 0 L, 0 < psi x)
    (hcompare : ∀ x ∈ Ioo 0 L, |B x - K x| ≤ (1 / 10 : ℝ) * √(phi x) * √(psi x))
    (hS1 : ∀ x ∈ Ioo 0 L, derivativeDensity D₂ psi x ≤ -(1 / 4 : ℝ) * psi x)
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 < W x)
    (hn : ∀ i, MemLp (fun x ↦ numerators L A AX i x / √(W x))
      2 (volume.restrict (Ioo 0 L)))
    (htrace : Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo 0 L)) W
      (numerators L A AX) momentPairSwap ^ 4) < 16)
    (hd : DerivativeDomain L u omega omegaX A AX B D₂ phi psi K KX)
    (hderivativeTerm : IntegrableOn
      (fun x ↦ transportWeightDerivative cBar ubar ubarX psi psiX x * omegaX x ^ 2)
      (Ioo 0 L))
    (htransportTerm : IntegrableOn
      (fun x ↦ transportWeight cBar ubar psi x * (2 * omegaX x * omegaXX x)) (Ioo 0 L))
    (hleft : Tendsto (fun x ↦ transportWeight cBar ubar psi x * omegaX x ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (hright : Tendsto (fun x ↦ transportWeight cBar ubar psi x * omegaX x ^ 2)
      (𝓝[<] L) (𝓝 0)) :
    derivativeLinearProduction L cBar (-u L / L) ubar ubarXX u omegaBarXX
      omega omegaX omegaXX psi ≤
        -(1 / 4 : ℝ) * (∫ x in Ioo 0 L, omegaX x ^ 2 * psi x) +
          (15 / 2 : ℝ) * ∫ x in Ioo 0 L, omega x ^ 2 * phi x := by
  have h := refined_production_le hL homega hodd hsupport hregular hderivzero hu hu0
    hA hAd hK hKd hmono hphi (fun x hx ↦ (hpsi x hx).le) hcompare hS1 hW hn htrace hd
  have ht : (∫ x in Ioo 0 L, dampingTransportIntegrand cBar ubar omegaX omegaXX psi x) =
      ∫ x in Ioo 0 L, D₂ x * psi x * omegaX x ^ 2 := by
    rw [integral_dampingTransportIntegrand_eq hL hubar homegaX hpsiD hderivativeTerm
      htransportTerm hleft hright]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    change (1 / 2 : ℝ) * transportWeightDerivative cBar ubar ubarX psi psiX x *
      omegaX x ^ 2 = D₂ x * psi x * omegaX x ^ 2
    rw [derivativeDampingCoefficient_mul_weight (hpsi x hx).ne']
  have hr : (∫ x in Ioo 0 L, transportProfile (-u L / L) u x * omegaX x * A x) =
      ∫ x in Ioo 0 L, transportProfile (-u L / L) u x * A x * omegaX x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by ring
  unfold derivativeLinearProduction
  rw [ht, hr]
  exact h

end Production

end DeGregorio.LinearStability.Refined
