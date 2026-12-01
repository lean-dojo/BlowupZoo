/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.EnergyEstimate
public import DeGregorio.LinearStability.Nonlocal.Coercivity
public import DeGregorio.Stability.Refined.Production

/-!
# Spatial estimates imply paper energy damping

We combine the two linear estimates of Chen, Hou and Huang. The Hilbert-law nonlocal estimate,
their (4.35), gives `-3/10 E₀`. The refined derivative production theorem, their Lemma 4.2 in
the form of supplementary Lemma 8.1, gives `-1/4 E₁ + 15/2 E₀`. With their `μ = 1/50`, the
damping split between supplementary (11.1) and (11.2) gives `-3/20 (E₀ + μ E₁)` for
`linearEnergyProduction`. Both component estimates are proved.

The velocity is the normalized principal-value primitive, and the profile
products, damping coefficients, and singular weights are instantiated with
the functions used by `Stability.EnergyEstimate`. Spatial domains and the two
distinct six-vector certificates are hypotheses. The initializer domain theorem
gives `DerivativeDomain`; time differentiation and the nonlinear estimate are in
`EvolvedSpatial.EnergyDerivative`, `EvolvedSpatial.EnergyEvolution` and
`EvolvedSpatial.NonlinearEnergy`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, equation (4.35), and Lemma 4.2; supplementary material, Lemma 8.1 and
  Section 11, equations (11.1) and (11.2).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped NNReal Topology

namespace DeGregorio.Stability

open _root_.DeGregorio.LinearStability
open DeGregorio.Certificates

variable {chiOrigin chiRight omegaBar omega ubar AX K KX : ℝ → ℝ}
variable {cBar : ℝ} {k : ℝ≥0}

local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) chiOrigin chiRight omegaBar (deriv omegaBar)
local notation "ψ" => derivativeEnergyWeight 10 omegaBar
local notation "u" => hilbertPVVelocity omega
local notation "c" => -u 10 / 10
local notation "D₀" => dampingCoefficient cBar cBar ubar (deriv ubar) φ (deriv φ)
local notation "R₀" =>
  interactionReserve 10 cBar cBar ubar (deriv ubar) (deriv omegaBar)
    chiOrigin chiRight φ (deriv φ)
local notation "W₀" => (fun x ↦ R₀ x * φ x)
local notation "n₀" => VelocityMoments.numerators 10 (deriv omegaBar) chiOrigin chiRight φ
local notation "A₁" => (fun x ↦ deriv (deriv omegaBar) x * ψ x)
local notation "B₁" => (fun x ↦ deriv (deriv ubar) x * ψ x)
local notation "D₁" => derivativeDampingCoefficient cBar ubar (deriv ubar) ψ (deriv ψ)
local notation "W₁" => Refined.boundaryWeight 10 A₁ AX φ
local notation "n₁" => Refined.numerators 10 A₁ AX
local notation "E₀" =>
  weightedEnergy 10 (1 / 200) (1 / 250) chiOrigin chiRight omegaBar (deriv omegaBar) omega
local notation "E₁" => ∫ x in Ioo (0 : ℝ) 10, deriv omega x ^ 2 * ψ x

/-- The nonlocal and refined estimates give the full `-0.15 E²` linear
damping. The hypotheses are spatial regularity, membership, traces, and
profile/matrix certificates. The vorticity and reference profile may have
support endpoint corners. -/
theorem linearEnergyProduction_le_energy_of_spatial_certificates
    (homega : LipschitzWith k omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, 10 ≤ y → omega y = 0)
    (hregular : ContDiffAt ℝ 2 omega 0) (hderivzero : deriv omega 0 = 0)
    (hpartition : ∀ x ∈ Ioo 0 10, chiOrigin x + chiRight x = 1)
    (hprofile : ∀ x ∈ Ioo 0 10,
      profileCombination 10 chiOrigin chiRight omegaBar (deriv omegaBar) x < 0)
    (homegaBar : ∀ x ∈ Ioo 0 10, omegaBar x < 0)
    (hG0 : MemLp (fun x ↦ x ^ 3 * deriv omegaBar x * chiOrigin x * φ x * omega x)
      2 (volume.restrict (Ioo 0 10)))
    (hG1 : MemLp (fun x ↦ (x - 10) ^ 2 * deriv omegaBar x * chiRight x * φ x * omega x)
      2 (volume.restrict (Ioo 0 10)))
    (hreserve : ∀ x ∈ Ioo 0 10, 0 ≤ R₀ x)
    (hW0 : ∀ᵐ x ∂volume.restrict (Ioo 0 10), 0 < W₀ x)
    (hn0 : ∀ i, MemLp (fun x ↦ n₀ i x / √(W₀ x)) 2 (volume.restrict (Ioo 0 10)))
    (htrace0 : Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo 0 10))
      W₀ n₀ momentPairSwap ^ 4) < 16)
    (homegaW : MemLp (fun x ↦ omega x * √(W₀ x)) 2 (volume.restrict (Ioo 0 10)))
    (hdamping : IntegrableOn (fun x ↦ D₀ x * omega x ^ 2 * φ x) (Ioo 0 10))
    (hubar : ∀ x ∈ Ioo 0 10, HasDerivAt ubar (deriv ubar x) x)
    (homegaX : ∀ x ∈ Ioo 0 10, HasDerivAt (deriv omega) (deriv (deriv omega) x) x)
    (hpsiD : ∀ x ∈ Ioo 0 10, HasDerivAt ψ (deriv ψ x) x)
    (hA : ContinuousOn A₁ (Ioo 0 10))
    (hAd : ∀ x ∈ Ioo 0 10, HasDerivWithinAt A₁ (AX x) (Ioi x) x)
    (hK : ContinuousOn K (Ioo 0 10))
    (hKd : ∀ x ∈ Ioo 0 10, HasDerivWithinAt K (KX x) (Ioi x) x)
    (hmono : ∀ x ∈ Ioo 0 10, 0 ≤ KX x)
    (hcompare : ∀ x ∈ Ioo 0 10,
      |B₁ x - K x| ≤ (1 / 10 : ℝ) * √(φ x) * √(ψ x))
    (hS1 : ∀ x ∈ Ioo 0 10, Refined.derivativeDensity D₁ ψ x ≤ -(1 / 4 : ℝ) * ψ x)
    (hW1 : ∀ᵐ x ∂volume.restrict (Ioo 0 10), 0 < W₁ x)
    (hn1 : ∀ i, MemLp (fun x ↦ n₁ i x / √(W₁ x)) 2 (volume.restrict (Ioo 0 10)))
    (htrace1 : Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo 0 10))
      W₁ n₁ momentPairSwap ^ 4) < 16)
    (hd : Refined.DerivativeDomain 10 u omega (deriv omega) A₁ AX B₁ D₁ φ ψ K KX)
    (hderivativeTerm : IntegrableOn
      (fun x ↦ transportWeightDerivative cBar ubar (deriv ubar) ψ (deriv ψ) x *
        deriv omega x ^ 2) (Ioo 0 10))
    (htransportTerm : IntegrableOn
      (fun x ↦ transportWeight cBar ubar ψ x *
        (2 * deriv omega x * deriv (deriv omega) x)) (Ioo 0 10))
    (hleft : Tendsto (fun x ↦ transportWeight cBar ubar ψ x * deriv omega x ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (hright : Tendsto (fun x ↦ transportWeight cBar ubar ψ x * deriv omega x ^ 2)
      (𝓝[<] 10) (𝓝 0)) :
    linearEnergyProduction chiOrigin chiRight omegaBar omega cBar c ubar u ≤
      -(energyDecay / 2) * weightedEnergySquared chiOrigin chiRight omegaBar omega := by
  have hc := hasCompactSupport_of_odd hodd hsupport
  have hphi : ∀ x ∈ Ioo 0 10, 0 ≤ φ x := energyWeight_nonneg hprofile
  have hpsi : ∀ x ∈ Ioo 0 10, 0 < ψ x :=
    fun x hx ↦ derivativeEnergyWeight_pos hx (homegaBar x hx)
  have hu := hasDerivAt_hilbertPVVelocity_of_lipschitzWith_compactSupport homega hc
  have hux : deriv u = hilbertPV omega := funext fun x ↦ (hu x).deriv
  have hL2 := linearEnergy_hilbertPVVelocity_le_of_origin_jet_and_trace
    (by norm_num : (0 : ℝ) < 10) homega hodd hsupport hregular hderivzero
    hpartition hprofile hG0 hG1 hreserve hW0 hn0 htrace0 homegaW
    (integrableOn_weighted_sq hphi hd.energy_zero) hdamping
  have hH1 := Refined.derivativeLinearProduction_le_refined
    (by norm_num : (0 : ℝ) < 10) homega hodd hsupport hregular hderivzero
    hu (hilbertPVVelocity_zero omega) hubar homegaX hpsiD hA hAd hK hKd
    hmono hphi hpsi hcompare hS1 hW1 hn1 htrace1 hd
    hderivativeTerm htransportTerm hleft hright
  apply linearEnergyProduction_le_energy chiOrigin chiRight omegaBar omega cBar c ubar u
    homegaBar
  unfold linearEnergyProduction
  rw [hux]
  calc
    _ ≤ -(3 / 10 : ℝ) * E₀ + energyMix * (-(1 / 4 : ℝ) * E₁ + (15 / 2 : ℝ) * E₀) :=
      add_le_add hL2 (mul_le_mul_of_nonneg_left hH1 (by norm_num [energyMix]))
    _ = (-(3 / 10 : ℝ) + (15 / 2) * energyMix) * E₀ - (1 / 4) * energyMix * E₁ := by
      ring
    _ = _ := damping_decomposition E₀ E₁

end DeGregorio.Stability
