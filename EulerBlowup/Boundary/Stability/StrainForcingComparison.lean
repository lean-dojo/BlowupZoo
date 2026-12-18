/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.StrainForcingIdentity
public import EulerBlowup.Boundary.Stability.ComponentEnvelope
public import EulerBlowup.Boundary.Stability.OnePointBounds
public import EulerBlowup.Boundary.Stability.StrainForcingEstimate
public import EulerBlowup.Boundary.Stability.VelocityTermSupport
public import EulerBlowup.Boundary.Stability.VelocityDifference
public import EulerBlowup.Boundary.Stability.FiniteRankVelocityComparison
public import EulerBlowup.Boundary.Stability.FiniteRankVelocityStrain
public import EulerBlowup.Boundary.Stability.FiniteRankVelocityHolder
public import BoussinesqBlowup.Boundary.Stability.StrainPairingTransport

/-!
# The strain pairings of `∂ₜ⁺W₁ - T^B`

## Motivation

Some components of the energy `E_{4,m}` are scalars, the strain scalars, and their time
derivatives are integrals of `∂ₜ⁺W₁` against the strain kernel `f_*`. For the Euler solution
these integrals differ from the ones of the modified Boussinesq system. Do the integrals of the
difference converge, and are they small? (step 4 of the Euler outline, the comparison of
Part I, Section 6.4.9; question `bb-euler`)

## The idea

The strain scalars of `E_{4,m}` are forced by the pairings `(4/π) ⟨∂ₜ⁺W₁ⱼ - T^B_j, q f_*⟩`,
`j = ω, η`, `q ∈ {χ_ode, 1}`, of the right derivative of `W₁` minus the right side `T^B` of the
modified Boussinesq system (5.103) at the Euler state (Chen and Hou, Part I, Section 6.4.9).
This module proves that these integrands converge and that the pairings are `O(δ + ν^{-γ})`
from the comparisons of the inner estimate. The Boussinesq profile is a numerical
approximation: its residual is part of `T^B` and of the comparison forcing, and only Euler
minus Boussinesq terms are estimated.

Almost everywhere on the quadrant `∂ₜ⁺W₁ⱼ - T^B_j = Comp_j - DW₁ⱼ[Δv]`
(`SplitHistory.IsSupportedHistory.ae_remainderDeriv_sub_modifiedTendency`). The pieces of
`Comp_j` are
* the jet-corrected residual and finite-rank differences, the coupling difference and the
  linear modes, bounded in `Xⱼ`, hence below `250 K e` with the envelope
  `e = min(|y|², |y|^{-1/16})` and continuous on the quadrant;
* the rate and stretching differences on `W₁`, below `7 ε 16750 E_* e` with the velocities
  `ε`-close and `|W₁ᵢ| ≤ 16750 E_* e` (the far weight of `ξ₁` included);
* the velocity-term difference on `Ŵ₂`, below `250 K e` from its weighted bounds and zero
  beyond the modes, continuous by its Hölder bound in the active disc.
Their pairings are at most `I` times their envelope constants, `I = ∫ |y|⁻² e`. The transport
`DW₁ⱼ[Δv]` is integrated by parts (`exists_abs_strainPairing_fderiv_le`): the derivative falls
on `q f_* Δv`, which is `O(ε |y|⁻²)`, and only the amplitude of `W₁ⱼ` enters the bound; the
divergence of the 3D velocity is kept.

## Main results

* `InnerComparisons.exists_strainForcingComparison`: from `InnerComparisons`, the profile
  (`P.Spec`), the bundle `Certificates P D B` and the hypothesis `ModeVorticityCertificates D b`
  on the vorticity of the modes, for `γ ≤ 1/32`: at every bootstrap time of `(0, T₀)` the
  integrands `f_* (∂ₜ⁺W₁ⱼ - T^B_j)` are integrable on the quadrant and the pairings are at most
  `K' (δ + ν^{-γ})`, with constants chosen before `ν`, `δ`, the history and the time (all
  profiles, data and budgets with these hypotheses).
* `SplitHistory.exists_abs_strainPairing_remainderDeriv_sub_le`: the estimate at one time from
  the comparison bounds at that time, with a constant `C₁` that depends only on the profile and
  the bundle: the pairings are at most `C₁ (a + ε E_*)` (all supported histories).
* `SplitHistory.IsComparisonPoint.abs_rateDifference_add_stretch_le`: the rate and stretching
  pieces at a comparison point are at most `6 ε |W₁ⱼ| + ε |ξ₁|`;
  `SplitHistory.aestronglyMeasurable_rateDifference_add_stretch`: they are measurable on the
  quadrant.
* `le_and_le_inv_of_le`: `ν ≥ ν₁ ≥ n > 0` and `δ ≤ ν₁⁻¹` give `ν ≥ n` and `δ ≤ n⁻¹`.

## Relations

The identity is `SplitHistory.IsSupportedHistory.ae_remainderDeriv_sub_modifiedTendency`
(`StrainForcingIdentity.lean`). The envelope bounds of the components are in
`ComponentEnvelope.lean`, the pairing bounds `abs_strainPairing_le_of_abs_le` and
`exists_abs_strainPairing_fderiv_le` in
`BoussinesqBlowup/Boundary/Stability/StrainPairingBounds.lean` and
`BoussinesqBlowup/Boundary/Stability/StrainPairingTransport.lean`. The velocity-term
difference on `Ŵ₂` comes from `InnerComparisons.exists_finiteRankVelocity_of_parts`
(`FiniteRankVelocityComparison.lean`) with `exists_isVelocityStrainClose_remainder` and
`exists_isVelocityStrainClose_finiteRankPart` (`FiniteRankVelocityStrain.lean`), its Hölder
form from `exists_finiteRankVelocityHolder` (`FiniteRankVelocityHolder.lean`), and the
velocity difference from `exists_velocityDifference_le` (`VelocityDifference.lean`).

`exists_strainForcingComparison` (`InnerInputs.lean`) applies the result to the comparisons
proved there; `InnerInputs.lean` also uses `le_and_le_inv_of_le`. No other module uses this
one.

## What stays open

Nothing in this module beyond its hypotheses: `P.Spec`, the bundle and
`ModeVorticityCertificates D b`. The constants `C₁`, `K'` and the threshold are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.68), (5.103), Section 6.4.9.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter MeasureTheory Boussinesq Boussinesq.BoundaryBlowup PDE IncompressibleFlow
open scoped Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- A derivative within the closed upper half-plane is measurable on the quadrant, where it is
the derivative. -/
private theorem aestronglyMeasurable_partialDerivWithin (i : Fin 2) (f : ℝ^2 → ℝ) :
    AEStronglyMeasurable (partialDerivWithin i f {y | 0 ≤ y 1}) (volume.restrict quadrant) := by
  refine (measurable_fderiv_apply_const ℝ f
    (EuclideanSpace.single i (1 : ℝ))).aestronglyMeasurable.congr ?_
  refine (ae_restrict_iff' isOpen_quadrant.measurableSet).2 (Eventually.of_forall fun y hy ↦ ?_)
  have hH : {z : ℝ^2 | 0 ≤ z 1} ∈ 𝓝 y :=
    Filter.mem_of_superset (isOpen_quadrant.mem_nhds hy) fun z hz ↦ le_of_lt hz.2
  exact (partialDerivWithin_of_mem_nhds i hH).symm

/-- A partial derivative is measurable. -/
private theorem aestronglyMeasurable_partialDeriv (i : Fin 2) (f : ℝ^2 → ℝ)
    (μ : Measure (ℝ^2)) : AEStronglyMeasurable (∂[i] f) μ :=
  (measurable_fderiv_apply_const ℝ f (EuclideanSpace.single i (1 : ℝ))).aestronglyMeasurable

namespace SplitHistory

variable {S : SplitHistory} {χ : ℝ → ℝ} {ν ν₂ δ t : ℝ} {ψ : ℝ^2 → ℝ}

/-- **The rate and stretching pieces of the comparison forcing** for `ω` and `η` at a comparison
point: with the velocities, the vorticity rate and the strain `ε`-close,
`|(D_E - D_2D) W₁ⱼ + (stretch_E - stretch_2D)ⱼ| ≤ 6 ε |W₁ⱼ| + ε |ξ₁|`. -/
theorem IsComparisonPoint.abs_rateDifference_add_stretch_le (hP : P.Spec) {x : ℝ^2}
    (h : S.IsComparisonPoint P D χ ν ψ t x)
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) (hx : x ∈ quadrant) {ε : ℝ}
    (hPV : IsVelocityClose (rescaledVelocity (S.scale t) (S.profileStream t)) P.velocity ε x)
    (hPR : |profileVorticityRate P (S.scale t) (S.profileStream t) - P.vorticityRate| ≤ ε)
    (hUV : IsVelocityClose (rescaledVelocity (S.scale t) (S.stream t)) (planarStreamVelocity ψ)
      ε x)
    (hst : |rescaledStrain (S.scale t) (S.stream t) -
      strainAtOrigin (S.perturbation P χ ν t).omega| ≤ ε) (j : Fin 2) :
    |(rateDifference P (S.scale t) (S.profileStream t) (S.remainder t)).component j.castSucc x +
        (rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
          stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).component
            j.castSucc x| ≤
      6 * ε * |(S.remainder t).component j.castSucc x| + ε * |(S.remainder t).xi x| := by
  obtain ⟨hrate, ⟨hs0, hs1, -⟩, -, -⟩ := h.abs_pieces_le hP hψ hx hPV hPR hUV hst
  have hε : 0 ≤ ε := (abs_nonneg _).trans hPR
  have hξ := mul_nonneg hε (abs_nonneg ((S.remainder t).xi x))
  fin_cases j
  · have h0 := hrate 0
    simp only [Fin.zero_eta, Fin.castSucc_zero, PerturbationState.component_zero] at h0 ⊢
    refine (abs_add_le _ _).trans ?_
    nlinarith [abs_nonneg ((S.remainder t).omega x)]
  · have h1 := hrate 1
    simp only [Fin.mk_one, Fin.castSucc_one, PerturbationState.component_one] at h1 ⊢
    refine (abs_add_le _ _).trans ?_
    nlinarith [abs_nonneg ((S.remainder t).eta x)]

/-- The rate and stretching pieces are measurable on the quadrant: products of the components of
`W₁` with constants and with first derivatives of velocity fields. -/
theorem aestronglyMeasurable_rateDifference_add_stretch
    (hW : ∀ i, ContinuousOn ((S.remainder t).component i) quadrant) (j : Fin 2) :
    AEStronglyMeasurable (fun x ↦
      (rateDifference P (S.scale t) (S.profileStream t) (S.remainder t)).component j.castSucc x +
        (rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
          stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).component
            j.castSucc x) (volume.restrict quadrant) := by
  have hm := isOpen_quadrant.measurableSet
  have hω : AEStronglyMeasurable (S.remainder t).omega (volume.restrict quadrant) :=
    (hW 0).aestronglyMeasurable hm
  have hη : AEStronglyMeasurable (S.remainder t).eta (volume.restrict quadrant) :=
    (hW 1).aestronglyMeasurable hm
  have hξ : AEStronglyMeasurable (S.remainder t).xi (volume.restrict quadrant) :=
    (hW 2).aestronglyMeasurable hm
  have hΨ := aestronglyMeasurable_partialDeriv 0
    (fun y ↦ rescaledVelocity (S.scale t) (S.profileStream t) y 0) (volume.restrict quadrant)
  have hφ0 := aestronglyMeasurable_partialDeriv 0
    (fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y 0) (volume.restrict quadrant)
  have hφ1 := aestronglyMeasurable_partialDeriv 0
    (fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y 1) (volume.restrict quadrant)
  have hv := aestronglyMeasurable_partialDerivWithin 0 (fun y ↦ P.velocity y 0)
  have hux := aestronglyMeasurable_partialDerivWithin 0 (partialDerivWithin 1 ψ {y | 0 ≤ y 1})
  have hvx := aestronglyMeasurable_partialDerivWithin 0 (partialDerivWithin 0 ψ {y | 0 ≤ y 1})
  fin_cases j
  · simp only [Fin.zero_eta, Fin.castSucc_zero, PerturbationState.component_zero,
      rateDifference, PerturbationState.sub_omega, rescaledStretch, stretchTerm, Pi.sub_apply]
    fun_prop
  · simp only [Fin.mk_one, Fin.castSucc_one, PerturbationState.component_one, rateDifference,
      PerturbationState.sub_eta, rescaledStretch, stretchTerm, Pi.sub_apply, streamVelocity,
      FrozenProfile.velocityDeriv]
    fun_prop

/-- The rate and stretching pieces vanish at a point where all the components of the state
vanish. -/
private theorem rateDifference_add_stretch_eq_zero {c : ℝ} {Ψ φ : ℝ^2 → ℝ}
    {U : VelocityComponent → ℝ^2 → ℝ} {s : ℝ} {W : PerturbationState} {y : ℝ^2}
    (hW : ∀ i, W.component i y = 0) (j : Fin 2) :
    (rateDifference P c Ψ W).component j.castSucc y +
      (rescaledStretch c φ W - stretchTerm U s W).component j.castSucc y = 0 := by
  have h0 := hW 0
  have h1 := hW 1
  have h2 := hW 2
  simp only [PerturbationState.component_zero, PerturbationState.component_one,
    PerturbationState.component_two] at h0 h1 h2
  fin_cases j <;> simp [rateDifference, rescaledStretch, stretchTerm, h0, h1, h2]

/-- The velocity-term difference below the envelope and continuous on the quadrant: a function
`T` with the weighted bounds `a` of the component `J ≠ 2` inside `|x| ≤ s`, vanishing beyond
`R ≤ s` and Hölder in the disc of radius `ρ > s`, has `|T| ≤ 250 a e` and is continuous. -/
private theorem abs_le_and_continuousOn_of_eq_zero {ν a R s ρ : ℝ} (hν2 : 2 ≤ ν) {J : Fin 3}
    (hJ2 : J ≠ 2) {T : ℝ^2 → ℝ}
    (hT : ∀ x ∈ quadrant, ‖x‖ ≤ s → |T x| * decayWeight J x ≤ a ∧ |T x| * growWeight J x ≤ a)
    (hTzero : ∀ y : ℝ^2, 0 < y 1 → R < ‖y‖ → T y = 0) (hRs : R ≤ s) (hsρ : s < ρ) (ha : 0 ≤ a)
    (hTh : ∃ aW, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x ≠ z → ‖x‖ ≤ ρ → ‖z‖ ≤ ρ →
      |T x * holderWeight J x - T z * holderWeight J z| * holderGap J (x - z) ≤ aW) :
    (∀ y ∈ quadrant, |T y| ≤ 250 * a * strainEnvelope y) ∧ ContinuousOn T quadrant := by
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · by_cases hyS : ‖y‖ ≤ s
    · obtain ⟨hd, hg⟩ := hT y hy hyS
      obtain ⟨ed, eg⟩ := componentWeight_eq (ν := ν) (x := y) (fun h ↦ absurd h hJ2)
      exact abs_le_strainEnvelope_of_mul_le hν2 hy (by rw [ed]; exact hd) (by rw [eg]; exact hg)
    · push Not at hyS
      rw [hTzero y hy.2 (hRs.trans_lt hyS), abs_zero]
      exact mul_nonneg (by positivity) (strainEnvelope_nonneg y)
  obtain ⟨aW, hW⟩ := hTh
  set U := quadrant ∩ Metric.ball (0 : ℝ^2) ρ with hUdef
  have hUc : ContinuousOn T U := continuousOn_of_holder inter_subset_left
    (fun x hx z hz hxz ↦ hW x hx.1 z hz.1 hxz
      (le_of_lt (mem_ball_zero_iff.1 hx.2)) (le_of_lt (mem_ball_zero_iff.1 hz.2)))
  intro y hy
  by_cases hyA : ‖y‖ < ρ
  · exact (hUc y ⟨hy, mem_ball_zero_iff.2 hyA⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin quadrant (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hyA)))
  · push Not at hyA
    have hRA : R < ‖y‖ := by linarith
    have hO : IsOpen ({z : ℝ^2 | 0 < z 1} ∩ {z | R < ‖z‖}) :=
      (isOpen_lt continuous_const (show Continuous fun z : ℝ^2 ↦ z 1 by fun_prop)).inter
        (isOpen_lt continuous_const continuous_norm)
    have hev : T =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [hO.mem_nhds ⟨hy.2, hRA⟩] with z hz
      exact hTzero z hz.1 hz.2
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

/-- A gradient bound inside a radius extends to the whole quadrant for a function that vanishes
on the quadrant beyond that radius. -/
private theorem norm_fderiv_le_of_eq_zero {g : ℝ^2 → ℝ} {r N : ℝ} (hN0 : 0 ≤ N)
    (hN : ∀ y ∈ quadrant, ‖y‖ ≤ r → ‖fderiv ℝ g y‖ ≤ N)
    (hg0 : ∀ y ∈ quadrant, r < ‖y‖ → g y = 0) : ∀ y ∈ quadrant, ‖fderiv ℝ g y‖ ≤ N := by
  intro y hy
  by_cases hyS : ‖y‖ ≤ r
  · exact hN y hy hyS
  · push Not at hyS
    have hO : IsOpen (quadrant ∩ {z : ℝ^2 | r < ‖z‖}) :=
      isOpen_quadrant.inter (isOpen_lt continuous_const continuous_norm)
    have hev : g =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [hO.mem_nhds ⟨hy, hyS⟩] with z hz
      exact hg0 z hz.1 hz.2
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    exact hN0

/-- A combination `Σᵢ bᵢ Mᵢ` of the modes with coefficients `|bᵢ| ≤ a` is bounded in `X_J` by
`n a M` when every mode is bounded by `M`, `n` the rank. -/
private theorem isComponentBounded_modeSum {ν a M : ℝ} {J : Fin 3} (ha : 0 ≤ a) (hM0 : 0 ≤ M)
    (hMR : ∀ i, IsComponentBounded ν J ((P.modeRange D.approx i).component J) M)
    {b : Fin D.approx.rank → ℝ} (hb : ∀ i, |b i| ≤ a) :
    IsComponentBounded ν J (fun x ↦ (∑ i, b i • P.modeRange D.approx i).component J x)
      ((D.approx.rank : ℝ) * (a * M)) := by
  have e : (fun x ↦ (∑ i, b i • P.modeRange D.approx i).component J x) =
      fun x ↦ ∑ i, b i * (P.modeRange D.approx i).component J x := by
    funext x
    simp only [PerturbationState.sum_component, Finset.sum_apply,
      PerturbationState.smul_component, Pi.smul_apply, smul_eq_mul]
  rw [e]
  have h := IsComponentBounded.sum Finset.univ
    (F := fun i x ↦ b i * (P.modeRange D.approx i).component J x) (B := fun _ ↦ a * M)
    (fun i _ ↦ ((hMR i).const_mul (b i)).mono (mul_le_mul_of_nonneg_right (hb i) hM0))
    (fun _ _ ↦ mul_nonneg ha hM0)
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- The strain pairings of `f = F - G` (almost everywhere on the quadrant) with `χ_ode` and `1`:
for `F` measurable below `M_F` times the envelope and `G` with integrable pairings at most `B_G`,
`f_*` times `f` is integrable and both pairings are at most `I M_F + B_G`, `I` the integral of
the envelope. -/
private theorem strainPairing_le_of_ae_eq {f F G : ℝ^2 → ℝ} {MF BG : ℝ}
    (hae : ∀ᵐ x ∂(volume.restrict quadrant), f x = F x - G x)
    (hFm : AEStronglyMeasurable F (volume.restrict quadrant))
    (hFB : ∀ y ∈ quadrant, |F y| ≤ MF * strainEnvelope y)
    (hGq : IntegrableOn (fun y ↦ odeCutoff y * strainKernel y * G y) quadrant ∧
      |strainPairing odeCutoff G| ≤ BG)
    (hG1 : IntegrableOn (fun y ↦ (1 : ℝ^2 → ℝ) y * strainKernel y * G y) quadrant ∧
      |strainPairing 1 G| ≤ BG) :
    IntegrableOn (fun x ↦ strainKernel x * f x) quadrant ∧
      ∀ q : ℝ^2 → ℝ, (q = odeCutoff ∨ q = 1) →
        |strainPairing q f| ≤ strainEnvelopeIntegral * MF + BG := by
  have hone1 : ∀ y, |(1 : ℝ^2 → ℝ) y| ≤ 1 := fun y ↦ by simp
  have hF1 := integrableOn_strainPairing_of_abs_le hone1 aestronglyMeasurable_const hFm hFB
  refine ⟨?_, fun q hq ↦ ?_⟩
  · refine (hF1.sub hG1.1).congr ?_
    filter_upwards [hae] with x hx
    simp only [Pi.one_apply, one_mul, Pi.sub_apply]
    rw [hx]
    ring
  have hq1 : ∀ y, |q y| ≤ 1 := by
    rcases hq with rfl | rfl
    · exact abs_odeCutoff_le_one
    · exact hone1
  have hqm : AEStronglyMeasurable q (volume.restrict quadrant) := by
    rcases hq with rfl | rfl
    · exact continuous_odeCutoff.aestronglyMeasurable
    · exact aestronglyMeasurable_const
  have hqF := integrableOn_strainPairing_of_abs_le hq1 hqm hFm hFB
  obtain ⟨hqG, hqGb⟩ : IntegrableOn (fun y ↦ q y * strainKernel y * G y) quadrant ∧
      |strainPairing q G| ≤ BG := by
    rcases hq with rfl | rfl
    · exact hGq
    · exact hG1
  have hsplit : strainPairing q f = strainPairing q F - strainPairing q G := by
    unfold strainPairing
    rw [← integral_sub hqF hqG]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
    ring
  have hFp := abs_strainPairing_le_of_abs_le hq1 hFB
  rw [hsplit]
  calc |strainPairing q F - strainPairing q G|
      ≤ |strainPairing q F| + |strainPairing q G| := abs_sub _ _
    _ ≤ strainEnvelopeIntegral * MF + BG := add_le_add hFp hqGb

/-- The final constant of the strain pairings:
`I M_F + (C_q + C_1) ε (16750 E) ≤ (250 I (4 + n M) + 7·16750 I + 16750 (C_q + C_1)) (a + ε E)`
with `M_F = 250 (3a + n a M) + 7 ε (16750 E) + 250 a`. -/
private theorem final_constant_le {I n M a ε E Cq C1 : ℝ} (hI : 0 ≤ I) (hn : 0 ≤ n)
    (hM0 : 0 ≤ M) (ha : 0 ≤ a) (hε : 0 ≤ ε) (hE0 : 0 ≤ E) (hCq : 0 ≤ Cq) (hC1 : 0 ≤ C1) :
    I * (250 * (a + a + a + n * (a * M)) + 7 * ε * (16750 * E) + 250 * a) +
        (Cq + C1) * ε * (16750 * E) ≤
      (250 * I * (4 + n * M) + 7 * 16750 * I + 16750 * (Cq + C1)) * (a + ε * E) := by
  have hεE : 0 ≤ ε * E := mul_nonneg hε hE0
  calc I * (250 * (a + a + a + n * (a * M)) + 7 * ε * (16750 * E) + 250 * a) +
        (Cq + C1) * ε * (16750 * E)
      = 250 * I * (4 + n * M) * a + (7 * 16750 * I + 16750 * (Cq + C1)) * (ε * E) := by ring
    _ ≤ (250 * I * (4 + n * M) + 7 * 16750 * I + 16750 * (Cq + C1)) * (a + ε * E) := by
        nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 250) hI)
          (add_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg hn hM0)),
          mul_nonneg (by positivity : (0:ℝ) ≤ 7 * 16750 * I + 16750 * (Cq + C1)) ha,
          mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 250) hI)
            (add_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg hn hM0))]

/-- **The strain pairings of `∂ₜ⁺W₁ - T^B` at one time from the comparisons**, Part I,
Section 6.4.9. There is `C₁`, depending only on the profile and the bundle, such that at a
time `t ∈ (0, T₀)` of a supported history with `4 L < ν`, `ν ≥ 2`, the modes and the nonlinear
cutoff inside `2 S(t)` and `E_{4,m}(t) ≤ E_*`, for half-plane streams `ψ₁` of `ω₁` and `ψ` of `ω`
and a component `j ∈ {ω, η}`: if the jet-corrected residual and finite-rank differences and the
coupling difference are `a`-bounded in `Xⱼ`, the coefficient differences of the linear modes are
at most `a`, the velocity-term difference on `Ŵ₂` has the weighted bounds `a` inside `2 S(t)` and
a Hölder bound in the active disc, and the velocities, the vorticity rate and the strain are
`ε`-close inside `R₄` (with the velocity difference `Δv` `C¹` there, `|Δvₖ| ≤ ε xₖ`,
`|∂Δv| ≤ ε`), then `f_* (∂ₜ⁺W₁ⱼ - T^B_j)` is integrable on the quadrant and its strain pairings
with `χ_ode` and `1` are at most `C₁ (a + ε E_*)`.

The proof writes `∂ₜ⁺W₁ⱼ - T^B_j = Comp_j - DW₁ⱼ[Δv]` almost everywhere
(`ae_remainderDeriv_sub_modifiedTendency`), bounds every piece of `Comp_j` by a multiple of the
envelope `e` (`abs_strainPairing_le_of_abs_le`), and the transport term by parts
(`exists_abs_strainPairing_fderiv_le`), where only the amplitude `|W₁ⱼ| ≤ 16750 E_* e` enters. -/
theorem exists_abs_strainPairing_remainderDeriv_sub_le (hP : P.Spec) (C : Certificates P D B) :
    ∃ C₁, 0 ≤ C₁ ∧ ∀ {ν δ : ℝ} {S : SplitHistory} {t : ℝ} {ψ₁ ψ : ℝ^2 → ℝ} {a ε : ℝ},
      S.IsSupportedHistory P D χ ν ν₂ δ → 4 * B.spaceTime.support < ν → 2 ≤ ν →
      finiteRankRadius B ≤ 2 * S.support t → t ∈ Ioo 0 S.horizon →
      S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold →
      IsHalfPlaneStream (S.remainder t).omega ψ₁ →
      IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → 0 ≤ a → 0 ≤ ε → ∀ j : Fin 2,
      IsComponentBounded ν j.castSucc
        ((jetCorrected (rescaledResidual P (truncatedProfile P χ ν) (S.scale t)
          (S.profileStream t) - P.residual)).component j.castSucc) a →
      IsComponentBounded ν j.castSucc
        ((jetCorrected (rescaledLinearization P (truncatedProfile P χ ν) (S.scale t)
            (S.profileStream t) (fun y ↦ S.stream t y - S.remainderStream t y)
            (S.finiteRankPart P D χ ν t) -
          P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t))).component
            j.castSucc) a →
      IsComponentBounded ν j.castSucc
        ((eulerCoupling P (S.scale t) (truncatedProfile P χ ν) (S.profileStream t)
            (S.remainderStream t) (S.remainder t) -
          planarCoupling P (S.remainder t) (fun y ↦ ψ y - S.modeStream t y)).component
            j.castSucc) a →
      (∀ i, |D.approx.functional i
          (mainSource (S.scale t) (S.remainder t).omega (S.remainderStream t)) -
        D.approx.functional i (S.remainder t).omega| ≤ a) →
      (∀ x ∈ quadrant, ‖x‖ ≤ 2 * S.support t →
        |(velocityTermDifference (S.scale t) (S.stream t) ψ
            (S.finiteRankPart P D χ ν t)).component j.castSucc x| * decayWeight j.castSucc x ≤
          a ∧
        |(velocityTermDifference (S.scale t) (S.stream t) ψ
            (S.finiteRankPart P D χ ν t)).component j.castSucc x| * growWeight j.castSucc x ≤
          a) →
      (∃ aW, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x ≠ z → ‖x‖ ≤ S.activeRadius B t →
        ‖z‖ ≤ S.activeRadius B t →
        |(velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component j.castSucc x *
              holderWeight j.castSucc x -
            (velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component j.castSucc z *
              holderWeight j.castSucc z| * holderGap j.castSucc (x - z) ≤ aW) →
      (∀ x ∈ quadrant, ‖x‖ < cutoffRadius (S.scale t) 4 →
        IsVelocityClose (rescaledVelocity (S.scale t) (S.profileStream t)) P.velocity ε x ∧
        IsVelocityClose (rescaledVelocity (S.scale t) (S.stream t)) (planarStreamVelocity ψ)
          ε x ∧
        ContDiffAt ℝ 1 (S.velocityDifference P ψ t) x ∧
        (|S.velocityDifference P ψ t x 0| ≤ ε * x 0 ∧
          |S.velocityDifference P ψ t x 1| ≤ ε * x 1) ∧
        ∀ i k : Fin 2, |(∂[i] fun y ↦ S.velocityDifference P ψ t y k) x| ≤ ε) →
      |profileVorticityRate P (S.scale t) (S.profileStream t) - P.vorticityRate| ≤ ε →
      |rescaledStrain (S.scale t) (S.stream t) -
        strainAtOrigin (S.perturbation P χ ν t).omega| ≤ ε →
      IntegrableOn (fun x ↦ strainKernel x *
        ((S.remainderDeriv P D χ ν t).component j.castSucc x -
          P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
            (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ
            j.castSucc x)) quadrant ∧
      ∀ q : ℝ^2 → ℝ, (q = odeCutoff ∨ q = 1) →
        |strainPairing q (fun x ↦
          (S.remainderDeriv P D χ ν t).component j.castSucc x -
            P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
              (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ
              j.castSucc x)| ≤ C₁ * (a + ε * energyThreshold) := by
  obtain ⟨M, hM0, hMR⟩ := exists_isComponentBounded_modeRange C
  obtain ⟨Cq, hCq0, hCq⟩ := exists_abs_strainPairing_fderiv_le isStrainWeight_odeCutoff
  obtain ⟨C1, hC10, hC1⟩ := exists_abs_strainPairing_fderiv_le isStrainWeight_one
  have hI := strainEnvelopeIntegral_nonneg
  set I := strainEnvelopeIntegral with hIdef
  set n : ℝ := (D.approx.rank : ℝ) with hndef
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨250 * I * (4 + n * M) + 7 * 16750 * I + 16750 * (Cq + C1), by positivity, ?_⟩
  intro ν δ S t ψ₁ ψ a ε hS hνL hν2 hR ht hE hψ₁ hψ ha hε j hres hlin hcpl hmodes hT hTh hvel
    hPR hst
  set J : Fin 3 := j.castSucc with hJdef
  have hJ2 : J ≠ 2 := by fin_cases j <;> decide
  have hν0 : 0 < ν := by linarith
  have htI : t ∈ Icc 0 S.horizon := Ioo_subset_Icc_self ht
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  set E := energyThreshold with hEdef
  have hEf : S.energy P χ ν t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have hm := isOpen_quadrant.measurableSet
  have hS1 : 0 ≤ S.support t := (zero_le_one.trans (one_le_supportSize _ _ _ _))
  -- the energy component `W₁`
  have hWreg := fun i ↦ hS.contDiffOn_remainder_and_norm_fderiv_le hP C htI i (2 * S.support t)
  have hWc : ∀ i, ContinuousOn ((S.remainder t).component i) quadrant := fun i ↦
    (hWreg i).1.continuousOn
  have hW0 : ∀ i, ∀ y ∈ quadrant, 2 * S.support t < ‖y‖ → (S.remainder t).component i y = 0 :=
    fun i y hy hyS ↦ hS.remainder_eq_zero C.spaceTime hνL hν0 htI hy.2 hyS i
  have hWe : ∀ i, ∀ y ∈ quadrant, |(S.remainder t).component i y| ≤
      16750 * E * strainEnvelope y := fun i y hy ↦
    abs_le_strainEnvelope_of_modifiedEnergy₄ hν2 hE0 hE i hy
  -- the pieces of the comparison forcing
  set res : ℝ^2 → ℝ := (jetCorrected (rescaledResidual P (truncatedProfile P χ ν) (S.scale t)
    (S.profileStream t) - P.residual)).component J with hresdef
  set lin : ℝ^2 → ℝ := (jetCorrected (rescaledLinearization P (truncatedProfile P χ ν)
    (S.scale t) (S.profileStream t) (fun y ↦ S.stream t y - S.remainderStream t y)
    (S.finiteRankPart P D χ ν t) -
      P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t))).component J
    with hlindef
  set cpl : ℝ^2 → ℝ := (eulerCoupling P (S.scale t) (truncatedProfile P χ ν) (S.profileStream t)
    (S.remainderStream t) (S.remainder t) -
      planarCoupling P (S.remainder t) (fun y ↦ ψ y - S.modeStream t y)).component J
    with hcpldef
  set b : Fin D.approx.rank → ℝ := fun i ↦ D.approx.functional i
    (mainSource (S.scale t) (S.remainder t).omega (S.remainderStream t)) -
      D.approx.functional i (S.remainder t).omega with hbdef
  set modes : ℝ^2 → ℝ := fun x ↦
    (∑ i, b i • P.modeRange D.approx i).component J x with hmodesdef
  set rs : ℝ^2 → ℝ := fun x ↦
    (rateDifference P (S.scale t) (S.profileStream t) (S.remainder t)).component J x +
      (rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
        stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).component J x
    with hrsdef
  set T : ℝ^2 → ℝ := (velocityTermDifference (S.scale t) (S.stream t) ψ
    (S.finiteRankPart P D χ ν t)).component J with hTdef
  set G : ℝ^2 → ℝ := fun x ↦
    fderiv ℝ ((S.remainder t).component J) x (S.velocityDifference P ψ t x) with hGdef
  set F : ℝ^2 → ℝ := fun x ↦ (res x + lin x + cpl x - modes x) + rs x + T x with hFdef
  -- the identity `∂ₜ⁺W₁ⱼ - T^B_j = Comp_j - DW₁ⱼ[Δv]` almost everywhere
  have hae : ∀ᵐ x ∂(volume.restrict quadrant),
      (S.remainderDeriv P D χ ν t).component J x -
          P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
            (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ
            J x = F x - G x := by
    filter_upwards [hS.ae_remainderDeriv_sub_modifiedTendency hP C hνL hν0 ht hEf hψ₁ hψ J]
      with x hx
    rw [hx, comparisonForcing_component]
    simp only [hFdef, hresdef, hlindef, hcpldef, hmodesdef, hrsdef, hTdef, hGdef, hbdef]
    ring
  -- the pieces bounded in `Xⱼ`
  have hmodesB : IsComponentBounded ν J modes (n * (a * M)) :=
    isComponentBounded_modeSum ha hM0 (fun i ↦ hMR ν i J hJ2) hmodes
  have hIC : IsComponentBounded ν J (fun x ↦ res x + lin x + cpl x - modes x)
      (a + a + a + n * (a * M)) := ((hres.add hlin).add hcpl).sub hmodesB
  -- the rate and stretching pieces
  have hrsB : ∀ y ∈ quadrant, |rs y| ≤ 7 * ε * (16750 * E) * strainEnvelope y := by
    intro y hy
    by_cases hyS : ‖y‖ ≤ 2 * S.support t
    · have hcp := hS.isComparisonPoint hP C hν0 htI hEf hψ hy.2
        (hS.scale_mul_lt_one htI hyS).ne
      obtain ⟨hPV, hUV, -⟩ := hvel y hy (hS.norm_lt_cutoffRadius htI hyS)
      have h := hcp.abs_rateDifference_add_stretch_le hP hψ hy hPV hPR hUV hst j
      have h1 := hWe J y hy
      have h2 := hWe 2 y hy
      have hen := strainEnvelope_nonneg y
      calc |rs y| ≤ 6 * ε * |(S.remainder t).component J y| + ε * |(S.remainder t).xi y| := h
        _ ≤ 6 * ε * (16750 * E * strainEnvelope y) + ε * (16750 * E * strainEnvelope y) := by
          gcongr
          exact h2
        _ = 7 * ε * (16750 * E) * strainEnvelope y := by ring
    · push Not at hyS
      rw [show rs y = 0 from rateDifference_add_stretch_eq_zero (fun i ↦ hW0 i y hy hyS) j,
        abs_zero]
      exact mul_nonneg (by positivity) (strainEnvelope_nonneg y)
  have hrsM : AEStronglyMeasurable rs (volume.restrict quadrant) :=
    aestronglyMeasurable_rateDifference_add_stretch hWc j
  -- the velocity-term difference on `Ŵ₂`
  have hTzero : ∀ y : ℝ^2, 0 < y 1 → finiteRankRadius B < ‖y‖ → T y = 0 := fun y hy hyR ↦
    velocityTermDifference_duhamelSum_component_eq_zero C ht.1.le (S.scale t) (S.stream t) ψ J
      hy hyR
  obtain ⟨hTB, hTc⟩ := abs_le_and_continuousOn_of_eq_zero hν2 hJ2 hT hTzero hR
    (by have := le_max_right B.spaceTime.support 0; simp only [SplitHistory.activeRadius]; linarith)
    ha hTh
  -- the transport term, by parts
  have h2SR : 2 * S.support t < cutoffRadius (S.scale t) 4 := by
    have h := hS.norm_lt_cutoffRadius htI
      (x := EuclideanSpace.single 0 (2 * S.support t)) (by
        rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    rwa [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  obtain ⟨N, hN0, hN⟩ := (hWreg J).2
  have hNQ := norm_fderiv_le_of_eq_zero hN0 hN (hW0 J)
  have htr : ∀ {q : ℝ^2 → ℝ} {Cr : ℝ}, (∀ (g : ℝ^2 → ℝ) (V : ℝ^2 → ℝ^2) (r R ε M N : ℝ),
      0 ≤ r → r < R → 0 ≤ ε → ContDiffOn ℝ 1 g quadrant →
      (∀ y ∈ quadrant, r < ‖y‖ → g y = 0) →
      (∀ y ∈ quadrant, |g y| ≤ M * strainEnvelope y) →
      (∀ y ∈ quadrant, ‖fderiv ℝ g y‖ ≤ N) →
      (∀ y ∈ quadrant, ‖y‖ < R → ContDiffAt ℝ 1 V y) →
      (∀ y ∈ quadrant, ‖y‖ < R → ∀ k, |V y k| ≤ ε * y k) →
      (∀ y ∈ quadrant, ‖y‖ < R → ∀ j k : Fin 2, |(∂[j] fun z ↦ V z k) y| ≤ ε) →
      IntegrableOn (fun y ↦ q y * strainKernel y * fderiv ℝ g y (V y)) quadrant ∧
        |strainPairing q (fun y ↦ fderiv ℝ g y (V y))| ≤ Cr * ε * M) →
      IntegrableOn (fun y ↦ q y * strainKernel y * G y) quadrant ∧
        |strainPairing q G| ≤ Cr * ε * (16750 * E) := fun hq ↦
    hq _ _ (2 * S.support t) (cutoffRadius (S.scale t) 4) ε (16750 * E) N (by positivity) h2SR
      hε (hWreg J).1 (hW0 J) (hWe J) hNQ (fun y hy hyR ↦ (hvel y hy hyR).2.2.1)
      (fun y hy hyR k ↦ by
        obtain ⟨-, -, -, ⟨h0, h1⟩, -⟩ := hvel y hy hyR
        fin_cases k <;> assumption)
      (fun y hy hyR i k ↦ (hvel y hy hyR).2.2.2.2 i k)
  -- the comparison forcing below the envelope
  have hFm : AEStronglyMeasurable F (volume.restrict quadrant) :=
    ((hIC.continuousOn.aestronglyMeasurable hm).add hrsM).add (hTc.aestronglyMeasurable hm)
  set MF : ℝ := 250 * (a + a + a + n * (a * M)) + 7 * ε * (16750 * E) + 250 * a with hMFdef
  have hFB : ∀ y ∈ quadrant, |F y| ≤ MF * strainEnvelope y := by
    intro y hy
    have h1 := hIC.abs_le_strainEnvelope hν2 hy
    have h2 := hrsB y hy
    have h3 := hTB y hy
    calc |F y| ≤ |res y + lin y + cpl y - modes y| + |rs y| + |T y| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add h1 h2) h3
      _ = MF * strainEnvelope y := by rw [hMFdef]; ring
  -- the assembly
  obtain ⟨hG1, hG1b⟩ := htr hC1
  obtain ⟨hGq, hGqb⟩ := htr hCq
  obtain ⟨hint, hpair⟩ := strainPairing_le_of_ae_eq (BG := (Cq + C1) * ε * (16750 * E)) hae
    hFm hFB ⟨hGq, hGqb.trans (by gcongr; linarith)⟩ ⟨hG1, hG1b.trans (by gcongr; linarith)⟩
  refine ⟨hint, fun q hq ↦ (hpair q hq).trans ?_⟩
  rw [hMFdef]
  exact final_constant_le hI hn hM0 ha hε hE0 hCq0 hC10

end SplitHistory

/-- `ν ≥ ν₁ ≥ n > 0` and `δ ≤ ν₁⁻¹` give `ν ≥ n` and `δ ≤ n⁻¹`. -/
theorem le_and_le_inv_of_le {n ν₁ ν δ : ℝ} (hn : 0 < n) (h : n ≤ ν₁) (hν : ν₁ ≤ ν)
    (hδ : δ ≤ ν₁⁻¹) : n ≤ ν ∧ δ ≤ n⁻¹ :=
  ⟨h.trans hν, hδ.trans (inv_anti₀ hn h)⟩

/-- **The strain forcing comparison from the comparisons of the inner estimate**, Part I,
Section 6.4.9: from `InnerComparisons` with `K ≥ 0`, `ν₁ > 0`, the profile, the bundle and the
hypothesis `ModeVorticityCertificates D b`, for `γ ≤ 1/32`, there are `K'`, `ν₁'` with, at every
bootstrap time of `(0, T₀)` and for every pair of half-plane streams `ψ₁` of `ω₁` and `ψ` of `ω`,
the integrability of `f_* (∂ₜ⁺W₁ⱼ - T^B_j)` on the quadrant and
`(4/π) |⟨∂ₜ⁺W₁ⱼ - T^B_j, q f_*⟩| ≤ K' (δ + ν^{-γ})` for `q ∈ {χ_ode, 1}`, `j ∈ {ω, η}`: the
conclusion of `exists_strainForcingComparison`. The pieces of the comparison forcing are the
fields `residual`, `finiteRank`, `coupling`, `linearModes`, `profileVelocity`,
`perturbationVelocity` and `strain`, the velocity-term difference on `Ŵ₂` comes from its two
near-origin halves (`exists_finiteRankVelocity_of_parts`) and its Hölder form
(`exists_finiteRankVelocityHolder`), and the transport from the velocity difference
(`exists_velocityDifference_le`). It matters because the strain scalars of the Euler energy are
then forced by the Boussinesq pairings up to `K' (δ + ν^{-γ})`. Proof: the estimate at one time
(`SplitHistory.exists_abs_strainPairing_remainderDeriv_sub_le`) with `a = (K + K₃) σ` and
`ε = (K + K_v) σ`, `σ = δ + ν^{-γ}`. -/
theorem InnerComparisons.exists_strainForcingComparison {χ : ℝ → ℝ} {ν₂ K ν₁ γ : ℝ}
    (IC : InnerComparisons P D B χ ν₂ K ν₁ γ) (hP : P.Spec) (C : Certificates P D B)
    {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b) (hγ : γ ≤ 1 / 32) (hK : 0 ≤ K)
    (hν₁ : 0 < ν₁) :
    ∃ K' ν₁', 0 ≤ K' ∧ 0 < ν₁' ∧ ∀ ν, ν₁' ≤ ν → ∀ δ, δ ≤ ν₁'⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsBootstrapTime P D χ ν B ν₂ δ t → t ∈ Ioo 0 S.horizon →
      ∀ ψ₁ ψ : ℝ^2 → ℝ, IsHalfPlaneStream (S.remainder t).omega ψ₁ →
        IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
        (∀ j : Fin 2, IntegrableOn (fun x ↦ strainKernel x *
          ((S.remainderDeriv P D χ ν t).component j.castSucc x -
            P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
              (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ
              j.castSucc x)) quadrant) ∧
        ∀ q : ℝ^2 → ℝ, (q = odeCutoff ∨ q = 1) → ∀ j : Fin 2,
          4 / Real.pi * |strainPairing q (fun x ↦
            (S.remainderDeriv P D χ ν t).component j.castSucc x -
              P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
                (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t)
                ψ₁ ψ j.castSucc x)| ≤ K' * (δ + ν ^ (-γ)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    SplitHistory.exists_abs_strainPairing_remainderDeriv_sub_le (χ := χ) (ν₂ := ν₂) hP C
  obtain ⟨K₁, n₁, r₁, hK₁, hn₁, hr₁, hrem⟩ :=
    exists_isVelocityStrainClose_remainder (B := B) (χ := χ) (ν₂ := ν₂) (γ := γ) hP C
  obtain ⟨K₂, n₂, r₂, hK₂, hn₂, hr₂, hmode⟩ :=
    exists_isVelocityStrainClose_finiteRankPart (B := B) (χ := χ) (ν₂ := ν₂) (γ := γ) hP C hV
  obtain ⟨K₃, n₃, hK₃, hn₃, hfv⟩ := IC.exists_finiteRankVelocity_of_parts hP C hK hν₁ hK₁ hK₂
    (add_pos hn₁ hn₂) (lt_min hr₁ hr₂)
    (fun ν hν δ hδ S t hT ψ hψ x hx hxr ↦ by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le hn₁ (by linarith) hν hδ
      exact hrem ν h1 δ h2 S t hT ψ hψ x hx (hxr.trans_le (min_le_left _ _)))
    (fun ν hν δ hδ S t hT x hx hxr ↦ by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le hn₂ (by linarith) hν hδ
      exact hmode ν h1 δ h2 S t hT x hx (hxr.trans_le (min_le_right _ _)))
  have p₃ : 0 < n₃ := one_pos.trans_le hn₃
  obtain ⟨KW, nW, hKW, hnW, hW⟩ :=
    exists_finiteRankVelocityHolder (B := B) (χ := χ) (ν₂ := ν₂) hP C hV hγ
  obtain ⟨Kv, nv, hKv, hnv, hvd⟩ :=
    exists_velocityDifference_le (B := B) (χ := χ) (ν₂ := ν₂) hP C hV hγ
  have pv : 0 < nv := one_pos.trans_le hnv
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hL := le_abs_self B.spaceTime.support
  have hL0 := abs_nonneg B.spaceTime.support
  have hfR : 0 ≤ finiteRankRadius B := (by norm_num : (0 : ℝ) ≤ 20).trans (le_max_right _ _)
  set ν₁' := ν₁ + n₃ + nW + nv + (4 * |B.spaceTime.support| + 2) + finiteRankRadius B
    with hν₁'def
  set K' := 4 / Real.pi * C₁ * ((K + K₃) + (K + Kv) * energyThreshold) with hK'def
  refine ⟨K', ν₁', by positivity, by positivity, fun ν hν δ hδ S t hT ht ψ₁ ψ hψ₁ hψ ↦ ?_⟩
  obtain ⟨hνa, hδa⟩ := le_and_le_inv_of_le hν₁ (by linarith) hν hδ
  obtain ⟨hν3, hδ3⟩ := le_and_le_inv_of_le p₃ (by linarith) hν hδ
  obtain ⟨hνW, hδW⟩ := le_and_le_inv_of_le hnW (by linarith) hν hδ
  obtain ⟨hνv, hδv⟩ := le_and_le_inv_of_le pv (by linarith) hν hδ
  have hS := hT.history.toIsSupportedHistory
  have hν2 : 2 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hνL : 4 * B.spaceTime.support < ν := by linarith
  have hδ0 := hS.delta_pos
  have hσ0 : 0 ≤ δ + ν ^ (-γ) := add_nonneg hδ0.le (Real.rpow_nonneg hν0.le _)
  set σ := δ + ν ^ (-γ) with hσdef
  have htI : t ∈ Icc 0 S.horizon := Ioo_subset_Icc_self ht
  have hE := hT.energy_le ⟨hT.mem.1, le_rfl⟩
  have hCT : S.IsComparisonTime P D χ ν ν₂ δ t := ⟨hT.history, hT.mem, hE⟩
  have hSν : ν ≤ S.support t := hS.support_ge.trans (SplitHistory.support_zero_le S t)
  have hR : finiteRankRadius B ≤ 2 * S.support t := by linarith
  -- the half-plane stream `ψ - ψ₂` of `ω₁`, from a comparison point
  have hEf : S.energy P χ ν t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  set x₀ : ℝ^2 := EuclideanSpace.single 1 1 with hx₀def
  have hx₀1 : x₀ 1 = 1 := by simp [hx₀def]
  have hx₀n : ‖x₀‖ = 1 := by simp [hx₀def, PiLp.norm_single]
  have hcx₀ : S.scale t * x₀ 1 < 1 :=
    hS.scale_mul_lt_one htI (by rw [hx₀n]; linarith)
  have hcp₀ := hS.isComparisonPoint hP C hν0 htI hEf hψ
    (show x₀ ∈ upperHalfPlane by rw [upperHalfPlane_eq_setOf]; simp [hx₀1]) hcx₀.ne
  -- the estimate at this time
  set a : ℝ := (K + K₃) * σ with hadef
  set ε : ℝ := (K + Kv) * σ with hεdef
  have hKa : K * σ ≤ a := mul_le_mul_of_nonneg_right (by linarith) hσ0
  have hK3a : K₃ * σ ≤ a := mul_le_mul_of_nonneg_right (by linarith) hσ0
  have hKε : K * σ ≤ ε := mul_le_mul_of_nonneg_right (by linarith) hσ0
  have hKvε : Kv * σ ≤ ε := mul_le_mul_of_nonneg_right (by linarith) hσ0
  have hmain : ∀ j : Fin 2, _ := fun j ↦ hC₁ hS hνL hν2 hR ht hE hψ₁ hψ (by positivity)
    (by positivity) j ((IC.residual ν hνa δ hδa S t hCT j.castSucc).mono hKa)
    ((IC.finiteRank ν hνa δ hδa S t hT j.castSucc).mono hKa)
    ((IC.coupling ν hνa δ hδa S t hCT _ hcp₀.remainderStream j.castSucc).mono hKa)
    (fun i ↦ (IC.linearModes ν hνa δ hδa S t hCT i).trans hKa)
    (fun x hx hxS ↦ by
      have hJ2 : j.castSucc ≠ (2 : Fin 3) := by fin_cases j <;> decide
      obtain ⟨h1, h2⟩ := hfv ν hν3 δ hδ3 S t hT ψ hψ j.castSucc x
        ⟨hx, fun h ↦ absurd h hJ2⟩ hxS
      exact ⟨h1.trans hK3a, h2.trans hK3a⟩)
    ⟨KW * σ, fun x hx z hz hxz hxA hzA ↦
      hW ν hνW δ hδW S t hT ψ hψ j.castSucc (x, z) ⟨hx, hz, hxz⟩ hxA hzA⟩
    (fun x hx hxR ↦ by
      obtain ⟨hcd, ⟨h0, h1⟩, hdd⟩ := hvd ν hνv δ hδv S t hT ψ hψ x hx hxR
      refine ⟨((IC.profileVelocity ν hνa δ hδa S t hCT).1 x hx hxR).mono hKε hx.1.le hx.2.le,
        (IC.perturbationVelocity ν hνa δ hδa S t hT ψ hψ x hx hxR).mono hKε hx.1.le hx.2.le,
        hcd, ⟨h0.trans (mul_le_mul_of_nonneg_right hKvε hx.1.le),
          h1.trans (mul_le_mul_of_nonneg_right hKvε hx.2.le)⟩,
        fun i k ↦ (hdd i k).trans hKvε⟩)
    (((IC.profileVelocity ν hνa δ hδa S t hCT).2).trans hKε)
    ((IC.strain ν hνa δ hδa S t hT).trans hKε)
  refine ⟨fun j ↦ (hmain j).1, fun q hq j ↦ ?_⟩
  have h := (hmain j).2 q hq
  have hπ : 0 ≤ 4 / Real.pi := by positivity
  calc 4 / Real.pi * |strainPairing q _| ≤ 4 / Real.pi * (C₁ * (a + ε * energyThreshold)) :=
        mul_le_mul_of_nonneg_left h hπ
    _ = K' * σ := by rw [hK'def, hadef, hεdef]; ring

end Euler.BoundaryBlowup
