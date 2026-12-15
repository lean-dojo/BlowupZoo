/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.Closeness
public import EulerBlowup.Boundary.Stability.Persistence
public import EulerBlowup.Boundary.Stability.ProfileStream
public import EulerBlowup.Boundary.Stability.FiniteRankBounds
import BoussinesqBlowup.Boundary.FiniteRank.Split
import PDE.FDeriv.PartialDeriv.Regularity

/-!
# The conclusions of Theorem 5 at the horizon of a bootstrap history

## Motivation

The Lean statement of Theorem 5 asserts two things at every time: the vorticity rate is within
`100 E_*` of the rate of the profile, and the solution is within `200 E_*` of the truncated
profile in the sup norm (the version of 9 December 2026 prints `101 E_*` and `201 E_*`). How
do they follow from the energy estimate `E_{4,m} < E_*`? (step 5 of the Euler outline; question
`bb-steps`)

## The idea

At the horizon `t` of a bootstrap history on which `E_{4,m}` is continuous and the energy
estimate holds (`E_{4,m} < E_*` and the mode bounds (6.91) on `[0, t]`):

* the rate, as in (6.112) but with `61` for its `100`:
  `|c_ω - c̄_ω,2D| ≤ |c_ω - c̄_ω,2D - c_ω,2D(ω)| + |c_ω,2D(ω)|
  ≤ C₂ (δ + ν^{-γ}) + 61 E_{4,m}(t) < C₂ (δ + ν^{-γ}) + 61 E_*`; the closing keeps
  `C₂ (δ + ν^{-γ})` and the centring error `|ū_x(0) - c_ω(ω̄)|` below `39 E_*`, so that both
  rate bounds of the statement are within `100 E_*` (the version of 9 December 2026 prints
  `101 E_*` for the rate about `c̄_ω,2D`);
* the closeness to the truncated profile: `|W| ≤ |W₁| + |Ŵ₂| ≤ 67 E_{4,m}(t) + 133 E_*` on the
  quadrant, and by the symmetry of the perturbation on the open upper half-plane.

The extension from the quadrant uses the parity of each component and its continuity on the
axis: the truncated temperature does not vanish on the axis, so the vertical component is
handled by continuity.

## Main results

* `SplitHistory.IsBootstrapHistory.abs_vorticityRate_sub_lt`:
  `|c_ω - c̄_ω,2D| < C₂ (δ + ν^{-γ}) + 61 E_*` at the times of the horizon (all bootstrap
  histories; the rate estimate, the continuity of the energy and the energy estimate are
  hypotheses).
* `SplitHistory.IsBootstrapHistory.exists_abs_perturbation_le`: `|W| ≤ 67 e + 133 E_*` on the
  quadrant with `e = E_{4,m}(t) < E_*` (all bootstrap histories; the bound `FiniteRankBound` of
  `Ŵ₂`, the continuity of the energy and the energy estimate are hypotheses).
* `abs_perturbation_le_of_quadrant`: a bound of the three components of the perturbation on the
  quadrant holds for `ω - ω̄₀`, `θ_x - θ̄₀ₓ` and `θ_y - θ̄₀ᵧ` on the open upper half-plane (all
  slices with `ω` odd and continuous, `θ` even and of class `C²`).
* `abs_le_of_forall_mem_quadrant`: the general form of the extension, for a function with a
  parity under `x ↦ -x` that is continuous on the open upper half-plane (all such functions).
* `SplitHistory.IsSplit.perturbation_component_eq`: `W = W₁ + Ŵ₂` in every component on the
  horizon (all split histories).

## Relations

The rate estimate is the proposition `RateEstimate` (`Rate.lean`) and the bound of the
finite-rank part is `FiniteRankBound` (`FiniteRankBounds.lean`). The energy enters through
`abs_scalarFunctional_le_of_modifiedEnergy₄` (`Bootstrap.lean`: the strain functional is at most
`61 E_{4,m}`) and `abs_component_le_of_modifiedEnergy₄` (`Closeness.lean`: `|W₁| ≤ 67 E_{4,m}`).
The regularity and the parity of the truncated profile are in `ProfileStream.lean` and
`TruncatedProfile.lean`. `abs_perturbation_le_of_quadrant` is `abs_le_of_forall_mem_quadrant`
for the three components.

`exists_isGlobalWallSolution` (`Closing.lean`) applies the three conclusions at every time of
the life span. No other module uses them.

## What stays open

The rate estimate, the bound of `Ŵ₂`, the continuity of the energy and the energy estimate are
hypotheses of this module. They are proved by `exists_rateEstimate` (`Rate.lean`),
`exists_finiteRankBound` (`FiniteRankBounds.lean`), `exists_continuousOn_energy`
(`EnergyRegularity.lean`) and `exists_modifiedEnergy₄_lt_of_certificates`
(`NonlinearStability.lean`).
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common PDE.Hyperbolic.Transport
open HalfPlane (lifeSpan)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-- **From the quadrant to the upper half-plane**: a function with a parity under `x ↦ -x`,
continuous on the open upper half-plane and bounded by `M` on the quadrant, is bounded by `M` on
the open upper half-plane. -/
theorem abs_le_of_forall_mem_quadrant {g : ℝ^2 → ℝ} {ε M : ℝ} (hε : |ε| = 1)
    (hpar : IsReflectionEigenfunctionOn upperHalfPlane 0 ε g) (hc : ContinuousOn g upperHalfPlane)
    (h : ∀ x ∈ quadrant, |g x| ≤ M) : ∀ x ∈ upperHalfPlane, |g x| ≤ M := by
  intro x hx
  rcases lt_trichotomy (x 0) 0 with hx0 | hx0 | hx0
  · have hq : coordinateReflection 0 x ∈ quadrant := by
      refine ⟨?_, ?_⟩
      · rw [coordinateReflection_apply_same]; linarith
      · rw [coordinateReflection_apply_of_ne 0 1 (by decide)]; exact hx
    have := h _ hq
    rwa [hpar x hx, abs_mul, hε, one_mul] at this
  · -- the axis: a limit of points of the quadrant
    set e : ℝ^2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hpath : Tendsto (fun s : ℝ ↦ x + s • e) (𝓝[>] 0) (𝓝 x) := by
      have h0 : Tendsto (fun s : ℝ ↦ x + s • e) (𝓝 0) (𝓝 (x + (0 : ℝ) • e)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      rw [zero_smul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hcx : ContinuousAt g x := hc.continuousAt (isOpen_upperHalfPlane.mem_nhds hx)
    have hlim := (continuous_abs.continuousAt.tendsto.comp (hcx.tendsto.comp hpath))
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine h _ ⟨?_, ?_⟩
    · simp [e, hx0, hs.out]
    · have hx' : 0 < x 1 := hx
      simpa [e] using hx'
  · exact h x ⟨hx0, hx⟩

section Horizon

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
  {χ : ℝ → ℝ} {ν ν₂ δ C₂ νR νF γ : ℝ}

/-- The perturbation is the energy component plus the finite-rank part on the horizon. -/
theorem SplitHistory.IsSplit.perturbation_component_eq (hS : S.IsSplit P D χ ν) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) (j : Fin 3) (x : ℝ^2) :
    (S.perturbation P χ ν t).component j x =
      (S.remainder t).component j x + (S.finiteRankPart P D χ ν t).component j x := by
  rw [hS.eq_sub t ht, PerturbationState.sub_component, Pi.sub_apply, sub_add_cancel]

/-- **The rate at the horizon**: `|c_ω - c̄_ω,2D| < C₂ (δ + ν^{-γ}) + 61 E_*`, for the
rate estimate with the constant `C₂` from the threshold `ν_R` and a history on whose horizon
`E_{4,m}` is continuous; (6.112) prints `100 E_{4,m}(t)` for the `61 E_{4,m}(t)` here. With
`C₂ (δ + ν^{-γ}) < 39 E_*` this is the bound `100 E_*` of the Lean statement of Theorem 5, which
the version of 9 December 2026 prints with `101 E_*`. Proof: the rate estimate bounds the difference
of `c_ω - c̄_ω,2D` and the strain functional of the perturbation by `C₂ (δ + ν^{-γ})`, and the
strain functional is at most `61 E_{4,m} < 61 E_*` by the scalar part of the energy. -/
theorem SplitHistory.IsBootstrapHistory.abs_vorticityRate_sub_lt
    (hR : RateEstimate P D B χ ν₂ C₂ νR γ) (hνR : νR ≤ ν) (hδR : δ ≤ νR⁻¹)
    (hS : S.IsBootstrapHistory P D χ ν ν₂ δ)
    (hEc : ContinuousOn (S.energy P χ ν) (Icc 0 S.horizon))
    (hboot : ∀ t ∈ Icc 0 S.horizon, S.energy P χ ν t < ENNReal.ofReal energyThreshold ∧
      ∀ k, |S.nonlinearCoefficient P χ ν k t| < B.scalar.nonlinearModeBound k) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) :
    |S.cω t - P.vorticityRate| < C₂ * (δ + ν ^ (-γ)) + 61 * (energyThreshold : ℝ) := by
  have hrun : runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold :=
    runningMax_lt ht.1 (hEc.mono (Icc_subset_Icc_right ht.2))
      fun s hs ↦ (hboot s ⟨hs.1, hs.2.trans ht.2⟩).1
  have hrate := hR ν hνR δ hδR S hS t ht hrun fun s hs ↦ (hboot s ⟨hs.1, hs.2.trans ht.2⟩).2
  have hEt := (hboot t ht).1
  have htop : S.energy P χ ν t ≠ ⊤ := (hEt.trans ENNReal.ofReal_lt_top).ne
  have he : (S.energy P χ ν t).toReal < energyThreshold :=
    ENNReal.toReal_lt_of_lt_ofReal hEt
  have hstrain := abs_scalarFunctional_le_of_modifiedEnergy₄ (k := 2) ENNReal.toReal_nonneg
    (show S.energy P χ ν t ≤ ENNReal.ofReal (S.energy P χ ν t).toReal from
      (ENNReal.ofReal_toReal htop).ge)
  simp only [scalarFunctional, Matrix.cons_val] at hstrain
  have h61 : (scalarScale 2 : ℝ) = 61 := by norm_num [scalarScale]
  rw [h61] at hstrain
  have := abs_sub_abs_le_abs_sub (S.cω t - P.vorticityRate)
    (strainAtOrigin (S.perturbation P χ ν t).omega)
  have he0 : 0 ≤ (S.energy P χ ν t).toReal := ENNReal.toReal_nonneg
  nlinarith [abs_nonneg (strainAtOrigin (S.perturbation P χ ν t).omega)]

/-- **The perturbation stays near the truncated profile on the quadrant** at the times of the
horizon of a history on which `E_{4,m}` is continuous: `|W| ≤ 67 E_{4,m}(t) + 133 E_*`, with
`E_{4,m}(t) < E_*`. This is the closeness of Theorem 5 before the extension to the upper
half-plane. Proof: `W = W₁ + Ŵ₂` on the horizon, `|W₁| ≤ 67 E_{4,m}` by the growing weights of
the energy and `|Ŵ₂| < 133 E_*` by `FiniteRankBound`. -/
theorem SplitHistory.IsBootstrapHistory.exists_abs_perturbation_le
    (hF : FiniteRankBound P D B χ ν₂ νF) (hν2 : 2 ≤ ν) (hFν : νF ≤ ν) (hFδ : δ ≤ νF⁻¹)
    (hS : S.IsBootstrapHistory P D χ ν ν₂ δ)
    (hEc : ContinuousOn (S.energy P χ ν) (Icc 0 S.horizon))
    (hboot : ∀ t ∈ Icc 0 S.horizon, S.energy P χ ν t < ENNReal.ofReal energyThreshold ∧
      ∀ k, |S.nonlinearCoefficient P χ ν k t| < B.scalar.nonlinearModeBound k) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) :
    ∃ e : ℝ, 0 ≤ e ∧ e < energyThreshold ∧
      ∀ j, ∀ x ∈ quadrant, |(S.perturbation P χ ν t).component j x| ≤
        67 * e + 133 * energyThreshold := by
  have hrun : runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold :=
    runningMax_lt ht.1 (hEc.mono (Icc_subset_Icc_right ht.2))
      fun s hs ↦ (hboot s ⟨hs.1, hs.2.trans ht.2⟩).1
  have hW₂ := hF ν hFν δ hFδ S hS t ht hrun fun s hs ↦ (hboot s ⟨hs.1, hs.2.le.trans ht.2⟩).2
  have hEt := (hboot t ht).1
  have htop : S.energy P χ ν t ≠ ⊤ := (hEt.trans ENNReal.ofReal_lt_top).ne
  set e := (S.energy P χ ν t).toReal with he
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have heE : e < energyThreshold := ENNReal.toReal_lt_of_lt_ofReal hEt
  have hle : modifiedEnergy₄ ν (S.remainder t) (S.perturbation P χ ν t) ≤ ENNReal.ofReal e :=
    (ENNReal.ofReal_toReal htop).ge
  refine ⟨e, he0, heE, fun j x hx ↦ ?_⟩
  rw [hS.split.perturbation_component_eq ht j x]
  have h1 := abs_component_le_of_modifiedEnergy₄ hν2 he0 hle j hx
  exact (abs_add_le _ _).trans (add_le_add h1 (hW₂ j x hx).le)

/-- **The perturbation from the truncated profile on the open upper half-plane**: for a pair of
slices `ω` odd and `θ` even in `x`, with `ω` continuous and `θ` of class `C²`, a bound `M` of the
three components of the perturbation on the quadrant bounds `ω - ω̄₀`, `θ_x - θ̄₀ₓ` and
`θ_y - θ̄₀ᵧ` on the open upper half-plane. The energy controls the quadrant only, and Theorem 5
is stated on the rescaled domain, which lies in the open upper half-plane. Proof: `ω - ω̄₀` and
`θ_x - θ̄₀ₓ` are odd and `θ_y - θ̄₀ᵧ` is even in `x`, all three are continuous, and
`abs_le_of_forall_mem_quadrant` applies. -/
theorem abs_perturbation_le_of_quadrant {P : FrozenProfile} {χ : ℝ → ℝ} {ν : ℝ} (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) (hν : 0 < ν) {ω θ : ℝ^2 → ℝ} (hω : Continuous ω)
    (hθ : ContDiff ℝ 2 θ) (hodd : IsTangentiallyOdd ω) (heven : IsTangentiallyEven θ) {M : ℝ}
    (hM : ∀ j, ∀ x ∈ quadrant, |(PerturbationState.ofScalars (fun x ↦ ω x -
      (truncatedProfile P χ ν).1 x) (fun x ↦ θ x - (truncatedProfile P χ ν).2 x)).component j x|
        ≤ M) :
    ∀ x ∈ upperHalfPlane, |ω x - (truncatedProfile P χ ν).1 x| ≤ M ∧
      |(∂[(0 : Fin 2)] θ) x - (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) x| ≤ M ∧
      |(∂[(1 : Fin 2)] θ) x - (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x| ≤ M := by
  set Θ : ℝ^2 → ℝ := fun x ↦ θ x - (truncatedProfile P χ ν).2 x with hΘ
  have hU := isOpen_upperHalfPlane
  have hσU : ∀ x ∈ upperHalfPlane, coordinateReflection 0 x ∈ upperHalfPlane :=
    fun _ hx ↦ Boussinesq.coordinateReflection_mem_upperHalfPlane hx
  have hsub : upperHalfPlane ⊆ {x : ℝ^2 | 0 ≤ x 1} := Boussinesq.upperHalfPlane_subset_closed
  have hωc : ContDiffOn ℝ 4 (truncatedProfile P χ ν).1 upperHalfPlane :=
    (contDiffOn_truncatedProfile_fst hP hχ hν).mono hsub
  have hθc : ContDiffOn ℝ 4 (truncatedProfile P χ ν).2 upperHalfPlane :=
    (contDiffOn_truncatedProfile_snd hP hχ hν).mono hsub
  have hΘc : ContDiffOn ℝ 2 Θ upperHalfPlane :=
    hθ.contDiffOn.sub (hθc.of_le (by norm_num))
  have hΘd : DifferentiableOn ℝ Θ upperHalfPlane := hΘc.differentiableOn (by norm_num)
  have hΘpar : IsReflectionEigenfunctionOn upperHalfPlane 0 1 Θ := fun x hx ↦ by
    have hx' : 0 ≤ x 1 := hsub hx
    simp only [hΘ, one_mul, heven x hx', isTangentiallyEven_truncatedProfile_snd hP x hx']
  have hpar₀ := hΘpar.partialDeriv_same hU hσU hΘd
  have hpar₁ := hΘpar.partialDeriv_of_ne hU hσU hΘd (j := 1) (by decide)
  have hcont (i : Fin 2) : ContinuousOn (∂[i] Θ) upperHalfPlane :=
    (hΘc.partialDeriv i hU (k := 1) (by norm_num)).continuousOn
  have heq (i : Fin 2) {x : ℝ^2} (hx : x ∈ upperHalfPlane) :
      (∂[i] θ) x - (∂[i] (truncatedProfile P χ ν).2) x = (∂[i] Θ) x := by
    have hd1 : DifferentiableAt ℝ θ x := hθ.differentiable (by norm_num) x
    have hd2 : DifferentiableAt ℝ (truncatedProfile P χ ν).2 x :=
      ((hθc.differentiableOn (by norm_num)) x hx).differentiableAt (hU.mem_nhds hx)
    exact (partialDeriv_sub hd1 hd2).symm
  -- the three components
  have hω₀par : IsReflectionEigenfunctionOn upperHalfPlane 0 (-1)
      (fun x ↦ ω x - (truncatedProfile P χ ν).1 x) :=
    fun x hx ↦ by
      have hx' : 0 ≤ x 1 := hsub hx
      simp only [hodd x hx', isTangentiallyOdd_truncatedProfile_fst hP x hx']
      ring
  have hω₀c : ContinuousOn (fun x ↦ ω x - (truncatedProfile P χ ν).1 x) upperHalfPlane :=
    hω.continuousOn.sub hωc.continuousOn
  have h₀ := abs_le_of_forall_mem_quadrant (by norm_num) hω₀par hω₀c (hM 0)
  have h₁ := abs_le_of_forall_mem_quadrant (by norm_num) hpar₀ (hcont 0) fun x hx ↦ by
    have := hM 1 x hx
    rwa [PerturbationState.component_one, PerturbationState.ofScalars_eta_eqOn _ _ hx.2] at this
  have h₂ := abs_le_of_forall_mem_quadrant (by norm_num) hpar₁ (hcont 1) fun x hx ↦ by
    have := hM 2 x hx
    rwa [PerturbationState.component_two, PerturbationState.ofScalars_xi_eqOn _ _ hx.2] at this
  exact fun x hx ↦ ⟨h₀ x hx, (heq 0 hx) ▸ h₁ x hx, (heq 1 hx) ▸ h₂ x hx⟩

end Horizon

end Euler.BoundaryBlowup
