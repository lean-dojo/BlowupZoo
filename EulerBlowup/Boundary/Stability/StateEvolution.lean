/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.SplitHistory
public import PDE.Analysis.Calculus.SmoothFamilyEvolution
public import PDE.Analysis.Calculus.PartialRegularity
public import EulerBlowup.Boundary.LocalTheory.WallCoefficient

/-!
# The time derivatives of the state along a supported history

## Motivation

The energy estimate differentiates the vorticity and the temperature gradient in time along
characteristics. The class of the rescaled system does not state these time derivatives. Do
they exist along a supported history, and which formulas do they have? (step 4 of the Euler
outline, the equations of Part I (6.13); question `bb-steps`)

## The idea

The rescaled class has jointly `C¹` temperature and slice-wise stream functions, so the time
derivatives of the vorticity and of the temperature gradient `(θ_x, θ_y)` written with the
velocity are not part of it. Along a supported history they follow from the equations
`θ_t + (c_l x + u_tot)·∇θ = c_θ θ` and `ω_t + (c_l x + u_tot)·∇ω = c_ω ω + r⁻⁴ θ_x` (Part I
(6.13)) and the particle field of the admissible class. On `(0, T₀)` the tendencies
`c_θ θ - v·∇θ` and `c_ω ω + κ θ_x - v·∇ω` written with the particle field `v` and the smooth
coefficient `κ = wallCoefficient (C_l x)` are smooth families of order two. They are the time
derivatives of `θ` and of `ω` on the open upper half-plane: by the equations inside the disc
of radius `1 / (8 C_l)`, where `v` is the transport field and `κ = r⁻⁴`, and because the
solution vanishes near every other point of the open upper half-plane under Assumption 1'
(`C_l (1 + S) < 4⁻⁶`). So `∂ₜ∂ₖθ = ∂ₖ(c_θ θ - (c_l x + u_tot)·∇θ)` there
(`IsSmoothFamilyOn.hasDerivAt_fderiv`).

## Main results

* `SplitHistory.temperatureTendency` (definition): the tendency `c_θ θ - (c_l x + u_tot)·∇θ` of
  the temperature equation; `SplitHistory.temperatureParticleTendency`,
  `SplitHistory.vorticityParticleTendency` (definitions): the tendencies written with a
  particle field.
* `SplitHistory.IsAdmissible.isSmoothFamilyOn_temperature`,
  `SplitHistory.IsAdmissible.isSmoothFamilyOn_vorticity`,
  `SplitHistory.IsAdmissible.continuousOn_rates`,
  `SplitHistory.IsAdmissible.isSmoothFamilyOn_wallCoefficient`,
  `SplitHistory.IsAdmissible.isSmoothFamilyOn_temperatureParticleTendency`,
  `SplitHistory.IsAdmissible.isSmoothFamilyOn_vorticityParticleTendency`: the smooth families
  (all admissible histories). The temperature has order four and the vorticity order three on
  the life span; the rates `c_θ`, `c_ω` are continuous on `[0, T₀]`; the coefficient `κ` has
  every order on `[0, T₀]`; the two tendencies have order two on `(0, T₀)`.
* `SplitHistory.IsAdmissible.continuousOn_partialDeriv_temperature`: the derivatives `∂ₖθ` are
  jointly continuous on `ℝ² × [0, T)` (all admissible histories).
* `SplitHistory.IsSupportedHistory.hasDerivAt_temperature`,
  `SplitHistory.IsSupportedHistory.hasDerivAt_vorticity`: the time derivatives on the open
  upper half-plane at the times of `(0, T₀)` are the tendencies with the particle field (all
  supported histories and every particle field of the history).
* `SplitHistory.IsSupportedHistory.hasDerivAt_partialDeriv_temperature`:
  `∂ₜ∂ₖθ = ∂ₖ(c_θ θ - (c_l x + u_tot)·∇θ)` on the open upper half-plane at the times of
  `(0, T₀)` (all supported histories).
* `SplitHistory.IsSupportedHistory.hasFDerivAt_partialDeriv_temperature`: the derivatives `∂ₖθ`
  are jointly differentiable in space and time there (all supported histories).

## Relations

The histories and their classes are defined in `SplitHistory.lean`, the particle field
`IsRescaledParticleField` in `RescaledParticleField.lean`, the coefficient `wallCoefficient` in
`LocalTheory/WallCoefficient.lean`, the transport field `transportField` and the vanishing
beyond the support (`IsRescaledSolutionOn.eq_zero_of_scale_mul_lt`) in `SupportTransport.lean`.
The smooth families `IsSmoothFamilyOn` and the criterion
`PDE.Analysis.hasFDerivAt_of_partial_derivatives` for joint differentiability are in PDEAtlas.

`OriginJetEvolution.lean` and `StrainScalars.lean` use the time derivatives and the smooth
families of the tendencies; `RemainderTendency.lean`, `SplitEvolution.lean`,
`FarFieldCharacteristics.lean` and `TemperatureAxis.lean` use the derivatives of the
temperature gradient; `EnergyRegularity.lean` and `RemainderJets.lean` use the smooth families
of the vorticity and of the temperature.

## What stays open

Nothing in this module. The particle field is a field of `SplitHistory.IsAdmissible`; it is
constructed for the solution near the wall in `WallHistory.lean`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.13) and the proof of
  Proposition 6.15.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Analysis
open Boussinesq.HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

namespace SplitHistory

/-- The tendency `c_θ θ - (c_l x + u_tot)·∇θ` of the temperature equation of the rescaled system
at time `t`. -/
def temperatureTendency (S : SplitHistory) (t : ℝ) (x : ℝ^2) : ℝ :=
  S.cθ t * S.sol.temperature x t -
    fderiv ℝ (fun y ↦ S.sol.temperature y t) x (transportField S.sol S.scale S.cl t x)

/-- The tendency `c_θ θ - v·∇θ` of the temperature equation written with a particle field `v`. -/
def temperatureParticleTendency (S : SplitHistory) (v : ℝ → ℝ^2 → ℝ^2) (t : ℝ) (x : ℝ^2) : ℝ :=
  S.cθ t * S.sol.temperature x t - fderiv ℝ (fun y ↦ S.sol.temperature y t) x (v t x)

/-- The tendency `c_ω ω + r⁻⁴ θₓ - v·∇ω` of the vorticity equation written with a particle field
`v` and the smooth coefficient `wallCoefficient (C_l x)`, which is `r⁻⁴ = (1 - C_l y)⁻⁴` on the
disc `|x| ≤ 1/(2 C_l)`. -/
def vorticityParticleTendency (S : SplitHistory) (v : ℝ → ℝ^2 → ℝ^2) (t : ℝ) (x : ℝ^2) : ℝ :=
  S.cω t * S.sol.vorticity x t +
      wallCoefficient (S.scale t • x) * (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t) x -
    fderiv ℝ (fun y ↦ S.sol.vorticity y t) x (v t x)

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ}
  {ν ν₂ δ : ℝ}

/-- **The derivatives of the temperature are jointly continuous** on `ℝ² × [0, T)` along an
admissible history. The characteristics of the energy estimate use this continuity. Proof: the
temperature is a smooth family of order two, by the Hölder classes of the slices and the
continuous spatial jets, so its gradient is a smooth family of order one. -/
theorem IsAdmissible.continuousOn_partialDeriv_temperature {S₀ : ℝ} {k : ℕ} {α : ℝ≥0}
    {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} (hA : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T) (i : Fin 2) :
    ContinuousOn (fun q : ℝ^2 × ℝ ↦ (∂[i] fun z ↦ S.sol.temperature z q.2) q.1)
      (univ ×ˢ lifeSpan T) := by
  have hθ : IsSmoothFamilyOn 2 (fun s x ↦ S.sol.temperature x s) (lifeSpan T) :=
    isSmoothFamilyOn_of_continuousOn_iteratedFDeriv
      (fun r hr ↦ ((hA.slices r hr).2.1).of_le (by exact_mod_cast (show 2 ≤ k + 1 by
        have := hA.order; omega)))
      fun j hj ↦ hA.jets.temperature j (by omega)
  have hF : IsSmoothFamilyOn 1 (fun r p ↦ (∂[i] fun z ↦ S.sol.temperature z r) p)
      (lifeSpan T) :=
    ((isSmoothFamilyOn_succ_iff.mp hθ).2.2.clm_comp
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))).congr fun _ _ ↦ rfl
  exact hF.continuousOn.comp (continuous_snd.prodMk continuous_fst).continuousOn
    fun q hq ↦ ⟨hq.2, mem_univ _⟩

/-- The temperature is a smooth family of order four on the life span. -/
theorem IsAdmissible.isSmoothFamilyOn_temperature {S₀ : ℝ} {k : ℕ} {α : ℝ≥0}
    {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} (hA : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T) :
    IsSmoothFamilyOn 4 (fun s x ↦ S.sol.temperature x s) (lifeSpan T) :=
  isSmoothFamilyOn_of_continuousOn_iteratedFDeriv
    (fun r hr ↦ ((hA.slices r hr).2.1).of_le (by exact_mod_cast (show 4 ≤ k + 1 by
      have := hA.order; omega)))
    fun j hj ↦ hA.jets.temperature j hj

/-- The vorticity is a smooth family of order three on the life span. -/
theorem IsAdmissible.isSmoothFamilyOn_vorticity {S₀ : ℝ} {k : ℕ} {α : ℝ≥0}
    {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} (hA : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T) :
    IsSmoothFamilyOn 3 (fun s x ↦ S.sol.vorticity x s) (lifeSpan T) :=
  isSmoothFamilyOn_of_continuousOn_iteratedFDeriv
    (fun r hr ↦ ((hA.slices r hr).1.1).of_le (by exact_mod_cast (show 3 ≤ k by
      have := hA.order; omega)))
    fun j hj ↦ hA.jets.vorticity j hj

/-- The temperature rate `c_θ = c_l + 2 c_ω` and the vorticity rate `c_ω` are continuous on
`[0, T₀]`. -/
theorem IsAdmissible.continuousOn_rates {S₀ : ℝ} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ}
    {T : ℝ≥0∞} (hA : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T) (hT : S.horizon ∈ lifeSpan T)
    {v : ℝ → ℝ^2 → ℝ^2} (hv : IsRescaledParticleField S.sol S.scale S.cl T v) :
    ContinuousOn S.cθ (Icc 0 S.horizon) ∧ ContinuousOn S.cω (Icc 0 S.horizon) := by
  have hsub := Icc_subset_lifeSpan hT
  have hcl : ContinuousOn S.cl (Icc 0 S.horizon) :=
    continuousOn_const.congr fun t ht ↦ hA.spatialRate t (hsub ht)
  have hcω := hv.continuousOn_vorticityRate hA.solution hT hcl
  exact ⟨(hcl.add (continuousOn_const.mul hcω)).congr fun t ht ↦
    (hA.solution.normalization t (hsub ht)).2.2.2, hcω⟩

/-- The temperature tendency with a particle field is a smooth family of order two on `(0, T₀)`.
-/
theorem IsAdmissible.isSmoothFamilyOn_temperatureParticleTendency {S₀ : ℝ} {k : ℕ} {α : ℝ≥0}
    {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} (hA : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T)
    (hT : S.horizon ∈ lifeSpan T) {v : ℝ → ℝ^2 → ℝ^2}
    (hv : IsRescaledParticleField S.sol S.scale S.cl T v) :
    IsSmoothFamilyOn 2 (temperatureParticleTendency S v) (Ioo 0 S.horizon) := by
  have hJ : Ioo 0 S.horizon ⊆ lifeSpan T := Ioo_subset_Icc_self.trans (Icc_subset_lifeSpan hT)
  have hθ := hA.isSmoothFamilyOn_temperature
  have hDθ : IsSmoothFamilyOn 2 (fun r p ↦ fderiv ℝ (fun x ↦ S.sol.temperature x r) p)
      (lifeSpan T) := (isSmoothFamilyOn_succ_iff.mp (hθ.mono (n := 3) (by norm_num))).2.2
  have hV : IsSmoothFamilyOn 2 v (Ioo 0 S.horizon) :=
    (hv.smooth _ hT).mono_set Ioo_subset_Icc_self
  have hB := (hDθ.mono_set hJ).bilinear (ContinuousLinearMap.id ℝ (ℝ^2 →L[ℝ] ℝ)) hV
  have hc := ((hθ.mono (n := 2) (by norm_num)).mono_set hJ).smul_continuousOn
    ((hA.continuousOn_rates hT hv).1.mono Ioo_subset_Icc_self)
  exact (hc.sub hB).congr fun r _ ↦ rfl

/-- The smooth coefficient `wallCoefficient (C_l x)` is a smooth family of every order on
`[0, T₀]`. -/
theorem IsAdmissible.isSmoothFamilyOn_wallCoefficient {S₀ : ℝ} {k : ℕ} {α : ℝ≥0}
    {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} (hA : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T)
    (hT : S.horizon ∈ lifeSpan T) (m : ℕ) :
    IsSmoothFamilyOn m (fun s x ↦ wallCoefficient (S.scale s • x)) (Icc 0 S.horizon) := by
  have hsub := Icc_subset_lifeSpan hT
  have hc : ContinuousOn S.scale (Icc 0 S.horizon) := fun t ht ↦
    (hA.solution.scale_hasDerivAt t (hsub ht)).continuousAt.continuousWithinAt
  have hG : IsSmoothFamilyOn m (fun s (x : ℝ^2) ↦ S.scale s • x) (Icc 0 S.horizon) :=
    (isSmoothFamilyOn_id (m := m)).smul_continuousOn hc
  exact (isSmoothFamilyOn_const (I := Icc 0 S.horizon)
    (isForcingCoefficient_wallCoefficient.contDiff.of_le (by exact_mod_cast le_top))).comp hG

/-- The vorticity tendency with a particle field is a smooth family of order two on `(0, T₀)`. -/
theorem IsAdmissible.isSmoothFamilyOn_vorticityParticleTendency {S₀ : ℝ} {k : ℕ} {α : ℝ≥0}
    {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} (hA : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T)
    (hT : S.horizon ∈ lifeSpan T) {v : ℝ → ℝ^2 → ℝ^2}
    (hv : IsRescaledParticleField S.sol S.scale S.cl T v) :
    IsSmoothFamilyOn 2 (vorticityParticleTendency S v) (Ioo 0 S.horizon) := by
  have hJ : Ioo 0 S.horizon ⊆ lifeSpan T := Ioo_subset_Icc_self.trans (Icc_subset_lifeSpan hT)
  have hω := hA.isSmoothFamilyOn_vorticity
  have hθ := hA.isSmoothFamilyOn_temperature
  have hDω : IsSmoothFamilyOn 2 (fun r p ↦ fderiv ℝ (fun x ↦ S.sol.vorticity x r) p)
      (lifeSpan T) := (isSmoothFamilyOn_succ_iff.mp hω).2.2
  have hθx : IsSmoothFamilyOn 2 (fun r p ↦ (∂[(0 : Fin 2)] fun z ↦ S.sol.temperature z r) p)
      (lifeSpan T) :=
    ((isSmoothFamilyOn_succ_iff.mp (hθ.mono (n := 3) (by norm_num))).2.2.clm_comp
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))).congr
        fun _ _ ↦ rfl
  have hV : IsSmoothFamilyOn 2 v (Ioo 0 S.horizon) :=
    (hv.smooth _ hT).mono_set Ioo_subset_Icc_self
  have hκ := (hA.isSmoothFamilyOn_wallCoefficient hT 2).mono_set
    (Ioo_subset_Icc_self (a := 0) (b := S.horizon))
  have hB := (hDω.mono_set hJ).bilinear (ContinuousLinearMap.id ℝ (ℝ^2 →L[ℝ] ℝ)) hV
  have hc := ((hω.mono (n := 2) (by norm_num)).mono_set hJ).smul_continuousOn
    ((hA.continuousOn_rates hT hv).2.mono Ioo_subset_Icc_self)
  have hK := hκ.bilinear (ContinuousLinearMap.mul ℝ ℝ) (hθx.mono_set hJ)
  exact ((hc.add hK).sub hB).congr fun r _ ↦ rfl

namespace IsSupportedHistory

variable (h : S.IsSupportedHistory P D χ ν ν₂ δ)
include h

/-- Assumption 1' on `[0, T₀]` gives the support radius `4⁻⁶ / C_l`: the temperature vanishes near
every point `x` of the open upper half-plane with `4⁻⁶ / C_l(t) < ‖x‖`. -/
theorem temperature_eventuallyEq_zero {t : ℝ} (ht : t ∈ Icc 0 S.horizon) {x : ℝ^2}
    (hx : 0 < x 1) (hxr : 1 / 4 ^ 6 / S.scale t < ‖x‖) :
    (fun y ↦ S.sol.temperature y t) =ᶠ[𝓝 x] 0 := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have hsol := hA.solution
  have ht' := Icc_subset_lifeSpan hT ht
  have hsmall : S.scale t * (1 + supportSize S.sol 2 S.scale t) < 1 / 4 ^ 6 :=
    (h.support t ht).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hopen : IsOpen {y : ℝ^2 | 0 < y 1 ∧ 1 / 4 ^ 6 / S.scale t < ‖y‖} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) :
      ℝ^2 →L[ℝ] ℝ).continuous).inter (isOpen_lt continuous_const continuous_norm)
  filter_upwards [hopen.mem_nhds ⟨hx, hxr⟩] with y hy
  exact (hsol.eq_zero_of_scale_mul_lt ht' hsmall hy.1.le hy.2.le).1

/-- Near a point of the open upper half-plane outside the disc of radius `1 / (8 C_l(s))`, at a
time `s ∈ (0, T₀)`, the temperature vanishes for all nearby times. -/
theorem temperature_time_eventuallyEq_zero {s : ℝ} (hs : s ∈ Ioo 0 S.horizon) {x : ℝ^2}
    (hx : 0 < x 1) (hxr : 1 / (8 * S.scale s) ≤ ‖x‖) :
    (fun r ↦ S.sol.temperature x r) =ᶠ[𝓝 s] 0 := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have hsol := hA.solution
  have hsL : s ∈ lifeSpan T := Icc_subset_lifeSpan hT (Ioo_subset_Icc_self hs)
  have hc := hsol.scale_pos s hsL
  have hcont : ContinuousAt S.scale s := (hsol.scale_hasDerivAt s hsL).continuousAt
  have hnear : ∀ᶠ r in 𝓝 s, S.scale s / 2 < S.scale r :=
    hcont.eventually (lt_mem_nhds (half_lt_self hc))
  filter_upwards [hnear, isOpen_Ioo.mem_nhds hs] with r hr hrs
  have hrI : r ∈ Icc 0 S.horizon := Ioo_subset_Icc_self hrs
  have hcr : 0 < S.scale r := (half_pos hc).trans hr
  have hlt : 1 / 4 ^ 6 / S.scale r < ‖x‖ := by
    refine lt_of_lt_of_le ?_ hxr
    rw [div_lt_div_iff₀ hcr (by positivity)]
    nlinarith
  exact (h.temperature_eventuallyEq_zero hrI hx hlt).self_of_nhds

/-- On the open upper half-plane, at the times of `(0, T₀)`, the time derivative of the
temperature is the tendency with the particle field. The tendency is a smooth family
(`IsAdmissible.isSmoothFamilyOn_temperatureParticleTendency`), and this is what the exchange of
the gradient and the time derivative needs. Proof: inside the disc of radius `1/(8 C_l)` this is
the temperature equation, where the particle field is the transport field; beyond it the
temperature vanishes for nearby times and positions. -/
theorem hasDerivAt_temperature {s : ℝ} (hs : s ∈ Ioo 0 S.horizon)
    {S₀ : ℝ} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞}
    (hA : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T) (hT : S.horizon ∈ lifeSpan T)
    {v : ℝ → ℝ^2 → ℝ^2} (hv : IsRescaledParticleField S.sol S.scale S.cl T v) {y : ℝ^2}
    (hy : 0 < y 1) :
    HasDerivAt (fun r ↦ S.sol.temperature y r) (temperatureParticleTendency S v s y) s := by
  have hsI : s ∈ Icc 0 S.horizon := Ioo_subset_Icc_self hs
  have hsL : s ∈ lifeSpan T := Icc_subset_lifeSpan hT hsI
  have hc := hA.solution.scale_pos s hsL
  by_cases hyr : ‖y‖ < 1 / (8 * S.scale s)
  · -- the temperature equation, with the particle field equal to the transport field
    have hd := hA.solution.regularity.temperature_differentiableAt_time (x := y) hsL
    have h0 : |y 0| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le (p := 2) y 0
    have h1 : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le (p := 2) y 1
    have h8 : 1 / (8 * S.scale s) < 1 / S.scale s := by
      rw [div_lt_div_iff₀ (by positivity) hc]
      linarith
    have hdom : y ∈ rescaledDomain (S.scale s) :=
      ⟨by linarith, hy, by linarith [le_abs_self (y 1)]⟩
    have he := hA.solution.temperature_equation s hsL y hdom
    have hvy := hv.eq_transportField s hsL y hy.le hyr
    simp only [PDE.advectiveDerivative] at he
    refine hd.hasDerivAt.congr_deriv ?_
    rw [temperatureParticleTendency, hvy]
    change _ = S.cθ s * S.sol.temperature y s - fderiv ℝ (fun y ↦ S.sol.temperature y s) y
      (S.cl s • y + rescaledVelocity (S.scale s) (fun q ↦ S.sol.streamFunction q s) y)
    linarith
  · -- beyond the support the temperature vanishes for nearby times and positions
    have hyr' : 1 / (8 * S.scale s) ≤ ‖y‖ := not_lt.mp hyr
    have htime := h.temperature_time_eventuallyEq_zero hs hy hyr'
    have hlt : 1 / 4 ^ 6 / S.scale s < ‖y‖ := by
      refine lt_of_lt_of_le ?_ hyr'
      rw [div_lt_div_iff₀ hc (by positivity)]
      nlinarith
    have hspace := h.temperature_eventuallyEq_zero hsI hy hlt
    have h0 : S.sol.temperature y s = 0 := htime.self_of_nhds
    have hval : temperatureParticleTendency S v s y = 0 := by
      rw [temperatureParticleTendency, hspace.fderiv_eq, h0]
      simp
    rw [hval]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq htime

/-- Assumption 1' on `[0, T₀]` gives the support radius `4⁻⁶ / C_l` of the vorticity: it
vanishes near every point `x` of the open upper half-plane with `4⁻⁶ / C_l(t) < ‖x‖`. -/
theorem vorticity_eventuallyEq_zero {t : ℝ} (ht : t ∈ Icc 0 S.horizon) {x : ℝ^2}
    (hx : 0 < x 1) (hxr : 1 / 4 ^ 6 / S.scale t < ‖x‖) :
    (fun y ↦ S.sol.vorticity y t) =ᶠ[𝓝 x] 0 := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have hsmall : S.scale t * (1 + supportSize S.sol 2 S.scale t) < 1 / 4 ^ 6 :=
    (h.support t ht).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hopen : IsOpen {y : ℝ^2 | 0 < y 1 ∧ 1 / 4 ^ 6 / S.scale t < ‖y‖} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) :
      ℝ^2 →L[ℝ] ℝ).continuous).inter (isOpen_lt continuous_const continuous_norm)
  filter_upwards [hopen.mem_nhds ⟨hx, hxr⟩] with y hy
  exact (hA.solution.eq_zero_of_scale_mul_lt (Icc_subset_lifeSpan hT ht) hsmall hy.1.le
    hy.2.le).2

/-- Near a point of the open upper half-plane outside the disc of radius `1 / (8 C_l(s))`, at a
time `s ∈ (0, T₀)`, the vorticity vanishes for all nearby times. -/
theorem vorticity_time_eventuallyEq_zero {s : ℝ} (hs : s ∈ Ioo 0 S.horizon) {x : ℝ^2}
    (hx : 0 < x 1) (hxr : 1 / (8 * S.scale s) ≤ ‖x‖) :
    (fun r ↦ S.sol.vorticity x r) =ᶠ[𝓝 s] 0 := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have hsol := hA.solution
  have hsL : s ∈ lifeSpan T := Icc_subset_lifeSpan hT (Ioo_subset_Icc_self hs)
  have hc := hsol.scale_pos s hsL
  have hcont : ContinuousAt S.scale s := (hsol.scale_hasDerivAt s hsL).continuousAt
  have hnear : ∀ᶠ r in 𝓝 s, S.scale s / 2 < S.scale r :=
    hcont.eventually (lt_mem_nhds (half_lt_self hc))
  filter_upwards [hnear, isOpen_Ioo.mem_nhds hs] with r hr hrs
  have hrI : r ∈ Icc 0 S.horizon := Ioo_subset_Icc_self hrs
  have hcr : 0 < S.scale r := (half_pos hc).trans hr
  have hlt : 1 / 4 ^ 6 / S.scale r < ‖x‖ := by
    refine lt_of_lt_of_le ?_ hxr
    rw [div_lt_div_iff₀ hcr (by positivity)]
    nlinarith
  exact (h.vorticity_eventuallyEq_zero hrI hx hlt).self_of_nhds

/-- On the open upper half-plane, at the times of `(0, T₀)`, the time derivative of the
vorticity is the tendency with the particle field: inside the disc of radius `1/(8 C_l)` by the
vorticity equation, where the particle field is the transport field and `wallCoefficient (C_l x)`
is `r⁻⁴`, and beyond it because the solution vanishes there for nearby times and positions. The
energy estimate and the evolution of the jets at the wall point use this formula. -/
theorem hasDerivAt_vorticity {s : ℝ} (hs : s ∈ Ioo 0 S.horizon)
    {S₀ : ℝ} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞}
    (hA : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T) (hT : S.horizon ∈ lifeSpan T)
    {v : ℝ → ℝ^2 → ℝ^2} (hv : IsRescaledParticleField S.sol S.scale S.cl T v) {y : ℝ^2}
    (hy : 0 < y 1) :
    HasDerivAt (fun r ↦ S.sol.vorticity y r) (vorticityParticleTendency S v s y) s := by
  have hsI : s ∈ Icc 0 S.horizon := Ioo_subset_Icc_self hs
  have hsL : s ∈ lifeSpan T := Icc_subset_lifeSpan hT hsI
  have hc := hA.solution.scale_pos s hsL
  by_cases hyr : ‖y‖ < 1 / (8 * S.scale s)
  · -- the vorticity equation, with the particle field equal to the transport field
    have hd := hA.solution.regularity.vorticity_differentiableAt_time (x := y) hsL
    have h0 : |y 0| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le (p := 2) y 0
    have h1 : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le (p := 2) y 1
    have h8 : 1 / (8 * S.scale s) < 1 / S.scale s := by
      rw [div_lt_div_iff₀ (by positivity) hc]
      linarith
    have hdom : y ∈ rescaledDomain (S.scale s) :=
      ⟨by linarith, hy, by linarith [le_abs_self (y 1)]⟩
    have he := hA.solution.vorticity_equation s hsL y hdom
    have hvy := hv.eq_transportField s hsL y hy.le hyr
    have hκ : wallCoefficient (S.scale s • y) = 1 / radius (S.scale s) y ^ 4 := by
      have hn : ‖S.scale s • y‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hc.le]
        have : S.scale s * ‖y‖ < 1 / 8 := by
          rw [lt_div_iff₀ (by positivity)] at hyr
          nlinarith
        linarith
      rw [wallCoefficient_eq hn]
      simp [radius]
    simp only [PDE.advectiveDerivative] at he
    refine hd.hasDerivAt.congr_deriv ?_
    rw [vorticityParticleTendency, hvy, hκ]
    change _ = S.cω s * S.sol.vorticity y s +
        1 / radius (S.scale s) y ^ 4 * (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y s) y -
      fderiv ℝ (fun y ↦ S.sol.vorticity y s) y
        (S.cl s • y + rescaledVelocity (S.scale s) (fun q ↦ S.sol.streamFunction q s) y)
    rw [one_div_mul_eq_div]
    linarith
  · -- beyond the support the solution vanishes for nearby times and positions
    have hyr' : 1 / (8 * S.scale s) ≤ ‖y‖ := not_lt.mp hyr
    have htime := h.vorticity_time_eventuallyEq_zero hs hy hyr'
    have hlt : 1 / 4 ^ 6 / S.scale s < ‖y‖ := by
      refine lt_of_lt_of_le ?_ hyr'
      rw [div_lt_div_iff₀ hc (by positivity)]
      nlinarith
    have hω0 := h.vorticity_eventuallyEq_zero hsI hy hlt
    have hθ0 := h.temperature_eventuallyEq_zero hsI hy hlt
    have hval : vorticityParticleTendency S v s y = 0 := by
      have hω₀ : S.sol.vorticity y s = 0 := hω0.self_of_nhds
      rw [vorticityParticleTendency, hω0.fderiv_eq, hω₀, (hθ0.partialDeriv 0).eq_of_nhds]
      simp [PDE.partialDeriv]
    rw [hval]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq htime

/-- The tendency with the particle field has the partial derivatives of the tendency of the
temperature equation on the open upper half-plane at the times of `(0, T₀)`. -/
theorem partialDeriv_temperatureParticleTendency {s : ℝ} (hs : s ∈ Ioo 0 S.horizon)
    {S₀ : ℝ} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞}
    (hA : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T) (hT : S.horizon ∈ lifeSpan T)
    {v : ℝ → ℝ^2 → ℝ^2} (hv : IsRescaledParticleField S.sol S.scale S.cl T v) {y : ℝ^2}
    (hy : 0 < y 1) (i : Fin 2) :
    (∂[i] (temperatureParticleTendency S v s)) y = (∂[i] (S.temperatureTendency s)) y := by
  have hsI : s ∈ Icc 0 S.horizon := Ioo_subset_Icc_self hs
  have hsL : s ∈ lifeSpan T := Icc_subset_lifeSpan hT hsI
  have hc := hA.solution.scale_pos s hsL
  by_cases hyr : ‖y‖ < 1 / (8 * S.scale s)
  · -- near `y` the particle field is the transport field
    have hopen : IsOpen {z : ℝ^2 | 0 < z 1 ∧ ‖z‖ < 1 / (8 * S.scale s)} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) :
        ℝ^2 →L[ℝ] ℝ).continuous).inter (isOpen_lt continuous_norm continuous_const)
    have heq : temperatureParticleTendency S v s =ᶠ[𝓝 y] S.temperatureTendency s := by
      filter_upwards [hopen.mem_nhds ⟨hy, hyr⟩] with z hz
      rw [temperatureParticleTendency, temperatureTendency,
        hv.eq_transportField s hsL z hz.1.le hz.2]
    exact (heq.partialDeriv i).eq_of_nhds
  · -- beyond the support both tendencies vanish near `y`
    have hlt : 1 / 4 ^ 6 / S.scale s < ‖y‖ := by
      refine lt_of_lt_of_le ?_ (not_lt.mp hyr)
      rw [div_lt_div_iff₀ hc (by positivity)]
      nlinarith
    have hopen : IsOpen {z : ℝ^2 | 0 < z 1 ∧ 1 / 4 ^ 6 / S.scale s < ‖z‖} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) :
        ℝ^2 →L[ℝ] ℝ).continuous).inter (isOpen_lt continuous_const continuous_norm)
    have hzero : ∀ z ∈ {z : ℝ^2 | 0 < z 1 ∧ 1 / 4 ^ 6 / S.scale s < ‖z‖},
        S.sol.temperature z s = 0 ∧ fderiv ℝ (fun y ↦ S.sol.temperature y s) z = 0 := by
      intro z hz
      have hz0 := h.temperature_eventuallyEq_zero hsI hz.1 hz.2
      exact ⟨hz0.self_of_nhds, by rw [hz0.fderiv_eq]; simp⟩
    have h₁ : temperatureParticleTendency S v s =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds ⟨hy, hlt⟩] with z hz
      obtain ⟨h0, h1⟩ := hzero z hz
      simp [temperatureParticleTendency, h0, h1]
    have h₂ : S.temperatureTendency s =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds ⟨hy, hlt⟩] with z hz
      obtain ⟨h0, h1⟩ := hzero z hz
      simp [temperatureTendency, h0, h1]
    rw [(h₁.partialDeriv i).eq_of_nhds, (h₂.partialDeriv i).eq_of_nhds]

/-- **The time derivative of the temperature gradient**: at every time `s ∈ (0, T₀)` and every
point of the open upper half-plane, `∂ₜ∂ₖθ = ∂ₖ(c_θ θ - (c_l x + u_tot)·∇θ)`. The components
`θ_x`, `θ_y` of the perturbation are estimated with this equation. Proof: the time derivative of
`θ` is the tendency with the particle field, a smooth family of order one, so the gradient and
the time derivative can be exchanged (`IsSmoothFamilyOn.hasDerivAt_fderiv`); the two tendencies
have the same partial derivatives on the open upper half-plane. -/
theorem hasDerivAt_partialDeriv_temperature {s : ℝ} (hs : s ∈ Ioo 0 S.horizon) {y : ℝ^2}
    (hy : 0 < y 1) (i : Fin 2) :
    HasDerivAt (fun r ↦ (∂[i] fun z ↦ S.sol.temperature z r) y)
      ((∂[i] (S.temperatureTendency s)) y) s := by
  obtain ⟨_, k, _, _, _, T, hA, hT⟩ := h.admissible
  obtain ⟨v, hv⟩ := hA.particleField
  have hJ : Ioo 0 S.horizon ⊆ lifeSpan T := Ioo_subset_Icc_self.trans (Icc_subset_lifeSpan hT)
  have hk := hA.order
  have hD := IsSmoothFamilyOn.hasDerivAt_fderiv (F := fun r x ↦ S.sol.temperature x r)
    (G := temperatureParticleTendency S v) isOpen_Ioo isOpen_upperHalfPlane
    (fun r hr ↦ (((hA.slices r (hJ hr)).2.1).of_le (by exact_mod_cast (show 1 ≤ k + 1 by
      omega))).differentiable one_ne_zero)
    ((hA.isSmoothFamilyOn_temperatureParticleTendency hT hv).mono (by norm_num))
    (fun r hr z hz ↦ h.hasDerivAt_temperature hr hA hT hv hz) hs
    (show y ∈ upperHalfPlane from hy)
  have hi := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
    ).comp_hasDerivAt s hD
  rw [← h.partialDeriv_temperatureParticleTendency hs hA hT hv hy i]
  exact hi

/-- **The derivatives of the temperature are jointly differentiable** at every point of the open
upper half-plane and every time `s ∈ (0, T₀)`, with the spatial derivative of `∂ₖθ(s)` and the
time derivative `∂ₖ(c_θ θ - (c_l x + u_tot)·∇θ)`. The chain rule along a characteristic needs
this joint derivative. Proof: both partial derivatives exist on the open set
`upperHalfPlane × (0, T₀)` and are continuous there, so
`PDE.Analysis.hasFDerivAt_of_partial_derivatives` applies. -/
theorem hasFDerivAt_partialDeriv_temperature {s : ℝ} (hs : s ∈ Ioo 0 S.horizon) {y : ℝ^2}
    (hy : 0 < y 1) (i : Fin 2) :
    HasFDerivAt (fun q : ℝ^2 × ℝ ↦ (∂[i] fun z ↦ S.sol.temperature z q.2) q.1)
      ((fderiv ℝ (∂[i] fun z ↦ S.sol.temperature z s) y).comp
          (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ) +
        ((∂[i] (S.temperatureTendency s)) y • (1 : ℝ →L[ℝ] ℝ)).comp
          (ContinuousLinearMap.snd ℝ (ℝ^2) ℝ)) (y, s) := by
  obtain ⟨_, k, _, _, _, T, hA, hT⟩ := h.admissible
  obtain ⟨v, hv⟩ := hA.particleField
  have hJ : Ioo 0 S.horizon ⊆ lifeSpan T := Ioo_subset_Icc_self.trans (Icc_subset_lifeSpan hT)
  have hk := hA.order
  have hθ := hA.isSmoothFamilyOn_temperature.mono (n := 2) (by norm_num)
  -- `∂ᵢθ` is a smooth family of order one on the life span
  have hF : IsSmoothFamilyOn 1 (fun r p ↦ (∂[i] fun z ↦ S.sol.temperature z r) p) (lifeSpan T) :=
    ((isSmoothFamilyOn_succ_iff.mp hθ).2.2.clm_comp
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))).congr fun _ _ ↦ rfl
  have hS : IsOpen (upperHalfPlane ×ˢ Ioo 0 S.horizon) := isOpen_upperHalfPlane.prod isOpen_Ioo
  have hswap : MapsTo (fun q : ℝ^2 × ℝ ↦ (q.2, q.1)) (upperHalfPlane ×ˢ Ioo 0 S.horizon)
      (Ioo 0 S.horizon ×ˢ univ) := fun q hq ↦ ⟨hq.2, mem_univ _⟩
  have hF₁ := (isSmoothFamilyOn_succ_iff (m := 0)).mp (hF.mono_set hJ)
  have hG₁ := (isSmoothFamilyOn_succ_iff (m := 0)).mp
    ((hA.isSmoothFamilyOn_temperatureParticleTendency hT hv).mono (by norm_num))
  -- the two partial derivatives are continuous on the open set
  have hD₁ : ContinuousOn (fun q : ℝ^2 × ℝ ↦
      fderiv ℝ (fun p ↦ (∂[i] fun z ↦ S.sol.temperature z q.2) p) q.1)
      (upperHalfPlane ×ˢ Ioo 0 S.horizon) :=
    (isSmoothFamilyOn_zero_iff.mp hF₁.2.2).comp
      (continuous_snd.prodMk continuous_fst).continuousOn hswap
  have hG : ContinuousOn (fun q : ℝ^2 × ℝ ↦ (∂[i] (temperatureParticleTendency S v q.2)) q.1)
      (upperHalfPlane ×ˢ Ioo 0 S.horizon) :=
    ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn
        (isSmoothFamilyOn_zero_iff.mp hG₁.2.2)).comp
          (continuous_snd.prodMk continuous_fst).continuousOn hswap
  have hD₂ : ContinuousOn (fun q : ℝ^2 × ℝ ↦
      (∂[i] (temperatureParticleTendency S v q.2)) q.1 • (1 : ℝ →L[ℝ] ℝ))
      (upperHalfPlane ×ˢ Ioo 0 S.horizon) := hG.smul continuousOn_const
  -- the derivative in space
  have h₁ : ∀ q ∈ upperHalfPlane ×ˢ Ioo 0 S.horizon,
      HasFDerivAt (fun x ↦ (∂[i] fun z ↦ S.sol.temperature z q.2) x)
        (fderiv ℝ (fun p ↦ (∂[i] fun z ↦ S.sol.temperature z q.2) p) q.1) q.1 := by
    intro q hq
    have hc : ContDiff ℝ 1 (∂[i] fun z ↦ S.sol.temperature z q.2) := hF.contDiff (hJ hq.2)
    exact ((hc.differentiable one_ne_zero) q.1).hasFDerivAt
  -- the derivative in time, written with the tendency of the particle field
  have h₂ : ∀ q ∈ upperHalfPlane ×ˢ Ioo 0 S.horizon,
      HasFDerivAt (fun r ↦ (∂[i] fun z ↦ S.sol.temperature z r) q.1)
        ((∂[i] (temperatureParticleTendency S v q.2)) q.1 • (1 : ℝ →L[ℝ] ℝ)) q.2 := by
    intro q hq
    have hd := h.hasDerivAt_partialDeriv_temperature hq.2 (show 0 < q.1 1 from hq.1) i
    rw [← h.partialDeriv_temperatureParticleTendency hq.2 hA hT hv hq.1 i] at hd
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  -- joint differentiability from the two continuous partial derivatives
  have hres : HasFDerivAt (fun q : ℝ^2 × ℝ ↦ (∂[i] fun z ↦ S.sol.temperature z q.2) q.1)
      ((fderiv ℝ (∂[i] fun z ↦ S.sol.temperature z s) y).comp
          (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ) +
        ((∂[i] (temperatureParticleTendency S v s)) y • (1 : ℝ →L[ℝ] ℝ)).comp
          (ContinuousLinearMap.snd ℝ (ℝ^2) ℝ)) (y, s) :=
    PDE.Analysis.hasFDerivAt_of_partial_derivatives
      (f := fun q : ℝ^2 × ℝ ↦ (∂[i] fun z ↦ S.sol.temperature z q.2) q.1) hS hD₁ hD₂ h₁ h₂
      (show ((y, s) : ℝ^2 × ℝ) ∈ upperHalfPlane ×ˢ Ioo 0 S.horizon from ⟨hy, hs⟩)
  rw [h.partialDeriv_temperatureParticleTendency hs hA hT hv hy i] at hres
  exact hres

end IsSupportedHistory

end SplitHistory

end Euler.BoundaryBlowup
