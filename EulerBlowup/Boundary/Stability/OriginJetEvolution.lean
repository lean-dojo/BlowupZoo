/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.StateEvolution
public import EulerBlowup.Boundary.Stability.TemperatureAxis
public import EulerBlowup.Boundary.Stability.OperatorJets
public import EulerBlowup.Boundary.Stability.Linearization
public import PDE.Analysis.Calculus.SecondPartial
import PDE.FDeriv.Calculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The jets of the solution at the wall point along a supported history

## Motivation

Some scalar components of the energy are jets of the perturbation at the wall point `x = 0`,
and the normalization fixes two jets of the solution there. How do the jets of the solution at
the wall point change in time, although the rescaled system gives no time regularity of the
stream function? (step 4 of the Euler outline, Part I, Section 6.4.3; question `bb-steps`)

## The idea

Along a supported history of the rescaled Euler system the jets `ω_x(0, t)`, `θ_xx(0, t)` and
`ω_xy(0, t)` of the solution at the wall point are differentiable at the times of `(0, T₀)`, and
so is `θ_xxy(0, t)` along a bootstrap history with `ν > 0` (it uses the outgoing flow through the
inner axis condition):

* `ω_x(0)' = (c_ω - c_l - s) ω_x(0) + θ_xx(0)` and `θ_xx(0)' = (c_θ - 2 c_l - 2 s) θ_xx(0)`, with
  the total strain `s = u_x(0)`; both vanish by the normalization (6.69), so the traces keep their
  values at time zero, those of the profile for data of finite energy;
* `ω_xy(0)' = (c_ω - 2 c_l) ω_xy(0) + θ_xxy(0) + 4 C_l θ_xx(0) - ω_x(0)²`;
* `θ_xxy(0)' = (c_θ - 3 c_l - s) θ_xxy(0) - 2 ω_x(0) θ_xx(0)` along a bootstrap history.

The class of the rescaled system has no time regularity of the stream function. The proofs write
the tendencies with the particle field `v` of the history (`vorticityParticleTendency`,
`temperatureParticleTendency`), which are smooth families of order two, so the time derivatives
of the jets at the boundary point `0` are the jets of the tendencies there
(`PDE.Analysis.IsSmoothFamilyOn.hasDerivAt_iteratedPartialDeriv`). At `0` the particle field is the
transport field `c_l x + u_tot` up to second order: `v(0) = 0`, `∂ₓv₀(0) = c_l + s`,
`∂ₓv₁(0) = ∂ₓ²v₁(0) = 0`, `∂ᵧv₁(0) = c_l - s` and `∂ₓ∂ᵧv₀(0) = ω_x(0)`, the wall identity of the
rescaled velocity (`LocalTheory/WallJets.lean`), in which the term `(C_l / r) φ` of the velocity
cancels the shift `C_l s` of the planar identity.

`θ_xxy(0)` is a third-order jet of the temperature and the particle field is only `C²`, so its
equation is obtained on the axis: on the segment `0 ≤ y < ν/2` of a bootstrap history
`θ_y = 0` (`IsBootstrapHistory.partialDeriv_temperature_eq_zero_of_axis`), `θ_x = θ_xy = 0` and
`v₀ = 0`, so `H(t, y) = θ_xx(t, 0, y)` solves `H_t = (c_θ - 2 ∂ₓv₀) H - v₁ H_y` there, a
one-dimensional equation whose tendency is a smooth family of order one; its derivative in `y` at
`0` gives the equation of `θ_xxy(0)`.

## Main results

* `SplitHistory.IsAdmissible.particleField_jets`: the jets of the particle field at `0` (all
  admissible histories, all times of the horizon).
* `SplitHistory.IsSupportedHistory.hasDerivAt_traces`: the equations of `ω_x(0)` and `θ_xx(0)`
  (all supported histories, all times of `(0, T₀)`).
* `SplitHistory.IsSupportedHistory.traces_eq`: `ω_x(t, 0) = ω̄_x(0)` and `θ_xx(t, 0) = θ̄_xx(0)` on
  the horizon (all supported histories, profiles with `P.Spec`, `ν > 0`).
* `SplitHistory.IsSupportedHistory.hasDerivAt_vorticityXY`: the equation of `ω_xy(0)` (all
  supported histories, all times of `(0, T₀)`).
* `SplitHistory.IsBootstrapHistory.hasDerivAt_temperatureXYX`: the equation of `θ_xxy(0)`, along
  a bootstrap history with `ν > 0`.
* `wallCoefficient_smul_jets`: the jets of the coefficient `r⁻⁴` at the wall point, `1`, `0`,
  `4 c` and `0`; `IsTangentiallyOdd.jets_zero`: `f(0) = ∂ᵧf(0) = ∂ₓ²f(0) = 0` for an odd `C²`
  function.

## Relations

The smooth families, the particle tendencies `vorticityParticleTendency` and
`temperatureParticleTendency` and the equations of the solution along the particle field are in
`StateEvolution.lean`; the particle field is `IsRescaledParticleField`
(`RescaledParticleField.lean`). The jets of the localized stream are
`IsRescaledStream.cutoffStream_jets` (`OperatorJets.lean`). The vanishing of `θ_y` on the axis
segment is `SplitHistory.IsBootstrapHistory.partialDeriv_temperature_eq_zero_of_axis`
(`TemperatureAxis.lean`), and the jets of the data are `jets_eq_of_modifiedEnergy_lt_top`
(`TruncatedProfile.lean`). The passage from a smooth family to the derivative of a jet is
`PDE.Analysis.IsSmoothFamilyOn.hasDerivAt_iteratedPartialDeriv` of PDEAtlas.

`JetScalars.lean` and `RemainderJets.lean` use the two equations and `traces_eq` for the
equations of the jet scalars of `W₁`. `EnergyRegularity.lean` uses `traces_eq`.

## What stays open

Nothing in this module. The equation of `θ_xxy(0)` is proved for bootstrap histories only: it
needs `θ_y = 0` on the axis segment below `ν/2`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.13), (6.69), Section 6.4.3.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common PDE.Analysis
open Boussinesq.HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

/-! ### Values at the wall point from the open upper half-plane -/

/-- Two functions continuous at the wall point that agree on the open upper half-plane near it
agree at the wall point. -/
theorem eq_at_zero_of_eqOn_upperHalfPlane_ball {f g : ℝ^2 → ℝ} (hf : ContinuousAt f 0)
    (hg : ContinuousAt g 0) {ρ : ℝ} (hρ : 0 < ρ) (h : EqOn f g (upperHalfPlane ∩ ball 0 ρ)) :
    f 0 = g 0 := by
  have := Boussinesq.neBot_upperHalfPlane
  have hev : f =ᶠ[𝓝[upperHalfPlane] 0] g := by
    filter_upwards [inter_mem_nhdsWithin upperHalfPlane (ball_mem_nhds (0 : ℝ^2) hρ)] with x hx
    exact h hx
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

/-- A function continuous at the wall point is the limit from the open upper half-plane of any
function agreeing with it there near the wall point. -/
theorem eq_at_zero_of_tendsto {f g : ℝ^2 → ℝ} (hf : ContinuousAt f 0) {ρ : ℝ} (hρ : 0 < ρ)
    (h : EqOn f g (upperHalfPlane ∩ ball 0 ρ)) {L : ℝ}
    (hg : Tendsto g (𝓝[upperHalfPlane] 0) (𝓝 L)) : f 0 = L := by
  have := Boussinesq.neBot_upperHalfPlane
  have hev : f =ᶠ[𝓝[upperHalfPlane] 0] g := by
    filter_upwards [inter_mem_nhdsWithin upperHalfPlane (ball_mem_nhds (0 : ℝ^2) hρ)] with x hx
    exact h hx
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds) (hg.congr' hev.symm)

/-! ### The vertical axis as a line -/

/-- The vertical axis as a line: `(0, y) = y • (0, 1)`. -/
theorem single_one_eq_smul (y : ℝ) :
    EuclideanSpace.single (1 : Fin 2) y = y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

/-- A function differentiable at a point `(0, y)` of the axis has, along the axis, the derivative
`∂ᵧf(0, y)`. -/
theorem hasDerivAt_comp_single_one {f : ℝ^2 → ℝ} {y : ℝ}
    (hf : DifferentiableAt ℝ f (EuclideanSpace.single (1 : Fin 2) y)) :
    HasDerivAt (fun y ↦ f (EuclideanSpace.single (1 : Fin 2) y))
      ((∂[(1 : Fin 2)] f) (EuclideanSpace.single 1 y)) y := by
  have hpath : HasDerivAt (fun y : ℝ ↦ EuclideanSpace.single (1 : Fin 2) y)
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) y := by
    rw [show (fun y : ℝ ↦ EuclideanSpace.single (1 : Fin 2) y) =
      fun y : ℝ ↦ y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from funext single_one_eq_smul]
    simpa using (hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  exact hf.hasFDerivAt.comp_hasDerivAt y hpath

namespace SplitHistory

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ} {ν ν₂ δ : ℝ}

/-! ### The particle field at the wall point -/

section ParticleField

variable {S₀ : ℝ} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {v : ℝ → ℝ^2 → ℝ^2}

/-- **The jets of the particle field at the wall point**, for an admissible history at a time `t`
of the life span: with the strain `s = u_x(0)` of the rescaled velocity of the solution,
`v(0) = 0`, `∂ₓv₀(0) = c_l + s`, `∂ₓv₁(0) = ∂ₓ²v₁(0) = 0`, `∂ᵧv₁(0) = c_l - s` and
`∂ₓ∂ᵧv₀(0) = ω_x(0)`. -/
theorem IsAdmissible.particleField_jets (hA : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T)
    (hv : IsRescaledParticleField S.sol S.scale S.cl T v) {t₁ : ℝ} (ht₁ : t₁ ∈ lifeSpan T)
    {t : ℝ} (ht : t ∈ Icc 0 t₁) :
    v t 0 = 0 ∧
      (∂[(0 : Fin 2)] fun y ↦ v t y 0) 0 =
        S.cl t + rescaledStrain (S.scale t) (fun q ↦ S.sol.streamFunction q t) ∧
      (∂[(0 : Fin 2)] fun y ↦ v t y 1) 0 = 0 ∧
      (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ v t y 1)) 0 = 0 ∧
      (∂[(1 : Fin 2)] fun y ↦ v t y 1) 0 =
        S.cl t - rescaledStrain (S.scale t) (fun q ↦ S.sol.streamFunction q t) ∧
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ v t y 0)) 0 =
        (∂[(0 : Fin 2)] fun y ↦ S.sol.vorticity y t) 0 := by
  have htL : t ∈ lifeSpan T := Boussinesq.HalfPlane.Icc_subset_lifeSpan ht₁ ht
  have hc := hA.solution.scale_pos t htL
  set c := S.scale t with hcdef
  set φ : ℝ^2 → ℝ := fun q ↦ S.sol.streamFunction q t with hφdef
  set σ := rescaledStrain c φ with hσdef
  have hφ := hA.solution.stream t htL
  have hφ2 : ContDiff ℝ 2 φ := hA.solution.regularity.streamFunction_spatial_contDiff htL
  have hv2 : ContDiff ℝ 2 (v t) := (hv.smooth t₁ ht₁).contDiff ht
  have hvi (i : Fin 2) : ContDiff ℝ 2 (fun y ↦ v t y i) :=
    (contDiff_piLp (p := (2 : ℝ≥0∞))).1 hv2 i
  -- the particle field is the transport field near the wall point
  set ρ := 1 / (8 * c) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hW : IsOpen (upperHalfPlane ∩ ball (0 : ℝ^2) ρ) := isOpen_upperHalfPlane.inter isOpen_ball
  have hagree : ∀ y ∈ upperHalfPlane ∩ ball (0 : ℝ^2) ρ,
      v t =ᶠ[𝓝 y] fun z ↦ S.cl t • z + rescaledVelocity c φ z := by
    intro y hy
    filter_upwards [hW.mem_nhds hy] with z hz
    exact hv.eq_transportField t htL z (le_of_lt hz.1) (mem_ball_zero_iff.1 hz.2)
  -- the stream vanishes on the wall
  have hφwall : ∀ x : ℝ^2, x 1 = 0 → φ x = 0 := fun x hx ↦ hφ.boundary x (Or.inl hx)
  have hφ0 : φ 0 = 0 := hφwall 0 (by simp)
  have hφx0 : (∂[(0 : Fin 2)] φ) 0 = 0 := partialDeriv_zero_eq_zero_of_boundary hφwall (by simp)
  -- the value and the tangency
  have hv0 : v t 0 = 0 := by
    ext i
    fin_cases i
    · exact hv.tangent_axis t htL 0 (by simp) (by simp)
    · exact hv.tangent_wall t htL 0 (by simp)
  have hwall : ∀ x : ℝ^2, x 1 = 0 → v t x 1 = 0 := fun x hx ↦ hv.tangent_wall t htL x hx
  -- `∂ₓv₀(0) = c_l + s`
  have hb : (∂[(0 : Fin 2)] fun y ↦ v t y 0) 0 = S.cl t + σ := by
    have h := hv.partialDeriv_rescaledVelocity_zero_zero htL hc hφ2
      ((hv2.differentiable (by norm_num)) 0)
    rw [← partialDeriv_apply 0 0 ((hv2.differentiable (by norm_num)) 0)]
    change (fderiv ℝ (v t) 0 (EuclideanSpace.single 0 1)) 0 = _
    rw [hσdef, rescaledStrain, h]
    ring
  -- `∂ₓv₁ = ∂ₓ²v₁ = 0` at the wall point
  have hc1 : (∂[(0 : Fin 2)] fun y ↦ v t y 1) 0 = 0 :=
    partialDeriv_zero_eq_zero_of_boundary hwall (by simp)
  have hc2 : (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ v t y 1)) 0 = 0 :=
    partialDeriv_zero_eq_zero_of_boundary
      (fun x hx ↦ partialDeriv_zero_eq_zero_of_boundary hwall hx) (by simp)
  -- `∂ᵧv₁(0) = c_l - s`
  have hd : (∂[(1 : Fin 2)] fun y ↦ v t y 1) 0 = S.cl t - σ := by
    have hφxy : ContDiff ℝ 0 (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] φ)) :=
      ((hφ2.partialDeriv (k := 1) 0 (by norm_num)).partialDeriv (k := 0) 1 (by norm_num))
    have heq := eq_at_zero_of_eqOn_upperHalfPlane_ball
      (g := fun y ↦ S.cl t + (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] φ)) y)
      (((hvi 1).partialDeriv (k := 1) 1 (by norm_num)).continuous.continuousAt)
      ((continuous_const.add hφxy.continuous).continuousAt) hρ0 fun y hy ↦ by
        have hev : (fun y ↦ v t y 1) =ᶠ[𝓝 y] fun z ↦ S.cl t * z 1 + (∂[(0 : Fin 2)] φ) z := by
          filter_upwards [hagree y hy] with z hz
          rw [hz]
          simp [rescaledVelocity]
        rw [(hev.partialDeriv 1).eq_of_nhds, partialDeriv_add (f := fun z : ℝ^2 ↦ S.cl t * z 1)
          (g := ∂[(0 : Fin 2)] φ)
          ((differentiableAt_const _).mul (EuclideanSpace.proj (1 : Fin 2) :
            ℝ^2 →L[ℝ] ℝ).differentiableAt)
          (((hφ2.partialDeriv (k := 1) 0 (by norm_num)).differentiable (by norm_num)) y)]
        have hlin : HasFDerivAt (fun z : ℝ^2 ↦ S.cl t * z 1)
            (S.cl t • (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ)) y :=
          (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).hasFDerivAt.const_smul (S.cl t)
        have h1 : (∂[(1 : Fin 2)] fun z : ℝ^2 ↦ S.cl t * z 1) y = S.cl t := by
          simp only [PDE.partialDeriv, hlin.fderiv]
          simp
        rw [h1]
    rw [heq]
    -- the strain is `-φ_xy(0)`
    have hσ : σ = -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 := by
      have hwr : DifferentiableAt ℝ (radius c) 0 :=
        (differentiableAt_const (1 : ℝ)).sub ((differentiableAt_const c).mul
          (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt)
      have hr0 : radius c 0 ≠ 0 := by simp [radius]
      have hr : DifferentiableAt ℝ (fun y ↦ c / radius c y) 0 := by
        simp only [div_eq_mul_inv]
        exact (differentiableAt_const c).mul (hwr.inv hr0)
      have hfun : (fun y ↦ rescaledVelocity c φ y 0) =
          fun y ↦ -(∂[(1 : Fin 2)] φ) y + c / radius c y * φ y := by
        funext y
        simp [rescaledVelocity]
      rw [hσdef, rescaledStrain, hfun, partialDeriv_add (f := fun y ↦ -(∂[(1 : Fin 2)] φ) y)
        (g := fun y ↦ c / radius c y * φ y)
        (((hφ2.partialDeriv (k := 1) 1 (by norm_num)).differentiable (by norm_num)) 0).neg
        (hr.mul ((hφ2.differentiable (by norm_num)) 0)),
        partialDeriv_mul (f := fun y ↦ c / radius c y) (g := φ) hr
          ((hφ2.differentiable (by norm_num)) 0), hφ0, hφx0]
      simp [PDE.partialDeriv_neg_fun]
    rw [hσ, partialDeriv_partialDeriv_comm 1 0 hφ2 0]
    ring
  refine ⟨hv0, hb, hc1, hc2, hd, ?_⟩
  -- the wall identity `∂ₓ∂ᵧv₀(0) = ω_x(0)`: the localized stream near the wall point
  have hk := hA.order
  have hω : ContDiff ℝ k (fun y ↦ S.sol.vorticity y t) := (hA.slices t htL).1.1
  have hω3 : ContDiff ℝ 3 (fun y ↦ S.sol.vorticity y t) := hω.of_le (by exact_mod_cast (by omega))
  set gx := (∂[(0 : Fin 2)] fun y ↦ S.sol.vorticity y t) 0 with hgx
  have hgxT : Tendsto (∂[(0 : Fin 2)] fun y ↦ S.sol.vorticity y t) (𝓝[upperHalfPlane] 0)
      (𝓝 gx) :=
    ((hω3.of_le (by norm_num)).continuous_partialDeriv 0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  obtain ⟨hψ, hux, huxy⟩ := hφ.cutoffStream_jets hc hω3.contDiffOn (by positivity : 0 < 1 / (2 * c))
    (fun x hx hxR ↦ (hA.solution.support t htL x hx hxR.le).1) hgxT
  set ψ := cutoffStream c φ with hψdef
  set K : ℝ → ℝ := fun s ↦ c / (1 - c * s) with hK
  -- the first velocity component near the wall point
  have hloc : ∀ y ∈ upperHalfPlane ∩ ball (0 : ℝ^2) ρ, (fun z ↦ v t z 0) =ᶠ[𝓝 y]
      fun z ↦ S.cl t * z 0 + (-(∂[(1 : Fin 2)] ψ) z + K (z 1) * ψ z) := by
    intro y hy
    have hball : ball (0 : ℝ^2) ρ ∈ 𝓝 y := isOpen_ball.mem_nhds hy.2
    have hψφ : φ =ᶠ[𝓝 y] ψ := Filter.eventuallyEq_of_mem hball fun z hz ↦
      (cutoffStream_eqOn hc hz).symm
    filter_upwards [hagree y hy, hψφ, hψφ.partialDeriv 1] with z hz h1 h2
    rw [hz]
    simp [rescaledVelocity, radius, hK, h1, h2]
  have hloc2 : EqOn (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ v t y 0))
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
        fun z ↦ S.cl t * z 0 + (-(∂[(1 : Fin 2)] ψ) z + K (z 1) * ψ z)))
      (upperHalfPlane ∩ ball (0 : ℝ^2) ρ) := by
    intro y hy
    have hev : (∂[(1 : Fin 2)] fun y ↦ v t y 0) =ᶠ[𝓝 y]
        ∂[(1 : Fin 2)] fun z ↦ S.cl t * z 0 + (-(∂[(1 : Fin 2)] ψ) z + K (z 1) * ψ z) := by
      filter_upwards [hW.mem_nhds hy] with z hz
      exact ((hloc z hz).partialDeriv 1).eq_of_nhds
    exact (hev.partialDeriv 0).eq_of_nhds
  -- the limits of the three terms
  have hlin : Tendsto (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun z : ℝ^2 ↦ S.cl t * z 0))
      (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have hfun : (∂[(1 : Fin 2)] fun z : ℝ^2 ↦ S.cl t * z 0) = fun _ ↦ 0 := by
      funext z
      have hl : HasFDerivAt (fun z : ℝ^2 ↦ S.cl t * z 0)
          (S.cl t • (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ)) z :=
        (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).hasFDerivAt.const_smul (S.cl t)
      simp only [PDE.partialDeriv, hl.fderiv]
      simp
    have hfun0 : (∂[(0 : Fin 2)] fun _ : ℝ^2 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      funext z
      simp [PDE.partialDeriv]
    rw [hfun, hfun0]
    exact tendsto_const_nhds
  have hψ1 : IsSmoothToBoundary 3 (∂[(1 : Fin 2)] ψ) := hψ.smooth.partialDeriv 1
  have hneg : Tendsto (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun z ↦ -(∂[(1 : Fin 2)] ψ) z))
      (𝓝[upperHalfPlane] 0) (𝓝 (gx + c * σ)) := by
    rw [partialDeriv_neg_fun, partialDeriv_neg_fun]
    simpa using huxy.neg
  have hvert := tendsto_mixedDeriv_vertical_mul (contDiffAt_wallFactor c)
    (hψ.smooth.mono (by norm_num)) hψ.tendsto_x hux
  have hsum := tendsto_mixedDeriv_add 1 0 (f := fun z : ℝ^2 ↦ S.cl t * z 0)
    (Filter.Eventually.of_forall fun z ↦ (contDiff_const.mul
      (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff).contDiffAt)
    (by
      filter_upwards [(hψ1.neg.mono (m := 2) (by norm_num)).eventually_contDiffAt,
        eventually_contDiffAt_vertical_mul (k := 2) (by norm_num) (contDiffAt_wallFactor c)
          (hψ.smooth.mono (by norm_num))] with z h1 h2 using h1.add h2)
    hlin (tendsto_mixedDeriv_add 1 0 (hψ1.neg.mono (m := 2) (by norm_num)).eventually_contDiffAt
      (eventually_contDiffAt_vertical_mul (k := 2) (by norm_num) (contDiffAt_wallFactor c)
        (hψ.smooth.mono (by norm_num))) hneg hvert)
  have hval := eq_at_zero_of_tendsto
    ((((hvi 0).partialDeriv (k := 1) 1 (by norm_num)).partialDeriv (k := 0) 0
      (by norm_num)).continuous.continuousAt) hρ0 hloc2 hsum
  rw [hval]
  simp only [mul_zero, sub_zero, div_one, zero_add]
  ring

end ParticleField

/-! ### The coefficient `r⁻⁴` and the slices at the wall point -/

section WallPoint

/-- **The coefficient `r⁻⁴` at the wall point**: `κ(x) = wallCoefficient (c x)` has `κ(0) = 1`,
`∂ₓκ(0) = 0`, `∂ᵧκ(0) = 4 c` and `∂ₓ∂ᵧκ(0) = 0`, since near the wall point it is
`(1 - c y)⁻⁴`. -/
theorem _root_.Euler.BoundaryBlowup.wallCoefficient_smul_jets {c : ℝ} (hc : 0 < c) :
    wallCoefficient (c • (0 : ℝ^2)) = 1 ∧
      (∂[(0 : Fin 2)] fun x : ℝ^2 ↦ wallCoefficient (c • x)) 0 = 0 ∧
      (∂[(1 : Fin 2)] fun x : ℝ^2 ↦ wallCoefficient (c • x)) 0 = 4 * c ∧
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun x : ℝ^2 ↦ wallCoefficient (c • x))) 0 = 0 := by
  set K : ℝ → ℝ := fun s ↦ ((1 - c * s) ^ 4)⁻¹ with hK
  have hKd : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ K s := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), (1 - c * s) ≠ 0 :=
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually_ne
        (by simp)
    filter_upwards [h1] with s hs
    exact (((differentiableAt_const _).sub ((differentiableAt_const _).mul
      differentiableAt_id)).pow 4).inv (pow_ne_zero 4 hs)
  have hK'd : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (deriv K) s := by
    have hcd : ContDiffAt ℝ 3 (fun t : ℝ ↦ ((1 - c * t) ^ 4)⁻¹ - 1) 0 :=
      contDiffAt_wallCoefficient c
    have hK3 : ContDiffAt ℝ 3 K 0 := by
      have := hcd.add (contDiffAt_const (c := (1 : ℝ)))
      simpa [hK] using this
    filter_upwards [hK3.eventually (by simp)] with s hs
    exact (hs.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hloc : (fun x : ℝ^2 ↦ wallCoefficient (c • x)) =ᶠ[𝓝 0] fun x ↦ K (x 1) := by
    filter_upwards [ball_mem_nhds (0 : ℝ^2) (show (0 : ℝ) < 1 / (2 * c) by positivity)]
      with x hx
    have hn : ‖c • x‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hc.le]
      have := mem_ball_zero_iff.1 hx
      rw [lt_div_iff₀ (by positivity)] at this
      nlinarith
    rw [wallCoefficient_eq hn]
    simp [hK, radius]
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ^2), DifferentiableAt ℝ K (x 1) ∧
      DifferentiableAt ℝ (deriv K) (x 1) := by
    have h : Tendsto (fun x : ℝ^2 ↦ x 1) (𝓝 0) (𝓝 0) := by
      simpa using (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous.tendsto 0
    exact h.eventually (hKd.and hK'd)
  have hd0 : (∂[(0 : Fin 2)] fun x : ℝ^2 ↦ wallCoefficient (c • x)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hloc.partialDeriv 0, hnear] with x hx hxK
    rw [hx, partialDeriv_comp_coord 0 1 hxK.1]
    simp
  have hd1 : (∂[(1 : Fin 2)] fun x : ℝ^2 ↦ wallCoefficient (c • x)) =ᶠ[𝓝 0]
      fun x ↦ deriv K (x 1) := by
    filter_upwards [hloc.partialDeriv 1, hnear] with x hx hxK
    rw [hx, partialDeriv_comp_coord 1 1 hxK.1]
    simp
  have hK0 : deriv K 0 = 4 * c := by
    have h := deriv_wallCoefficient c
    have hd : DifferentiableAt ℝ K 0 := hKd.self_of_nhds
    rw [show (fun t : ℝ ↦ ((1 - c * t) ^ 4)⁻¹ - 1) = fun t ↦ K t - 1 from rfl,
      deriv_sub_const] at h
    exact h
  have hv0 : wallCoefficient (c • (0 : ℝ^2)) = 1 := by
    have h := hloc.self_of_nhds
    simp only at h
    rw [h]
    simp [hK]
  refine ⟨hv0, hd0.self_of_nhds, ?_, ?_⟩
  · rw [hd1.self_of_nhds]
    simpa using hK0
  · rw [(hd1.partialDeriv 0).eq_of_nhds, partialDeriv_comp_coord 0 1 hnear.self_of_nhds.2]
    simp

/-- The value at the wall point of a jet of a `Cⁿ` function is its limit from the open upper
half-plane. -/
theorem _root_.Euler.BoundaryBlowup.iteratedPartialDeriv_zero_eq_of_tendsto {f : ℝ^2 → ℝ}
    {n : ℕ} (hf : ContDiff ℝ n f) (l : List (Fin 2)) (hl : l.length ≤ n) {L : ℝ}
    (hL : Tendsto (iteratedPartialDeriv l f) (𝓝[upperHalfPlane] 0) (𝓝 L)) :
    iteratedPartialDeriv l f 0 = L := by
  have := Boussinesq.neBot_upperHalfPlane
  exact tendsto_nhds_unique (Boussinesq.tendsto_iteratedPartialDeriv_of_contDiff hf l hl) hL

/-- **The jets of an odd `C²` function at the wall point**: `f(0) = 0`, `∂ᵧf(0) = 0` and
`∂ₓ²f(0) = 0`. -/
theorem _root_.Boussinesq.BoundaryBlowup.IsTangentiallyOdd.jets_zero {f : ℝ^2 → ℝ}
    (hodd : IsTangentiallyOdd f) (hf : ContDiff ℝ 2 f) :
    f 0 = 0 ∧ (∂[(1 : Fin 2)] f) 0 = 0 ∧ (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] f)) 0 = 0 := by
  have hpar : IsReflectionEigenfunctionOn upperHalfPlane 0 (-1) f := fun x hx ↦ by
    rw [hodd x (le_of_lt hx)]
    ring
  have hs : IsSmoothToBoundary 2 f := IsSmoothToBoundary.of_contDiff hf
  refine ⟨iteratedPartialDeriv_zero_eq_of_tendsto hf [] (by norm_num)
      (hs.tendsto_zero_of_parity [] (by norm_num) hpar (by norm_num)),
    iteratedPartialDeriv_zero_eq_of_tendsto hf [1] (by norm_num)
      (hs.tendsto_zero_of_parity [1] (by norm_num) hpar (by norm_num)),
    iteratedPartialDeriv_zero_eq_of_tendsto hf [0, 0] (by norm_num)
      (hs.tendsto_zero_of_parity [0, 0] (by norm_num) hpar (by norm_num))⟩

end WallPoint

/-! ### The jet equations at the wall point -/

/-- The wall point lies in the closure of the open upper half-plane. -/
theorem _root_.Euler.BoundaryBlowup.zero_mem_closure_upperHalfPlane :
    (0 : ℝ^2) ∈ closure upperHalfPlane := by
  rw [upperHalfPlane, closure_coordinateUpperHalfSpace]
  simp

namespace IsSupportedHistory

variable (h : S.IsSupportedHistory P D χ ν ν₂ δ)
include h

/-- **The trace equations at the wall point**: at the times of `(0, T₀)`,
`ω_x(0)' = (c_ω - c_l - s) ω_x(0) + θ_xx(0)` and `θ_xx(0)' = (c_θ - 2 c_l - 2 s) θ_xx(0)`, with
the total strain `s = u_x(0)`. -/
theorem hasDerivAt_traces {t : ℝ} (ht : t ∈ Ioo 0 S.horizon) :
    HasDerivAt (fun s ↦ (∂[(0 : Fin 2)] fun y ↦ S.sol.vorticity y s) 0)
        ((S.cω t - S.cl t - rescaledStrain (S.scale t) (fun q ↦ S.sol.streamFunction q t)) *
            (∂[(0 : Fin 2)] fun y ↦ S.sol.vorticity y t) 0 +
          (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t)) 0) t ∧
      HasDerivAt (fun s ↦ (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y s)) 0)
        ((S.cθ t - 2 * S.cl t -
            2 * rescaledStrain (S.scale t) (fun q ↦ S.sol.streamFunction q t)) *
          (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t)) 0) t := by
  obtain ⟨_, k, _, _, _, T, hA, hT⟩ := h.admissible
  obtain ⟨v, hv⟩ := hA.particleField
  have hJ : Ioo 0 S.horizon ⊆ lifeSpan T := Ioo_subset_Icc_self.trans (Icc_subset_lifeSpan hT)
  have htI : t ∈ Icc 0 S.horizon := Ioo_subset_Icc_self ht
  have htL : t ∈ lifeSpan T := hJ ht
  have hk := hA.order
  obtain ⟨hv0, hvb, hvc1, hvc2, -, -⟩ := hA.particleField_jets hv hT htI
  set σ := rescaledStrain (S.scale t) (fun q ↦ S.sol.streamFunction q t)
  have hv0' : ∀ i, v t 0 i = 0 := fun i ↦ by rw [hv0]; rfl
  have hv2 : ContDiff ℝ 2 (v t) := (hv.smooth _ hT).contDiff htI
  have hvi (i : Fin 2) : ContDiff ℝ 2 (fun y ↦ v t y i) :=
    (contDiff_piLp (p := (2 : ℝ≥0∞))).1 hv2 i
  have hω : ContDiff ℝ 3 (fun y ↦ S.sol.vorticity y t) :=
    ((hA.slices t htL).1.1).of_le (by exact_mod_cast (by omega))
  have hθ : ContDiff ℝ 4 (fun y ↦ S.sol.temperature y t) :=
    ((hA.slices t htL).2.1).of_le (by exact_mod_cast (by omega))
  have hθx0 : (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t) 0 = 0 :=
    (hA.symmetric t htL).2.partialDeriv_zero_eq_zero (by simp) (by simp)
      ((hθ.differentiable (by norm_num)) 0)
  have hc := hA.solution.scale_pos t htL
  obtain ⟨hκ0, hκx, -, -⟩ := wallCoefficient_smul_jets hc
  refine ⟨?_, ?_⟩
  · -- the vorticity trace
    have hj := IsSmoothFamilyOn.hasDerivAt_iteratedPartialDeriv [0] isOpen_Ioo
      isOpen_upperHalfPlane ((hA.isSmoothFamilyOn_vorticity.mono_set hJ).mono (by norm_num))
      ((hA.isSmoothFamilyOn_vorticityParticleTendency hT hv).mono (by norm_num))
      (fun s hs y hy ↦ h.hasDerivAt_vorticity hs hA hT hv hy) ht
      zero_mem_closure_upperHalfPlane
    refine (hj : HasDerivAt (fun s ↦ (∂[(0 : Fin 2)] fun y ↦ S.sol.vorticity y s) 0) _ t)
      |>.congr_deriv ?_
    change (∂[(0 : Fin 2)] (vorticityParticleTendency S v t)) 0 = _
    set ω' : ℝ^2 → ℝ := fun y ↦ S.sol.vorticity y t
    set θx : ℝ^2 → ℝ := ∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t
    set κ : ℝ^2 → ℝ := fun y ↦ wallCoefficient (S.scale t • y)
    have hfun : vorticityParticleTendency S v t = fun y ↦ S.cω t * ω' y + κ y * θx y -
        ((∂[(0 : Fin 2)] ω') y * v t y 0 + (∂[(1 : Fin 2)] ω') y * v t y 1) := by
      funext y
      rw [vorticityParticleTendency, fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two]
    have dω : Differentiable ℝ ω' := hω.differentiable (by norm_num)
    have dθx : Differentiable ℝ θx :=
      (hθ.partialDeriv (k := 3) 0 (by norm_num)).differentiable (by norm_num)
    have dκ : Differentiable ℝ κ :=
      (isForcingCoefficient_wallCoefficient.contDiff.differentiable (by simp)).comp
        (differentiable_id.const_smul (S.scale t))
    have dωi (i : Fin 2) : Differentiable ℝ (∂[i] ω') :=
      (hω.partialDeriv (k := 2) i (by norm_num)).differentiable (by norm_num)
    have dvi (i : Fin 2) : Differentiable ℝ (fun y ↦ v t y i) :=
      (hvi i).differentiable (by norm_num)
    rw [hfun, partialDeriv_sub (f := fun y ↦ S.cω t * ω' y + κ y * θx y)
        (g := fun y ↦ (∂[(0 : Fin 2)] ω') y * v t y 0 + (∂[(1 : Fin 2)] ω') y * v t y 1)
        (((dω 0).const_mul _).fun_add ((dκ 0).fun_mul (dθx 0)))
        (((dωi 0 0).fun_mul (dvi 0 0)).fun_add ((dωi 1 0).fun_mul (dvi 1 0))),
      partialDeriv_add (f := fun y ↦ S.cω t * ω' y) (g := fun y ↦ κ y * θx y)
        ((dω 0).const_mul _) ((dκ 0).fun_mul (dθx 0)),
      partialDeriv_add (f := fun y ↦ (∂[(0 : Fin 2)] ω') y * v t y 0)
        (g := fun y ↦ (∂[(1 : Fin 2)] ω') y * v t y 1)
        ((dωi 0 0).fun_mul (dvi 0 0)) ((dωi 1 0).fun_mul (dvi 1 0)),
      partialDeriv_mul (dκ 0) (dθx 0), partialDeriv_mul (dωi 0 0) (dvi 0 0),
      partialDeriv_mul (dωi 1 0) (dvi 1 0), partialDeriv_const_mul_fun]
    have hκ0' : κ 0 = 1 := hκ0
    have hκx' : (∂[(0 : Fin 2)] κ) 0 = 0 := hκx
    rw [hκ0', hκx', hθx0, hvb, hvc1, hv0' 0, hv0' 1]
    dsimp only
    ring
  · -- the temperature trace
    have hj := IsSmoothFamilyOn.hasDerivAt_iteratedPartialDeriv [0, 0] isOpen_Ioo
      isOpen_upperHalfPlane ((hA.isSmoothFamilyOn_temperature.mono_set hJ).mono (by norm_num))
      (hA.isSmoothFamilyOn_temperatureParticleTendency hT hv)
      (fun s hs y hy ↦ h.hasDerivAt_temperature hs hA hT hv hy) ht
      zero_mem_closure_upperHalfPlane
    refine (hj : HasDerivAt
      (fun s ↦ (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y s)) 0) _ t)
      |>.congr_deriv ?_
    change (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] (temperatureParticleTendency S v t))) 0 = _
    set θ' : ℝ^2 → ℝ := fun y ↦ S.sol.temperature y t
    have hfun : temperatureParticleTendency S v t = fun y ↦ S.cθ t * θ' y -
        ((∂[(0 : Fin 2)] θ') y * v t y 0 + (∂[(1 : Fin 2)] θ') y * v t y 1) := by
      funext y
      rw [temperatureParticleTendency, fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two]
    have cθ' : ContDiffAt ℝ 2 θ' 0 := (hθ.of_le (by norm_num)).contDiffAt
    have cθi (i : Fin 2) : ContDiffAt ℝ 2 (∂[i] θ') 0 :=
      (hθ.partialDeriv (k := 3) i (by norm_num)).contDiffAt.of_le (by norm_num)
    have cvi (i : Fin 2) : ContDiffAt ℝ 2 (fun y ↦ v t y i) 0 := (hvi i).contDiffAt
    rw [hfun, secondPartialDeriv_sub 0 0 (f := fun y ↦ S.cθ t * θ' y)
        (g := fun y ↦ (∂[(0 : Fin 2)] θ') y * v t y 0 + (∂[(1 : Fin 2)] θ') y * v t y 1)
        (contDiffAt_const.mul cθ') (((cθi 0).mul (cvi 0)).add ((cθi 1).mul (cvi 1))),
      secondPartialDeriv_add 0 0 (f := fun y ↦ (∂[(0 : Fin 2)] θ') y * v t y 0)
        (g := fun y ↦ (∂[(1 : Fin 2)] θ') y * v t y 1)
        ((cθi 0).mul (cvi 0)) ((cθi 1).mul (cvi 1)),
      secondPartialDeriv_mul_at 0 0 (cθi 0) (cvi 0), secondPartialDeriv_mul_at 0 0 (cθi 1) (cvi 1),
      partialDeriv_const_mul_fun, partialDeriv_const_mul_fun]
    rw [hθx0, hvb, hvc1, hvc2, hv0' 0, hv0' 1]
    ring

/-- **The traces keep the values of the profile** on the horizon of a supported history:
`ω_x(t, 0) = ω̄_x(0)` and `θ_xx(t, 0) = θ̄_xx(0)`. Their equations vanish by the normalization
(6.69), and at time zero the finite energy of the perturbation gives the values of the profile
(`jets_eq_of_modifiedEnergy_lt_top`). -/
theorem traces_eq (hP : P.Spec) (hν : 0 < ν) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    (∂[(0 : Fin 2)] fun y ↦ S.sol.vorticity y t) 0 = xDerivAtOrigin P.vorticity ∧
      (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t)) 0 =
        xxDerivAtOrigin P.temperature := by
  obtain ⟨_, k, _, _, _, T, hA, hT⟩ := h.admissible
  have hsub := Icc_subset_lifeSpan hT
  have hk := hA.order
  have hθ2 : ∀ s ∈ Icc 0 S.horizon, ContDiff ℝ 2 (fun y ↦ S.sol.temperature y s) := fun s hs ↦
    ((hA.slices s (hsub hs)).2.1).of_le (by exact_mod_cast (by omega))
  have hxx : ∀ s ∈ Icc 0 S.horizon, xxDerivAtOrigin (fun y ↦ S.sol.temperature y s) =
      (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y s)) 0 := fun s hs ↦
    originLimit_eq_of_tendsto
      (Boussinesq.tendsto_iteratedPartialDeriv_of_contDiff (hθ2 s hs) [0, 0] (by norm_num))
  -- the derivatives vanish by the normalization
  have hd : ∀ s ∈ Ioo 0 S.horizon,
      HasDerivAt (fun s ↦ (∂[(0 : Fin 2)] fun y ↦ S.sol.vorticity y s) 0) 0 s ∧
      HasDerivAt (fun s ↦ (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y s)) 0)
        0 s := by
    intro s hs
    have hsI := Ioo_subset_Icc_self hs
    obtain ⟨h1, h2⟩ := h.hasDerivAt_traces hs
    obtain ⟨hne, hcl, hcω, hcθ⟩ := hA.solution.normalization s (hsub hsI)
    rw [hxx s hsI] at hcl
    have hσ : rescaledStrain (S.scale s) (fun q ↦ S.sol.streamFunction q s) =
        (∂[(0 : Fin 2)] (fun x ↦ rescaledVelocity (S.scale s)
          (fun q ↦ S.sol.streamFunction q s) x 0)) 0 := rfl
    refine ⟨h1.congr_deriv ?_, h2.congr_deriv ?_⟩
    · rw [hcω, hσ, hcl]
      field_simp
      ring
    · rw [hcθ, hcω, hσ]
      ring
  have hω := hA.isSmoothFamilyOn_vorticity
  have hθ := hA.isSmoothFamilyOn_temperature
  have hc1 := IsSmoothFamilyOn.continuousOn_iteratedPartialDeriv_apply [0]
    ((hω.mono_set hsub).mono (by norm_num)) (0 : ℝ^2)
  have hc2 := IsSmoothFamilyOn.continuousOn_iteratedPartialDeriv_apply [0, 0]
    ((hθ.mono_set hsub).mono (by norm_num)) (0 : ℝ^2)
  have e1 := PDE.Analysis.Evolution.eqOn_const_of_hasDerivAt_zero hc1 fun s hs ↦ (hd s hs).1
  have e2 := PDE.Analysis.Evolution.eqOn_const_of_hasDerivAt_zero hc2 fun s hs ↦ (hd s hs).2
  -- the values at time zero
  have h0 : (0 : ℝ) ∈ Icc 0 S.horizon := ⟨le_rfl, h.horizon_nonneg⟩
  have hE : modifiedEnergy ν (S.perturbation P χ ν 0) < ⊤ :=
    hA.energy_lt.trans ENNReal.ofReal_lt_top
  obtain ⟨j1, j2⟩ := jets_eq_of_modifiedEnergy_lt_top hP hA.cutoff hν
    (((hA.slices 0 (hsub h0)).1.1).of_le (by exact_mod_cast (by omega)))
    (((hA.slices 0 (hsub h0)).2.1).of_le (by exact_mod_cast (by omega))) hE
  rw [hxx 0 h0] at j2
  exact ⟨(e1 t ht).trans j1, (e2 t ht).trans j2⟩

/-- **The equation of `ω_xy` at the wall point**: at the times of `(0, T₀)`,
`ω_xy(0)' = (c_ω - 2 c_l) ω_xy(0) + θ_xyx(0) + 4 C_l θ_xx(0) - ω_x(0)²`. The scalar `ω_xy(0)` of
the energy obeys this ordinary differential equation; the term `4 C_l θ_xx(0)` is the one that
the cylinder adds. Proof: the time derivative of the jet is the jet of the tendency
`c_ω ω + r⁻⁴ θ_x - v·∇ω` written with the particle field `v`; the Leibniz rule at the wall point
with the jets of `v`, of `r⁻⁴` and the symmetry of `ω` and `θ` gives the formula. -/
theorem hasDerivAt_vorticityXY {t : ℝ} (ht : t ∈ Ioo 0 S.horizon) :
    HasDerivAt (fun s ↦ (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ S.sol.vorticity y s)) 0)
      ((S.cω t - 2 * S.cl t) * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ S.sol.vorticity y t)) 0 +
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t))) 0 +
        4 * S.scale t * (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t)) 0 -
        (∂[(0 : Fin 2)] fun y ↦ S.sol.vorticity y t) 0 ^ 2) t := by
  obtain ⟨_, k, _, _, _, T, hA, hT⟩ := h.admissible
  obtain ⟨v, hv⟩ := hA.particleField
  have hJ : Ioo 0 S.horizon ⊆ lifeSpan T := Ioo_subset_Icc_self.trans (Icc_subset_lifeSpan hT)
  have htI : t ∈ Icc 0 S.horizon := Ioo_subset_Icc_self ht
  have htL : t ∈ lifeSpan T := hJ ht
  have hk := hA.order
  -- the jets of the particle field at the wall point
  obtain ⟨hv0, hvb, hvc1, -, hvd, hve⟩ := hA.particleField_jets hv hT htI
  have hv0' : ∀ i, v t 0 i = 0 := fun i ↦ by rw [hv0]; rfl
  have hv2 : ContDiff ℝ 2 (v t) := (hv.smooth _ hT).contDiff htI
  have hvi (i : Fin 2) : ContDiff ℝ 2 (fun y ↦ v t y i) :=
    (contDiff_piLp (p := (2 : ℝ≥0∞))).1 hv2 i
  have hω : ContDiff ℝ 3 (fun y ↦ S.sol.vorticity y t) :=
    ((hA.slices t htL).1.1).of_le (by exact_mod_cast (by omega))
  have hθ : ContDiff ℝ 4 (fun y ↦ S.sol.temperature y t) :=
    ((hA.slices t htL).2.1).of_le (by exact_mod_cast (by omega))
  -- the symmetry: `θ_x(0) = 0` since `θ` is even, `ω_y(0) = ω_xx(0) = 0` since `ω` is odd
  have hθx0 : (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t) 0 = 0 :=
    (hA.symmetric t htL).2.partialDeriv_zero_eq_zero (by simp) (by simp)
      ((hθ.differentiable (by norm_num)) 0)
  obtain ⟨-, hωy, hωxx⟩ :=
    IsTangentiallyOdd.jets_zero (hA.symmetric t htL).1 (hω.of_le (by norm_num))
  have hc := hA.solution.scale_pos t htL
  -- the jets of the coefficient `r⁻⁴` at the wall point: `1`, `0`, `4 C_l`, `0`
  obtain ⟨hκ0, hκx, hκy, hκxy⟩ := wallCoefficient_smul_jets hc
  -- the time derivative of the jet is the jet of the tendency along the particle field
  have hj := IsSmoothFamilyOn.hasDerivAt_iteratedPartialDeriv [0, 1] isOpen_Ioo
    isOpen_upperHalfPlane ((hA.isSmoothFamilyOn_vorticity.mono_set hJ).mono (by norm_num))
    (hA.isSmoothFamilyOn_vorticityParticleTendency hT hv)
    (fun s hs y hy ↦ h.hasDerivAt_vorticity hs hA hT hv hy) ht
    zero_mem_closure_upperHalfPlane
  refine (hj : HasDerivAt
    (fun s ↦ (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ S.sol.vorticity y s)) 0) _ t)
    |>.congr_deriv ?_
  change (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (vorticityParticleTendency S v t))) 0 = _
  set ω' : ℝ^2 → ℝ := fun y ↦ S.sol.vorticity y t
  set θx : ℝ^2 → ℝ := ∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t
  set κ : ℝ^2 → ℝ := fun y ↦ wallCoefficient (S.scale t • y)
  -- the tendency in coordinates: `c_ω ω + r⁻⁴ θ_x - (ω_x v₀ + ω_y v₁)`
  have hfun : vorticityParticleTendency S v t = fun y ↦ S.cω t * ω' y + κ y * θx y -
      ((∂[(0 : Fin 2)] ω') y * v t y 0 + (∂[(1 : Fin 2)] ω') y * v t y 1) := by
    funext y
    rw [vorticityParticleTendency, fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two]
  have cω' : ContDiffAt ℝ 2 ω' 0 := (hω.of_le (by norm_num)).contDiffAt
  have cθx : ContDiffAt ℝ 2 θx 0 :=
    (hθ.partialDeriv (k := 3) 0 (by norm_num)).contDiffAt.of_le (by norm_num)
  have cκ : ContDiffAt ℝ 2 κ 0 :=
    ((hA.isSmoothFamilyOn_wallCoefficient hT 2).contDiff htI).contDiffAt
  have cωi (i : Fin 2) : ContDiffAt ℝ 2 (∂[i] ω') 0 :=
    (hω.partialDeriv (k := 2) i (by norm_num)).contDiffAt
  have cvi (i : Fin 2) : ContDiffAt ℝ 2 (fun y ↦ v t y i) 0 := (hvi i).contDiffAt
  -- the mixed derivative of each term at the wall point, by the Leibniz rule for the products
  rw [hfun, secondPartialDeriv_sub 0 1 (f := fun y ↦ S.cω t * ω' y + κ y * θx y)
      (g := fun y ↦ (∂[(0 : Fin 2)] ω') y * v t y 0 + (∂[(1 : Fin 2)] ω') y * v t y 1)
      ((contDiffAt_const.mul cω').add (cκ.mul cθx))
      (((cωi 0).mul (cvi 0)).add ((cωi 1).mul (cvi 1))),
    secondPartialDeriv_add 0 1 (f := fun y ↦ S.cω t * ω' y) (g := fun y ↦ κ y * θx y)
      (contDiffAt_const.mul cω') (cκ.mul cθx),
    secondPartialDeriv_add 0 1 (f := fun y ↦ (∂[(0 : Fin 2)] ω') y * v t y 0)
      (g := fun y ↦ (∂[(1 : Fin 2)] ω') y * v t y 1)
      ((cωi 0).mul (cvi 0)) ((cωi 1).mul (cvi 1)),
    secondPartialDeriv_mul_at 0 1 cκ cθx, secondPartialDeriv_mul_at 0 1 (cωi 0) (cvi 0),
    secondPartialDeriv_mul_at 0 1 (cωi 1) (cvi 1), partialDeriv_const_mul_fun,
    partialDeriv_const_mul_fun]
  have hκ0' : κ 0 = 1 := hκ0
  have hκx' : (∂[(0 : Fin 2)] κ) 0 = 0 := hκx
  have hκy' : (∂[(1 : Fin 2)] κ) 0 = 4 * S.scale t := hκy
  have hκxy' : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] κ)) 0 = 0 := hκxy
  have hcomm : (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] ω')) 0 = (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ω')) 0 :=
    partialDeriv_partialDeriv_comm 1 0 (hω.of_le (by norm_num)) 0
  -- insert the jets of `r⁻⁴` and of the particle field and the vanishing jets of `ω` and `θ`
  rw [hκ0', hκx', hκy', hκxy', hθx0, hvb, hvc1, hvd, hve, hv0' 0, hv0' 1, hcomm, hωy, hωxx]
  dsimp only
  ring

end IsSupportedHistory

/-! ### The third jet of the temperature, on the axis -/

/-- The line `y ↦ (0, y)` composed with a smooth family is a smooth family. -/
theorem _root_.PDE.Analysis.IsSmoothFamilyOn.comp_single_one {m : ℕ} {F : ℝ → ℝ^2 → ℝ}
    {I : Set ℝ} (hF : IsSmoothFamilyOn m F I) :
    IsSmoothFamilyOn m (fun s (y : ℝ) ↦ F s (EuclideanSpace.single (1 : Fin 2) y)) I := by
  have hL : ContDiff ℝ m (fun y : ℝ ↦ EuclideanSpace.single (1 : Fin 2) y) := by
    rw [show (fun y : ℝ ↦ EuclideanSpace.single (1 : Fin 2) y) =
      fun y : ℝ ↦ y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from funext single_one_eq_smul]
    exact contDiff_id.smul contDiff_const
  exact hF.comp (isSmoothFamilyOn_const hL)

namespace IsBootstrapHistory

variable (h : S.IsBootstrapHistory P D χ ν ν₂ δ)
include h

/-- **The equation of `θ_xyx` at the wall point** along a bootstrap history: at the times of
`(0, T₀)`, `θ_xyx(0)' = (c_θ - 3 c_l - s) θ_xyx(0) - 2 ω_x(0) θ_xx(0)` with the total strain
`s = u_x(0)`. On the axis segment `0 < y < ν/2` the vertical temperature gradient vanishes
(`partialDeriv_temperature_eq_zero_of_axis`), so `H(t, y) = θ_xx(t, 0, y)` solves
`H_t = (c_θ - 2 ∂ₓv₀) H - v₁ H_y` there with the particle field `v`; its derivative in `y` at `0`
is the equation, with `∂ᵧ∂ₓv₀(0) = ω_x(0)`, `∂ₓv₀(0) = c_l + s`, `∂ᵧv₁(0) = c_l - s` and
`v(0) = 0`. -/
theorem hasDerivAt_temperatureXYX (hν : 0 < ν) {t : ℝ} (ht : t ∈ Ioo 0 S.horizon) :
    HasDerivAt
      (fun s ↦ (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y s))) 0)
      ((S.cθ t - 3 * S.cl t - rescaledStrain (S.scale t) (fun q ↦ S.sol.streamFunction q t)) *
          (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t))) 0 -
        2 * (∂[(0 : Fin 2)] fun y ↦ S.sol.vorticity y t) 0 *
          (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t)) 0) t := by
  obtain ⟨_, k, _, _, _, T, hA, hT⟩ := h.admissible
  obtain ⟨v, hv⟩ := hA.particleField
  have hJ : Ioo 0 S.horizon ⊆ lifeSpan T := Ioo_subset_Icc_self.trans (Icc_subset_lifeSpan hT)
  have hsub := Icc_subset_lifeSpan hT
  have hk := hA.order
  have hθfam := hA.isSmoothFamilyOn_temperature
  have hθ : ∀ s ∈ Icc 0 S.horizon, ContDiff ℝ 4 (fun y ↦ S.sol.temperature y s) := fun s hs ↦
    ((hA.slices s (hsub hs)).2.1).of_le (by exact_mod_cast (by omega))
  have hv2 : ∀ s ∈ Icc 0 S.horizon, ContDiff ℝ 2 (v s) := fun s hs ↦
    (hv.smooth _ hT).contDiff hs
  have hvi : ∀ s ∈ Icc 0 S.horizon, ∀ i : Fin 2, ContDiff ℝ 2 (fun y ↦ v s y i) :=
    fun s hs i ↦ (contDiff_piLp (p := (2 : ℝ≥0∞))).1 (hv2 s hs) i
  -- the two-dimensional jet equation on the closed upper half-plane
  have h2D : ∀ s ∈ Ioo 0 S.horizon, ∀ x ∈ closure upperHalfPlane, HasDerivAt
      (fun r ↦ (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y r)) x)
      ((∂[(0 : Fin 2)] (∂[(0 : Fin 2)] (temperatureParticleTendency S v s))) x) s :=
    fun s hs x hx ↦ IsSmoothFamilyOn.hasDerivAt_iteratedPartialDeriv [0, 0] isOpen_Ioo
      isOpen_upperHalfPlane ((hθfam.mono_set hJ).mono (by norm_num))
      (hA.isSmoothFamilyOn_temperatureParticleTendency hT hv)
      (fun s hs y hy ↦ h.toIsSupportedHistory.hasDerivAt_temperature hs hA hT hv hy) hs hx
  -- the one-dimensional unknown and tendency on the axis
  set F₁ : ℝ → ℝ → ℝ := fun s y ↦
    (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun z ↦ S.sol.temperature z s))
      (EuclideanSpace.single 1 y) with hF₁
  set G₁ : ℝ → ℝ → ℝ := fun s y ↦
    (S.cθ s - 2 * (∂[(0 : Fin 2)] fun z ↦ v s z 0) (EuclideanSpace.single 1 y)) * F₁ s y -
      v s (EuclideanSpace.single 1 y) 1 *
        (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun z ↦ S.sol.temperature z s)))
          (EuclideanSpace.single 1 y) with hG₁
  -- the equation on the axis segment
  have hax : ∀ s ∈ Ioo 0 S.horizon, ∀ y ∈ Ioo (0 : ℝ) (ν / 2),
      HasDerivAt (fun r ↦ F₁ r y) (G₁ s y) s := by
    intro s hs y hy
    have hsI := Ioo_subset_Icc_self hs
    have hsL := hsub hsI
    set p : ℝ^2 := EuclideanSpace.single (1 : Fin 2) y with hp
    have hp0 : p 0 = 0 := by simp [hp]
    have hp1 : p 1 = y := by simp [hp]
    have hpU : p ∈ upperHalfPlane := show 0 < p 1 by rw [hp1]; exact hy.1
    refine (h2D s hs p (subset_closure hpU)).congr_deriv ?_
    set θ' : ℝ^2 → ℝ := fun z ↦ S.sol.temperature z s
    have hfun : temperatureParticleTendency S v s = fun z ↦ S.cθ s * θ' z -
        ((∂[(0 : Fin 2)] θ') z * v s z 0 + (∂[(1 : Fin 2)] θ') z * v s z 1) := by
      funext z
      rw [temperatureParticleTendency, fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two]
    have cθ' : ContDiffAt ℝ 2 θ' p := ((hθ s hsI).of_le (by norm_num)).contDiffAt
    have cθi (i : Fin 2) : ContDiffAt ℝ 2 (∂[i] θ') p :=
      ((hθ s hsI).partialDeriv (k := 3) i (by norm_num)).contDiffAt.of_le (by norm_num)
    have cvi (i : Fin 2) : ContDiffAt ℝ 2 (fun z ↦ v s z i) p := (hvi s hsI i).contDiffAt
    rw [hfun, secondPartialDeriv_sub 0 0 (f := fun z ↦ S.cθ s * θ' z)
        (g := fun z ↦ (∂[(0 : Fin 2)] θ') z * v s z 0 + (∂[(1 : Fin 2)] θ') z * v s z 1)
        (contDiffAt_const.mul cθ') (((cθi 0).mul (cvi 0)).add ((cθi 1).mul (cvi 1))),
      secondPartialDeriv_add 0 0 (f := fun z ↦ (∂[(0 : Fin 2)] θ') z * v s z 0)
        (g := fun z ↦ (∂[(1 : Fin 2)] θ') z * v s z 1)
        ((cθi 0).mul (cvi 0)) ((cθi 1).mul (cvi 1)),
      secondPartialDeriv_mul_at 0 0 (cθi 0) (cvi 0), secondPartialDeriv_mul_at 0 0 (cθi 1) (cvi 1),
      partialDeriv_const_mul_fun, partialDeriv_const_mul_fun]
    -- the values on the axis
    have hθd : Differentiable ℝ θ' := (hθ s hsI).differentiable (by norm_num)
    have hθx : (∂[(0 : Fin 2)] θ') p = 0 :=
      (hA.symmetric s hsL).2.partialDeriv_zero_eq_zero hp0 (le_of_lt hpU) (hθd p)
    have hθy : (∂[(1 : Fin 2)] θ') p = 0 :=
      h.partialDeriv_temperature_eq_zero_of_axis hsI hp0 (le_of_lt hpU) (by rw [hp1]; exact hy.2)
    have hv0 : v s p 0 = 0 := hv.tangent_axis s hsL p (le_of_lt hpU) hp0
    -- `∂ₓθ_y = ∂ᵧθ_x = 0` on the axis, where `θ_x` vanishes
    have hθxy : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] θ')) p = 0 := by
      have hθ2 : ContDiff ℝ 2 θ' := (hθ s hsI).of_le (by norm_num)
      rw [← partialDeriv_partialDeriv_comm 1 0 hθ2 p]
      have hline : HasDerivAt (fun y ↦ (∂[(0 : Fin 2)] θ') (EuclideanSpace.single 1 y))
          ((∂[(1 : Fin 2)] (∂[(0 : Fin 2)] θ')) p) y :=
        hasDerivAt_comp_single_one (((hθ2.partialDeriv (k := 1) 0 (by norm_num)).differentiable
          (by norm_num)) p)
      have hzero : (fun y' ↦ (∂[(0 : Fin 2)] θ') (EuclideanSpace.single 1 y')) =ᶠ[𝓝 y]
          fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds hy.1] with y' hy'
        exact (hA.symmetric s hsL).2.partialDeriv_zero_eq_zero (by simp) (by simpa using hy'.le)
          (hθd _)
      exact hline.unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hzero)
    -- `∂ₓ²θ_y = ∂ᵧθ_xx`
    have hcomm3 : (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] θ'))) p =
        (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] θ'))) p := by
      have hθ3 : ContDiff ℝ 3 θ' := (hθ s hsI).of_le (by norm_num)
      have e1 : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] θ')) = ∂[(1 : Fin 2)] (∂[(0 : Fin 2)] θ') := by
        funext z
        exact partialDeriv_partialDeriv_comm 0 1 (hθ3.of_le (by norm_num)) z
      rw [e1]
      exact partialDeriv_partialDeriv_comm 0 1
        (hθ3.partialDeriv (k := 2) 0 (by norm_num)) p
    rw [hθx, hθy, hθxy, hv0, hcomm3]
    simp only [hG₁, hF₁]
    ring
  -- the one-dimensional families
  have hF₁s : IsSmoothFamilyOn 2 F₁ (Ioo 0 S.horizon) :=
    ((hθfam.mono_set hJ).iteratedPartialDeriv (m := 2) [0, 0]).comp_single_one
  have hD : IsSmoothFamilyOn 1 (fun s z ↦ (∂[(1 : Fin 2)] (∂[(0 : Fin 2)]
      (∂[(0 : Fin 2)] fun z ↦ S.sol.temperature z s))) z) (Ioo 0 S.horizon) :=
    ((hθfam.mono_set hJ).iteratedPartialDeriv (m := 1) [1, 0, 0]).congr fun _ _ ↦ rfl
  have hV : IsSmoothFamilyOn 2 v (Ioo 0 S.horizon) := (hv.smooth _ hT).mono_set Ioo_subset_Icc_self
  have hV0 : IsSmoothFamilyOn 1 (fun s z ↦ (∂[(0 : Fin 2)] fun z ↦ v s z 0) z)
      (Ioo 0 S.horizon) :=
    ((hV.clm_comp (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ)).iteratedPartialDeriv
      (m := 1) [0]).congr fun _ _ ↦ rfl
  have hV1 : IsSmoothFamilyOn 1 (fun s z ↦ v s z 1) (Ioo 0 S.horizon) :=
    ((hV.clm_comp (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ)).mono (by norm_num)).congr
      fun _ _ ↦ rfl
  have hcθ := (hA.continuousOn_rates hT hv).1.mono (Ioo_subset_Icc_self (a := 0))
  have hG₁s : IsSmoothFamilyOn 1 G₁ (Ioo 0 S.horizon) := by
    have hA1 : IsSmoothFamilyOn 1 (fun s (y : ℝ) ↦ S.cθ s -
        2 * (∂[(0 : Fin 2)] fun z ↦ v s z 0) (EuclideanSpace.single 1 y)) (Ioo 0 S.horizon) :=
      (isSmoothFamilyOn_of_continuousOn hcθ).sub (hV0.comp_single_one.const_smul 2) |>.congr
        fun _ _ ↦ by funext y; simp [smul_eq_mul]
    refine ((hA1.bilinear (ContinuousLinearMap.mul ℝ ℝ) (hF₁s.mono (by norm_num))).sub
      (hV1.comp_single_one.bilinear (ContinuousLinearMap.mul ℝ ℝ) hD.comp_single_one)).congr
      fun _ _ ↦ ?_
    funext y
    simp only [hG₁, ContinuousLinearMap.mul_apply']
  -- the equation of the derivative in `y` at `0`
  have hU : IsOpen (Ioo (0 : ℝ) (ν / 2)) := isOpen_Ioo
  have h1 : ∀ s ∈ Ioo 0 S.horizon, ∀ y ∈ Ioo (0 : ℝ) (ν / 2),
      HasDerivAt (fun r ↦ fderiv ℝ (F₁ r) y) (fderiv ℝ (G₁ s) y) s :=
    fun s hs y hy ↦ IsSmoothFamilyOn.hasDerivAt_fderiv isOpen_Ioo hU
      (fun r hr ↦ (hF₁s.contDiff hr).differentiable (by norm_num)) hG₁s hax hs hy
  have hν0 : 0 < ν / 2 := half_pos hν
  have h0cl : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) (ν / 2)) := by
    rw [closure_Ioo hν0.ne]
    exact left_mem_Icc.2 hν0.le
  have hG₁d := (isSmoothFamilyOn_succ_iff.mp hG₁s).2.2
  have h2 := IsSmoothFamilyOn.hasDerivAt_of_mem_closure isOpen_Ioo
    (F := fun r y ↦ fderiv ℝ (F₁ r) y)
    (fun r hr ↦ (hF₁s.contDiff hr).continuous_fderiv (by norm_num)) hG₁d h1 ht h0cl
  have h3 := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp_hasDerivAt t h2
  simp only [Function.comp_def, ContinuousLinearMap.apply_apply,
    fderiv_apply_one_eq_deriv] at h3
  -- the unknown: `∂ᵧθ_xx(0) = θ_xyx(0)`
  have hsym : ∀ r ∈ Icc 0 S.horizon,
      (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y r))) 0 =
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y r))) 0 :=
    fun r hr ↦ partialDeriv_partialDeriv_comm 1 0
      ((hθ r hr).partialDeriv (k := 3) 0 (by norm_num) |>.of_le (by norm_num)) 0
  have hs0 : EuclideanSpace.single (1 : Fin 2) (0 : ℝ) = 0 := by
    ext i
    fin_cases i <;> simp
  have hFd : ∀ r ∈ Ioo 0 S.horizon, deriv (F₁ r) 0 =
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y r))) 0 := by
    intro r hr
    have hr' := Ioo_subset_Icc_self hr
    have hd := hasDerivAt_comp_single_one (y := 0)
      ((((hθ r hr').partialDeriv (k := 3) 0 (by norm_num)).partialDeriv (k := 2) 0
        (by norm_num)).differentiable (by norm_num) _)
    rw [hs0] at hd
    rw [hd.deriv, hsym r hr']
  have hev : (fun r ↦ deriv (F₁ r) 0) =ᶠ[𝓝 t] fun r ↦
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y r))) 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact hFd r hr
  refine (h3.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  -- the derivative in `y` of the tendency at `0`
  have htI := Ioo_subset_Icc_self ht
  obtain ⟨hv0, hvb, -, -, hvd, hve⟩ := hA.particleField_jets hv hT htI
  have hv2t := hv2 t htI
  have hvit := hvi t htI
  set d : ℝ → ℝ := fun y ↦ (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] (∂[(0 : Fin 2)]
    fun z ↦ S.sol.temperature z t))) (EuclideanSpace.single 1 y)
  have hθ4 := hθ t htI
  have hd0 : HasDerivAt (F₁ t) (d 0) 0 := by
    have := hasDerivAt_comp_single_one (y := 0)
      (((hθ4.partialDeriv (k := 3) 0 (by norm_num)).partialDeriv (k := 2) 0
        (by norm_num)).differentiable (by norm_num) (EuclideanSpace.single 1 0))
    exact this
  have hdd : DifferentiableAt ℝ d 0 :=
    (hasDerivAt_comp_single_one (y := 0) ((((hθ4.partialDeriv (k := 3) 0
      (by norm_num)).partialDeriv (k := 2) 0 (by norm_num)).partialDeriv (k := 1) 1
        (by norm_num)).differentiable (by norm_num) _)).differentiableAt
  have ha : HasDerivAt (fun y ↦ (∂[(0 : Fin 2)] fun z ↦ v t z 0) (EuclideanSpace.single 1 y))
      ((∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun z ↦ v t z 0)) (EuclideanSpace.single 1 0)) 0 :=
    hasDerivAt_comp_single_one (((hvit 0).partialDeriv (k := 1) 0 (by norm_num)).differentiable
      (by norm_num) _)
  have hw : HasDerivAt (fun y ↦ v t (EuclideanSpace.single 1 y) 1)
      ((∂[(1 : Fin 2)] fun z ↦ v t z 1) (EuclideanSpace.single 1 0)) 0 :=
    hasDerivAt_comp_single_one (((hvit 1).differentiable (by norm_num)) _)
  have hG : HasDerivAt (G₁ t)
      ((-(2 * (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun z ↦ v t z 0)) (EuclideanSpace.single 1 0))) *
          F₁ t 0 + (S.cθ t - 2 * (∂[(0 : Fin 2)] fun z ↦ v t z 0) (EuclideanSpace.single 1 0)) *
          d 0 -
        ((∂[(1 : Fin 2)] fun z ↦ v t z 1) (EuclideanSpace.single 1 0) * d 0 +
          v t (EuclideanSpace.single 1 0) 1 * deriv d 0)) 0 :=
    (((ha.const_mul 2).const_sub (S.cθ t)).mul hd0).sub (hw.mul hdd.hasDerivAt)
  rw [hG.deriv, hs0]
  have hcommv : (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun z ↦ v t z 0)) 0 =
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun z ↦ v t z 0)) 0 :=
    partialDeriv_partialDeriv_comm 1 0 (hvit 0) 0
  have hv01 : v t 0 1 = 0 := by rw [hv0]; rfl
  have hd00 : d 0 =
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t))) 0 := by
    simp only [d, hs0]
    exact hsym t htI
  have hF0 : F₁ t 0 = (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t)) 0 := by
    simp only [hF₁, hs0]
  rw [hcommv, hve, hvb, hvd, hv01, hd00, hF0]
  ring

end IsBootstrapHistory

end SplitHistory

end Euler.BoundaryBlowup
