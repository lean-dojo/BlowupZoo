/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FarFieldBounds
public import EulerBlowup.Boundary.Stability.FiniteRankVorticity
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The sublinear growth of the total velocity

## Motivation

The support of the rescaled solution must stay small against the scale, and the flow must
point outward on the circle `|x| = ν/2`. Both follow if the velocity grows more slowly than
`|x|`. Does the total velocity of the rescaled Euler solution grow sublinearly under the
bootstrap assumptions, with constants chosen before `ν`? (steps 4 and 5 of the Euler outline,
Part I (6.115) and Section 6.5; question `bb-steps`)

## The idea

Chen and Hou, Part I, (6.115): under the bootstrap assumptions the total velocity `u + ū` of
the rescaled solution grows sublinearly, which gives both the control of the support and the
improvement of Assumption 2. Here the bound comes from the velocity estimate (6.61b) for the
total vorticity in the weighted class (`exists_abs_velocity_le`):
`|u_tot(x)| ≤ C |x| ⟨x⟩^{-1/32}` inside `R₄ = (4⁴ C_l)⁻¹`, so on the disc `|x| < 2·4⁻⁵/C_l` of
the support control `|u_tot(x)| ≤ A (1 + |x|)^{31/32}`, on the open half-plane and, by
continuity of `u_tot`, on the wall.

The estimate does not use Assumption 2: it is stated for supported histories
(`SplitHistory.IsSupportedHistory`) with the bootstrap assumption `E_{4,m} < E_*` on `[0, T₀]`
and (6.91) on `[0, T₀)`. At `T₀ = 0` these premises are those of the data, so the persistence
argument can use the estimate to prove Assumption 2.

## Main results

* `exists_velocityGrowth`: **(6.115)** with the exponent `δ_u = 1/32`: there are `A ≥ 0` and
  `ν₁' ≥ ν₁` with `VelocityGrowth P D χ ν₂ ν₁' A (1/32)`, from `P.Spec`, the bundle
  `Certificates P D B` and the hypothesis `ModeVorticityCertificates D bV` on the vorticity of
  the modes (all profiles, data and budgets with these hypotheses, all `χ`, `ν₂`, `ν₁ ≥ 1`).
* `SplitHistory.HasVelocityGrowth` (definition): the bound at one time.
* `VelocityGrowth` (definition): the bound at the horizon of every supported history, with the
  constants chosen before `ν`; `VelocityGrowth.mono`: the bound for a larger threshold.
* `continuousAt_rescaledVelocity`: the rescaled velocity of a `C²` stream function is
  continuous where the radius `r = 1 - C_l y` does not vanish.

## Relations

The velocity estimate `exists_abs_velocity_le` is in `FarFieldBounds.lean`. Its hypothesis, the
weighted bound of the vorticity of `Ŵ₂`, is `finiteRankVorticityBound_of_certificates`
(`FiniteRankVorticity.lean`).

`exists_closing_of_certificates` (`Closing.lean`) uses `exists_velocityGrowth`, and
`forall_isSupportSmall_and_isOutgoing` (`Persistence.lean`) takes `VelocityGrowth` as a
hypothesis: the growth bound gives the control of the support and Assumption 2.

## What stays open

Nothing in this module beyond its hypotheses: `P.Spec`, the bundle and
`ModeVorticityCertificates D bV`. The constants `A` and `ν₁'` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.61b), (6.115) and Section 6.5.
-/

@[expose] public noncomputable section

open PDE (contDiff_partialDeriv_of_succ)

open EuclideanSpace (abs_apply_le_norm norm_le_abs_add_abs_fin_two)
open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-- The growth bound (6.115) at time `t` on the disc of the support control. -/
def SplitHistory.HasVelocityGrowth (S : SplitHistory) (A δu t : ℝ) : Prop :=
  ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ < 2 / 4 ^ 5 / S.scale t →
    ‖S.velocity t x‖ ≤ A * (1 + ‖x‖) ^ (1 - δu)

/-- **The sublinear growth (6.115) of the total velocity** for the profile `P`, the finite-rank
data `D`, the cutoff `χ` and the radius `ν₂` of Assumption 1, with the threshold `ν₁`, the growth
constant `A` and the exponent `δ_u` chosen before `ν`: for every `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and supported
history with `E_{4,m} < E_*` on `[0, T₀]` and (6.91) on `[0, T₀)`, the bound holds at the
horizon. -/
def VelocityGrowth (P : FrozenProfile) (D : FiniteRankData) (χ : ℝ → ℝ) (ν₂ ν₁ A δu : ℝ) :
    Prop :=
  ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory, S.IsSupportedHistory P D χ ν ν₂ δ →
    runningMax (S.energy P χ ν) S.horizon < ENNReal.ofReal energyThreshold →
    (∀ s ∈ Ico 0 S.horizon, ∀ k, |S.nonlinearCoefficient P χ ν k s| < nonlinearModeBound k) →
    S.HasVelocityGrowth A δu S.horizon

/-- The growth bound for a larger threshold. -/
theorem VelocityGrowth.mono {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ}
    {ν₂ ν₁ ν₁' A δu : ℝ} (h : VelocityGrowth P D χ ν₂ ν₁ A δu) (hν₁ : 0 < ν₁)
    (hle : ν₁ ≤ ν₁') : VelocityGrowth P D χ ν₂ ν₁' A δu :=
  fun ν hν δ hδ ↦ h ν (hle.trans hν) δ (hδ.trans (inv_anti₀ hν₁ hle))

/-- The rescaled velocity of a `C²` stream function is continuous where the radius
`r = 1 - C_l y` does not vanish. -/
theorem continuousAt_rescaledVelocity {c : ℝ} {φ : ℝ^2 → ℝ} (hφ : ContDiff ℝ 2 φ) {x : ℝ^2}
    (hx : radius c x ≠ 0) : ContinuousAt (rescaledVelocity c φ) x := by
  have hd : ∀ i : Fin 2, Continuous fun y ↦ (∂[i] φ) y := fun i ↦
    (contDiff_partialDeriv_of_succ (m := 1) (i := i) hφ).continuous
  have hr : ContinuousAt (fun y : ℝ^2 ↦ c / radius c y) x := by
    refine continuousAt_const.div ?_ hx
    unfold radius
    fun_prop
  have hv : ContinuousAt (fun y : ℝ^2 ↦ ![-(∂[(1 : Fin 2)] φ) y + c / radius c y * φ y,
      (∂[(0 : Fin 2)] φ) y]) x := by
    refine continuousAt_pi.2 fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact ((hd 1).continuousAt.neg).add (hr.mul hφ.continuous.continuousAt)
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (hd 0).continuousAt
  exact (PiLp.continuous_toLp 2 _).continuousAt.comp hv

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **The sublinear growth (6.115) of the total velocity**, from `P.Spec`, the bundle and the
hypothesis `ModeVorticityCertificates D bV`: there are `A ≥ 0` and `ν₁' ≥ ν₁` with
`VelocityGrowth P D χ ν₂ ν₁' A (1/32)`. The closing argument uses it for the control of the
support and for Assumption 2. At the horizon, the weighted bound of `ω̂₂` (from (6.91)
on `[0, T₀)`) puts the total vorticity in the weighted class, and (6.61b) gives
`|u_tot(x)| ≤ |u_tot,0(x)| + |u_tot,1(x)| ≤ 2 C_u |x| ⟨x⟩^{-1/32} ≤ 2 C_u (1 + |x|)^{31/32}` on the
open half-plane inside `R₄ = (4⁴ C_l)⁻¹ > 2·4⁻⁵/C_l`; on the wall the bound follows from the
continuity of `u_tot` along `x + s e₂`, `s → 0⁺`. -/
theorem exists_velocityGrowth (hP : P.Spec) (C : Certificates P D B) {bV : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D bV) {χ : ℝ → ℝ} {ν₂ ν₁ : ℝ} (hν₁ : 1 ≤ ν₁) :
    ∃ A ν₁', 0 ≤ A ∧ ν₁ ≤ ν₁' ∧ VelocityGrowth P D χ ν₂ ν₁' A (1 / 32) := by
  obtain ⟨CV, νV, hνV, hFV⟩ := finiteRankVorticityBound_of_certificates (χ := χ) (ν₂ := ν₂)
    hP C hV hν₁
  obtain ⟨Cu, νU, hCu, hνU, hU⟩ := exists_abs_velocity_le hP (hν₁.trans hνV) hFV
  refine ⟨2 * Cu, νU, by positivity, hνV.trans hνU,
    fun ν hν δ hδ S hS hrun hmode x hx hxR ↦ ?_⟩
  have ht : S.horizon ∈ Icc 0 S.horizon := ⟨hS.horizon_nonneg, le_rfl⟩
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  set c := S.scale S.horizon with hcdef
  have hc : 0 < c := hA.solution.scale_pos _ ht'
  have hRc : 2 / 4 ^ 5 / c < cutoffRadius c 4 := by
    rw [cutoffRadius, div_div, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- the bound on the open half-plane
  have key : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < cutoffRadius c 4 →
      ‖S.velocity S.horizon y‖ ≤ 2 * Cu * (1 + ‖y‖) ^ (1 - 1 / 32 : ℝ) := by
    intro y hy hyR
    obtain ⟨-, h0, h1⟩ := hU ν hν δ hδ S hS S.horizon ht hrun hmode y hy hyR
    have hr : 0 < 1 + ‖y‖ := by positivity
    have hw : 0 ≤ (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := Real.rpow_nonneg hr.le _
    have hy0 : |y 0| ≤ ‖y‖ := abs_apply_le_norm y 0
    have hy1 : y 1 ≤ ‖y‖ := (le_abs_self _).trans (abs_apply_le_norm y 1)
    have hpow : (1 + ‖y‖) ^ (1 - 1 / 32 : ℝ) = (1 + ‖y‖) * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
    calc ‖S.velocity S.horizon y‖
        ≤ |S.velocity S.horizon y 0| + |S.velocity S.horizon y 1| := norm_le_abs_add_abs_fin_two _
      _ ≤ Cu * |y 0| * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) + Cu * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) :=
          add_le_add h0 h1
      _ ≤ Cu * ‖y‖ * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) + Cu * ‖y‖ * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := by
          gcongr
      _ ≤ 2 * Cu * (1 + ‖y‖) ^ (1 - 1 / 32 : ℝ) := by
          rw [hpow]
          have : ‖y‖ ≤ 1 + ‖y‖ := by linarith
          nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hCu hw)]
  rcases (show (0 : ℝ) ≤ x 1 from hx).lt_or_eq with hx1 | hx1
  · exact key x hx1 (hxR.trans hRc)
  -- the wall, by continuity along `x + s e₂`
  set e : ℝ^2 := EuclideanSpace.single 1 1 with he
  have he1 : e 1 = 1 := by simp [he]
  have hne : ‖e‖ = 1 := by simp [he]
  have hφ : ContDiff ℝ 2 fun q ↦ S.sol.streamFunction q S.horizon :=
    hA.solution.regularity.streamFunction_spatial_contDiff ht'
  have hwall : radius c x ≠ 0 := by simp [radius, ← hx1]
  have hu : ContinuousAt (S.velocity S.horizon) x := continuousAt_rescaledVelocity hφ hwall
  have hpath : Tendsto (fun s : ℝ ↦ x + s • e) (𝓝[>] 0) (𝓝 x) := by
    have : Tendsto (fun s : ℝ ↦ x + s • e) (𝓝 0) (𝓝 (x + (0 : ℝ) • e)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun s : ℝ ↦ ‖S.velocity S.horizon (x + s • e)‖) (𝓝[>] 0)
      (𝓝 ‖S.velocity S.horizon x‖) := (hu.norm).tendsto.comp hpath
  have hR : Tendsto (fun s : ℝ ↦ 2 * Cu * (1 + ‖x + s • e‖) ^ (1 - 1 / 32 : ℝ)) (𝓝[>] 0)
      (𝓝 (2 * Cu * (1 + ‖x‖) ^ (1 - 1 / 32 : ℝ))) := by
    have hcont : ContinuousAt (fun y : ℝ^2 ↦ 2 * Cu * (1 + ‖y‖) ^ (1 - 1 / 32 : ℝ)) x :=
      continuousAt_const.mul ((continuousAt_const.add continuous_norm.continuousAt).rpow_const
        (Or.inr (by norm_num)))
    exact hcont.tendsto.comp hpath
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖S.velocity S.horizon (x + s • e)‖ ≤
      2 * Cu * (1 + ‖x + s • e‖) ^ (1 - 1 / 32 : ℝ) := by
    have hgap : 0 < cutoffRadius c 4 - ‖x‖ := by linarith
    filter_upwards [Ioo_mem_nhdsGT hgap] with s hs
    refine key _ ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he1, ← hx1]
      linarith [hs.1]
    · calc ‖x + s • e‖ ≤ ‖x‖ + ‖s • e‖ := norm_add_le _ _
        _ = ‖x‖ + s := by rw [norm_smul, hne, mul_one, Real.norm_of_nonneg hs.1.le]
        _ < cutoffRadius c 4 := by linarith [hs.2]
  exact le_of_tendsto_of_tendsto hL hR hev

end Euler.BoundaryBlowup
