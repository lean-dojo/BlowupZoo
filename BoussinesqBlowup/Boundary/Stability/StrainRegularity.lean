/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.StrainIntegrability
public import BoussinesqBlowup.Boundary.Stability.SplitHistory
import PDE.Analysis.Calculus.HolderInterpolation
import PDE.Analysis.Calculus.MeanValue.LinearGrowth
import PDE.FDeriv.PartialDeriv.WithinVanishing
import BoussinesqBlowup.Boundary.FiniteRank.Regularity
import BoussinesqBlowup.Boundary.FiniteRank.Tendency
import BoussinesqBlowup.Boundary.Stability.SolutionTransport
import BoussinesqBlowup.Boundary.Stability.SplitEvolution
import BoussinesqBlowup.Boundary.Stability.SplitState
import BoussinesqBlowup.Boundary.WellPosedness.PerturbationVanishing
import PDE.Fluid.Incompressible.HalfPlane.VelocityTangential
import PDE.Fluid.Incompressible.HalfPlane.VelocityBoundary

/-!
# The strain pairings along a split are regular

## Motivation

The equations and the bounds of the strain scalars assume that several integrals over the
quadrant converge. Do they converge along a split of an admissible history? This module proves
it at every time of the horizon, so that the bootstrap has no hypothesis on them (step 4 of the
outline, the bootstrap; the regularity is also used for the strain equations of step 3;
question `bb-steps`).

## The idea

Part I differentiates the strain pairings `⟨W₁ⱼ, q f_*⟩` of the energy component in time, (5.68)
and (5.78), integrates the transport by parts (5.69) and bounds the forcing `⟨Gⱼ, q f_*⟩` in
Appendix D.1. Each step needs the integrability conditions `FrozenProfile.IsStrainRegular` at the
time considered. This module proves them along every split of an admissible history at every
time of the horizon, without the bootstrap premise that the running maximum of `E₄` is below
`E_*` (`SplitHistory.IsSplit.strainRegular`), so the bootstrap needs no hypothesis on them.

The estimates are spatial, at one time `t`:

* **the energy component** (`SplitHistory.IsSplit.exists_remainder_le`): `W₁ᵢ` is `C³` on the
  closed upper half-plane and vanishes at the origin, so `|W₁ᵢ| ≤ K |y|` and `|∇W₁ᵢ| ≤ K` on
  bounded sets; beyond the support of the slice and the box of the modes `W₁ = -W̄`, which decays
  like `|y|^ᾱ₁` with `ᾱ₁ < -1/3` (Part I (Decay),
  `norm_iteratedFDeriv_finiteRankRemainder_omega_le`);
* **the velocity** (`IsHalfPlaneStream.exists_norm_planarStreamVelocity_le`): the transport
  `c̄_l x + ū^N + U` is the solution's own `c̄_l x + ∇^⊥ψ`, and `∇^⊥ψ` vanishes at the origin, is
  `C¹` and is bounded by the Biot-Savart bound, so it is `O(|y|)` on the quadrant;
* **the forcing** (`SplitHistory.IsSplit.exists_strainForcing_le`): the fixed-time identity
  `FrozenProfile.Spec.finiteRankRemainderDeriv_eq` writes the modified tendency as the rescaled
  tendency `𝒩` of the solution, which vanishes outside the support of the slice and is `O(|y|)`
  by the symmetry (`exists_rescaledTendency_le`), minus the formal time derivative `T₂` of `Ŵ₂`,
  a `C³` combination of the spatial states vanishing at the origin and outside the box
  (`FiniteRankData.SeparatedSolution.tendency_component_eq`,
  `FiniteRankData.HasWeakEvolution.tendency_component_eq_zero`). So
  `G₁ = 𝒩₁ - T₂,₁ - c̄_ω^N ω₁ - η₁` and `G₂ = 𝒩₂ - T₂,₂ - 2 c̄_ω^N η₁` are `O(|y|)` near the
  origin and decay like the profile.

`FrozenProfile.Spec.isStrainRegular_of_bounds` turns these bounds into the seven conditions.

## Main results

* `IsHalfPlaneStream.exists_norm_planarStreamVelocity_le`: the velocity of a half-plane stream of
  a compactly supported odd vorticity grows at most linearly on the quadrant (all such stream
  pairs; the constant is not computed).
* `exists_rescaledTendency_le`: the right sides of the equations of `ω` and `η = θ_x` are
  `O(|y|)` on the quadrant and vanish outside a ball (all compactly supported symmetric states).
* `SplitHistory.IsSplit.exists_remainder_le`, `SplitHistory.IsSplit.exists_strainForcing_le`: the
  bounds of `W₁` and of the forcing of the strain ODEs at one time of the horizon (all splits of
  admissible histories, with `P.Spec` and the bundle).
* `SplitHistory.IsSplit.isStrainRegular`: the conditions `IsStrainRegular` at every time of the
  horizon for every weight of the strain pairings, without the bootstrap premise (the same
  scope).
* `SplitHistory.IsSplit.strainRegular`: the same for the four pairings of (5.68) and (5.78), with
  the weights `χ_ode` and `1` (the same scope).

## Relations

The conditions `FrozenProfile.IsStrainRegular` are defined in `Stability/StrainForcing.lean` and
derived from pointwise bounds in `Stability/StrainIntegrability.lean`. The regularity and the
far field of `W₁` are from `FiniteRank/Regularity.lean` and `Stability/SplitEvolution.lean`, the
formal time derivative `T₂` from `FiniteRank/Tendency.lean`, the transport field from
`Stability/SolutionTransport.lean`, and the algebra of the modified tendency from
`Stability/ModifiedSystem.lean` and `Stability/Linearization.lean`. The bounds of the half-plane
velocity are of PDEAtlas.

`Stability/FiniteRankStability.lean` uses `SplitHistory.IsSplit.strainRegular` and
`SplitHistory.IsSplit.isStrainRegular` for the hypotheses of the bootstrap, and
`Stability/SplitNonlinearBounds.lean` uses `isStrainRegular` for the strain bound (5.81). The
lemma `IsTangentiallyEven.partialDeriv_zero_eq_zero` is used by modules of
`EulerBlowup/Boundary/Stability/`.

## What stays open

Nothing in this module beyond its hypotheses (`P.Spec`, the bundle, an admissible history and a
split). The constants `K` are not computed and depend on the time.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 5.6, Lemma 4.7 and
  Appendix D.1.
-/

@[expose] public noncomputable section

open IncompressibleFlow (uniqueDiffOn_closedUpper)
namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter Metric PDE IncompressibleFlow PDE.Common
open HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped Topology ENNReal NNReal

set_option linter.missingDocs true

/-- A function vanishing to positive order at the origin vanishes there. -/
theorem VanishesToOrder.apply_zero {n : ℕ} {f : ℝ^2 → ℝ} (hf : VanishesToOrder n f) (hn : n ≠ 0) :
    f 0 = 0 := by
  have h : f =O[𝓝[{x : ℝ^2 | 0 ≤ x 1}] 0] fun x ↦ ‖x - 0‖ ^ n := by
    simp only [sub_zero]; exact hf
  exact h.eq_zero_of_norm_pow_within (by simp) hn

/-- An even function in `x₁` (on the closed upper half-plane) differentiable at a point `x` of the
vertical axis `x₁ = 0`, `x₂ ≥ 0`, has `∂ₓf(x) = 0`: along the horizontal line through `x` it is
even about `x`. -/
theorem IsTangentiallyEven.partialDeriv_zero_eq_zero {f : ℝ^2 → ℝ} (hf : IsTangentiallyEven f)
    {x : ℝ^2} (hx0 : x 0 = 0) (hx1 : 0 ≤ x 1) (hd : DifferentiableAt ℝ f x) : (∂[0] f) x = 0 := by
  set e : ℝ^2 := EuclideanSpace.single 0 1
  set g : ℝ → ℝ := fun s ↦ f (x + s • e)
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hg : HasDerivAt g (fderiv ℝ f x e) 0 := by
    have h0 : x + (0 : ℝ) • e = x := by simp
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline h0.symm
  have heven : (fun s ↦ g (-s)) = g := by
    funext s
    have h := hf (x + s • e) (by simpa [e] using hx1)
    have hr : coordinateReflection (0 : Fin 2) (x + s • e) = x + (-s) • e := by
      ext i; fin_cases i <;> simp [e, coordinateReflection_apply_same,
        coordinateReflection_apply_of_ne, hx0]
    simp only [g]
    rw [← hr, h]
  have hneg : HasDerivAt (fun s ↦ g (-s)) (-(fderiv ℝ f x e)) 0 := by
    have hg' : HasDerivAt g (fderiv ℝ f x e) (-0) := by rw [neg_zero]; exact hg
    have := hg'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using this
  rw [heven] at hneg
  have := hg.unique hneg
  change fderiv ℝ f x e = 0
  linarith

/-- **The velocity of a half-plane stream of a compactly supported odd vorticity grows at most
linearly on the quadrant**: `‖∇^⊥ψ(y)‖ ≤ C |y|`, from `∇^⊥ψ(0) = 0` and `C¹` near the origin
and the bound `‖u‖ ≤ B + π⁻¹ ∫ |ω|` of the Biot-Savart velocity far away. -/
theorem IsHalfPlaneStream.exists_norm_planarStreamVelocity_le {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hψ2 : ContDiff ℝ 2 ψ) (hω : ContDiff ℝ 2 ω)
    (hc : HasCompactSupport ω) (hodd : IsTangentiallyOdd ω) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ quadrant, ‖planarStreamVelocity ψ y‖ ≤ C * ‖y‖ := by
  have hu : ContDiff ℝ 1 (planarStreamVelocity ψ) :=
    contDiff_planarStreamVelocity (m := 1) ψ (hψ2.of_le (by norm_num))
  have hd : ∀ z, DifferentiableAt ℝ ψ z := fun z ↦ (hψ2.differentiable (by norm_num)) z
  have hu0 : planarStreamVelocity ψ 0 = 0 := by
    have h1 : (∂[1] ψ) 0 = 0 := by
      have hray : ∀ τ : ℝ, 0 ≤ τ →
          (0 : ℝ^2) + τ • EuclideanSpace.single 1 (1 : ℝ) ∈ (univ : Set (ℝ^2)) ∧
            ψ ((0 : ℝ^2) + τ • EuclideanSpace.single 1 (1 : ℝ)) = 0 := fun τ hτ ↦
        ⟨mem_univ _, hψ.odd.apply_eq_zero (by simp) (by simpa using hτ)⟩
      have := PDE.fderivWithin_apply_eq_zero_of_ray hray (hd 0).differentiableWithinAt
      rw [fderivWithin_univ] at this
      exact this
    have h0 : (∂[0] ψ) 0 = 0 := by
      have hray : ∀ τ : ℝ, 0 ≤ τ →
          (0 : ℝ^2) + τ • EuclideanSpace.single 0 (1 : ℝ) ∈ (univ : Set (ℝ^2)) ∧
            ψ ((0 : ℝ^2) + τ • EuclideanSpace.single 0 (1 : ℝ)) = 0 := fun τ _ ↦ by
        refine ⟨mem_univ _, ?_⟩
        have : (0 : ℝ^2) + τ • EuclideanSpace.single 0 (1 : ℝ) = horizontalBoundaryPoint τ := by
          ext i; fin_cases i <;> simp [horizontalBoundaryPoint]
        rw [this]
        exact hψ.boundary τ
      have := PDE.fderivWithin_apply_eq_zero_of_ray hray (hd 0).differentiableWithinAt
      rw [fderivWithin_univ] at this
      exact this
    ext i
    fin_cases i <;> simp [planarStreamVelocity, h0, h1]
  obtain ⟨L, hL0, hL⟩ := exists_norm_le_mul_norm_of_contDiff hu hu0 1
  obtain ⟨B, hB⟩ := hω.continuous.bounded_above_of_compact_support hc
  set M := B + (∫ y in SobolevSpace.HalfSpace.upper 2, |ω y|) / Real.pi
  have hfar : ∀ y ∈ quadrant, ‖planarStreamVelocity ψ y‖ ≤ M := fun y hy ↦ by
    have hev := hψ.eventuallyEq_halfSpaceGreenPotential hω hc hodd hy.2
    have heq : planarStreamVelocity ψ y = halfPlaneVelocity ω y := by
      unfold halfPlaneVelocity planarStreamVelocity
      rw [(hev.partialDeriv 0).eq_of_nhds, (hev.partialDeriv 1).eq_of_nhds]
    rw [heq]
    exact norm_halfPlaneVelocity_le hω.continuous hc (fun z _ ↦ by
      simpa [Real.norm_eq_abs] using hB z) y
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hfar !₂[1, 1] (by simp [quadrant]))
  refine ⟨max L M, le_max_of_le_left hL0, fun y hy ↦ ?_⟩
  by_cases hy1 : ‖y‖ ≤ 1
  · exact (hL y hy1).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · push Not at hy1
    calc ‖planarStreamVelocity ψ y‖ ≤ M := hfar y hy
      _ ≤ max L M * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ max L M * ‖y‖ := by gcongr


/-- A compactly supported function vanishes near every point outside a ball. -/
private theorem eventuallyEq_zero_of_le_norm {f : ℝ^2 → ℝ} {R : ℝ}
    (hR : ∀ z : ℝ^2, R ≤ ‖z‖ → f z = 0) {y : ℝ^2} (hy : R < ‖y‖) : f =ᶠ[𝓝 y] fun _ ↦ 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
  exact hR z (le_of_lt hz)

/-- **The rescaled tendencies of a compactly supported symmetric state** on the quadrant: for
`ω ∈ C¹`, `θ ∈ C²`, `ψ ∈ C²` compactly supported (`ω`, `θ`) with `ω(0) = θ_x(0) = θ_y(0) = 0` and a
velocity `‖∇^⊥ψ(y)‖ ≤ C_b |y|` on the quadrant, the right sides of the equations of `ω` and
`η = θ_x` are `O(|y|)` on the quadrant and vanish outside a ball. -/
theorem exists_rescaledTendency_le {ω θ ψ : ℝ^2 → ℝ} (hω : ContDiff ℝ 1 ω)
    (hθ : ContDiff ℝ 2 θ) (hψ : ContDiff ℝ 2 ψ) (hω0 : ω 0 = 0) (hη0 : (∂[0] θ) 0 = 0)
    (hξ0 : (∂[1] θ) 0 = 0) (hcω : HasCompactSupport ω) (hcθ : HasCompactSupport θ)
    (cl cw cθ : ℝ) {Cb : ℝ} (hb : ∀ y ∈ quadrant, ‖planarStreamVelocity ψ y‖ ≤ Cb * ‖y‖) :
    ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ∀ y ∈ quadrant,
      |rescaledVorticityTendency cl cw ω (∂[0] θ) ψ y| ≤ C * ‖y‖ ∧
      |rescaledEtaTendency cl cθ (∂[0] θ) (∂[1] θ) ψ y| ≤ C * ‖y‖ ∧
      (ρ < ‖y‖ → rescaledVorticityTendency cl cw ω (∂[0] θ) ψ y = 0 ∧
        rescaledEtaTendency cl cθ (∂[0] θ) (∂[1] θ) ψ y = 0) := by
  obtain ⟨Rω, hRω0, hRω⟩ := hcω.exists_pos_le_norm
  obtain ⟨Rθ, hRθ0, hRθ⟩ := hcθ.exists_pos_le_norm
  set ρ := max Rω Rθ
  have hρ : 0 < ρ := lt_max_of_lt_left hRω0
  have hη : ContDiff ℝ 1 (∂[0] θ) := contDiff_partialDeriv (n := 1) hθ 0
  have hξ : ContDiff ℝ 1 (∂[1] θ) := contDiff_partialDeriv (n := 1) hθ 1
  have hψ1 : ContDiff ℝ 1 (∂[1] ψ) := contDiff_partialDeriv (n := 1) hψ 1
  have hψ0 : ContDiff ℝ 1 (∂[0] ψ) := contDiff_partialDeriv (n := 1) hψ 0
  have h01 : Continuous (∂[0] (∂[1] ψ)) := (contDiff_partialDeriv (n := 0) hψ1 0).continuous
  have h00 : Continuous (∂[0] (∂[0] ψ)) := (contDiff_partialDeriv (n := 0) hψ0 0).continuous
  obtain ⟨Lω, hLω0, hLω⟩ := exists_norm_le_mul_norm_of_contDiff hω hω0 ρ
  obtain ⟨Lη, hLη0, hLη⟩ := exists_norm_le_mul_norm_of_contDiff hη hη0 ρ
  obtain ⟨Lξ, hLξ0, hLξ⟩ := exists_norm_le_mul_norm_of_contDiff hξ hξ0 ρ
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℝ^2) ρ).exists_bound_of_continuousOn
    h01.continuousOn
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℝ^2) ρ).exists_bound_of_continuousOn
    h00.continuousOn
  set M := max (max M₀ M₁) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hb' : ∀ y ∈ quadrant, ‖cl • y + planarStreamVelocity ψ y‖ ≤ (|cl| + Cb) * ‖y‖ :=
    fun y hy ↦ calc ‖cl • y + planarStreamVelocity ψ y‖ ≤ ‖cl • y‖ + ‖planarStreamVelocity ψ y‖ :=
          norm_add_le _ _
      _ ≤ |cl| * ‖y‖ + Cb * ‖y‖ := by
          rw [norm_smul, Real.norm_eq_abs]; exact add_le_add le_rfl (hb y hy)
      _ = _ := by ring
  have hCb : 0 ≤ |cl| + Cb := by
    have hy : (!₂[1, 1] : ℝ^2) ∈ quadrant := by simp [quadrant]
    have hn : 0 < ‖(!₂[1, 1] : ℝ^2)‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
    have := (norm_nonneg _).trans (hb' _ hy)
    exact nonneg_of_mul_nonneg_left this hn
  refine ⟨|cw| * Lω + Lη + Lω * (|cl| + Cb) + ((|cθ - cl| + M) * Lη + M * Lξ +
    Lη * (|cl| + Cb)), ρ, by positivity, hρ, fun y hy ↦ ?_⟩
  have hy0 := norm_nonneg y
  by_cases hyρ : ρ < ‖y‖
  · have eω := eventuallyEq_zero_of_le_norm (fun z hz ↦ hRω z ((le_max_left _ _).trans hz))
      hyρ
    have eθ := eventuallyEq_zero_of_le_norm (fun z hz ↦ hRθ z ((le_max_right _ _).trans hz))
      hyρ
    have edθ : ∀ i : Fin 2, ∂[i] θ =ᶠ[𝓝 y] fun _ ↦ 0 := fun i ↦ by
      filter_upwards [eθ.eventuallyEq_nhds] with z hz
      rw [PDE.partialDeriv, hz.fderiv_eq, fderiv_const_apply, zero_apply]
    have hz : rescaledVorticityTendency cl cw ω (∂[0] θ) ψ y = 0 ∧
        rescaledEtaTendency cl cθ (∂[0] θ) (∂[1] θ) ψ y = 0 := by
      unfold rescaledVorticityTendency rescaledEtaTendency advectiveDerivative
      rw [eω.eq_of_nhds, (edθ 0).eq_of_nhds, (edθ 1).eq_of_nhds, eω.fderiv_eq,
        (edθ 0).fderiv_eq]
      simp
    refine ⟨?_, ?_, fun _ ↦ hz⟩
    · rw [hz.1, abs_zero]; positivity
    · rw [hz.2, abs_zero]; positivity
  · push Not at hyρ
    obtain ⟨hDω, hω'⟩ := hLω y hyρ
    obtain ⟨hDη, hη'⟩ := hLη y hyρ
    obtain ⟨-, hξ'⟩ := hLξ y hyρ
    rw [Real.norm_eq_abs] at hω' hη' hξ'
    have hm₁ : |(∂[0] (∂[1] ψ)) y| ≤ M := by
      have := hM₁ y (mem_closedBall_zero_iff.2 hyρ)
      rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
    have hm₀ : |(∂[0] (∂[0] ψ)) y| ≤ M := by
      have := hM₀ y (mem_closedBall_zero_iff.2 hyρ)
      rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
    have hadv : ∀ f : ℝ^2 → ℝ, ∀ L, ‖fderiv ℝ f y‖ ≤ L →
        |fderiv ℝ f y (cl • y + planarStreamVelocity ψ y)| ≤ L * ((|cl| + Cb) * ‖y‖) :=
      fun f L hL ↦ by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ f y).le_opNorm _).trans (mul_le_mul hL (hb' y hy) (norm_nonneg _)
          ((norm_nonneg _).trans hL))
    refine ⟨?_, ?_, fun h ↦ absurd h (not_lt.2 hyρ)⟩
    · unfold rescaledVorticityTendency advectiveDerivative
      have h1 := hadv ω Lω hDω
      calc |cw * ω y + (∂[0] θ) y - fderiv ℝ ω y (cl • y + planarStreamVelocity ψ y)| ≤
            |cw| * |ω y| + |(∂[0] θ) y| + Lω * ((|cl| + Cb) * ‖y‖) := by
            refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) h1)
            rw [abs_mul]
        _ ≤ |cw| * (Lω * ‖y‖) + Lη * ‖y‖ + Lω * ((|cl| + Cb) * ‖y‖) := by gcongr
        _ ≤ _ := by
            have p1 := mul_nonneg (mul_nonneg (add_nonneg (abs_nonneg (cθ - cl)) hM) hLη0) hy0
            nlinarith [mul_nonneg (mul_nonneg hM hLξ0) hy0, mul_nonneg (mul_nonneg hLη0 hCb) hy0]
    · unfold rescaledEtaTendency advectiveDerivative
      have h1 := hadv (∂[0] θ) Lη hDη
      calc |(cθ - cl + (∂[0] (∂[1] ψ)) y) * (∂[0] θ) y - (∂[0] (∂[0] ψ)) y * (∂[1] θ) y -
            fderiv ℝ (∂[0] θ) y (cl • y + planarStreamVelocity ψ y)| ≤
            (|cθ - cl| + M) * (Lη * ‖y‖) + M * (Lξ * ‖y‖) + Lη * ((|cl| + Cb) * ‖y‖) := by
            refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) h1)
            · rw [abs_mul]
              exact mul_le_mul ((abs_add_le _ _).trans (add_le_add le_rfl hm₁)) hη'
                (abs_nonneg _) (by positivity)
            · rw [abs_mul]
              exact mul_le_mul hm₀ hξ' (abs_nonneg _) hM
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (abs_nonneg cw) hLω0) hy0,
            mul_nonneg hLη0 hy0, mul_nonneg (mul_nonneg hLω0 hCb) hy0]



/-- `r ≤ R^(1+β) r^(-β)` and `1 ≤ R^(1+β) r^(-1) r^(-β)` for `0 < r ≤ R`, `β ≥ 0`: the passage
from bounds on a ball to power bounds. -/
private theorem le_rpow_mul_rpow_neg {r R β : ℝ} (hβ : 0 ≤ β) (hr : 0 < r) (hrR : r ≤ R) :
    r ≤ R ^ (1 + β) * r ^ (-β) ∧ 1 ≤ R ^ (1 + β) * (r⁻¹ * r ^ (-β)) := by
  have hR : 0 < R := hr.trans_le hrR
  have h1 : r ^ (1 + β) ≤ R ^ (1 + β) := Real.rpow_le_rpow hr.le hrR (by linarith)
  have hsplit : r ^ (1 + β) = r * r ^ β := by
    rw [Real.rpow_add hr, Real.rpow_one]
  have hb : 0 < r ^ β := Real.rpow_pos_of_pos hr β
  rw [Real.rpow_neg hr.le]
  constructor
  · rw [← div_eq_mul_inv, le_div_iff₀ hb, ← hsplit]; exact h1
  · rw [← mul_inv, ← hsplit, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hr _),
      one_mul]
    exact h1

/-- The rescaled vorticity tendency of `C¹` fields with a `C²` stream is continuous. -/
theorem continuous_rescaledVorticityTendency {ω η ψ : ℝ^2 → ℝ} (hω : ContDiff ℝ 1 ω)
    (hη : Continuous η) (hψ : ContDiff ℝ 2 ψ) (cl cw : ℝ) :
    Continuous (rescaledVorticityTendency cl cw ω η ψ) := by
  have hu : Continuous (planarStreamVelocity ψ) :=
    (contDiff_planarStreamVelocity (m := 0) ψ (hψ.of_le (by norm_num))).continuous
  unfold rescaledVorticityTendency advectiveDerivative
  exact ((continuous_const.mul hω.continuous).add hη).sub
    ((hω.continuous_fderiv one_ne_zero).clm_apply ((continuous_const_smul cl).add hu))

/-- The rescaled tendency of `η = θ_x` of `C¹` fields with a `C²` stream is continuous. -/
theorem continuous_rescaledEtaTendency {η ξ ψ : ℝ^2 → ℝ} (hη : ContDiff ℝ 1 η)
    (hξ : Continuous ξ) (hψ : ContDiff ℝ 2 ψ) (cl cθ : ℝ) :
    Continuous (rescaledEtaTendency cl cθ η ξ ψ) := by
  have hu : Continuous (planarStreamVelocity ψ) :=
    (contDiff_planarStreamVelocity (m := 0) ψ (hψ.of_le (by norm_num))).continuous
  have hψ1 : ContDiff ℝ 1 (∂[1] ψ) := contDiff_partialDeriv (n := 1) hψ 1
  have hψ0 : ContDiff ℝ 1 (∂[0] ψ) := contDiff_partialDeriv (n := 1) hψ 0
  have h01 : Continuous (∂[0] (∂[1] ψ)) := (contDiff_partialDeriv (n := 0) hψ1 0).continuous
  have h00 : Continuous (∂[0] (∂[0] ψ)) := (contDiff_partialDeriv (n := 0) hψ0 0).continuous
  unfold rescaledEtaTendency advectiveDerivative
  exact (((continuous_const.add h01).mul hη.continuous).sub (h00.mul hξ)).sub
    ((hη.continuous_fderiv one_ne_zero).clm_apply ((continuous_const_smul cl).add hu))

section History

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {k : ℕ} {α : ℝ≥0}
  {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {cl cω cθ : ℝ → ℝ} {S : SplitHistory P D}

namespace SplitHistory.IsSplit

variable (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
  (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
include hS hP C h hT₀

/-- The components of `W₁(t)` are `C³` on the closed upper half-plane. -/
theorem contDiffOn_remainder {t : ℝ} (ht : t ∈ Icc 0 S.horizon) (i : Fin 3) :
    ContDiffOn ℝ 3 ((S.remainder t).component i) {y | 0 ≤ y 1} := by
  obtain ⟨R, hfield, -, -, -⟩ := C.separated.exists_separated
  have htL := Icc_subset_lifeSpan hT₀ ht
  have hc : ∀ m, ContinuousOn (S.coefficient m) (Icc 0 t) := fun m ↦
    (hS.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.2)
  have hHu : UniqueDiffOn ℝ {y : ℝ^2 | 0 ≤ y 1} := uniqueDiffOn_closedUpper
  have hθ : ContDiffOn ℝ 4 (fun y ↦ S.sol.temperature y t - P.temperature y) {y | 0 ≤ y 1} :=
    (h.contDiff_temperature htL).contDiffOn.sub hP.temperature_regular.contDiffOn
  have hW : ContDiffOn ℝ 3 ((S.perturbation t).component i) {y | 0 ≤ y 1} := by
    fin_cases i
    · exact (h.contDiff_vorticity htL).contDiffOn.sub
        (hP.vorticity_regular.contDiffOn.of_le (by norm_num))
    · change ContDiffOn ℝ 3 (PDE.partialDerivWithin 0
        (fun y ↦ S.sol.temperature y t - P.temperature y) {y | 0 ≤ y 1}) _
      exact hθ.partialDerivWithin 0 hHu (by norm_num)
    · change ContDiffOn ℝ 3 (PDE.partialDerivWithin 1
        (fun y ↦ S.sol.temperature y t - P.temperature y) {y | 0 ≤ y 1}) _
      exact hθ.partialDerivWithin 1 hHu (by norm_num)
  have hW₂ : ContDiff ℝ 3 ((S.finiteRankPart t).component i) := by
    rw [show (S.finiteRankPart t).component i = R.remainderField S.coefficient t i from
      R.duhamelSum_component_eq ht.1 hc i]
    exact R.contDiff_remainderField hfield _ t i
  rw [hS.eq_sub t ht, PerturbationState.sub_component]
  exact hW.sub hW₂.contDiffOn

/-- The components of `W₁(t)` vanish at the origin. -/
theorem remainder_component_zero {t : ℝ} (ht : t ∈ Icc 0 S.horizon) (i : Fin 3) :
    (S.remainder t).component i 0 = 0 := by
  have htL := Icc_subset_lifeSpan hT₀ ht
  have h0 : (0 : ℝ) ∈ lifeSpan T := HalfPlane.zero_mem_lifeSpan h.lifeSpan_pos
  have htr := h.traces_eq_profile hP h0
  have hW := hP.vanishesToOrder_perturbation_of_traces (by have := h.order; omega) h.admissible
    h.traces ((h.traces 0 h0).1.symm.trans htr.1) ((h.traces 0 h0).2.symm.trans htr.2) t htL i
  have hW0 : (S.perturbation t).component i 0 = 0 := hW.apply_zero two_ne_zero
  rw [hS.eq_sub t ht, PerturbationState.sub_component, Pi.sub_apply, hW0,
    show S.finiteRankPart t = Boussinesq.BoundaryBlowup.finiteRankPart P D S.remainder
      S.perturbation t from rfl, Boussinesq.BoundaryBlowup.finiteRankPart,
    FiniteRankData.duhamelSum_component_eq_zero_of_forall ht.1 i fun m τ hτ ↦
      (C.spaceTime.vanishes m τ i hτ).apply_zero two_ne_zero, sub_zero]

/-- **The bounds of `W₁(t)` on the quadrant** for the components `ω₁`, `η₁`: `|W₁ᵢ| ≤ K |y|` and
`|∇W₁ᵢ| ≤ K` near the origin (`W₁ᵢ` is `C³` up to the boundary and vanishes at the origin), and
`|W₁ᵢ| ≤ K |y|^ᾱ₁`, `|∇W₁ᵢ| ≤ K |y|^(ᾱ₁ - 1)` away from it (beyond the support of the solution and
the box of the modes `W₁ = -W̄`, which decays by Part I (Decay)). -/
theorem exists_remainder_le {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    ∃ K, 0 ≤ K ∧ ∀ i : Fin 2,
      (∀ y ∈ quadrant, ‖y‖ < 1 → |(S.remainder t).component i.castSucc y| ≤ K * ‖y‖ ∧
        ‖fderiv ℝ ((S.remainder t).component i.castSucc) y‖ ≤ K) ∧
      (∀ y ∈ quadrant, 1 ≤ ‖y‖ →
        |(S.remainder t).component i.castSucc y| ≤ K * ‖y‖ ^ P.farFieldExponent ∧
        ‖fderiv ℝ ((S.remainder t).component i.castSucc) y‖ ≤
          K * (‖y‖⁻¹ * ‖y‖ ^ P.farFieldExponent)) := by
  set a := P.farFieldExponent
  have ha : a < 0 := by have := hP.farFieldExponent_mem.2; linarith
  set β := -a
  have hβ : 0 ≤ β := by simp only [β]; linarith
  obtain ⟨ρ, hρ⟩ := h.exists_support hT₀
  have hmode := C.spaceTime.support.2
  obtain ⟨Cω, hCω⟩ := norm_iteratedFDeriv_finiteRankRemainder_omega_le hP hρ hmode hS.eq_sub
  obtain ⟨Cθ, hCθ⟩ := norm_iteratedFDeriv_finiteRankRemainder_temperature_le hP hρ hmode
    hS.eq_sub
  set ρ₁ := max ρ (2 * B.spaceTime.support)
  set R₀ := max ρ₁ 1
  have hR₀ : 1 ≤ R₀ := le_max_right _ _
  have hn : ∀ i : Fin 2, ∃ Cn, 0 ≤ Cn ∧ ∀ y ∈ {y : ℝ^2 | 0 ≤ y 1}, ‖y‖ ≤ R₀ →
      ‖fderivWithin ℝ ((S.remainder t).component i.castSucc) {y | 0 ≤ y 1} y‖ ≤ Cn ∧
        ‖(S.remainder t).component i.castSucc y‖ ≤ Cn * ‖y‖ := fun i ↦
    exists_norm_le_mul_norm_of_contDiffOn PDE.Analysis.convex_closedUpperHalfPlane
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
      uniqueDiffOn_closedUpper
      ((hS.contDiffOn_remainder hP C h hT₀ ht i.castSucc).of_le (by norm_num)) (by simp)
      (hS.remainder_component_zero hP C h hT₀ ht i.castSucc) R₀
  choose Cn hCn0 hCn using hn
  set Kn := max (Cn 0) (Cn 1)
  set Kf := max (max Cω Cθ) 0
  have hRpow : 1 ≤ R₀ ^ (1 + β) := Real.one_le_rpow hR₀ (by linarith)
  refine ⟨max (Kn * R₀ ^ (1 + β)) Kf, le_max_of_le_right (le_max_right _ _), fun i ↦ ⟨?_, ?_⟩⟩
  all_goals have hCni : Cn i ≤ Kn := by fin_cases i <;> simp [Kn]
  all_goals have hKn0 : 0 ≤ Kn := (hCn0 0).trans (le_max_left _ _)
  all_goals have hKn : Cn i ≤ max (Kn * R₀ ^ (1 + β)) Kf :=
    hCni.trans ((le_mul_of_one_le_right hKn0 hRpow).trans (le_max_left _ _))
  · intro y hy hy1
    have hH : {z : ℝ^2 | 0 ≤ z 1} ∈ 𝓝 y := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy.2
    obtain ⟨hD, hv⟩ := hCn i y (le_of_lt hy.2) (hy1.le.trans hR₀)
    rw [fderivWithin_of_mem_nhds hH] at hD
    rw [Real.norm_eq_abs] at hv
    exact ⟨hv.trans (mul_le_mul_of_nonneg_right hKn (norm_nonneg _)), hD.trans hKn⟩
  · intro y hy hy1
    rw [show ‖y‖ ^ a = ‖y‖ ^ (-β) by simp only [β, neg_neg]]
    have hr : 0 < ‖y‖ := by linarith
    by_cases hyR : ‖y‖ ≤ R₀
    · have hH : {z : ℝ^2 | 0 ≤ z 1} ∈ 𝓝 y :=
        FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy.2
      obtain ⟨hD, hv⟩ := hCn i y (le_of_lt hy.2) hyR
      rw [fderivWithin_of_mem_nhds hH] at hD
      rw [Real.norm_eq_abs] at hv
      obtain ⟨e1, e2⟩ := le_rpow_mul_rpow_neg hβ hr hyR
      have hCn0' := hCn0 i
      constructor
      · calc |(S.remainder t).component i.castSucc y| ≤ Cn i * ‖y‖ := hv
          _ ≤ Cn i * (R₀ ^ (1 + β) * ‖y‖ ^ (-β)) := by gcongr
          _ ≤ Kn * R₀ ^ (1 + β) * ‖y‖ ^ (-β) := by
              rw [← mul_assoc]; gcongr
          _ ≤ _ := by gcongr; exact le_max_left _ _
      · calc ‖fderiv ℝ ((S.remainder t).component i.castSucc) y‖ ≤ Cn i := hD
          _ ≤ Cn i * (R₀ ^ (1 + β) * (‖y‖⁻¹ * ‖y‖ ^ (-β))) := le_mul_of_one_le_right hCn0' e2
          _ ≤ Kn * R₀ ^ (1 + β) * (‖y‖⁻¹ * ‖y‖ ^ (-β)) := by
              rw [← mul_assoc]; gcongr
          _ ≤ _ := by gcongr; exact le_max_left _ _
    · push Not at hyR
      have hfar : ρ₁ < ‖y‖ := (le_max_left _ _).trans_lt hyR
      have hy1' : ‖y‖ ≤ 1 + ‖y‖ := by linarith
      have hpow : ∀ c : ℝ, c ≤ 0 → (1 + ‖y‖) ^ c ≤ ‖y‖ ^ c := fun c hc ↦
        Real.rpow_le_rpow_of_nonpos hr hy1' hc
      have hpow2 : ∀ c d : ℝ, d ≤ c → (1 + ‖y‖) ^ d ≤ (1 + ‖y‖) ^ c := fun c d hdc ↦
        Real.rpow_le_rpow_of_exponent_le (by linarith) hdc
      have hneg : ‖y‖ ^ (-β) = ‖y‖ ^ a := by simp only [β, neg_neg]
      have hm1 : ‖y‖ ^ (a - 1) = ‖y‖⁻¹ * ‖y‖ ^ a := by
        rw [Real.rpow_sub_one hr.ne', div_eq_inv_mul]
      rw [hneg]
      have hKf : ∀ c x : ℝ, 0 ≤ x → c ≤ max (max Cω Cθ) 0 → c * x ≤
          max (Kn * R₀ ^ (1 + β)) Kf * x := fun c x hx hc ↦
        mul_le_mul_of_nonneg_right (hc.trans (le_max_right _ _)) hx
      fin_cases i
      · have h0 := hCω t ht y hy.2 hfar 0 (by norm_num)
        have h1 := hCω t ht y hy.2 hfar 1 (by norm_num)
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
        rw [norm_iteratedFDeriv_one] at h1
        push_cast at h0 h1
        rw [sub_zero] at h0
        refine ⟨h0.trans ?_, h1.trans ?_⟩
        · calc Cω * (1 + ‖y‖) ^ a ≤ max (max Cω Cθ) 0 * (1 + ‖y‖) ^ a := by
                gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
            _ ≤ max (max Cω Cθ) 0 * ‖y‖ ^ a :=
                mul_le_mul_of_nonneg_left (hpow a ha.le) (le_max_right _ _)
            _ ≤ _ := hKf _ _ (Real.rpow_nonneg hr.le _) le_rfl
        · calc Cω * (1 + ‖y‖) ^ (a - 1) ≤ max (max Cω Cθ) 0 * (1 + ‖y‖) ^ (a - 1) := by
                gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
            _ ≤ max (max Cω Cθ) 0 * ‖y‖ ^ (a - 1) :=
                mul_le_mul_of_nonneg_left (hpow _ (by linarith)) (le_max_right _ _)
            _ ≤ _ := by rw [hm1]; exact hKf _ _ (by positivity) le_rfl
      · obtain ⟨h0, -⟩ := hCθ t ht y hy.2 hfar 0 (by norm_num)
        obtain ⟨h1, -⟩ := hCθ t ht y hy.2 hfar 1 (by norm_num)
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
        rw [norm_iteratedFDeriv_one] at h1
        push_cast at h0 h1
        rw [sub_zero] at h0
        refine ⟨h0.trans ?_, h1.trans ?_⟩
        · calc Cθ * (1 + ‖y‖) ^ (2 * a) ≤ max (max Cω Cθ) 0 * (1 + ‖y‖) ^ (2 * a) := by
                gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
            _ ≤ max (max Cω Cθ) 0 * (1 + ‖y‖) ^ a :=
                mul_le_mul_of_nonneg_left (hpow2 _ _ (by linarith)) (le_max_right _ _)
            _ ≤ max (max Cω Cθ) 0 * ‖y‖ ^ a :=
                mul_le_mul_of_nonneg_left (hpow a ha.le) (le_max_right _ _)
            _ ≤ _ := hKf _ _ (Real.rpow_nonneg hr.le _) le_rfl
        · calc Cθ * (1 + ‖y‖) ^ (2 * a - 1) ≤ max (max Cω Cθ) 0 * (1 + ‖y‖) ^ (2 * a - 1) := by
                gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
            _ ≤ max (max Cω Cθ) 0 * (1 + ‖y‖) ^ (a - 1) :=
                mul_le_mul_of_nonneg_left (hpow2 _ _ (by linarith)) (le_max_right _ _)
            _ ≤ max (max Cω Cθ) 0 * ‖y‖ ^ (a - 1) :=
                mul_le_mul_of_nonneg_left (hpow _ (by linarith)) (le_max_right _ _)
            _ ≤ _ := by rw [hm1]; exact hKf _ _ (by positivity) le_rfl

/-- **The forcing of the strain ODEs along a split** at one time `t ∈ [0, T₀]`: by the identity
`FrozenProfile.Spec.finiteRankRemainderDeriv_eq` the modified tendency of `W₁` is the rescaled
tendency `𝒩` of the solution minus the formal time derivative `T₂` of `Ŵ₂`; `𝒩` vanishes outside
the support of the slice and is `O(|y|)` near the origin, `T₂` is a `C³` combination of the
spatial states that vanishes at the origin and outside the box of the modes. So
`G₁ = 𝒩₁ - T₂,₁ - c̄_ω^N ω₁ - η₁` and `G₂ = 𝒩₂ - T₂,₂ - 2 c̄_ω^N η₁` are continuous on the
quadrant, `O(|y|)` near the origin and `O(|y|^ᾱ₁)` away from it. -/
theorem exists_strainForcing_le {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    ∃ K, 0 ≤ K ∧ ∀ j : Fin 2,
      ContinuousOn (P.strainForcing D.approx (S.remainder t) (S.perturbation t)
        (S.finiteRankPart t) (S.residual t) (S.remainderStream t) (S.stream t) j) quadrant ∧
      (∀ y ∈ quadrant, ‖y‖ < 1 → |P.strainForcing D.approx (S.remainder t) (S.perturbation t)
        (S.finiteRankPart t) (S.residual t) (S.remainderStream t) (S.stream t) j y| ≤ K * ‖y‖) ∧
      (∀ y ∈ quadrant, 1 ≤ ‖y‖ → |P.strainForcing D.approx (S.remainder t) (S.perturbation t)
        (S.finiteRankPart t) (S.residual t) (S.remainderStream t) (S.stream t) j y| ≤
          K * ‖y‖ ^ P.farFieldExponent) := by
  obtain ⟨Rs, hfield, hcoef, -, hstream⟩ := C.separated.exists_separated
  have htL := Icc_subset_lifeSpan hT₀ ht
  set ω : ℝ^2 → ℝ := fun y ↦ S.sol.vorticity y t
  set θ : ℝ^2 → ℝ := fun y ↦ S.sol.temperature y t
  set ψs : ℝ^2 → ℝ := fun y ↦ S.sol.streamFunction y t
  have hω3 : ContDiff ℝ 3 ω := h.contDiff_vorticity htL
  have hθ4 : ContDiff ℝ 4 θ := h.contDiff_temperature htL
  have hψs : ContDiff ℝ 2 ψs := h.solution.regularity.streamFunction_spatial_contDiff htL
  have hsym := h.symmetric htL
  have hcω : HasCompactSupport ω := (h.admissible t htL).vorticity_compact
  have hcθ : HasCompactSupport θ := (h.admissible t htL).temperature_compact
  have hc : ∀ m, ContinuousOn (S.coefficient m) (Icc 0 t) := fun m ↦
    (hS.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.2)
  set a := P.farFieldExponent
  have ha : a < 0 := by have := hP.farFieldExponent_mem.2; linarith
  set β := -a
  have hβ : 0 ≤ β := by simp only [β]; linarith
  have e : ∀ y : ℝ^2, ‖y‖ ^ (-β) = ‖y‖ ^ a := fun y ↦ by simp only [β, neg_neg]
  -- the velocity
  obtain ⟨Cu, -, hCu⟩ := (h.solution.stream t htL).exists_norm_planarStreamVelocity_le hψs
    (hω3.of_le (by norm_num)) hcω hsym.vorticity_odd
  -- the rescaled tendencies of the solution
  have hθ0 : (∂[0] θ) 0 = 0 :=
    hsym.temperature_even.partialDeriv_zero_eq_zero (by simp) (by simp)
      ((hθ4.differentiable (by norm_num)) 0)
  have hθ1 : (∂[1] θ) 0 = 0 := by
    have hray : ∀ τ : ℝ, 0 ≤ τ →
        (0 : ℝ^2) + τ • EuclideanSpace.single 1 (1 : ℝ) ∈ (univ : Set (ℝ^2)) ∧
          θ ((0 : ℝ^2) + τ • EuclideanSpace.single 1 (1 : ℝ)) = 0 := fun τ hτ ↦
      ⟨mem_univ _, hsym.temperature_axis _ (by simp) (by simpa using hτ)⟩
    have := PDE.fderivWithin_apply_eq_zero_of_ray hray
      ((hθ4.differentiable (by norm_num)) 0).differentiableWithinAt
    rw [fderivWithin_univ] at this
    exact this
  have hω0 : ω 0 = 0 := hsym.vorticity_odd.apply_eq_zero (by simp) (by simp)
  set cs := streamStrain (S.stream t)
  obtain ⟨CN, ρN, hCN0, hρN, hN⟩ := exists_rescaledTendency_le (hω3.of_le (by norm_num))
    (hθ4.of_le (by norm_num)) hψs hω0 hθ0 hθ1 hcω hcθ P.spatialRate (P.vorticityRate + cs)
    (P.temperatureRate + 2 * cs) hCu
  -- the formal derivative of the finite-rank part
  set T₂ := D.rangeForcing P S.coefficient t + D.linearPart P S.coefficient t +
    residualOperator P D S.coefficient t
  have hT : ∀ i : Fin 3, ∃ H : ℝ^2 → ℝ, ContDiff ℝ 3 H ∧ ∀ x, T₂.component i x = H x :=
    fun i ↦ Rs.exists_contDiff_tendency hfield hcoef C.spaceTime ht.1 hc i
  choose H₂ hH₂c hH₂ using hT
  have hE := C.spaceTime.hasWeakEvolution
  set L := B.spaceTime.support
  have hH₂0 : ∀ i, H₂ i 0 = 0 := fun i ↦ by
    rw [← hH₂ i 0]
    exact hE.tendency_component_eq_zero ht.1 hc i fun m τ hτ ↦
      (C.spaceTime.vanishes m τ i hτ).apply_zero two_ne_zero
  have hH₂far : ∀ i, ∀ y : ℝ^2, 0 ≤ y 1 → 2 * L < ‖y‖ → H₂ i y = 0 := fun i y hy hyL ↦ by
    rw [← hH₂ i y]
    exact hE.tendency_component_eq_zero ht.1 hc i fun m τ hτ ↦
      C.spaceTime.support.2 m τ i y hτ hy (lt_abs_or_lt_of_two_mul_lt_norm hy hyL)
  set R₁ := max (max ρN (2 * L)) 1
  have hR₁ : 1 ≤ R₁ := le_max_right _ _
  have hlin : ∀ i, ∃ C₂, 0 ≤ C₂ ∧ ∀ y : ℝ^2, ‖y‖ ≤ R₁ → |H₂ i y| ≤ C₂ * ‖y‖ := fun i ↦ by
    obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_le_mul_norm_of_contDiff ((hH₂c i).of_le (by norm_num))
      (hH₂0 i) R₁
    exact ⟨C₂, hC₂0, fun y hy ↦ by simpa [Real.norm_eq_abs] using (hC₂ y hy).2⟩
  choose C₂ hC₂0 hC₂ using hlin
  -- the energy component
  obtain ⟨K₁, hK₁0, hK₁⟩ := hS.exists_remainder_le hP C h hT₀ ht
  -- the identity on the open half-plane
  have hs₁ := hS.streamStrain_remainderStream hP C h hT₀ ht
  have hW₂ : ∀ j, Differentiable ℝ ((S.finiteRankPart t).component j) := fun j ↦ by
    rw [show (S.finiteRankPart t).component j = Rs.remainderField S.coefficient t j from
      Rs.duhamelSum_component_eq ht.1 hc j]
    exact (Rs.contDiff_remainderField hfield _ t j).differentiable (by norm_num)
  have hψ₂ : ContDiffOn ℝ 2 (finiteRankStream P D S.remainder S.perturbation t) {y | 0 ≤ y 1} :=
    (Rs.isHalfPlaneStream_finiteRankPart hstream ht.1 hc).contDiffOn
  have hU := isOpen_upperHalfPlane
  have hid : ∀ y ∈ upperHalfPlane, ∀ i : Fin 3,
      P.modifiedTendency D.approx (S.remainder t) (S.perturbation t) (S.finiteRankPart t)
        (S.residual t) (S.remainderStream t) (S.stream t) i y =
      (P.residual + P.linearizedOperator (S.perturbation t) (S.stream t) +
        nonlinearTerm (S.perturbation t) (S.stream t)).component i y - H₂ i y := fun y hy i ↦ by
    rw [← hH₂ i y]
    exact (hP.finiteRankRemainderDeriv_eq Rs h.solution ht.1 hc htL (hS.eq_sub t ht)
      ((hθ4.of_le (by norm_num)).contDiffOn) hW₂ hψ₂ hs₁
      hP.streamStrain_poissonErrorRemainderStream hy i).symm
  have hN0 : ∀ y ∈ upperHalfPlane,
      (P.residual + P.linearizedOperator (S.perturbation t) (S.stream t) +
        nonlinearTerm (S.perturbation t) (S.stream t)).component 0 y =
      rescaledVorticityTendency P.spatialRate (P.vorticityRate + cs) ω (∂[0] θ) ψs y :=
    fun y hy ↦ hP.residual_add_linearizedOperator_add_nonlinearTerm_omega
      (hω3.of_le (by norm_num)).contDiffOn (hθ4.of_le (by norm_num)).contDiffOn
      hψs.contDiffOn hy
  have hN1 : ∀ y ∈ upperHalfPlane,
      (P.residual + P.linearizedOperator (S.perturbation t) (S.stream t) +
        nonlinearTerm (S.perturbation t) (S.stream t)).component 1 y =
      rescaledEtaTendency P.spatialRate (P.temperatureRate + 2 * cs) (∂[0] θ) (∂[1] θ) ψs y :=
    fun y hy ↦ hP.residual_add_linearizedOperator_add_nonlinearTerm_eta (ω := ω)
      (hθ4.of_le (by norm_num)).contDiffOn hψs.contDiffOn hy
  -- the constants
  set c := P.numericalVorticityRate
  set C₂m := max (C₂ 0) (C₂ 1)
  have hC₂m : ∀ i : Fin 3, i = 0 ∨ i = 1 → C₂ i ≤ C₂m := fun i hi ↦ by
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hC₂m0 : 0 ≤ C₂m := (hC₂0 0).trans (le_max_left _ _)
  have hRpow : 1 ≤ R₁ ^ (1 + β) := Real.one_le_rpow hR₁ (by linarith)
  set K := (CN + C₂m) * R₁ ^ (1 + β) + (2 * |c| + 1) * K₁
  have hK0 : 0 ≤ K := by positivity
  have hW₁c : ∀ i : Fin 3, ContinuousOn ((S.remainder t).component i) quadrant := fun i ↦
    (hS.contDiffOn_remainder hP C h hT₀ ht i).continuousOn.mono fun y hy ↦ le_of_lt hy.2
  have hη : ContDiff ℝ 1 (∂[0] θ) := contDiff_partialDeriv (n := 1) (hθ4.of_le (by norm_num)) 0
  have hξ : Continuous (∂[1] θ) :=
    (contDiff_partialDeriv (n := 1) (hθ4.of_le (by norm_num)) 1).continuous
  have hNc0 := continuous_rescaledVorticityTendency (hω3.of_le (by norm_num)) hη.continuous hψs
    P.spatialRate (P.vorticityRate + cs)
  have hNc1 := continuous_rescaledEtaTendency hη hξ hψs P.spatialRate (P.temperatureRate + 2 * cs)
  -- the bound of `𝒩 - T₂` for `|y| ≥ 1`
  have hfarN : ∀ y ∈ quadrant, 1 ≤ ‖y‖ → ∀ (N : ℝ) (i : Fin 3), i = 0 ∨ i = 1 →
      |N| ≤ CN * ‖y‖ → (ρN < ‖y‖ → N = 0) →
      |N - H₂ i y| ≤ (CN + C₂m) * R₁ ^ (1 + β) * ‖y‖ ^ (-β) := by
    intro y hy hy1 N i hi hNb hN0
    have hr : 0 < ‖y‖ := by linarith
    by_cases hyR : ‖y‖ ≤ R₁
    · have e := (le_rpow_mul_rpow_neg hβ hr hyR).1
      calc |N - H₂ i y| ≤ |N| + |H₂ i y| := abs_sub _ _
        _ ≤ CN * ‖y‖ + C₂m * ‖y‖ :=
            add_le_add hNb ((hC₂ i y hyR).trans (mul_le_mul_of_nonneg_right (hC₂m i hi)
              (norm_nonneg _)))
        _ = (CN + C₂m) * ‖y‖ := by ring
        _ ≤ (CN + C₂m) * (R₁ ^ (1 + β) * ‖y‖ ^ (-β)) := by gcongr
        _ = _ := by ring
    · push Not at hyR
      have h1 : ρN < ‖y‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hyR
      have h2 : 2 * L < ‖y‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hyR
      rw [hN0 h1, hH₂far i y (le_of_lt hy.2) h2, sub_zero, abs_zero]
      positivity
  have hj0 : ContinuousOn (P.strainForcing D.approx (S.remainder t) (S.perturbation t)
        (S.finiteRankPart t) (S.residual t) (S.remainderStream t) (S.stream t) 0) quadrant ∧
      (∀ y ∈ quadrant, ‖y‖ < 1 → |P.strainForcing D.approx (S.remainder t) (S.perturbation t)
        (S.finiteRankPart t) (S.residual t) (S.remainderStream t) (S.stream t) 0 y| ≤ K * ‖y‖) ∧
      (∀ y ∈ quadrant, 1 ≤ ‖y‖ → |P.strainForcing D.approx (S.remainder t) (S.perturbation t)
        (S.finiteRankPart t) (S.residual t) (S.remainderStream t) (S.stream t) 0 y| ≤
          K * ‖y‖ ^ (-β)) := by
    -- `G₁ = 𝒩₁ - T₂,₁ - c̄_ω^N ω₁ - η₁`
    have hG : ∀ y ∈ quadrant, P.strainForcing D.approx (S.remainder t) (S.perturbation t)
        (S.finiteRankPart t) (S.residual t) (S.remainderStream t) (S.stream t) 0 y =
        (rescaledVorticityTendency P.spatialRate (P.vorticityRate + cs) ω (∂[0] θ) ψs y -
          H₂ 0 y) - c * (S.remainder t).omega y - (S.remainder t).eta y := fun y hy ↦ by
      simp only [FrozenProfile.strainForcing, Matrix.cons_val_zero]
      rw [hid y hy.2 0, hN0 y hy.2]
    refine ⟨?_, fun y hy hy1 ↦ ?_, fun y hy hy1 ↦ ?_⟩
    · refine ContinuousOn.congr ?_ hG
      exact (((hNc0.continuousOn.sub (hH₂c 0).continuous.continuousOn).sub
        (continuousOn_const.mul (hW₁c 0))).sub (hW₁c 1))
    · rw [hG y hy]
      have hω₁ : |(S.remainder t).omega y| ≤ K₁ * ‖y‖ := ((hK₁ 0).1 y hy hy1).1
      have hη₁ : |(S.remainder t).eta y| ≤ K₁ * ‖y‖ := ((hK₁ 1).1 y hy hy1).1
      have hNb := (hN y hy).1
      have hHb := hC₂ 0 y (hy1.le.trans hR₁)
      have hcK : (|c| + 1) * K₁ ≤ (2 * |c| + 1) * K₁ := by
        gcongr; linarith [abs_nonneg c]
      have hNK : (CN + C₂m) ≤ (CN + C₂m) * R₁ ^ (1 + β) :=
        le_mul_of_one_le_right (by positivity) hRpow
      calc |rescaledVorticityTendency P.spatialRate (P.vorticityRate + cs) ω (∂[0] θ) ψs y -
            H₂ 0 y - c * (S.remainder t).omega y - (S.remainder t).eta y| ≤
            |rescaledVorticityTendency P.spatialRate (P.vorticityRate + cs) ω (∂[0] θ) ψs y| +
              |H₂ 0 y| + |c| * |(S.remainder t).omega y| + |(S.remainder t).eta y| := by
            refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
              (add_le_add (abs_sub _ _) (le_of_eq (abs_mul _ _)))) le_rfl)
        _ ≤ CN * ‖y‖ + C₂m * ‖y‖ + |c| * (K₁ * ‖y‖) + K₁ * ‖y‖ := by
            gcongr
            exact hHb.trans (mul_le_mul_of_nonneg_right (hC₂m 0 (Or.inl rfl)) (norm_nonneg _))
        _ = (CN + C₂m) * ‖y‖ + (|c| + 1) * K₁ * ‖y‖ := by ring
        _ ≤ (CN + C₂m) * R₁ ^ (1 + β) * ‖y‖ + (2 * |c| + 1) * K₁ * ‖y‖ := by gcongr
        _ = K * ‖y‖ := by ring
    · rw [hG y hy]
      have hω₁ : |(S.remainder t).omega y| ≤ K₁ * ‖y‖ ^ (-β) := by
        rw [e]; exact ((hK₁ 0).2 y hy hy1).1
      have hη₁ : |(S.remainder t).eta y| ≤ K₁ * ‖y‖ ^ (-β) := by
        rw [e]; exact ((hK₁ 1).2 y hy hy1).1
      have hNH := hfarN y hy hy1 _ 0 (Or.inl rfl) (hN y hy).1 fun h ↦ (hN y hy).2.2 h |>.1
      have hcK : (|c| + 1) * K₁ ≤ (2 * |c| + 1) * K₁ := by
        gcongr; linarith [abs_nonneg c]
      calc |rescaledVorticityTendency P.spatialRate (P.vorticityRate + cs) ω (∂[0] θ) ψs y -
            H₂ 0 y - c * (S.remainder t).omega y - (S.remainder t).eta y| ≤
            |rescaledVorticityTendency P.spatialRate (P.vorticityRate + cs) ω (∂[0] θ) ψs y -
              H₂ 0 y| + |c| * |(S.remainder t).omega y| + |(S.remainder t).eta y| := by
            refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
              (add_le_add le_rfl (le_of_eq (abs_mul _ _)))) le_rfl)
        _ ≤ (CN + C₂m) * R₁ ^ (1 + β) * ‖y‖ ^ (-β) + |c| * (K₁ * ‖y‖ ^ (-β)) +
              K₁ * ‖y‖ ^ (-β) := by gcongr
        _ = (CN + C₂m) * R₁ ^ (1 + β) * ‖y‖ ^ (-β) + (|c| + 1) * K₁ * ‖y‖ ^ (-β) := by ring
        _ ≤ (CN + C₂m) * R₁ ^ (1 + β) * ‖y‖ ^ (-β) + (2 * |c| + 1) * K₁ * ‖y‖ ^ (-β) := by
            gcongr
        _ = K * ‖y‖ ^ (-β) := by ring
  have hj1 : ContinuousOn (P.strainForcing D.approx (S.remainder t) (S.perturbation t)
        (S.finiteRankPart t) (S.residual t) (S.remainderStream t) (S.stream t) 1) quadrant ∧
      (∀ y ∈ quadrant, ‖y‖ < 1 → |P.strainForcing D.approx (S.remainder t) (S.perturbation t)
        (S.finiteRankPart t) (S.residual t) (S.remainderStream t) (S.stream t) 1 y| ≤ K * ‖y‖) ∧
      (∀ y ∈ quadrant, 1 ≤ ‖y‖ → |P.strainForcing D.approx (S.remainder t) (S.perturbation t)
        (S.finiteRankPart t) (S.residual t) (S.remainderStream t) (S.stream t) 1 y| ≤
          K * ‖y‖ ^ (-β)) := by
    -- `G₂ = 𝒩₂ - T₂,₂ - 2 c̄_ω^N η₁`
    have hG : ∀ y ∈ quadrant, P.strainForcing D.approx (S.remainder t) (S.perturbation t)
        (S.finiteRankPart t) (S.residual t) (S.remainderStream t) (S.stream t) 1 y =
        (rescaledEtaTendency P.spatialRate (P.temperatureRate + 2 * cs) (∂[0] θ) (∂[1] θ) ψs y -
          H₂ 1 y) - 2 * c * (S.remainder t).eta y := fun y hy ↦ by
      simp only [FrozenProfile.strainForcing, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hid y hy.2 1, hN1 y hy.2]
    refine ⟨?_, fun y hy hy1 ↦ ?_, fun y hy hy1 ↦ ?_⟩
    · refine ContinuousOn.congr ?_ hG
      exact ((hNc1.continuousOn.sub (hH₂c 1).continuous.continuousOn).sub
        (continuousOn_const.mul (hW₁c 1)))
    · rw [hG y hy]
      have hη₁ : |(S.remainder t).eta y| ≤ K₁ * ‖y‖ := ((hK₁ 1).1 y hy hy1).1
      have hNb := (hN y hy).2.1
      have hHb := hC₂ 1 y (hy1.le.trans hR₁)
      have hcK : 2 * |c| * K₁ ≤ (2 * |c| + 1) * K₁ := by gcongr; linarith
      calc |rescaledEtaTendency P.spatialRate (P.temperatureRate + 2 * cs) (∂[0] θ) (∂[1] θ)
              ψs y - H₂ 1 y - 2 * c * (S.remainder t).eta y| ≤
            |rescaledEtaTendency P.spatialRate (P.temperatureRate + 2 * cs) (∂[0] θ) (∂[1] θ)
              ψs y| + |H₂ 1 y| + 2 * |c| * |(S.remainder t).eta y| := by
            refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_of_eq ?_))
            rw [abs_mul, abs_mul, abs_two]
        _ ≤ CN * ‖y‖ + C₂m * ‖y‖ + 2 * |c| * (K₁ * ‖y‖) := by
            gcongr
            exact hHb.trans (mul_le_mul_of_nonneg_right (hC₂m 1 (Or.inr rfl)) (norm_nonneg _))
        _ = (CN + C₂m) * ‖y‖ + 2 * |c| * K₁ * ‖y‖ := by ring
        _ ≤ (CN + C₂m) * R₁ ^ (1 + β) * ‖y‖ + (2 * |c| + 1) * K₁ * ‖y‖ := by
            gcongr
            · exact le_mul_of_one_le_right (by positivity) hRpow
        _ = K * ‖y‖ := by ring
    · rw [hG y hy]
      have hη₁ : |(S.remainder t).eta y| ≤ K₁ * ‖y‖ ^ (-β) := by
        rw [e]; exact ((hK₁ 1).2 y hy hy1).1
      have hNH := hfarN y hy hy1 _ 1 (Or.inr rfl) (hN y hy).2.1 fun h ↦ (hN y hy).2.2 h |>.2
      calc |rescaledEtaTendency P.spatialRate (P.temperatureRate + 2 * cs) (∂[0] θ) (∂[1] θ)
              ψs y - H₂ 1 y - 2 * c * (S.remainder t).eta y| ≤
            |rescaledEtaTendency P.spatialRate (P.temperatureRate + 2 * cs) (∂[0] θ) (∂[1] θ)
              ψs y - H₂ 1 y| + 2 * |c| * |(S.remainder t).eta y| := by
            refine (abs_sub _ _).trans (add_le_add le_rfl (le_of_eq ?_))
            rw [abs_mul, abs_mul, abs_two]
        _ ≤ (CN + C₂m) * R₁ ^ (1 + β) * ‖y‖ ^ (-β) + 2 * |c| * (K₁ * ‖y‖ ^ (-β)) := by gcongr
        _ ≤ (CN + C₂m) * R₁ ^ (1 + β) * ‖y‖ ^ (-β) + (2 * |c| + 1) * K₁ * ‖y‖ ^ (-β) := by
            have : 0 ≤ ‖y‖ ^ (-β) := Real.rpow_nonneg (norm_nonneg _) _
            nlinarith [abs_nonneg c]
        _ = K * ‖y‖ ^ (-β) := by ring
  simp only [e] at hj0 hj1
  refine ⟨K, hK0, fun j ↦ ?_⟩
  fin_cases j
  exacts [hj0, hj1]

/-- **The strain pairings along a split are regular** (the conditions `IsStrainRegular` of the
integration by parts and of the bound of the strain forcing), at every time `t ∈ [0, T₀]` and for
every weight `q` of the strain pairings, without the bootstrap premise: the energy component and
the forcing are `O(|y|)` at the origin and decay like the profile, and the transport velocity
`c̄_l x + ū^N + U = c̄_l x + u(ω(t))` grows at most linearly. It removes the hypothesis
`IsStrainRegular` from the bootstrap. Proof: `FrozenProfile.Spec.isStrainRegular_of_bounds` with
`exists_remainder_le`, `exists_strainForcing_le` and the linear growth of the velocity. -/
theorem isStrainRegular {t : ℝ} (ht : t ∈ Icc 0 S.horizon) {q : ℝ^2 → ℝ}
    (hq : IsStrainWeight q) (j : Fin 2) :
    P.IsStrainRegular D.approx (S.remainder t) (S.perturbation t) (S.finiteRankPart t)
      (S.residual t) (S.remainderStream t) (S.stream t) q j := by
  have htL := Icc_subset_lifeSpan hT₀ ht
  have hψs : ContDiff ℝ 2 fun y ↦ S.sol.streamFunction y t :=
    h.solution.regularity.streamFunction_spatial_contDiff htL
  obtain ⟨Cu, hCu0, hCu⟩ := (h.solution.stream t htL).exists_norm_planarStreamVelocity_le hψs
    ((h.contDiff_vorticity htL).of_le (by norm_num)) (h.admissible t htL).vorticity_compact
    (h.symmetric htL).vorticity_odd
  have hb : ∀ y ∈ quadrant, ‖P.totalVelocityField (S.stream t) y‖ ≤ Cu * ‖y‖ := by
    intro y hy
    have e := h.modifiedTransport_eq hP htL (le_of_lt hy.2)
    rw [← h.planarStreamVelocity_eq htL (le_of_lt hy.2)] at e
    have e' : P.totalVelocityField (S.stream t) y =
        planarStreamVelocity (fun y ↦ S.sol.streamFunction y t) y := by
      unfold FrozenProfile.modifiedTransport FrozenProfile.numericalTransport at e
      unfold FrozenProfile.totalVelocityField
      rw [add_assoc] at e
      exact add_left_cancel e
    rw [e']
    exact hCu y hy
  obtain ⟨K₁, hK₁0, hK₁⟩ := hS.exists_remainder_le hP C h hT₀ ht
  obtain ⟨K₂, hK₂0, hK₂⟩ := hS.exists_strainForcing_le hP C h hT₀ ht
  have hβ : 0 < -P.farFieldExponent := by have := hP.farFieldExponent_mem.2; linarith
  obtain ⟨hGc, hGn, hGf⟩ := hK₂ j
  have hK : K₁ ≤ max K₁ K₂ := le_max_left _ _
  have hK' : K₂ ≤ max K₁ K₂ := le_max_right _ _
  have e : ∀ y : ℝ^2, ‖y‖ ^ (-(-P.farFieldExponent)) = ‖y‖ ^ P.farFieldExponent := fun y ↦ by
    rw [neg_neg]
  refine hP.isStrainRegular_of_bounds hq (C := max K₁ K₂)
    (((hS.contDiffOn_remainder hP C h hT₀ ht j.castSucc).of_le (by norm_num)).mono
      fun y hy ↦ le_of_lt hy.2)
    (hψs.contDiffOn.sub (hP.streamFunction_regular.of_le (by norm_num))) hβ hCu0 hb
    (fun y hy hy1 ↦ ((hK₁ j).1 y hy hy1).1.trans (by gcongr))
    (fun y hy hy1 ↦ by rw [e]; exact ((hK₁ j).2 y hy hy1).1.trans (by gcongr))
    (fun y hy hy1 ↦ ((hK₁ j).1 y hy hy1).2.trans hK)
    (fun y hy hy1 ↦ by rw [e]; exact ((hK₁ j).2 y hy hy1).2.trans (by gcongr))
    hGc (fun y hy hy1 ↦ (hGn y hy hy1).trans (by gcongr))
    (fun y hy hy1 ↦ by rw [e]; exact (hGf y hy hy1).trans (by gcongr))

/-- **The strain pairings are regular at every time of the horizon**: the pairings of `ω₁` and
`η₁` with the weights `χ_ode` and `1` of (5.68) and (5.78) satisfy `IsStrainRegular`. -/
theorem strainRegular {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    P.IsStrainRegular D.approx (S.remainder t) (S.perturbation t) (S.finiteRankPart t)
        (S.residual t) (S.remainderStream t) (S.stream t) odeCutoff 0 ∧
      P.IsStrainRegular D.approx (S.remainder t) (S.perturbation t) (S.finiteRankPart t)
        (S.residual t) (S.remainderStream t) (S.stream t) odeCutoff 1 ∧
      P.IsStrainRegular D.approx (S.remainder t) (S.perturbation t) (S.finiteRankPart t)
        (S.residual t) (S.remainderStream t) (S.stream t) 1 0 ∧
      P.IsStrainRegular D.approx (S.remainder t) (S.perturbation t) (S.finiteRankPart t)
        (S.residual t) (S.remainderStream t) (S.stream t) 1 1 :=
  ⟨hS.isStrainRegular hP C h hT₀ ht isStrainWeight_odeCutoff 0,
    hS.isStrainRegular hP C h hT₀ ht isStrainWeight_odeCutoff 1,
    hS.isStrainRegular hP C h hT₀ ht isStrainWeight_one 0,
    hS.isStrainRegular hP C h hT₀ ht isStrainWeight_one 1⟩

end SplitHistory.IsSplit

end History

end Boussinesq.BoundaryBlowup
