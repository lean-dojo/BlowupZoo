/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.WallJets
public import EulerBlowup.Boundary.Stability.TruncatedProfile
public import EulerBlowup.Boundary.Stability.ProfileStream
public import BoussinesqBlowup.Boundary.FiniteRank.ProfileJets
public import PDE.Fluid.Boussinesq.VorticityStream.OriginJetProducts
public import PDE.Fluid.Boussinesq.VorticityStream.OriginJetUniqueness
import PDE.FDeriv.Calculus

/-!
# The jets at the wall point of the 3D residual and of the 3D linearization

## Motivation

The coefficients of the nonlinear modes are second derivatives at the wall point `x = 0` of the
residual of the profile and of the linear operator on the finite-rank part. What are these
derivatives for the 3D residual and the 3D operator, in terms of the jets of the profile, of
the state and of the strains? (step 4 of the Euler outline, the jets of Part I, Section 6.4.5
after (6.87) and Section 6.4.9; question `bb-euler`)

## The idea

Chen and Hou, Part I, Section 6.4.5 (after (6.87)) and Section 6.4.9, compare the jets
`D²ₖ = (∂_xy, ∂_xy, ∂_xx)` at the origin of the residual `F̄` of the truncated profile and of the
linearization `𝓛` of the rescaled 3D Euler system with those of 2D Boussinesq. Near the wall point
the 3D velocity of a stream `φ` at the scale `c` is the planar velocity of `φ` plus
`(c/r) φ e₀`, `r = 1 - c y`, and the truncated profile is `(ω̄, m_ν + θ̄)`. So the 3D operators
are the Boussinesq tendencies of PDEAtlas (`Boussinesq.rescaledVorticityTendency` and its
companions) for the localized stream (`cutoffStream`) plus products with factors depending only
on `y`, whose jets this file computes (`tendsto_mixedDeriv_vertical_mul` and its companions).
The jets are limits from the open upper half-plane: each operator is first written near the wall
point as a Boussinesq tendency plus corrections (`rescaledResidual_omega_eqOn`,
`rescaledLinearization_omega_eqOn` and their companions), then the limit of each term is taken.
The corrections are products of a jet stream with an odd field, for which `∂ₓ²(ψ f) → 0` and
`∂ₓ∂ᵧ∂ₓ(ψ f) → -2 s fₓ` when `ψ_xy → -s` (`tendsto_xxDeriv_mul_of_isJetStream`,
`tendsto_xyxDeriv_mul_of_isJetStream`). The result is the Boussinesq jet with the 3D rate and
the 3D strain and, in the first residual jet, the term `4 c θ̄_xx(0)` of the factor
`r⁻⁴ = 1 + 4 c y + O(y²)`.

## Main results

* `tendsto_mixedDeriv_rescaledResidual_omega`: the first residual jet,
  `(c̄_ω,E - 2 c̄_l) ω̄_xy(0) - ω̄_x(0)² + θ̄_xyx(0) + 4 c θ̄_xx(0)` (all profiles with `P.Spec`,
  all truncation cutoffs, `ν > 0`, scales `c > 0` and rescaled streams `Ψ` of the truncated
  profile).
* `tendsto_mixedDeriv_rescaledResidual_eta`, `tendsto_xxDeriv_rescaledResidual_xi`: the other
  two residual jets, both `(2 c̄_ω,E - 2 c̄_l - u_x(0)) θ̄_xyx(0) - 2 ω̄_x(0) θ̄_xx(0)` (the same
  scope).
* `IsQuadraticJetState` (definition): a state that vanishes to first order at the wall point
  with the symmetry of the modes.
* `tendsto_mixedDeriv_rescaledLinearization_omega`,
  `tendsto_mixedDeriv_rescaledLinearization_eta`, `tendsto_xxDeriv_rescaledLinearization_xi`:
  the jets of `𝓛 G` for a state `G` with `IsQuadraticJetState`, in terms of the jets of `G`, of
  the profile and of the strains `u_x(Ψ)(0)`, `u_x(φ)(0)` (the same scope, all such states).
* `tendsto_mixedDeriv_add`, `tendsto_mixedDeriv_sub`, `tendsto_mixedDeriv_congr_ball`: jets of
  sums near the wall point and of functions that agree near it.
* `tendsto_mixedDeriv_vertical_mul`, `tendsto_xxDeriv_vertical_mul`: products with a factor
  `K(y)`.
* `exists_contDiff_hasCompactSupport_eqOn`: a compactly supported global extension of a datum
  of class `C^k` on the closed upper half-plane.
* `IsRescaledStream.cutoffStream_jets`: the localized stream of the cell is a jet stream with
  `φ_xy → -u_x(0)` and `φ_xyy → -(gₓ + c u_x(0))`.
* `Boussinesq.IsSmoothToBoundary.eventually_contDiffAt` and the four theorems
  `Boussinesq.IsSmoothToBoundary.rescaledVorticityTendency` to
  `Boussinesq.IsSmoothToBoundary.rescaledXiTendency`: regularity near the wall point.

## Relations

The localized stream `cutoffStream` and its identities are in `LocalTheory/WallJets.lean`. The
jets of the profile are those of `BoussinesqBlowup/Boundary/FiniteRank/ProfileJets.lean`
(`FrozenProfile.Spec.tendsto_mixedDeriv_vorticity` and its companions); the Boussinesq residual
jets `FrozenProfile.Spec.tendsto_mixedDeriv_residual_omega` and
`FrozenProfile.Spec.tendsto_mixedDeriv_residual_eta` are the planar counterparts. The truncated
profile near the origin is described in `TruncatedProfile.lean`. The jets of products with a
jet stream are those of PDEAtlas.

`JetIdentity.lean` uses the six jets for the identity of the residual jets
(`residualJetIdentity_of_certificates`). `FiniteRankComparison.lean` uses the jets of the
linearization, and `ResidualComparison.lean` those of the residual, for the jet-corrected
differences. `PlanarJets.lean`, `RemainderJets.lean` and `OriginJetEvolution.lean` use the
lemmas on sums and regularity.

## What stays open

Nothing in this module. The jets are limits from the open upper half-plane; no derivative at
the wall point itself is claimed.
-/

@[expose] public noncomputable section

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common
open SobolevSpace.Approximation (radialCutoff radialCutoff_contDiff radialCutoff_eq_one
  radialCutoff_hasCompactSupport)
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-! ### Jets of sums -/

section Sums

variable {f g : ℝ^2 → ℝ}

/-- **Second-order jets of a sum** at the wall point, for summands that are `C²` near it in the
open upper half-plane. -/
theorem tendsto_mixedDeriv_add (a b : Fin 2)
    (hf : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2 f x)
    (hg : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2 g x) {A B : ℝ}
    (h₁ : Tendsto (∂[b] (∂[a] f)) (𝓝[upperHalfPlane] 0) (𝓝 A))
    (h₂ : Tendsto (∂[b] (∂[a] g)) (𝓝[upperHalfPlane] 0) (𝓝 B)) :
    Tendsto (∂[b] (∂[a] (fun x ↦ f x + g x))) (𝓝[upperHalfPlane] 0) (𝓝 (A + B)) := by
  refine (h₁.add h₂).congr' ?_
  filter_upwards [hf, hg] with x hfx hgx
  exact (secondPartialDeriv_add b a hfx hgx).symm

/-- **Second-order jets of a difference** at the wall point. -/
theorem tendsto_mixedDeriv_sub (a b : Fin 2)
    (hf : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2 f x)
    (hg : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2 g x) {A B : ℝ}
    (h₁ : Tendsto (∂[b] (∂[a] f)) (𝓝[upperHalfPlane] 0) (𝓝 A))
    (h₂ : Tendsto (∂[b] (∂[a] g)) (𝓝[upperHalfPlane] 0) (𝓝 B)) :
    Tendsto (∂[b] (∂[a] (fun x ↦ f x - g x))) (𝓝[upperHalfPlane] 0) (𝓝 (A - B)) := by
  refine (h₁.sub h₂).congr' ?_
  filter_upwards [hf, hg] with x hfx hgx
  exact (secondPartialDeriv_sub b a hfx hgx).symm

/-- A function smooth up to the boundary is `C^k` near every point of the open half-plane. -/
theorem _root_.Boussinesq.IsSmoothToBoundary.eventually_contDiffAt {k : ℕ}
    (hf : IsSmoothToBoundary k f) :
    ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ k f x := by
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hf.contDiffOn.contDiffAt (isOpen_upperHalfPlane.mem_nhds hx)

/-- Second-order jets transfer between functions that agree near the wall point. -/
theorem tendsto_mixedDeriv_congr_ball {ρ : ℝ} (hρ : 0 < ρ)
    (h : EqOn f g (upperHalfPlane ∩ ball 0 ρ)) (a b : Fin 2) {A : ℝ}
    (hg : Tendsto (∂[b] (∂[a] g)) (𝓝[upperHalfPlane] 0) (𝓝 A)) :
    Tendsto (∂[b] (∂[a] f)) (𝓝[upperHalfPlane] 0) (𝓝 A) := by
  have hU : IsOpen (upperHalfPlane ∩ ball (0 : ℝ^2) ρ) := isOpen_upperHalfPlane.inter isOpen_ball
  have h2 := eqOn_partialDeriv hU (eqOn_partialDeriv hU h a) b
  refine hg.congr' ?_
  filter_upwards [inter_mem_nhdsWithin upperHalfPlane (ball_mem_nhds (0 : ℝ^2) hρ)] with x hx
  exact (h2 hx).symm

/-- An equality that holds eventually near the wall point in the open upper half-plane holds on
the open upper half-plane inside a disc. -/
theorem eqOn_ball_of_eventually (h : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), f x = g x) :
    ∃ ε > 0, EqOn f g (upperHalfPlane ∩ ball 0 ε) := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
  exact ⟨ε, hε, fun x hx ↦ hsub ⟨hx.2, hx.1⟩⟩

/-- Regularity near the wall point transfers between functions that agree near it. -/
theorem eventually_contDiffAt_of_eqOn_ball {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : EqOn f g (upperHalfPlane ∩ ball 0 ρ))
    (hg : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ k g x) :
    ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ k f x := by
  have hU : IsOpen (upperHalfPlane ∩ ball (0 : ℝ^2) ρ) := isOpen_upperHalfPlane.inter isOpen_ball
  filter_upwards [hg, inter_mem_nhdsWithin upperHalfPlane (ball_mem_nhds (0 : ℝ^2) hρ)]
    with x hx hxU
  exact hx.congr_of_eventuallyEq (eventuallyEq_of_mem (hU.mem_nhds hxU) h)

end Sums

/-! ### Factors depending on the vertical coordinate -/

section Vertical

variable {K : ℝ → ℝ} {f : ℝ^2 → ℝ}

private theorem eventually_contDiffAt_K (hK : ContDiffAt ℝ 3 K 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 K t :=
  hK.eventually (by simp)

private theorem tendsto_comp_coord_one {h : ℝ → ℝ} (hh : ContinuousAt h 0) :
    Tendsto (fun x : ℝ^2 ↦ h (x 1)) (𝓝[upperHalfPlane] 0) (𝓝 (h 0)) :=
  hh.tendsto.comp (tendsto_coord_upperHalfPlane 1)

/-- `∂ᵧ(K(y) f) = K'(y) f + K(y) ∂ᵧf`. -/
theorem partialDeriv_one_mul_of_vertical {x : ℝ^2} (hK : DifferentiableAt ℝ K (x 1))
    (hf : DifferentiableAt ℝ f x) :
    (∂[(1 : Fin 2)] (fun y ↦ K (y 1) * f y)) x =
      deriv K (x 1) * f x + K (x 1) * (∂[(1 : Fin 2)] f) x := by
  have hc : DifferentiableAt ℝ (fun y : ℝ^2 ↦ K (y 1)) x :=
    hK.comp x (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  rw [partialDeriv_mul hc hf, partialDeriv_comp_coord (1 : Fin 2) (1 : Fin 2) hK]
  simp

/-- The mixed derivative of the zero function tends to zero at the wall point. -/
theorem tendsto_mixedDeriv_zero :
    Tendsto (∂[0] (∂[1] (fun _ : ℝ^2 ↦ (0 : ℝ)))) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  have h1 : (∂[(1 : Fin 2)] (fun _ : ℝ^2 ↦ (0 : ℝ))) = fun _ ↦ 0 := by
    funext x
    simp [partialDeriv]
  have : ∂[0] (∂[1] (fun _ : ℝ^2 ↦ (0 : ℝ))) = fun _ ↦ 0 := by
    rw [h1]
    funext x
    simp [partialDeriv]
  rw [this]
  exact tendsto_const_nhds

/-- **The mixed derivative of a vertical factor times a function**:
`∂ₓ∂ᵧ(K(y) f) → K'(0) fₓ + K(0) f_xy`. -/
theorem tendsto_mixedDeriv_vertical_mul (hK : ContDiffAt ℝ 3 K 0)
    (hf : IsSmoothToBoundary 2 f) {fx fxy : ℝ}
    (hfx : Tendsto (∂[0] f) (𝓝[upperHalfPlane] 0) (𝓝 fx))
    (hfxy : Tendsto (∂[0] (∂[1] f)) (𝓝[upperHalfPlane] 0) (𝓝 fxy)) :
    Tendsto (∂[0] (∂[1] (fun x ↦ K (x 1) * f x))) (𝓝[upperHalfPlane] 0)
      (𝓝 (deriv K 0 * fx + K 0 * fxy)) := by
  have hK' : ContinuousAt (deriv K) 0 := (hK.derivWithin (m := 2) (by norm_num)).continuousAt
  refine (((tendsto_comp_coord_one hK').mul hfx).add
    ((tendsto_comp_coord_one hK.continuousAt).mul hfxy)).congr' ?_
  filter_upwards [eventually_mem_nhds_coord_one (eventually_contDiffAt_K hK),
    self_mem_nhdsWithin] with x hx hxU
  -- the vertical derivative near `x`
  have hev : (fun y ↦ (∂[(1 : Fin 2)] (fun z ↦ K (z 1) * f z)) y) =ᶠ[𝓝 x]
      fun y ↦ deriv K (y 1) * f y + K (y 1) * (∂[(1 : Fin 2)] f) y := by
    filter_upwards [hx] with y hy
    exact partialDeriv_one_mul_of_vertical (hy.2.differentiableAt (by norm_num))
      (hf.differentiableAt [] (by norm_num) hy.1)
  have hKx := hx.self_of_nhds.2
  have hKx' : DifferentiableAt ℝ (deriv K) (x 1) :=
    (hKx.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hd1 : DifferentiableAt ℝ (fun y : ℝ^2 ↦ deriv K (y 1) * f y) x :=
    (hKx'.fun_comp' x
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt).fun_mul
      (hf.differentiableAt [] (by norm_num) hxU)
  have hd2 : DifferentiableAt ℝ (fun y : ℝ^2 ↦ K (y 1) * (∂[(1 : Fin 2)] f) y) x :=
    ((hKx.differentiableAt (by norm_num)).fun_comp' x
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt).fun_mul
      (hf.differentiableAt [1] (by norm_num) hxU)
  have e := partialDeriv_eq_of_fderiv_eq (hev.fderiv_eq (𝕜 := ℝ)) (0 : Fin 2)
  symm
  change (∂[(0 : Fin 2)] (fun y ↦ (∂[(1 : Fin 2)] (fun z ↦ K (z 1) * f z)) y)) x = _
  rw [e, partialDeriv_add hd1 hd2,
    partialDeriv_zero_mul_of_vertical (f := f) hKx' (hf.differentiableAt [] (by norm_num) hxU),
    partialDeriv_zero_mul_of_vertical (f := ∂[1] f) (hKx.differentiableAt (by norm_num))
      (hf.differentiableAt [1] (by norm_num) hxU)]

/-- **The second horizontal derivative of a vertical factor times a function**:
`∂ₓ²(K(y) f) → K(0) f_xx`. -/
theorem tendsto_xxDeriv_vertical_mul (hK : ContDiffAt ℝ 3 K 0)
    (hf : IsSmoothToBoundary 2 f) {fxx : ℝ}
    (hfxx : Tendsto (∂[0] (∂[0] f)) (𝓝[upperHalfPlane] 0) (𝓝 fxx)) :
    Tendsto (∂[0] (∂[0] (fun x ↦ K (x 1) * f x))) (𝓝[upperHalfPlane] 0) (𝓝 (K 0 * fxx)) := by
  refine ((tendsto_comp_coord_one hK.continuousAt).mul hfxx).congr' ?_
  filter_upwards [eventually_mem_nhds_coord_one (eventually_contDiffAt_K hK),
    self_mem_nhdsWithin] with x hx hxU
  have hev : (fun y ↦ (∂[(0 : Fin 2)] (fun z ↦ K (z 1) * f z)) y) =ᶠ[𝓝 x]
      fun y ↦ K (y 1) * (∂[(0 : Fin 2)] f) y := by
    filter_upwards [hx] with y hy
    exact partialDeriv_zero_mul_of_vertical (hy.2.differentiableAt (by norm_num))
      (hf.differentiableAt [] (by norm_num) hy.1)
  have e := partialDeriv_eq_of_fderiv_eq (hev.fderiv_eq (𝕜 := ℝ)) (0 : Fin 2)
  symm
  change (∂[(0 : Fin 2)] (fun y ↦ (∂[(0 : Fin 2)] (fun z ↦ K (z 1) * f z)) y)) x = _
  rw [e, partialDeriv_zero_mul_of_vertical (f := ∂[0] f)
    (hx.self_of_nhds.2.differentiableAt (by norm_num)) (hf.differentiableAt [0] (by norm_num) hxU)]

/-- A vertical factor times a function `C^k` up to the boundary, `k ≤ 3`, is `C^k` near the wall
point. -/
theorem eventually_contDiffAt_vertical_mul {k : ℕ} (hk : k ≤ 3) (hK : ContDiffAt ℝ 3 K 0)
    (hf : IsSmoothToBoundary k f) :
    ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ k (fun x ↦ K (x 1) * f x) x := by
  filter_upwards [eventually_mem_nhds_coord_one (eventually_contDiffAt_K hK),
    hf.eventually_contDiffAt] with x hx hfx
  exact ((hx.self_of_nhds.2.of_le (by exact_mod_cast hk)).comp x
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.contDiffAt).mul hfx

end Vertical

/-! ### Compactly supported extensions and the localized streams -/

section Streams

variable {c : ℝ} {g φ : ℝ^2 → ℝ}

/-- **A compactly supported global extension** of a datum of class `C^k`, `k ≥ 1`, on the closed
upper half-plane that vanishes there beyond the radius `R`. -/
theorem exists_contDiff_hasCompactSupport_eqOn {k : ℕ} (hk : 1 ≤ k) {f : ℝ^2 → ℝ}
    (hf : ContDiffOn ℝ k f H̄) {R : ℝ} (hR : 0 < R)
    (h0 : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → f x = 0) :
    ∃ g : ℝ^2 → ℝ, ContDiff ℝ k g ∧ HasCompactSupport g ∧ EqOn g f H̄ := by
  refine ⟨fun x ↦ radialCutoff R x *
    SobolevSpace.GraphSpace.HigherOrderReflection.weightedReflectionFun 1 k f x, ?_, ?_, ?_⟩
  · exact ((radialCutoff_contDiff R).of_le (WithTop.coe_le_coe.mpr le_top)).mul
      (PDE.Analysis.contDiff_weightedReflectionFun 1 hk hf)
  · exact (radialCutoff_hasCompactSupport hR).mul_right
  · intro x hx
    simp only
    rw [SobolevSpace.GraphSpace.HigherOrderReflection.weightedReflectionFun_eq_of_nonneg 1 k f x
      hx]
    by_cases h : ‖x‖ ≤ R
    · rw [radialCutoff_eq_one hR h, one_mul]
    · rw [h0 x hx (not_le.1 h), mul_zero]

/-- First-order jets transfer between functions that agree near the wall point. -/
theorem tendsto_partialDeriv_congr_ball {f h : ℝ^2 → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (heq : EqOn f h (upperHalfPlane ∩ ball 0 ρ)) (a : Fin 2) {A : ℝ}
    (hh : Tendsto (∂[a] h) (𝓝[upperHalfPlane] 0) (𝓝 A)) :
    Tendsto (∂[a] f) (𝓝[upperHalfPlane] 0) (𝓝 A) := by
  have hU : IsOpen (upperHalfPlane ∩ ball (0 : ℝ^2) ρ) := isOpen_upperHalfPlane.inter isOpen_ball
  refine hh.congr' ?_
  filter_upwards [inter_mem_nhdsWithin upperHalfPlane (ball_mem_nhds (0 : ℝ^2) hρ)] with x hx
  exact (eqOn_partialDeriv hU heq a hx).symm

/-- **The jets of a localized stream of the cell**: for `c > 0` and a source `g` of class `C³` on
the closed upper half-plane, vanishing there beyond some radius, with `∂ₓg → gₓ` at the wall point,
the localized stream `cutoffStream c φ` of a stream `φ` of `g` is a jet stream with
`φ_xy → -u_x(0)` and `φ_xyy → -(gₓ + c u_x(0))`. -/
theorem IsRescaledStream.cutoffStream_jets (hc : 0 < c) (hφ : IsRescaledStream c g φ)
    (hg : ContDiffOn ℝ 3 g H̄) {R : ℝ} (hR : 0 < R) (hg0 : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → g x = 0)
    {gx : ℝ} (hgx : Tendsto (∂[0] g) (𝓝[upperHalfPlane] 0) (𝓝 gx)) :
    IsJetStream (cutoffStream c φ) ∧
      Tendsto (∂[0] (∂[1] (cutoffStream c φ))) (𝓝[upperHalfPlane] 0)
        (𝓝 (-rescaledStrain c φ)) ∧
      Tendsto (∂[0] (∂[1] (∂[1] (cutoffStream c φ)))) (𝓝[upperHalfPlane] 0)
        (𝓝 (-(gx + c * rescaledStrain c φ))) := by
  obtain ⟨w, hwC, hws, hweq⟩ := exists_contDiff_hasCompactSupport_eqOn (k := 3) (by norm_num)
    hg hR hg0
  have hφw : IsRescaledStream c w φ := hφ.congr_vorticity fun x hx ↦ hweq hx.2.1.le
  have hwx : Tendsto (∂[0] w) (𝓝[upperHalfPlane] 0) (𝓝 gx) := by
    refine hgx.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (eqOn_partialDeriv isOpen_upperHalfPlane
      (fun y hy ↦ hweq (le_of_lt (show 0 < y 1 from hy))) 0 hx).symm
  exact ⟨hφw.isJetStream_cutoffStream hc hwC hws, hφw.tendsto_cutoffStream_xy hc,
    hφw.tendsto_cutoffStream_xyy hc hwC hws hwx⟩

end Streams

/-! ### The vorticity tendency is smooth up to the boundary -/

/-- The vorticity tendency of fields smooth up to the boundary is smooth up to the boundary. -/
theorem _root_.Boussinesq.IsSmoothToBoundary.rescaledVorticityTendency (cl cw : ℝ)
    {ω η ψ : ℝ^2 → ℝ} (hω : IsSmoothToBoundary 3 ω) (hη : IsSmoothToBoundary 2 η)
    (hψ : IsSmoothToBoundary 3 ψ) :
    IsSmoothToBoundary 2 (Boussinesq.rescaledVorticityTendency cl cw ω η ψ) := by
  have hfun : Boussinesq.rescaledVorticityTendency cl cw ω η ψ = fun y ↦ cw * ω y + η y -
      ((cl * y 0 - (∂[1] ψ) y) * (∂[0] ω) y + (cl * y 1 + (∂[0] ψ) y) * (∂[1] ω) y) := by
    funext y
    rw [Boussinesq.rescaledVorticityTendency, advectiveDerivative_rescaled_eq]
  rw [hfun]
  exact (((hω.mono (by norm_num)).const_mul cw).add hη).sub
    (((((IsSmoothToBoundary.coord 0).const_mul cl).sub (hψ.partialDeriv 1)).mul
        (hω.partialDeriv 0)).add
      ((((IsSmoothToBoundary.coord 1).const_mul cl).add (hψ.partialDeriv 0)).mul
        (hω.partialDeriv 1)))

/-- The temperature tendency of fields smooth up to the boundary is smooth up to the boundary. -/
theorem _root_.Boussinesq.IsSmoothToBoundary.rescaledTemperatureTendency (cl cθ : ℝ) {k : ℕ}
    {θ ψ : ℝ^2 → ℝ} (hθ : IsSmoothToBoundary (k + 1) θ) (hψ : IsSmoothToBoundary (k + 1) ψ) :
    IsSmoothToBoundary k (Boussinesq.rescaledTemperatureTendency cl cθ θ ψ) := by
  rw [rescaledTemperatureTendency_eq]
  exact ((hθ.mono (by omega)).const_mul cθ).sub
    (((((IsSmoothToBoundary.coord 0).const_mul cl).sub (hψ.partialDeriv 1)).mul
        (hθ.partialDeriv 0)).add
      ((((IsSmoothToBoundary.coord 1).const_mul cl).add (hψ.partialDeriv 0)).mul
        (hθ.partialDeriv 1)))

/-- The `η` tendency of fields smooth up to the boundary is smooth up to the boundary. -/
theorem _root_.Boussinesq.IsSmoothToBoundary.rescaledEtaTendency (cl cθ : ℝ)
    {η ξ ψ : ℝ^2 → ℝ} (hη : IsSmoothToBoundary 3 η) (hξ : IsSmoothToBoundary 2 ξ)
    (hψ : IsSmoothToBoundary 4 ψ) :
    IsSmoothToBoundary 2 (Boussinesq.rescaledEtaTendency cl cθ η ξ ψ) := by
  rw [rescaledEtaTendency_eq]
  exact ((((IsSmoothToBoundary.const (cθ - cl)).add ((hψ.partialDeriv 1).partialDeriv 0)).mul
      (hη.mono (by norm_num))).sub (((hψ.partialDeriv 0).partialDeriv 0).mul hξ)).sub
    (((((IsSmoothToBoundary.coord 0).const_mul cl).sub ((hψ.partialDeriv 1).mono
        (by norm_num))).mul (hη.partialDeriv 0)).add
      ((((IsSmoothToBoundary.coord 1).const_mul cl).add ((hψ.partialDeriv 0).mono
        (by norm_num))).mul (hη.partialDeriv 1)))

/-- The `ξ` tendency of fields smooth up to the boundary is smooth up to the boundary. -/
theorem _root_.Boussinesq.IsSmoothToBoundary.rescaledXiTendency (cl cθ : ℝ)
    {η ξ ψ : ℝ^2 → ℝ} (hη : IsSmoothToBoundary 2 η) (hξ : IsSmoothToBoundary 3 ξ)
    (hψ : IsSmoothToBoundary 4 ψ) :
    IsSmoothToBoundary 2 (Boussinesq.rescaledXiTendency cl cθ η ξ ψ) := by
  rw [rescaledXiTendency_eq]
  exact ((((IsSmoothToBoundary.const (cθ - cl)).sub ((hψ.partialDeriv 0).partialDeriv 1)).mul
      (hξ.mono (by norm_num))).add (((hψ.partialDeriv 1).partialDeriv 1).mul hη)).sub
    (((((IsSmoothToBoundary.coord 0).const_mul cl).sub ((hψ.partialDeriv 1).mono
        (by norm_num))).mul (hξ.partialDeriv 0)).add
      ((((IsSmoothToBoundary.coord 1).const_mul cl).add ((hψ.partialDeriv 0).mono
        (by norm_num))).mul (hξ.partialDeriv 1)))

/-! ### Products of a jet stream with an odd field -/

section StreamProducts

variable {ψ f : ℝ^2 → ℝ}

/-- `∂ₓ(ψ f) = ψₓ f + ψ fₓ` on the open upper half-plane. -/
theorem eqOn_partialDeriv_zero_mul (hψ : IsSmoothToBoundary 1 ψ) (hf : IsSmoothToBoundary 1 f) :
    EqOn (∂[0] (fun x ↦ ψ x * f x)) (fun x ↦ (∂[0] ψ) x * f x + ψ x * (∂[0] f) x)
      upperHalfPlane := fun x hx ↦
  partialDeriv_mul (hψ.differentiableAt [] (by norm_num) hx)
    (hf.differentiableAt [] (by norm_num) hx)

/-- **Second horizontal jet of a jet stream times an odd field**: `∂ₓ²(ψ f) → 0`. -/
theorem tendsto_xxDeriv_mul_of_isJetStream (hψ : IsJetStream ψ) (hf : IsOddJetField 3 f)
    {fx : ℝ} (hfx : Tendsto (∂[0] f) (𝓝[upperHalfPlane] 0) (𝓝 fx)) :
    Tendsto (∂[0] (∂[0] (fun x ↦ ψ x * f x))) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  have tψ := hψ.tendsto_of_parity [] (by simp) (by decide)
  have tψxx := hψ.tendsto_of_parity [0, 0] (by simp) (by decide)
  have tf := hf.smooth.tendsto_zero_of_parity [] (by simp) hf.odd (by simp)
  obtain ⟨L, tfxx⟩ := hf.smooth.exists_tendsto [0, 0] (by simp)
  have h := IsSmoothToBoundary.tendsto_partialDeriv_partialDeriv_mul
    (hψ.smooth.mono (by norm_num)) (hf.smooth.mono (by norm_num)) 0 0 tψ hψ.tendsto_x
    hψ.tendsto_x tψxx tf hfx hfx tfxx
  simpa using h

/-- **The third jet `∂ₓ∂ᵧ∂ₓ` of a jet stream times an odd field**: `∂ₓ∂ᵧ∂ₓ(ψ f) → -2 s fₓ`
when `ψ_xy → -s`. -/
theorem tendsto_xyxDeriv_mul_of_isJetStream (hψ : IsJetStream ψ) {s : ℝ}
    (hux : Tendsto (∂[0] (∂[1] ψ)) (𝓝[upperHalfPlane] 0) (𝓝 (-s))) (hf : IsOddJetField 3 f)
    {fx : ℝ} (hfx : Tendsto (∂[0] f) (𝓝[upperHalfPlane] 0) (𝓝 fx)) :
    Tendsto (∂[0] (∂[1] (∂[0] (fun x ↦ ψ x * f x)))) (𝓝[upperHalfPlane] 0)
      (𝓝 (-(2 * s * fx))) := by
  have hψ3 : IsSmoothToBoundary 3 (∂[0] ψ) := hψ.smooth.partialDeriv 0
  have hfx2 : IsSmoothToBoundary 2 (∂[0] f) := hf.smooth.partialDeriv 0
  have tψ := hψ.tendsto_of_parity [] (by simp) (by decide)
  have tψy := hψ.tendsto_of_parity [1] (by simp) (by decide)
  have tψxx := hψ.tendsto_of_parity [0, 0] (by simp) (by decide)
  have tψyx : Tendsto (∂[1] (∂[0] ψ)) (𝓝[upperHalfPlane] 0) (𝓝 (-s)) :=
    hux.congr' (eventuallyEq_nhdsWithin_of_eqOn (hψ.eqOn_comm [] (by simp)).symm)
  obtain ⟨L₁, tψxyx⟩ := hψ.exists_tendsto [0, 1, 0] (by simp)
  have tf := hf.smooth.tendsto_zero_of_parity [] (by simp) hf.odd (by simp)
  have tfy := hf.smooth.tendsto_zero_of_parity [1] (by simp) hf.odd (by simp)
  obtain ⟨L₂, tfxy⟩ := hf.smooth.exists_tendsto [0, 1] (by simp)
  obtain ⟨L₃, tfyx⟩ := hf.smooth.exists_tendsto [1, 0] (by simp)
  obtain ⟨L₄, tfxx⟩ := hf.smooth.exists_tendsto [0, 0] (by simp)
  obtain ⟨L₅, tfxyx⟩ := hf.smooth.exists_tendsto [0, 1, 0] (by simp)
  have h1 := IsSmoothToBoundary.tendsto_partialDeriv_partialDeriv_mul (hψ3.mono (by norm_num))
    (hf.smooth.mono (by norm_num)) 1 0 hψ.tendsto_x tψyx tψxx tψxyx tf tfy hfx tfxy
  have h2 := IsSmoothToBoundary.tendsto_partialDeriv_partialDeriv_mul
    (hψ.smooth.mono (by norm_num)) hfx2 1 0 tψ tψy hψ.tendsto_x hux hfx tfyx tfxx tfxyx
  have h := tendsto_mixedDeriv_add 1 0
    ((hψ3.mono (by norm_num)).mul (hf.smooth.mono (by norm_num))).eventually_contDiffAt
    ((hψ.smooth.mono (by norm_num)).mul hfx2).eventually_contDiffAt h1 h2
  refine tendsto_mixedDeriv_congr_ball one_pos (fun x hx ↦
    eqOn_partialDeriv_zero_mul (hψ.smooth.mono (by norm_num)) (hf.smooth.mono (by norm_num))
      hx.1) 1 0 ?_
  convert h using 2
  ring

end StreamProducts

/-! ### The vorticity component of the residual -/

section Residual

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν c : ℝ} {Ψ : ℝ^2 → ℝ}

/-- The radius of the disc on which the truncated profile is the profile and the stream is its
localization. -/
private theorem pos_min_radius (hν : 0 < ν) (hc : 0 < c) : 0 < min ν (1 / (8 * c)) :=
  lt_min hν (by positivity)

/-- **The vorticity residual near the wall point**: on the disc of radius `min(ν, 1/(8c))` in
the open upper half-plane, the vorticity residual of the truncated profile is the Boussinesq
vorticity tendency of the profile with the localized stream, minus `(c/r) ψ ω̄ₓ`, plus
`(r⁻⁴ - 1) θ̄ₓ`. -/
theorem rescaledResidual_omega_eqOn (hχ : IsTruncationCutoff χ) (hν : 0 < ν) (hc : 0 < c)
    (Ψ : ℝ^2 → ℝ) :
    EqOn (rescaledResidual P (truncatedProfile P χ ν) c Ψ).omega
      (fun x ↦ rescaledVorticityTendency P.spatialRate (profileVorticityRate P c Ψ) P.vorticity
          (∂[0] P.temperature) (cutoffStream c Ψ) x -
        c / (1 - c * x 1) * (cutoffStream c Ψ x * (∂[0] P.vorticity) x) +
        (((1 - c * x 1) ^ 4)⁻¹ - 1) * (∂[0] P.temperature) x)
      (upperHalfPlane ∩ ball 0 (min ν (1 / (8 * c)))) := by
  intro x hx
  have hxb := mem_ball_zero_iff.1 hx.2
  have hxν : ‖x‖ < ν := hxb.trans_le (min_le_left _ _)
  have hxc : ‖x‖ < 1 / (8 * c) := hxb.trans_le (min_le_right _ _)
  have h1 : (truncatedProfile P χ ν).1 =ᶠ[𝓝 x] P.vorticity :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxν)) fun y hy ↦
      truncatedProfile_fst_eq hχ hν (mem_ball_zero_iff.1 hy).le
  have h2 : (truncatedProfile P χ ν).2 =ᶠ[𝓝 x] fun y ↦ truncationLevel P ν + P.temperature y :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxν)) fun y hy ↦
      truncatedProfile_snd_eq hχ hν (mem_ball_zero_iff.1 hy).le
  have h3 : Ψ =ᶠ[𝓝 x] cutoffStream c Ψ :=
    (eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxc))
      (cutoffStream_eqOn (φ := Ψ) hc)).symm
  have d1 : ∀ i : Fin 2, (∂[i] (truncatedProfile P χ ν).1) x = (∂[i] P.vorticity) x :=
    fun i ↦ partialDeriv_eq_of_fderiv_eq (h1.fderiv_eq (𝕜 := ℝ)) i
  have d2 : (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) x = (∂[(0 : Fin 2)] P.temperature) x := by
    rw [partialDeriv_eq_of_fderiv_eq (h2.fderiv_eq (𝕜 := ℝ)) 0]
    simp only [partialDeriv, fderiv_const_add]
  have d3 : ∀ i : Fin 2, (∂[i] Ψ) x = (∂[i] (cutoffStream c Ψ)) x :=
    fun i ↦ partialDeriv_eq_of_fderiv_eq (h3.fderiv_eq (𝕜 := ℝ)) i
  have v1 : (truncatedProfile P χ ν).1 x = P.vorticity x := h1.self_of_nhds
  have v3 : Ψ x = cutoffStream c Ψ x := h3.self_of_nhds
  simp only [rescaledResidual, rescaledVorticityTendency,
    advectiveDerivative_eq_sum_mul_partialDeriv, IncompressibleFlow.planarStreamVelocity,
    Fin.sum_univ_two, profileTransport,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rescaledVelocity, radius]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [d1 0, d1 1, d2, d3 0, d3 1, v1, v3]
  ring

/-- The factor `c / (1 - c t)` of the 3D velocity is smooth at `0`. -/
theorem contDiffAt_wallFactor (c : ℝ) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun t : ℝ ↦ c / (1 - c * t)) 0 :=
  contDiffAt_const.div (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) (by simp)

/-- The factor `(1 - c t)⁻⁴ - 1` of the stretching term is smooth at `0`. -/
theorem contDiffAt_wallCoefficient (c : ℝ) :
    ContDiffAt ℝ 3 (fun t : ℝ ↦ ((1 - c * t) ^ 4)⁻¹ - 1) 0 :=
  (((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).pow 4).inv (by simp)).sub
    contDiffAt_const

/-- `d/dt ((1 - c t)⁻⁴ - 1) = 4c` at `0`. -/
theorem deriv_wallCoefficient (c : ℝ) :
    deriv (fun t : ℝ ↦ ((1 - c * t) ^ 4)⁻¹ - 1) 0 = 4 * c := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - c * t) (-c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_sub 1
  have h3 := ((h1.pow 4).inv (by simp)).sub_const 1
  rw [show (fun t : ℝ ↦ ((1 - c * t) ^ 4)⁻¹ - 1) =
    fun x ↦ ((fun t : ℝ ↦ 1 - c * t) ^ 4)⁻¹ x - 1 from rfl, h3.deriv]
  norm_num

/-- **The vorticity jet of the 3D residual**: for the stream `Ψ` of the truncated profile at the
scale `c > 0`, `∂ₓ∂ᵧF̄₁ → (c̄_ω,E - 2 c̄_l) ω̄_xy(0) - ω̄_x(0)² + θ̄_xyx(0) + 4 c θ̄_xx(0)`, with
`c̄_ω,E = profileVorticityRate P c Ψ`. Compared with the Boussinesq residual jet
(`FrozenProfile.Spec.tendsto_mixedDeriv_residual_omega`), the rate is the 3D one and the factor
`r⁻⁴ = 1 + 4 c y + O(y²)` adds `4 c θ̄_xx(0)`. This jet enters the first coefficient of the
nonlinear modes of the Euler split. Proof: near the wall point the residual is the Boussinesq
vorticity tendency with the localized stream plus two corrections
(`rescaledResidual_omega_eqOn`); the jet of each term is computed. -/
theorem tendsto_mixedDeriv_rescaledResidual_omega (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hc : 0 < c) (hΨ : IsRescaledStream c (truncatedProfile P χ ν).1 Ψ) :
    Tendsto (∂[0] (∂[1] (rescaledResidual P (truncatedProfile P χ ν) c Ψ).omega))
      (𝓝[upperHalfPlane] 0)
      (𝓝 ((profileVorticityRate P c Ψ - 2 * P.spatialRate) * mixedDerivAtOrigin P.vorticity -
        xDerivAtOrigin P.vorticity ^ 2 + mixedDerivAtOrigin P.state.eta +
        4 * c * xxDerivAtOrigin P.temperature)) ∧
      ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
        (rescaledResidual P (truncatedProfile P χ ν) c Ψ).omega x := by
  set ψ := cutoffStream c Ψ with hψdef
  set s := rescaledStrain c Ψ with hsdef
  set a₁ := xDerivAtOrigin P.vorticity
  -- the source near the wall point
  have hgx : Tendsto (∂[0] (truncatedProfile P χ ν).1) (𝓝[upperHalfPlane] 0) (𝓝 a₁) :=
    tendsto_partialDeriv_congr_ball hν (fun x hx ↦
      truncatedProfile_fst_eq hχ hν (mem_ball_zero_iff.1 hx.2).le) 0 hP.tendsto_xDeriv_vorticity
  obtain ⟨hψ, hux, huxy⟩ := hΨ.cutoffStream_jets hc
    ((contDiffOn_truncatedProfile_fst hP hχ hν).of_le (by norm_num))
    (by positivity : (0 : ℝ) < 2 * ν)
    (fun x _ hx ↦ (truncatedProfile_eq_zero hχ hν hx.le).1) hgx
  -- the tendency of the profile with the localized stream
  have hω3 := hP.oddVorticity.smooth.mono (k := 4) (m := 3) (by norm_num)
  have hθ := hP.evenTemperature.smooth
  have hθx : IsSmoothToBoundary 3 (∂[0] P.temperature) := hθ.partialDeriv 0
  have hA := tendsto_mixedDeriv_vorticityTendency P.spatialRate (profileVorticityRate P c Ψ)
    (hP.oddVorticity.mono (by norm_num)) (hθx.mono (by norm_num)) hψ
    hP.tendsto_xDeriv_vorticity hP.tendsto_mixedDeriv_vorticity hP.tendsto_mixedDeriv_eta hux huxy
  have hAs : IsSmoothToBoundary 2 (rescaledVorticityTendency P.spatialRate
      (profileVorticityRate P c Ψ) P.vorticity (∂[0] P.temperature) ψ) :=
    IsSmoothToBoundary.rescaledVorticityTendency _ _ hω3 (hθx.mono (by norm_num))
      (hψ.smooth.mono (by norm_num))
  -- the correction `(c/r) ψ ω̄ₓ`
  have hωx : IsSmoothToBoundary 3 (∂[0] P.vorticity) := hP.oddVorticity.smooth.partialDeriv 0
  have hfB : IsSmoothToBoundary 2 (fun x ↦ ψ x * (∂[0] P.vorticity) x) :=
    (hψ.smooth.mono (by norm_num)).mul (hωx.mono (by norm_num))
  have tψ := hψ.tendsto_of_parity [] (by simp) (by decide)
  have tψy := hψ.tendsto_of_parity [1] (by simp) (by decide)
  obtain ⟨L₁, tωxy⟩ := hωx.exists_tendsto [1] (by simp)
  obtain ⟨L₂, tωxx⟩ := hωx.exists_tendsto [0] (by simp)
  obtain ⟨L₃, tωxxy⟩ := hωx.exists_tendsto [0, 1] (by simp)
  have hBx : Tendsto (∂[0] (fun x ↦ ψ x * (∂[0] P.vorticity) x)) (𝓝[upperHalfPlane] 0)
      (𝓝 (0 * a₁ + 0 * L₂)) :=
    IsSmoothToBoundary.tendsto_partialDeriv_mul (hψ.smooth.mono (by norm_num))
      (hωx.mono (by norm_num)) 0 tψ hψ.tendsto_x hP.tendsto_xDeriv_vorticity tωxx
  have hBxy : Tendsto (∂[0] (∂[1] (fun x ↦ ψ x * (∂[0] P.vorticity) x))) (𝓝[upperHalfPlane] 0)
      (𝓝 (-s * a₁ + 0 * L₂ + 0 * L₁ + 0 * L₃)) :=
    IsSmoothToBoundary.tendsto_partialDeriv_partialDeriv_mul (hψ.smooth.mono (by norm_num))
      (hωx.mono (by norm_num)) 1 0 tψ tψy hψ.tendsto_x hux hP.tendsto_xDeriv_vorticity tωxy tωxx
      tωxxy
  have hB := tendsto_mixedDeriv_vertical_mul (contDiffAt_wallFactor c) hfB hBx hBxy
  -- the correction `(r⁻⁴ - 1) θ̄ₓ`
  have hC := tendsto_mixedDeriv_vertical_mul (contDiffAt_wallCoefficient c)
    (hθx.mono (by norm_num)) hP.tendsto_xxDeriv_temperature hP.tendsto_mixedDeriv_eta
  -- the sum
  have hM := tendsto_mixedDeriv_add 1 0
    (by filter_upwards [hAs.eventually_contDiffAt,
      eventually_contDiffAt_vertical_mul (by norm_num) (contDiffAt_wallFactor c) hfB] with x h1 h2
        using h1.sub h2)
    (eventually_contDiffAt_vertical_mul (by norm_num) (contDiffAt_wallCoefficient c)
      (hθx.mono (by norm_num)))
    (tendsto_mixedDeriv_sub 1 0 hAs.eventually_contDiffAt
      (eventually_contDiffAt_vertical_mul (by norm_num) (contDiffAt_wallFactor c) hfB) hA hB) hC
  refine ⟨tendsto_mixedDeriv_congr_ball (pos_min_radius hν hc)
    (rescaledResidual_omega_eqOn hχ hν hc Ψ) 1 0 ?_, eventually_contDiffAt_of_eqOn_ball
      (pos_min_radius hν hc) (rescaledResidual_omega_eqOn hχ hν hc Ψ) ?_⟩
  · convert hM using 2
    rw [deriv_wallCoefficient]
    ring
  · filter_upwards [hAs.eventually_contDiffAt,
      eventually_contDiffAt_vertical_mul (by norm_num) (contDiffAt_wallFactor c) hfB,
      eventually_contDiffAt_vertical_mul (k := 2) (by norm_num) (contDiffAt_wallCoefficient c)
        (hθx.mono (by norm_num))] with x h1 h2 h3 using (h1.sub h2).add h3

/-- **The temperature tendency near the wall point**: on the disc of radius `min(ν, 1/(8c))` in
the open upper half-plane, `c_θ θ̄₀ - (c_l x + u)·∇θ̄₀` with the 3D velocity `u` of a stream `Φ`
at the scale `c` is the Boussinesq temperature tendency of `θ̄` with the localized stream, plus the
constant `c_θ m_ν`, minus `(c/r) ψ θ̄ₓ`. -/
theorem temperatureTendency_eqOn (hχ : IsTruncationCutoff χ) (hν : 0 < ν) (hc : 0 < c)
    (cl cθ : ℝ) (Φ : ℝ^2 → ℝ) :
    EqOn (fun x ↦ cθ * (truncatedProfile P χ ν).2 x -
        advectiveDerivative (fun y ↦ cl • y + rescaledVelocity c Φ y)
          (truncatedProfile P χ ν).2 x)
      (fun x ↦ rescaledTemperatureTendency cl cθ P.temperature (cutoffStream c Φ) x +
        cθ * truncationLevel P ν -
        c / (1 - c * x 1) * (cutoffStream c Φ x * (∂[0] P.temperature) x))
      (upperHalfPlane ∩ ball 0 (min ν (1 / (8 * c)))) := by
  intro x hx
  have hxb := mem_ball_zero_iff.1 hx.2
  have hxν : ‖x‖ < ν := hxb.trans_le (min_le_left _ _)
  have hxc : ‖x‖ < 1 / (8 * c) := hxb.trans_le (min_le_right _ _)
  have h2 : (truncatedProfile P χ ν).2 =ᶠ[𝓝 x] fun y ↦ truncationLevel P ν + P.temperature y :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxν)) fun y hy ↦
      truncatedProfile_snd_eq hχ hν (mem_ball_zero_iff.1 hy).le
  have h3 : Φ =ᶠ[𝓝 x] cutoffStream c Φ :=
    (eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxc))
      (cutoffStream_eqOn (φ := Φ) hc)).symm
  have d2 : ∀ i : Fin 2, (∂[i] (truncatedProfile P χ ν).2) x = (∂[i] P.temperature) x := by
    intro i
    rw [partialDeriv_eq_of_fderiv_eq (h2.fderiv_eq (𝕜 := ℝ)) i]
    simp only [partialDeriv, fderiv_const_add]
  have d3 : ∀ i : Fin 2, (∂[i] Φ) x = (∂[i] (cutoffStream c Φ)) x :=
    fun i ↦ partialDeriv_eq_of_fderiv_eq (h3.fderiv_eq (𝕜 := ℝ)) i
  have v2 : (truncatedProfile P χ ν).2 x = truncationLevel P ν + P.temperature x :=
    h2.self_of_nhds
  have v3 : Φ x = cutoffStream c Φ x := h3.self_of_nhds
  simp only [rescaledTemperatureTendency,
    advectiveDerivative_eq_sum_mul_partialDeriv, IncompressibleFlow.planarStreamVelocity,
    Fin.sum_univ_two,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rescaledVelocity, radius]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [d2 0, d2 1, d3 0, d3 1, v2, v3]
  ring

/-- **The horizontal derivative of the temperature tendency near the wall point**: the
Boussinesq `η` tendency of `(θ̄ₓ, θ̄ᵧ)` with the localized stream, minus `(c/r) ∂ₓ(ψ θ̄ₓ)`. -/
theorem partialDeriv_temperatureTendency_eqOn (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hc : 0 < c) (cl cθ : ℝ) (Φ : ℝ^2 → ℝ)
    (hψ : IsSmoothToBoundary 4 (cutoffStream c Φ)) :
    EqOn (∂[0] (fun x ↦ cθ * (truncatedProfile P χ ν).2 x -
        advectiveDerivative (fun y ↦ cl • y + rescaledVelocity c Φ y)
          (truncatedProfile P χ ν).2 x))
      (fun x ↦ rescaledEtaTendency cl cθ (∂[0] P.temperature) (∂[1] P.temperature)
          (cutoffStream c Φ) x -
        c / (1 - c * x 1) * (∂[0] (fun y ↦ cutoffStream c Φ y * (∂[0] P.temperature) y)) x)
      (upperHalfPlane ∩ ball 0 (min ν (1 / (8 * c)))) := by
  intro x hx
  set ψ := cutoffStream c Φ
  have hU : IsOpen (upperHalfPlane ∩ ball (0 : ℝ^2) (min ν (1 / (8 * c)))) :=
    isOpen_upperHalfPlane.inter isOpen_ball
  have hθ := hP.evenTemperature
  have hθx : IsSmoothToBoundary 3 (∂[0] P.temperature) := hθ.smooth.partialDeriv 0
  have hP3 : IsSmoothToBoundary 3 (fun y ↦ ψ y * (∂[0] P.temperature) y) :=
    (hψ.mono (by norm_num)).mul hθx
  have hr0 : 1 - c * x 1 ≠ 0 := (radius_pos_of_mem_ball hc
    ((mem_ball_zero_iff.1 hx.2).trans_le (min_le_right _ _))).ne'
  have hRθ := (IsSmoothToBoundary.rescaledTemperatureTendency cl cθ (k := 2)
    (hθ.smooth.mono (by norm_num)) (hψ.mono (by norm_num))).differentiableAt []
    (by norm_num) hx.1
  have hHd : DifferentiableAt ℝ (fun t : ℝ ↦ c / (1 - c * t)) (x 1) :=
    (differentiableAt_const _).div (by fun_prop) hr0
  have hPd : DifferentiableAt ℝ (fun y ↦ ψ y * (∂[0] P.temperature) y) x :=
    hP3.differentiableAt [] (by norm_num) hx.1
  have hBd : DifferentiableAt ℝ (fun y : ℝ^2 ↦ c / (1 - c * y 1) *
      (ψ y * (∂[0] P.temperature) y)) x :=
    (hHd.fun_comp' x (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt).fun_mul hPd
  rw [eqOn_partialDeriv hU (temperatureTendency_eqOn hχ hν hc cl cθ Φ) 0 hx]
  have e1 : (∂[(0 : Fin 2)] (fun y ↦ rescaledTemperatureTendency cl cθ
      P.temperature ψ y + cθ * truncationLevel P ν - c / (1 - c * y 1) *
        (ψ y * (∂[0] P.temperature) y))) x =
      (∂[(0 : Fin 2)] (fun y ↦ rescaledTemperatureTendency cl cθ
        P.temperature ψ y + cθ * truncationLevel P ν)) x -
      (∂[(0 : Fin 2)] (fun y ↦ c / (1 - c * y 1) * (ψ y * (∂[0] P.temperature) y))) x :=
    partialDeriv_sub (hRθ.add (differentiableAt_const _)) hBd
  have e2 : (∂[(0 : Fin 2)] (fun y ↦ rescaledTemperatureTendency cl cθ
      P.temperature ψ y + cθ * truncationLevel P ν)) x =
      (∂[(0 : Fin 2)] (rescaledTemperatureTendency cl cθ P.temperature ψ)) x := by
    simp only [partialDeriv, fderiv_add_const]
  rw [e1, e2, partialDeriv_temperatureTendency_eq _ _
      (hθ.smooth.contDiffOn.of_le (by norm_num)) (hψ.contDiffOn.of_le (by norm_num)) hx.1,
    partialDeriv_zero_mul_of_vertical hHd hPd]

/-- The profile transport is the transport field with the rate `c̄_l`. -/
theorem profileTransport_eq (P : FrozenProfile) (c : ℝ) (Ψ : ℝ^2 → ℝ) :
    profileTransport P c Ψ = fun y ↦ P.spatialRate • y + rescaledVelocity c Ψ y :=
  rfl

/-- The temperature residual is the temperature tendency with the rates `c̄_l` and
`c̄_θ,E = c̄_l + 2 c̄_ω,E`. -/
theorem profileTemperatureResidual_eq (P : FrozenProfile) (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) (c : ℝ)
    (Ψ : ℝ^2 → ℝ) :
    profileTemperatureResidual P Q c Ψ = fun x ↦
      (P.spatialRate + 2 * profileVorticityRate P c Ψ) * Q.2 x -
        advectiveDerivative (fun y ↦ P.spatialRate • y + rescaledVelocity c Ψ y) Q.2 x := by
  funext x
  simp only [profileTemperatureResidual]
  rw [profileTransport_eq]
  ring

/-- **The `θ_x` jet of a 3D temperature tendency**: for rates `c_l, c_θ` and a stream `Φ` at
the scale `c > 0` of a source `g` of class `C³` on the closed upper half-plane with compact support
there and `∂ₓg → gₓ`, the tendency `T = c_θ θ̄₀ - (c_l x + u)·∇θ̄₀` of the truncated temperature
has `∂ₓ∂ᵧ∂ₓT → (c_θ - 3 c_l - u_x(0)) θ̄_xyx(0) - 2 gₓ θ̄_xx(0)`: the Boussinesq `η` jet with the
3D strain, the wall identity `u_xy(0) = gₓ` and the correction `(c/r) φ θ̄ₓ`. -/
theorem tendsto_mixedDeriv_temperatureTendency (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hc : 0 < c) (cl cθ : ℝ) {Φ g : ℝ^2 → ℝ} (hΦ : IsRescaledStream c g Φ)
    (hg : ContDiffOn ℝ 3 g H̄) {R : ℝ} (hR : 0 < R)
    (hg0 : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → g x = 0) {gx : ℝ}
    (hgx : Tendsto (∂[0] g) (𝓝[upperHalfPlane] 0) (𝓝 gx)) :
    Tendsto (∂[0] (∂[1] (∂[0] (fun x ↦ cθ * (truncatedProfile P χ ν).2 x -
        advectiveDerivative (fun y ↦ cl • y + rescaledVelocity c Φ y)
          (truncatedProfile P χ ν).2 x))))
      (𝓝[upperHalfPlane] 0)
      (𝓝 ((cθ - 3 * cl - rescaledStrain c Φ) * mixedDerivAtOrigin P.state.eta -
        2 * gx * xxDerivAtOrigin P.temperature)) := by
  set ψ := cutoffStream c Φ with hψdef
  set s := rescaledStrain c Φ with hsdef
  obtain ⟨hψ, hux, huxy⟩ := hΦ.cutoffStream_jets hc hg hR hg0 hgx
  have hθ := hP.evenTemperature
  have hθx : IsOddJetField 3 (∂[0] P.temperature) := hθ.partialDeriv_zero
  have hθy : IsEvenAxisJetField 3 (∂[1] P.temperature) := hθ.partialDeriv_one
  -- the tendency
  have hA := tendsto_mixedDeriv_etaTendency cl cθ hθx (hθy.mono (by norm_num)) hψ
    hP.tendsto_xxDeriv_temperature hP.tendsto_mixedDeriv_eta hux huxy
  have hAs : IsSmoothToBoundary 2 (rescaledEtaTendency cl cθ (∂[0] P.temperature)
      (∂[1] P.temperature) ψ) :=
    IsSmoothToBoundary.rescaledEtaTendency _ _ hθx.smooth (hθy.smooth.mono (by norm_num))
      hψ.smooth
  -- the correction `(c/r) ∂ₓ(ψ θ̄ₓ)`
  have hP3 : IsSmoothToBoundary 3 (fun x ↦ ψ x * (∂[0] P.temperature) x) :=
    (hψ.smooth.mono (by norm_num)).mul hθx.smooth
  have hfB : IsSmoothToBoundary 2 (∂[0] (fun x ↦ ψ x * (∂[0] P.temperature) x)) :=
    hP3.partialDeriv 0
  have hBx := tendsto_xxDeriv_mul_of_isJetStream hψ hθx hP.tendsto_xxDeriv_temperature
  have hBxy := tendsto_xyxDeriv_mul_of_isJetStream hψ hux hθx hP.tendsto_xxDeriv_temperature
  have hB := tendsto_mixedDeriv_vertical_mul (contDiffAt_wallFactor c) hfB hBx hBxy
  have hM := tendsto_mixedDeriv_sub 1 0 hAs.eventually_contDiffAt
    (eventually_contDiffAt_vertical_mul (by norm_num) (contDiffAt_wallFactor c) hfB) hA hB
  refine tendsto_mixedDeriv_congr_ball (pos_min_radius hν hc)
    (partialDeriv_temperatureTendency_eqOn hP hχ hν hc cl cθ Φ hψ.smooth) 1 0 ?_
  convert hM using 2
  ring

/-- **The `θ_y` jet of a 3D temperature tendency**: `∂ₓ²∂ᵧT` has the limit of `∂ₓ∂ᵧ∂ₓT`, since
the tendency is `C²` near the wall point in the open upper half-plane. -/
theorem tendsto_xxDeriv_temperatureTendency (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hc : 0 < c) (cl cθ : ℝ) {Φ g : ℝ^2 → ℝ} (hΦ : IsRescaledStream c g Φ)
    (hg : ContDiffOn ℝ 3 g H̄) {R : ℝ} (hR : 0 < R)
    (hg0 : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → g x = 0) {gx : ℝ}
    (hgx : Tendsto (∂[0] g) (𝓝[upperHalfPlane] 0) (𝓝 gx)) :
    Tendsto (∂[0] (∂[0] (∂[1] (fun x ↦ cθ * (truncatedProfile P χ ν).2 x -
        advectiveDerivative (fun y ↦ cl • y + rescaledVelocity c Φ y)
          (truncatedProfile P χ ν).2 x))))
      (𝓝[upperHalfPlane] 0)
      (𝓝 ((cθ - 3 * cl - rescaledStrain c Φ) * mixedDerivAtOrigin P.state.eta -
        2 * gx * xxDerivAtOrigin P.temperature)) := by
  set T : ℝ^2 → ℝ := fun x ↦ cθ * (truncatedProfile P χ ν).2 x -
    advectiveDerivative (fun y ↦ cl • y + rescaledVelocity c Φ y) (truncatedProfile P χ ν).2 x
    with hT
  have h := tendsto_mixedDeriv_temperatureTendency hP hχ hν hc cl cθ hΦ hg hR hg0 hgx
  obtain ⟨hψ, -, -⟩ := hΦ.cutoffStream_jets hc hg hR hg0 hgx
  have hθ := hP.evenTemperature
  have hP3 : IsSmoothToBoundary 3 (fun x ↦ cutoffStream c Φ x * (∂[0] P.temperature) x) :=
    (hψ.smooth.mono (by norm_num)).mul (hθ.smooth.partialDeriv 0)
  -- the tendency is `C²` near the wall point
  have hmodel : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
      (fun x ↦ rescaledTemperatureTendency cl cθ P.temperature (cutoffStream c Φ) x +
        cθ * truncationLevel P ν -
        c / (1 - c * x 1) * (cutoffStream c Φ x * (∂[0] P.temperature) x)) x := by
    filter_upwards [(IsSmoothToBoundary.rescaledTemperatureTendency cl cθ (k := 2)
        (hθ.smooth.mono (by norm_num)) (hψ.smooth.mono (by norm_num))).eventually_contDiffAt,
      eventually_contDiffAt_vertical_mul (k := 2) (by norm_num) (contDiffAt_wallFactor c)
        (hP3.mono (by norm_num))]
      with x h1 h2
    exact (h1.add contDiffAt_const).sub h2
  have hU : IsOpen (upperHalfPlane ∩ ball (0 : ℝ^2) (min ν (1 / (8 * c)))) :=
    isOpen_upperHalfPlane.inter isOpen_ball
  have hT2 : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2 T x := by
    filter_upwards [hmodel, inter_mem_nhdsWithin upperHalfPlane
      (ball_mem_nhds (0 : ℝ^2) (pos_min_radius hν hc))] with x hx hxU
    exact hx.congr_of_eventuallyEq (eventuallyEq_of_mem (hU.mem_nhds hxU)
      (temperatureTendency_eqOn hχ hν hc cl cθ Φ))
  refine h.congr' ?_
  filter_upwards [hT2] with x hx
  have hev : (fun y ↦ (∂[(0 : Fin 2)] (fun z ↦ (∂[(1 : Fin 2)] T) z)) y) =ᶠ[𝓝 x]
      fun y ↦ (∂[(1 : Fin 2)] (fun z ↦ (∂[(0 : Fin 2)] T) z)) y := by
    filter_upwards [hx.eventually (by simp)] with y hy
    exact partialDeriv_partialDeriv_comm_at 0 1 hy
  exact (partialDeriv_eq_of_fderiv_eq (hev.fderiv_eq (𝕜 := ℝ)) 0).symm

/-- The temperature tendency `c_θ θ̄₀ - (c_l x + u)·∇θ̄₀` of a stream of a compactly supported
`C³` source is `C²` near the wall point in the open upper half-plane, together with its first
derivatives. -/
theorem eventually_contDiffAt_temperatureTendency (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hc : 0 < c) (cl cθ : ℝ) {Φ : ℝ^2 → ℝ}
    (hψ : IsSmoothToBoundary 4 (cutoffStream c Φ)) :
    ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 3 (fun x ↦ cθ * (truncatedProfile P χ ν).2 x -
      advectiveDerivative (fun y ↦ cl • y + rescaledVelocity c Φ y)
        (truncatedProfile P χ ν).2 x) x := by
  have hθ := hP.evenTemperature
  have hP3 : IsSmoothToBoundary 3 (fun x ↦ cutoffStream c Φ x * (∂[0] P.temperature) x) :=
    (hψ.mono (by norm_num)).mul (hθ.smooth.partialDeriv 0)
  have hU : IsOpen (upperHalfPlane ∩ ball (0 : ℝ^2) (min ν (1 / (8 * c)))) :=
    isOpen_upperHalfPlane.inter isOpen_ball
  filter_upwards [(IsSmoothToBoundary.rescaledTemperatureTendency cl cθ (k := 3)
      hθ.smooth hψ).eventually_contDiffAt,
    eventually_contDiffAt_vertical_mul (by norm_num) (contDiffAt_wallFactor c) hP3,
    inter_mem_nhdsWithin upperHalfPlane (ball_mem_nhds (0 : ℝ^2) (pos_min_radius hν hc))]
    with x h1 h2 hxU
  exact ((h1.add contDiffAt_const).sub h2).congr_of_eventuallyEq
    (eventuallyEq_of_mem (hU.mem_nhds hxU) (temperatureTendency_eqOn hχ hν hc cl cθ Φ))

/-- **The `θ_x` jet of the 3D residual**: for the stream `Ψ` of the truncated profile at the
scale `c > 0`, `∂ₓ∂ᵧF̄₂ → (2 c̄_ω,E - 2 c̄_l - u_x(0)) θ̄_xyx(0) - 2 ω̄_x(0) θ̄_xx(0)` with
`u_x(0) = rescaledStrain c Ψ`, the Boussinesq formula
(`FrozenProfile.Spec.tendsto_mixedDeriv_residual_eta`) with the 3D strain. -/
theorem tendsto_mixedDeriv_rescaledResidual_eta (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hc : 0 < c) (hΨ : IsRescaledStream c (truncatedProfile P χ ν).1 Ψ) :
    Tendsto (∂[0] (∂[1] (rescaledResidual P (truncatedProfile P χ ν) c Ψ).eta))
      (𝓝[upperHalfPlane] 0)
      (𝓝 ((2 * profileVorticityRate P c Ψ - 2 * P.spatialRate - rescaledStrain c Ψ) *
          mixedDerivAtOrigin P.state.eta -
        2 * xDerivAtOrigin P.vorticity * xxDerivAtOrigin P.temperature)) ∧
      ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
        (rescaledResidual P (truncatedProfile P χ ν) c Ψ).eta x := by
  have hgx : Tendsto (∂[0] (truncatedProfile P χ ν).1) (𝓝[upperHalfPlane] 0)
      (𝓝 (xDerivAtOrigin P.vorticity)) :=
    tendsto_partialDeriv_congr_ball hν (fun x hx ↦
      truncatedProfile_fst_eq hχ hν (mem_ball_zero_iff.1 hx.2).le) 0 hP.tendsto_xDeriv_vorticity
  have h := tendsto_mixedDeriv_temperatureTendency hP hχ hν hc P.spatialRate
    (P.spatialRate + 2 * profileVorticityRate P c Ψ) hΨ
    ((contDiffOn_truncatedProfile_fst hP hχ hν).of_le (by norm_num))
    (by positivity : (0 : ℝ) < 2 * ν) (fun x _ hx ↦ (truncatedProfile_eq_zero hχ hν hx.le).1) hgx
  obtain ⟨hψ, -, -⟩ := hΨ.cutoffStream_jets hc
    ((contDiffOn_truncatedProfile_fst hP hχ hν).of_le (by norm_num))
    (by positivity : (0 : ℝ) < 2 * ν) (fun x _ hx ↦ (truncatedProfile_eq_zero hχ hν hx.le).1) hgx
  change Tendsto (∂[0] (∂[1] (∂[0] (profileTemperatureResidual P (truncatedProfile P χ ν) c Ψ))))
    _ _
    ∧ ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
      (∂[0] (profileTemperatureResidual P (truncatedProfile P χ ν) c Ψ)) x
  rw [profileTemperatureResidual_eq]
  refine ⟨?_, ?_⟩
  · convert h using 2
    ring
  · filter_upwards [eventually_contDiffAt_temperatureTendency hP hχ hν hc P.spatialRate
      (P.spatialRate + 2 * profileVorticityRate P c Ψ) hψ.smooth] with x hx
    exact hx.partialDeriv 0 (by norm_num)

/-- **The `θ_y` jet of the 3D residual**: `∂ₓ²F̄₃` has the limit of `∂ₓ∂ᵧF̄₂`. -/
theorem tendsto_xxDeriv_rescaledResidual_xi (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hc : 0 < c) (hΨ : IsRescaledStream c (truncatedProfile P χ ν).1 Ψ) :
    Tendsto (∂[0] (∂[0] (rescaledResidual P (truncatedProfile P χ ν) c Ψ).xi))
      (𝓝[upperHalfPlane] 0)
      (𝓝 ((2 * profileVorticityRate P c Ψ - 2 * P.spatialRate - rescaledStrain c Ψ) *
          mixedDerivAtOrigin P.state.eta -
        2 * xDerivAtOrigin P.vorticity * xxDerivAtOrigin P.temperature)) ∧
      ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
        (rescaledResidual P (truncatedProfile P χ ν) c Ψ).xi x := by
  have hgx : Tendsto (∂[0] (truncatedProfile P χ ν).1) (𝓝[upperHalfPlane] 0)
      (𝓝 (xDerivAtOrigin P.vorticity)) :=
    tendsto_partialDeriv_congr_ball hν (fun x hx ↦
      truncatedProfile_fst_eq hχ hν (mem_ball_zero_iff.1 hx.2).le) 0 hP.tendsto_xDeriv_vorticity
  have h := tendsto_xxDeriv_temperatureTendency hP hχ hν hc P.spatialRate
    (P.spatialRate + 2 * profileVorticityRate P c Ψ) hΨ
    ((contDiffOn_truncatedProfile_fst hP hχ hν).of_le (by norm_num))
    (by positivity : (0 : ℝ) < 2 * ν) (fun x _ hx ↦ (truncatedProfile_eq_zero hχ hν hx.le).1) hgx
  obtain ⟨hψ, -, -⟩ := hΨ.cutoffStream_jets hc
    ((contDiffOn_truncatedProfile_fst hP hχ hν).of_le (by norm_num))
    (by positivity : (0 : ℝ) < 2 * ν) (fun x _ hx ↦ (truncatedProfile_eq_zero hχ hν hx.le).1) hgx
  change Tendsto (∂[0] (∂[0] (∂[1] (profileTemperatureResidual P (truncatedProfile P χ ν) c Ψ))))
    _ _
    ∧ ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
      (∂[1] (profileTemperatureResidual P (truncatedProfile P χ ν) c Ψ)) x
  rw [profileTemperatureResidual_eq]
  refine ⟨?_, ?_⟩
  · convert h using 2
    ring
  · filter_upwards [eventually_contDiffAt_temperatureTendency hP hχ hν hc P.spatialRate
      (P.spatialRate + 2 * profileVorticityRate P c Ψ) hψ.smooth] with x hx
    exact hx.partialDeriv 1 (by norm_num)

end Residual

/-! ### The 3D linearization on a state vanishing to first order -/

/-- **A state vanishing to first order at the wall point with the symmetry of the modes**: its
components are smooth up to the boundary of order three, `ω` and `η` odd in `x`, `ξ` even and zero
on the vertical axis, and `ω_x`, `η_x` tend to zero at the wall point (the other first jets
vanish by the symmetry). -/
structure IsQuadraticJetState (G : PerturbationState) : Prop where
  /-- The vorticity component is odd. -/
  omega : IsOddJetField 3 G.omega
  /-- The `η` component is odd. -/
  eta : IsOddJetField 3 G.eta
  /-- The `ξ` component is even and zero on the vertical axis. -/
  xi : IsEvenAxisJetField 3 G.xi
  /-- `ω_x → 0` at the wall point. -/
  tendsto_omega_x : Tendsto (∂[0] G.omega) (𝓝[upperHalfPlane] 0) (𝓝 0)
  /-- `η_x → 0` at the wall point. -/
  tendsto_eta_x : Tendsto (∂[0] G.eta) (𝓝[upperHalfPlane] 0) (𝓝 0)

section Linearization

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν c : ℝ} {Ψ φ : ℝ^2 → ℝ} {G : PerturbationState}

/-- **The vorticity component of the 3D linearization near the wall point**: the Boussinesq
vorticity tendency of `G` with the localized profile stream, the corrections `-(c/r) ψ ωₓ` and
`(r⁻⁴ - 1) η`, and the velocity term `c_ω(φ) ω̄ - (∇^⊥φ)·∇ω̄ - (c/r) φ ω̄ₓ` of the stream `φ` of
`G`. -/
theorem rescaledLinearization_omega_eqOn (hχ : IsTruncationCutoff χ) (hν : 0 < ν) (hc : 0 < c)
    (Ψ φ : ℝ^2 → ℝ) (G : PerturbationState) :
    EqOn (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).omega
      (fun x ↦ rescaledVorticityTendency P.spatialRate (profileVorticityRate P c Ψ) G.omega
            G.eta (cutoffStream c Ψ) x -
          c / (1 - c * x 1) * (cutoffStream c Ψ x * (∂[0] G.omega) x) +
          (((1 - c * x 1) ^ 4)⁻¹ - 1) * G.eta x +
        rescaledVorticityTendency 0 (rescaledStrain c φ) P.vorticity (fun _ ↦ 0)
          (cutoffStream c φ) x -
        c / (1 - c * x 1) * (cutoffStream c φ x * (∂[0] P.vorticity) x))
      (upperHalfPlane ∩ ball 0 (min ν (1 / (8 * c)))) := by
  intro x hx
  have hxb := mem_ball_zero_iff.1 hx.2
  have hxν : ‖x‖ < ν := hxb.trans_le (min_le_left _ _)
  have hxc : ‖x‖ < 1 / (8 * c) := hxb.trans_le (min_le_right _ _)
  have h1 : (truncatedProfile P χ ν).1 =ᶠ[𝓝 x] P.vorticity :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxν)) fun y hy ↦
      truncatedProfile_fst_eq hχ hν (mem_ball_zero_iff.1 hy).le
  have h3 : Ψ =ᶠ[𝓝 x] cutoffStream c Ψ :=
    (eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxc))
      (cutoffStream_eqOn (φ := Ψ) hc)).symm
  have h4 : φ =ᶠ[𝓝 x] cutoffStream c φ :=
    (eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxc))
      (cutoffStream_eqOn (φ := φ) hc)).symm
  have d1 : ∀ i : Fin 2, (∂[i] (truncatedProfile P χ ν).1) x = (∂[i] P.vorticity) x :=
    fun i ↦ partialDeriv_eq_of_fderiv_eq (h1.fderiv_eq (𝕜 := ℝ)) i
  have d3 : ∀ i : Fin 2, (∂[i] Ψ) x = (∂[i] (cutoffStream c Ψ)) x :=
    fun i ↦ partialDeriv_eq_of_fderiv_eq (h3.fderiv_eq (𝕜 := ℝ)) i
  have d4 : ∀ i : Fin 2, (∂[i] φ) x = (∂[i] (cutoffStream c φ)) x :=
    fun i ↦ partialDeriv_eq_of_fderiv_eq (h4.fderiv_eq (𝕜 := ℝ)) i
  have v1 : (truncatedProfile P χ ν).1 x = P.vorticity x := h1.self_of_nhds
  have v3 : Ψ x = cutoffStream c Ψ x := h3.self_of_nhds
  have v4 : φ x = cutoffStream c φ x := h4.self_of_nhds
  simp only [rescaledLinearization, rescaledVorticityTendency,
    advectiveDerivative_eq_sum_mul_partialDeriv, IncompressibleFlow.planarStreamVelocity,
    Fin.sum_univ_two, profileTransport,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rescaledVelocity, radius]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [d1 0, d1 1, d3 0, d3 1, d4 0, d4 1, v1, v3, v4]
  ring

/-- **The vorticity jet of the 3D linearization on a state vanishing to first order**:
`∂ₓ∂ᵧ(𝓛 G)₁ → (c̄_ω,E - 2 c̄_l) ω_xy(0) + η_xy(0) + u_x(φ)(0) ω̄_xy(0)` for the stream `φ` of
`G.ω` at the scale `c`. Applied to the finite-rank part, it gives the jet of the operator
difference in the coefficients of the nonlinear modes. Proof: near the wall point the component
is a Boussinesq tendency plus corrections (`rescaledLinearization_omega_eqOn`); the jet of each
term is computed, and the first jets of `G` vanish. -/
theorem tendsto_mixedDeriv_rescaledLinearization_omega (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hc : 0 < c) (hΨ : IsRescaledStream c (truncatedProfile P χ ν).1 Ψ)
    (hG : IsQuadraticJetState G) (hGC : ContDiffOn ℝ 3 G.omega H̄) {R : ℝ} (hR : 0 < R)
    (hG0 : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → G.omega x = 0) (hφ : IsRescaledStream c G.omega φ)
    {q₀ q₁ : ℝ} (hq₀ : Tendsto (∂[0] (∂[1] G.omega)) (𝓝[upperHalfPlane] 0) (𝓝 q₀))
    (hq₁ : Tendsto (∂[0] (∂[1] G.eta)) (𝓝[upperHalfPlane] 0) (𝓝 q₁)) :
    Tendsto (∂[0] (∂[1] (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).omega))
      (𝓝[upperHalfPlane] 0)
      (𝓝 ((profileVorticityRate P c Ψ - 2 * P.spatialRate) * q₀ + q₁ +
        rescaledStrain c φ * mixedDerivAtOrigin P.vorticity)) ∧
      ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
        (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).omega x := by
  set ψ := cutoffStream c Ψ
  set ψ₂ := cutoffStream c φ
  set s := rescaledStrain c Ψ
  set s₂ := rescaledStrain c φ
  have hgx : Tendsto (∂[0] (truncatedProfile P χ ν).1) (𝓝[upperHalfPlane] 0)
      (𝓝 (xDerivAtOrigin P.vorticity)) :=
    tendsto_partialDeriv_congr_ball hν (fun x hx ↦
      truncatedProfile_fst_eq hχ hν (mem_ball_zero_iff.1 hx.2).le) 0 hP.tendsto_xDeriv_vorticity
  obtain ⟨hψ, hux, huxy⟩ := hΨ.cutoffStream_jets hc
    ((contDiffOn_truncatedProfile_fst hP hχ hν).of_le (by norm_num))
    (by positivity : (0 : ℝ) < 2 * ν)
    (fun x _ hx ↦ (truncatedProfile_eq_zero hχ hν hx.le).1) hgx
  obtain ⟨hψ₂, hux₂, huxy₂⟩ := hφ.cutoffStream_jets hc hGC hR hG0 hG.tendsto_omega_x
  -- the tendency of `G`
  have hA := tendsto_mixedDeriv_vorticityTendency P.spatialRate (profileVorticityRate P c Ψ)
    hG.omega (hG.eta.smooth.mono (by norm_num)) hψ hG.tendsto_omega_x hq₀ hq₁ hux huxy
  have hAs : IsSmoothToBoundary 2 (rescaledVorticityTendency P.spatialRate
      (profileVorticityRate P c Ψ) G.omega G.eta ψ) :=
    IsSmoothToBoundary.rescaledVorticityTendency _ _ hG.omega.smooth
      (hG.eta.smooth.mono (by norm_num)) (hψ.smooth.mono (by norm_num))
  -- the correction `(c/r) ψ ωₓ`
  have hGx : IsSmoothToBoundary 2 (∂[0] G.omega) := hG.omega.smooth.partialDeriv 0
  have hfB : IsSmoothToBoundary 2 (fun x ↦ ψ x * (∂[0] G.omega) x) :=
    (hψ.smooth.mono (by norm_num)).mul hGx
  have tψ := hψ.tendsto_of_parity [] (by simp) (by decide)
  have tψy := hψ.tendsto_of_parity [1] (by simp) (by decide)
  obtain ⟨L₁, tGxy⟩ := hGx.exists_tendsto [1] (by simp)
  obtain ⟨L₂, tGxx⟩ := hGx.exists_tendsto [0] (by simp)
  obtain ⟨L₃, tGxxy⟩ := hGx.exists_tendsto [0, 1] (by simp)
  have hBx := IsSmoothToBoundary.tendsto_partialDeriv_mul (hψ.smooth.mono (by norm_num))
    (hGx.mono (by norm_num)) 0 tψ hψ.tendsto_x hG.tendsto_omega_x tGxx
  have hBxy := IsSmoothToBoundary.tendsto_partialDeriv_partialDeriv_mul
    (hψ.smooth.mono (by norm_num)) hGx 1 0 tψ tψy hψ.tendsto_x hux hG.tendsto_omega_x tGxy tGxx
    tGxxy
  have hB := tendsto_mixedDeriv_vertical_mul (contDiffAt_wallFactor c) hfB hBx hBxy
  -- the correction `(r⁻⁴ - 1) η`
  have hC := tendsto_mixedDeriv_vertical_mul (contDiffAt_wallCoefficient c)
    (hG.eta.smooth.mono (by norm_num)) hG.tendsto_eta_x hq₁
  -- the velocity term of `φ`
  have hD := tendsto_mixedDeriv_vorticityTendency 0 s₂ (hP.oddVorticity.mono (by norm_num))
    (IsSmoothToBoundary.const 0) hψ₂ hP.tendsto_xDeriv_vorticity hP.tendsto_mixedDeriv_vorticity
    tendsto_mixedDeriv_zero hux₂ huxy₂
  have hDs : IsSmoothToBoundary 2 (rescaledVorticityTendency 0 s₂ P.vorticity (fun _ ↦ 0) ψ₂) :=
    IsSmoothToBoundary.rescaledVorticityTendency _ _
      (hP.oddVorticity.smooth.mono (by norm_num)) (IsSmoothToBoundary.const 0)
      (hψ₂.smooth.mono (by norm_num))
  -- the correction `(c/r) φ ω̄ₓ`
  have hωx : IsSmoothToBoundary 3 (∂[0] P.vorticity) := hP.oddVorticity.smooth.partialDeriv 0
  have hfE : IsSmoothToBoundary 2 (fun x ↦ ψ₂ x * (∂[0] P.vorticity) x) :=
    (hψ₂.smooth.mono (by norm_num)).mul (hωx.mono (by norm_num))
  have tψ₂ := hψ₂.tendsto_of_parity [] (by simp) (by decide)
  have tψ₂y := hψ₂.tendsto_of_parity [1] (by simp) (by decide)
  obtain ⟨M₁, tωxy⟩ := hωx.exists_tendsto [1] (by simp)
  obtain ⟨M₂, tωxx⟩ := hωx.exists_tendsto [0] (by simp)
  obtain ⟨M₃, tωxxy⟩ := hωx.exists_tendsto [0, 1] (by simp)
  have hEx := IsSmoothToBoundary.tendsto_partialDeriv_mul (hψ₂.smooth.mono (by norm_num))
    (hωx.mono (by norm_num)) 0 tψ₂ hψ₂.tendsto_x hP.tendsto_xDeriv_vorticity tωxx
  have hExy := IsSmoothToBoundary.tendsto_partialDeriv_partialDeriv_mul
    (hψ₂.smooth.mono (by norm_num)) (hωx.mono (by norm_num)) 1 0 tψ₂ tψ₂y hψ₂.tendsto_x hux₂
    hP.tendsto_xDeriv_vorticity tωxy tωxx tωxxy
  have hE := tendsto_mixedDeriv_vertical_mul (contDiffAt_wallFactor c) hfE hEx hExy
  -- the sum
  have eB := eventually_contDiffAt_vertical_mul (by norm_num) (contDiffAt_wallFactor c) hfB
  have eC := eventually_contDiffAt_vertical_mul (k := 2) (by norm_num)
    (contDiffAt_wallCoefficient c) (hG.eta.smooth.mono (by norm_num))
  have eE := eventually_contDiffAt_vertical_mul (by norm_num) (contDiffAt_wallFactor c) hfE
  have e1 : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
      (fun x ↦ rescaledVorticityTendency P.spatialRate (profileVorticityRate P c Ψ) G.omega G.eta
        ψ x - c / (1 - c * x 1) * (ψ x * (∂[0] G.omega) x)) x := by
    filter_upwards [hAs.eventually_contDiffAt, eB] with x h1 h2 using h1.sub h2
  have e2 : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
      (fun x ↦ rescaledVorticityTendency P.spatialRate (profileVorticityRate P c Ψ) G.omega G.eta
        ψ x - c / (1 - c * x 1) * (ψ x * (∂[0] G.omega) x) +
        (((1 - c * x 1) ^ 4)⁻¹ - 1) * G.eta x) x := by
    filter_upwards [e1, eC] with x h1 h2 using h1.add h2
  have e3 : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
      (fun x ↦ rescaledVorticityTendency P.spatialRate (profileVorticityRate P c Ψ) G.omega G.eta
        ψ x - c / (1 - c * x 1) * (ψ x * (∂[0] G.omega) x) +
        (((1 - c * x 1) ^ 4)⁻¹ - 1) * G.eta x +
        rescaledVorticityTendency 0 s₂ P.vorticity (fun _ ↦ 0) ψ₂ x) x := by
    filter_upwards [e2, hDs.eventually_contDiffAt] with x h1 h2 using h1.add h2
  have hM := tendsto_mixedDeriv_sub 1 0 e3 eE (tendsto_mixedDeriv_add 1 0 e2
    hDs.eventually_contDiffAt (tendsto_mixedDeriv_add 1 0 e1 eC
      (tendsto_mixedDeriv_sub 1 0 hAs.eventually_contDiffAt eB hA hB) hC) hD) hE
  refine ⟨tendsto_mixedDeriv_congr_ball (pos_min_radius hν hc)
    (rescaledLinearization_omega_eqOn hχ hν hc Ψ φ G) 1 0 ?_, eventually_contDiffAt_of_eqOn_ball
      (pos_min_radius hν hc) (rescaledLinearization_omega_eqOn hχ hν hc Ψ φ G) ?_⟩
  · convert hM using 2
    rw [deriv_wallCoefficient]
    ring
  · filter_upwards [e3, eE] with x h1 h2 using h1.sub h2

/-- The velocity part of the 3D linearization: the temperature tendency with the rates `0` and
`2 c_ω(φ)` of the stream `φ`. -/
theorem velocityPart_eq (c σ : ℝ) (φ θ : ℝ^2 → ℝ) :
    (fun x ↦ σ * θ x - advectiveDerivative (fun y ↦ (0 : ℝ) • y + rescaledVelocity c φ y) θ x) =
      fun x ↦ σ * θ x - advectiveDerivative (rescaledVelocity c φ) θ x := by
  funext x
  simp only [zero_smul, zero_add]

/-- **The `η` component of the 3D linearization near the wall point**: the Boussinesq `η`
tendency of `G` with the localized profile stream minus `(c/r) ∂ₓ(ψ η)`, plus the horizontal
derivative of the temperature tendency with the rates `0`, `2 c_ω(φ)` of the stream `φ` of `G`. -/
theorem rescaledLinearization_eta_eqOn (hν : 0 < ν) (hc : 0 < c)
    (Ψ φ : ℝ^2 → ℝ) (G : PerturbationState) (hψ : IsSmoothToBoundary 2 (cutoffStream c Ψ))
    (hGη : IsSmoothToBoundary 1 G.eta) (hT : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2),
      DifferentiableAt ℝ (advectiveDerivative (rescaledVelocity c φ) (truncatedProfile P χ ν).2) x)
    (hQ : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2),
      DifferentiableAt ℝ (truncatedProfile P χ ν).2 x) :
    ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2),
      (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).eta x =
        rescaledEtaTendency P.spatialRate (P.spatialRate + 2 * profileVorticityRate P c Ψ) G.eta
            G.xi (cutoffStream c Ψ) x -
          c / (1 - c * x 1) * (∂[0] (fun y ↦ cutoffStream c Ψ y * G.eta y)) x +
        (∂[0] (fun y ↦ 2 * rescaledStrain c φ * (truncatedProfile P χ ν).2 y -
          advectiveDerivative (fun z ↦ (0 : ℝ) • z + rescaledVelocity c φ z)
            (truncatedProfile P χ ν).2 y)) x := by
  filter_upwards [inter_mem_nhdsWithin upperHalfPlane (ball_mem_nhds (0 : ℝ^2)
    (pos_min_radius hν hc)), hT, hQ] with x hx hTx hQx
  have hxb := mem_ball_zero_iff.1 hx.2
  have hxc : ‖x‖ < 1 / (8 * c) := hxb.trans_le (min_le_right _ _)
  have hr0 : 1 - c * x 1 ≠ 0 := (radius_pos_of_mem_ball hc hxc).ne'
  set ψ := cutoffStream c Ψ
  have h3 : Ψ =ᶠ[𝓝 x] ψ :=
    (eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxc))
      (cutoffStream_eqOn (φ := Ψ) hc)).symm
  have d3 : ∀ i : Fin 2, (∂[i] Ψ) x = (∂[i] ψ) x :=
    fun i ↦ partialDeriv_eq_of_fderiv_eq (h3.fderiv_eq (𝕜 := ℝ)) i
  have v3 : Ψ x = ψ x := h3.self_of_nhds
  -- the derivatives of the profile velocity
  have hψd : DifferentiableAt ℝ ψ x := hψ.differentiableAt [] (by norm_num) hx.1
  have hψ1d : DifferentiableAt ℝ (∂[(1 : Fin 2)] ψ) x := hψ.differentiableAt [1] (by norm_num) hx.1
  have hHd : DifferentiableAt ℝ (fun t : ℝ ↦ c / (1 - c * t)) (x 1) :=
    (differentiableAt_const _).div (by fun_prop) hr0
  have hV0 : (fun y ↦ rescaledVelocity c Ψ y 0) =ᶠ[𝓝 x]
      fun y ↦ -(∂[(1 : Fin 2)] ψ) y + c / (1 - c * y 1) * ψ y := by
    filter_upwards [h3, h3.iteratedPartialDeriv [1]] with y hy hy1
    simp only [rescaledVelocity, radius, Fin.isValue, Matrix.cons_val_zero]
    change -(iteratedPartialDeriv [1] Ψ y) + c / (1 - c * y 1) * Ψ y = _
    rw [hy1, hy]
    rfl
  have hV1 : (fun y ↦ rescaledVelocity c Ψ y 1) =ᶠ[𝓝 x] fun y ↦ (∂[(0 : Fin 2)] ψ) y := by
    filter_upwards [h3.iteratedPartialDeriv [0]] with y hy0
    simp only [rescaledVelocity, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact hy0
  have dV0 : (∂[(0 : Fin 2)] (fun y ↦ rescaledVelocity c Ψ y 0)) x =
      -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ)) x + c / (1 - c * x 1) * (∂[(0 : Fin 2)] ψ) x := by
    have hd1 : DifferentiableAt ℝ (fun y ↦ -(∂[(1 : Fin 2)] ψ) y) x := hψ1d.neg
    have hd2 : DifferentiableAt ℝ (fun y : ℝ^2 ↦ c / (1 - c * y 1) * ψ y) x :=
      (hHd.fun_comp' x (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt).fun_mul hψd
    rw [partialDeriv_eq_of_fderiv_eq (hV0.fderiv_eq (𝕜 := ℝ)) 0, partialDeriv_add hd1 hd2,
      partialDeriv_neg_fun, partialDeriv_zero_mul_of_vertical hHd hψd]
  have dV1 : (∂[(0 : Fin 2)] (fun y ↦ rescaledVelocity c Ψ y 1)) x =
      (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] ψ)) x :=
    partialDeriv_eq_of_fderiv_eq (hV1.fderiv_eq (𝕜 := ℝ)) 0
  -- the velocity part
  have hvel : -(∂[(0 : Fin 2)] (advectiveDerivative (rescaledVelocity c φ)
        (truncatedProfile P χ ν).2)) x +
      2 * rescaledStrain c φ * (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) x =
      (∂[0] (fun y ↦ 2 * rescaledStrain c φ * (truncatedProfile P χ ν).2 y -
        advectiveDerivative (fun z ↦ (0 : ℝ) • z + rescaledVelocity c φ z)
          (truncatedProfile P χ ν).2 y)) x := by
    rw [velocityPart_eq, partialDeriv_sub (hQx.const_mul _) hTx, partialDeriv_const_mul_fun]
    ring
  have hprod : (∂[(0 : Fin 2)] (fun y ↦ ψ y * G.eta y)) x =
      (∂[(0 : Fin 2)] ψ) x * G.eta x + ψ x * (∂[(0 : Fin 2)] G.eta) x :=
    partialDeriv_mul hψd (hGη.differentiableAt [] (by norm_num) hx.1)
  rw [← hvel]
  simp only [rescaledLinearization, rescaledEtaTendency_eq,
    advectiveDerivative_eq_sum_mul_partialDeriv,
    Fin.sum_univ_two, profileTransport, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [dV0, dV1, hprod]
  simp only [rescaledVelocity, radius, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [d3 0, d3 1, v3]
  ring

/-- **The `η` jet of the 3D linearization on a state vanishing to first order**:
`∂ₓ∂ᵧ(𝓛 G)₂ → (2 c̄_ω,E - 2 c̄_l - u_x(Ψ)(0)) η_xy(0) + u_x(φ)(0) θ̄_xyx(0)`. -/
theorem tendsto_mixedDeriv_rescaledLinearization_eta (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hc : 0 < c) (hΨ : IsRescaledStream c (truncatedProfile P χ ν).1 Ψ)
    (hG : IsQuadraticJetState G) (hGC : ContDiffOn ℝ 3 G.omega H̄) {R : ℝ} (hR : 0 < R)
    (hG0 : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → G.omega x = 0) (hφ : IsRescaledStream c G.omega φ)
    {q₁ : ℝ} (hq₁ : Tendsto (∂[0] (∂[1] G.eta)) (𝓝[upperHalfPlane] 0) (𝓝 q₁)) :
    Tendsto (∂[0] (∂[1] (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).eta))
      (𝓝[upperHalfPlane] 0)
      (𝓝 ((2 * profileVorticityRate P c Ψ - 2 * P.spatialRate - rescaledStrain c Ψ) * q₁ +
        rescaledStrain c φ * mixedDerivAtOrigin P.state.eta)) ∧
      ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
        (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).eta x := by
  set ψ := cutoffStream c Ψ
  set s := rescaledStrain c Ψ
  set s₂ := rescaledStrain c φ
  set cθ := P.spatialRate + 2 * profileVorticityRate P c Ψ with hcθ
  have hgx : Tendsto (∂[0] (truncatedProfile P χ ν).1) (𝓝[upperHalfPlane] 0)
      (𝓝 (xDerivAtOrigin P.vorticity)) :=
    tendsto_partialDeriv_congr_ball hν (fun x hx ↦
      truncatedProfile_fst_eq hχ hν (mem_ball_zero_iff.1 hx.2).le) 0 hP.tendsto_xDeriv_vorticity
  obtain ⟨hψ, hux, huxy⟩ := hΨ.cutoffStream_jets hc
    ((contDiffOn_truncatedProfile_fst hP hχ hν).of_le (by norm_num))
    (by positivity : (0 : ℝ) < 2 * ν)
    (fun x _ hx ↦ (truncatedProfile_eq_zero hχ hν hx.le).1) hgx
  obtain ⟨hψ₂, -, -⟩ := hφ.cutoffStream_jets hc hGC hR hG0 hG.tendsto_omega_x
  -- the tendency of `G`
  have hA := tendsto_mixedDeriv_etaTendency P.spatialRate cθ hG.eta (hG.xi.mono (by norm_num)) hψ
    hG.tendsto_eta_x hq₁ hux huxy
  have hAs : IsSmoothToBoundary 2 (rescaledEtaTendency P.spatialRate cθ G.eta G.xi ψ) :=
    IsSmoothToBoundary.rescaledEtaTendency _ _ hG.eta.smooth (hG.xi.smooth.mono (by norm_num))
      hψ.smooth
  -- the correction `(c/r) ∂ₓ(ψ η)`
  have hP3 : IsSmoothToBoundary 3 (fun x ↦ ψ x * G.eta x) :=
    (hψ.smooth.mono (by norm_num)).mul hG.eta.smooth
  have hfB : IsSmoothToBoundary 2 (∂[0] (fun x ↦ ψ x * G.eta x)) := hP3.partialDeriv 0
  have hB := tendsto_mixedDeriv_vertical_mul (contDiffAt_wallFactor c) hfB
    (tendsto_xxDeriv_mul_of_isJetStream hψ hG.eta hG.tendsto_eta_x)
    (tendsto_xyxDeriv_mul_of_isJetStream hψ hux hG.eta hG.tendsto_eta_x)
  -- the velocity part
  have hV := tendsto_mixedDeriv_temperatureTendency hP hχ hν hc 0 (2 * s₂) hφ hGC hR hG0
    hG.tendsto_omega_x
  have eV : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
      (∂[0] (fun y ↦ 2 * s₂ * (truncatedProfile P χ ν).2 y -
        advectiveDerivative (fun z ↦ (0 : ℝ) • z + rescaledVelocity c φ z)
          (truncatedProfile P χ ν).2 y)) x := by
    filter_upwards [eventually_contDiffAt_temperatureTendency hP hχ hν hc 0 (2 * s₂)
      hψ₂.smooth] with x hx
    exact hx.partialDeriv 0 (by norm_num)
  -- the sum
  have eB := eventually_contDiffAt_vertical_mul (by norm_num) (contDiffAt_wallFactor c) hfB
  have e1 : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
      (fun x ↦ rescaledEtaTendency P.spatialRate cθ G.eta G.xi ψ x -
        c / (1 - c * x 1) * (∂[0] (fun y ↦ ψ y * G.eta y)) x) x := by
    filter_upwards [hAs.eventually_contDiffAt, eB] with x h1 h2 using h1.sub h2
  have hM := tendsto_mixedDeriv_add 1 0 e1 eV
    (tendsto_mixedDeriv_sub 1 0 hAs.eventually_contDiffAt eB hA hB) hV
  -- the differentiability hypotheses of the decomposition
  have hQ : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2),
      DifferentiableAt ℝ (truncatedProfile P χ ν).2 x := by
    filter_upwards [(isSmoothToBoundary_truncatedProfile_snd hP hχ hν).eventually_contDiffAt]
      with x hx using hx.differentiableAt (by norm_num)
  have hT : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), DifferentiableAt ℝ
      (advectiveDerivative (rescaledVelocity c φ) (truncatedProfile P χ ν).2) x := by
    filter_upwards [eventually_contDiffAt_temperatureTendency hP hχ hν hc 0 (2 * s₂)
      hψ₂.smooth, hQ] with x hx hQx
    have hd := hx.differentiableAt (by norm_num)
    rw [velocityPart_eq] at hd
    refine ((hQx.const_mul (2 * s₂)).sub hd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  have hEq := rescaledLinearization_eta_eqOn (χ := χ) hν hc Ψ φ G (hψ.smooth.mono (by norm_num))
    (hG.eta.smooth.mono (by norm_num)) hT hQ
  obtain ⟨ε, hε, hEqOn⟩ := eqOn_ball_of_eventually hEq
  refine ⟨tendsto_mixedDeriv_congr_ball hε hEqOn 1 0 ?_,
    eventually_contDiffAt_of_eqOn_ball hε hEqOn ?_⟩
  · convert hM using 2
    rw [hcθ]
    ring
  · filter_upwards [e1, eV] with x h1 h2 using h1.add h2

/-- **The `ξ` component of the 3D linearization near the wall point**: the Boussinesq `ξ`
tendency of `G` with the localized profile stream, minus `(c/r)(ψ ξₓ + ψᵧ η)` and
`(c/r)' ψ η`, plus the vertical derivative of the temperature tendency with the rates `0`,
`2 c_ω(φ)` of the stream `φ` of `G`. -/
theorem rescaledLinearization_xi_eqOn (hν : 0 < ν) (hc : 0 < c)
    (Ψ φ : ℝ^2 → ℝ) (G : PerturbationState) (hψ : IsSmoothToBoundary 2 (cutoffStream c Ψ))
    (hT : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2),
      DifferentiableAt ℝ (advectiveDerivative (rescaledVelocity c φ) (truncatedProfile P χ ν).2) x)
    (hQ : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2),
      DifferentiableAt ℝ (truncatedProfile P χ ν).2 x) :
    ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2),
      (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).xi x =
        rescaledXiTendency P.spatialRate (P.spatialRate + 2 * profileVorticityRate P c Ψ) G.eta
            G.xi (cutoffStream c Ψ) x -
          c / (1 - c * x 1) * (cutoffStream c Ψ x * (∂[0] G.xi) x +
            (∂[1] (cutoffStream c Ψ)) x * G.eta x) -
          deriv (fun t : ℝ ↦ c / (1 - c * t)) (x 1) * (cutoffStream c Ψ x * G.eta x) +
        (∂[1] (fun y ↦ 2 * rescaledStrain c φ * (truncatedProfile P χ ν).2 y -
          advectiveDerivative (fun z ↦ (0 : ℝ) • z + rescaledVelocity c φ z)
            (truncatedProfile P χ ν).2 y)) x := by
  filter_upwards [inter_mem_nhdsWithin upperHalfPlane (ball_mem_nhds (0 : ℝ^2)
    (pos_min_radius hν hc)), hT, hQ] with x hx hTx hQx
  have hxb := mem_ball_zero_iff.1 hx.2
  have hxc : ‖x‖ < 1 / (8 * c) := hxb.trans_le (min_le_right _ _)
  have hr0 : 1 - c * x 1 ≠ 0 := (radius_pos_of_mem_ball hc hxc).ne'
  set ψ := cutoffStream c Ψ
  have h3 : Ψ =ᶠ[𝓝 x] ψ :=
    (eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxc))
      (cutoffStream_eqOn (φ := Ψ) hc)).symm
  have d3 : ∀ i : Fin 2, (∂[i] Ψ) x = (∂[i] ψ) x :=
    fun i ↦ partialDeriv_eq_of_fderiv_eq (h3.fderiv_eq (𝕜 := ℝ)) i
  have v3 : Ψ x = ψ x := h3.self_of_nhds
  have hψd : DifferentiableAt ℝ ψ x := hψ.differentiableAt [] (by norm_num) hx.1
  have hψ1d : DifferentiableAt ℝ (∂[(1 : Fin 2)] ψ) x := hψ.differentiableAt [1] (by norm_num) hx.1
  have hHd : DifferentiableAt ℝ (fun t : ℝ ↦ c / (1 - c * t)) (x 1) :=
    (differentiableAt_const _).div (by fun_prop) hr0
  have hV0 : (fun y ↦ rescaledVelocity c Ψ y 0) =ᶠ[𝓝 x]
      fun y ↦ -(∂[(1 : Fin 2)] ψ) y + c / (1 - c * y 1) * ψ y := by
    filter_upwards [h3, h3.iteratedPartialDeriv [1]] with y hy hy1
    simp only [rescaledVelocity, radius, Fin.isValue, Matrix.cons_val_zero]
    change -(iteratedPartialDeriv [1] Ψ y) + c / (1 - c * y 1) * Ψ y = _
    rw [hy1, hy]
    rfl
  have hV1 : (fun y ↦ rescaledVelocity c Ψ y 1) =ᶠ[𝓝 x] fun y ↦ (∂[(0 : Fin 2)] ψ) y := by
    filter_upwards [h3.iteratedPartialDeriv [0]] with y hy0
    simp only [rescaledVelocity, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact hy0
  have dV0 : (∂[(1 : Fin 2)] (fun y ↦ rescaledVelocity c Ψ y 0)) x =
      -(∂[(1 : Fin 2)] (∂[(1 : Fin 2)] ψ)) x +
        (deriv (fun t : ℝ ↦ c / (1 - c * t)) (x 1) * ψ x +
          c / (1 - c * x 1) * (∂[(1 : Fin 2)] ψ) x) := by
    have hd1 : DifferentiableAt ℝ (fun y ↦ -(∂[(1 : Fin 2)] ψ) y) x := hψ1d.neg
    have hd2 : DifferentiableAt ℝ (fun y : ℝ^2 ↦ c / (1 - c * y 1) * ψ y) x :=
      (hHd.fun_comp' x (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt).fun_mul hψd
    rw [partialDeriv_eq_of_fderiv_eq (hV0.fderiv_eq (𝕜 := ℝ)) 1, partialDeriv_add hd1 hd2,
      partialDeriv_neg_fun, partialDeriv_one_mul_of_vertical hHd hψd]
  have dV1 : (∂[(1 : Fin 2)] (fun y ↦ rescaledVelocity c Ψ y 1)) x =
      (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] ψ)) x :=
    partialDeriv_eq_of_fderiv_eq (hV1.fderiv_eq (𝕜 := ℝ)) 1
  have hvel : -(∂[(1 : Fin 2)] (advectiveDerivative (rescaledVelocity c φ)
        (truncatedProfile P χ ν).2)) x +
      2 * rescaledStrain c φ * (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x =
      (∂[1] (fun y ↦ 2 * rescaledStrain c φ * (truncatedProfile P χ ν).2 y -
        advectiveDerivative (fun z ↦ (0 : ℝ) • z + rescaledVelocity c φ z)
          (truncatedProfile P χ ν).2 y)) x := by
    rw [velocityPart_eq, partialDeriv_sub (hQx.const_mul _) hTx, partialDeriv_const_mul_fun]
    ring
  rw [← hvel]
  simp only [rescaledLinearization, rescaledXiTendency_eq,
    advectiveDerivative_eq_sum_mul_partialDeriv,
    Fin.sum_univ_two, profileTransport, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [dV0, dV1]
  simp only [rescaledVelocity, radius, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [d3 0, d3 1, v3]
  ring

/-- **The `ξ` jet of the 3D linearization on a state vanishing to first order**:
`∂ₓ²(𝓛 G)₃ → (2 c̄_ω,E - 2 c̄_l - u_x(Ψ)(0)) ξ_xx(0) + u_x(φ)(0) θ̄_xyx(0)`. -/
theorem tendsto_xxDeriv_rescaledLinearization_xi (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hc : 0 < c) (hΨ : IsRescaledStream c (truncatedProfile P χ ν).1 Ψ)
    (hG : IsQuadraticJetState G) (hGC : ContDiffOn ℝ 3 G.omega H̄) {R : ℝ} (hR : 0 < R)
    (hG0 : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → G.omega x = 0) (hφ : IsRescaledStream c G.omega φ)
    {q₂ : ℝ} (hq₂ : Tendsto (∂[0] (∂[0] G.xi)) (𝓝[upperHalfPlane] 0) (𝓝 q₂)) :
    Tendsto (∂[0] (∂[0] (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).xi))
      (𝓝[upperHalfPlane] 0)
      (𝓝 ((2 * profileVorticityRate P c Ψ - 2 * P.spatialRate - rescaledStrain c Ψ) * q₂ +
        rescaledStrain c φ * mixedDerivAtOrigin P.state.eta)) ∧
      ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
        (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).xi x := by
  set ψ := cutoffStream c Ψ
  set s := rescaledStrain c Ψ
  set s₂ := rescaledStrain c φ
  set cθ := P.spatialRate + 2 * profileVorticityRate P c Ψ with hcθ
  have hgx : Tendsto (∂[0] (truncatedProfile P χ ν).1) (𝓝[upperHalfPlane] 0)
      (𝓝 (xDerivAtOrigin P.vorticity)) :=
    tendsto_partialDeriv_congr_ball hν (fun x hx ↦
      truncatedProfile_fst_eq hχ hν (mem_ball_zero_iff.1 hx.2).le) 0 hP.tendsto_xDeriv_vorticity
  obtain ⟨hψ, hux, huxy⟩ := hΨ.cutoffStream_jets hc
    ((contDiffOn_truncatedProfile_fst hP hχ hν).of_le (by norm_num))
    (by positivity : (0 : ℝ) < 2 * ν)
    (fun x _ hx ↦ (truncatedProfile_eq_zero hχ hν hx.le).1) hgx
  obtain ⟨hψ₂, -, -⟩ := hφ.cutoffStream_jets hc hGC hR hG0 hG.tendsto_omega_x
  -- the tendency of `G`
  have hA := tendsto_partialDeriv_partialDeriv_xiTendency P.spatialRate cθ
    (hG.eta.mono (by norm_num)) hG.xi hψ hG.tendsto_eta_x hq₂ hux huxy
  have hAs : IsSmoothToBoundary 2 (rescaledXiTendency P.spatialRate cθ G.eta G.xi ψ) :=
    IsSmoothToBoundary.rescaledXiTendency _ _ (hG.eta.smooth.mono (by norm_num)) hG.xi.smooth
      hψ.smooth
  -- the correction `(c/r)(ψ ξₓ + ψᵧ η)`
  have hξx : IsSmoothToBoundary 2 (∂[0] G.xi) := hG.xi.smooth.partialDeriv 0
  have hψy : IsSmoothToBoundary 3 (∂[1] ψ) := hψ.smooth.partialDeriv 1
  have hfB : IsSmoothToBoundary 2 (fun x ↦ ψ x * (∂[0] G.xi) x + (∂[1] ψ) x * G.eta x) :=
    ((hψ.smooth.mono (by norm_num)).mul hξx).add
      ((hψy.mono (by norm_num)).mul (hG.eta.smooth.mono (by norm_num)))
  have tψ := hψ.tendsto_of_parity [] (by simp) (by decide)
  have tψy := hψ.tendsto_of_parity [1] (by simp) (by decide)
  have tψxx := hψ.tendsto_of_parity [0, 0] (by simp) (by decide)
  obtain ⟨L₁, tψxxy⟩ := hψ.exists_tendsto [0, 0, 1] (by simp)
  have tξx := hG.xi.smooth.tendsto_zero_of_parity [0] (by simp) hG.xi.even (by simp)
  obtain ⟨L₂, tξxxx⟩ := hG.xi.smooth.exists_tendsto [0, 0, 0] (by simp)
  have tη := hG.eta.smooth.tendsto_zero_of_parity [] (by simp) hG.eta.odd (by simp)
  obtain ⟨L₃, tηxx⟩ := hG.eta.smooth.exists_tendsto [0, 0] (by simp)
  have h1 := IsSmoothToBoundary.tendsto_partialDeriv_partialDeriv_mul
    (hψ.smooth.mono (by norm_num)) hξx 0 0 tψ hψ.tendsto_x hψ.tendsto_x tψxx tξx hq₂ hq₂ tξxxx
  have h2 := IsSmoothToBoundary.tendsto_partialDeriv_partialDeriv_mul (hψy.mono (by norm_num))
    (hG.eta.smooth.mono (by norm_num)) 0 0 tψy hux hux tψxxy tη hG.tendsto_eta_x
    hG.tendsto_eta_x tηxx
  have hfBxx := tendsto_mixedDeriv_add 0 0
    ((hψ.smooth.mono (by norm_num)).mul hξx).eventually_contDiffAt
    ((hψy.mono (by norm_num)).mul (hG.eta.smooth.mono (by norm_num))).eventually_contDiffAt h1 h2
  have hB := tendsto_xxDeriv_vertical_mul (contDiffAt_wallFactor c) hfB hfBxx
  -- the correction `(c/r)' ψ η`
  have hK' : ContDiffAt ℝ 3 (deriv (fun t : ℝ ↦ c / (1 - c * t))) 0 :=
    ((contDiffAt_wallFactor c (n := 4)).fderiv_right (m := 3) (by norm_num)).clm_apply
      contDiffAt_const
  have hfC : IsSmoothToBoundary 2 (fun x ↦ ψ x * G.eta x) :=
    (hψ.smooth.mono (by norm_num)).mul (hG.eta.smooth.mono (by norm_num))
  have hC := tendsto_xxDeriv_vertical_mul hK' hfC
    (tendsto_xxDeriv_mul_of_isJetStream hψ hG.eta hG.tendsto_eta_x)
  -- the velocity part
  have hV := tendsto_xxDeriv_temperatureTendency hP hχ hν hc 0 (2 * s₂) hφ hGC hR hG0
    hG.tendsto_omega_x
  have eV : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
      (∂[1] (fun y ↦ 2 * s₂ * (truncatedProfile P χ ν).2 y -
        advectiveDerivative (fun z ↦ (0 : ℝ) • z + rescaledVelocity c φ z)
          (truncatedProfile P χ ν).2 y)) x := by
    filter_upwards [eventually_contDiffAt_temperatureTendency hP hχ hν hc 0 (2 * s₂)
      hψ₂.smooth] with x hx
    exact hx.partialDeriv 1 (by norm_num)
  -- the sum
  have eB := eventually_contDiffAt_vertical_mul (by norm_num) (contDiffAt_wallFactor c) hfB
  have eC := eventually_contDiffAt_vertical_mul (by norm_num) hK' hfC
  have e1 : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
      (fun x ↦ rescaledXiTendency P.spatialRate cθ G.eta G.xi ψ x -
        c / (1 - c * x 1) * (ψ x * (∂[0] G.xi) x + (∂[1] ψ) x * G.eta x)) x := by
    filter_upwards [hAs.eventually_contDiffAt, eB] with x h1 h2 using h1.sub h2
  have e2 : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
      (fun x ↦ rescaledXiTendency P.spatialRate cθ G.eta G.xi ψ x -
        c / (1 - c * x 1) * (ψ x * (∂[0] G.xi) x + (∂[1] ψ) x * G.eta x) -
        deriv (fun t : ℝ ↦ c / (1 - c * t)) (x 1) * (ψ x * G.eta x)) x := by
    filter_upwards [e1, eC] with x h1 h2 using h1.sub h2
  have hM := tendsto_mixedDeriv_add 0 0 e2 eV
    (tendsto_mixedDeriv_sub 0 0 e1 eC
      (tendsto_mixedDeriv_sub 0 0 hAs.eventually_contDiffAt eB hA hB) hC) hV
  have hQ : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2),
      DifferentiableAt ℝ (truncatedProfile P χ ν).2 x := by
    filter_upwards [(isSmoothToBoundary_truncatedProfile_snd hP hχ hν).eventually_contDiffAt]
      with x hx using hx.differentiableAt (by norm_num)
  have hT : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), DifferentiableAt ℝ
      (advectiveDerivative (rescaledVelocity c φ) (truncatedProfile P χ ν).2) x := by
    filter_upwards [eventually_contDiffAt_temperatureTendency hP hχ hν hc 0 (2 * s₂)
      hψ₂.smooth, hQ] with x hx hQx
    have hd := hx.differentiableAt (by norm_num)
    rw [velocityPart_eq] at hd
    refine ((hQx.const_mul (2 * s₂)).sub hd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  obtain ⟨ε, hε, hEqOn⟩ := eqOn_ball_of_eventually
    (rescaledLinearization_xi_eqOn (χ := χ) hν hc Ψ φ G (hψ.smooth.mono (by norm_num)) hT hQ)
  refine ⟨tendsto_mixedDeriv_congr_ball hε hEqOn 0 0 ?_,
    eventually_contDiffAt_of_eqOn_ball hε hEqOn ?_⟩
  · convert hM using 2
    rw [hcθ]
    ring
  · filter_upwards [e2, eV] with x h1 h2 using h1.add h2

end Linearization

end Euler.BoundaryBlowup
