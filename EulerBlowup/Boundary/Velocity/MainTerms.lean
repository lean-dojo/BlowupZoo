/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Localized.CorrectionHolder
import PDE.Fluid.Incompressible.HalfPlane.DecayingVorticity
import PDE.FDeriv.Calculus
import PDE.FDeriv.Laplacian.Regularity
import PDE.FDeriv.Laplacian.Congruence
import PDE.Spaces.Sobolev.Boundary.Geometry.HalfSpace
import PDE.Fluid.Euler.Axisymmetric.CylinderStreamExistence

/-!
# The main stream and the main source of the 3D Euler problem (Part I, (6.40)-(6.43))

## Motivation

Near the wall the stream function of the cylinder solves an elliptic equation that is not the
Poisson equation of the half-plane. Which function of the stream solves the half-plane Poisson
equation exactly, and with which source? The answer is the pair that every comparison of the 3D
velocity with a planar velocity starts from (step 2 of the Euler outline, the main terms of the
velocity, Part I, Section 6.3; question `bb-steps`).

## The idea

Chen and Hou, Part I, Section 6.3, rewrite the localized elliptic equation (6.19) with `i = 4` so
that its leading part is the half-plane Poisson equation. With `a = 3/4`, `φ† = φ r^{1/2}`,
`Ω† = ω r^{3/2}`, the cutoff `χ₄` and the corrected source `Z` of Proposition 6.9 they set
((6.40))

```text
Ψ = φ† χ₄ + a C_l² φ_xy(0) κ,   Ω = Ω† χ₄ - Z,
```

and obtain `-ΔΨ = Ω` and `φ† χ₄ = Ψ + Ψ₂`, `Ψ₂ = -a C_l² φ_xy(0) κ` ((6.41)). The rank-one term
`a C_l² φ_xy(0) κ` is exactly the correction `∂_xy Z₂,₄(0) (-Δκ)` of `Z`, since
`∂_xy Z₂,₄(0) = (3/4) C_l² ∂_xy φ†(0)` and `∂_xy φ†(0) = ∂_xy φ(0)`. Since `Ψ` is a compactly
supported `C²` function that vanishes on the wall, the Green representation identifies it with
the grouped quadrant potential of `Ω`.

## Main results

The hypotheses are those of Section 6.2 (`IsSupportedRescaledStream c S ω φ`) unless said
otherwise; the scope is all such scales, sources and streams.

* `mainStream c φ`, `mainSource c ω φ` (definitions): `Ψ` and `Ω` of (6.40).
* `neg_laplacian_mainStream`: `-ΔΨ = Ω` on the open upper half-plane.
* `mainStream_eqOn_quadrantPotential`: `Ψ` is the grouped quadrant potential of `Ω` on the closed
  upper half-plane.
* `continuous_mainSource`, `mainSource_coordinateReflection`, `mainSource_eq_zero`,
  `hasCompactSupport_mainSource`: `Ω` is continuous, odd in `x` on the closed upper half-plane
  and compactly supported.
* `mixedDeriv_mainStream_zero` and `exists_abs_mixedDeriv_le` ((6.43)): `Ψ_xy(0) = φ_xy(0)`
  (`κ = O(|x|⁴)` at the origin), and `|φ_xy(0)| ≤ C M` with `M` the weighted sup bound of `Ω†`
  of Proposition 6.7.
* `mainSource_add`, `mainSource_const_smul`, `mainSource_sub`, `mainSource_sum_smul`: at a
  positive scale `Ω` is linear in the pair `(ω, φ)` on `C²` stream functions.
* `contDiff_mainStream`, `mainStream_boundary`, `hasCompactSupport_mainStream`: `Ψ` is `C²`,
  vanishes on the wall and is compactly supported.

## Relations

The localized quantities, the corrected source and the profile `κ` are in the folder
`Localized` (`Localized/Setting.lean`, `Localized/Correction.lean`,
`Localized/CorrectionProfile.lean`, `Localized/CorrectionHolder.lean`). The main source is the
object of the norm estimates of `MainTermsNorm.lean` and `MainTermsWeighted.lean`, and the main
stream of the velocity decomposition of `RemainderDecomposition.lean` and
`RescaledVelocityBounds.lean`. In `Stability/` the main source enters the coefficients of the
modes (`Stability/Linearization.lean`), the coupling comparison
(`Stability/CouplingIdentity.lean`) and the construction of the split
(`Stability/SplitConstruction.lean`), which uses its linearity.

## What stays open

Nothing in this module. The constant of `exists_abs_mixedDeriv_le` is not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.3, (6.40)-(6.43).
-/

@[expose] public noncomputable section

open PDE (laplacian)
open Set Filter Metric GreenFunction SobolevSpace Boussinesq.BoundaryBlowup
open scoped Topology

open SobolevSpace.Approximation (radialCutoff)

open PDE (contDiff_partialDeriv_of_succ laplacian_add partialDeriv_add partialDeriv_const_smul
  partialDeriv_mul)
open PDE.Analysis (evenReflection evenReflection_of_nonneg continuous_evenReflection)

open PDE (laplacian_const_smul partialDeriv_coord)

open PDE (partialDeriv_comp_coord)

open SobolevSpace.HalfSpace (closure_upper_two)
open Euler.Cylinder (differentiableAt_comp_coord)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

local notation "𝐑" => PDE.Common.coordinateReflection

/-- The main stream `Ψ = φ† χ₄ + a C_l² φ_xy(0) κ`, `a = 3/4`, of Part I (6.40). -/
def mainStream (c : ℝ) (φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  weightedStream c φ x * localCutoff c 4 x +
    3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 * correctionProfile x

/-- The main source `Ω = Ω† χ₄ - Z` of Part I (6.40), with the corrected source `Z` of
Proposition 6.9. -/
def mainSource (c : ℝ) (ω φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  localCutoff c 4 x * weightedVorticity c ω x - correctedSource c φ x

variable {c S : ℝ} {ω φ : ℝ^2 → ℝ}

/-! ### The main stream -/

/-- `φ† χ₄ = Ψ - a C_l² φ_xy(0) κ`, the second identity of (6.41). -/
theorem localizedStream_eq_mainStream_sub (c : ℝ) (φ : ℝ^2 → ℝ) (x : ℝ^2) :
    weightedStream c φ x * localCutoff c 4 x =
      mainStream c φ x -
        3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 * correctionProfile x := by
  unfold mainStream; ring

/-- The correction profile is compactly supported. -/
theorem hasCompactSupport_correctionProfile : HasCompactSupport correctionProfile := by
  unfold correctionProfile
  exact (SobolevSpace.Approximation.radialCutoff_hasCompactSupport (n := 2) one_pos).mul_left

/-- The main stream is `C²`. -/
theorem contDiff_mainStream (hc : 0 < c) (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2 (mainStream c φ) := by
  have h1 := contDiff_localizedStream hc (by norm_num : 1 ≤ 4) hφ
  have h2 : ContDiff ℝ 2 correctionProfile := by exact_mod_cast contDiff_correctionProfile 2
  exact h1.add (contDiff_const.mul h2)

/-- The main stream is compactly supported. -/
theorem hasCompactSupport_mainStream (hc : 0 < c) (φ : ℝ^2 → ℝ) :
    HasCompactSupport (mainStream c φ) :=
  (hasCompactSupport_localizedStream hc φ).add hasCompactSupport_correctionProfile.mul_left

/-- The main stream vanishes on the wall. -/
theorem mainStream_boundary (hφ : IsRescaledStream c ω φ) {x : ℝ^2} (hx : x 1 = 0) :
    mainStream c φ x = 0 := by
  unfold mainStream
  rw [localizedStream_boundary hφ hx]
  simp [correctionProfile, hx]

/-- **(6.41)**: `-ΔΨ = Ω` on the open upper half-plane. -/
theorem neg_laplacian_mainStream (hS : IsSupportedRescaledStream c S ω φ) {x : ℝ^2}
    (hx : 0 < x 1) : -laplacian (mainStream c φ) x = mainSource c ω φ x := by
  have hc := hS.scale_pos
  have h1 := (contDiff_localizedStream hc (by norm_num : 1 ≤ 4) hS.stream.contDiff).contDiffAt
    (x := x)
  have h2 : ContDiff ℝ 2 correctionProfile := by exact_mod_cast contDiff_correctionProfile 2
  set k := 3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 with hk
  have hfun : mainStream c φ =
      fun y ↦ weightedStream c φ y * localCutoff c 4 y + k * correctionProfile y := by
    funext y; rfl
  rw [hfun, laplacian_add _ _ x h1 (contDiff_const.mul h2).contDiffAt,
    laplacian_const_smul k correctionProfile x]
  have hloc := neg_laplacian_localizedStream hc (by norm_num : 1 ≤ 4) hS.stream hx
  have hZ : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource c 4 φ))) 0 = k := by
    rw [mixedDeriv_potentialSource_zero hS, mixedDeriv_weightedStream_zero hS]
  unfold mainSource correctedSource
  rw [hZ]
  linarith

/-! ### The main source -/

/-- The main source is continuous. -/
theorem continuous_mainSource (hS : IsSupportedRescaledStream c S ω φ) :
    Continuous (mainSource c ω φ) := by
  have hc := hS.scale_pos
  have hφ := hS.stream.contDiff
  have hZ1 := (contDiff_commutatorSource hc (by norm_num : 1 ≤ 4) hφ).continuous
  have hZ2 := (contDiff_potentialSource hc (by norm_num : 1 ≤ 4) hφ).continuous
  have hL : ContDiff ℝ 1 (laplacian correctionProfile) :=
    (contDiff_correctionProfile 3).coordinate_laplacian (by norm_num)
  have hκ : Continuous (laplacian correctionProfile) := hL.continuous
  unfold mainSource correctedSource
  exact (continuous_localizedVorticity hS.continuous).sub
    ((hZ1.add hZ2).sub (continuous_const.mul hκ.neg))

/-- The main source is compactly supported. -/
theorem hasCompactSupport_mainSource (hc : 0 < c) (ω φ : ℝ^2 → ℝ) :
    HasCompactSupport (mainSource c ω φ) := by
  have hκ : HasCompactSupport (fun x ↦ -laplacian correctionProfile x) :=
    (HasCompactSupport.coordinate_laplacian hasCompactSupport_correctionProfile).neg
  have hZ : HasCompactSupport (correctedSource c φ) :=
    ((hasCompactSupport_commutatorSource hc φ).add (hasCompactSupport_potentialSource hc φ)).sub
      hκ.mul_left
  exact (hasCompactSupport_localizedVorticity hc ω).sub hZ

/-- The main source vanishes outside a closed disc. -/
theorem mainSource_eq_zero (hc : 0 < c) (ω φ : ℝ^2 → ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ^2, R < ‖x‖ → mainSource c ω φ x = 0 := by
  obtain ⟨R, hR⟩ := (hasCompactSupport_mainSource hc ω φ).isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 1, by positivity, fun x hx ↦ ?_⟩
  by_contra h
  have hxs : x ∈ tsupport (mainSource c ω φ) := subset_tsupport _ h
  have := hR hxs
  rw [mem_closedBall, dist_zero_right] at this
  linarith [le_max_left R 1]

/-- The main source is odd in `x` on the open upper half-plane. -/
private theorem mainSource_coordinateReflection_of_pos (hS : IsSupportedRescaledStream c S ω φ)
    {x : ℝ^2} (hx : 0 < x 1) : mainSource c ω φ (𝐑 0 x) = -mainSource c ω φ x := by
  have hc := hS.scale_pos
  unfold mainSource correctedSource
  rw [localizedVorticity_coordinateReflection hS.odd hx.le,
    commutatorSource_coordinateReflection hc (by norm_num) hS.stream hx,
    potentialSource_coordinateReflection hS.stream hx.le,
    laplacian_correctionProfile_coordinateReflection]
  ring

/-- **The main source is odd in `x`** on the closed upper half-plane. -/
theorem mainSource_coordinateReflection (hS : IsSupportedRescaledStream c S ω φ) {x : ℝ^2}
    (hx : 0 ≤ x 1) : mainSource c ω φ (𝐑 0 x) = -mainSource c ω φ x := by
  have hcont := continuous_mainSource hS
  have hR : Continuous (𝐑 0 : ℝ^2 → ℝ^2) :=
    (PDE.Common.coordinateReflectionLinearIsometryEquiv (n := 2) 0).continuous
  have hclosed : IsClosed {y : ℝ^2 | mainSource c ω φ (𝐑 0 y) = -mainSource c ω φ y} :=
    isClosed_eq (hcont.comp hR) hcont.neg
  have hsub : HalfSpace.upper 2 ⊆ {y : ℝ^2 | mainSource c ω φ (𝐑 0 y) = -mainSource c ω φ y} :=
    fun y hy ↦ mainSource_coordinateReflection_of_pos hS hy
  have hx' : x ∈ closure (HalfSpace.upper 2) := by rw [closure_upper_two]; exact hx
  exact hclosed.closure_subset_iff.mpr hsub hx'

/-- **(6.41)**: the main stream is the grouped quadrant potential of the main source on the closed
upper half-plane. -/
theorem mainStream_eqOn_quadrantPotential (hS : IsSupportedRescaledStream c S ω φ) :
    EqOn (mainStream c φ) (quadrantPotential (mainSource c ω φ)) {x : ℝ^2 | 0 ≤ x 1} := by
  have hc := hS.scale_pos
  have hrep := eqOn_halfSpaceGreenPotential_neg_laplacian
    (contDiff_mainStream hc hS.stream.contDiff) (hasCompactSupport_mainStream hc φ)
    (fun x hx ↦ mainStream_boundary hS.stream hx)
  have hcongr : halfSpaceGreenPotential (fun y ↦ -laplacian (mainStream c φ) y) =
      halfSpaceGreenPotential (mainSource c ω φ) :=
    halfSpaceGreenPotential_congr fun y hy ↦ neg_laplacian_mainStream hS hy
  intro x hx
  have hx' : x ∈ closure (HalfSpace.upper 2) := by rw [closure_upper_two]; exact hx
  rw [← hrep hx', hcongr]
  exact IncompressibleFlow.halfSpaceGreenPotential_eq_quadrantPotential (continuous_mainSource hS)
    (hasCompactSupport_mainSource hc ω φ) (fun y hy ↦ mainSource_coordinateReflection hS hy) x

/-! ### The mixed derivative at the origin, (6.43) -/

/-- The cubic `t ↦ -(t³/6)`. -/
private def cubic (t : ℝ) : ℝ := -(t ^ 3 / 6)

private theorem hasDerivAt_cubic (t : ℝ) : HasDerivAt cubic (-(t ^ 2 / 2)) t := by
  have := ((hasDerivAt_pow 3 t).div_const 6).neg
  unfold cubic
  convert this using 1; norm_num; ring

open scoped ContDiff in
/-- The coordinates are smooth. -/
theorem contDiff_apply_coord (j : Fin 2) : ContDiff ℝ ∞ (fun y : ℝ^2 ↦ y j) :=
  (EuclideanSpace.proj j : ℝ^2 →L[ℝ] ℝ).contDiff

/-- The derivatives of a function vanishing near `x` vanish near `x`. -/
theorem partialDeriv_eventuallyEq_zero {f : ℝ^2 → ℝ} {x : ℝ^2}
    (hf : f =ᶠ[𝓝 x] (fun _ ↦ 0)) (k : Fin 2) : ∂[k] f =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  filter_upwards [hf.eventuallyEq_nhds] with y hy
  rw [PDE.partialDeriv_congr_nhds k hy]; exact PDE.partialDeriv_const _

/-- The coordinates are differentiable. -/
theorem differentiableAt_apply_coord (j : Fin 2) (x : ℝ^2) :
    DifferentiableAt ℝ (fun y : ℝ^2 ↦ y j) x :=
  (EuclideanSpace.proj j : ℝ^2 →L[ℝ] ℝ).differentiableAt

/-- `∂₀∂₁ (x y³) = 0` at the origin. -/
private theorem mixedDeriv_cubicMonomial_zero :
    (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (fun y : ℝ^2 ↦ y 0 * cubic (y 1)))) 0 = 0 := by
  have h1 : (∂[(1 : Fin 2)] (fun y : ℝ^2 ↦ y 0 * cubic (y 1))) =
      fun y ↦ y 0 * -(y 1 ^ 2 / 2) := by
    funext y
    rw [partialDeriv_mul (f := fun y : ℝ^2 ↦ y 0) (g := fun y : ℝ^2 ↦ cubic (y 1))
      (differentiableAt_apply_coord 0 y)
      (differentiableAt_comp_coord (i := 1) (hasDerivAt_cubic (y 1)).differentiableAt),
      partialDeriv_coord, partialDeriv_comp_coord 1 1 (hasDerivAt_cubic (y 1)).differentiableAt,
      (hasDerivAt_cubic (y 1)).deriv]
    simp
  rw [h1, partialDeriv_mul (f := fun y : ℝ^2 ↦ y 0) (g := fun y : ℝ^2 ↦ -(y 1 ^ 2 / 2))
    (differentiableAt_apply_coord 0 0)
    (differentiableAt_comp_coord (i := 1) (hasDerivAt_quadratic _).differentiableAt)]
  simp

/-- **(6.43)**: `Ψ_xy(0) = φ_xy(0)`. -/
theorem mixedDeriv_mainStream_zero (hS : IsSupportedRescaledStream c S ω φ) :
    (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (mainStream c φ))) 0 =
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 := by
  have hc := hS.scale_pos
  set k := 3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 with hk
  have hR := cutoffRadius_pos hc 4
  set ρ := min (cutoffRadius c 4) 1 with hρ
  have hρ0 : 0 < ρ := lt_min hR one_pos
  have hev : mainStream c φ =ᶠ[𝓝 0] fun y ↦ weightedStream c φ y + k * (y 0 * cubic (y 1)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ0)] with y hy
    rw [mem_ball_zero_iff] at hy
    have hy4 : ‖y‖ ≤ cutoffRadius c 4 := (hy.le.trans (min_le_left _ _))
    have hy1 : ‖y‖ ≤ 1 := (hy.le.trans (min_le_right _ _))
    unfold mainStream correctionProfile cubic
    rw [localCutoff_eq_one hc hy4, SobolevSpace.Approximation.radialCutoff_eq_one one_pos hy1]
    ring
  have hw : ContDiffAt ℝ 2 (weightedStream c φ) 0 :=
    contDiffAt_weightedStream hc hS.stream.contDiff (by simpa using one_div_pos.mpr hc)
  have hcub : ContDiff ℝ 2 (fun y : ℝ^2 ↦ k * (y 0 * cubic (y 1))) := by
    unfold cubic
    have h0 : ContDiff ℝ 2 (fun y : ℝ^2 ↦ y 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ 2 (fun y : ℝ^2 ↦ y 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
    exact contDiff_const.mul (h0.mul ((h1.pow 3).div_const 6).neg)
  rw [secondPartialDeriv_congr hev, IncompressibleFlow.partialDeriv_partialDeriv_add 1 0 hw
    hcub.contDiffAt, mixedDeriv_weightedStream_zero hS]
  have hk0 : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (fun y : ℝ^2 ↦ k * (y 0 * cubic (y 1))))) 0 = 0 := by
    have hfun : (∂[(1 : Fin 2)] (fun y : ℝ^2 ↦ k * (y 0 * cubic (y 1)))) =
        fun y ↦ k * (∂[(1 : Fin 2)] (fun y : ℝ^2 ↦ y 0 * cubic (y 1))) y := by
      funext y
      exact partialDeriv_const_smul k (f := fun y : ℝ^2 ↦ y 0 * cubic (y 1))
    rw [hfun]
    have h := partialDeriv_const_smul k (f := ∂[(1 : Fin 2)] (fun y : ℝ^2 ↦ y 0 * cubic (y 1)))
      (i := 0) (x := 0)
    simp only [smul_eq_mul] at h
    rw [h, mixedDeriv_cubicMonomial_zero, mul_zero]
  rw [hk0, add_zero]

/-- **(6.43)**: `|φ_xy(0)| ≤ C M` with `M` the weighted sup bound
`|Ω†(y)| (|y|^{-α} + |y|^β) ≤ M` of Proposition 6.7, and `Ψ_xy(0) = φ_xy(0)`. -/
theorem exists_abs_mixedDeriv_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        (∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M) →
        |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| ≤ C * M ∧
          (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (mainStream c φ))) 0 =
            (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 := by
  obtain ⟨ν, C₀, hν, hν32, hC₀, h67⟩ := exists_hessian_localizedStream_sub_le hα hβ hβ1
  refine ⟨ν, C₀ + 4 * (1 / α + 1 / β), hν, hν32, by positivity,
    fun c S M ω φ hS hcS hM ↦ ⟨?_, mixedDeriv_mainStream_zero hS⟩⟩
  obtain ⟨-, heq, hsub⟩ := h67 hS hcS hM
  have hc := hS.scale_pos
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  have hc1 : c ≤ 1 := by
    have : c ≤ c * (1 + S) := le_mul_of_one_le_right hc.le (by linarith [hS.one_le])
    linarith
  have hcβ : c ^ β ≤ 1 := Real.rpow_le_one hc.le hc1 hβ.le
  set F := evenReflection (weightedVorticity c ω)
  have hFcont : Continuous F :=
    continuous_evenReflection (continuous_weightedVorticity hS.continuous).continuousOn
  have hFeq : ∀ y, 0 ≤ y 1 → F y = weightedVorticity c ω y := fun y hy ↦
    evenReflection_of_nonneg (g := weightedVorticity c ω) hy
  have hFM : ∀ y : ℝ^2, 0 < y 1 → |F y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M := fun y hy ↦ by
    rw [hFeq y hy.le]; exact hM y hy
  have hmixF : IncompressibleFlow.mixedCoefficient F =
      IncompressibleFlow.mixedCoefficient (weightedVorticity c ω) := by
    unfold IncompressibleFlow.mixedCoefficient
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_quadrant fun y hy ↦ ?_
    simp only [hFeq y (le_of_lt hy.2)]
  have hmix := IncompressibleFlow.abs_mixedCoefficient_le hFcont hα hβ hFM
  rw [hmixF] at hmix
  rw [← heq]
  calc |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0|
      ≤ |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 -
            IncompressibleFlow.mixedCoefficient (weightedVorticity c ω)| +
          |IncompressibleFlow.mixedCoefficient (weightedVorticity c ω)| := by
        have := abs_sub_abs_le_abs_sub
          ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0)
          (IncompressibleFlow.mixedCoefficient (weightedVorticity c ω))
        linarith
    _ ≤ C₀ * c ^ β * M + 4 * (1 / α + 1 / β) * M := add_le_add hsub hmix
    _ ≤ C₀ * 1 * M + 4 * (1 / α + 1 / β) * M := by gcongr
    _ = (C₀ + 4 * (1 / α + 1 / β)) * M := by ring

/-! ### Linearity of the main source -/

section Linearity

variable {ω₁ ω₂ φ₁ φ₂ : ℝ^2 → ℝ}

private theorem weightedStream_add' (c : ℝ) (φ₁ φ₂ : ℝ^2 → ℝ) :
    weightedStream c (φ₁ + φ₂) = fun x ↦ weightedStream c φ₁ x + weightedStream c φ₂ x :=
  funext fun x ↦ by simp only [weightedStream, Pi.add_apply]; ring

private theorem weightedStream_const_smul' (c A : ℝ) (φ : ℝ^2 → ℝ) :
    weightedStream c (A • φ) = fun x ↦ A * weightedStream c φ x :=
  funext fun x ↦ by simp only [weightedStream, Pi.smul_apply, smul_eq_mul]; ring

private theorem potentialSource_add' (c : ℝ) (i : ℕ) (φ₁ φ₂ : ℝ^2 → ℝ) :
    potentialSource c i (φ₁ + φ₂) = fun x ↦ potentialSource c i φ₁ x + potentialSource c i φ₂ x :=
  funext fun x ↦ by simp only [potentialSource, weightedStream, Pi.add_apply]; ring

private theorem potentialSource_const_smul' (c A : ℝ) (i : ℕ) (φ : ℝ^2 → ℝ) :
    potentialSource c i (A • φ) = fun x ↦ A * potentialSource c i φ x :=
  funext fun x ↦ by simp only [potentialSource, weightedStream, Pi.smul_apply, smul_eq_mul]; ring

/-- The commutator source is additive on `C²` stream functions at a positive scale. -/
private theorem commutatorSource_add (hc : 0 < c) (hφ₁ : ContDiff ℝ 2 φ₁)
    (hφ₂ : ContDiff ℝ 2 φ₂) (x : ℝ^2) :
    commutatorSource c 4 (φ₁ + φ₂) x = commutatorSource c 4 φ₁ x + commutatorSource c 4 φ₂ x := by
  rcases lt_or_ge ‖x‖ (1 / c) with hx | hx
  · have hd₁ := (contDiffAt_weightedStream hc hφ₁ hx).differentiableAt (by norm_num)
    have hd₂ := (contDiffAt_weightedStream hc hφ₂ hx).differentiableAt (by norm_num)
    unfold commutatorSource
    rw [weightedStream_add']
    simp only [partialDeriv_add hd₁ hd₂, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  · have h2 : 2 * cutoffRadius c 4 < ‖x‖ := by
      have h := two_mul_cutoffRadius_le hc (i := 4) (by norm_num)
      have : 1 / (2 * c) < 1 / c := by
        rw [div_lt_div_iff₀ (by positivity) hc]; linarith
      linarith
    rw [commutatorSource_eq_zero hc _ (Or.inr h2), commutatorSource_eq_zero hc _ (Or.inr h2),
      commutatorSource_eq_zero hc _ (Or.inr h2), add_zero]

/-- The commutator source is homogeneous. -/
private theorem commutatorSource_const_smul (A : ℝ) (φ : ℝ^2 → ℝ) (x : ℝ^2) :
    commutatorSource c 4 (A • φ) x = A * commutatorSource c 4 φ x := by
  have hmul : ∀ i : Fin 2, (∂[i] fun y ↦ A * weightedStream c φ y) x =
      A * (∂[i] (weightedStream c φ)) x := fun i ↦ by
    simpa [smul_eq_mul] using partialDeriv_const_smul (i := i) (f := weightedStream c φ) (x := x) A
  have hs : ∑ i : Fin 2, A * (∂[i] (weightedStream c φ)) x * (∂[i] (localCutoff c 4)) x =
      A * ∑ i : Fin 2, (∂[i] (weightedStream c φ)) x * (∂[i] (localCutoff c 4)) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  unfold commutatorSource
  rw [weightedStream_const_smul']
  simp only [hmul]
  rw [hs]
  ring

/-- The mixed derivative at the origin of the potential source is additive on `C²` stream
functions. -/
private theorem mixedDeriv_potentialSource_add (hc : 0 < c) (hφ₁ : ContDiff ℝ 2 φ₁)
    (hφ₂ : ContDiff ℝ 2 φ₂) :
    (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource c 4 (φ₁ + φ₂)))) 0 =
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource c 4 φ₁))) 0 +
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource c 4 φ₂))) 0 := by
  have h₁ := contDiff_potentialSource hc (i := 4) (by norm_num) hφ₁
  have h₂ := contDiff_potentialSource hc (i := 4) (by norm_num) hφ₂
  have h2 : (((1 : ℕ) : WithTop ℕ∞) + 1) = 2 := by norm_num
  have h₁' : ContDiff ℝ 1 (∂[(1 : Fin 2)] (potentialSource c 4 φ₁)) :=
    contDiff_partialDeriv_of_succ (m := 1) (h2 ▸ h₁)
  have h₂' : ContDiff ℝ 1 (∂[(1 : Fin 2)] (potentialSource c 4 φ₂)) :=
    contDiff_partialDeriv_of_succ (m := 1) (h2 ▸ h₂)
  have hD : ∂[(1 : Fin 2)] (potentialSource c 4 (φ₁ + φ₂)) =
      fun y ↦ (∂[(1 : Fin 2)] (potentialSource c 4 φ₁)) y +
        (∂[(1 : Fin 2)] (potentialSource c 4 φ₂)) y := by
    rw [potentialSource_add']
    funext y
    exact partialDeriv_add ((h₁.differentiable (by norm_num)) y)
      ((h₂.differentiable (by norm_num)) y)
  rw [hD, partialDeriv_add ((h₁'.differentiable one_ne_zero) 0)
    ((h₂'.differentiable one_ne_zero) 0)]

/-- **The main source is additive** on `C²` stream functions at a positive scale. -/
theorem mainSource_add (hc : 0 < c) (hφ₁ : ContDiff ℝ 2 φ₁) (hφ₂ : ContDiff ℝ 2 φ₂) :
    mainSource c (ω₁ + ω₂) (φ₁ + φ₂) = mainSource c ω₁ φ₁ + mainSource c ω₂ φ₂ := by
  funext x
  simp only [mainSource, correctedSource, Pi.add_apply]
  rw [mixedDeriv_potentialSource_add hc hφ₁ hφ₂, commutatorSource_add hc hφ₁ hφ₂]
  simp only [weightedVorticity, potentialSource_add', Pi.add_apply]
  ring

/-- **The main source is homogeneous.** -/
theorem mainSource_const_smul (A : ℝ) (ω φ : ℝ^2 → ℝ) :
    mainSource c (A • ω) (A • φ) = A • mainSource c ω φ := by
  have hD : ∂[(1 : Fin 2)] (potentialSource c 4 (A • φ)) =
      fun y ↦ A * (∂[(1 : Fin 2)] (potentialSource c 4 φ)) y := by
    rw [potentialSource_const_smul']
    funext y
    simpa [smul_eq_mul] using partialDeriv_const_smul (i := (1 : Fin 2))
      (f := potentialSource c 4 φ) (x := y) A
  have hD2 : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource c 4 (A • φ)))) 0 =
      A * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource c 4 φ))) 0 := by
    rw [hD]
    simpa [smul_eq_mul] using partialDeriv_const_smul (i := (0 : Fin 2))
      (f := ∂[(1 : Fin 2)] (potentialSource c 4 φ)) (x := 0) A
  funext x
  simp only [mainSource, correctedSource, Pi.smul_apply, smul_eq_mul]
  rw [hD2, commutatorSource_const_smul]
  simp only [weightedVorticity, potentialSource_const_smul', Pi.smul_apply, smul_eq_mul]
  ring

/-- **The main source of a finite combination** of `C²` stream functions at a positive scale is
the combination of the main sources. -/
theorem mainSource_sum_smul (hc : 0 < c) {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    {ω φ : ι → ℝ^2 → ℝ} (hφ : ∀ i ∈ s, ContDiff ℝ 2 (φ i)) :
    mainSource c (∑ i ∈ s, q i • ω i) (∑ i ∈ s, q i • φ i) =
      ∑ i ∈ s, q i • mainSource c (ω i) (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using mainSource_const_smul (c := c) 0 (0 : ℝ^2 → ℝ) (0 : ℝ^2 → ℝ)
  | insert a s ha ih =>
    have hs : ContDiff ℝ 2 (∑ i ∈ s, q i • φ i) := by
      rw [Finset.sum_fn]
      exact ContDiff.sum fun i hi ↦ (hφ i (Finset.mem_insert_of_mem hi)).const_smul (q i)
    have ha' : ContDiff ℝ 2 (q a • φ a) := (hφ a (Finset.mem_insert_self a s)).const_smul (q a)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      mainSource_add (φ₁ := q a • φ a) (φ₂ := ∑ i ∈ s, q i • φ i) hc ha' hs,
      mainSource_const_smul, ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)]

/-- **The main source of a difference** of `C²` stream functions at a positive scale. -/
theorem mainSource_sub (hc : 0 < c) (hφ₁ : ContDiff ℝ 2 φ₁) (hφ₂ : ContDiff ℝ 2 φ₂) :
    mainSource c (ω₁ - ω₂) (φ₁ - φ₂) = mainSource c ω₁ φ₁ - mainSource c ω₂ φ₂ := by
  have h := mainSource_add (ω₁ := ω₁) (ω₂ := (-1 : ℝ) • ω₂) (φ₂ := (-1 : ℝ) • φ₂) hc hφ₁
    (hφ₂.const_smul (-1 : ℝ))
  rw [mainSource_const_smul] at h
  simpa [sub_eq_add_neg] using h

end Linearity

end Euler.BoundaryBlowup
