/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.WellPosedness
public import BoussinesqBlowup.Boundary.Stream.HalfPlaneStream
public import PDE.Fluid.Boussinesq.HalfPlane.NormalizedContinuation
public import PDE.Analysis.Calculus.NonvanishingInterval
public import PDE.FDeriv.PartialDeriv.ClosedHalfSpace
import PDE.Representations.Similarity.Calculus

/-!
# Existence for the well-posedness interface

## Motivation

Do the data of Theorem 4 have a solution of the dynamic rescaling equations with the
normalization (2.9), and how long does it live? (step 1 of the outline, the local theory;
question `bb-steps`)

## The idea

This module proves the existence half of `WellPosedness`, from the local well-posedness of the
half-plane system of PDEAtlas (`Boussinesq.HalfPlane`). Admissible data are data of order `k` on
the closed half-plane. The maximal physical solution continued into the past
(`HalfPlane.exists_maximalSolutionOf_withPast`) lives on an open interval of times around `0`. On
the interval `(-δ, t_end)` around `0` where `ω_x(0, t) ≠ 0`, maximal to the right, the normalized
dynamic rescaling (`HalfPlane.normalizedSolution`) solves the rescaled system with the
normalization (2.9) (`HalfPlane.IsNormalizationSetting`). Dilations and amplitudes preserve the
Hölder classes, the symmetry, compact supports and half-plane stream functions, so the rescaled
solution stays admissible; the origin jets evolve by the jet equations, the traces are constant,
and the continuation criterion holds
(`HalfPlane.IsNormalizationSetting.continuationIntegral_normalizedSolution_eq_top`).

## Main results

* `IsAdmissibleData.exists_isHolderDataOf`: admissible data are data of order `k` of the
  half-plane system (all admissible data).
* `IsSymmetricData.isReflectionSymmetric`: the symmetry (Sym) is the symmetry class of the
  half-plane system.
* `IsHolderClass.const_mul_comp_smul`, `IsHalfPlaneStream.const_mul_comp_smul`: dilations and
  amplitudes preserve `C^{k,α}` and half-plane stream functions (all `A`, all `L > 0`).
* `isHalfPlaneStream_normalizedSolution`, `isAdmissibleAt_normalizedSolution`,
  `hasBoundedSupportOn_normalizedSolution`: the rescaled solution has the half-plane stream
  function, admissible slices, and supports bounded uniformly on compact intervals of times.
* `exists_normalizedSolution`: the existence field of `WellPosedness` (construction, for all
  admissible data with `k ≥ 5`, `α ∈ (0, 1)` and `∂_x ω₀(0) ≠ 0`).

## Relations

The statement `WellPosedness` and `HasContinuousSpatialJetsOn` are in
`Interfaces/WellPosedness.lean`; `IsAdmissibleData`, `IsAdmissibleAt` and
`IsNormalizedRescaledSolutionOn` in `Interfaces/Statements.lean`. The half-plane system, its
maximal solutions and the normalized rescaling are of PDEAtlas. The stream function of the data
is `isHalfPlaneStream_halfSpaceGreenPotential` (`Stream/HalfPlaneStream.lean`).

`WellPosedness/Uniqueness.lean` uses `exists_normalizedSolution` as the field `exists_solution`
of `wellPosedness`. For 3D Euler, `EulerBlowup/Boundary/Normalization/Existence.lean` and
`EulerBlowup/Boundary/Stability/WallHistory.lean` use `IsHolderClass.const_mul_comp_smul`.

## What stays open

Nothing is assumed beyond the hypotheses of the theorem. The condition `∂_x ω₀(0) ≠ 0` is a
hypothesis here; `Analysis/InitialData.lean` proves it for data of finite initial energy.
-/

@[expose] public section

noncomputable section

open Set Filter Asymptotics MeasureTheory PDE.Common IncompressibleFlow
open scoped ENNReal NNReal Topology

open PDE (partialDeriv_eq_of_eqOn_halfSpace partialDeriv_partialDeriv_eq_of_eqOn_halfSpace)

namespace Boussinesq.BoundaryBlowup

open HalfPlane (lifeSpan continuationIntegral)

set_option linter.missingDocs true

/-- A bound `dist (f x) (f y) ≤ C dist(x, y)^r` gives a Hölder condition with the constant
`max C 0`. -/
private theorem holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {C : ℝ} {r : ℝ≥0} (h : ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderWith (Real.toNNReal C) r f := by
  intro x y
  rw [edist_dist, edist_dist]
  calc ENNReal.ofReal (dist (f x) (f y))
      ≤ ENNReal.ofReal (Real.toNNReal C * dist x y ^ (r : ℝ)) :=
        ENNReal.ofReal_le_ofReal ((h x y).trans (mul_le_mul_of_nonneg_right
          (Real.le_coe_toNNReal C) (Real.rpow_nonneg dist_nonneg _)))
    _ = (Real.toNNReal C : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (r : ℝ) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _),
          ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- A `C^m` function with compact support has bounded derivatives of all orders up to `m`. -/
theorem exists_norm_iteratedFDeriv_le {f : ℝ^2 → ℝ} {m : ℕ} (hf : ContDiff ℝ m f)
    (hc : HasCompactSupport f) : ∃ C : ℝ, ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  have hb (j : ℕ) (hj : j ≤ m) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast hj)).bounded_above_of_compact_support
      (hc.iteratedFDeriv j)
  choose! C hC using hb
  refine ⟨∑ j ∈ Finset.range (m + 1), max (C j) 0, fun j hj x ↦ (hC j hj x).trans ?_⟩
  refine (le_max_left _ 0).trans ?_
  exact Finset.single_le_sum (f := fun j ↦ max (C j) 0) (fun _ _ ↦ le_max_right _ _)
    (Finset.mem_range.2 (by omega))

/-- A function with compact support vanishes outside a disc. -/
theorem exists_eq_zero_of_lt_norm_of_hasCompactSupport {f : ℝ^2 → ℝ} (hc : HasCompactSupport f) :
    ∃ R : ℝ, ∀ x : ℝ^2, R < ‖x‖ → f x = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨R, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_⟩
  have := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

/-- **Admissible data are data of order `k` on the closed half-plane.** This is the form in which
the local theory of the half-plane system takes its data. Proof: the derivatives are bounded
because the data have compact support, and the Hölder conditions are those of
`IsAdmissibleData`. -/
theorem IsAdmissibleData.exists_isHolderDataOf {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ}
    (hd : IsAdmissibleData k α ω₀ θ₀) :
    ∃ R N : ℝ, HalfPlane.IsHolderDataOf k ω₀ θ₀ α R N := by
  obtain ⟨hωc, Cω, hCω⟩ := hd.vorticity_holder
  obtain ⟨hθc, Cθ, hCθ⟩ := hd.temperature_holder
  obtain ⟨Rω, hRω⟩ := exists_eq_zero_of_lt_norm_of_hasCompactSupport hd.vorticity_compact
  obtain ⟨Rθ, hRθ⟩ := exists_eq_zero_of_lt_norm_of_hasCompactSupport hd.temperature_compact
  obtain ⟨Bω, hBω⟩ := exists_norm_iteratedFDeriv_le hωc hd.vorticity_compact
  obtain ⟨Bθ, hBθ⟩ := exists_norm_iteratedFDeriv_le hθc hd.temperature_compact
  have hH : UniqueDiffOn ℝ {x : ℝ^2 | 0 ≤ x 1} := IncompressibleFlow.uniqueDiffOn_closedUpper
  have hωw (j : ℕ) (hj : j ≤ k) {x : ℝ^2} (hx : 0 ≤ x 1) :
      iteratedFDerivWithin ℝ j ω₀ {x : ℝ^2 | 0 ≤ x 1} x = iteratedFDeriv ℝ j ω₀ x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hH
      ((hωc.of_le (by exact_mod_cast hj)).contDiffAt) hx
  have hθw (j : ℕ) (hj : j ≤ k + 1) {x : ℝ^2} (hx : 0 ≤ x 1) :
      iteratedFDerivWithin ℝ j θ₀ {x : ℝ^2 | 0 ≤ x 1} x = iteratedFDeriv ℝ j θ₀ x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hH
      ((hθc.of_le (by exact_mod_cast hj)).contDiffAt) hx
  refine ⟨max Rω Rθ, max (max Bω Bθ) (max Cω Cθ),
    { vorticity_contDiffOn := hωc.contDiffOn
      temperature_contDiffOn := hθc.contDiffOn
      eq_zero := fun x _ hx ↦ ⟨hRω x ((le_max_left _ _).trans_lt hx),
        hRθ x ((le_max_right _ _).trans_lt hx)⟩
      norm_vorticity_le := fun j hj x hx ↦ by
        rw [hωw j hj hx]
        exact (hBω j hj x).trans ((le_max_left _ _).trans (le_max_left _ _))
      holder_vorticity := fun x y hx hy ↦ by
        rw [hωw k le_rfl hx, hωw k le_rfl hy, ← dist_eq_norm, ← dist_eq_norm]
        exact (hCω.dist_le x y).trans (mul_le_mul_of_nonneg_right
          ((le_max_left (Cω : ℝ) Cθ).trans (le_max_right _ _)) (Real.rpow_nonneg dist_nonneg _))
      norm_temperature_le := fun j hj x hx ↦ by
        rw [hθw j hj hx]
        exact (hBθ j hj x).trans ((le_max_right _ _).trans (le_max_left _ _))
      holder_temperature := fun x y hx hy ↦ by
        rw [hθw (k + 1) le_rfl hx, hθw (k + 1) le_rfl hy, ← dist_eq_norm, ← dist_eq_norm]
        exact (hCθ.dist_le x y).trans (mul_le_mul_of_nonneg_right
          ((le_max_right (Cω : ℝ) Cθ).trans (le_max_right _ _))
          (Real.rpow_nonneg dist_nonneg _)) }⟩

/-- The symmetry (Sym) of the data is the symmetry class of the half-plane system. -/
theorem IsSymmetricData.isReflectionSymmetric {ω θ : ℝ^2 → ℝ} (h : IsSymmetricData ω θ) :
    HalfPlane.IsReflectionSymmetric ω θ :=
  ⟨h.vorticity_odd, h.temperature_even, h.temperature_axis⟩

/-- **Dilations and amplitudes preserve `C^{k,α}`.** The rescaled solution is a dilation of the
physical one with an amplitude. Proof: the derivative of order `k` of `A g(L x)` is `A L^k`
times that of `g` at `L x`, so its Hölder constant is multiplied by `|A| L^{k + α}`. -/
theorem IsHolderClass.const_mul_comp_smul {k : ℕ} {α : ℝ≥0} {g : ℝ^2 → ℝ}
    (h : IsHolderClass k α g) (A : ℝ) {L : ℝ} (hL : 0 < L) :
    IsHolderClass k α (fun x ↦ A * g (L • x)) := by
  obtain ⟨hg, C, hC⟩ := h
  have hcomp : ContDiff ℝ k (fun x ↦ g (L • x)) := hg.comp (contDiff_const_smul L)
  refine ⟨contDiff_const.mul hcomp, Real.toNNReal (|A| * L ^ k * C * L ^ (α : ℝ)),
    holderWith_of_dist_le fun x y ↦ ?_⟩
  have hD : iteratedFDeriv ℝ k (fun x ↦ A * g (L • x)) =
      fun x ↦ A • L ^ k • iteratedFDeriv ℝ k g (L • x) := by
    funext x
    rw [show (fun x ↦ A * g (L • x)) = fun x ↦ A • g (L • x) from rfl,
      iteratedFDeriv_const_smul_apply' hcomp.contDiffAt, iteratedFDeriv_comp_const_smul L hg]
  rw [hD, dist_eq_norm, ← smul_sub, ← smul_sub, norm_smul, norm_smul, ← dist_eq_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hL]
  calc |A| * (L ^ k * dist (iteratedFDeriv ℝ k g (L • x)) (iteratedFDeriv ℝ k g (L • y)))
      ≤ |A| * (L ^ k * (C * dist (L • x) (L • y) ^ (α : ℝ))) := by
        gcongr
        exact hC.dist_le _ _
    _ = |A| * L ^ k * C * L ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
        rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hL,
          Real.mul_rpow hL.le dist_nonneg]
        ring

/-- **Dilations and amplitudes preserve half-plane stream functions**: for `L > 0`, `A ω(L x)` has
the half-plane stream function `A L⁻² ψ(L x)` when `ψ` is a half-plane stream function of
`ω`. -/
theorem IsHalfPlaneStream.const_mul_comp_smul {ω ψ : ℝ^2 → ℝ} (h : IsHalfPlaneStream ω ψ)
    (A : ℝ) {L : ℝ} (hL : 0 < L) :
    IsHalfPlaneStream (fun x ↦ A * ω (L • x)) (fun x ↦ A / L ^ 2 * ψ (L • x)) := by
  have hLx {x : ℝ^2} (hx : 0 ≤ x 1) : 0 ≤ (L • x) 1 := by
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hL.le hx
  refine
    { contDiffOn := contDiffOn_const.mul (h.contDiffOn.comp (contDiff_const_smul L).contDiffOn
        fun x hx ↦ hLx hx)
      poisson := fun x hx ↦ ?_
      boundary := fun x₁ ↦ ?_
      odd := fun x hx ↦ ?_
      growth := ?_ }
  · have hLxH : L • x ∈ upperHalfPlane := by
      change 0 < (L • x) 1
      rw [PiLp.smul_apply, smul_eq_mul]
      exact mul_pos hL hx
    have hlap := PDE.Representations.Similarity.laplacian_scaled_profile_ansatz ψ
      (fun _ ↦ A / L ^ 2) (fun _ ↦ L) 0 x 0
    simp only [PDE.Representations.Similarity.scaledProfileAnsatz,
      PDE.Representations.Similarity.centeredDilation, sub_zero, smul_eq_mul] at hlap
    rw [hlap, ← h.poisson _ hLxH]
    field_simp
  · rw [show L • horizontalBoundaryPoint x₁ = horizontalBoundaryPoint (L * x₁) by
      ext i
      fin_cases i <;> simp [horizontalBoundaryPoint, smul_eq_mul], h.boundary, mul_zero]
  · change A / L ^ 2 * ψ (L • PDE.Common.coordinateReflection (0 : Fin 2) x) =
      -(A / L ^ 2 * ψ (L • x))
    rw [← HalfPlane.IsNormalizationSetting.coordinateReflection_smul, h.odd _ (hLx hx)]
    ring
  · have htend : Tendsto (fun x : ℝ^2 ↦ L • x)
        (cocompact (ℝ^2) ⊓ 𝓟 {x | 0 ≤ x 1}) (cocompact (ℝ^2) ⊓ 𝓟 {x | 0 ≤ x 1}) :=
      Tendsto.inf ((Homeomorph.smulOfNeZero (α := ℝ^2) L hL.ne').map_cocompact).le
        (tendsto_principal_principal.2 fun x hx ↦ hLx hx)
    have h2 : (fun x : ℝ^2 ↦ ‖L • x‖ ^ 2) =O[cocompact (ℝ^2) ⊓ 𝓟 {x | 0 ≤ x 1}]
        (fun x ↦ ‖x‖ ^ 2) := by
      refine IsBigO.of_bound (L ^ 2) (Eventually.of_forall fun x ↦ le_of_eq ?_)
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL, mul_pow,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact ((h.growth.comp_tendsto htend).trans_isBigO h2).const_mul_left _

section Normalized

open HalfPlane (canonicalOf normalizedSolution normalizedTimes normalizedLifeSpan
  IsNormalizationSetting IsReflectionSymmetric canonicalOf_vorticity_of_nonneg
  canonicalOf_temperature_of_nonneg canonicalOf_streamFunction_of_nonneg
  canonicalOf_vorticity_tangentialReflection canonicalOf_temperature_tangentialReflection)

variable {k : ℕ} {Q : VorticityStreamFields} {α : ℝ} {J₀ J : Set ℝ}
  (h : IsNormalizationSetting k Q α J₀ J)
include h

/-- **The rescaled stream function is the half-plane stream function** of the rescaled vorticity
at the rescaled times where the physical slices are in the symmetry class. -/
theorem isHalfPlaneStream_normalizedSolution {σ : ℝ} (hσ : σ ∈ normalizedTimes k Q J)
    (hsym : IsReflectionSymmetric
      (fun x ↦ Q.vorticity x ((normalizedRescaling (canonicalOf k Q) J).physicalTime σ))
      (fun x ↦ Q.temperature x ((normalizedRescaling (canonicalOf k Q) J).physicalTime σ))) :
    IsHalfPlaneStream (fun x ↦ (normalizedSolution k Q J).vorticity x σ)
      (fun x ↦ (normalizedSolution k Q J).streamFunction x σ) := by
  set D := normalizedRescaling (canonicalOf k Q) J
  set t := D.physicalTime σ
  have ht := h.subset (HalfPlane.IsNormalizationSetting.physicalTime_mem hσ)
  have hL : 0 < D.spatialScale σ := DynamicRescalingData.physicalSpatialScale_pos _ _
  have hS := h.regular.toIsSolutionOn
  obtain ⟨R, N, hRN⟩ := h.regular.exists_isHolderDataOf ht
  -- the physical slices
  have hω2 : ContDiff ℝ 2 (fun y ↦ (canonicalOf k Q).vorticity y t) :=
    (hRN.contDiff_canonicalOf_vorticity h.one_le).of_le
      (by exact_mod_cast (show 2 ≤ k by have := h.three_le; omega))
  have hωc := hRN.hasCompactSupport_canonicalOf_vorticity
  have hωodd : IsTangentiallyOdd (fun y ↦ (canonicalOf k Q).vorticity y t) := fun x _ ↦
    canonicalOf_vorticity_tangentialReflection (fun y hy ↦ hsym.vorticity_odd y hy) x
  have hψodd (x : ℝ^2) : (canonicalOf k Q).streamFunction (tangentialReflection x) t =
      -(canonicalOf k Q).streamFunction x t :=
    hS.canonicalOf_streamFunction_tangentialReflection ht (fun y hy ↦ hsym.vorticity_odd y hy) x
  have hG := isHalfPlaneStream_halfSpaceGreenPotential hω2 hωc hωodd
  have hψG : EqOn (fun y ↦ (canonicalOf k Q).streamFunction y t)
      (GreenFunction.halfSpaceGreenPotential (fun y ↦ (canonicalOf k Q).vorticity y t))
      {y | 0 ≤ y 1} := fun y hy ↦ by
    simp only
    rw [canonicalOf_streamFunction_of_nonneg hy, hS.stream t ht y hy]
    exact congrFun (GreenFunction.halfSpaceGreenPotential_congr fun z hz ↦
      (canonicalOf_vorticity_of_nonneg (le_of_lt hz) t).symm) y
  have hgrowth : (fun y ↦ (canonicalOf k Q).streamFunction y t) =o[cocompact (ℝ^2) ⊓
      𝓟 {x | 0 ≤ x 1}] (fun x ↦ ‖x‖ ^ 2) :=
    hG.growth.congr' (eventuallyEq_of_mem (mem_inf_of_right (mem_principal_self _))
      fun y hy ↦ (hψG hy).symm) EventuallyEq.rfl
  have hψ2 := h.classical.regularity.streamFunction_spatial_contDiff ht
  have hP : IsHalfPlaneStream (fun y ↦ (canonicalOf k Q).vorticity y t)
      (fun y ↦ (canonicalOf k Q).streamFunction y t) :=
    { contDiffOn := hψ2.contDiffOn
      poisson := fun x hx ↦ h.classical.streamFunction_equation hx ht
      boundary := fun x₁ ↦ h.classical.zero_streamFunction_boundary x₁ ht
      odd := fun x _ ↦ hψodd x
      growth := hgrowth }
  exact hP.const_mul_comp_smul (D.vorticityScale σ) hL

/-- **The rescaled slices are admissible** at the rescaled times where the physical slices are in
the symmetry class. -/
theorem isAdmissibleAt_normalizedSolution {a : ℝ≥0} (ha : (a : ℝ) = α) {σ : ℝ}
    (hσ : σ ∈ normalizedTimes k Q J)
    (hsym : IsReflectionSymmetric
      (fun x ↦ Q.vorticity x ((normalizedRescaling (canonicalOf k Q) J).physicalTime σ))
      (fun x ↦ Q.temperature x ((normalizedRescaling (canonicalOf k Q) J).physicalTime σ))) :
    IsAdmissibleAt k a (normalizedSolution k Q J) σ := by
  set D := normalizedRescaling (canonicalOf k Q) J
  set t := D.physicalTime σ
  have ht := h.subset (HalfPlane.IsNormalizationSetting.physicalTime_mem hσ)
  have hL : 0 < D.spatialScale σ := DynamicRescalingData.physicalSpatialScale_pos _ _
  obtain ⟨R, N, hRN⟩ := h.regular.exists_isHolderDataOf ht
  have hα0 : 0 ≤ α := h.alpha_pos.le
  have hα1 : α ≤ 1 := h.alpha_lt_one.le
  -- the physical slices
  have hPω : IsHolderClass k a (fun y ↦ (canonicalOf k Q).vorticity y t) := by
    refine ⟨hRN.contDiff_canonicalOf_vorticity h.one_le, _, holderWith_of_dist_le
      (C := (PDE.Analysis.reflectionBound k (k + 1) + 1) * N) fun x x' ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ha]
    exact hRN.norm_iteratedFDeriv_canonicalOf_vorticity_sub_le h.one_le hα0 hα1 x x'
  have hPθ : IsHolderClass (k + 1) a (fun y ↦ (canonicalOf k Q).temperature y t) := by
    refine ⟨hRN.contDiff_canonicalOf_temperature, _, holderWith_of_dist_le
      (C := (PDE.Analysis.reflectionBound (k + 1) (k + 2) + 1) * N) fun x x' ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ha]
    exact hRN.norm_iteratedFDeriv_canonicalOf_temperature_sub_le hα0 hα1 x x'
  have hω (x : ℝ^2) : (canonicalOf k Q).vorticity (tangentialReflection x) t =
      -(canonicalOf k Q).vorticity x t :=
    canonicalOf_vorticity_tangentialReflection (fun y hy ↦ hsym.vorticity_odd y hy) x
  have hθ (x : ℝ^2) : (canonicalOf k Q).temperature (tangentialReflection x) t =
      (canonicalOf k Q).temperature x t :=
    canonicalOf_temperature_tangentialReflection (fun y hy ↦ hsym.temperature_even y hy) x
  have hR (x : ℝ^2) : PDE.Common.coordinateReflection (0 : Fin 2) (D.spatialScale σ • x) =
      tangentialReflection (D.spatialScale σ • x) := rfl
  have hLx {x : ℝ^2} (hx : 0 ≤ x 1) : 0 ≤ (D.spatialScale σ • x) 1 := by
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hL.le hx
  refine
    { vorticity_holder := hPω.const_mul_comp_smul _ hL
      temperature_holder := hPθ.const_mul_comp_smul _ hL
      symmetric := ⟨fun x _ ↦ ?_, fun x _ ↦ ?_, fun x hx0 hx ↦ ?_⟩
      vorticity_compact := (hRN.hasCompactSupport_canonicalOf_vorticity.comp_smul hL.ne').mul_left
      temperature_compact :=
        (hRN.hasCompactSupport_canonicalOf_temperature.comp_smul hL.ne').mul_left }
  · simp only [HalfPlane.IsNormalizationSetting.vorticity_normalizedSolution]
    rw [← HalfPlane.IsNormalizationSetting.coordinateReflection_smul, hR, hω]
    ring
  · simp only [HalfPlane.IsNormalizationSetting.temperature_normalizedSolution]
    rw [← HalfPlane.IsNormalizationSetting.coordinateReflection_smul, hR, hθ]
  · simp only [HalfPlane.IsNormalizationSetting.temperature_normalizedSolution]
    rw [canonicalOf_temperature_of_nonneg (hLx hx),
      hsym.temperature_axis _ (by simp [hx0]) (hLx hx), mul_zero]

/-- **The supports of the rescaled solution are bounded uniformly on compact intervals** of the
nonnegative rescaled times. -/
theorem hasBoundedSupportOn_normalizedSolution :
    HalfPlane.HasBoundedSupportOn (normalizedSolution k Q J)
      (lifeSpan (normalizedLifeSpan k Q J)) := by
  set D := normalizedRescaling (canonicalOf k Q) J
  intro a b hab
  rcases lt_or_ge b a with hba | hab'
  · exact ⟨0, fun τ hτ ↦ absurd (hτ.1.trans hτ.2) (not_le.2 hba)⟩
  have hlife := h.lifeSpan_normalizedLifeSpan
  have hmem : ∀ τ ∈ Icc a b, τ ∈ normalizedTimes k Q J ∧ 0 ≤ τ := fun τ hτ ↦ by
    have := hab hτ
    rw [hlife] at this
    exact this
  have hb := hmem b ⟨hab', le_rfl⟩
  -- the physical times stay in `[0, t(b)]`
  have hmono := DynamicRescalingData.strictMonoOn_rescaledClock h.isOpen h.ordConnected
    h.zero_mem h.continuousOn_physicalVorticityRate
  have htb := HalfPlane.IsNormalizationSetting.physicalTime_mem hb.1
  have hphys : ∀ τ ∈ Icc a b, D.physicalTime τ ∈ Icc 0 (D.physicalTime b) := by
    intro τ hτ
    have hτm := hmem τ hτ
    refine ⟨h.physicalTime_nonneg hτm.1 hτm.2, ?_⟩
    have e1 : DynamicRescalingData.rescaledClock (physicalVorticityRate (canonicalOf k Q))
        (D.physicalTime τ) = τ :=
      DynamicRescalingData.rescaledClock_physicalTime_ofPhysicalRates
        (a := physicalSpatialRate (canonicalOf k Q)) hτm.1
    have e2 : DynamicRescalingData.rescaledClock (physicalVorticityRate (canonicalOf k Q))
        (D.physicalTime b) = b :=
      DynamicRescalingData.rescaledClock_physicalTime_ofPhysicalRates
        (a := physicalSpatialRate (canonicalOf k Q)) hb.1
    rw [← hmono.le_iff_le (HalfPlane.IsNormalizationSetting.physicalTime_mem hτm.1) htb, e1, e2]
    exact hτ.2
  have hIcc : Icc 0 (D.physicalTime b) ⊆ J₀ :=
    (h.ordConnected.out h.zero_mem htb).trans h.subset
  obtain ⟨R₀, hR₀⟩ := h.regular.support 0 (D.physicalTime b) hIcc
  -- the spatial scale has a positive minimum on `[a, b]`
  have hLc : ContinuousOn D.spatialScale (Icc a b) :=
    h.continuousOn_spatialScale.mono fun τ hτ ↦ (hmem τ hτ).1
  obtain ⟨τ₀, hτ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab') hLc
  set m := D.spatialScale τ₀
  have hm : 0 < m := DynamicRescalingData.physicalSpatialScale_pos _ _
  refine ⟨max R₀ 0 / m, fun τ hτ x hx hxR ↦ ?_⟩
  have hL : 0 < D.spatialScale τ := DynamicRescalingData.physicalSpatialScale_pos _ _
  have hLm : m ≤ D.spatialScale τ := hmin hτ
  have hLx : 0 ≤ (D.spatialScale τ • x) 1 := by
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hL.le hx
  have hnorm : R₀ < ‖D.spatialScale τ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    have h1 : max R₀ 0 < m * ‖x‖ := by
      rwa [div_lt_iff₀ hm, mul_comm] at hxR
    calc R₀ ≤ max R₀ 0 := le_max_left _ _
      _ < m * ‖x‖ := h1
      _ ≤ D.spatialScale τ * ‖x‖ := mul_le_mul_of_nonneg_right hLm (norm_nonneg _)
  obtain ⟨h1, h2⟩ := hR₀ _ (hphys τ hτ) _ hLx hnorm
  constructor
  · rw [HalfPlane.IsNormalizationSetting.vorticity_normalizedSolution,
      canonicalOf_vorticity_of_nonneg hLx, h1, mul_zero]
  · rw [HalfPlane.IsNormalizationSetting.temperature_normalizedSolution,
      canonicalOf_temperature_of_nonneg hLx, h2, mul_zero]

end Normalized

open HalfPlane (canonicalOf normalizedSolution normalizedTimes normalizedLifeSpan
  IsNormalizationSetting IsReflectionSymmetric canonicalOf_vorticity_of_nonneg
  canonicalOf_temperature_of_nonneg) in
/-- **Existence for the well-posedness interface.** Admissible data with `k ≥ 5`, `α ∈ (0, 1)` and
`∂_x ω₀(0) ≠ 0` have a solution in the normalized class on a life span `T ∈ (0, ∞]` from these
data, admissible at every time, whose spatial derivatives of orders at most three and four are
continuous in space and time, whose origin jets evolve by the jet equations at positive times,
whose traces `ω_x(0)`, `θ_xx(0)` keep their initial values, and whose continuation integral is
infinite if `T < ∞`. Proof: take the maximal physical solution of PDEAtlas with its continuation
into the past, restrict it to the largest interval around `0` on which `ω_x(0, t) ≠ 0`, and
apply the normalized dynamic rescaling there; each property is then a theorem on the normalized
rescaling. -/
theorem exists_normalizedSolution (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ) (hk : 5 ≤ k)
    (hα : 0 < α) (hα1 : α < 1) (hd : IsAdmissibleData k α ω₀ θ₀)
    (hω₀ : (∂[(0 : Fin 2)] ω₀) 0 ≠ 0) :
    ∃ (T : ℝ≥0∞) (sol : VorticityStreamFields) (cl cω cθ : ℝ → ℝ), 0 < T ∧
      IsNormalizedRescaledSolutionOn sol cl cω cθ (lifeSpan T) ∧ HasInitialData sol ω₀ θ₀ ∧
      (∀ t ∈ lifeSpan T, IsAdmissibleAt k α sol t) ∧
      HasContinuousSpatialJetsOn sol (lifeSpan T) ∧
      (∀ t ∈ lifeSpan T, 0 < t → HasOriginJetEvolutionAt sol cl cω cθ t) ∧
      (∀ t ∈ lifeSpan T, vorticityXAtOrigin sol t = (∂[(0 : Fin 2)] ω₀) 0 ∧
        temperatureXXAtOrigin sol t =
          (∂[(0 : Fin 2)] (fun x ↦ (∂[(0 : Fin 2)] θ₀) x)) 0) ∧
      (T ≠ ⊤ → continuationIntegral sol T = ⊤) := by
  obtain ⟨R, N, hdat⟩ := hd.exists_isHolderDataOf
  have hαr : (0 : ℝ) < α := hα
  have hα1r : (α : ℝ) < 1 := hα1
  obtain ⟨Tp, τ₁, Q, hTp, hτ₁, hQ, hdQ, hcont, hsymQ⟩ :=
    HalfPlane.exists_maximalSolutionOf_withPast (by omega) hαr hα1r hdat
  set J₀ := PDE.Analysis.timeInterval (-τ₁) Tp
  have hJ₀ : IsOpen J₀ := PDE.Analysis.isOpen_timeInterval _ _
  have hk1 : 1 ≤ k := by omega
  -- the initial trace of the physical solution
  have hP0 : ∀ x : ℝ^2, 0 ≤ x 1 →
      (canonicalOf k Q).vorticity x 0 = ω₀ x ∧ (canonicalOf k Q).temperature x 0 = θ₀ x :=
    fun x hx ↦ by
      rw [canonicalOf_vorticity_of_nonneg hx, canonicalOf_temperature_of_nonneg hx]
      exact hdQ x hx
  have h00 : (0 : ℝ) ∈ J₀ := PDE.Analysis.zero_mem_timeInterval (by linarith) hTp
  obtain ⟨R₀, N₀, hRN₀⟩ := hQ.exists_isHolderDataOf h00
  have hPω0 : ContDiff ℝ k (fun y ↦ (canonicalOf k Q).vorticity y 0) :=
    hRN₀.contDiff_canonicalOf_vorticity hk1
  have hPθ0 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ (canonicalOf k Q).temperature y 0) :=
    hRN₀.contDiff_canonicalOf_temperature
  have hw0eq : vorticityXAtOrigin (canonicalOf k Q) 0 = (∂[(0 : Fin 2)] ω₀) 0 :=
    partialDeriv_eq_of_eqOn_halfSpace 0 1 (by simp)
      ((hPω0.differentiable (by exact_mod_cast (show k ≠ 0 by omega))) 0)
      ((hd.vorticity_holder.1.differentiable (by exact_mod_cast (show k ≠ 0 by omega))) 0)
      fun y hy ↦ (hP0 y hy).1
  have hh0eq : temperatureXXAtOrigin (canonicalOf k Q) 0 =
      (∂[(0 : Fin 2)] (fun x ↦ (∂[(0 : Fin 2)] θ₀) x)) 0 :=
    partialDeriv_partialDeriv_eq_of_eqOn_halfSpace 0 0 1 (by simp)
      (hPθ0.of_le (by exact_mod_cast (show 2 ≤ k + 1 by omega)))
      (hd.temperature_holder.1.of_le (by exact_mod_cast (show 2 ≤ k + 1 by omega)))
      fun y hy ↦ (hP0 y hy).2
  -- the interval of nonvanishing of `ω_x(0)`
  obtain ⟨δ, tEnd, hδ, hδτ, htEnd0, htEndTp, hwJ, hend⟩ :=
    PDE.Analysis.exists_nonvanishing_timeInterval hτ₁ hTp
      (hQ.continuousOn_vorticityXAtOrigin hk1) (by rw [hw0eq]; exact hω₀)
  set J := PDE.Analysis.timeInterval (-δ) tEnd
  have hset : IsNormalizationSetting k Q α J₀ J :=
    { three_le := by omega
      alpha_pos := hαr
      alpha_lt_one := hα1r
      regular := hQ
      isOpen_domain := hJ₀
      isOpen := PDE.Analysis.isOpen_timeInterval _ _
      ordConnected := PDE.Analysis.ordConnected_timeInterval _ _
      zero_mem := PDE.Analysis.zero_mem_timeInterval (by linarith) htEnd0
      subset := PDE.Analysis.timeInterval_mono (by linarith) htEndTp
      trace_ne_zero := hwJ }
  have hsym : ∀ t ∈ J, 0 ≤ t → IsReflectionSymmetric (fun x ↦ Q.vorticity x t)
      (fun x ↦ Q.temperature x t) := fun t ht ht0 ↦
    hsymQ hd.symmetric.isReflectionSymmetric t ⟨ht0, ht.2.trans_le htEndTp⟩
  set D := normalizedRescaling (canonicalOf k Q) J
  set S := normalizedSolution k Q J
  set T := normalizedLifeSpan k Q J
  have hlife := hset.lifeSpan_normalizedLifeSpan
  have hsubT : lifeSpan T ⊆ normalizedTimes k Q J := by
    rw [hlife]
    exact inter_subset_left
  have hsymτ : ∀ τ ∈ lifeSpan T, IsReflectionSymmetric
      (fun x ↦ Q.vorticity x (D.physicalTime τ)) (fun x ↦ Q.temperature x (D.physicalTime τ)) :=
    fun τ hτ ↦ hsym _ (HalfPlane.IsNormalizationSetting.physicalTime_mem (hsubT hτ))
      (hset.physicalTime_nonneg (hsubT hτ) hτ.1)
  have hreg := hset.regularity
  have hsys := hset.satisfiesDynamicRescaledSystemOn
  refine ⟨T, S, D.spatialRate, D.vorticityRate, D.temperatureRate, hset.normalizedLifeSpan_pos,
    ?_, fun x hx ↦ ?_, fun τ hτ ↦ ?_, ?_, fun τ hτ hτ0 ↦ ?_, fun τ hτ ↦ ?_, fun hT ↦ ?_⟩
  · -- the normalized class
    exact
      { regularity :=
          { vorticity_contDiffOn :=
              hreg.vorticity_contDiffOn.mono (prod_mono subset_rfl hsubT)
            temperature_contDiffOn :=
              hreg.temperature_contDiffOn.mono (prod_mono subset_rfl hsubT)
            vorticity_differentiableAt_time := fun hτ ↦
              hreg.vorticity_differentiableAt_time (hsubT hτ)
            temperature_differentiableAt_time := fun hτ ↦
              hreg.temperature_differentiableAt_time (hsubT hτ)
            streamFunction_spatial_contDiff := fun hτ ↦
              hreg.streamFunction_spatial_contDiff (hsubT hτ) }
        equations := ⟨fun τ hτ ↦ hsys.1.1 (hsubT hτ), fun τ hτ ↦ hsys.1.2 (hsubT hτ)⟩
        stream := fun τ hτ ↦ isHalfPlaneStream_normalizedSolution hset (hsubT hτ) (hsymτ τ hτ)
        normalization := fun τ hτ ↦ hset.normalization (hsubT hτ)
        spatialRate_continuousOn := hset.continuousOn_spatialRate.mono hsubT
        vorticityRate_continuousOn := hset.continuousOn_vorticityRate.mono hsubT
        support := hasBoundedSupportOn_normalizedSolution hset }
  · -- the initial data
    obtain ⟨h1, h2, -⟩ := hset.normalizedSolution_zero x
    rw [h1, h2]
    exact hP0 x hx
  · -- admissibility
    exact isAdmissibleAt_normalizedSolution hset rfl (hsubT hτ) (hsymτ τ hτ)
  · -- continuity of the spatial jets
    have hswap {F : Type} [TopologicalSpace F] {G : ℝ × ℝ^2 → F}
        (hG : ContinuousOn G (normalizedTimes k Q J ×ˢ univ)) :
        ContinuousOn (fun p : ℝ^2 × ℝ ↦ G (p.2, p.1)) (univ ×ˢ lifeSpan T) :=
      hG.comp continuous_swap.continuousOn fun p hp ↦ ⟨hsubT hp.2, mem_univ _⟩
    exact ⟨fun j hj ↦ hswap (hset.isSmoothFamilyOn_vorticity.continuousOn_iteratedFDeriv
        (hj.trans (by omega))),
      fun j hj ↦ hswap (hset.isSmoothFamilyOn_temperature.continuousOn_iteratedFDeriv
        (hj.trans (by omega)))⟩
  · -- the evolution of the origin jets
    exact hset.hasOriginJetEvolutionAt (hsubT hτ) (hsymτ τ hτ)
  · -- the traces
    obtain ⟨h1, h2⟩ := hset.traces_eq hsym (hsubT hτ) hτ.1
    have hω : (fun y ↦ S.vorticity y 0) = fun y ↦ (canonicalOf k Q).vorticity y 0 :=
      funext fun y ↦ (hset.normalizedSolution_zero y).1
    have hθ : (fun y ↦ S.temperature y 0) = fun y ↦ (canonicalOf k Q).temperature y 0 :=
      funext fun y ↦ (hset.normalizedSolution_zero y).2.1
    refine ⟨?_, ?_⟩
    · rw [h1, ← hw0eq]
      change (∂[(0 : Fin 2)] (fun y ↦ S.vorticity y 0)) 0 = _
      rw [hω]
      rfl
    · rw [h2, ← hh0eq]
      change (∂[(0 : Fin 2)] (fun x ↦ (∂[(0 : Fin 2)] (fun y ↦ S.temperature y 0)) x)) 0 = _
      rw [hθ]
      rfl
  · -- the continuation criterion
    exact hset.continuationIntegral_normalizedSolution_eq_top hsym
      (fun t ht ↦ PDE.Analysis.mem_timeInterval_iff (by linarith) ht)
      (fun t ht ↦ PDE.Analysis.mem_timeInterval_iff (by linarith) ht) htEndTp hend hcont hT

end Boussinesq.BoundaryBlowup
