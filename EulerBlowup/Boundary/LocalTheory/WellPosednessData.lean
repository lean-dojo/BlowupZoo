/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Interfaces.WellPosedness
public import PDE.Fluid.HalfPlaneSystem.LevelK
public import PDE.Fluid.Incompressible.HalfPlane.VelocityBoundary
public import PDE.Analysis.Calculus.HolderProduct

/-!
# Slices of the local theory as data of the half-plane system

## Motivation

The well-posedness statement near the wall and the general theory of the half-plane system
describe their data in two ways: Hölder classes on the whole plane, and bounds of the
derivatives within the closed upper half-plane. Is a datum of the first kind a datum of the
second kind, and conversely? (step 1 of the Euler outline, the local theory near the wall;
question `bb-steps`)

## The idea

The slices of the interface `WallWellPosedness` are global classes: `ω ∈ C^{k,α}` and
`θ ∈ C^{k+1,α}` on the plane (`IsHolderClass`), vanishing on the closed upper half-plane `H̄`
outside a disc. The half-plane system works with the derivatives within `H̄`
(`IsHolderDataOf`). On `H̄` the two agree, and every derivative of order at most the
regularity vanishes on `H̄` outside the disc: it vanishes on the open part, where the function
is zero near every point, and by continuity on the boundary line. So the derivatives are
bounded on `H̄` by their maximum on a compact half-disc, and a slice is a datum of the
half-plane system.

Conversely the slices of the half-plane system are in the global classes when their top
derivatives are globally Hölder.

## Main results

* `IsWallSlice.exists_isHolderDataOf`: **all** slices of the local theory are data of the
  half-plane system with the same support radius, for some bound `N`.
* `isHolderClass_of_norm_sub_le`: a `C^k` function whose `k`-th derivative is `α`-Hölder in
  norms is in `C^{k,α}` (**all** `k` and `α`).
* `exists_norm_iteratedFDeriv_le_of_eq_zero`: the derivatives of orders `j ≤ k` of a `C^k` function
  that vanishes on `H̄` outside a disc are bounded on `H̄` by one constant (**all** `k` and such
  functions).
* `exists_abs_le_and_abs_sub_le_of_contDiff`: a `C¹` function that vanishes on `H̄` outside a disc
  is bounded and `α`-Hölder on `H̄`, `0 < α ≤ 1` (**all** such functions).
* `eventuallyEq_zero_of_eq_zero`, `fderiv_eq_zero_of_eq_zero`, `partialDeriv_eq_zero_of_eq_zero`,
  `iteratedFDeriv_eq_zero_of_eq_zero`: such a function and its derivatives vanish outside the closed
  disc, in the open upper half-plane and, for the iterated derivatives, on `H̄` (**all** such
  functions, and all orders up to the regularity).
* `Boussinesq.HalfPlane.IsHolderDataOf.abs_vorticity_le`: the vorticity of a datum is bounded on
  `H̄` by the bound of the datum (**all** data).

## Relations

`IsWallSlice` is defined in `Interfaces/WellPosedness.lean`, `IsHolderClass` in
`BoussinesqBlowup/Boundary/Interfaces/Statements.lean`, and `IsHolderDataOf` in the library.

`WellPosedness.lean` uses `IsWallSlice.exists_isHolderDataOf` to feed the data to the half-plane
system. `WellPosednessSolution.lean` uses `isHolderClass_of_norm_sub_le` for the slices of the
solution, and the files `WellPosednessSolution.lean`, `WellPosednessSymmetry.lean` and
`WellPosednessUniqueness.lean` use the vanishing of the derivatives outside the support and
`exists_abs_le_and_abs_sub_le_of_contDiff`.

## What stays open

The bound `N` of the datum is not computed: it is a maximum over a compact set.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup Boussinesq.HalfPlane
open scoped Topology NNReal ENNReal

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

variable {k : ℕ} {f : ℝ^2 → ℝ} {ρ : ℝ}

/-- A function vanishing on `H̄` outside the disc of radius `ρ` vanishes near every point of the
open upper half-plane outside the closed disc. -/
theorem eventuallyEq_zero_of_eq_zero (hz : ∀ y : ℝ^2, 0 ≤ y 1 → ρ < ‖y‖ → f y = 0) {x : ℝ^2}
    (hx : 0 < x 1) (hxρ : ρ < ‖x‖) : f =ᶠ[𝓝 x] 0 := by
  have hU : IsOpen {y : ℝ^2 | 0 < y 1 ∧ ρ < ‖y‖} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous).inter
      (isOpen_lt continuous_const continuous_norm)
  filter_upwards [hU.mem_nhds ⟨hx, hxρ⟩] with y hy
  exact hz y hy.1.le hy.2

/-- The derivative of a function vanishing on `H̄` outside the disc of radius `ρ` vanishes on the
open upper half-plane outside the closed disc. -/
theorem fderiv_eq_zero_of_eq_zero (hz : ∀ y : ℝ^2, 0 ≤ y 1 → ρ < ‖y‖ → f y = 0) {x : ℝ^2}
    (hx : 0 < x 1) (hxρ : ρ < ‖x‖) : fderiv ℝ f x = 0 := by
  rw [(eventuallyEq_zero_of_eq_zero hz hx hxρ).fderiv_eq]
  exact fderiv_const_apply _

/-- The partial derivatives of a function vanishing on `H̄` outside the disc of radius `ρ` vanish
on the open upper half-plane outside the closed disc. -/
theorem partialDeriv_eq_zero_of_eq_zero (hz : ∀ y : ℝ^2, 0 ≤ y 1 → ρ < ‖y‖ → f y = 0)
    (i : Fin 2) {x : ℝ^2} (hx : 0 < x 1) (hxρ : ρ < ‖x‖) : (∂[i] f) x = 0 := by
  simp [PDE.partialDeriv, fderiv_eq_zero_of_eq_zero hz hx hxρ]

/-- A point of `H̄` outside the closed disc of radius `ρ` lies in the closure of the points of the
open upper half-plane outside this disc. -/
theorem mem_closure_of_nonneg {x : ℝ^2} (hx : 0 ≤ x 1) (hxρ : ρ < ‖x‖) :
    x ∈ closure {y : ℝ^2 | 0 < y 1 ∧ ρ < ‖y‖} := by
  set e : ℝ^2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have ht : Tendsto (fun s : ℝ ↦ x + s • e) (𝓝[>] 0) (𝓝 x) := by
    have : Tendsto (fun s : ℝ ↦ x + s • e) (𝓝 0) (𝓝 (x + (0 : ℝ) • e)) :=
      tendsto_const_nhds.add (tendsto_id.smul_const e)
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  have hn : ∀ᶠ s in 𝓝[>] (0 : ℝ), ρ < ‖x + s • e‖ :=
    ht.eventually ((isOpen_lt continuous_const continuous_norm).mem_nhds hxρ)
  filter_upwards [hn, self_mem_nhdsWithin] with s hs hs0
  refine ⟨?_, hs⟩
  have : (x + s • e) 1 = x 1 + s := by simp [e]
  rw [this]
  exact add_pos_of_nonneg_of_pos hx hs0

/-- The derivatives of order at most the regularity of a function vanishing on `H̄` outside the
disc of radius `ρ` vanish on `H̄` outside the closed disc. -/
theorem iteratedFDeriv_eq_zero_of_eq_zero {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hz : ∀ y : ℝ^2, 0 ≤ y 1 → ρ < ‖y‖ → f y = 0) {j : ℕ} (hj : (j : WithTop ℕ∞) ≤ n)
    {x : ℝ^2} (hx : 0 ≤ x 1) (hxρ : ρ < ‖x‖) : iteratedFDeriv ℝ j f x = 0 := by
  have hc : IsClosed {y : ℝ^2 | iteratedFDeriv ℝ j f y = 0} :=
    isClosed_eq (hf.continuous_iteratedFDeriv hj) continuous_const
  refine (closure_minimal (fun y hy ↦ ?_) hc) (mem_closure_of_nonneg hx hxρ)
  have he := (eventuallyEq_zero_of_eq_zero hz hy.1 hy.2).iteratedFDeriv ℝ j
  change iteratedFDeriv ℝ j f y = 0
  rw [he.eq_of_nhds]
  simp

/-- **The derivatives of a function vanishing on `H̄` outside a disc are bounded on `H̄`**, by
one constant for all orders `j ≤ k`. -/
theorem exists_norm_iteratedFDeriv_le_of_eq_zero (hf : ContDiff ℝ k f)
    (hz : ∀ y : ℝ^2, 0 ≤ y 1 → ρ < ‖y‖ → f y = 0) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ j ≤ k, ∀ x : ℝ^2, 0 ≤ x 1 → ‖iteratedFDeriv ℝ j f x‖ ≤ N := by
  set S := fun x ↦ ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f x‖
  have hS : Continuous S := by
    refine continuous_finsetSum _ fun j hj ↦ ?_
    exact (hf.continuous_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).norm
  have hK : IsCompact (H̄ ∩ closedBall (0 : ℝ^2) ρ) :=
    (isCompact_closedBall 0 ρ).inter_left
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous)
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn hS.continuousOn
  refine ⟨max N 0, le_max_right _ _, fun j hj x hx ↦ ?_⟩
  by_cases hxρ : ρ < ‖x‖
  · rw [iteratedFDeriv_eq_zero_of_eq_zero hf hz (by exact_mod_cast hj) hx hxρ, norm_zero]
    exact le_max_right _ _
  · have hxK : x ∈ H̄ ∩ closedBall (0 : ℝ^2) ρ := ⟨hx, by simpa using not_lt.mp hxρ⟩
    have h1 := hN x hxK
    have hle : ‖iteratedFDeriv ℝ j f x‖ ≤ S x := by
      exact Finset.single_le_sum (f := fun j ↦ ‖iteratedFDeriv ℝ j f x‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    rw [Real.norm_eq_abs] at h1
    exact (hle.trans ((le_abs_self _).trans h1)).trans (le_max_left _ _)

/-- A `C¹` function vanishing on `H̄` outside a disc is bounded and `α`-Hölder on `H̄`,
`0 < α ≤ 1`. -/
theorem exists_abs_le_and_abs_sub_le_of_contDiff (hf : ContDiff ℝ 1 f)
    (hz : ∀ y : ℝ^2, 0 ≤ y 1 → ρ < ‖y‖ → f y = 0) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ M) ∧
      ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α := by
  obtain ⟨N, hN0, hN⟩ := exists_norm_iteratedFDeriv_le_of_eq_zero (k := 1) hf hz
  have h0 : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ N := fun y hy ↦ by
    have := hN 0 (Nat.zero_le 1) y hy
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have h1 : ∀ y ∈ H̄, ‖fderiv ℝ f y‖ ≤ N := fun y hy ↦ by
    have := hN 1 le_rfl y hy
    rwa [norm_iteratedFDeriv_one] at this
  have hconv : Convex ℝ H̄ := convex_halfSpace_ge (EuclideanSpace.proj (1 : Fin 2)).isLinear 0
  have hL : ∀ y ∈ H̄, ∀ z ∈ H̄, ‖f y - f z‖ ≤ N * ‖y - z‖ := fun y hy z hz ↦
    hconv.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hf.differentiable one_ne_zero w) h1
      hz hy
  refine ⟨N + 2 * N, by positivity, fun y hy ↦ (h0 y hy).trans (by linarith),
    fun y z hy hz ↦ ?_⟩
  have := PDE.Analysis.norm_sub_le_max_mul_rpow (S := H̄) (f := f)
    (fun y hy z hz ↦ by rw [dist_eq_norm]; exact hL y hy z hz)
    (fun y hy ↦ by rw [Real.norm_eq_abs]; exact h0 y hy) hα.le hα1 hy hz
  rw [Real.norm_eq_abs, dist_eq_norm] at this
  exact this.trans (mul_le_mul_of_nonneg_right (max_le_add_of_nonneg hN0 (by positivity))
    (by positivity))

/-- On `H̄` the derivatives within `H̄` of a `C^n` function are its derivatives. -/
theorem iteratedFDerivWithin_eq_of_contDiff {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) {j : ℕ}
    (hj : (j : WithTop ℕ∞) ≤ n) {x : ℝ^2} (hx : 0 ≤ x 1) :
    iteratedFDerivWithin ℝ j f H̄ x = iteratedFDeriv ℝ j f x :=
  iteratedFDerivWithin_eq_iteratedFDeriv IncompressibleFlow.uniqueDiffOn_closedUpper
    ((hf.of_le hj).contDiffAt) hx

/-- A Hölder bound in distances gives `HolderWith`. -/
theorem holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {g : X → Y} {C : ℝ} (hC : 0 ≤ C) {r : ℝ≥0}
    (h : ∀ x y, dist (g x) (g y) ≤ C * dist x y ^ (r : ℝ)) : HolderWith (Real.toNNReal C) r g := by
  intro x y
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg r)]
  change ENNReal.ofReal _ ≤ ENNReal.ofReal C * _
  rw [← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h x y)

/-- A `C^k` function whose `k`-th derivative is `α`-Hölder in norms is in `C^{k,α}`. -/
theorem isHolderClass_of_norm_sub_le {α : ℝ≥0} (hf : ContDiff ℝ k f) {C : ℝ}
    (h : ∀ x y : ℝ^2, ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ C * ‖x - y‖ ^ (α : ℝ)) :
    IsHolderClass k α f := by
  refine ⟨hf, Real.toNNReal (max C 0), holderWith_of_dist_le (le_max_right _ _) fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact (h x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- **A slice of the local theory is a datum of the half-plane system** with the same support
radius. It is the first step of the reduction of the local theory near the wall to the
half-plane system. Proof: on `H̄` the derivatives within `H̄` are the derivatives; they vanish
outside the disc and are bounded on the compact half-disc, and the Hölder bounds of the top
derivatives are those of the global classes. -/
theorem IsWallSlice.exists_isHolderDataOf {α : ℝ≥0} {ω θ : ℝ^2 → ℝ}
    (h : IsWallSlice k α ρ ω θ) : ∃ N : ℝ, IsHolderDataOf k ω θ α ρ N := by
  obtain ⟨hω, Cω, hCω⟩ := h.vorticity_holder
  obtain ⟨hθ, Cθ, hCθ⟩ := h.temperature_holder
  have hzω : ∀ y : ℝ^2, 0 ≤ y 1 → ρ < ‖y‖ → ω y = 0 := fun y hy hyρ ↦
    (h.support y hy hyρ.le).1
  have hzθ : ∀ y : ℝ^2, 0 ≤ y 1 → ρ < ‖y‖ → θ y = 0 := fun y hy hyρ ↦
    (h.support y hy hyρ.le).2
  obtain ⟨Nω, hNω0, hNω⟩ := exists_norm_iteratedFDeriv_le_of_eq_zero hω hzω
  obtain ⟨Nθ, hNθ0, hNθ⟩ := exists_norm_iteratedFDeriv_le_of_eq_zero hθ hzθ
  set N := max (max Nω Nθ) (max (Cω : ℝ) (Cθ : ℝ))
  have h1 : Nω ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : Nθ ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : (Cω : ℝ) ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : (Cθ : ℝ) ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hdω {j : ℕ} (hj : j ≤ k) {x : ℝ^2} (hx : 0 ≤ x 1) :
      iteratedFDerivWithin ℝ j ω H̄ x = iteratedFDeriv ℝ j ω x :=
    iteratedFDerivWithin_eq_of_contDiff hω (by exact_mod_cast hj) hx
  have hdθ {j : ℕ} (hj : j ≤ k + 1) {x : ℝ^2} (hx : 0 ≤ x 1) :
      iteratedFDerivWithin ℝ j θ H̄ x = iteratedFDeriv ℝ j θ x :=
    iteratedFDerivWithin_eq_of_contDiff hθ (by exact_mod_cast hj) hx
  refine ⟨N, ⟨hω.contDiffOn, hθ.contDiffOn, fun x hx hxρ ↦ ⟨hzω x hx hxρ, hzθ x hx hxρ⟩,
    fun j hj x hx ↦ ?_, fun x y hx hy ↦ ?_, fun j hj x hx ↦ ?_, fun x y hx hy ↦ ?_⟩⟩
  · rw [hdω hj hx]
    exact (hNω j hj x hx).trans h1
  · rw [hdω le_rfl hx, hdω le_rfl hy, ← dist_eq_norm, ← dist_eq_norm]
    exact (hCω.dist_le x y).trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  · rw [hdθ hj hx]
    exact (hNθ j hj x hx).trans h2
  · rw [hdθ le_rfl hx, hdθ le_rfl hy, ← dist_eq_norm, ← dist_eq_norm]
    exact (hCθ.dist_le x y).trans (mul_le_mul_of_nonneg_right h4 (by positivity))

/-- The values of a datum are bounded on `H̄` by its bound. -/
theorem _root_.Boussinesq.HalfPlane.IsHolderDataOf.abs_vorticity_le {ω θ : ℝ^2 → ℝ}
    {α R N : ℝ} (h : IsHolderDataOf k ω θ α R N) {x : ℝ^2} (hx : 0 ≤ x 1) : |ω x| ≤ N := by
  have := h.norm_vorticity_le 0 (Nat.zero_le k) x hx
  rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this

end Euler.BoundaryBlowup
