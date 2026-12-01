/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.WallLawVelocity
public import PDE.Analysis.Calculus.HalfPlaneSmoothing
public import PDE.Analysis.Calculus.UniformLimitWithin
public import PDE.Analysis.Calculus.HolderInterpolation

/-!
# The velocity law of the wall

## Motivation

The local theory of the half-plane system takes a velocity law: a map from vorticities on the
closed upper half-plane to velocity fields there, defined for every continuous datum with
support near the origin. The stream function of the cell exists only for regular, odd
vorticities. How is the velocity of the cylinder made into such a law? (step 1 of the Euler
outline, the local theory near the wall; question `bb-euler`)

## The idea

For a datum `f` continuous on the closed upper half-plane `H̄` and vanishing there outside a disc
of radius `R ≤ 1/16`, the smoothings `sₙ = halfPlaneSmoothing εₙ f`, `εₙ = 1 / (32 (n + 1))`, are
smooth, odd in `x₀` and vanish outside the disc of radius `1/8`, so they have cell streams
`cellStream sₙ`, and they converge uniformly on `H̄` to the odd part of `f`. The cut-off
velocities `η uₙ` of these streams are then uniformly Cauchy on `H̄` by the size bound applied to
the differences. The velocity law of the wall is their limit:

```text
wallLaw f x = lim_{n → ∞} cutVelocity (cellStream sₙ) x.
```

Any other sequence of data with cell streams converging uniformly on `H̄` to the odd part of `f`
has cut-off velocities converging to the same limit. On `H̄` the law depends only on `f` there,
is linear, is bounded by `C sup |f|`, and has vanishing normal component on the wall. For an odd
datum that has a cell stream, the law is the cut-off velocity of that stream.

## Main results

* `lawScale`, `wallLawApprox`, `wallLaw`: the scales, the approximations and the velocity law of
  the wall (definitions; the law is a limit, a **construction**).
* `isRescaledStream_lawStream`: the smoothings of a datum have cell streams, for **all** data
  continuous on `H̄` and vanishing outside a disc of radius `R ≤ 1/16`.
* `tendsto_wallLawApprox`: the approximations converge to the law at every point of `H̄` (the
  same data).
* `tendsto_cutVelocity_wallLaw`: independence of the approximating sequence (**all** sequences
  of data with cell streams that converge uniformly on `H̄` to the odd part of `f`).
* `wallLaw_congr`, `wallLaw_sub`, `exists_norm_wallLaw_le`, `wallLaw_apply_one_eq_zero`: the law
  depends only on the datum on `H̄`, is linear, is bounded by `C sup |f|`, and is tangent to the
  wall (**all** such data).
* `wallLaw_eq_cutVelocity`: for **all** odd data with a cell stream `φ`, the law is
  `cutVelocity φ` on `H̄`.
* `exists_norm_cutVelocity_sub_le`, `forall_norm_cutVelocity_sub_le`: cut-off velocities of data
  that are uniformly close on `H̄` are uniformly close (**all** pairs of continuous data with cell
  streams).

## Relations

The cut-off velocity `cutVelocity` with its size bound `exists_norm_cutVelocity_le`, its
linearity `cutVelocity_sub` and `cutVelocity_eq_of_isRescaledStream` are from
`WallLawVelocity.lean`. The cell streams are `cellStream` with `isRescaledStream_cellStream` and
`IsRescaledStream.sub` (`CellStream.lean`). The smoothing `halfPlaneSmoothing` and the odd part
`tangentialOddPart` are from the library.

`WallLawDerivative.lean` proves that the law is `C¹` within `H̄` for Hölder data, with the Kato
bounds. `WallLawHolder.lean` and `WallLawRegularity.lean` prove the Schauder estimate and the
higher regularity, and `isVelocityLaw_wall` (`WallLawRegularity.lean`) collects all of it: the
law is a velocity law in the sense of `HalfPlaneSystem.IsVelocityLaw`. The files
`WellPosednessSolution.lean`, `WellPosednessContinuation.lean` and `WellPosednessSymmetry.lean`
use `wallLaw_eq_cutVelocity` to return from the law to the velocity of the cell.

## What stays open

The values of the law on `H̄` are determined by the odd part of the datum. A datum that is not
odd in `x₀` has no cell stream, and for it the law is not a velocity of the cell; the solutions
of the local theory have odd vorticity. The constant of the size bound is not computed.
-/

@[expose] public noncomputable section

open Set Filter Metric PDE.Common PDE.Analysis
open Boussinesq.BoundaryBlowup (IsTangentiallyOdd)
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-! ### Differences of cut-off velocities -/

/-- **The cut-off velocities of two data differ by `C` times the bound of the difference.** -/
theorem exists_norm_cutVelocity_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b φ ψ : ℝ^2 → ℝ} {δ : ℝ}, ContinuousOn a H̄ → ContinuousOn b H̄ →
      IsRescaledStream 1 a φ → IsRescaledStream 1 b ψ → (∀ y : ℝ^2, 0 ≤ y 1 → |a y - b y| ≤ δ) →
      ∀ x : ℝ^2, 0 ≤ x 1 → ‖cutVelocity φ x - cutVelocity ψ x‖ ≤ C * δ := by
  obtain ⟨C, hC, h⟩ := exists_norm_cutVelocity_le
  refine ⟨C, hC, fun {a b φ ψ δ} ha hb hφ hψ hδ x hx ↦ ?_⟩
  have := h (ha.sub hb) (fun y hy ↦ hδ y hy) (hφ.sub hψ) x hx
  rwa [cutVelocity_sub (hφ.contDiff.differentiable (by norm_num))
    (hψ.contDiff.differentiable (by norm_num))] at this

/-- Cut-off velocities of data that are uniformly close on `H̄` are uniformly close on `H̄`. -/
theorem forall_norm_cutVelocity_sub_le {a b φ ψ : ℕ → ℝ^2 → ℝ}
    (ha : ∀ n, ContinuousOn (a n) H̄) (hb : ∀ n, ContinuousOn (b n) H̄)
    (hφ : ∀ n, IsRescaledStream 1 (a n) (φ n)) (hψ : ∀ n, IsRescaledStream 1 (b n) (ψ n))
    (hab : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ y : ℝ^2, 0 ≤ y 1 → |a n y - b m y| ≤ ε) :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ x : ℝ^2, 0 ≤ x 1 →
      ‖cutVelocity (φ n) x - cutVelocity (ψ m) x‖ ≤ ε := by
  obtain ⟨C, hC, h⟩ := exists_norm_cutVelocity_sub_le
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := hab (ε / (C + 1)) (by positivity)
  refine ⟨n₀, fun n hn m hm x hx ↦ (h (ha n) (hb m) (hφ n) (hψ m) (hn₀ n hn m hm) x hx).trans ?_⟩
  rw [mul_div_assoc']
  exact (div_le_iff₀ (by positivity)).2 (by nlinarith)

/-! ### The approximations -/

/-- The scales `1 / (32 (n + 1))` of the approximations of the wall law. -/
def lawScale (n : ℕ) : ℝ :=
  1 / 32 * (1 / ((n : ℝ) + 1))

/-- The scales are positive. -/
theorem lawScale_pos (n : ℕ) : 0 < lawScale n := by
  unfold lawScale
  positivity

/-- The scales are at most `1/32`. -/
theorem lawScale_le (n : ℕ) : lawScale n ≤ 1 / 32 := by
  unfold lawScale
  refine mul_le_of_le_one_right (by norm_num) ?_
  rw [div_le_one (by positivity)]
  linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- The scales tend to zero. -/
theorem tendsto_lawScale : Tendsto lawScale atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 32 : ℝ)
  rwa [mul_zero] at h

/-- A smooth datum, odd in `x₀` and vanishing outside the disc of radius `1/8`, has a cell
stream. -/
theorem isRescaledStream_cellStream_of_contDiff {a : ℝ^2 → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hodd : IsOddUnderCoordinateReflection (0 : Fin 2) a)
    (hR : ∀ x : ℝ^2, 1 / 8 < ‖x‖ → a x = 0) : IsRescaledStream 1 a (cellStream a) :=
  isRescaledStream_cellStream (ha.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    (fun x _ ↦ hodd x) fun x _ hx ↦ hR x (by linarith)

/-- The approximation of the wall law: the cut-off velocity of the cell stream of the smoothing
at the scale `lawScale n`. -/
def wallLawApprox (f : ℝ^2 → ℝ) (n : ℕ) : ℝ^2 → ℝ^2 :=
  cutVelocity (cellStream (halfPlaneSmoothing (lawScale n) f))

/-- **The velocity law of the wall**: the limit of the approximations. It is defined for every
datum, so that the local theory of the half-plane system applies; for an odd datum with a cell
stream it is the cut-off velocity of that stream (`wallLaw_eq_cutVelocity`). -/
def wallLaw (f : ℝ^2 → ℝ) (x : ℝ^2) : ℝ^2 :=
  limUnder atTop fun n ↦ wallLawApprox f n x

variable {f g : ℝ^2 → ℝ} {R : ℝ}

/-- The smoothings of a datum supported in the disc of radius `1/16` vanish outside the disc of
radius `1/8`. -/
theorem halfPlaneSmoothing_lawScale_eq_zero (hR : R ≤ 1 / 16)
    (hfR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) (n : ℕ) {x : ℝ^2} (hx : 1 / 8 < ‖x‖) :
    halfPlaneSmoothing (lawScale n) f x = 0 :=
  halfPlaneSmoothing_eq_zero hfR (by linarith [lawScale_le n])

/-- The smoothings of a datum have cell streams. Proof: they are smooth, odd in `x₀` and vanish
outside the disc of radius `1/8`, so the `C⁶` existence theorem applies. -/
theorem isRescaledStream_lawStream (hf : ContinuousOn f H̄) (hR : R ≤ 1 / 16)
    (hfR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) (n : ℕ) :
    IsRescaledStream 1 (halfPlaneSmoothing (lawScale n) f)
      (cellStream (halfPlaneSmoothing (lawScale n) f)) :=
  isRescaledStream_cellStream_of_contDiff (contDiff_halfPlaneSmoothing (lawScale_pos n) hf)
    (isOddUnderCoordinateReflection_halfPlaneSmoothing (lawScale_pos n))
    fun _ hx ↦ halfPlaneSmoothing_lawScale_eq_zero hR hfR n hx

/-- The smoothings converge to the odd part uniformly on `H̄`. -/
theorem tendstoUniformlyOn_lawSmoothing (hf : ContinuousOn f H̄)
    (hfR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) :
    TendstoUniformlyOn (fun n ↦ halfPlaneSmoothing (lawScale n) f) (tangentialOddPart f) atTop
      H̄ :=
  tendstoUniformlyOn_halfPlaneSmoothing hf hfR lawScale_pos
    (fun n ↦ (lawScale_le n).trans (by norm_num)) tendsto_lawScale

/-- **Convergence of the approximations.** -/
theorem tendsto_wallLawApprox (hf : ContinuousOn f H̄) (hR : R ≤ 1 / 16)
    (hfR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) {x : ℝ^2} (hx : 0 ≤ x 1) :
    Tendsto (fun n ↦ wallLawApprox f n x) atTop (𝓝 (wallLaw f x)) := by
  have hs := tendstoUniformlyOn_lawSmoothing hf hfR
  have h := forall_norm_cutVelocity_sub_le
    (fun n ↦ (contDiff_halfPlaneSmoothing (lawScale_pos n) hf).continuous.continuousOn)
    (fun n ↦ (contDiff_halfPlaneSmoothing (lawScale_pos n) hf).continuous.continuousOn)
    (isRescaledStream_lawStream hf hR hfR) (isRescaledStream_lawStream hf hR hfR)
    (forall_abs_sub_le_of_tendstoUniformlyOn hs hs)
  exact tendsto_limUnder_of_forall_norm_sub_le fun ε hε ↦
    (h ε hε).imp fun n₀ hn₀ n hn m hm ↦ hn₀ n hn m hm x hx

/-- **Independence of the approximation**: cut-off velocities of data with cell streams that
converge uniformly on `H̄` to the odd part of `f` converge to the wall law. It lets later proofs
choose smoothings adapted to the regularity of the datum. Proof: the size bound applied to the
difference of the two sequences, which tends to zero uniformly. -/
theorem tendsto_cutVelocity_wallLaw (hf : ContinuousOn f H̄) (hR : R ≤ 1 / 16)
    (hfR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) {b ψ : ℕ → ℝ^2 → ℝ}
    (hb : ∀ n, ContinuousOn (b n) H̄) (hψ : ∀ n, IsRescaledStream 1 (b n) (ψ n))
    (hbf : TendstoUniformlyOn b (tangentialOddPart f) atTop H̄) {x : ℝ^2} (hx : 0 ≤ x 1) :
    Tendsto (fun n ↦ cutVelocity (ψ n) x) atTop (𝓝 (wallLaw f x)) := by
  have h := forall_norm_cutVelocity_sub_le hb
    (fun n ↦ (contDiff_halfPlaneSmoothing (lawScale_pos n) hf).continuous.continuousOn) hψ
    (isRescaledStream_lawStream hf hR hfR)
    (forall_abs_sub_le_of_tendstoUniformlyOn hbf (tendstoUniformlyOn_lawSmoothing hf hfR))
  refine tendsto_of_tendsto_of_dist (tendsto_wallLawApprox hf hR hfR hx) ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := h (ε / 2) (half_pos hε)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_eq_norm, norm_sub_rev]
  exact (hn₀ n hn n hn x hx).trans_lt (half_lt_self hε)

/-! ### The fields of order zero -/

/-- The wall law depends only on the datum on `H̄`. -/
theorem wallLaw_congr (h : ∀ y : ℝ^2, 0 ≤ y 1 → f y = g y) : wallLaw f = wallLaw g := by
  funext x
  simp only [wallLaw, wallLawApprox, halfPlaneSmoothing_congr (ε := lawScale _) h]

/-- **Linearity** of the wall law on `H̄`. -/
theorem wallLaw_sub (hR : R ≤ 1 / 16) (hf : ContinuousOn f H̄)
    (hfR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) (hg : ContinuousOn g H̄)
    (hgR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → g y = 0) {x : ℝ^2} (hx : 0 ≤ x 1) :
    wallLaw (f - g) x = wallLaw f x - wallLaw g x := by
  have hfgR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → (f - g) y = 0 := fun y hy hyR ↦ by
    simp [hfR y hy hyR, hgR y hy hyR]
  have heq : ∀ n, wallLawApprox (f - g) n x = wallLawApprox f n x - wallLawApprox g n x := by
    intro n
    have hφ := isRescaledStream_lawStream hf hR hfR n
    have hψ := isRescaledStream_lawStream hg hR hgR n
    have hfg := isRescaledStream_lawStream (hf.sub hg) hR hfgR n
    rw [halfPlaneSmoothing_sub (lawScale_pos n) hf hg] at hfg
    rw [wallLawApprox, halfPlaneSmoothing_sub (lawScale_pos n) hf hg,
      cutVelocity_eq_of_isRescaledStream
        ((contDiff_halfPlaneSmoothing (lawScale_pos n) hf).continuous.continuousOn.sub
          (contDiff_halfPlaneSmoothing (lawScale_pos n) hg).continuous.continuousOn)
        hfg (hφ.sub hψ) hx,
      cutVelocity_sub (hφ.contDiff.differentiable (by norm_num))
        (hψ.contDiff.differentiable (by norm_num))]
    rfl
  have h1 := tendsto_wallLawApprox (hf.sub hg) hR hfgR hx
  have h2 := (tendsto_wallLawApprox hf hR hfR hx).sub (tendsto_wallLawApprox hg hR hgR hx)
  simp only [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Size** of the wall law: `|wallLaw f| ≤ C sup_{H̄} |f|` on `H̄`. -/
theorem exists_norm_wallLaw_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ^2 → ℝ} {R B : ℝ}, R ≤ 1 / 16 → ContinuousOn f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) → (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) →
      ∀ x : ℝ^2, 0 ≤ x 1 → ‖wallLaw f x‖ ≤ C * B := by
  obtain ⟨C, hC, h⟩ := exists_norm_cutVelocity_le
  refine ⟨C, hC, fun {f R B} hR hf hfR hB x hx ↦ ?_⟩
  refine le_of_tendsto (tendsto_wallLawApprox hf hR hfR hx).norm (Eventually.of_forall fun n ↦ ?_)
  exact h (contDiff_halfPlaneSmoothing (lawScale_pos n) hf).continuous.continuousOn
    (fun y _ ↦ abs_halfPlaneSmoothing_le (lawScale_pos n) hB y)
    (isRescaledStream_lawStream hf hR hfR n) x hx

/-- **Tangency**: the normal component of the wall law vanishes on the wall. -/
theorem wallLaw_apply_one_eq_zero (hR : R ≤ 1 / 16) (hf : ContinuousOn f H̄)
    (hfR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) {x : ℝ^2} (hx : x 1 = 0) :
    wallLaw f x 1 = 0 := by
  have h := ((EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous.tendsto _).comp
    (tendsto_wallLawApprox hf hR hfR hx.ge)
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun n ↦ ?_)
  simp [wallLawApprox, cutVelocity,
    rescaledVelocity_apply_one_eq_zero (isRescaledStream_lawStream hf hR hfR n) hx]

/-! ### The law on smooth odd data -/

/-- **The wall law of an odd datum** with a cell stream is its cut-off velocity on `H̄`. This is
how a solution of the half-plane system with the wall law becomes a solution of the Euler
system near the wall. Proof: the constant sequence equal to the datum converges to its odd
part, so the independence of the approximation applies. -/
theorem wallLaw_eq_cutVelocity {φ : ℝ^2 → ℝ} (hf : ContinuousOn f H̄) (hodd : IsTangentiallyOdd f)
    (hR : R ≤ 1 / 16) (hfR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0)
    (hφ : IsRescaledStream 1 f φ) {x : ℝ^2} (hx : 0 ≤ x 1) : wallLaw f x = cutVelocity φ x := by
  have hconst : TendstoUniformlyOn (fun _ : ℕ ↦ f) (tangentialOddPart f) atTop H̄ :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ Eventually.of_forall fun _ y hy ↦ by
      rw [tangentialOddPart_eq_of_odd hodd hy, dist_self]
      exact hε
  exact tendsto_nhds_unique
    (tendsto_cutVelocity_wallLaw hf hR hfR (fun _ ↦ hf) (fun _ ↦ hφ) hconst hx)
    tendsto_const_nhds

end Euler.BoundaryBlowup
