/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FunctionalBounds
public import EulerBlowup.Boundary.Stability.WallHistory
public import EulerBlowup.Boundary.Velocity.MainSourceDilation
public import EulerBlowup.Boundary.Velocity.MainSourceRegularity
public import PDE.Analysis.Calculus.HalfSpaceReflection
import PDE.FDeriv.Laplacian.Regularity

/-!
# Continuity of the strain and of the velocity functionals in the scale

## Motivation

The coefficients of the Euler split are the strain and the velocity functionals of sources
whose stream functions solve the elliptic problem of the cell at the scale `C_l(t)`, which
changes in time. Are these numbers continuous in time, although the elliptic problem itself
depends on the scale? (step 4 of the Euler outline, the construction of the split of Part I
(6.89); question `bb-euler`)

## The idea

Let `t ↦ C_l(t)` be a continuous positive scale and `t ↦ ω(t)` a family of `C³` sources, odd in
`x₀` and supported in the closed upper half-plane inside discs of radii `R(t)` with
`C_l(t)(1 + R(t))` small, whose derivatives up to order three are continuous in `(x, t)`, with
rescaled streams `Φ(t)` at the scales `C_l(t)`. The strain `u_x(Φ(t))(0)` and the velocity
functionals `aᵢ(Ω(t))` of the main sources `Ω(t)` of (6.40) are then continuous in `t`
(`exists_continuousOn_scaleFunctionals`). No continuous dependence of the elliptic problem of the
cell on the scale is proved separately: it follows from the dilation covariance of the cell and
the estimates of Part I that are uniform in the scale.

Fix a time `s` and put `l = C_l(t)/C_l(s)`. The dilation of `Φ(s)` by `l` is a rescaled stream at
the scale `C_l(t)` of the dilated source `ω(s)(l ·)`, with the same strain and with the dilated
main source up to the rank-one term of the profile `κ` (`mainSource_mul_comp_smul`). The
difference `ω(t) - ω(s)(l ·)` is small in `C³` on bounded sets; after subtracting the dilations of
the correctors `x χ` and `x y χ` with its two jets `∂ₓ(0)`, `∂ₓ∂ᵧ(0)`, which are small, it is a
small jet, and the estimates (6.42) and (6.106) bound its main source and the strain of its stream
(`exists_abs_functional_mainSource_le`, `exists_abs_rescaledStrain_le_of_fderiv`). The remaining
terms are the velocity functionals of the dilations `G(l ·)` of finitely many fixed functions:
the main sources at the time `s` of `ω(s)` and of the correctors, and `-Δκ`. These are of class
`C³` up to the wall, and the functionals of their dilations converge as `l → 1`
(`tendsto_functional_comp_smul`): a global `C³` extension of `G` has dilations converging in `C³`
on bounded sets, and the velocity hypotheses of the bundle bound the functionals of `C³`
functions with `∂ₓ(0) = 0` (`VelocityCertificates.exists_abs_functional_le`).

## Main results

* `exists_continuousOn_scaleFunctionals`: there is `ν₀ > 0` such that for every family of
  sources along a scale with the threshold `ν₀`, the strain `u_x(Φ(t))(0)` and the velocity
  functionals `aᵢ(Ω(t))` are continuous on `[0, T₀]` (all velocity approximations and budgets
  with `VelocityCertificates` and nonnegative budgets, all families with `IsScaleFamily`).
* `IsScaleFamily` (definition): a family of sources along a scale. `SplitConstruction.lean`
  builds one from an admissible history, so the definition has instances.
* `IsScaleFamily.continuousOn_rescaledStrain`, `IsScaleFamily.continuousOn_functional`: the two
  parts, from the estimates of the strain and of the functionals of a small jet.
* `tendsto_functional_comp_smul`, `tendsto_functional_mainSource_comp_smul`:
  `aᵢ(G(l ·)) → aᵢ(G)` as `l → 1` for a fixed `G` of class `C³` up to the wall, and for a main
  source.
* `linearJetCorrector`, `mixedJetCorrector` (definitions): the correctors `x χ` and `x y χ`,
  with their jets `linearJetCorrector_jets`, `mixedJetCorrector_jets`.
* `IsScaleFamily.eventually_support`, `IsScaleFamily.eventually_norm_iteratedFDeriv_sub_le`,
  `IsScaleFamily.tendsto_ratio`: near a time `s` the supports are in a common disc, the
  difference `f(t) - f(s)(l ·)` is small in `C³`, and `l → 1`.

## Relations

The covariance of the main source under dilations is `mainSource_mul_comp_smul`
(`Velocity/MainSourceDilation.lean`), and the dilation of a rescaled stream is
`IsRescaledStream.const_mul_comp_smul` (`Normalization/Scaling.lean`). The two estimates are
`exists_abs_functional_mainSource_le` and `exists_abs_rescaledStrain_le_of_fderiv`
(`FunctionalBounds.lean`). The bound of the functionals is
`VelocityCertificates.exists_abs_functional_le`
(`BoussinesqBlowup/Boundary/Stability/VelocityFunctionals.lean`).

`SplitConstruction.lean` uses `exists_continuousOn_scaleFunctionals` for the continuity of the
coefficients from which the split is built. No other module uses the results.

## What stays open

The velocity bounds `VelocityCertificates` are a hypothesis: in the bundle they are the field
`velocity` of `VelocityEstimates`. The threshold `ν₀` is not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (4.65), (6.40), (6.42), (6.89)
  and (6.106).
-/

@[expose] public noncomputable section

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE.Common
open SobolevSpace.Approximation (radialCutoff)
open SobolevSpace.GraphSpace.HigherOrderReflection (weightedReflectionFun
  weightedReflectionFun_eq_of_nonneg)
open PDE (laplacian)
open scoped Topology ENNReal

open PDE (eventually_norm_iteratedFDeriv_comp_smul_sub_le
  norm_iteratedPartialDeriv_le_norm_iteratedFDeriv partialDeriv_coord partialDeriv_mul
  partialDeriv_sub)

open PDE (partialDeriv_const_smul)

open PDE (partialDeriv_comp_smul)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-! ### The correctors of the jets -/

/-- The corrector `x χ` of the first jet `∂ₓ(0)`, with the radial cutoff `χ` equal to one on the
unit disc. -/
def linearJetCorrector (x : ℝ^2) : ℝ :=
  x 0 * radialCutoff 1 x

/-- The corrector `x y χ` of the mixed jet `∂ₓ∂ᵧ(0)`. -/
def mixedJetCorrector (x : ℝ^2) : ℝ :=
  x 0 * x 1 * radialCutoff 1 x

/-- The corrector `x χ` is smooth. -/
theorem contDiff_linearJetCorrector {k : ℕ∞} : ContDiff ℝ k linearJetCorrector :=
  (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.mul
    (SobolevSpace.Approximation.contDiff_radialCutoff 1)

/-- The corrector `x y χ` is smooth. -/
theorem contDiff_mixedJetCorrector {k : ℕ∞} : ContDiff ℝ k mixedJetCorrector :=
  ((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.mul
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff).mul
    (SobolevSpace.Approximation.contDiff_radialCutoff 1)

/-- The corrector `x χ` is odd in `x₀`. -/
theorem isTangentiallyOdd_linearJetCorrector : IsTangentiallyOdd linearJetCorrector :=
  fun x _ ↦ by
    simp only [linearJetCorrector, SobolevSpace.Approximation.radialCutoff_even 1 0 x,
      coordinateReflection_apply_same, neg_mul]

/-- The corrector `x y χ` is odd in `x₀`. -/
theorem isTangentiallyOdd_mixedJetCorrector : IsTangentiallyOdd mixedJetCorrector :=
  fun x _ ↦ by
    simp only [mixedJetCorrector, SobolevSpace.Approximation.radialCutoff_even 1 0 x,
      coordinateReflection_apply_same,
      coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide), neg_mul]

/-- The corrector `x χ` vanishes outside the disc of radius `2`. -/
theorem linearJetCorrector_eq_zero {x : ℝ^2} (hx : 2 ≤ ‖x‖) : linearJetCorrector x = 0 := by
  simp [linearJetCorrector,
    SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm one_pos (by linarith : 2 * 1 ≤ ‖x‖)]

/-- The corrector `x y χ` vanishes outside the disc of radius `2`. -/
theorem mixedJetCorrector_eq_zero {x : ℝ^2} (hx : 2 ≤ ‖x‖) : mixedJetCorrector x = 0 := by
  simp [mixedJetCorrector,
    SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm one_pos (by linarith : 2 * 1 ≤ ‖x‖)]

/-- Functions that agree near the origin have the same first derivatives there. -/
private theorem partialDeriv_congr_zero {f g : ℝ^2 → ℝ} (h : f =ᶠ[𝓝 0] g) (i : Fin 2) :
    (∂[i] f) 0 = (∂[i] g) 0 := by
  simp only [PDE.partialDeriv]
  rw [h.fderiv_eq]

/-- Functions that agree near the origin have the same second derivatives there. -/
private theorem partialDeriv_partialDeriv_congr_zero {f g : ℝ^2 → ℝ} (h : f =ᶠ[𝓝 0] g)
    (i j : Fin 2) :
    (∂[i] (fun y ↦ (∂[j] f) y)) 0 = (∂[i] (fun y ↦ (∂[j] g) y)) 0 := by
  have h' : (fun y ↦ (∂[j] f) y) =ᶠ[𝓝 0] (fun y ↦ (∂[j] g) y) :=
    (h.fderiv (𝕜 := ℝ)).mono fun y hy ↦ by
      simp only [PDE.partialDeriv]
      rw [hy]
  exact partialDeriv_congr_zero h' i

/-- The cutoff `χ` is one near the origin. -/
private theorem radialCutoff_one_eventuallyEq : radialCutoff (n := 2) 1 =ᶠ[𝓝 0] fun _ ↦ 1 := by
  filter_upwards [ball_mem_nhds (0 : ℝ^2) one_pos] with y hy
  rw [mem_ball_zero_iff] at hy
  exact SobolevSpace.Approximation.radialCutoff_eq_one one_pos hy.le

/-- The jets of `x χ` at the origin: `∂ₓ = 1`, `∂ₓ∂ᵧ = 0`. -/
theorem linearJetCorrector_jets :
    (∂[0] linearJetCorrector) 0 = 1 ∧ (∂[0] (fun y ↦ (∂[1] linearJetCorrector) y)) 0 = 0 := by
  have h : linearJetCorrector =ᶠ[𝓝 0] fun y ↦ y 0 :=
    radialCutoff_one_eventuallyEq.mono fun y hy ↦ by simp [linearJetCorrector, hy]
  refine ⟨by rw [partialDeriv_congr_zero h, partialDeriv_coord]; rfl, ?_⟩
  rw [partialDeriv_partialDeriv_congr_zero h]
  have : (fun y : ℝ^2 ↦ (∂[(1 : Fin 2)] (fun y : ℝ^2 ↦ y 0)) y) = fun _ ↦ 0 := by
    funext y
    rw [partialDeriv_coord]
    rfl
  rw [this]
  simp

/-- The jets of `x y χ` at the origin: `∂ₓ = 0`, `∂ₓ∂ᵧ = 1`. -/
theorem mixedJetCorrector_jets :
    (∂[0] mixedJetCorrector) 0 = 0 ∧ (∂[0] (fun y ↦ (∂[1] mixedJetCorrector) y)) 0 = 1 := by
  have h : mixedJetCorrector =ᶠ[𝓝 0] fun y ↦ y 0 * y 1 :=
    radialCutoff_one_eventuallyEq.mono fun y hy ↦ by simp [mixedJetCorrector, hy]
  refine ⟨?_, ?_⟩
  · rw [partialDeriv_congr_zero h,
      partialDeriv_mul (differentiableAt_apply_coord 0 0) (differentiableAt_apply_coord 1 0)]
    simp
  · rw [partialDeriv_partialDeriv_congr_zero h]
    have : (fun y : ℝ^2 ↦ (∂[(1 : Fin 2)] (fun y : ℝ^2 ↦ y 0 * y 1)) y) = fun y ↦ y 0 := by
      funext y
      rw [partialDeriv_mul (differentiableAt_apply_coord 0 y) (differentiableAt_apply_coord 1 y)]
      simp
    rw [this, partialDeriv_coord]
    rfl

/-! ### Dilations of a fixed function in the velocity functionals -/

/-- Bounds of the derivatives up to order three of a `C³` function on a closed ball. -/
theorem exists_norm_iteratedFDeriv_le_of_contDiff {f : ℝ^2 → ℝ} (hf : ContDiff ℝ 3 f) (ρ : ℝ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ j ≤ 3, ∀ y ∈ closedBall (0 : ℝ^2) ρ, ‖iteratedFDeriv ℝ j f y‖ ≤ Q := by
  have h : ∀ j : Fin 4, ∃ Q : ℝ, ∀ y ∈ closedBall (0 : ℝ^2) ρ,
      ‖iteratedFDeriv ℝ j f y‖ ≤ Q := fun j ↦
    (isCompact_closedBall 0 ρ).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_iff.1 j.isLt)).continuousOn
  choose Q hQ using h
  refine ⟨∑ j, |Q j|, by positivity, fun j hj y hy ↦ ?_⟩
  have h1 := hQ ⟨j, by omega⟩ y hy
  exact h1.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j ↦ |Q j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)))

/-- **The velocity functionals of the dilations of a fixed function converge** as the dilation
tends to the identity: under `VelocityCertificates A b` with `cᵢ ≥ 0`, for `G` of class `C³` within
the closed upper half-plane, odd in `x₀` there and vanishing there outside a disc,
`aᵢ(G(l ·)) → aᵢ(G)` as `l → 1`. -/
theorem tendsto_functional_comp_smul {A : VelocityApproximation} {b : VelocityBudget A}
    (hV : VelocityCertificates A b) {i : Fin A.rank} (hb : 0 ≤ b.functional i) {G : ℝ^2 → ℝ}
    (hG : ContDiffOn ℝ 3 G H̄) (hodd : IsTangentiallyOdd G) {R : ℝ}
    (hR : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → G x = 0) :
    Tendsto (fun l : ℝ ↦ A.functional i (fun x ↦ G (l • x))) (𝓝 1)
      (𝓝 (A.functional i G)) := by
  set F := weightedReflectionFun 1 3 G with hFdef
  have hF : ContDiff ℝ 3 F := by
    exact_mod_cast PDE.Analysis.contDiff_weightedReflectionFun 1 (k := 3) (by norm_num)
      (by exact_mod_cast hG)
  have hFG : ∀ x : ℝ^2, 0 ≤ x 1 → F x = G x := fun x hx ↦
    weightedReflectionFun_eq_of_nonneg 1 3 G x hx
  have hFodd : IsTangentiallyOdd F := fun x hx ↦ by
    have h' : 0 ≤ coordinateReflection (0 : Fin 2) x 1 := by
      rwa [coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)]
    rw [hFG _ h', hFG x hx, hodd x hx]
  set ρ := 2 * max R 2 with hρ
  have hR2 : R ≤ max R 2 := le_max_left _ _
  have h22 : (2 : ℝ) ≤ max R 2 := le_max_right _ _
  obtain ⟨K, hK0, hK⟩ := hV.exists_abs_functional_le i hb ρ
  set B := closedBall (0 : ℝ^2) (max ρ 20) with hB
  obtain ⟨Q, hQ0, hQ⟩ := exists_norm_iteratedFDeriv_le_of_contDiff
    (contDiff_linearJetCorrector (k := 3)) (max ρ 20)
  set d := (∂[0] F) 0 with hd
  set A₀ := |d| * (|A.functional i linearJetCorrector| + Q + 1) with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set η := ε / (2 * (K + 1)) with hη
  have hη0 : 0 < η := by positivity
  have e : ∀ j ≤ 3, ∀ᶠ l in 𝓝 (1 : ℝ), ∀ y ∈ B,
      ‖iteratedFDeriv ℝ j (fun x ↦ F (l • x)) y - iteratedFDeriv ℝ j F y‖ ≤ η / 2 :=
    fun j hj ↦ eventually_norm_iteratedFDeriv_comp_smul_sub_le hF hj (max ρ 20) (by positivity)
  have el : ∀ᶠ l in 𝓝 (1 : ℝ), |l - 1| * A₀ < min (η / 2) (ε / 2) ∧ 1 / 2 < l := by
    have h1 : Tendsto (fun l : ℝ ↦ |l - 1| * A₀) (𝓝 1) (𝓝 0) := by
      have hc : Continuous fun l : ℝ ↦ |l - 1| * A₀ := by fun_prop
      simpa using hc.tendsto (1 : ℝ)
    exact (h1.eventually (gt_mem_nhds (by positivity))).and (lt_mem_nhds (by norm_num))
  filter_upwards [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 le_rfl, el]
    with l h0 h1 h2 h3 ⟨hl, hl2⟩
  have hlpos : 0 < l := by linarith
  have hlmin1 : |l - 1| * A₀ < η / 2 := hl.trans_le (min_le_left _ _)
  have hlmin2 : |l - 1| * A₀ < ε / 2 := hl.trans_le (min_le_right _ _)
  set κ := (l - 1) * d with hκ
  set g : ℝ^2 → ℝ := fun x ↦ F (l • x) - F x - κ • linearJetCorrector x with hg
  have hFl : ContDiff ℝ 3 (fun x ↦ F (l • x)) := hF.comp (contDiff_const_smul l)
  have hh : ContDiff ℝ 3 linearJetCorrector := contDiff_linearJetCorrector
  have hκh : ContDiff ℝ 3 (fun x ↦ κ • linearJetCorrector x) := hh.const_smul κ
  have hgC : ContDiff ℝ 3 g := (hFl.sub hF).sub hκh
  -- the functionals see the closed upper half-plane only
  have hfG : A.functional i (fun x ↦ G (l • x)) = A.functional i (fun x ↦ F (l • x)) :=
    hV.functional_eq_of_eqOn (fun x hx ↦ (hFG _ (by
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg hlpos.le hx)).symm) i
  have hfG' : A.functional i G = A.functional i F :=
    hV.functional_eq_of_eqOn (fun x hx ↦ (hFG x hx).symm) i
  have hsplit : (fun x ↦ F (l • x)) = F + κ • linearJetCorrector + g := by
    funext x
    simp only [hg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hlin : A.functional i (fun x ↦ F (l • x)) - A.functional i F =
      κ * A.functional i linearJetCorrector + A.functional i g := by
    rw [hsplit, map_add, map_add, map_smul, smul_eq_mul]
    ring
  -- the hypotheses of the functional bound for `g`
  have hgodd : IsTangentiallyOdd g := fun x hx ↦ by
    have hFlodd : IsTangentiallyOdd (fun x ↦ 1 * F (l • x)) :=
      IsTangentiallyOdd.const_mul_comp_smul hFodd 1 hlpos
    have h1 := hFlodd x hx
    simp only [one_mul] at h1
    simp only [hg, h1, hFodd x hx, isTangentiallyOdd_linearJetCorrector x hx, smul_eq_mul]
    ring
  have hg0 : (∂[0] g) 0 = 0 := by
    have hdF : ∀ y, DifferentiableAt ℝ F y := fun y ↦ (hF.differentiable (by norm_num)) y
    have hdFl : DifferentiableAt ℝ (fun x ↦ F (l • x)) 0 :=
      (hFl.differentiable (by norm_num)) 0
    have hdh : DifferentiableAt ℝ linearJetCorrector 0 := (hh.differentiable (by norm_num)) 0
    rw [hg, partialDeriv_sub (f := fun x ↦ F (l • x) - F x)
        (g := fun x ↦ κ • linearJetCorrector x) (hdFl.sub (hdF 0)) (hdh.const_smul κ),
      partialDeriv_sub (f := fun x ↦ F (l • x)) hdFl (hdF 0), partialDeriv_const_smul,
      partialDeriv_comp_smul,
      smul_zero, linearJetCorrector_jets.1, hκ, hd]
    simp only [smul_eq_mul]
    ring
  have hgs : ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → g x = 0 := by
    intro x hx hxρ
    have hlx : 0 ≤ (l • x) 1 := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg hlpos.le hx
    have h1 : F (l • x) = 0 := by
      rw [hFG _ hlx]
      refine hR _ hlx ?_
      rw [norm_smul, Real.norm_of_nonneg hlpos.le]
      nlinarith
    have h2 : F x = 0 := by rw [hFG x hx]; exact hR x hx (by linarith)
    have h3 : linearJetCorrector x = 0 := linearJetCorrector_eq_zero (by linarith)
    simp only [hg, h1, h2, h3, smul_zero, sub_zero]
  have hκQ : |κ| * Q ≤ η / 2 := by
    have : |κ| * Q ≤ |l - 1| * A₀ := by
      rw [hκ, abs_mul, hA₀]
      have hp : 0 ≤ |l - 1| * |d| := by positivity
      calc |l - 1| * |d| * Q
          ≤ |l - 1| * |d| * (|A.functional i linearJetCorrector| + Q + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (A.functional i linearJetCorrector)])
              hp
        _ = _ := by ring
    linarith
  have hgbd : ∀ j ≤ 3, ∀ y ∈ B, ‖iteratedFDeriv ℝ j g y‖ ≤ η := by
    intro j hj y hy
    have hsub : iteratedFDeriv ℝ j g y = (iteratedFDeriv ℝ j (fun x ↦ F (l • x)) y -
        iteratedFDeriv ℝ j F y) - κ • iteratedFDeriv ℝ j linearJetCorrector y := by
      have hj' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
      rw [hg, fun_iteratedFDeriv_sub_apply ((hFl.sub hF).of_le hj').contDiffAt
          (hκh.of_le hj').contDiffAt,
        fun_iteratedFDeriv_sub_apply (hFl.of_le hj').contDiffAt (hF.of_le hj').contDiffAt,
        iteratedFDeriv_const_smul_apply' (hh.of_le hj').contDiffAt]
    have hjb : ‖iteratedFDeriv ℝ j (fun x ↦ F (l • x)) y - iteratedFDeriv ℝ j F y‖ ≤ η / 2 := by
      interval_cases j
      · exact h0 y hy
      · exact h1 y hy
      · exact h2 y hy
      · exact h3 y hy
    rw [hsub]
    calc ‖(iteratedFDeriv ℝ j (fun x ↦ F (l • x)) y - iteratedFDeriv ℝ j F y) -
          κ • iteratedFDeriv ℝ j linearJetCorrector y‖
        ≤ η / 2 + |κ| * Q := by
          refine (norm_sub_le _ _).trans (add_le_add hjb ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hQ j hj y hy) (abs_nonneg _)
      _ ≤ η := by linarith
  have hKg := hK g η hη0.le hgC hgodd hg0 hgs fun y hy ↦
    ⟨by rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact hgbd 0 (by norm_num) y hy,
      hgbd 1 (by norm_num) y hy, hgbd 2 (by norm_num) y hy, hgbd 3 le_rfl y hy⟩
  rw [Real.dist_eq, hfG, hfG', hlin]
  have hκa : |κ * A.functional i linearJetCorrector| < ε / 2 := by
    have : |κ * A.functional i linearJetCorrector| ≤ |l - 1| * A₀ := by
      rw [abs_mul, hκ, abs_mul, hA₀]
      have hp : 0 ≤ |l - 1| * |d| := by positivity
      calc |l - 1| * |d| * |A.functional i linearJetCorrector|
          ≤ |l - 1| * |d| * (|A.functional i linearJetCorrector| + Q + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hp
        _ = _ := by ring
    linarith
  have hKη : K * η < ε / 2 := by
    rw [hη, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc |κ * A.functional i linearJetCorrector + A.functional i g|
      ≤ |κ * A.functional i linearJetCorrector| + |A.functional i g| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hκa (hKg.trans hKη.le)
    _ = ε := by ring

/-- **The velocity functionals of the dilations of a main source converge**: under
`VelocityCertificates A b` with `cᵢ ≥ 0`, for a `C³` source `g` with a rescaled stream `θ` at the
scale `a` (support size `S`), `aᵢ(Ω(l ·)) → aᵢ(Ω)` as `l → 1` for the main source `Ω` of
`(g, θ)`. -/
theorem tendsto_functional_mainSource_comp_smul {A : VelocityApproximation}
    {b : VelocityBudget A} (hV : VelocityCertificates A b) {i : Fin A.rank}
    (hb : 0 ≤ b.functional i) {a S : ℝ} {g θ : ℝ^2 → ℝ} (hS : IsSupportedRescaledStream a S g θ)
    (hg : ContDiff ℝ 3 g) :
    Tendsto (fun l : ℝ ↦ A.functional i (fun x ↦ mainSource a g θ (l • x))) (𝓝 1)
      (𝓝 (A.functional i (mainSource a g θ))) := by
  have ha := hS.scale_pos
  have hS0 : 0 < S := lt_of_lt_of_le one_pos hS.one_le
  set g' : ℝ^2 → ℝ := fun x ↦ radialCutoff S x * g x with hg'
  have hgg' : ∀ x : ℝ^2, 0 ≤ x 1 → g' x = g x := fun x hx ↦ by
    change radialCutoff S x * g x = g x
    rcases le_or_gt ‖x‖ S with h | h
    · rw [SobolevSpace.Approximation.radialCutoff_eq_one hS0 h, one_mul]
    · rw [hS.support x hx h.le, mul_zero]
  have hg'C : ContDiff ℝ 3 g' := (SobolevSpace.Approximation.contDiff_radialCutoff S).mul hg
  have hg's : HasCompactSupport g' :=
    (SobolevSpace.Approximation.radialCutoff_hasCompactSupport hS0).mul_right
  have hθ' : IsRescaledStream a g' θ :=
    hS.stream.congr_vorticity fun x hx ↦ hgg' x hx.2.1.le
  have hreg : ContDiffOn ℝ 3 (mainSource a g θ) H̄ := by
    refine (hθ'.contDiffOn_mainSource ha hg'C hg's).congr fun x hx ↦ ?_
    simp only [mainSource, weightedVorticity, hgg' x hx]
  obtain ⟨R, -, hR⟩ := mainSource_eq_zero ha g θ
  exact tendsto_functional_comp_smul hV hb hreg (fun y hy ↦ mainSource_coordinateReflection hS hy)
    fun x _ hx ↦ hR x hx

/-! ### Families of sources along a scale -/

/-- **A family of sources along a scale**, the setting of `exists_continuousOn_scaleFunctionals`:
on `[0, T₀]` the scale `c` is continuous and positive, the sources `f(t)` are `C³`, odd in `x₀` on
the closed upper half-plane and vanish there outside the disc of radius `R(t) ≥ 1` with
`c(t)(1 + R(t)) < ν₀`, their derivatives up to order three are continuous in `(x, t)`, and `Φ(t)`
is a rescaled stream of `f(t)` at the scale `c(t)`. -/
structure IsScaleFamily (T₀ ν₀ : ℝ) (c R : ℝ → ℝ) (f Φ : ℝ → ℝ^2 → ℝ) : Prop where
  /-- The scale is continuous. -/
  continuousOn_scale : ContinuousOn c (Icc 0 T₀)
  /-- The scale is positive. -/
  scale_pos : ∀ t ∈ Icc 0 T₀, 0 < c t
  /-- The support radii are at least one. -/
  one_le_radius : ∀ t ∈ Icc 0 T₀, 1 ≤ R t
  /-- The scales are small against the supports. -/
  small : ∀ t ∈ Icc 0 T₀, c t * (1 + R t) < ν₀
  /-- The sources are `C³`. -/
  contDiff : ∀ t ∈ Icc 0 T₀, ContDiff ℝ 3 (f t)
  /-- The sources are odd in `x₀`. -/
  odd : ∀ t ∈ Icc 0 T₀, IsTangentiallyOdd (f t)
  /-- The sources vanish outside the discs of radii `R(t)`. -/
  support : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ^2, 0 ≤ x 1 → R t ≤ ‖x‖ → f t x = 0
  /-- The derivatives up to order three are continuous in space and time. -/
  jets : ∀ j ≤ 3,
    ContinuousOn (fun p : ℝ^2 × ℝ ↦ iteratedFDeriv ℝ j (f p.2) p.1) (univ ×ˢ Icc 0 T₀)
  /-- The streams. -/
  stream : ∀ t ∈ Icc 0 T₀, IsRescaledStream (c t) (f t) (Φ t)

namespace IsScaleFamily

variable {T₀ ν₀ : ℝ} {c R : ℝ → ℝ} {f Φ : ℝ → ℝ^2 → ℝ}

/-- The ratio of the scales tends to one. -/
theorem tendsto_ratio (h : IsScaleFamily T₀ ν₀ c R f Φ) {s : ℝ} (hs : s ∈ Icc 0 T₀) :
    Tendsto (fun t ↦ c t / c s) (𝓝[Icc 0 T₀] s) (𝓝 1) := by
  have := ((h.continuousOn_scale s hs).tendsto).div_const (c s)
  rwa [div_self (h.scale_pos s hs).ne'] at this

/-- **The difference of a source and the dilated source at a fixed time is small in `C³`**: for
`t` near `s`, `f(t) - f(s)(l ·)`, `l = c(t)/c(s)`, has its derivatives up to order three at most
`η` on the closed disc of radius `ρ`. -/
theorem eventually_norm_iteratedFDeriv_sub_le (h : IsScaleFamily T₀ ν₀ c R f Φ) {s : ℝ}
    (hs : s ∈ Icc 0 T₀) (ρ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[Icc 0 T₀] s, ∀ j ≤ 3, ∀ y ∈ closedBall (0 : ℝ^2) ρ,
      ‖iteratedFDeriv ℝ j (fun x ↦ f t x - f s ((c t / c s) • x)) y‖ ≤ η := by
  have hj : ∀ j : Fin 4, ∀ᶠ t in 𝓝[Icc 0 T₀] s, ∀ y ∈ closedBall (0 : ℝ^2) ρ,
      ‖iteratedFDeriv ℝ j (fun x ↦ f t x - f s ((c t / c s) • x)) y‖ ≤ η := by
    intro j
    have hj3 : (j : ℕ) ≤ 3 := Nat.lt_succ_iff.1 j.isLt
    have e1 := Boussinesq.BoundaryBlowup.eventually_norm_sub_le_of_continuousOn (h.jets j hj3) ρ
      hs (half_pos hη)
    have e2 := (h.tendsto_ratio hs).eventually
      (eventually_norm_iteratedFDeriv_comp_smul_sub_le (h.contDiff s hs) hj3 ρ (half_pos hη))
    filter_upwards [e1, e2, self_mem_nhdsWithin] with t h1 h2 ht y hy
    have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj3
    have hft := ((h.contDiff t ht).of_le hj').contDiffAt (x := y)
    have hfs : ContDiffAt ℝ j (fun x ↦ f s ((c t / c s) • x)) y :=
      (((h.contDiff s hs).comp (contDiff_const_smul (c t / c s))).of_le hj').contDiffAt
    rw [fun_iteratedFDeriv_sub_apply hft hfs]
    have h1' := h1 y hy
    have h2' := h2 y hy
    calc ‖iteratedFDeriv ℝ j (f t) y - iteratedFDeriv ℝ j (fun x ↦ f s ((c t / c s) • x)) y‖
        = ‖(iteratedFDeriv ℝ j (f t) y - iteratedFDeriv ℝ j (f s) y) -
            (iteratedFDeriv ℝ j (fun x ↦ f s ((c t / c s) • x)) y -
              iteratedFDeriv ℝ j (f s) y)‖ := by congr 1; abel
      _ ≤ η / 2 + η / 2 := (norm_sub_le _ _).trans (add_le_add h1' h2')
      _ = η := by ring
  filter_upwards [Filter.eventually_all.2 hj] with t ht j hj3 y hy
  exact ht ⟨j, Nat.lt_succ_iff.2 hj3⟩ y hy

/-- The common radius `2ν₀/c(s) + 2R(s) + 4` near the time `s`. -/
def radius (c R : ℝ → ℝ) (ν₀ s : ℝ) : ℝ :=
  2 * ν₀ / c s + 2 * R s + 4

/-- **The supports and scales near a time `s`**: for `t` near `s`, the ratio `l = c(t)/c(s)` lies
in `(1/2, 3/2)`, `c(t)(1 + ρ) < 18 ν₀` for the common radius `ρ`, and `f(t)` and `f(s)(l ·)`
vanish on the closed upper half-plane outside the disc of radius `ρ`. -/
theorem eventually_support (h : IsScaleFamily T₀ ν₀ c R f Φ) {s : ℝ} (hs : s ∈ Icc 0 T₀) :
    ∀ᶠ t in 𝓝[Icc 0 T₀] s, t ∈ Icc 0 T₀ ∧ 1 / 2 < c t / c s ∧ c t / c s < 3 / 2 ∧
      c t * (1 + radius c R ν₀ s) < 18 * ν₀ ∧
      ∀ x : ℝ^2, 0 ≤ x 1 → radius c R ν₀ s ≤ ‖x‖ → f t x = 0 ∧ f s ((c t / c s) • x) = 0 := by
  have hcs := h.scale_pos s hs
  have hRs := h.one_le_radius s hs
  have hsm := h.small s hs
  have hν : 0 < ν₀ := lt_trans (by positivity) hsm
  have hl := (h.tendsto_ratio hs).eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 3 / 2))
  filter_upwards [self_mem_nhdsWithin, hl] with t ht ⟨hl1, hl2⟩
  have hct := h.scale_pos t ht
  have hRt := h.small t ht
  have hct' : c t = c t / c s * c s := by field_simp
  refine ⟨ht, hl1, hl2, ?_, fun x hx hxρ ↦ ⟨?_, ?_⟩⟩
  · have hρ : c t * radius c R ν₀ s = 2 * ν₀ * (c t / c s) + 2 * (c t / c s) * (c s * R s) +
        4 * (c t / c s) * c s := by
      unfold radius
      field_simp
    have h1 : c s * R s < ν₀ := by nlinarith
    have h2 : c s < ν₀ := by nlinarith
    have h3 : c t < 3 / 2 * ν₀ := by nlinarith
    nlinarith [mul_pos hcs (by linarith : (0 : ℝ) < R s)]
  · refine h.support t ht x hx ?_
    have hR : R t < ν₀ / c t := by
      rw [lt_div_iff₀ hct]
      nlinarith
    have hRt' : ν₀ / c t < 2 * ν₀ / c s := by
      have hc2 : c s < 2 * c t := by
        have := (lt_div_iff₀ hcs).1 hl1
        linarith
      rw [div_lt_div_iff₀ hct hcs]
      nlinarith [mul_lt_mul_of_pos_left hc2 hν]
    have : 2 * ν₀ / c s ≤ radius c R ν₀ s := by
      unfold radius
      linarith
    linarith
  · have hlx : 0 ≤ ((c t / c s) • x) 1 := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) hx
    refine h.support s hs _ hlx ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have : 2 * R s + 4 ≤ radius c R ν₀ s := by
      unfold radius
      have : 0 ≤ 2 * ν₀ / c s := by positivity
      linarith
    nlinarith

end IsScaleFamily

/-! ### The strain -/

/-- **The strain is continuous along a family of sources**: `t ↦ u_x(Φ(t))(0)` is continuous on
`[0, T₀]`, given the estimate `hst` of the strain of a stream by the gradient of its source.
The strain of the strain mode of the split is such a strain. Proof: near a time `s` the
dilation of `Φ(s)` by `l = c(t)/c(s)` is a stream at the scale `c(t)` with the same strain, so
the difference of the strains is the strain of the stream of `f(t) - f(s)(l ·)`, which is small
in `C¹` on a common disc. -/
theorem IsScaleFamily.continuousOn_rescaledStrain {νs Ks ν₀ : ℝ}
    (hst : ∀ ⦃c S ρ η : ℝ⦄ ⦃d Ψ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S d Ψ →
      c * (1 + S) < νs → 1 ≤ ρ → 0 ≤ η → ContDiff ℝ 1 d →
      (∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → d x = 0) →
      (∀ y ∈ closedBall (0 : ℝ^2) ρ, ‖fderiv ℝ d y‖ ≤ η) →
      |rescaledStrain c Ψ| ≤ Ks * ((1 + ρ ^ (13 / 4 : ℝ)) * η))
    (hKs : 0 ≤ Ks) (hν : 18 * ν₀ ≤ νs) {T₀ : ℝ} {c R : ℝ → ℝ} {f Φ : ℝ → ℝ^2 → ℝ}
    (h : IsScaleFamily T₀ ν₀ c R f Φ) :
    ContinuousOn (fun t ↦ rescaledStrain (c t) (Φ t)) (Icc 0 T₀) := by
  intro s hs
  have hcs := h.scale_pos s hs
  have hRs := h.one_le_radius s hs
  set ρ := IsScaleFamily.radius c R ν₀ s with hρdef
  have hρ1 : 1 ≤ ρ := by
    have : 0 < 2 * ν₀ / c s := div_pos (by linarith [(lt_trans (by positivity) (h.small s hs) :
      (0 : ℝ) < ν₀)]) hcs
    rw [hρdef]; unfold IsScaleFamily.radius; linarith
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set κ := Ks * (1 + ρ ^ (13 / 4 : ℝ)) + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  -- for `t` near `s`: a common disc for the supports, and `f(t) - f(s)(l ·)` small in `C³`
  filter_upwards [h.eventually_support hs,
    h.eventually_norm_iteratedFDeriv_sub_le hs ρ (div_pos hε (mul_pos two_pos hκ0))]
    with t hev hbd
  obtain ⟨ht, hl1, -, hcρ, hsupp⟩ := hev
  set l := c t / c s with hl
  have hl0 : 0 < l := by linarith
  have hct := h.scale_pos t ht
  have hcl : c s * l = c t := by rw [hl]; field_simp
  -- the dilation of `Φ(s)` is a stream of the dilated source at the scale `c(t)`
  have hΦl : IsRescaledStream (c t) (fun x ↦ f s (l • x)) (fun x ↦ 1 / l ^ 2 * Φ s (l • x)) := by
    have := (h.stream s hs).const_mul_comp_smul 1 hcs hl0 hcl
    simpa only [one_mul] using this
  have hd : IsRescaledStream (c t) (fun x ↦ f t x - f s (l • x))
      (fun x ↦ Φ t x - 1 / l ^ 2 * Φ s (l • x)) := (h.stream t ht).sub hΦl
  have hfsl : ContDiff ℝ 3 (fun x ↦ f s (l • x)) :=
    (h.contDiff s hs).comp (contDiff_const_smul l)
  have hdC : ContDiff ℝ 3 (fun x ↦ f t x - f s (l • x)) := (h.contDiff t ht).sub hfsl
  have hodd : IsTangentiallyOdd (fun x ↦ f t x - f s (l • x)) := by
    have h1 : IsTangentiallyOdd (fun x ↦ 1 * f s (l • x)) :=
      IsTangentiallyOdd.const_mul_comp_smul (h.odd s hs) 1 hl0
    simp only [one_mul] at h1
    exact isTangentiallyOdd_sub (h.odd t ht) h1
  have hS : IsSupportedRescaledStream (c t) ρ (fun x ↦ f t x - f s (l • x))
      (fun x ↦ Φ t x - 1 / l ^ 2 * Φ s (l • x)) :=
    ⟨hct, hρ1, hd, hdC.continuous, hodd, fun x hx hxρ ↦ by
      simp only [(hsupp x hx hxρ).1, (hsupp x hx hxρ).2, sub_self]⟩
  -- the strain of the stream of the difference is small
  have hbound := hst hS (hcρ.trans_le hν) hρ1 (div_pos hε (mul_pos two_pos hκ0)).le
    (hdC.of_le (by norm_num)) (fun x hx hxρ ↦ hS.support x hx hxρ.le) fun y hy ↦ by
      rw [← norm_iteratedFDeriv_one]
      exact hbd 1 (by norm_num) y hy
  -- the strain is linear in the stream and invariant under the dilation
  have hstrain : rescaledStrain (c t) (Φ t) - rescaledStrain (c s) (Φ s) =
      rescaledStrain (c t) (fun x ↦ Φ t x - 1 / l ^ 2 * Φ s (l • x)) := by
    rw [rescaledStrain_sub (h.stream t ht) hΦl, ← hcl,
      rescaledStrain_mul_comp_smul hl0.ne' (c s)
        ((h.stream s hs).contDiff.differentiable (by norm_num))]
  rw [Real.dist_eq, hstrain]
  refine hbound.trans_lt ?_
  have hρ0 : 0 ≤ ρ ^ (13 / 4 : ℝ) := by positivity
  calc Ks * ((1 + ρ ^ (13 / 4 : ℝ)) * (ε / (2 * κ)))
      = (Ks * (1 + ρ ^ (13 / 4 : ℝ))) / κ * (ε / 2) := by field_simp
    _ ≤ 1 * (ε / 2) := by
        gcongr
        rw [div_le_one hκ0, hκ]
        linarith
    _ < ε := by linarith

/-! ### The velocity functionals -/

/-- The velocity functionals of the main source of a combination of three sources and a
remainder with their streams. -/
private theorem functional_mainSource_combination (A : VelocityApproximation) (i : Fin A.rank)
    {c : ℝ} (hc : 0 < c) {X₀ X₁ X₂ q Y₀ Y₁ Y₂ Ψ : ℝ^2 → ℝ} (u v : ℝ) (h₀ : ContDiff ℝ 2 Y₀)
    (h₁ : ContDiff ℝ 2 Y₁) (h₂ : ContDiff ℝ 2 Y₂) (hΨ : ContDiff ℝ 2 Ψ) :
    A.functional i (mainSource c (fun x ↦ X₀ x + u * X₁ x + v * X₂ x + q x)
        (fun x ↦ Y₀ x + u * Y₁ x + v * Y₂ x + Ψ x)) =
      A.functional i (mainSource c X₀ Y₀) + u * A.functional i (mainSource c X₁ Y₁) +
        v * A.functional i (mainSource c X₂ Y₂) + A.functional i (mainSource c q Ψ) := by
  have e1 : (fun x ↦ X₀ x + u * X₁ x + v * X₂ x + q x) = X₀ + u • X₁ + v • X₂ + q := by
    funext x
    simp
  have e2 : (fun x ↦ Y₀ x + u * Y₁ x + v * Y₂ x + Ψ x) = Y₀ + u • Y₁ + v • Y₂ + Ψ := by
    funext x
    simp
  have hu : ContDiff ℝ 2 (u • Y₁) := contDiff_const.smul h₁
  have hv : ContDiff ℝ 2 (v • Y₂) := contDiff_const.smul h₂
  rw [e1, e2, mainSource_add (φ₁ := Y₀ + u • Y₁ + v • Y₂) (φ₂ := Ψ) hc ((h₀.add hu).add hv) hΨ,
    mainSource_add (φ₁ := Y₀ + u • Y₁) (φ₂ := v • Y₂) hc (h₀.add hu) hv,
    mainSource_add (φ₁ := Y₀) (φ₂ := u • Y₁) hc h₀ hu, mainSource_const_smul,
    mainSource_const_smul, map_add, map_add, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]

/-- **The velocity functionals of the main source of a dilated source**: by the covariance
`mainSource_mul_comp_smul`, `aᵢ(Ω(a l, g(l ·), l⁻² θ(l ·))) = aᵢ(Ω(a, g, θ)(l ·)) +
K (l² aᵢ(-Δκ) - aᵢ((-Δκ)(l ·)))` with `K = ∂_xy Z₂,₄(a, θ)(0)`. -/
private theorem functional_mainSource_mul_comp_smul (A : VelocityApproximation)
    (i : Fin A.rank) {l : ℝ} (hl : l ≠ 0) (a : ℝ) (g θ : ℝ^2 → ℝ) :
    A.functional i (mainSource (a * l) (fun x ↦ g (l • x)) (fun x ↦ 1 / l ^ 2 * θ (l • x))) =
      A.functional i (fun x ↦ mainSource a g θ (l • x)) +
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource a 4 θ))) 0 *
          (l ^ 2 * A.functional i (fun x ↦ -laplacian correctionProfile x) -
            A.functional i (fun x ↦ -laplacian correctionProfile (l • x))) := by
  have h : mainSource (a * l) (fun x ↦ g (l • x)) (fun x ↦ 1 / l ^ 2 * θ (l • x)) =
      (fun x ↦ mainSource a g θ (l • x)) +
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource a 4 θ))) 0 •
          ((l ^ 2) • (fun x ↦ -laplacian correctionProfile x) -
            fun x ↦ -laplacian correctionProfile (l • x)) := by
    funext x
    rw [mainSource_mul_comp_smul hl]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [h, map_add, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]

/-- The first two jets at the origin of `g - u h₁(l ·) - v h₂(l ·)`. -/
private theorem jets_sub_dilations {g h₁ h₂ : ℝ^2 → ℝ} (hg : ContDiff ℝ 2 g)
    (hh₁ : ContDiff ℝ 2 h₁) (hh₂ : ContDiff ℝ 2 h₂) (l u v : ℝ) :
    (∂[0] (fun x ↦ g x - u * h₁ (l • x) - v * h₂ (l • x))) 0 =
        (∂[0] g) 0 - u * l * (∂[0] h₁) 0 - v * l * (∂[0] h₂) 0 ∧
      (∂[0] (fun y ↦ (∂[1] (fun x ↦ g x - u * h₁ (l • x) - v * h₂ (l • x))) y)) 0 =
        (∂[0] (fun y ↦ (∂[1] g) y)) 0 - u * l ^ 2 * (∂[0] (fun y ↦ (∂[1] h₁) y)) 0 -
          v * l ^ 2 * (∂[0] (fun y ↦ (∂[1] h₂) y)) 0 := by
  have hd : ∀ (f : ℝ^2 → ℝ), ContDiff ℝ 2 f → ∀ y, DifferentiableAt ℝ f y :=
    fun f hf y ↦ (hf.differentiable (by norm_num)) y
  have hl₁ : ContDiff ℝ 2 (fun x ↦ h₁ (l • x)) := hh₁.comp (contDiff_const_smul l)
  have hl₂ : ContDiff ℝ 2 (fun x ↦ h₂ (l • x)) := hh₂.comp (contDiff_const_smul l)
  have hlin : ∀ (k : Fin 2) (y : ℝ^2),
      (∂[k] (fun x ↦ g x - u * h₁ (l • x) - v * h₂ (l • x))) y =
        (∂[k] g) y - u * (l * (∂[k] h₁) (l • y)) - v * (l * (∂[k] h₂) (l • y)) := by
    intro k y
    rw [partialDeriv_sub (f := fun x ↦ g x - u * h₁ (l • x)) (g := fun x ↦ v * h₂ (l • x))
        ((hd g hg y).sub ((hd _ hl₁ y).const_mul u)) ((hd _ hl₂ y).const_mul v),
      partialDeriv_sub (f := g) (g := fun x ↦ u * h₁ (l • x)) (hd g hg y)
        ((hd _ hl₁ y).const_mul u)]
    have e1 := partialDeriv_const_smul (i := k) (f := fun x ↦ h₁ (l • x)) (x := y) u
    have e2 := partialDeriv_const_smul (i := k) (f := fun x ↦ h₂ (l • x)) (x := y) v
    simp only [smul_eq_mul] at e1 e2
    rw [e1, e2, partialDeriv_comp_smul, partialDeriv_comp_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨by rw [hlin 0 0, smul_zero]; ring, ?_⟩
  have hfun : (fun y ↦ (∂[1] (fun x ↦ g x - u * h₁ (l • x) - v * h₂ (l • x))) y) =
      fun y ↦ (∂[1] g) y - (u * l) * (∂[1] h₁) (l • y) - (v * l) * (∂[1] h₂) (l • y) := by
    funext y
    rw [hlin 1 y]
    ring
  have hg1 : ContDiff ℝ 1 (∂[1] g) := hg.partialDeriv 1
  have h11 : ContDiff ℝ 1 (fun y ↦ (∂[1] h₁) (l • y)) :=
    (hh₁.partialDeriv 1 : ContDiff ℝ 1 _).comp (contDiff_const_smul l)
  have h21 : ContDiff ℝ 1 (fun y ↦ (∂[1] h₂) (l • y)) :=
    (hh₂.partialDeriv 1 : ContDiff ℝ 1 _).comp (contDiff_const_smul l)
  have hd1 : ∀ (f : ℝ^2 → ℝ), ContDiff ℝ 1 f → DifferentiableAt ℝ f 0 :=
    fun f hf ↦ (hf.differentiable (by norm_num)) 0
  rw [hfun, partialDeriv_sub (f := fun y ↦ (∂[1] g) y - (u * l) * (∂[1] h₁) (l • y))
      (g := fun y ↦ (v * l) * (∂[1] h₂) (l • y))
      ((hd1 _ hg1).sub ((hd1 _ h11).const_mul _)) ((hd1 _ h21).const_mul _),
    partialDeriv_sub (f := fun y ↦ (∂[1] g) y) (g := fun y ↦ (u * l) * (∂[1] h₁) (l • y))
      (hd1 _ hg1) ((hd1 _ h11).const_mul _)]
  have e1 := partialDeriv_const_smul (i := 0) (f := fun y ↦ (∂[1] h₁) (l • y)) (x := 0) (u * l)
  have e2 := partialDeriv_const_smul (i := 0) (f := fun y ↦ (∂[1] h₂) (l • y)) (x := 0) (v * l)
  simp only [smul_eq_mul] at e1 e2
  rw [e1, e2, partialDeriv_comp_smul 0 (fun z ↦ (∂[1] h₁) z), partialDeriv_comp_smul 0
    (fun z ↦ (∂[1] h₂) z), smul_zero, smul_eq_mul, smul_eq_mul]
  ring

/-- The derivatives up to order three of the dilations of a `C³` function near the identity are
bounded on a closed ball, uniformly in the dilation. -/
private theorem exists_eventually_norm_iteratedFDeriv_comp_smul_le {h : ℝ^2 → ℝ}
    (hh : ContDiff ℝ 3 h) (ρ : ℝ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ l in 𝓝 (1 : ℝ), ∀ j ≤ 3, ∀ y ∈ closedBall (0 : ℝ^2) ρ,
      ‖iteratedFDeriv ℝ j (fun x ↦ h (l • x)) y‖ ≤ Q := by
  obtain ⟨Q, hQ0, hQ⟩ := exists_norm_iteratedFDeriv_le_of_contDiff hh ρ
  refine ⟨Q + 1, by linarith, ?_⟩
  have hj : ∀ j : Fin 4, ∀ᶠ l in 𝓝 (1 : ℝ), ∀ y ∈ closedBall (0 : ℝ^2) ρ,
      ‖iteratedFDeriv ℝ j (fun x ↦ h (l • x)) y - iteratedFDeriv ℝ j h y‖ ≤ 1 := fun j ↦
    eventually_norm_iteratedFDeriv_comp_smul_sub_le hh (Nat.lt_succ_iff.1 j.isLt) ρ one_pos
  filter_upwards [Filter.eventually_all.2 hj] with l hl j hj3 y hy
  have h1 := hl ⟨j, Nat.lt_succ_iff.2 hj3⟩ y hy
  have h2 := hQ j hj3 y hy
  calc ‖iteratedFDeriv ℝ j (fun x ↦ h (l • x)) y‖
      = ‖(iteratedFDeriv ℝ j (fun x ↦ h (l • x)) y - iteratedFDeriv ℝ j h y) +
          iteratedFDeriv ℝ j h y‖ := by rw [sub_add_cancel]
    _ ≤ 1 + Q := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = Q + 1 := by ring

/-! ### The remainder of the defect -/

/-- The defect `f(t) - f(s)(l ·)`, `l = c(t)/c(s)`, of a source against the dilated source at the
time `s`. -/
private def scaleDefect (c : ℝ → ℝ) (f : ℝ → ℝ^2 → ℝ) (s t : ℝ) (x : ℝ^2) : ℝ :=
  f t x - f s ((c t / c s) • x)

/-- The jet `∂ₓ(0)` of the defect. -/
private def scaleDefectJetX (c : ℝ → ℝ) (f : ℝ → ℝ^2 → ℝ) (s t : ℝ) : ℝ :=
  (∂[0] (scaleDefect c f s t)) 0

/-- The jet `∂ₓ∂ᵧ(0)` of the defect. -/
private def scaleDefectJetXY (c : ℝ → ℝ) (f : ℝ → ℝ^2 → ℝ) (s t : ℝ) : ℝ :=
  (∂[0] (fun y ↦ (∂[1] (scaleDefect c f s t)) y)) 0

/-- The defect without its jets: `d - (∂ₓd(0)/l) (x χ)(l ·) - (∂ₓ∂ᵧd(0)/l²) (x y χ)(l ·)`. -/
private def scaleRemainder (c : ℝ → ℝ) (f : ℝ → ℝ^2 → ℝ) (s t : ℝ) (x : ℝ^2) : ℝ :=
  scaleDefect c f s t x -
    scaleDefectJetX c f s t / (c t / c s) * linearJetCorrector ((c t / c s) • x) -
    scaleDefectJetXY c f s t / (c t / c s) ^ 2 * mixedJetCorrector ((c t / c s) • x)

/-- The stream of the remainder: the stream at the time `t` minus the dilations of the streams at
the time `s` of the source and of the correctors with the jets of the defect. -/
private def scaleRemainderStream (c : ℝ → ℝ) (f Φ : ℝ → ℝ^2 → ℝ) (Θ₁ Θ₂ : ℝ^2 → ℝ) (s t : ℝ)
    (x : ℝ^2) : ℝ :=
  Φ t x - (1 / (c t / c s) ^ 2 * Φ s ((c t / c s) • x) +
    scaleDefectJetX c f s t / (c t / c s) * (1 / (c t / c s) ^ 2 * Θ₁ ((c t / c s) • x)) +
    scaleDefectJetXY c f s t / (c t / c s) ^ 2 * (1 / (c t / c s) ^ 2 * Θ₂ ((c t / c s) • x)))

/-- The remainder has no jets `∂ₓ(0)`, `∂ₓ∂ᵧ(0)`. -/
private theorem scaleRemainder_jets {c : ℝ → ℝ} {f : ℝ → ℝ^2 → ℝ} {s t : ℝ}
    (hd : ContDiff ℝ 2 (scaleDefect c f s t)) (hl : c t / c s ≠ 0) :
    (∂[0] (scaleRemainder c f s t)) 0 = 0 ∧
      (∂[0] (fun y ↦ (∂[1] (scaleRemainder c f s t)) y)) 0 = 0 := by
  have hL1 : ContDiff ℝ 2 linearJetCorrector := contDiff_linearJetCorrector
  have hL2 : ContDiff ℝ 2 mixedJetCorrector := contDiff_mixedJetCorrector
  obtain ⟨h0, h1⟩ := jets_sub_dilations hd hL1 hL2 (c t / c s)
    (scaleDefectJetX c f s t / (c t / c s)) (scaleDefectJetXY c f s t / (c t / c s) ^ 2)
  have e : scaleRemainder c f s t = fun x ↦ scaleDefect c f s t x -
      scaleDefectJetX c f s t / (c t / c s) * linearJetCorrector ((c t / c s) • x) -
      scaleDefectJetXY c f s t / (c t / c s) ^ 2 * mixedJetCorrector ((c t / c s) • x) := rfl
  have eX : scaleDefectJetX c f s t = (∂[0] (scaleDefect c f s t)) 0 := rfl
  have eXY : scaleDefectJetXY c f s t = (∂[0] (fun y ↦ (∂[1] (scaleDefect c f s t)) y)) 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [e, h0, linearJetCorrector_jets.1, mixedJetCorrector_jets.1, div_mul_cancel₀ _ hl, eX]
    ring
  · rw [e, h1, linearJetCorrector_jets.2, mixedJetCorrector_jets.2,
      div_mul_cancel₀ _ (pow_ne_zero 2 hl), eXY]
    ring

/-- The derivatives of the remainder are bounded by those of the defect, its jets and the
derivatives of the dilated correctors. -/
private theorem norm_iteratedFDeriv_scaleRemainder_le {c : ℝ → ℝ} {f : ℝ → ℝ^2 → ℝ}
    {s t η Q₁ Q₂ : ℝ} {j : ℕ} {y : ℝ^2} (hd : ContDiff ℝ 3 (scaleDefect c f s t)) (hj : j ≤ 3)
    (hl : 1 / 2 < c t / c s) (hdη : ‖iteratedFDeriv ℝ j (scaleDefect c f s t) y‖ ≤ η)
    (hα : |scaleDefectJetX c f s t| ≤ η) (hβ : |scaleDefectJetXY c f s t| ≤ η)
    (h₁ : ‖iteratedFDeriv ℝ j (fun x ↦ linearJetCorrector ((c t / c s) • x)) y‖ ≤ Q₁)
    (h₂ : ‖iteratedFDeriv ℝ j (fun x ↦ mixedJetCorrector ((c t / c s) • x)) y‖ ≤ Q₂) :
    ‖iteratedFDeriv ℝ j (scaleRemainder c f s t) y‖ ≤ η * (1 + 2 * Q₁ + 4 * Q₂) := by
  set l := c t / c s with hl'
  set u := scaleDefectJetX c f s t / l with hu'
  set v := scaleDefectJetXY c f s t / l ^ 2 with hv'
  have hl0 : 0 < l := by linarith
  have hj' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have hL1 : ContDiff ℝ 3 linearJetCorrector := contDiff_linearJetCorrector
  have hL2 : ContDiff ℝ 3 mixedJetCorrector := contDiff_mixedJetCorrector
  have hl₁ : ContDiff ℝ 3 (fun x ↦ linearJetCorrector (l • x)) := hL1.comp (contDiff_const_smul l)
  have hl₂ : ContDiff ℝ 3 (fun x ↦ mixedJetCorrector (l • x)) := hL2.comp (contDiff_const_smul l)
  have hu : ContDiff ℝ 3 (fun x ↦ u * linearJetCorrector (l • x)) := contDiff_const.mul hl₁
  have hv : ContDiff ℝ 3 (fun x ↦ v * mixedJetCorrector (l • x)) := contDiff_const.mul hl₂
  have e0 : scaleRemainder c f s t =
      fun x ↦ scaleDefect c f s t x - u * linearJetCorrector (l • x) -
        v * mixedJetCorrector (l • x) := rfl
  have e : iteratedFDeriv ℝ j (scaleRemainder c f s t) y =
      iteratedFDeriv ℝ j (scaleDefect c f s t) y
      - u • iteratedFDeriv ℝ j (fun x ↦ linearJetCorrector (l • x)) y
      - v • iteratedFDeriv ℝ j (fun x ↦ mixedJetCorrector (l • x)) y := by
    rw [e0, fun_iteratedFDeriv_sub_apply ((hd.sub hu).of_le hj').contDiffAt
        (hv.of_le hj').contDiffAt,
      fun_iteratedFDeriv_sub_apply (hd.of_le hj').contDiffAt (hu.of_le hj').contDiffAt]
    have e1 := iteratedFDeriv_const_smul_apply' (a := u)
      (f := fun x ↦ linearJetCorrector (l • x)) (x := y) (hl₁.of_le hj').contDiffAt
    have e2 := iteratedFDeriv_const_smul_apply' (a := v)
      (f := fun x ↦ mixedJetCorrector (l • x)) (x := y) (hl₂.of_le hj').contDiffAt
    simp only [smul_eq_mul] at e1 e2
    rw [e1, e2]
  have hinv : 1 / l < 2 := by rw [div_lt_iff₀ hl0]; linarith
  have hinv2 : 1 / l ^ 2 < 4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hη : 0 ≤ η := (abs_nonneg _).trans hα
  have hαl : |u| ≤ 2 * η := by
    rw [hu', abs_div, abs_of_pos hl0, div_eq_mul_one_div]
    nlinarith [abs_nonneg (scaleDefectJetX c f s t)]
  have hβl : |v| ≤ 4 * η := by
    rw [hv', abs_div, abs_of_pos (by positivity : 0 < l ^ 2), div_eq_mul_one_div]
    nlinarith [abs_nonneg (scaleDefectJetXY c f s t)]
  have hQ₁ : 0 ≤ Q₁ := (norm_nonneg _).trans h₁
  have hQ₂ : 0 ≤ Q₂ := (norm_nonneg _).trans h₂
  rw [e]
  calc ‖iteratedFDeriv ℝ j (scaleDefect c f s t) y -
        u • iteratedFDeriv ℝ j (fun x ↦ linearJetCorrector (l • x)) y -
        v • iteratedFDeriv ℝ j (fun x ↦ mixedJetCorrector (l • x)) y‖
      ≤ η + 2 * η * Q₁ + 4 * η * Q₂ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add hdη ?_)) ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hαl h₁ (norm_nonneg _) (by positivity)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hβl h₂ (norm_nonneg _) (by positivity)
    _ = η * (1 + 2 * Q₁ + 4 * Q₂) := by ring

/-- The stream of the remainder is a rescaled stream of the remainder. -/
private theorem isRescaledStream_scaleRemainder {c : ℝ → ℝ} {f Φ : ℝ → ℝ^2 → ℝ}
    {Θ₁ Θ₂ : ℝ^2 → ℝ} {s t : ℝ} (ht : IsRescaledStream (c t) (f t) (Φ t))
    (hΦ : IsRescaledStream (c t) (fun x ↦ f s ((c t / c s) • x))
      (fun x ↦ 1 / (c t / c s) ^ 2 * Φ s ((c t / c s) • x)))
    (hΘ₁ : IsRescaledStream (c t) (fun x ↦ linearJetCorrector ((c t / c s) • x))
      (fun x ↦ 1 / (c t / c s) ^ 2 * Θ₁ ((c t / c s) • x)))
    (hΘ₂ : IsRescaledStream (c t) (fun x ↦ mixedJetCorrector ((c t / c s) • x))
      (fun x ↦ 1 / (c t / c s) ^ 2 * Θ₂ ((c t / c s) • x))) :
    IsRescaledStream (c t) (scaleRemainder c f s t) (scaleRemainderStream c f Φ Θ₁ Θ₂ s t) := by
  have h1 := ht.sub ((hΦ.add (hΘ₁.const_smul (scaleDefectJetX c f s t / (c t / c s)))).add
    (hΘ₂.const_smul (scaleDefectJetXY c f s t / (c t / c s) ^ 2)))
  have e1 : scaleRemainder c f s t = f t - ((fun x ↦ f s ((c t / c s) • x)) +
      (scaleDefectJetX c f s t / (c t / c s)) • (fun x ↦ linearJetCorrector ((c t / c s) • x)) +
      (scaleDefectJetXY c f s t / (c t / c s) ^ 2) •
        (fun x ↦ mixedJetCorrector ((c t / c s) • x))) := by
    funext x
    simp only [scaleRemainder, scaleDefect, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have e2 : scaleRemainderStream c f Φ Θ₁ Θ₂ s t = Φ t -
      ((fun x ↦ 1 / (c t / c s) ^ 2 * Φ s ((c t / c s) • x)) +
        (scaleDefectJetX c f s t / (c t / c s)) •
          (fun x ↦ 1 / (c t / c s) ^ 2 * Θ₁ ((c t / c s) • x)) +
        (scaleDefectJetXY c f s t / (c t / c s) ^ 2) •
          (fun x ↦ 1 / (c t / c s) ^ 2 * Θ₂ ((c t / c s) • x))) := by
    funext x
    simp only [scaleRemainderStream, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [e1, e2]
  exact h1

/-- **The decomposition of the velocity functionals**: the functional of the main source at the
time `t` is the sum of the functionals of the dilations of the main sources at the time `s` of the
source and of the correctors, weighted by the jets of the defect, of the terms of the profile
`κ`, and of the main source of the remainder. -/
private theorem functional_mainSource_eq (A : VelocityApproximation) (i : Fin A.rank)
    {c : ℝ → ℝ} {f Φ : ℝ → ℝ^2 → ℝ} {Θ₁ Θ₂ : ℝ^2 → ℝ} {s t : ℝ} (hcs : 0 < c s)
    (hct : 0 < c t) (hΦ : IsRescaledStream (c t) (fun x ↦ f s ((c t / c s) • x))
      (fun x ↦ 1 / (c t / c s) ^ 2 * Φ s ((c t / c s) • x)))
    (hΘ₁ : IsRescaledStream (c t) (fun x ↦ linearJetCorrector ((c t / c s) • x))
      (fun x ↦ 1 / (c t / c s) ^ 2 * Θ₁ ((c t / c s) • x)))
    (hΘ₂ : IsRescaledStream (c t) (fun x ↦ mixedJetCorrector ((c t / c s) • x))
      (fun x ↦ 1 / (c t / c s) ^ 2 * Θ₂ ((c t / c s) • x)))
    (hrem : IsRescaledStream (c t) (scaleRemainder c f s t)
      (scaleRemainderStream c f Φ Θ₁ Θ₂ s t)) :
    A.functional i (mainSource (c t) (f t) (Φ t)) =
      (A.functional i (fun x ↦ mainSource (c s) (f s) (Φ s) ((c t / c s) • x)) +
          (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource (c s) 4 (Φ s)))) 0 *
            ((c t / c s) ^ 2 * A.functional i (fun x ↦ -laplacian correctionProfile x) -
              A.functional i (fun x ↦ -laplacian correctionProfile ((c t / c s) • x)))) +
        scaleDefectJetX c f s t / (c t / c s) *
          (A.functional i (fun x ↦ mainSource (c s) linearJetCorrector Θ₁ ((c t / c s) • x)) +
            (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource (c s) 4 Θ₁))) 0 *
              ((c t / c s) ^ 2 * A.functional i (fun x ↦ -laplacian correctionProfile x) -
                A.functional i (fun x ↦ -laplacian correctionProfile ((c t / c s) • x)))) +
        scaleDefectJetXY c f s t / (c t / c s) ^ 2 *
          (A.functional i (fun x ↦ mainSource (c s) mixedJetCorrector Θ₂ ((c t / c s) • x)) +
            (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource (c s) 4 Θ₂))) 0 *
              ((c t / c s) ^ 2 * A.functional i (fun x ↦ -laplacian correctionProfile x) -
                A.functional i (fun x ↦ -laplacian correctionProfile ((c t / c s) • x)))) +
        A.functional i (mainSource (c t) (scaleRemainder c f s t)
          (scaleRemainderStream c f Φ Θ₁ Θ₂ s t)) := by
  have hl0 : c t / c s ≠ 0 := (div_pos hct hcs).ne'
  have hcl : c s * (c t / c s) = c t := by field_simp
  have hfe : f t = fun x ↦ f s ((c t / c s) • x) +
      scaleDefectJetX c f s t / (c t / c s) * linearJetCorrector ((c t / c s) • x) +
      scaleDefectJetXY c f s t / (c t / c s) ^ 2 * mixedJetCorrector ((c t / c s) • x) +
      scaleRemainder c f s t x := by
    funext x
    simp only [scaleRemainder, scaleDefect]
    ring
  have hΦe : Φ t = fun x ↦ 1 / (c t / c s) ^ 2 * Φ s ((c t / c s) • x) +
      scaleDefectJetX c f s t / (c t / c s) * (1 / (c t / c s) ^ 2 * Θ₁ ((c t / c s) • x)) +
      scaleDefectJetXY c f s t / (c t / c s) ^ 2 * (1 / (c t / c s) ^ 2 * Θ₂ ((c t / c s) • x)) +
      scaleRemainderStream c f Φ Θ₁ Θ₂ s t x := by
    funext x
    simp only [scaleRemainderStream]
    ring
  have e₀ := functional_mainSource_mul_comp_smul A i hl0 (c s) (f s) (Φ s)
  have e₁ := functional_mainSource_mul_comp_smul A i hl0 (c s) linearJetCorrector Θ₁
  have e₂ := functional_mainSource_mul_comp_smul A i hl0 (c s) mixedJetCorrector Θ₂
  rw [hcl] at e₀ e₁ e₂
  rw [hfe, hΦe, functional_mainSource_combination A i hct _ _ hΦ.contDiff hΘ₁.contDiff
    hΘ₂.contDiff hrem.contDiff, e₀, e₁, e₂]

/-- **The velocity functionals of the main sources are continuous along a family of sources**,
under `VelocityCertificates A b` with nonnegative budgets. -/
theorem IsScaleFamily.continuousOn_functional {νm Km ν₀ : ℝ}
    (hm : ∀ {A : VelocityApproximation} {b : VelocityBudget A},
      VelocityCertificates A b → ∀ ⦃c S ρ η : ℝ⦄ ⦃q Ψ : ℝ^2 → ℝ⦄,
      IsSupportedRescaledStream c S q Ψ → c * (1 + S) < νm → 1 ≤ ρ → 0 ≤ η →
      ContDiff ℝ 3 q → (∂[0] q) 0 = 0 → (∂[0] (fun y ↦ (∂[1] q) y)) 0 = 0 →
      (∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → q x = 0) →
      (∀ j ≤ 3, ∀ y ∈ closedBall (0 : ℝ^2) ρ, ‖iteratedFDeriv ℝ j q y‖ ≤ η) →
      ∀ i, |A.functional i (mainSource c q Ψ)| ≤
        max (b.functional i) 0 * Km * ((32 + 2 * ρ ^ (1 / 4 : ℝ) * (1 + ρ)) * η))
    (hKm : 0 ≤ Km) (hν : 18 * ν₀ ≤ νm) (hν8 : ν₀ ≤ 1 / 8) {A : VelocityApproximation}
    {b : VelocityBudget A} (hV : VelocityCertificates A b) (hb : ∀ i, 0 ≤ b.functional i)
    {T₀ : ℝ} {c R : ℝ → ℝ} {f Φ : ℝ → ℝ^2 → ℝ} (h : IsScaleFamily T₀ ν₀ c R f Φ)
    (i : Fin A.rank) :
    ContinuousOn (fun t ↦ A.functional i (mainSource (c t) (f t) (Φ t))) (Icc 0 T₀) := by
  intro s hs
  have hcs := h.scale_pos s hs
  have hRs := h.one_le_radius s hs
  have hsm := h.small s hs
  have hν0 : 0 < ν₀ := lt_trans (by positivity) hsm
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = IsScaleFamily.radius c R ν₀ s := ⟨_, rfl⟩
  have hρ4 : 4 ≤ ρ := by
    have : 0 < 2 * ν₀ / c s := by positivity
    rw [hρdef]; unfold IsScaleFamily.radius; linarith
  have hρ1 : 1 ≤ ρ := by linarith
  -- the correctors and their streams at the scale `c s`
  have hca : c s * 2 < 1 / 2 := by nlinarith
  have hL1 : ContDiff ℝ 3 linearJetCorrector := contDiff_linearJetCorrector
  have hL2 : ContDiff ℝ 3 mixedJetCorrector := contDiff_mixedJetCorrector
  obtain ⟨Θ₁, hΘ₁⟩ := exists_isRescaledStream_of_mul_lt hcs (hL1.of_le (by norm_num)).contDiffOn
    isTangentiallyOdd_linearJetCorrector hca fun x _ hx ↦ linearJetCorrector_eq_zero hx
  obtain ⟨Θ₂, hΘ₂⟩ := exists_isRescaledStream_of_mul_lt hcs (hL2.of_le (by norm_num)).contDiffOn
    isTangentiallyOdd_mixedJetCorrector hca fun x _ hx ↦ mixedJetCorrector_eq_zero hx
  have hS₀ : IsSupportedRescaledStream (c s) (R s) (f s) (Φ s) :=
    ⟨hcs, hRs, h.stream s hs, (h.contDiff s hs).continuous, h.odd s hs, h.support s hs⟩
  have hS₁ : IsSupportedRescaledStream (c s) 2 linearJetCorrector Θ₁ :=
    ⟨hcs, by norm_num, hΘ₁, hL1.continuous, isTangentiallyOdd_linearJetCorrector,
      fun x _ hx ↦ linearJetCorrector_eq_zero hx⟩
  have hS₂ : IsSupportedRescaledStream (c s) 2 mixedJetCorrector Θ₂ :=
    ⟨hcs, by norm_num, hΘ₂, hL2.continuous, isTangentiallyOdd_mixedJetCorrector,
      fun x _ hx ↦ mixedJetCorrector_eq_zero hx⟩
  -- the functionals of the dilations of the fixed functions
  have hratio := h.tendsto_ratio hs
  have hLC : ContDiff ℝ 3 (fun x : ℝ^2 ↦ -laplacian correctionProfile x) :=
    ((Euler.BoundaryBlowup.contDiff_correctionProfile 5).coordinate_laplacian
      (by norm_num)).neg
  have hLodd : IsTangentiallyOdd (fun x : ℝ^2 ↦ -laplacian correctionProfile x) := fun x _ ↦ by
    simp only [laplacian_correctionProfile_coordinateReflection, neg_neg]
  have hLs : ∀ x : ℝ^2, 0 ≤ x 1 → 2 < ‖x‖ → -laplacian correctionProfile x = 0 := fun x _ hx ↦ by
    simp only [(laplacian_correctionProfile_eventuallyEq_zero hx).self_of_nhds, neg_zero]
  have hD₀ := (tendsto_functional_mainSource_comp_smul hV (hb i) hS₀ (h.contDiff s hs)).comp
    hratio
  have hD₁ := (tendsto_functional_mainSource_comp_smul hV (hb i) hS₁ hL1).comp hratio
  have hD₂ := (tendsto_functional_mainSource_comp_smul hV (hb i) hS₂ hL2).comp hratio
  have hDL := (tendsto_functional_comp_smul hV (hb i) hLC.contDiffOn hLodd hLs).comp hratio
  have hE : Tendsto (fun t ↦ (c t / c s) ^ 2 *
      A.functional i (fun x ↦ -laplacian correctionProfile x) -
      A.functional i (fun x ↦ -laplacian correctionProfile ((c t / c s) • x)))
      (𝓝[Icc 0 T₀] s) (𝓝 0) := by
    have := ((hratio.pow 2).mul_const (A.functional i
      (fun x ↦ -laplacian correctionProfile x))).sub hDL
    simpa [Function.comp_def] using this
  -- the jets of the defect
  have hdC : ∀ t ∈ Icc 0 T₀, ContDiff ℝ 3 (scaleDefect c f s t) := fun t ht ↦
    (h.contDiff t ht).sub ((h.contDiff s hs).comp (contDiff_const_smul _))
  have hbdd : ∀ η > 0, ∀ᶠ t in 𝓝[Icc 0 T₀] s, ∀ j ≤ 3, ∀ y ∈ closedBall (0 : ℝ^2) ρ,
      ‖iteratedFDeriv ℝ j (scaleDefect c f s t) y‖ ≤ η := fun η hη ↦
    h.eventually_norm_iteratedFDeriv_sub_le hs ρ hη
  have hjet : ∀ η > 0, ∀ᶠ t in 𝓝[Icc 0 T₀] s,
      |scaleDefectJetX c f s t| ≤ η ∧ |scaleDefectJetXY c f s t| ≤ η := by
    intro η hη
    filter_upwards [hbdd η hη, self_mem_nhdsWithin] with t hbd ht
    have h0 : (0 : ℝ^2) ∈ closedBall (0 : ℝ^2) ρ := mem_closedBall_self (by linarith)
    have e1 := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [0] (f := scaleDefect c f s t)
      (x := 0) ((hdC t ht).of_le (by norm_num)).contDiffAt
    have e2 := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [0, 1]
      (f := scaleDefect c f s t) (x := 0) ((hdC t ht).of_le (by norm_num)).contDiffAt
    change ‖scaleDefectJetX c f s t‖ ≤ ‖iteratedFDeriv ℝ 1 (scaleDefect c f s t) 0‖ at e1
    change ‖scaleDefectJetXY c f s t‖ ≤ ‖iteratedFDeriv ℝ 2 (scaleDefect c f s t) 0‖ at e2
    rw [Real.norm_eq_abs] at e1 e2
    exact ⟨e1.trans (hbd 1 (by norm_num) 0 h0), e2.trans (hbd 2 (by norm_num) 0 h0)⟩
  have hαt : Tendsto (scaleDefectJetX c f s) (𝓝[Icc 0 T₀] s) (𝓝 0) :=
    Metric.tendsto_nhds.2 fun ε hε ↦ by
      filter_upwards [hjet (ε / 2) (half_pos hε)] with t ht
      rw [Real.dist_eq, sub_zero]
      linarith [ht.1]
  have hβt : Tendsto (scaleDefectJetXY c f s) (𝓝[Icc 0 T₀] s) (𝓝 0) :=
    Metric.tendsto_nhds.2 fun ε hε ↦ by
      filter_upwards [hjet (ε / 2) (half_pos hε)] with t ht
      rw [Real.dist_eq, sub_zero]
      linarith [ht.2]
  -- the dilated streams
  have hstreams : ∀ t ∈ Icc 0 T₀, 0 < c t / c s →
      IsRescaledStream (c t) (fun x ↦ f s ((c t / c s) • x))
        (fun x ↦ 1 / (c t / c s) ^ 2 * Φ s ((c t / c s) • x)) ∧
      IsRescaledStream (c t) (fun x ↦ linearJetCorrector ((c t / c s) • x))
        (fun x ↦ 1 / (c t / c s) ^ 2 * Θ₁ ((c t / c s) • x)) ∧
      IsRescaledStream (c t) (fun x ↦ mixedJetCorrector ((c t / c s) • x))
        (fun x ↦ 1 / (c t / c s) ^ 2 * Θ₂ ((c t / c s) • x)) := by
    intro t _ hl0
    have hcl : c s * (c t / c s) = c t := by field_simp
    refine ⟨?_, ?_, ?_⟩
    · simpa only [one_mul] using (h.stream s hs).const_mul_comp_smul 1 hcs hl0 hcl
    · simpa only [one_mul] using hΘ₁.const_mul_comp_smul 1 hcs hl0 hcl
    · simpa only [one_mul] using hΘ₂.const_mul_comp_smul 1 hcs hl0 hcl
  -- the remainder
  have hrem : Tendsto (fun t ↦ A.functional i (mainSource (c t) (scaleRemainder c f s t)
      (scaleRemainderStream c f Φ Θ₁ Θ₂ s t))) (𝓝[Icc 0 T₀] s) (𝓝 0) := by
    obtain ⟨Q₁, hQ₁0, hQ₁⟩ := exists_eventually_norm_iteratedFDeriv_comp_smul_le hL1 ρ
    obtain ⟨Q₂, hQ₂0, hQ₂⟩ := exists_eventually_norm_iteratedFDeriv_comp_smul_le hL2 ρ
    obtain ⟨Bq, hBq⟩ : ∃ Bq, Bq =
      max (b.functional i) 0 * Km * (32 + 2 * ρ ^ (1 / 4 : ℝ) * (1 + ρ)) := ⟨_, rfl⟩
    have hBq0 : 0 ≤ Bq := by rw [hBq]; positivity
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨η, hη⟩ : ∃ η, η = ε / (2 * (Bq * (1 + 2 * Q₁ + 4 * Q₂) + 1)) := ⟨_, rfl⟩
    have hη0 : 0 < η := by rw [hη]; positivity
    filter_upwards [h.eventually_support hs, hbdd η hη0, hjet η hη0, hratio.eventually hQ₁,
      hratio.eventually hQ₂] with t hev hbd hαβ hb₁ hb₂
    obtain ⟨ht, hl1, -, hcρ, hsupp⟩ := hev
    have hl0 : 0 < c t / c s := by linarith
    have hct := h.scale_pos t ht
    obtain ⟨hΦl, hΘ₁l, hΘ₂l⟩ := hstreams t ht hl0
    have hqΨ := isRescaledStream_scaleRemainder (h.stream t ht) hΦl hΘ₁l hΘ₂l
    have hqC : ContDiff ℝ 3 (scaleRemainder c f s t) :=
      ((hdC t ht).sub (contDiff_const.mul (hL1.comp (contDiff_const_smul _)))).sub
        (contDiff_const.mul (hL2.comp (contDiff_const_smul _)))
    have hqodd : IsTangentiallyOdd (scaleRemainder c f s t) := fun x hx ↦ by
      have h1 := IsTangentiallyOdd.const_mul_comp_smul (h.odd s hs) 1 hl0 x hx
      have h2 := IsTangentiallyOdd.const_mul_comp_smul isTangentiallyOdd_linearJetCorrector 1 hl0
        x hx
      have h3 := IsTangentiallyOdd.const_mul_comp_smul isTangentiallyOdd_mixedJetCorrector 1 hl0
        x hx
      simp only [one_mul] at h1 h2 h3
      simp only [scaleRemainder, scaleDefect, h1, h2, h3, h.odd t ht x hx]
      ring
    obtain ⟨hq0, hq01⟩ := scaleRemainder_jets ((hdC t ht).of_le (by norm_num)) hl0.ne'
    have hqs : ∀ x : ℝ^2, 0 ≤ x 1 → ρ ≤ ‖x‖ → scaleRemainder c f s t x = 0 := by
      intro x hx hxρ
      have hxρ' : IsScaleFamily.radius c R ν₀ s ≤ ‖x‖ := hρdef ▸ hxρ
      have hlx : 2 ≤ ‖(c t / c s) • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hl0.le]
        nlinarith
      simp only [scaleRemainder, scaleDefect, (hsupp x hx hxρ').1, (hsupp x hx hxρ').2,
        linearJetCorrector_eq_zero hlx, mixedJetCorrector_eq_zero hlx]
      ring
    have hqbd : ∀ j ≤ 3, ∀ y ∈ closedBall (0 : ℝ^2) ρ,
        ‖iteratedFDeriv ℝ j (scaleRemainder c f s t) y‖ ≤ η * (1 + 2 * Q₁ + 4 * Q₂) :=
      fun j hj y hy ↦ norm_iteratedFDeriv_scaleRemainder_le (hdC t ht) hj hl1 (hbd j hj y hy)
        hαβ.1 hαβ.2 (hb₁ j hj y hy) (hb₂ j hj y hy)
    have hS : IsSupportedRescaledStream (c t) ρ (scaleRemainder c f s t)
        (scaleRemainderStream c f Φ Θ₁ Θ₂ s t) :=
      ⟨hct, hρ1, hqΨ, hqC.continuous, hqodd, hqs⟩
    have hcρ' : c t * (1 + ρ) < νm := by rw [hρdef]; linarith
    have hbound := hm hV hS hcρ' hρ1 (by positivity) hqC hq0 hq01
      (fun x hx hxρ ↦ hqs x hx hxρ.le) hqbd i
    rw [Real.dist_eq, sub_zero]
    refine hbound.trans_lt ?_
    have hM : 0 ≤ 1 + 2 * Q₁ + 4 * Q₂ := by positivity
    calc max (b.functional i) 0 * Km * ((32 + 2 * ρ ^ (1 / 4 : ℝ) * (1 + ρ)) *
          (η * (1 + 2 * Q₁ + 4 * Q₂)))
        = Bq * (1 + 2 * Q₁ + 4 * Q₂) * η := by rw [hBq]; ring
      _ ≤ (Bq * (1 + 2 * Q₁ + 4 * Q₂) + 1) * η := by nlinarith
      _ = ε / 2 := by rw [hη]; field_simp
      _ < ε := by linarith
  -- the decomposition and the limit
  have hid : ∀ᶠ t in 𝓝[Icc 0 T₀] s,
      (A.functional i (fun x ↦ mainSource (c s) (f s) (Φ s) ((c t / c s) • x)) +
          (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource (c s) 4 (Φ s)))) 0 *
            ((c t / c s) ^ 2 * A.functional i (fun x ↦ -laplacian correctionProfile x) -
              A.functional i (fun x ↦ -laplacian correctionProfile ((c t / c s) • x)))) +
        scaleDefectJetX c f s t / (c t / c s) *
          (A.functional i (fun x ↦ mainSource (c s) linearJetCorrector Θ₁ ((c t / c s) • x)) +
            (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource (c s) 4 Θ₁))) 0 *
              ((c t / c s) ^ 2 * A.functional i (fun x ↦ -laplacian correctionProfile x) -
                A.functional i (fun x ↦ -laplacian correctionProfile ((c t / c s) • x)))) +
        scaleDefectJetXY c f s t / (c t / c s) ^ 2 *
          (A.functional i (fun x ↦ mainSource (c s) mixedJetCorrector Θ₂ ((c t / c s) • x)) +
            (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource (c s) 4 Θ₂))) 0 *
              ((c t / c s) ^ 2 * A.functional i (fun x ↦ -laplacian correctionProfile x) -
                A.functional i (fun x ↦ -laplacian correctionProfile ((c t / c s) • x)))) +
        A.functional i (mainSource (c t) (scaleRemainder c f s t)
          (scaleRemainderStream c f Φ Θ₁ Θ₂ s t)) =
      A.functional i (mainSource (c t) (f t) (Φ t)) := by
    filter_upwards [h.eventually_support hs] with t hev
    obtain ⟨ht, hl1, -, -, -⟩ := hev
    have hl0 : 0 < c t / c s := by linarith
    obtain ⟨hΦl, hΘ₁l, hΘ₂l⟩ := hstreams t ht hl0
    exact (functional_mainSource_eq A i hcs (h.scale_pos t ht) hΦl hΘ₁l hΘ₂l
      (isRescaledStream_scaleRemainder (h.stream t ht) hΦl hΘ₁l hΘ₂l)).symm
  have hlim := (((hD₀.add (hE.const_mul
      ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource (c s) 4 (Φ s)))) 0))).add
    ((hαt.div hratio one_ne_zero).mul (hD₁.add (hE.const_mul
      ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource (c s) 4 Θ₁))) 0))))).add
    ((hβt.div (hratio.pow 2) (by norm_num)).mul (hD₂.add (hE.const_mul
      ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource (c s) 4 Θ₂))) 0))))).add hrem
  simp only [Function.comp_def, mul_zero, add_zero, zero_div, zero_mul] at hlim
  exact hlim.congr' hid

/-! ### Continuity in the scale -/

/-- **Continuity of the strain and of the velocity functionals in the scale**: there is `ν₀ > 0`
such that under `VelocityCertificates A b` with nonnegative budgets, for every family of sources
along a scale with the threshold `ν₀` (`IsScaleFamily`), the strain `u_x(Φ(t))(0)` and the
velocity functionals `aᵢ(Ω(t))` of the main sources `Ω(t)` of `(f(t), Φ(t))` at the scales
`c(t)` are continuous on `[0, T₀]`. -/
theorem exists_continuousOn_scaleFunctionals :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ {A : VelocityApproximation} {b : VelocityBudget A},
      VelocityCertificates A b → (∀ i, 0 ≤ b.functional i) →
      ∀ {T₀ : ℝ} {c R : ℝ → ℝ} {f Φ : ℝ → ℝ^2 → ℝ}, IsScaleFamily T₀ ν₀ c R f Φ →
      ContinuousOn (fun t ↦ rescaledStrain (c t) (Φ t)) (Icc 0 T₀) ∧
        ∀ i, ContinuousOn (fun t ↦ A.functional i (mainSource (c t) (f t) (Φ t)))
          (Icc 0 T₀) := by
  obtain ⟨νm, Km, hνm, hKm, hm⟩ := exists_abs_functional_mainSource_le
  obtain ⟨νs, Ks, hνs, hKs, hs⟩ := exists_abs_rescaledStrain_le_of_fderiv
  have h1 : 18 * (min (min νm νs) 1 / 18) = min (min νm νs) 1 := by ring
  refine ⟨min (min νm νs) 1 / 18, by positivity, fun {A b} hV hb {T₀ c R f Φ} h ↦
    ⟨h.continuousOn_rescaledStrain hs hKs ?_, fun i ↦
      h.continuousOn_functional hm hKm ?_ ?_ hV hb i⟩⟩
  · rw [h1]
    exact (min_le_left _ _).trans (min_le_right _ _)
  · rw [h1]
    exact (min_le_left _ _).trans (min_le_left _ _)
  · have : min (min νm νs) 1 ≤ 1 := min_le_right _ _
    linarith

end Euler.BoundaryBlowup
