/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Localized.SourceNorm
public import PDE.Fluid.Incompressible.HalfPlane.DecayingHessian
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.Spaces.Holder.ScaleInvariant

/-!
# Pointwise and Hölder bounds of an `X₁` source (Part I, (6.33))

## Motivation

The elliptic sources of the 3D Euler problem are measured in the norm `X₁` of the energy. Which
pointwise bounds of a source follow from a bound of its `X₁` norm? The Hessian estimates of the
half-plane take their hypotheses in this pointwise form (step 2 of the Euler outline, the
elliptic estimates; question `bb-euler`).

## The idea

Chen and Hou, Part I, (6.33), measure the elliptic sources of the 3D Euler problem in the norm
`‖Ω‖_{X₁} = max(‖Ω φ₁‖_∞, ‖Ω φ_{g,1}‖_∞, [Ω ψ₁]_{C^{1/2}_{g₁}})` on the open quadrant
(`sourceNorm`). Lemmas 6.11 and 6.12 assume a source `Ω` odd in `x₀` with finite `X₁` norm; here
it is also continuous on the closed upper half-plane (`IsSource Ω M`, with `‖Ω‖_{X₁} ≤ M`). This
module turns these hypotheses into the pointwise form used by the general weighted Hessian
estimates.

The norm reads only the open quadrant. A bound there passes to the half `x₀ < 0` by oddness, to
the axis `x₀ = 0` because an odd source vanishes on it, and to the wall by continuity. The
growing weight is bounded below by two powers, `φ_{g,1} ≥ |y|^{-29/10}` and
`φ_{g,1} ≥ |y|^{1/16}`, which gives `|Ω(y)| ≤ M min(|y|^{29/10}, |y|^{-1/16})`. The gap weights
are bounded below by `|h|^{-1/2}/2`, which turns the weighted Hölder seminorm into a `1/2`-Hölder
bound of `Ω ψ₁`.

## Main results

* `sourceNorm Ω` (definition): the norm `‖Ω‖_{X₁}` of Part I (6.33), on the open quadrant.
* `IsSource Ω M` (definition): `Ω` is continuous on the closed upper half-plane, odd in `x₀`
  there, and `‖Ω‖_{X₁} ≤ M` with `M ≥ 0`.
* `IsSource.abs_le_min`: `|Ω(y)| ≤ M min(|y|^{29/10}, |y|^{-1/16})` on the closed upper
  half-plane, for **all** `X₁` sources. `abs_le_min_of_weightedNorm_le` is the same bound from
  the sup with the growing weight alone, as the coefficient bounds of Lemma 6.11 use it.
* The reading of the norms: `abs_mul_le_of_weightedNorm_le`,
  `abs_sub_mul_le_of_weightedHolder_le`, the lower bound `one_le_two_mul_holderGap_mul_sqrt` of
  the gap weights, `gᵢ(h) ≥ |h|^{-1/2}/2`, and its consequence `abs_sub_le_of_mul_holderGap_le`.
* Bounds of the weights: `rpow_le_growWeight_zero`, `rpow_le_growWeight_zero'` for `φ_{g,1}`;
  `holderWeight_zero_mul_min_le`, `le_holderWeight_zero_mul_min` (`ψ₁ min(|x|², |x|^{1/6})` lies
  between `1/5` and `2`) and `abs_holderWeight_zero_sub_le` (the increment of `ψ₁` for
  `4 |x - z| ≤ 3 |x|`).
* `le_of_forall_upper`, `eq_zero_of_apply_zero_eq_zero`: a bound on the open upper half-plane
  extends to the closed one by continuity, and a source odd in `x₀` vanishes on the axis.

## Relations

The weights and the weighted norms are those of the Boussinesq energy: `decayWeight`,
`growWeight`, `holderWeight`, `holderGap` in `BoussinesqBlowup/Boundary/Interfaces/Weights.lean`
and `weightedNorm`, `weightedHolder` in `BoussinesqBlowup/Boundary/Interfaces/Energy.lean`. The
closed forms and the bounds of the weights of index `0` are in `Localized/SourceNorm.lean` and
`BoussinesqBlowup/Boundary/Analysis/WeightPowerBounds.lean`.

The Hölder bounds of an `X₁` source are in `SourceHolder.lean`. `HessianExpansion.lean` and
`HessianHolder.lean` (Lemmas 6.11 and 6.12) and `MainTermsNorm.lean` ((6.42)) start from the
bounds of this module. The norm `sourceNorm` and the class `IsSource` are used in most modules of
`Velocity/` and of `Stability/`, each by more than a hundred declarations.

## What stays open

Nothing in this module. No function is shown to be an `X₁` source here; for the main source that
is `exists_isSource_mainSource` in `MainTermsNorm.lean`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.33), (6.59), (6.61a), (C.1)-(C.4).
-/

@[expose] public section

noncomputable section

open Boussinesq.BoundaryBlowup Set Filter
open scoped ENNReal Topology

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

local notation "𝐑" => PDE.Common.coordinateReflection

/-! ### The `X₁` norm -/

/-- The norm `‖Ω‖_{X₁} = max(‖Ω φ₁‖_∞, ‖Ω φ_{g,1}‖_∞, [Ω ψ₁]_{C^{1/2}_{g₁}})` of Part I (6.33), on
the open quadrant. -/
def sourceNorm (Ω : ℝ^2 → ℝ) : ℝ≥0∞ :=
  max (max (weightedNorm Ω (decayWeight 0)) (weightedNorm Ω (growWeight 0))) (weightedHolder 0 Ω)

/-- An `X₁` source of norm at most `M`: continuous on the closed upper half-plane and odd in `x₀`
there (the standing assumptions of Part I, Lemmas 6.11 and 6.12), with `‖Ω‖_{X₁} ≤ M`. -/
structure IsSource (Ω : ℝ^2 → ℝ) (M : ℝ) : Prop where
  /-- The bound is nonnegative. -/
  nonneg : 0 ≤ M
  /-- The source is continuous on the closed upper half-plane. -/
  continuousOn : ContinuousOn Ω {y | 0 ≤ y 1}
  /-- The source is odd in `x₀` on the closed upper half-plane. -/
  odd : ∀ y, 0 ≤ y 1 → Ω (𝐑 0 y) = -Ω y
  /-- `‖Ω‖_{X₁} ≤ M`. -/
  norm_le : sourceNorm Ω ≤ ENNReal.ofReal M

/-! ### Reading the norms -/

/-- A weighted sup bound gives the pointwise bound on the quadrant. -/
theorem abs_mul_le_of_weightedNorm_le {f ρ : ℝ^2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : weightedNorm f ρ ≤ ENNReal.ofReal M) {x : ℝ^2} (hx : x ∈ quadrant) :
    |f x * ρ x| ≤ M := by
  have h1 : ‖f x * ρ x‖ₑ ≤ ENNReal.ofReal M :=
    (le_iSup₂ (f := fun x (_ : x ∈ quadrant) ↦ ‖f x * ρ x‖ₑ) x hx).trans h
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hM] at h1
  exact h1

/-- A weighted Hölder bound gives the two-point bound on the quadrant. -/
theorem abs_sub_mul_le_of_weightedHolder_le {f : ℝ^2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : weightedHolder 0 f ≤ ENNReal.ofReal M) {x z : ℝ^2} (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) :
    |f x * holderWeight 0 x - f z * holderWeight 0 z| * holderGap 0 (x - z) ≤ M := by
  have h1 := (HolderSpace.edist_mul_le_weightedSeminorm (g := holderGap 0)
    (f := fun x ↦ f x * holderWeight 0 x) hx hz).trans h
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hM] at h1
  exact h1

/-- The gap weights are at least `|h|^{-1/2}/2`: `2 gᵢ(h) |h|^{1/2} ≥ 1` for `h ≠ 0`. -/
theorem one_le_two_mul_holderGap_mul_sqrt (i : Fin 3) {h : ℝ^2} (h0 : h ≠ 0) :
    1 ≤ 2 * (holderGap i h * √‖h‖) := by
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr h0
  have hs : 0 < √‖h‖ := Real.sqrt_pos.mpr hn
  have a0 := abs_apply_le_norm h 0
  have a1 := abs_apply_le_norm h 1
  set q0 := ((holderGapCoeff i 0 : ℚ) : ℝ) with hq0
  set q1 := ((holderGapCoeff i 1 : ℚ) : ℝ) with hq1
  set q2 := ((holderGapCoeff i 2 : ℚ) : ℝ) with hq2
  have hc : 0 < q0 ∧ q0 ≤ 1 ∧ 0 < q1 ∧ q1 ≤ 1 ∧ 0 < q2 ∧ q2 ≤ 1 / 3 := by
    rw [hq0, hq1, hq2]
    fin_cases i <;> norm_num [holderGapCoeff]
  obtain ⟨c0, c0', c1, c1', c2, c2'⟩ := hc
  have hsq2 : √(2 * ‖h‖) ≤ 3 / 2 * √‖h‖ := by
    rw [Real.sqrt_mul (by norm_num)]
    gcongr
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have d1 : √(|h 0| + q0 * |h 1|) ≤ 3 / 2 * √‖h‖ :=
    (Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (h 1)])).trans hsq2
  have d2 : √(|h 1| + q1 * |h 0|) ≤ 3 / 2 * √‖h‖ :=
    (Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (h 0)])).trans hsq2
  have hpos : 0 < √(|h 0| + q0 * |h 1|) + q2 * √(|h 1| + q1 * |h 0|) := by
    have : 0 < |h 0| ∨ 0 < |h 1| := by
      by_contra hc
      simp only [not_or, not_lt] at hc
      apply h0
      ext i
      fin_cases i
      · simpa using abs_nonpos_iff.mp hc.1
      · simpa using abs_nonpos_iff.mp hc.2
    rcases this with h' | h'
    · have : 0 < √(|h 0| + q0 * |h 1|) := Real.sqrt_pos.mpr (by nlinarith [abs_nonneg (h 1)])
      have := Real.sqrt_nonneg (|h 1| + q1 * |h 0|)
      positivity
    · have : 0 < √(|h 1| + q1 * |h 0|) := Real.sqrt_pos.mpr (by nlinarith [abs_nonneg (h 0)])
      have := Real.sqrt_nonneg (|h 0| + q0 * |h 1|)
      positivity
  simp only [holderGap, anisotropicWeight, ← hq0, ← hq1, ← hq2]
  have hnum : (1 : ℝ) ≤ 1 + q2 * √q1 := by
    have := Real.sqrt_nonneg q1
    nlinarith
  rw [div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ hpos]
  nlinarith

/-- From the gap weight: `|F(x) - F(z)| gᵢ(x - z) ≤ M` gives
`|F(x) - F(z)| ≤ 2M |x - z|^{1/2}`. -/
theorem abs_sub_le_of_mul_holderGap_le {i : Fin 3} {a M : ℝ} {x z : ℝ^2}
    (h : |a| * holderGap i (x - z) ≤ M) (hxz : x ≠ z) : |a| ≤ 2 * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  have hne : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have hg := one_le_two_mul_holderGap_mul_sqrt i hne
  rw [← Real.sqrt_eq_rpow]
  have hg0 : 0 ≤ holderGap i (x - z) := anisotropicWeight_nonneg (fun j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [holderGapCoeff]) _
  calc |a| ≤ |a| * (2 * (holderGap i (x - z) * √‖x - z‖)) :=
        le_mul_of_one_le_right (abs_nonneg _) hg
    _ = 2 * (|a| * holderGap i (x - z)) * √‖x - z‖ := by ring
    _ ≤ 2 * M * √‖x - z‖ := by gcongr

/-! ### The weights -/

/-- On the quadrant `φ_{g,1}(x) ≥ |x|^{-29/10}`, from the term `|x₀|^{-1/2} |x|^{-12/5}` of `φ₁`. -/
theorem rpow_le_growWeight_zero {x : ℝ^2} (hx : x ∈ quadrant) :
    ‖x‖ ^ (-(29 / 10) : ℝ) ≤ growWeight 0 x := by
  have hx0 : 0 < |x 0| := abs_pos.mpr hx.1.ne'
  have hle := abs_apply_le_norm x 0
  have hn : 0 < ‖x‖ := lt_of_lt_of_le hx0 hle
  have h1 : ‖x‖ ^ (-(1 / 2) : ℝ) ≤ |x 0| ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hx0 hle (by norm_num)
  have h2 : ‖x‖ ^ (-(29 / 10) : ℝ) = ‖x‖ ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(12 / 5) : ℝ) := by
    rw [← Real.rpow_add hn]; norm_num
  rw [growWeight_zero_eq, decayWeight_zero_eq, h2]
  have h3 : 0 ≤ ‖x‖ ^ (-(1 / 2) : ℝ) := by positivity
  have h4 : 0 ≤ ‖x‖ ^ (-(12 / 5) : ℝ) := by positivity
  have h5 : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) := by positivity
  have h6 : 0 ≤ ‖x‖ ^ (-(1 / 6) : ℝ) := by positivity
  have h7 : 0 ≤ ‖x‖ ^ (1 / 16 : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 h4, mul_nonneg h5 (mul_nonneg (by norm_num :
    (0 : ℝ) ≤ 6 / 10) h3)]

/-- `φ_{g,1}(x) ≥ |x|^{1/16}`. -/
theorem rpow_le_growWeight_zero' (x : ℝ^2) :
    ‖x‖ ^ (1 / 16 : ℝ) ≤ growWeight 0 x := by
  rw [growWeight_zero_eq]
  linarith [decayWeight_zero_nonneg x]

/-! ### The pointwise bound -/

/-- The reflection in `x₀` fixes the normal coordinate. -/
theorem coordinateReflection_zero_apply_one (y : ℝ^2) : (𝐑 0 y) 1 = y 1 :=
  PDE.Common.coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide) y

/-- The reflection in `x₀` fixes the points of the axis `x₀ = 0`. -/
theorem coordinateReflection_zero_eq_self {y : ℝ^2} (hy0 : y 0 = 0) : 𝐑 0 y = y := by
  ext i
  fin_cases i
  · simp [hy0]
  · simp

/-- A source odd in `x₀` vanishes on the axis `x₀ = 0`. -/
theorem eq_zero_of_apply_zero_eq_zero {Ω : ℝ^2 → ℝ} (hodd : ∀ y, 0 ≤ y 1 → Ω (𝐑 0 y) = -Ω y)
    {y : ℝ^2} (hy : 0 ≤ y 1) (hy0 : y 0 = 0) : Ω y = 0 := by
  have hr : 𝐑 0 y = y := coordinateReflection_zero_eq_self hy0
  have := hodd y hy
  rw [hr] at this
  linarith

/-- A bound on the open upper half-plane extends to the closed one, for a continuous left side and
a right side continuous at the point. -/
theorem le_of_forall_upper {F G : ℝ^2 → ℝ} (hF : ContinuousOn F {y | 0 ≤ y 1}) {y : ℝ^2}
    (hy : 0 ≤ y 1) (hG : ContinuousAt G y) (h : ∀ w : ℝ^2, 0 < w 1 → F w ≤ G w) : F y ≤ G y := by
  rcases eq_or_lt_of_le hy with hy0 | hy0
  · set e : ℝ^2 := EuclideanSpace.single 1 1
    have hcont : Continuous (fun t : ℝ ↦ y + t • e) := by fun_prop
    have hc : Tendsto (fun t : ℝ ↦ y + t • e) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hmem : ∀ t : ℝ, 0 < t → 0 < (y + t • e) 1 := by
      intro t ht
      simp [e, ← hy0, ht]
    have hF' : Tendsto (fun t : ℝ ↦ F (y + t • e)) (𝓝[>] (0 : ℝ)) (𝓝 (F y)) := by
      refine (hF y hy).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hc, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with t ht using (hmem t ht).le
    refine le_of_tendsto_of_tendsto hF' (hG.tendsto.comp hc) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using h _ (hmem t ht)
  · exact h y hy0

/-- **The pointwise bound from the growing weight.** For `Ω` continuous on the closed upper
half-plane and odd in `x₀`, `‖Ω φ_{g,1}‖_∞ ≤ M` on the quadrant gives
`|Ω(y)| ≤ M min(|y|^{29/10}, |y|^{-1/16})` on the closed upper half-plane. This is the form in
which the kernel estimates of the half-plane use the size of a source: order `29/10` at the
origin and decay `1/16` at infinity. Proof: on the quadrant the weight is at least
`|y|^{-29/10}` and at least `|y|^{1/16}`; oddness gives the half `x₀ < 0` and the axis, and
continuity gives the wall. -/
theorem abs_le_min_of_weightedNorm_le {Ω : ℝ^2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ContinuousOn Ω {y | 0 ≤ y 1}) (hodd : ∀ y, 0 ≤ y 1 → Ω (𝐑 0 y) = -Ω y)
    (h : weightedNorm Ω (growWeight 0) ≤ ENNReal.ofReal M) {y : ℝ^2} (hy : 0 ≤ y 1) :
    |Ω y| ≤ M * min (‖y‖ ^ (29 / 10 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ)) := by
  -- on the quadrant: `|Ω| φ_{g,1} ≤ M` and the two lower bounds of `φ_{g,1}`
  have hQ : ∀ x ∈ quadrant, |Ω x| ≤ M * min (‖x‖ ^ (29 / 10 : ℝ)) (‖x‖ ^ (-(1 / 16) : ℝ)) := by
    intro x hx
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ by simpa [h0] using hx.1
    have hb := abs_mul_le_of_weightedNorm_le hM h hx
    rw [abs_mul, abs_of_nonneg (growWeight_zero_nonneg x)] at hb
    have ha := rpow_le_growWeight_zero hx
    have hb' := rpow_le_growWeight_zero' x
    have e1 : ‖x‖ ^ (29 / 10 : ℝ) * ‖x‖ ^ (-(29 / 10) : ℝ) = 1 := by
      rw [← Real.rpow_add hn]; norm_num
    have e2 : ‖x‖ ^ (-(1 / 16) : ℝ) * ‖x‖ ^ (1 / 16 : ℝ) = 1 := by
      rw [← Real.rpow_add hn]; norm_num
    have p1 : 0 ≤ ‖x‖ ^ (29 / 10 : ℝ) := by positivity
    have p2 : 0 ≤ ‖x‖ ^ (-(1 / 16) : ℝ) := by positivity
    rw [mul_min_of_nonneg _ _ hM]
    refine le_min ?_ ?_
    · calc |Ω x| = |Ω x| * ‖x‖ ^ (-(29 / 10) : ℝ) * ‖x‖ ^ (29 / 10 : ℝ) := by
            rw [mul_assoc, mul_comm (‖x‖ ^ (-(29 / 10) : ℝ)), e1, mul_one]
        _ ≤ |Ω x| * growWeight 0 x * ‖x‖ ^ (29 / 10 : ℝ) := by gcongr
        _ ≤ M * ‖x‖ ^ (29 / 10 : ℝ) := by gcongr
    · calc |Ω x| = |Ω x| * ‖x‖ ^ (1 / 16 : ℝ) * ‖x‖ ^ (-(1 / 16) : ℝ) := by
            rw [mul_assoc, mul_comm (‖x‖ ^ (1 / 16 : ℝ)), e2, mul_one]
        _ ≤ |Ω x| * growWeight 0 x * ‖x‖ ^ (-(1 / 16) : ℝ) := by gcongr
        _ ≤ M * ‖x‖ ^ (-(1 / 16) : ℝ) := by gcongr
  have hrhs (w : ℝ^2) : 0 ≤ M * min (‖w‖ ^ (29 / 10 : ℝ)) (‖w‖ ^ (-(1 / 16) : ℝ)) := by
    positivity
  -- on the open upper half-plane: by reflection for `x₀ < 0`, and `Ω = 0` on the axis `x₀ = 0`
  have hH : ∀ w : ℝ^2, 0 < w 1 →
      |Ω w| ≤ M * min (‖w‖ ^ (29 / 10 : ℝ)) (‖w‖ ^ (-(1 / 16) : ℝ)) := by
    intro w hw
    rcases lt_trichotomy (w 0) 0 with hw0 | hw0 | hw0
    · have hmem : 𝐑 0 w ∈ quadrant := ⟨by simp [hw0], by
        simpa [coordinateReflection_zero_apply_one] using hw⟩
      have := hQ _ hmem
      rwa [hodd w hw.le, abs_neg, PDE.Common.norm_coordinateReflection] at this
    · rw [eq_zero_of_apply_zero_eq_zero hodd hw.le hw0, abs_zero]
      exact hrhs w
    · exact hQ w ⟨hw0, hw⟩
  -- on the wall: `Ω(0) = 0`, and away from the origin both sides are continuous
  by_cases hy0 : y = 0
  · subst hy0
    have : Ω 0 = 0 := eq_zero_of_apply_zero_eq_zero hodd le_rfl (by simp)
    rw [this, abs_zero]
    exact hrhs 0
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
  refine le_of_forall_upper (F := fun w ↦ |Ω w|) hc.abs hy ?_ hH
  have h1 : ContinuousAt (fun w : ℝ^2 ↦ ‖w‖ ^ (29 / 10 : ℝ)) y :=
    continuous_norm.continuousAt.rpow_const (Or.inl hn)
  have h2 : ContinuousAt (fun w : ℝ^2 ↦ ‖w‖ ^ (-(1 / 16) : ℝ)) y :=
    continuous_norm.continuousAt.rpow_const (Or.inl hn)
  exact continuousAt_const.mul (h1.tendsto.min h2.tendsto)

/-- **The pointwise bound of an `X₁` source**: `|Ω(y)| ≤ M min(|y|^{29/10}, |y|^{-1/16})` on the
closed upper half-plane. -/
theorem IsSource.abs_le_min {Ω : ℝ^2 → ℝ} {M : ℝ} (h : IsSource Ω M) {y : ℝ^2} (hy : 0 ≤ y 1) :
    |Ω y| ≤ M * min (‖y‖ ^ (29 / 10 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ)) :=
  abs_le_min_of_weightedNorm_le h.nonneg h.continuousOn h.odd
    ((le_max_right _ _).trans ((le_max_left _ _).trans h.norm_le)) hy

/-! ### The Hölder weight `ψ₁` -/

/-- `h(r) = min(r², r^{1/6})` is `r²` for `r ≤ 1`. -/
theorem min_rpow_eq_of_le_one {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    min (r ^ (2 : ℝ)) (r ^ (1 / 6 : ℝ)) = r ^ (2 : ℝ) :=
  min_eq_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num))

/-- `h(r) = min(r², r^{1/6})` is `r^{1/6}` for `r ≥ 1`. -/
theorem min_rpow_eq_of_one_le {r : ℝ} (hr1 : 1 ≤ r) :
    min (r ^ (2 : ℝ)) (r ^ (1 / 6 : ℝ)) = r ^ (1 / 6 : ℝ) :=
  min_eq_right (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num))

/-- `h(r) = min(r², r^{1/6})` is monotone. -/
theorem min_rpow_two_sixth_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    min (a ^ (2 : ℝ)) (a ^ (1 / 6 : ℝ)) ≤ min (b ^ (2 : ℝ)) (b ^ (1 / 6 : ℝ)) :=
  min_le_min (Real.rpow_le_rpow ha hab (by norm_num)) (Real.rpow_le_rpow ha hab (by norm_num))

/-- `ψ₁(x) min(|x|², |x|^{1/6}) ≤ 2`. -/
theorem holderWeight_zero_mul_min_le {x : ℝ^2} (hx : x ≠ 0) :
    holderWeight 0 x * min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) ≤ 2 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hψ : 0 ≤ holderWeight 0 x := holderWeight_zero_nonneg x
  rw [holderWeight_zero_eq] at hψ ⊢
  rcases le_total ‖x‖ 1 with hr1 | hr1
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hψ).trans ?_
    have e1 : ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (2 : ℝ) = 1 := by rw [← Real.rpow_add hr]; norm_num
    have e2 : ‖x‖ ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hr]; norm_num
    have e3 : ‖x‖ ^ (-(1 / 6) : ℝ) * ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ (11 / 6 : ℝ) := by
      rw [← Real.rpow_add hr]; norm_num
    have b2 : ‖x‖ ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hr.le hr1 (by norm_num)
    have b3 : ‖x‖ ^ (11 / 6 : ℝ) ≤ 1 := Real.rpow_le_one hr.le hr1 (by norm_num)
    calc _ = ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (2 : ℝ) + 1 / 2 * (‖x‖ ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (2 : ℝ)) +
          1 / 5 * (‖x‖ ^ (-(1 / 6) : ℝ) * ‖x‖ ^ (2 : ℝ)) := by ring
      _ ≤ 2 := by rw [e1, e2, e3]; nlinarith
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hψ).trans ?_
    have e1 : ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (1 / 6 : ℝ) = ‖x‖ ^ (-(11 / 6) : ℝ) := by
      rw [← Real.rpow_add hr]; norm_num
    have e2 : ‖x‖ ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (1 / 6 : ℝ) = ‖x‖ ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_add hr]; norm_num
    have e3 : ‖x‖ ^ (-(1 / 6) : ℝ) * ‖x‖ ^ (1 / 6 : ℝ) = 1 := by
      rw [← Real.rpow_add hr]; norm_num
    have b1 : ‖x‖ ^ (-(11 / 6) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
    have b2 : ‖x‖ ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
    nlinarith

/-- `ψ₁(x) min(|x|², |x|^{1/6}) ≥ 1/5`. -/
theorem le_holderWeight_zero_mul_min {x : ℝ^2} (hx : x ≠ 0) :
    1 / 5 ≤ holderWeight 0 x * min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [holderWeight_zero_eq]
  have p1 : 0 ≤ ‖x‖ ^ (-2 : ℝ) := by positivity
  have p2 : 0 ≤ ‖x‖ ^ (-(1 / 2) : ℝ) := by positivity
  have p3 : 0 ≤ ‖x‖ ^ (-(1 / 6) : ℝ) := by positivity
  rcases le_total ‖x‖ 1 with hr1 | hr1
  · rw [min_rpow_eq_of_le_one hr hr1]
    have e1 : ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (2 : ℝ) = 1 := by rw [← Real.rpow_add hr]; norm_num
    have q : 0 ≤ ‖x‖ ^ (2 : ℝ) := by positivity
    nlinarith [mul_nonneg p2 q, mul_nonneg p3 q]
  · rw [min_rpow_eq_of_one_le hr1]
    have e3 : ‖x‖ ^ (-(1 / 6) : ℝ) * ‖x‖ ^ (1 / 6 : ℝ) = 1 := by
      rw [← Real.rpow_add hr]; norm_num
    have q : 0 ≤ ‖x‖ ^ (1 / 6 : ℝ) := by positivity
    nlinarith [mul_nonneg p1 q, mul_nonneg p2 q]

/-- `(r/4)^p ≤ 64 r^p` for `-3 ≤ p ≤ 0`. -/
theorem rpow_div_four_le {r p : ℝ} (hr : 0 < r) (hp : -3 ≤ p) :
    (r / 4) ^ p ≤ 64 * r ^ p := by
  rw [Real.div_rpow hr.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
    mul_comm]
  gcongr
  calc (4 : ℝ) ^ (-p) ≤ 4 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 64 := by norm_num

/-- `r^{-3/2} ≤ r^{-3} + r^{-7/6}`. -/
theorem rpow_neg_three_halves_le {r : ℝ} (hr : 0 < r) :
    r ^ (-(3 / 2) : ℝ) ≤ r ^ (-3 : ℝ) + r ^ (-(7 / 6) : ℝ) :=
  HolderSpace.rpow_le_rpow_neg_add_rpow hr (by norm_num) (by norm_num)

/-- The same two powers also bound `r^{-2}`. -/
theorem rpow_neg_two_le {r : ℝ} (hr : 0 < r) :
    r ^ (-2 : ℝ) ≤ r ^ (-3 : ℝ) + r ^ (-(7 / 6) : ℝ) :=
  HolderSpace.rpow_le_rpow_neg_add_rpow hr (by norm_num) (by norm_num)

/-- **The increment of `ψ₁`**: for `4|x - z| ≤ 3|x|`,
`|ψ₁(x) - ψ₁(z)| ≤ 200 |x - z| (|x|^{-3} + |x|^{-7/6})`. -/
theorem abs_holderWeight_zero_sub_le {x z : ℝ^2} (hx : x ≠ 0) (hxz : 4 * ‖x - z‖ ≤ 3 * ‖x‖) :
    |holderWeight 0 x - holderWeight 0 z| ≤
      200 * ‖x - z‖ * (‖x‖ ^ (-3 : ℝ) + ‖x‖ ^ (-(7 / 6) : ℝ)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set S := Metric.closedBall x (3 / 4 * ‖x‖)
  have hS : ∀ w ∈ S, ‖x‖ / 4 ≤ ‖w‖ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have := norm_sub_norm_le x w
    rw [← norm_neg (x - w), neg_sub] at this
    linarith [norm_sub_rev w x]
  have hd : ∀ w ∈ S, DifferentiableAt ℝ (holderWeight 0) w := fun w hw ↦
    (holderWeight_zero_fderiv (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hS w hw)))).1
  have hb : ∀ w ∈ S, ‖fderiv ℝ (holderWeight 0) w‖ ≤
      200 * (‖x‖ ^ (-3 : ℝ) + ‖x‖ ^ (-(7 / 6) : ℝ)) := by
    intro w hw
    have hw4 := hS w hw
    have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw4
    refine (holderWeight_zero_fderiv (norm_pos_iff.mp hw0)).2.trans ?_
    have m1 : ‖w‖ ^ (-3 : ℝ) ≤ 64 * ‖x‖ ^ (-3 : ℝ) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) hw4 (by norm_num)).trans
        (rpow_div_four_le hr (by norm_num))
    have m2 : ‖w‖ ^ (-(3 / 2) : ℝ) ≤ 64 * ‖x‖ ^ (-(3 / 2) : ℝ) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) hw4 (by norm_num)).trans
        (rpow_div_four_le hr (by norm_num))
    have m3 : ‖w‖ ^ (-(7 / 6) : ℝ) ≤ 64 * ‖x‖ ^ (-(7 / 6) : ℝ) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) hw4 (by norm_num)).trans
        (rpow_div_four_le hr (by norm_num))
    have m4 := rpow_neg_three_halves_le hr
    have p1 : 0 ≤ ‖x‖ ^ (-3 : ℝ) := by positivity
    have p2 : 0 ≤ ‖x‖ ^ (-(7 / 6) : ℝ) := by positivity
    nlinarith
  have hzS : z ∈ S := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    linarith
  have h := (convex_closedBall x (3 / 4 * ‖x‖)).norm_image_sub_le_of_norm_fderiv_le hd hb
    (Metric.mem_closedBall_self (by positivity)) hzS
  rw [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] at h
  linarith

end Euler.BoundaryBlowup
