/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.SymbolDecay
public import PDE.Fluid.NavierStokes.Nonuniqueness.CutoffField
import PDE.Analysis.Calculus.Homogeneous
import PDE.Analysis.MeasureTheory.Lp.RadialPower

/-!
# A localization of the far field of an unstable profile

## Motivation

PDEAtlas builds its Leray–Hopf solutions from one decomposition `u_in = u_loc + w` of the far
field `u_in(x) = ‖x‖⁻¹ A(x)`: the explicit one of `localizedDatum` and `localizationRemainder`.
Hou, Wang and Yang (arXiv:2509.25116v3, p. 16) construct theirs with a Bogovskii operator. Which
properties of the decomposition does the construction of the solutions use?

## The idea

Four: `u_in = u_loc + w`, the datum `u_loc` has compact support, it is divergence free in
distributions, and the remainder `w` is smooth. Everything else follows. Outside a ball the datum
vanishes, so `w` is the far field there, and the far field is homogeneous of degree `-1`. So `w`
has symbol decay of order `-1`: it is bounded with all its derivatives, and it lies in `Lᵖ` for
`3 < p < ∞`. The remainder is the difference of two fields that are divergence free in
distributions, and it is smooth, so its divergence vanishes at every point. Near the origin the
datum is the far field minus a bounded field, so it lies in `Lᵖ` for `p < 3`.

## Main results

* `UnstableProfile.Localization` (definition): a decomposition `‖x‖⁻¹ A = datum + remainder`
  with the four properties.
* `UnstableProfile.explicitLocalization` (**all** unstable profiles, all radii `R > 0`): the
  explicit decomposition of PDEAtlas is one.
* `Localization.hasSymbolDecay_remainder`, `memLp_remainder`, `exists_norm_remainder_le`,
  `divergence_remainder` (**all** localizations): symbol decay of order `-1`, `Lᵖ` for
  `3 < p < ∞`, boundedness, and zero divergence of the remainder.
* `Localization.memLp_datum`, `contDiffAt_datum` (**all** localizations): the datum lies in `Lᵖ`
  for `p < 3` and is smooth away from the origin.

## Relations

Uses `PDE.Analysis.HasSymbolDecay.of_eqOn_far`, `HasSymbolDecay.memLp` and
`IncompressibleFlow.DistributionallyDivergenceFree.divergence_eq_zero_of_contDiffOn`.
For `R > 0`, `UnstableProfile.hasSymbolDecay_localizationRemainder`,
`memLp_four_localizationRemainder` and `memLp_localizedDatum` of PDEAtlas are the cases of
`explicitLocalization`. The modules of this folder build the solutions for every localization.

## What stays open

Nothing in this file. A localization has no radius: that the remainder vanishes on a ball, and
the size of its `Lᵖ` norm, are not used after the fixed point.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter IncompressibleFlow PDE.Analysis
open scoped ENNReal Topology

namespace NavierStokes.Nonuniqueness

set_option linter.missingDocs true

namespace UnstableProfile

/-- The far field `‖x‖⁻¹ A(x)` of an unstable profile has symbol decay of order `-1`. -/
theorem hasSymbolDecay_farField (D : UnstableProfile) :
    HasSymbolDecay (-1) (fun x : ℝ^3 ↦ ‖x‖⁻¹ • D.A x) :=
  hasSymbolDecay_of_homogeneous (fun x hx ↦ (D.contDiffAt_farField hx).contDiffWithinAt)
    fun x c hc ↦ by rw [D.farField_smul x hc, zpow_neg_one]

/-- **A localization of the far field** `u_in(x) = ‖x‖⁻¹ A(x)` of an unstable profile: a
decomposition `u_in = u_loc + w` into a datum `u_loc` of compact support that is divergence free
in distributions, and a smooth remainder `w`. These are the properties of the decomposition
that the construction of the solutions uses. -/
structure Localization (D : UnstableProfile) where
  /-- The localized datum `u_loc`. -/
  datum : ℝ^3 → ℝ^3
  /-- The remainder `w`. -/
  remainder : ℝ^3 → ℝ^3
  /-- `u_in = u_loc + w`. -/
  add_eq : ∀ x, ‖x‖⁻¹ • D.A x = datum x + remainder x
  /-- The datum has compact support. -/
  hasCompactSupport_datum : HasCompactSupport datum
  /-- The datum is divergence free in distributions. -/
  divergenceFree_datum : DistributionallyDivergenceFree datum
  /-- The remainder is smooth. -/
  contDiff_remainder : ContDiff ℝ (⊤ : ℕ∞) remainder

/-- **The explicit localization of PDEAtlas** at a radius `R > 0`: the datum
`localizedDatum (‖x‖⁻¹ A) R` and the remainder `localizationRemainder (‖x‖⁻¹ A) R`. -/
def explicitLocalization (D : UnstableProfile) (R : ℝ) (hR : 0 < R) : D.Localization where
  datum := localizedDatum (fun x ↦ ‖x‖⁻¹ • D.A x) R
  remainder := localizationRemainder (fun x ↦ ‖x‖⁻¹ • D.A x) R
  add_eq x := (localizedDatum_add_localizationRemainder (fun x ↦ ‖x‖⁻¹ • D.A x) R x).symm
  hasCompactSupport_datum := hasCompactSupport_localizedDatum hR
  divergenceFree_datum := distributionallyDivergenceFree_localizedDatum hR
    (fun x _ hc ↦ D.farField_smul x hc) (fun _ hx ↦ D.contDiffAt_farField hx)
    D.datum_divergenceFree
  contDiff_remainder := contDiff_localizationRemainder hR fun _ hx ↦ D.contDiffAt_farField hx

namespace Localization

variable {D : UnstableProfile} (L : D.Localization)

/-- The remainder is the far field minus the datum. -/
theorem remainder_eq (x : ℝ^3) : L.remainder x = ‖x‖⁻¹ • D.A x - L.datum x :=
  eq_sub_of_add_eq' (L.add_eq x).symm

/-- The datum is the far field minus the remainder. -/
theorem datum_eq (x : ℝ^3) : L.datum x = ‖x‖⁻¹ • D.A x - L.remainder x :=
  eq_sub_of_add_eq (L.add_eq x).symm

/-- The datum is smooth away from the origin. -/
theorem contDiffAt_datum {x : ℝ^3} (hx : x ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) L.datum x := by
  have h : L.datum = fun y ↦ ‖y‖⁻¹ • D.A y - L.remainder y := funext L.datum_eq
  rw [h]
  exact (D.contDiffAt_farField hx).sub L.contDiff_remainder.contDiffAt

/-- The datum is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_datum : AEStronglyMeasurable L.datum volume := by
  have h : L.datum = fun y ↦ ‖y‖⁻¹ • D.A y - L.remainder y := funext L.datum_eq
  rw [h]
  exact (PDE.aestronglyMeasurable_of_continuousAt_of_ne (x₀ := 0) fun x hx ↦
    (D.contDiffAt_farField hx).continuousAt).sub
      L.contDiff_remainder.continuous.aestronglyMeasurable

/-- Outside a ball the datum vanishes, so the remainder is the far field there. -/
theorem exists_remainder_eq_farField :
    ∃ ρ : ℝ, ∀ x, ρ < ‖x‖ → L.remainder x = ‖x‖⁻¹ • D.A x := by
  obtain ⟨ρ, hρ⟩ := L.hasCompactSupport_datum.isCompact.isBounded.subset_closedBall 0
  refine ⟨ρ, fun x hx ↦ ?_⟩
  have h0 : L.datum x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
    have h := hρ hmem
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact absurd hx (not_lt.mpr h)
  rw [L.remainder_eq, h0, sub_zero]

/-- **The remainder has symbol decay of order `-1`**: it is smooth, and outside a ball it is
the far field, which is homogeneous of degree `-1`. -/
theorem hasSymbolDecay_remainder : HasSymbolDecay (-1) L.remainder := by
  obtain ⟨ρ, hρ⟩ := L.exists_remainder_eq_farField
  exact D.hasSymbolDecay_farField.of_eqOn_far L.contDiff_remainder.contDiffOn hρ

/-- The remainder lies in `Lᵖ` for `3 < p < ∞`. -/
theorem memLp_remainder {p : ℝ≥0∞} (hp : 3 < p) (hp' : p ≠ ⊤) :
    MemLp L.remainder p volume := by
  have h3 : (3 : ℝ) < p.toReal := by
    have h := (ENNReal.toReal_lt_toReal (by simp) hp').mpr hp
    simpa using h
  refine L.hasSymbolDecay_remainder.memLp L.contDiff_remainder ?_
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat, Int.cast_neg,
    Int.cast_one, neg_neg, one_mul]
  exact h3

/-- The remainder lies in `L⁴`. -/
theorem memLp_four_remainder : MemLp L.remainder 4 volume :=
  L.memLp_remainder (by norm_num) (by simp)

/-- The remainder is bounded. -/
theorem exists_norm_remainder_le : ∃ M, ∀ x, ‖L.remainder x‖ ≤ M := by
  obtain ⟨C, hC0, hC⟩ := L.hasSymbolDecay_remainder.exists_bound_one_add_norm
    L.contDiff_remainder (k := 0) (by norm_num)
  refine ⟨C, fun x ↦ ?_⟩
  have h := (hC x).trans (div_le_self hC0 (one_le_pow₀ (by linarith [norm_nonneg x])))
  simpa [norm_iteratedFDeriv_zero] using h

/-- The remainder is divergence free in distributions. -/
theorem divergenceFree_remainder : DistributionallyDivergenceFree L.remainder := by
  have h : L.remainder = (fun y ↦ ‖y‖⁻¹ • D.A y) - L.datum := funext fun y ↦ L.remainder_eq y
  rw [h]
  exact D.datum_divergenceFree.sub L.divergenceFree_datum

/-- **The divergence of the remainder vanishes at every point**: the remainder is smooth, and
it is the difference of two fields that are divergence free in distributions. -/
theorem divergence_remainder (x : ℝ^3) : PDE.divergence L.remainder x = 0 :=
  L.divergenceFree_remainder.divergence_eq_zero_of_contDiffOn isOpen_univ
    (L.contDiff_remainder.of_le (by simp)).contDiffOn (mem_univ x)

/-- **The datum lies in `Lᵖ` for every `p < 3`**: it has compact support, and there it is at
most `M ‖x‖⁻¹ + C`, the far field plus the bounded remainder. -/
theorem memLp_datum {p : ℝ≥0∞} (hp : p < 3) : MemLp L.datum p volume := by
  obtain ⟨M, hM0, hM⟩ := PDE.exists_norm_le_mul_inv_norm_of_homogeneous
    (fun x _ hc ↦ D.farField_smul x hc) fun x hx ↦ (D.contDiffAt_farField hx).continuousAt
  obtain ⟨C, hC⟩ := L.exists_norm_remainder_le
  obtain ⟨ρ, hρ⟩ := L.hasCompactSupport_datum.isCompact.isBounded.subset_closedBall 0
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr L.aestronglyMeasurable_datum
  · set B := Metric.closedBall (0 : ℝ^3) ρ
    have hpr : p.toReal < 3 := by
      have h := (ENNReal.toReal_lt_toReal hp.ne_top (by simp)).mpr hp
      simpa using h
    have hg₁ : MemLp (B.indicator fun x ↦ M * ‖x - 0‖ ^ (-1 : ℝ)) p volume := by
      rw [memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
      exact (memLp_norm_sub_rpow_of_isBounded (by simp) hp0 hp.ne_top
        (by simpa using hpr) 0 Metric.isBounded_closedBall).const_mul M
    have hg₂ : MemLp (B.indicator fun _ : ℝ^3 ↦ C) p volume :=
      memLp_indicator_const p measurableSet_closedBall.nullMeasurableSet C
        (Or.inr measure_closedBall_lt_top.ne)
    refine (hg₁.add hg₂).of_le L.aestronglyMeasurable_datum (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ B
    · have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x)
      rw [Pi.add_apply, indicator_of_mem hx, indicator_of_mem hx, sub_zero, Real.rpow_neg_one,
        Real.norm_of_nonneg (by positivity), L.datum_eq]
      exact (norm_sub_le _ _).trans (add_le_add (hM x) (hC x))
    · have h0 : L.datum x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hρ hmem)
      rw [h0, norm_zero]
      exact norm_nonneg _

end Localization

end UnstableProfile

end NavierStokes.Nonuniqueness
