/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.SpaceTimeIntegrability
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.SpaceTimeIntegrability

/-!
# Space-time integrability of the physical velocity at the endpoint exponents

## Motivation

Theorem 1 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 1) says: "The solutions are
`L^s([0, 1]; L^q(ℝ³))`, for any `q ⩾ 2`, `3/q + 2/s > 1`". `physical_memLp_LsLq` proves this for
real exponents, for every localization and every bounded continuous path. Is the mixed norm
also finite at the two endpoint cases that real exponents miss, `q = ∞` with `s < 2` and
`s = ∞` with `q < 3`?

## The idea

Yes. The bound of the slices,

`‖u(t)‖_{Lᵠ} ≤ A t^{3/(2q) - 1/2} + B t^{3/(2q) - 3/(2p)}` on `0 < t ≤ 1`,

for `1 ≤ p < 3`, `p ≤ q`, holds for `q = ∞` as well, because the velocity in similarity
variables is bounded in every `Lᵠ`, `2 ≤ q ≤ ∞`. The exponents are taken in `ℝ≥0∞`, where
`3/∞ = 2/∞ = 0`, and the mixed norm is the `Lʳ` norm of `t ↦ ‖u(t)‖_{Lᵠ}` in `ℝ≥0∞`. For
`r = ∞` the bound with `p = q < 3` is bounded on `(0, 1]`. For `r < ∞` one chooses `p < 3` with
`3/p < 3/q + 2/r`, and both powers lie in `Lʳ((0, 1])`.

## Main results

All for **all** localizations `L` of the far field of an unstable profile.

* `exists_eLpNorm_velocitySlice_le_rpow` (**all** paths bounded in vector `H³` on `τ ≤ 0`, all
  `1 ≤ p < 3`, `p ≤ q`, `2 ≤ q ≤ ∞`): the bound of `‖u(t)‖_{Lᵠ}` on `0 < t ≤ 1`.
* `aestronglyMeasurable_eLpNorm_velocitySlice` (**all** continuous paths, all `2 ≤ q ≤ ∞`):
  `t ↦ ‖u(t)‖_{Lᵠ}` is almost everywhere strongly measurable on `(0, 1]`.
* `eLpNorm_eLpNorm_velocitySlice_lt_top` (**all** continuous paths bounded in vector `H³` on
  `τ ≤ 0`, all `q, r ∈ ℝ≥0∞` with `2 ≤ q`, `1 ≤ r`, `3/q + 2/r > 1`): the mixed norm on `(0, 1]`
  is finite.

## Relations

These are the general form of the three theorems of the same names of
`NavierStokes.Nonuniqueness.EndpointIntegrability` (level 8), which are for PDEAtlas's family.
The proofs are those, with the path of PDEAtlas replaced by `U_cor` and its radius by `L`.
`scripts/ConclusionRelations.lean` proves the three theorems of level 8 again from the general
ones. Uses `exists_toReal_eLpNorm_similarityVelocity_le`,
`eLpNorm_velocitySlice_physicalVelocity` and
`continuousOn_toReal_eLpNorm_velocitySlice_physicalVelocity` of `SpaceTimeIntegrability` in this
folder, and PDEAtlas's `memLp_rpow_Ioc`. The case of real exponents on `[0, 1]`, in the form of
the clause of level 8's `LerayHopfFamily`, is
`NavierStokes.Nonuniqueness.Exact.eLpNorm_eLpNorm_velocitySlice_lt_top_of_bounded`
(`Exact/Leray/Solution.lean`); it is proved from `physical_memLp_LsLq`, not from this module.

## What stays open

The constants `A` and `B` are not computed. The bound is for `0 < t ≤ 1` only. No module of a
library imports this one; `scripts/ConclusionRelations.lean` and
`scripts/PrintAxiomsExactConclusion.lean` do.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} (L : D.Localization) (Uc : ℝ → VectorH 3 3)

/-- For a path that is bounded in vector `H³` on `τ ≤ 0`: the bound
`‖u(t)‖_{Lᵠ} ≤ A t^{(3/q - 1)/2} + B t^{(3/q - 3/p)/2}` on `0 < t ≤ 1` for `1 ≤ p < 3`, `p ≤ q`
and `2 ≤ q ≤ ∞`, with `1/q` read as `q⁻¹.toReal`, which is `0` at `q = ∞`. -/
theorem exists_eLpNorm_velocitySlice_le_rpow (hUb : ∃ M, ∀ τ ≤ 0, ‖Uc τ‖ ≤ M) {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp3 : p < 3) (hpq : p ≤ q) (hq : 2 ≤ q) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      eLpNorm (IncompressibleFlow.velocitySlice (physicalVelocity L Uc) t) q volume ≤
        ENNReal.ofReal (A * t ^ ((3 * q⁻¹.toReal - 1) / 2) +
          B * t ^ ((3 * q⁻¹.toReal - 3 * p⁻¹.toReal) / 2)) := by
  obtain ⟨A, B, hA, hB, hbound⟩ :=
    exists_toReal_eLpNorm_similarityVelocity_le L Uc hUb hp1 hp3 hpq hq
  refine ⟨A, B, hA, hB, fun t ht ↦ ?_⟩
  have hτ : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2
  have hW := (memLp_similarityVelocity L Uc hq (Real.log t)).eLpNorm_ne_top
  rw [eLpNorm_velocitySlice_physicalVelocity L Uc ht.1]
  have hle : eLpNorm (similarityVelocity L Uc (Real.log t)) q volume ≤
      ENNReal.ofReal (A + B * Real.exp (Real.log t / 2 * (1 - 3 * p⁻¹.toReal))) :=
    (ENNReal.le_ofReal_iff_toReal_le hW (by positivity)).mpr (hbound _ hτ)
  refine (mul_le_mul' le_rfl hle).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have hL : -Real.log t / 2 * (1 - 3 * q⁻¹.toReal) =
      Real.log t * ((3 * q⁻¹.toReal - 1) / 2) := by ring
  have hLL : -Real.log t / 2 * (1 - 3 * q⁻¹.toReal) + Real.log t / 2 * (1 - 3 * p⁻¹.toReal) =
      Real.log t * ((3 * q⁻¹.toReal - 3 * p⁻¹.toReal) / 2) := by ring
  rw [Real.rpow_def_of_pos ht.1, Real.rpow_def_of_pos ht.1, ← hL, ← hLL, Real.exp_add]
  ring

/-- For a continuous path and `2 ≤ q ≤ ∞`, the `Lᵠ` norm `t ↦ ‖u(t)‖_{Lᵠ}` of the velocity
slices, with values in `ℝ≥0∞`, is almost everywhere strongly measurable on `(0, 1]`: it is finite
and continuous at positive times. -/
theorem aestronglyMeasurable_eLpNorm_velocitySlice (hUcont : Continuous Uc) {q : ℝ≥0∞}
    (hq : 2 ≤ q) :
    AEStronglyMeasurable
      (fun t ↦ eLpNorm (IncompressibleFlow.velocitySlice (physicalVelocity L Uc) t) q volume)
      (volume.restrict (Ioc 0 1)) := by
  have hc := (ENNReal.continuous_ofReal.comp_continuousOn
    (continuousOn_toReal_eLpNorm_velocitySlice_physicalVelocity L Uc hUcont hq)).mono
      (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun _ ht ↦ ht.1)
  refine (hc.aestronglyMeasurable measurableSet_Ioc).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact ENNReal.ofReal_toReal (memLp_velocitySlice_physicalVelocity L Uc hq ht.1).eLpNorm_ne_top

/-- **`Lʳ(0, 1; Lᵠ)` integrability at all exponents, endpoints included** (Hou, Wang and Yang,
Theorem 1: "The solutions are `L^s([0, 1]; L^q(ℝ³))`, for any `q ⩾ 2`, `3/q + 2/s > 1`"), for
every localization and every continuous path that is bounded in vector `H³` on `τ ≤ 0`. For
`q, r ∈ ℝ≥0∞` with `2 ≤ q`, `1 ≤ r` and `3/q + 2/r > 1`, the `Lʳ((0, 1])` norm of
`t ↦ ‖u(t)‖_{Lᵠ}` is finite. The cases `q = ∞` (then `r < 2`) and `r = ∞` (then `q < 3`) are not
covered by `physical_memLp_LsLq`.

Why it matters: with these two cases the mixed norm of Theorem 1 is finite at every pair of
exponents `q ≥ 2`, `r ≥ 1` in `ℝ≥0∞` that the condition allows, for the solutions of every
correction.
Proof idea: for `r = ∞` the bound of `exists_eLpNorm_velocitySlice_le_rpow` with `p = q < 3` is
bounded on `(0, 1]`. For `r < ∞` choose `p < 3` with `3/p < 3/q + 2/r`; both powers of the bound
lie in `Lʳ((0, 1])`. -/
theorem eLpNorm_eLpNorm_velocitySlice_lt_top (hUb : ∃ M, ∀ τ ≤ 0, ‖Uc τ‖ ≤ M)
    (hUcont : Continuous Uc) {q r : ℝ≥0∞} (hq : 2 ≤ q) (hr : 1 ≤ r) (hqr : 1 < 3 / q + 2 / r) :
    eLpNorm (fun t ↦ eLpNorm (IncompressibleFlow.velocitySlice (physicalVelocity L Uc) t) q
      volume) r (volume.restrict (Ioc 0 1)) < ⊤ := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le (by norm_num) hq).ne'
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  by_cases hrt : r = ⊤
  · subst hrt
    have h3 : 1 < 3 / q := by simpa using hqr
    have hqt : q ≠ ⊤ := by
      rintro rfl
      simp at h3
    have hq3 : q < 3 := by
      rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hq0) (Or.inl hqt), one_mul] at h3
    obtain ⟨A, B, hA, hB, hbound⟩ := exists_eLpNorm_velocitySlice_le_rpow L Uc hUb hq1 hq3 le_rfl hq
    have hqr' : q.toReal < 3 := by
      have := ENNReal.toReal_strict_mono (by norm_num) hq3
      simpa using this
    have hq2 : 2 ≤ q.toReal := by
      have := ENNReal.toReal_mono hqt hq
      simpa using this
    have ha : 0 ≤ (3 * q⁻¹.toReal - 1) / 2 := by
      rw [ENNReal.toReal_inv]
      have : 1 ≤ 3 * q.toReal⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
        linarith
      linarith
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := A + B))
    rw [eLpNorm_exponent_top (aestronglyMeasurable_eLpNorm_velocitySlice L Uc hUcont hq)]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [eNorm_eq_self]
    refine (hbound t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [sub_self, zero_div, Real.rpow_zero, mul_one]
    have h1 : t ^ ((3 * q⁻¹.toReal - 1) / 2) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 ha
    nlinarith
  · have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
    set rr := r.toReal with hrr
    have hrr1 : 1 ≤ rr := by
      have := ENNReal.toReal_mono hrt hr
      simpa using this
    set q' := q⁻¹.toReal with hq'
    have hq'0 : 0 ≤ q' := ENNReal.toReal_nonneg
    -- the exponent condition in real numbers
    have hθ : 1 < 3 * q' + 2 / rr := by
      have hqi : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hq0
      have hri : r⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hr0
      have hsum : 3 / q + 2 / r ≠ ⊤ := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hqi,
          ENNReal.mul_ne_top (by norm_num) hri⟩
      have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hsum).mpr hqr
      rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num)
        hqi) (ENNReal.mul_ne_top (by norm_num) hri), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_inv r] at h
      simpa [hq', hrr, div_eq_mul_inv] using h
    set θ := 3 * q' + 2 / rr with hθdef
    have hθ0 : 0 < θ := by linarith
    have h3θ : 3 / θ < 3 := by
      rw [div_lt_iff₀ hθ0]
      linarith
    -- the auxiliary exponent `p`
    set m : ℝ := if q = ⊤ then 3 else min q.toReal 3 with hm
    have hm3 : m ≤ 3 := by
      rw [hm]
      split_ifs
      · exact le_rfl
      · exact min_le_right _ _
    have hθm : 3 / θ < m := by
      rw [hm]
      split_ifs with hqt
      · exact h3θ
      · refine lt_min ?_ h3θ
        have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
        have hq'eq : q' = q.toReal⁻¹ := by rw [hq', ENNReal.toReal_inv]
        rw [div_lt_iff₀ hθ0]
        have h2r : 0 < 2 / rr := by positivity
        have : 3 < q.toReal * (3 * q') + q.toReal * (2 / rr) := by
          rw [hq'eq, mul_comm 3, ← mul_assoc, mul_inv_cancel₀ hqpos.ne', one_mul]
          nlinarith
        nlinarith
    set pr : ℝ := max 1 ((3 / θ + m) / 2) with hpr
    have hpr1 : 1 ≤ pr := le_max_left _ _
    have hpr0 : 0 < pr := by linarith
    have hpr3 : pr < 3 := max_lt (by norm_num) (by linarith)
    have hprθ : 3 / θ < pr := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    set p := ENNReal.ofReal pr with hp
    have hp1 : 1 ≤ p := by
      rw [hp, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hpr1
    have hp3 : p < 3 := by
      rw [hp, ← ENNReal.ofReal_ofNat 3]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hpr3
    have hpq : p ≤ q := by
      by_cases hqt : q = ⊤
      · rw [hqt]
        exact le_top
      · rw [hp, ← ENNReal.ofReal_toReal hqt]
        refine ENNReal.ofReal_le_ofReal (max_le ?_ ?_)
        · have := ENNReal.toReal_mono hqt hq1
          simpa using this
        · have hmq : m ≤ q.toReal := by
            simp only [hm, hqt, ↓reduceIte]
            exact min_le_left _ _
          linarith
    have hpinv : p⁻¹.toReal = pr⁻¹ := by
      rw [hp, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpr0.le]
    obtain ⟨A, B, hA, hB, hbound⟩ := exists_eLpNorm_velocitySlice_le_rpow L Uc hUb hp1 hp3 hpq hq
    -- both powers lie in `Lʳ((0, 1])`
    have hrr0 : 0 < rr := by linarith
    have ha : -1 < (3 * q' - 1) / 2 * rr := by
      have h1 : (3 * q' + 2 / rr) * rr = 3 * q' * rr + 2 := by
        field_simp
      nlinarith
    have hb : -1 < (3 * q' - 3 * pr⁻¹) / 2 * rr := by
      have h1 : (3 * q' + 2 / rr) * rr = 3 * q' * rr + 2 := by
        field_simp
      have h2 : 3 * pr⁻¹ < θ := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hpr0]
        rw [div_lt_iff₀ hθ0] at hprθ
        linarith
      nlinarith
    have hg : MemLp (fun t : ℝ ↦ A * t ^ ((3 * q' - 1) / 2) + B * t ^ ((3 * q' - 3 * pr⁻¹) / 2))
        r (volume.restrict (Ioc 0 1)) := by
      rw [← ENNReal.ofReal_toReal hrt]
      exact ((memLp_rpow_Ioc hrr0 ha).const_mul A).add ((memLp_rpow_Ioc hrr0 hb).const_mul B)
    refine lt_of_le_of_lt (eLpNorm_mono_eNorm_ae
      (aestronglyMeasurable_eLpNorm_velocitySlice L Uc hUcont hq) ?_) hg.eLpNorm_lt_top
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [eNorm_eq_self, Real.eNorm_eq_ofReal (add_nonneg
      (mul_nonneg hA (Real.rpow_nonneg ht.1.le _)) (mul_nonneg hB (Real.rpow_nonneg ht.1.le _)))]
    have h := hbound t ht
    rw [hpinv] at h
    exact h

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
