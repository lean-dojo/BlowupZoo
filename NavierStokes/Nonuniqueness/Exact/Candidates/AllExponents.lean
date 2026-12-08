/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.Nonuniqueness

/-!
# Theorem 1 with every exponent

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Theorem 1 (p. 1).

## Motivation

Theorem 1 says that the datum lies in `L^q` "for any `q < 3`" and that the solutions are
`L^s([0, 1]; L^q(ℝ³))` "for any `q ⩾ 2`, `3/q + 2/s > 1`". Neither phrase puts a lower bound on the
exponent. The fields `LerayHopfFamily.memLp_datum` and `LerayHopfFamily.mixedNorm` state them for
exponents at least `1`, the usual range of the Lebesgue spaces. Does Lean have both phrases for
every exponent?

## The idea

Yes, for reasons that have nothing to do with Navier–Stokes. The datum has compact support, so being
in `L¹` puts it in `L^q` for every `q ⩽ 1`. On the finite interval `[0, 1]`, `x ^ s ⩽ 1 + x` for
`0 < s ⩽ 1` and `x ⩾ 0`, so a function of time with a finite `L¹` norm has a finite `Lˢ` norm for
every `0 < s < 1`, and the case `s = 1` is in the field, since `3/q + 2 > 1`.

## Main results

* `LerayHopfFamily.memLp_datum_of_lt`: the datum of every family lies in `L^q` for every `q < 3`.
* `LerayHopfFamily.mixedNorm_of_pos`: every family has finite mixed norms for every real `q ⩾ 2`
  and every real `s > 0` with `3/q + 2/s > 1`. Both for all data.
* `November.exists_lerayHopfFamily_bogovskii_of_pos`: Theorem 1 for the November data with both
  phrases read as printed, with no hypothesis. One example (the November data).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace NavierStokes.Nonuniqueness

set_option linter.missingDocs true

/-- On `[0, 1]`, an extended nonnegative function of time with a finite `L¹` norm has a finite
`Lˢ` norm for every `0 < s ⩽ 1`, because `x ^ s ⩽ 1 + x`. -/
theorem eLpNorm_restrict_Icc_lt_top_of_le_one {f : ℝ → ℝ≥0∞} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (h : eLpNorm f 1 (volume.restrict (Icc (0 : ℝ) 1)) < ⊤) :
    eLpNorm f (ENNReal.ofReal s) (volume.restrict (Icc (0 : ℝ) 1)) < ⊤ := by
  have hs0 : ENNReal.ofReal s ≠ 0 := by simpa using hs
  have hf := aestronglyMeasurable_of_eLpNorm_ne_top h.ne
  rw [eLpNorm_one_eq_lintegral_eNorm hf] at h
  have hpt : ∀ t, ‖f t‖ₑ ^ s ≤ 1 + ‖f t‖ₑ := by
    intro t
    rcases le_or_gt ‖f t‖ₑ 1 with h1 | h1
    · exact (ENNReal.rpow_le_one h1 hs.le).trans le_self_add
    · calc ‖f t‖ₑ ^ s ≤ ‖f t‖ₑ ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le h1.le hs1
        _ = ‖f t‖ₑ := ENNReal.rpow_one _
        _ ≤ 1 + ‖f t‖ₑ := le_add_self
  have hint : ∫⁻ t, ‖f t‖ₑ ^ s ∂(volume.restrict (Icc (0 : ℝ) 1)) < ⊤ := by
    calc ∫⁻ t, ‖f t‖ₑ ^ s ∂(volume.restrict (Icc (0 : ℝ) 1))
        ≤ ∫⁻ t, (1 + ‖f t‖ₑ) ∂(volume.restrict (Icc (0 : ℝ) 1)) := lintegral_mono hpt
      _ = (∫⁻ _t, 1 ∂(volume.restrict (Icc (0 : ℝ) 1))) +
            ∫⁻ t, ‖f t‖ₑ ∂(volume.restrict (Icc (0 : ℝ) 1)) := lintegral_add_left measurable_const _
      _ < ⊤ := by
        refine ENNReal.add_lt_top.2 ⟨?_, h⟩
        simp [Real.volume_Icc]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hs.le]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hint.ne

/-- **The mixed norms of Theorem 1 for every real exponent `s > 0`** (arXiv:2509.25116v3, p. 1):
every family of `LerayHopfFamily` lies in `L^s([0, 1]; L^q(ℝ³))` for every real `q ⩾ 2` and every
real `s > 0` with `3/q + 2/s > 1`. The field `mixedNorm` gives `s ⩾ 1`, and `s = 1` gives the rest
on the finite interval `[0, 1]` (`eLpNorm_restrict_Icc_lt_top_of_le_one`). -/
theorem LerayHopfFamily.mixedNorm_of_pos {u₀ : ℝ³ → ℝ³} {u : ℕ → ℝ → ℝ³ → ℝ³}
    (h : LerayHopfFamily u₀ u) (n : ℕ) (q s : ℝ) (hq : 2 ≤ q) (hs : 0 < s)
    (hqs : 1 < 3 / q + 2 / s) :
    eLpNorm (fun t => eLpNorm (u n t) (ENNReal.ofReal q) volume) (ENNReal.ofReal s)
      (volume.restrict (Icc 0 1)) < ⊤ := by
  rcases le_or_gt 1 s with h1 | h1
  · exact h.mixedNorm n q s hq h1 hqs
  · have h3 : 0 < 3 / q := by positivity
    have h1' := h.mixedNorm n q 1 hq le_rfl (by rw [div_one]; linarith)
    rw [ENNReal.ofReal_one] at h1'
    exact eLpNorm_restrict_Icc_lt_top_of_le_one hs h1.le h1'

/-- **The datum of Theorem 1 in `L^q` for every `q < 3`** (arXiv:2509.25116v3, p. 1): the printed
clause "`u_loc ∈ L^q` for any `q < 3`" puts no lower bound on `q`. The field `memLp_datum` gives
`1 ⩽ q < 3`; below `1` the datum is in `L^q` because it is in `L¹` and has compact support. -/
theorem LerayHopfFamily.memLp_datum_of_lt {u₀ : ℝ³ → ℝ³} {u : ℕ → ℝ → ℝ³ → ℝ³}
    (h : LerayHopfFamily u₀ u) (q : ℝ≥0∞) (hq : q < 3) : MemLp u₀ q := by
  have h1 : MemLp u₀ 1 := by simpa using h.memLp_datum 1 le_rfl (by norm_num)
  rcases le_or_gt q 1 with hq1 | hq1
  · exact h1.mono_exponent_of_measure_support_ne_top (s := tsupport u₀)
      (fun x hx => image_eq_zero_of_notMem_tsupport hx)
      h.hasCompactSupport_datum.isCompact.measure_lt_top.ne hq1
  · have hqt : q ≠ ⊤ := (hq.trans ENNReal.ofNat_lt_top).ne
    have hq1' : 1 ≤ q.toReal := by
      simpa using ENNReal.toReal_mono hqt hq1.le
    have hq3 : q.toReal < 3 := by
      simpa using (ENNReal.toReal_lt_toReal hqt (by simp)).2 hq
    simpa [ENNReal.ofReal_toReal hqt] using h.memLp_datum q.toReal hq1' hq3

end NavierStokes.Nonuniqueness

open Metric Filter SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open NavierStokes.SpectralProfile PDE PDE.Fluid.Stokes.Ball
open scoped RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Topology Matrix

namespace NavierStokes.Nonuniqueness.Exact.November

set_option linter.missingDocs true

/-- **Theorem 1 of Hou, Wang and Yang for the November data, with every exponent of the printed
statement** (arXiv:2509.25116v3, p. 1), with no hypothesis: `exists_lerayHopfFamily_bogovskii`
with the datum in `L^q` for every `q < 3` and the mixed norms finite for every real `q ⩾ 2` and
every real `s > 0` with `3/q + 2/s > 1`. -/
theorem exists_lerayHopfFamily_bogovskii_of_pos :
    ∃ (B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3) (R : ℝ) (u : ℕ → ℝ → ℝ^3 → ℝ^3),
      IsBogovskiiShell B ∧ 1 ≤ R ∧
      LerayHopfFamily (bogovskiiDatum B (fun x ↦ ‖x‖⁻¹ • datum x) R) u ∧
      (∀ (n : ℕ) (T : ℝ), 0 < T → ¬IsProdiSerrin T (u n)) ∧
      (∀ q : ℝ≥0∞, q < 3 → MemLp (bogovskiiDatum B (fun x ↦ ‖x‖⁻¹ • datum x) R) q) ∧
      ∀ (n : ℕ) (q s : ℝ), 2 ≤ q → 0 < s → 1 < 3 / q + 2 / s →
        eLpNorm (fun t => eLpNorm (u n t) (ENNReal.ofReal q) volume) (ENNReal.ofReal s)
          (volume.restrict (Icc 0 1)) < ⊤ := by
  obtain ⟨B, R, u, hB, hR, hu, hPS⟩ := exists_lerayHopfFamily_bogovskii
  exact ⟨B, R, u, hB, hR, hu, hPS, fun q hq ↦ hu.memLp_datum_of_lt q hq,
    fun n q s hq hs hqs ↦ hu.mixedNorm_of_pos n q s hq hs hqs⟩

end NavierStokes.Nonuniqueness.Exact.November
