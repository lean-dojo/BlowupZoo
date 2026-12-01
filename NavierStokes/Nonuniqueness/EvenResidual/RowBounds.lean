/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.SeriesBounds
public import NavierStokes.Nonuniqueness.EvenResidual.NodeDecode
public import NavierStokes.Nonuniqueness.Determinant.ResidualRowBounds

/-!
# The roundings of the even field series against exact values

The products of the even residual rows read the field series through further roundings. With the
series within `evSeriesErr` of `2^100` times the exact series:

* the rounded field rows `evXVal` (rounded from `2^100` by `2^60`, scale `2^40`,
  `abs_evXVal_sub_le_abs`) and their padded form `evXpVal` (`evXpVal_eq`);
* the field-only values, the signed slots of the spread series as `evOnlyFOf_spec` reads them, at
  `2^100` (`evFieldSAt_facts`);
* the reduced pressure rows `evYVal` (series `14`, `15` rounded by `2^68`, scale `2^32`)
  (`abs_evYVal_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant

section Field

variable {st : ℕ → ℕ} {a j p : ℕ}

/-- A valid series among the sixteen even field series fits in `evFLen p+1` kernel slots, using the
family length selected by its program. -/
theorem evFieldSeriesOf_lt_evFLen (hS : EvSeriesSpec evenKernel st a j p) (hp : p < 16) :
    evFieldSeriesOf evenKernel st a j p < 2 ^ (evenKernel.W * (evFLen p + 1)) := by
  have := evFieldSeriesOf_lt evenKernel_paramSpec hS
  rwa [evSeriesFam_famLen j hp] at this

/-- The slots of the spread field series are its signed slots plus the bias. -/
theorem slot_evFieldSAt (hS : EvSeriesSpec evenKernel st a j p) (hp : p < 16) {l : ℕ}
    (hl : l < evFLen p + 1) :
    (slot evenRows.Wp l (evFieldSAt evenRows st a j p) : ℤ) =
      signedSlot 160 l (evFieldSeriesOf evenKernel st a j p) + slotBias evenRows.K.W := by
  rw [evFieldSAt_eq st a j hp]
  change (slot evenRows.Wp l (evenRows.spreadS (evFieldSeriesOf evenKernel st a j p)) : ℤ) = _
  rw [ResidualRows.slot_spreadS evenRows evenRows_rParamSpec
    (by have := evFLen_cases p; omega) (evFieldSeriesOf_lt_evFLen hS hp) hl]
  unfold signedSlot
  change (slot 160 l (evFieldSeriesOf evenKernel st a j p) : ℤ) =
    (slot 160 l (evFieldSeriesOf evenKernel st a j p) : ℤ) - slotBias 160 + slotBias 160
  ring

/-- Spreading a valid even field series preserves its compact length plus the leading slot, now in
168-bit product slots. -/
theorem evFieldSAt_lt (hS : EvSeriesSpec evenKernel st a j p) (hp : p < 16) :
    evFieldSAt evenRows st a j p < 2 ^ (evenRows.Wp * (evFLen p + 1)) := by
  rw [evFieldSAt_eq st a j hp]
  change evenRows.spreadS (evFieldSeriesOf evenKernel st a j p) < _
  exact ResidualRows.spreadS_lt evenRows evenRows_rParamSpec (by have := evFLen_cases p; omega)
    (evFieldSeriesOf_lt_evFLen hS hp)

/-- **The field-only values.** The spread field series has the slots `Fv i + slotBias W` with
`Fv i` slot `i + 1` of the series: the hypotheses `hf` of `evResRowOf_spec`. -/
theorem evFieldSAt_facts (hS : EvSeriesSpec evenKernel st a j p) (hp : p < 16) :
    evFieldSAt evenRows st a j p < 2 ^ (evenRows.Wp * (evFLen p + 1)) ∧
      ∀ i < evFLen p, (slot evenRows.Wp (i + 1) (evFieldSAt evenRows st a j p) : ℤ) =
        signedSlot 160 (i + 1) (evFieldSeriesOf evenKernel st a j p) +
          slotBias evenRows.K.W :=
  ⟨evFieldSAt_lt hS hp, fun _ hi ↦ slot_evFieldSAt hS hp (by omega)⟩

/-- The series guard of `evFieldGuards`. -/
theorem evSeriesGuard_of_evFieldGuards {pst : ℕ → ℕ}
    (hg : evFieldGuards evenRows st pst a j = true) (hp : p < 16) :
    signedGuardCheck 160 (evSeriesBits p) (evFLen p + 1) (evFieldSeriesOf evenKernel st a j p) =
      true := by
  unfold evFieldGuards at hg
  rw [Bool.and_eq_true, Bool.and_eq_true] at hg
  exact List.all_eq_true.mp hg.1.2 p (List.mem_range.mpr hp)

/-- Under the series guard the signed slots of an even field series are at most `2^126`. -/
theorem abs_signedSlot_evFieldSeries_le
    (hg : signedGuardCheck 160 (evSeriesBits p) (evFLen p + 1)
      (evFieldSeriesOf evenKernel st a j p) = true) {l : ℕ} (hl : l < evFLen p + 1) :
    |signedSlot 160 l (evFieldSeriesOf evenKernel st a j p)| ≤ 2 ^ 126 := by
  have hb : evSeriesBits p < 160 := by unfold evSeriesBits; cases Nat.ble 14 p <;> decide
  have h := natAbs_signedSlot_le_of_signedGuardCheck hb hg hl
  have hs : slotBias (evSeriesBits p) ≤ 2 ^ 126 := by
    unfold evSeriesBits
    cases Nat.ble 14 p
    · exact (show slotBias 127 = 2 ^ 126 from slotBias_succ 126).le
    · change slotBias 123 ≤ 2 ^ 126
      rw [show slotBias 123 = 2 ^ 122 from slotBias_succ 122]; norm_num
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h.trans hs

/-- The rounded field row is the signed slot rounded by `2^60`. -/
theorem evXVal_eq (hS : EvSeriesSpec evenKernel st a j p) (hp : p < 16) {l : ℕ}
    (hl : l < evFLen p + 1) :
    evXVal evenRows (evFieldSAt evenRows st a j p) l =
      roundShift 60 (signedSlot 160 l (evFieldSeriesOf evenKernel st a j p)) := by
  unfold evXVal roundShift
  rw [slot_evFieldSAt hS hp hl]
  norm_num

variable {H δ : ℕ → ℕ → ℝ} {κ ε : ℕ → ℝ}

/-- Rounding a field-series coefficient from scale `2^100` to `2^40` adds at most one half of a unit
to its previous error divided by `2^60`. -/
theorem abs_evXVal_sub_le_abs (hS : EvSeriesSpec evenKernel st a j p) (hp : p < 16) {u : ℕ}
    (hu : u < evFLen p) (E : ℝ) :
    |(evXVal evenRows (evFieldSAt evenRows st a j p) (u + 1) : ℝ) - 2 ^ 40 * E| ≤
      1 / 2 + |(signedSlot 160 (u + 1) (evFieldSeriesOf evenKernel st a j p) : ℝ) -
        2 ^ 100 * E| / 2 ^ 60 := by
  rw [evXVal_eq hS hp (by omega)]
  refine abs_roundShift_sub_of_le (by norm_num) (le_of_eq ?_)
  ring_nf

/-- Each of the sixteen rounded field-row selectors is the generic `evFieldXOf` applied to its
spread series, so all components share the same rounding semantics. -/
theorem evFieldXAt_eq (st : ℕ → ℕ) (a j : ℕ) (hp : p < 16) :
    evFieldXAt evenRows st a j p = evFieldXOf evenRows (evFieldSAt evenRows st a j p) p := by
  interval_cases p <;>
    simp only [evFieldXAt, evFieldX, Nat.beq_refl, cond_eq_ite, Nat.beq_eq,
      ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat,
      one_ne_zero, zero_ne_one, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, Nat.succ_ne_self]

/-- The slots of the rounded field series: `evXVal + cf`, under the series guard. -/
theorem slot_evFieldXAt (hS : EvSeriesSpec evenKernel st a j p) (hp : p < 16)
    (hg : signedGuardCheck 160 (evSeriesBits p) (evFLen p + 1)
      (evFieldSeriesOf evenKernel st a j p) = true) :
    evFieldXAt evenRows st a j p < 2 ^ (evenRows.Wp * (evFLen p + 1)) ∧
      ∀ l < evFLen p + 1, (slot evenRows.Wp l (evFieldXAt evenRows st a j p) : ℤ) =
        evXVal evenRows (evFieldSAt evenRows st a j p) l + evenRows.cf := by
  rw [evFieldXAt_eq st a j hp]
  refine slot_evFieldXOf evenRows_rParamSpec evenRows_fParamSpec (evFieldSAt_lt hS hp)
    fun l hl ↦ ?_
  rw [slot_evFieldSAt hS hp hl, add_sub_cancel_right]
  exact abs_signedSlot_evFieldSeries_le hg hl

/-- The padded rounded field row from the rounded field row. -/
theorem evXpVal_eq (hS : EvSeriesSpec evenKernel st a j p) (hp : p < 16)
    (hg : signedGuardCheck 160 (evSeriesBits p) (evFLen p + 1)
      (evFieldSeriesOf evenKernel st a j p) = true) (top : Bool) {t : ℕ} (ht : t < 301) :
    evXpVal evenRows (evFieldXAt evenRows st a j p) p top t =
      if evFLen p = 301 then evXVal evenRows (evFieldSAt evenRows st a j p) (t + 1)
      else if top then
        (if t < 300 then evXVal evenRows (evFieldSAt evenRows st a j p) (t + 1) else 0)
      else if t = 0 then 0 else evXVal evenRows (evFieldSAt evenRows st a j p) t := by
  have hs := (slot_evFieldXAt hS hp hg).2
  have hc := evFLen_cases p
  unfold evXpVal
  split_ifs <;>
    first | rfl | (rw [hs _ (by omega)]; ring)

/-- The exact padded field row: `evSeriesEx` in the places of `evXpVal`, zero in the padding. -/
def evXpEx (H : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (p : ℕ) (top : Bool) (t : ℕ) : ℝ :=
  if evFLen p = 301 then evSeriesEx H κ p t
  else if top then (if t < 300 then evSeriesEx H κ p t else 0)
  else if t = 0 then 0 else evSeriesEx H κ p (t - 1)

/-- The reduced pressure row is the signed slot of the series rounded by `2^68`. -/
theorem evYVal_eq {k : ℕ} (hS : EvSeriesSpec evenKernel st a j (14 + k)) (hk : k < 2) {t : ℕ}
    (ht : t < 301) :
    evYVal evenRows (evFieldSAt evenRows st a j (14 + k)) t =
      roundShift 68 (signedSlot 160 (t + 1) (evFieldSeriesOf evenKernel st a j (14 + k))) := by
  have hl : evFLen (14 + k) = 301 := by interval_cases k <;> rfl
  unfold evYVal roundShift
  rw [slot_evFieldSAt hS (by omega) (by omega)]
  norm_num

/-- For either pressure component and its 301 coefficients, rounding from scale `2^100` to `2^32`
adds at most one half plus the previous error divided by `2^68`. -/
theorem abs_evYVal_sub_le_abs {k : ℕ} (hS : EvSeriesSpec evenKernel st a j (14 + k))
    (hk : k < 2) {t : ℕ} (ht : t < 301) (E : ℝ) :
    |(evYVal evenRows (evFieldSAt evenRows st a j (14 + k)) t : ℝ) - 2 ^ 32 * E| ≤
      1 / 2 + |(signedSlot 160 (t + 1) (evFieldSeriesOf evenKernel st a j (14 + k)) : ℝ) -
        2 ^ 100 * E| / 2 ^ 68 := by
  rw [evYVal_eq hS hk ht]
  refine abs_roundShift_sub_of_le (by norm_num) (le_of_eq ?_)
  ring_nf

/-- **The reduced pressure rows.** Coefficient `t` of the reduced pressure row `k` (the series
`14 + k` rounded by `2^68`) is within `1/2 + evSeriesErr / 2^68` of `2^32 · evSeriesEx`. -/
theorem abs_evYVal_sub_le {k : ℕ} (hS : EvSeriesSpec evenKernel st a j (14 + k)) (hk : k < 2)
    (hH : ∀ v < 17, ∀ l < 150,
      |(evStageVal evenKernel st a v l : ℝ) - 2 ^ 83 * H v l| ≤ δ v l)
    (hκ : ∀ n < 14, |(evNodeConst evenKernel j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n)
    {t : ℕ} (ht : t < 301) :
    |(evYVal evenRows (evFieldSAt evenRows st a j (14 + k)) t : ℝ) -
        2 ^ 32 * evSeriesEx H κ (14 + k) t| ≤
      1 / 2 + evSeriesErr H δ κ ε (14 + k) t / 2 ^ 68 := by
  have hl : evFLen (14 + k) = 301 := by interval_cases k <;> rfl
  refine (abs_evYVal_sub_le_abs hS hk ht _).trans ?_
  gcongr
  exact abs_evFieldSeries_sub_le hS (by omega) hH hκ (by omega)

end Field

end NavierStokes.Nonuniqueness.EvenResidual
