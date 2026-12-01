/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.SlopeResidual.Pairs
public import DeGregorio.Profiles.NonlinearWeightBounds.Spatial
public import CAS.Numerics.IntervalBalls

/-!
# Balls for the transition ranges of the profile jets

The ranges `transitionValueRange`, `transitionFirstRange` and `transitionSecondRange` are hulls
of integer intervals built from the stored value and slope numerators. Their balls
(`transitionValueBalls` and its neighbours) are computed from the biased slots of the numerators
with natural-number operations only; every ball has radius zero, so the balls determine the
integer endpoints exactly (`transitionValueBalls_encloses` and its neighbours).
-/

@[expose] public section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open GlobalReplay CAS.Continuum CAS.Numerics

/-- The exact ball of the integer `a.1 - a.2` at precision `P`. -/
def pairBall (P : ℕ) (a : ℕ × ℕ) : GridBall :=
  ⟨Nat.shiftLeft a.1 P, Nat.shiftLeft a.2 P, 0, true⟩

/-- The ball of the stored value numerator `i`. -/
def valueBall (P i : ℕ) : GridBall := pairBall P (valuePair i)

/-- The ball of the stored slope numerator `i`. -/
def slopeBall (P i : ℕ) : GridBall := pairBall P (slopePair i)

/-- The balls of `integerHull a b` from balls of `a` and `b`. -/
def integerHullBalls (a b : GridBall) : IntervalBalls := ⟨GridBall.min a b, GridBall.max a b⟩

/-- The balls of `transitionValueRange i` at precision `P`. -/
def transitionValueBalls (P i : ℕ) : IntervalBalls :=
  let a := GridBall.scaleNat 2400 (valueBall P i)
  let b := GridBall.scaleNat 2400 (valueBall P (i + 1))
  let da := slopeBall P i
  let db := slopeBall P (i + 1)
  let r := GridBall.ofNat P residualBudget
  (integerHullBalls a b).hull
    ((integerHullBalls ((a.add da).sub r) ((a.add da).add r)).hull
      (integerHullBalls ((b.sub db).sub r) ((b.sub db).add r)))

/-- The balls of `transitionFirstRange i` at precision `P`. -/
def transitionFirstBalls (P i : ℕ) : IntervalBalls :=
  let da := GridBall.scaleNat 3 (slopeBall P i)
  let db := GridBall.scaleNat 3 (slopeBall P (i + 1))
  let mid := ((GridBall.scaleNat 7200 ((valueBall P (i + 1)).sub (valueBall P i))).sub da).sub db
  let r₃ := GridBall.ofNat P (3 * residualBudget)
  let r₆ := GridBall.ofNat P (6 * residualBudget)
  ((integerHullBalls (da.sub r₃) (da.add r₃)).hull
    (integerHullBalls (db.sub r₃) (db.add r₃))).hull
      (integerHullBalls (mid.sub r₆) (mid.add r₆))

/-- The balls of `transitionSecondRange i` at precision `P`. -/
def transitionSecondBalls (P i : ℕ) : IntervalBalls :=
  let Δ := GridBall.scaleNat 14400 ((valueBall P (i + 1)).sub (valueBall P i))
  let da := slopeBall P i
  let db := slopeBall P (i + 1)
  let r := GridBall.ofNat P (18 * residualBudget)
  let u := (Δ.sub (GridBall.scaleNat 12 da)).sub (GridBall.scaleNat 6 db)
  let v := (Δ.neg.add (GridBall.scaleNat 6 da)).add (GridBall.scaleNat 12 db)
  (integerHullBalls (u.sub r) (u.add r)).hull (integerHullBalls (v.sub r) (v.add r))

/-! ### Enclosures -/

variable {P : ℕ}

/-- A ball enclosing `x` encloses every `y = x`. -/
theorem encloses_of_eq {s : GridBall} {x y : ℚ} (h : s.Encloses P x) (hxy : x = y) :
    s.Encloses P y :=
  hxy ▸ h

/-- `cond b S T` encloses `if b then I else J` when `S` encloses `I` and `T` encloses `J`. -/
theorem cond_encloses {b : Bool} {S T : IntervalBalls} {I J : RationalInterval}
    (hS : S.Encloses P I) (hT : T.Encloses P J) :
    (cond b S T).Encloses P (if b then I else J) := by
  cases b
  · exact hT
  · exact hS

private theorem pairBall_encloses (P : ℕ) (a : ℕ × ℕ) :
    (pairBall P a).Encloses P (pairValue a : ℚ) := by
  intro _
  have h : ((pairValue a : ℤ) : ℚ) * 2 ^ P - ((pairBall P a).center : ℚ) = 0 := by
    simp only [pairBall, GridBall.center, pairValue, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
    push_cast
    ring
  rw [h, abs_zero]
  exact Nat.cast_nonneg _

/-- For `i < 8001`, `valueBall P i` encloses `valueInteger i`. -/
theorem valueBall_encloses (P : ℕ) {i : ℕ} (hi : i < 8001) :
    (valueBall P i).Encloses P (valueInteger i : ℚ) := by
  have h := pairBall_encloses P (valuePair i)
  rwa [pairValue_valuePair hi] at h

/-- For `i < 8001`, `slopeBall P i` encloses `slopeInteger i`. -/
theorem slopeBall_encloses (P : ℕ) {i : ℕ} (hi : i < 8001) :
    (slopeBall P i).Encloses P (slopeInteger i : ℚ) := by
  have h := pairBall_encloses P (slopePair i)
  rwa [pairValue_slopePair hi] at h

/-- `integerHullBalls a b` encloses `integerHull x y` when `a` encloses `x` and `b` encloses
`y`. -/
theorem integerHullBalls_encloses {a b : GridBall} {x y : ℤ} (ha : a.Encloses P x)
    (hb : b.Encloses P y) : (integerHullBalls a b).Encloses P (integerHull x y) :=
  ⟨by
    simp only [integerHull, RationalInterval.hull_lo, RationalInterval.const_lo]
    exact GridBall.min_encloses ha hb,
  by
    simp only [integerHull, RationalInterval.hull_hi, RationalInterval.const_hi]
    exact GridBall.max_encloses ha hb⟩

private theorem scale_encloses {s : GridBall} {x : ℤ} (c : ℕ) (z : ℤ) (hcz : (c : ℤ) = z)
    (h : s.Encloses P x) : (GridBall.scaleNat c s).Encloses P ((z * x : ℤ) : ℚ) :=
  encloses_of_eq (GridBall.scaleNat_encloses h) (by rw [← hcz]; push_cast; ring)

private theorem add_encloses' {a b : GridBall} {x y : ℤ} (ha : a.Encloses P x)
    (hb : b.Encloses P y) : (a.add b).Encloses P ((x + y : ℤ) : ℚ) :=
  encloses_of_eq (GridBall.add_encloses ha hb) (Int.cast_add x y).symm

private theorem sub_encloses' {a b : GridBall} {x y : ℤ} (ha : a.Encloses P x)
    (hb : b.Encloses P y) : (a.sub b).Encloses P ((x - y : ℤ) : ℚ) :=
  encloses_of_eq (GridBall.sub_encloses ha hb) (Int.cast_sub x y).symm

private theorem neg_encloses' {a : GridBall} {x : ℤ} (ha : a.Encloses P x) :
    a.neg.Encloses P ((-x : ℤ) : ℚ) :=
  encloses_of_eq (GridBall.neg_encloses ha) (Int.cast_neg x).symm

private theorem nat_encloses (P c : ℕ) : (GridBall.ofNat P c).Encloses P ((c : ℤ) : ℚ) :=
  encloses_of_eq (GridBall.ofNat_encloses P c) (Int.cast_natCast c).symm

/-- For `i < 8000`, `transitionValueBalls P i` encloses `transitionValueRange i`. -/
theorem transitionValueBalls_encloses (P : ℕ) {i : ℕ} (hi : i < 8000) :
    (transitionValueBalls P i).Encloses P (transitionValueRange i) := by
  have ha := scale_encloses 2400 2400 rfl (valueBall_encloses P (i := i) (by omega))
  have hb := scale_encloses 2400 2400 rfl (valueBall_encloses P (i := i + 1) (by omega))
  have hda := slopeBall_encloses P (i := i) (by omega)
  have hdb := slopeBall_encloses P (i := i + 1) (by omega)
  have hr := nat_encloses P residualBudget
  exact IntervalBalls.hull_encloses (integerHullBalls_encloses ha hb)
    (IntervalBalls.hull_encloses
      (integerHullBalls_encloses (sub_encloses' (add_encloses' ha hda) hr)
        (add_encloses' (add_encloses' ha hda) hr))
      (integerHullBalls_encloses (sub_encloses' (sub_encloses' hb hdb) hr)
        (add_encloses' (sub_encloses' hb hdb) hr)))

/-- For `i < 8000`, `transitionFirstBalls P i` encloses `transitionFirstRange i`. -/
theorem transitionFirstBalls_encloses (P : ℕ) {i : ℕ} (hi : i < 8000) :
    (transitionFirstBalls P i).Encloses P (transitionFirstRange i) := by
  have hv₀ := valueBall_encloses P (i := i) (by omega)
  have hv₁ := valueBall_encloses P (i := i + 1) (by omega)
  have hda := scale_encloses 3 3 rfl (slopeBall_encloses P (i := i) (by omega))
  have hdb := scale_encloses 3 3 rfl (slopeBall_encloses P (i := i + 1) (by omega))
  have hmid := sub_encloses'
    (sub_encloses' (scale_encloses 7200 7200 rfl (sub_encloses' hv₁ hv₀)) hda) hdb
  have hr₃ := encloses_of_eq (nat_encloses P (3 * residualBudget))
    (show (((3 * residualBudget : ℕ) : ℤ) : ℚ) = ((3 * (residualBudget : ℤ) : ℤ) : ℚ) by
      simp)
  have hr₆ := encloses_of_eq (nat_encloses P (6 * residualBudget))
    (show (((6 * residualBudget : ℕ) : ℤ) : ℚ) = ((6 * (residualBudget : ℤ) : ℤ) : ℚ) by
      simp)
  exact IntervalBalls.hull_encloses
    (IntervalBalls.hull_encloses
      (integerHullBalls_encloses (sub_encloses' hda hr₃) (add_encloses' hda hr₃))
      (integerHullBalls_encloses (sub_encloses' hdb hr₃) (add_encloses' hdb hr₃)))
    (integerHullBalls_encloses (sub_encloses' hmid hr₆) (add_encloses' hmid hr₆))

/-- For `i < 8000`, `transitionSecondBalls P i` encloses `transitionSecondRange i`. -/
theorem transitionSecondBalls_encloses (P : ℕ) {i : ℕ} (hi : i < 8000) :
    (transitionSecondBalls P i).Encloses P (transitionSecondRange i) := by
  have hv₀ := valueBall_encloses P (i := i) (by omega)
  have hv₁ := valueBall_encloses P (i := i + 1) (by omega)
  have hda := slopeBall_encloses P (i := i) (by omega)
  have hdb := slopeBall_encloses P (i := i + 1) (by omega)
  have hΔ := scale_encloses 14400 14400 rfl (sub_encloses' hv₁ hv₀)
  have hu := sub_encloses' (sub_encloses' hΔ (scale_encloses 12 12 rfl hda))
    (scale_encloses 6 6 rfl hdb)
  have hv := add_encloses' (add_encloses' (neg_encloses' hΔ) (scale_encloses 6 6 rfl hda))
    (scale_encloses 12 12 rfl hdb)
  have hr := encloses_of_eq (nat_encloses P (18 * residualBudget))
    (show (((18 * residualBudget : ℕ) : ℤ) : ℚ) = ((18 * (residualBudget : ℤ) : ℤ) : ℚ) by
      simp)
  exact IntervalBalls.hull_encloses
    (integerHullBalls_encloses (sub_encloses' hu hr) (add_encloses' hu hr))
    (integerHullBalls_encloses (sub_encloses' hv hr) (add_encloses' hv hr))

end DeGregorio.Profiles.NonlinearWeightBounds
