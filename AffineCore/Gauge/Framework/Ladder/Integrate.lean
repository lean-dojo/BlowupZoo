/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

public import AffineCore.Gauge.Framework.Ladder.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Integrating a ladder bound

If `V` is a ladder member and `X' = V`, then `X` is a member of one order higher with the shifted
constants and the integration ladder `intFloor S_V R` (`LadderMem.integrate`): an entry
`(S_V / R, R)` for the size of `V`, and each entry of `V` with its rate floored at `R` and its
amplitude divided by the rate. `integrate_ofFn` is the form for `ofFn` ladders with increasing
rates, merging the low entries into the entry of rate `X_q`.
-/

public section

open Set
open scoped ContDiff

noncomputable section

namespace AffineCore

namespace Ladder

/-- Rates floored at `R` and amplitudes divided by the floored rates. -/
def divFloor (R : ℝ) (Lam : Ladder) : Ladder :=
  Lam.map fun e ↦ ⟨e.amp / Max.max e.rate R, Max.max e.rate R⟩

/-- The integration ladder is the entry `(S_V / R, R)` followed by `divFloor R`. -/
private theorem intFloor_eq (SV R : ℝ) (Lam : Ladder) :
    Lam.intFloor SV R = single (SV / R) R ++ Lam.divFloor R := rfl

/-- `divFloor` of the empty ladder. -/
@[simp] theorem divFloor_nil (R : ℝ) : divFloor R [] = [] := by rfl

/-- `divFloor` of `e :: Lam`. -/
@[simp] private theorem divFloor_cons (R : ℝ) (e : Entry) (Lam : Ladder) :
    divFloor R (e :: Lam) = ⟨e.amp / Max.max e.rate R, Max.max e.rate R⟩ :: divFloor R Lam := rfl

/-- `divFloor` commutes with concatenation. -/
@[simp] private theorem divFloor_append (R : ℝ) (Lam Lam' : Ladder) :
    (Lam ++ Lam').divFloor R = Lam.divFloor R ++ Lam'.divFloor R := by
  simp [divFloor]

/-- `divFloor` of a single entry. -/
@[simp] theorem divFloor_single (R a g : ℝ) :
    (single a g).divFloor R = single (a / Max.max g R) (Max.max g R) := by rfl

/-- `divFloor` of an `ofFn` ladder is an `ofFn` ladder with floored rates. -/
private theorem divFloor_ofFn (X v : ℕ → ℝ) (R : ℝ) (l : ℕ) :
    (ofFn X v l).divFloor R = ofFn (fun j ↦ Max.max (X j) R) (fun j ↦ v j / Max.max (X j) R) l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [ofFn, divFloor_append, ih]; rfl

/-- `divFloor` of a well-formed ladder has nonnegative values. -/
private theorem L_divFloor_nonneg {Lam : Ladder} (h : Lam.WellFormed) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    0 ≤ (Lam.divFloor R).L k := by
  have : (Lam.divFloor R).WellFormed := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact ⟨div_nonneg (h e' he').1 (le_max_of_le_right hR.le), lt_max_of_lt_right hR⟩
  exact this.L_nonneg k

/-- `L_j ≤ (divFloor R Lam).L (j + 1)`: dividing by the rate and raising the order by one does not
lose. -/
private theorem L_le_L_divFloor_succ {Lam : Ladder} (h : Lam.WellFormed) {R : ℝ} (hR : 0 < R)
    (j : ℕ) :
    Lam.L j ≤ (Lam.divFloor R).L (j + 1) := by
  induction Lam with
  | nil => simp
  | cons e t ih =>
    have he := h.head
    have ih' := ih h.tail
    rw [divFloor_cons, L_cons, L_cons]
    have : e.amp * e.rate ^ j ≤ e.amp / Max.max e.rate R * Max.max e.rate R ^ (j + 1) := by
      rw [pow_succ, show e.amp / Max.max e.rate R * (Max.max e.rate R ^ j * Max.max e.rate R)
        = e.amp * Max.max e.rate R ^ j by field_simp]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.2.le (le_max_left _ _) j) he.1
    exact add_le_add this ih'

/-- Each `(a_j, X_j)` with `j ≤ l` is an entry of `ofFn X a l`. -/
private theorem mem_ofFn (X a : ℕ → ℝ) {l j : ℕ} (hj : j ≤ l) :
    (⟨a j, X j⟩ : Entry) ∈ ofFn X a l := by
  induction l with
  | zero => obtain rfl : j = 0 := Nat.le_zero.1 hj; simp [ofFn]
  | succ l ih =>
    rw [ofFn, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with hj' | rfl
    · exact Or.inl (ih (Nat.lt_succ_iff.1 hj'))
    · exact Or.inr (by simp)

/-- The amplitudes of a well-formed `ofFn` ladder are nonnegative. -/
theorem ofFn_amp_nonneg {X a : ℕ → ℝ} {l : ℕ} (h : (ofFn X a l).WellFormed) {j : ℕ}
    (hj : j ≤ l) : 0 ≤ a j :=
  (h _ (mem_ofFn X a hj)).1

/-- Merged amplitudes: the size entry `S_V / X_q` at index `q` plus `v_j / X_(max j q)`. -/
def mergeAmp (SV : ℝ) (X v : ℕ → ℝ) (q j : ℕ) : ℝ :=
  (if j = q then SV / X q else 0) + v j / X (Max.max j q)

/-- Value of the merged `ofFn` ladder. -/
private theorem L_ofFn_mergeAmp (SV : ℝ) (X v : ℕ → ℝ) {q l : ℕ} (hql : q ≤ l) (k : ℕ) :
    (ofFn (fun j ↦ X (Max.max j q)) (mergeAmp SV X v q) l).L k =
      SV / X q * X q ^ k + (ofFn (fun j ↦ X (Max.max j q)) (fun j ↦
        v j / X (Max.max j q)) l).L k := by
  rw [L_ofFn, L_ofFn]
  simp only [mergeAmp, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' (Finset.range (l + 1)) q (fun j ↦ SV / X q * X (Max.max j q) ^ k)]
  simp [Finset.mem_range.2 (Nat.lt_succ_of_le hql), max_self]

end Ladder

namespace LadderMem

open LadderAux

/-- Integration: if `V` is a member of order `n` with size `S_V` and `X' = V` on `[a, b]` with
`‖X‖ ≤ S_X`, then `X` is a member of order `n + 1` with the shifted constants and the integration
ladder. -/
private theorem integrate {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V X : ℝ → E} {SV : ℝ} {Lam : Ladder} (hV : LadderMem C n a b V SV Lam)
    (hXV : ∀ t ∈ Icc a b, HasDerivWithinAt X (V t) (Icc a b) t) {R : ℝ} (hR : 0 < R)
    {SX : ℝ} (hSX : ∀ t ∈ Icc a b, ‖X t‖ ≤ SX) :
    LadderMem C.shift (n + 1) a b X SX (Lam.intFloor SV R) where
  lt := hV.lt
  smooth := by
    have hU := hV.uniqueDiffOn
    rw [contDiffOn_infty_iff_derivWithin hU]
    refine ⟨fun t ht ↦ (hXV t ht).differentiableWithinAt, ?_⟩
    exact hV.smooth.congr fun t ht ↦ (hXV t ht).derivWithin (hU t ht)
  wf := hV.wf.intFloor hV.size_nonneg hR
  size := hSX
  deriv_le := by
    intro k hk hkn t ht
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hU := hV.uniqueDiffOn
    have hder : ∀ y ∈ Icc a b, derivWithin X (Icc a b) y = V y :=
      fun y hy ↦ (hXV y hy).derivWithin (hU y hy)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr (n := j)
      (f := derivWithin X (Icc a b)) (g := V) hder ht,
      CSeq.shift_apply, Nat.add_sub_cancel, Ladder.intFloor_eq, Ladder.L_append, Ladder.L_single]
    have htail0 := Ladder.L_divFloor_nonneg hV.wf hR (j + 1)
    have hdrift : SV / R * R ^ (j + 1) = SV * R ^ j := by grind
    rw [hdrift]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [iteratedDerivWithin_zero, pow_zero, mul_one]
      have h1 := hV.size t ht
      have hC := C.one_le 0
      calc ‖V t‖ ≤ SV := h1
        _ = 1 * (SV + 0) := by ring
        _ ≤ C 0 * (SV + (Lam.divFloor R).L (0 + 1)) := by
            apply mul_le_mul hC (by linarith) (by linarith [hV.size_nonneg]) (C.nonneg 0)
    · have h1 := hV.deriv_le j hj (by omega) t ht
      have h2 := Ladder.L_le_L_divFloor_succ hV.wf hR j
      have hSV : 0 ≤ SV * R ^ j := mul_nonneg hV.size_nonneg (pow_nonneg hR.le j)
      calc ‖iteratedDerivWithin j V (Icc a b) t‖ ≤ C j * Lam.L j := h1
        _ ≤ C j * (SV * R ^ j + (Lam.divFloor R).L (j + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (C.nonneg j)
            linarith

/-- Comparison of a floored `ofFn` ladder with an `ofFn` ladder: low amplitudes summed into index
`q` and high amplitudes dominated termwise. -/
private theorem L_ofFn_floor_merge_le {X c d : ℕ → ℝ} {q l : ℕ} (hql : q ≤ l)
    (hX : ∀ j ≤ l, 0 ≤ X j) (hd : ∀ j ≤ l, 0 ≤ d j)
    (hlow : ∑ j ∈ Finset.range (q + 1), c j ≤ d q)
    (hhigh : ∀ j, q < j → j ≤ l → c j ≤ d j) (k : ℕ) :
    (Ladder.ofFn (fun j ↦ X (Max.max j q)) c l).L k ≤ (Ladder.ofFn X d l).L k := by
  rw [Ladder.L_ofFn, Ladder.L_ofFn, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (q + 1)) (by omega : q + 1 ≤ l + 1),
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (q + 1)) (by omega : q + 1 ≤ l + 1)]
  have hlowsum : ∑ j ∈ Finset.Ico 0 (q + 1), c j * X (Max.max j q) ^ k
      = (∑ j ∈ Finset.range (q + 1), c j) * X q ^ k := by
    rw [Finset.sum_mul, ← Finset.range_eq_Ico]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have : j ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [max_eq_right this]
  have hhighsum : ∑ j ∈ Finset.Ico (q + 1) (l + 1), c j * X (Max.max j q) ^ k
      ≤ ∑ j ∈ Finset.Ico (q + 1) (l + 1), d j * X j ^ k := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 : q < j := by have := (Finset.mem_Ico.1 hj).1; omega
    have hj2 : j ≤ l := by have := (Finset.mem_Ico.1 hj).2; omega
    rw [max_eq_left hj1.le]
    exact mul_le_mul_of_nonneg_right (hhigh j hj1 hj2) (pow_nonneg (hX j hj2) k)
  have hq : d q * X q ^ k ≤ ∑ j ∈ Finset.Ico 0 (q + 1), d j * X j ^ k := by
    rw [← Finset.range_eq_Ico]
    refine Finset.single_le_sum (f := fun j ↦ d j * X j ^ k) (fun j hj ↦ ?_) (by simp)
    have : j ≤ l := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hql
    exact mul_nonneg (hd j this) (pow_nonneg (hX j this) k)
  rw [hlowsum]
  have : (∑ j ∈ Finset.range (q + 1), c j) * X q ^ k ≤ d q * X q ^ k :=
    mul_le_mul_of_nonneg_right hlow (pow_nonneg (hX q hql) k)
  linarith

/-- Integration with `ofFn` ladders: for increasing positive rates and amplitudes `bb` dominating
`(S_V + Σ_{j ≤ q} v_j) / X_q` at `q` and `v_j / X_j` above, `X` is a member of order `n + 1` with
the ladder `ofFn X bb l`. -/
theorem integrate_ofFn {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : ℝ → E} {SV : ℝ} {X v : ℕ → ℝ} {q l : ℕ} {Xf : ℝ → E}
    (hV : LadderMem C n a b V SV (Ladder.ofFn X v l))
    (hXV : ∀ t ∈ Icc a b, HasDerivWithinAt Xf (V t) (Icc a b) t)
    (hql : q ≤ l) (hXpos : ∀ j ≤ l, 0 < X j) (hXmono : ∀ i j, i ≤ j → j ≤ l → X i ≤ X j)
    {SX : ℝ} (hSX : ∀ t ∈ Icc a b, ‖Xf t‖ ≤ SX)
    (bb : ℕ → ℝ) (hb0 : ∀ j ≤ l, 0 ≤ bb j)
    (hbq : (SV + ∑ j ∈ Finset.range (q + 1), v j) / X q ≤ bb q)
    (hbhigh : ∀ j, q < j → j ≤ l → v j / X j ≤ bb j) :
    LadderMem C.shift (n + 1) a b Xf SX (Ladder.ofFn X bb l) := by
  have h := hV.integrate hXV (hXpos q hql) hSX
  refine h.ladder_mono (Ladder.WF_ofFn hb0 hXpos) fun k _ _ ↦ ?_
  have hXmax : ∀ j ≤ l, Max.max (X j) (X q) = X (Max.max j q) := by
    intro j hj
    rcases le_total j q with hjq | hjq
    · rw [max_eq_right (hXmono j q hjq hql), max_eq_right hjq]
    · rw [max_eq_left (hXmono q j hjq hj), max_eq_left hjq]
  rw [Ladder.intFloor_eq, Ladder.divFloor_ofFn, Ladder.L_append, Ladder.L_single]
  have e1 : (Ladder.ofFn (fun j ↦ Max.max (X j) (X q)) (fun j ↦ v j / Max.max (X j) (X q)) l).L k
      = (Ladder.ofFn (fun j ↦ X (Max.max j q)) (fun j ↦ v j / X (Max.max j q)) l).L k := by
    rw [Ladder.L_ofFn, Ladder.L_ofFn]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hXmax j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  rw [e1, ← Ladder.L_ofFn_mergeAmp SV X v hql k]
  refine L_ofFn_floor_merge_le hql (fun j hj ↦ (hXpos j hj).le) hb0 ?_ ?_ k
  · have : ∑ j ∈ Finset.range (q + 1), Ladder.mergeAmp SV X v q j
        = SV / X q + ∑ j ∈ Finset.range (q + 1), v j / X q := by
      unfold Ladder.mergeAmp
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (q + 1)) q (fun _ ↦ SV / X q),
        ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_self q))]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [max_eq_right (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
    rw [this, ← Finset.sum_div, ← add_div]
    exact hbq
  · intro j hj1 hj2
    unfold Ladder.mergeAmp
    rw [ite_eq_right (Nat.ne_of_gt hj1), zero_add, max_eq_left hj1.le]
    exact hbhigh j hj1 hj2

end LadderMem

end AffineCore

end
