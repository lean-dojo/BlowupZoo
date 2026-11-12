/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Framework.Ladder.Base
import BoussinesqBlowup.Analysis.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Rules for ladder membership

The elementary closure properties of `LadderMem`. Constants are members with the empty ladder,
membership restricts to subintervals, glues across a common endpoint (`LadderMem.glue`), is monotone
in the constants, the order, the size and the ladder, and is closed under sums (with the ladders
concatenated and the constants maxed), negation, differences, scalar multiples (with the ladder
scaled) and finite sums. `LadderMem.splice` raises the order by one from a bound at the top order,
and `CSeq.splice` is the matching constant sequence.
-/

public section

open Set
open scoped ContDiff

noncomputable section

namespace AffineCore

namespace LadderAux

/-- Constants have zero derivatives of every order `k ≥ 1` within any set. -/
theorem iteratedDerivWithin_const_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (s : Set ℝ) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    iteratedDerivWithin k (fun _ : ℝ ↦ c) s x = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction j generalizing x with
  | zero => simp [iteratedDerivWithin_one]
  | succ j ih =>
    rw [iteratedDerivWithin_succ]
    have : iteratedDerivWithin (j + 1) (fun _ : ℝ ↦ c) s = fun _ ↦ 0 := funext fun y ↦ ih y
    rw [this]
    simp

end LadderAux

open LadderAux

namespace CSeq

/-- The constant sequence that follows `C` below `m` and `D` from `m` on. -/
@[expose] def splice (C : CSeq) (m : ℕ) (D : CSeq) : CSeq :=
  ⟨fun k ↦ if k < m then C k else D k, fun k ↦ by
    by_cases h : k < m
    · rw [ite_eq_left h]; exact C.one_le k
    · rw [ite_eq_right h]; exact D.one_le k⟩

/-- Below `m` the splice is `C`. -/
theorem splice_apply_of_lt (C : CSeq) {m : ℕ} (D : CSeq) {k : ℕ} (hk : k < m) :
    C.splice m D k = C k := by
  change (if k < m then C k else D k) = C k
  rw [ite_eq_left hk]

/-- From `m` on the splice is `D`. -/
theorem splice_apply_of_le (C : CSeq) {m : ℕ} (D : CSeq) {k : ℕ} (hk : m ≤ k) :
    C.splice m D k = D k := by
  change (if k < m then C k else D k) = D k
  rw [ite_eq_right (not_lt.2 hk)]

/-- At `m` the splice is `D`. -/
@[simp] theorem splice_apply_self (C : CSeq) (m : ℕ) (D : CSeq) : C.splice m D m = D m :=
  C.splice_apply_of_le D le_rfl

end CSeq

namespace Ladder

/-- If all rates of `ofFn` are at most `R`, its `k`-th value is at most its total amplitude times
`R^k`. -/
theorem L_ofFn_le_ampSum_mul_pow {X a : ℕ → ℝ} {l : ℕ} (ha : ∀ j ≤ l, 0 ≤ a j)
    (hX : ∀ j ≤ l, 0 ≤ X j)
    {R : ℝ} (hR : ∀ j ≤ l, X j ≤ R) (k : ℕ) :
    (ofFn X a l).L k ≤ (ofFn X a l).ampSum * R ^ k := by
  rw [L_ofFn, ampSum_ofFn, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj' : j ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hX j hj') (hR j hj') k) (ha j hj')

/-- Scaling `ofFn` scales its amplitudes. -/
theorem L_scale_ofFn (X a : ℕ → ℝ) (c : ℝ) (l k : ℕ) :
    ((ofFn X a l).scale c).L k = (ofFn X (fun j ↦ c * a j) l).L k := by
  rw [L_scale, L_ofFn_const_mul]

/-- Concatenating two `ofFn` ladders with the same rates adds their amplitudes. -/
theorem L_append_ofFn (X a a' : ℕ → ℝ) (l k : ℕ) :
    (ofFn X a l ++ ofFn X a' l).L k = (ofFn X (fun j ↦ a j + a' j) l).L k := by
  rw [L_append, L_ofFn_add]

/-- Values of a concatenation over a finset are the sum of the values. -/
private theorem L_lsum_toList {ι : Type*} (Lams : ι → Ladder) (s : Finset ι) (k : ℕ) :
    (lsum Lams s.toList).L k = ∑ i ∈ s, (Lams i).L k := by norm_num

/-- A concatenation of `ofFn` ladders with the same rates is the `ofFn` ladder of the summed
amplitudes. -/
theorem L_lsum_ofFn {ι : Type*} (X : ℕ → ℝ) (a : ι → ℕ → ℝ) (l : ℕ) (s : Finset ι) (k : ℕ) :
    (lsum (fun i ↦ ofFn X (a i) l) s.toList).L k = (ofFn X (fun j ↦ ∑ i ∈ s, a i j) l).L k := by
  rw [L_lsum_toList]
  simp only [L_ofFn]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]

end Ladder

namespace LadderMem

/-- A constant is a member with size `‖c‖` and the empty ladder. -/
theorem const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : CSeq) (n : ℕ) {a b : ℝ}
    (hab : a < b) (c : E) {S : ℝ} (hS : ‖c‖ ≤ S) :
    LadderMem C n a b (fun _ ↦ c) S [] where
  lt := hab
  smooth := contDiffOn_const
  wf := Ladder.WF_nil
  size := fun _ _ ↦ hS
  deriv_le := by
    intro k hk _ t _
    rw [iteratedDerivWithin_const_eq_zero c _ hk t]
    simp

/-- Membership transfers to a function equal to `f` on `[a, b]`. -/
theorem congr {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {S : ℝ} {Lam : Ladder} (h : LadderMem C n a b f S Lam) {g : ℝ → E}
    (hfg : ∀ t ∈ Icc a b, g t = f t) :
    LadderMem C n a b g S Lam where
  lt := h.lt
  smooth := h.smooth.congr hfg
  wf := h.wf
  size := fun t ht ↦ by rw [hfg t ht]; exact h.size t ht
  deriv_le := by
    intro k hk hkn t ht
    rw [iteratedDerivWithin_congr (n := k) (s := Icc a b) hfg ht]
    exact h.deriv_le k hk hkn t ht

/-- A function constant on `[a, b]` is a member with the empty ladder. -/
theorem of_eqOn_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : CSeq) (n : ℕ)
    {a b : ℝ} (hab : a < b) {f : ℝ → E}
    (c : E) (h : ∀ t ∈ Icc a b, f t = c) {S : ℝ} (hS : ‖c‖ ≤ S) :
    LadderMem C n a b f S [] :=
  (const C n hab c hS).congr h

/-- A function constant on `[a, b]` has zero derivatives of order `k ≥ 1` within it. -/
theorem iteratedDerivWithin_eq_zero_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {f : ℝ → E} (c : E)
    (h : ∀ t ∈ Icc a b, f t = c) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedDerivWithin k f (Icc a b) t = 0 := by
  have := iteratedDerivWithin_congr (n := k) (f := f) (g := fun _ : ℝ ↦ c) (s := Icc a b) h ht
  rw [this, iteratedDerivWithin_const_eq_zero c _ hk t]

/-- Membership restricts to subintervals. -/
theorem restrict {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {S : ℝ} {Lam : Ladder} (h : LadderMem C n a b f S Lam) {a' b' : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b)
    (hab' : a' < b') : LadderMem C n a' b' f S Lam where
  lt := hab'
  smooth := h.smooth.mono (Icc_subset_Icc ha hb)
  wf := h.wf
  size := fun t ht ↦ h.size t (Icc_subset_Icc ha hb ht)
  deriv_le := by
    intro k hk hkn t ht
    rw [BoussinesqBlowup.iteratedDerivWithin_Icc_subset (i := k) hab' ha hb h.smooth ht]
    exact h.deriv_le k hk hkn t (Icc_subset_Icc ha hb ht)

/-- Membership on `[a, c]` and on `[c, b]` glues to `[a, b]` for a function smooth on `[a, b]`. -/
theorem glue {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {S : ℝ} {Lam : Ladder} {c : ℝ} (h1 : LadderMem C n a c f S Lam)
    (h2 : LadderMem C n c b f S Lam)
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) : LadderMem C n a b f S Lam where
  lt := h1.lt.trans h2.lt
  smooth := hf
  wf := h1.wf
  size := fun t ht ↦ by
    rcases le_total t c with htc | htc
    · exact h1.size t ⟨ht.1, htc⟩
    · exact h2.size t ⟨htc, ht.2⟩
  deriv_le := by
    intro k hk hkn t ht
    rcases le_total t c with htc | htc
    · have ht' : t ∈ Icc a c := ⟨ht.1, htc⟩
      rw [← BoussinesqBlowup.iteratedDerivWithin_Icc_subset (i := k) h1.lt le_rfl h2.lt.le hf ht']
      exact h1.deriv_le k hk hkn t ht'
    · have ht' : t ∈ Icc c b := ⟨htc, ht.2⟩
      rw [← BoussinesqBlowup.iteratedDerivWithin_Icc_subset (i := k) h2.lt h1.lt.le le_rfl hf ht']
      exact h2.deriv_le k hk hkn t ht'

/-- Membership is monotone in the size, the ladder, the constants and the order. -/
theorem mono {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {S : ℝ} {Lam : Ladder} (h : LadderMem C n a b f S Lam) {C' : CSeq} {n' : ℕ} {S' : ℝ}
    {Lam' : Ladder}
    (hS : S ≤ S') (hwf : Lam'.WellFormed) (hL : ∀ k, 1 ≤ k → k ≤ n' → Lam.L k ≤ Lam'.L k)
    (hC : ∀ k, 1 ≤ k → k ≤ n' → C k ≤ C' k) (hn : n' ≤ n) : LadderMem C' n' a b f S' Lam' where
  lt := h.lt
  smooth := h.smooth
  wf := hwf
  size := fun t ht ↦ (h.size t ht).trans hS
  deriv_le := by
    intro k hk hkn t ht
    calc ‖iteratedDerivWithin k f (Icc a b) t‖ ≤
          C k * Lam.L k := h.deriv_le k hk (hkn.trans hn) t ht
      _ ≤ C' k * Lam'.L k :=
        mul_le_mul (hC k hk hkn) (hL k hk hkn) (h.wf.L_nonneg k) (C'.nonneg k)

/-- A ladder bounded by `ρ` times another can replace it, with the constants multiplied by `ρ`. -/
theorem weaken_ratio {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {S : ℝ} {Lam : Ladder} (h : LadderMem C n a b f S Lam) {C' : CSeq}
    {Lam' : Ladder} (hwf : Lam'.WellFormed)
    {rho : ℝ} (hL : ∀ k, 1 ≤ k → k ≤ n → Lam.L k ≤ rho * Lam'.L k)
    (hC : ∀ k, 1 ≤ k → k ≤ n → rho * C k ≤ C' k) : LadderMem C' n a b f S Lam' where
  lt := h.lt
  smooth := h.smooth
  wf := hwf
  size := h.size
  deriv_le := by
    intro k hk hkn t ht
    calc ‖iteratedDerivWithin k f (Icc a b) t‖ ≤ C k * Lam.L k := h.deriv_le k hk hkn t ht
      _ ≤ C k * (rho * Lam'.L k) := mul_le_mul_of_nonneg_left (hL k hk hkn) (C.nonneg k)
      _ = (rho * C k) * Lam'.L k := by ring
      _ ≤ C' k * Lam'.L k := mul_le_mul_of_nonneg_right (hC k hk hkn) (hwf.L_nonneg k)

/-- The size can be replaced by any other bound on `‖f‖`. -/
theorem resize {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {S : ℝ} {Lam : Ladder} (h : LadderMem C n a b f S Lam) {S' : ℝ}
    (h' : ∀ t ∈ Icc a b, ‖f t‖ ≤ S') :
    LadderMem C n a b f S' Lam where
  lt := h.lt
  smooth := h.smooth
  wf := h.wf
  size := h'
  deriv_le := h.deriv_le

/-- The size can be increased. -/
theorem size_mono {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {S : ℝ} {Lam : Ladder} (h : LadderMem C n a b f S Lam) {S' : ℝ} (hS : S ≤ S') :
    LadderMem C n a b f S' Lam :=
  h.mono hS h.wf (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) le_rfl

/-- The constants can be increased. -/
theorem const_mono {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {S : ℝ} {Lam : Ladder} (h : LadderMem C n a b f S Lam) {C' : CSeq}
    (hC : ∀ k, 1 ≤ k → k ≤ n → C k ≤ C' k) : LadderMem C' n a b f S Lam :=
  h.mono le_rfl h.wf (fun _ _ _ ↦ le_rfl) hC le_rfl

/-- The ladder can be replaced by a larger well-formed one. -/
theorem ladder_mono {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {S : ℝ} {Lam : Ladder} (h : LadderMem C n a b f S Lam)
    {Lam' : Ladder} (hwf : Lam'.WellFormed)
    (hL : ∀ k, 1 ≤ k → k ≤ n → Lam.L k ≤ Lam'.L k) : LadderMem C n a b f S Lam' :=
  h.mono le_rfl hwf hL (fun _ _ _ ↦ le_rfl) le_rfl

/-- The ladder can be replaced by one with the same values. -/
theorem ladder_congrL {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {S : ℝ} {Lam : Ladder} (h : LadderMem C n a b f S Lam)
    {Lam' : Ladder} (hwf : Lam'.WellFormed)
    (hL : ∀ k, Lam.L k = Lam'.L k) : LadderMem C n a b f S Lam' :=
  h.ladder_mono hwf fun k _ _ ↦ (hL k).le

/-- A member is `C^k` within `[a, b]` at every point, for every `k`. -/
theorem contDiffWithinAt_nat {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {S : ℝ} {Lam : Ladder} (h : LadderMem C n a b f S Lam) (k : ℕ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ContDiffWithinAt ℝ k f (Icc a b) t :=
  (h.smooth t ht).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)

/-- Sums of members are members, with sizes added, ladders concatenated and constants maxed. -/
theorem add {C C' : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {S S' : ℝ} {Lam Lam' : Ladder} (hf : LadderMem C n a b f S Lam)
    (hg : LadderMem C' n a b g S' Lam') :
    LadderMem (C.max C') n a b (fun t ↦ f t + g t) (S + S') (Lam ++ Lam') where
  lt := hf.lt
  smooth := hf.smooth.add hg.smooth
  wf := hf.wf.append hg.wf
  size := fun t ht ↦ (norm_add_le _ _).trans (add_le_add (hf.size t ht) (hg.size t ht))
  deriv_le := by
    intro k hk hkn t ht
    rw [iteratedDerivWithin_fun_add ht hf.uniqueDiffOn (hf.contDiffWithinAt_nat k ht)
      (hg.contDiffWithinAt_nat k ht), Ladder.L_append, CSeq.max_apply]
    have h1 := hf.deriv_le k hk hkn t ht
    have h2 := hg.deriv_le k hk hkn t ht
    have hL1 := hf.wf.L_nonneg k
    have hL2 := hg.wf.L_nonneg k
    calc ‖iteratedDerivWithin k f (Icc a b) t + iteratedDerivWithin k g (Icc a b) t‖
        ≤ C k * Lam.L k + C' k * Lam'.L k := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ Max.max (C k) (C' k) * Lam.L k + Max.max (C k) (C' k) * Lam'.L k :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hL1)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hL2)
      _ = Max.max (C k) (C' k) * (Lam.L k + Lam'.L k) := by ring

/-- Sums of members with the same constants. -/
theorem add_same {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {S S' : ℝ} {Lam Lam' : Ladder} (hf : LadderMem C n a b f S Lam)
    (hg : LadderMem C n a b g S' Lam') :
    LadderMem C n a b (fun t ↦ f t + g t) (S + S') (Lam ++ Lam') :=
  (hf.add hg).const_mono fun k _ _ ↦ by simp

/-- Negatives of members are members. -/
theorem neg {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {S : ℝ} {Lam : Ladder} (hf : LadderMem C n a b f S Lam) :
    LadderMem C n a b (fun t ↦ -f t) S Lam where
  lt := hf.lt
  smooth := hf.smooth.neg
  wf := hf.wf
  size := fun t ht ↦ by rw [norm_neg]; exact hf.size t ht
  deriv_le := by
    intro k hk hkn t ht
    rw [iteratedDerivWithin_fun_neg, norm_neg]
    exact hf.deriv_le k hk hkn t ht

/-- Differences of members are members. -/
theorem sub {C C' : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {S S' : ℝ} {Lam Lam' : Ladder} (hf : LadderMem C n a b f S Lam)
    (hg : LadderMem C' n a b g S' Lam') :
    LadderMem (C.max C') n a b (fun t ↦ f t - g t) (S + S') (Lam ++ Lam') := by
  have := hf.add hg.neg
  simpa only [sub_eq_add_neg] using this

/-- Differences of members with the same constants. -/
theorem sub_same {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {S S' : ℝ} {Lam Lam' : Ladder} (hf : LadderMem C n a b f S Lam)
    (hg : LadderMem C n a b g S' Lam') :
    LadderMem C n a b (fun t ↦ f t - g t) (S + S') (Lam ++ Lam') :=
  (hf.sub hg).const_mono fun k _ _ ↦ by simp

/-- Scalar multiples: size and ladder scaled by `|c|`. -/
theorem smul {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {S : ℝ} {Lam : Ladder} (hf : LadderMem C n a b f S Lam) (c : ℝ) :
    LadderMem C n a b (fun t ↦ c • f t) (|c| * S) (Lam.scale |c|) where
  lt := hf.lt
  smooth := hf.smooth.const_smul c
  wf := hf.wf.scale (abs_nonneg c)
  size := fun t ht ↦ by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hf.size t ht) (abs_nonneg c)
  deriv_le := by
    intro k hk hkn t ht
    rw [iteratedDerivWithin_fun_const_smul_field, norm_smul, Real.norm_eq_abs, Ladder.L_scale]
    have := hf.deriv_le k hk hkn t ht
    calc |c| * ‖iteratedDerivWithin k f (Icc a b) t‖ ≤ |c| * (C k * Lam.L k) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg c)
      _ = C k * (|c| * Lam.L k) := by ring

/-- Real multiples: size and ladder scaled by `|c|`. -/
theorem const_mul {C : CSeq} {n : ℕ} {a b : ℝ} {S : ℝ} {Lam : Ladder} {f : ℝ → ℝ}
    (hf : LadderMem C n a b f S Lam) (c : ℝ) :
    LadderMem C n a b (fun t ↦ c * f t) (|c| * S) (Lam.scale |c|) :=
  hf.smul c

/-- Nonnegative real multiples: size and ladder scaled by `c`. -/
theorem const_mul_nonneg {C : CSeq} {n : ℕ} {a b : ℝ} {S : ℝ} {Lam : Ladder} {f : ℝ → ℝ}
    (hf : LadderMem C n a b f S Lam) {c : ℝ} (hc : 0 ≤ c) :
    LadderMem C n a b (fun t ↦ c * f t) (c * S) (Lam.scale c) := by
  have := hf.const_mul c
  rwa [abs_of_nonneg hc] at this

/-- Finite sums of members are members, with the concatenated ladder and dominating constants. -/
theorem sum {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    {s : Finset ι} {Cs : ι → CSeq} {fs : ι → ℝ → E}
    {Ss : ι → ℝ} {Lams : ι → Ladder} {Cmax : CSeq} (hab : a < b)
    (h : ∀ i ∈ s, LadderMem (Cs i) n a b (fs i) (Ss i) (Lams i))
    (hC : ∀ i ∈ s, ∀ k, 1 ≤ k → k ≤ n → Cs i k ≤ Cmax k) :
    LadderMem Cmax n a b (fun t ↦ ∑ i ∈ s, fs i t) (∑ i ∈ s, Ss i) (Ladder.lsum Lams s.toList) := by
  classical
  refine ⟨hab, ?_, ?_, ?_, ?_⟩
  · exact ContDiffOn.sum fun i hi ↦ (h i hi).smooth
  · exact Ladder.WellFormed.lsum fun i hi ↦ (h i (Finset.mem_toList.1 hi)).wf
  · intro t ht
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ (h i hi).size t ht)
  · intro k hk hkn t ht
    rw [iteratedDerivWithin_fun_sum ht (uniqueDiffOn_Icc hab)
      (fun i hi ↦ (h i hi).contDiffWithinAt_nat k ht), Ladder.L_lsum, Finset.sum_map_toList]
    calc ‖∑ i ∈ s, iteratedDerivWithin k (fs i) (Icc a b) t‖
        ≤ ∑ i ∈ s, ‖iteratedDerivWithin k (fs i) (Icc a b) t‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, Cmax k * (Lams i).L k := Finset.sum_le_sum fun i hi ↦
          ((h i hi).deriv_le k hk hkn t ht).trans
            (mul_le_mul_of_nonneg_right (hC i hi k hk hkn) ((h i hi).wf.L_nonneg k))
      _ = Cmax k * ∑ i ∈ s, (Lams i).L k := by rw [Finset.mul_sum]

/-- Raising the order: a member of order `n` with a second ladder bound at order `n + 1` that is at
most `ρ` times the first ladder is a member of order `n + 1` with the spliced constants. -/
theorem splice {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {S : ℝ} {Lam : Ladder} (hlow : LadderMem C n a b f S Lam) {C'' : CSeq} {S'' : ℝ}
    {Lam'' : Ladder}
    (hhigh : LadderMem C'' (n + 1) a b f S'' Lam'') {rho : ℝ}
    (hL : Lam''.L (n + 1) ≤ rho * Lam.L (n + 1)) {C' : CSeq}
    (hC'low : ∀ k, 1 ≤ k → k ≤ n → C k ≤ C' k) (hC'top : rho * C'' (n + 1) ≤ C' (n + 1)) :
    LadderMem C' (n + 1) a b f S Lam where
  lt := hlow.lt
  smooth := hlow.smooth
  wf := hlow.wf
  size := hlow.size
  deriv_le := by
    intro k hk hkn t ht
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hkn) with hlt | rfl
    · have hkn' : k ≤ n := Nat.lt_succ_iff.1 hlt
      exact (hlow.deriv_le k hk hkn' t ht).trans
        (mul_le_mul_of_nonneg_right (hC'low k hk hkn') (hlow.wf.L_nonneg k))
    · calc ‖iteratedDerivWithin (n + 1) f (Icc a b) t‖ ≤ C'' (n + 1) * Lam''.L (n + 1) :=
            hhigh.deriv_le (n + 1) hk le_rfl t ht
        _ ≤ C'' (n + 1) * (rho * Lam.L (n + 1)) := mul_le_mul_of_nonneg_left hL (C''.nonneg _)
        _ = (rho * C'' (n + 1)) * Lam.L (n + 1) := by ring
        _ ≤ C' (n + 1) * Lam.L (n + 1) := mul_le_mul_of_nonneg_right hC'top (hlow.wf.L_nonneg _)

end LadderMem

end AffineCore

end
