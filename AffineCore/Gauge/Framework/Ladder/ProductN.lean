/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import AffineCore.Gauge.Framework.Ladder.Basic
import AffineCore.Gauge.Framework.Ladder.Integrate
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Products of ladder members

The product rule for ladders: a product of finitely many members with `ofFn` ladders over the same
rates is a member (`LadderMem.prod_ofFn`), with the convolution constants `CSeq.convN` (a sum over
multisets of orders with multinomial weights) and the ladder whose amplitudes are, for each factor,
its amplitudes times the size bounds of the other factors. The key estimate is `prod_L_ofFn_le`, a
product of ladder values bounded by a sum of single ladder values.
-/

public section

open Set
open scoped ContDiff

noncomputable section

namespace AffineCore

open LadderAux

namespace Ladder

/-- `Π_s g_s^(k_s) ≤ Σ_s g_s^(Σ k)` for nonnegative `g`. -/
private theorem prod_pow_le_sum_pow {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → ℝ)
    (hg : ∀ s, 0 ≤ g s) (k : ι → ℕ) : ∏ s, g s ^ k s ≤ ∑ s, g s ^ (∑ s', k s') := by
  obtain ⟨s0, -, hs0⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  calc ∏ s, g s ^ k s ≤ ∏ s, g s0 ^ k s :=
        Finset.prod_le_prod₀ (fun s _ ↦ pow_nonneg (hg s) _)
          (fun s _ ↦ pow_le_pow_left₀ (hg s) (hs0 s (Finset.mem_univ s)) _)
    _ = g s0 ^ (∑ s', k s') := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ ∑ s, g s ^ (∑ s', k s') :=
        Finset.single_le_sum (f := fun s ↦ g s ^ (∑ s', k s')) (fun s _ ↦ pow_nonneg (hg s) _)
          (Finset.mem_univ s0)

/-- Product of `ofFn` ladder values: at most `Σ_s` (product of the other total amplitudes) times the
value of factor `s` at the total order. -/
private theorem prod_L_ofFn_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Y : ι → ℕ → ℝ) (l : ℕ) (hY : ∀ s, ∀ j ≤ l, 0 ≤ Y s j) (a : ι → ℕ → ℝ)
    (ha : ∀ s, ∀ j ≤ l, 0 ≤ a s j)
    (k : ι → ℕ) :
    ∏ s, (ofFn (Y s) (a s) l).L (k s) ≤
      ∑ s, (∏ s' ∈ Finset.univ.erase s, (ofFn (Y s') (a s') l).ampSum) *
        (ofFn (Y s) (a s) l).L (∑ s', k s') := by
  have hrange : ∀ {x : ι → ℕ}, x ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range (l + 1)) →
      ∀ s, x s ≤ l :=
    fun hx s ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hx s))
  have lhs : ∏ s, (ofFn (Y s) (a s) l).L (k s) =
      ∑ x ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range (l + 1)), ∏ s,
        a s (x s) * Y s (x s) ^ k s := by
    simp only [L_ofFn]
    rw [← Finset.sum_prod_piFinset]
  have rhs : ∀ s : ι, (∏ s' ∈ Finset.univ.erase s, (ofFn (Y s') (a s') l).ampSum) *
      (ofFn (Y s) (a s) l).L (∑ s', k s') =
      ∑ x ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range (l + 1)),
        (∏ s', a s' (x s')) * Y s (x s) ^ (∑ s', k s') := by
    intro s
    have e1 : (∏ s' ∈ Finset.univ.erase s, (ofFn (Y s') (a s') l).ampSum) *
        (ofFn (Y s) (a s) l).L (∑ s', k s') =
        ∏ s', ∑ j ∈ Finset.range (l + 1),
          a s' j * (if s' = s then Y s' j ^ (∑ s'', k s'') else 1) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ s)]
      congr 1
      · refine Finset.prod_congr rfl fun s' hs' ↦ ?_
        rw [ampSum_ofFn]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hs'), mul_one]
      · rw [L_ofFn]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ite_eq_left rfl]
    rw [e1, ← Finset.sum_prod_piFinset]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ s (fun s' ↦
        Y s' (x s') ^ (∑ s'', k s'')),
      ite_eq_left (Finset.mem_univ s)]
  rw [lhs, Finset.sum_congr rfl (fun s _ ↦ rhs s), Finset.sum_comm]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hxs := hrange hx
  rw [Finset.prod_mul_distrib, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun s _ ↦ ha s _ (hxs s))
  exact prod_pow_le_sum_pow (fun s ↦ Y s (x s)) (fun s ↦ hY s _ (hxs s)) k

/-- `ofFn` values are linear in the amplitudes. -/
private theorem L_ofFn_finsum {ι : Type*} (X : ℕ → ℝ) (l : ℕ) (s : Finset ι) (c : ι → ℝ)
    (a : ι → ℕ → ℝ) (k : ℕ) :
    (ofFn X (fun j ↦ ∑ i ∈ s, c i * a i j) l).L k = ∑ i ∈ s, c i * (ofFn X (a i) l).L k := by
  simp only [L_ofFn, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end Ladder

namespace CSeq

/-- The convolution constants of a family of constant sequences: `max 1` of the multinomial sum over
multisets of size `k` of the products of the constants. -/
@[expose] def convN {ι : Type*} [Fintype ι] [DecidableEq ι] (Cs : ι → CSeq) : CSeq :=
  ⟨fun k ↦ Max.max 1 (∑ p ∈ (Finset.univ : Finset ι).sym k,
      ((p : Multiset ι).countPerms : ℝ) * ∏ s, Cs s (Multiset.count s (p : Multiset ι))),
    fun _ ↦ le_max_left _ _⟩

/-- Values of `convN`. -/
theorem convN_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (Cs : ι → CSeq) (k : ℕ) :
    convN Cs k = Max.max 1 (∑ p ∈ (Finset.univ : Finset ι).sym k,
      ((p : Multiset ι).countPerms : ℝ) * ∏ s, Cs s (Multiset.count s (p : Multiset ι))) := by rfl

end CSeq

namespace LadderMem

/-- Product rule: the product of members with `ofFn` ladders over common positive rates is a member
with the convolution constants and the combined amplitudes. -/
theorem prod_ofFn {n : ℕ} {a b : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Cs : ι → CSeq} {fs : ι → ℝ → ℝ} {Ss Ts : ι → ℝ} {X : ℕ → ℝ} {l : ℕ} {as : ι → ℕ → ℝ}
    (h : ∀ s, LadderMem (Cs s) n a b (fs s) (Ss s) (Ladder.ofFn X (as s) l))
    (hX : ∀ j ≤ l, 0 < X j) (hT : ∀ s, hatS (Ss s) (Ladder.ofFn X (as s) l) ≤ Ts s) :
    LadderMem (CSeq.convN Cs) n a b (fun t ↦ ∏ s, fs s t) (∏ s, Ss s)
      (Ladder.ofFn X (fun j ↦ ∑ s, (∏ s' ∈ Finset.univ.erase s, Ts s') * as s j) l) := by
  obtain ⟨s0⟩ := (inferInstance : Nonempty ι)
  have hab : a < b := (h s0).lt
  have hU := uniqueDiffOn_Icc hab
  have hS0 : ∀ s, 0 ≤ Ss s := fun s ↦ (h s).size_nonneg
  have hST : ∀ s, Ss s ≤ Ts s := fun s ↦ (le_hatS_left _ _).trans (hT s)
  have hT0 : ∀ s, 0 ≤ Ts s := fun s ↦ (hS0 s).trans (hST s)
  have hAT : ∀ s, (Ladder.ofFn X (as s) l).ampSum ≤ Ts s := fun s ↦ (le_hatS_right _ _).trans (hT s)
  have has0 : ∀ s, ∀ j ≤ l, 0 ≤ as s j := fun s j hj ↦ Ladder.ofFn_amp_nonneg (h s).wf hj
  have hPT : ∀ s, 0 ≤ ∏ s' ∈ Finset.univ.erase s, Ts s' :=
    fun s ↦ Finset.prod_nonneg fun s' _ ↦ hT0 s'
  refine ⟨hab, ?_, ?_, ?_, ?_⟩
  · exact contDiffOn_prod fun s _ ↦ (h s).smooth
  · exact Ladder.WF_ofFn (fun j hj ↦ Finset.sum_nonneg fun s _ ↦
        mul_nonneg (hPT s) (has0 s j hj)) hX
  · intro t ht
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun s _ ↦ norm_nonneg _) fun s _ ↦ (h s).size t ht
  · intro k hk hkn t ht
    have h0 := norm_iteratedFDerivWithin_prod_le (u := (Finset.univ : Finset ι))
        (f := fun s t ↦ fs s t)
      (fun s _ ↦ ((h s).smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k))) hU ht
        (n := k) le_rfl
    simp only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at h0
    refine h0.trans ?_
    rw [Ladder.L_ofFn_finsum X l Finset.univ _ as k]
    have hLout0 : 0 ≤ ∑ s, (∏ s' ∈ Finset.univ.erase s, Ts s') * (Ladder.ofFn X (as s) l).L k :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (hPT s) ((h s).wf.L_nonneg k)
    have key : ∀ kk : ι → ℕ, ∑ s, kk s = k →
        ∏ s, ‖iteratedDerivWithin (kk s) (fs s) (Icc a b) t‖ ≤
          (∏ s, Cs s (kk s)) * ∑ s,
            (∏ s' ∈ Finset.univ.erase s, Ts s') * (Ladder.ofFn X (as s) l).L k := by
      intro kk hsum
      have hkk_le : ∀ s, kk s ≤ k := fun s ↦
        (Finset.single_le_sum (f := kk) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans hsum.le
      let Yp : ι → ℕ → ℝ := fun s ↦ if kk s = 0 then fun _ ↦ 0 else X
      let ap : ι → ℕ → ℝ := fun s ↦ if kk s = 0 then (fun j ↦ if j = 0 then Ts s else 0) else as s
      have hYp : ∀ s, ∀ j ≤ l, 0 ≤ Yp s j := by
        intro s j hj
        by_cases hs : kk s = 0
        · simp only [Yp, ite_eq_left hs]; exact le_rfl
        · simp only [Yp, ite_eq_right hs]; exact (hX j hj).le
      have hap : ∀ s, ∀ j ≤ l, 0 ≤ ap s j := by
        intro s j hj
        by_cases hs : kk s = 0
        · simp only [ap, ite_eq_left hs]
          split_ifs
          · exact hT0 s
          · exact le_rfl
        · simp only [ap, ite_eq_right hs]; exact has0 s j hj
      have G0 : ∀ s, kk s = 0 → (Ladder.ofFn (Yp s) (ap s) l).L 0 = Ts s := by
        intro s hs
        simp only [Yp, ap, ite_eq_left hs, Ladder.L_ofFn, pow_zero, mul_one]
        rw [Finset.sum_ite_eq' (Finset.range (l + 1)) 0 (fun _ ↦ Ts s),
          ite_eq_left (Finset.mem_range.2 (Nat.succ_pos l))]
      have GK : ∀ s, kk s = 0 → ∀ m, 1 ≤ m → (Ladder.ofFn (Yp s) (ap s) l).L m = 0 := by
        intro s hs m hm
        simp only [Yp, ap, ite_eq_left hs, Ladder.L_ofFn]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [zero_pow (by omega), mul_zero]
      have G1 : ∀ s, kk s ≠ 0 → Ladder.ofFn (Yp s) (ap s) l = Ladder.ofFn X (as s) l := by grind
      have GA : ∀ s, (Ladder.ofFn (Yp s) (ap s) l).ampSum ≤ Ts s := by
        intro s
        by_cases hs : kk s = 0
        · exact (G0 s hs).le
        · rw [G1 s hs]; exact hAT s
      have GA0 : ∀ s, 0 ≤ (Ladder.ofFn (Yp s) (ap s) l).ampSum := fun s ↦ by
        rw [Ladder.ampSum_ofFn]
        exact Finset.sum_nonneg fun j hj ↦ hap s j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      have hfac : ∀ s, ‖iteratedDerivWithin (kk s) (fs s) (Icc a b) t‖ ≤
          Cs s (kk s) * (Ladder.ofFn (Yp s) (ap s) l).L (kk s) := by
        intro s
        by_cases hs : kk s = 0
        · rw [hs, iteratedDerivWithin_zero, G0 s hs]
          calc ‖fs s t‖ ≤ Ts s := ((h s).size t ht).trans (hST s)
            _ ≤ Cs s 0 * Ts s := le_mul_of_one_le_left (hT0 s) ((Cs s).one_le 0)
        · rw [G1 s hs]
          exact (h s).deriv_le (kk s) (Nat.pos_of_ne_zero hs) ((hkk_le s).trans hkn) t ht
      have hprod := Ladder.prod_L_ofFn_le Yp l hYp ap hap kk
      rw [hsum] at hprod
      calc ∏ s, ‖iteratedDerivWithin (kk s) (fs s) (Icc a b) t‖
          ≤ ∏ s, Cs s (kk s) * (Ladder.ofFn (Yp s) (ap s) l).L (kk s) :=
            Finset.prod_le_prod₀ (fun s _ ↦ norm_nonneg _) fun s _ ↦ hfac s
        _ = (∏ s, Cs s (kk s)) * ∏ s, (Ladder.ofFn (Yp s) (ap s) l).L (kk s) :=
          Finset.prod_mul_distrib
        _ ≤ (∏ s, Cs s (kk s)) * ∑ s,
            (∏ s' ∈ Finset.univ.erase s, (Ladder.ofFn (Yp s') (ap s') l).ampSum) *
              (Ladder.ofFn (Yp s) (ap s) l).L k :=
            mul_le_mul_of_nonneg_left hprod (Finset.prod_nonneg fun s _ ↦ (Cs s).nonneg _)
        _ ≤ (∏ s, Cs s (kk s)) * ∑ s,
            (∏ s' ∈ Finset.univ.erase s, Ts s') * (Ladder.ofFn X (as s) l).L k := by
            apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun s _ ↦ (Cs s).nonneg _)
            refine Finset.sum_le_sum fun s _ ↦ ?_
            by_cases hs : kk s = 0
            · rw [GK s hs k hk, mul_zero]
              exact mul_nonneg (hPT s) ((h s).wf.L_nonneg k)
            · rw [G1 s hs]
              refine mul_le_mul_of_nonneg_right ?_ ((h s).wf.L_nonneg k)
              exact Finset.prod_le_prod₀ (fun s' _ ↦ GA0 s') fun s' _ ↦ GA s'
    calc ∑ p ∈ (Finset.univ : Finset ι).sym k, ((p : Multiset ι).countPerms : ℝ) *
          ∏ s, ‖iteratedDerivWithin (Multiset.count s (p : Multiset ι)) (fs s) (Icc a b) t‖
        ≤ ∑ p ∈ (Finset.univ : Finset ι).sym k, ((p : Multiset ι).countPerms : ℝ) *
          ((∏ s, Cs s (Multiset.count s (p : Multiset ι))) *
            ∑ s, (∏ s' ∈ Finset.univ.erase s, Ts s') * (Ladder.ofFn X (as s) l).L k) := by
          refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine key (fun s ↦ Multiset.count s (p : Multiset ι)) ?_
          rw [Multiset.sum_count_eq_card (fun _ _ ↦ Finset.mem_univ _)]
          exact Sym.card_coe
      _ = (∑ p ∈ (Finset.univ : Finset ι).sym k, ((p : Multiset ι).countPerms : ℝ) *
            ∏ s, Cs s (Multiset.count s (p : Multiset ι))) *
          ∑ s, (∏ s' ∈ Finset.univ.erase s, Ts s') * (Ladder.ofFn X (as s) l).L k := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
      _ ≤ CSeq.convN Cs k * ∑ s,
          (∏ s' ∈ Finset.univ.erase s, Ts s') * (Ladder.ofFn X (as s) l).L k := by
          rw [CSeq.convN_apply]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hLout0

/-- The size bound of the product is at most the number of factors times the product of the
bounds. -/
theorem hatS_prod_ofFn_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Ss Ts : ι → ℝ} {X : ℕ → ℝ} {l : ℕ} {as : ι → ℕ → ℝ}
    (hS0 : ∀ s, 0 ≤ Ss s) (hT : ∀ s, hatS (Ss s) (Ladder.ofFn X (as s) l) ≤ Ts s) :
    hatS (∏ s, Ss s) (Ladder.ofFn X (fun j ↦ ∑ s, (∏ s' ∈ Finset.univ.erase s, Ts s') * as s j) l) ≤
      (Fintype.card ι : ℝ) * ∏ s, Ts s := by
  have hST : ∀ s, Ss s ≤ Ts s := fun s ↦ (le_hatS_left _ _).trans (hT s)
  have hT0 : ∀ s, 0 ≤ Ts s := fun s ↦ (hS0 s).trans (hST s)
  have hAT : ∀ s, (Ladder.ofFn X (as s) l).ampSum ≤ Ts s := fun s ↦ (le_hatS_right _ _).trans (hT s)
  have hP0 : 0 ≤ ∏ s, Ts s := Finset.prod_nonneg fun s _ ↦ hT0 s
  refine hatS_le ?_ ?_
  · calc ∏ s, Ss s ≤ ∏ s, Ts s := Finset.prod_le_prod₀ (fun s _ ↦ hS0 s) fun s _ ↦ hST s
      _ = 1 * ∏ s, Ts s := (one_mul _).symm
      _ ≤ (Fintype.card ι : ℝ) * ∏ s, Ts s :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Fintype.card_pos) hP0
  · rw [Ladder.ampSum, Ladder.L_ofFn_finsum]
    calc ∑ s, (∏ s' ∈ Finset.univ.erase s, Ts s') * (Ladder.ofFn X (as s) l).L 0
        ≤ ∑ s, (∏ s' ∈ Finset.univ.erase s, Ts s') * Ts s :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (hAT s) (Finset.prod_nonneg fun s' _ ↦ hT0 s')
      _ = ∑ s : ι, ∏ s', Ts s' := Finset.sum_congr rfl fun s _ ↦
          Finset.prod_erase_mul _ _ (Finset.mem_univ s)
      _ = (Fintype.card ι : ℝ) * ∏ s, Ts s := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end LadderMem

end AffineCore

end
