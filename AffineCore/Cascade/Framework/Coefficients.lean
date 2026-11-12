/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

public import AffineCore.Cascade.Framework.Classes

/-!
# Rules for the time coefficients

Closure properties of the class `TMem` of time coefficients: construction from derivative bounds
(`TMem.ofDerivBounds`, and `TMem.ofAllOrders` with an increasing amplitude sequence), monotonicity,
sums and constant multiples, and products by the Leibniz rule (`abs_iteratedDeriv_mul_le`,
`TMem.mul_of_vanishing`, which uses that one factor vanishes off a set where the other carries the
weight). Lifted coefficients times level functions are level functions (`YMem.tlift_mul`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.CascadeClasses

section TRules

/-- A coefficient smooth on the time domain with `|c^(b)| ≤ A Π^b` for `b ≤ n` is in `TMem` with
weight `1`. -/
theorem TMem.ofDerivBounds {D : Frame} {A : ℝ} {n : ℕ} {c : ℝ → ℝ} (hs : ContDiffOn ℝ ∞ c D.cdom)
    (hb : ∀ b ≤ n, ∀ t ∈ D.I, |iteratedDeriv b c t| ≤ A * D.piL ^ b) : TMem D (fun _ ↦ 1) A n c :=
  ⟨hs, fun b hb' t ht ↦ by simpa using hb b hb' t ht⟩

/-- A coefficient with bounded derivatives of every order on `[t_in, T_*)` is in `TMem` with weight
`1` at every order, for some increasing amplitudes `A n ≥ 1`. -/
theorem TMem.ofAllOrders {D : Frame} {c : ℝ → ℝ} (hs : ContDiffOn ℝ ∞ c D.cdom)
    (hb : ∀ b : ℕ, ∃ K : ℝ, ∀ t ∈ D.I, |iteratedDeriv b c t| ≤ K) :
    ∃ A : ℕ → ℝ, Monotone A ∧ (∀ n, 1 ≤ A n) ∧ ∀ n, TMem D (fun _ ↦ 1) (A n) n c := by
  classical
  choose K hK using hb
  refine ⟨fun n ↦ (Finset.range (n + 1)).sup' (by simp) (fun b ↦ max 1 (K b)), ?_, ?_, ?_⟩
  · intro m n hmn
    refine Finset.sup'_le _ _ (fun b hb ↦ ?_)
    exact Finset.le_sup' (fun b ↦ max 1 (K b))
        (Finset.mem_range.2 (by have := Finset.mem_range.1 hb; omega))
  · intro n
    exact le_trans (le_max_left 1 (K 0))
        (Finset.le_sup' (fun b ↦ max 1 (K b)) (Finset.mem_range.2 (by omega)))
  · intro n
    refine ⟨hs, fun b hbn t ht ↦ ?_⟩
    have h1 : |iteratedDeriv b c t| ≤ max 1 (K b) := (hK b t ht).trans (le_max_right _ _)
    have h2 : max 1 (K b) ≤ (Finset.range (n + 1)).sup' (by simp) (fun b ↦ max 1 (K b)) :=
      Finset.le_sup' (fun b ↦ max 1 (K b)) (Finset.mem_range.2 (Nat.lt_succ_of_le hbn))
    have h3 : (1 : ℝ) ≤ D.piL ^ b := one_le_pow₀ D.one_le_piL
    have h0 : 0 ≤ (Finset.range (n + 1)).sup' (by simp) (fun b ↦ max 1 (K b)) :=
      zero_le_one.trans ((le_max_left 1 (K 0)).trans
        (Finset.le_sup' (fun b ↦ max 1 (K b)) (Finset.mem_range.2 (by omega))))
    have h4 := mul_le_mul_of_nonneg_left h3 h0
    rw [mul_one] at h4
    simpa [mul_one] using (h1.trans h2).trans h4

/-- `TMem` is monotone in the amplitude and the order. -/
theorem TMem.mono {D : Frame} {ρ : ℝ → ℝ} {A A' : ℝ} {n n' : ℕ} {c : ℝ → ℝ} (h : TMem D ρ A n c)
    (hρ : ∀ t ∈ D.I, 0 ≤ ρ t) (hA : A ≤ A') (hn : n' ≤ n) :
    TMem D ρ A' n' c :=
  ⟨h.smooth, fun b hb t ht ↦ (h.bound b (hb.trans hn) t ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (hρ t ht))
      (pow_nonneg D.piL_pos.le _))⟩

/-- The amplitude of a coefficient class with a weight is nonnegative. -/
theorem TMem.amp_nonneg {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {c : ℝ → ℝ} (h : TMem D ρ A n c)
    (hρ : D.Weight ρ) : 0 ≤ A := by
  have := h.bound 0 (Nat.zero_le _) D.tin D.tin_mem_I
  simp only [iteratedDeriv_zero, pow_zero, mul_one] at this
  nlinarith [abs_nonneg (c D.tin), (hρ D.tin D.tin_mem_I).1]

/-- `TMem` is closed under sums. -/
theorem TMem.add {D : Frame} {ρ : ℝ → ℝ} {A B : ℝ} {n : ℕ} {c c' : ℝ → ℝ} (h : TMem D ρ A n c)
    (h' : TMem D ρ B n c') :
    TMem D ρ (A + B) n (fun t ↦ c t + c' t) := by
  refine ⟨h.smooth.add h'.smooth, fun b hb t ht ↦ ?_⟩
  have hck : ContDiffAt ℝ b c t :=
    ((h.smooth.contDiffAt (D.isOpen_cdom.mem_nhds (D.I_subset_cdom ht)))).of_le
    (by exact_mod_cast le_top)
  have hck' : ContDiffAt ℝ b c' t :=
    ((h'.smooth.contDiffAt (D.isOpen_cdom.mem_nhds (D.I_subset_cdom ht)))).of_le
    (by exact_mod_cast le_top)
  rw [show (fun t ↦ c t + c' t) = c + c' from rfl, iteratedDeriv_add hck hck']
  calc |iteratedDeriv b c t + iteratedDeriv b c' t| ≤ |iteratedDeriv b c t| +
        |iteratedDeriv b c' t| :=
        abs_add_le _ _
    _ ≤ A * ρ t * D.piL ^ b + B * ρ t * D.piL ^ b :=
      add_le_add (h.bound b hb t ht) (h'.bound b hb t ht)
    _ = (A + B) * ρ t * D.piL ^ b := by ring

/-- `TMem` is closed under constant multiples, the amplitude scaled by `|k|`. -/
theorem TMem.const_mul {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {c : ℝ → ℝ} (h : TMem D ρ A n c)
    (k : ℝ) : TMem D ρ (|k| * A) n (fun t ↦ k * c t) := by
  refine ⟨contDiffOn_const.mul h.smooth, fun b hb t ht ↦ ?_⟩
  rw [show (fun t ↦ k * c t) = k • c from rfl, iteratedDeriv_const_smul_field]
  simp only [smul_eq_mul, abs_mul]
  calc |k| * |iteratedDeriv b c t| ≤ |k| * (A * ρ t * D.piL ^ b) :=
        mul_le_mul_of_nonneg_left (h.bound b hb t ht) (abs_nonneg k)
    _ = |k| * A * ρ t * D.piL ^ b := by ring

/-- The word of `b` time letters. -/
def tword (b : ℕ) : List Ltr := List.replicate b Ltr.t

/-- `tword b` has length `b`. -/
@[simp] private theorem length_tword (b : ℕ) : (tword b).length = b := by simp [tword]
/-- `tword b` has `b` time letters. -/
@[simp] private theorem nt_tword (b : ℕ) : nt (tword b) = b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [tword, List.replicate_succ, nt_cons] at ih ⊢; simpa [tword] using ih
/-- `tword b` has no slow letters. -/
@[simp] theorem na_tword (b : ℕ) : na (tword b) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => simpa [tword, List.replicate_succ, na_cons] using ih

/-- The point `(t, 0, 0)` of `P3`. -/
def tpt (t : ℝ) : P3 := (t, (0 : ℝ), (0 : R2))

/-- `(t, 0, 0)` lies in the slab for `t` in the time domain. -/
private theorem tpt_mem_slab {D : Frame} {t : ℝ} (ht : t ∈ D.cdom) : tpt t ∈ D.slab := ht

/-- Leibniz bound: if `|c^(j)| ≤ a Π^j` and `|c'^(j)| ≤ a' Π^j` for `j ≤ b` at `t`, then
`|(c c')^(b)(t)| ≤ 2^b a a' Π^b`. -/
private theorem abs_iteratedDeriv_mul_le {D : Frame} {c c' : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c D.cdom)
    (hc' : ContDiffOn ℝ ∞ c' D.cdom)
    {t : ℝ} (ht : t ∈ D.cdom) {b : ℕ} {a a' : ℝ}
    (h1 : ∀ j ≤ b, |iteratedDeriv j c t| ≤ a * D.piL ^ j)
    (h2 : ∀ j ≤ b, |iteratedDeriv j c' t| ≤ a' * D.piL ^ j) :
    |iteratedDeriv b (c * c') t| ≤ 2 ^ b * a * a' * D.piL ^ b := by
  have hx : tpt t ∈ D.slab := tpt_mem_slab ht
  have hprod : ContDiffOn ℝ ∞ (c * c') D.cdom := hc.mul hc'
  have e0 : iteratedDeriv b (c * c') t = iter (tword b) (tlift (c * c')) (tpt t) := by
    have := iter_tlift hprod (tword b) hx
    rw [ite_eq_left (by simp)] at this
    rw [this]
    simp [tlift, tpt]
  have e1 : iter (tword b) (tlift (c * c')) (tpt t)
      = pairSum (ContinuousLinearMap.mul ℝ ℝ) (splits (tword b)) (tlift c) (tlift c') (tpt t) := by
    have := iter_mul D.isOpen_slab (contDiffOn_tlift hc) (contDiffOn_tlift hc') (tword b) hx
    exact this
  rw [e0, e1, ← Real.norm_eq_abs]
  have hM : ∀ p ∈ splits (tword b),
      ‖(ContinuousLinearMap.mul ℝ ℝ) (iter p.1 (tlift c) (tpt t)) (iter p.2 (tlift c') (tpt t))‖
        ≤ a * a' * D.piL ^ b := by
    intro p hp
    obtain ⟨hnt, -, hna, hlen⟩ := mem_splits_counts hp
    simp only [nt_tword, na_tword, length_tword] at hnt hna hlen
    have hu : nt p.1 = p.1.length := by have := nt_le_length p.1; have := nt_le_length p.2; omega
    have hv : nt p.2 = p.2.length := by have := nt_le_length p.1; have := nt_le_length p.2; omega
    rw [iter_tlift hc p.1 hx, iter_tlift hc' p.2 hx, ite_eq_left hu, ite_eq_left hv]
    simp only [tlift, tpt, ContinuousLinearMap.mul_apply', norm_mul, Real.norm_eq_abs]
    calc |iteratedDeriv p.1.length c t| * |iteratedDeriv p.2.length c' t|
        ≤ (a * D.piL ^ p.1.length) * (a' * D.piL ^ p.2.length) :=
          mul_le_mul (h1 _ (by omega)) (h2 _ (by omega)) (abs_nonneg _)
            ((abs_nonneg _).trans (h1 _ (by omega)))
      _ = a * a' * D.piL ^ b := by rw [← hlen, pow_add]; ring
  have := norm_pairSum_le (ContinuousLinearMap.mul ℝ ℝ) (splits (tword b)) (tlift c)
      (tlift c') (tpt t) _ hM
  rw [length_splits, length_tword] at this
  refine this.trans (le_of_eq ?_)
  push_cast; ring

/-- Product of coefficients: if `c` has derivatives bounded by `A Π^j` that vanish off `S`, and `c'`
has weighted bounds `B ρ Π^j` on `S`, then `c c'` is in `TMem` with weight `ρ` and amplitude
`2^n A B`. -/
theorem TMem.mul_of_vanishing {D : Frame} {ρ : ℝ → ℝ} {A B : ℝ} {n : ℕ} {c c' : ℝ → ℝ}
    (hs : ContDiffOn ℝ ∞ c D.cdom) (hs' : ContDiffOn ℝ ∞ c' D.cdom)
    (S : Set ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : ∀ t ∈ D.I, 0 ≤ ρ t)
    (h1 : ∀ j ≤ n, ∀ t ∈ D.I, |iteratedDeriv j c t| ≤ A * D.piL ^ j)
    (h1z : ∀ j ≤ n, ∀ t ∈ D.I, t ∉ S → iteratedDeriv j c t = 0)
    (h2 : ∀ j ≤ n, ∀ t ∈ D.I, t ∈ S → |iteratedDeriv j c' t| ≤ B * ρ t * D.piL ^ j) :
    TMem D ρ (2 ^ n * A * B) n (c * c') := by
  refine ⟨hs.mul hs', fun b hb t ht ↦ ?_⟩
  by_cases htS : t ∈ S
  · have := abs_iteratedDeriv_mul_le hs hs' (D.I_subset_cdom ht) (b := b) (a' := B * ρ t)
      (fun j hj ↦ h1 j (hj.trans hb) t ht)
      (fun j hj ↦ by have := h2 j (hj.trans hb) t ht htS; linarith)
    refine this.trans ?_
    have hpow : (2 : ℝ) ^ b ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hb
    have h0 : 0 ≤ A * (B * ρ t) * D.piL ^ b :=
      mul_nonneg (mul_nonneg hA (mul_nonneg hB (hρ t ht))) (pow_nonneg D.piL_pos.le _)
    calc 2 ^ b * A * (B * ρ t) * D.piL ^ b = 2 ^ b * (A * (B * ρ t) * D.piL ^ b) := by ring
      _ ≤ 2 ^ n * (A * (B * ρ t) * D.piL ^ b) := mul_le_mul_of_nonneg_right hpow h0
      _ = 2 ^ n * A * B * ρ t * D.piL ^ b := by ring
  · obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ j ≤ b, |iteratedDeriv j c' t| ≤ M * D.piL ^ j := by
      refine ⟨(Finset.range (b + 1)).sup' (by simp) (fun j ↦ |iteratedDeriv j c' t|), fun j hj ↦ ?_⟩
      have h1' : |iteratedDeriv j c' t| ≤ (Finset.range (b + 1)).sup' (by simp) (fun j ↦
          |iteratedDeriv j c' t|) :=
        Finset.le_sup' (fun j ↦ |iteratedDeriv j c' t|) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      have hP : (1 : ℝ) ≤ D.piL ^ j := one_le_pow₀ D.one_le_piL
      have h0 : 0 ≤ (Finset.range (b + 1)).sup' (by simp) (fun j ↦ |iteratedDeriv j c' t|) :=
        (abs_nonneg _).trans h1'
      nlinarith
    have := abs_iteratedDeriv_mul_le hs hs' (D.I_subset_cdom ht) (b := b) (a := 0)
      (fun j hj ↦ by grind)
      hM
    refine this.trans ?_
    have : 0 ≤ 2 ^ n * A * B * ρ t * D.piL ^ b :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA) hB) (hρ t ht))
        (pow_nonneg D.piL_pos.le _)
    simpa using this

/-- A coefficient of weight `1` times a zero-mean `wt`-weighted level function is a zero-mean
`wt`-weighted level function, amplitude `2^n A_c A`. -/
theorem Y0Mem.tlift_mul {D : Frame} {A : ℝ} {n : ℕ} {c : ℝ → ℝ} {φ : P3 → ℝ} {Ac : ℝ}
    (hc : TMem D (fun _ ↦ 1) Ac n c) (hAc : 0 ≤ Ac)
    (h : Y0Mem D D.wt A n φ) : Y0Mem D D.wt (2 ^ n * Ac * A) n (fun x ↦ c x.1 * φ x) :=
  ⟨(hc.toYBnd (fun _ _ ↦ zero_le_one) hAc).sharp_mul_wt h.toYMem hAc, fun x hx ↦ by
    have := smean_sIndep_mul (tlift_sIndep c) φ x
    simp only [tlift] at this
    rw [this, h.mean_zero x hx, mul_zero]⟩

/-- A coefficient of weight `1` times a `wt`-weighted level function is a `wt`-weighted level
function, amplitude `2^n A_c A`. -/
theorem YMem.tlift_mul {D : Frame} {A : ℝ} {n : ℕ} {c : ℝ → ℝ} {φ : P3 → ℝ} {Ac : ℝ}
    (hc : TMem D (fun _ ↦ 1) Ac n c) (hAc : 0 ≤ Ac)
    (h : YMem D D.wt A n φ) : YMem D D.wt (2 ^ n * Ac * A) n (fun x ↦ c x.1 * φ x) :=
  (hc.toYBnd (fun _ _ ↦ zero_le_one) hAc).sharp_mul_wt h hAc

/-- A coefficient of weight `1` times a level function of weight `1` is a level function of weight
`1`, amplitude `2^n A_c A`. -/
theorem YMem.tlift_mul_sharp {D : Frame} {A : ℝ} {n : ℕ} {c : ℝ → ℝ} {φ : P3 → ℝ} {Ac : ℝ}
    (hc : TMem D (fun _ ↦ 1) Ac n c) (hAc : 0 ≤ Ac)
    (h : YMem D (fun _ ↦ 1) A n φ) : YMem D (fun _ ↦ 1) (2 ^ n * Ac * A) n (fun x ↦ c x.1 * φ x) :=
  (hc.toYBnd (fun _ _ ↦ zero_le_one) hAc).sharp_mul_sharp h hAc

end TRules

end AffineCore.CascadeClasses
