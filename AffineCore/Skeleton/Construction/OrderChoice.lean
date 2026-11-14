/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Schedule

/-!
# The choice of the order of a stage, Lemma 5.9

The number of derivatives that stage `m` controls is `kOfMaster P N1 K m`, the largest
`k ≤ Q_m / 120` whose master threshold `K k` is at most `log N_m`. Lemma 5.9
(`kOfMaster_greatest_mono_tendsto`) says that this choice has the defining property, is
nondecreasing in `m` and tends to infinity, using that the frequencies `N_m` grow
(`mul_log_le_log_N`: `log N_m ≥ m log N_1`).
-/

public section

noncomputable section

namespace AffineCore.Construction.Cascade.OrderChoice

open Filter

/-- The chosen order is at most `Q_m / 120`. -/
private theorem kOfMaster_le (P : DesignParams) (N1 : ℝ) (K : ℕ → ℝ) (m : ℕ) :
    kOfMaster P N1 K m ≤ Q P m / 120 :=
  Nat.findGreatest_le _

/-- The chosen orders are admissible. -/
theorem kOfMaster_admissible (P : DesignParams) (N1 : ℝ) (K : ℕ → ℝ) :
    KAdmissible P (kOfMaster P N1 K) :=
  fun m _ ↦ kOfMaster_le P N1 K m

/-- Every `k ≤ Q_m / 120` with `K k ≤ log N_m` is at most the chosen order. -/
private theorem le_kOfMaster (P : DesignParams) (N1 : ℝ) (K : ℕ → ℝ) (m : ℕ) {k : ℕ}
    (hk : k ≤ Q P m / 120) (hK : K k ≤ Real.log (N P N1 m)) : k ≤ kOfMaster P N1 K m :=
  Nat.le_findGreatest hk hK

/-- If some `k ≤ Q_m / 120` has `K k ≤ log N_m`, the chosen order has it too. -/
private theorem kOfMaster_spec (P : DesignParams) (N1 : ℝ) (K : ℕ → ℝ) (m : ℕ) {k : ℕ}
    (hk : k ≤ Q P m / 120) (hK : K k ≤ Real.log (N P N1 m)) :
    K (kOfMaster P N1 K m) ≤ Real.log (N P N1 m) :=
  Nat.findGreatest_spec (P := fun j ↦ K j ≤ Real.log (N P N1 m)) hk hK

/-- The exponents `Q_m = q0 + m` are nondecreasing. -/
private theorem Q_mono (P : DesignParams) : Monotone (Q P) :=
  fun _ _ h ↦ Nat.add_le_add_left h _

/-- The first frequency of the tower is `N1`. -/
theorem N_one (P : DesignParams) (N1 : ℝ) : N P N1 1 = N1 := by rfl

/-- `N_(m+2) = N_(m+1)^(Q_(m+2))`. -/
theorem N_succ_succ (P : DesignParams) (N1 : ℝ) (m : ℕ) :
    N P N1 (m + 2) = N P N1 (m + 1) ^ Q P (m + 2) := by rfl

/-- All frequencies from the first on are at least 1 when `N1 ≥ 1`. -/
theorem one_le_N (P : DesignParams) {N1 : ℝ} (h1 : 1 ≤ N1) : ∀ m : ℕ, 1 ≤ m → 1 ≤ N P N1 m
  | 0, h => (Nat.not_succ_le_zero 0 h).elim
  | 1, _ => by rw [N_one]; exact h1
  | m + 2, _ => by
    rw [N_succ_succ]
    exact one_le_pow₀ (one_le_N P h1 (m + 1) (Nat.succ_pos m))

/-- All frequencies from the first on are positive when `N1 > 0`. -/
theorem N_pos (P : DesignParams) {N1 : ℝ} (h : 0 < N1) : ∀ m : ℕ, 1 ≤ m → 0 < N P N1 m
  | 0, h0 => (Nat.not_succ_le_zero 0 h0).elim
  | 1, _ => by rw [N_one]; exact h
  | m + 2, _ => by
    rw [N_succ_succ]
    exact pow_pos (N_pos P h (m + 1) (Nat.succ_pos m)) _

/-- The frequencies from the first on are nondecreasing step by step. -/
private theorem N_le_succ (P : DesignParams) {N1 : ℝ} (h1 : 1 ≤ N1) : ∀ m : ℕ, 1 ≤ m →
    N P N1 m ≤ N P N1 (m + 1)
  | 0, h => (Nat.not_succ_le_zero 0 h).elim
  | m + 1, _ => by
    rw [N_succ_succ]
    exact le_self_pow₀ (one_le_N P h1 (m + 1) (Nat.succ_pos m))
        (Nat.pos_iff_ne_zero.1 (Nat.succ_pos _ |>.trans_le (Nat.le_add_left _ _)))

/-- The frequencies from the first on are nondecreasing. -/
theorem N_mono (P : DesignParams) {N1 : ℝ} (h1 : 1 ≤ N1) {m m' : ℕ} (hm : 1 ≤ m) (h : m ≤ m') :
    N P N1 m ≤ N P N1 m' := by
  induction h with
  | refl => exact le_rfl
  | step h ih => exact ih.trans (N_le_succ P h1 _ (hm.trans h))

/-- Every frequency `N_k` with `k ≥ 1` is at least `N₁`. -/
theorem N1_le_N (P : DesignParams) {N1 : ℝ} (h1 : 1 ≤ N1) {k : ℕ} (hk : 1 ≤ k) :
    N1 ≤ N P N1 k :=
  (N_one P N1).symm.le.trans (N_mono P h1 (le_refl 1) hk)

/-- For `N₁ > 1`, every frequency `N_{j+1}` of the tower exceeds `1`. -/
theorem one_lt_N_succ (P : DesignParams) {N1 : ℝ} (h : 1 < N1) : ∀ j : ℕ, 1 < N P N1 (j + 1) :=
  fun j ↦ h.trans_le (N1_le_N P h.le (Nat.le_add_left 1 j))

/-- The logarithms of the frequencies from the first on are nondecreasing. -/
private theorem log_N_mono (P : DesignParams) {N1 : ℝ} (h1 : 1 ≤ N1) {m m' : ℕ} (hm : 1 ≤ m)
    (h : m ≤ m') :
    Real.log (N P N1 m) ≤ Real.log (N P N1 m') :=
  Real.log_le_log (one_pos.trans_le (one_le_N P h1 m hm)) (N_mono P h1 hm h)

/-- `m log N1 ≤ log N_m` for `m ≥ 1`. -/
private theorem mul_log_le_log_N (P : DesignParams) {N1 : ℝ} (h1 : 1 ≤ N1) :
    ∀ m : ℕ, 1 ≤ m → (m : ℝ) * Real.log N1 ≤ Real.log (N P N1 m)
  | 0, h => (Nat.not_succ_le_zero 0 h).elim
  | 1, _ => by rw [N_one]; simp
  | m + 2, _ => by
    rw [N_succ_succ, Real.log_pow]
    have hQ : ((m + 2 : ℕ) : ℝ) ≤ (Q P (m + 2) : ℝ) := by
      exact_mod_cast Nat.le_add_left (m + 2) P.q0
    have hL : Real.log N1 ≤ Real.log (N P N1 (m + 1)) := by
      rw [← N_one P N1]; exact log_N_mono P h1 le_rfl (Nat.le_add_left 1 m)
    exact mul_le_mul hQ hL (Real.log_nonneg h1) (Nat.cast_nonneg _)

/-- If `K 0 ≤ log N1`, the chosen order satisfies `K k_m ≤ log N_m` at every stage `m ≥ 1`. -/
private theorem K_kOfMaster_le (P : DesignParams) {N1 : ℝ} (K : ℕ → ℝ) (h1 : 1 ≤ N1)
    (h0 : K 0 ≤ Real.log N1) (m : ℕ) (hm : 1 ≤ m) :
    K (kOfMaster P N1 K m) ≤ Real.log (N P N1 m) :=
  kOfMaster_spec P N1 K m (Nat.zero_le _)
    (h0.trans (by rw [← N_one P N1]; exact log_N_mono P h1 le_rfl hm))

/-- The chosen order is nondecreasing in the stage. -/
private theorem kOfMaster_mono (P : DesignParams) {N1 : ℝ} (K : ℕ → ℝ) (h1 : 1 ≤ N1) {m m' : ℕ}
    (hm : 1 ≤ m) (h : m ≤ m') : kOfMaster P N1 K m ≤ kOfMaster P N1 K m' :=
  Nat.findGreatest_mono (fun _ hj ↦ hj.trans (log_N_mono P h1 hm h))
    (Nat.div_le_div_right (Q_mono P h))

/-- For `N1 > 1` the chosen order eventually exceeds any given `k0`. -/
private theorem exists_le_kOfMaster (P : DesignParams) {N1 : ℝ} (K : ℕ → ℝ) (h1 : 1 < N1) (k0 : ℕ) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → k0 ≤ kOfMaster P N1 K m := by
  have hlog : 0 < Real.log N1 := Real.log_pos h1
  obtain ⟨n, hn⟩ := exists_nat_ge (K k0 / Real.log N1)
  refine ⟨max (max n 1) (120 * k0), fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right n 1) ((le_max_left _ _).trans hm)
  have hmn : n ≤ m := le_trans (le_max_left n 1) ((le_max_left _ _).trans hm)
  have hmk : 120 * k0 ≤ m := (le_max_right _ _).trans hm
  refine le_kOfMaster P N1 K m ?_ ?_
  · rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
    unfold Q
    omega
  · have hK : K k0 ≤ (n : ℝ) * Real.log N1 := (div_le_iff₀ hlog).1 hn
    calc K k0 ≤ (n : ℝ) * Real.log N1 := hK
      _ ≤ (m : ℝ) * Real.log N1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hlog.le
      _ ≤ Real.log (N P N1 m) := mul_log_le_log_N P h1.le m hm1

/-- For `N1 > 1` the chosen order tends to infinity. -/
private theorem tendsto_kOfMaster (P : DesignParams) {N1 : ℝ} (K : ℕ → ℝ) (h1 : 1 < N1) :
    Tendsto (kOfMaster P N1 K) atTop atTop :=
  tendsto_atTop_atTop.2 fun k0 ↦ exists_le_kOfMaster P K h1 k0

/-- Lemma 5.9: for `N1 > 1` and `K 0 ≤ log N1`, at every stage `m ≥ 1` the chosen order satisfies
`K k_m ≤ log N_m`, `k_m ≤ Q_m / 120` and is the largest such `k`, it is nondecreasing in `m`, and it
tends to infinity. -/
theorem kOfMaster_greatest_mono_tendsto (P : DesignParams) (N1 : ℝ) (K : ℕ → ℝ) (h1 : 1 < N1)
    (h0 : K 0 ≤ Real.log N1) :
    (∀ m : ℕ, 1 ≤ m →
        K (kOfMaster P N1 K m) ≤ Real.log (N P N1 m) ∧ kOfMaster P N1 K m ≤ Q P m / 120 ∧
          ∀ k : ℕ, k ≤ Q P m / 120 → K k ≤ Real.log (N P N1 m) → k ≤ kOfMaster P N1 K m) ∧
      (∀ m m' : ℕ, 1 ≤ m → m ≤ m' → kOfMaster P N1 K m ≤ kOfMaster P N1 K m') ∧
      Tendsto (kOfMaster P N1 K) atTop atTop :=
  ⟨fun m hm ↦ ⟨K_kOfMaster_le P K h1.le h0 m hm, kOfMaster_le P N1 K m,
      fun _ hk hK ↦ le_kOfMaster P N1 K m hk hK⟩,
    fun _ _ hm h ↦ kOfMaster_mono P K h1.le hm h,
    tendsto_kOfMaster P K h1⟩

end AffineCore.Construction.Cascade.OrderChoice
