/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Framework.Ladder.LinearSystem
public import AffineCore.Gauge.Framework.Ladder.Locality
public import AffineCore.Gauge.Framework.Ladder.MasterRows

/-!
# The step constants of the master induction

The explicit step constants `Phi env r n c` of the master induction for Theorem A, one for each row
of Proposition 4.11. They are built from an environment `Env` (a base constant sequence `ν`, the
windows, the Theorem A letters, the design and `ε`) through the letter gauge `g = letterGauge W A P`
and `ρ = g^8`. `B env C` closes `C` under the operations the rows use: the maximum with `ν`, `bell`
and composition with the outer functions `tan`, `sec`, `arcsin` and `exp` through `Kout`. `E env C`
adds the convolutions for products of two, three and five factors.

Each `Phi` is `ρ` times `E` of the constants so far, read at order `n` or at the spliced order
`n + 1` when the row needs rows already raised. All of them are index local (`Phi_indexLocal`), so
`AffineCore.Gauge.Framework.Ladder.MasterInduction` applies to them. The `LeUpTo` lemmas compare
constant sequences up to an order and feed the closing inequalities of the rows.
-/

public section

noncomputable section
open Set

namespace AffineCore

namespace MasterPhi

open LadderAux

/-- The environment of the step constants. -/
structure Env where
  /-- The base constant sequence `ν`. -/
  nu : CSeq
  /-- The windows of Lemma S. -/
  W : StageWindows
  /-- The Theorem A letters. -/
  A : TimeRegularity.Letters
  /-- The design. -/
  P : DesignParams
  /-- The error size `ε`. -/
  eps : ℝ

/-- The letter gauge of the environment. -/
@[expose] def gauge (env : Env) : ℝ := letterGauge env.W env.A env.P

/-- The letter gauge is at least `2`. -/
theorem two_le_gauge (env : Env) : 2 ≤ gauge env := by
  unfold gauge letterGauge TimeRegularity.letterGauge
  nlinarith [sq_nonneg env.W.CW, sq_nonneg env.W.Cvth, sq_nonneg env.W.Cphi,
    sq_nonneg env.W.zetaHi, sq_nonneg env.W.zetaLo⁻¹, sq_nonneg env.W.COmHat,
      sq_nonneg env.W.rhoPlus,
    sq_nonneg env.W.CWall,
    sq_nonneg env.A.cUnit, sq_nonneg env.A.cQ,
    sq_nonneg env.A.cZetaDer, sq_nonneg env.A.cCross,
    sq_nonneg env.P.cLam, sq_nonneg env.P.cLam⁻¹, sq_nonneg env.P.zPlus,
    sq_nonneg env.P.psiPlus, sq_nonneg env.P.sStar, sq_nonneg env.P.Lambda1, sq_nonneg env.P.H2]

/-- `ρ = g^8`, the factor of every step constant. -/
@[expose] def rho (env : Env) : ℝ := gauge env ^ 8

/-- `ρ ≥ 1`. -/
theorem one_le_rho (env : Env) : (1 : ℝ) ≤ rho env :=
  one_le_pow₀ (by linarith [two_le_gauge env])

/-- `ρ ≥ 0`. -/
theorem rho_nonneg (env : Env) : (0 : ℝ) ≤ rho env := zero_le_one.trans (one_le_rho env)

/-- `x ≤ 1 + x²`. -/
theorem le_one_add_sq (x : ℝ) : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1), sq_nonneg x]

/-- Weights of the outer functions: `(2 g)^r` times the largest of the derivative suprema of `tan`,
`sec` and `arcsin` on `[-1/2, 1/2]` and `e^(ρ+)`. -/
@[expose] def Kout (env : Env) (r : ℕ) : ℝ :=
  (2 * gauge env) ^ r *
    max (max (derivSup Real.tan (Icc (-(1 / 2)) (1 / 2)) r)
        (derivSup (fun x ↦ (Real.cos x)⁻¹) (Icc (-(1 / 2)) (1 / 2)) r))
      (max (derivSup Real.arcsin (Icc (-(1 / 2)) (1 / 2)) r) (Real.exp env.W.rhoPlus))

/-- `C` maxed with `ν`. -/
@[expose] def base (nu C : CSeq) : CSeq := C.max nu

/-- `C` closed under `bell` and composition with the outer functions. -/
@[expose] def B (env : Env) (C : CSeq) : CSeq :=
  ((base env.nu C).max (base env.nu C).bell).max ((base env.nu C).compWith (Kout env))

/-- `B env C` closed under the convolutions for two, three and five factors. -/
@[expose] def E (env : Env) (C : CSeq) : CSeq :=
  (((B env C).max (CSeq.convN fun _ : Fin 2 ↦ B env C)).max
    (CSeq.convN fun _ : Fin 3 ↦ B env C)).max (CSeq.convN fun _ : Fin 5 ↦ B env C)

/-- Arbitrary bounds turned into a constant sequence. -/
def seq (c : ℕ → ℝ) : CSeq := CSeq.ofBounds c

/-- Step constant of row `E1`: `ρ E(c)` at order `n`. -/
@[expose] def PhiE1 (env : Env) (n : ℕ) (c : ℕ → ℝ) : ℝ := rho env * E env (seq c) n

/-- Step constant of row `E2rho`: `ρ E(c)` at order `n`. -/
@[expose] def PhiE2rho (env : Env) (n : ℕ) (c : ℕ → ℝ) : ℝ := rho env * E env (seq c) n

/-- The constants `c` spliced with the value `x` at order `n + 1`. -/
@[expose] def spliced (x : ℝ) (n : ℕ) (c : ℕ → ℝ) : CSeq := stepSeq (seq c) n x

/-- Step constant of row `E2zeta`: `ρ E` of the constants spliced with the `E2rho` step, at order
`n + 1`. -/
@[expose] def PhiE2zeta (env : Env) (n : ℕ) (c : ℕ → ℝ) : ℝ :=
  rho env * E env (spliced (PhiE2rho env n c) n c) (n + 1)

/-- Step constant of row `E3`: `ρ E(c)` at order `n`. -/
@[expose] def PhiE3 (env : Env) (n : ℕ) (c : ℕ → ℝ) : ℝ := rho env * E env (seq c) n

/-- Step constant of row `E4`: `ρ E(c)` at order `n`. -/
@[expose] def PhiE4 (env : Env) (n : ℕ) (c : ℕ → ℝ) : ℝ := rho env * E env (seq c) n

/-- Step constant of row `E5`: `ρ` times `E(c)` at `n` plus `E (E ...)` of the constants spliced
with the `E2zeta` step at `n + 1`. -/
@[expose] def PhiE5 (env : Env) (n : ℕ) (c : ℕ → ℝ) : ℝ :=
  rho env * (E env (seq c) n + E env (E env (spliced (PhiE2zeta env n c) n c)) (n + 1))

/-- Step constant of row `E6`: the linear-system constant `D_{n+1}(0)` of the coefficients `ρ E(c)`,
times `ρ^(n+1)`. -/
@[expose] def PhiE6 (env : Env) (n : ℕ) (c : ℕ → ℝ) : ℝ :=
  Dconst (fun i ↦ rho env * E env (seq c) i) (n + 1) 0 * rho env ^ (n + 1)

/-- The maximum of the step constants of the primary rows `E1` to `E6`. -/
@[expose] def PhiPrimary (env : Env) (n : ℕ) (c : ℕ → ℝ) : ℝ :=
  max (max (max (PhiE1 env n c) (PhiE2rho env n c)) (max (PhiE2zeta env n c) (PhiE3 env n c)))
    (max (max (PhiE4 env n c) (PhiE5 env n c)) (PhiE6 env n c))

/-- Step constant of row `E7theta`: `ρ E` of the constants spliced with the primary maximum, at
`n + 1`. -/
@[expose] def PhiE7theta (env : Env) (n : ℕ) (c : ℕ → ℝ) : ℝ :=
  rho env * E env (spliced (PhiPrimary env n c) n c) (n + 1)

/-- Step constant of row `E7A`: `ρ E` of the constants spliced with the primary maximum, at
`n + 1`. -/
@[expose] def PhiE7A (env : Env) (n : ℕ) (c : ℕ → ℝ) : ℝ :=
  rho env * E env (spliced (PhiPrimary env n c) n c) (n + 1)

/-- Step constant of row `E7G`: `ρ E` of the constants spliced with the larger of the `E7A` and
`E7theta` steps, at `n + 1`. -/
@[expose] def PhiE7G (env : Env) (n : ℕ) (c : ℕ → ℝ) : ℝ :=
  rho env * E env (spliced (max (PhiE7A env n c) (PhiE7theta env n c)) n c) (n + 1)

/-- Step constant of row `E7psi`: `ρ` times the larger of the `E7theta` and `E5` steps. -/
@[expose] def PhiE7psi (env : Env) (n : ℕ) (c : ℕ → ℝ) : ℝ :=
  rho env * max (PhiE7theta env n c) (PhiE5 env n c)

/-- The step constants by row. -/
@[expose] def Phi (env : Env) : RowName → ℕ → (ℕ → ℝ) → ℝ
  | .E1 => PhiE1 env
  | .E2rho => PhiE2rho env
  | .E2zeta => PhiE2zeta env
  | .E3 => PhiE3 env
  | .E4 => PhiE4 env
  | .E5 => PhiE5 env
  | .E6 => PhiE6 env
  | .E7theta => PhiE7theta env
  | .E7A => PhiE7A env
  | .E7G => PhiE7G env
  | .E7psi => PhiE7psi env

open CSeq

/-- Bounds that agree up to `n` give constant sequences that agree up to `n`. -/
private theorem agree_seq {n : ℕ} {c c' : ℕ → ℝ} (h : ∀ i ≤ n, c i = c' i) :
    AgreeUpTo (seq c) (seq c') n :=
  AgreeUpTo.ofBounds h

/-- `base` preserves agreement up to `n`. -/
private theorem agree_base {nu C C' : CSeq} {n : ℕ} (h : AgreeUpTo C C' n) :
    AgreeUpTo (base nu C) (base nu C') n :=
  h.max (AgreeUpTo.refl nu n)

/-- `B` preserves agreement up to `n`. -/
private theorem agree_B {env : Env} {C C' : CSeq} {n : ℕ} (h : AgreeUpTo C C' n) :
    AgreeUpTo (B env C) (B env C') n :=
  ((agree_base h).max (agree_base h).bell).max ((agree_base h).compWith _)

/-- `E` preserves agreement up to `n`. -/
private theorem agree_E {env : Env} {C C' : CSeq} {n : ℕ} (h : AgreeUpTo C C' n) :
    AgreeUpTo (E env C) (E env C') n :=
  (((agree_B h).max (AgreeUpTo.convN fun _ ↦ agree_B h)).max
    (AgreeUpTo.convN fun _ ↦ agree_B h)).max (AgreeUpTo.convN fun _ ↦ agree_B h)

/-- Splicing preserves agreement, one order further. -/
private theorem agree_spliced {x : ℝ} {n : ℕ} {c c' : ℕ → ℝ} (h : ∀ i ≤ n, c i = c' i) :
    AgreeUpTo (spliced x n c) (spliced x n c') (n + 1) := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with hlt | rfl
  · have hi' : i ≤ n := Nat.lt_succ_iff.1 hlt
    rw [spliced, spliced, stepSeq_apply_of_le _ _ hi', stepSeq_apply_of_le _ _ hi']
    exact agree_seq h i hi'
  · rw [spliced, spliced, stepSeq_apply_succ, stepSeq_apply_succ]

/-- The linear-system constants `Dconst` depend only on the coefficients up to the order used. -/
private theorem Dconst_congr {c c' : ℕ → ℝ} {N : ℕ} (h : ∀ i ≤ N, c i = c' i) :
    ∀ j i, i + j ≤ N + 1 → Dconst c j i = Dconst c' j i := by
  intro j
  induction j with
  | zero => intro i _; rfl
  | succ j ih =>
    intro i hij
    rw [Dconst_succ, Dconst_succ, ih (i + 1) (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hai : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    rw [ih a (by omega), h (i - a) (by omega)]

/-- `PhiE1` is index local. -/
private theorem PhiE1_local (env : Env) : IndexLocal (PhiE1 env) := fun n _ _ h ↦ by
  unfold PhiE1; rw [(agree_E (agree_seq h)).apply_eq]

/-- `PhiE2rho` is index local. -/
private theorem PhiE2rho_local (env : Env) : IndexLocal (PhiE2rho env) := fun n _ _ h ↦ by
  unfold PhiE2rho; rw [(agree_E (agree_seq h)).apply_eq]

/-- `PhiE3` is index local. -/
private theorem PhiE3_local (env : Env) : IndexLocal (PhiE3 env) := fun n _ _ h ↦ by
  unfold PhiE3; rw [(agree_E (agree_seq h)).apply_eq]

/-- `PhiE4` is index local. -/
private theorem PhiE4_local (env : Env) : IndexLocal (PhiE4 env) := fun n _ _ h ↦ by
  unfold PhiE4; rw [(agree_E (agree_seq h)).apply_eq]

/-- `PhiE2zeta` is index local. -/
private theorem PhiE2zeta_local (env : Env) : IndexLocal (PhiE2zeta env) := fun n c c' h ↦ by
  unfold PhiE2zeta
  rw [PhiE2rho_local env n c c' h, (agree_E (agree_spliced (x := PhiE2rho env n c') h)).apply_eq]

/-- `PhiE5` is index local. -/
private theorem PhiE5_local (env : Env) : IndexLocal (PhiE5 env) := fun n c c' h ↦ by
  unfold PhiE5
  rw [PhiE2zeta_local env n c c' h, (agree_E (agree_seq h)).apply_eq,
    (agree_E (agree_E (agree_spliced (x := PhiE2zeta env n c') h))).apply_eq]

/-- `PhiE6` is index local. -/
private theorem PhiE6_local (env : Env) : IndexLocal (PhiE6 env) := fun n c c' h ↦ by
  unfold PhiE6
  rw [Dconst_congr (N := n) (fun i hi ↦ by rw [((agree_E (agree_seq h)).mono hi).apply_eq])
    (n + 1) 0 (by omega)]

/-- `PhiPrimary` is index local. -/
private theorem PhiPrimary_local (env : Env) : IndexLocal (PhiPrimary env) := fun n c c' h ↦ by
  unfold PhiPrimary
  rw [PhiE1_local env n c c' h, PhiE2rho_local env n c c' h, PhiE2zeta_local env n c c' h,
    PhiE3_local env n c c' h, PhiE4_local env n c c' h, PhiE5_local env n c c' h,
    PhiE6_local env n c c' h]

/-- `PhiE7theta` is index local. -/
private theorem PhiE7theta_local (env : Env) : IndexLocal (PhiE7theta env) := fun n c c' h ↦ by
  unfold PhiE7theta
  rw [PhiPrimary_local env n c c' h,
      (agree_E (agree_spliced (x := PhiPrimary env n c') h)).apply_eq]

/-- `PhiE7A` is index local. -/
private theorem PhiE7A_local (env : Env) : IndexLocal (PhiE7A env) := fun n c c' h ↦ by
  unfold PhiE7A
  rw [PhiPrimary_local env n c c' h,
      (agree_E (agree_spliced (x := PhiPrimary env n c') h)).apply_eq]

/-- `PhiE7G` is index local. -/
private theorem PhiE7G_local (env : Env) : IndexLocal (PhiE7G env) := fun n c c' h ↦ by
  unfold PhiE7G
  rw [PhiE7A_local env n c c' h, PhiE7theta_local env n c c' h,
    (agree_E (agree_spliced (x := max (PhiE7A env n c') (PhiE7theta env n c')) h)).apply_eq]

/-- `PhiE7psi` is index local. -/
private theorem PhiE7psi_local (env : Env) : IndexLocal (PhiE7psi env) := fun n c c' h ↦ by
  unfold PhiE7psi
  rw [PhiE7theta_local env n c c' h, PhiE5_local env n c c' h]

/-- Every step constant is index local. -/
theorem Phi_indexLocal (env : Env) (r : RowName) : IndexLocal (Phi env r) := by
  cases r
  · exact PhiE1_local env
  · exact PhiE2rho_local env
  · exact PhiE2zeta_local env
  · exact PhiE3_local env
  · exact PhiE4_local env
  · exact PhiE5_local env
  · exact PhiE6_local env
  · exact PhiE7theta_local env
  · exact PhiE7A_local env
  · exact PhiE7G_local env
  · exact PhiE7psi_local env

section bounds

/-- `C ≤ C'` at every index up to `k`. -/
@[expose] def LeUpTo (C C' : CSeq) (k : ℕ) : Prop := ∀ i ≤ k, C i ≤ C' i

/-- `LeUpTo` is reflexive. -/
theorem LeUpTo.refl (C : CSeq) (k : ℕ) : LeUpTo C C k := fun _ _ ↦ le_rfl

/-- `LeUpTo` is transitive. -/
theorem LeUpTo.trans {C C' D : CSeq} {k : ℕ} (h : LeUpTo C C' k) (h' : LeUpTo C' D k) :
    LeUpTo C D k :=
  fun i hi ↦ (h i hi).trans (h' i hi)

/-- `C` is below `C.max C'` up to any order. -/
private theorem leUpTo_max_left (C C' : CSeq) (k : ℕ) :
    LeUpTo C (C.max C') k := fun _ _ ↦ le_max_left _ _

/-- `C'` is below `C.max C'` up to any order. -/
private theorem leUpTo_max_right (C C' : CSeq) (k : ℕ) : LeUpTo C' (C.max C') k :=
  fun _ _ ↦ le_max_right _ _

/-- `LeUpTo` passes to `compWith`. -/
theorem LeUpTo.compWith {C C' : CSeq} {k : ℕ} (h : LeUpTo C C' k) (K : ℕ → ℝ) :
    LeUpTo (C.compWith K) (C'.compWith K) k := by
  intro i hi
  rw [CSeq.compWith_apply, CSeq.compWith_apply]
  refine Finset.sum_le_sum fun c _ ↦
      mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (le_max_left _ _))
  exact Finset.prod_le_prod₀ (fun j _ ↦ C.nonneg _) fun j _ ↦ h _ ((c.partSize_le j).trans hi)

/-- `LeUpTo` passes to `bell`. -/
theorem LeUpTo.bell {C C' : CSeq} {k : ℕ} (h : LeUpTo C C' k) :
    LeUpTo C.bell C'.bell k := h.compWith _

/-- `LeUpTo` passes to `convN`. -/
theorem LeUpTo.convN {ι : Type*} [Fintype ι] [DecidableEq ι] {Cs Cs' : ι → CSeq} {k : ℕ}
    (h : ∀ s, LeUpTo (Cs s) (Cs' s) k) : LeUpTo (CSeq.convN Cs) (CSeq.convN Cs') k := by
  intro i hi
  rw [CSeq.convN_apply, CSeq.convN_apply]
  refine max_le_max le_rfl (Finset.sum_le_sum fun p _ ↦
      mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine Finset.prod_le_prod₀ (fun s _ ↦ (Cs s).nonneg _) fun s _ ↦ h s _ (le_trans ?_ hi)
  calc Multiset.count s (p : Multiset ι) ≤
        Multiset.card (p : Multiset ι) := Multiset.count_le_card _ _
    _ = i := Sym.card_coe

/-- `seq` of a constant sequence is itself. -/
theorem seq_coe (C : CSeq) : seq C = C := by
  ext k
  change max 1 (C k) = C k
  exact max_eq_right (C.one_le k)

/-- `C ≤ base ν C`. -/
theorem le_base_left (nu : CSeq) (C : CSeq) (k : ℕ) : LeUpTo C (base nu C) k :=
  leUpTo_max_left _ _ _

/-- `ν ≤ base ν C`. -/
theorem le_base_right (nu : CSeq) (C : CSeq) (k : ℕ) : LeUpTo nu (base nu C) k :=
  leUpTo_max_right _ _ _

/-- `base ν C ≤ B env C`. -/
theorem base_le_B (env : Env) (C : CSeq) (k : ℕ) : LeUpTo (base env.nu C) (B env C) k :=
  ((leUpTo_max_left _ _ k).trans (leUpTo_max_left _ _ k))

/-- `bell (base ν C) ≤ B env C`. -/
private theorem bell_base_le_B (env : Env) (C : CSeq) (k : ℕ) :
    LeUpTo (base env.nu C).bell (B env C) k :=
  ((leUpTo_max_right _ _ k).trans (leUpTo_max_left _ _ k))

/-- `compWith Kout (base ν C) ≤ B env C`. -/
theorem compWith_base_le_B (env : Env) (C : CSeq) (k : ℕ) :
    LeUpTo ((base env.nu C).compWith (Kout env)) (B env C) k :=
  leUpTo_max_right _ _ k

/-- `C ≤ B env C`. -/
theorem le_B (env : Env) (C : CSeq) (k : ℕ) : LeUpTo C (B env C) k :=
  (le_base_left env.nu C k).trans (base_le_B env C k)

/-- `bell C ≤ B env C`. -/
theorem bell_le_B (env : Env) (C : CSeq) (k : ℕ) : LeUpTo C.bell (B env C) k :=
  (le_base_left env.nu C k).bell.trans (bell_base_le_B env C k)

/-- `B env C ≤ E env C`. -/
theorem B_le_E (env : Env) (C : CSeq) (k : ℕ) : LeUpTo (B env C) (E env C) k :=
  (((leUpTo_max_left _ _ k).trans (leUpTo_max_left _ _ k)).trans (leUpTo_max_left _ _ k))

/-- The two-factor convolution of `B` is below `E`. -/
private theorem convN2_le_E (env : Env) (C : CSeq) (k : ℕ) :
    LeUpTo (CSeq.convN fun _ : Fin 2 ↦ B env C) (E env C) k :=
  (((leUpTo_max_right _ _ k).trans (leUpTo_max_left _ _ k)).trans (leUpTo_max_left _ _ k))

/-- The three-factor convolution of `B` is below `E`. -/
private theorem convN3_le_E (env : Env) (C : CSeq) (k : ℕ) :
    LeUpTo (CSeq.convN fun _ : Fin 3 ↦ B env C) (E env C) k :=
  ((leUpTo_max_right _ _ k).trans (leUpTo_max_left _ _ k))

/-- The five-factor convolution of `B` is below `E`. -/
private theorem convN5_le_E (env : Env) (C : CSeq) (k : ℕ) :
    LeUpTo (CSeq.convN fun _ : Fin 5 ↦ B env C) (E env C) k :=
  leUpTo_max_right _ _ k

/-- A three-factor convolution of sequences below `B` is below `E`. -/
theorem convN3_ingredients_le_E (env : Env) {Cs : Fin 3 → CSeq} {C : CSeq} {k : ℕ}
    (h : ∀ s, LeUpTo (Cs s) (B env C) k) : LeUpTo (CSeq.convN Cs) (E env C) k :=
  (LeUpTo.convN h).trans (convN3_le_E env C k)

/-- A two-factor convolution of sequences below `B` is below `E`. -/
theorem convN2_ingredients_le_E (env : Env) {Cs : Fin 2 → CSeq} {C : CSeq} {k : ℕ}
    (h : ∀ s, LeUpTo (Cs s) (B env C) k) : LeUpTo (CSeq.convN Cs) (E env C) k :=
  (LeUpTo.convN h).trans (convN2_le_E env C k)

/-- A five-factor convolution of sequences below `B` is below `E`. -/
theorem convN5_ingredients_le_E (env : Env) {Cs : Fin 5 → CSeq} {C : CSeq} {k : ℕ}
    (h : ∀ s, LeUpTo (Cs s) (B env C) k) : LeUpTo (CSeq.convN Cs) (E env C) k :=
  (LeUpTo.convN h).trans (convN5_le_E env C k)

/-- Closing inequality for row `E1`: `r D_n ≤ PhiE1` for `D ≤ E(C)` up to `n` and `r ≤ ρ`. -/
theorem closing_E1 (env : Env) {C D : CSeq} {n : ℕ} (hD : LeUpTo D (E env C) n) {r : ℝ}
    (hr : r ≤ rho env) : r * D n ≤ PhiE1 env n C := by
  unfold PhiE1
  rw [seq_coe]
  exact mul_le_mul hr (hD n le_rfl) (D.nonneg n) (rho_nonneg env)

end bounds

end MasterPhi

/-- Under the run facts, `ε ≤ 1/256`. -/
theorem MasterRun.Facts.eps_le_inv (run : MasterRun) (H : run.Facts) : run.eps ≤ 1 / 256 := by
  have hg : (2 : ℝ) ≤ letterGauge run.W run.A run.P :=
    MasterPhi.two_le_gauge ⟨run.nu, run.W, run.A, run.P, run.eps⟩
  have hp : (256 : ℝ) ≤ letterGauge run.W run.A run.P ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hg 8
    norm_num at this
    exact this
  have h := H.eps_gauge
  have h0 := H.eps_nonneg
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 256)]
  nlinarith

/-- Under the run facts, `ε ≤ 1/2`. -/
theorem MasterRun.Facts.eps_le_half (run : MasterRun) (H : run.Facts) : run.eps ≤ 1 / 2 :=
  (H.eps_le_inv).trans (by norm_num)

/-- The environment of a master run. -/
@[expose] def MasterRun.phiEnv (run : MasterRun) : MasterPhi.Env :=
  ⟨run.nu, run.W, run.A, run.P, run.eps⟩

end AffineCore

end
