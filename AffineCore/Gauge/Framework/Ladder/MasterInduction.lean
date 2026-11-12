/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Framework.Ladder.Recursion
public import AffineCore.Gauge.Framework.Ladder.Basic

/-!
# The master induction over the rows

Theorem A proves its ladder bounds row by row and order by order: the rows `E1` to `E7psi` of the
manuscript's Proposition 4.11 (`RowName`). A `RowSystem` says what each row asserts for constants
`C` up to order `n`, monotone in the constants. `StepLeaves` lists, for each row, how it is raised
from order `n` to `n + 1` given all rows at order `n` (and some rows already raised), with the new
constant `Phi r n C` at order `n + 1` (`stepSeq`).

The master constants `master Phi` take at each order the maximum of all the step constants, so every
step leaf applies to them (`raise_to_master`), and the induction `master_all` proves all rows at all
orders from the rows at order zero. `master Phi` starts at `1` and is increasing.
-/

public section

noncomputable section

namespace AffineCore

/-- The rows of Proposition 4.11. -/
inductive RowName
  /-- The rows `E1`, `E2rho`, `E2zeta`, `E3`, `E4`, `E5`, `E6`, `E7theta`, `E7A`, `E7G`, `E7psi`. -/
  | E1 | E2rho | E2zeta | E3 | E4 | E5 | E6 | E7theta | E7A | E7G | E7psi
  deriving DecidableEq

/-- Decoding a constructor index recovers the original row label. -/
add_decl_doc AffineCore.RowName.ofNat_ctorIdx

/-- The eleven rows form a finite type. -/
instance : Fintype RowName where
  elems := {.E1, .E2rho, .E2zeta, .E3, .E4, .E5, .E6, .E7theta, .E7A, .E7G, .E7psi}
  complete x := by cases x <;> decide

/-- A system of rows: what each row asserts for constants `C` up to order `n`. -/
structure RowSystem where

  /-- The assertion of a row for constants `C` and order `n`. -/
  Row : RowName → CSeq → ℕ → Prop

  /-- Each row is monotone in the constants. -/
  mono : ∀ (r : RowName) (C C' : CSeq) (n : ℕ),
    (∀ k, 1 ≤ k → k ≤ n → C k ≤ C' k) → Row r C n → Row r C' n

/-- All rows hold for `C` at order `n`. -/
@[expose] def RowsHold (R : RowSystem) (C : CSeq) (n : ℕ) : Prop := ∀ r : RowName, R.Row r C n

/-- `C` up to order `n`, then the value `max 1 x` from `n + 1` on. -/
@[expose]
def stepSeq (C : CSeq) (n : ℕ) (x : ℝ) : CSeq := C.splice (n + 1) (CSeq.ofBounds fun _ ↦ x)

/-- `stepSeq C n x` agrees with `C` up to `n`. -/
theorem stepSeq_apply_of_le (C : CSeq) {n k : ℕ} (x : ℝ) (hk : k ≤ n) : stepSeq C n x k = C k :=
  C.splice_apply_of_lt _ (Nat.lt_succ_of_le hk)

/-- `stepSeq C n x` is `max 1 x` at `n + 1`. -/
theorem stepSeq_apply_succ (C : CSeq) (n : ℕ) (x : ℝ) : stepSeq C n x (n + 1) = max 1 x := by
  rw [stepSeq, CSeq.splice_apply_self, CSeq.ofBounds_apply]

/-- The step leaves: how each row is raised from order `n` to `n + 1`, with constant `Phi r n C` at
the new order, using all rows at order `n` and some already raised rows. -/
structure StepLeaves (R : RowSystem) (Phi : RowName → ℕ → (ℕ → ℝ) → ℝ) (C : CSeq) (n : ℕ) :
    Prop where
  /-- Row `E1` at the next order. -/
  v1 : RowsHold R C n → R.Row .E1 (stepSeq C n (Phi .E1 n C)) (n + 1)
  /-- Row `E2rho` at the next order. -/
  v2rho : RowsHold R C n → R.Row .E2rho (stepSeq C n (Phi .E2rho n C)) (n + 1)
  /-- Row `E2zeta` at the next order, given `E2rho` there. -/
  v2zeta : RowsHold R C n → R.Row .E2rho (stepSeq C n (Phi .E2rho n C)) (n + 1) →
    R.Row .E2zeta (stepSeq C n (Phi .E2zeta n C)) (n + 1)
  /-- Row `E4` at the next order. -/
  v3 : RowsHold R C n → R.Row .E4 (stepSeq C n (Phi .E4 n C)) (n + 1)
  /-- Row `E3` at the next order. -/
  v4 : RowsHold R C n → R.Row .E3 (stepSeq C n (Phi .E3 n C)) (n + 1)
  /-- Row `E5` at the next order, given `E2zeta` there. -/
  v5 : RowsHold R C n → R.Row .E2zeta (stepSeq C n (Phi .E2zeta n C)) (n + 1) →
    R.Row .E5 (stepSeq C n (Phi .E5 n C)) (n + 1)
  /-- Row `E6` at the next order. -/
  v6 : RowsHold R C n → R.Row .E6 (stepSeq C n (Phi .E6 n C)) (n + 1)
  /-- Row `E7theta` at the next order, given `E1` there. -/
  v7theta : RowsHold R C n → R.Row .E1 (stepSeq C n (Phi .E1 n C)) (n + 1) →
    R.Row .E7theta (stepSeq C n (Phi .E7theta n C)) (n + 1)
  /-- Row `E7A` at the next order, given `E2zeta` and `E3` there. -/
  v7A : RowsHold R C n → R.Row .E2zeta (stepSeq C n (Phi .E2zeta n C)) (n + 1) →
    R.Row .E3 (stepSeq C n (Phi .E3 n C)) (n + 1) →
    R.Row .E7A (stepSeq C n (Phi .E7A n C)) (n + 1)
  /-- Row `E7G` at the next order, given `E7theta` and `E7A` there. -/
  v7G : RowsHold R C n → R.Row .E7theta (stepSeq C n (Phi .E7theta n C)) (n + 1) →
    R.Row .E7A (stepSeq C n (Phi .E7A n C)) (n + 1) →
    R.Row .E7G (stepSeq C n (Phi .E7G n C)) (n + 1)
  /-- Row `E7psi` at the next order, given `E7theta` and `E5` there. -/
  v7psi : RowsHold R C n → R.Row .E7theta (stepSeq C n (Phi .E7theta n C)) (n + 1) →
    R.Row .E5 (stepSeq C n (Phi .E5 n C)) (n + 1) →
    R.Row .E7psi (stepSeq C n (Phi .E7psi n C)) (n + 1)

/-- The step constant: the maximum over the rows of `Phi r n c`. -/
def stepF (Phi : RowName → ℕ → (ℕ → ℝ) → ℝ) (n : ℕ) (c : ℕ → ℝ) : ℝ :=
  (Finset.univ : Finset RowName).sup' ⟨.E1, Finset.mem_univ _⟩ fun r ↦ Phi r n c

/-- Each row's step constant is at most the maximum. -/
private theorem le_stepF (Phi : RowName → ℕ → (ℕ → ℝ) → ℝ) (r : RowName) (n : ℕ) (c : ℕ → ℝ) :
    Phi r n c ≤ stepF Phi n c :=
  Finset.le_sup' (fun r ↦ Phi r n c) (Finset.mem_univ r)

/-- The maximum of index-local step constants is index local. -/
private theorem indexLocal_stepF {Phi : RowName → ℕ → (ℕ → ℝ) → ℝ}
    (hPhi : ∀ r, IndexLocal (Phi r)) :
    IndexLocal (stepF Phi) := by
  intro n c c' h
  unfold stepF
  exact Finset.sup'_congr _ rfl fun r _ ↦ hPhi r n c c' h

/-- The master constants: the constant sequence built by `masterCSeq` from the maximal step. -/
def master (Phi : RowName → ℕ → (ℕ → ℝ) → ℝ) : CSeq := masterCSeq (stepF Phi)

/-- Each row's step constant at the master constants is at most the next master constant. -/
private theorem phi_le_master_succ {Phi : RowName → ℕ → (ℕ → ℝ) → ℝ}
    (hPhi : ∀ r, IndexLocal (Phi r))
    (r : RowName) (n : ℕ) : Phi r n (master Phi) ≤ master Phi (n + 1) :=
  (le_stepF Phi r n _).trans (step_le_masterConst_succ (indexLocal_stepF hPhi) n)

/-- A row raised with its step constant holds for the master constants. -/
private theorem raise_to_master (R : RowSystem) {Phi : RowName → ℕ → (ℕ → ℝ) → ℝ}
    (hPhi : ∀ r, IndexLocal (Phi r)) {r r' : RowName} {n : ℕ}
    (h : R.Row r (stepSeq (master Phi) n (Phi r' n (master Phi))) (n + 1)) :
    R.Row r (master Phi) (n + 1) := by
  refine R.mono r _ _ (n + 1) (fun k hk hkn ↦ ?_) h
  rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hkn) with hlt | rfl
  · rw [stepSeq_apply_of_le _ _ (Nat.lt_succ_iff.1 hlt)]
  · rw [stepSeq_apply_succ]
    exact max_le ((master Phi).one_le _) (phi_le_master_succ hPhi r' n)

/-- Induction step: with the step leaves, all rows at order `n` for the master constants give all
rows at order `n + 1`. -/
private theorem master_step (R : RowSystem) {Phi : RowName → ℕ → (ℕ → ℝ) → ℝ}
    (hPhi : ∀ r, IndexLocal (Phi r)) {n : ℕ} (L : StepLeaves R Phi (master Phi) n)
    (h : RowsHold R (master Phi) n) : RowsHold R (master Phi) (n + 1) := by
  have e1 := L.v1 h
  have e2rho := L.v2rho h
  have e2zeta := L.v2zeta h e2rho
  have e4 := L.v3 h
  have e3 := L.v4 h
  have e5 := L.v5 h e2zeta
  have e6 := L.v6 h
  have e7theta := L.v7theta h e1
  have e7A := L.v7A h e2zeta e3
  have e7G := L.v7G h e7theta e7A
  have e7psi := L.v7psi h e7theta e5
  intro r
  cases r with
  | E1 => exact raise_to_master R hPhi e1
  | E2rho => exact raise_to_master R hPhi e2rho
  | E2zeta => exact raise_to_master R hPhi e2zeta
  | E3 => exact raise_to_master R hPhi e3
  | E4 => exact raise_to_master R hPhi e4
  | E5 => exact raise_to_master R hPhi e5
  | E6 => exact raise_to_master R hPhi e6
  | E7theta => exact raise_to_master R hPhi e7theta
  | E7A => exact raise_to_master R hPhi e7A
  | E7G => exact raise_to_master R hPhi e7G
  | E7psi => exact raise_to_master R hPhi e7psi

/-- Master induction: with the step leaves at every order and all rows at order zero, all rows hold
at every order for the master constants. -/
private theorem master_all (R : RowSystem) {Phi : RowName → ℕ → (ℕ → ℝ) → ℝ}
    (hPhi : ∀ r, IndexLocal (Phi r)) (L : ∀ n, StepLeaves R Phi (master Phi) n)
    (h0 : RowsHold R (master Phi) 0) : ∀ n, RowsHold R (master Phi) n
  | 0 => h0
  | n + 1 => master_step R hPhi (L n) (master_all R hPhi L h0 n)

/-- The master induction with step leaves that hold for all constant sequences. -/
theorem master_all_of_uniform_leaves (R : RowSystem) {Phi : RowName → ℕ → (ℕ → ℝ) → ℝ}
    (hPhi : ∀ r, IndexLocal (Phi r)) (L : ∀ (C : CSeq) (n : ℕ), StepLeaves R Phi C n)
    (h0 : RowsHold R (master Phi) 0) : ∀ n, RowsHold R (master Phi) n :=
  master_all R hPhi (fun n ↦ L _ n) h0

/-- The master constants start at `1`, are increasing and at least `1`. -/
theorem master_props (Phi : RowName → ℕ → (ℕ → ℝ) → ℝ) :
    master Phi 0 = 1 ∧ Monotone (master Phi) ∧ ∀ k, 1 ≤ master Phi k :=
  ⟨rfl, masterConst_mono, one_le_masterConst⟩

end AffineCore

end
