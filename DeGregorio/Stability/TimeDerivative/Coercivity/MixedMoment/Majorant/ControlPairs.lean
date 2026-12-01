/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.Data
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.Data

/-!
# The normalized profile and factor controls on pairs of natural numbers

`quadraticNat` and `valueLowerPair` evaluate `quadraticControl` and `valueLowerControl` with
natural numbers and pairs of natural numbers. With the base parts and radii of the factor
controls (`factorPairs`), `factorCheckPair` decides `FactorCheck` and `panelCheckPair` decides
`PanelCheck` for the natural bounds of a row (`factorCheck_of_pair`, `panelCheck_of_pair`);
`controlPairCheck i` reads the bounds of `row i` from their slot tables
(`controlCheck_of_pair`). CEGA checks all 8000 panels in four ranges (`controlPairCheck_of_lt`).
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant

open Profiles.TimeMargin Profiles.FactorCertificate Profiles.GlobalReplay
  CAS.Numerics

/-- Entry `k` of `quadraticControl i` as a natural number; its value is exact for
`i < 8000`. -/
def quadraticNat (i k : ℕ) : ℕ :=
  let base := 3 * i * (8000 - i)
  cond (Nat.beq k 0) base <|
  cond (Nat.beq k 1) (base - 2 * i + 8000) <|
  cond (Nat.beq k 2) (base + 16000 - (4 * i + 1)) (3 * (i + 1) * (7999 - i))

private theorem cast_quadraticNat {i : ℕ} (hi : i < 8000) (k : Fin 4) :
    (quadraticNat i k.val : ℤ) = quadraticControl i k := by
  have h₀ : 3 * i ≤ 3 * i * (8000 - i) := Nat.le_mul_of_pos_right _ (by omega)
  fin_cases k
  · change ((3 * i * (8000 - i) : ℕ) : ℤ) = 3 * (i : ℤ) * (8000 - i)
    push_cast [Nat.cast_sub hi.le]
    ring
  · change ((3 * i * (8000 - i) - 2 * i + 8000 : ℕ) : ℤ) =
      3 * (i : ℤ) * (8000 - i) + 8000 - 2 * i
    rw [Nat.cast_add, Nat.cast_sub (by omega : 2 * i ≤ 3 * i * (8000 - i))]
    push_cast [Nat.cast_sub hi.le]
    ring
  · change ((3 * i * (8000 - i) + 16000 - (4 * i + 1) : ℕ) : ℤ) =
      3 * (i : ℤ) * (8000 - i) + 16000 - 4 * i - 1
    rw [Nat.cast_sub (by omega : 4 * i + 1 ≤ 3 * i * (8000 - i) + 16000)]
    push_cast [Nat.cast_sub hi.le]
    ring
  · change ((3 * (i + 1) * (7999 - i) : ℕ) : ℤ) = 3 * ((i : ℤ) + 1) * (7999 - i)
    push_cast [Nat.cast_sub (by omega : i ≤ 7999)]
    ring

/-- Entry `k` of `valueLowerControl i` on pairs. -/
def valueLowerPair (i k : ℕ) : ℕ × ℕ :=
  cond (Nat.beq k 0) (pairSmul 2400 (valuePair i)) <|
  cond (Nat.beq k 1)
    (pairSub (pairAdd (pairSmul 2400 (valuePair i)) (slopePair i)) (pairOfNat residualBudget)) <|
  cond (Nat.beq k 2)
    (pairSub (pairSub (pairSmul 2400 (valuePair (i + 1))) (slopePair (i + 1)))
      (pairOfNat residualBudget))
    (pairSmul 2400 (valuePair (i + 1)))

private theorem pairValue_valueLowerPair {i : ℕ} (hi : i < 8000) (k : Fin 4) :
    pairValue (valueLowerPair i k.val) = valueLowerControl i k := by
  have ha := pairValue_valuePair (by omega : i < 8001)
  have hb := pairValue_valuePair (by omega : i + 1 < 8001)
  have hda := pairValue_slopePair (by omega : i < 8001)
  have hdb := pairValue_slopePair (by omega : i + 1 < 8001)
  fin_cases k
  · change pairValue (pairSmul 2400 (valuePair i)) = 2400 * valueInteger i
    rw [pairValue_pairSmul, ha]
    push_cast
    ring
  · change pairValue (pairSub (pairAdd (pairSmul 2400 (valuePair i)) (slopePair i))
        (pairOfNat residualBudget)) = 2400 * valueInteger i + slopeInteger i - residualBudget
    rw [pairValue_pairSub, pairValue_pairAdd, pairValue_pairSmul, pairValue_pairOfNat, ha, hda]
    push_cast
    ring
  · change pairValue (pairSub (pairSub (pairSmul 2400 (valuePair (i + 1))) (slopePair (i + 1)))
        (pairOfNat residualBudget)) =
      2400 * valueInteger (i + 1) - slopeInteger (i + 1) - residualBudget
    rw [pairValue_pairSub, pairValue_pairSub, pairValue_pairSmul, pairValue_pairOfNat, hb, hdb]
    push_cast
    ring
  · change pairValue (pairSmul 2400 (valuePair (i + 1))) = 2400 * valueInteger (i + 1)
    rw [pairValue_pairSmul, hb]
    push_cast
    ring

/-- The two comparisons of `FactorCheck` for one control, from its base part `c`, its radius
`r`, its quadratic control `Q` and the scaled denominator bounds `cL` and `cU`. -/
def factorControlCheck (c : ℕ × ℕ) (r Q cL cU : ℕ) : Bool :=
  let S := pairSmul 800000000 c
  let T := Nat.mul (Nat.mul 800000000 residualBudget) r
  Nat.ble (Nat.add T S.2) (Nat.add S.1 (Nat.mul cU Q)) &&
    Nat.ble (Nat.add (Nat.add S.1 T) (Nat.mul cL Q)) S.2

private theorem factorControlCheck_spec {c : ℕ × ℕ} {r Q cL cU : ℕ}
    (h : factorControlCheck c r Q cL cU = true) :
    -(cU : ℤ) * Q ≤ 800000000 * (pairValue c + r * -(residualBudget : ℤ)) ∧
      800000000 * (pairValue c + r * residualBudget) ≤ -(cL : ℤ) * Q := by
  simp only [factorControlCheck, pairSmul, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq,
    Nat.mul_eq] at h
  obtain ⟨h₁, h₂⟩ := h
  have h₁' : ((800000000 * residualBudget * r + 800000000 * c.2 : ℕ) : ℤ) ≤
      ((800000000 * c.1 + cU * Q : ℕ) : ℤ) := by exact_mod_cast h₁
  have h₂' : ((800000000 * c.1 + 800000000 * residualBudget * r + cL * Q : ℕ) : ℤ) ≤
      ((800000000 * c.2 : ℕ) : ℤ) := by exact_mod_cast h₂
  push_cast at h₁' h₂'
  simp only [pairValue]
  constructor <;> linarith

/-- `FactorCheck q center i r` as natural comparisons, for a row with denominator bounds
`dL` and `dU`. -/
def factorCheckPair (q center i dL dU : ℕ) : Bool :=
  let F := factorPairs q center i
  let cL := Nat.mul (Nat.mul dL q) denominator
  let cU := Nat.mul (Nat.mul dU q) denominator
  factorControlCheck F.base₀ F.radius₀ (quadraticNat i 0) cL cU &&
    factorControlCheck F.base₁ F.radius₁ (quadraticNat i 1) cL cU &&
    factorControlCheck F.base₂ F.radius₂ (quadraticNat i 2) cL cU &&
    factorControlCheck F.base₃ F.radius₃ (quadraticNat i 3) cL cU

/-- One control of a checked factor gives both comparisons of `FactorCheck`. -/
private theorem factorControl_of_check (q center : ℕ) {i : ℕ} (hi : i < 8000) {r : Row} {dL dU : ℕ}
    (hdL : r.denominatorLower = dL) (hdU : r.denominatorUpper = dU) (k : Fin 4)
    (h : factorControlCheck ((factorPairs q center i).base k.val)
      ((factorPairs q center i).radius k.val) (quadraticNat i k.val)
      (Nat.mul (Nat.mul dL q) denominator) (Nat.mul (Nat.mul dU q) denominator) = true) :
    -r.denominatorUpper * quadraticControl i k * q * (denominator : ℤ) ≤
        800000000 * integerFactorLower q center i k ∧
      800000000 * integerFactorUpper q center i k ≤
        -r.denominatorLower * quadraticControl i k * q * (denominator : ℤ) := by
  have h' := factorControlCheck_spec h
  rw [factorPairs_base_add_radius q center hi, factorPairs_base_add_radius q center hi,
    cast_quadraticNat hi] at h'
  simp only [Nat.mul_eq, Nat.cast_mul] at h'
  rw [hdL, hdU]
  constructor
  · have e : -((dU : ℤ) * q * denominator) * quadraticControl i k =
        -(dU : ℤ) * quadraticControl i k * q * denominator := by ring
    rw [← e]
    exact h'.1
  · have e : -((dL : ℤ) * q * denominator) * quadraticControl i k =
        -(dL : ℤ) * quadraticControl i k * q * denominator := by ring
    rw [← e]
    exact h'.2

/-- For `i < 8000`, a true `factorCheckPair q center i dL dU` proves `FactorCheck q center i r`
for every row `r` with denominator bounds `dL` and `dU`. -/
theorem factorCheck_of_pair (q center : ℕ) {i : ℕ} (hi : i < 8000) {r : Row} {dL dU : ℕ}
    (hdL : r.denominatorLower = dL) (hdU : r.denominatorUpper = dU)
    (h : factorCheckPair q center i dL dU = true) : FactorCheck q center i r := by
  simp only [factorCheckPair, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩ := h
  intro k
  fin_cases k
  exacts [factorControl_of_check q center hi hdL hdU 0 h₀,
    factorControl_of_check q center hi hdL hdU 1 h₁,
    factorControl_of_check q center hi hdL hdU 2 h₂,
    factorControl_of_check q center hi hdL hdU 3 h₃]

/-- `PanelCheck i r` as natural comparisons, for a row with natural bounds `pU`, `dL`, `dU`. -/
def panelCheckPair (i pU dL dU : ℕ) : Bool :=
  Nat.blt 0 dL && Nat.ble dL dU &&
    natAll 4 (fun k ↦ pairLe (pairNeg (pairOfNat (Nat.mul (Nat.mul pU denominator)
      (quadraticNat i k)))) (pairSmul 800000000 (valueLowerPair i k))) &&
    (Nat.ble 4800 i || factorCheckPair 5 0 i dL dU) &&
    (Nat.blt i 3200 || factorCheckPair 3 8000 i dL dU)

private theorem panelCheck_of_pair {i : ℕ} (hi : i < 8000) {r : Row} {pU dL dU : ℕ}
    (hpU : r.profileUpper = pU) (hdL : r.denominatorLower = dL) (hdU : r.denominatorUpper = dU)
    (h : panelCheckPair i pU dL dU = true) : PanelCheck i r := by
  simp only [panelCheckPair, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩, h₄⟩ := h
  refine ⟨by rw [hpU]; exact Int.natCast_nonneg _, by rw [hdL]; exact_mod_cast h₀,
    by rw [hdL, hdU]; exact_mod_cast h₁, fun k ↦ ?_,
    fun _ ↦ factorCheck_of_pair 5 0 hi hdL hdU (h₃.resolve_left (by omega)),
    fun _ ↦ factorCheck_of_pair 3 8000 hi hdL hdU (h₄.resolve_left (by omega))⟩
  have hk := (pairLe_iff _ _).mp (natAll_spec h₂ k.isLt)
  have e : pairValue (pairNeg (pairOfNat (Nat.mul (Nat.mul pU denominator)
      (quadraticNat i k.val)))) = -r.profileUpper * quadraticControl i k * (denominator : ℤ) := by
    rw [hpU, pairValue_pairNeg, pairValue_pairOfNat, Nat.mul_eq, Nat.mul_eq, Nat.cast_mul,
      Nat.cast_mul, cast_quadraticNat hi]
    ring
  rw [e, pairValue_pairSmul, pairValue_valueLowerPair hi] at hk
  exact hk

/-- For `i < 8000`, `row i` consists of slot `i` of the three block tables `profileUpperBlocks`,
`denominatorLowerBlocks` and `denominatorUpperBlocks`. -/
theorem row_eq {i : ℕ} (hi : i < 8000) :
    row i = ⟨blockSlot 32 128 profileUpperBlocks i, blockSlot 32 128 denominatorLowerBlocks i,
      blockSlot 32 128 denominatorUpperBlocks i⟩ := by
  rw [row, ite_eq_left hi]

/-- `PanelCheck i (row i)` as natural comparisons on the slot tables. -/
def controlPairCheck (i : ℕ) : Bool :=
  panelCheckPair i (blockSlot 32 128 profileUpperBlocks i)
    (blockSlot 32 128 denominatorLowerBlocks i) (blockSlot 32 128 denominatorUpperBlocks i)

/-- For `i < 8000`, a true `controlPairCheck i` proves `PanelCheck i (row i)`. -/
theorem controlCheck_of_pair {i : ℕ} (hi : i < 8000) (h : controlPairCheck i = true) :
    PanelCheck i (row i) :=
  panelCheck_of_pair hi (congrArg Row.profileUpper (row_eq hi))
    (congrArg Row.denominatorLower (row_eq hi)) (congrArg Row.denominatorUpper (row_eq hi)) h

private theorem controls_checked_0 : natAll 2000 (fun k ↦ controlPairCheck (0 + k)) = true := by
  cega [fast]

private theorem controls_checked_1 :
    natAll 2000 (fun k ↦ controlPairCheck (2000 + k)) = true := by
  cega [fast]

private theorem controls_checked_2 :
    natAll 2000 (fun k ↦ controlPairCheck (4000 + k)) = true := by
  cega [fast]

private theorem controls_checked_3 :
    natAll 2000 (fun k ↦ controlPairCheck (6000 + k)) = true := by
  cega [fast]

/-- Every reference panel passes the natural control check. -/
theorem controlPairCheck_of_lt {i : ℕ} (hi : i < 8000) : controlPairCheck i = true := by
  rcases (by omega : i < 2000 ∨ (2000 ≤ i ∧ i < 4000) ∨ (4000 ≤ i ∧ i < 6000) ∨ 6000 ≤ i)
    with h | h | h | h
  · exact natAll_range_spec controls_checked_0 (by omega) (by omega)
  · exact natAll_range_spec controls_checked_1 h.1 (by omega)
  · exact natAll_range_spec controls_checked_2 h.1 (by omega)
  · exact natAll_range_spec controls_checked_3 h (by omega)

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant
