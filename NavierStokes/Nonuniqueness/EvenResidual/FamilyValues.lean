/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.InstanceSpec
public import NavierStokes.Nonuniqueness.Determinant.ResidualSeriesBounds

/-!
# The rows of the families of the even kernel

The twelve field families of the even kernel are six profile families of the residual kernel and
the six even families. Slot `u + 1` of row `l` of the family `f` holds the rounded coefficient
`evFamRowInt f l (2u + parity)` (`evenKernel_famSlot`), within `1/2` of `2^52` times the exact
coefficient `evFamExactAt f l t` (`abs_evFamRowInt_sub_le`): the analytic rows `resFamExact` of
the residual families and `evenNum / evenDen` for the even ones.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant

/-- The exact coefficient of the even family `f` at the angular index `l` and the slot `t`. -/
def evenFamExact (f l t : ℕ) : ℝ := (evenNum f l t : ℝ) / evenDen f l

/-- Every exact even-family denominator is positive, including the eigenvalue-weighted conversion
denominators and the unit-denominator families. -/
theorem evenDen_pos (f l : ℕ) : 0 < evenDen f l := by
  unfold evenDen evenConvDen
  cases Nat.beq f 0 <;> cases Nat.beq f 1 <;> simp

/-- Symmetric rounding of each exact even-family coefficient at scale `2^52` introduces error at
most one half in integer units. -/
theorem abs_evenRowInt_sub_le (f l t : ℕ) :
    |(evenRowInt f l t : ℝ) - 2 ^ 52 * evenFamExact f l t| ≤ 1 / 2 := by
  have h := abs_div_sub_symRound_le ((2 ^ 52 : ℕ) * evenNum f l t) (evenDen_pos f l)
  have hb : (0 : ℝ) < evenDen f l := by exact_mod_cast evenDen_pos f l
  have e : (evenRowInt f l t : ℝ) - 2 ^ 52 * evenFamExact f l t =
      -((((2 ^ 52 : ℕ) * evenNum f l t : ℤ) : ℝ) / evenDen f l -
        (symRound ((2 ^ 52 : ℕ) * evenNum f l t) (evenDen f l) : ℝ)) := by
    unfold evenRowInt evenFamExact
    push_cast
    field_simp
    ring
  rw [e, abs_neg]
  exact h

/-! ### The families of the kernel -/

/-- Whether the kernel family `f` is a residual family (and not one of the even families). -/
def evFamIsRes (f : ℕ) : Bool :=
  Nat.blt f 4 || Nat.beq f 5 || Nat.beq f 6

/-- The index of the kernel family `f` among the residual families or the even families. -/
def evFamIdx (f : ℕ) : ℕ :=
  match f with
  | 0 => 11
  | 1 => 13
  | 2 => 14
  | 3 => 15
  | 4 => 2
  | 5 => 16
  | 6 => 17
  | 7 => 3
  | 8 => 4
  | 9 => 0
  | 10 => 1
  | _ => 5

/-- The rounded coefficient of the kernel family `f`. -/
def evFamRowInt (f l t : ℕ) : ℤ :=
  cond (evFamIsRes f) (resRowInt (evFamIdx f) l t) (evenRowInt (evFamIdx f) l t)

/-- The exact coefficient of the kernel family `f`. -/
def evFamExactAt (f l t : ℕ) : ℝ :=
  cond (evFamIsRes f) (resFamExact (evFamIdx f) l t) (evenFamExact (evFamIdx f) l t)

/-- The parity of the frequencies of the kernel family `f`: `1` odd, `0` even. -/
def evFamPar (f : ℕ) : ℕ :=
  cond (evFamIsRes f) (resPar (evFamIdx f)) (cond (evenFamOdd (evFamIdx f)) 1 0)

/-- For the twelve kernel families and `l < 150`, every rounded coefficient is within one half of
its exact coefficient scaled by `2^52`, whether inherited from a residual family or supplied by
an even family. -/
theorem abs_evFamRowInt_sub_le {f l : ℕ} (hf : f < 12) (hl : l < 150) (t : ℕ) :
    |(evFamRowInt f l t : ℝ) - 2 ^ 52 * evFamExactAt f l t| ≤ 1 / 2 := by
  unfold evFamRowInt evFamExactAt
  cases h : evFamIsRes f
  · exact abs_evenRowInt_sub_le _ _ _
  · have hidx : evFamIdx f < 18 := by interval_cases f <;> simp_all [evFamIsRes, evFamIdx]
    have h1 := abs_resRowInt_sub_le hidx hl t
    have e : (resRowInt (evFamIdx f) l t : ℝ) - 2 ^ 52 * resFamExact (evFamIdx f) l t =
        2 ^ 52 * ((resRowInt (evFamIdx f) l t : ℝ) / 2 ^ 52 - resFamExact (evFamIdx f) l t) := by
      field_simp
    simp only [Bool.cond_true]
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ 52 * |(resRowInt (evFamIdx f) l t : ℝ) / 2 ^ 52 -
          resFamExact (evFamIdx f) l t| ≤ 2 ^ 52 * (1 / 2 ^ 53) := by gcongr
      _ = 1 / 2 := by norm_num

/-- A stored even row whose signed slots pass the guard holds its slots exactly. -/
theorem signedSlot_evenFamRow {f l n : ℕ} (hn : n ≤ evenFamLen f + 1)
    (hg : signedGuardCheck 160 71 n (evenFamRow f l) = true) {t : ℕ} (ht : t < n) :
    signedSlot 160 t (evenFamRow f l) = evenRowSlot f l t := by
  have hb := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) hg ht
  rw [show slotBias 71 = 2 ^ 70 from slotBias_succ 70] at hb
  have hs : slot 160 t (evenFamRow f l) = encodeSlot 160 (evenRowSlot f l t) := by
    rw [evenFamRow, biasedPack, slot_packed_eq (fun k _ ↦ encodeSlot_lt 160 _),
      ite_eq_left (by omega)]
  have hB : slotBias 160 = 2 ^ 159 := slotBias_succ 159
  have hfit : FitsSlot 160 (evenRowSlot f l t) := by
    unfold signedSlot at hb
    rw [hs, hB] at hb
    unfold encodeSlot at hb
    rw [slotMask_eq, hB] at hb
    unfold FitsSlot
    rw [hB]
    generalize evenRowSlot f l t = c at hb ⊢
    omega
  unfold signedSlot
  rw [hs, encodeSlot_of_fits hfit]
  ring

private theorem evenRowSlot_succ (f l u : ℕ) :
    evenRowSlot f l (u + 1) = evenRowInt f l (2 * u + cond (evenFamOdd f) 1 0) := by
  simp [evenRowSlot]

private theorem even_slot {xs : List ℕ} {F l n u : ℕ}
    (h : xs.getD l 0 = evenFamRow F l ∧ signedGuardCheck 160 71 n (xs.getD l 0) = true)
    (hn : n = evenFamLen F + 1) (hu : u < evenFamLen F) :
    signedSlot 160 (u + 1) (xs.getD l 0) =
      evenRowInt F l (2 * u + cond (evenFamOdd F) 1 0) := by
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2 ⊢
  rw [signedSlot_evenFamRow hn.le h2 (by omega), evenRowSlot_succ]

/-- **The rows of the families of the even kernel.** -/
theorem evenKernel_famSlot {f l u : ℕ} (hf : f < 12) (hl : l < 150)
    (hu : u < evenKernel.famLen f) :
    signedSlot 160 (u + 1) ((evenKernel.fam f).getD l 0) =
      evFamRowInt f l (2 * u + evFamPar f) := by
  interval_cases f
  · exact signedSlot_succ_of_getD (resFamList11_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList13_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList14_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList15_getD hl) rfl hu
  · exact even_slot (evFamList2_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList16_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList17_getD hl) rfl hu
  · exact even_slot (evFamList3_getD hl) rfl hu
  · exact even_slot (evFamList4_getD hl) rfl hu
  · exact even_slot (evFamList0_getD hl) rfl hu
  · exact even_slot (evFamList1_getD hl) rfl hu
  · exact even_slot (evFamList5_getD hl) rfl hu

end NavierStokes.Nonuniqueness.EvenResidual
