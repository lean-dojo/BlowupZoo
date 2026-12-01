/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.MassAll
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Modes
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.CenterAll
public import NavierStokes.Nonuniqueness.Ball.CaptureCenter
public import NavierStokes.Nonuniqueness.Ball.CaptureCenterInputs
public import NavierStokes.Nonuniqueness.Ball.CaptureTableBounds
public import NavierStokes.Nonuniqueness.Ball.EvenCapture

/-!
# The even center within its bilinear bound

`evenCapCenter_bound`: the scaled shifted compensation matrix `σ (A + δ_Q M) σ` of the even trial
family is within the bilinear bound `23163877 / 1000000000000` of the center `evenCapCenter`, from
the certified
entries of `evenQ_mem` (four envelopes), the block checks of the center (`evenCapCenter_all`), the
frame scales and squared norms of the modes (`evenCapModes`, `evenCapMass_all`) and the weight norms
(`evenCapSum0`, `evenCapSum1`, `evenCapSum2`), through
`bilinearBound_shifted_sub_center`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Analysis.Matrix PDE.Fluid.Stokes.Ball Finset Real

/-- Each of the 1257 even center rows occupies 1257 slots of 106 bits and passes the
43-bit signed guard. This bounds decoded integer entries by `slotBias 43` before
conversion to the real center scale. -/
theorem evenCapA_guard :
    ∀ i : Fin 1257, signedGuardCheck 106 43 1257 (evenCapA.getNat i.val) = true := by
  cega [fast, batch := 64]

/-- The checks of mode `a`, unfolded. -/
theorem evenCapModeOk_spec (a : Fin 1257) :
    (rhoCheck (evenRadialMode a).kind (evenRadialMode a).numerator (evenCapR a) 62 50 = true) ∧
      evenCapP a ≤ 17 ∧ evenCapR a * 2 ^ (17 - evenCapP a) < 2 ^ 82 ∧ evenCapDg a < 2 ^ 36 ∧
      evenCapDg a ≤ 18479738690 ∧ 356 ≤ evenCapDg a ∧
      (evenCapDg a - 356) * 5000 * 2 ^ (2 * evenCapP a) ≤ 2 ^ (2 * 3) * evenCapMlo a ∧
      2 ^ (2 * 3) * evenCapMhi a ≤ (evenCapDg a + 356) * 5000 * 2 ^ (2 * evenCapP a) ∧
      evenCapG a * (2500 * 200) * 2 ^ 178 * 2 ^ (2 * evenCapP a) ≤
        1089 * 2 ^ (2 * 3 + 72) * evenCapElo a ∧
      evenCapEl a * (1 * 200) * 2 ^ 178 * 2 ^ (2 * evenCapP a) ≤
        1 * 2 ^ (2 * 3 + 40) * evenCapElo a ∧
      2 ^ (2 * 3 + 60) * evenCapEhi a ≤
        (evenCapEh a * 2 ^ 20 + 1969372928455) * 200 * 2 ^ 178 * 2 ^ (2 * evenCapP a) ∧
      1969372928455 ≤ evenCapEh a * 2 ^ 20 ∧
      (evenCapEh a * 2 ^ 20 - 1969372928455) * (1 * 200) * 2 ^ 178 * 2 ^ (2 * evenCapP a) ≤
        1 * 2 ^ (2 * 3 + 60) * evenCapElo a := by
  have h := evenCapModes a
  simp only [evenCapModeOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- The root of mode `a` lies in its root interval. -/
theorem evenCapRoot_mem (a : Fin 1257) : 0 ≤ evenRoot a ∧
    (((evenRadialMode a).numerator - 1 : ℕ) : ℝ) / 2 ^ 64 ≤ evenRoot a ∧
      evenRoot a ≤ (((evenRadialMode a).numerator : ℝ) + 1) / 2 ^ 64 := by
  exact root_bounds (evenRadialMode_spec a).2.2.2 (abs_evenRoot_sub_numerator_lt a)

/-- The squared norm of mode `a` against its tabulated bounds. -/
theorem evenCapMass_mem (a : Fin 1257) :
    (evenCapMlo a : ℝ) / 2 ^ 40 ≤ ballMassMatrix evenTrialFunction a a ∧
      ballMassMatrix evenTrialFunction a a ≤ (evenCapMhi a : ℝ) / 2 ^ 40 := by
  exact evenMass_mem (evenCapMass_all a a.isLt)

/-- The diagonal mass shift `dg_a` within `356 / 2 ^ 40` of `δ_Q σ_a² M_aa`. -/
theorem evenCapMassShift (a : Fin 1257) :
    |(Frozen.deltaQ : ℝ) * evenCapSigma a ^ 2 * ballMassMatrix evenTrialFunction a a -
      (evenCapDg a : ℝ) / 2 ^ 40| ≤ (356 : ℝ) / 2 ^ 40 := by
  obtain ⟨-, -, -, -, -, h6, h7, h8, -⟩ := evenCapModeOk_spec a
  obtain ⟨hlo, hhi⟩ := evenCapMass_mem a
  exact abs_massShift_sub_le h6 hlo hhi h7 h8

/-- The K₆ weights below `2 ^ 72 K₆ σ² e`. -/
theorem evenCapG_le (a : Fin 1257) : (evenCapG a : ℝ) / 2 ^ 72 ≤
    (Frozen.k6Even : ℝ) * (evenCapSigma a ^ 2 * ballEnergyWeight evenRoot evenTrialFunction a) := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := evenCapModeOk_spec a
  obtain ⟨-, hαlo, -⟩ := evenCapRoot_mem a
  obtain ⟨hlo, -⟩ := evenCapMass_mem a
  have h := energy_ge_of_check (cn := 1089) (cd := 2500) (s := 72) (by norm_num) hαlo hlo h9
  rw [show (Frozen.k6Even : ℝ) = (1089 : ℕ) / (2500 : ℕ) by norm_num [Frozen.k6Even]]
  exact h

/-- The lower energy weights of the residual certificate. -/
theorem evenCapEl_le (a : Fin 1257) : (evenCapEl a : ℝ) / 2 ^ 40 ≤
    evenCapSigma a ^ 2 * ballEnergyWeight evenRoot evenTrialFunction a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := evenCapModeOk_spec a
  obtain ⟨-, hαlo, -⟩ := evenCapRoot_mem a
  obtain ⟨hlo, -⟩ := evenCapMass_mem a
  have h := energy_ge_of_check (cn := 1) (cd := 1) (s := 40) (by norm_num) hαlo hlo h10
  rw [Nat.cast_one, div_one, one_mul] at h
  exact h

/-- The energy weights of the residual certificate within `1969372928455 / 2 ^ 60`. -/
theorem evenCapEh_abs (a : Fin 1257) :
    |evenCapSigma a ^ 2 * ballEnergyWeight evenRoot evenTrialFunction a -
      (evenCapEh a : ℝ) / 2 ^ 40| ≤ (1969372928455 : ℝ) / 2 ^ 60 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, h13⟩ := evenCapModeOk_spec a
  obtain ⟨hα0, hαlo, hαhi⟩ := evenCapRoot_mem a
  obtain ⟨hlo, hhi⟩ := evenCapMass_mem a
  have hM0 : (0 : ℝ) ≤ ballMassMatrix evenTrialFunction a a := le_trans (by positivity) hlo
  have hu := energy_le_of_check (s := 60) hα0 hαhi hM0 hhi h11
  have hl := energy_ge_of_check (cn := 1) (cd := 1) (s := 60) (by norm_num) hαlo hlo h13
  have hEN : ((evenCapEh a * 2 ^ 20 - 1969372928455 : ℕ) : ℝ) =
      (evenCapEh a : ℝ) * 2 ^ 20 - 1969372928455 := by
    rw [Nat.cast_sub h12, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hu
  rw [hEN, Nat.cast_one, div_one, one_mul] at hl
  unfold ballEnergyWeight evenCapSigma
  have e1 := sub_div_two_pow_sixty (evenCapEh a : ℝ) 1969372928455
  have e2 := add_div_two_pow_sixty (evenCapEh a : ℝ) 1969372928455
  rw [abs_le]
  constructor <;> linarith

/-- The frame scales within relative `2 ^ (-50)` of their tabulated approximations. -/
theorem evenCapRho_rel : ∀ a : Fin 1257,
    |evenRho a - (evenCapR a : ℝ) / 2 ^ 62| ≤ 1 / 2 ^ 50 * ((evenCapR a : ℝ) / 2 ^ 62) := by
  intro a
  exact abs_evenRho_sub_le (by norm_num) (evenCapModeOk_spec a).1

/-- The multipliers of the packed table. -/
theorem evenCapMTab_slot (a : Fin 1257) :
    slot 82 a (evenCapMTab) = evenCapR a * 2 ^ (17 - evenCapP a) := by
  have h := slot_packed_eq (w := 82) (n := 1257) (f := fun k ↦ evenCapR k * 2 ^ (17 - evenCapP k))
    (fun k hk ↦ (evenCapModeOk_spec ⟨k, hk⟩).2.2.1) a
  rw [← evenCapMTab_eq] at h
  rw [h]
  simp only [a.isLt, ↓reduceIte]

/-- The diagonal mass shifts of the packed table. -/
theorem evenCapDgTab_slot (a : Fin 1257) : slot 36 a (evenCapDgTab) = evenCapDg a := by
  have h := slot_packed_eq (w := 36) (n := 1257) (f := evenCapDg)
    (fun k hk ↦ (evenCapModeOk_spec ⟨k, hk⟩).2.2.2.1) a
  rw [← evenCapDgTab_eq] at h
  rw [h]
  simp only [a.isLt, ↓reduceIte]

/-- **The center entries.** The center rounds `σ_a σ_b ρ̂_a ρ̂_b E_ab / 2 ^ 35` plus the diagonal
mass shift to `2 ^ (-41)`. -/
theorem evenCapCenter_entry (a b : Fin 1257) :
    |evenCapSigma a * evenCapSigma b * ((evenCapR a : ℝ) / 2 ^ 62 * ((evenCapR b : ℝ) / 2 ^ 62) *
        ((evenQEntry a b : ℝ) / 2 ^ 35)) + (if a = b then (evenCapDg a : ℝ) / 2 ^ 40 else 0) -
        evenCapCenter a b| ≤ 1 / 2 ^ 41 := by
  obtain ⟨hgA, -, -, haA, hiA⟩ := evenGroupOf_spec a
  obtain ⟨hgB, -, -, haB, hiB⟩ := evenGroupOf_spec b
  have hent := centerEntryOk_of_blockCheck (evenCapCenter_all _ hgA ⟨_, hgB⟩) haA hiA haB hiB
  have hint := centerEntryOk_spec hent
  rw [evenCapMTab_slot a, evenCapMTab_slot b] at hint
  have hd : (if (a : ℕ) = b then slotBias 106 * 2 ^ 147 + slot 36 b (evenCapDgTab) * 2 ^ 147
      else slotBias 106 * 2 ^ 147) =
      (slotBias 106 + if a = b then evenCapDg a else 0) * 2 ^ 147 := by
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, evenCapDgTab_slot]; ring
    · have hab' : (a : ℕ) ≠ b := fun h ↦ hab (Fin.ext h)
      simp only [hab, hab', ↓reduceIte]; ring
  rw [hd] at hint
  have hE : ((tileEntryBiased evenLocTile evenLocPos evenLocSwap evenTileW evenTileS evenTileLit
      (evenGroupOf a) (evenGroupOf b) (evenMode a).column (evenMode b).column : ℕ) : ℤ) - 2 ^ 63 =
        evenQEntry a b := (evenQEntry_eq_tileEntry a b).symm
  have hc : ((slot 106 a (evenCapA.getNat b) : ℕ) : ℤ) =
      signedSlot 106 a (evenCapA.getNat b) + (slotBias 106 : ℕ) := by
    simp only [signedSlot]; ring
  have h := abs_center_entry_le' (q := 3) (P := 17) (K := 147) (by norm_num)
    ((evenCapModeOk_spec a).2.1) ((evenCapModeOk_spec b).2.1) rfl hE hc hint
  have hdiag : (((if a = b then evenCapDg a else 0 : ℕ)) : ℝ) / 2 ^ 40 =
      if a = b then (evenCapDg a : ℝ) / 2 ^ 40 else 0 := by
    split_ifs <;> first | rfl | rw [Nat.cast_zero, zero_div]
  rw [hdiag] at h
  exact h

/-- The products of the scaled frame approximations and the certified entries are bounded. -/
theorem evenCapGamma (a b : Fin 1257) :
    |evenCapSigma a * evenCapSigma b * ((evenCapR a : ℝ) / 2 ^ 62 * ((evenCapR b : ℝ) / 2 ^ 62) *
      ((evenQEntry a b : ℝ) / 2 ^ 35))| ≤
      1 / 2 ^ 41 + (18479738690 : ℝ) / 2 ^ 40 + (slotBias 43 : ℝ) / 2 ^ 40 := by
  have h := evenCapCenter_entry a b
  have hd : |(if a = b then (evenCapDg a : ℝ) / 2 ^ 40 else 0)| ≤ (18479738690 : ℝ) / 2 ^ 40 := by
    have h5 := (evenCapModeOk_spec a).2.2.2.2.1
    have : (evenCapDg a : ℝ) ≤ 18479738690 := by exact_mod_cast h5
    split_ifs
    · rw [abs_of_nonneg (by positivity)]; gcongr
    · rw [abs_zero]; positivity
  have hc : |evenCapCenter a b| ≤ (slotBias 43 : ℝ) / 2 ^ 40 := by
    have hg := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) (evenCapA_guard b) a.isLt
    have hg' : |(signedSlot 106 a (evenCapA.getNat b) : ℝ)| ≤ (slotBias 43 : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hg
    unfold evenCapCenter
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
    gcongr
  rw [abs_le] at h hd hc ⊢
  constructor <;> linarith [h.1, h.2, hd.1, hd.2, hc.1, hc.2]

/-- The weighted norm of the scaled frame scales. -/
theorem evenCapX0 : ∑ a : Fin 1257, (evenCapSigma a * evenRho a) ^ 2 ≤
    (4071441723911 / 250000000000 : ℝ) ^ 2 := by
  have h := sum_sq_scaled_le (N := 1257) (q := 3) (P := 17) (e := 0) (ρ := evenRho)
    (r := evenCapR) (p := evenCapP) (F := fun _ ↦ 1) (η := 1 / 2 ^ 50)
    (S := 1514173947269704243462537255753624528482615109632)
    (by positivity) (fun a ↦ (evenCapModeOk_spec a).2.1) evenRho_nonneg evenCapRho_rel
    (by have := evenCapSum0; simp only [one_pow, mul_one]; exact_mod_cast this)
  simp only [Nat.cast_one, pow_zero, div_one, mul_one] at h
  refine h.trans ?_
  norm_num

/-- The weighted norm with the node magnitudes. -/
theorem evenCapX1 : ∑ a : Fin 1257, (evenCapSigma a * evenRho a * (evenQMag a : ℝ)) ^ 2 ≤
    (2033340469561 / 1000000000000 : ℝ) ^ 2 := by
  have h := sum_sq_scaled_le (N := 1257) (q := 3) (P := 17) (e := 48) (ρ := evenRho)
    (r := evenCapR) (p := evenCapP) (F := evenNodeMag) (η := 1 / 2 ^ 50)
    (S := 1870075470411944475607567468088172817716480911179359223333546922855080681472)
    (by positivity) (fun a ↦ (evenCapModeOk_spec a).2.1) evenRho_nonneg evenCapRho_rel
    (by exact_mod_cast evenCapSum1)
  have e : ∀ a : Fin 1257, ((evenQMag a : ℚ) : ℝ) = (evenNodeMag a : ℝ) / 2 ^ 48 := fun a ↦ by
    rw [evenQMag, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  simp only [e]
  refine h.trans ?_
  norm_num

/-- The weighted norm with the amplitude bounds. -/
theorem evenCapX2 : ∑ a : Fin 1257, (evenCapSigma a * evenRho a * (evenQAmp a : ℝ)) ^ 2 ≤
    (1051232449412817 / 200000000000 : ℝ) ^ 2 := by
  have h := sum_sq_scaled_le (N := 1257) (q := 3) (P := 17) (e := 20) (ρ := evenRho)
    (r := evenCapR) (p := evenCapP) (F := evenAmp) (η := 1 / 2 ^ 50)
    (S := 173419005986714150092524256867098014128487897681801046386993528832)
    (by positivity) (fun a ↦ (evenCapModeOk_spec a).2.1) evenRho_nonneg evenCapRho_rel
    (by exact_mod_cast evenCapSum2)
  have e : ∀ a : Fin 1257, ((evenQAmp a : ℚ) : ℝ) = (evenAmp a : ℝ) / 2 ^ 20 := fun a ↦ by
    rw [evenQAmp, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  simp only [e]
  refine h.trans ?_
  norm_num

/-- **The center bound.** -/
theorem evenCapCenter_bound :
    BilinearBound (fun k l ↦ evenCapSigma k * ballShiftedMatrix evenTrialFunction k l *
      evenCapSigma l - evenCapCenter k l) (23163877 / 1000000000000 : ℝ) := by
  have hσ : ∀ a, 0 ≤ evenCapSigma a := fun a ↦ by unfold evenCapSigma; positivity
  have key := bilinearBound_shifted_sub_center (N := 1257)
    (A := ballCompensationMatrix evenTrialFunction) (M := ballMassMatrix evenTrialFunction)
    (Q := fun a b ↦ (evenQEntry a b : ℝ) / 2 ^ 35) (c := evenCapCenter)
    (σ := evenCapSigma) (ρ := evenRho)
    (ρh := fun a ↦ (evenCapR a : ℝ) / 2 ^ 62) (μ := fun a ↦ (evenQMag a : ℝ))
    (ν := fun a ↦ (evenQAmp a : ℝ)) (dg := fun a ↦ (evenCapDg a : ℝ) / 2 ^ 40)
    (δ := (Frozen.deltaQ : ℝ)) (εA := (evenQEpsA : ℝ)) (εR := (evenQEpsR : ℝ))
    (εN := (evenQEpsN : ℝ)) (εB := (evenQEpsB : ℝ)) (η := 1 / 2 ^ 50) (τ := 1 / 2 ^ 41)
    (τd := (356 : ℝ) / 2 ^ 40)
    (Γ := 1 / 2 ^ 41 + (18479738690 : ℝ) / 2 ^ 40 + (slotBias 43 : ℝ) / 2 ^ 40)
    (X₀ := 4071441723911 / 250000000000) (X₁ := 2033340469561 / 1000000000000)
    (X₂ := 1051232449412817 / 200000000000) (s := 36) hσ evenRho_nonneg
    (fun a ↦ by simp only [evenQMag]; positivity) (fun a ↦ by simp only [evenQAmp]; positivity)
    (by norm_num [evenQEpsA]) (by norm_num [evenQEpsR])
    (by have : (0 : ℚ) ≤ evenQEpsN := (by unfold evenQEpsN; positivity); exact_mod_cast this)
    (by have : (0 : ℚ) ≤ evenQEpsB := (by unfold evenQEpsB evenQEpsN; positivity)
        exact_mod_cast this)
    abs_evenCompensation_sub_le
    (fun a b h ↦ ballMassMatrix_evenTrialFunction_eq_zero h) (by positivity)
    (fun a ↦ by positivity) evenCapRho_rel evenCapCenter_entry evenCapGamma evenCapMassShift
    evenCapX0 evenCapX1 evenCapX2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by positivity) (by positivity)
  refine key.mono ?_
  norm_num [evenQEpsA, evenQEpsR, evenQEpsN, evenQEpsB, evenWeightBound, slotBias_eq]

end NavierStokes.Nonuniqueness.Ball
