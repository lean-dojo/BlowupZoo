/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.MassAll
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Modes
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.CenterAll
public import NavierStokes.Nonuniqueness.Ball.CaptureCenter
public import NavierStokes.Nonuniqueness.Ball.CaptureCenterInputs
public import NavierStokes.Nonuniqueness.Ball.CaptureTableBounds
public import NavierStokes.Nonuniqueness.Ball.OddCapture

/-!
# The odd center within its bilinear bound

`oddCapCenter_bound`: the scaled shifted compensation matrix `σ (A + δ_Q M) σ` of the odd trial
family is within the bilinear bound `21730989 / 1000000000000` of the center `oddCapCenter`, from
the certified
entries of `oddQ_mem` (four envelopes), the block checks of the center (`oddCapCenter_all`), the
frame scales and squared norms of the modes (`oddCapModes`, `oddCapMass_all`) and the weight norms
(`oddCapSum0`, `oddCapSum1`, `oddCapSum2`), through
`bilinearBound_shifted_sub_center`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Analysis.Matrix PDE.Fluid.Stokes.Ball Finset Real

/-- Each of the 1260 odd center rows occupies 1260 slots of 109 bits and passes the
46-bit signed guard. This bounds decoded integer entries by `slotBias 46` before
conversion to the real center scale. -/
theorem oddCapA_guard :
    ∀ i : Fin 1260, signedGuardCheck 109 46 1260 (oddCapA.getNat i.val) = true := by
  cega [fast, batch := 64]

/-- The checks of mode `a`, unfolded. -/
theorem oddCapModeOk_spec (a : Fin 1260) :
    (a = 0 ∨ rhoCheck (oddRadialMode a).kind (oddRadialMode a).numerator (oddCapR a) 62 50 = true) ∧
      oddCapP a ≤ 15 ∧ oddCapR a * 2 ^ (15 - oddCapP a) < 2 ^ 79 ∧ oddCapDg a < 2 ^ 36 ∧
      oddCapDg a ≤ 29475990633 ∧ 118 ≤ oddCapDg a ∧
      (oddCapDg a - 118) * 5000 * 2 ^ (2 * oddCapP a) ≤ 2 ^ (2 * 0) * oddCapMlo a ∧
      2 ^ (2 * 0) * oddCapMhi a ≤ (oddCapDg a + 118) * 5000 * 2 ^ (2 * oddCapP a) ∧
      oddCapG a * (2500 * 200) * 2 ^ 178 * 2 ^ (2 * oddCapP a) ≤
        1113 * 2 ^ (2 * 0 + 72) * oddCapElo a ∧
      oddCapEl a * (1 * 200) * 2 ^ 178 * 2 ^ (2 * oddCapP a) ≤
        1 * 2 ^ (2 * 0 + 40) * oddCapElo a ∧
      2 ^ (2 * 0 + 60) * oddCapEhi a ≤
        (oddCapEh a * 2 ^ 20 + 195068458213) * 200 * 2 ^ 178 * 2 ^ (2 * oddCapP a) ∧
      195068458213 ≤ oddCapEh a * 2 ^ 20 ∧
      (oddCapEh a * 2 ^ 20 - 195068458213) * (1 * 200) * 2 ^ 178 * 2 ^ (2 * oddCapP a) ≤
        1 * 2 ^ (2 * 0 + 60) * oddCapElo a := by
  have h := oddCapModes a
  simp only [oddCapModeOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  exact ⟨h1.imp_left Fin.ext, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- The root of mode `a` lies in its root interval. -/
theorem oddCapRoot_mem (a : Fin 1260) : 0 ≤ oddRoot a ∧
    (((oddRadialMode a).numerator - 1 : ℕ) : ℝ) / 2 ^ 64 ≤ oddRoot a ∧
      oddRoot a ≤ (((oddRadialMode a).numerator : ℝ) + 1) / 2 ^ 64 := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hn := (oddRadialMode_spec 0).2.2.2 rfl
    rw [oddRoot_zero, hn]
    norm_num
  · exact root_bounds ((oddRadialMode_spec a).2.2.1 ha).2 (abs_oddRoot_sub_numerator_lt ha)

/-- The squared norm of mode `a` against its tabulated bounds. -/
theorem oddCapMass_mem (a : Fin 1260) :
    (oddCapMlo a : ℝ) / 2 ^ 40 ≤ ballMassMatrix oddTrialFunction a a ∧
      ballMassMatrix oddTrialFunction a a ≤ (oddCapMhi a : ℝ) / 2 ^ 40 := by
  rcases eq_or_ne a 0 with rfl | ha
  · have h0 : oddCapMlo ((0 : Fin 1260) : ℕ) = 150917072043273392 := by cega [fast]
    have h1 : oddCapMhi ((0 : Fin 1260) : ℕ) = 150917072043273393 := by cega [fast]
    rw [ballMassMatrix_oddTrialFunction_zero, h0, h1]
    have := Real.pi_gt_d20
    have := Real.pi_lt_d20
    constructor <;> norm_num <;> linarith
  · have h := oddCapMass_all a a.isLt
    have hv : a.val ≠ 0 := fun h' ↦ ha (Fin.ext h')
    exact oddMass_mem ha (h.resolve_left hv)

/-- The diagonal mass shift `dg_a` within `118 / 2 ^ 40` of `δ_Q σ_a² M_aa`. -/
theorem oddCapMassShift (a : Fin 1260) :
    |(Frozen.deltaQ : ℝ) * oddCapSigma a ^ 2 * ballMassMatrix oddTrialFunction a a -
      (oddCapDg a : ℝ) / 2 ^ 40| ≤ (118 : ℝ) / 2 ^ 40 := by
  obtain ⟨-, -, -, -, -, h6, h7, h8, -⟩ := oddCapModeOk_spec a
  obtain ⟨hlo, hhi⟩ := oddCapMass_mem a
  exact abs_massShift_sub_le h6 hlo hhi h7 h8

/-- The K₆ weights below `2 ^ 72 K₆ σ² e`. -/
theorem oddCapG_le (a : Fin 1260) : (oddCapG a : ℝ) / 2 ^ 72 ≤
    (Frozen.k6Odd : ℝ) * (oddCapSigma a ^ 2 * ballEnergyWeight oddRoot oddTrialFunction a) := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := oddCapModeOk_spec a
  obtain ⟨-, hαlo, -⟩ := oddCapRoot_mem a
  obtain ⟨hlo, -⟩ := oddCapMass_mem a
  have h := energy_ge_of_check (cn := 1113) (cd := 2500) (s := 72) (by norm_num) hαlo hlo h9
  rw [show (Frozen.k6Odd : ℝ) = (1113 : ℕ) / (2500 : ℕ) by norm_num [Frozen.k6Odd]]
  exact h

/-- The lower energy weights of the residual certificate. -/
theorem oddCapEl_le (a : Fin 1260) : (oddCapEl a : ℝ) / 2 ^ 40 ≤
    oddCapSigma a ^ 2 * ballEnergyWeight oddRoot oddTrialFunction a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := oddCapModeOk_spec a
  obtain ⟨-, hαlo, -⟩ := oddCapRoot_mem a
  obtain ⟨hlo, -⟩ := oddCapMass_mem a
  have h := energy_ge_of_check (cn := 1) (cd := 1) (s := 40) (by norm_num) hαlo hlo h10
  rw [Nat.cast_one, div_one, one_mul] at h
  exact h

/-- The energy weights of the residual certificate within `195068458213 / 2 ^ 60`. -/
theorem oddCapEh_abs (a : Fin 1260) :
    |oddCapSigma a ^ 2 * ballEnergyWeight oddRoot oddTrialFunction a -
      (oddCapEh a : ℝ) / 2 ^ 40| ≤ (195068458213 : ℝ) / 2 ^ 60 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, h13⟩ := oddCapModeOk_spec a
  obtain ⟨hα0, hαlo, hαhi⟩ := oddCapRoot_mem a
  obtain ⟨hlo, hhi⟩ := oddCapMass_mem a
  have hM0 : (0 : ℝ) ≤ ballMassMatrix oddTrialFunction a a := le_trans (by positivity) hlo
  have hu := energy_le_of_check (s := 60) hα0 hαhi hM0 hhi h11
  have hl := energy_ge_of_check (cn := 1) (cd := 1) (s := 60) (by norm_num) hαlo hlo h13
  have hEN : ((oddCapEh a * 2 ^ 20 - 195068458213 : ℕ) : ℝ) =
      (oddCapEh a : ℝ) * 2 ^ 20 - 195068458213 := by
    rw [Nat.cast_sub h12, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hu
  rw [hEN, Nat.cast_one, div_one, one_mul] at hl
  unfold ballEnergyWeight oddCapSigma
  have e1 := sub_div_two_pow_sixty (oddCapEh a : ℝ) 195068458213
  have e2 := add_div_two_pow_sixty (oddCapEh a : ℝ) 195068458213
  rw [abs_le]
  constructor <;> linarith

/-- The frame scales within relative `2 ^ (-50)` of their tabulated approximations. -/
theorem oddCapRho_rel : ∀ a : Fin 1260,
    |oddRho a - (oddCapR a : ℝ) / 2 ^ 62| ≤ 1 / 2 ^ 50 * ((oddCapR a : ℝ) / 2 ^ 62) := by
  intro a
  rcases eq_or_ne a 0 with rfl | ha
  · have hr : oddCapR ((0 : Fin 1260) : ℕ) = 11559782567510551731 := by cega [fast]
    rw [oddRho_zero, hr]
    have hp := Real.pi_gt_d20
    have hp' := Real.pi_lt_d20
    refine abs_sub_le_of_sq_mem (Real.sqrt_nonneg _) (by positivity) (by positivity)
      (by norm_num) ?_ ?_ <;> rw [Real.sq_sqrt (by positivity)] <;> norm_num <;> linarith
  · obtain ⟨h1, -⟩ := oddCapModeOk_spec a
    exact abs_oddRho_sub_le ha (by norm_num) (h1.resolve_left ha)

/-- The multipliers of the packed table. -/
theorem oddCapMTab_slot (a : Fin 1260) :
    slot 79 a (oddCapMTab) = oddCapR a * 2 ^ (15 - oddCapP a) := by
  have h := slot_packed_eq (w := 79) (n := 1260) (f := fun k ↦ oddCapR k * 2 ^ (15 - oddCapP k))
    (fun k hk ↦ (oddCapModeOk_spec ⟨k, hk⟩).2.2.1) a
  rw [← oddCapMTab_eq] at h
  rw [h]
  simp only [a.isLt, ↓reduceIte]

/-- The diagonal mass shifts of the packed table. -/
theorem oddCapDgTab_slot (a : Fin 1260) : slot 36 a (oddCapDgTab) = oddCapDg a := by
  have h := slot_packed_eq (w := 36) (n := 1260) (f := oddCapDg)
    (fun k hk ↦ (oddCapModeOk_spec ⟨k, hk⟩).2.2.2.1) a
  rw [← oddCapDgTab_eq] at h
  rw [h]
  simp only [a.isLt, ↓reduceIte]

/-- **The center entries.** The center rounds `σ_a σ_b ρ̂_a ρ̂_b E_ab / 2 ^ 35` plus the diagonal
mass shift to `2 ^ (-41)`. -/
theorem oddCapCenter_entry (a b : Fin 1260) :
    |oddCapSigma a * oddCapSigma b * ((oddCapR a : ℝ) / 2 ^ 62 * ((oddCapR b : ℝ) / 2 ^ 62) *
        ((oddQEntry a b : ℝ) / 2 ^ 35)) + (if a = b then (oddCapDg a : ℝ) / 2 ^ 40 else 0) -
        oddCapCenter a b| ≤ 1 / 2 ^ 41 := by
  obtain ⟨hgA, -, -, haA, hiA⟩ := oddGroupOf_spec a
  obtain ⟨hgB, -, -, haB, hiB⟩ := oddGroupOf_spec b
  have hent := centerEntryOk_of_blockCheck (oddCapCenter_all _ hgA ⟨_, hgB⟩) haA hiA haB hiB
  have hint := centerEntryOk_spec hent
  rw [oddCapMTab_slot a, oddCapMTab_slot b] at hint
  have hd : (if (a : ℕ) = b then slotBias 109 * 2 ^ 149 + slot 36 b (oddCapDgTab) * 2 ^ 149
      else slotBias 109 * 2 ^ 149) =
      (slotBias 109 + if a = b then oddCapDg a else 0) * 2 ^ 149 := by
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, oddCapDgTab_slot]; ring
    · have hab' : (a : ℕ) ≠ b := fun h ↦ hab (Fin.ext h)
      simp only [hab, hab', ↓reduceIte]; ring
  rw [hd] at hint
  have hE : ((tileEntryBiased oddLocTile oddLocPos oddLocSwap oddTileW oddTileS oddTileLit
      (oddGroupOf a) (oddGroupOf b) (oddMode a).column (oddMode b).column : ℕ) : ℤ) - 2 ^ 63 =
        oddQEntry a b := (oddQEntry_eq_tileEntry a b).symm
  have hc : ((slot 109 a (oddCapA.getNat b) : ℕ) : ℤ) =
      signedSlot 109 a (oddCapA.getNat b) + (slotBias 109 : ℕ) := by
    simp only [signedSlot]; ring
  have h := abs_center_entry_le' (q := 0) (P := 15) (K := 149) (by norm_num)
    ((oddCapModeOk_spec a).2.1) ((oddCapModeOk_spec b).2.1) rfl hE hc hint
  have hdiag : (((if a = b then oddCapDg a else 0 : ℕ)) : ℝ) / 2 ^ 40 =
      if a = b then (oddCapDg a : ℝ) / 2 ^ 40 else 0 := by
    split_ifs <;> first | rfl | rw [Nat.cast_zero, zero_div]
  rw [hdiag] at h
  exact h

/-- The products of the scaled frame approximations and the certified entries are bounded. -/
theorem oddCapGamma (a b : Fin 1260) :
    |oddCapSigma a * oddCapSigma b * ((oddCapR a : ℝ) / 2 ^ 62 * ((oddCapR b : ℝ) / 2 ^ 62) *
      ((oddQEntry a b : ℝ) / 2 ^ 35))| ≤
      1 / 2 ^ 41 + (29475990633 : ℝ) / 2 ^ 40 + (slotBias 46 : ℝ) / 2 ^ 40 := by
  have h := oddCapCenter_entry a b
  have hd : |(if a = b then (oddCapDg a : ℝ) / 2 ^ 40 else 0)| ≤ (29475990633 : ℝ) / 2 ^ 40 := by
    have h5 := (oddCapModeOk_spec a).2.2.2.2.1
    have : (oddCapDg a : ℝ) ≤ 29475990633 := by exact_mod_cast h5
    split_ifs
    · rw [abs_of_nonneg (by positivity)]; gcongr
    · rw [abs_zero]; positivity
  have hc : |oddCapCenter a b| ≤ (slotBias 46 : ℝ) / 2 ^ 40 := by
    have hg := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) (oddCapA_guard b) a.isLt
    have hg' : |(signedSlot 109 a (oddCapA.getNat b) : ℝ)| ≤ (slotBias 46 : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hg
    unfold oddCapCenter
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
    gcongr
  rw [abs_le] at h hd hc ⊢
  constructor <;> linarith [h.1, h.2, hd.1, hd.2, hc.1, hc.2]

/-- The weighted norm of the scaled frame scales. -/
theorem oddCapX0 : ∑ a : Fin 1260, (oddCapSigma a * oddRho a) ^ 2 ≤
    (574090354641 / 250000000000 : ℝ) ^ 2 := by
  have h := sum_sq_scaled_le (N := 1260) (q := 0) (P := 15) (e := 0) (ρ := oddRho)
    (r := oddCapR) (p := oddCapP) (F := fun _ ↦ 1) (η := 1 / 2 ^ 50)
    (S := 120420330689751062750569812093324376785585922048)
    (by positivity) (fun a ↦ (oddCapModeOk_spec a).2.1) oddRho_nonneg oddCapRho_rel
    (by have := oddCapSum0; simp only [one_pow, mul_one]; exact_mod_cast this)
  simp only [Nat.cast_one, pow_zero, div_one, mul_one] at h
  refine h.trans ?_
  norm_num

/-- The weighted norm with the node magnitudes. -/
theorem oddCapX1 : ∑ a : Fin 1260, (oddCapSigma a * oddRho a * (oddQMag a : ℝ)) ^ 2 ≤
    (2123272629401 / 1000000000000 : ℝ) ^ 2 := by
  have h := sum_sq_scaled_le (N := 1260) (q := 0) (P := 15) (e := 48) (ρ := oddRho)
    (r := oddCapR) (p := oddCapP) (F := oddNodeMag) (η := 1 / 2 ^ 50)
    (S := 8156623923400119462662354495553470803722623881888484833371920329754930012160)
    (by positivity) (fun a ↦ (oddCapModeOk_spec a).2.1) oddRho_nonneg oddCapRho_rel
    (by exact_mod_cast oddCapSum1)
  have e : ∀ a : Fin 1260, ((oddQMag a : ℚ) : ℝ) = (oddNodeMag a : ℝ) / 2 ^ 48 := fun a ↦ by
    rw [oddQMag, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  simp only [e]
  refine h.trans ?_
  norm_num

/-- The weighted norm with the amplitude bounds. -/
theorem oddCapX2 : ∑ a : Fin 1260, (oddCapSigma a * oddRho a * (oddQAmp a : ℝ)) ^ 2 ≤
    (219418869864871 / 250000000000 : ℝ) ^ 2 := by
  have h := sum_sq_scaled_le (N := 1260) (q := 0) (P := 15) (e := 20) (ρ := oddRho)
    (r := oddCapR) (p := oddCapP) (F := oddAmp) (η := 1 / 2 ^ 50)
    (S := 19341363592645754285756271457841386549214636833674330990807351296)
    (by positivity) (fun a ↦ (oddCapModeOk_spec a).2.1) oddRho_nonneg oddCapRho_rel
    (by exact_mod_cast oddCapSum2)
  have e : ∀ a : Fin 1260, ((oddQAmp a : ℚ) : ℝ) = (oddAmp a : ℝ) / 2 ^ 20 := fun a ↦ by
    rw [oddQAmp, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  simp only [e]
  refine h.trans ?_
  norm_num

/-- **The center bound.** -/
theorem oddCapCenter_bound :
    BilinearBound (fun k l ↦ oddCapSigma k * ballShiftedMatrix oddTrialFunction k l *
      oddCapSigma l - oddCapCenter k l) (21730989 / 1000000000000 : ℝ) := by
  have hσ : ∀ a, 0 ≤ oddCapSigma a := fun a ↦ by unfold oddCapSigma; positivity
  have key := bilinearBound_shifted_sub_center (N := 1260)
    (A := ballCompensationMatrix oddTrialFunction) (M := ballMassMatrix oddTrialFunction)
    (Q := fun a b ↦ (oddQEntry a b : ℝ) / 2 ^ 35) (c := oddCapCenter)
    (σ := oddCapSigma) (ρ := oddRho)
    (ρh := fun a ↦ (oddCapR a : ℝ) / 2 ^ 62) (μ := fun a ↦ (oddQMag a : ℝ))
    (ν := fun a ↦ (oddQAmp a : ℝ)) (dg := fun a ↦ (oddCapDg a : ℝ) / 2 ^ 40)
    (δ := (Frozen.deltaQ : ℝ)) (εA := (oddQEpsA : ℝ)) (εR := (oddQEpsR : ℝ))
    (εN := (oddQEpsN : ℝ)) (εB := (oddQEpsB : ℝ)) (η := 1 / 2 ^ 50) (τ := 1 / 2 ^ 41)
    (τd := (118 : ℝ) / 2 ^ 40)
    (Γ := 1 / 2 ^ 41 + (29475990633 : ℝ) / 2 ^ 40 + (slotBias 46 : ℝ) / 2 ^ 40)
    (X₀ := 574090354641 / 250000000000) (X₁ := 2123272629401 / 1000000000000)
    (X₂ := 219418869864871 / 250000000000) (s := 36) hσ oddRho_nonneg
    (fun a ↦ by simp only [oddQMag]; positivity) (fun a ↦ by simp only [oddQAmp]; positivity)
    (by norm_num [oddQEpsA]) (by norm_num [oddQEpsR])
    (by have : (0 : ℚ) ≤ oddQEpsN := (by unfold oddQEpsN; positivity); exact_mod_cast this)
    (by have : (0 : ℚ) ≤ oddQEpsB := (by unfold oddQEpsB oddQEpsN; positivity)
        exact_mod_cast this)
    abs_oddCompensation_sub_le
    (fun a b h ↦ ballMassMatrix_oddTrialFunction_eq_zero h) (by positivity)
    (fun a ↦ by positivity) oddCapRho_rel oddCapCenter_entry oddCapGamma oddCapMassShift
    oddCapX0 oddCapX1 oddCapX2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by positivity) (by positivity)
  refine key.mono ?_
  norm_num [oddQEpsA, oddQEpsR, oddQEpsN, oddQEpsB, oddWeightBound, slotBias_eq]

end NavierStokes.Nonuniqueness.Ball
