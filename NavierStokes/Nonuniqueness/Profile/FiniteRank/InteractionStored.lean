/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionTables
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FrozenEvenFields
public import NavierStokes.Nonuniqueness.Profile.Certificates.ThetaNodeCosRows
public import NavierStokes.Nonuniqueness.Profile.Certificates.ThetaNodeSinRows

/-!
# Wide data rows of the stored even fields

The interaction rows read the coefficients of a stored even field from rows of `150` slots wide
enough for the first packed stage, on the common grid `2^D`: the radial and swirl numerators
of `storedEvenTables j` scaled by `2^(D - P)` and the polar overwrite as the three-term stencil
of the scaled radial numerators (`storedWideRow`, packed by chunks of `32` rows in
`storedWideChunk`). A passing `storedWideCheck` and `fieldRowsCheck` give the hypotheses
`FieldRows` of the interaction chain for `storedEvenField j` (`fieldRows_storedEvenField`). The
interaction of the fields `frozenEvenFields j = -(4π)^(-1/2) storedEvenField j` is `(4π)^(-2)`
times that of the stored fields (`sum_integral_interaction_frozenEvenFields`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics Finset MeasureTheory

/-- The radial (`A = 0`) or swirl (`A ≠ 0`) numerator of the entry `(m, l)` of a stored even
field, scaled to the grid `2^D`. -/
def storedScaledNumer (D : ℕ) (T : StoredTables 32 300 150) (A m l : ℕ) : ℤ :=
  cond (Nat.beq A 0) (signedSlot 32 l (T.radial.getNat m) * 2 ^ (D - T.radialPrecision))
    (signedSlot 32 l (T.swirl.getNat m) * 2 ^ (D - T.swirlPrecision))

/-- The scaled radial numerator, zero outside the modes. -/
def storedRadialExt (D : ℕ) (T : StoredTables 32 300 150) (k l : ℕ) : ℤ :=
  if k < 300 then storedScaledNumer D T 0 k l else 0

/-- The wide row `m` of the array `A` (`0` radial, `1` polar overwrite, `2` swirl) in `150`
slots of width `w`. -/
def storedWideRow (w D : ℕ) (T : StoredTables 32 300 150) (A m : ℕ) : ℕ :=
  biasedPack w 150 fun l ↦ cond (Nat.beq A 1)
    (-(6 * storedRadialExt D T m l +
      (if 1 ≤ m then (2 * (m : ℤ) + 1) * storedRadialExt D T (m - 1) l else 0) -
      (2 * (m : ℤ) + 3) * storedRadialExt D T (m + 1) l))
    (storedScaledNumer D T A m l)

/-- The wide rows `32 c, …, 32 c + 31` of the array `A`. -/
def storedWideChunk (w D : ℕ) (T : StoredTables 32 300 150) (A c : ℕ) : ℕ :=
  packSlots (w * 150) 32 fun i ↦ storedWideRow w D T A (32 * c + i)

/-- The check that the radial and swirl rows hold the scaled numerators of the table. -/
def storedWideCheck (w D : ℕ) (T : StoredTables 32 300 150) (rad sw : ℕ → ℕ) : Bool :=
  Nat.ble T.radialPrecision D && Nat.ble T.swirlPrecision D &&
    natAll 300 fun m ↦ natAll 150 fun l ↦
      decide (signedSlot w l (rad m) = storedScaledNumer D T 0 m l) &&
        decide (signedSlot w l (sw m) = storedScaledNumer D T 2 m l)

/-- The stored-width and row-guard checks identify the widened radial, overwritten polar and swirl
rows with the stored even field. -/
theorem fieldRows_storedEvenField {j : Fin 19} {D w d : ℕ} {rad pol sw : ℕ → ℕ}
    (h₁ : storedWideCheck w D (storedEvenTables j) rad sw = true)
    (h₂ : fieldRowsCheck 300 150 w d rad pol sw = true) :
    FieldRows (storedEvenField j) D w d rad pol sw := by
  simp only [storedWideCheck, Bool.and_eq_true, Nat.ble_eq] at h₁
  obtain ⟨⟨hr, hs⟩, h⟩ := h₁
  have hm : ∀ (m : Fin 300) (l : Fin 150),
      signedSlot w l (rad m) = storedScaledNumer D (storedEvenTables j) 0 m l ∧
      signedSlot w l (sw m) = storedScaledNumer D (storedEvenTables j) 2 m l := by
    intro m l
    have := natAll_spec (natAll_spec h m.isLt) l.isLt
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  refine fieldRows_of_check (fun m l ↦ ?_) (fun m l ↦ ?_) h₂
  · rw [storedEvenField_radial, (hm m l).1, StoredTables.radialNumerator,
      ← Binary64WordTree.getNat_eq_get, storedScaledNumer]
    simp only [Nat.beq_refl, Bool.cond_true]
    push_cast
    rw [show (2 : ℝ) ^ D = 2 ^ (D - (storedEvenTables j).radialPrecision) *
      2 ^ (storedEvenTables j).radialPrecision by rw [← pow_add, Nat.sub_add_cancel hr]]
    field_simp
  · rw [storedEvenField_swirl, (hm m l).2, StoredTables.swirlNumerator,
      ← Binary64WordTree.getNat_eq_get, storedScaledNumer]
    simp only [show Nat.beq 2 0 = false from rfl, Bool.cond_false]
    push_cast
    rw [show (2 : ℝ) ^ D = 2 ^ (D - (storedEvenTables j).swirlPrecision) *
      2 ^ (storedEvenTables j).swirlPrecision by rw [← pow_add, Nat.sub_add_cancel hs]]
    field_simp

/-! ### The node rows of the rule in `θ` -/

/-- The stored cosine (`ι = 0`) or sine row of frequency `f` at the `613` nodes of the rule in
`θ`, read by halvings. -/
def thetaNodeRow (ι f : ℕ) : ℕ :=
  slotLookup (352 * 613) 0 9
    (cond (Nat.beq ι 0) SpectralProfile.thetaCosLiteral SpectralProfile.thetaSinLiteral) f

/-- The stored cosine and sine rows. -/
def thetaNodeRowArray (ι : ℕ) : Array ℕ :=
  Array.ofFn (n := 302) fun i ↦ slot (352 * 613) i
    (cond (Nat.beq ι 0) SpectralProfile.thetaCosLiteral SpectralProfile.thetaSinLiteral)

/-- The node rows read from arrays (compiled evaluation). -/
def thetaNodeRowFast (ι f : ℕ) : ℕ :=
  if f < 302 then (thetaNodeRowArray ι).getD f 0 else thetaNodeRow ι f

/-- The array-based θ-node row generator equals the original generator. -/
@[csimp] theorem thetaNodeRow_eq_fast : @thetaNodeRow = @thetaNodeRowFast := by
  funext ι f
  unfold thetaNodeRowFast
  split_ifs with h
  · rw [thetaNodeRow, slotLookup_eq, thetaNodeRowArray, Array.getD_eq_getD_getElem?,
      Array.getElem?_ofFn]
    simp [h]
  · rfl

/-- The θ-node rows encode the 301 required modes in 352-bit slots for the sound 612-panel
trigonometric table. -/
theorem nodeRowsSound_thetaNodeRow :
    NodeRowsSound 612 SpectralProfile.trigTableLiteral612 352 301 thetaNodeRow := by
  refine ⟨fun ι f _ _ ↦ ?_, fun ι f b hι hf hb ↦ ?_⟩
  · rw [thetaNodeRow, slotLookup_eq]
    exact lt_of_lt_of_eq (slot_lt _ _ _) (congrArg (2 ^ ·) (by norm_num))
  rw [thetaNodeRow, slotLookup_eq]
  interval_cases ι
  · simp only [Nat.beq_refl, Bool.cond_true]
    rw [show f = ((⟨f, by omega⟩ : Fin 302) : ℕ) from rfl,
      SpectralProfile.signedSlot_thetaCosLiteral ⟨f, by omega⟩ (by omega),
      SpectralProfile.pairedWordEntry_trigTableWords612]
    simp
  · simp only [show Nat.beq 1 0 = false from rfl, Bool.cond_false]
    rw [show f = ((⟨f, by omega⟩ : Fin 302) : ℕ) from rfl,
      SpectralProfile.signedSlot_thetaSinLiteral ⟨f, by omega⟩ (by omega),
      SpectralProfile.pairedWordEntry_trigTableWords612]

/-- The interaction of the fields of the profile correction is `(4π)^(-2)` times that of the
stored fields. -/
theorem sum_integral_interaction_frozenEvenFields :
    ∑ i, ∑ j, ∫ x, ‖fderiv ℝ (frozenEvenFields j).cartesianVelocity x
        ((frozenEvenFields i).cartesianVelocity x)‖ ^ 2 =
      Ball.eigenvectorNormalization ^ 4 * ∑ i, ∑ j, ∫ x, ‖fderiv ℝ
        (storedEvenField j).cartesianVelocity x ((storedEvenField i).cartesianVelocity x)‖ ^ 2 := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [cartesianVelocity_frozenEvenFields, fderiv_const_smul_field, Pi.smul_apply,
    FunLike.coe_smul, ContinuousLinearMap.map_smul, norm_smul, mul_pow,
    Real.norm_eq_abs]
  have hc : |-Ball.eigenvectorNormalization| ^ 2 = Ball.eigenvectorNormalization ^ 2 := by
    rw [abs_neg, sq_abs]
  rw [hc]
  ring

end NavierStokes.Nonuniqueness.FiniteRank
