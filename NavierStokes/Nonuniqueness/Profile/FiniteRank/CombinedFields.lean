/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionFactors
public import CAS.Numerics.PackedRowMaps

/-!
# Linear combinations of decaying fields and their data rows

`DecayingCoefficients.combine F c s` is the field with coefficients `∑ⱼ cⱼ (F j)` and scale
`s`. Its overwritten polar coefficients and its velocity tables are the combinations of those of
the fields (`overwrittenPolar_combine`, `eval_velocityTrig_combine`). Data rows of a combination
with coefficients `Zⱼ / 2^z` are the packed combinations `∑ⱼ Zⱼ rowⱼ` of the data rows of the
fields moved to a wider slot (`widenRow`, `signedSlot_widenRow`), which gives `FieldRows` of the
combination from those of the fields (`fieldRows_combine`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open Finset PDE.Analysis CAS.Numerics

variable {M L n : ℕ}

namespace DecayingCoefficients

/-- The field with coefficients `∑ⱼ cⱼ (F j)` and scale `s`. -/
def combine (F : Fin n → DecayingCoefficients M L) (c : Fin n → ℝ) (s : ℝ) :
    DecayingCoefficients M L where
  scale := s
  radial m l := ∑ j, c j * (F j).radial m l
  storedPolar m l := ∑ j, c j * (F j).storedPolar m l
  swirl m l := ∑ j, c j * (F j).swirl m l
  pressure m l := ∑ j, c j * (F j).pressure m l

variable (F : Fin n → DecayingCoefficients M L) (c : Fin n → ℝ) (s : ℝ)

/-- The combined field has the spatial scale supplied to `combine`. -/
@[simp] theorem combine_scale : (combine F c s).scale = s := rfl

/-- Combining fields takes the same linear combination of their radial coefficients. -/
theorem combine_radial (m : Fin M) (l : Fin L) :
    (combine F c s).radial m l = ∑ j, c j * (F j).radial m l := rfl

/-- Combining fields takes the same linear combination of their swirl coefficients. -/
theorem combine_swirl (m : Fin M) (l : Fin L) :
    (combine F c s).swirl m l = ∑ j, c j * (F j).swirl m l := rfl

/-- The polar overwrite stencil commutes with the linear combination of fields. -/
theorem overwrittenPolar_combine (m : Fin (M + 1)) (l : Fin L) :
    (combine F c s).overwrittenPolar m l = ∑ j, c j * (F j).overwrittenPolar m l := by
  simp only [overwrittenPolar, evenSinePolarCoefficients, combine_radial,
    SpectralProfile.Eigenpair.divergenceCoefficients, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  ring

private theorem sum_comm_four {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ x, ∑ y, f a b x y = ∑ b, ∑ x, ∑ y, ∑ a, f a b x y := by
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]

/-- The radial velocity table of a combination evaluates to the corresponding combination of radial
tables. -/
theorem eval_radialTrig_combine (β θ : ℝ) :
    (combine F c s).radialTrig.eval β θ = ∑ j, c j * (F j).radialTrig.eval β θ := by
  simp only [radialTrig, DecayingTrig.radialTable, TrigPoly2.eval_sum, TrigPoly2.eval_monomial,
    combine_radial, Finset.mul_sum, Finset.sum_mul, Algebra.algebraMap_self, RingHom.id_apply]
  conv_rhs => rw [sum_comm_four]
  exact sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ sum_congr rfl fun t _ ↦
    sum_congr rfl fun j _ ↦ by ring

/-- The polar velocity table of a combination evaluates to the corresponding combination of polar
tables. -/
theorem eval_polarTrig_combine (β θ : ℝ) :
    (combine F c s).polarTrig.eval β θ = ∑ j, c j * (F j).polarTrig.eval β θ := by
  simp only [polarTrig, DecayingTrig.polarTable, TrigPoly2.eval_sum, TrigPoly2.eval_monomial,
    overwrittenPolar_combine, Finset.mul_sum, Finset.sum_mul, Algebra.algebraMap_self,
    RingHom.id_apply]
  conv_rhs => rw [sum_comm_four]
  exact sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ sum_congr rfl fun t _ ↦
    sum_congr rfl fun j _ ↦ by ring

/-- The swirl velocity table of a combination evaluates to the corresponding combination of swirl
tables. -/
theorem eval_swirlTrig_combine (β θ : ℝ) :
    (combine F c s).swirlTrig.eval β θ = ∑ j, c j * (F j).swirlTrig.eval β θ := by
  simp only [swirlTrig, DecayingTrig.swirlTable, TrigPoly2.eval_sum, TrigPoly2.eval_monomial,
    combine_swirl, Finset.mul_sum, Finset.sum_mul, Algebra.algebraMap_self, RingHom.id_apply]
  conv_rhs => rw [← Finset.sum_comm_cycle]
  exact sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- The velocity tables of a combination are the combinations of the velocity tables. -/
theorem eval_velocityTrig_combine (i : Fin 3) (β θ : ℝ) :
    ((combine F c s).velocityTrig i).eval β θ = ∑ j, c j * ((F j).velocityTrig i).eval β θ := by
  fin_cases i
  · exact eval_radialTrig_combine F c s β θ
  · exact eval_polarTrig_combine F c s β θ
  · exact eval_swirlTrig_combine F c s β θ

/-! ### Data rows of a combination -/

/-- The first `q` slots of `x` moved from width `w` to width `w'`, by halving to depth `d`. -/
def widenRow (w w' d q x : ℕ) : ℕ :=
  mapRowByHalving (rebiasSlot w (slotBias w')) w w' d x % 2 ^ (w' * q)

/-- Widening and reducing a row makes it fit the target number of slots. -/
theorem widenRow_lt (w w' d q x : ℕ) : widenRow w w' d q x < 2 ^ (w' * q) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Widening preserves each signed coefficient when the width grows and the spreading gap
accommodates the number of slots. -/
theorem signedSlot_widenRow {w w' d q : ℕ} (hw : w < w') (hq : q ≤ 2 ^ d) (x : ℕ) {k : ℕ}
    (hk : k < q) : signedSlot w' k (widenRow w w' d q x) = signedSlot w k x := by
  have hβ : slotBias w' = 2 ^ (w' - 1) := by
    rw [show w' = w' - 1 + 1 by omega, slotBias_succ]; rfl
  have hww : 2 ^ w ≤ 2 ^ (w' - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsum : 2 ^ (w' - 1) + 2 ^ (w' - 1) = 2 ^ w' := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  have hf : ∀ k < 2 ^ d, rebiasSlot w (slotBias w') (slot w k x) < 2 ^ w' := fun k _ ↦ by
    have := slot_lt w k x
    unfold rebiasSlot
    rw [Nat.sub_eq, Nat.add_eq, hβ]
    omega
  obtain ⟨-, hs⟩ := slot_mapRowByHalving d hf
  have hb : slotBias w ≤ slot w k x + slotBias w' :=
    le_add_left (slotBias_le_slotBias hw.le)
  unfold signedSlot widenRow
  rw [slot_mod_two_pow hk, hs k (by omega)]
  exact rebiasSlot_sub hb

/-- The packed combination `∑ⱼ Zⱼ rowⱼ` of `n` rows of width `w`, moved to width `wN`, with the
coefficients offset by `α`. -/
def combinedRow (w wN d q n α : ℕ) (Z : ℕ → ℤ) (rows : ℕ → ℕ) : ℕ :=
  packedRowCombination wN q n α (fun j ↦ (Z j + α).toNat)
    (fun j ↦ widenRow w wN d q (rows j)) % 2 ^ (wN * q)

/-- The packed combined row fits the target `q` slots of width `wN`. -/
theorem combinedRow_lt (w wN d q n α : ℕ) (Z : ℕ → ℤ) (rows : ℕ → ℕ) :
    combinedRow w wN d q n α Z rows < 2 ^ (wN * q) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- A combined row decodes to the integer linear combination of the input slots when widening and
the aggregate coefficient bound prevent carries. -/
theorem signedSlot_combinedRow {w wN d q n α a : ℕ} {Z : ℕ → ℤ} {rows : ℕ → ℕ}
    (hw : w < wN) (hq : q ≤ 2 ^ d) (hZ : ∀ j < n, |Z j| ≤ α)
    (hrows : ∀ j < n, ∀ k < q, (signedSlot w k (rows j)).natAbs ≤ a)
    (hfit : 2 * (n * (α * a)) < 2 ^ wN) {k : ℕ} (hk : k < q) :
    signedSlot wN k (combinedRow w wN d q n α Z rows) =
      ∑ j ∈ range n, Z j * signedSlot w k (rows j) := by
  have hs : ∀ j ∈ range n, (((Z j + α).toNat : ℕ) : ℤ) - α = Z j := fun j hj ↦ by
    have := (abs_le.mp (hZ j (mem_range.mp hj))).1
    rw [Int.toNat_of_nonneg (by linarith)]
    ring
  have hfit' : ∀ k < q, FitsSlot wN (∑ j ∈ range n, (((Z j + α).toNat : ℕ) - (α : ℤ)) *
      signedSlot wN k (widenRow w wN d q (rows j))) := by
    intro k' hk'
    rw [sum_congr rfl fun j hj ↦ by rw [hs j hj, signedSlot_widenRow hw hq _ hk']]
    refine fitsSlot_of_natAbs_le ?_ hfit
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ j ∈ range n, (Z j * signedSlot w k' (rows j)).natAbs
        ≤ ∑ _j ∈ range n, α * a := sum_le_sum fun j hj ↦ by
          rw [Int.natAbs_mul]
          refine Nat.mul_le_mul ?_ (hrows j (mem_range.mp hj) k' hk')
          exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact hZ j (mem_range.mp hj))
      _ = n * (α * a) := by simp
  unfold combinedRow
  rw [signedSlot, slot_mod_two_pow hk, ← signedSlot,
    signedSlot_packedRowCombination (fun j _ ↦ widenRow_lt _ _ _ _ _) hfit' hk]
  exact sum_congr rfl fun j hj ↦ by rw [hs j hj, signedSlot_widenRow hw hq _ hk]

/-- **Data rows of a combination.** Rows of the combination with coefficients `Zⱼ / 2^z`
that are the combined rows of the data rows of the fields. -/
theorem fieldRows_combine {F : Fin n → DecayingCoefficients M L} {D w d : ℕ}
    {rad pol sw : ℕ → ℕ → ℕ} (hF : ∀ j : Fin n, FieldRows (F j) D w d (rad j) (pol j) (sw j))
    {Z : ℕ → ℤ} {z wN dd α depth : ℕ} (hw : w < wN) (hL : L ≤ 2 ^ depth)
    (hZ : ∀ j < n, |Z j| ≤ α) (hfit : 2 * (n * (α * d)) < 2 ^ wN) (hdd : n * (α * d) ≤ dd)
    {R P S : ℕ → ℕ}
    (hR : ∀ m < M, R m = combinedRow w wN depth L n α Z fun j ↦ rad j m)
    (hP : ∀ m < M + 1, P m = combinedRow w wN depth L n α Z fun j ↦ pol j m)
    (hS : ∀ m < M, S m = combinedRow w wN depth L n α Z fun j ↦ sw j m) (s : ℝ) :
    FieldRows (combine F (fun j ↦ (Z j : ℝ) / 2 ^ z) s) (D + z) wN dd R P S := by
  have hrows : ∀ (A : ℕ → ℕ → ℕ) (MA : ℕ),
      (∀ j : Fin n, ∀ m < MA, ∀ l < L, (signedSlot w l (A j m)).natAbs ≤ d) →
      ∀ m < MA, ∀ j < n, ∀ k < L, (signedSlot w k (A j m)).natAbs ≤ d :=
    fun A MA h m hm j hj k hk ↦ h ⟨j, hj⟩ m hm k hk
  have hslot : ∀ (A : ℕ → ℕ → ℕ) (MA : ℕ),
      (∀ j : Fin n, ∀ m < MA, ∀ l < L, (signedSlot w l (A j m)).natAbs ≤ d) →
      ∀ m < MA, ∀ l < L, signedSlot wN l (combinedRow w wN depth L n α Z fun j ↦ A j m) =
        ∑ j ∈ range n, Z j * signedSlot w l (A j m) :=
    fun A MA h m hm l hl ↦ signedSlot_combinedRow hw hL hZ (hrows A MA h m hm) hfit hl
  have hval : ∀ (A : ℕ → ℕ → ℕ) (MA : ℕ) (X : Fin n → Fin MA → Fin L → ℝ) (sc : ℕ → ℝ),
      (∀ l, sc l ≠ 0) →
      (∀ j m l, X j m l = (signedSlot w l (A j m) : ℝ) / (sc l * 2 ^ D)) →
      (∀ j : Fin n, ∀ m < MA, ∀ l < L, (signedSlot w l (A j m)).natAbs ≤ d) →
      ∀ (m : Fin MA) (l : Fin L), ∑ j : Fin n, (Z j : ℝ) / 2 ^ z * X j m l =
        (signedSlot wN l (combinedRow w wN depth L n α Z fun j ↦ A j m) : ℝ) /
          (sc l * 2 ^ (D + z)) := by
    intro A MA X sc hsc hX hb m l
    rw [hslot A MA hb m m.isLt l l.isLt,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ Z j * signedSlot w l (A j m))]
    push_cast
    rw [Finset.sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hX j m l, pow_add]
    have := hsc l
    field_simp
  have hsc : ∀ κ l, (angularScale κ l : ℝ) ≠ 0 := fun κ l ↦ by
    unfold angularScale
    cases (Nat.beq κ 2 || Nat.beq κ 3)
    · simp
    · simp only [Bool.cond_true]
      positivity
  have hle : ∀ (A : ℕ → ℕ → ℕ) (MA : ℕ),
      (∀ j : Fin n, ∀ m < MA, ∀ l < L, (signedSlot w l (A j m)).natAbs ≤ d) →
      ∀ m < MA, ∀ l < L,
        (signedSlot wN l (combinedRow w wN depth L n α Z fun j ↦ A j m)).natAbs ≤ dd := by
    intro A MA hb m hm l hl
    rw [hslot A MA hb m hm l hl]
    refine (Int.natAbs_sum_le _ _).trans (le_trans ?_ hdd)
    calc ∑ j ∈ range n, (Z j * signedSlot w l (A j m)).natAbs
        ≤ ∑ _j ∈ range n, α * d := sum_le_sum fun j hj ↦ by
          rw [Int.natAbs_mul]
          refine Nat.mul_le_mul ?_ (hb ⟨j, mem_range.mp hj⟩ m hm l hl)
          exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact hZ j (mem_range.mp hj))
      _ = n * (α * d) := by simp
  refine ⟨fun m l ↦ ?_, fun m l ↦ ?_, fun m l ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_,
    fun m hm ↦ ?_, fun m hm l hl ↦ ?_, fun m hm l hl ↦ ?_, fun m hm l hl ↦ ?_⟩
  · rw [combine_radial, hR m m.isLt]
    exact hval (fun j m ↦ rad j m) M (fun j ↦ (F j).radial) _ (hsc 0) (fun j ↦ (hF j).rad_eq)
      (fun j ↦ (hF j).rad_le) m l
  · rw [overwrittenPolar_combine, hP m m.isLt]
    exact hval (fun j m ↦ pol j m) (M + 1) (fun j ↦ (F j).overwrittenPolar) _ (hsc 2)
      (fun j ↦ (hF j).pol_eq) (fun j ↦ (hF j).pol_le) m l
  · rw [combine_swirl, hS m m.isLt]
    exact hval (fun j m ↦ sw j m) M (fun j ↦ (F j).swirl) _ (hsc 4) (fun j ↦ (hF j).sw_eq)
      (fun j ↦ (hF j).sw_le) m l
  · rw [hR m hm]; exact combinedRow_lt _ _ _ _ _ _ _ _
  · rw [hP m hm]; exact combinedRow_lt _ _ _ _ _ _ _ _
  · rw [hS m hm]; exact combinedRow_lt _ _ _ _ _ _ _ _
  · rw [hR m hm]; exact hle (fun j m ↦ rad j m) M (fun j ↦ (hF j).rad_le) m hm l hl
  · rw [hP m hm]; exact hle (fun j m ↦ pol j m) (M + 1) (fun j ↦ (hF j).pol_le) m hm l hl
  · rw [hS m hm]; exact hle (fun j m ↦ sw j m) M (fun j ↦ (hF j).sw_le) m hm l hl

/-- Angular rows moved to wider slots keep their soundness. -/
theorem angularRowsSound_widen {L P q w w' t d : ℕ} {T e : ℕ → ℝ} {Θ Θ' : ℕ → ℕ → ℕ}
    (h : AngularRowsSound L P q w t T e Θ) (hw : w < w') (hP : P + 1 ≤ 2 ^ d)
    (hΘ' : ∀ κ < 7, ∀ l < L, Θ' κ l = widenRow w w' d (P + 1) (Θ κ l)) :
    AngularRowsSound L P q w' t T e Θ' := by
  have hs : ∀ κ < 7, ∀ l < L, ∀ b < P + 1, signedSlot w' b (Θ' κ l) = signedSlot w b (Θ κ l) :=
    fun κ hκ l hl b hb ↦ by rw [hΘ' κ hκ l hl, signedSlot_widenRow hw hP _ hb]
  refine ⟨fun κ hκ l hl ↦ ?_, fun κ hκ l hl b hb ↦ ?_, h.part_le, fun κ hκ l b hb ↦ ?_⟩
  · rw [hΘ' κ hκ l hl]; exact widenRow_lt _ _ _ _ _
  · rw [hs κ hκ l hl b hb]; exact h.slot_le κ hκ l hl b hb
  · rw [hs κ hκ l l.isLt b (by omega)]; exact h.row_le κ hκ l b hb

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
