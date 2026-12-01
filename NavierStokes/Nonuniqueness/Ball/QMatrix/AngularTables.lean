/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.AngularRowsPacked
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.AngularRowsPacked

/-!
# Stored tables of the angular rows

The packed angular evaluation reads two moment tables and, per degree `l < 100`, the packed
cosine and sine coefficient rows of the angular factors, forwards and reversed, and their sums.
Computing these in every check would dominate the cost of a row (the coefficients are products
of central binomial coefficients), so they are stored as literals computed during elaboration,
with their equations checked once here. `angRunsFast` builds the runs of a block pair from the
tables and equals `angRunsP` for degrees below `100` (`angRunsFast_eq`), and `angularRowFast`
is `angularRowCert` with these runs (`angularRowFast_eq`, `angularRowFast_spec`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball PDE.Analysis Finset

/-! ### Moment tables -/

/-- `momentTableRev 72` as a literal. -/
def momentTableRevLit : ℕ := computed_nat% (momentTableRev 72)

/-- The cached reversed moment table is exactly the 72-bit table used to extract angular convolution
windows. -/
theorem momentTableRevLit_eq : momentTableRevLit = momentTableRev 72 := by cega [fast]

/-- `momentTableFwd72` as a literal. -/
def momentTableFwdLit : ℕ := computed_nat% momentTableFwd72

/-- The cached forward moment table is exactly the 72-bit table used for difference-frequency
windows. -/
theorem momentTableFwdLit_eq : momentTableFwdLit = momentTableFwd72 := by cega [fast]

/-- `plusRowRev72` reading the stored table. -/
def plusRowRevT (d : ℤ) (M : ℕ) : ℕ :=
  if d % 2 = 0 ∧ 0 ≤ 512 - (M : ℤ) - d / 2 ∧ 512 - d / 2 ≤ 1024 then
    momentTableRevLit / 2 ^ (500 * (512 - (M : ℤ) - d / 2).toNat) % 2 ^ (500 * M)
  else if d % 2 ≠ 0 then constSlots 500 M (2 ^ (72 + 1))
  else packSlots 500 M fun j ↦ plusMomentRow 72 d (M - 1 - j)

/-- `minusRowFwd72` reading the stored table. -/
def minusRowFwdT (d : ℤ) (L M : ℕ) : ℕ :=
  if d % 2 = 0 ∧ 0 ≤ 513 - (L : ℤ) + d / 2 ∧ 513 - (L : ℤ) + d / 2 + M ≤ 1024 then
    momentTableFwdLit / 2 ^ (500 * (513 - (L : ℤ) + d / 2).toNat) % 2 ^ (500 * M)
  else if d % 2 ≠ 0 then constSlots 500 M (2 ^ (72 + 1))
  else packSlots 500 M fun j ↦ minusMomentRow 72 d L j

/-- Reading a reversed sum-frequency window from the cached moments agrees with the uncached
construction for every offset and length, including the parity and fallback branches. -/
theorem plusRowRevT_eq (d : ℤ) (M : ℕ) : plusRowRevT d M = plusRowRev72 d M := by
  unfold plusRowRevT plusRowRev72 momentTable72
  rw [momentTableRevLit_eq]

/-- Reading a forward difference-frequency window from the cached moments agrees with the uncached
construction for every offset and both window parameters. -/
theorem minusRowFwdT_eq (d : ℤ) (L M : ℕ) : minusRowFwdT d L M = minusRowFwd72 d L M := by
  unfold minusRowFwdT minusRowFwd72
  rw [momentTableFwdLit_eq]

/-! ### Coefficient tables -/

/-- The packed cosine coefficient rows `packSlots 500 (l / 2 + 1) (angularCoeff l)`, `l < 100`, in
slots of `25000` bits. -/
def angularCosTable : ℕ :=
  computed_nat% (packSlots 25000 100 fun l ↦ packSlots 500 (l / 2 + 1) (angularCoeff l))

/-- The reversed cosine coefficient rows. -/
def angularCosRevTable : ℕ :=
  computed_nat% (packSlots 25000 100 fun l ↦
    packSlots 500 (l / 2 + 1) fun i ↦ angularCoeff l (l / 2 + 1 - 1 - i))

/-- The packed sine coefficient rows `packSlots 500 (l / 2 + 1) (angularSinCoeff l)`. -/
def angularSinTable : ℕ :=
  computed_nat% (packSlots 25000 100 fun l ↦ packSlots 500 (l / 2 + 1) (angularSinCoeff l))

/-- The reversed sine coefficient rows. -/
def angularSinRevTable : ℕ :=
  computed_nat% (packSlots 25000 100 fun l ↦
    packSlots 500 (l / 2 + 1) fun i ↦ angularSinCoeff l (l / 2 + 1 - 1 - i))

/-- The sums of the cosine coefficients (slot `l`) and of the sine coefficients (slot
`100 + l`), in slots of `256` bits. -/
def angularSumTable : ℕ :=
  computed_nat% (packSlots 256 200 fun r ↦
    if r < 100 then natSum (r / 2 + 1) (angularCoeff r)
    else natSum ((r - 100) / 2 + 1) (angularSinCoeff (r - 100)))

/-- For degree `l < 100`, the 25000-bit table slot contains its `l / 2 + 1` cosine coefficients in
500-bit slots. -/
theorem angularCosTable_spec : ∀ l : Fin 100,
    slot 25000 l angularCosTable = packSlots 500 (l / 2 + 1) (angularCoeff l) := by
  cega [fast, batch := 100]

/-- For degree `l < 100`, the 25000-bit table slot contains the cosine coefficient row in reverse
order, ready for correlation products. -/
theorem angularCosRevTable_spec : ∀ l : Fin 100, slot 25000 l angularCosRevTable =
    packSlots 500 (l / 2 + 1) fun i ↦ angularCoeff l (l / 2 + 1 - 1 - i) := by
  cega [fast, batch := 100]

/-- For degree `l < 100`, the 25000-bit table slot contains its `l / 2 + 1` sine coefficients in
500-bit slots. -/
theorem angularSinTable_spec : ∀ l : Fin 100,
    slot 25000 l angularSinTable = packSlots 500 (l / 2 + 1) (angularSinCoeff l) := by
  cega [fast, batch := 100]

/-- For degree `l < 100`, the 25000-bit table slot contains the sine coefficient row in reverse
order, ready for correlation products. -/
theorem angularSinRevTable_spec : ∀ l : Fin 100, slot 25000 l angularSinRevTable =
    packSlots 500 (l / 2 + 1) fun i ↦ angularSinCoeff l (l / 2 + 1 - 1 - i) := by
  cega [fast, batch := 100]

/-- Slot `l < 100` of the 256-bit sum table is the total cosine coefficient weight of degree `l`. -/
theorem angularCosSum_spec : ∀ l : Fin 100,
    slot 256 l angularSumTable = natSum (l / 2 + 1) (angularCoeff l) := by
  cega [fast, batch := 100]

/-- Slot `100 + l`, for `l < 100`, of the 256-bit sum table is the total sine coefficient weight of
degree `l`. -/
theorem angularSinSum_spec : ∀ l : Fin 100,
    slot 256 (100 + l) angularSumTable = natSum (l / 2 + 1) (angularSinCoeff l) := by
  cega [fast, batch := 100]

/-- The cosine coefficient row of degree `l` from the table. -/
def cosRowT (l : ℕ) : ℕ := slot 25000 l angularCosTable

/-- The reversed cosine coefficient row of degree `l` from the table. -/
def cosRevRowT (l : ℕ) : ℕ := slot 25000 l angularCosRevTable

/-- The sine coefficient row of degree `l` from the table. -/
def sinRowT (l : ℕ) : ℕ := slot 25000 l angularSinTable

/-- The reversed sine coefficient row of degree `l` from the table. -/
def sinRevRowT (l : ℕ) : ℕ := slot 25000 l angularSinRevTable

/-- The sum of the cosine coefficients of degree `l` from the table. -/
def cosSumT (l : ℕ) : ℕ := slot 256 l angularSumTable

/-- The sum of the sine coefficients of degree `l` from the table. -/
def sinSumT (l : ℕ) : ℕ := slot 256 (100 + l) angularSumTable

/-! ### Runs from the tables -/

/-- The packed run data from the packed factor rows `pu`, `pv`, their reversals `ru`, `rv` and
the factor sums `su`, `sv`. -/
def angRunRows (sign : Bool) (e : Fin 6) (J J' pu pv ru rv su sv : ℕ) (f : ℕ → ℤ) (s : Bool) :
    AngRunP :=
  let w := Nat.mul pu pv
  let wr := Nat.mul ru rv
  ⟨sign, J + J', Nat.mul wr (minusRowFwdT (f 0 - modeOffset e) 150 (J + J' + 150)),
    Nat.mul w (plusRowRevT (f 0 + modeOffset e) (J + J' + 150)),
    Nat.mul (2 ^ (72 + 1)) (Nat.mul su sv), w, wr, f 0, s⟩

/-- Packed coefficient rows, their reversals and their sums reconstruct the abstract angular run
without recomputing individual coefficients. -/
theorem angRunRows_eq (sign : Bool) (e : Fin 6) (J J' : ℕ) (u v : ℕ → ℕ) (f : ℕ → ℤ)
    (s : Bool) : angRunRows sign e J J' (packSlots 500 J u) (packSlots 500 J' v)
      (packSlots 500 J fun i ↦ u (J - 1 - i)) (packSlots 500 J' fun j ↦ v (J' - 1 - j))
      (natSum J u) (natSum J' v) f s = angRunP sign e J J' u v f s := by
  unfold angRunRows angRunP runWeights runWeightsRev weightFast
  rw [plusRowRevT_eq, minusRowFwdT_eq]
  rfl

/-- Reversing the second coefficient factor exchanges its forward and reverse packed rows while
preserving its sum; the resulting table run is the run for `reverseCoeffs`. -/
theorem angRunRows_rev_eq (sign : Bool) (e : Fin 6) (J J' : ℕ) (u v : ℕ → ℕ) (f : ℕ → ℤ)
    (s : Bool) : angRunRows sign e J J' (packSlots 500 J u)
      (packSlots 500 J' fun j ↦ v (J' - 1 - j)) (packSlots 500 J fun i ↦ u (J - 1 - i))
      (packSlots 500 J' v) (natSum J u) (natSum J' v) f s =
        angRunP sign e J J' u (reverseCoeffs J' v) f s := by
  rw [← angRunRows_eq]
  have h₁ : (packSlots 500 J' fun j ↦ reverseCoeffs J' v (J' - 1 - j)) = packSlots 500 J' v :=
    packSlots_congr fun j hj ↦ by unfold reverseCoeffs; congr 1; omega
  have h₂ : natSum J' (reverseCoeffs J' v) = natSum J' v := by
    rw [natSum_eq_sum, natSum_eq_sum]
    exact sum_range_reflect v J'
  rw [h₁, h₂]
  rfl

/-- The runs of `angRunsP` from the stored tables. -/
def angRunsFast (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) :
    List AngRunP :=
  match angularFactorKind k i, angularFactorKind k' j with
  | 0, 0 =>
    [angRunRows true (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (cosRowT l) (cosRowT l')
        (cosRevRowT l) (cosRevRowT l') (cosSumT l) (cosSumT l') (plusFreq (l % 2) (l' % 2))
        false,
      angRunRows true (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (cosRowT l)
        (cosRevRowT l') (cosRevRowT l) (cosRowT l') (cosSumT l) (cosSumT l')
        (minusFreq (l' / 2 + 1) (l % 2) (l' % 2)) false]
  | 0, 1 =>
    [angRunRows false (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (cosRowT l) (sinRowT l')
        (cosRevRowT l) (sinRevRowT l') (cosSumT l) (sinSumT l') (plusFreq (l % 2) (l' % 2))
        true,
      angRunRows true (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (cosRowT l)
        (sinRevRowT l') (cosRevRowT l) (sinRowT l') (cosSumT l) (sinSumT l')
        (minusFreq (l' / 2 + 1) (l % 2) (l' % 2)) true]
  | 1, 0 =>
    [angRunRows false (compensationSlot i j) (l' / 2 + 1) (l / 2 + 1) (cosRowT l') (sinRowT l)
        (cosRevRowT l') (sinRevRowT l) (cosSumT l') (sinSumT l) (plusFreq (l' % 2) (l % 2))
        true,
      angRunRows true (compensationSlot i j) (l' / 2 + 1) (l / 2 + 1) (cosRowT l')
        (sinRevRowT l) (cosRevRowT l') (sinRowT l) (cosSumT l') (sinSumT l)
        (minusFreq (l / 2 + 1) (l' % 2) (l % 2)) true]
  | 1, 1 =>
    [angRunRows true (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (sinRowT l)
        (sinRevRowT l') (sinRevRowT l) (sinRowT l') (sinSumT l) (sinSumT l')
        (minusFreq (l' / 2 + 1) (l % 2) (l' % 2)) false,
      angRunRows false (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (sinRowT l) (sinRowT l')
        (sinRevRowT l) (sinRevRowT l') (sinSumT l) (sinSumT l') (plusFreq (l % 2) (l' % 2))
        false]
  | _, _ => []

/-- For both degrees below 100, the stored cosine/sine tables reconstruct the complete abstract run
list, including vanishing frame components. -/
theorem angRunsFast_eq {k : ModeKind} {l : ℕ} {k' : ModeKind} {l' : ℕ} (i j : Fin 3)
    (hl : l < 100) (hl' : l' < 100) : angRunsFast k l k' l' i j = angRunsP k l k' l' i j := by
  have c₁ := angularCosTable_spec ⟨l, hl⟩
  have c₂ := angularCosTable_spec ⟨l', hl'⟩
  have c₃ := angularCosRevTable_spec ⟨l, hl⟩
  have c₄ := angularCosRevTable_spec ⟨l', hl'⟩
  have c₅ := angularSinTable_spec ⟨l, hl⟩
  have c₆ := angularSinTable_spec ⟨l', hl'⟩
  have c₇ := angularSinRevTable_spec ⟨l, hl⟩
  have c₈ := angularSinRevTable_spec ⟨l', hl'⟩
  have c₉ := angularCosSum_spec ⟨l, hl⟩
  have c₁₀ := angularCosSum_spec ⟨l', hl'⟩
  have c₁₁ := angularSinSum_spec ⟨l, hl⟩
  have c₁₂ := angularSinSum_spec ⟨l', hl'⟩
  simp only at c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [angRunsFast, angRunsP, h₁, h₂, cosRowT, cosRevRowT, sinRowT, sinRevRowT, cosSumT,
      sinSumT, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, angRunRows_eq,
      angRunRows_rev_eq]

/-- `angularRowCert` with the runs built from the stored tables. -/
def angularRowFast (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : ℕ :=
  let g := 20 + 2 * (l + l')
  let rs := angRunsFast k l k' l' i j
  let z := angularRowZ (compensationSlot i j) rs
  if Nat.ble (g + 64) 500 && rs.all (fun r ↦ Nat.blt r.bw (2 ^ 495)) &&
      signedGuardCheck 500 (63 + g) 150 z then
    compactRow g (Nat.sub (Nat.add z (constSlots 500 150 (2 ^ (g - 1) + 2 ^ (63 + g))))
      (biasRow 500 150))
  else 0

/-- For both degrees below 100, cached runs produce exactly the same guarded and rounded angular
certificate as `angularRowCert`, including its failure value. -/
theorem angularRowFast_eq {k : ModeKind} {l : ℕ} {k' : ModeKind} {l' : ℕ} (i j : Fin 3)
    (hl : l < 100) (hl' : l' < 100) :
    angularRowFast k l k' l' i j = angularRowCert k l k' l' i j := by
  unfold angularRowFast angularRowCert
  rw [angRunsFast_eq i j hl hl']

/-- A nonzero `angularRowFast` is the angular row `angularModeRow`, and `angularModeCheck`
holds. -/
theorem angularRowFast_spec {k : ModeKind} {l : ℕ} {k' : ModeKind} {l' : ℕ} {i j : Fin 3}
    (hl : l < 100) (hl' : l' < 100) (h : angularRowFast k l k' l' i j ≠ 0) :
    angularRowFast k l k' l' i j = angularModeRow k l k' l' i j ∧
      angularModeCheck k l k' l' i j = true := by
  rw [angularRowFast_eq i j hl hl'] at h ⊢
  exact angularRowCert_spec h

end NavierStokes.Nonuniqueness.Ball
