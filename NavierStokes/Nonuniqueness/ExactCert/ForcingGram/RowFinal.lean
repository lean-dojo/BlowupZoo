/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RowParts
public import NavierStokes.Nonuniqueness.Exact.Transport.FirstBridge
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.RowBound
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.RowCheckInstance
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.EigenBridge

/-!
# The form and the trace of a row of the November data from a passed check

## Motivation

The last step of (4.83) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) in
`Exact/Transport/ForcingUpper.lean` asks, for each of the 1,211 rows of the period rule, for a
bound `κ cᵀ σ c + ε |c|²` of the form of the row and `κ τ + ε_t` of the trace of the part of
the first column, where `σ`, `τ` are the integers that the kernel has checked. What has to be
known about the stored fields, beyond a passed check, for these two bounds to hold?

## The idea

A passed check gives the entries of the moment form of the forcing rows, the trace and the
guard `2⁴⁵` of the forcing rows (`forcingRowCheckAt_spec`). It also tests a guard on every
cosine part of the two programs, which bounds the series of the parts. The symmetry and the
parities of the parts are properties of the coefficient rows of the two programs and of the
shape of the parts of column `0`. What is left is analysis: the three bridges (the transported
values of the 18 even fields, of the columns `l ≥ 1` and of column `0` of the raw eigenfunction
against their cosine parts) and a bound of the series of the parts of column `0`, which the
check does not guard. With these the soundness of a row
(`forcingRowForm_le_of_parts`, `forcingRowTrace₀_le_of_parts`) applies. The parts of the whole
eigenfunction are the sums of the parts of its two pieces, so their errors and their bounds
add. The constants `forcingEps`, `forcingEpsT` increase with the error `δ ≥ 0` of a value, so
the bounds hold with every `δ` above the error `forcingRowError` that the bridges give.

## Main results

The first for all programs; the others for the November data (one example).

* `LaurentKernel.abs_laurentCos_cosPart_le_of_partGuards` (all valid programs, all guards): the
  series of a cosine part is at most `(2T + 1) · slotBias (g w) / 2^p` when the nine parts pass
  their guards; the part `2` is the part `9`.
* `forcingEps_le_of_le`, `forcingEpsT_le_of_le`: the two constants increase with `δ ≥ 0`.
* `forcingKernel_lamRows`, `forcingEvenParts_symm`, `forcingEvenParts_parity`,
  `forcingLaterParts_symm`, `forcingLaterParts_parity`, `forcingFirstParts_symm`,
  `forcingFirstParts_parity`, `forcingOddParts_symm`, `forcingOddParts_parity`: the symmetry and
  the parities of the three families of parts, at every node.
* `forcingRowForm_le_of_bridges`, `forcingRowTrace₀_le_of_bridges`: the two bounds of a row, in
  the shape of the hypotheses `hq`, `ht` of `even_forcing_le_of_rowBounds`
  (`ExactCert/ForcingGram/Bound.lean`), for every rational `η > 0` and every `δ` above the row
  error, from a passed check, the three bridges with rational errors and bounds of the part
  series with rational numbers.
* `forcingSeriesBound`, `eigenSeriesBound`, `partBounds_forcingSeries`,
  `partBounds_eigenSeries`, `abs_laurentCos_forcingPart_le`, `abs_laurentCos_eigenPart_le`: at
  a row whose check passes, the series of the parts of the even fields and of the columns
  `l ≥ 1` of the eigenfunction are bounded by their guards, with the numbers `601/16`, `1202`,
  `100367/64` and `601/64`, `601/2`, `1443001/4096` of `PartBounds`.
* `forcingRowSetup_rat`, `partBounds_two`: the program of a row with a rational error of the
  words, and the numbers of `PartBounds` of parts bounded by `2`.
* `forcingEvenError`, `forcingLaterError`, `forcingFirstError`: budgets of the three bridges;
  `forcingRowError_budget_nonneg`, `forcingRowError_budget_le`,
  `forcingRowError_first_budget_nonneg`, `forcingRowError_first_budget_le`: with them and the
  bounds of the parts the row error is nonnegative and at most `10⁻⁵`.
* `forcingRowForm_le_of_budget`, `forcingRowTrace₀_le_of_budget`: the two bounds with
  `δ = 10⁻⁵`, from a passed check, the validity of the program of the eigenfunction, the three
  bridges at the budgets, and the entries and the series of the parts of column `0`.

## Relations

`forcingRowCheckAt_spec`, `forcingKernel_valid` (`ExactCert/ForcingGram/RowCheckInstance.lean`);
`forcingRowCheck_entries` (`Exact/Transport/RowCheckSpec.lean`);
`forcingRowForm_le_of_parts`, `forcingRowTrace₀_le_of_parts`, `forcingRowSetup`,
`forcingKappa`, `forcingEps`, `forcingEpsT`, `forcingRowError`, `transportParities_even_odd`,
`transportParities_odd_even` (`ExactCert/ForcingGram/RowBound.lean`; its `forcingPartBound`,
`eigenPartBound` are not used here: `eigenPartBound 2` is not a bound of the part `2`);
`ForcingRowParts.of_parts`, `parts_add_parity`, `abs_add_sub_partVec_parts_add_le`,
`abs_laurentCos_parts_add_le`, `abs_laurentCos_div_le`, `PartBounds.add`,
`firstPartVals_symm`, `firstPartVals_parity` (`Exact/Transport/RowParts.lean`);
`LaurentKernel.signedSlot_cosPart` (level 8), `natAbs_signedSlot_le_of_signedGuardCheck`
(SymLean);
`LaurentKernel.cosPartVal_symm`, `cosPartVal_parity` (level 8), `cosPartVal_symm_odd`,
`cosPartVal_parity_odd` (`Exact/Transport/OddLaurent.lean`); `forcingEigenKernel_oddLamRows`
(`ExactCert/ForcingGram/EigenBridge.lean`); `forcingFirstVals`, `forcingFirst_isPack`
(`Exact/Transport/FirstBridge.lean`); `Interaction.kernel_lamRows`. The theorems of the two
last items are for `even_forcing_le_of_rowBounds` (`ExactCert/ForcingGram/Bound.lean`), whose
constants are `η = 1/100` and `δ = 10⁻⁵`.

## What stays open

The two bounds are conditional here. Hypotheses of the theorems: the validity of the program of
the eigenfunction; the size of the entries and of the series of the parts of column `0`; the
three bridges. The three errors `forcingEvenError`, `forcingLaterError`, `forcingFirstError` are
budgets, chosen so that the row error stays below `10⁻⁵`. The bridge of the even fields reaches
its budget (`EvenBridge.lean`); the validity is `forcingEigenKernel_valid eigenRowsFit`; the
facts about column `0` are theorems (`EigenParts.lean`); the two bridges of the eigenfunction
hold if `EigenRowsNear` does (`EigenParts.lean`); `Final.lean` puts them together.
`EigenRowsNear` is the theorem `eigenRowsNear` (`EigenNear.lean`), and (4.83) is `even_forcing_le`
(`EvenForcingBound.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis CAS.Numerics Finset

/-! ### The series of a part from the guard of the part -/

/-- **The series of a cosine part from the guards of the nine parts.** For a valid program whose
nine parts of the field `j` at the node `a` pass their guards `g`, the cosine series of the part
`w < 10` on the grid `2^p` is at most `(2T + 1) · slotBias (g w) / 2^p` at every `θ`; the part
`2` is the part `9` of the program and has its guard. -/
theorem LaurentKernel.abs_laurentCos_cosPart_le_of_partGuards {K : LaurentKernel}
    {Dmax Lmax : ℕ} (hK : K.Valid Dmax Lmax) {g : ℕ → ℕ} (hgW : ∀ v < 10, g v < K.W)
    {a j : ℕ} (hj : j < K.F) (h : K.partGuards g a j = true) {w : ℕ} (hw : w < 10) (p : ℕ)
    (θ : ℝ) :
    |laurentCos K.T (fun q ↦ (K.cosPartVal a w j q : ℝ) / 2 ^ p) θ| ≤
      ((2 * K.T + 1 : ℕ) : ℝ) *
        ((((slotBias (g (if w = 2 then 9 else w)) : ℕ) : ℤ) : ℝ) / 2 ^ p) := by
  simp only [LaurentKernel.partGuards, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have key : ∀ u < 10, signedGuardCheck K.W (g u) K.q (K.cosPart a u j) = true →
      ∀ i < K.q, |K.cosPartVal a u j i| ≤ ((slotBias (g u) : ℕ) : ℤ) := fun u hu hc i hi ↦ by
    have hn := natAbs_signedSlot_le_of_signedGuardCheck (hgW u hu) hc hi
    rw [← LaurentKernel.signedSlot_cosPart hK a u hj hi, Int.abs_eq_natAbs]
    exact_mod_cast hn
  have hent : ∀ i < 2 * K.T + 1,
      |K.cosPartVal a w j i| ≤ ((slotBias (g (if w = 2 then 9 else w)) : ℕ) : ℤ) := by
    intro i hi
    interval_cases w
    · exact key 0 (by norm_num) h0 i hi
    · exact key 1 (by norm_num) h1 i hi
    · exact key 9 (by norm_num) h9 i hi
    · exact key 3 (by norm_num) h3 i hi
    · exact key 4 (by norm_num) h4 i hi
    · exact key 5 (by norm_num) h5 i hi
    · exact key 6 (by norm_num) h6 i hi
    · exact key 7 (by norm_num) h7 i hi
    · exact key 8 (by norm_num) h8 i hi
    · exact key 9 (by norm_num) h9 i hi
  exact abs_laurentCos_div_le (T := K.T) (p := p) (c := fun q ↦ K.cosPartVal a w j q) hent θ

end NavierStokes.Nonuniqueness.FiniteRank.Laurent

namespace NavierStokes.Nonuniqueness.Exact.November

open PDE.Analysis CAS.Numerics CAS.Analysis Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.Laurent NavierStokes.SpectralProfile

/-! ### The constants increase with the error of a value -/

/-- The factor of `|c|²` in the bound of the form of a row increases with the error `δ ≥ 0` of
the values. -/
theorem forcingEps_le_of_le {η d δ : ℚ} (hη : 0 < η) (hd₀ : 0 ≤ d) (hd : d ≤ δ) :
    forcingEps η d ≤ forcingEps η δ := by
  have h1 : (d / 22) ^ 2 ≤ (δ / 22) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hd₀ (by norm_num))
      (div_le_div_of_nonneg_right hd (by norm_num)) 2
  have h2 : (0 : ℚ) ≤ 1 + 1 / η := add_nonneg zero_le_one (div_nonneg zero_le_one hη.le)
  have h3 : (1 + 1 / η) * (3 * (18 * (d / 22) ^ 2)) ≤
      (1 + 1 / η) * (3 * (18 * (δ / 22) ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) h2
  unfold forcingEps
  linarith

/-- The constant in the bound of the trace of a row increases with the error `δ ≥ 0` of the
values. -/
theorem forcingEpsT_le_of_le {η d δ : ℚ} (hη : 0 < η) (hd₀ : 0 ≤ d) (hd : d ≤ δ) :
    forcingEpsT η d ≤ forcingEpsT η δ := by
  have h1 : (d / 22) ^ 2 ≤ (δ / 22) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hd₀ (by norm_num))
      (div_le_div_of_nonneg_right hd (by norm_num)) 2
  have h2 : (0 : ℚ) ≤ 1 + 1 / η := add_nonneg zero_le_one (div_nonneg zero_le_one hη.le)
  have h3 : (1 + 1 / η) * (3 * (d / 22) ^ 2) ≤ (1 + 1 / η) * (3 * (δ / 22) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) h2
  unfold forcingEpsT
  linarith

/-! ### The symmetry and the parities of the parts -/

/-- The coefficient rows of the program of the even fields on the mesh `1212` are the rounded
Laurent coefficients on the scale `2⁵⁶`: they are the rows of `Exact.Interaction.kernel`. -/
theorem forcingKernel_lamRows : forcingKernel.LamRows 56 := Interaction.kernel_lamRows

/-- The parts of the even fields are symmetric about the centre of the window `300`, at every
node. -/
theorem forcingEvenParts_symm (a : ℕ) : ∀ i < 18, ∀ v < 10, ∀ q < 2 * 300 + 1,
    forcingKernel.cosPartVal a v i (2 * 300 - q) = forcingKernel.cosPartVal a v i q :=
  fun i _ v _ _ hq ↦ LaurentKernel.cosPartVal_symm forcingKernel_lamRows a v i hq

/-- The nonzero entries of the parts of the even fields have the parities of the even class. -/
theorem forcingEvenParts_parity (a : ℕ) : ∀ i < 18, ∀ v < 10, ∀ q < 2 * 300 + 1,
    forcingKernel.cosPartVal a v i q ≠ 0 → q % 2 = LaurentKernel.partParity v :=
  fun i _ v _ _ hq h ↦
    LaurentKernel.cosPartVal_parity forcingKernel_lamRows (by decide) a v i hq h

/-- The parts of the columns `l ≥ 1` of the eigenfunction are symmetric about the centre of the
window `300`, at every node. -/
theorem forcingLaterParts_symm (a : ℕ) : ∀ v < 10, ∀ q < 2 * 300 + 1,
    (eigenKernel forcingLamLit forcingMomentLit).cosPartVal a v 0 (2 * 300 - q) =
      (eigenKernel forcingLamLit forcingMomentLit).cosPartVal a v 0 q :=
  fun v _ _ hq ↦ LaurentKernel.cosPartVal_symm_odd forcingEigenKernel_oddLamRows a v 0 hq

/-- The nonzero entries of the parts of the columns `l ≥ 1` of the eigenfunction have the
parities of the odd class. -/
theorem forcingLaterParts_parity (a : ℕ) : ∀ v < 10, ∀ q < 2 * 300 + 1,
    (eigenKernel forcingLamLit forcingMomentLit).cosPartVal a v 0 q ≠ 0 →
      q % 2 = LaurentKernel.oddPartParity v :=
  fun v _ _ hq h ↦
    LaurentKernel.cosPartVal_parity_odd forcingEigenKernel_oddLamRows (by decide) a v 0 hq h

/-- The parts of column `0` of the eigenfunction are symmetric about the centre of the window
`300`, at every node. -/
theorem forcingFirstParts_symm (a : ℕ) : ∀ v < 10, ∀ q < 2 * 300 + 1,
    forcingFirstVals a v (2 * 300 - q) = forcingFirstVals a v q := by
  intro v _ q hq
  unfold forcingFirstVals firstValsOf
  exact firstPartVals_symm (by norm_num) _ _ _ _ _ _ v hq

/-- The nonzero entries of the parts of column `0` of the eigenfunction have the parities of the
odd class. -/
theorem forcingFirstParts_parity (a : ℕ) : ∀ v < 10, ∀ q < 2 * 300 + 1,
    forcingFirstVals a v q ≠ 0 → q % 2 = LaurentKernel.oddPartParity v := by
  intro v _ q _ h
  unfold forcingFirstVals firstValsOf at h
  exact firstPartVals_parity (π := LaurentKernel.oddPartParity) (by norm_num) (by norm_num)
    _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h

/-- The parts of the whole eigenfunction, the sums of the parts of its columns `l ≥ 1` and of
its column `0`, are symmetric about the centre of the window `300`. -/
theorem forcingOddParts_symm (a : ℕ) : ∀ v < 10, ∀ q < 2 * 300 + 1,
    (eigenKernel forcingLamLit forcingMomentLit).cosPartVal a v 0 (2 * 300 - q) +
        forcingFirstVals a v (2 * 300 - q) =
      (eigenKernel forcingLamLit forcingMomentLit).cosPartVal a v 0 q +
        forcingFirstVals a v q :=
  fun v hv q hq ↦ by rw [forcingLaterParts_symm a v hv q hq, forcingFirstParts_symm a v hv q hq]

/-- The nonzero entries of the parts of the whole eigenfunction have the parities of the odd
class. -/
theorem forcingOddParts_parity (a : ℕ) : ∀ v < 10, ∀ q < 2 * 300 + 1,
    (eigenKernel forcingLamLit forcingMomentLit).cosPartVal a v 0 q + forcingFirstVals a v q ≠
      0 → q % 2 = LaurentKernel.oddPartParity v :=
  parts_add_parity (T := 300)
    (e₁ := fun v q ↦ (eigenKernel forcingLamLit forcingMomentLit).cosPartVal a v 0 q)
    (e₀ := forcingFirstVals a) (forcingLaterParts_parity a) (forcingFirstParts_parity a)

/-! ### The series of the parts at a row whose check passes -/

/-- The bound of the series of the part `w` of an even field from the guards of a passed check:
`601` slots of at most `slotBias (forcingGuard w)` on the grid `2⁻⁵⁶`, the part `2` with the
guard of the part `9`. -/
def forcingSeriesBound (w : ℕ) : ℝ :=
  ((2 * 300 + 1 : ℕ) : ℝ) *
    ((((slotBias (forcingGuard (if w = 2 then 9 else w)) : ℕ) : ℤ) : ℝ) / 2 ^ 56)

/-- The bound of the series of the part `w` of the columns `l ≥ 1` of the eigenfunction from the
guards of a passed check: `601` slots of at most `slotBias (eigenGuard w)` on the grid `2⁻⁵⁶`,
the part `2` with the guard of the part `9`. -/
def eigenSeriesBound (w : ℕ) : ℝ :=
  ((2 * 300 + 1 : ℕ) : ℝ) *
    ((((slotBias (eigenGuard (if w = 2 then 9 else w)) : ℕ) : ℤ) : ℝ) / 2 ^ 56)

/-- The three numbers of the parts of the even fields, as casts of rational numbers: `601/16`
for the parts `0, 1, 9`, `1202` for all parts, `100367/64` for the five transported parts of a
row. -/
theorem partBounds_forcingSeries :
    PartBounds forcingSeriesBound ((601 / 16 : ℚ) : ℝ) ((1202 : ℚ) : ℝ)
      ((100367 / 64 : ℚ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro w - (rfl | rfl | rfl) <;>
      norm_num [forcingSeriesBound, forcingGuard, Interaction.guard, slotBias_eq]
  · intro w hw
    interval_cases w <;>
      norm_num [forcingSeriesBound, forcingGuard, Interaction.guard, slotBias_eq]
  · norm_num [forcingSeriesBound, forcingGuard, Interaction.guard, slotBias_eq]
  · norm_num [forcingSeriesBound, forcingGuard, Interaction.guard, slotBias_eq]
  · norm_num [forcingSeriesBound, forcingGuard, Interaction.guard, slotBias_eq]

/-- The three numbers of the parts of the columns `l ≥ 1` of the eigenfunction, as casts of
rational numbers: `601/64` for the parts `0, 1, 9`, `601/2` for all parts, `1443001/4096` for
the five transported parts of a row. -/
theorem partBounds_eigenSeries :
    PartBounds eigenSeriesBound ((601 / 64 : ℚ) : ℝ) ((601 / 2 : ℚ) : ℝ)
      ((1443001 / 4096 : ℚ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro w - (rfl | rfl | rfl) <;> norm_num [eigenSeriesBound, eigenGuard, slotBias_eq]
  · intro w hw
    interval_cases w <;> norm_num [eigenSeriesBound, eigenGuard, slotBias_eq]
  · norm_num [eigenSeriesBound, eigenGuard, slotBias_eq]
  · norm_num [eigenSeriesBound, eigenGuard, slotBias_eq]
  · norm_num [eigenSeriesBound, eigenGuard, slotBias_eq]

/-- **The series of the parts of the even fields at a node whose check passes** are at most
`forcingSeriesBound`: the check tests the guards of the nine parts of each field. -/
theorem abs_laurentCos_forcingPart_le {a S : ℕ} (h : forcingRowCheckAt a S = true) :
    ∀ i < 18, ∀ w < 10, ∀ θ : ℝ,
      |laurentCos 300 (fun q ↦ (forcingKernel.cosPartVal a w i q : ℝ) / 2 ^ 56) θ| ≤
        forcingSeriesBound w := by
  have h' : forcingRowCheck forcingKernel (eigenKernel forcingLamLit forcingMomentLit)
      forcingLayout forcingGuard eigenGuard forcingStageGuard eigenStageGuard (forcingFirst a)
      (zMoment (eigenKernel forcingLamLit forcingMomentLit).Wp
        (eigenKernel forcingLamLit forcingMomentLit).qp
        (eigenKernel forcingLamLit forcingMomentLit).c0
        (eigenKernel forcingLamLit forcingMomentLit).moment)
      (sinW 1212 trigTableLiteral1212 a) (cosW 1212 trigTableLiteral1212 a) a S = true := h
  obtain ⟨-, hgΦ, -, -, -, -, -⟩ := forcingRowCheck_entries h'
  intro i hi w hw θ
  exact LaurentKernel.abs_laurentCos_cosPart_le_of_partGuards forcingKernel_valid (by decide)
    hi (hgΦ i hi) hw 56 θ

/-- **The series of the parts of the columns `l ≥ 1` of the eigenfunction at a node whose check
passes** are at most `eigenSeriesBound`, when the program of the eigenfunction is valid: the
check tests the guards of the nine parts. -/
theorem abs_laurentCos_eigenPart_le {a S Dv Lv : ℕ}
    (hKv : (eigenKernel forcingLamLit forcingMomentLit).Valid Dv Lv)
    (h : forcingRowCheckAt a S = true) :
    ∀ w < 10, ∀ θ : ℝ,
      |laurentCos 300
          (fun q ↦ ((eigenKernel forcingLamLit forcingMomentLit).cosPartVal a w 0 q : ℝ) /
            2 ^ 56) θ| ≤ eigenSeriesBound w := by
  have h' : forcingRowCheck forcingKernel (eigenKernel forcingLamLit forcingMomentLit)
      forcingLayout forcingGuard eigenGuard forcingStageGuard eigenStageGuard (forcingFirst a)
      (zMoment (eigenKernel forcingLamLit forcingMomentLit).Wp
        (eigenKernel forcingLamLit forcingMomentLit).qp
        (eigenKernel forcingLamLit forcingMomentLit).c0
        (eigenKernel forcingLamLit forcingMomentLit).moment)
      (sinW 1212 trigTableLiteral1212 a) (cosW 1212 trigTableLiteral1212 a) a S = true := h
  obtain ⟨-, -, -, hgv, -, -, -⟩ := forcingRowCheck_entries h'
  intro w hw θ
  exact LaurentKernel.abs_laurentCos_cosPart_le_of_partGuards hKv (by decide) (by decide) hgv
    hw 56 θ

/-! ### The program of a row, with a rational error of the words -/

/-- `forcingRowSetup` with the error `2⁻⁶⁰` of the words written as a rational number, the form
in which the two bounds of a row take it. -/
theorem forcingRowSetup_rat (j : ℕ) :
    ForcingRowSetup (eigenKernel forcingLamLit forcingMomentLit) 300 56 52 74 60 48 50 612
      (orbitNode 1211 j)
      (zShift 124 (sinW 1212 trigTableLiteral1212 (j + 1) *
        (cosW 1212 trigTableLiteral1212 (j + 1) * cosW 1212 trigTableLiteral1212 (j + 1))))
      (zShift 124 (sinW 1212 trigTableLiteral1212 (j + 1) *
        sinW 1212 trigTableLiteral1212 (j + 1) * cosW 1212 trigTableLiteral1212 (j + 1)))
      (cosW 1212 trigTableLiteral1212 (j + 1)) ((1 / 2 ^ 60 : ℚ) : ℝ) := by
  have e : ((1 / 2 ^ 60 : ℚ) : ℝ) = 1 / 2 ^ 60 := by norm_num
  rw [e]
  exact forcingRowSetup j

/-! ### The two bounds from a passed check and facts about the parts -/

/-- **The form of the row `j` from a passed check, the three bridges and bounds of the parts.**
Let the program of the eigenfunction be valid and the entries of the parts of column `0` at the
node `j + 1` be at most `2^cF`, `cF ≤ 70`. Let the transported values of the 18 even fields, of
the columns `l ≥ 1` and of column `0` of the raw eigenfunction at the row `j` and the nodes of
the sine rule `612` be within `δA`, `δ₁`, `δ₀` of the values of their parts, and let the series
of the parts be bounded by `bΦ`, `b₁`, `b₀` with the numbers of `PartBounds`. Let `δ` be at
least the error `forcingRowError` of a value at the errors `δA`, `δ₀ + δ₁` and the sums of the
bounds, and let this error be nonnegative. If the check of the row passes with the stored
number `S`, then for every `c` and every rational `η > 0` the form of the row is at most
`κ cᵀ σ c + ε |c|²` with `κ = forcingKappa η` and `ε = forcingEps η δ`. This is the hypothesis
`hq` of `even_forcing_le_of_rowBounds`. -/
theorem forcingRowForm_le_of_bridges {j S Dv Lv cF : ℕ}
    {η δ δA δ₁ δ₀ XΦ BΦ SΦ X₁ B₁ S₁ X₀ B₀ S₀ : ℚ} {bΦ b₁ b₀ : ℕ → ℝ} (hη : 0 < η)
    (hδ₀ : 0 ≤ forcingRowError (1 / 2 ^ 60) δA (δ₀ + δ₁) XΦ BΦ SΦ (X₁ + X₀) (B₁ + B₀)
      (S₁ + S₀))
    (hδ : forcingRowError (1 / 2 ^ 60) δA (δ₀ + δ₁) XΦ BΦ SΦ (X₁ + X₀) (B₁ + B₀) (S₁ + S₀) ≤ δ)
    (hKv : (eigenKernel forcingLamLit forcingMomentLit).Valid Dv Lv)
    (hε₀ : ∀ v i, |forcingFirstVals (j + 1) v i| ≤ 2 ^ cF) (hcF : cF ≤ 70)
    (hx : ∀ (i : Fin 18) (m : Fin (612 + 1)) (v : Fin 10),
      |tableTransportedValues (rawInverseEven i).velocityTrig (orbitNode 1211 j)
          (m * Real.pi / (2 * (612 : ℕ))) v -
        partVec (Real.sin (m * Real.pi / (2 * (612 : ℕ))))
          (fun w ↦ laurentCos 300
            (fun q ↦ (forcingKernel.cosPartVal (j + 1) w i q : ℝ) / 2 ^ 56)
            (m * Real.pi / (2 * (612 : ℕ)))) v| ≤ δA)
    (hy₁ : ∀ (m : Fin (612 + 1)) (v : Fin 10),
      |tableTransportedValues rawEigenfunction.laterVelocityTrig (orbitNode 1211 j)
          (m * Real.pi / (2 * (612 : ℕ))) v -
        partVec (Real.sin (m * Real.pi / (2 * (612 : ℕ))))
          (fun w ↦ laurentCos 300
            (fun q ↦
              ((eigenKernel forcingLamLit forcingMomentLit).cosPartVal (j + 1) w 0 q : ℝ) /
                2 ^ 56)
            (m * Real.pi / (2 * (612 : ℕ)))) v| ≤ δ₁)
    (hy₀ : ∀ (m : Fin (612 + 1)) (v : Fin 10),
      |tableTransportedValues rawEigenfunction.firstColumn.velocityTrig (orbitNode 1211 j)
          (m * Real.pi / (2 * (612 : ℕ))) v -
        partVec (Real.sin (m * Real.pi / (2 * (612 : ℕ))))
          (fun w ↦ laurentCos 300 (fun q ↦ (forcingFirstVals (j + 1) w q : ℝ) / 2 ^ 56)
            (m * Real.pi / (2 * (612 : ℕ)))) v| ≤ δ₀)
    (hbφ : ∀ i < 18, ∀ w < 10, ∀ θ : ℝ,
      |laurentCos 300 (fun q ↦ (forcingKernel.cosPartVal (j + 1) w i q : ℝ) / 2 ^ 56) θ| ≤
        bΦ w)
    (hΦ : PartBounds bΦ XΦ BΦ SΦ)
    (hb₁ : ∀ w < 10, ∀ θ : ℝ,
      |laurentCos 300
          (fun q ↦
            ((eigenKernel forcingLamLit forcingMomentLit).cosPartVal (j + 1) w 0 q : ℝ) /
              2 ^ 56) θ| ≤ b₁ w)
    (hE₁ : PartBounds b₁ X₁ B₁ S₁)
    (hb₀ : ∀ w < 10, ∀ θ : ℝ,
      |laurentCos 300 (fun q ↦ (forcingFirstVals (j + 1) w q : ℝ) / 2 ^ 56) θ| ≤ b₀ w)
    (hE₀ : PartBounds b₀ X₀ B₀ S₀)
    (h : forcingRowCheckAt (j + 1) S = true) (c : Fin 18 → ℝ) :
    rawEigenfunction.forcingRowForm rawInverseEven 1 612 (orbitNode 1211 j) c ≤
      (forcingKappa η : ℝ) * ∑ i : Fin 18, ∑ i' : Fin 18, c i * c i' *
          (signedSlot 128 (18 * (i : ℕ) + (i' : ℕ)) S : ℝ) +
        (forcingEps η δ : ℝ) * ∑ i, c i ^ 2 := by
  obtain ⟨hent, -, hG, -⟩ :=
    forcingRowCheckAt_spec hKv (forcingFirst_isPack (j + 1)) hε₀ hcF h
  have hy : ∀ (m : Fin (612 + 1)) (v : Fin 10),
      |tableTransportedValues rawEigenfunction.firstColumn.velocityTrig (orbitNode 1211 j)
            (m * Real.pi / (2 * (612 : ℕ))) v +
          tableTransportedValues rawEigenfunction.laterVelocityTrig (orbitNode 1211 j)
            (m * Real.pi / (2 * (612 : ℕ))) v -
        partVec (Real.sin (m * Real.pi / (2 * (612 : ℕ))))
          (fun w ↦ laurentCos 300
            (fun q ↦
              (((eigenKernel forcingLamLit forcingMomentLit).cosPartVal (j + 1) w 0 q +
                forcingFirstVals (j + 1) w q : ℤ) : ℝ) / 2 ^ 56)
            (m * Real.pi / (2 * (612 : ℕ)))) v| ≤ ((δ₀ + δ₁ : ℚ) : ℝ) := fun m v ↦
    (abs_add_sub_partVec_parts_add_le (T := 300) (p := 56)
      (e₁ := fun w q ↦ (eigenKernel forcingLamLit forcingMomentLit).cosPartVal (j + 1) w 0 q)
      (e₀ := forcingFirstVals (j + 1)) (hy₀ m) (hy₁ m) v).trans_eq (Rat.cast_add δ₀ δ₁).symm
  have hbe : ∀ w < 10, ∀ θ : ℝ,
      |laurentCos 300
          (fun q ↦
            (((eigenKernel forcingLamLit forcingMomentLit).cosPartVal (j + 1) w 0 q +
              forcingFirstVals (j + 1) w q : ℤ) : ℝ) / 2 ^ 56) θ| ≤ b₁ w + b₀ w :=
    fun w hw θ ↦ abs_laurentCos_parts_add_le (T := 300) (p := 56)
      (e₁ := fun w q ↦ (eigenKernel forcingLamLit forcingMomentLit).cosPartVal (j + 1) w 0 q)
      (e₀ := forcingFirstVals (j + 1)) (w := w) (hb₁ w hw θ) (hb₀ w hw θ)
  have hE : PartBounds (fun w ↦ b₁ w + b₀ w) ((X₁ + X₀ : ℚ) : ℝ) ((B₁ + B₀ : ℚ) : ℝ)
      ((S₁ + S₀ : ℚ) : ℝ) := by
    rw [Rat.cast_add, Rat.cast_add, Rat.cast_add]
    exact hE₁.add hE₀
  have h0 := forcingRowForm_le_of_parts
    (φ := fun i v q ↦ forcingKernel.cosPartVal (j + 1) v i q)
    (e := fun v q ↦ (eigenKernel forcingLamLit forcingMomentLit).cosPartVal (j + 1) v 0 q +
      forcingFirstVals (j + 1) v q)
    (η := η) (forcingRowSetup_rat j)
    (ForcingRowParts.of_parts (πφ := LaurentKernel.partParity)
      (πe := LaurentKernel.oddPartParity) (by norm_num) (by norm_num)
      (forcingEvenParts_symm (j + 1)) (forcingOddParts_symm (j + 1))
      (forcingEvenParts_parity (j + 1)) (forcingOddParts_parity (j + 1))
      transportParities_even_odd transportParities_odd_even hx hy hbφ hΦ hbe hE hG)
    hent hη c
  have hmono : (forcingEps η (forcingRowError (1 / 2 ^ 60) δA (δ₀ + δ₁) XΦ BΦ SΦ (X₁ + X₀)
      (B₁ + B₀) (S₁ + S₀)) : ℝ) ≤ (forcingEps η δ : ℝ) := by
    exact_mod_cast forcingEps_le_of_le hη hδ₀ hδ
  have hc : (0 : ℝ) ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)
  exact h0.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hmono hc))

/-- **The trace of the first column of the row `j` from a passed check, two bridges and bounds
of the parts.** Let the program of the eigenfunction be valid and the entries of the parts of
column `0` at the node `j + 1` be at most `2^cF`, `cF ≤ 70`. Let the transported values of the
18 even fields and of column `0` of the raw eigenfunction be within `δA`, `δ₀` of the values of
their parts, and let the series of the parts be bounded by `bΦ`, `b₀` with the numbers of
`PartBounds`. Let `δ` be at least the error `forcingRowError` of a value at these errors and
bounds, and let this error be nonnegative. If the check of the row passes with the stored
number `S`, then for every rational `η > 0` the trace is at most `κ τ + ε_t` with
`κ = forcingKappa η` and `ε_t = forcingEpsT η δ`. This is the hypothesis `ht` of
`even_forcing_le_of_rowBounds`. -/
theorem forcingRowTrace₀_le_of_bridges {j S Dv Lv cF : ℕ}
    {η δ δA δ₀ XΦ BΦ SΦ X₀ B₀ S₀ : ℚ} {bΦ b₀ : ℕ → ℝ} (hη : 0 < η)
    (hδ₀ : 0 ≤ forcingRowError (1 / 2 ^ 60) δA δ₀ XΦ BΦ SΦ X₀ B₀ S₀)
    (hδ : forcingRowError (1 / 2 ^ 60) δA δ₀ XΦ BΦ SΦ X₀ B₀ S₀ ≤ δ)
    (hKv : (eigenKernel forcingLamLit forcingMomentLit).Valid Dv Lv)
    (hε₀ : ∀ v i, |forcingFirstVals (j + 1) v i| ≤ 2 ^ cF) (hcF : cF ≤ 70)
    (hx : ∀ (i : Fin 18) (m : Fin (612 + 1)) (v : Fin 10),
      |tableTransportedValues (rawInverseEven i).velocityTrig (orbitNode 1211 j)
          (m * Real.pi / (2 * (612 : ℕ))) v -
        partVec (Real.sin (m * Real.pi / (2 * (612 : ℕ))))
          (fun w ↦ laurentCos 300
            (fun q ↦ (forcingKernel.cosPartVal (j + 1) w i q : ℝ) / 2 ^ 56)
            (m * Real.pi / (2 * (612 : ℕ)))) v| ≤ δA)
    (hy₀ : ∀ (m : Fin (612 + 1)) (v : Fin 10),
      |tableTransportedValues rawEigenfunction.firstColumn.velocityTrig (orbitNode 1211 j)
          (m * Real.pi / (2 * (612 : ℕ))) v -
        partVec (Real.sin (m * Real.pi / (2 * (612 : ℕ))))
          (fun w ↦ laurentCos 300 (fun q ↦ (forcingFirstVals (j + 1) w q : ℝ) / 2 ^ 56)
            (m * Real.pi / (2 * (612 : ℕ)))) v| ≤ δ₀)
    (hbφ : ∀ i < 18, ∀ w < 10, ∀ θ : ℝ,
      |laurentCos 300 (fun q ↦ (forcingKernel.cosPartVal (j + 1) w i q : ℝ) / 2 ^ 56) θ| ≤
        bΦ w)
    (hΦ : PartBounds bΦ XΦ BΦ SΦ)
    (hb₀ : ∀ w < 10, ∀ θ : ℝ,
      |laurentCos 300 (fun q ↦ (forcingFirstVals (j + 1) w q : ℝ) / 2 ^ 56) θ| ≤ b₀ w)
    (hE₀ : PartBounds b₀ X₀ B₀ S₀)
    (h : forcingRowCheckAt (j + 1) S = true) :
    rawEigenfunction.forcingRowTrace₀ rawInverseEven 612 (orbitNode 1211 j) ≤
      (forcingKappa η : ℝ) * (signedSlot 128 324 S : ℝ) + (forcingEpsT η δ : ℝ) := by
  obtain ⟨-, htr, -, hG₀⟩ :=
    forcingRowCheckAt_spec hKv (forcingFirst_isPack (j + 1)) hε₀ hcF h
  have h0 := forcingRowTrace₀_le_of_parts
    (φ := fun i v q ↦ forcingKernel.cosPartVal (j + 1) v i q)
    (e := forcingFirstVals (j + 1)) (η := η) (forcingRowSetup_rat j)
    (ForcingRowParts.of_parts (πφ := LaurentKernel.partParity)
      (πe := LaurentKernel.oddPartParity) (by norm_num) (by norm_num)
      (forcingEvenParts_symm (j + 1)) (forcingFirstParts_symm (j + 1))
      (forcingEvenParts_parity (j + 1)) (forcingFirstParts_parity (j + 1))
      transportParities_even_odd transportParities_odd_even hx hy₀ hbφ hΦ hb₀ hE₀ hG₀)
    htr hη
  have hmono : (forcingEpsT η (forcingRowError (1 / 2 ^ 60) δA δ₀ XΦ BΦ SΦ X₀ B₀ S₀) : ℝ) ≤
      (forcingEpsT η δ : ℝ) := by
    exact_mod_cast forcingEpsT_le_of_le hη hδ₀ hδ
  exact h0.trans (add_le_add le_rfl hmono)

/-! ### Budgets of the three bridges -/

/-- The budget of the error of a transported value of an even field against the value of its
parts. It is an assumption of `forcingRowForm_le_of_budget`: no theorem here says that the
bridge of the even fields reaches it. -/
def forcingEvenError : ℚ := 8 / 10 ^ 9

/-- The budget of the error of a transported value of the columns `l ≥ 1` of the raw
eigenfunction against the value of their parts; an assumption of
`forcingRowForm_le_of_budget`. -/
def forcingLaterError : ℚ := 1 / 10 ^ 9

/-- The budget of the error of a transported value of column `0` of the raw eigenfunction
against the value of its parts; an assumption of `forcingRowForm_le_of_budget`. -/
def forcingFirstError : ℚ := 1 / 10 ^ 9

/-- The row error of the whole eigenfunction at the three budgets, the bounds of the parts of
the even fields and of the columns `l ≥ 1` from the guards (`partBounds_forcingSeries`,
`partBounds_eigenSeries`) and the bound `2` of every part of column `0`, is nonnegative. -/
theorem forcingRowError_budget_nonneg :
    0 ≤ forcingRowError (1 / 2 ^ 60) forcingEvenError (forcingFirstError + forcingLaterError)
      (601 / 16) 1202 (100367 / 64) (601 / 64 + 2) (601 / 2 + 2) (1443001 / 4096 + 10) := by
  norm_num [forcingRowError, forcingEvenError, forcingLaterError, forcingFirstError]

/-- The row error of the whole eigenfunction at the three budgets and these bounds of the parts
is at most `10⁻⁵` (it is about `6.87 · 10⁻⁶`). -/
theorem forcingRowError_budget_le :
    forcingRowError (1 / 2 ^ 60) forcingEvenError (forcingFirstError + forcingLaterError)
      (601 / 16) 1202 (100367 / 64) (601 / 64 + 2) (601 / 2 + 2) (1443001 / 4096 + 10) ≤
      1 / 10 ^ 5 := by
  norm_num [forcingRowError, forcingEvenError, forcingLaterError, forcingFirstError]

/-- The row error of column `0` at the budgets of the even fields and of column `0`, the bounds
of the parts of the even fields from the guards and the bound `2` of every part of column `0`,
is nonnegative. -/
theorem forcingRowError_first_budget_nonneg :
    0 ≤ forcingRowError (1 / 2 ^ 60) forcingEvenError forcingFirstError (601 / 16) 1202
      (100367 / 64) 2 2 10 := by
  norm_num [forcingRowError, forcingEvenError, forcingFirstError]

/-- The row error of column `0` at these budgets and bounds is at most `10⁻⁵` (it is about
`1.92 · 10⁻⁶`). -/
theorem forcingRowError_first_budget_le :
    forcingRowError (1 / 2 ^ 60) forcingEvenError forcingFirstError (601 / 16) 1202
      (100367 / 64) 2 2 10 ≤ 1 / 10 ^ 5 := by
  norm_num [forcingRowError, forcingEvenError, forcingFirstError]

/-- The three numbers of `PartBounds` for parts bounded by `2`: `2`, `2` and `10`, as casts of
rational numbers. -/
theorem partBounds_two :
    PartBounds (fun _ ↦ (2 : ℝ)) ((2 : ℚ) : ℝ) ((2 : ℚ) : ℝ) ((10 : ℚ) : ℝ) := by
  push_cast
  exact ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, by norm_num, by norm_num, by norm_num⟩

/-! ### The two bounds at the budgets -/

/-- **The form of the row `j` with `δ = 10⁻⁵`, from a passed check and the bridges at the
budgets.** Let the program of the eigenfunction be valid and the entries of the parts of column
`0` at the node `j + 1` be at most `2^cF`, `cF ≤ 70`. Let the three bridges hold at the row `j`
with the errors `forcingEvenError`, `forcingLaterError`, `forcingFirstError`, and let the series
of the parts of column `0` be at most `2`. If the check of the row passes with the stored
number `S`, then for every `c` and every rational `η > 0` the form of the row is at most
`forcingKappa η · cᵀ σ c + forcingEps η 10⁻⁵ · |c|²`. The bounds of the series of the parts of
the even fields and of the columns `l ≥ 1` come from the guards of the passed check. -/
theorem forcingRowForm_le_of_budget {j S Dv Lv cF : ℕ} {η : ℚ} (hη : 0 < η)
    (hKv : (eigenKernel forcingLamLit forcingMomentLit).Valid Dv Lv)
    (hε₀ : ∀ v i, |forcingFirstVals (j + 1) v i| ≤ 2 ^ cF) (hcF : cF ≤ 70)
    (hx : ∀ (i : Fin 18) (m : Fin (612 + 1)) (v : Fin 10),
      |tableTransportedValues (rawInverseEven i).velocityTrig (orbitNode 1211 j)
          (m * Real.pi / (2 * (612 : ℕ))) v -
        partVec (Real.sin (m * Real.pi / (2 * (612 : ℕ))))
          (fun w ↦ laurentCos 300
            (fun q ↦ (forcingKernel.cosPartVal (j + 1) w i q : ℝ) / 2 ^ 56)
            (m * Real.pi / (2 * (612 : ℕ)))) v| ≤ forcingEvenError)
    (hy₁ : ∀ (m : Fin (612 + 1)) (v : Fin 10),
      |tableTransportedValues rawEigenfunction.laterVelocityTrig (orbitNode 1211 j)
          (m * Real.pi / (2 * (612 : ℕ))) v -
        partVec (Real.sin (m * Real.pi / (2 * (612 : ℕ))))
          (fun w ↦ laurentCos 300
            (fun q ↦
              ((eigenKernel forcingLamLit forcingMomentLit).cosPartVal (j + 1) w 0 q : ℝ) /
                2 ^ 56)
            (m * Real.pi / (2 * (612 : ℕ)))) v| ≤ forcingLaterError)
    (hy₀ : ∀ (m : Fin (612 + 1)) (v : Fin 10),
      |tableTransportedValues rawEigenfunction.firstColumn.velocityTrig (orbitNode 1211 j)
          (m * Real.pi / (2 * (612 : ℕ))) v -
        partVec (Real.sin (m * Real.pi / (2 * (612 : ℕ))))
          (fun w ↦ laurentCos 300 (fun q ↦ (forcingFirstVals (j + 1) w q : ℝ) / 2 ^ 56)
            (m * Real.pi / (2 * (612 : ℕ)))) v| ≤ forcingFirstError)
    (hb₀ : ∀ w < 10, ∀ θ : ℝ,
      |laurentCos 300 (fun q ↦ (forcingFirstVals (j + 1) w q : ℝ) / 2 ^ 56) θ| ≤ 2)
    (h : forcingRowCheckAt (j + 1) S = true) (c : Fin 18 → ℝ) :
    rawEigenfunction.forcingRowForm rawInverseEven 1 612 (orbitNode 1211 j) c ≤
      (forcingKappa η : ℝ) * ∑ i : Fin 18, ∑ i' : Fin 18, c i * c i' *
          (signedSlot 128 (18 * (i : ℕ) + (i' : ℕ)) S : ℝ) +
        (forcingEps η (1 / 10 ^ 5) : ℝ) * ∑ i, c i ^ 2 :=
  forcingRowForm_le_of_bridges (bΦ := forcingSeriesBound) (b₁ := eigenSeriesBound)
    (b₀ := fun _ ↦ (2 : ℝ)) hη forcingRowError_budget_nonneg forcingRowError_budget_le hKv hε₀
    hcF hx hy₁ hy₀ (abs_laurentCos_forcingPart_le h) partBounds_forcingSeries
    (abs_laurentCos_eigenPart_le hKv h) partBounds_eigenSeries hb₀ partBounds_two h c

/-- **The trace of the first column of the row `j` with `δ = 10⁻⁵`, from a passed check and the
bridges at the budgets.** Under the hypotheses of `forcingRowForm_le_of_budget` on the program
of the eigenfunction, on column `0` and on the even fields, if the check of the row passes with
the stored number `S`, then for every rational `η > 0` the trace is at most
`forcingKappa η · τ + forcingEpsT η 10⁻⁵`. -/
theorem forcingRowTrace₀_le_of_budget {j S Dv Lv cF : ℕ} {η : ℚ} (hη : 0 < η)
    (hKv : (eigenKernel forcingLamLit forcingMomentLit).Valid Dv Lv)
    (hε₀ : ∀ v i, |forcingFirstVals (j + 1) v i| ≤ 2 ^ cF) (hcF : cF ≤ 70)
    (hx : ∀ (i : Fin 18) (m : Fin (612 + 1)) (v : Fin 10),
      |tableTransportedValues (rawInverseEven i).velocityTrig (orbitNode 1211 j)
          (m * Real.pi / (2 * (612 : ℕ))) v -
        partVec (Real.sin (m * Real.pi / (2 * (612 : ℕ))))
          (fun w ↦ laurentCos 300
            (fun q ↦ (forcingKernel.cosPartVal (j + 1) w i q : ℝ) / 2 ^ 56)
            (m * Real.pi / (2 * (612 : ℕ)))) v| ≤ forcingEvenError)
    (hy₀ : ∀ (m : Fin (612 + 1)) (v : Fin 10),
      |tableTransportedValues rawEigenfunction.firstColumn.velocityTrig (orbitNode 1211 j)
          (m * Real.pi / (2 * (612 : ℕ))) v -
        partVec (Real.sin (m * Real.pi / (2 * (612 : ℕ))))
          (fun w ↦ laurentCos 300 (fun q ↦ (forcingFirstVals (j + 1) w q : ℝ) / 2 ^ 56)
            (m * Real.pi / (2 * (612 : ℕ)))) v| ≤ forcingFirstError)
    (hb₀ : ∀ w < 10, ∀ θ : ℝ,
      |laurentCos 300 (fun q ↦ (forcingFirstVals (j + 1) w q : ℝ) / 2 ^ 56) θ| ≤ 2)
    (h : forcingRowCheckAt (j + 1) S = true) :
    rawEigenfunction.forcingRowTrace₀ rawInverseEven 612 (orbitNode 1211 j) ≤
      (forcingKappa η : ℝ) * (signedSlot 128 324 S : ℝ) + (forcingEpsT η (1 / 10 ^ 5) : ℝ) :=
  forcingRowTrace₀_le_of_bridges (bΦ := forcingSeriesBound) (b₀ := fun _ ↦ (2 : ℝ)) hη
    forcingRowError_first_budget_nonneg forcingRowError_first_budget_le hKv hε₀ hcF hx hy₀
    (abs_laurentCos_forcingPart_le h) partBounds_forcingSeries hb₀ partBounds_two h

end NavierStokes.Nonuniqueness.Exact.November
