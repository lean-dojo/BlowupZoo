/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RowForms
public import NavierStokes.Nonuniqueness.Exact.Transport.RowParity
public import NavierStokes.Nonuniqueness.Exact.Transport.OddLaurent
public import NavierStokes.Nonuniqueness.Exact.Transport.ForcingEven
public import NavierStokes.Nonuniqueness.Exact.Transport.NovemberPrograms
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.MomentCheck
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.RowKernel
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.TrigTable1212

/-!
# The form and the trace of a row of the fields `F_j` of the November data

## Motivation

The bound (4.83) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is reduced to
bounds `κ cᵀ σ_j c + ε |c|²` of the forms of the 1,211 rows of the period rule and `κ τ_j + ε_t`
of the traces of the part of the first column, for the stored integers of the rows
(`Exact/Transport/ForcingUpper.lean`). Which rational numbers `κ`, `ε`, `ε_t` does the soundness
of the row program give for the November data?

## The idea

The general bounds of a row (`Exact/Transport/RowForms.lean`) are instantiated at the program of
the November data: the pairing program `eigenKernel forcingLamLit forcingMomentLit` with the
window `604` and the moments on the grid `2⁻⁵⁰`, the parts on the grid `2⁻⁵⁶`, the shifts `52`
and `74`, the forcing rows on the grid `2⁻⁴⁸` with the guard `46`, the stored integers over
`2⁵⁶`, the sine rule `612` and the scale `22`. The three words of a row are within `2⁻⁶⁰` of
`sin β cos² β`, `sin² β cos β`, `cos β`, because the table of the mesh `1212` is sound. The
constants are rational functions of `η` and of the rational bounds of the parts
(`forcingKappa`, `forcingEps`, `forcingEpsT`, `forcingRowError`).

## Main results

One example, the November data, for all rational bounds of the parts.

* `abs_zShift_mul_sub_le` (all words): a rounded product of three words on the grid `2⁻⁶²`.
* `transportParities_even_odd`, `transportParities_odd_even`: the parities of the products of
  the parts of an even and an odd field, in both orders.
* `orbitNode_eq`, `forcingRowSetup`: the hypotheses `ForcingRowSetup` hold for every row.
* `forcingKappa`, `forcingPairError`, `forcingRowError`, `forcingEps`, `forcingEpsT`: the
  constants.
* `forcingPartBound`, `eigenPartBound`, `partBounds_forcing`, `partBounds_eigen`: the bounds of
  the part series from the guards of the two programs.
* `forcingRowForm_le_of_parts`, `forcingRowTrace₀_le_of_parts`: the two bounds of a row in the
  shape of the hypotheses `hq`, `ht` of `integral_norm_sq_sum_smul_forcingEven_le_forcingVz`,
  from `ForcingRowParts` and the two conclusions of `forcingRowCheck_spec`.

## Relations

`CandidateCoefficients.forcingRowForm_le_of_entries`, `forcingRowTrace₀_le_of_entries`
(`Exact/Transport/RowForms.lean`); `ForcingRowSetup`, `ForcingRowParts`, `rowPairError`
(`Exact/Transport/RowSound.lean`); `rowValueError` (`Exact/Transport/RowValues.lean`);
`TransportParities` (`Exact/Transport/RowParity.lean`); `partParity` (level 8),
`oddPartParity` (`Exact/Transport/OddLaurent.lean`); `forcingMomentLit_check`
(`MomentCheck.lean`), `wordsSound_trigTableLiteral1212` (`TrigTable1212.lean`);
`abs_sin_sub_sinWord`, `abs_cos_sub_cosWord`
(`Profile/FiniteRank/InteractionCertificate.lean`), `sinW`, `cosW`
(`Profile/FiniteRank/Laurent/Assembly.lean`); `rawEigenfunction_scale`
(`Exact/Candidates/Normalization.lean`). The two last theorems of the list of main results are
used by `ExactCert/ForcingGram/RowFinal.lean`; their conclusions have the shape of the
hypotheses `hq`, `ht` of `Exact/Transport/ForcingUpper.lean`.

## What stays open

`ForcingRowParts` for the two families of parts of a row (the whole eigenfunction for the form,
its first column for the trace) is a hypothesis here. `RowFinal.lean` assembles it from a passed
check and the three bridges. The two bridges of the eigenfunction need `EigenRowsNear`
(`EigenParts.lean`), which is the theorem `eigenRowsNear` (`EigenNear.lean`), and (4.83) is
`even_forcing_le` (`EvenForcingBound.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis CAS.Numerics Finset

/-- **A rounded product of three words.** For three words on the grid `2⁻⁶²`, each within
`2⁻⁶²` of a number of absolute value at most one, the product rounded by `2¹²⁴` is within `2⁻⁶⁰`
of the product of the three numbers. -/
theorem abs_zShift_mul_sub_le {x y z : ℤ} {X Y Z : ℝ} (hX : |X| ≤ 1) (hY : |Y| ≤ 1)
    (hZ : |Z| ≤ 1) (hx : |X - (x : ℝ) / 2 ^ 62| ≤ 1 / 2 ^ 62)
    (hy : |Y - (y : ℝ) / 2 ^ 62| ≤ 1 / 2 ^ 62) (hz : |Z - (z : ℝ) / 2 ^ 62| ≤ 1 / 2 ^ 62) :
    |(zShift 124 (x * (y * z)) : ℝ) / 2 ^ 62 - X * (Y * Z)| ≤ 1 / 2 ^ 60 := by
  have hr := Ball.abs_zShift_sub_le 124 (by norm_num) (x * (y * z))
  have e0 : (zShift 124 (x * (y * z)) : ℝ) / 2 ^ 62 - X * (Y * Z) =
      ((zShift 124 (x * (y * z)) : ℝ) - ((x * (y * z) : ℤ) : ℝ) / 2 ^ 124) / 2 ^ 62 +
        (((x : ℝ) / 2 ^ 62 - X) * ((y : ℝ) / 2 ^ 62) * ((z : ℝ) / 2 ^ 62) +
          X * ((y : ℝ) / 2 ^ 62 - Y) * ((z : ℝ) / 2 ^ 62) + X * Y * ((z : ℝ) / 2 ^ 62 - Z)) := by
    push_cast
    ring
  have b0 : |((zShift 124 (x * (y * z)) : ℝ) - ((x * (y * z) : ℤ) : ℝ) / 2 ^ 124) / 2 ^ 62| ≤
      1 / 2 / 2 ^ 62 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)]
    exact div_le_div_of_nonneg_right hr (by positivity)
  have dx : |(x : ℝ) / 2 ^ 62 - X| ≤ 1 / 2 ^ 62 := by rw [abs_sub_comm]; exact hx
  have dy : |(y : ℝ) / 2 ^ 62 - Y| ≤ 1 / 2 ^ 62 := by rw [abs_sub_comm]; exact hy
  have dz : |(z : ℝ) / 2 ^ 62 - Z| ≤ 1 / 2 ^ 62 := by rw [abs_sub_comm]; exact hz
  have ay : |(y : ℝ) / 2 ^ 62| ≤ 1 + 1 / 2 ^ 62 := abs_le_add_of_abs_sub_le hY dy
  have az : |(z : ℝ) / 2 ^ 62| ≤ 1 + 1 / 2 ^ 62 := abs_le_add_of_abs_sub_le hZ dz
  have b1 := abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le dx ay) az
  have b2 := abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le hX dy) az
  have b3 := abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le hX hY) dz
  have c0 := abs_le.mp b0
  have c1 := abs_le.mp b1
  have c2 := abs_le.mp b2
  have c3 := abs_le.mp b3
  have hnum : (1 : ℝ) / 2 / 2 ^ 62 + 1 / 2 ^ 62 * (1 + 1 / 2 ^ 62) * (1 + 1 / 2 ^ 62) +
      1 * (1 / 2 ^ 62) * (1 + 1 / 2 ^ 62) + 1 * 1 * (1 / 2 ^ 62) ≤ 1 / 2 ^ 60 := by norm_num
  rw [e0, abs_le]
  constructor <;> linarith [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]

/-- The parities of the products of the parts of an even field (transporting) and an odd field
(transported). -/
theorem transportParities_even_odd :
    TransportParities LaurentKernel.partParity LaurentKernel.oddPartParity :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The parities of the products of the parts of an odd field (transporting) and an even field
(transported). -/
theorem transportParities_odd_even :
    TransportParities LaurentKernel.oddPartParity LaurentKernel.partParity :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

end NavierStokes.Nonuniqueness.FiniteRank.Laurent

namespace NavierStokes.Nonuniqueness.Exact.November

open PDE.Analysis CAS.Numerics CAS.Analysis Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.Laurent NavierStokes.SpectralProfile

/-! ### The program of a row -/

/-- The row `j` of the period rule with `4848` nodes is the node `j + 1` of the mesh `1212`. -/
theorem orbitNode_eq (j : ℕ) :
    orbitNode 1211 j = ((j + 1 : ℕ) : ℝ) * Real.pi / (2 * ((1212 : ℕ) : ℝ)) := by
  unfold orbitNode
  push_cast
  ring

/-- **The program of every row satisfies `ForcingRowSetup`**: the pairing program of the
November data with the window `604`, the moments on the grid `2⁻⁵⁰`, the sine rule `612`, the
parts on the grid `2⁻⁵⁶`, the shifts `52`, `74`, the grids `2⁻⁶⁰` of the products and `2⁻⁴⁸` of
the forcing rows, and the three words of the node `j + 1` of the mesh `1212`, within `2⁻⁶⁰` of
`sin β cos² β`, `sin² β cos β`, `cos β`. -/
theorem forcingRowSetup (j : ℕ) :
    ForcingRowSetup (eigenKernel forcingLamLit forcingMomentLit) 300 56 52 74 60 48 50 612
      (orbitNode 1211 j)
      (zShift 124 (sinW 1212 trigTableLiteral1212 (j + 1) *
        (cosW 1212 trigTableLiteral1212 (j + 1) * cosW 1212 trigTableLiteral1212 (j + 1))))
      (zShift 124 (sinW 1212 trigTableLiteral1212 (j + 1) *
        sinW 1212 trigTableLiteral1212 (j + 1) * cosW 1212 trigTableLiteral1212 (j + 1)))
      (cosW 1212 trigTableLiteral1212 (j + 1)) (1 / 2 ^ 60) := by
  have hs : |Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi / (2 * ((1212 : ℕ) : ℝ))) -
      (sinW 1212 trigTableLiteral1212 (j + 1) : ℝ) / 2 ^ 62| ≤ 1 / 2 ^ 62 :=
    abs_sin_sub_sinWord (by norm_num) wordsSound_trigTableLiteral1212 (j + 1)
  have hc : |Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / (2 * ((1212 : ℕ) : ℝ))) -
      (cosW 1212 trigTableLiteral1212 (j + 1) : ℝ) / 2 ^ 62| ≤ 1 / 2 ^ 62 :=
    abs_cos_sub_cosWord (by norm_num) wordsSound_trigTableLiteral1212 (j + 1)
  have hA := abs_zShift_mul_sub_le (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    (Real.abs_cos_le_one _) hs hc hc
  have hB := abs_zShift_mul_sub_le (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    (Real.abs_cos_le_one _) hs hs hc
  refine ⟨by norm_num, forcingMomentLit_check, show (50 : ℕ) < 160 by norm_num, rfl,
    show (604 : ℕ) ≤ 612 by norm_num, rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_⟩
  · rw [orbitNode_eq, pow_two]
    exact hA
  · rw [orbitNode_eq, mul_assoc, pow_two, mul_assoc]
    exact hB
  · rw [orbitNode_eq, abs_sub_comm]
    exact hc.trans (by norm_num)

/-! ### The constants -/

/-- The factor of the stored integers in the bounds of a row: `(1 + η) 2⁵⁶ / (64 · 22² · 2¹⁴⁶)`,
the stored integers being the entries over `2⁵⁶` and an entry `64 · 22² · 2¹⁴⁶` times the entry
of the form. -/
def forcingKappa (η : ℚ) : ℚ := (1 + η) * 2 ^ 56 / (64 * 22 ^ 2 * 2 ^ 146)

/-- The error of the moment form of two forcing rows of `1209` slots with entries at most
`2⁴⁵`, in units of the entry over `2⁵⁰`. -/
def forcingPairError : ℚ := 3 * (1209 * 2 ^ 45 * (1209 * (4 * 2 ^ 45)) / 2 ^ 50)

/-- The error of `22` times a value of a forcing table against the forcing row of the program,
for the error `δw` of the words, the errors `δA`, `δU` of the transported values of an even
field and of the odd field against their parts, and the bounds of the part series of the two
fields (`PartBounds`: `XΦ`, `XE` for the parts `0, 1, 9`, `BΦ`, `BE` for all parts, `SΦ`, `SE` for
the five transported parts of a row): `rowValueError 300 60 48` in rational numbers. -/
def forcingRowError (δw δA δU XΦ BΦ SΦ XE BE SE : ℚ) : ℚ :=
  δA * (SE + 5 * δU) + 5 * (XΦ * δU) +
    5 * (1201 * (1 / 2) / 2 ^ 60 * (1 + δw) + BΦ * BE * δw) +
    (δU * (SΦ + 5 * δA) + 5 * (XE * δA) +
      5 * (1201 * (1 / 2) / 2 ^ 60 * (1 + δw) + BE * BΦ * δw)) +
    1205 * (1 / 2) / 2 ^ 48 / 4

/-- The factor of `|c|²` in the bound of the form of a row, for the error `δ` of the values:
`18 κ` for the rounding of the stored integers, the error of the moments, and the error of the
values with the weight `1 + 1/η`. -/
def forcingEps (η δ : ℚ) : ℚ :=
  18 * forcingKappa η + (1 + η) * (18 * forcingPairError) / (64 * 22 ^ 2 * 2 ^ 96) +
    (1 + 1 / η) * (3 * (18 * (δ / 22) ^ 2))

/-- The constant in the bound of the trace of a row, for the error `δ` of the values. -/
def forcingEpsT (η δ : ℚ) : ℚ :=
  18 * ((1 + η) * forcingPairError / (64 * 22 ^ 2 * 2 ^ 96) + (1 + 1 / η) * (3 * (δ / 22) ^ 2))

/-! ### The bounds of the parts from the guards -/

/-- The bound of the series of the part `v` of an even field from the guard of its entries:
`601` slots of at most `2^(forcingGuard v - 1)` on the grid `2⁻⁵⁶`. -/
def forcingPartBound (v : ℕ) : ℝ := 601 * 2 ^ (forcingGuard v - 1) / 2 ^ 56

/-- The bound of the series of the part `v ≠ 2` of the later columns of the raw eigenfunction
from the guard of its entries: `601` slots of at most `2^(eigenGuard v - 1)` on the grid
`2⁻⁵⁶`. The part `2` of the program is its part `9` and has no guard of its own
(`eigenGuard 2 = 0`), so `eigenPartBound 2` is not a bound of its series; the bound with the
part `2` read as the part `9` is `eigenSeriesBound` (`ExactCert/ForcingGram/RowFinal.lean`). -/
def eigenPartBound (v : ℕ) : ℝ := 601 * 2 ^ (eigenGuard v - 1) / 2 ^ 56

/-- The three numbers of the parts of the even fields: `601/16` for the parts `0, 1, 9`, `1202`
for all parts, `100367/64` for the five transported parts of a row. -/
theorem partBounds_forcing : PartBounds forcingPartBound (601 / 16) 1202 (100367 / 64) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro w - (rfl | rfl | rfl) <;>
      norm_num [forcingPartBound, forcingGuard, Interaction.guard]
  · intro w hw
    interval_cases w <;> norm_num [forcingPartBound, forcingGuard, Interaction.guard]
  · norm_num [forcingPartBound, forcingGuard, Interaction.guard]
  · norm_num [forcingPartBound, forcingGuard, Interaction.guard]
  · norm_num [forcingPartBound, forcingGuard, Interaction.guard]

/-- The three numbers of the function `eigenPartBound`: `601/64` for the parts `0, 1, 9`,
`601/2` for all parts, `1443001/4096` for the five transported parts of a row. For the series
of the parts use `partBounds_eigenSeries` (`ExactCert/ForcingGram/RowFinal.lean`): the value
`eigenPartBound 2` is not a bound of the part `2`. -/
theorem partBounds_eigen : PartBounds eigenPartBound (601 / 64) (601 / 2) (1443001 / 4096) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro w - (rfl | rfl | rfl) <;> norm_num [eigenPartBound, eigenGuard]
  · intro w hw
    interval_cases w <;> norm_num [eigenPartBound, eigenGuard]
  · norm_num [eigenPartBound, eigenGuard]
  · norm_num [eigenPartBound, eigenGuard]
  · norm_num [eigenPartBound, eigenGuard]

/-! ### The two bounds of a row -/

/-- **The form of the row `j` of the fields `F_k` of the November data from the stored
integers.** Let the parts `φ i` of the 18 even fields and `e` of the whole raw eigenfunction
satisfy `ForcingRowParts` at the row `j` with rational bounds and the guard `2⁴⁵`, and let every
entry of the program be within `2⁵⁶` of `2⁵⁶` times the signed slot `18 i + i'` of the stored
number `S`. Then for every `c` and every rational `η > 0` the form of the row is at most
`κ cᵀ σ c + ε |c|²` with `κ = forcingKappa η` and
`ε = forcingEps η (forcingRowError δw δA δU XΦ BΦ SΦ XE BE SE)`. -/
theorem forcingRowForm_le_of_parts {j S : ℕ} {ρa ρb cb : ℤ}
    {δw δA δU XΦ BΦ SΦ XE BE SE η : ℚ} {bΦ bE : ℕ → ℝ} {φ : ℕ → ℕ → ℕ → ℤ} {e : ℕ → ℕ → ℤ}
    {r : ℕ → ℕ}
    (hK : ForcingRowSetup (eigenKernel forcingLamLit forcingMomentLit) 300 56 52 74 60 48 50 612
      (orbitNode 1211 j) ρa ρb cb δw)
    (hp : ForcingRowParts 18 300 56 52 74 612 ρa ρb cb
      (fun i m ↦ tableTransportedValues (rawInverseEven i).velocityTrig (orbitNode 1211 j)
        (m * Real.pi / (2 * (612 : ℕ))))
      (fun m w ↦ tableTransportedValues rawEigenfunction.firstColumn.velocityTrig
          (orbitNode 1211 j) (m * Real.pi / (2 * (612 : ℕ))) w +
        tableTransportedValues rawEigenfunction.laterVelocityTrig (orbitNode 1211 j)
          (m * Real.pi / (2 * (612 : ℕ))) w)
      φ e δA δU bΦ bE XΦ BΦ SΦ XE BE SE (2 ^ 45) r)
    (hent : ∀ i < 18, ∀ i' < 18,
      |forcingEntryVal (eigenKernel forcingLamLit forcingMomentLit)
          (pairXVal (2 * 300 + 1) 52 74 ρa ρb cb (φ i) e)
          (pairYVal (2 * 300 + 1) 52 74 ρa ρb cb (φ i') e) -
        2 ^ 56 * signedSlot 128 (18 * i + i') S| ≤ 2 ^ 56)
    (hη : 0 < η) (c : Fin 18 → ℝ) :
    rawEigenfunction.forcingRowForm rawInverseEven 1 612 (orbitNode 1211 j) c ≤
      (forcingKappa η : ℝ) * ∑ i : Fin 18, ∑ i' : Fin 18, c i * c i' *
          (signedSlot 128 (18 * (i : ℕ) + (i' : ℕ)) S : ℝ) +
        (forcingEps η (forcingRowError δw δA δU XΦ BΦ SΦ XE BE SE) : ℝ) * ∑ i, c i ^ 2 := by
  have hη' : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  have hqp : (eigenKernel forcingLamLit forcingMomentLit).qp = 1209 := rfl
  have h := rawEigenfunction.forcingRowForm_le_of_entries rawInverseEven
    rawEigenfunction_scale_pos hK hp (σ := fun k ↦ signedSlot 128 k S) hent hη' c
  rw [rawEigenfunction_scale] at h
  refine h.trans (le_of_eq ?_)
  unfold forcingEps forcingKappa forcingPairError forcingRowError rowPairError rowValueError
  rw [hqp]
  push_cast
  ring

/-- **The trace of the first column of the row `j` of the fields `F_k` of the November data
from the stored integer.** Let the parts `φ i` of the 18 even fields and `e` of the first column
of the raw eigenfunction satisfy `ForcingRowParts` at the row `j` with rational bounds and the
guard `2⁴⁵`, and let the sum of the diagonal entries of the program be at most `2⁵⁶` times the
signed slot `324` of the stored number `S`. Then for every rational `η > 0` the trace is at most
`κ τ + ε_t` with `κ = forcingKappa η` and
`ε_t = forcingEpsT η (forcingRowError δw δA δU XΦ BΦ SΦ XE BE SE)`. -/
theorem forcingRowTrace₀_le_of_parts {j S : ℕ} {ρa ρb cb : ℤ}
    {δw δA δU XΦ BΦ SΦ XE BE SE η : ℚ} {bΦ bE : ℕ → ℝ} {φ : ℕ → ℕ → ℕ → ℤ} {e : ℕ → ℕ → ℤ}
    {r : ℕ → ℕ}
    (hK : ForcingRowSetup (eigenKernel forcingLamLit forcingMomentLit) 300 56 52 74 60 48 50 612
      (orbitNode 1211 j) ρa ρb cb δw)
    (hp : ForcingRowParts 18 300 56 52 74 612 ρa ρb cb
      (fun i m ↦ tableTransportedValues (rawInverseEven i).velocityTrig (orbitNode 1211 j)
        (m * Real.pi / (2 * (612 : ℕ))))
      (fun m ↦ tableTransportedValues rawEigenfunction.firstColumn.velocityTrig
        (orbitNode 1211 j) (m * Real.pi / (2 * (612 : ℕ))))
      φ e δA δU bΦ bE XΦ BΦ SΦ XE BE SE (2 ^ 45) r)
    (htr : ∑ i ∈ range 18, forcingEntryVal (eigenKernel forcingLamLit forcingMomentLit)
        (pairXVal (2 * 300 + 1) 52 74 ρa ρb cb (φ i) e)
        (pairYVal (2 * 300 + 1) 52 74 ρa ρb cb (φ i) e) ≤ 2 ^ 56 * signedSlot 128 324 S)
    (hη : 0 < η) :
    rawEigenfunction.forcingRowTrace₀ rawInverseEven 612 (orbitNode 1211 j) ≤
      (forcingKappa η : ℝ) * (signedSlot 128 324 S : ℝ) +
        (forcingEpsT η (forcingRowError δw δA δU XΦ BΦ SΦ XE BE SE) : ℝ) := by
  have hη' : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  have hqp : (eigenKernel forcingLamLit forcingMomentLit).qp = 1209 := rfl
  have h := rawEigenfunction.forcingRowTrace₀_le_of_entries rawInverseEven
    rawEigenfunction_scale_pos hK hp htr hη'
  rw [rawEigenfunction_scale] at h
  refine h.trans (le_of_eq ?_)
  unfold forcingEpsT forcingKappa forcingPairError forcingRowError rowPairError rowValueError
  rw [hqp]
  push_cast
  ring

end NavierStokes.Nonuniqueness.Exact.November
