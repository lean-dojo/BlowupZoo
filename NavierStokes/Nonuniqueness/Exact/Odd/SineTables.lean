/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.Candidate
public import NavierStokes.Nonuniqueness.Profile.CompactifiedTrig
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Parity

/-!
# The columns `l ≥ 1` and the swirl of a stored odd field as tables in `(β, θ)`

## Motivation

The authors keep an odd field in a basis that mixes two radial families: the first spherical
column in the cosines `cos((2m+1)β)`, every later column and the swirl in the sines
`sin((2m+2)β)`. Level 8 has tables for fields whose radial families are all cosines. Which tables
do the later columns and the swirl of a stored field have, and which of level 8's theorems on
tables apply to them?

## The idea

A column `l ≥ 1` of the radial velocity is `∑_m a_{m,l} sin((2m+2)β) P_{2l+1}(cos θ)`, and
`P_{2l+1}(cos θ)` is a finite cosine series with the coefficients `Eigenpair.angularConversion`.
So the radial part is a sum of the modes `sin((2m+2)β) cos((2j+1)θ)`, the polar part of the modes
`sin((2m+2)β) sin((2j+1)θ)` and the swirl of the modes `sin((2m+2)β) sin((2l+2)θ)`. These are
tables with sines only in `β`, which is the class `CompactifiedTrig.Supported` of the profile, so
the operator tables of the profile layout apply. Every frequency in `β` is even, so the tables
are divisible by `cos β`, which the eigenvalue term needs. The first column is left out: it is
set to zero in the arrays (`laterRadial`, `laterPolar`).

## Main results

* `SineTrig.radialTable`, `SineTrig.polarTable`, `SineTrig.swirlTable` (scope: all arrays over
  any field): the three tables.
* `SineTrig.eval_radialTable`, `eval_polarTable`, `eval_swirlTable` (all real arrays): their
  values.
* `SineTrig.radialTable_coeff_of_even` and its two companions (all arrays): no cosine of even and
  no sine of odd frequency in `β`.
* `CandidateCoefficients.laterVelocityTrig` (all stored odd fields): the tables of the columns
  `l ≥ 1` and of the swirl, with `eval_laterVelocityTrig_zero`, `_one`, `_two`,
  `laterVelocityTrig_supported`, `laterVelocityTrig_coeff_of_even` and the four parity lemmas.

## Relations

The tables are the twins of `FiniteRank.OddTrig.radialTable`, `polarTable`, `swirlTable`
(`Profile/FiniteRank/Odd/Trig.lean`), with the radial family of
`FiniteRank.OddTrig.pressureTable`. They have the same degree `(2M + 3, 2L)`, so both parts of
a stored field live in one type. `Exact/Odd/ColumnSplit.lean` shows that a stored field is the
field of level 8 of its first column plus the field of these tables.
`Exact.Numerics.weighted_eigen_residual_frequency_of_coeff` takes `laterVelocityTrig_supported`
and `laterVelocityTrig_coeff_of_even` as its hypotheses.

## What stays open

Nothing is said here about the first column, and no residual is formed.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open PDE.Analysis PDE.Analysis.TrigPoly2
open NavierStokes.SpectralProfile.CompactifiedTrig (Supported)
open scoped BigOperators

variable {M L : ℕ}

namespace SineTrig

/-! ### Tables of coefficient arrays -/

section Tables

variable {R : Type} [Field R]

/-- The table of `∑_{l, m, j} a m l · conv l j · sin((2m+2)β) cos((2j+1)θ)`. -/
def radialTable (a : Fin M → Fin L → R) : TrigPoly2 (2 * M + 3) (2 * L) R :=
  ∑ l : Fin L, ∑ m : Fin M, ∑ j : Fin L,
    monomial 1 0 ⟨2 * m + 2, by omega⟩ ⟨2 * j + 1, by omega⟩
      (a m l * (angularConversion L l j : R))

/-- The table of `∑_{l, m, j} a m l · (2j+1) conv l j · sin((2m+2)β) sin((2j+1)θ)`. -/
def polarTable (a : Fin (M + 1) → Fin L → R) : TrigPoly2 (2 * M + 3) (2 * L) R :=
  ∑ l : Fin L, ∑ m : Fin (M + 1), ∑ j : Fin L,
    monomial 1 1 ⟨2 * m + 2, by omega⟩ ⟨2 * j + 1, by omega⟩
      (a m l * ((2 * (j : R) + 1) * (angularConversion L l j : R)))

/-- The table of `∑_{m, l} a m l · sin((2m+2)β) sin((2l+2)θ)`. -/
def swirlTable (a : Fin M → Fin L → R) : TrigPoly2 (2 * M + 3) (2 * L) R :=
  ∑ m : Fin M, ∑ l : Fin L, monomial 1 1 ⟨2 * m + 2, by omega⟩ ⟨2 * l + 2, by omega⟩ (a m l)

/-! ### Supports -/

/-- The radial table has no cosines in `β`. It is a sum of monomials with a sine in `β`. -/
theorem radialTable_coeff_cos_β (a : Fin M → Fin L → R) (j : Fin 2) (k : Fin (2 * M + 3 + 1))
    (l : Fin (2 * L + 1)) : (radialTable a).coeff 0 j k l = 0 := by
  simp [radialTable, coeff_sum, monomial]

/-- The radial table has no sines in `θ`. -/
theorem radialTable_coeff_sin_θ (a : Fin M → Fin L → R) (i : Fin 2) (k : Fin (2 * M + 3 + 1))
    (l : Fin (2 * L + 1)) : (radialTable a).coeff i 1 k l = 0 := by
  simp [radialTable, coeff_sum, monomial]

/-- The polar table has no cosines in `β`. -/
theorem polarTable_coeff_cos_β (a : Fin (M + 1) → Fin L → R) (j : Fin 2)
    (k : Fin (2 * M + 3 + 1)) (l : Fin (2 * L + 1)) : (polarTable a).coeff 0 j k l = 0 := by
  simp [polarTable, coeff_sum, monomial]

/-- The polar table has no cosines in `θ`. -/
theorem polarTable_coeff_cos_θ (a : Fin (M + 1) → Fin L → R) (i : Fin 2)
    (k : Fin (2 * M + 3 + 1)) (l : Fin (2 * L + 1)) : (polarTable a).coeff i 0 k l = 0 := by
  simp [polarTable, coeff_sum, monomial]

/-- The swirl table has no cosines in `β`. -/
theorem swirlTable_coeff_cos_β (a : Fin M → Fin L → R) (j : Fin 2) (k : Fin (2 * M + 3 + 1))
    (l : Fin (2 * L + 1)) : (swirlTable a).coeff 0 j k l = 0 := by
  simp [swirlTable, coeff_sum, monomial]

/-- The swirl table has no cosines in `θ`. -/
theorem swirlTable_coeff_cos_θ (a : Fin M → Fin L → R) (i : Fin 2) (k : Fin (2 * M + 3 + 1))
    (l : Fin (2 * L + 1)) : (swirlTable a).coeff i 0 k l = 0 := by
  simp [swirlTable, coeff_sum, monomial]

/-- The radial table has no coefficient at a mode `(i, k)` in `β` with `i + k` even: its modes
are `sin((2m+2)β)`, with `i = 1` and `k` even. So it is divisible by `cos β`. The proof is that
of `FiniteRank.OddCoefficients.pressureTrig_coeff_of_even`, which has the same family. -/
theorem radialTable_coeff_of_even (a : Fin M → Fin L → R) (i j : Fin 2)
    (k : Fin (2 * M + 3 + 1)) (l : Fin (2 * L + 1)) (h : Even (i.val + k.val)) :
    (radialTable a).coeff i j k l = 0 := by
  simp only [radialTable, coeff_sum, monomial]
  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun _ _ ↦
    ite_eq_right fun hc ↦ ?_
  refine absurd h ?_
  rw [hc.1, hc.2.2.1]
  simp only [Fin.isValue, Fin.val_one, Nat.not_even_iff_odd]
  exact ⟨m + 1, by omega⟩

/-- The polar table has no coefficient at a mode `(i, k)` in `β` with `i + k` even. -/
theorem polarTable_coeff_of_even (a : Fin (M + 1) → Fin L → R) (i j : Fin 2)
    (k : Fin (2 * M + 3 + 1)) (l : Fin (2 * L + 1)) (h : Even (i.val + k.val)) :
    (polarTable a).coeff i j k l = 0 := by
  simp only [polarTable, coeff_sum, monomial]
  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun _ _ ↦
    ite_eq_right fun hc ↦ ?_
  refine absurd h ?_
  rw [hc.1, hc.2.2.1]
  simp only [Fin.isValue, Fin.val_one, Nat.not_even_iff_odd]
  exact ⟨m + 1, by omega⟩

/-- The swirl table has no coefficient at a mode `(i, k)` in `β` with `i + k` even. -/
theorem swirlTable_coeff_of_even (a : Fin M → Fin L → R) (i j : Fin 2)
    (k : Fin (2 * M + 3 + 1)) (l : Fin (2 * L + 1)) (h : Even (i.val + k.val)) :
    (swirlTable a).coeff i j k l = 0 := by
  simp only [swirlTable, coeff_sum, monomial]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun hc ↦ ?_
  refine absurd h ?_
  rw [hc.1, hc.2.2.1]
  simp only [Fin.isValue, Fin.val_one, Nat.not_even_iff_odd]
  exact ⟨m + 1, by omega⟩

end Tables

/-! ### Values -/

/-- The radial table of a real array has the value
`∑_l (∑_m a m l sin((2m+2)β)) · P_{2l+1}(cos θ)`. The proof evaluates the monomials, as
`CandidateCoefficients.eval_radialTrig` of the profile does. -/
theorem eval_radialTable (a : Fin M → Fin L → ℝ) (β θ : ℝ) :
    (radialTable a).eval β θ =
      ∑ l : Fin L, (∑ m : Fin M, a m l * evenSineMode m β) * scalarAngularBasis L l θ := by
  simp only [radialTable, eval_sum, eval_monomial, scalarAngularBasis, evenSineMode,
    Finset.sum_mul_sum, trigMode_one, trigMode_zero, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- The polar table of a real array has the value
`∑_l (∑_m a m l sin((2m+2)β)) · (-d/dθ P_{2l+1}(cos θ))`. -/
theorem eval_polarTable (a : Fin (M + 1) → Fin L → ℝ) (β θ : ℝ) :
    (polarTable a).eval β θ =
      ∑ l : Fin L, (∑ m : Fin (M + 1), a m l * evenSineMode m β) * polarAngularBasis L l θ := by
  simp only [polarTable, eval_sum, eval_monomial, polarAngularBasis, evenSineMode,
    Finset.sum_mul_sum, trigMode_one, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- The swirl table of a real array has the value `∑_{m, l} a m l sin((2m+2)β) sin((2l+2)θ)`. -/
theorem eval_swirlTable (a : Fin M → Fin L → ℝ) (β θ : ℝ) :
    (swirlTable a).eval β θ =
      ∑ m : Fin M, ∑ l : Fin L, a m l * evenSineMode m β * evenSineMode l θ := by
  simp only [swirlTable, eval_sum, eval_monomial, evenSineMode, trigMode_one,
    Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  push_cast
  ring

/-! ### Parities, read off the modes -/

variable (a : Fin M → Fin L → ℝ) (a' : Fin (M + 1) → Fin L → ℝ)

/-- The radial table is odd in `β` about `0`. -/
theorem radialTable_isOddAtβ_zero : (radialTable a).IsOddAtβ 0 :=
  IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦
    isOddAtβ_zero_monomial _ rfl

/-- The radial table is odd in `β` about `π/2`. -/
theorem radialTable_isOddAtβ_pi_div_two : (radialTable a).IsOddAtβ (Real.pi / 2) :=
  IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦
    isOddAtβ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp; omega))

/-- The radial table is even in `θ` about `0`. -/
theorem radialTable_isEvenAtθ_zero : (radialTable a).IsEvenAtθ 0 :=
  IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦
    isEvenAtθ_zero_monomial _ rfl

/-- The radial table is odd in `θ` about `π/2`. -/
theorem radialTable_isOddAtθ_pi_div_two : (radialTable a).IsOddAtθ (Real.pi / 2) :=
  IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦
    isOddAtθ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp))

/-- The polar table is odd in `β` about `0`. -/
theorem polarTable_isOddAtβ_zero : (polarTable a').IsOddAtβ 0 :=
  IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦
    isOddAtβ_zero_monomial _ rfl

/-- The polar table is odd in `β` about `π/2`. -/
theorem polarTable_isOddAtβ_pi_div_two : (polarTable a').IsOddAtβ (Real.pi / 2) :=
  IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦
    isOddAtβ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp; omega))

/-- The polar table is odd in `θ` about `0`. -/
theorem polarTable_isOddAtθ_zero : (polarTable a').IsOddAtθ 0 :=
  IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦
    isOddAtθ_zero_monomial _ rfl

/-- The polar table is even in `θ` about `π/2`. -/
theorem polarTable_isEvenAtθ_pi_div_two : (polarTable a').IsEvenAtθ (Real.pi / 2) :=
  IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦
    isEvenAtθ_pi_div_two_monomial _ (Nat.even_iff.mpr (by simp; omega))

/-- The swirl table is odd in `β` about `0`. -/
theorem swirlTable_isOddAtβ_zero : (swirlTable a).IsOddAtβ 0 :=
  IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦ isOddAtβ_zero_monomial _ rfl

/-- The swirl table is odd in `β` about `π/2`. -/
theorem swirlTable_isOddAtβ_pi_div_two : (swirlTable a).IsOddAtβ (Real.pi / 2) :=
  IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦
    isOddAtβ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp; omega))

/-- The swirl table is odd in `θ` about `0`. -/
theorem swirlTable_isOddAtθ_zero : (swirlTable a).IsOddAtθ 0 :=
  IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦ isOddAtθ_zero_monomial _ rfl

/-- The swirl table is odd in `θ` about `π/2`. -/
theorem swirlTable_isOddAtθ_pi_div_two : (swirlTable a).IsOddAtθ (Real.pi / 2) :=
  IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦
    isOddAtθ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp; omega))

end SineTrig

open SineTrig

namespace CandidateCoefficients

variable (B : CandidateCoefficients M L)

/-! ### The later columns of a stored field -/

/-- The radial array with its first column set to zero. -/
def laterRadial (m : Fin M) (l : Fin L) : ℝ := if l.val = 0 then 0 else B.radial m l

/-- The overwritten polar array with its first column set to zero. -/
def laterPolar (m : Fin (M + 1)) (l : Fin L) : ℝ :=
  if l.val = 0 then 0 else B.overwrittenPolar m l

/-- The tables of the columns `l ≥ 1` of the radial and polar velocity and of the swirl, in
frame order. -/
def laterVelocityTrig : Fin 3 → TrigPoly2 (2 * M + 3) (2 * L) ℝ :=
  ![radialTable B.laterRadial, polarTable B.laterPolar, swirlTable B.swirl]

/-- The radial table of the later columns has the value
`∑_{l ≥ 1} (radial column l at β) · P_{2l+1}(cos θ)`: the radial component of the stored field
without its first column. -/
theorem eval_laterVelocityTrig_zero (β θ : ℝ) :
    (B.laterVelocityTrig 0).eval β θ = ∑ l : Fin L, if l.val = 0 then 0 else
      radialEvaluation M l β (fun m ↦ B.radial m l) * scalarAngularBasis L l θ := by
  rw [laterVelocityTrig, Matrix.cons_val_zero, eval_radialTable]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : l.val = 0
  · simp [laterRadial, hl]
  · simp [laterRadial, hl, radialEvaluation, radialMode]

/-- The polar table of the later columns has the value
`∑_{l ≥ 1} (overwritten polar column l at β) · (-d/dθ P_{2l+1}(cos θ))`. -/
theorem eval_laterVelocityTrig_one (β θ : ℝ) :
    (B.laterVelocityTrig 1).eval β θ = ∑ l : Fin L, if l.val = 0 then 0 else
      radialEvaluation (M + 1) l β (fun m ↦ B.overwrittenPolar m l) * polarAngularBasis L l θ := by
  rw [laterVelocityTrig, Matrix.cons_val_one, Matrix.cons_val_zero, eval_polarTable]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : l.val = 0
  · simp [laterPolar, hl]
  · simp [laterPolar, hl, radialEvaluation, radialMode]

/-- The swirl table has the value of the swirl component of the stored field. -/
theorem eval_laterVelocityTrig_two (β θ : ℝ) :
    (B.laterVelocityTrig 2).eval β θ = B.swirlComponent β θ := by
  rw [laterVelocityTrig]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [eval_swirlTable, swirlComponent]

/-- The tables of the later columns have sines only in `β`, no sines in `θ` in the radial table
and no cosines in `θ` in the polar and swirl tables: the class of the operator tables of the
profile layout. -/
theorem laterVelocityTrig_supported : Supported B.laterVelocityTrig where
  coeff_cos_β c j k l := by
    fin_cases c
    exacts [radialTable_coeff_cos_β _ j k l, polarTable_coeff_cos_β _ j k l,
      swirlTable_coeff_cos_β _ j k l]
  radial_coeff_sin_θ := radialTable_coeff_sin_θ _
  polar_coeff_cos_θ := polarTable_coeff_cos_θ _
  swirl_coeff_cos_θ := swirlTable_coeff_cos_θ _

/-- The tables of the later columns have no cosine of even and no sine of odd frequency in `β`,
so they are divisible by `cos β`. This is the hypothesis `hodd` of
`Exact.Numerics.weighted_eigen_residual_frequency_of_coeff`. -/
theorem laterVelocityTrig_coeff_of_even (c : Fin 3) (i j : Fin 2) (k : Fin (2 * M + 3 + 1))
    (l : Fin (2 * L + 1)) (h : Even (i.val + k.val)) :
    (B.laterVelocityTrig c).coeff i j k l = 0 := by
  fin_cases c
  exacts [radialTable_coeff_of_even _ i j k l h, polarTable_coeff_of_even _ i j k l h,
    swirlTable_coeff_of_even _ i j k l h]

/-- Every table of the later columns is odd in `β` about `0`. -/
theorem laterVelocityTrig_parityAtβ_zero (k : Fin 3) :
    ParityAtβ 0 false (B.laterVelocityTrig k) := by
  fin_cases k
  · exact parityAtβ_false_iff.mpr (radialTable_isOddAtβ_zero _)
  · exact parityAtβ_false_iff.mpr (polarTable_isOddAtβ_zero _)
  · exact parityAtβ_false_iff.mpr (swirlTable_isOddAtβ_zero _)

/-- Every table of the later columns is odd in `β` about `π/2`. -/
theorem laterVelocityTrig_parityAtβ_pi_div_two (k : Fin 3) :
    ParityAtβ (Real.pi / 2) false (B.laterVelocityTrig k) := by
  fin_cases k
  · exact parityAtβ_false_iff.mpr (radialTable_isOddAtβ_pi_div_two _)
  · exact parityAtβ_false_iff.mpr (polarTable_isOddAtβ_pi_div_two _)
  · exact parityAtβ_false_iff.mpr (swirlTable_isOddAtβ_pi_div_two _)

/-- In `θ` about `0` the radial table is even and the polar and swirl tables are odd, as for
every odd axisymmetric velocity. -/
theorem laterVelocityTrig_parityAtθ_zero (k : Fin 3) :
    ParityAtθ 0 (![true, false, false] k) (B.laterVelocityTrig k) := by
  fin_cases k
  · exact parityAtθ_true_iff.mpr (radialTable_isEvenAtθ_zero _)
  · exact parityAtθ_false_iff.mpr (polarTable_isOddAtθ_zero _)
  · exact parityAtθ_false_iff.mpr (swirlTable_isOddAtθ_zero _)

/-- In `θ` about `π/2` the radial and swirl tables are odd and the polar table is even. -/
theorem laterVelocityTrig_parityAtθ_pi_div_two (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (![false, true, false] k) (B.laterVelocityTrig k) := by
  fin_cases k
  · exact parityAtθ_false_iff.mpr (radialTable_isOddAtθ_pi_div_two _)
  · exact parityAtθ_true_iff.mpr (polarTable_isEvenAtθ_pi_div_two _)
  · exact parityAtθ_false_iff.mpr (swirlTable_isOddAtθ_pi_div_two _)

end CandidateCoefficients

end NavierStokes.SpectralProfile.Eigenpair
