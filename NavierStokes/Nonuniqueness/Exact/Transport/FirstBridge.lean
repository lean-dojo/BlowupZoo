/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.NovemberPrograms
public import NavierStokes.Nonuniqueness.Exact.Transport.RowSpec
public import NavierStokes.Nonuniqueness.Exact.Transport.TableValues
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FirstScalars
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.TrigTable1212
public import NavierStokes.Nonuniqueness.Exact.Candidates.Eigenpair
public import NavierStokes.Nonuniqueness.Ball.QGram.QRowsSound
public import NavierStokes.Nonuniqueness.Ball.QGram.FieldRowsError
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Column 0 of an odd field from the six numbers of the row program

## Motivation

Column 0 of the eigenfunction has one angular mode, so the row program of the forcing fields of
(4.57) of arXiv:2509.25116v3 (p. 40) does not run it through the two stages: its cosine parts
are rows with one or two nonzero slots, built from six rounded first stages (`forcingFirst`).
How far are the ten transported values of the tables of column 0 from the cosine series of
these parts, at every `θ`?

## The idea

The tables of column 0 are `f(β) cos θ`, `g(β) sin θ` and `0`, with `f = ∑ aₘ cos ((2m+1) β)`
and `g = ∑ bₘ cos ((2m+1) β)`. So the ten values are `f cos θ`, `g sin θ`, `0`, `f' cos θ`,
`g' sin θ`, `0`, `-f sin θ`, `g cos θ`, `0`, `0`. A row with the number `x` at the slots
`T ± 1` is the series `2 x cos θ`, and a row with `x` at the slot `T` is the constant `x`. So
the error of a value is the error of one of the four numbers `f`, `g`, `f'`, `g'` against the
program's number, times `|cos θ|` or `|sin θ|`. The program's numbers are first stages on rows
of one slot, which do not round, divided by `2¹²⁶` or `2¹²⁷` and rounded to the grid `2⁻⁵⁶`:
half a unit of error. The first stages are compared with `f`, `g`, `f'`, `g'` by the lemma of
the certificate of the eigenpair on column 0 (`abs_firstColumnSum_sub_firstScalars_le`).

## Main results

* `laurentCos_single`, `laurentCos_pair` (all windows): the series of a row with one slot and
  of a row with the two slots `T ± 1`.
* `firstTransportedValues_eq` (all odd fields, every point): the ten values of column 0.
* `abs_firstTransportedValue_sub_le_of_near` (all odd fields, all windows, all six integers
  near the four numbers): the ten values against the series of `firstPartVals`.
* `November.firstValsOf`, `November.abs_firstTransportedValue_sub_firstVals_le` (all odd fields
  with 300 radial modes, all meshes with sound words, all rows of one slot that fit): the same
  for the six rounded first stages of the program.
* `November.abs_firstValsOf_le` (all meshes with sound words, all rows that fit): the size of
  the entries of these parts from the norms of the rows.
* `November.forcingFirstVals`, `November.forcingFirst_isPack`,
  `November.abs_firstTransportedValue_sub_le`, `November.abs_forcingFirstVals_le` (one example,
  the November data): the parts `forcingFirst a` and the raw eigenfunction, from the sizes of
  the stored rows, their norms and their distance to the field.

## Relations

`firstColumnSum`, `eval_firstVelocityTrig_zero` and its nine companions
(`ExactCert/EigenResidual/ExactVars.lean`), `FirstRows`, `firstData`, `firstStageValue`,
`abs_firstColumnSum_sub_firstScalars_le` (`ExactCert/EigenResidual/FirstScalars.lean`),
`abs_wordModes_sub_le` (`Profile/FiniteRank/FactorNodes.lean`), `sinFactor`
(`Profile/FiniteRank/Laurent/Bridge.lean`), `laurentCos_congr` (`Laurent/Product.lean`), level
8's `Ball.abs_zShift_sub_le` (`Ball/QGram/QRowsSound.lean`), `Ball.abs_zShift_div_sub_le`
(`Ball/QGram/FieldRowsError.lean`) and PDEAtlas' `laurentCos_cosLaurent` are used as they are.
`firstPartVals`, `firstParts_isPack` are `Exact/Transport/RowSpec.lean`,
`tableTransportedValues` is `Exact/Transport/TableValues.lean`, `firstStageZ`, `forcingFirst`
are `Exact/Transport/NovemberPrograms.lean`. The later columns are
`Exact/Transport/OddBridge.lean`.

## What stays open

For the stored November rows the sizes `FirstRows`, the norms of the rows and the distance `εd`
of column 0 of the raw eigenfunction from the rows are hypotheses of the last two theorems.
The sizes and the norms are kernel checks in `ExactCert/ForcingGram/EigenSizes.lean`, and the
error is evaluated in `ExactCert/ForcingGram/EigenParts.lean`; the distance is at most `2⁻¹⁰⁰`
by `November.eigenRowsNear` (`ExactCert/ForcingGram/EigenNear.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open NavierStokes.Nonuniqueness.FiniteRank.Laurent.LaurentKernel (sinFactor)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (firstColumnSum eval_firstVelocityTrig_zero
  eval_firstVelocityTrig_one eval_firstVelocityTrig_two eval_dβ_firstVelocityTrig_zero
  eval_dβ_firstVelocityTrig_one eval_dβ_firstVelocityTrig_two eval_dθ_firstVelocityTrig_zero
  eval_dθ_firstVelocityTrig_one eval_dθ_firstVelocityTrig_two
  eval_swirlDivSinθ_firstVelocityTrig)

/-! ### Rows with one or two slots -/

/-- The cosine series of a row with the one entry `x` at the centre of the window is the
constant `x`. -/
theorem laurentCos_single (T : ℕ) (x θ : ℝ) :
    laurentCos T (fun i ↦ if i = T then x else 0) θ = x := by
  have h := laurentCos_cosLaurent (T := T) (f := 0) (Nat.zero_le T) x θ
  rw [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h
  exact (laurentCos_congr (fun i _ ↦ by simp [cosLaurent]) θ).trans h

/-- The cosine series of a row with the entry `x` at the two slots `T ± 1` is `2 x cos θ`, on
every window `T ≥ 1`. -/
theorem laurentCos_pair {T : ℕ} (hT : 1 ≤ T) (x θ : ℝ) :
    laurentCos T (fun i ↦ if i = T - 1 ∨ i = T + 1 then x else 0) θ = 2 * x * Real.cos θ := by
  have h := laurentCos_cosLaurent (T := T) (f := 1) hT (2 * x) θ
  rw [Nat.cast_one, one_mul] at h
  refine (laurentCos_congr (fun i _ ↦ ?_) θ).trans h
  unfold cosLaurent
  rw [ite_eq_right (show ¬ ((1 : ℕ) = 0) by norm_num)]
  by_cases hi : i = T - 1 ∨ i = T + 1
  · rw [ite_eq_left hi, ite_eq_left (show i = T + 1 ∨ i + 1 = T by omega)]
    ring
  · rw [ite_eq_right hi, ite_eq_right (show ¬ (i = T + 1 ∨ i + 1 = T) by omega)]

/-- The series of an integer row with one entry at the centre, on the grid `2^-p`. -/
theorem laurentCos_intSingle (T p : ℕ) (x : ℤ) (θ : ℝ) :
    laurentCos T (fun i ↦ ((if i = T then x else 0 : ℤ) : ℝ) / 2 ^ p) θ = (x : ℝ) / 2 ^ p :=
  (laurentCos_congr (fun i _ ↦ by by_cases h : i = T <;> simp [h]) θ).trans
    (laurentCos_single T _ θ)

/-- The series of an integer row with one entry at the two slots `T ± 1`, on the grid
`2^-p`. -/
theorem laurentCos_intPair {T : ℕ} (hT : 1 ≤ T) (p : ℕ) (x : ℤ) (θ : ℝ) :
    laurentCos T (fun i ↦ ((if i = T - 1 ∨ i = T + 1 then x else 0 : ℤ) : ℝ) / 2 ^ p) θ =
      2 * ((x : ℝ) / 2 ^ p) * Real.cos θ :=
  (laurentCos_congr (fun i _ ↦ by by_cases h : i = T - 1 ∨ i = T + 1 <;> simp [h]) θ).trans
    (laurentCos_pair hT _ θ)

/-! ### The ten values of column 0 -/

variable {M L : ℕ} (B : SpectralProfile.Eigenpair.CandidateCoefficients M L)

/-- **The ten transported values of column 0 of an odd field**, at every point: with
`f = ∑ aₘ cos ((2m+1) β)` and `g = ∑ bₘ cos ((2m+1) β)` (column 0 of the radial and of the
overwritten polar array) they are `f cos θ`, `g sin θ`, `0`, `f' cos θ`, `g' sin θ`, `0`,
`-f sin θ`, `g cos θ`, `0`, `0`. -/
theorem firstTransportedValues_eq (β θ : ℝ) :
    tableTransportedValues B.firstColumn.velocityTrig β θ =
      ![firstColumnSum B.radial cosMode β * Real.cos θ,
        firstColumnSum B.overwrittenPolar cosMode β * Real.sin θ, 0,
        firstColumnSum B.radial cosModeDeriv β * Real.cos θ,
        firstColumnSum B.overwrittenPolar cosModeDeriv β * Real.sin θ, 0,
        firstColumnSum B.radial cosMode β * -Real.sin θ,
        firstColumnSum B.overwrittenPolar cosMode β * Real.cos θ, 0, 0] := by
  unfold tableTransportedValues
  rw [eval_firstVelocityTrig_zero, eval_firstVelocityTrig_one, eval_firstVelocityTrig_two,
    eval_dβ_firstVelocityTrig_zero, eval_dβ_firstVelocityTrig_one,
    eval_dβ_firstVelocityTrig_two, eval_dθ_firstVelocityTrig_zero,
    eval_dθ_firstVelocityTrig_one, eval_dθ_firstVelocityTrig_two,
    eval_swirlDivSinθ_firstVelocityTrig]

/-- The error of the transported value `v` of column 0 from the errors `δf`, `δg`, `δf'`, `δg'`
of its four numbers: the values `2`, `5`, `8`, `9` are zero on both sides. -/
def firstPartErrorOf (δf δg δf' δg' : ℝ) (v : ℕ) : ℝ :=
  match v with
  | 0 => δf
  | 1 => δg
  | 3 => δf'
  | 4 => δg'
  | 6 => δf
  | 7 => δg
  | _ => 0

/-- **The transported values of column 0 from six integers near its four numbers.** For an odd
field, a point `(β, θ)`, a window `T ≥ 1` and six integers on the grid `2^-p`: if `f` is
within `δf` of `2 fh / 2^p` and of `f₁ / 2^p`, `g` within `δg` of `2 gh / 2^p` and of
`g₁ / 2^p`, `f'` within `δf'` of `2 dfh / 2^p` and `g'` within `δg'` of `dg / 2^p`, then each
of the ten transported values of the tables of column 0 is within `firstPartErrorOf` of
`sin^σ θ` times the cosine series of the part `v` of `firstPartVals T fh f₁ gh g₁ dfh dg`. -/
theorem abs_firstTransportedValue_sub_le_of_near {T : ℕ} (hT : 1 ≤ T) (p : ℕ)
    {fh f₁ gh g₁ dfh dg : ℤ} {δf δg δf' δg' : ℝ} (β θ : ℝ)
    (hfh : |firstColumnSum B.radial cosMode β - 2 * ((fh : ℝ) / 2 ^ p)| ≤ δf)
    (hf : |firstColumnSum B.radial cosMode β - (f₁ : ℝ) / 2 ^ p| ≤ δf)
    (hgh : |firstColumnSum B.overwrittenPolar cosMode β - 2 * ((gh : ℝ) / 2 ^ p)| ≤ δg)
    (hg : |firstColumnSum B.overwrittenPolar cosMode β - (g₁ : ℝ) / 2 ^ p| ≤ δg)
    (hdfh : |firstColumnSum B.radial cosModeDeriv β - 2 * ((dfh : ℝ) / 2 ^ p)| ≤ δf')
    (hdg : |firstColumnSum B.overwrittenPolar cosModeDeriv β - (dg : ℝ) / 2 ^ p| ≤ δg')
    (v : Fin 10) :
    |tableTransportedValues B.firstColumn.velocityTrig β θ v -
        sinFactor v θ * laurentCos T
          (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg v i : ℝ) / 2 ^ p) θ| ≤
      firstPartErrorOf δf δg δf' δg' v := by
  have hzero : ∀ v' : ℕ, (∀ i, firstPartVals T fh f₁ gh g₁ dfh dg v' i = 0) →
      laurentCos T (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg v' i : ℝ) / 2 ^ p) θ = 0 := by
    intro v' h
    simp [laurentCos, h]
  have hcos : ∀ {F δ : ℝ} {x : ℤ}, |F - 2 * ((x : ℝ) / 2 ^ p)| ≤ δ →
      |F * Real.cos θ - 1 * (2 * ((x : ℝ) / 2 ^ p) * Real.cos θ)| ≤ δ := by
    intro F δ x h
    rw [one_mul, ← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)).trans h
  have hsin : ∀ {F δ : ℝ} {x : ℤ}, |F - (x : ℝ) / 2 ^ p| ≤ δ →
      |F * Real.sin θ - Real.sin θ * ((x : ℝ) / 2 ^ p)| ≤ δ := by
    intro F δ x h
    rw [show F * Real.sin θ - Real.sin θ * ((x : ℝ) / 2 ^ p) =
      (F - (x : ℝ) / 2 ^ p) * Real.sin θ by ring, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ)).trans h
  have hs1 : ∀ w : ℕ, w = 0 ∨ w = 3 ∨ w = 7 ∨ w = 8 ∨ w = 9 → sinFactor w θ = 1 := by
    intro w hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [sinFactor]
  have hss : ∀ w : ℕ, w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5 ∨ w = 6 → sinFactor w θ = Real.sin θ := by
    intro w hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [sinFactor]
  rw [firstTransportedValues_eq]
  fin_cases v
  · change |firstColumnSum B.radial cosMode β * Real.cos θ - sinFactor 0 θ * laurentCos T
      (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 0 i : ℝ) / 2 ^ p) θ| ≤ δf
    rw [hs1 0 (Or.inl rfl), show laurentCos T
      (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 0 i : ℝ) / 2 ^ p) θ =
        2 * ((fh : ℝ) / 2 ^ p) * Real.cos θ from laurentCos_intPair hT p fh θ]
    exact hcos hfh
  · change |firstColumnSum B.overwrittenPolar cosMode β * Real.sin θ - sinFactor 1 θ *
      laurentCos T (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 1 i : ℝ) / 2 ^ p) θ| ≤ δg
    rw [hss 1 (Or.inl rfl), show laurentCos T
      (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 1 i : ℝ) / 2 ^ p) θ =
        (g₁ : ℝ) / 2 ^ p from laurentCos_intSingle T p g₁ θ]
    exact hsin hg
  · change |(0 : ℝ) - sinFactor 2 θ * laurentCos T
      (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 2 i : ℝ) / 2 ^ p) θ| ≤ 0
    rw [hzero 2 (fun _ ↦ rfl), mul_zero, sub_zero]
    exact abs_zero.le
  · change |firstColumnSum B.radial cosModeDeriv β * Real.cos θ - sinFactor 3 θ * laurentCos T
      (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 3 i : ℝ) / 2 ^ p) θ| ≤ δf'
    rw [hs1 3 (Or.inr (Or.inl rfl)), show laurentCos T
      (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 3 i : ℝ) / 2 ^ p) θ =
        2 * ((dfh : ℝ) / 2 ^ p) * Real.cos θ from laurentCos_intPair hT p dfh θ]
    exact hcos hdfh
  · change |firstColumnSum B.overwrittenPolar cosModeDeriv β * Real.sin θ - sinFactor 4 θ *
      laurentCos T (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 4 i : ℝ) / 2 ^ p) θ| ≤ δg'
    rw [hss 4 (Or.inr (Or.inr (Or.inl rfl))), show laurentCos T
      (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 4 i : ℝ) / 2 ^ p) θ =
        (dg : ℝ) / 2 ^ p from laurentCos_intSingle T p dg θ]
    exact hsin hdg
  · change |(0 : ℝ) - sinFactor 5 θ * laurentCos T
      (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 5 i : ℝ) / 2 ^ p) θ| ≤ 0
    rw [hzero 5 (fun _ ↦ rfl), mul_zero, sub_zero]
    exact abs_zero.le
  · change |firstColumnSum B.radial cosMode β * -Real.sin θ - sinFactor 6 θ * laurentCos T
      (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 6 i : ℝ) / 2 ^ p) θ| ≤ δf
    rw [hss 6 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), show laurentCos T
      (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 6 i : ℝ) / 2 ^ p) θ =
        ((-f₁ : ℤ) : ℝ) / 2 ^ p from laurentCos_intSingle T p (-f₁) θ, Int.cast_neg,
      show firstColumnSum B.radial cosMode β * -Real.sin θ -
          Real.sin θ * (-(f₁ : ℝ) / 2 ^ p) =
        -((firstColumnSum B.radial cosMode β - (f₁ : ℝ) / 2 ^ p) * Real.sin θ) by ring,
      abs_neg, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ)).trans hf
  · change |firstColumnSum B.overwrittenPolar cosMode β * Real.cos θ - sinFactor 7 θ *
      laurentCos T (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 7 i : ℝ) / 2 ^ p) θ| ≤ δg
    rw [hs1 7 (Or.inr (Or.inr (Or.inl rfl))), show laurentCos T
      (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 7 i : ℝ) / 2 ^ p) θ =
        2 * ((gh : ℝ) / 2 ^ p) * Real.cos θ from laurentCos_intPair hT p gh θ]
    exact hcos hgh
  · change |(0 : ℝ) - sinFactor 8 θ * laurentCos T
      (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 8 i : ℝ) / 2 ^ p) θ| ≤ 0
    rw [hzero 8 (fun _ ↦ rfl), mul_zero, sub_zero]
    exact abs_zero.le
  · change |(0 : ℝ) - sinFactor 9 θ * laurentCos T
      (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 9 i : ℝ) / 2 ^ p) θ| ≤ 0
    rw [hzero 9 (fun _ ↦ rfl), mul_zero, sub_zero]
    exact abs_zero.le

/-- Every entry of the parts of a field with one angular mode is one of its six numbers, a
negative of one, or zero: if the six numbers are at most `C` in absolute value, so is every
entry. -/
theorem abs_firstPartVals_le {T : ℕ} {fh f₁ gh g₁ dfh dg C : ℤ} (hC : 0 ≤ C) (hfh : |fh| ≤ C)
    (hf : |f₁| ≤ C) (hgh : |gh| ≤ C) (hg : |g₁| ≤ C) (hdfh : |dfh| ≤ C) (hdg : |dg| ≤ C)
    (v i : ℕ) : |firstPartVals T fh f₁ gh g₁ dfh dg v i| ≤ C := by
  have h0 : |(0 : ℤ)| ≤ C := by
    rw [abs_zero]
    exact hC
  have hf' : |-f₁| ≤ C := by
    rw [abs_neg]
    exact hf
  unfold firstPartVals
  split <;> first | exact h0 | (split_ifs <;> assumption)

end NavierStokes.Nonuniqueness.FiniteRank.Laurent

namespace NavierStokes.Nonuniqueness.Exact.November

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.FiniteRank.Laurent
open NavierStokes.Nonuniqueness.FiniteRank.Laurent.LaurentKernel (sinFactor)
open NavierStokes.Nonuniqueness.Exact.EigenResidual
open NavierStokes.Nonuniqueness.Ball (abs_zShift_sub_le abs_zShift_div_sub_le)
open NavierStokes.SpectralProfile (betaModesOf betaWord)

/-- The stored modes of the certificate of the eigenpair are the word modes of level 8: the same
signed words of the mesh over `2^62`. -/
theorem betaModesOf_eq_wordModes (N lit a : ℕ) (i : Fin 2) (k : ℕ) :
    betaModesOf N lit a i k = wordModes N lit a i k := by
  unfold betaModesOf wordModes betaWord signedSlot
  rw [slotBias_succ 63]
  push_cast
  norm_num

/-- The stored modes of the node `a` of a mesh with sound words are within `2⁻⁶²` of the exact
modes at `β = a π / (2N)`. -/
theorem abs_betaModesOf_sub_trigModes_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (a : ℕ) (i : Fin 2) (k : ℕ) :
    |betaModesOf N lit a i k - trigModes ((a : ℝ) * Real.pi / (2 * N)) i k| ≤ 1 / 2 ^ 62 := by
  rw [betaModesOf_eq_wordModes, abs_sub_comm]
  exact abs_wordModes_sub_le hN hlit a i k

/-- The scaled value of a first stage of the odd layout with 300 radial modes is the integer
`firstStageZ` of the program over `2¹⁸²`. -/
theorem firstStageValue_eq_firstStageZ (n : ℕ) (coef rows : ℕ → ℕ) :
    firstStageValue n 300 coef rows = (firstStageZ n coef rows : ℝ) / 2 ^ 182 :=
  rfl

/-- The entries of the parts of column 0 of an odd field with 300 radial modes at the node `a`
of a mesh, on the window `T` and the grid `2⁻⁵⁶`: `firstPartVals` at the six rounded first
stages of the rows `a0Row` (radial) and `b0Row` (polar), in the order of `forcingFirst`. -/
def firstValsOf (T N lit : ℕ) (a0Row b0Row : ℕ → ℕ) (a : ℕ) : ℕ → ℕ → ℤ :=
  firstPartVals T
    (zShift 127 (firstStageZ 300 (betaCoefCosO N 300 lit a) a0Row))
    (zShift 126 (firstStageZ 300 (betaCoefCosO N 300 lit a) a0Row))
    (zShift 127 (firstStageZ 301 (betaCoefCosO N 300 lit a) b0Row))
    (zShift 126 (firstStageZ 301 (betaCoefCosO N 300 lit a) b0Row))
    (zShift 127 (firstStageZ 300 (betaCoefDSinNegO N 300 lit a) a0Row))
    (zShift 126 (firstStageZ 301 (betaCoefDSinNegO N 300 lit a) b0Row))

/-- The error of the transported value `v` of column 0 from the six rounded first stages: for
each of the four numbers, the distance `εd` of column 0 from the rows times the sum of the
weights of the modes, the norm of the rows times the error `2⁻⁶²` of a stored word, and one
unit of the grid `2⁻⁵⁶` for the rounding. -/
def firstErrorOf (εd νa₀ νa₁ νb₀ νb₁ : ℝ) (v : ℕ) : ℝ :=
  firstPartErrorOf
    (εd * ∑ _m ∈ range 300, (1 : ℝ) + νa₀ * (1 / 2 ^ 62) + 1 / 2 ^ 56)
    (εd * ∑ _m ∈ range (300 + 1), (1 : ℝ) + νb₀ * (1 / 2 ^ 62) + 1 / 2 ^ 56)
    (εd * ∑ m ∈ range 300, ((2 * m + 1 : ℕ) : ℝ) + νa₁ * (1 / 2 ^ 62) + 1 / 2 ^ 56)
    (εd * ∑ m ∈ range (300 + 1), ((2 * m + 1 : ℕ) : ℝ) + νb₁ * (1 / 2 ^ 62) + 1 / 2 ^ 56) v

/-- **The transported values of column 0 from the six rounded first stages of the program.**
For an odd field `B` with 300 radial modes, a mesh `N` with sound words, rows of one slot that
fit (`FirstRows`) and are within `εd` of column 0 of the radial and of the overwritten polar
array, with the norms `νa₀`, `νa₁`, `νb₀`, `νb₁` of the rows (weights `1` and `2m+1`): at every
node `a` and every `θ`, each transported value of the tables of column 0 is within
`firstErrorOf` of `sin^σ θ` times the cosine series of the part `v` of `firstValsOf` on the
grid `2⁻⁵⁶`, on every window `T ≥ 1`. -/
theorem abs_firstTransportedValue_sub_firstVals_le {L : ℕ}
    (B : SpectralProfile.Eigenpair.CandidateCoefficients 300 L) (hL : 0 < L) {N lit : ℕ}
    (hN : 0 < N) (hlit : WordsSound N lit) {a0Row b0Row : ℕ → ℕ} {D D' : ℕ}
    (hA : FirstRows 300 300 a0Row D) (hB : FirstRows (300 + 1) 300 b0Row D') (a : ℕ)
    {εd νa₀ νa₁ νb₀ νb₁ : ℝ}
    (hdataA : ∀ m : Fin 300, |B.radial m ⟨0, hL⟩ - firstData a0Row m| ≤ εd)
    (hdataB : ∀ m : Fin (300 + 1), |B.overwrittenPolar m ⟨0, hL⟩ - firstData b0Row m| ≤ εd)
    (hνa₀ : ∑ m ∈ range 300, |firstData a0Row m| ≤ νa₀)
    (hνa₁ : ∑ m ∈ range 300, |firstData a0Row m| * ((2 * m + 1 : ℕ) : ℝ) ≤ νa₁)
    (hνb₀ : ∑ m ∈ range (300 + 1), |firstData b0Row m| ≤ νb₀)
    (hνb₁ : ∑ m ∈ range (300 + 1), |firstData b0Row m| * ((2 * m + 1 : ℕ) : ℝ) ≤ νb₁)
    {T : ℕ} (hT : 1 ≤ T) (v : Fin 10) (θ : ℝ) :
    |tableTransportedValues B.firstColumn.velocityTrig ((a : ℝ) * Real.pi / (2 * N)) θ v -
        sinFactor v θ * laurentCos T
          (fun i ↦ (firstValsOf T N lit a0Row b0Row a v i : ℝ) / 2 ^ 56) θ| ≤
      firstErrorOf εd νa₀ νa₁ νb₀ νb₁ v := by
  have hmodes := abs_betaModesOf_sub_trigModes_le hN hlit a
  have hε : (0 : ℝ) ≤ 1 / 2 ^ 62 := by positivity
  obtain ⟨⟨hf, -⟩, ⟨hf', -⟩, -⟩ := abs_firstColumnSum_sub_firstScalars_le hL B.radial hA
    (Nat.le_succ 300) (by norm_num) a hmodes hdataA hνa₀ hνa₁ le_rfl hε
  obtain ⟨⟨hg, -⟩, ⟨hg', -⟩, -⟩ := abs_firstColumnSum_sub_firstScalars_le hL
    B.overwrittenPolar hB le_rfl (by norm_num) a hmodes hdataB hνb₀ hνb₁ le_rfl hε
  rw [firstStageValue_eq_firstStageZ] at hf hf' hg hg'
  have key1 : ∀ (F : ℝ) (Z : ℤ) {e : ℝ}, |F - (Z : ℝ) / 2 ^ 182| ≤ e →
      |F - (zShift 126 Z : ℝ) / 2 ^ 56| ≤ e + 1 / 2 ^ 56 := by
    intro F Z e h
    have h1 := abs_zShift_div_sub_le (g := 126) (by norm_num) 56 Z
    rw [abs_sub_comm] at h1
    have e1 : F - (zShift 126 Z : ℝ) / 2 ^ 56 = (F - (Z : ℝ) / 2 ^ 182) +
        ((Z : ℝ) / 2 ^ (126 + 56) - (zShift 126 Z : ℝ) / 2 ^ 56) := by ring
    rw [e1]
    have h2 : |(Z : ℝ) / 2 ^ (126 + 56) - (zShift 126 Z : ℝ) / 2 ^ 56| ≤ 1 / 2 ^ 56 :=
      h1.trans (by norm_num)
    exact (abs_add_le _ _).trans (add_le_add h h2)
  have key2 : ∀ (F : ℝ) (Z : ℤ) {e : ℝ}, |F - (Z : ℝ) / 2 ^ 182| ≤ e →
      |F - 2 * ((zShift 127 Z : ℝ) / 2 ^ 56)| ≤ e + 1 / 2 ^ 56 := by
    intro F Z e h
    have h1 := abs_zShift_div_sub_le (g := 127) (by norm_num) 56 Z
    rw [abs_sub_comm] at h1
    have e1 : F - 2 * ((zShift 127 Z : ℝ) / 2 ^ 56) = (F - (Z : ℝ) / 2 ^ 182) +
        2 * ((Z : ℝ) / 2 ^ (127 + 56) - (zShift 127 Z : ℝ) / 2 ^ 56) := by ring
    rw [e1]
    have h2 : |2 * ((Z : ℝ) / 2 ^ (127 + 56) - (zShift 127 Z : ℝ) / 2 ^ 56)| ≤
        1 / 2 ^ 56 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |(Z : ℝ) / 2 ^ (127 + 56) - (zShift 127 Z : ℝ) / 2 ^ 56| ≤
            2 * (1 / 2 ^ (56 + 1)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 1 / 2 ^ 56 := by norm_num
    exact (abs_add_le _ _).trans (add_le_add h h2)
  exact abs_firstTransportedValue_sub_le_of_near B hT 56 _ θ (key2 _ _ hf) (key1 _ _ hf)
    (key2 _ _ hg) (key1 _ _ hg) (key2 _ _ hf') (key1 _ _ hg') v

/-- **The size of the entries of the parts of column 0.** For a mesh with sound words and rows
of one slot that fit, with the norms `νa₀`, `νa₁`, `νb₀`, `νb₁` of the rows: if
`2⁵⁶ ν (1 + 2⁻⁶²) + 1/2 ≤ 2^c` for the four norms, every entry of `firstValsOf` is at most
`2^c` in absolute value, on every window and at every node. No field enters: a first stage is
at most the norm of its rows times `1 + 2⁻⁶²`. -/
theorem abs_firstValsOf_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    {a0Row b0Row : ℕ → ℕ} {D D' : ℕ} (hA : FirstRows 300 300 a0Row D)
    (hB : FirstRows (300 + 1) 300 b0Row D') (a : ℕ) {νa₀ νa₁ νb₀ νb₁ : ℝ}
    (hνa₀ : ∑ m ∈ range 300, |firstData a0Row m| ≤ νa₀)
    (hνa₁ : ∑ m ∈ range 300, |firstData a0Row m| * ((2 * m + 1 : ℕ) : ℝ) ≤ νa₁)
    (hνb₀ : ∑ m ∈ range (300 + 1), |firstData b0Row m| ≤ νb₀)
    (hνb₁ : ∑ m ∈ range (300 + 1), |firstData b0Row m| * ((2 * m + 1 : ℕ) : ℝ) ≤ νb₁)
    {c : ℕ} (hca₀ : 2 ^ 56 * (νa₀ * (1 + 1 / 2 ^ 62)) + 1 / 2 ≤ (2 : ℝ) ^ c)
    (hca₁ : 2 ^ 56 * (νa₁ * (1 + 1 / 2 ^ 62)) + 1 / 2 ≤ (2 : ℝ) ^ c)
    (hcb₀ : 2 ^ 56 * (νb₀ * (1 + 1 / 2 ^ 62)) + 1 / 2 ≤ (2 : ℝ) ^ c)
    (hcb₁ : 2 ^ 56 * (νb₁ * (1 + 1 / 2 ^ 62)) + 1 / 2 ≤ (2 : ℝ) ^ c) (T v i : ℕ) :
    |firstValsOf T N lit a0Row b0Row a v i| ≤ 2 ^ c := by
  have hmodes := abs_betaModesOf_sub_trigModes_le hN hlit a
  have hε : (0 : ℝ) ≤ 1 / 2 ^ 62 := by positivity
  -- The rows themselves as an array with one column: its distance to the rows is zero.
  obtain ⟨⟨-, sf⟩, ⟨-, sf'⟩, -⟩ := abs_firstColumnSum_sub_firstScalars_le (L := 1) Nat.one_pos
    (fun (m : Fin 300) (_ : Fin 1) ↦ firstData a0Row m) hA (Nat.le_succ 300) (by norm_num) a
    hmodes (εd := 0) (fun m ↦ by simp) hνa₀ hνa₁ le_rfl hε
  obtain ⟨⟨-, sg⟩, ⟨-, sg'⟩, -⟩ := abs_firstColumnSum_sub_firstScalars_le (L := 1) Nat.one_pos
    (fun (m : Fin (300 + 1)) (_ : Fin 1) ↦ firstData b0Row m) hB le_rfl (by norm_num) a
    hmodes (εd := 0) (fun m ↦ by simp) hνb₀ hνb₁ le_rfl hε
  rw [firstStageValue_eq_firstStageZ] at sf sf' sg sg'
  have size126 : ∀ (Z : ℤ) {ν : ℝ}, |(Z : ℝ) / 2 ^ 182| ≤ ν * (1 + 1 / 2 ^ 62) →
      2 ^ 56 * (ν * (1 + 1 / 2 ^ 62)) + 1 / 2 ≤ (2 : ℝ) ^ c → |zShift 126 Z| ≤ 2 ^ c := by
    intro Z ν h hc
    have h1 := abs_zShift_sub_le 126 (by norm_num) Z
    have e : (Z : ℝ) / 2 ^ 126 = 2 ^ 56 * ((Z : ℝ) / 2 ^ 182) := by ring
    have h3 : |(Z : ℝ) / 2 ^ 126| ≤ 2 ^ 56 * (ν * (1 + 1 / 2 ^ 62)) := by
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 56)]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    have h4 := abs_sub_abs_le_abs_sub ((zShift 126 Z : ℤ) : ℝ) ((Z : ℝ) / 2 ^ 126)
    have h2 : |((zShift 126 Z : ℤ) : ℝ)| ≤ (2 : ℝ) ^ c := by linarith
    exact_mod_cast h2
  have size127 : ∀ (Z : ℤ) {ν : ℝ}, |(Z : ℝ) / 2 ^ 182| ≤ ν * (1 + 1 / 2 ^ 62) →
      2 ^ 56 * (ν * (1 + 1 / 2 ^ 62)) + 1 / 2 ≤ (2 : ℝ) ^ c → |zShift 127 Z| ≤ 2 ^ c := by
    intro Z ν h hc
    have h1 := abs_zShift_sub_le 127 (by norm_num) Z
    have hx : 0 ≤ ν * (1 + 1 / 2 ^ 62) := (abs_nonneg _).trans h
    have e : (Z : ℝ) / 2 ^ 127 = 2 ^ 55 * ((Z : ℝ) / 2 ^ 182) := by ring
    have h3 : |(Z : ℝ) / 2 ^ 127| ≤ 2 ^ 56 * (ν * (1 + 1 / 2 ^ 62)) := by
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 55)]
      calc (2 : ℝ) ^ 55 * |(Z : ℝ) / 2 ^ 182| ≤ 2 ^ 55 * (ν * (1 + 1 / 2 ^ 62)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ ≤ 2 ^ 56 * (ν * (1 + 1 / 2 ^ 62)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hx
    have h4 := abs_sub_abs_le_abs_sub ((zShift 127 Z : ℤ) : ℝ) ((Z : ℝ) / 2 ^ 127)
    have h2 : |((zShift 127 Z : ℤ) : ℝ)| ≤ (2 : ℝ) ^ c := by linarith
    exact_mod_cast h2
  unfold firstValsOf
  exact abs_firstPartVals_le (by positivity) (size127 _ sf hca₀) (size126 _ sf hca₀)
    (size127 _ sg hcb₀) (size126 _ sg hcb₀) (size127 _ sf' hca₁) (size126 _ sg' hcb₁) v i

/-! ### The November data -/

/-- The entries of the parts `forcingFirst a` of column 0 of the raw eigenfunction at the node
`a` of the mesh `1212`, on the window `300` and the grid `2⁻⁵⁶`. -/
def forcingFirstVals (a : ℕ) : ℕ → ℕ → ℤ :=
  firstValsOf 300 1212 trigTableLiteral1212 eigenA0 eigenB0 a

/-- The parts `forcingFirst a` of the program are the packed rows of the entries
`forcingFirstVals a`. -/
theorem forcingFirst_isPack (a : ℕ) : (forcingFirst a).IsPack 160 (2 * 300 + 1)
    (forcingFirstVals a) :=
  firstParts_isPack 160 (by norm_num) _ _ _ _ _ _

/-- **P2 for the November data: column 0 of the raw eigenfunction against the parts
`forcingFirst a`**, at every node `a` of the mesh `1212` and every `θ`, from the sizes of the
stored rows `eigenA0`, `eigenB0`, their norms and their distance `εd` to column 0 of the raw
eigenfunction. The sizes and the norms are kernel checks (`ExactCert/ForcingGram/EigenSizes.lean`);
the distance is at most `2⁻¹⁰⁰` by `eigenRowsNear` (`ExactCert/ForcingGram/EigenNear.lean`). -/
theorem abs_firstTransportedValue_sub_le {D D' : ℕ} (hA : FirstRows 300 300 eigenA0 D)
    (hB : FirstRows (300 + 1) 300 eigenB0 D') {εd νa₀ νa₁ νb₀ νb₁ : ℝ}
    (hdataA : ∀ m : Fin 300,
      |rawEigenfunction.radial m ⟨0, by norm_num⟩ - firstData eigenA0 m| ≤ εd)
    (hdataB : ∀ m : Fin (300 + 1),
      |rawEigenfunction.overwrittenPolar m ⟨0, by norm_num⟩ - firstData eigenB0 m| ≤ εd)
    (hνa₀ : ∑ m ∈ range 300, |firstData eigenA0 m| ≤ νa₀)
    (hνa₁ : ∑ m ∈ range 300, |firstData eigenA0 m| * ((2 * m + 1 : ℕ) : ℝ) ≤ νa₁)
    (hνb₀ : ∑ m ∈ range (300 + 1), |firstData eigenB0 m| ≤ νb₀)
    (hνb₁ : ∑ m ∈ range (300 + 1), |firstData eigenB0 m| * ((2 * m + 1 : ℕ) : ℝ) ≤ νb₁)
    (a : ℕ) (v : Fin 10) (θ : ℝ) :
    |tableTransportedValues rawEigenfunction.firstColumn.velocityTrig
        ((a : ℝ) * Real.pi / (2 * 1212)) θ v -
      sinFactor v θ * laurentCos 300 (fun i ↦ (forcingFirstVals a v i : ℝ) / 2 ^ 56) θ| ≤
      firstErrorOf εd νa₀ νa₁ νb₀ νb₁ v := by
  have h := abs_firstTransportedValue_sub_firstVals_le rawEigenfunction (by norm_num)
    (N := 1212) (by norm_num) wordsSound_trigTableLiteral1212 hA hB a hdataA hdataB hνa₀ hνa₁
    hνb₀ hνb₁ (T := 300) (by norm_num) v θ
  rw [Nat.cast_ofNat] at h
  exact h

/-- **The entries of the parts `forcingFirst a` are at most `2^c`**, at every node of the mesh
`1212`, when the four norms of the stored rows `eigenA0`, `eigenB0` satisfy
`2⁵⁶ ν (1 + 2⁻⁶²) + 1/2 ≤ 2^c`; `c = 56` is the case of norms up to about `1`. The sizes
`FirstRows` and the norms are hypotheses. -/
theorem abs_forcingFirstVals_le {D D' : ℕ} (hA : FirstRows 300 300 eigenA0 D)
    (hB : FirstRows (300 + 1) 300 eigenB0 D') {νa₀ νa₁ νb₀ νb₁ : ℝ}
    (hνa₀ : ∑ m ∈ range 300, |firstData eigenA0 m| ≤ νa₀)
    (hνa₁ : ∑ m ∈ range 300, |firstData eigenA0 m| * ((2 * m + 1 : ℕ) : ℝ) ≤ νa₁)
    (hνb₀ : ∑ m ∈ range (300 + 1), |firstData eigenB0 m| ≤ νb₀)
    (hνb₁ : ∑ m ∈ range (300 + 1), |firstData eigenB0 m| * ((2 * m + 1 : ℕ) : ℝ) ≤ νb₁)
    {c : ℕ} (hca₀ : 2 ^ 56 * (νa₀ * (1 + 1 / 2 ^ 62)) + 1 / 2 ≤ (2 : ℝ) ^ c)
    (hca₁ : 2 ^ 56 * (νa₁ * (1 + 1 / 2 ^ 62)) + 1 / 2 ≤ (2 : ℝ) ^ c)
    (hcb₀ : 2 ^ 56 * (νb₀ * (1 + 1 / 2 ^ 62)) + 1 / 2 ≤ (2 : ℝ) ^ c)
    (hcb₁ : 2 ^ 56 * (νb₁ * (1 + 1 / 2 ^ 62)) + 1 / 2 ≤ (2 : ℝ) ^ c) (a v i : ℕ) :
    |forcingFirstVals a v i| ≤ 2 ^ c :=
  abs_firstValsOf_le (by norm_num) wordsSound_trigTableLiteral1212 hA hB a hνa₀ hνa₁ hνb₀ hνb₁
    hca₀ hca₁ hcb₀ hcb₁ 300 v i

end NavierStokes.Nonuniqueness.Exact.November
