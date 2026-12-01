/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RawForcing
public import NavierStokes.Nonuniqueness.Exact.Transport.RowSound

/-!
# The form and the trace of a row of the raw forcing fields from the entries of the program

## Motivation

`CandidateCoefficients.forcingRowForm` and `forcingRowTrace₀` are the form of a row `β` of the
raw forcing fields of even fields against a stored odd field, and the trace of the part of its
first column (`Exact/Transport/RawForcing.lean`). The soundness of the row program bounds
weighted node sums of squares of numbers `W` whose multiple `s W` is a bilinear expression of
transported values (`Exact/Transport/RowSound.lean`). Are the two the same sums?

## The idea

The form of a row is the node sum of the squares of the combinations of the values of the two
forcing tables `forcingTrig₀ + forcingTrig₁`, and `s` times the sum of the two values is the
bilinear expression of the transported values of the even field and of the sums of the
transported values of the two parts of the odd field (`mul_eval_forcing_add_eq`). The trace is
the node sum of the squares of the values of `forcingTrig₀` alone. So the two bounds of
`RowSound.lean` apply with these values. The parts of the whole odd field are the sums of the
parts of its two parts, and the values of parts are additive in the parts.

## Main results

All for a stored odd field `B`, even fields `F j`, a program and parts that satisfy
`ForcingRowSetup` and `ForcingRowParts` (scope: all).

* `partVec_add`, `abs_add_sub_partVec_add_le`, `laurentCos_intCast_add_div`: the values of the
  parts of a sum of two fields.
* `forcingRowForm_le_of_entries`: `B.forcingRowForm F 1 P β c ≤ κ cᵀ σ c + ε |c|²`.
* `forcingRowTrace₀_le_of_entries`: `B.forcingRowTrace₀ F P β ≤ κ σ_tr + ε_t`.

## Relations

`rowForm_le_of_entries`, `rowTrace_le_of_entries`, `ForcingRowSetup`, `ForcingRowParts`
(`Exact/Transport/RowSound.lean`); `mul_eval_forcing_eq`, `mul_eval_forcing_add_eq`
(`Exact/Transport/RowValues.lean`); `forcingRowForm`, `forcingRowTrace₀`, `forcingTrig₀`,
`forcingTrig₁` (`Exact/Transport/RawForcing.lean`). The conclusions are the hypotheses `hq`, `ht`
of `CandidateCoefficients.integral_norm_sq_sum_smul_rawForcing_le_of_rows`. The instance for the
November data is `ExactCert/ForcingGram/RowBound.lean`.

## What stays open

The hypotheses `ForcingRowParts` for a concrete program: the bridges of the two fields, the
guards and the conclusion of `forcingRowCheck_spec`. For the November data they are supplied in
`ExactCert/ForcingGram/RowFinal.lean`, the bridges of the eigenfunction under `EigenRowsNear`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis CAS.Numerics Finset

/-- The values of the parts of a sum of two fields are the sums of the values. -/
theorem partVec_add (s : ℝ) (a b : ℕ → ℝ) (v : Fin 10) :
    partVec s (fun w ↦ a w + b w) v = partVec s a v + partVec s b v := by
  fin_cases v <;> first | rfl | exact mul_add _ _ _

/-- **The transported values of a sum of two fields against the parts of the sum**: the two
errors add. -/
theorem abs_add_sub_partVec_add_le {s : ℝ} {y₀ y₁ : Fin 10 → ℝ} {a b : ℕ → ℝ} {δ₀ δ₁ : ℝ}
    (h₀ : ∀ v, |y₀ v - partVec s a v| ≤ δ₀) (h₁ : ∀ v, |y₁ v - partVec s b v| ≤ δ₁)
    (v : Fin 10) : |y₀ v + y₁ v - partVec s (fun w ↦ a w + b w) v| ≤ δ₀ + δ₁ := by
  have e : y₀ v + y₁ v - (partVec s a v + partVec s b v) =
      (y₀ v - partVec s a v) + (y₁ v - partVec s b v) := by ring
  rw [partVec_add, e]
  exact (abs_add_le _ _).trans (add_le_add (h₀ v) (h₁ v))

/-- The part series of the sum of two integer rows on the grid `2^p` is the sum of the part
series. -/
theorem laurentCos_intCast_add_div (T p : ℕ) (x y : ℕ → ℤ) (θ : ℝ) :
    laurentCos T (fun i ↦ ((x i + y i : ℤ) : ℝ) / 2 ^ p) θ =
      laurentCos T (fun i ↦ (x i : ℝ) / 2 ^ p) θ + laurentCos T (fun i ↦ (y i : ℝ) / 2 ^ p) θ := by
  rw [laurentCos_div, laurentCos_div, laurentCos_div, laurentCos_intCast_add, add_div]

end NavierStokes.Nonuniqueness.FiniteRank.Laurent

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics CAS.Analysis Finset
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.FiniteRank.Laurent

variable {M L Mφ Lφ n : ℕ} (B : CandidateCoefficients M L) {K : LaurentKernel}
  {T p s₁ s₂ g₁ gx r₀ P : ℕ} {β : ℝ} {ρa ρb cb : ℤ} {δw : ℝ} {φ : ℕ → ℕ → ℕ → ℤ}
  {e : ℕ → ℕ → ℤ} {δA δU : ℝ} {bΦ bE : ℕ → ℝ} {XΦ BΦ SΦ XE BE SE : ℝ} {G : ℤ} {r : ℕ → ℕ}

/-- **The form of a row of the raw forcing fields from the stored integers.** For a stored odd
field `B` of positive scale and even fields `F j`, under `ForcingRowSetup` and under
`ForcingRowParts` for the transported values of the tables of the `F j` and the sums of the
transported values of the two parts of `B` (first column and later columns): if every entry of
the program is within `2^r` of `2^r` times the stored integer `σ (n i + j)`, then for every `c`
and every `η > 0`

`B.forcingRowForm F 1 P β c ≤ κ cᵀ σ c + (n κ + (1 + η) n ε_p / (64 s² 2^{2 gx}) +
(1 + 1/η) 3 n (δ/s)²) |c|²`,

`s = B.scale`, `κ = (1 + η) 2^r / (64 s² 2^{2 gx + r₀})`, `ε_p = rowPairError K G r₀`,
`δ = rowValueError T g₁ gx δw δA δU XΦ BΦ SΦ XE BE SE`. -/
theorem forcingRowForm_le_of_entries (F : Fin n → DecayingCoefficients Mφ Lφ)
    (hs : 0 < B.scale) (hK : ForcingRowSetup K T p s₁ s₂ g₁ gx r₀ P β ρa ρb cb δw)
    (hp : ForcingRowParts n T p s₁ s₂ P ρa ρb cb
      (fun j m ↦ tableTransportedValues (F j).velocityTrig β (m * Real.pi / (2 * P)))
      (fun m w ↦ tableTransportedValues B.firstColumn.velocityTrig β (m * Real.pi / (2 * P)) w +
        tableTransportedValues B.laterVelocityTrig β (m * Real.pi / (2 * P)) w)
      φ e δA δU bΦ bE XΦ BΦ SΦ XE BE SE G r)
    {rr : ℕ} {σ : ℕ → ℤ}
    (hent : ∀ i < n, ∀ j < n,
      |forcingEntryVal K (pairXVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ i) e)
          (pairYVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e) - 2 ^ rr * σ (n * i + j)| ≤ 2 ^ rr)
    {η : ℝ} (hη : 0 < η) (c : Fin n → ℝ) :
    B.forcingRowForm F 1 P β c ≤
      (1 + η) * 2 ^ rr / (64 * B.scale ^ 2 * 2 ^ (2 * gx + r₀)) *
          ∑ i : Fin n, ∑ j : Fin n, c i * c j * (σ (n * i + j) : ℝ) +
        (n * ((1 + η) * 2 ^ rr / (64 * B.scale ^ 2 * 2 ^ (2 * gx + r₀))) +
          (1 + η) * (n * rowPairError K G r₀) / (64 * B.scale ^ 2 * 2 ^ (2 * gx)) +
          (1 + 1 / η) * (3 * (n *
            (rowValueError T g₁ gx δw δA δU XΦ BΦ SΦ XE BE SE / B.scale) ^ 2))) *
          ∑ j, c j ^ 2 := by
  have e1 : B.forcingRowForm F 1 P β c =
      ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ k : Fin 3,
        (∑ j, c j * ((B.forcingTrig₀ (F j) k).eval β (m * Real.pi / (2 * P)) +
          (B.forcingTrig₁ (F j) k).eval β (m * Real.pi / (2 * P)))) ^ 2 := by
    unfold forcingRowForm
    simp only [one_mul]
  rw [e1]
  exact rowForm_le_of_entries hK hp hs
    (W := fun j k m ↦ (B.forcingTrig₀ (F j) k).eval β (m * Real.pi / (2 * P)) +
      (B.forcingTrig₁ (F j) k).eval β (m * Real.pi / (2 * P)))
    (fun j k m ↦ mul_eval_forcing_add_eq hs.ne' (F j).velocityTrig B.firstColumn.velocityTrig
      B.laterVelocityTrig (by omega) (by omega) (by omega) (by omega) k β _) hent hη c

/-- **The trace of the first column of a row of the raw forcing fields from the stored
integer.** Under `ForcingRowSetup` and under `ForcingRowParts` for the transported values of
the tables of the `F j` and of the first column of `B`: if the sum of the diagonal entries of
the program is at most `2^r` times the stored integer `σ_tr`, then for every `η > 0`

`B.forcingRowTrace₀ F P β ≤ κ σ_tr + n ((1 + η) ε_p / (64 s² 2^{2 gx}) + (1 + 1/η) 3 (δ/s)²)`

with `s`, `κ`, `ε_p`, `δ` as in `forcingRowForm_le_of_entries`. -/
theorem forcingRowTrace₀_le_of_entries (F : Fin n → DecayingCoefficients Mφ Lφ)
    (hs : 0 < B.scale) (hK : ForcingRowSetup K T p s₁ s₂ g₁ gx r₀ P β ρa ρb cb δw)
    (hp : ForcingRowParts n T p s₁ s₂ P ρa ρb cb
      (fun j m ↦ tableTransportedValues (F j).velocityTrig β (m * Real.pi / (2 * P)))
      (fun m ↦ tableTransportedValues B.firstColumn.velocityTrig β (m * Real.pi / (2 * P)))
      φ e δA δU bΦ bE XΦ BΦ SΦ XE BE SE G r)
    {rr : ℕ} {σtr : ℤ}
    (htr : ∑ j ∈ range n, forcingEntryVal K (pairXVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e)
      (pairYVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e) ≤ 2 ^ rr * σtr)
    {η : ℝ} (hη : 0 < η) :
    B.forcingRowTrace₀ F P β ≤
      (1 + η) * 2 ^ rr / (64 * B.scale ^ 2 * 2 ^ (2 * gx + r₀)) * (σtr : ℝ) +
        n * ((1 + η) * rowPairError K G r₀ / (64 * B.scale ^ 2 * 2 ^ (2 * gx)) +
          (1 + 1 / η) *
            (3 * (rowValueError T g₁ gx δw δA δU XΦ BΦ SΦ XE BE SE / B.scale) ^ 2)) :=
  rowTrace_le_of_entries hK hp hs
    (W := fun j k m ↦ (B.forcingTrig₀ (F j) k).eval β (m * Real.pi / (2 * P)))
    (fun j k m ↦ mul_eval_forcing_eq hs.ne' (F j).velocityTrig B.firstColumn.velocityTrig
      (by omega) (by omega) k β _) htr hη

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients
