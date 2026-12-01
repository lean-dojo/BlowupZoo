/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageSizes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The sizes of the exact first stages of the profile, whose rows are near their grid

## Motivation

The leaf lemmas of the row program of the operator family of (4.77) of arXiv:2509.25116v3
(p. 43) ask for the sizes of the exact first stages. The coefficients of the November profile
are only within `δ` of the slots of its rows over the grid. How large are its three exact first
stages, in terms of the stored rows?

## The idea

A first stage is `∑_m c_m κ_m(β)`. If `c_m` is within `δ` of `D_m / 2^g` and `|κ_m(β)| ≤ ω_m`,
the stage is at most `∑_m |D_m / 2^g| ω_m + δ ∑_m ω_m`: the two parts of the comparison of two
sums of products with nearby factors, for equal second factors. The polar stage times `-2 μ_l`
is such a sum of the radial coefficients against the transposed modes.

## Main results

* `abs_sum_fin_mul_le_of_slots_near` (all data rows, all coefficients within `δ` of their
  slots, all families with a bound of their modes at `β`): the size of a first stage of data
  near the grid.
* `sum_abs_le_of_weighted_add` (all data rows, all slot maps, all weights): bounds of the
  entries of a row by the weighted sum of a column plus a constant, summed over the columns.
* `OperatorKernel.DataNear.abs_pradRow_le`, `abs_ppolRow_le`, `abs_pswRow_le` (scope: all
  records with their data, all columns, all families with a bound of their modes, for the
  polar stage of their transposed modes): the sizes of `profRow A 0`, `-2 μ_l profRow A 1` and
  `profRow A 2`.

## Relations

`EigenResidual.abs_sum_fin_mul_sub_sum_range_mul_le` (`ExactCert/EigenResidual/FirstScalars.lean`),
of which the first lemma is the case of equal second factors; `sum_fin_weighted_eq`
(`Exact/InverseResidual/OperatorStageSizes.lean`); `OperatorKernel.DataNear`,
`neg_two_mul_profRow_one_eq_sum` (`Exact/InverseResidual/OperatorDataNear.lean`); the sizes of
the modes of the profile and of their transposed modes
(`Exact/InverseResidual/OperatorStageEntries.lean`).

## What stays open

Nothing for the sizes of single stages. The sizes of the combinations of stages that the
leaves use are sums of these, by the triangle inequality, and are not stated.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset
open NavierStokes.SpectralProfile (CandidateCoefficients evenAngularEigenvalue)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients)
open NavierStokes.Nonuniqueness.Determinant (profRow)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (abs_sum_fin_mul_sub_sum_range_mul_le)

/-! ### A first stage of data near the grid, and the sum over the columns -/

/-- **The size of a first stage of data near the grid.** If the real coefficients `c_m` are
within `δ` of the signed slots `k` of the data rows over `2^g` and `|κ_m(β)| ≤ ω_m` for the
rows, then `|∑_m c_m κ_m(β)| ≤ ∑_m |D_{m k} / 2^g| ω_m + δ ∑_m ω_m`. -/
theorem abs_sum_fin_mul_le_of_slots_near {w rows g : ℕ} {data : ℕ → ℕ} (k : ℕ)
    (c : Fin rows → ℝ) {δ : ℝ}
    (hc : ∀ m : Fin rows, |c m - (signedSlot w k (data m) : ℝ) / 2 ^ g| ≤ δ) (κ : ℕ → ℝ → ℝ)
    (β : ℝ) {ω : ℕ → ℝ} (hb : ∀ m < rows, |κ m β| ≤ ω m) :
    |∑ m : Fin rows, c m * κ m β| ≤
      ∑ m ∈ range rows, |(signedSlot w k (data m) : ℝ) / 2 ^ g| * ω m +
        δ * ∑ m ∈ range rows, ω m := by
  have h := abs_sum_fin_mul_sub_sum_range_mul_le c
    (fun m ↦ (signedSlot w k (data m) : ℝ) / 2 ^ g) (fun m ↦ κ m β) (fun m ↦ κ m β) (w := ω)
    (ε := 0) (εd := δ)
    (ν := ∑ m ∈ range rows, |(signedSlot w k (data m) : ℝ) / 2 ^ g| * ω m)
    (νΔ := δ * ∑ m ∈ range rows, ω m) hb (fun _ _ ↦ by simp) hc le_rfl le_rfl le_rfl
  have a1 := abs_le.mp h.1
  have a2 := abs_le.mp h.2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- **Bounds of the entries of a row by the weighted sum of a column plus a constant, summed.**
If `|H l| ≤ ∑_m |D_{m, idx l} / 2^g| ω_m + d` for every `l < L`, then `∑_l |H l|` is at most
`slotWeightSum` over `2^g`, plus `L d`. -/
theorem sum_abs_le_of_weighted_add {w rows g L : ℕ} {idx : ℕ → ℕ} {data : ℕ → ℕ} {ω : ℕ → ℝ}
    {H : Fin L → ℝ} {d : ℝ}
    (h : ∀ l : Fin L, |H l| ≤
      ∑ m ∈ range rows, |(signedSlot w (idx l) (data m) : ℝ) / 2 ^ g| * ω m + d) :
    ∑ l : Fin L, |H l| ≤ slotWeightSum w rows L idx data ω / 2 ^ g + L * d := by
  refine (sum_le_sum fun l _ ↦ h l).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_fin_weighted_eq w rows g L idx data ω, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

namespace OperatorKernel.DataNear

variable {K : OperatorKernel} {D Dt G : ℕ} {δ : ℝ} {B : ℕ → DecayingCoefficients K.M K.L}
  {p : ℕ → ℕ → ℕ → ℝ} {c : ℕ → Fin 3 → Fin (K.M + 1) → Fin K.L → ℝ}
  {A : CandidateCoefficients K.N₁ K.K}

/-! ### The three exact stages of the profile -/

/-- **The size of the radial first stage of the profile**: at most the weighted sum of the
radial slots of the column plus `δ ∑_m ω_m`, for a family with `|κ_m(β)| ≤ ω_m`. -/
theorem abs_pradRow_le (h : K.DataNear D Dt G δ B p c A) (l : Fin K.K) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {ω : ℕ → ℝ} (hb : ∀ m < K.N₁, |κ m β| ≤ ω m) :
    |profRow A 0 κ l β| ≤
      ∑ m ∈ range K.N₁, |(signedSlot K.v l (K.prad m) : ℝ) / 2 ^ G| * ω m +
        δ * ∑ m ∈ range K.N₁, ω m := by
  change |∑ m : Fin K.N₁, A.radial m l * κ m β| ≤ _
  exact abs_sum_fin_mul_le_of_slots_near (w := K.v) (g := G) (data := K.prad) l
    (fun m ↦ A.radial m l) (fun m ↦ h.prad_near m l) κ β hb

/-- **The size of the polar first stage of the profile** times `-2 μ_l`: at most the weighted
sum of the radial slots of the column plus `δ ∑_i ω_i`, for weights `ω_i` that bound the
transposed modes. -/
theorem abs_ppolRow_le (h : K.DataNear D Dt G δ B p c A) (l : Fin K.K) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {ω : ℕ → ℝ} (hb : ∀ i < K.N₁, |profTransposed κ i β| ≤ ω i) :
    |-(2 * evenAngularEigenvalue l) * profRow A 1 κ l β| ≤
      ∑ i ∈ range K.N₁, |(signedSlot K.v l (K.prad i) : ℝ) / 2 ^ G| * ω i +
        δ * ∑ i ∈ range K.N₁, ω i := by
  rw [neg_two_mul_profRow_one_eq_sum A l κ β]
  exact abs_sum_fin_mul_le_of_slots_near (w := K.v) (g := G) (data := K.prad) l
    (fun m ↦ A.radial m l) (fun m ↦ h.prad_near m l) (fun i β ↦ profTransposed κ i β) β hb

/-- **The size of the swirl first stage of the profile**: at most the weighted sum of the swirl
slots of the column plus `δ ∑_m ω_m`. -/
theorem abs_pswRow_le (h : K.DataNear D Dt G δ B p c A) (l : Fin K.K) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {ω : ℕ → ℝ} (hb : ∀ m < K.N₁, |κ m β| ≤ ω m) :
    |profRow A 2 κ l β| ≤
      ∑ m ∈ range K.N₁, |(signedSlot K.v l (K.psw m) : ℝ) / 2 ^ G| * ω m +
        δ * ∑ m ∈ range K.N₁, ω m := by
  change |∑ m : Fin K.N₁, A.swirl m l * κ m β| ≤ _
  exact abs_sum_fin_mul_le_of_slots_near (w := K.v) (g := G) (data := K.psw) l
    (fun m ↦ A.swirl m l) (fun m ↦ h.psw_near m l) κ β hb

end OperatorKernel.DataNear

end NavierStokes.Nonuniqueness.Exact.InverseResidual
