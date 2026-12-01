/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.SectorQRule
public import NavierStokes.Nonuniqueness.Exact.Forcing.OddQPrograms
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.OddValues
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGram
import FloatLib.Tactic.Interval

/-!
# The Gram matrix `GQ` of the odd fields `q_j^v` from the node family of the odd sector

## Motivation

(4.78), (4.81), (4.82), (4.87) and the bound of `Θ_s^v` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 43-44) are tested on the Gram matrix `GQ` of the fields
`q_j = Q ψ̄_j / λ̄_j`, for the `25` retained odd eigenfunctions of the November data. The node
family of the odd sector ends in a total `T`, one natural number. From which facts about the
nodes and about `T`, each a check that the kernel can run, does it follow that every entry of
`GQ` is within `2.5 · 10⁻⁷` of the rational number read from `T`?

## The idea

It is the theorem for a valid row sector with the numbers of the odd sector. The retained
eigenfunction `ψ̄_a` is almost everywhere on the ball the combination of the Bessel fields of
the odd modes with the stored coordinates, and
`∫ ⟨q_a, q_b⟩ = (λ̄_a λ̄_b)⁻¹ ∫_Ω ⟨Q ψ̄_a, Q ψ̄_b⟩`. The rows of the eigenfunctions are within
`5 · 10⁻¹⁴` of their frame components, and the caps of the odd programs give sums of absolute
values at most `2` and `4`, so the row error of a node is at most `2 · 10⁻¹²` and the rounding
at most `4 · 10⁻¹²`. The amplitude of each combination is at most `1030`.

One fact about the nodes and three about `T` then give the enclosure. The flags of all nodes
are `1`. `T` is the weighted sum of the pair rows, so its signed slots are the sums that the
rule reads. The slots of the parts that multiply `π / 2` are `0`, so the value of a pair is a
rational number. The diagonal slots are at most `96` (the largest, `∫_Ω |Q ψ̄_0|²`, is `95.39`
in floating point), which bounds the error of an entry of the Gram matrix of the fields
`Q ψ̄_a` by `5.5 · 10⁻⁸`. Dividing by the two eigenvalues, which are exact rationals at least
`0.478`, multiplies the error by at most `(1000 / 478)²`.

## Main results

All for one example, the November data, with the facts about the nodes and the total as
hypotheses.

* `oddQOut_eq`: the node outputs of the odd family are those of the sector `oddRows` with the
  odd sector data and the caps `2 ^ 57`, `2 ^ 58`.
* `integral_inner_qOdd_eq`: `∫ ⟨q_a, q_b⟩ = (λ̄_a λ̄_b)⁻¹ ∫_Ω ⟨Q ψ̄_a, Q ψ̄_b⟩` for the smooth
  functions `oddPsiFun`.
* `abs_integral_ball_oddQ_sub_le` (all pairs `a ≤ b`): `∫_Ω ⟨Q ψ̄_a, Q ψ̄_b⟩` is within
  `tabGramError (sectorQRE 4) (sectorQRho oddRowError 2) G_aa G_bb + 2π · 1030² / 2 ^ 63` of
  `G_ab = tabGramValue 25 oddQOut a b`.
* `oddQ_slot`: the signed slots of a total are the weighted pair sums of the node outputs.
* `abs_gramQOdd_sub_totalGramQ_le` (all entries `(i, j)`): `gramQOdd i j` is within
  `2.5 · 10⁻⁷` of the rational number `totalGramQ oddK6Lam T i j`.

## Relations

The general statements are `RowSector.Valid.abs_integral_ball_sub_tabGramValue_le`,
`tabGramError_le_of_bounds`, `tabGramValue_eq_signedSlot`, `totalGramQ`,
`abs_inv_mul_sub_totalGramQ_le`, `Q_apply_eq_zero_of_notMem_ball` (`Forcing/SectorQRule.lean`),
`sectorQRho_le`,
`RowSector.qOut` (`Forcing/SectorQNode.lean`) and
`PDE.Analysis.integral_inner_smul_apply_eq_setIntegral`
(`Upstream/PDEAtlas/Analysis/MeasureTheory/Lp/InnerCombination.lean`, staged). The odd sector
enters through `oddRows_valid`, `oddRows_nodeRow`, `oddPsiData_spec`,
`abs_fieldTrig_oddPsi_sub_le`, `oddRowError_le`, `psiOdd_ae` (`Forcing/FieldRows.lean`,
`NovemberFieldRows.lean`), `oddPsiFun_eq`, `oddRows_kind`, `oddRows_degree`, `oddRows_root`,
`oddPsi_gramAmplitude_le` (`Forcing/NovemberAmplitude.lean`), level 8's
`basisParameters_oddRoot`, the eigenvalues of `ExactCert/Forcing/OddValues.lean`, the programs
of `Forcing/OddQPrograms.lean` and `gramQOdd` of `Candidates/OddGram.lean`.
`totalSlot_eq_tabPairSum_of_panels` is of `Forcing/RuleTotals.lean`.
`ExactCert/OddQGram/Bound.lean` applies `abs_gramQOdd_sub_totalGramQ_le` to the total
`oddQTotalLit` of the family. The even sector has `abs_integral_inner_qEven_sub_le` and
`evenQ_gram_enclosure` (`Forcing/EvenQRule.lean`, `EvenQEnclosure.lean`), with the amplitude
`4500`, the diagonal bound `28` and the eigenvalue bound `0.474`; `Forcing/SectorQCases.lean`
derives its statements from the same general ones.

## What stays open

The flags of the nodes and the three facts about the total are hypotheses here: they are the
kernel checks of the node family (`ExactCert/OddQGram/`).
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics MeasureTheory
open PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

/-! ### The odd sector as a valid row sector -/

/-- The node outputs of the odd family are those of the sector `oddRows` with the odd sector
data and the caps `2 ^ 57`, `2 ^ 58`. -/
theorem oddQOut_eq : oddQOut = oddRows.qOut oddPsiData (2 ^ 57) (2 ^ 58) := by
  funext p i
  unfold oddQOut oddQNodeOut RowSector.qOut
  rw [oddRows_nodeRow]

/-- The error of the frame components of the retained odd eigenfunctions is nonnegative. -/
theorem oddRowError_nonneg : 0 ≤ oddRowError := oddRows.psiError_nonneg _ _ _ (by positivity)

/-- The hypothesis `hf` of the theorems for a valid row sector, for the odd sector of the
November eigenvectors: the rows are within `oddRowError` of the frame components. -/
theorem abs_fieldTrig_oddRows_sub_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin 25)
    (I : Fin 3) (θ : ℝ) :
    |fieldTrig (psiModel oddPsiData (oddRows.nodeRow 0 u v % 2 ^ (80 * 1260))
        (oddRows.nodeRow 1 u v % 2 ^ (80 * 1260)) (oddRows.cwOf oddPsiNum 25 25) angA0Of
        angA1Of a) I θ -
      1 / √(2 / π) * oddRows.frame oddCoeff a (32 * u / v) θ I| ≤ oddRowError := by
  rw [oddRows_nodeRow]
  exact abs_fieldTrig_oddPsi_sub_le hv huv a I θ

/-! ### The Gram entries as integrals over the ball -/

/-- **The Gram entries of the fields `q_j^v` are integrals over the ball**:
`∫ ⟨q_a, q_b⟩ = (λ̄_a λ̄_b)⁻¹ ∫_Ω ⟨Q ψ̄_a, Q ψ̄_b⟩`, with the smooth functions `oddPsiFun` of the
retained odd eigenfunctions on the right: `Q` vanishes outside `Ω = B(0, 32)`. -/
theorem integral_inner_qOdd_eq (a b : Fin 25) :
    ∫ x, ⟪qOdd a x, qOdd b x⟫ =
      (oddEigenTable.eigenvalue a)⁻¹ * (oddEigenTable.eigenvalue b)⁻¹ *
        ∫ x in Metric.ball (0 : ℝ^3) 32, ⟪Q x (oddPsiFun a x), Q x (oddPsiFun b x)⟫ :=
  PDE.Analysis.integral_inner_smul_apply_eq_setIntegral (A := fun x ↦ ⇑(Q x))
    Q_apply_eq_zero_of_notMem_ball _ _ (psiOdd_ae a) (psiOdd_ae b)

/-! ### The entries from the nodes -/

/-- **The Gram entries of the fields `Q ψ̄_j` of the odd sector.** If the flag of the kernel is
`1` at all `1280` nodes of the rule with `40` panels, then for `a ≤ b` the integral
`∫_{B(0,32)} ⟨Q ψ̄_a, Q ψ̄_b⟩` of the smooth functions of the retained odd eigenfunctions is
within `tabGramError (sectorQRE 4) (sectorQRho oddRowError 2) G_aa G_bb + 2π · 1030² / 2 ^ 63`
of `G_ab`, with `G = tabGramValue 25 oddQOut`, the numbers read from the sums of the two slots
of a pair over the nodes. The first term has the errors of the nodes and of the integer
weights, the second is the remainder of the rule for amplitudes at most `1030`. -/
theorem abs_integral_ball_oddQ_sub_le
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut p i) = 1)
    {a b : Fin 25} (hab : a ≤ b) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32, ⟪Q x (oddPsiFun a x), Q x (oddPsiFun b x)⟫) -
        tabGramValue 25 oddQOut a b| ≤
      tabGramError (sectorQRE 4) (sectorQRho oddRowError 2) (tabGramValue 25 oddQOut a a)
          (tabGramValue 25 oddQOut b b) +
        2 * π * (1030 * 1030 / 2 ^ 63) := by
  rw [oddQOut_eq] at hflags ⊢
  have h := oddRows_valid.abs_integral_ball_sub_tabGramValue_le oddPsiData_spec (m := 25) rfl
    (C := oddCoeff) (fun hv huv c I θ ↦ abs_fieldTrig_oddRows_sub_le hv huv c I θ)
    (ac := 2 ^ 57) (wc := 2 ^ 58) (α := 2) (ω := 4) (by norm_num) (by norm_num)
    (kind := fun k : Fin 1260 ↦ (oddMode k).kind) (degree := fun k ↦ (oddMode k).degree)
    (root := oddRoot) oddRows_kind oddRows_degree (fun k ↦ (congrFun oddRows_root k).symm)
    basisParameters_oddRoot oddPsi_gramAmplitude_le hflags hab
  simp only [oddPsiFun_eq]
  exact h

/-! ### The entries from a total of the family -/

/-- **The slots of a total of the odd family.** If `T` is the sum of the `40` panel sums plus
the bias, its signed slot `k < 650` is the weighted sum `tabPairSum oddQOut k` of the slots `k`
of the node outputs. -/
theorem oddQ_slot {T : ℕ}
    (hT : (T : ℤ) = (∑ p ∈ range 40, oddQPanelSum p) + zBias 256 650) {k : ℕ}
    (hk : k < 650) : signedSlot 256 k T = tabPairSum oddQOut k :=
  totalSlot_eq_tabPairSum_of_panels (by norm_num) oddQOut oddQPanelSum (fun _ _ ↦ rfl) hT hk

/-- **Every entry of `GQ` at the numbers read from a total.** Let the flag of the kernel be `1`
at all `1280` nodes, let `T` be the sum of the `40` panel sums plus the bias, let the slots of
`T` of the parts that multiply `π / 2` vanish and let its diagonal slots be at most
`96 · 2 ^ 168`. Then every entry `∫ ⟨q_i, q_j⟩` of the Gram matrix `gramQOdd` of the fields
`q_j^v` is within `2.5 · 10⁻⁷` of the rational number `totalGramQ oddK6Lam T i j`. The error
of an entry of the Gram matrix of the fields `Q ψ̄_a` is at most `5.5 · 10⁻⁸`, the eigenvalues
are at least `0.478`, and both matrices are symmetric. -/
theorem abs_gramQOdd_sub_totalGramQ_le {T : ℕ}
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut p i) = 1)
    (hT : (T : ℤ) = (∑ p ∈ range 40, oddQPanelSum p) + zBias 256 650)
    (hP : ∀ k < 325, signedSlot 256 (2 * k + 1) T = 0)
    (hdiag : ∀ a : Fin 25, signedSlot 256 (2 * pairIdx 25 a a) T ≤ 96 * 2 ^ 168)
    (i j : Fin 25) : |gramQOdd i j - (totalGramQ oddK6Lam T i j : ℝ)| ≤ 25 / 10 ^ 8 := by
  have hslot : ∀ k < 25 * (25 + 1), signedSlot 256 k T = tabPairSum oddQOut k := fun k hk ↦
    oddQ_slot hT (by omega)
  have hP' : ∀ k, 2 * k + 1 < 25 * (25 + 1) → signedSlot 256 (2 * k + 1) T = 0 := fun k hk ↦
    hP k (by omega)
  have key : ∀ {a b : Fin 25}, a ≤ b →
      |(∫ x, ⟪qOdd a x, qOdd b x⟫) - (totalGramQ oddK6Lam T a b : ℝ)| ≤ 25 / 10 ^ 8 := by
    intro a b hab
    -- the diagonal values
    have hV : ∀ c : Fin 25, tabGramValue 25 oddQOut c c ≤ 96 := fun c ↦ by
      rw [tabGramValue_eq_signedSlot hslot hP' (le_refl (c : ℕ)) c.isLt,
        div_le_iff₀ (by positivity)]
      exact_mod_cast hdiag c
    -- the error of the entry of the fields `Q ψ̄_a`
    have herr : tabGramError (sectorQRE 4) (sectorQRho oddRowError 2)
        (tabGramValue 25 oddQOut a a) (tabGramValue 25 oddQOut b b) +
          2 * π * (1030 * 1030 / 2 ^ 63) ≤ 55 / 10 ^ 9 := by
      have h1 := tabGramError_le_of_bounds (RE := sectorQRE 4)
        (ρ := sectorQRho oddRowError 2) (RE' := 4 / 10 ^ 12) (ρ' := 2 / 10 ^ 12) (s := 10)
        (by unfold sectorQRE tableRoundErr; interval)
        (sectorQRho_nonneg oddRowError_nonneg (by norm_num))
        ((sectorQRho_le oddRowError_nonneg oddRowError_le (by norm_num)).trans (by interval))
        (hV a) (hV b) (by norm_num) (by interval)
      have h2 : ((4 : ℝ) / 10 ^ 12 + 6 * (2 / 10 ^ 12) ^ 2) * (10923 + 1280 / 2 ^ 65) +
          525 * (2 / 10 ^ 12) * 10 + 1280 * 2 ^ 24 / 2 ^ 65 +
            2 * π * (1030 * 1030 / 2 ^ 63) ≤ 55 / 10 ^ 9 := by interval
      linarith
    -- the division by the two eigenvalues
    have h := abs_inv_mul_sub_totalGramQ_le (K := oddK6Lam)
      (lam := oddEigenTable.eigenvalue) (ℓ := 478 / 1000) oddEigenTable_eigenvalue_eq
      (by norm_num) oddEigenTable_eigenvalue_ge hslot hP' hab
      ((abs_integral_ball_oddQ_sub_le hflags hab).trans herr)
    rw [integral_inner_qOdd_eq a b]
    exact h.trans (by interval)
  rcases le_total i j with h | h
  · exact key h
  · have hsymm : gramQOdd i j = ∫ x, ⟪qOdd j x, qOdd i x⟫ :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)
    rw [hsymm, totalGramQ_comm]
    exact key h

end NavierStokes.Nonuniqueness.Exact.November
