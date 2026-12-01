/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.CrossNode
public import NavierStokes.Nonuniqueness.Exact.Forcing.BallPairRule
public import NavierStokes.Nonuniqueness.Exact.Forcing.SectorQRule

/-!
# A cross entry from a node family: the diagonal of any field, and one eigenvalue

## Motivation

The bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and
46) is tested on the cross matrix `X_ij = ∫ ⟨q_i, Φ_j⟩` of the fields `q_i = Q ψ̄_i / λ̄_i` and
the stored odd inverse fields `Φ_j`. A node family pairs a field `Q ψ̄_i` of ball modes with a
table field that stands for `2^-σ Φ_j`. Two steps of the Gram matrices of the fields `q_i` have
no form for such a pair. Is the diagonal value of a field with a table nonnegative up to the
rounding, as the rule asks? And how does the rational number read from a total change when the
entry is divided by one eigenvalue and multiplied by the scale `2^σ`, not divided by two
eigenvalues?

## The idea

The diagonal value of a field at a node is within the rounding `rE` of the pairing of the rows
of the kernel with themselves, and that pairing is an integral of a sum of squares. Nothing is
asked of what the rows stand for, so the statement holds for every field of the sector data:
with modes, with a table, or with both.

For the eigenvalue: `λ = K / 2^54 ≥ ℓ > 0`, so `λ⁻¹ ≤ 1 / ℓ`, and
`λ⁻¹ · 2^σ · R / 2^168 = 2^σ R / (2^114 K)` is a rational number. An error `e` of the integral
becomes `2^σ e / ℓ`. With the slot facts of a total, `R` is the signed slot of the pair.

## Main results

* `nodeOut_cs_table_diag` (scope: all type assignments `isSin`, all sector data with
  `NodeInputs`, all tables, all caps, all fields `b` of the sector data): at a node with flag
  `1` the diagonal value satisfies `0 ≤ K_bb + rE`, with
  `rE = tableRoundErr ω ω (1 + 3 Dp γ + 642 Dt)`.
* `abs_inv_mul_sub_le` (scope: all integers `K`, `R`, all scales `σ`, all `λ = K / 2^54 ≥ ℓ > 0`):
  if `|I - R / 2^168| ≤ e` then `|λ⁻¹ (2^σ I) - 2^σ R / (2^114 K)| ≤ 2^σ e / ℓ`.
* `totalCrossQ σ K T m a b` (a definition, all numbers of fields and all totals): the rational
  number `2^σ R / (2^114 K)` for the signed slot `R` of the pair `(a, b)` of `m` fields in `T`.
* `abs_inv_mul_sub_totalCrossQ_le` (scope: all numbers of fields, all outputs, all totals with
  the two slot facts, all pairs `a ≤ b < m`): if `I` is within `e` of the value of the pair,
  then `λ⁻¹ (2^σ I)` is within `2^σ e / ℓ` of `totalCrossQ σ K T m a b`.

## Relations

Uses `abs_pairValue_sub_sinForm_le` (`Forcing/RowError.lean`), level 8's `sinForm_self_nonneg`
(`Ball/QGram/TableCS.lean`), `tabGramValue_eq_signedSlot` (`Forcing/SectorQRule.lean`) and
`tabGramValue` (`Forcing/GramTableRule.lean`). The second conclusions of `nodeOut_cs`
(`Forcing/RowError.lean`), `nodeOut_cs_zeroTable` (`Forcing/ZeroTable.lean`) and
`nodeOut_cs_cross` (`Forcing/CrossNode.lean`), `0 ≤ K_aa + rE` for the first field of a pair,
are cases of `nodeOut_cs_table_diag`. `abs_inv_mul_sub_totalCrossQ_le` is the twin of
`abs_inv_mul_sub_totalGramQ_le` (`Forcing/SectorQRule.lean`), which divides by two eigenvalues.
The rule that sums the node statements is `abs_integral_ball_sub_tabGramValue_le_of_radial`
(`Forcing/BallPairRule.lean`), for any axisymmetric integrand; it needs no change.
`November.oddCross_node_cs` (`Exact/OddFields/BallCrossNode.lean`) uses
`nodeOut_cs_table_diag`. `abs_inv_mul_sub_totalCrossQ_le`, with `abs_inv_mul_sub_le` and
`totalCrossQ`, has one user, `November.abs_crossQPhiRawOdd_sub_totalCrossQ_le`
(`ExactCert/OddCross/Bound.lean`), a module that imports the node family of that folder.

## What stays open

There is no instance in this module. `nodeOut_cs`, `nodeOut_cs_zeroTable` and
`nodeOut_cs_cross` keep their second conclusions: their modules are built and not edited.
`totalCrossQ` reads one slot; if the slots of the parts that multiply `π / 2` do not vanish in
a total, the entry is not rational and this module does not apply. `abs_inv_mul_sub_le` is not
a general lemma: its statement has the grids `2^-54` of the eigenvalues and `2^-168` of the
slots of a node family. Its last step, `|c I - c x| ≤ C e` for `0 ≤ c ≤ C`, is also the last
step of `abs_inv_mul_sub_totalGramQ_le`, and it is the case of equal first factors of the
product lemma `FiniteRank.Laurent.abs_mul_sub_mul_le` (`Exact/Transport/RowValues.lean`); the
two statements are not derived from one lemma.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.Forcing

variable {isSin : Fin 6 → Bool}

/-! ### The diagonal value of a field at a node -/

/-- **The diagonal value of any field at a node is nonnegative up to the rounding.** Let the
inputs of the node satisfy `NodeInputs`, let the flag of the output be `1`, let the moment row
be within half a unit of the exact moments and the entry rows two-sided of the types `isSin`.
Let `b` be a field of the sector data whose field rows and table rows are within `Dp` and `Dt`
units of their reflections. Then `0 ≤ K_bb + rE`, with `K_bb` the value of the pair `(b, b)` and
`rE = tableRoundErr ω ω (1 + 3 Dp γ + 642 Dt)`. The value is within `rE` of the pairing of the
rows of the kernel with themselves (`abs_pairValue_sub_sinForm_le`), which is not negative.
Nothing is asked of the functions that the rows stand for. -/
theorem nodeOut_cs_table_diag {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
    {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
    {tab : ℕ → TableRows} {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {ac gc wc : ℕ}
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ))
    (htab : ∀ a i τ, (tab a).get i τ = zPack 128 601 (tcOf a i τ))
    (htfit : ∀ a i τ, ZFits 128 601 (tcOf a i τ))
    (htsupp : ∀ a i τ x, 601 ≤ x → tcOf a i τ x = 0)
    (hflag : slot 128 (D.nFields * (D.nFields + 1))
      (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) = 1)
    {γ ω Dp Dt : ℝ} (hgc : (gc : ℝ) ≤ γ * 2 ^ 52) (hwc : (wc : ℝ) ≤ ω * 2 ^ 56)
    {b : ℕ} (hb : b < D.nFields)
    (hpb : ∀ I, ∀ x < 199, |(psiModel D row0 row1 cwOf A0Of A1Of b I x : ℝ) -
      (if compIsSin I then -(psiModel D row0 row1 cwOf A0Of A1Of b I (198 - x) : ℝ)
        else (psiModel D row0 row1 cwOf A0Of A1Of b I (198 - x) : ℝ))| ≤ Dp)
    (htcb : ∀ i τ', ∀ x < 601, |(tcOf b i τ' x : ℝ) -
      (if τ' then -(tcOf b i τ' (600 - x) : ℝ) else (tcOf b i τ' (600 - x) : ℝ))| ≤ Dt) :
    0 ≤ tabPairValue D.nFields (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) b b +
      tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * Dt) := by
  have hbb := abs_pairValue_sub_sinForm_le hin hμ hQ htab htfit htsupp hflag hgc hwc (le_refl b)
    hb hpb htcb
  have h0 := sinForm_self_nonneg
    (wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of b) (tcOf b)))
  linarith [(abs_le.mp hbb).1]

/-! ### One eigenvalue and a scale -/

/-- **From an integral to the entry over one eigenvalue.** Let `lam = K / 2^54 ≥ ℓ > 0`. If a
number `I` is within `e` of `R / 2^168`, then `lam⁻¹ (2^σ I)` is within `2^σ e / ℓ` of the
rational number `2^σ R / (2^114 K)`. The centre is an identity of fractions and `lam⁻¹ ≤ 1 / ℓ`.
It is the step of `abs_inv_mul_sub_totalGramQ_le` for one eigenvalue and a scale. -/
theorem abs_inv_mul_sub_le {K R : ℤ} {lam ℓ e I : ℝ} (σ : ℕ) (hK : lam = (K : ℝ) / 2 ^ 54)
    (hℓ : 0 < ℓ) (hlam : ℓ ≤ lam) (hI : |I - (R : ℝ) / 2 ^ 168| ≤ e) :
    |lam⁻¹ * (2 ^ σ * I) - 2 ^ σ * (R : ℝ) / (2 ^ 114 * (K : ℝ))| ≤ 2 ^ σ * e / ℓ := by
  -- the scale as a variable
  have hs0 : (0 : ℝ) < 2 ^ σ := by positivity
  generalize (2 : ℝ) ^ σ = s at hs0 ⊢
  have h0 : 0 < lam := hℓ.trans_le hlam
  have hK0 : (K : ℝ) ≠ 0 := fun h ↦ by
    rw [hK, h, zero_div] at h0
    exact lt_irrefl _ h0
  -- the centre is the rational number
  have hcen : lam⁻¹ * s * ((R : ℝ) / 2 ^ 168) = s * (R : ℝ) / (2 ^ 114 * (K : ℝ)) := by
    rw [hK]
    field_simp
  have hrw : lam⁻¹ * (s * I) - s * (R : ℝ) / (2 ^ 114 * (K : ℝ)) =
      lam⁻¹ * s * (I - (R : ℝ) / 2 ^ 168) := by
    rw [← hcen]
    ring
  rw [hrw, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr h0) hs0)]
  have h1 : lam⁻¹ ≤ ℓ⁻¹ := inv_anti₀ hℓ hlam
  calc lam⁻¹ * s * |I - (R : ℝ) / 2 ^ 168|
      ≤ ℓ⁻¹ * s * e :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 hs0.le) hI (abs_nonneg _)
          (mul_nonneg (inv_pos.mpr hℓ).le hs0.le)
    _ = s * e / ℓ := by ring

/-- **The rational entry of a cross matrix read from a total `T`** of a node family with `m`
fields: `2^σ R / (2^114 K)`, where `R` is the signed slot of `256` bits of the rational part of
the pair `(a, b)` on the grid `2^-168`, `K` the numerator of the eigenvalue on the grid `2^-54`
and `2^-σ` the scale of the table field. -/
def totalCrossQ (σ : ℕ) (K : ℤ) (T m a b : ℕ) : ℚ :=
  2 ^ σ * (signedSlot 256 (2 * pairIdx m a b) T : ℚ) / (2 ^ 114 * (K : ℚ))

/-- **From an entry of a node family to the entry over one eigenvalue.** Let
`lam = K / 2^54 ≥ ℓ > 0`, let the slots of `T` be the weighted sums of the node outputs and let
its slots of the parts that multiply `π / 2` vanish. If a number `I` is within `e` of the value
of the pair `a ≤ b < m`, then `lam⁻¹ (2^σ I)` is within `2^σ e / ℓ` of the rational entry
`totalCrossQ σ K T m a b`. The value of the pair is its rational slot
(`tabGramValue_eq_signedSlot`); the rest is `abs_inv_mul_sub_le`. -/
theorem abs_inv_mul_sub_totalCrossQ_le {m : ℕ} {K : ℤ} {lam ℓ e I : ℝ} {out : ℕ → ℕ → ℕ}
    {T : ℕ} (σ : ℕ) (hK : lam = (K : ℝ) / 2 ^ 54) (hℓ : 0 < ℓ) (hlam : ℓ ≤ lam)
    (hslot : ∀ k < m * (m + 1), signedSlot 256 k T = tabPairSum out k)
    (hP : ∀ k, 2 * k + 1 < m * (m + 1) → signedSlot 256 (2 * k + 1) T = 0) {a b : ℕ}
    (hab : a ≤ b) (hb : b < m) (hI : |I - tabGramValue m out a b| ≤ e) :
    |lam⁻¹ * (2 ^ σ * I) - (totalCrossQ σ K T m a b : ℝ)| ≤ 2 ^ σ * e / ℓ := by
  rw [tabGramValue_eq_signedSlot hslot hP hab hb] at hI
  have h := abs_inv_mul_sub_le σ hK hℓ hlam hI
  unfold totalCrossQ
  push_cast
  exact h

end NavierStokes.Nonuniqueness.Exact.Forcing
