/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.GramTableRule
public import NavierStokes.Nonuniqueness.Exact.Forcing.SectorQNode
public import NavierStokes.Nonuniqueness.Exact.Forcing.NovemberAmplitude
public import NavierStokes.Nonuniqueness.Exact.Forcing.RuleTotals
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.GramBudget

/-!
# The Gram matrix of the fields `Q ψ_j / λ_j` of a valid row sector from its node family

## Motivation

The Gram matrices of the fields `q_j = Q ψ̄_j / λ̄_j` behind (4.77) to (4.84) and (4.87) of Hou,
Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 43-44) are needed for the even and for the
odd sector. A node family ends in a total `T`, one natural number. How far is an entry of the
Gram matrix from the rational number read from `T`, for a sector that is not fixed?

## The idea

Four steps, each stated once. The rule: at nodes whose flags are `1` the kernel gives the
angular pairings within the Cauchy-Schwarz error of a node, so the radial rule with `40` panels
gives `∫_Ω ⟨Q ψ_a, Q ψ_b⟩` within an error that depends on the two diagonal numbers of the pair
and on a bound of the amplitudes of the fields. The error: for diagonal numbers at most `V` it
is at most an explicit number. The slots: the sums that the rule reads are the signed slots of
the total, and when the slots of the parts that multiply `π / 2` vanish, the value of a pair is
a rational slot over `2¹⁶⁸`. The eigenvalues: they are integers over `2⁵⁴`, at least `ℓ > 0`,
so dividing by two of them multiplies the error by at most `1 / ℓ²` and turns the slot into the
rational entry `totalGramQ`.

## Main results

* `tabGramError_le_of_bounds` (scope: all real numbers with the stated inequalities):
  `tabGramError RE ρ Va Vb ≤ (RE' + 6 ρ'²) S + 525 ρ' s + δ` when `RE ≤ RE'`, `0 ≤ ρ ≤ ρ'`,
  the two diagonal numbers are at most `V`, `s ≥ 0` and `V + δ + RE' S ≤ s²`.
* `tabGramValue_eq_signedSlot` (all numbers of fields, all outputs, all totals with the two
  slot facts): the value of a pair `a ≤ b` is its rational slot over `2 ^ 168`.
* `totalGramQ K T i j`, `totalGramQ_comm` (all numbers of fields, all numerators `K`): the
  rational entry `(i, j)` read from a total.
* `RowSector.Valid.abs_integral_ball_sub_tabGramValue_le` (all valid row sectors with sector
  data, coordinate tables with a row bound, caps `ac`, `wc`, tables of kinds, degrees and roots
  that agree with the sector, and a bound `A` of the amplitudes; one example of `Q`, the
  November data): the rule.
* `abs_inv_mul_sub_totalGramQ_le` (all numbers of fields, all eigenvalues
  `lam j = K j / 2 ^ 54 ≥ ℓ > 0`): from `|I - G_ab| ≤ e` to
  `|I / (lam a · lam b) - totalGramQ K T a b| ≤ e / ℓ²`.
* `November.Q_apply_eq_zero_of_notMem_ball` (one example, the November `Q`): off the ball of
  radius `32` the matrix `Q` sends every vector to `0`, the hypothesis of
  `PDE.Analysis.integral_inner_smul_apply_eq_setIntegral` for the fields `Q ψ`.

## Relations

`GramBudgets.abs_integral_ball_sub_tabGramValue_le`, `tabGramError_mono`,
`tabGramError_le_of_sq_le`, `tabGramValue_eq_of_pi_sum_eq_zero` (`Forcing/GramTableRule.lean`),
`RowSector.Valid.zeroTable_node_cs`, `sectorQRho`, `sectorQRE` (`Forcing/SectorQNode.lean`),
`RowSector.combinationFrame_eq`, `RowSector.Valid.rate_add_le_of`
(`Forcing/NovemberAmplitude.lean`), `two_mul_pairIdx_add_one_lt` (`Forcing/RuleTotals.lean`),
`gramBudgets_compensation` (`ExactCert/Forcing/GramBudget.lean`). The odd sector is the
instance `November.abs_gramQOdd_sub_totalGramQ_le` (`Forcing/OddQRule.lean`). The even sector
has its own proofs of the same steps (`Forcing/EvenQRule.lean`, `EvenQEnclosure.lean`,
`EvenQBound.lean`); `Forcing/SectorQCases.lean` derives them from the statements here.

## What stays open

The theorems are for the November `Q`, as `zeroTable_node_cs` is. `tabGramError_le_of_bounds`
and `tabGramValue_eq_signedSlot` belong next to `tabGramError_le_of_sq_le` and
`tabGramValue_eq_of_pi_sum_eq_zero` in `Forcing/GramTableRule.lean`.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics MeasureTheory
open PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.November
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-! ### The error of an entry -/

/-- **The error of an entry of a Gram matrix read from a node family, in explicit terms.** Let
the rounding be at most `RE'` and the row error `ρ ≥ 0` at most `ρ'`, let the two diagonal
numbers be at most `V`, and let `s ≥ 0` satisfy `V + δ + RE' S ≤ s²`, for
`S = 10923 + 1280 / 2⁶⁵` and `δ = 1280 · 2²⁴ / 2⁶⁵`. Then
`tabGramError RE ρ Va Vb ≤ (RE' + 6 ρ'²) S + 525 ρ' s + δ`. For given numbers the right side
and the remainder of the rule add up to a single inequality, which FloatLib's `interval`
proves. -/
theorem tabGramError_le_of_bounds {RE RE' ρ ρ' Va Vb V s : ℝ} (hRE : RE ≤ RE') (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ ρ') (ha : Va ≤ V) (hb : Vb ≤ V) (hs : 0 ≤ s)
    (hV : V + 1280 * 2 ^ 24 / 2 ^ 65 + RE' * (10923 + 1280 / 2 ^ 65) ≤ s ^ 2) :
    tabGramError RE ρ Va Vb ≤
      (RE' + 6 * ρ' ^ 2) * (10923 + 1280 / 2 ^ 65) + 525 * ρ' * s + 1280 * 2 ^ 24 / 2 ^ 65 :=
  (tabGramError_mono hRE hρ0 hρ ha hb).trans
    (tabGramError_le_of_sq_le (hρ0.trans hρ) hs hV hV)

/-! ### The slots of a total -/

/-- **The value of a pair is its rational slot.** Let the signed slots `k < m (m + 1)` of `T`
be the weighted sums `tabPairSum out k` of the slots of the node outputs, and let the slots of
the parts that multiply `π / 2` vanish in `T`. Then the value of the pair `a ≤ b < m` is the
signed slot `2 pairIdx m a b` of `T` over `2 ^ 168`. -/
theorem tabGramValue_eq_signedSlot {m : ℕ} {out : ℕ → ℕ → ℕ} {T : ℕ}
    (hslot : ∀ k < m * (m + 1), signedSlot 256 k T = tabPairSum out k)
    (hP : ∀ k, 2 * k + 1 < m * (m + 1) → signedSlot 256 (2 * k + 1) T = 0) {a b : ℕ}
    (hab : a ≤ b) (hb : b < m) :
    tabGramValue m out a b = (signedSlot 256 (2 * pairIdx m a b) T : ℝ) / 2 ^ 168 := by
  have hlt := two_mul_pairIdx_add_one_lt hab hb
  have h0 : tabPairSum out (2 * pairIdx m a b + 1) = 0 := by
    rw [← hslot _ hlt]
    exact hP _ hlt
  rw [tabGramValue_eq_of_pi_sum_eq_zero h0, hslot _ (by omega)]

/-- **The rational entry `(i, j)` of the Gram matrix of the fields `Q ψ_j / λ_j` read from a
total `T`** of a node family, for eigenvalues with the numerators `K` on the grid `2 ^ (-54)`:
the rational part of the pair `(min i j, max i j)`, in signed slots of `256` bits on the grid
`2 ^ (-168)`, over the product of the two eigenvalues. -/
def totalGramQ {m : ℕ} (K : Fin m → ℤ) (T : ℕ) (i j : Fin m) : ℚ :=
  (signedSlot 256 (2 * pairIdx m (min i j) (max i j)) T : ℚ) / (2 ^ 60 * ((K i : ℚ) * K j))

/-- The rational entries are symmetric. -/
theorem totalGramQ_comm {m : ℕ} (K : Fin m → ℤ) (T : ℕ) (i j : Fin m) :
    totalGramQ K T i j = totalGramQ K T j i := by
  unfold totalGramQ
  rw [min_comm, max_comm, mul_comm (K i : ℚ)]

/-- **From an entry of the Gram matrix of the fields `Q ψ_j` to the entry of the fields
`Q ψ_j / λ_j`.** Let the eigenvalues be `lam j = K j / 2 ^ 54 ≥ ℓ > 0`, let the slots of `T` be
the weighted sums of the node outputs and let its slots of the parts that multiply `π / 2`
vanish. If a number `I` is within `e` of the value of the pair `a ≤ b`, then
`I / (lam a · lam b)` is within `e / ℓ²` of the rational entry `totalGramQ K T a b`. -/
theorem abs_inv_mul_sub_totalGramQ_le {m : ℕ} {K : Fin m → ℤ} {lam : Fin m → ℝ}
    {ℓ e I : ℝ} {out : ℕ → ℕ → ℕ} {T : ℕ} (hK : ∀ j, lam j = (K j : ℝ) / 2 ^ 54) (hℓ : 0 < ℓ)
    (hlam : ∀ j, ℓ ≤ lam j)
    (hslot : ∀ k < m * (m + 1), signedSlot 256 k T = tabPairSum out k)
    (hP : ∀ k, 2 * k + 1 < m * (m + 1) → signedSlot 256 (2 * k + 1) T = 0) {a b : Fin m}
    (hab : a ≤ b) (hI : |I - tabGramValue m out a b| ≤ e) :
    |(lam a)⁻¹ * (lam b)⁻¹ * I - (totalGramQ K T a b : ℝ)| ≤ e / ℓ ^ 2 := by
  have ha0 : 0 < lam a := hℓ.trans_le (hlam a)
  have hb0 : 0 < lam b := hℓ.trans_le (hlam b)
  have hKa : (K a : ℝ) ≠ 0 := fun h ↦ by
    rw [hK a, h, zero_div] at ha0
    exact lt_irrefl _ ha0
  have hKb : (K b : ℝ) ≠ 0 := fun h ↦ by
    rw [hK b, h, zero_div] at hb0
    exact lt_irrefl _ hb0
  -- the centre is the rational entry
  have hcen : (lam a)⁻¹ * (lam b)⁻¹ * tabGramValue m out a b = (totalGramQ K T a b : ℝ) := by
    rw [tabGramValue_eq_signedSlot hslot hP (show (a : ℕ) ≤ b from hab) b.isLt, hK a, hK b]
    unfold totalGramQ
    rw [min_eq_left (show (a : ℕ) ≤ b from hab), max_eq_right (show (a : ℕ) ≤ b from hab)]
    push_cast
    field_simp
  rw [← hcen, ← mul_sub, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr ha0) (inv_pos.mpr hb0))]
  have h1 : (lam a)⁻¹ ≤ ℓ⁻¹ := inv_anti₀ hℓ (hlam a)
  have h2 : (lam b)⁻¹ ≤ ℓ⁻¹ := inv_anti₀ hℓ (hlam b)
  have hℓ' := hℓ.ne'
  calc (lam a)⁻¹ * (lam b)⁻¹ * |I - tabGramValue m out a b|
      ≤ ℓ⁻¹ * ℓ⁻¹ * e :=
        mul_le_mul (mul_le_mul h1 h2 (inv_pos.mpr hb0).le (inv_pos.mpr hℓ).le) hI
          (abs_nonneg _) (by positivity)
    _ = e / ℓ ^ 2 := by field_simp

/-! ### The rule for a valid row sector -/

namespace RowSector.Valid

variable {N S F : ℕ} {𝒮 : RowSector N}

/-- **The Gram entries of the fields `Q ψ_a` of a valid row sector from its node family**, for
the November `Q`. Let the hypotheses of `zeroTable_node_cs` hold, let `kind`, `degree`, `root`
be tables that agree with the modes of the sector and are parameters of Bessel fields, let `A`
bound the amplitudes of the combinations `ψ_a = ∑ₖ C k a ψ_k` of the Bessel fields, and let the
flag of the kernel be `1` at all `1280` nodes of the rule with `40` panels. Then for `a ≤ b` the
integral `∫_{B(0,32)} ⟨Q ψ_a, Q ψ_b⟩` is within `tabGramError RE ρ G_aa G_bb + 2π A² / 2 ^ 63` of
`G_ab`, with `G = tabGramValue m` of the outputs, `RE = sectorQRE ω` and `ρ = sectorQRho εψ α`.
The first term has the errors of the nodes and of the integer weights, the second is the
remainder of the rule. -/
theorem abs_integral_ball_sub_tabGramValue_le (h𝒮 : 𝒮.Valid S F) {num : ℕ → ℕ → ℤ}
    {D : GramData} (hD : 𝒮.Data S F num D) {m : ℕ} (hm : D.nFields = m)
    {C : Fin N → Fin m → ℝ} {εψ : ℝ}
    (hf : ∀ {u v : ℕ}, 0 < v → u ≤ v → ∀ (a : Fin m) (I : Fin 3) (θ : ℝ),
      |fieldTrig (psiModel D (𝒮.nodeRow 0 u v % 2 ^ (80 * N)) (𝒮.nodeRow 1 u v % 2 ^ (80 * N))
          (𝒮.cwOf num F D.nFields) angA0Of angA1Of a) I θ -
        1 / √(2 / π) * 𝒮.frame C a (32 * u / v) θ I| ≤ εψ)
    {ac wc : ℕ} {α ω : ℝ} (hac : (ac : ℝ) ≤ α * 2 ^ 56) (hwc : (wc : ℝ) ≤ ω * 2 ^ 56)
    {kind : Fin N → ModeKind} {degree : Fin N → ℕ} {root : Fin N → ℝ}
    (hkind : ∀ k : Fin N, kind k = (𝒮.mode k).kind)
    (hdeg : ∀ k : Fin N, degree k = (𝒮.mode k).degree) (hroot : ∀ k : Fin N, root k = 𝒮.root k)
    (hP : ∀ k : Fin N, BasisParameters (kind k) (degree k) (root k)) {A : ℝ}
    (hA : ∀ a : Fin m, gramAmplitude kind degree root (fun k ↦ C k a) ≤ A)
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (m * (m + 1)) (𝒮.qOut D ac wc p i) = 1)
    {a b : Fin m} (hab : a ≤ b) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪Q x (∑ k, C k a • besselBasis 32 (kind k) (degree k) (root k) x),
          Q x (∑ k, C k b • besselBasis 32 (kind k) (degree k) (root k) x)⟫) -
        tabGramValue m (𝒮.qOut D ac wc) a b| ≤
      tabGramError (sectorQRE ω) (sectorQRho εψ α) (tabGramValue m (𝒮.qOut D ac wc) a a)
          (tabGramValue m (𝒮.qOut D ac wc) b b) +
        2 * π * (A * A / 2 ^ 63) := by
  -- the three numbers are not negative: a row bound, and caps that are natural numbers
  have hε : 0 ≤ εψ := (abs_nonneg _).trans (hf (u := 0) (v := 1) one_pos (by norm_num) a 0 0)
  have hα : 0 ≤ α :=
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg ac).trans hac) (by positivity)
  have hω : 0 ≤ ω :=
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg wc).trans hwc) (by positivity)
  have hnode := fun (p : ℕ) (hp : p < 40) (i : Fin 32) ↦
    h𝒮.zeroTable_node_cs hD hm hf hac hwc hp i (hflags p hp i i.isLt) hab
  have h := gramBudgets_compensation.abs_integral_ball_sub_tabGramValue_le
    (k := kind) (l := degree) (α := root) hP (fun k ↦ C k a)
    (k' := kind) (l' := degree) (α' := root) hP (fun k ↦ C k b)
    (h𝒮.rate_add_le_of hdeg hroot) m (𝒮.qOut D ac wc) a b (sectorQRE_nonneg hω)
    (sectorQRho_nonneg hε hα)
    (fun p hp i ↦ by
      rw [𝒮.combinationFrame_eq hkind hdeg hroot C a, 𝒮.combinationFrame_eq hkind hdeg hroot C b]
      exact (hnode p hp i).1)
    (fun p hp i ↦ (hnode p hp i).2.1) (fun p hp i ↦ (hnode p hp i).2.2)
  simp only [Q]
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (hA a) (hA b) (gramAmplitude_nonneg _ _ _ _)
      ((gramAmplitude_nonneg _ _ _ _).trans (hA a))) (by positivity)

end RowSector.Valid

end NavierStokes.Nonuniqueness.Exact.Forcing

namespace NavierStokes.Nonuniqueness.Exact.November

/-- Off the ball of radius `32` the November `Q` sends every vector to `0`: the hypothesis of
`PDE.Analysis.integral_inner_smul_apply_eq_setIntegral` that turns a pairing of two fields
`c Q ψ`, `d Q φ` over `ℝ³` into an integral over the ball. -/
theorem Q_apply_eq_zero_of_notMem_ball (x : ℝ^3) (hx : x ∉ Metric.ball (0 : ℝ^3) 32)
    (v : ℝ^3) : Q x v = 0 := by
  rw [Q_eq_zero_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hx)]
  rfl

end NavierStokes.Nonuniqueness.Exact.November
