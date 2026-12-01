/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualSplitP
public import NavierStokes.Nonuniqueness.Determinant.ResidualGramError

/-!
# The split sums of the residual as a split form of node values

At the nodes `β_i = iπ/(2N)` and `θ_n = nπ/(2P)` the split sum `splitSumAt` at `θ_n` is the inner
form `splitInner` of the node values `X_{nik}` of the velocity tables less `p` and `Y_{nik}` of the
reduced pressure gradients, with the trapezoid weights `τ_i`, the pressure weights
`μ² τ_i cos² β_i` and the mixed weights `μ S_{N-i}` (the sine weights at the reversed nodes,
reindexed by `i = N - j`) (`splitSumAt_eq_splitInner`). The residual pairing less the table fields
is then `4π s³` times the split form (`integral_inner_residual_sub_eq_splitForm`), and every inner
form satisfies the Cauchy-Schwarz bound of `abs_splitGram_sub_le`
(`two_mul_abs_splitInner_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open CAS.Analysis
open NavierStokes.Nonuniqueness.FiniteRank
open scoped RealInnerProductSpace

variable {M L N K : ℕ} (A : SpectralProfile.CandidateCoefficients N K)

-- The tables at the degrees of the residual tables.
set_option hygiene false in
local notation "Tab" => TrigPoly2 (2 * N + 1 + (2 * M + 3) + 3) (2 * K + 2 * L + 1) ℝ

/-- The `β` node `iπ/(2N)`. -/
def betaNode (Nn : ℕ) (i : ℕ) : ℝ := i * Real.pi / (2 * Nn)

/-- The `θ` node `nπ/(2P)`. -/
def thetaNode (P : ℕ) (n : ℕ) : ℝ := n * Real.pi / (2 * P)

/-- The values of the velocity tables less `p` at the nodes. -/
def velNodeVal (B : OddCoefficients M L) (p : Fin 3 → Tab) (Nn P : ℕ)
    (n : Fin (P + 1)) (i : Fin (Nn + 1)) (k : Fin 3) : ℝ :=
  (velSubTrig A B p k).eval (betaNode Nn i) (thetaNode P n)

/-- The values of the reduced pressure gradients at the nodes. -/
def pressNodeVal (B : OddCoefficients M L) (Nn P : ℕ) (n : Fin (P + 1)) (i : Fin (Nn + 1))
    (k : Fin 3) : ℝ :=
  (B.reducedPressureGradientTrig k).eval (betaNode Nn i) (thetaNode P n)

/-- The trapezoid weights in `β`. -/
def splitTau (Nn : ℕ) (i : Fin (Nn + 1)) : ℝ := quarterTrapezoidWeight Nn i

/-- The pressure weights `μ² τ_i cos² β_i`. -/
def splitPress (μ : ℝ) (Nn : ℕ) (i : Fin (Nn + 1)) : ℝ :=
  μ ^ 2 * quarterTrapezoidWeight Nn i * Real.cos (betaNode Nn i) ^ 2

/-- The mixed weights `μ S_{N-i}`. -/
def splitMix (μ : ℝ) (Nn : ℕ) (i : Fin (Nn + 1)) : ℝ := μ * quarterSinWeight Nn (Nn - i)

/-- The sine-rule sum against the reflected nodes `Nn - j` is the sum with the reflected
weights. -/
theorem sum_quarterSinWeight_mul_reflect {Nn : ℕ} (f : ℕ → ℝ) :
    ∑ j : Fin (Nn + 1), quarterSinWeight Nn j * f (Nn - j) =
      ∑ i : Fin (Nn + 1), quarterSinWeight Nn (Nn - i) * f i := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ quarterSinWeight Nn j * f (Nn - j)),
    Fin.sum_univ_eq_sum_range (fun i ↦ quarterSinWeight Nn (Nn - i) * f i),
    ← sum_range_reflect (fun i ↦ quarterSinWeight Nn (Nn - i) * f i)]
  refine sum_congr rfl fun j hj ↦ ?_
  have := mem_range.mp hj
  rw [show Nn + 1 - 1 - j = Nn - j by omega, show Nn - (Nn - j) = j by omega]

variable (B B' : OddCoefficients M L) {p p' : Fin 3 → Tab}

/-- On a positive radial grid, reversing the mixed-term nodes moves their reflection into the
weights, identifying the split sum with the inner form of velocity and reduced-pressure node
values. -/
theorem splitSumAt_eq_splitInner (μ : ℝ) {Nn P : ℕ} (hN0 : 0 < Nn) (n : Fin (P + 1)) :
    splitSumAt A B B' p p' μ Nn (thetaNode P n) =
      splitInner (splitTau Nn) (splitPress μ Nn) (splitMix μ Nn)
        (velNodeVal A B p Nn P) (pressNodeVal B Nn P) (velNodeVal A B' p' Nn P)
        (pressNodeVal B' Nn P) n := by
  have hrev : ∀ j : ℕ, j ≤ Nn → Real.pi / 2 - j * Real.pi / (2 * Nn) = betaNode Nn (Nn - j) := by
    intro j hj
    have hN : (Nn : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
    rw [betaNode, Nat.cast_sub hj]
    field_simp
  have hpg : ∀ (C : OddCoefficients M L) (β θ : ℝ) (k : Fin 3), (C.pressureGradientTrig k :
      Tab).eval β θ = Real.cos β * (C.reducedPressureGradientTrig k).eval β θ :=
    fun C β θ k ↦ C.eval_pressureGradientTrig (by omega) (by omega) β θ k
  have mix : ∀ (V : Fin 3 → Tab) (W : Fin 3 → TrigPoly2 (2 * M + 4) (2 * L) ℝ),
      ∑ j : Fin (Nn + 1), quarterSinWeight Nn j * ∑ k, (V k).eval
          (Real.pi / 2 - j * Real.pi / (2 * Nn)) (thetaNode P n) *
        (W k).eval (Real.pi / 2 - j * Real.pi / (2 * Nn)) (thetaNode P n) =
      ∑ i : Fin (Nn + 1), quarterSinWeight Nn (Nn - i) * ∑ k, (V k).eval (betaNode Nn i)
          (thetaNode P n) * (W k).eval (betaNode Nn i) (thetaNode P n) := by
    intro V W
    rw [← sum_quarterSinWeight_mul_reflect (Nn := Nn) (fun i ↦ ∑ k, (V k).eval (betaNode Nn i)
      (thetaNode P n) * (W k).eval (betaNode Nn i) (thetaNode P n))]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hrev j (Nat.lt_succ_iff.mp j.isLt)]
  unfold splitSumAt
  rw [mix (fun k ↦ velSubTrig A B p k) (fun k ↦ B'.reducedPressureGradientTrig k),
    mix (fun k ↦ velSubTrig A B' p' k) (fun k ↦ B.reducedPressureGradientTrig k)]
  simp only [splitInner, velNodeVal, pressNodeVal, splitTau, splitPress, splitMix, hpg,
    betaNode, thetaNode, mul_add, mul_sum, sum_add_distrib]
  congr 1 <;> congr 1 <;>
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ by ring

/-- **The residual pairing less the table fields as a split form of node values.** -/
theorem integral_inner_residual_sub_eq_splitForm (hp : OddVelocityParity p)
    (hp' : OddVelocityParity p') (hs : 0 < B.scale) (hss : B'.scale = B.scale)
    (hA : A.scale = B.scale) (μ : ℝ) {Nn P : ℕ} (hN0 : 0 < Nn)
    (hNt : ((2 * N + 1 + (2 * M + 3) + 3) + (2 * N + 1 + (2 * M + 3) + 3)) / 2 < 2 * Nn)
    (hNc : ((2 * N + 1 + (2 * M + 3) + 3) + (2 * M + 4)) / 2 ≤ Nn) (hP : 0 < P)
    (hPt : ((2 * K + 2 * L + 1) + (2 * K + 2 * L + 1)) / 2 ≤ P) :
    ∫ x, ⟪B.linearizedPressureResidual A 0 μ x - oddTableField B.scale p x,
        B'.linearizedPressureResidual A 0 μ x - oddTableField B.scale p' x⟫ =
      4 * Real.pi * B.scale ^ 3 * splitForm (fun n : Fin (P + 1) ↦ quarterSinWeight P n)
        (splitTau Nn) (splitPress μ Nn) (splitMix μ Nn) (velNodeVal A B p Nn P)
        (pressNodeVal B Nn P) (velNodeVal A B' p' Nn P) (pressNodeVal B' Nn P) := by
  rw [integral_inner_residual_sub_eq_split A B B' hp hp' hs hss hA μ hN0 hNt hNc hP hPt,
    splitForm_eq_sum_inner]
  congr 1
  exact sum_congr rfl fun n _ ↦ by rw [← splitSumAt_eq_splitInner A B B' μ hN0 n]; rfl

/-- The inner forms satisfy the Cauchy-Schwarz bound. -/
theorem two_mul_abs_splitInner_le (hp : OddVelocityParity p) (hp' : OddVelocityParity p')
    (μ : ℝ) {Nn P : ℕ} (hN0 : 0 < Nn)
    (hNt : ((2 * N + 1 + (2 * M + 3) + 3) + (2 * N + 1 + (2 * M + 3) + 3)) / 2 < 2 * Nn)
    (hNc : ((2 * N + 1 + (2 * M + 3) + 3) + (2 * M + 4)) / 2 ≤ Nn) (n : Fin (P + 1)) :
    2 * |splitInner (splitTau Nn) (splitPress μ Nn) (splitMix μ Nn) (velNodeVal A B p Nn P)
        (pressNodeVal B Nn P) (velNodeVal A B' p' Nn P) (pressNodeVal B' Nn P) n| ≤
      splitInner (splitTau Nn) (splitPress μ Nn) (splitMix μ Nn) (velNodeVal A B p Nn P)
        (pressNodeVal B Nn P) (velNodeVal A B p Nn P) (pressNodeVal B Nn P) n +
      splitInner (splitTau Nn) (splitPress μ Nn) (splitMix μ Nn) (velNodeVal A B' p' Nn P)
        (pressNodeVal B' Nn P) (velNodeVal A B' p' Nn P) (pressNodeVal B' Nn P) n := by
  rw [← splitSumAt_eq_splitInner A B B' μ hN0 n, ← splitSumAt_eq_splitInner A B B μ hN0 n,
    ← splitSumAt_eq_splitInner A B' B' μ hN0 n]
  exact two_mul_abs_splitSumAt_le A B B' hp hp' μ hN0 hNt hNc _

end NavierStokes.Nonuniqueness.Determinant
