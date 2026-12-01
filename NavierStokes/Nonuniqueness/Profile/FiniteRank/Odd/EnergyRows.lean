/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.RowForms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.GramRules

/-!
# The mass and gradient node sums row by row in exponential coefficients

At each `β` node the weighted velocity and derivative tables of an odd field are series in `θ`
with exponential coefficients `massLaurent k β`, `gradientLaurent i j β` (`RowForms`); these
rows are symmetric for cosine series and antisymmetric for sine series, with frequencies of one
parity per table (`massLaurent_shape`, `gradientLaurent_shape`). The sine rule in `θ` then pairs
two fields by the convolution of their rows against the moments (`laurentGram`), so the mass and
gradient node sums of the energy pairing are sums over the `β` nodes of these Gram values
(`massNodeSum_eq_laurentGram`, `gradientNodeSum_eq_laurentGram`), with no value at a `θ` node.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open CAS.Analysis

/-- The sine-rule pairing `∑_{i,j} φ_i ψ_j ν_{i+j-2T}` of two rows of exponential coefficients,
with the sign of the sine series (`laurentSin`). -/
def laurentGram (isCos : Bool) (T : ℕ) (φ ψ : ℕ → ℝ) : ℝ :=
  cond isCos 1 (-1) * ∑ i ∈ range (2 * T + 1), ∑ j ∈ range (2 * T + 1),
    φ i * ψ j * quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - 2 * T)

/-- The shape of a row: symmetric for a cosine series, antisymmetric for a sine series. -/
def LaurentShape (isCos : Bool) (T : ℕ) (φ : ℕ → ℝ) : Prop :=
  cond isCos (IsLaurentSymm T φ) (IsLaurentAnti T φ)

/-- The sine rule pairs two rows of one shape and one parity by `laurentGram`. -/
theorem sum_quarterSinWeight_mul_laurentEval {P T r : ℕ} (hP : 0 < P) (hT : T ≤ P)
    (isCos : Bool) {φ ψ : ℕ → ℝ} (hφ : HasLaurentParity r φ) (hψ : HasLaurentParity r ψ)
    (hshape : LaurentShape isCos T ψ) :
    ∑ n : Fin (P + 1), quarterSinWeight P n *
      (OddCoefficients.laurentEval isCos T φ (n * Real.pi / (2 * P)) *
        OddCoefficients.laurentEval isCos T ψ (n * Real.pi / (2 * P))) =
      laurentGram isCos T φ ψ := by
  cases isCos
  · simp only [OddCoefficients.laurentEval, laurentGram, Bool.cond_false, neg_one_mul]
    exact sum_quarterSinWeight_mul_laurentSin hP hT hφ hψ hshape
  · simp only [OddCoefficients.laurentEval, laurentGram, Bool.cond_true, one_mul]
    exact sum_quarterSinWeight_mul_laurentCos hP hT hφ hψ hshape

variable {M L : ℕ} (B : OddCoefficients M L)

namespace OddCoefficients

/-- The parity of the slots of the weighted velocity rows. -/
def massParity : Fin 3 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 0

/-- The parity of the slots of the weighted derivative rows. -/
def gradientParity : Fin 3 → Fin 3 → ℕ
  | 0, 0 => 1
  | 1, 0 => 1
  | 2, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 0
  | 1, 1 => 1
  | 2, 1 => 0
  | 1, 2 => 0
  | 2, 2 => 1

/-- Each weighted velocity Laurent row has its component-specific slot parity: odd for radial/polar
and even for swirl. -/
theorem massLaurent_parity (k : Fin 3) (β : ℝ) :
    HasLaurentParity (massParity k) (B.massLaurent k β) := by
  fin_cases k
  · exact HasLaurentParity.rowCombination hasLaurentParity_scalarLaurent _
  · exact HasLaurentParity.rowCombination hasLaurentParity_polarLaurent _
  · exact HasLaurentParity.rowCombination hasLaurentParity_swirlLaurent _

/-- Each weighted velocity row has the symmetry or antisymmetry required by its cosine or sine
evaluation. -/
theorem massLaurent_shape (k : Fin 3) (β : ℝ) :
    LaurentShape (massIsCos k) (2 * L) (B.massLaurent k β) := by
  fin_cases k
  · exact IsLaurentSymm.rowCombination isLaurentSymm_scalarLaurent _
  · exact IsLaurentAnti.rowCombination isLaurentAnti_polarLaurent _
  · exact IsLaurentAnti.rowCombination isLaurentAnti_swirlLaurent _

/-- Each weighted derivative Laurent row has the slot parity prescribed by `gradientParity`. -/
theorem gradientLaurent_parity (i j : Fin 3) (β : ℝ) :
    HasLaurentParity (gradientParity i j) (B.gradientLaurent i j β) := by
  fin_cases i <;> fin_cases j
  · exact HasLaurentParity.rowCombination hasLaurentParity_scalarLaurent _
  · exact HasLaurentParity.rowCombination hasLaurentParity_polarLaurent _
  · exact HasLaurentParity.rowCombination hasLaurentParity_swirlLaurent _
  · exact HasLaurentParity.rowCombination hasLaurentParity_polarLaurent _
  · exact (HasLaurentParity.rowCombination hasLaurentParity_polarDerivLaurent _).add
      (HasLaurentParity.rowCombination hasLaurentParity_scalarLaurent _)
  · exact HasLaurentParity.rowCombination hasLaurentParity_swirlQuotientLaurent _
  · exact HasLaurentParity.rowCombination hasLaurentParity_swirlLaurent _
  · exact HasLaurentParity.rowCombination hasLaurentParity_swirlDerivLaurent _
  · exact (HasLaurentParity.rowCombination hasLaurentParity_scalarLaurent _).add
      (HasLaurentParity.rowCombination hasLaurentParity_polarQuotientLaurent _)

/-- Each weighted derivative row has the symmetry or antisymmetry prescribed by its cosine or sine
evaluation. -/
theorem gradientLaurent_shape (i j : Fin 3) (β : ℝ) :
    LaurentShape (gradientIsCos i j) (2 * L) (B.gradientLaurent i j β) := by
  fin_cases i <;> fin_cases j
  · exact IsLaurentSymm.rowCombination isLaurentSymm_scalarLaurent _
  · exact IsLaurentAnti.rowCombination isLaurentAnti_polarLaurent _
  · exact IsLaurentAnti.rowCombination isLaurentAnti_swirlLaurent _
  · exact IsLaurentAnti.rowCombination isLaurentAnti_polarLaurent _
  · exact (IsLaurentSymm.rowCombination isLaurentSymm_polarDerivLaurent _).add
      (IsLaurentSymm.rowCombination isLaurentSymm_scalarLaurent _)
  · exact IsLaurentSymm.rowCombination isLaurentSymm_swirlQuotientLaurent _
  · exact IsLaurentAnti.rowCombination isLaurentAnti_swirlLaurent _
  · exact IsLaurentSymm.rowCombination isLaurentSymm_swirlDerivLaurent _
  · exact (IsLaurentSymm.rowCombination isLaurentSymm_scalarLaurent _).add
      (IsLaurentSymm.rowCombination isLaurentSymm_polarQuotientLaurent _)

variable (B' : OddCoefficients M L)

/-- The mass node sum as a sum over the `β` nodes of sine-rule pairings of rows, for
`2L ≤ P`. -/
theorem massNodeSum_eq_laurentGram {N P : ℕ} (hP : 0 < P) (hLP : 2 * L ≤ P) :
    B.massNodeSum B' N P = ∑ j : Fin (N + 1), quarterTrapezoidWeight N j *
      ∑ k, laurentGram (massIsCos k) (2 * L) (B.massLaurent k (j * Real.pi / (2 * N)))
        (B'.massLaurent k (j * Real.pi / (2 * N))) := by
  unfold massNodeSum
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [mul_assoc, ← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [eval_weightedVelocityTrig_eq_laurent]
  exact sum_quarterSinWeight_mul_laurentEval hP hLP _ (B.massLaurent_parity k _)
    (B'.massLaurent_parity k _) (B'.massLaurent_shape k _)

/-- The gradient node sum as a sum over the `β` nodes of sine-rule pairings of rows, for
`2L ≤ P`. -/
theorem gradientNodeSum_eq_laurentGram {N P : ℕ} (hP : 0 < P) (hLP : 2 * L ≤ P) :
    B.gradientNodeSum B' N P = ∑ j : Fin (N + 1), quarterTrapezoidWeight N j *
      ∑ c : Fin 3 × Fin 3, laurentGram (gradientIsCos c.1 c.2) (2 * L)
        (B.gradientLaurent c.1 c.2 (j * Real.pi / (2 * N)))
        (B'.gradientLaurent c.1 c.2 (j * Real.pi / (2 * N))) := by
  unfold gradientNodeSum
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [mul_assoc, ← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ ↦ ?_
  simp only [eval_weightedGradientTrig_eq_laurent]
  exact sum_quarterSinWeight_mul_laurentEval hP hLP _ (B.gradientLaurent_parity c.1 c.2 _)
    (B'.gradientLaurent_parity c.1 c.2 _) (B'.gradientLaurent_shape c.1 c.2 _)

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
