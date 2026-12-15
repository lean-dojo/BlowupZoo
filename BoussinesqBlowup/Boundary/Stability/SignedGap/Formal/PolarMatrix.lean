module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.Separated
public import BoussinesqBlowup.Boundary.Stability.HolderFarPairs

/-!
# Angular bin prices of a velocity gradient matrix

## Motivation
What does a directional check of the far-field gradient matrix pay for?

## The idea
Follow both coordinate legs for each component, then price the two increments together.
The dilation cancels between the displacement and the two velocity increments.

## Main results
* `FarPairBudget.matrixRate_le_on_bin` (all): upper matrix corner and lower logarithmic corner.
* `FarPairBudget.matrixRate_le_uniform` (all): the scalar gradient bound still suffices.

## Relations
Uses `FarPairBudget.matrixIncrement` and `holderGapRateModulus_antitone_on_bin`.

## What stays open
The forcing and strict exterior margins are not obtained from a gradient matrix.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Real

/-- On a displacement bin use the upper corner for each matrix increment and the lower
corner for both logarithmic derivatives. This works for nominal or full velocity caps. -/
theorem FarPairBudget.matrixRate_le_on_bin (j : Fin 3) {matrix : Fin 2 → Fin 2 → ℝ}
    (nonneg : ∀ d k, 0 ≤ matrix d k) {s : ℝ} (hs : 0 < s) {u lo hi : ℝ^2}
    (hu : u ≠ 0) (hl : lo ≠ 0) (lower : ∀ k, |lo k| ≤ |u k|) (upper : ∀ k, |u k| ≤ |hi k|) :
    holderGapRateModulus j (s • u) (matrixIncrement matrix (s • u)) ≤
      holderGapRateModulus j lo (matrixIncrement matrix hi) := by
  have scaled : matrixIncrement matrix (s • u) = s • matrixIncrement matrix u := by
    ext k
    simp only [matrixIncrement, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos hs]
    ring
  have cancel := holderGapRateModulus_mul_norm_smul j u (matrixIncrement matrix u) hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at cancel
  rw [scaled, holderGapRateModulus_smul j _ _ hs.le]
  have scale : s * holderGapRateModulus j (s • u) (matrixIncrement matrix u) =
      holderGapRateModulus j u (matrixIncrement matrix u) := by
    apply (mul_left_inj' (norm_pos_iff.2 hu).ne').mp
    linear_combination cancel
  have row (k : Fin 2) : |matrixIncrement matrix u k| ≤ matrixIncrement matrix hi k := by
    simp only [matrixIncrement, PiLp.toLp_apply]
    rw [abs_of_nonneg (add_nonneg (mul_nonneg (nonneg 0 k) (abs_nonneg _))
      (mul_nonneg (nonneg 1 k) (abs_nonneg _)))]
    exact add_le_add (mul_le_mul_of_nonneg_left (upper 0) (nonneg 0 k))
      (mul_le_mul_of_nonneg_left (upper 1) (nonneg 1 k))
  rw [scale]
  exact (holderGapRateModulus_le_of_abs_le j u (row 0) (row 1)).trans
    (holderGapRateModulus_antitone_on_bin j u lo _ (holderGap_radicands_pos j hl).1
      (holderGap_radicands_pos j hl).2 lower)

/-- A single uniform derivative cap recovers the former bound with its factor `√2`. -/
theorem FarPairBudget.matrixRate_le_uniform (j : Fin 3) {h : ℝ^2} (hh : h ≠ 0)
    {matrix : Fin 2 → Fin 2 → ℝ} {cap : ℝ} (nonneg : ∀ d k, 0 ≤ matrix d k)
    (le_cap : ∀ d k, matrix d k ≤ cap) :
    holderGapRateModulus j h (matrixIncrement matrix h) ≤
      √2 * (holderGapLipschitz j 0 + holderGapLipschitz j 1) * cap := by
  have hcap := (nonneg 0 0).trans (le_cap 0 0)
  have rate := holderGapRateModulus_le_of_lipschitz j hh (Λ := cap * √2)
    (e := matrixIncrement matrix h)
  refine (rate fun k ↦ ?_).trans_eq (by ring)
  simp only [matrixIncrement, PiLp.toLp_apply]
  rw [abs_of_nonneg (add_nonneg (mul_nonneg (nonneg 0 k) (abs_nonneg _))
    (mul_nonneg (nonneg 1 k) (abs_nonneg _)))]
  calc _ ≤ cap * |h 0| + cap * |h 1| := add_le_add
         (mul_le_mul_of_nonneg_right (le_cap 0 k) (abs_nonneg _))
         (mul_le_mul_of_nonneg_right (le_cap 1 k) (abs_nonneg _))
       _ = cap * (|h 0| + |h 1|) := by ring
       _ ≤ cap * (√2 * ‖h‖) := mul_le_mul_of_nonneg_left
         (PDE.Analysis.abs_add_abs_le_sqrt_two_mul_norm h) hcap
       _ = _ := by ring

end Boussinesq.BoundaryBlowup
