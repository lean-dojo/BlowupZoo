/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeDecode
public import NavierStokes.Nonuniqueness.Determinant.ResidualSplitNodes
public import NavierStokes.Nonuniqueness.Determinant.ResidualGramError

/-!
# The compact pairings of the kernel as sums over the `θ` nodes

A compact pairing of two rows of the kernel divided by `2^136` is the sum over the `613` nodes
`θ_n = nπ/1224` (`thetaK`) of the weights `resThetaWeight`, the cosine rule of the rounded moments,
times the values of the two rows (`compactPair_div_eq`); rows expanded to the Laurent slots of a
parity keep it (`hasLaurentParity_expandRow`). `pstAt` reads the first-stage vectors of the profile
at a node (those of a family of fields are `Shifted.stAt`), and `kParity` is the parity of the
Laurent slots of the residual row `k`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis CAS.Numerics Finset ResidualRows
open CAS.Analysis

/-- The `θ` weights of the kernel pairings: the cosine rule of the rounded moments. -/
def resThetaWeight (n : ℕ) : ℝ := cosineRuleWeight 612 residualMoment n

/-- A row expanded to the Laurent slots of the parity `r` has the parity `r`. -/
theorem hasLaurentParity_expandRow {r : ℕ} (q : ℕ) (x : ℕ → ℝ) :
    HasLaurentParity r (expandRow r q x) := by
  intro i hi
  unfold expandRow at hi
  by_cases h : i % 2 = r ∧ i / 2 < q
  · exact h.1
  · exact absurd (ite_eq_right h) hi

/-- **A compact pairing as a sum over the `θ` nodes.** -/
theorem compactPair_div_eq {r q T : ℕ} (hr : r < 2) (hT : 2 * T = 2 * (q - 1) + 2 * r)
    (hq : 0 < q) (hTP : T ≤ 612) (ξ η : ℕ → ℤ) :
    (compactPair q ξ η : ℝ) / 2 ^ 136 = ∑ n : Fin 613, resThetaWeight n *
      (laurentCos T (expandRow r q fun t ↦ (ξ t : ℝ) / 2 ^ 48) (thetaNode 612 n) *
          laurentCos T (expandRow r q fun t ↦ (η t : ℝ) / 2 ^ 48) (thetaNode 612 n) -
        laurentSin T (expandRow r q fun t ↦ (ξ t : ℝ) / 2 ^ 48) (thetaNode 612 n) *
          laurentSin T (expandRow r q fun t ↦ (η t : ℝ) / 2 ^ 48) (thetaNode 612 n)) := by
  have h1 := compactMoment_sum_eq_laurent hr hT hq (fun t ↦ (ξ t : ℝ) / 2 ^ 48)
    (fun t ↦ (η t : ℝ) / 2 ^ 48)
  have h2 := sum_cosineRuleWeight_mul_laurent_sub (P := 612) (T := T) (r := r) (by norm_num) hTP
    residualMoment (hasLaurentParity_expandRow q fun t ↦ (ξ t : ℝ) / 2 ^ 48)
    (hasLaurentParity_expandRow q fun t ↦ (η t : ℝ) / 2 ^ 48)
  have e : ∀ n : Fin 613, thetaNode 612 n = (n : ℝ) * Real.pi / (2 * ((612 : ℕ) : ℝ)) := by
    intro n; unfold thetaNode; norm_num
  simp only [resThetaWeight, e]
  rw [h2, ← h1, compactPair_eq, mul_sum, sum_div]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun u _ ↦ ?_
  ring

/-! ### The decoded rows of a node as `θ` series -/

/-- The first-stage vectors of the profile at the node `i`. -/
def pstAt (i : ℕ) : ℕ → ℕ := fun v ↦ residualKernel.profStage1 v i

/-- The parity of the Laurent slots of the residual row `k`: odd for the azimuthal one. -/
def kParity (k : ℕ) : ℕ := if k = 2 then 1 else 0

/-- The `θ` node `nπ/1224`. -/
abbrev thetaK (n : ℕ) : ℝ := thetaNode 612 n

end NavierStokes.Nonuniqueness.Determinant
