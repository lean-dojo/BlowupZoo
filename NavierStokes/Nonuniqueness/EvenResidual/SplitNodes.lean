/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.OperatorNodes
public import NavierStokes.Nonuniqueness.Determinant.ResidualSplitNodes
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2SplitSections

/-!
# The operator energy of an even field less a table as a split form of node values

For an even field `B` at a profile `A` and a table `p` with the parities of the velocity tables,
the energy `∫ ‖L_A φ + ∇π - tableField s p‖²` is `4π s³` times the split form of the node values
`X_{nik}` of the velocity tables less `p` and `Y_{nik}` of the quotient pressure tables at the
nodes `β_i = iπ/(2N)`, `θ_n = nπ/(2P)`, with the trapezoid weights `τ_i`, the pressure weights
`τ_i cos² β_i` and the mixed weights `S_{N-i}` (`integral_sq_fieldOperator_sub_eq_evSplitForm`).
At every `θ` node the inner form of the field with itself is the integral over `β ∈ [0, π/2]` of
the squared weighted frame components (`evSplitInner_eq_integral`), so it is nonnegative
(`evSplitInner_nonneg`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open CAS.Analysis
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients (fieldOperatorTrig fieldOperator
  integral_sq_fieldOperator_sub_eq_nodes)

variable {M L N₁ K₁ : ℕ} (B : DecayingCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N₁ K₁)

-- The tables at the degrees of the operator tables.
set_option hygiene false in
local notation "Tab" => TrigPoly2 (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) ℝ

/-- The values of the velocity tables less `p` at the nodes. -/
def evVelNodeVal (p : Fin 3 → Tab) (Nn P : ℕ) (n : Fin (P + 1)) (i : Fin (Nn + 1))
    (k : Fin 3) : ℝ :=
  (fieldOperatorTrig A B k - p k).eval (betaNode Nn i) (thetaNode P n)

/-- The values of the quotient pressure tables at the nodes. -/
def evPressNodeVal (Nn P : ℕ) (n : Fin (P + 1)) (i : Fin (Nn + 1)) (k : Fin 3) : ℝ :=
  (B.fieldPressureQuotientTrig (2 * M + 2) (2 * L) k).eval (betaNode Nn i) (thetaNode P n)

private theorem reverse_node {Nn : ℕ} (hN0 : 0 < Nn) {j : ℕ} (hj : j ≤ Nn) :
    Real.pi / 2 - j * Real.pi / (2 * Nn) = betaNode Nn (Nn - j) := by
  have hN : (Nn : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
  rw [betaNode, Nat.cast_sub hj]
  field_simp

variable {B A} {p : Fin 3 → Tab}

/-- A mixed sum over the reversed nodes as a sum over the nodes with the reversed weights. -/
private theorem mix_reverse {Nn : ℕ} (hN0 : 0 < Nn) (F : ℝ → ℝ) :
    ∑ j : Fin (Nn + 1), quarterSinWeight Nn j * F (Real.pi / 2 - j * Real.pi / (2 * Nn)) =
      ∑ i : Fin (Nn + 1), quarterSinWeight Nn (Nn - i) * F (betaNode Nn i) := by
  rw [← sum_quarterSinWeight_mul_reflect (Nn := Nn) (fun i ↦ F (betaNode Nn i))]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [reverse_node hN0 (Nat.lt_succ_iff.mp j.isLt)]

/-- **The operator energy less a table as a split form of node values.** -/
theorem integral_sq_fieldOperator_sub_eq_evSplitForm (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hp : VelocityParity p) {Nn P : ℕ}
    (hN' : N₁ + 2 * M + 4 ≤ Nn) (hLP : 2 * K₁ + 2 * L + 1 ≤ P) :
    ∫ x, ‖fieldOperator A B x - tableField B.scale p x‖ ^ 2 =
      4 * Real.pi * B.scale ^ 3 * splitForm (fun n : Fin (P + 1) ↦ quarterSinWeight P n)
        (splitTau Nn) (splitPress 1 Nn) (splitMix 1 Nn) (evVelNodeVal B A p Nn P)
        (evPressNodeVal B Nn P) (evVelNodeVal B A p Nn P) (evPressNodeVal B Nn P) := by
  have hP : 0 < P := by omega
  have hN : 2 * N₁ + 2 * M + 6 < 2 * Nn := by omega
  have hN0 : 0 < Nn := by omega
  rw [integral_sq_fieldOperator_sub_eq_nodes B A p hs hA hp hN hN' hP hLP]
  have hG : ∀ (k : Fin 3) (β θ : ℝ),
      (B.fieldPressureTrig (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) k).eval β θ =
        Real.cos β * (B.fieldPressureQuotientTrig (2 * M + 2) (2 * L) k).eval β θ :=
    fun k β θ ↦ B.eval_fieldPressureTrig (by omega) (by omega) le_rfl le_rfl k β θ
  have hX : ∀ β θ, (DecayingCoefficients.fieldCrossSubTrig B A p).eval β θ =
      ∑ k, (fieldOperatorTrig A B k - p k).eval β θ *
        (B.fieldPressureQuotientTrig (2 * M + 2) (2 * L) k).eval β θ := fun β θ ↦ by
    rw [DecayingCoefficients.eval_fieldCrossSubTrig]
  simp only [hG, hX]
  -- the cross sums over the reversed nodes
  have hmix : ∀ n : Fin (P + 1), ∑ j : Fin (Nn + 1), quarterSinWeight Nn j *
      ∑ k, (fieldOperatorTrig A B k - p k).eval (Real.pi / 2 - j * Real.pi / (2 * Nn))
          (n * Real.pi / (2 * P)) *
        (B.fieldPressureQuotientTrig (2 * M + 2) (2 * L) k).eval
          (Real.pi / 2 - j * Real.pi / (2 * Nn)) (n * Real.pi / (2 * P)) =
      ∑ i : Fin (Nn + 1), quarterSinWeight Nn (Nn - i) * ∑ k, evVelNodeVal B A p Nn P n i k *
        evPressNodeVal B Nn P n i k := fun n ↦
    mix_reverse hN0 (fun β ↦ ∑ k, (fieldOperatorTrig A B k - p k).eval β (n * Real.pi / (2 * P)) *
      (B.fieldPressureQuotientTrig (2 * M + 2) (2 * L) k).eval β (n * Real.pi / (2 * P)))
  have e2 : ∑ j : Fin (Nn + 1), ∑ n : Fin (P + 1), quarterSinWeight Nn j * quarterSinWeight P n *
      ∑ k, (fieldOperatorTrig A B k - p k).eval (Real.pi / 2 - j * Real.pi / (2 * Nn))
          (n * Real.pi / (2 * P)) *
        (B.fieldPressureQuotientTrig (2 * M + 2) (2 * L) k).eval
          (Real.pi / 2 - j * Real.pi / (2 * Nn)) (n * Real.pi / (2 * P)) =
      ∑ n : Fin (P + 1), quarterSinWeight P n * ∑ i : Fin (Nn + 1),
        quarterSinWeight Nn (Nn - i) * ∑ k, evVelNodeVal B A p Nn P n i k *
          evPressNodeVal B Nn P n i k := by
    rw [sum_comm]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [← hmix n, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [e2]
  unfold splitForm splitTau splitPress splitMix
  simp only [evVelNodeVal, evPressNodeVal, betaNode, thetaNode, one_pow, one_mul]
  rw [sum_comm]
  rw [show ∀ x y : ℝ, B.scale ^ 3 * (4 * Real.pi * (x + 2 * y)) =
    4 * Real.pi * B.scale ^ 3 * (x + 2 * y) from fun x y ↦ by ring]
  congr 1
  simp only [mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

/-! ### The inner forms at a node -/

/-- **The inner form at a `θ` node is an integral in `β`.** -/
theorem evSplitInner_eq_integral (hp : VelocityParity p) {Nn P : ℕ}
    (hN' : N₁ + 2 * M + 4 ≤ Nn) (n : Fin (P + 1)) :
    splitInner (splitTau Nn) (splitPress 1 Nn) (splitMix 1 Nn) (evVelNodeVal B A p Nn P)
        (evPressNodeVal B Nn P) (evVelNodeVal B A p Nn P) (evPressNodeVal B Nn P) n =
      ∫ β in (0 : ℝ)..(Real.pi / 2), ∑ k, ((fieldOperatorTrig A B k - p k).eval β (thetaNode P n) +
        1 * (B.fieldPressureTrig (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) k).eval β
          (thetaNode P n)) *
        ((fieldOperatorTrig A B k - p k).eval β (thetaNode P n) +
          1 * (B.fieldPressureTrig (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) k).eval β
            (thetaNode P n)) := by
  have hN : 2 * N₁ + 2 * M + 6 < 2 * Nn := by omega
  have hN0 : 0 < Nn := by omega
  have hv : VelocityParity fun k ↦ fieldOperatorTrig A B k - p k :=
    (B.fieldOperatorTrig_velocityParity A).sub hp
  have hg := fun k ↦ B.fieldPressureTrig_parityAtβ (Nβ := 2 * N₁ + 2 * M + 6)
    (Nθ := 2 * K₁ + 2 * L + 1) (by omega) (by omega) k
  have hq := fun k ↦ B.fieldPressureQuotientTrig_parityAtβ (Nβ := 2 * M + 2) (Nθ := 2 * L)
    le_rfl le_rfl k
  rw [integral_sum_split_eq_rule univ (fun k ↦ fieldOperatorTrig A B k - p k)
    (fun k ↦ fieldOperatorTrig A B k - p k)
    (fun k ↦ B.fieldPressureTrig (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) k)
    (fun k ↦ B.fieldPressureTrig (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) k)
    (fun k ↦ B.fieldPressureQuotientTrig (2 * M + 2) (2 * L) k)
    (fun k ↦ B.fieldPressureQuotientTrig (2 * M + 2) (2 * L) k)
    (fun k _ β θ ↦ B.eval_fieldPressureTrig (by omega) (by omega) le_rfl le_rfl k β θ)
    (fun k _ β θ ↦ B.eval_fieldPressureTrig (by omega) (by omega) le_rfl le_rfl k β θ)
    hN0 (by omega) (by omega) (by omega)
    (fun k _ ↦ ⟨true, hv.β₀ k, hv.β₀ k⟩) (fun k _ ↦ ⟨true, hv.βπ k, hv.βπ k⟩)
    (fun k _ ↦ ⟨true, (hg k).1, (hg k).1⟩) (fun k _ ↦ ⟨false, (hg k).2, (hg k).2⟩)
    (fun k _ ↦ ⟨true, hv.β₀ k, (hq k).1⟩) (fun k _ ↦ ⟨true, hv.βπ k, (hq k).2⟩)
    (fun k _ ↦ ⟨true, hv.β₀ k, (hq k).1⟩) (fun k _ ↦ ⟨true, hv.βπ k, (hq k).2⟩) 1 (thetaNode P n)]
  have hG : ∀ (k : Fin 3) (β θ : ℝ),
      (B.fieldPressureTrig (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) k).eval β θ =
        Real.cos β * (B.fieldPressureQuotientTrig (2 * M + 2) (2 * L) k).eval β θ :=
    fun k β θ ↦ B.eval_fieldPressureTrig (by omega) (by omega) le_rfl le_rfl k β θ
  have hmix := mix_reverse hN0 (fun β ↦ ∑ k, (fieldOperatorTrig A B k - p k).eval β
    (thetaNode P n) * (B.fieldPressureQuotientTrig (2 * M + 2) (2 * L) k).eval β (thetaNode P n))
  rw [hmix]
  simp only [hG]
  unfold splitInner splitTau splitPress splitMix
  simp only [evVelNodeVal, evPressNodeVal, betaNode, one_pow, one_mul]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

/-- With sufficient radial quadrature degree and the prescribed table parity, the split inner form
at every angular node is nonnegative: exact radial quadrature identifies it with an integral of
squared frame components. -/
theorem evSplitInner_nonneg (hp : VelocityParity p) {Nn P : ℕ}
    (hN' : N₁ + 2 * M + 4 ≤ Nn) (n : Fin (P + 1)) :
    0 ≤ splitInner (splitTau Nn) (splitPress 1 Nn) (splitMix 1 Nn) (evVelNodeVal B A p Nn P)
        (evPressNodeVal B Nn P) (evVelNodeVal B A p Nn P) (evPressNodeVal B Nn P) n := by
  have hN : 2 * N₁ + 2 * M + 6 < 2 * Nn := by omega
  have hN0 : 0 < Nn := by omega
  rw [evSplitInner_eq_integral hp hN' n]
  exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun β _ ↦
    sum_nonneg fun k _ ↦ mul_self_nonneg _

end NavierStokes.Nonuniqueness.EvenResidual
