/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGramSplit

/-!
# What a program for a stored odd field has to evaluate at a node

## Motivation

The mass Gram matrix of a family of stored odd fields is a node Gram matrix of six weighted
tables on the nodes of `[0, π/2]`, and (4.81) of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, p. 43) follows from approximations of their node values by rounded rows
(`Candidates/OddGramSplit.lean`, `Exact/OddFields/MassRows.lean`). The tables are
quotients by `cos β`. Which finite sums over the stored coefficient arrays are their values at
a node?

## The idea

Where `cos β ≠ 0`, a weighted table is `tan β` times the table of the frame component itself:
the weight `sin β / cos² β` meets the factor `cos β` of the physical field. The frame components
of the two parts are sums over the spherical columns. The radial component of the first column
is the column `0` of the radial array in the cosines `cos((2m+1)β)` times the scalar angular
basis, the radial component of the later part is the columns `l ≥ 1` in the sines
`sin((2m+2)β)`; the polar components are the same sums with the polar overwrite and the polar
angular basis; the first column has no swirl, and the swirl of the later part is the stored
swirl. At an interior node `a < N` of the rule the cosine does not vanish. So the numbers `W`
that a program approximates there are these column sums, with the factor `t a = tan(a π/(2N))`.
At the last node `β = π/2` the quotient by `cos β` is minus the derivative in `β`, so the value
of a weighted table is minus the `β`-derivative of the table of the component.

## Main results

* `eval_partWeightedVelocityTrig` (scope: all stored odd fields, all `β` with `cos β ≠ 0`): each
  of the six weighted tables is `sin β / cos β` times the table of its component.
* `eval_firstColumn_velocityTrig_zero`, `_one` (all stored odd fields, all `β`, `θ`): the radial
  and the polar component of the first column as sums over the columns of the stored arrays, of
  which only the column `0` contributes.
* `partNodeValue_eq_tan_mul` (all stored odd fields, all `N > 0`, all nodes `a < N`, all `b`):
  the node value of a weighted table is `tan(a π/(2N))` times the node value of the component.
* `eval_partWeightedVelocityTrig_pi_div_two`, `partNodeValue_last` (all stored odd fields, all
  `N > 0`, all `b`): at `β = π/2`, and so at the last node, the value is minus the
  `β`-derivative of the table of the component.
* `nodeFactor`, `nodeComponent`, `partNodeValue_eq_nodeFactor_mul` (all stored odd fields, all
  `N > 0`, all nodes): the node value is `nodeFactor N a · nodeComponent N P p a b`, the form
  `t a · W` that the bound from node approximations asks for.

## Relations

The quotient by `cos β` is `TrigPoly2.eval_divCosβ_mul_cos`, and its value at `β = π/2` is
PDEAtlas's `TrigPoly2.eval_pi_div_two_of_eval_mul_cos_β`. The two statements for the parts are
level 8's `FiniteRank.OddCoefficients.eval_weightedVelocityTrig`
(`Profile/FiniteRank/Odd/NodeFormulas.lean`) for the first column and
`eval_laterWeightedVelocityTrig` (`Candidates/OddGramSplit.lean`) for the later columns. The
split of the components by columns is `radialComponent_eq_add`, `polarComponent_eq_add`
(`Exact/Odd/ColumnSplit.lean`), and the components of the later part are
`eval_laterVelocityTrig_zero`, `_one`, `_two` (`Exact/Odd/SineTables.lean`).
`partNodeValue_eq_nodeFactor_mul` writes a node value as the factor `nodeFactor N` of the node
times a value that rounded rows approximate (`ColumnSums.lean`). Level 8 has the value
at `β = π/2` for its even layout
(`DecayingCoefficients.eval_weightedVelocityTrig_pi_div_two`, `Profile/FiniteRank/MassRule.lean`).

## What stays open

Nothing is enclosed here. The components and their `β`-derivatives at the last node are
written as sums over the spherical columns in `ColumnSums.lean` of this folder; there the
radial modes have the integer derivatives `(-1)^(m+1) (2m+1)` and `(-1)^(m+1) (2m+2)`. The
program that approximates the column sums at the nodes is `StagePrograms.lean`.

The two statements for the first column stand in the eigen-residual family in the closed forms
`f(β) cos θ` and `g(β) sin θ`: `EigenResidual.eval_firstVelocityTrig_zero`, `_one`
(`ExactCert/EigenResidual/ExactVars.lean`). That the first column has no swirl is
`EigenResidual.eval_firstVelocityTrig_two` there, and it is not stated again here. A module of
`Exact/` does not import that certificate family; one copy of the three belongs in `Exact/Odd/`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients)

variable {M L : ℕ} (B : CandidateCoefficients M L) {β : ℝ}

/-! ### The weighted tables where the cosine does not vanish -/

/-- **Each of the six weighted tables is `tan β` times the table of its component**, where
`cos β ≠ 0`: the table of level 8 for the first column (`p.1 = 0`), the table of the later
columns and the swirl otherwise. -/
theorem eval_partWeightedVelocityTrig (hc : Real.cos β ≠ 0) (θ : ℝ) (p : Fin 2 × Fin 3) :
    (B.partWeightedVelocityTrig p).eval β θ = Real.sin β / Real.cos β *
      (if p.1 = 0 then (B.firstColumn.velocityTrig p.2).eval β θ
        else (B.laterVelocityTrig p.2).eval β θ) := by
  unfold partWeightedVelocityTrig
  split_ifs
  · exact B.firstColumn.eval_weightedVelocityTrig hc θ p.2
  · exact B.eval_laterWeightedVelocityTrig hc θ p.2

/-! ### The components of the first column as sums over the stored arrays -/

/-- **The radial component of the first column** is the column `0` of the radial array in the
radial basis of the stored layout, times the scalar angular basis: the radial component of the
field minus that of the later columns. -/
theorem eval_firstColumn_velocityTrig_zero (β θ : ℝ) :
    (B.firstColumn.velocityTrig 0).eval β θ = ∑ l : Fin L, if l.val = 0 then
      radialEvaluation M l β (fun m ↦ B.radial m l) * scalarAngularBasis L l θ else 0 := by
  have h := B.radialComponent_eq_add β θ
  have h0 : (B.firstColumn.velocityTrig 0).eval β θ = B.firstColumn.radialComponent β θ := by
    rw [OddCoefficients.velocityTrig, Matrix.cons_val_zero, OddCoefficients.eval_radialTrig]
  rw [h0, eq_sub_of_add_eq h.symm, radialComponent, B.eval_laterVelocityTrig_zero,
    ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> simp

/-- **The polar component of the first column** is the column `0` of the polar overwrite in the
radial basis of the stored layout, times the polar angular basis: the polar component of the
field minus that of the later columns. -/
theorem eval_firstColumn_velocityTrig_one (β θ : ℝ) :
    (B.firstColumn.velocityTrig 1).eval β θ = ∑ l : Fin L, if l.val = 0 then
      radialEvaluation (M + 1) l β (fun m ↦ B.overwrittenPolar m l) * polarAngularBasis L l θ
        else 0 := by
  have h := B.polarComponent_eq_add β θ
  have h0 : (B.firstColumn.velocityTrig 1).eval β θ = B.firstColumn.polarComponent β θ := by
    rw [OddCoefficients.velocityTrig, Matrix.cons_val_one, Matrix.cons_val_zero,
      OddCoefficients.eval_polarTrig]
  rw [h0, eq_sub_of_add_eq h.symm, polarComponent, B.eval_laterVelocityTrig_one,
    ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> simp

/-! ### The node values -/

/-- **The value of a weighted table at an interior node of the rule.** For `N > 0`, a node
`a < N` and every `b`, the node value of the weighted table `p` is `tan(a π/(2N))` times the
value of the table of the component at the node: the factor of an interior node is
`sin(a π/(2N)) / cos(a π/(2N))`. -/
theorem partNodeValue_eq_tan_mul {N P : ℕ} (p : Fin 2 × Fin 3) (a : Fin (N + 1))
    (ha : a.val < N) (b : Fin (P + 1)) :
    B.partNodeValue N P p a b =
      Real.sin (a * Real.pi / (2 * N)) / Real.cos (a * Real.pi / (2 * N)) *
        (if p.1 = 0 then
          (B.firstColumn.velocityTrig p.2).eval (a * Real.pi / (2 * N)) (b * Real.pi / (2 * P))
        else (B.laterVelocityTrig p.2).eval (a * Real.pi / (2 * N)) (b * Real.pi / (2 * P))) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt ha
  have haN : ((a : ℕ) : ℝ) < N := by exact_mod_cast ha
  have hc : Real.cos (a * Real.pi / (2 * N)) ≠ 0 := by
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · have h0 : (0 : ℝ) ≤ a * Real.pi / (2 * N) := by positivity
      linarith [Real.pi_pos]
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
  exact B.eval_partWeightedVelocityTrig hc _ p

/-- **The value of a weighted table at `β = π/2`** is minus the `β`-derivative of the table of
its component: the quotient by `cos β` is a derivative there, and `sin(π/2) = 1`. -/
theorem eval_partWeightedVelocityTrig_pi_div_two (θ : ℝ) (p : Fin 2 × Fin 3) :
    (B.partWeightedVelocityTrig p).eval (Real.pi / 2) θ =
      -(if p.1 = 0 then (dβ (B.firstColumn.velocityTrig p.2)).eval (Real.pi / 2) θ
        else (dβ (B.laterVelocityTrig p.2)).eval (Real.pi / 2) θ) := by
  unfold partWeightedVelocityTrig
  split_ifs
  · rw [OddCoefficients.weightedVelocityTrig, eval_resize (by omega) (by omega), eval_mul,
      eval_sinβ, Real.sin_pi_div_two, one_mul]
    exact eval_pi_div_two_of_eval_mul_cos_β
      (eval_divCosβ_mul_cos _ (B.firstColumn.velocityTrig_coeff_of_even p.2)) θ
  · rw [laterWeightedVelocityTrig, eval_resize (by omega) (by omega), eval_mul, eval_sinβ,
      Real.sin_pi_div_two, one_mul]
    exact eval_pi_div_two_of_eval_mul_cos_β
      (eval_divCosβ_mul_cos _ (B.laterVelocityTrig_coeff_of_even p.2)) θ

/-- **The value of a weighted table at the last node of the rule.** For `N > 0` and every `b`,
the node value at `a = N`, where `β = π/2`, is minus the `β`-derivative of the table of the
component at the node. With `partNodeValue_eq_tan_mul` this gives the node value at every
node as a factor times a value, with the factor `1` at the last node. -/
theorem partNodeValue_last {N P : ℕ} (hN : 0 < N) (p : Fin 2 × Fin 3) (b : Fin (P + 1)) :
    B.partNodeValue N P p (Fin.last N) b =
      -(if p.1 = 0 then
        (dβ (B.firstColumn.velocityTrig p.2)).eval (Real.pi / 2) (b * Real.pi / (2 * P))
      else (dβ (B.laterVelocityTrig p.2)).eval (Real.pi / 2) (b * Real.pi / (2 * P))) := by
  have hβ : ((Fin.last N : Fin (N + 1)) : ℝ) * Real.pi / (2 * N) = Real.pi / 2 := by
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [Fin.val_last]
    field_simp
  unfold partNodeValue
  rw [hβ]
  exact B.eval_partWeightedVelocityTrig_pi_div_two _ p

/-! ### The two factors of a node value -/

/-- The factor `t a` of the node values of the weighted tables: `tan(a π/(2N))` at the interior
nodes `a < N` and `1` at the last node. -/
def nodeFactor (N : ℕ) (a : Fin (N + 1)) : ℝ :=
  if a.val < N then Real.sin (a * Real.pi / (2 * N)) / Real.cos (a * Real.pi / (2 * N)) else 1

/-- The number `W` that a program has to approximate at the node `(a, b)` for the table `p`: the
value of the table of the component at an interior node, and minus its `β`-derivative at the
last node `β = π/2`. -/
def nodeComponent (N P : ℕ) (p : Fin 2 × Fin 3) (a : Fin (N + 1)) (b : Fin (P + 1)) : ℝ :=
  if a.val < N then
    (if p.1 = 0 then
      (B.firstColumn.velocityTrig p.2).eval (a * Real.pi / (2 * N)) (b * Real.pi / (2 * P))
    else (B.laterVelocityTrig p.2).eval (a * Real.pi / (2 * N)) (b * Real.pi / (2 * P)))
  else
    -(if p.1 = 0 then
      (dβ (B.firstColumn.velocityTrig p.2)).eval (Real.pi / 2) (b * Real.pi / (2 * P))
    else (dβ (B.laterVelocityTrig p.2)).eval (Real.pi / 2) (b * Real.pi / (2 * P)))

/-- **The node value of a weighted table at every node of the rule**: for `N > 0`,
`partNodeValue N P p a b = nodeFactor N a · nodeComponent N P p a b`. For the mass rule this
is the hypothesis `hW` of the bounds from rounded rows (`partNodeValue_eq_massNodeT_mul`,
`ColumnSums.lean`). -/
theorem partNodeValue_eq_nodeFactor_mul {N P : ℕ} (hN : 0 < N) (p : Fin 2 × Fin 3)
    (a : Fin (N + 1)) (b : Fin (P + 1)) :
    B.partNodeValue N P p a b = nodeFactor N a * B.nodeComponent N P p a b := by
  by_cases ha : a.val < N
  · rw [nodeFactor, nodeComponent, ite_eq_left ha, ite_eq_left ha]
    exact B.partNodeValue_eq_tan_mul p a ha b
  · have hlast : a = Fin.last N := Fin.ext (by
      have := a.isLt
      rw [Fin.val_last]
      omega)
    subst hlast
    rw [nodeFactor, nodeComponent, ite_eq_right ha, ite_eq_right ha, one_mul]
    exact B.partNodeValue_last hN p b

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients
