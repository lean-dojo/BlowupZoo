/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.StageValues
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassBound

/-!
# The six tables of a stored odd field as sums over the spherical columns

## Motivation

The mass Gram matrix of the 25 odd inverse fields is behind (4.81) of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 43-44). The kernel programs of
`Exact/OddFields/StagePrograms.lean` work column by column. Are the six tables of a stored odd
field at a node of the mass rule the sums over the spherical columns that
`Exact/OddFields/StageValues.lean` defines, and is the polar column sum the sum that the program
forms from the radial array?

## The idea

A table of a frame component is a sum over the columns `l` of a function of `β` times a
function of `θ`. The function of `β` is the column sum `columnValue`, the function of `θ` is
`columnAngular`, and the mask `partMask` selects the columns of the part: the column `0` for the
first column of the radial and the polar component, the columns `l ≥ 1` for the later part, and
all columns of the swirl in the later part.

The polar array is the divergence overwrite of the radial one. So the polar column sum is
`-1/μ_l` times the radial coefficients against the compactified divergence of the radial modes,
and four times this divergence is a combination of three cosines or three sines with integer
weights.

At `β = π/2` the mass rule takes the `β`-derivative of a table. The derivative of a table is
the derivative of its value, and a derivative is unique, so it is the sum of the derivatives of
the column sums. The radial modes have integer derivatives at `π/2`. The compactified divergence
`sin(2β)/2 · f' + (3 + cos 2β)/2 · f` of every function `f` has derivative
`-f'(π/2) + f'(π/2) = 0` at `π/2`, so the polar column sum has derivative zero there.

## Main results

* `hasDerivAt_radialDivergence_pi_div_two` (scope: all `f` that are differentiable at `π/2` with
  a derivative that is differentiable there): the compactified divergence has derivative zero at
  `π/2`. `hasDerivAt_radialDivergence_radialMode` (all `l`, `m`): the case of a radial mode.
* `sum_partMask_mul`, `sum_partMask_two_mul` (all `L`, both parts, all summands): a sum against
  the mask.
* `CandidateCoefficients.four_mul_radialDivergence_radialMode` (all `l`, `m`, `β`): four times
  the divergence of a radial mode is `fourDivergence`.
* `CandidateCoefficients.radialModeDerivative_pi_div_two` (all `l`, `m`): the derivative of a
  radial mode at `π/2` is `(-1)^(m+1) (2m+1)` or `(-1)^(m+1) (2m+2)`.
* `CandidateCoefficients.columnValue_one_eq` (all stored odd fields, all `l`, `β`): the polar
  column sum through the divergence of the radial modes.
* `CandidateCoefficients.eval_part_velocityTrig` (all stored odd fields, all six tables, all
  `β`, `θ`): each table is a sum over the columns of its part.
* `CandidateCoefficients.hasDerivAt_columnValue` (all stored odd fields, all components, all
  columns): the column sum has the derivative `columnDeriv` at `π/2`.
* `CandidateCoefficients.eval_dβ_part_velocityTrig_pi_div_two` (all stored odd fields, all six
  tables, all `θ`): the `β`-derivative of each table at `π/2`.
* `CandidateCoefficients.nodeComponent_eq_sum` (all stored odd fields, all `N`, `P`, all nodes):
  the numbers `nodeComponent` as sums over the columns.
* `CandidateCoefficients.massNodeValue_eq_sum`, `partNodeValue_eq_massNodeT_mul` (all stored odd
  fields with 300 by 150 modes, the rule with 303 and 612 intervals, all nodes): the six tables
  at the nodes of the mass rule, and the weighted tables as `massNodeT a` times them.

## Relations

Uses `eval_firstColumn_velocityTrig_zero`, `_one`, `nodeComponent`, `nodeFactor`,
`partNodeValue_eq_nodeFactor_mul` (`Exact/OddFields/NodeFormulas.lean`),
`eval_laterVelocityTrig_zero`, `_one`, `_two` (`Exact/Odd/SineTables.lean`), `firstColumn`
(`Exact/Odd/ColumnSplit.lean`), `OddCoefficients.eval_swirlTrig`
(`Profile/FiniteRank/Odd/Trig.lean`), `radialEvaluation_divergenceColumn`,
`radialDivergence_oddCosineMode`, `radialDivergence_evenSineMode`, `hasDerivAt_radialMode`,
`hasDerivAt_radialEvaluation` (`Profile/Eigenpair/RadialReconstruction.lean`), PDEAtlas's
`TrigPoly2.hasDerivAt_eval_β`, and level 8's `massNodeT` (`Profile/FiniteRank/MassBound.lean`).
The definitions are in `Exact/OddFields/StageValues.lean`. `StageSound.lean` of this folder uses
`massNodeValue_eq_sum`, `columnValue_one_eq`, `four_mul_radialDivergence_radialMode` and
`radialModeDerivative_pi_div_two`. `partNodeValue_eq_massNodeT_mul` is the hypothesis `hW` of
`FiniteRank.sum_sum_mul_mul_le_rowGramOf_of_eq_mul_nodeGramOf`
(`Exact/FiniteRank/MassRowForms.lean`) with `W j = (F j).massNodeValue`. The even twin of
`partNodeValue_eq_massNodeT_mul` is `DecayingCoefficients.eval_weightedVelocityTrig_massNode`
(`Exact/Trial/MassRows.lean`). The even layout has no twin of `massNodeValue_eq_sum`: level 8's
`approxEval_radialTrig`, `approxEval_polarTrig`, `approxEval_swirlTrig` write its tables as sums
over the columns. That the first column has no swirl is `firstColumn_swirlComponent`
(`Exact/Candidates/OddGramSplit.lean`); the certificate family of the eigen-residual has it for
the table (`EigenResidual.eval_firstVelocityTrig_two`), in a module that `Exact/` does not
import.

## What stays open

Nothing is evaluated or enclosed here. The statements about the programs are in
`StageSound.lean`, the Gram numbers of the angular parts in `AngularGram.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

/-- **The compactified radial divergence has derivative zero at `π/2`.** For every `f` that is
differentiable at `π/2` and whose derivative is differentiable there, the function
`sin(2β)/2 · f'(β) + (3 + cos 2β)/2 · f(β)` has the derivative `-f'(π/2) + f'(π/2) = 0` at
`β = π/2`. The proof is the product rule, with `sin π = 0` and `cos π = -1`. -/
theorem hasDerivAt_radialDivergence_pi_div_two {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (Real.pi / 2))
    (hf' : DifferentiableAt ℝ (deriv f) (Real.pi / 2)) :
    HasDerivAt (radialDivergence f) 0 (Real.pi / 2) := by
  have hπ : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  have hs : HasDerivAt (fun β : ℝ ↦ Real.sin (2 * β) / 2)
      (Real.cos (2 * (Real.pi / 2)) * (2 * 1) / 2) (Real.pi / 2) :=
    ((hasDerivAt_id (Real.pi / 2)).const_mul (2 : ℝ)).sin.div_const 2
  have hc : HasDerivAt (fun β : ℝ ↦ (3 + Real.cos (2 * β)) / 2)
      ((0 + -Real.sin (2 * (Real.pi / 2)) * (2 * 1)) / 2) (Real.pi / 2) :=
    ((hasDerivAt_const (Real.pi / 2) (3 : ℝ)).add
      ((hasDerivAt_id (Real.pi / 2)).const_mul (2 : ℝ)).cos).div_const 2
  have h : HasDerivAt (radialDivergence f)
      (Real.cos (2 * (Real.pi / 2)) * (2 * 1) / 2 * deriv f (Real.pi / 2) +
          Real.sin (2 * (Real.pi / 2)) / 2 * deriv (deriv f) (Real.pi / 2) +
        ((0 + -Real.sin (2 * (Real.pi / 2)) * (2 * 1)) / 2 * f (Real.pi / 2) +
          (3 + Real.cos (2 * (Real.pi / 2))) / 2 * deriv f (Real.pi / 2)))
      (Real.pi / 2) :=
    (hs.mul hf'.hasDerivAt).add (hc.mul hf.hasDerivAt)
  refine h.congr_deriv ?_
  rw [hπ, Real.sin_pi, Real.cos_pi]
  ring

namespace Eigenpair

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients massNodeT)

/-! ### The radial modes at `π/2` -/

/-- The even sine mode `sin((2m+2)β)` has the derivative `(2m+2) cos((2m+2)β)`, at every `β`. It
is the radial mode of the later columns, so this is `hasDerivAt_radialMode` on that branch. -/
theorem hasDerivAt_evenSineMode (m : ℕ) (β : ℝ) :
    HasDerivAt (evenSineMode m)
      ((2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 2) * β)) β := by
  have h := hasDerivAt_radialMode evenSineBranch m β
  rwa [radialMode_evenSineBranch, radialModeDerivative,
    ite_eq_right evenSineBranch_ne_zero] at h

/-- The derivative of a radial mode is differentiable, for every column `l` and every `m`: it
is a multiple of a sine or of a cosine of a multiple of `β`. -/
theorem differentiable_radialModeDerivative (l m : ℕ) :
    Differentiable ℝ (radialModeDerivative l m) := by
  by_cases hl : l = 0
  · have h : radialModeDerivative l m =
        fun β ↦ -(2 * (m : ℝ) + 1) * Real.sin ((2 * (m : ℝ) + 1) * β) := by
      funext β
      rw [radialModeDerivative, ite_eq_left hl]
    rw [h]
    fun_prop
  · have h : radialModeDerivative l m =
        fun β ↦ (2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 2) * β) := by
      funext β
      rw [radialModeDerivative, ite_eq_right hl]
    rw [h]
    fun_prop

/-- **The compactified divergence of a radial mode has derivative zero at `π/2`**, for every
column `l` and every `m`. It is `hasDerivAt_radialDivergence_pi_div_two` for the mode, whose
derivative is `radialModeDerivative`. -/
theorem hasDerivAt_radialDivergence_radialMode (l m : ℕ) :
    HasDerivAt (radialDivergence (radialMode l m)) 0 (Real.pi / 2) := by
  refine hasDerivAt_radialDivergence_pi_div_two
    (hasDerivAt_radialMode l m (Real.pi / 2)).differentiableAt ?_
  rw [show deriv (radialMode l m) = radialModeDerivative l m from
    funext fun t ↦ (hasDerivAt_radialMode l m t).deriv]
  exact (differentiable_radialModeDerivative l m).differentiableAt

/-! ### Sums against the mask of a part -/

/-- **A sum over the columns against the mask of a part of the radial or the polar component**
is the term of the column `0` for the part `0` and the sum over the columns `l ≥ 1` for the
other part. The proof reads the mask column by column. -/
theorem sum_partMask_mul {L : ℕ} {c : Fin 3} (hc : c ≠ 2) (i : Fin 2) (f : Fin L → ℝ) :
    ∑ l : Fin L, partMask i c l * f l =
      if i = 0 then (∑ l : Fin L, if l.val = 0 then f l else 0)
      else (∑ l : Fin L, if l.val = 0 then 0 else f l) := by
  by_cases hi : i = 0
  · rw [ite_eq_left hi]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [partMask, ite_eq_right hc, ite_eq_left hi]
    split_ifs <;> simp
  · rw [ite_eq_right hi]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [partMask, ite_eq_right hc, ite_eq_right hi]
    split_ifs <;> simp

/-- **A sum over the columns against the mask of a part of the swirl** is zero for the part `0`
and the whole sum for the other part: the first column has no swirl. -/
theorem sum_partMask_two_mul {L : ℕ} (i : Fin 2) (f : Fin L → ℝ) :
    ∑ l : Fin L, partMask i 2 l * f l = if i = 0 then 0 else ∑ l : Fin L, f l := by
  by_cases hi : i = 0
  · rw [ite_eq_left hi]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [partMask, ite_eq_left (rfl : (2 : Fin 3) = 2), ite_eq_left hi, zero_mul]
  · rw [ite_eq_right hi]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [partMask, ite_eq_left (rfl : (2 : Fin 3) = 2), ite_eq_right hi, one_mul]

/-! ### The closed forms of the radial modes -/

/-- **Four times the compactified divergence of a radial mode in closed form**, for every column
`l`, every `m` and every `β`: `6 cos((2m+1)β) + (2m+2) cos((2m+3)β) - 2m cos((2m-1)β)` in the
first column and `6 sin((2m+2)β) + (2m+3) sin((2m+4)β) - (2m+1) sin(2mβ)` in the later ones.
These are `radialDivergence_oddCosineMode` and `radialDivergence_evenSineMode` times four. -/
theorem four_mul_radialDivergence_radialMode (l m : ℕ) (β : ℝ) :
    4 * radialDivergence (radialMode l m) β = fourDivergence (decide (l = 0)) m β := by
  by_cases hl : l = 0
  · have hmode : radialMode l m = oddCosineMode m := by
      funext t
      rw [radialMode, ite_eq_left hl]
    rw [hmode, radialDivergence_oddCosineMode, decide_eq_true hl, fourDivergence,
      ite_eq_left (rfl : true = true)]
    simp only [oddCosineMode, Nat.cast_add, Nat.cast_one]
    rw [show (2 * ((m : ℝ) + 1) + 1) * β = (2 * (m : ℝ) + 3) * β by ring]
    ring
  · rw [radialMode_of_ne_zero hl, radialDivergence_evenSineMode, decide_eq_false hl,
      fourDivergence, ite_eq_right (by decide : ¬false = true)]
    simp only [evenSineMode, Nat.cast_add, Nat.cast_one]
    rw [show (2 * ((m : ℝ) + 1) + 2) * β = (2 * (m : ℝ) + 4) * β by ring]
    ring

/-- **The derivative of a radial mode at `π/2` is an integer**, for every column `l` and every
`m`: `(-1)^(m+1) (2m+1)` in the first column and `(-1)^(m+1) (2m+2)` in the later ones. The
proof is `sin((2m+1)π/2) = cos(mπ) = (-1)^m` and `cos((m+1)π) = (-1)^(m+1)`. -/
theorem radialModeDerivative_pi_div_two (l m : ℕ) :
    radialModeDerivative l m (Real.pi / 2) =
      (-1) ^ (m + 1) * (if l = 0 then 2 * (m : ℝ) + 1 else 2 * (m : ℝ) + 2) := by
  by_cases hl : l = 0
  · rw [radialModeDerivative, ite_eq_left hl, ite_eq_left hl,
      show (2 * (m : ℝ) + 1) * (Real.pi / 2) = (m : ℝ) * Real.pi + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    ring
  · rw [radialModeDerivative, ite_eq_right hl, ite_eq_right hl,
      show (2 * (m : ℝ) + 2) * (Real.pi / 2) = ((m + 1 : ℕ) : ℝ) * Real.pi from
        (by push_cast; ring),
      Real.cos_nat_mul_pi]
    ring

namespace CandidateCoefficients

variable {M L : ℕ} (B : CandidateCoefficients M L)

/-! ### The polar column sum -/

/-- **The polar column sum is `-1/μ_l` times the radial array against the divergence of the
radial modes**, for every stored odd field, every column `l` and every `β`. The polar overwrite
is `-1/μ_l` times the divergence stencil of the radial column, and each column of the stencil
evaluates to the divergence of its mode (`radialEvaluation_divergenceColumn`). -/
theorem columnValue_one_eq (l : Fin L) (β : ℝ) :
    B.columnValue 1 l β = -(angularEigenvalue l)⁻¹ *
      ∑ m : Fin M, B.radial m l * radialDivergence (radialMode l m) β := by
  have h : B.columnValue 1 l β =
      radialEvaluation (M + 1) l β (polarCoefficients (fun k ↦ B.radial k l) l) := rfl
  rw [h, polarCoefficients, _root_.map_smul, smul_eq_mul, divergenceCoefficients,
    _root_.map_sum]
  simp only [_root_.map_smul, smul_eq_mul, radialEvaluation_divergenceColumn]

/-! ### The six tables -/

/-- **Each of the six tables is a sum over the columns of its part**, for every stored odd
field and every `β`, `θ`: the column sum `columnValue` times the angular part `columnAngular`,
with the mask `partMask` of the part. The radial and the polar tables are the sums of
`NodeFormulas.lean` and `SineTables.lean`; the first column has no swirl, and the swirl of the
later part is the stored swirl with the two sums exchanged. -/
theorem eval_part_velocityTrig (p : Fin 2 × Fin 3) (β θ : ℝ) :
    (if p.1 = 0 then (B.firstColumn.velocityTrig p.2).eval β θ
      else (B.laterVelocityTrig p.2).eval β θ) =
      ∑ l : Fin L, partMask p.1 p.2 l * B.columnValue p.2 l β * columnAngular L p.2 l θ := by
  have h0 : (if p.1 = 0 then (B.firstColumn.velocityTrig 0).eval β θ
        else (B.laterVelocityTrig 0).eval β θ) =
      ∑ l : Fin L, partMask p.1 0 l * (B.columnValue 0 l β * columnAngular L 0 l θ) := by
    rw [sum_partMask_mul (c := 0) (by decide) p.1, B.eval_firstColumn_velocityTrig_zero,
      B.eval_laterVelocityTrig_zero]
    rfl
  have h1 : (if p.1 = 0 then (B.firstColumn.velocityTrig 1).eval β θ
        else (B.laterVelocityTrig 1).eval β θ) =
      ∑ l : Fin L, partMask p.1 1 l * (B.columnValue 1 l β * columnAngular L 1 l θ) := by
    rw [sum_partMask_mul (c := 1) (by decide) p.1, B.eval_firstColumn_velocityTrig_one,
      B.eval_laterVelocityTrig_one]
    rfl
  have h2 : (if p.1 = 0 then (B.firstColumn.velocityTrig 2).eval β θ
        else (B.laterVelocityTrig 2).eval β θ) =
      ∑ l : Fin L, partMask p.1 2 l * (B.columnValue 2 l β * columnAngular L 2 l θ) := by
    have hfirst : (B.firstColumn.velocityTrig 2).eval β θ = 0 := by
      rw [show B.firstColumn.velocityTrig 2 = B.firstColumn.swirlTrig from rfl,
        OddCoefficients.eval_swirlTrig, B.firstColumn_swirlComponent]
    have hlater : (B.laterVelocityTrig 2).eval β θ =
        ∑ l : Fin L, B.columnValue 2 l β * columnAngular L 2 l θ := by
      rw [B.eval_laterVelocityTrig_two, swirlComponent, sum_comm]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [show B.columnValue 2 l β = ∑ m : Fin M, B.swirl m l * evenSineMode m β from rfl,
        show columnAngular L 2 l θ = evenSineMode l θ from rfl, sum_mul]
    rw [sum_partMask_two_mul, hfirst, hlater]
  have h : ∀ c : Fin 3, (if p.1 = 0 then (B.firstColumn.velocityTrig c).eval β θ
      else (B.laterVelocityTrig c).eval β θ) =
      ∑ l : Fin L, partMask p.1 c l * (B.columnValue c l β * columnAngular L c l θ) := by
    intro c
    fin_cases c
    exacts [h0, h1, h2]
  exact (h p.2).trans (sum_congr rfl fun l _ ↦ (mul_assoc _ _ _).symm)

/-! ### The derivatives at `π/2` -/

/-- **The column sum has the derivative `columnDeriv` at `β = π/2`**, for every stored odd
field, every component and every column. The radial and the swirl sum are differentiated term
by term. The polar sum is a combination of the divergences of the radial modes
(`columnValue_one_eq`), each of which has derivative zero at `π/2`. -/
theorem hasDerivAt_columnValue (c : Fin 3) (l : Fin L) :
    HasDerivAt (B.columnValue c l) (B.columnDeriv c l) (Real.pi / 2) := by
  have h0 : HasDerivAt (fun t ↦ radialEvaluation M l t (fun m ↦ B.radial m l))
      (∑ m : Fin M, B.radial m l * radialModeDerivative l m (Real.pi / 2)) (Real.pi / 2) :=
    hasDerivAt_radialEvaluation M l (fun m ↦ B.radial m l) (Real.pi / 2)
  have hsum : HasDerivAt
      (fun t ↦ ∑ m : Fin M, B.radial m l * radialDivergence (radialMode l m) t)
      (∑ m : Fin M, B.radial m l * 0) (Real.pi / 2) :=
    HasDerivAt.fun_sum fun (m : Fin M) _ ↦
      (hasDerivAt_radialDivergence_radialMode l m).const_mul (B.radial m l)
  have h1 : HasDerivAt (fun t ↦ -(angularEigenvalue l)⁻¹ *
        ∑ m : Fin M, B.radial m l * radialDivergence (radialMode l m) t) 0 (Real.pi / 2) := by
    refine (hsum.const_mul (-(angularEigenvalue l)⁻¹)).congr_deriv ?_
    simp
  have h1' : HasDerivAt (B.columnValue 1 l) 0 (Real.pi / 2) := by
    rw [show B.columnValue 1 l = fun t ↦ -(angularEigenvalue l)⁻¹ *
        ∑ m : Fin M, B.radial m l * radialDivergence (radialMode l m) t from
      funext fun t ↦ B.columnValue_one_eq l t]
    exact h1
  have h2 : HasDerivAt (fun t ↦ ∑ m : Fin M, B.swirl m l * evenSineMode m t)
      (∑ m : Fin M, B.swirl m l *
        ((2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 2) * (Real.pi / 2)))) (Real.pi / 2) :=
    HasDerivAt.fun_sum fun (m : Fin M) _ ↦
      (hasDerivAt_evenSineMode m (Real.pi / 2)).const_mul (B.swirl m l)
  fin_cases c
  exacts [h0, h1', h2]

/-- **The `β`-derivative of each of the six tables at `β = π/2`**, for every stored odd field
and every `θ`, is the sum over the columns of its part of `columnDeriv` times the angular part.
The value of the derivative table is the derivative of the value of the table
(`TrigPoly2.hasDerivAt_eval_β`), the table is the sum of `eval_part_velocityTrig`, and a
derivative is unique. -/
theorem eval_dβ_part_velocityTrig_pi_div_two (p : Fin 2 × Fin 3) (θ : ℝ) :
    (if p.1 = 0 then (dβ (B.firstColumn.velocityTrig p.2)).eval (Real.pi / 2) θ
      else (dβ (B.laterVelocityTrig p.2)).eval (Real.pi / 2) θ) =
      ∑ l : Fin L, partMask p.1 p.2 l * B.columnDeriv p.2 l * columnAngular L p.2 l θ := by
  have key : ∀ T : TrigPoly2 (2 * M + 3) (2 * L) ℝ,
      (∀ t, T.eval t θ = ∑ l : Fin L,
        partMask p.1 p.2 l * B.columnValue p.2 l t * columnAngular L p.2 l θ) →
      (dβ T).eval (Real.pi / 2) θ =
        ∑ l : Fin L, partMask p.1 p.2 l * B.columnDeriv p.2 l * columnAngular L p.2 l θ := by
    intro T hT
    have hd := hasDerivAt_eval_β T (Real.pi / 2) θ
    rw [show (fun t ↦ T.eval t θ) = fun t ↦ ∑ l : Fin L,
        partMask p.1 p.2 l * B.columnValue p.2 l t * columnAngular L p.2 l θ from
      funext hT] at hd
    have hs : HasDerivAt (fun t ↦ ∑ l : Fin L,
          partMask p.1 p.2 l * B.columnValue p.2 l t * columnAngular L p.2 l θ)
        (∑ l : Fin L, partMask p.1 p.2 l * B.columnDeriv p.2 l * columnAngular L p.2 l θ)
        (Real.pi / 2) :=
      HasDerivAt.fun_sum fun (l : Fin L) _ ↦
        ((B.hasDerivAt_columnValue p.2 l).const_mul _).mul_const _
    exact hd.unique hs
  by_cases hi : p.1 = 0
  · rw [ite_eq_left hi]
    refine key _ fun t ↦ ?_
    have h := B.eval_part_velocityTrig p t θ
    rwa [ite_eq_left hi] at h
  · rw [ite_eq_right hi]
    refine key _ fun t ↦ ?_
    have h := B.eval_part_velocityTrig p t θ
    rwa [ite_eq_right hi] at h

/-! ### The tables at the nodes -/

/-- **The numbers `nodeComponent` as sums over the columns**, for every stored odd field, every
`N`, `P` and every node `(a, b)`: at an interior node `a < N` the column sums at `a π/(2N)`, at
the last node minus their `β`-derivatives at `π/2`, times the angular parts at `b π/(2P)`. The
two cases are `eval_part_velocityTrig` and `eval_dβ_part_velocityTrig_pi_div_two`. -/
theorem nodeComponent_eq_sum {N P : ℕ} (p : Fin 2 × Fin 3) (a : Fin (N + 1))
    (b : Fin (P + 1)) :
    B.nodeComponent N P p a b = ∑ l : Fin L, partMask p.1 p.2 l *
      (if a.val < N then B.columnValue p.2 l (a * Real.pi / (2 * N))
        else -B.columnDeriv p.2 l) *
      columnAngular L p.2 l (b * Real.pi / (2 * P)) := by
  by_cases ha : a.val < N
  · rw [nodeComponent, ite_eq_left ha, B.eval_part_velocityTrig p]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [ite_eq_left ha]
  · rw [nodeComponent, ite_eq_right ha, B.eval_dβ_part_velocityTrig_pi_div_two p,
      ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [ite_eq_right ha]
    ring

/-- **The six tables at the nodes of the mass rule** with 303 and 612 intervals, for every
stored odd field with 300 by 150 modes and every node: the sum over the columns of the part of
`massColumn` times the angular part at `b π/1224`. It is `nodeComponent_eq_sum` for `N = 303`,
`P = 612`, with the sign of `massNodeValue` at the last row. -/
theorem massNodeValue_eq_sum (B : CandidateCoefficients 300 150) (p : Fin 2 × Fin 3)
    (a : Fin 304) (b : Fin 613) :
    B.massNodeValue p a b = ∑ l : Fin 150, partMask p.1 p.2 l * B.massColumn p.2 l a *
      columnAngular 150 p.2 l ((b : ℕ) * Real.pi / (2 * 612)) := by
  have hc : B.nodeComponent 303 612 p a b = ∑ l : Fin 150, partMask p.1 p.2 l *
      (if (a : ℕ) < 303 then B.columnValue p.2 l ((a : ℕ) * Real.pi / (2 * 303))
        else -B.columnDeriv p.2 l) *
      columnAngular 150 p.2 l ((b : ℕ) * Real.pi / (2 * 612)) :=
    B.nodeComponent_eq_sum (N := 303) (P := 612) p a b
  by_cases ha : (a : ℕ) = 303
  · have hlt : ¬(a : ℕ) < 303 := by omega
    rw [massNodeValue, ite_eq_left ha, hc, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [ite_eq_right hlt, massColumn, ite_eq_left ha]
    ring
  · have hlt : (a : ℕ) < 303 := by
      have := a.isLt
      omega
    rw [massNodeValue, ite_eq_right ha, hc]
    refine sum_congr rfl fun l _ ↦ ?_
    rewrite [ite_eq_left hlt, massColumn, ite_eq_right ha]
    rfl

/-- **The weighted tables at the nodes of the mass rule are `massNodeT a` times
`massNodeValue`**, for every stored odd field with 300 by 150 modes and every node. This is the
hypothesis `hW` of `FiniteRank.sum_sum_mul_mul_le_rowGramOf_of_eq_mul_nodeGramOf`
(`Exact/FiniteRank/MassRowForms.lean`), with level 8's factor. It is
`partNodeValue_eq_nodeFactor_mul` for `N = 303`: the factor is `0` at `a = 0`, the tangent at
`0 < a < 303`, and at `a = 303` it is `1` where `massNodeT` is `-1` and `massNodeValue` is
minus `nodeComponent`. -/
theorem partNodeValue_eq_massNodeT_mul (B : CandidateCoefficients 300 150) (p : Fin 2 × Fin 3)
    (a : Fin (303 + 1)) (b : Fin (612 + 1)) :
    B.partNodeValue 303 612 p a b =
      NavierStokes.Nonuniqueness.FiniteRank.massNodeT a * B.massNodeValue p a b := by
  have hf : nodeFactor 303 a = if (a : ℕ) < 303 then
      Real.sin ((a : ℕ) * Real.pi / (2 * 303)) / Real.cos ((a : ℕ) * Real.pi / (2 * 303))
      else 1 := rfl
  have ht : massNodeT a = if (a : ℕ) = 0 then 0 else if (a : ℕ) = 303 then -1
      else Real.tan ((a : ℕ) * Real.pi / (2 * 303)) := rfl
  have hv : B.massNodeValue p a b = if (a : ℕ) = 303 then -B.nodeComponent 303 612 p a b
      else B.nodeComponent 303 612 p a b := rfl
  rw [B.partNodeValue_eq_nodeFactor_mul (N := 303) (P := 612) (by norm_num) p a b, hf, ht, hv]
  by_cases h3 : (a : ℕ) = 303
  · have hlt : ¬(a : ℕ) < 303 := by omega
    have h0 : ¬(a : ℕ) = 0 := by omega
    rw [ite_eq_right hlt, ite_eq_right h0, ite_eq_left h3, ite_eq_left h3]
    ring
  · have hlt : (a : ℕ) < 303 := by
      have := a.isLt
      omega
    rw [ite_eq_left hlt, ite_eq_right h3, ite_eq_right h3]
    by_cases h0 : (a : ℕ) = 0
    · simp [h0]
    · rw [ite_eq_right h0, Real.tan_eq_sin_div_cos]

end CandidateCoefficients

end Eigenpair

end NavierStokes.SpectralProfile
