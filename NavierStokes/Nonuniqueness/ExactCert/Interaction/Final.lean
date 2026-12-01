/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Instance
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Assembly

/-!
# The bound (4.85) of Hou, Wang and Yang for the November data

## Motivation

(4.85) of arXiv:2509.25116v3 (p. 43) says `(∑ᵢⱼ ‖φᵢ^U · ∇φⱼ^U‖²_{L²})^{1/2} ≤ 0.68` for the 18
even inverse fields. It enters the nonlinear constant `M₃` of (4.33). Is it true for the fields
of the authors' November files?

## The idea

Yes. In the compactified radius the integrand `|φᵢ · ∇φⱼ|²`, with its Jacobian, is a
trigonometric polynomial in `(β, θ)`, so its integral is a finite sum over the nodes of a rule
that is exact for it; this is the analytic evaluation that Section 7.1 of the paper mentions.
Level 8 has a program that the kernel runs for this sum, for fields of this kind, and a theorem
that turns its passing checks into a bound of the aggregate. Here the program runs on the
November fields.

At each of the 607 nodes `β_a` the program forms the values of all fields as rounded Laurent
series in `θ`, multiplies them, and integrates in `θ` against exact moments of `sin θ`. The
kernel checks that the result is at most a stored bound (`rows_check`). The stored bounds add up,
with the trapezoid weights, to `rowBoundTotal`. The rounding of the program is bounded once and
for all by `delta_le` and `termErrSum_le`. Level 8's theorem then bounds the aggregate of the
stored fields `Φ_j`, and the aggregate of `φ_j^U = -Φ_j` is the same.

The node sum gives `0.6592`, and with the rounding bounds the certified bound is below `0.664`,
against the printed `0.68`. The notebook of Step 5 of the authors encloses the same aggregate in
`[0.637858, 0.679897]`.

## Main results

All for the 18 even inverse fields of the November data (one example).

* `factorError`, `partError_le_factorError`, `delta_le`, `termErrSum_le`: the rounding errors of
  the program.
* `rawInverseEven_interaction_le`: the aggregate is at most an explicit expression in
  `rowBoundTotal`.
* `sqrt_nodeSum_le`: the node sum in that expression, as a rational bound.
* `aggregate_le`: the statement `November.InteractionAggregateLe`, with no hypothesis.

## Relations

The theorem is `FiniteRank.Laurent.LaurentKernel.sum_integral_interaction_le_of_rowChecks` of
level 8, applied to `kernel` with `kernel_valid`, `kernel_fieldData` and `rows_check`. The
angular rows and their bounds are level 8's
(`FiniteRank.EvenInteraction.evenAngularRowsSound`), because the angular basis is the same. The
sign is `November.interaction_phiEven`. Level 8's own instance is
`FiniteRank.EvenInteraction.storedEvenField_interaction_le`.

## What stays open

The authors integrate with the seven-point rule of Section 7.2 and bound its remainder. We use
the exact rule, which has no remainder, and say so here because it is another method for the
same printed inequality. (4.86), the other aggregate of these fields, is `Gradient.aggregate_le`
(`ExactCert/Gradient/Final.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.Interaction

open PDE.Analysis CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.Laurent
open NavierStokes.Nonuniqueness.FiniteRank.Laurent.LaurentKernel
open NavierStokes.SpectralProfile MeasureTheory

/-- The bound of the errors of the ten transported values of a field in the program: the
coefficient sums against the errors of the stored words, and the two roundings of the program. -/
def factorError (v : ℕ) : ℝ :=
  (coeffBound : ℝ) / 2 ^ 103 *
      (1 / 2 ^ 62 * (EvenInteraction.angularT (factorAngular v) : ℝ)) +
    (2 * (kernel.T : ℝ) + 1) * ((kernel.L : ℝ) * ((slotBias stageGuard : ℕ) : ℝ) /
      2 ^ (63 + 103 + 56) + (kernel.L : ℝ) * ((2 ^ 64 : ℕ) : ℝ) * 2 ^ kernel.r₁ /
        2 ^ (62 + 103 + 56) + 1 / 2 ^ 40)

/-- `factorError` bounds each of the ten Laurent-factor errors of every field. -/
theorem partError_le_factorError (j : Fin 18) (v : Fin 10) :
    partError kernel (November.rawInverseEven j)
      (fun κ ↦ (EvenInteraction.angularT κ : ℝ)) 103 56 40 (2 ^ 64)
      ((slotBias stageGuard : ℕ) : ℝ) v ≤ factorError v := by
  unfold partError factorError
  gcongr
  exact fieldCoeffSum_le_of_check (fieldRows j) (coeffSum j) _ _

/-- The program has cosine-part window 300. -/
theorem kernel_T : kernel.T = 300 := rfl
/-- The program uses the 606-panel rule in `β`. -/
theorem kernel_N : kernel.N = 606 := rfl
/-- The program has 150 angular coefficient slots per field. -/
theorem kernel_L : kernel.L = 150 := rfl
/-- The program shifts its first stage by 113 bits. -/
theorem kernel_r₁ : kernel.r₁ = 113 := rfl
/-- The pairing rows of the program have 1209 slots. -/
theorem kernel_qp : kernel.qp = 1209 := rfl
/-- The program has 18 fields. -/
theorem kernel_F : kernel.F = 18 := rfl
/-- The program has 601 Laurent coefficient slots per factor. -/
theorem kernel_q : kernel.q = 601 := rfl

-- The statements below have powers of two with exponents above 256, the default limit up to
-- which `norm_num` evaluates a power. All of them are below 4096. The sum of the moment errors
-- has one term for each monomial of the node identity, so its proof also needs a deeper
-- recursion.
set_option exponentiation.threshold 4096 in
/-- The perturbation bound of the three components of the interaction. -/
theorem delta_le (k : Fin 3) : 1 / 22 * pairPolyErr (interactionPoly k)
    (kernel.laurentX guard 40) (interactionE factorError) ≤ 230234 / 10 ^ 12 := by
  fin_cases k <;>
    norm_num [pairPolyErr, interactionPoly, prodErr, laurentX, interactionE, factorError,
      guardBound, guard, coeffBound, EvenInteraction.angularT, factorAngular, transportIndex,
      slotBias, stageGuard, kernel_T, kernel_L, kernel_r₁]

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 4096 in
/-- The moment errors of the terms of the node identity. -/
theorem termErrSum_le : kernel.termErrSum guard (100 + 4 * 40) ≤ 1 / 10 ^ 15 := by
  unfold termErrSum termErr
  simp only [gramTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [guardBound, guard, slotBias, kernel_qp, kernel_F, kernel_q]

set_option exponentiation.threshold 4096 in
/-- **The aggregate of the stored November fields from the row checks**: level 8's theorem for
the program `kernel`. -/
theorem rawInverseEven_interaction_le :
    ∑ i, ∑ j, ∫ x, ‖fderiv ℝ (November.rawInverseEven j).cartesianVelocity x
        ((November.rawInverseEven i).cartesianVelocity x)‖ ^ 2 ≤
      22 ^ 3 * (4 * Real.pi * (√((3141593 * (rowBoundTotal : ℝ) / (4000000 * 606) /
        2 ^ (376 + (100 + 4 * 40)) + Real.pi / 2 *
          (64 * kernel.termErrSum guard (100 + 4 * 40))) / 22 ^ 2) +
        230234 / 10 ^ 12 * √(3 * 18 ^ 2 * (Real.pi / 2))) ^ 2) := by
  have hc : kernel.c ≤ slotBias kernel.W := by
    change 2 ^ 48 ≤ slotBias 160
    rw [slotBias_succ 159]
    exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h := sum_integral_interaction_le_of_rowChecks kernel_valid kernel_validG
    kernel_validP EvenInteraction.evenMomentLit_check (by decide) rfl (P := 612) (by decide)
    (by decide) (by decide) rfl hc (by decide)
    wordsSound_trigTableLiteral606 kernel_lamRows (fun v hv ↦ by interval_cases v <;> decide)
    (by cega) (by decide) November.rawInverseEven (by norm_num)
    November.rawInverseEven_scale kernel_fieldData rfl
    EvenInteraction.evenAngularRowsSound.part_le partError_le_factorError
    rows_check rowBound_sum (by norm_num) delta_le
  refine h.trans (le_of_eq ?_)
  norm_num [kernel_F, kernel_N]

set_option exponentiation.threshold 4096 in
/-- The square root of the node sum, bounded by a rational. -/
theorem sqrt_nodeSum_le : √((3141593 * (rowBoundTotal : ℝ) / (4000000 * 606) /
    2 ^ (376 + (100 + 4 * 40)) + Real.pi / 2 *
      (64 * kernel.termErrSum guard (100 + 4 * 40))) / 22 ^ 2) ≤ 1802132410 / 10 ^ 12 := by
  have hE := termErrSum_le
  have hpi := Real.pi_lt_d2
  have hE0 : 0 ≤ kernel.termErrSum guard (100 + 4 * 40) := by
    unfold termErrSum termErr
    exact List.sum_nonneg fun x hx ↦ by
      obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hx
      positivity
  rw [show (1802132410 / 10 ^ 12 : ℝ) = √((1802132410 / 10 ^ 12) ^ 2) from
    (Real.sqrt_sq (by norm_num)).symm]
  refine Real.sqrt_le_sqrt ?_
  have h1 : Real.pi / 2 * (64 * kernel.termErrSum guard (100 + 4 * 40)) ≤
      2 * (64 * (1 / 10 ^ 15)) := by
    have : Real.pi / 2 ≤ 2 := by linarith
    exact mul_le_mul this (by linarith) (by positivity) (by norm_num)
  have h2 : (3141593 * (rowBoundTotal : ℝ) / (4000000 * 606) / 2 ^ (376 + (100 + 4 * 40)) +
      2 * (64 * (1 / 10 ^ 15))) / 22 ^ 2 ≤ (1802132410 / 10 ^ 12) ^ 2 := by
    norm_num [rowBoundTotal]
  calc _ ≤ (3141593 * (rowBoundTotal : ℝ) / (4000000 * 606) / 2 ^ (376 + (100 + 4 * 40)) +
        2 * (64 * (1 / 10 ^ 15))) / 22 ^ 2 := by gcongr
    _ ≤ _ := h2

/-- **(4.85), p. 43, for the November data**:
`(∑ᵢⱼ ‖φᵢ^U · ∇φⱼ^U‖²_{L²(ℝ³)})^{1/2} ≤ 0.68` for the 18 even inverse fields
`φ_j^U = -Φ_j` of `phi_even/UP_phi_j.mat`. The kernel has checked the 607 rows of the exact rule;
the bound that comes out is below `0.664`. -/
theorem aggregate_le : November.InteractionAggregateLe := by
  have hS := rawInverseEven_interaction_le
  have hq := sqrt_nodeSum_le
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  have hsq : √(3 * (18 : ℝ) ^ 2 * (Real.pi / 2)) ≤ 392 / 10 := by
    rw [show (392 / 10 : ℝ) = √((392 / 10) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hS' : ∑ i, ∑ j, ∫ x, ‖fderiv ℝ (November.rawInverseEven j).cartesianVelocity x
      ((November.rawInverseEven i).cartesianVelocity x)‖ ^ 2 ≤ 22 ^ 3 * (4 * Real.pi *
        (1802132410 / 10 ^ 12 + 230234 / 10 ^ 12 * (392 / 10)) ^ 2) := by
    refine hS.trans ?_
    gcongr
  rw [November.InteractionAggregateLe, November.interaction_phiEven,
    show (68 / 100 : ℝ) = √((68 / 100) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  refine Real.sqrt_le_sqrt (hS'.trans ?_)
  calc (22 : ℝ) ^ 3 * (4 * Real.pi *
        (1802132410 / 10 ^ 12 + 230234 / 10 ^ 12 * (392 / 10)) ^ 2)
      ≤ 22 ^ 3 * (4 * 3.15 * (1802132410 / 10 ^ 12 + 230234 / 10 ^ 12 * (392 / 10)) ^ 2) := by
        gcongr
    _ ≤ (68 / 100) ^ 2 := by norm_num

end NavierStokes.Nonuniqueness.Exact.Interaction
