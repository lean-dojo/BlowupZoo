/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Instance
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.RowBounds
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows00
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows01
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows02
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows03
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows04
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows05
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows06
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows07
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows08
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows09
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows10
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows11
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows12
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows13
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows14
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows15
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows16
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows17
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows18
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows19
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows20
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows21
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows22
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows23
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows24
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows25
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows26
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows27
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows28
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows29
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows30
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows31
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows32
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows33
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows34
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows35
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows36
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows37
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows38
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows39
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows40
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows41
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows42
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows43
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows44
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows45
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows46
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows47
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows48
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows49
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Rows50
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionStored
public import NavierStokes.Nonuniqueness.Profile.FrozenParameters

/-!
# The interaction of the even fields of the profile correction

The 607 row checks of the Laurent program `evenKernel` (`evenRows_check`), its bounds and the
trapezoid sum of the row bounds give, through `sum_integral_interaction_le_of_rowChecks`, the
interaction energy of the stored even fields (`storedEvenField_interaction_le`), and with the
factor `(4π)^(-2)` of `frozenEvenFields` the field `even_interaction` of the certificates
(`even_interaction_frozenEvenFields`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open PDE.Analysis CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.Laurent
open NavierStokes.Nonuniqueness.FiniteRank.Laurent.LaurentKernel
open NavierStokes.SpectralProfile MeasureTheory

/-- Every row of the program passes its check. -/
theorem evenRows_check : ∀ a ≤ 606, evenKernel.rowCheck evenGuard evenStageGuard
    (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (evenRowBound a) = true := by
  have h0 := evenRows_0
  have h1 := rangeAll_append h0 evenRows_12
  have h2 := rangeAll_append h1 evenRows_24
  have h3 := rangeAll_append h2 evenRows_36
  have h4 := rangeAll_append h3 evenRows_48
  have h5 := rangeAll_append h4 evenRows_60
  have h6 := rangeAll_append h5 evenRows_72
  have h7 := rangeAll_append h6 evenRows_84
  have h8 := rangeAll_append h7 evenRows_96
  have h9 := rangeAll_append h8 evenRows_108
  have h10 := rangeAll_append h9 evenRows_120
  have h11 := rangeAll_append h10 evenRows_132
  have h12 := rangeAll_append h11 evenRows_144
  have h13 := rangeAll_append h12 evenRows_156
  have h14 := rangeAll_append h13 evenRows_168
  have h15 := rangeAll_append h14 evenRows_180
  have h16 := rangeAll_append h15 evenRows_192
  have h17 := rangeAll_append h16 evenRows_204
  have h18 := rangeAll_append h17 evenRows_216
  have h19 := rangeAll_append h18 evenRows_228
  have h20 := rangeAll_append h19 evenRows_240
  have h21 := rangeAll_append h20 evenRows_252
  have h22 := rangeAll_append h21 evenRows_264
  have h23 := rangeAll_append h22 evenRows_276
  have h24 := rangeAll_append h23 evenRows_288
  have h25 := rangeAll_append h24 evenRows_300
  have h26 := rangeAll_append h25 evenRows_312
  have h27 := rangeAll_append h26 evenRows_324
  have h28 := rangeAll_append h27 evenRows_336
  have h29 := rangeAll_append h28 evenRows_348
  have h30 := rangeAll_append h29 evenRows_360
  have h31 := rangeAll_append h30 evenRows_372
  have h32 := rangeAll_append h31 evenRows_384
  have h33 := rangeAll_append h32 evenRows_396
  have h34 := rangeAll_append h33 evenRows_408
  have h35 := rangeAll_append h34 evenRows_420
  have h36 := rangeAll_append h35 evenRows_432
  have h37 := rangeAll_append h36 evenRows_444
  have h38 := rangeAll_append h37 evenRows_456
  have h39 := rangeAll_append h38 evenRows_468
  have h40 := rangeAll_append h39 evenRows_480
  have h41 := rangeAll_append h40 evenRows_492
  have h42 := rangeAll_append h41 evenRows_504
  have h43 := rangeAll_append h42 evenRows_516
  have h44 := rangeAll_append h43 evenRows_528
  have h45 := rangeAll_append h44 evenRows_540
  have h46 := rangeAll_append h45 evenRows_552
  have h47 := rangeAll_append h46 evenRows_564
  have h48 := rangeAll_append h47 evenRows_576
  have h49 := rangeAll_append h48 evenRows_588
  have h50 := rangeAll_append h49 evenRows_600
  intro a ha
  exact forall_of_rangeAll h50 ⟨a, by omega⟩

/-- The bound of the factor errors of the transported values `v`. -/
def evenFactorError (v : ℕ) : ℝ :=
  (coeffBound : ℝ) / 2 ^ 36 * (1 / 2 ^ 62 * (angularT (factorAngular v) : ℝ)) +
    (2 * (evenKernel.T : ℝ) + 1) * ((evenKernel.L : ℝ) * ((slotBias 110 : ℕ) : ℝ) /
      2 ^ (63 + 36 + 56) + (evenKernel.L : ℝ) * ((2 ^ 64 : ℕ) : ℝ) * 2 ^ evenKernel.r₁ /
        2 ^ (62 + 36 + 56) + 1 / 2 ^ 40)

/-- The stored budget `evenFactorError` bounds each of the ten Laurent-factor errors for every
stored even field. -/
theorem partError_le_evenFactorError (j : Fin 19) (v : Fin 10) :
    partError evenKernel (storedEvenField j) (fun κ ↦ (angularT κ : ℝ)) 36 56 40 (2 ^ 64)
      ((slotBias evenStageGuard : ℕ) : ℝ) v ≤ evenFactorError v := by
  unfold partError evenFactorError
  gcongr
  · exact fieldCoeffSum_le_of_check (fieldRows j) (coeffSum j) _ _
  · exact le_rfl

/-- The even interaction program has cosine-part window 300. -/
theorem evenKernel_T : evenKernel.T = 300 := rfl
/-- The even interaction program uses the 606-panel β rule. -/
theorem evenKernel_N : evenKernel.N = 606 := rfl
/-- The even interaction program has 150 angular coefficient slots per field. -/
theorem evenKernel_L : evenKernel.L = 150 := rfl
/-- The even interaction program shifts its first stage by 46 bits. -/
theorem evenKernel_r₁ : evenKernel.r₁ = 46 := rfl

set_option exponentiation.threshold 4096 in
/-- The perturbation bound of the interaction components. -/
theorem evenDelta_le (k : Fin 3) : 1 / 22 * pairPolyErr (interactionPoly k)
    (evenKernel.laurentX evenGuard 40) (interactionE evenFactorError) ≤ 1028 / 10 ^ 9 := by
  fin_cases k <;>
    norm_num [pairPolyErr, interactionPoly, prodErr, laurentX, interactionE, evenFactorError,
      guardBound, evenGuard, coeffBound, angularT, factorAngular, transportIndex, slotBias,
      evenKernel_T, evenKernel_L, evenKernel_r₁]

/-- The even interaction pairing has 1209 slots per pairing row. -/
theorem evenKernel_qp : evenKernel.qp = 1209 := rfl
/-- The even interaction program contains 19 fields. -/
theorem evenKernel_F : evenKernel.F = 19 := rfl
/-- The even interaction program has 601 Laurent coefficient slots per factor. -/
theorem evenKernel_q : evenKernel.q = 601 := rfl

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 4096 in
/-- The moment errors of the terms. -/
theorem evenTermErrSum_le : evenKernel.termErrSum evenGuard (100 + 4 * 40) ≤ 1 / 10 ^ 15 := by
  unfold termErrSum termErr
  simp only [gramTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [guardBound, evenGuard, slotBias, evenKernel_qp, evenKernel_F, evenKernel_q]

set_option exponentiation.threshold 4096 in
/-- **The interaction of the stored even fields.** -/
theorem storedEvenField_interaction_le :
    ∑ i, ∑ j, ∫ x, ‖fderiv ℝ (storedEvenField j).cartesianVelocity x
        ((storedEvenField i).cartesianVelocity x)‖ ^ 2 ≤
      22 ^ 3 * (4 * Real.pi * (√((3141593 * (evenRowBoundTotal : ℝ) / (4000000 * 606) /
        2 ^ (376 + (100 + 4 * 40)) + Real.pi / 2 *
          (64 * evenKernel.termErrSum evenGuard (100 + 4 * 40))) / 22 ^ 2) +
        1028 / 10 ^ 9 * √(3 * 19 ^ 2 * (Real.pi / 2))) ^ 2) := by
  have hc : evenKernel.c ≤ slotBias evenKernel.W := by
    change 2 ^ 48 ≤ slotBias 160
    rw [slotBias_succ 159]
    exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h := sum_integral_interaction_le_of_rowChecks evenKernel_valid evenKernel_validG
    evenKernel_validP evenMomentLit_check (by decide) rfl (P := 612) (by decide)
    (by decide) (by decide) rfl hc (by decide)
    wordsSound_trigTableLiteral606 evenKernel_lamRows (fun v hv ↦ by interval_cases v <;> decide)
    (by decide +kernel) (by decide) storedEvenField (by norm_num) storedEvenField_scale
    evenKernel_fieldData rfl evenAngularRowsSound.part_le partError_le_evenFactorError
    evenRows_check evenRowBound_sum (by norm_num) evenDelta_le
  refine h.trans (le_of_eq ?_)
  norm_num [evenKernel_F, evenKernel_N]

set_option exponentiation.threshold 4096 in
/-- The square root of the node sum, bounded by a rational. -/
theorem sqrt_evenNodeSum_le : √((3141593 * (evenRowBoundTotal : ℝ) / (4000000 * 606) /
    2 ^ (376 + (100 + 4 * 40)) + Real.pi / 2 *
      (64 * evenKernel.termErrSum evenGuard (100 + 4 * 40))) / 22 ^ 2) ≤
      22645826809 / 10 ^ 12 := by
  have hE := evenTermErrSum_le
  have hpi := Real.pi_lt_d2
  have hE0 : 0 ≤ evenKernel.termErrSum evenGuard (100 + 4 * 40) := by
    unfold termErrSum termErr
    exact List.sum_nonneg fun x hx ↦ by
      obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hx
      positivity
  rw [show (22645826809 / 10 ^ 12 : ℝ) = √((22645826809 / 10 ^ 12) ^ 2) from
    (Real.sqrt_sq (by norm_num)).symm]
  refine Real.sqrt_le_sqrt ?_
  have h1 : Real.pi / 2 * (64 * evenKernel.termErrSum evenGuard (100 + 4 * 40)) ≤
      2 * (64 * (1 / 10 ^ 15)) := by
    have : Real.pi / 2 ≤ 2 := by linarith
    exact mul_le_mul this (by linarith) (by positivity) (by norm_num)
  have h2 : (3141593 * (evenRowBoundTotal : ℝ) / (4000000 * 606) / 2 ^ (376 + (100 + 4 * 40)) +
      2 * (64 * (1 / 10 ^ 15))) / 22 ^ 2 ≤ (22645826809 / 10 ^ 12) ^ 2 := by
    norm_num [evenRowBoundTotal]
  calc _ ≤ (3141593 * (evenRowBoundTotal : ℝ) / (4000000 * 606) / 2 ^ (376 + (100 + 4 * 40)) +
        2 * (64 * (1 / 10 ^ 15))) / 22 ^ 2 := by gcongr
    _ ≤ _ := h2

set_option exponentiation.threshold 4096 in
/-- The field `even_interaction` of the certificates for the even fields of the correction. -/
theorem even_interaction_frozenEvenFields : ∑ i, ∑ j, ∫ x, ‖fderiv ℝ
    (frozenEvenFields j).cartesianVelocity x ((frozenEvenFields i).cartesianVelocity x)‖ ^ 2 ≤
      (Frozen.interactionNorm : ℝ) ^ 2 := by
  rw [sum_integral_interaction_frozenEvenFields]
  have hS := storedEvenField_interaction_le
  have hq := sqrt_evenNodeSum_le
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  have hsq : √(3 * (19 : ℝ) ^ 2 * (Real.pi / 2)) ≤ 414 / 10 := by
    rw [show (414 / 10 : ℝ) = √((414 / 10) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hc : Ball.eigenvectorNormalization ^ 4 = 1 / (4 * Real.pi) ^ 2 := by
    rw [Ball.eigenvectorNormalization, inv_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
      Real.sq_sqrt (by positivity)]
    field_simp
  have hS' : ∑ i, ∑ j, ∫ x, ‖fderiv ℝ (storedEvenField j).cartesianVelocity x
      ((storedEvenField i).cartesianVelocity x)‖ ^ 2 ≤ 22 ^ 3 * (4 * Real.pi *
        (22645826809 / 10 ^ 12 + 1028 / 10 ^ 9 * (414 / 10)) ^ 2) := by
    refine hS.trans ?_
    gcongr
  rw [hc]
  calc 1 / (4 * Real.pi) ^ 2 * ∑ i, ∑ j, ∫ x, ‖fderiv ℝ (storedEvenField j).cartesianVelocity x
        ((storedEvenField i).cartesianVelocity x)‖ ^ 2
      ≤ 1 / (4 * Real.pi) ^ 2 * (22 ^ 3 * (4 * Real.pi *
        (22645826809 / 10 ^ 12 + 1028 / 10 ^ 9 * (414 / 10)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hS' (by positivity)
    _ = 22 ^ 3 * (22645826809 / 10 ^ 12 + 1028 / 10 ^ 9 * (414 / 10)) ^ 2 / (4 * Real.pi) := by
        field_simp
    _ ≤ 22 ^ 3 * (22645826809 / 10 ^ 12 + 1028 / 10 ^ 9 * (414 / 10)) ^ 2 / (4 * 3.14) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ ≤ (Frozen.interactionNorm : ℝ) ^ 2 := by
        norm_num [Frozen.interactionNorm]

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
