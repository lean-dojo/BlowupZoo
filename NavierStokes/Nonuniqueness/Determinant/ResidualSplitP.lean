/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualPTable
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.ResidualSplit
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2SplitSections

/-!
# The split rule for the residual less a table field, at every `θ`

For two odd fields `B`, `B'` at a profile `A` of the same scale and tables `p`, `p'` with the
parities of the velocity residual (`OddVelocityParity`), the pairing of the residuals less the
table fields, `∫ ⟪R - T_p, R' - T_p'⟫`, is `4π s³ ∑_n w_n S(θ_n)` with the quarter sine weights
`w_n` in `θ` and the split sum `S(θ) = splitSumAt` in `β`: the trapezoid sums of the products of
the velocity tables less `p` and of the pressure gradients and `μ` times the sine sums at the
reversed nodes of the mixed products (`integral_inner_residual_sub_eq_split`). At every `θ` the
split sum is the integral over `β ∈ [0, π/2]` of `∑_k r_k r'_k` with `r = V - p + μ G`
(`splitSumAt_eq_integral`), so `2 |S_{ab}(θ)| ≤ S_{aa}(θ) + S_{bb}(θ)`
(`two_mul_abs_splitSumAt_le`), whatever weights in `θ` it is summed with.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems
open CAS.Analysis
  PDE.CoordinateSystems.Spherical Set Finset
open NavierStokes.Nonuniqueness.FiniteRank
open scoped RealInnerProductSpace

variable {M L N K : ℕ} (A : SpectralProfile.CandidateCoefficients N K)

-- The tables at the degrees of the residual tables.
set_option hygiene false in
local notation "Tab" => TrigPoly2 (2 * N + 1 + (2 * M + 3) + 3) (2 * K + 2 * L + 1) ℝ

/-- The velocity residual table less `p`. -/
def velSubTrig (B : OddCoefficients M L)
    (p : Fin 3 → Tab) (k : Fin 3) :
    Tab :=
  B.velocityResidualTrig A k - p k

/-- The split sum in `β` at `θ`: the trapezoid sums of the products of the velocity tables less
`p`, `p'` and of `μ` times the pressure gradients, and `μ` times the sine sums at the reversed
nodes of the products of the velocity tables less `p` with the reduced pressure gradients. -/
def splitSumAt (B B' : OddCoefficients M L)
    (p p' : Fin 3 → Tab) (μ : ℝ)
    (Nn : ℕ) (θ : ℝ) : ℝ :=
  ∑ j : Fin (Nn + 1), quarterTrapezoidWeight Nn j *
      ∑ k, (velSubTrig A B p k).eval (j * Real.pi / (2 * Nn)) θ *
        (velSubTrig A B' p' k).eval (j * Real.pi / (2 * Nn)) θ +
    μ ^ 2 * ∑ j : Fin (Nn + 1), quarterTrapezoidWeight Nn j *
      ∑ k, (B.pressureGradientTrig k :
          Tab).eval
            (j * Real.pi / (2 * Nn)) θ *
        (B'.pressureGradientTrig k :
          Tab).eval
            (j * Real.pi / (2 * Nn)) θ +
    μ * (∑ j : Fin (Nn + 1), quarterSinWeight Nn j *
        ∑ k, (velSubTrig A B p k).eval (Real.pi / 2 - j * Real.pi / (2 * Nn)) θ *
          (B'.reducedPressureGradientTrig k).eval (Real.pi / 2 - j * Real.pi / (2 * Nn)) θ +
      ∑ j : Fin (Nn + 1), quarterSinWeight Nn j *
        ∑ k, (velSubTrig A B' p' k).eval (Real.pi / 2 - j * Real.pi / (2 * Nn)) θ *
          (B.reducedPressureGradientTrig k).eval (Real.pi / 2 - j * Real.pi / (2 * Nn)) θ)

variable (B B' : OddCoefficients M L)
  {p p' : Fin 3 → Tab}

/-- Subtracting a table with odd residual velocity parity preserves all four reflection parities of
each velocity residual component, enabling the exact split quadrature. -/
theorem velSubTrig_parity (hp : OddVelocityParity p) (k : Fin 3) :
    ParityAtβ 0 false (velSubTrig A B p k) ∧ ParityAtβ (Real.pi / 2) true (velSubTrig A B p k) ∧
      ParityAtθ 0 (velocityParityθ₀ k) (velSubTrig A B p k) ∧
        ParityAtθ (Real.pi / 2) (velocityParityθπ k) (velSubTrig A B p k) :=
  ⟨(B.velocityResidualTrig_parityAtβ_zero A le_rfl le_rfl k).sub (hp.β₀ k),
    (B.velocityResidualTrig_parityAtβ_pi_div_two A le_rfl le_rfl k).sub (hp.βπ k),
    (B.velocityResidualTrig_parityAtθ_zero A le_rfl le_rfl k).sub (hp.θ₀ k),
    (B.velocityResidualTrig_parityAtθ_pi_div_two A le_rfl le_rfl k).sub (hp.θπ k)⟩

/-- The residual table less `p` is the velocity table less `p` plus `μ` times the pressure
gradient, which is `cos β` times the reduced one. -/
theorem eval_residualTrig_sub (μ β θ : ℝ) (k : Fin 3) :
    (B.residualTrig A 0 μ k : Tab).eval
        β θ - (p k).eval β θ =
      (velSubTrig A B p k).eval β θ + μ * (B.pressureGradientTrig k :
        Tab).eval β θ := by
  rw [B.eval_residualTrig_split A μ β θ k, velSubTrig, eval_sub]
  ring

/-- **The split sum at `θ` is an integral in `β`.** -/
theorem splitSumAt_eq_integral (hp : OddVelocityParity p) (hp' : OddVelocityParity p')
    (μ : ℝ) {Nn : ℕ} (hN0 : 0 < Nn)
    (hNt : ((2 * N + 1 + (2 * M + 3) + 3) + (2 * N + 1 + (2 * M + 3) + 3)) / 2 < 2 * Nn)
    (hNc : ((2 * N + 1 + (2 * M + 3) + 3) + (2 * M + 4)) / 2 ≤ Nn) (θ : ℝ) :
    splitSumAt A B B' p p' μ Nn θ =
      ∫ β in (0 : ℝ)..(Real.pi / 2), ∑ k, ((velSubTrig A B p k).eval β θ +
          μ * (B.pressureGradientTrig k :
            Tab).eval β θ) *
        ((velSubTrig A B' p' k).eval β θ + μ * (B'.pressureGradientTrig k :
            Tab).eval β θ) := by
  have hpg := fun (C : OddCoefficients M L) k ↦
    C.pressureGradientTrig_parity (Nβ := 2 * N + 1 + (2 * M + 3) + 3)
      (Nθ := 2 * K + 2 * L + 1) (K := K) le_rfl (by omega) k
  rw [integral_sum_split_eq_rule univ (fun k ↦ velSubTrig A B p k)
    (fun k ↦ velSubTrig A B' p' k) (fun k ↦ (B.pressureGradientTrig k :
      Tab))
    (fun k ↦ B'.pressureGradientTrig k) (fun k ↦ B.reducedPressureGradientTrig k)
    (fun k ↦ B'.reducedPressureGradientTrig k)
    (fun k _ β θ ↦ B.eval_pressureGradientTrig (by omega) (by omega) β θ k)
    (fun k _ β θ ↦ B'.eval_pressureGradientTrig (by omega) (by omega) β θ k) hN0 hNt hNt hNc
    (fun k _ ↦ ⟨_, (velSubTrig_parity A B hp k).1, (velSubTrig_parity A B' hp' k).1⟩)
    (fun k _ ↦ ⟨_, (velSubTrig_parity A B hp k).2.1, (velSubTrig_parity A B' hp' k).2.1⟩)
    (fun k _ ↦ ⟨_, (hpg B k).1, (hpg B' k).1⟩) (fun k _ ↦ ⟨_, (hpg B k).2.1, (hpg B' k).2.1⟩)
    (fun k _ ↦ ⟨_, (velSubTrig_parity A B hp k).1, (B'.reducedPressureGradientTrig_parity k).1⟩)
    (fun k _ ↦ ⟨_, (velSubTrig_parity A B hp k).2.1,
      (B'.reducedPressureGradientTrig_parity k).2.1⟩)
    (fun k _ ↦ ⟨_, (velSubTrig_parity A B' hp' k).1, (B.reducedPressureGradientTrig_parity k).1⟩)
    (fun k _ ↦ ⟨_, (velSubTrig_parity A B' hp' k).2.1,
      (B.reducedPressureGradientTrig_parity k).2.1⟩) μ θ]
  rfl

private theorem two_mul_abs_integral_sum_mul_le {u v : Fin 3 → ℝ → ℝ}
    (cu : ∀ k, Continuous (u k)) (cv : ∀ k, Continuous (v k)) :
    2 * |∫ β in (0 : ℝ)..(Real.pi / 2), ∑ k, u k β * v k β| ≤
      (∫ β in (0 : ℝ)..(Real.pi / 2), ∑ k, u k β * u k β) +
        ∫ β in (0 : ℝ)..(Real.pi / 2), ∑ k, v k β * v k β := by
  have h0 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have cuv : Continuous fun β ↦ ∑ k, u k β * v k β :=
    continuous_finsetSum _ fun k _ ↦ (cu k).mul (cv k)
  have cuu : Continuous fun β ↦ ∑ k, u k β * u k β :=
    continuous_finsetSum _ fun k _ ↦ (cu k).mul (cu k)
  have cvv : Continuous fun β ↦ ∑ k, v k β * v k β :=
    continuous_finsetSum _ fun k _ ↦ (cv k).mul (cv k)
  have e : 2 * |∫ β in (0 : ℝ)..(Real.pi / 2), ∑ k, u k β * v k β| =
      |∫ β in (0 : ℝ)..(Real.pi / 2), 2 * ∑ k, u k β * v k β| := by
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_two]
  rw [e, ← intervalIntegral.integral_add (cuu.intervalIntegrable (μ := volume) _ _)
    (cvv.intervalIntegrable (μ := volume) _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs h0).trans
    (intervalIntegral.integral_mono_on h0
      ((continuous_const.mul cuv).abs.intervalIntegrable (μ := volume) _ _)
      ((cuu.add cvv).intervalIntegrable (μ := volume) _ _) fun β _ ↦ ?_)
  change |2 * ∑ k, u k β * v k β| ≤ ∑ k, u k β * u k β + ∑ k, v k β * v k β
  rw [abs_le]
  have hs : 0 ≤ ∑ k, (u k β + v k β) * (u k β + v k β) := sum_nonneg fun k _ ↦ mul_self_nonneg _
  have hd : 0 ≤ ∑ k, (u k β - v k β) * (u k β - v k β) := sum_nonneg fun k _ ↦ mul_self_nonneg _
  have e1 : ∑ k, (u k β + v k β) * (u k β + v k β) =
      ∑ k, u k β * u k β + ∑ k, v k β * v k β + 2 * ∑ k, u k β * v k β := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  have e2 : ∑ k, (u k β - v k β) * (u k β - v k β) =
      ∑ k, u k β * u k β + ∑ k, v k β * v k β - 2 * ∑ k, u k β * v k β := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  constructor <;> linarith

/-- `2 |S_{ab}(θ)| ≤ S_{aa}(θ) + S_{bb}(θ)`. -/
theorem two_mul_abs_splitSumAt_le (hp : OddVelocityParity p) (hp' : OddVelocityParity p')
    (μ : ℝ) {Nn : ℕ} (hN0 : 0 < Nn)
    (hNt : ((2 * N + 1 + (2 * M + 3) + 3) + (2 * N + 1 + (2 * M + 3) + 3)) / 2 < 2 * Nn)
    (hNc : ((2 * N + 1 + (2 * M + 3) + 3) + (2 * M + 4)) / 2 ≤ Nn) (θ : ℝ) :
    2 * |splitSumAt A B B' p p' μ Nn θ| ≤
      splitSumAt A B B p p μ Nn θ + splitSumAt A B' B' p' p' μ Nn θ := by
  rw [splitSumAt_eq_integral A B B' hp hp' μ hN0 hNt hNc θ,
    splitSumAt_eq_integral A B B hp hp μ hN0 hNt hNc θ,
    splitSumAt_eq_integral A B' B' hp' hp' μ hN0 hNt hNc θ]
  exact two_mul_abs_integral_sum_mul_le
    (fun k ↦ ((velSubTrig A B p k).continuous_eval_β θ).add
      (continuous_const.mul ((B.pressureGradientTrig k :
        Tab).continuous_eval_β θ)))
    (fun k ↦ ((velSubTrig A B' p' k).continuous_eval_β θ).add
      (continuous_const.mul ((B'.pressureGradientTrig k :
        Tab).continuous_eval_β θ)))

private theorem sum_sum_weights {a b : ℕ} (T : Fin a → ℝ) (w : Fin b → ℝ)
    (X : Fin a → Fin b → ℝ) :
    ∑ j, ∑ n, T j * w n * X j n = ∑ n, w n * ∑ j, T j * X j n := by
  rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The weighted product of the residuals less the table fields is the sum of the products of
the residual tables less `p`, `p'`. -/
theorem weighted_inner_residual_sub_point (hs : 0 < B.scale) (hss : B'.scale = B.scale)
    (hA : A.scale = B.scale) (μ : ℝ) {β θ : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    Real.sin β ^ 2 / Real.cos β ^ 4 *
      ⟪B.linearizedPressureResidual A 0 μ (point (B.scale * Real.tan β) θ φ) -
          oddTableField B.scale p (point (B.scale * Real.tan β) θ φ),
        B'.linearizedPressureResidual A 0 μ (point (B.scale * Real.tan β) θ φ) -
          oddTableField B.scale p' (point (B.scale * Real.tan β) θ φ)⟫ =
      ∑ k, ((B.residualTrig A 0 μ k :
          Tab).eval β θ -
            (p k).eval β θ) *
        ((B'.residualTrig A 0 μ k :
          Tab).eval β θ -
            (p' k).eval β θ) := by
  have hs' : 0 < B'.scale := hss ▸ hs
  rw [inner_eq_sum_frame θ φ, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← B.inner_frame_linearizedPressureResidual A hs hA hβ hθ φ 0 μ le_rfl le_rfl k,
    ← B'.inner_frame_linearizedPressureResidual A hs' (hA.trans hss.symm) hβ hθ φ 0 μ
      le_rfl le_rfl k, hss,
    ← inner_frame_compactifiedFrameField (T := fun k β θ ↦ (p k).eval β θ) hs hβ hθ φ k,
    ← inner_frame_compactifiedFrameField (T := fun k β θ ↦ (p' k).eval β θ) hs hβ hθ φ k,
    inner_sub_right, inner_sub_right]
  ring

/-- **Split rule for the residual less a table field.** The pairing of the residuals less the
table fields of `p`, `p'` is `4π s³` times the quarter sine sums in `θ` of the split sums in
`β`. -/
theorem integral_inner_residual_sub_eq_split (hp : OddVelocityParity p)
    (hp' : OddVelocityParity p') (hs : 0 < B.scale) (hss : B'.scale = B.scale)
    (hA : A.scale = B.scale) (μ : ℝ) {Nn P : ℕ} (hN0 : 0 < Nn)
    (hNt : ((2 * N + 1 + (2 * M + 3) + 3) + (2 * N + 1 + (2 * M + 3) + 3)) / 2 < 2 * Nn)
    (hNc : ((2 * N + 1 + (2 * M + 3) + 3) + (2 * M + 4)) / 2 ≤ Nn) (hP : 0 < P)
    (hPt : ((2 * K + 2 * L + 1) + (2 * K + 2 * L + 1)) / 2 ≤ P) :
    ∫ x, ⟪B.linearizedPressureResidual A 0 μ x - oddTableField B.scale p x,
        B'.linearizedPressureResidual A 0 μ x - oddTableField B.scale p' x⟫ =
      4 * Real.pi * B.scale ^ 3 * ∑ n : Fin (P + 1), quarterSinWeight P n *
        splitSumAt A B B' p p' μ Nn (n * Real.pi / (2 * P)) := by
  have hs' : 0 < B'.scale := hss ▸ hs
  have hb : 0 < A.scale := hA ▸ hs
  have hR := B.memLp_two_linearizedPressureResidual A hs hb 0 μ
  have hR' := B'.memLp_two_linearizedPressureResidual A hs' hb 0 μ
  simp only [Measure.restrict_univ] at hR hR'
  have hT := memLp_two_oddTableField hs hp
  have hT' := memLp_two_oddTableField hs hp'
  have hint : Integrable (fun x ↦ ⟪B.linearizedPressureResidual A 0 μ x -
      oddTableField B.scale p x, B'.linearizedPressureResidual A 0 μ x -
        oddTableField B.scale p' x⟫) :=
    integrable_inner_of_memLp_two (hR.sub hT) (hR'.sub hT')
  have hpar : ∀ (C : OddCoefficients M L)
      (q : Fin 3 → Tab),
      OddVelocityParity q → ∀ k, ParityAtθ (Real.pi / 2) (velocityParityθπ k)
        ((C.residualTrig A 0 μ k :
          Tab) - q k) :=
    fun C q hq k ↦ (C.residualTrig_parityAtθ_pi_div_two A 0 μ le_rfl le_rfl k).sub (hq.θπ k)
  rw [integral_eq_quadrant_of_compactified hint hs
    (G := fun β θ ↦ ∑ k, ((B.residualTrig A 0 μ k :
        Tab).eval β θ -
          (p k).eval β θ) *
        ((B'.residualTrig A 0 μ k :
          Tab).eval β θ -
            (p' k).eval β θ))
    (continuous_finsetSum _ fun k _ ↦
      (((B.residualTrig A 0 μ k).continuous_eval.sub (p k).continuous_eval).mul
        ((B'.residualTrig A 0 μ k).continuous_eval.sub (p' k).continuous_eval)))
    (fun β hβ θ hθ φ ↦ weighted_inner_residual_sub_point A B B' hs hss hA μ hβ hθ φ)
    (fun β θ ↦ by
      have h := sum_eval_mul_eval_pi_sub univ
        (fun k ↦ (B.residualTrig A 0 μ k :
          Tab) - p k)
        (fun k ↦ (B'.residualTrig A 0 μ k :
          Tab) - p' k)
        (fun k _ ↦ ⟨_, hpar B p hp k, hpar B' p' hp' k⟩) β θ
      simpa only [eval_sub] using h)]
  congr 1
  have hpt : ∀ β θ, (∑ k, ((B.residualTrig A 0 μ k : Tab).eval β θ - (p k).eval β θ) *
      ((B'.residualTrig A 0 μ k : Tab).eval β θ - (p' k).eval β θ)) =
      (∑ k, (velSubTrig A B p k).eval β θ * (velSubTrig A B' p' k).eval β θ) +
        (μ ^ 2 * (∑ k, (B.pressureGradientTrig k : Tab).eval β θ *
          (B'.pressureGradientTrig k : Tab).eval β θ) +
        μ * (Real.cos β * (∑ k, (velSubTrig A B p k).eval β θ *
            (B'.reducedPressureGradientTrig k).eval β θ) +
          Real.cos β * (∑ k, (velSubTrig A B' p' k).eval β θ *
            (B.reducedPressureGradientTrig k).eval β θ))) := by
    intro β θ
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [eval_residualTrig_sub A B μ β θ k, eval_residualTrig_sub A B' μ β θ k,
      B.eval_pressureGradientTrig (by omega) (by omega) β θ k,
      B'.eval_pressureGradientTrig (by omega) (by omega) β θ k]
    ring
  simp only [hpt]
  have cv : Continuous (Function.uncurry fun β θ ↦ ∑ k, (velSubTrig A B p k).eval β θ *
      (velSubTrig A B' p' k).eval β θ) :=
    continuous_finsetSum _ fun k _ ↦ ((velSubTrig A B p k).continuous_eval.mul
      (velSubTrig A B' p' k).continuous_eval)
  have cp : Continuous (Function.uncurry fun β θ ↦ μ ^ 2 * ∑ k,
      (B.pressureGradientTrig k : Tab).eval β θ * (B'.pressureGradientTrig k : Tab).eval β θ) :=
    continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      ((B.pressureGradientTrig k).continuous_eval.mul (B'.pressureGradientTrig k).continuous_eval))
  have cvp : Continuous (Function.uncurry fun β θ ↦ Real.cos β * ∑ k,
      (velSubTrig A B p k).eval β θ * (B'.reducedPressureGradientTrig k).eval β θ) :=
    (Real.continuous_cos.comp continuous_fst).mul (continuous_finsetSum _ fun k _ ↦
      ((velSubTrig A B p k).continuous_eval.mul
        (B'.reducedPressureGradientTrig k).continuous_eval))
  have cpv : Continuous (Function.uncurry fun β θ ↦ Real.cos β * ∑ k,
      (velSubTrig A B' p' k).eval β θ * (B.reducedPressureGradientTrig k).eval β θ) :=
    (Real.continuous_cos.comp continuous_fst).mul (continuous_finsetSum _ fun k _ ↦
      ((velSubTrig A B' p' k).continuous_eval.mul
        (B.reducedPressureGradientTrig k).continuous_eval))
  have c3 : Continuous (Function.uncurry fun β θ ↦ μ * (Real.cos β * ∑ k,
      (velSubTrig A B p k).eval β θ * (B'.reducedPressureGradientTrig k).eval β θ +
        Real.cos β * ∑ k,
          (velSubTrig A B' p' k).eval β θ * (B.reducedPressureGradientTrig k).eval β θ)) :=
    (continuous_const.mul (cvp.add cpv)).congr fun _ ↦ rfl
  have c2 : Continuous (Function.uncurry fun β θ ↦ μ ^ 2 * ∑ k,
      (B.pressureGradientTrig k : Tab).eval β θ * (B'.pressureGradientTrig k : Tab).eval β θ +
      μ * (Real.cos β * ∑ k,
        (velSubTrig A B p k).eval β θ * (B'.reducedPressureGradientTrig k).eval β θ +
        Real.cos β * ∑ k,
          (velSubTrig A B' p' k).eval β θ * (B.reducedPressureGradientTrig k).eval β θ)) :=
    (cp.add c3).congr fun _ ↦ rfl
  rw [integral_integral_add_mul_sin cv c2, integral_integral_add_mul_sin cp c3,
    integral_integral_const_mul_mul_sin, integral_integral_const_mul_mul_sin,
    integral_integral_add_mul_sin cvp cpv]
  have hpg := fun (C : OddCoefficients M L) k ↦
    C.pressureGradientTrig_parity (Nβ := 2 * N + 1 + (2 * M + 3) + 3)
      (Nθ := 2 * K + 2 * L + 1) (K := K) le_rfl (by omega) k
  have vB := velSubTrig_parity A B hp
  have vB' := velSubTrig_parity A B' hp'
  rw [integral_integral_sum_mul_mul_sin_eq_rule_of_le univ (fun k ↦ velSubTrig A B p k)
      (fun k ↦ velSubTrig A B' p' k) hNt hP hPt
      (fun k _ ↦ ⟨_, (vB k).1, (vB' k).1⟩) (fun k _ ↦ ⟨_, (vB k).2.1, (vB' k).2.1⟩)
      (fun k _ ↦ ⟨_, (vB k).2.2.1, (vB' k).2.2.1⟩)
      (fun k _ ↦ ⟨_, (vB k).2.2.2, (vB' k).2.2.2⟩),
    integral_integral_sum_mul_mul_sin_eq_rule_of_le univ
      (fun k ↦ (B.pressureGradientTrig k : Tab)) (fun k ↦ B'.pressureGradientTrig k)
      hNt hP hPt
      (fun k _ ↦ ⟨_, (hpg B k).1, (hpg B' k).1⟩) (fun k _ ↦ ⟨_, (hpg B k).2.1, (hpg B' k).2.1⟩)
      (fun k _ ↦ ⟨_, (hpg B k).2.2.1, (hpg B' k).2.2.1⟩)
      (fun k _ ↦ ⟨_, (hpg B k).2.2.2, (hpg B' k).2.2.2⟩),
    integral_integral_mul_cos_sum_mul_mul_sin_eq_rule univ (fun k ↦ velSubTrig A B p k)
      (fun k ↦ B'.reducedPressureGradientTrig k) hN0 hNc hP (by omega)
      (fun k _ ↦ ⟨_, (vB k).1, (B'.reducedPressureGradientTrig_parity k).1⟩)
      (fun k _ ↦ ⟨_, (vB k).2.1, (B'.reducedPressureGradientTrig_parity k).2.1⟩)
      (fun k _ ↦ ⟨_, (vB k).2.2.1, (B'.reducedPressureGradientTrig_parity k).2.2.1⟩)
      (fun k _ ↦ ⟨_, (vB k).2.2.2, (B'.reducedPressureGradientTrig_parity k).2.2.2⟩),
    integral_integral_mul_cos_sum_mul_mul_sin_eq_rule univ (fun k ↦ velSubTrig A B' p' k)
      (fun k ↦ B.reducedPressureGradientTrig k) hN0 hNc hP (by omega)
      (fun k _ ↦ ⟨_, (vB' k).1, (B.reducedPressureGradientTrig_parity k).1⟩)
      (fun k _ ↦ ⟨_, (vB' k).2.1, (B.reducedPressureGradientTrig_parity k).2.1⟩)
      (fun k _ ↦ ⟨_, (vB' k).2.2.1, (B.reducedPressureGradientTrig_parity k).2.2.1⟩)
      (fun k _ ↦ ⟨_, (vB' k).2.2.2, (B.reducedPressureGradientTrig_parity k).2.2.2⟩),
    sum_sum_weights, sum_sum_weights, sum_sum_weights, sum_sum_weights]
  simp only [splitSumAt, mul_add, sum_add_distrib, mul_left_comm _ (μ ^ 2), mul_left_comm _ μ,
    ← mul_sum]
  ring

end NavierStokes.Nonuniqueness.Determinant
