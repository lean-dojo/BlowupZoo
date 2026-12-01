/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalTimeVelocityCutoff.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.TimeCutoffCommutation
public import Euler.Torus.Terminal.TimeCutoffRates

/-!
# The time derivatives of the truncation difference and of the increment of a stage

The tail estimate of the Fourier cutoff holds for the time derivatives of the truncation difference
`S_Λ V - V`. `TorusEuler.TruncatedChildStage.slabTimeJet_increment_rate`: if `V = U + O + M`,
`Λ = λ⁵`, `∂ₜ^q V` is at most `λ^(2(P+1)+e)` in `C^{P,1/2}` and `∂ₜ^q M` at most `½ λ⁻¹` in
`C^{m,1/2}`, then `∂ₜ^q (S_Λ V - U - O)` is at most `λ⁻¹` in `C^{m,1/2}`. It asks for `λ ≥ 2`,
`5m+5+e ≤ 3P` and a tail constant `terminalCutoffTailCost P ≤ λ`.
`Euler.Torus.Terminal.StageFromGraph` applies it to the cutoff of a scheduled step.

## Motivation

Lemma 1.2 of the auxiliary note on terminal smoothness bounds the time derivatives of the
increment `U_j - U_{j-1} - O_j` by `λ_j⁻¹` in every `C^{m,1/2}`. The note proves it in its paragraph
on the truncation difference in Section 2: the increment is the mean part `W̄` of the expansion
plus the truncation difference `v_Λ = S_Λ V - V`, the first is at most `½ λ⁻¹` by (2.4), and the
second is small by the tail bound (B.2) of the paper at the order of the depth `P`, because
`∂ₜ^q v_Λ = (S_Λ - Id) ∂ₜ^q V`. How large is the time derivative of the truncation difference, and
what is the resulting bound for the increment? This module proves both for a Fourier cutoff with
the fixed symbol. The module serves the auxiliary theorem on terminal smoothness, not Theorem
1.1.

## The idea

The cutoff commutes with the time derivative at a fixed point. So the time derivative of order
`q` of `S_Λ V - V` is the truncation difference of the time derivative of order `q` of `V`, and
the tail estimate applies to it as it does to `V`: in `C^{m,1/2}` it is at most a constant times
`Λ^(m - P)` times the `C^{P,1/2}` norm of that time derivative, for `m ≤ P`. If the approximate
solution is `V = U + O + M`, the parent plus the oscillation plus the mean correction, then the
truncated field minus `U` minus `O` is `M + (S_Λ V - V)`, and the triangle inequality adds the two
bounds. With `Λ = λ⁵`, the bound `λ^(2(P + 1) + e)` for `∂ₜ^q V` in `C^{P,1/2}` and a depth `P` with
`5m + 5 + e ≤ 3P`, the second term is at most `½ λ⁻¹`, and with `½ λ⁻¹` for the mean correction the
sum is at most `λ⁻¹`.

## Main results

* **definition** `TorusEuler.terminalCutoffTailCost`: the constant of the tail estimate (B.2) for
  the fixed symbol `dyadicMultiplierCutoff` at the order `P`.
* **family** `TorusEuler.TruncatedChildStage.slabTimeJet_velocityTail`: for every truncated stage
  with the fixed symbol and a cutoff frequency `Λ > 0`, over a smooth periodic `V` on `[0, T]`,
  and for `m ≤ P`: at every time of `[0, T]` the time derivative of order `q` of the truncated
  velocity minus `V` is in `C^{m,1/2}` with norm at most
  `terminalCutoffTailCost P · Λ^(m - P)` times the `C^{P,1/2}` norm of the time derivative of order
  `q` of `V`.
* **family** `TorusEuler.TruncatedChildStage.slabTimeJet_increment`: if moreover `V = U + O + M`
  on `[0, T]` with `M` smooth and `∂ₜ^q M` in `C^{m,1/2}`, then the time derivative of order `q` of
  the truncated velocity minus `U` minus `O` is in `C^{m,1/2}` with norm at most the norm of
  `∂ₜ^q M` plus the bound of the previous statement.
* **family** `TorusEuler.TruncatedChildStage.slabTimeJet_increment_rate`: with the cutoff
  frequency `λ⁵`, `λ ≥ 2`, `5m + 5 + e ≤ 3P`, `terminalCutoffTailCost P ≤ λ`, the bound
  `λ^(2(P + 1) + e)` for `∂ₜ^q V` in `C^{P,1/2}` and the bound `½ λ⁻¹` for `∂ₜ^q M` in `C^{m,1/2}`:
  the time derivative of order `q` of the truncated velocity minus `U` minus `O` is at most `λ⁻¹`
  in `C^{m,1/2}`.

## Relations

The tail estimate for a cutoff at a fixed time is
`TorusEuler.spatialHolderHalfNorm_cutoffVelocityDifference`
(`Euler.Torus.Induction.TruncatedChildStage`), which the main theorem uses without time
derivatives. The commutation of the cutoff with the time derivative is
`TorusEuler.TruncatedChildStage.slabTimeJet_velocity`
(`Euler.Torus.Terminal.TimeCutoffCommutation`), and the comparison of powers is
`TorusEuler.terminalTime_cutoff_tail_rate` (`Euler.Torus.Terminal.TimeCutoffRates`).
`slabTimeJet_increment_rate` is used by
`TorusEuler.ScheduledEulerConstruction.exists_terminalCutoffCosts`
(`Euler.Torus.Terminal.StageFromGraph`) for the second clause of the step of the induction on
the time order, and `terminalCutoffTailCost` is a row of the table of constants that the
schedule must dominate.

## What stays open

The bound for the time derivatives of `V` in `C^{P,1/2}` and the bound for the mean correction are
hypotheses; for a scheduled step they are
`TorusEuler.ScheduledEulerConstruction.ApproximationTimeBounds` and
`TorusEuler.ScheduledEulerConstruction.MeanTimeBound`. The condition
`terminalCutoffTailCost P ≤ λ` is a condition on the schedule. The constant is not computed.
-/

@[expose] public section

open Set UnitAddTorus
open scoped ContDiff

namespace TorusEuler

noncomputable section

local notation "Slab(" T ")" => Set.prod (Icc (0 : ℝ) T) (univ : Set Vec3)

/-- The constant of the fixed dyadic cutoff tail at the requested depth. It is the constant of
the tail estimate (B.2) of the paper for the Fourier cutoff with the symbol
`dyadicMultiplierCutoff`, at the order `depth`: the difference between a field and its cutoff is
at most this constant times `Λ^(m - depth)` times the `C^{depth,1/2}` norm of the field, in
`C^{m,1/2}`. It depends on the symbol and on `depth` only, and the schedule of the
auxiliary theorem is chosen so that it lies below the frequencies. -/
def terminalCutoffTailCost (depth : ℕ) : ℝ :=
  cutoffHolderTailUniformConstant (cutoffSchwartzKernel
    (fun ξ hξ => dyadicMultiplierCutoff_zero ξ hξ.le) dyadicMultiplierCutoff_smooth) depth

/-- The constant of the tail estimate for the fixed symbol is nonnegative. -/
theorem terminalCutoffTailCost_nonneg (depth : ℕ) : 0 ≤ terminalCutoffTailCost depth := by
  unfold terminalCutoffTailCost cutoffHolderTailUniformConstant cutoffKernelAbsoluteMoment
  positivity

/-- Any fixed Eulerian time derivative of the actual velocity cutoff
satisfies the same Appendix B tail estimate on the closed slab.

Let `s` be a `TruncatedChildStage` on `[0, T]`, `T > 0`, with the symbol `dyadicMultiplierCutoff`
and a cutoff frequency `Λ > 0`, over a field `V` that is smooth on `[0, T] × ℝ³` and periodic. Let
`m ≤ depth`. Then at every time `t` of `[0, T]` the time derivative of order `q` of the truncated
velocity minus `V`, taken at a fixed point, is in `C^{m,1/2}`, with norm at most
`terminalCutoffTailCost depth · Λ^(m - depth)` times the `C^{depth,1/2}` norm of the time
derivative of order `q` of `V` at the time `t`.

This is the bound of the auxiliary note for the time derivatives of the truncation difference
`v_Λ`. The proof uses that the time derivative of the truncated velocity is the cutoff of the
time derivative of `V`, and applies the tail estimate (B.2) to that time derivative. -/
theorem TruncatedChildStage.slabTimeJet_velocityTail {T Λ : ℝ} {V RV : Velocity}
    (s : TruncatedChildStage T Λ dyadicMultiplierCutoff V RV) (hT : 0 < T)
    (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (Slab(T)))
    (hVper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (V t))
    (hΛ : 0 < Λ) {q m depth : ℕ} (hm : m ≤ depth) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let jet := slabTimeJet 0 T q (fun r x => s.velocity r x - V r x) t
    SpatialHolderHalf m jet ∧ spatialHolderHalfNorm m jet ≤
      terminalCutoffTailCost depth * Λ ^ ((m : ℤ) - depth) *
        spatialHolderHalfNorm depth (slabTimeJet 0 T q V t) := by
  intro jet
  obtain ⟨g, hg⟩ := exists_continuousTorusTimeJets hT hV hVper
  have hrep : (fun x => g q t (toUnitTorus x)) = slabTimeJet 0 T q V t := funext (hg q t ht)
  have hG : SpatialHolderHalf depth (fun x => g q t (toUnitTorus x)) := by
    rw [hrep]
    exact spatialHolderHalf_of_contDiff_periodic (slabTimeJet_slice_smooth hT hV q ht)
      (slabTimeJet_periodic hVper q ht) depth
  have h := spatialHolderHalfNorm_cutoffVelocityDifference
    (fun ξ hξ => dyadicMultiplierCutoff_zero ξ hξ.le) dyadicMultiplierCutoff_smooth
    dyadicMultiplierCutoff_unit hΛ (g q t) hm hG
  change SpatialHolderHalf m ((fun x => realVectorFourierCutoff dyadicMultiplierCutoff Λ (g q t)
    (toUnitTorus x)) - (fun x => g q t (toUnitTorus x))) ∧ _ at h
  have hJet : jet = (fun x => realVectorFourierCutoff dyadicMultiplierCutoff Λ (g q t)
      (toUnitTorus x)) - (fun x => g q t (toUnitTorus x)) := by
    funext x
    change iteratedDerivWithin q ((fun r => s.velocity r x) - (fun r => V r x)) (Icc 0 T) t = _
    rw [iteratedDerivWithin_sub ht (uniqueDiffOn_Icc hT)
      ((contDiffOn_timeSlice (f := s.velocity) s.smooth_velocity x).of_le (by simp) t ht)
      ((contDiffOn_timeSlice hV x).of_le (by simp) t ht)]
    change slabTimeJet 0 T q s.velocity t x - slabTimeJet 0 T q V t x = _
    rw [s.slabTimeJet_velocity hT hV g hg q ht x, Pi.sub_apply, hg q t ht x]
  rw [hJet]
  simpa only [terminalCutoffTailCost, hrep] using h

/-- A differentiated mean correction and the differentiated cutoff tail
add to the exact child-minus-parent-minus-oscillation time jet.

Let `s` be a truncated stage as in `slabTimeJet_velocityTail`, and assume that `V = U + O + M` at
every time of `[0, T]`, with `M` smooth on `[0, T] × ℝ³`. Let `m ≤ depth` and let `t` be a time of
`[0, T]` at which the time derivative of order `q` of `M` is in `C^{m,1/2}`. Then the time
derivative of order `q` of the truncated velocity minus `U` minus `O` is in `C^{m,1/2}`, with norm
at most the norm of that time derivative of `M` plus
`terminalCutoffTailCost depth · Λ^(m - depth)` times the `C^{depth,1/2}` norm of the time derivative
of order `q` of `V`.

With `U` the parent, `O` the oscillation and `M` the mean correction this bounds the increment of
Lemma 1.2 of the auxiliary note. The proof writes the difference as `M` plus the truncation
difference and adds the two bounds. -/
theorem TruncatedChildStage.slabTimeJet_increment {T Λ : ℝ} {V RV U O M : Velocity}
    (s : TruncatedChildStage T Λ dyadicMultiplierCutoff V RV) (hT : 0 < T)
    (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (Slab(T)))
    (hVper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (V t))
    (hM : ContDiffOn ℝ ∞ (Function.uncurry M) (Slab(T)))
    (hSplit : ∀ t ∈ Icc 0 T, V t = U t + O t + M t)
    (hΛ : 0 < Λ) {q m depth : ℕ} (hm : m ≤ depth) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hMjet : SpatialHolderHalf m (slabTimeJet 0 T q M t)) :
    let jet := slabTimeJet 0 T q (fun r x => s.velocity r x - U r x - O r x) t
    SpatialHolderHalf m jet ∧ spatialHolderHalfNorm m jet ≤
      spatialHolderHalfNorm m (slabTimeJet 0 T q M t) +
      terminalCutoffTailCost depth * Λ ^ ((m : ℤ) - depth) *
        spatialHolderHalfNorm depth (slabTimeJet 0 T q V t) := by
  intro jet
  let tail : Velocity := fun r x => s.velocity r x - V r x
  have htail := s.slabTimeJet_velocityTail hT hV hVper hΛ hm (q := q) ht
  have hTail : ContDiffOn ℝ ∞ (Function.uncurry tail) (Slab(T)) := s.smooth_velocity.sub hV
  have hJet : jet = slabTimeJet 0 T q M t + slabTimeJet 0 T q tail t := by
    funext x
    have hh : EqOn (fun r => s.velocity r x - U r x - O r x)
        ((fun r => M r x) + fun r => tail r x) (Icc 0 T) := by
      intro r hr
      have hv := congrFun (hSplit r hr) x
      simp only [Pi.add_apply] at hv ⊢
      change s.velocity r x - U r x - O r x = M r x + (s.velocity r x - V r x)
      rw [hv]
      abel
    exact (iteratedDerivWithin_congr hh ht).trans
      (iteratedDerivWithin_add ht (uniqueDiffOn_Icc hT)
        ((contDiffOn_timeSlice hM x).of_le (by simp) t ht)
        ((contDiffOn_timeSlice hTail x).of_le (by simp) t ht))
  rw [hJet]
  have h := spatialHolderHalf_add_exact hMjet htail.1
  exact ⟨h.1, h.2.trans (add_le_add le_rfl htail.2)⟩

/-- The exact omitted increment satisfies the paper's bound once the
selected mean jet and the full-depth approximate velocity jet are bounded.

Let `s` be a truncated stage on `[0, T]` with the symbol `dyadicMultiplierCutoff` and the cutoff
frequency `freq⁵`, over a smooth periodic `V` with `V = U + O + M` and `M` smooth. Let `freq ≥ 2`,
`m ≤ depth`, `5m + 5 + exponent ≤ 3 · depth` and `terminalCutoffTailCost depth ≤ freq`. If at a time
`t` of `[0, T]` the time derivative of order `q` of `V` is at most
`freq^(2(depth + 1) + exponent)` in `C^{depth,1/2}`, and that of `M` is in `C^{m,1/2}` with norm at
most `½ freq⁻¹`, then the time derivative of order `q` of the truncated velocity minus `U` minus
`O` is in `C^{m,1/2}` with norm at most `freq⁻¹`.

This is the bound (1.2) of Lemma 1.2 of the auxiliary note for one step, from its bounds (2.4)
and (2.5). The step of the induction on the time order applies it to the cutoff of a scheduled
step. The proof applies `slabTimeJet_increment` and the comparison of powers
`terminalTime_cutoff_tail_rate`. -/
theorem TruncatedChildStage.slabTimeJet_increment_rate {T freq : ℝ} {V RV U O M : Velocity}
    (s : TruncatedChildStage T (freq ^ (5 : ℕ)) dyadicMultiplierCutoff V RV) (hT : 0 < T)
    (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (Slab(T)))
    (hVper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (V t))
    (hM : ContDiffOn ℝ ∞ (Function.uncurry M) (Slab(T)))
    (hSplit : ∀ t ∈ Icc 0 T, V t = U t + O t + M t)
    {q m depth : ℕ} (hm : m ≤ depth) {t exponent : ℝ} (ht : t ∈ Icc 0 T) (hf : 2 ≤ freq)
    (hD : 5 * (m : ℝ) + 5 + exponent ≤ 3 * depth)
    (hCost : terminalCutoffTailCost depth ≤ freq)
    (hVrate : spatialHolderHalfNorm depth (slabTimeJet 0 T q V t) ≤ freq ^ (2 * ((depth : ℝ) + 1) + exponent))
    (hMrate : SpatialHolderHalf m (slabTimeJet 0 T q M t) ∧
      spatialHolderHalfNorm m (slabTimeJet 0 T q M t) ≤ (1 / 2 : ℝ) * freq⁻¹) :
    let jet := slabTimeJet 0 T q (fun r x => s.velocity r x - U r x - O r x) t
    SpatialHolderHalf m jet ∧ spatialHolderHalfNorm m jet ≤ freq⁻¹ := by
  intro jet
  have hf₀ : 0 < freq := zero_lt_two.trans_le hf
  have h := s.slabTimeJet_increment hT hV hVper hM hSplit (pow_pos hf₀ _) hm ht hMrate.1
  refine ⟨h.1, h.2.trans ?_⟩
  have htail := terminalTime_cutoff_tail_rate hf hCost hD
  rw [Real.rpow_neg_one] at htail
  have hcoef : 0 ≤ terminalCutoffTailCost depth * (freq ^ (5 : ℕ)) ^ ((m : ℤ) - depth) :=
    mul_nonneg (terminalCutoffTailCost_nonneg _) (zpow_nonneg (pow_nonneg hf₀.le _) _)
  exact (add_le_add hMrate.2 ((mul_le_mul_of_nonneg_left hVrate hcoef).trans htail)).trans_eq (by ring)

end

end TorusEuler
