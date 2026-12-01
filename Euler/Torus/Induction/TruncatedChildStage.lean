/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TruncatedChildStage.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Fourier.PressureHessianMultiplier
public import Euler.Torus.Fourier.TruncatedParentPoissonPressure
public import Euler.Torus.Induction.ChildEstimates

/-!
# The frequency cutoff of an approximate solution: Proposition 5.11 and the bounds of the new stage

We cut an approximate solution `V` of the Euler equations off at frequency `Λ ≥ 1` with a smooth
bump function, and bound the cost of the truncation `u = S_Λ V`.
`TorusEuler.TruncatedChildStage.exists_cutoffBounds` gives `C ≥ 0` and, for each depth `P ≥ 2`,
`K ≥ 0` such that the residual of `u` is at most `C ‖R_V‖ + K ε_Λ` in `C^{1,1/2}`, with
`ε_Λ = Λ^(2-P) (1 + ‖V‖_{C^{P,1/2}})²`. `Euler.Torus.Induction.CutoffBudget` applies it, and
`TorusEuler.TruncatedChildStage.scheduled_T2_T3` turns the bounds, with the estimates of the step,
into those of the new stage.

## Motivation

The approximate solution `V` of a step is smooth, but its derivatives are not bounded by powers
of one number, and the next step needs a parent with that property. So the paper replaces `V` by
its truncation `u = S_Λ V` to the frequencies at most `2Λ` (Section 5.7). What does the
truncation cost? Proposition 5.11 answers: the velocity, the residual and the Hessian of the
pressure change by a negative power of `Λ` that is as high as the depth of the expansion. This
module proves that proposition for any approximate solution, and then the arithmetic of items 5
and 6 of the proof of Theorem 7.1 (Section 7.2), which gives the bounds (T2), (T3) and (7.4) for
the truncated field on the schedule.

## The idea

Let `V` be smooth, periodic, odd and divergence free on a time slab, with
`∂ₜV + (V·∇)V + ∇Π = R_V`. The truncation `u = S_Λ V` is again smooth, odd and divergence free.
Its pressure `p` is the function of mean zero with `Δp = -tr((∇u)²)`. With this choice the
residual `R_u = ∂ₜu + (u·∇)u + ∇p` is the Leray projection of `∂ₜu + (u·∇)u`, so it is
divergence free, and it is odd with frequencies at most `4Λ`.

Applying `S_Λ` and the Leray projection `ℙ` to the equation of `V` and subtracting gives (5.58):
`R_u = ℙ (S_Λ R_V + div (v ⊗ u + V ⊗ v + (Id - S_Λ)(V ⊗ V)))` with the tail `v = u - V`. The
tail bound (B.2) of Lemma B.1 at the order `P` gives `‖v‖ ≤ K Λ^(s-P) ‖V‖` in `C^{s,1/2}`, where
`‖V‖` is the norm in `C^{P,1/2}`. The three quadratic tensors are then at most a constant times
`ε_Λ = Λ^(2-P) (1 + ‖V‖)²` in `C^{2,1/2}`, and `ℙ` is bounded on Hölder spaces. This bounds `v`
in `C^{2,1/2}` and `R_u` in `C^{1,1/2}`. For the pressure,
`Δ(p - Π) = -tr(∇v ∇V) - tr(∇u ∇v) - div R_V`, and the Hessian of the inverse Laplacian is bounded
on `C^{0,1/2}`. Together these are the bounds (5.56), with a constant `C` that does not depend on
the depth and a constant `K` that does.

On the schedule `Λ` is the fifth power of the new frequency `λ` and the depth is so large that
`K ε_Λ ≤ λ₊⁻⁵` for the next frequency `λ₊`, which is (7.12). Then the residual of `u` is at most
`C λ₊^(-7/2) + λ₊⁻⁵ ≤ λ₊⁻³`. The increment `u - U - O`, where `U` is the parent and `O` the
oscillation, is the mean plus the tail and is at most `λ⁻¹` in `C^{m,1/2}` for `m` up to the
order of the step. The supremum of `u` is at most `μ + 2 λ⁻¹ ≤ λ`. The flow bound
`C_step λ^(1/4)` of Lemma 5.10 is at most `λ`. And the Hessian of `p` exceeds that of the parent
pressure by at most `μ⁻¹`, which adds one term to the sum in (T3). This module is the assembly
of the frequency cutoff and of the estimates for the next parent.

## Main results

* **definition** `TorusEuler.TruncatedChildStage`: for a time `T`, a cutoff radius `Λ`, a cutoff
  function `ψ` and fields `V` and `RV` on `[0, T]`: the truncation `u = S_Λ V` with a pressure
  that is smooth on the closed slab, periodic, of mean zero and solves `Δp = -tr((∇u)²)`. The
  velocity is smooth, odd, divergence free and has frequencies at most `2Λ`, and the residual is
  both the Leray projection of `∂ₜu + (u·∇)u` and the right side of (5.58).
* **all** `TorusEuler.nonempty_truncatedChildStage`: for every `T > 0`, every `Λ`, every even
  function `ψ` and every smooth, periodic, odd, divergence free `V` on `[0, T]` that satisfies
  `∂ₜV + (V·∇)V + ∇Π = RV` with a smooth periodic `Π` at each time and a smooth periodic `RV`, such
  a record exists.
* **definition** `TorusEuler.TruncatedChildStage.CutoffBounds`: the bounds (5.56) at every time
  of the slab, with constants `C` and `K`, at the depth `P`, together with the tail bound
  `‖u - V‖ ≤ K Λ^(m-P) ‖V‖` in `C^{m,1/2}` for `m ≤ P`.
* **all** `TorusEuler.TruncatedChildStage.exists_cutoffBounds`: for a smooth `ψ` that is one on
  the unit ball and zero outside the ball of radius two, there is `C ≥ 0`, and for every `P ≥ 2`
  there is `K ≥ 0`, such that these bounds hold for every such record with `T > 0` and `Λ ≥ 1`,
  when `V` and `RV` are smooth, `V` is divergence free and the equation above holds.
* **all** `TorusEuler.TruncatedChildStage.divergence_free_residual`,
  `TorusEuler.TruncatedChildStage.odd_residual` and
  `TorusEuler.TruncatedChildStage.residual_projectedData`: for `T > 0` and `Λ ≥ 0` the residual of
  every such record is divergence free and odd, and it has frequencies at most `4Λ`.
* **all** `TorusEuler.TruncatedChildStage.cutoffTail_for_childFlow`: for every such record with
  these bounds at a depth `P ≥ 2` and with `V` smooth and divergence free, if `K ε_Λ ≤ next⁻⁵` on
  the slab and `1 ≤ freq ≤ next`, then the tail `u - V` is smooth, periodic, divergence free and
  at most `freq^(-5/2)` in `C^{2,1/2}`. This is the hypothesis on the perturbation in Lemma 5.10.
* **family** `TorusEuler.TruncatedChildStage.scheduled_increment`: on a schedule, with
  `Λ = λ⁵`, `V = U + O + W̄`, the mean `W̄` at most `Cmean D^(b(m+2)) λ^(-5/2)` in `C^{m,1/2}`
  for `m ≤ q`, `Cmean ≤ μ` and `K ε_Λ ≤ λ₊⁻⁵`: `u - U - O` is at most `λ⁻¹` in `C^{m,1/2}` for
  `m ≤ q`. This is the second bound of (7.4).
* **family** `TorusEuler.TruncatedChildStage.scheduled_T2_T3`: on a schedule, from the cutoff
  bounds, the flow bound of Lemma 5.10, the bounds for the parent, the oscillation, the increment,
  the residual of `V` and the Fourier tail, and the two bounds for the Hessians of the parent
  pressure and of `Π`: `‖u‖ ≤ λ`, the flow of `u` has Jacobians at most `λ`, `|R_u| ≤ λ₊⁻³`, and
  `D²p ≤ (∑_{i ≤ j} λ_i⁻¹) Id`. These are (T2) and (T3) for the new stage.

## Relations

The cutoff is `TorusEuler.realVectorFourierCutoff`, and its tail bound is
`TorusEuler.spatialHolderHalfNorm_realVectorCutoffTail`
(`Euler.Torus.Fourier.PhysicalCutoffEstimates`). The existence uses
`TorusEuler.exists_truncatedParent_T1` (`Euler.Torus.Fourier.TruncatedParentAdmissibility`),
`TorusEuler.exists_realFourierCutoffPoissonPressure`
(`Euler.Torus.Fourier.TruncatedParentPoissonPressure`) and
`TorusEuler.closedSlabLerayMomentum_realFourierCutoff`
(`Euler.Torus.Fourier.TruncatedParentProjectedMomentum`). The bounds for the residual and for the
pressure use `TorusEuler.truncatedEulerProjectedResidual_holder_bound`
(`Euler.Torus.Fourier.TruncatedParentResidual`) and
`TorusEuler.norm_cutoffPressureHessian_of_residual_le`
(`Euler.Torus.Fourier.PressureHessianMultiplier`). The arithmetic on the schedule is that of
`Euler.Torus.Induction.ChildEstimates`: `TorusEuler.frequencySchedule_child_velocity_increment`,
`TorusEuler.frequencySchedule_child_T2` and `TorusEuler.frequencySchedule_child_T3`.

`TorusEuler.exists_inductiveCutoffBudget` (`Euler.Torus.Induction.CutoffBudget`) applies the two
general theorems to the expansion of a step, with the fixed dyadic cutoff function.
`TorusEuler.exists_inductiveEulerChild_of_physicalCutoff`
(`Euler.Torus.Induction.PhysicalWaveStageClosure`) uses the scheduled theorems, and
`TorusEuler.InductiveEulerStage.ofTruncatedChildStage` turns the record into a stage.
`TorusEuler.paperProposition511_physicalCutoff` (`Euler.Torus.Paper.PhysicalCutoff`) is
Proposition 5.11 in the form of the paper. The lemmas on the residual on a closed slab are also
used for the parents (`Euler.Torus.Induction.ParentGeometry`) and in the folder `Terminal/`.

## What stays open

The module does not bound `V` itself: the size of `V` in `C^{P,1/2}`, its residual, the mean, the
oscillation, the flow and the Hessian of `Π` are hypotheses of the scheduled theorems, proved in
the modules `Euler.Torus.Induction.StageVelocityBounds`,
`Euler.Torus.Induction.StageResidualBounds`, `Euler.Torus.Induction.StageProfileFlowBounds` and
`Euler.Torus.Induction.StagePressureBounds`. The one-sided bound (5.57) of Proposition 5.11 is
not a separate theorem here: `TorusEuler.TruncatedChildStage.pressureHessian_le_of_cutoff` gives
the step from the norm bound of (5.56) to a one-sided bound, and `scheduled_T2_T3` uses it. The
constants `C` and `K` are not computed. The cutoff function need not be radial nor have values in
`[0, 1]`.
-/

@[expose] public section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)

/-- The spatial order-zero half-Hölder norm controls pointwise values. -/
theorem norm_apply_le_spatialHolderHalfNorm_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Vec3 → E} (hf : SpatialHolderHalf 0 f) (x : Vec3) :
    ‖f x‖ ≤ spatialHolderHalfNorm 0 f := by
  obtain ⟨_, hs, hq⟩ := (spatialHolderHalf_zero_iff f).mp hf
  have hq₀ : 0 ≤ spatialHolderHalfSeminorm f := by
    have h := le_ciSup hq ((0 : Vec3), (0 : Vec3))
    rw [show spatialHolderHalfQuotient f (0, 0) = 0 by simp [spatialHolderHalfQuotient]] at h
    exact h
  rw [spatialHolderHalfNorm_zero_eq]
  exact (norm_le_spatialSupNorm hs x).trans (le_add_of_nonneg_right hq₀)

private theorem cutoffPressure_descend_fderiv {f : Vec3 → Vec3}
    (hf : ContDiff ℝ ∞ f) (hper : SpatiallyPeriodic f) :
    ∃ F : HalfHolder (UnitAddTorus (Fin 3)) (Vec3 →L[ℝ] Vec3),
      (∀ x, HalfHolder.eval (toUnitTorus x) F = fderiv ℝ f x) ∧
      ‖F‖ ≤ Real.sqrt 2 * spatialHolderHalfNorm 1 f := by
  have hD := spatialHolderHalf_fderiv_zero (spatialHolderHalf_of_contDiff_periodic hf hper 1)
  obtain ⟨F, hF, hN⟩ := exists_halfHolder_of_spatialHolderHalf_zero
    (hper.fderiv (hf.differentiable (by simp))) hD.1
  exact ⟨F, hF, hN.trans (mul_le_mul_of_nonneg_left hD.2 (Real.sqrt_nonneg _))⟩

/-- The periodic Poisson pressure difference obeys the cutoff estimate in the physical half-Hölder norm. -/
theorem spatialHolderHalfNorm_cutoffPressureHessian_of_residual_le
    {u v w R : Vec3 → Vec3} {p pi : Vec3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hRs : ContDiff ℝ ∞ R)
    (hp : ContDiff ℝ ∞ p) (hpi : ContDiff ℝ ∞ pi)
    (huper : SpatiallyPeriodic u) (hvper : SpatiallyPeriodic v) (hRper : SpatiallyPeriodic R)
    (hpper : SpatiallyPeriodic p) (hpiper : SpatiallyPeriodic pi)
    (hdivV : ∀ x, divergence v x = 0) (hw : Differentiable ℝ w)
    (hdivW : ∀ x, divergence w x = 0)
    (hP : ∀ x, divergence (gradient p) x =
      -LinearMap.trace ℝ Vec3 ((fderiv ℝ u x).comp (fderiv ℝ u x)).toLinearMap)
    (hR : ∀ x, w x + fderiv ℝ v x (v x) + gradient pi x = R x) :
    spatialHolderHalfNorm 0 (fderiv ℝ (gradient (fun y => p y - pi y))) ≤
      (24 * ‖pressureHessianMultiplier‖) * (spatialHolderHalfNorm 1 (u - v) *
        (spatialHolderHalfNorm 1 u + spatialHolderHalfNorm 1 v) + spatialHolderHalfNorm 1 R) := by
  let d := fun x => p x - pi x
  have hd : ContDiff ℝ ∞ d := hp.sub hpi
  have hdper : SpatiallyPeriodic d := fun n x => by simp only [d, hpper n x, hpiper n x]
  have hG : ContDiff ℝ ∞ (gradient d) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (hd.fderiv_right (m := ∞) (by simp))
  have hGper : SpatiallyPeriodic (gradient d) := hdper.gradient (hd.differentiable (by simp))
  have hH : ContDiff ℝ ∞ (fderiv ℝ (gradient d)) := hG.fderiv_right (m := ∞) (by simp)
  have hHper : SpatiallyPeriodic (fderiv ℝ (gradient d)) := hGper.fderiv (hG.differentiable (by simp))
  have hsubper : SpatiallyPeriodic (u - v) := fun n x => by
    simp only [Pi.sub_apply, huper n x, hvper n x]
  obtain ⟨U, hU, hUb⟩ := cutoffPressure_descend_fderiv hu huper
  obtain ⟨V, hV, hVb⟩ := cutoffPressure_descend_fderiv hv hvper
  obtain ⟨D, hD, hDb⟩ := cutoffPressure_descend_fderiv (hu.sub hv) hsubper
  obtain ⟨DR, hDR, hDRb⟩ := cutoffPressure_descend_fderiv hRs hRper
  obtain ⟨H, hHrep, _⟩ := exists_halfHolder_of_spatialHolderHalf_zero hHper
    (spatialHolderHalf_of_contDiff_periodic hH hHper 0)
  obtain ⟨pDiff, hpDiff⟩ := hdper.exists_continuousTorusFunction hd.continuous
  have hDeq : U - V = D := by
    apply HalfHolder.ext
    intro a
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective a
    simp only [map_sub, hU, hV, hD]
    rw [fderiv_fun_sub (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
  have hNorm := norm_cutoffPressureHessian_of_residual_le U V DR H
    (hv.of_le (by simp)) (hp.of_le (by simp)) (hpi.of_le (by simp)) hdper pDiff hpDiff
    hU hV hDR hHrep hdivV hw hdivW hP hR
  rw [hDeq] at hNorm
  have hPull : spatialHolderHalfNorm 0 (fderiv ℝ (gradient d)) ≤ 2 * ‖H‖ := by
    have h := (spatialHolderHalf_zero_of_halfHolder H).2
    rwa [funext hHrep] at h
  let a := spatialHolderHalfNorm 1 (u - v)
  let b := spatialHolderHalfNorm 1 u + spatialHolderHalfNorm 1 v
  let c := spatialHolderHalfNorm 1 R
  have hS : ‖U‖ + ‖V‖ ≤ Real.sqrt 2 * b := by
    simpa only [b, mul_add] using add_le_add hUb hVb
  have hD0 : 0 ≤ Real.sqrt 2 * a := (norm_nonneg D).trans hDb
  have hc : 0 ≤ c := (mul_nonneg_iff_of_pos_left (Real.sqrt_pos.2 (by norm_num))).1
    ((norm_nonneg DR).trans hDRb)
  have h1 : ‖D‖ * (‖U‖ + ‖V‖) ≤ 2 * (a * b) := by
    calc
      _ ≤ (Real.sqrt 2 * a) * (Real.sqrt 2 * b) :=
        mul_le_mul hDb hS (add_nonneg (norm_nonneg _) (norm_nonneg _)) hD0
      _ = 2 * (a * b) := by
        calc
          _ = Real.sqrt 2 ^ 2 * (a * b) := by ring
          _ = _ := by rw [Real.sq_sqrt (by norm_num)]
  have h2 : ‖DR‖ ≤ 2 * c := hDRb.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_left (by norm_num) |>.2 (by norm_num)) hc)
  have h3 : 6 * ‖D‖ * (‖U‖ + ‖V‖) + 3 * ‖DR‖ ≤ 12 * (a * b + c) := by
    rw [mul_assoc 6]
    linarith
  change spatialHolderHalfNorm 0 (fderiv ℝ (gradient d)) ≤ _ * (a * b + c)
  calc
    _ ≤ 2 * ‖H‖ := hPull
    _ ≤ 2 * (‖pressureHessianMultiplier‖ * (6 * ‖D‖ * (‖U‖ + ‖V‖) + 3 * ‖DR‖)) :=
      mul_le_mul_of_nonneg_left hNorm (by norm_num)
    _ ≤ 2 * (‖pressureHessianMultiplier‖ * (12 * (a * b + c))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (norm_nonneg pressureHessianMultiplier)) (by norm_num)
    _ = _ := by ring

/-- The velocity difference, in the sign used for the child increment. -/
theorem spatialHolderHalfNorm_cutoffVelocityDifference
    {ψ : Vec3 → ℝ} (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1) {Λ : ℝ} (hΛ : 0 < Λ)
    (g : C(UnitAddTorus (Fin 3), Vec3)) {P m : ℕ} (hm : m ≤ P)
    (hg : SpatialHolderHalf P (fun x => g (toUnitTorus x))) :
    let V : Vec3 → Vec3 := fun x => g (toUnitTorus x)
    let u : Vec3 → Vec3 := fun x => realVectorFourierCutoff ψ Λ g (toUnitTorus x)
    SpatialHolderHalf m (u - V) ∧ spatialHolderHalfNorm m (u - V) ≤
      cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) P *
        Λ ^ ((m : ℤ) - P) * spatialHolderHalfNorm P V := by
  intro V u
  have h := spatialHolderHalfNorm_realVectorCutoffTail hψ hs hunit hΛ g hm hg
  change SpatialHolderHalf m (V - u) ∧ _ at h
  have hNeg := spatialHolderHalf_neg h.1
  rw [neg_sub] at hNeg
  exact ⟨hNeg.1, hNeg.2.trans_le h.2⟩

/-- The quadratic velocity factor in the cutoff pressure error has the
same depth-dependent scale as the projected residual. -/
theorem spatialHolderHalfNorm_cutoffPressureTailProduct
    {ψ : Vec3 → ℝ} (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (g : C(UnitAddTorus (Fin 3), Vec3)) {P : ℕ} (hP : 2 ≤ P)
    (hg : SpatialHolderHalf P (fun x => g (toUnitTorus x))) :
    let V : Vec3 → Vec3 := fun x => g (toUnitTorus x)
    let u : Vec3 → Vec3 := fun x => realVectorFourierCutoff ψ Λ g (toUnitTorus x)
    let C := cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) P
    spatialHolderHalfNorm 1 (u - V) * (spatialHolderHalfNorm 1 u + spatialHolderHalfNorm 1 V) ≤
      C * (2 + C) * (Λ ^ ((2 : ℤ) - P) * (1 + spatialHolderHalfNorm P V)^2) := by
  intro V u C
  let M := spatialHolderHalfNorm P V
  have hM : 0 ≤ M := (norm_nonneg _).trans
    (norm_iteratedFDeriv_le_spatialHolderHalfNorm hg (Nat.zero_le P) 0)
  have hC : 0 ≤ C := by
    change 0 ≤ cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) P
    unfold cutoffHolderTailUniformConstant cutoffKernelAbsoluteMoment
    positivity
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ
  have hv := spatialHolderHalf_mono (one_le_two.trans hP) hg
  have ht := spatialHolderHalfNorm_cutoffVelocityDifference hψ hs hunit hΛ₀ g
    (show 1 ≤ P from one_le_two.trans hP) hg
  change SpatialHolderHalf 1 (u - V) ∧
    spatialHolderHalfNorm 1 (u - V) ≤ C * Λ ^ ((1 : ℤ) - P) * M at ht
  have htNonneg : 0 ≤ spatialHolderHalfNorm 1 (u - V) := (norm_nonneg _).trans
    (norm_iteratedFDeriv_le_spatialHolderHalfNorm ht.1 (Nat.zero_le 1) 0)
  have hpow (n : ℤ) (hn : (1 : ℤ) - P ≤ n) : Λ ^ ((1 : ℤ) - P) ≤ Λ ^ n :=
    zpow_le_zpow_right₀ hΛ hn
  have htSmall : spatialHolderHalfNorm 1 (u - V) ≤ C * M := by
    calc
      _ ≤ C * Λ ^ ((1 : ℤ) - P) * M := ht.2
      _ ≤ C * Λ ^ (0 : ℤ) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow 0 (by omega)) hC) hM
      _ = C * M := by rw [zpow_zero, mul_one]
  have htDepth : spatialHolderHalfNorm 1 (u - V) ≤ C * Λ ^ ((2 : ℤ) - P) * M :=
    ht.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpow ((2 : ℤ) - P) (by omega)) hC) hM)
  have hu : spatialHolderHalfNorm 1 u ≤ (1 + C) * M := by
    calc
      _ = spatialHolderHalfNorm 1 ((u - V) + V) := by rw [sub_add_cancel]
      _ ≤ spatialHolderHalfNorm 1 (u - V) + spatialHolderHalfNorm 1 V :=
        (spatialHolderHalf_add_exact ht.1 hv.1).2
      _ ≤ C * M + M := add_le_add htSmall hv.2
      _ = (1 + C) * M := by ring
  calc
    _ ≤ spatialHolderHalfNorm 1 (u - V) * ((1 + C) * M + M) :=
      mul_le_mul_of_nonneg_left (add_le_add hu hv.2) htNonneg
    _ ≤ (C * Λ ^ ((2 : ℤ) - P) * M) * ((1 + C) * M + M) :=
      mul_le_mul_of_nonneg_right htDepth (by positivity)
    _ = C * (2 + C) * (Λ ^ ((2 : ℤ) - P) * M ^ 2) := by ring
    _ ≤ _ := by gcongr; linarith

/-- One application of the final Fourier cutoff to the approximate velocity.
Its pressure and residual are the physical fields on the closed slab.

For a time `T`, a radius `Λ`, a cutoff function `ψ` and fields `V` and `RV`, the record holds:
continuous functions on the torus whose lifts are `V t` and `RV t` at the times of `[0, T]`
(`approximateTorus`, `approximateResidualTorus`); the velocity `u = S_Λ V`, which multiplies the
Fourier coefficient of `V` at `ξ` by `ψ (ξ / Λ)` (`torusVelocity`, `cutoff`); and a pressure. The
fields say that the lift of `u` is smooth on `[0, T] × ℝ³`, odd and divergence free, that its
Fourier coefficients vanish above `2Λ`, that the pressure is smooth on the slab, periodic and of
mean zero and solves `Δp = -tr((∇u)²)`, and that the residual `∂ₜu + (u·∇)u + ∇p` equals both
the Leray projection of `∂ₜu + (u·∇)u` (`projected_eq`) and the projection of the cutoff terms on
the right side of (5.58) (`residual_cutoff`).

This is the field `u` of Proposition 5.11 of the paper with its pressure, without any estimate.
`TorusEuler.nonempty_truncatedChildStage` constructs it, and
`TorusEuler.InductiveEulerStage.ofTruncatedChildStage` makes a stage of the induction from it. -/
structure TruncatedChildStage (T Λ : ℝ) (ψ : Vec3 → ℝ)
    (V RV : Velocity) where
  approximateTorus : ℝ → C(Labels, Vec3)
  approximateResidualTorus : ℝ → C(Labels, Vec3)
  torusVelocity : ℝ → C(Labels, Vec3)
  pressure : Pressure
  approximate_rep : ∀ t ∈ Icc 0 T, ∀ x, approximateTorus t (toUnitTorus x) = V t x
  approximateResidual_rep : ∀ t ∈ Icc 0 T, ∀ x,
    approximateResidualTorus t (toUnitTorus x) = RV t x
  cutoff : ∀ t z, torusVelocity t z = realVectorFourierCutoff ψ Λ (approximateTorus t) z
  smooth_velocity : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => torusVelocity z.1 (toUnitTorus z.2))
    (Icc 0 T ×ˢ (univ : Set Vec3))
  odd_velocity : ∀ t ∈ Icc 0 T, Function.Odd (fun x => torusVelocity t (toUnitTorus x))
  divergence_free : ∀ t ∈ Icc 0 T, ∀ x, divergence (fun y => torusVelocity t (toUnitTorus y)) x = 0
  velocity_band : ∀ t ∈ Icc 0 T, RealTorusFourierBand (2 * Λ) (torusVelocity t)
  smooth_pressure : ContDiffOn ℝ ∞ (Function.uncurry pressure) (Icc 0 T ×ˢ (univ : Set Vec3))
  periodic_pressure : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (pressure t)
  mean_zero_pressure : ∀ t ∈ Icc 0 T, (∫ x in centeredCell, pressure t x) = 0
  poisson : ∀ t ∈ Icc 0 T, ∀ x, divergence (gradient (pressure t)) x =
    -LinearMap.trace ℝ Vec3 ((fderiv ℝ (fun y => torusVelocity t (toUnitTorus y)) x).comp
      (fderiv ℝ (fun y => torusVelocity t (toUnitTorus y)) x)).toLinearMap
  projected_eq : ∀ t ∈ Icc 0 T,
    momentumResidual (Icc 0 T) (fun r x => torusVelocity r (toUnitTorus x)) pressure t =
      closedSlabLerayMomentum 0 T (fun r x => torusVelocity r (toUnitTorus x)) t
  residual_cutoff : ∀ t ∈ Icc 0 T,
    momentumResidual (Icc 0 T) (fun r x => torusVelocity r (toUnitTorus x)) pressure t =
      truncatedEulerProjectedResidual periodicLerayHolderLift ψ Λ
        (approximateTorus t) (approximateResidualTorus t)

namespace TruncatedChildStage

variable {T Λ : ℝ} {ψ : Vec3 → ℝ} {V RV : Velocity}

/-- Real velocity on the Euclidean lift. -/
def velocity (s : TruncatedChildStage T Λ ψ V RV) : Velocity :=
  fun t x => s.torusVelocity t (toUnitTorus x)

/-- The true momentum residual computed using the selected pressure. -/
def residual (s : TruncatedChildStage T Λ ψ V RV) : Velocity :=
  momentumResidual (Icc 0 T) s.velocity s.pressure

/-- The lift to `ℝ³` of the truncated velocity is periodic at every time, because it is a function
on the torus composed with the projection. -/
theorem periodic_velocity (s : TruncatedChildStage T Λ ψ V RV) (t : ℝ) :
    SpatiallyPeriodic (s.velocity t) := by
  intro n x
  exact congrArg (s.torusVelocity t) ((toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩)

end TruncatedChildStage

/-- If a velocity `u` and a pressure `p` are smooth on the closed slab `[0, T] × ℝ³`, `T > 0`,
then so is the residual `∂ₜu + (u·∇)u + ∇p` of the momentum equation, where the time derivative
is taken within `[0, T]`. -/
theorem contDiffOn_closedSlab_momentumResidual {T : ℝ} (hT : 0 < T)
    {u : Velocity} {p : Pressure}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hp : ContDiffOn ℝ ∞ (Function.uncurry p) (Icc 0 T ×ˢ (univ : Set Vec3))) :
    ContDiffOn ℝ ∞ (Function.uncurry (momentumResidual (Icc 0 T) u p))
      (Icc 0 T ×ˢ (univ : Set Vec3)) := by
  let I := Icc (0 : ℝ) T
  let S := I ×ˢ (univ : Set Vec3)
  let D := fderivWithin ℝ (Function.uncurry p) S
  let C := (ContinuousLinearMap.compL ℝ Vec3 (ℝ × Vec3) ℝ).flip
    (ContinuousLinearMap.inr ℝ ℝ Vec3)
  have hD : ContDiffOn ℝ ∞ D S :=
    hp.fderivWithin ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) (by simp)
  have hSpace : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => fderiv ℝ (p z.1) z.2) S := by
    apply (C.contDiff.comp_contDiffOn hD).congr
    rintro ⟨t, x⟩ ht
    exact ((hp.differentiableOn (by simp) (t, x) ht).hasFDerivWithinAt.comp_hasFDerivAt x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
      (Filter.Eventually.of_forall fun y => ⟨ht.1, mem_univ y⟩)).fderiv
  have hGrad : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => gradient (p z.1) z.2) S :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp_contDiffOn hSpace
  have hUSpace : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => fderiv ℝ (u z.1) z.2) S :=
    contDiffOn_spatialDerivative_of_joint_contDiff (uniqueDiffOn_Icc hT) (by simpa using hu)
  exact ((contDiffOn_sliceTimeDerivWithin_Icc hT hu).add (hUSpace.clm_apply hu)).add hGrad

/-- At a time `t` of `[0, T]`, the residual of the momentum equation is periodic when the velocity
is periodic at every time of the slab, the pressure is periodic at the time `t`, and both are
smooth at the time `t`. -/
theorem spatiallyPeriodic_closedSlab_momentumResidual {T t : ℝ}
    {u : Velocity} {p : Pressure} (ht : t ∈ Icc 0 T)
    (hu : ContDiff ℝ ∞ (u t)) (hp : ContDiff ℝ ∞ (p t))
    (huPer : ∀ r ∈ Icc 0 T, SpatiallyPeriodic (u r))
    (hpPer : SpatiallyPeriodic (p t)) :
    SpatiallyPeriodic (momentumResidual (Icc 0 T) u p t) := by
  intro k x
  have hTime := derivWithin_congr (fun r hr => huPer r hr k x) (huPer t ht k x)
  simp only [momentumResidual, materialAcceleration, hTime,
    (huPer t ht).fderiv (hu.differentiable (by simp)) k x, huPer t ht k x,
    hpPer.gradient (hp.differentiable (by simp)) k x]

/-- The residual of the momentum equation is divergence free when the velocity is smooth on the
closed slab and divergence free at every time, and the pressure solves `Δp = -tr((∇u)²)` at the
time considered. The divergence of the advection term is `tr((∇u)²)`, which the pressure
cancels. This is why Proposition 5.11 chooses the pressure by this Poisson equation. -/
theorem divergence_closedSlab_momentumResidual {T t : ℝ} (hT : 0 < T)
    {u : Velocity} {p : Pressure} (ht : t ∈ Icc 0 T)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hp : ContDiff ℝ ∞ (p t))
    (hDiv : ∀ r ∈ Icc 0 T, ∀ x, divergence (u r) x = 0)
    (hPoisson : ∀ x, divergence (gradient (p t)) x =
      -LinearMap.trace ℝ Vec3 ((fderiv ℝ (u t) x).comp (fderiv ℝ (u t) x)).toLinearMap)
    (x : Vec3) :
    divergence (momentumResidual (Icc 0 T) u p t) x = 0 := by
  let W : Velocity := fun r y => derivWithin (fun s => u s y) (Icc 0 T) r
  let A : Vec3 → Vec3 := fun y => fderiv ℝ (u t) y (u t y)
  have hWj : ContDiffOn ℝ ∞ (Function.uncurry W) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    contDiffOn_sliceTimeDerivWithin_Icc hT hu
  have hWs := contDiff_spatialSlice hWj ht
  have hus := contDiff_spatialSlice hu ht
  have hAs : ContDiff ℝ ∞ A := (hus.fderiv_right (m := ∞) (by simp)).clm_apply hus
  have hG : ContDiff ℝ ∞ (gradient (p t)) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (hp.fderiv_right (m := ∞) (by simp))
  change divergence (W t + A + gradient (p t)) x = 0
  rw [divergence_add (f := W t + A) (g := gradient (p t))
      ((hWs.add hAs).differentiable (by simp) x) (hG.differentiable (by simp) x),
    divergence_add (f := W t) (g := A)
      (hWs.differentiable (by simp) x) (hAs.differentiable (by simp) x),
    divergence_slabVelocityTimeDerivative hT ht (hu.of_le (by simp)) hDiv]
  change 0 + divergence (fun y => fderiv ℝ (u t) y (u t y)) x + divergence (gradient (p t)) x = 0
  rw [divergence_advection_eq_trace_square (hus.of_le (by simp)) (hDiv t ht), hPoisson,
    zero_add, add_neg_cancel]

/-- Bundled torus slices of the true residual and advection, with the
projected evolution required for the derivative and Fourier-band estimates. -/
theorem exists_closedSlab_momentumResidual_projectedData
    {T Λ t : ℝ} (hT : 0 < T) (hΛ : 0 ≤ Λ) (ht : t ∈ Icc 0 T)
    (U : ℝ → C(Labels, Vec3)) (p : Pressure)
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => U z.1 (toUnitTorus z.2))
      (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hp : ContDiffOn ℝ ∞ (Function.uncurry p) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hpPer : SpatiallyPeriodic (p t))
    (hBand : ∀ r ∈ Icc 0 T, RealTorusFourierBand (2 * Λ) (U r))
    (hDiv : ∀ r ∈ Icc 0 T, ∀ x, divergence (fun y => U r (toUnitTorus y)) x = 0)
    (hProj : let u : Velocity := fun r x => U r (toUnitTorus x)
      momentumResidual (Icc 0 T) u p t = closedSlabLerayMomentum 0 T u t) :
    let u : Velocity := fun r x => U r (toUnitTorus x)
    ∃ R : C(Labels, Vec3), ∃ A : HalfHolder Labels Vec3,
      (∀ x, R (toUnitTorus x) = momentumResidual (Icc 0 T) u p t x) ∧
      RealTorusFourierBand (4 * Λ) R ∧
      (∀ x, HalfHolder.eval (toUnitTorus x) A = fderiv ℝ (u t) x (u t x)) ∧
      ∀ x, HasDerivWithinAt (fun r => u r x)
        (-HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray A) + R (toUnitTorus x))
        (Icc 0 T) t := by
  intro u
  have huJ : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Vec3)) := hu
  have huS := contDiff_spatialSlice huJ ht
  have hpS := contDiff_spatialSlice hp ht
  have huPer (r : ℝ) (_ : r ∈ Icc 0 T) : SpatiallyPeriodic (u r) := fun n x =>
    congrArg (U r) ((toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩)
  let W : Velocity := fun r x => derivWithin (fun s => u s x) (Icc 0 T) r
  let a : Vec3 → Vec3 := fun x => fderiv ℝ (u t) x (u t x)
  have hWj : ContDiffOn ℝ ∞ (Function.uncurry W) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    contDiffOn_sliceTimeDerivWithin_Icc hT huJ
  have hWs := contDiff_spatialSlice hWj ht
  have hWp : SpatiallyPeriodic (W t) := fun n x =>
    derivWithin_congr (fun r hr => huPer r hr n x) (huPer t ht n x)
  have hAs : ContDiff ℝ ∞ a := (huS.fderiv_right (m := ∞) (by simp)).clm_apply huS
  have hAp : SpatiallyPeriodic a := fun n x => by
    change fderiv ℝ (u t) (x + latticeVector n) (u t (x + latticeVector n)) =
      fderiv ℝ (u t) x (u t x)
    rw [(huPer t ht).fderiv (huS.differentiable (by simp)), huPer t ht]
  have hWp0 := spatialHolderHalf_zero_of_contDiff_spatiallyPeriodic (hWs.of_le (by simp)) hWp
  have hAp0 := spatialHolderHalf_zero_of_contDiff_spatiallyPeriodic (hAs.of_le (by simp)) hAp
  obtain ⟨A, hA, _⟩ := exists_halfHolder_of_spatialHolderHalf_zero hAp hAp0
  have hRs := contDiff_spatialSlice (contDiffOn_closedSlab_momentumResidual hT huJ hp) ht
  have hRp := spatiallyPeriodic_closedSlab_momentumResidual ht huS hpS huPer hpPer
  obtain ⟨R, hR⟩ := hRp.exists_continuousTorusFunction hRs.continuous
  have hWfix : periodicLerayHolderLift (W t) = W t :=
    periodicLerayHolderLift_eq_self_of_divergence_free hWs hWp
      (divergence_slabVelocityTimeDerivative hT ht (huJ.of_le (by simp)) hDiv)
  have hPA : periodicLerayHolderLift a =
      fun x => HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray A) := by
    rw [← funext hA, periodicLerayHolderLift_pullback]
  change momentumResidual (Icc 0 T) u p t = periodicLerayHolderLift (W t + a) at hProj
  rw [periodicLerayHolderLift_add hWp hAp hWp0 hAp0, hWfix, hPA] at hProj
  have hDeriv (x : Vec3) :
      HasDerivWithinAt (fun r => u r x)
        (-HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray A) + R (toUnitTorus x))
        (Icc 0 T) t := by
    have hs : ContDiffOn ℝ ∞ (fun r => u r x) (Icc 0 T) :=
      huJ.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun r hr => ⟨hr, mem_univ x⟩)
    have h := (hs.differentiableOn (by simp) t ht).hasDerivWithinAt
    change HasDerivWithinAt (fun r => u r x) (W t x) (Icc 0 T) t at h
    have hd := (hR x).trans (congrFun hProj x)
    have hD : -HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray A) +
        R (toUnitTorus x) = W t x := by
      rw [hd, Pi.add_apply]
      abel
    rw [hD]
    exact h
  exact ⟨R, A, hR, parentResidualFourierBand_of_projectedMomentum hT hΛ ht U R A hu hBand hA hDeriv,
    hA, hDeriv⟩

/-- Construct the actual smooth, odd and solenoidal child and
the jointly smooth mean-zero pressure specified in Proposition 5.11.

Statement: let `T > 0`, and let `V` and `RV` be smooth on `[0, T] × ℝ³` and periodic at each time
of the slab, with `V` odd and divergence free. Assume that at each time `t` of the slab there is
a smooth periodic function `Π t` with `∂ₜV + (V·∇)V + ∇Π = RV` at every point, the time
derivative being taken within `[0, T]`. Then for every even function `ψ` and every `Λ` there is a
record `TruncatedChildStage T Λ ψ V RV`: the truncation `S_Λ V` with its pressure of mean zero.

This is the qualitative half of Proposition 5.11 of the paper, for any approximate solution of
this class and not only for the expansion of a step. The stage closure and the paper-facing
proposition use it. The truncated velocity with its regularity, parity and frequency support
comes from `TorusEuler.exists_truncatedParent_T1`. The pressure comes from
`TorusEuler.exists_realFourierCutoffPoissonPressure`, which also identifies the residual with the
right side of (5.58), and `TorusEuler.closedSlabLerayMomentum_realFourierCutoff` identifies that
with the Leray projection of `∂ₜu + (u·∇)u`. -/
theorem nonempty_truncatedChildStage {T Λ : ℝ} (hT : 0 < T)
    {V RV : Velocity} (approximatePressure : ℝ → EndpointSmoothPotential)
    (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hRV : ContDiffOn ℝ ∞ (Function.uncurry RV) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hVper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (V t))
    (hRVper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (RV t))
    (hVodd : ∀ t ∈ Icc 0 T, Function.Odd (V t))
    (hVdiv : ∀ t ∈ Icc 0 T, ∀ x, divergence (V t) x = 0)
    (hMom : ∀ t ∈ Icc 0 T, ∀ x, derivWithin (fun r => V r x) (Icc 0 T) t +
      fderiv ℝ (V t) x (V t x) + gradient (approximatePressure t).lift x = RV t x)
    {ψ : Vec3 → ℝ} (hEven : Function.Even ψ) :
    Nonempty (TruncatedChildStage T Λ ψ V RV) := by
  classical
  -- the truncated velocity: smooth, odd, divergence free, with frequencies at most `2Λ`
  obtain ⟨gV, hgV, hs, hSlices⟩ := exists_truncatedParent_T1 hT hV hVper hVodd hVdiv hEven Λ
  -- a continuous function on the torus that represents `RV` at each time of the slab
  have hChoose (t : ℝ) : ∃ g : C(Labels, Vec3), t ∈ Icc 0 T →
      ∀ x, g (toUnitTorus x) = RV t x := by
    by_cases ht : t ∈ Icc 0 T
    · obtain ⟨g, hg⟩ := (hRVper t ht).exists_continuousTorusFunction
        (contDiff_spatialSlice hRV ht).continuous
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun ht' => (ht ht').elim⟩
  choose gRV hgRV using hChoose
  -- the pressure of mean zero of the truncated velocity, with the formula (5.58) for its residual
  obtain ⟨p, hp, hP⟩ := exists_realFourierCutoffPoissonPressure (Λ := Λ) hT approximatePressure
    hV hVper hVdiv hMom gV gRV hgV hgRV hEven
  let U (t : ℝ) : C(Labels, Vec3) := by
    refine ⟨realVectorFourierCutoff ψ Λ (gV t), periodicRealPartVector.continuous.comp ?_⟩
    unfold smoothFourierCutoff finiteFourierSum
    exact continuous_finsetSum _ fun k _ => (mFourier k).continuous.smul continuous_const
  refine ⟨{
    approximateTorus := gV
    approximateResidualTorus := gRV
    torusVelocity := U
    pressure := p
    approximate_rep := hgV
    approximateResidual_rep := hgRV
    cutoff := fun _ _ => rfl
    smooth_velocity := hs
    odd_velocity := fun t ht => (hSlices t ht).2.1
    divergence_free := fun t ht => (hSlices t ht).2.2.1
    velocity_band := ?_
    smooth_pressure := hp
    periodic_pressure := fun t ht => (hP t ht).1
    mean_zero_pressure := fun t ht => (hP t ht).2.1
    poisson := fun t ht => (hP t ht).2.2.1
    projected_eq := ?_
    residual_cutoff := fun t ht => (hP t ht).2.2.2
  }⟩
  -- the Fourier coefficients of the truncated velocity vanish above `2Λ`
  · intro t ht k hk
    apply (hSlices t ht).2.2.2 k
    exact fun h => (not_lt_of_ge ((mem_frequencyBand _ _).mp h)) hk
  -- the residual is the Leray projection of the time derivative plus the advection term
  · intro t ht
    exact (hP t ht).2.2.2.trans
      (closedSlabLerayMomentum_realFourierCutoff hT approximatePressure hV hVper hVdiv hMom
        gV gRV hgV hgRV hEven Λ t ht).symm

namespace TruncatedChildStage

variable {T Λ : ℝ} {ψ : Vec3 → ℝ} {V RV : Velocity}

/-- The slice form of the truncation error in (5.56). It is the quantity
`ε_Λ = Λ^(2-P) (1 + ‖V‖)²` that the paper defines in (5.55), at one time `t`, with the norm of
`V t` in `C^{P,1/2}` in the place of the supremum over the times. -/
def truncationError (_s : TruncatedChildStage T Λ ψ V RV) (P : ℕ) (t : ℝ) : ℝ :=
  Λ ^ ((2 : ℤ) - P) * (1 + spatialHolderHalfNorm P (V t))^2

/-- The cutoff and the untruncated approximate velocity use the same
physical lift on each time slice. -/
theorem velocity_eq_cutoff (s : TruncatedChildStage T Λ ψ V RV) (t : ℝ) :
    s.velocity t = fun x => realVectorFourierCutoff ψ Λ (s.approximateTorus t) (toUnitTorus x) :=
  funext fun x => s.cutoff t (toUnitTorus x)

/-- The physical zero-order Hessian error and the first-order residual use a
common constant independent of the depth of the Fourier expansion.

For a truncated field `s` of `V`, a pressure `Π` of `V` at each time (`approximatePressure`), a
depth `P` and constants `C` and `K`, the proposition says, at every time `t` of the slab and with
`ε = s.truncationError P t`:
`all_tails`: for `m ≤ P`, the tail `u - V` is of class `C^{m,1/2}` with norm at most
`K * Λ ^ (m - P)` times the norm of `V t` in `C^{P,1/2}`, which is (B.2);
`tail_two`: the tail is at most `K * ε` in `C^{2,1/2}`;
`residual`: the residual of `u` is of class `C^{1,1/2}` with norm at most `C` times the norm of
`RV t` in `C^{1,1/2}` plus `K * ε`;
`pressure`: the Hessian of `p - Π` is at most the same quantity in `C^{0,1/2}`.
The last three are the bounds (5.56) of Proposition 5.11 of the paper.
`TorusEuler.TruncatedChildStage.exists_cutoffBounds` proves them, and a scheduled stage stores
them. -/
structure CutoffBounds (s : TruncatedChildStage T Λ ψ V RV)
    (approximatePressure : ℝ → EndpointSmoothPotential) (P : ℕ) (C K : ℝ) : Prop where
  all_tails : ∀ m ≤ P, ∀ t ∈ Icc 0 T, SpatialHolderHalf m (s.velocity t - V t) ∧
    spatialHolderHalfNorm m (s.velocity t - V t) ≤
      K * Λ ^ ((m : ℤ) - P) * spatialHolderHalfNorm P (V t)
  tail_two : ∀ t ∈ Icc 0 T,
    spatialHolderHalfNorm 2 (s.velocity t - V t) ≤ K * s.truncationError P t
  residual : ∀ t ∈ Icc 0 T, SpatialHolderHalf 1 (s.residual t) ∧
    spatialHolderHalfNorm 1 (s.residual t) ≤
      C * spatialHolderHalfNorm 1 (RV t) + K * s.truncationError P t
  pressure : ∀ t ∈ Icc 0 T,
    spatialHolderHalfNorm 0 (fderiv ℝ (gradient (fun x => s.pressure t x - (approximatePressure t).lift x))) ≤
      C * spatialHolderHalfNorm 1 (RV t) + K * s.truncationError P t

/-- For smooth periodic functions `p` and `q`, if the Hessian of `p - q` has norm at most `B` in
`C^{0,1/2}`, then `v·D²p(x)v ≤ v·D²q(x)v + B |v|²` at every point `x` and for every vector `v`. A
bound in norm for the difference of two pressures is turned in this way into the one-sided bound
that (T3) needs. -/
theorem pressureHessian_le_of_cutoff {p q : Vec3 → ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hper : SpatiallyPeriodic p) (hqper : SpatiallyPeriodic q)
    {B : ℝ} (hB : spatialHolderHalfNorm 0
      (fderiv ℝ (gradient (fun y => p y - q y))) ≤ B) (x v : Vec3) :
    ⟪v, fderiv ℝ (gradient p) x v⟫_ℝ ≤ ⟪v, fderiv ℝ (gradient q) x v⟫_ℝ + B * ‖v‖ ^ 2 := by
  let d : Vec3 → ℝ := fun y => p y - q y
  have hd : ContDiff ℝ ∞ d := hp.sub hq
  have hdper : SpatiallyPeriodic d := fun n y => by simp only [d, hper n y, hqper n y]
  have hGrad (f : Vec3 → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradient f) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (hf.fderiv_right (m := ∞) (by simp))
  have hH : SpatialHolderHalf 0 (fderiv ℝ (gradient d)) :=
    spatialHolderHalf_of_contDiff_periodic ((hGrad d hd).fderiv_right (m := ∞) (by simp))
      ((hdper.gradient (hd.differentiable (by simp))).fderiv ((hGrad d hd).differentiable (by simp))) 0
  have hG : gradient d = fun y => gradient p y - gradient q y := by
    funext y
    simp only [gradient, d, fderiv_fun_sub (hp.differentiable (by simp) y)
      (hq.differentiable (by simp) y), map_sub]
  have heq : fderiv ℝ (gradient p) x =
      fderiv ℝ (gradient q) x + fderiv ℝ (gradient d) x := by
    rw [hG, fderiv_fun_sub ((hGrad p hp).differentiable (by simp) x)
      ((hGrad q hq).differentiable (by simp) x)]
    abel
  have hOp : ‖fderiv ℝ (gradient d) x‖ ≤ B :=
    (norm_apply_le_spatialHolderHalfNorm_zero hH x).trans hB
  rw [heq, _root_.add_apply, inner_add_right]
  apply add_le_add_right
  calc
    _ ≤ ‖v‖ * ‖fderiv ℝ (gradient d) x v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (B * ‖v‖) :=
      mul_le_mul_of_nonneg_left (((fderiv ℝ (gradient d) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))) (norm_nonneg _)
    _ = B * ‖v‖ ^ 2 := by ring
/-- The cutoff estimates in (5.56), with constants uniform over all smooth
approximate stages on a closed slab.

Statement: let `ψ` be smooth, equal to one on the unit ball and to zero outside the ball of
radius two. There is a constant `C ≥ 0`, and for every depth `P ≥ 2` a constant `K ≥ 0`, with the
following property. Let `T > 0`, `Λ ≥ 1`, let `V` and `RV` be smooth on `[0, T] × ℝ³` with `V`
divergence free, let `Π t` be a smooth periodic function at each time with
`∂ₜV + (V·∇)V + ∇Π = RV` on the slab, and let `s` be a truncated field of `V` at `Λ` with the
cutoff function `ψ`. Then `s.CutoffBounds approximatePressure P C K` holds.

These are the quantitative bounds of Proposition 5.11 of the paper for any approximate solution.
The constant `C` is chosen before the depth, as in the paper, and `K` depends on the depth and
on `ψ`. `TorusEuler.exists_inductiveCutoffBudget` applies the theorem to the expansion of a step.
The tail is the bound (B.2) at the order `P`. The residual is the projected expression (5.58),
bounded by `TorusEuler.truncatedEulerProjectedResidual_holder_bound`. For the pressure, the
difference `p - Π` solves a Poisson equation whose right side is quadratic in the tail plus the
divergence of `RV`, and the bound for the Hessian of its solution is
`spatialHolderHalfNorm_cutoffPressureHessian_of_residual_le`. -/
theorem exists_cutoffBounds
    {ψ : Vec3 → ℝ} (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℕ, 2 ≤ P → ∃ K : ℝ, 0 ≤ K ∧
      ∀ {T Λ : ℝ}, 0 < T → 1 ≤ Λ → ∀ {V RV : Velocity}
      (s : TruncatedChildStage T Λ ψ V RV) (approximatePressure : ℝ → EndpointSmoothPotential),
      ContDiffOn ℝ ∞ (Function.uncurry V) (Icc 0 T ×ˢ (univ : Set Vec3)) →
      ContDiffOn ℝ ∞ (Function.uncurry RV) (Icc 0 T ×ˢ (univ : Set Vec3)) →
      (∀ t ∈ Icc 0 T, ∀ x, divergence (V t) x = 0) →
      (∀ t ∈ Icc 0 T, ∀ x, derivWithin (fun r => V r x) (Icc 0 T) t +
        fderiv ℝ (V t) x (V t x) + gradient (approximatePressure t).lift x = RV t x) →
      s.CutoffBounds approximatePressure P C K := by
  -- the constant `C`: the larger of the constants of the residual and of the pressure
  let Cproj := 2 * Real.sqrt 2 * ‖endpointStrongSpatialLeray‖
  have hCproj : 0 ≤ Cproj := by dsimp only [Cproj]; positivity
  let Cr := 4 * Cproj * (2 * (((1 : ℕ) : ℝ) + 1) *
    (1 + cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) 1))
  let Cp := 24 * ‖pressureHessianMultiplier‖
  have hCp : 0 ≤ Cp := by dsimp only [Cp]; positivity
  let C := max Cr Cp
  refine ⟨C, hCp.trans (le_max_right _ _), fun P hP => ?_⟩
  -- the constant `K` at the depth `P`: the largest of those of the tail, residual and pressure
  obtain ⟨Kres, hKres, hres⟩ := truncatedEulerProjectedResidual_holder_bound
    periodicLerayHolderLift hCproj periodicLerayHolderLift_holder_one hψ hs hunit P hP
  let Kp := cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) P
  have hKp : 0 ≤ Kp := by
    dsimp only [Kp]
    unfold cutoffHolderTailUniformConstant cutoffKernelAbsoluteMoment
    positivity
  let K := max Kp (max Kres (Cp * Kp * (2 + Kp)))
  have hTailK : Kp ≤ K := le_max_left _ _
  have hResK : Kres ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hPressureK : Cp * Kp * (2 + Kp) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, hKp.trans hTailK, ?_⟩
  intro T Λ hT hΛ V RV s approximatePressure hV hRV hdivV hMom
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ
  have hVrep (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun x => s.approximateTorus t (toUnitTorus x)) = V t := funext (s.approximate_rep t ht)
  have hRVrep (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun x => s.approximateResidualTorus t (toUnitTorus x)) = RV t :=
    funext (s.approximateResidual_rep t ht)
  have hVper (t : ℝ) (ht : t ∈ Icc 0 T) : SpatiallyPeriodic (V t) := by
    rw [← hVrep t ht]
    exact fun n x => congrArg (s.approximateTorus t) ((toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩)
  have hRVper (t : ℝ) (ht : t ∈ Icc 0 T) : SpatiallyPeriodic (RV t) := by
    rw [← hRVrep t ht]
    exact fun n x => congrArg (s.approximateResidualTorus t) ((toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩)
  have hVholder (t : ℝ) (ht : t ∈ Icc 0 T) : SpatialHolderHalf P (V t) :=
    spatialHolderHalf_of_contDiff_periodic (contDiff_spatialSlice hV ht) (hVper t ht) P
  have hRVholder (t : ℝ) (ht : t ∈ Icc 0 T) : SpatialHolderHalf 1 (RV t) :=
    spatialHolderHalf_of_contDiff_periodic (contDiff_spatialSlice hRV ht) (hRVper t ht) 1
  have hRV₀ (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ spatialHolderHalfNorm 1 (RV t) :=
    (norm_nonneg _).trans (norm_iteratedFDeriv_le_spatialHolderHalfNorm (hRVholder t ht) (Nat.zero_le 1) 0)
  have hε (t : ℝ) : 0 ≤ s.truncationError P t := by
    unfold truncationError
    positivity
  -- the tail in `C^{2,1/2}` and the residual in `C^{1,1/2}`, from the formula (5.58)
  have hQuant (t : ℝ) (ht : t ∈ Icc 0 T) :
      spatialHolderHalfNorm 2 (s.velocity t - V t) ≤ Kres * s.truncationError P t ∧
      SpatialHolderHalf 1 (s.residual t) ∧ spatialHolderHalfNorm 1 (s.residual t) ≤
        Cr * spatialHolderHalfNorm 1 (RV t) + Kres * s.truncationError P t := by
    have hgV : SpatialHolderHalf P (fun x => s.approximateTorus t (toUnitTorus x)) :=
      (hVrep t ht).symm ▸ hVholder t ht
    have hgRV : SpatialHolderHalf 1 (fun x => s.approximateResidualTorus t (toUnitTorus x)) :=
      (hRVrep t ht).symm ▸ hRVholder t ht
    have h := hres Λ hΛ (s.approximateTorus t) (s.approximateResidualTorus t) hgV hgRV
    have hR : s.residual t = truncatedEulerProjectedResidual periodicLerayHolderLift ψ Λ
        (s.approximateTorus t) (s.approximateResidualTorus t) := s.residual_cutoff t ht
    dsimp only at h
    simpa only [← s.velocity_eq_cutoff t, ← hR, hVrep t ht, hRVrep t ht, truncationError] using h.2
  refine ⟨?_, ?_, ?_, ?_⟩
  -- the tail at every order up to the depth, which is (B.2)
  · intro m hm t ht
    have hg : SpatialHolderHalf P (fun x => s.approximateTorus t (toUnitTorus x)) :=
      (hVrep t ht).symm ▸ hVholder t ht
    have h := spatialHolderHalfNorm_cutoffVelocityDifference hψ hs hunit hΛ₀
      (s.approximateTorus t) hm hg
    dsimp only at h
    rw [← s.velocity_eq_cutoff t, hVrep t ht] at h
    have hV₀ : 0 ≤ spatialHolderHalfNorm P (V t) := (norm_nonneg _).trans
      (norm_iteratedFDeriv_le_spatialHolderHalfNorm (hVholder t ht) (Nat.zero_le P) 0)
    refine ⟨h.1, h.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTailK (by positivity)) hV₀
  -- the tail in `C^{2,1/2}`, and the residual
  · intro t ht
    exact (hQuant t ht).1.trans (mul_le_mul_of_nonneg_right hResK (hε t))
  · intro t ht
    have h := (hQuant t ht).2
    exact ⟨h.1, h.2.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (hRV₀ t ht))
      (mul_le_mul_of_nonneg_right hResK (hε t)))⟩
  -- the Hessian of the difference of the two pressures, from its Poisson equation
  · intro t ht
    let w : Velocity := fun r x => derivWithin (fun q => V q x) (Icc 0 T) r
    have hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
      contDiffOn_sliceTimeDerivWithin_Icc hT hV
    have hDivW : ∀ x, divergence (w t) x = 0 :=
      divergence_slabVelocityTimeDerivative hT ht (hV.of_le (by simp)) hdivV
    have hH := spatialHolderHalfNorm_cutoffPressureHessian_of_residual_le
      (contDiff_spatialSlice (f := s.velocity) s.smooth_velocity ht) (contDiff_spatialSlice hV ht)
      (contDiff_spatialSlice hRV ht) (contDiff_spatialSlice s.smooth_pressure ht) (approximatePressure t).smooth
      (s.periodic_velocity t) (hVper t ht) (hRVper t ht) (s.periodic_pressure t ht)
      (approximatePressure t).periodic (hdivV t ht)
      ((contDiff_spatialSlice hw ht).differentiable (by simp)) hDivW (s.poisson t ht) (hMom t ht)
    have hg : SpatialHolderHalf P (fun x => s.approximateTorus t (toUnitTorus x)) :=
      (hVrep t ht).symm ▸ hVholder t ht
    have hProduct := spatialHolderHalfNorm_cutoffPressureTailProduct hψ hs hunit hΛ
      (s.approximateTorus t) hP hg
    dsimp only at hProduct
    rw [← s.velocity_eq_cutoff t, hVrep t ht] at hProduct
    calc
      _ ≤ Cp * (spatialHolderHalfNorm 1 (s.velocity t - V t) *
          (spatialHolderHalfNorm 1 (s.velocity t) + spatialHolderHalfNorm 1 (V t)) +
          spatialHolderHalfNorm 1 (RV t)) := hH
      _ ≤ Cp * ((Kp * (2 + Kp)) * s.truncationError P t + spatialHolderHalfNorm 1 (RV t)) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hProduct _) hCp
      _ = Cp * spatialHolderHalfNorm 1 (RV t) + (Cp * Kp * (2 + Kp)) * s.truncationError P t := by ring
      _ ≤ C * spatialHolderHalfNorm 1 (RV t) + K * s.truncationError P t :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (hRV₀ t ht))
          (mul_le_mul_of_nonneg_right hPressureK (hε t))

/-- The full-depth size bound absorbs the physical cutoff constants into the
fifth inverse power of the following frequency. -/
theorem truncationError_le_next {μ K : ℝ} {b q qNext : ℕ}
    (s : TruncatedChildStage T ((μ ^ frequencyExponent b q) ^ 5) ψ V RV)
    (hμ : 2 ≤ μ) (hb : 1 ≤ b) (hK : K ≤ μ) (t : ℝ)
    (hV : SpatialHolderHalf (6 * frequencyExponent b qNext) (V t))
    (hSize : 1 + spatialHolderHalfNorm (6 * frequencyExponent b qNext) (V t) ≤
      3 * (μ ^ frequencyExponent b q) ^ (2 * (6 * frequencyExponent b qNext + 1))) :
    K * s.truncationError (6 * frequencyExponent b qNext) t ≤
      ((μ ^ frequencyExponent b q) ^ frequencyExponent b qNext) ^ (-5 : ℝ) := by
  have hN : 0 ≤ spatialHolderHalfNorm (6 * frequencyExponent b qNext) (V t) :=
    (norm_nonneg _).trans (norm_iteratedFDeriv_le_spatialHolderHalfNorm hV (Nat.zero_le _) 0)
  have hε : 0 ≤ s.truncationError (6 * frequencyExponent b qNext) t := by
    unfold truncationError
    positivity
  exact (mul_le_mul_of_nonneg_right hK hε).trans
    (frequencySchedule_truncation_error_budget hμ hb hN hSize)

/-- The actual cutoff tail is a smooth solenoidal perturbation with the
smallness required by the child flow estimate.

Statement: let `s` be a truncated field of a smooth divergence free `V` with the cutoff bounds at
a depth `P ≥ 2`, and let `1 ≤ freq ≤ next`. If `K` times the truncation error is at most
`next ^ (-5)` at every time of the slab, then the tail `u - V` is smooth on `[0, T] × ℝ³`, and at
every time it is periodic, divergence free and of class `C^{2,1/2}` with norm at most
`freq ^ (-5 / 2)`.

This is the hypothesis on the perturbation `v` in Lemma 5.10 of the paper, so the flow of the
truncated field `u = V + v` has the bound of that lemma;
`TorusEuler.TruncatedChildStage.exists_childFlow_of_profile_jet_bounds` uses it. The size comes
from the bound for the tail in `C^{2,1/2}` and from `next ^ (-5) ≤ freq ^ (-5 / 2)`. -/
theorem cutoffTail_for_childFlow {freq next C K : ℝ} {P : ℕ}
    (s : TruncatedChildStage T Λ ψ V RV)
    (approximatePressure : ℝ → EndpointSmoothPotential)
    (hB : CutoffBounds s approximatePressure P C K)
    (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hDiv : ∀ t ∈ Icc 0 T, ∀ x, divergence (V t) x = 0)
    (hP : 2 ≤ P) (hFreq : 1 ≤ freq) (hNext : freq ≤ next)
    (hErr : ∀ t ∈ Icc 0 T, K * s.truncationError P t ≤ next ^ (-5 : ℝ)) :
    let tail : Velocity := fun t => s.velocity t - V t
    ContDiffOn ℝ ∞ (Function.uncurry tail) (Icc 0 T ×ˢ (univ : Set Vec3)) ∧
      ∀ t ∈ Icc 0 T, SpatiallyPeriodic (tail t) ∧ (∀ x, divergence (tail t) x = 0) ∧
        SpatialHolderHalf 2 (tail t) ∧ spatialHolderHalfNorm 2 (tail t) ≤ freq ^ (-5 / 2 : ℝ) := by
  intro tail
  have hChild : ContDiffOn ℝ ∞ (Function.uncurry s.velocity) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    s.smooth_velocity
  refine ⟨hChild.sub hV, fun t ht => ⟨?_, ?_, (hB.all_tails 2 hP t ht).1, ?_⟩⟩
  · intro n x
    have hVp : V t (x + latticeVector n) = V t x :=
      (s.approximate_rep t ht _).symm.trans
        ((congrArg (s.approximateTorus t) ((toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩)).trans
          (s.approximate_rep t ht x))
    change s.velocity t (x + latticeVector n) - V t (x + latticeVector n) =
      s.velocity t x - V t x
    rw [s.periodic_velocity t, hVp]
  · intro x
    have hu := (contDiff_spatialSlice hChild ht).differentiable (by simp) x
    have hv := (contDiff_spatialSlice hV ht).differentiable (by simp) x
    have heq : divergence (tail t) x = divergence (s.velocity t) x - divergence (V t) x := by
      change divergence (fun y => s.velocity t y - V t y) x = _
      simp only [divergence, fderiv_fun_sub hu hv, _root_.sub_apply, PiLp.sub_apply,
        Finset.sum_sub_distrib]
    have hChildDiv : divergence (s.velocity t) x = 0 := s.divergence_free t ht x
    rw [heq, hChildDiv, hDiv t ht x, sub_self]
  · exact (hB.tail_two t ht).trans ((hErr t ht).trans (induction_child_flow_tail_budget hFreq hNext))

/-- The increment of a step without its oscillation is small at the orders of the step.

Statement: let `μ ≥ 2`, `b ≥ 1`, `λ = μ ^ K` with `K` the frequency exponent of the order `q`, and
`λ₊ = λ ^ K₊` with `K₊` that of an order `qNext ≥ q`. Let `s` be a truncated field of `V` at the
radius `λ⁵` with the cutoff bounds at a depth `P ≥ q`, `K ≥ 0`. Assume that `V t` is of class
`C^{P,1/2}` and that `V = parent + osc + mean` on the slab, that for `m ≤ q` the mean is of class
`C^{m,1/2}` with norm at most `Cmean * (μ ^ 9) ^ (b * (m + 2)) * λ ^ (-5 / 2)`, with `Cmean ≤ μ`,
and that `K` times the truncation error is at most `λ₊ ^ (-5)`. Then for `m ≤ q` and every time
of the slab, `u - parent - osc` is of class `C^{m,1/2}` with norm at most `λ⁻¹`.

This is the second bound of (7.4) of the paper for the truncated field, which makes the stages
converge in every `C^m`. The field `u - parent - osc` is the mean plus the tail `u - V`. The mean
is at most `λ ^ (-3 / 2)` by the schedule, the tail is at most
`λ ^ (5 * m) * λ₊ ^ (-5) ≤ λ₊ ^ (-4)` by the tail bound at the order of the depth, and
`TorusEuler.frequencySchedule_child_velocity_increment` adds the two. -/
theorem scheduled_increment {μ Cmean C K : ℝ} {b q qNext P : ℕ}
    (s : TruncatedChildStage T ((μ ^ frequencyExponent b q) ^ 5) ψ V RV)
    (approximatePressure : ℝ → EndpointSmoothPotential)
    (hB : CutoffBounds s approximatePressure P C K)
    {parent osc mean : Velocity} (hμ : 2 ≤ μ) (hb : 1 ≤ b) (hOrder : q ≤ qNext)
    (hDepth : q ≤ P) (hCmean : Cmean ≤ μ) (hK : 0 ≤ K)
    (hV : ∀ t ∈ Icc 0 T, SpatialHolderHalf P (V t))
    (hSplit : ∀ t ∈ Icc 0 T, V t = parent t + osc t + mean t)
    (hMean : ∀ m ≤ q, ∀ t ∈ Icc 0 T, SpatialHolderHalf m (mean t) ∧
      spatialHolderHalfNorm m (mean t) ≤ Cmean * (μ ^ 9) ^ (b * (m + 2)) *
        (μ ^ frequencyExponent b q) ^ (-5 / 2 : ℝ))
    (hErr : ∀ t ∈ Icc 0 T, K * s.truncationError P t ≤
      ((μ ^ frequencyExponent b q) ^ frequencyExponent b qNext) ^ (-5 : ℝ)) :
    ∀ m ≤ q, ∀ t ∈ Icc 0 T, SpatialHolderHalf m (s.velocity t - parent t - osc t) ∧
      spatialHolderHalfNorm m (s.velocity t - parent t - osc t) ≤ (μ ^ frequencyExponent b q)⁻¹ := by
  intro m hm t ht
  let tail := s.velocity t - V t
  have hTail := hB.all_tails m (hm.trans hDepth) t ht
  have hSize : 0 ≤ spatialHolderHalfNorm P (V t) := (norm_nonneg _).trans
    (norm_iteratedFDeriv_le_spatialHolderHalfNorm (hV t ht) (Nat.zero_le _) 0)
  have hFreq : 1 ≤ μ ^ frequencyExponent b q := one_le_pow₀ (by linarith)
  have hTailRate := induction_child_cutoffTail_budget (μ := K) hFreq hK hSize le_rfl
    hTail.2 (hErr t ht)
  exact frequencySchedule_child_velocity_increment hμ hb hm hOrder hCmean
    (show s.velocity t = V t + tail by dsimp [tail]; abel) (hSplit t ht)
    (hMean m hm t ht).1 hTail.1 (hMean m hm t ht).2 hTailRate

/-- T2 and T3 for the actual truncated child and its Poisson pressure.

Statement: let `freq` be a sequence of frequencies with `μ = freq j ≥ 2`, `b ≥ 1`, `λ = μ ^ K`
and `next = λ ^ K₊` for the frequency exponents of two orders. Let `s` be a truncated field of
`V` at the radius `λ⁵` on `[0, T]`, with the cutoff bounds of constants `C ≥ 0` and `K`, and let
`T ≤ Sparent`. Assume, on the slab:
`Cstep ≤ λ ^ (1 / 32)` and `max 2 ((2 * C) ^ 2) ≤ next`;
a flow `Y` of `u` with Jacobian and inverse Jacobian at most `Cstep * λ ^ (1 / 4)`;
`‖parent‖ ≤ μ`, `‖osc‖ ≤ Cstep * λ ^ (-5 / 4)`, and `u - parent - osc` at most `λ⁻¹` in
`C^{0,1/2}`;
`RV` at most `next ^ (-7 / 2)` in `C^{1,1/2}`, and `K` times the truncation error at most
`next ^ (-5)`;
the Hessian of the parent pressure at most `∑ i < j, (freq i)⁻¹` on `[0, Sparent]`, and the
Hessian of the pressure `Π` of `V` at most that of the parent pressure plus
`Cstep * λ ^ (-1 / 4)`, both as quadratic forms.
Then on the slab the supremum of `u` is at most `λ`, the flow `Y` has Jacobian and inverse
Jacobian at most `λ`, the residual of `u` is at most `next ^ (-3)` at every point, and the Hessian
of the pressure of `u` is at most `∑ i < j + 1, (freq i)⁻¹`.

These are (T2) and (T3) of Theorem 7.1 for the new stage, items 5 and 6 of its proof, and
`TorusEuler.exists_inductiveEulerChild_of_physicalCutoff` uses the theorem to make that stage.
The residual is bounded pointwise by its norm in `C^{1,1/2}`, which the cutoff bounds put under
`C * next ^ (-7 / 2) + next ^ (-5)`. The same quantity bounds the Hessian of `p - Π`, which gives
the one-sided bound (5.57). The remaining arithmetic is in
`TorusEuler.frequencySchedule_child_T2` and `TorusEuler.frequencySchedule_child_T3`. -/
theorem scheduled_T2_T3
    {freq : ℕ → ℝ} {Cstep C K Sparent : ℝ} {b q qNext j P : ℕ}
    (s : TruncatedChildStage T (((freq j) ^ frequencyExponent b q) ^ 5) ψ V RV)
    (approximatePressure : ℝ → EndpointSmoothPotential)
    (hB : CutoffBounds s approximatePressure P C K)
    {parent osc : Velocity} {parentPressure : Pressure} {Y : ℝ → Velocity}
    (hμ : 2 ≤ freq j) (hb : 1 ≤ b) (hC : 0 ≤ C) (hS : T ≤ Sparent)
    (hCstep : Cstep ≤ ((freq j) ^ frequencyExponent b q) ^ (1 / 32 : ℝ))
    (hlarge : max 2 ((2 * C) ^ (2 : ℕ)) ≤ ((freq j) ^ frequencyExponent b q) ^ frequencyExponent b qNext)
    (hFlow : ChildFlow.DeformationOn s.velocity Y T
      (Cstep * ((freq j) ^ frequencyExponent b q) ^ (1 / 4 : ℝ)))
    (hParent : ∀ t ∈ Icc 0 T, ∀ x, ‖parent t x‖ ≤ freq j)
    (hOsc : ∀ t ∈ Icc 0 T, ∀ x,
      ‖osc t x‖ ≤ Cstep * ((freq j) ^ frequencyExponent b q) ^ (-5 / 4 : ℝ))
    (hInc : ∀ t ∈ Icc 0 T, SpatialHolderHalf 0 (s.velocity t - parent t - osc t) ∧
      spatialHolderHalfNorm 0 (s.velocity t - parent t - osc t) ≤ ((freq j) ^ frequencyExponent b q)⁻¹)
    (hRV : let next := ((freq j) ^ frequencyExponent b q) ^ frequencyExponent b qNext
      ∀ t ∈ Icc 0 T, spatialHolderHalfNorm 1 (RV t) ≤ next ^ (-7 / 2 : ℝ))
    (hErr : let next := ((freq j) ^ frequencyExponent b q) ^ frequencyExponent b qNext
      ∀ t ∈ Icc 0 T, K * s.truncationError P t ≤ next ^ (-5 : ℝ))
    (hParentPressure : ∀ t ∈ Icc 0 Sparent, ∀ x v : Vec3,
      ⟪v, fderiv ℝ (gradient (parentPressure t)) x v⟫_ℝ ≤
        (∑ i ∈ Finset.range j, (freq i)⁻¹) * ‖v‖ ^ 2)
    (hApproxPressure : ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      ⟪v, fderiv ℝ (gradient (approximatePressure t).lift) x v⟫_ℝ ≤
        ⟪v, fderiv ℝ (gradient (parentPressure t)) x v⟫_ℝ +
          (Cstep * ((freq j) ^ frequencyExponent b q) ^ (-1 / 4 : ℝ)) * ‖v‖ ^ 2) :
    let childFrequency := (freq j) ^ frequencyExponent b q
    let next := childFrequency ^ frequencyExponent b qNext
    (∀ t ∈ Icc 0 T, ‖s.torusVelocity t‖ ≤ childFrequency) ∧
      ChildFlow.DeformationOn s.velocity Y T childFrequency ∧
      (∀ t ∈ Icc 0 T, ∀ x, ‖s.residual t x‖ ≤ next ^ (-3 : ℝ)) ∧
      ∀ t ∈ Icc 0 T, ∀ x v : Vec3, ⟪v, fderiv ℝ (gradient (s.pressure t)) x v⟫_ℝ ≤
        (∑ i ∈ Finset.range (j + 1), (freq i)⁻¹) * ‖v‖ ^ 2 := by
  let childFrequency := (freq j) ^ frequencyExponent b q
  let next := childFrequency ^ frequencyExponent b qNext
  have hchildFrequency : 1 ≤ childFrequency := one_le_pow₀ (by linarith)
  -- the error of the cutoff bounds in powers of the next frequency, and the residual at a point
  have hRate (t : ℝ) (ht : t ∈ Icc 0 T) : C * spatialHolderHalfNorm 1 (RV t) +
      K * s.truncationError P t ≤ C * next ^ (-7 / 2 : ℝ) + next ^ (-5 : ℝ) :=
    add_le_add (mul_le_mul_of_nonneg_left (hRV t ht) hC) (hErr t ht)
  have hRpoint (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) :
      ‖s.residual t x‖ ≤ C * next ^ (-7 / 2 : ℝ) + next ^ (-5 : ℝ) := by
    have h := norm_iteratedFDeriv_le_spatialHolderHalfNorm (hB.residual t ht).1 (Nat.zero_le 1) x
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans ((hB.residual t ht).2.trans (hRate t ht))
  -- (T2): the size of the velocity, the flow and the residual
  obtain ⟨hU, hY, hR⟩ := frequencySchedule_child_T2 (qNext := qNext) hμ hb hC hCstep
    hlarge hFlow hParent hOsc hInc hRpoint
  refine ⟨fun t ht => (ContinuousMap.norm_le _ (zero_le_one.trans hchildFrequency)).mpr fun z => ?_,
    hY, hR, ?_⟩
  · obtain ⟨x, rfl⟩ := toUnitTorus_surjective z
    exact hU t ht x
  -- (T3): the Hessian of the pressure exceeds that of `Π` by at most the error of the cutoff
  · refine frequencySchedule_child_T3 (qNext := qNext) hμ hb hC hS hCstep hlarge hParentPressure ?_
    dsimp only
    intro t ht x v
    have hH := pressureHessian_le_of_cutoff (contDiff_spatialSlice s.smooth_pressure ht)
      (approximatePressure t).smooth (s.periodic_pressure t ht) (approximatePressure t).periodic
      ((hB.pressure t ht).trans (hRate t ht)) x v
    linarith only [hH, hApproxPressure t ht x v, add_mul
      (Cstep * childFrequency ^ (-1 / 4 : ℝ)) (C * next ^ (-7 / 2 : ℝ) + next ^ (-5 : ℝ)) (‖v‖ ^ 2)]

end TruncatedChildStage

private def childStage_continuousHalfHolder (f : HalfHolder Labels Vec3) : C(Labels, Vec3) :=
  f.val.1.toContinuousMap

private theorem childStage_complexHalfHolder_coeff (f : HalfHolder Labels Vec3) (k : Fin 3 → ℤ) :
    mFourierCoeff (endpointComplexifyContinuous (childStage_continuousHalfHolder f)) k =
      complexifiedHalfHolderFourierCoeff endpointSpatialComplexification f k := by
  apply congrArg (fun g : Labels → ComplexEuclideanVec3 => mFourierCoeff g k)
  funext z
  change periodicComplexifyVector (HalfHolder.eval z f) =
    HalfHolder.eval z (HalfHolder.map endpointSpatialComplexification.ofReal f)
  rw [HalfHolder.eval_map]
  rfl

set_option maxHeartbeats 1000000 in
private theorem childStage_odd_leray_of_band (r : ℝ) (A : HalfHolder Labels Vec3)
    (hBand : RealTorusFourierBand r (childStage_continuousHalfHolder A))
    (hOdd : Function.Odd (fun x => HalfHolder.eval (toUnitTorus x) A)) :
    Function.Odd (fun x => HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray A)) := by
  let f := endpointComplexifyContinuous (childStage_continuousHalfHolder A)
  let g := endpointComplexifyContinuous (childStage_continuousHalfHolder (endpointStrongSpatialLeray A))
  let lc (k : Fin 3 → ℤ) := endpointSpatialComplexification.extendOperator (angularLeray (latticeVector k))
  have hCoeff (k : Fin 3 → ℤ) : mFourierCoeff g k = lc k (mFourierCoeff f k) := by
    dsimp only [g, f, lc]
    rw [childStage_complexHalfHolder_coeff, childStage_complexHalfHolder_coeff]
    exact endpointStrongSpatialLeray_complexCoefficient A k
  have hF (z : Labels) : f (-z) = (-1 : ℝ) • f z := by
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective z
    rw [← toUnitTorus_neg]
    change periodicComplexifyVector (HalfHolder.eval (toUnitTorus (-x)) A) =
      (-1 : ℝ) • periodicComplexifyVector (HalfHolder.eval (toUnitTorus x) A)
    have hx : HalfHolder.eval (toUnitTorus (-x)) A = -HalfHolder.eval (toUnitTorus x) A := hOdd x
    rw [hx, map_neg, neg_one_smul]
  have hG (k : Fin 3 → ℤ) : mFourierCoeff g (-k) = (-1 : ℝ) • mFourierCoeff g k := by
    have hl : latticeVector (-k) = -latticeVector k := PiLp.ext fun i => Int.cast_neg (k i)
    rw [hCoeff, hCoeff, mFourierCoeff_neg_of_parity (-1) hF, show lc (-k) = lc k by
      simp only [lc, hl, angularLeray_neg]]
    simp only [neg_one_smul, map_neg]
  have hS := finiteFourierSum_mFourierCoeff_eq_of_band g r (fun k hk => by
    rw [hCoeff, show mFourierCoeff f k = 0 from hBand k hk, map_zero])
  intro x
  have hgs := finiteFourierSum_neg_arg r (mFourierCoeff g) (-1) hG (toUnitTorus x)
  rw [hS, ← toUnitTorus_neg, neg_one_smul] at hgs
  have hr := congrArg (fun z => periodicRealPartVector z) hgs
  change periodicRealPartVector (periodicComplexifyVector
      (HalfHolder.eval (toUnitTorus (-x)) (endpointStrongSpatialLeray A))) =
    periodicRealPartVector (-periodicComplexifyVector
      (HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray A))) at hr
  simpa only [map_neg, periodicRealPartVector_complexifyVector] using hr

set_option maxHeartbeats 1000000 in
/-- Odd truncated velocity has odd true residual, since the Leray projection
preserves the odd finite-band advection. -/
theorem odd_closedSlab_momentumResidual_of_projectedData {T Λ t : ℝ}
    (ht : t ∈ Icc 0 T) (U : ℝ → C(Labels, Vec3)) (p : Pressure)
    (hBand : RealTorusFourierBand (2 * Λ) (U t))
    (hOdd : ∀ r ∈ Icc 0 T, Function.Odd (fun x => U r (toUnitTorus x)))
    (A : HalfHolder Labels Vec3)
    (hA : ∀ x, HalfHolder.eval (toUnitTorus x) A =
      fderiv ℝ (fun y => U t (toUnitTorus y)) x (U t (toUnitTorus x)))
    (hDeriv : let u : Velocity := fun r x => U r (toUnitTorus x)
      ∀ x, HasDerivWithinAt (fun r => u r x)
        (-HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray A) +
          momentumResidual (Icc 0 T) u p t x) (Icc 0 T) t)
    (hT : 0 < T) :
    Function.Odd (momentumResidual (Icc 0 T) (fun r x => U r (toUnitTorus x)) p t) := by
  let u : Velocity := fun r x => U r (toUnitTorus x)
  let W : Vec3 → Vec3 := fun x => derivWithin (fun r => u r x) (Icc 0 T) t
  have hW : Function.Odd W := fun x => by
    change derivWithin (fun r => u r (-x)) (Icc 0 T) t = _
    rw [derivWithin_congr (fun r hr => hOdd r hr x) (hOdd t ht x)]
    exact derivWithin.neg
  have hAO : Function.Odd (fun x => HalfHolder.eval (toUnitTorus x) A) := fun x => by
    change HalfHolder.eval (toUnitTorus (-x)) A = -HalfHolder.eval (toUnitTorus x) A
    rw [hA, hA]
    have hD := even_fderiv_of_odd (hOdd t ht) x
    have hV := hOdd t ht x
    change fderiv ℝ (u t) (-x) (U t (toUnitTorus (-x))) =
      -fderiv ℝ (u t) x (U t (toUnitTorus x))
    change fderiv ℝ (u t) (-x) = fderiv ℝ (u t) x at hD
    change U t (toUnitTorus (-x)) = -U t (toUnitTorus x) at hV
    rw [hD, hV, map_neg]
  have hAB : RealTorusFourierBand (4 * Λ) (childStage_continuousHalfHolder A) :=
    mFourierCoeff_advection_eq_zero_outside_band (U t) (childStage_continuousHalfHolder A) hBand hA
  let P : Vec3 → Vec3 := fun x => HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray A)
  have hP : Function.Odd P := childStage_odd_leray_of_band (4 * Λ) A hAB hAO
  have hR (x : Vec3) : momentumResidual (Icc 0 T) u p t x = W x + P x := by
    have h := (hDeriv x).derivWithin (uniqueDiffOn_Icc hT t ht)
    change W x = -P x + momentumResidual (Icc 0 T) u p t x at h
    rw [h]
    abel
  intro x
  change momentumResidual (Icc 0 T) u p t (-x) = -momentumResidual (Icc 0 T) u p t x
  rw [hR, hR, hW x, hP x, neg_add]


namespace TruncatedChildStage

variable {T Λ : ℝ} {ψ : Vec3 → ℝ} {V RV : Velocity}

/-- The residual of a truncated field is smooth on the closed slab `[0, T] × ℝ³`, for `T > 0`. -/
theorem smooth_residual (s : TruncatedChildStage T Λ ψ V RV) (hT : 0 < T) :
    ContDiffOn ℝ ∞ (Function.uncurry s.residual) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
  contDiffOn_closedSlab_momentumResidual (u := s.velocity) hT s.smooth_velocity s.smooth_pressure

/-- The residual of a truncated field is periodic at every time of the slab. -/
theorem periodic_residual (s : TruncatedChildStage T Λ ψ V RV) {t : ℝ} (ht : t ∈ Icc 0 T) :
    SpatiallyPeriodic (s.residual t) :=
  spatiallyPeriodic_closedSlab_momentumResidual ht
    (contDiff_spatialSlice (f := s.velocity) s.smooth_velocity ht) (contDiff_spatialSlice s.smooth_pressure ht)
    (fun r _ => s.periodic_velocity r) (s.periodic_pressure t ht)

/-- The residual of a truncated field is divergence free at every time of the slab, for `T > 0`.
This is the property of `R_u` in Proposition 5.11 of the paper for which the pressure is chosen
by the Poisson equation `Δp = -tr((∇u)²)`. -/
theorem divergence_free_residual (s : TruncatedChildStage T Λ ψ V RV) (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3) :
    divergence (s.residual t) x = 0 :=
  divergence_closedSlab_momentumResidual (u := s.velocity) hT ht s.smooth_velocity
    (contDiff_spatialSlice s.smooth_pressure ht) s.divergence_free (s.poisson t ht) x

/-- Continuous torus representatives for the true residual and advection,
with the exact projected time derivative of this child. For `T > 0`, `Λ ≥ 0` and a time `t` of
the slab there are a continuous function `R` on the torus whose lift is the residual at the time
`t` and whose Fourier coefficients vanish above `4Λ`, and a half-Hölder function `A` on the torus
whose lift is the advection term `(u·∇)u`, such that `∂ₜu = -ℙA + R` at every point, where `ℙ`
is the Leray projection and the time derivative is taken within `[0, T]`. The frequency bound is
the statement of Proposition 5.11 of the paper that `R_u` has frequencies at most `4Λ`. -/
theorem residual_projectedData (s : TruncatedChildStage T Λ ψ V RV) (hT : 0 < T)
    (hΛ : 0 ≤ Λ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ R : C(Labels, Vec3), ∃ A : HalfHolder Labels Vec3,
      (∀ x, R (toUnitTorus x) = s.residual t x) ∧
      RealTorusFourierBand (4 * Λ) R ∧
      (∀ x, HalfHolder.eval (toUnitTorus x) A = fderiv ℝ (s.velocity t) x (s.velocity t x)) ∧
      ∀ x, HasDerivWithinAt (fun r => s.velocity r x)
        (-HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray A) + R (toUnitTorus x))
        (Icc 0 T) t :=
  exists_closedSlab_momentumResidual_projectedData hT hΛ ht s.torusVelocity s.pressure
    s.smooth_velocity s.smooth_pressure (s.periodic_pressure t ht) s.velocity_band
    s.divergence_free (s.projected_eq t ht)

/-- The true cutoff residual inherits oddness from the child velocity: for `T > 0` and `Λ ≥ 0` the
residual of a truncated field is odd at every time of the slab. The time derivative of an odd
velocity is odd, its advection term is odd with frequencies at most `4Λ`, and the Leray
projection of such a field is odd. -/
theorem odd_residual (s : TruncatedChildStage T Λ ψ V RV) (hT : 0 < T)
    (hΛ : 0 ≤ Λ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Function.Odd (s.residual t) := by
  obtain ⟨R, A, hR, _, hA, hD⟩ := s.residual_projectedData hT hΛ ht
  have hDeriv (x : Vec3) : HasDerivWithinAt (fun r => s.velocity r x)
      (-HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray A) + s.residual t x)
      (Icc 0 T) t := by
    rw [← hR x]
    exact hD x
  exact odd_closedSlab_momentumResidual_of_projectedData ht s.torusVelocity s.pressure
    (s.velocity_band t ht) s.odd_velocity A hA hDeriv hT

end TruncatedChildStage

end

end TorusEuler
