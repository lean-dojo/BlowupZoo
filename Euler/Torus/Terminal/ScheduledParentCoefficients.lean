/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalScheduledParentCoefficients.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.ScheduledParentJets
public import Euler.Torus.Terminal.StageCoefficientBounds

/-!
# Time derivatives of the flow coefficients of a scheduled step

The coefficients of a scheduled step along the flow of its parent have time derivatives bounded by
powers of the parent frequency `μ`.
`TorusEuler.ScheduledEulerConstruction.exists_scheduledParentCoefficientTimeBounds`: if `μ ≥ 2` and
the parent satisfies `StageTimeBounds q A (n+1)`, then
`ScheduledParentCoefficientTimeBounds n q E C` holds, where `E` and `C` depend on `q` and `A` only.
The structure bounds `DₐX`, its inverse, `(∇U)∘X`, `κ/λ` and `λ²/|κ|²` up to the time order `q+1`,
and the residual of the parent along the flow up to the order `q`.
`Euler.Torus.Terminal.ScheduledProfileBounds` applies the theorem.

## Motivation

Step `j` of the construction solves linear problems along the flow `X` of its parent
`U = U_{j-1}`. How large are the time derivatives of the coefficients of these problems? The
auxiliary note on terminal smoothness bounds them in Section 2, in the paragraph on the time
derivatives of the coefficients: each is at most a constant times a fixed power of the parent
frequency `μ = λ_{j-1}`, and the residual of the parent along the flow keeps its small factor
`λ_j^(-5/2)` (bound (2.2) of the note). This module proves these bounds for every step of a
scheduled construction. All later bounds for the time derivatives of the profiles of a step use
them. The module serves the auxiliary theorem on terminal smoothness, not Theorem 1.1.

## The idea

The coefficients are functions of the time `t` and of the label `a`, and the time derivative is
taken at a fixed label. They are the Jacobian `F = DₐX` of the flow, its inverse `G`, the gradient
of the parent along the flow `M = (∇U)∘X`, the wave vector of the new wave divided by its
frequency, `κ/λ`, and the reciprocal `λ²/|κ|²`. A time derivative of `M` is a material derivative
of `∇U` read along the flow. Those of `F`, `G` and `κ` come from the linear equations that these
coefficients solve along each trajectory, and the reciprocal is differentiated by the rule for an
inverse. So every time derivative is a polynomial in derivatives of `U` in time and space.

The input is the bound of Lemma 1.3 of the note for the parent at the time order `q`: the sup
norms of `∂ₜ^i U` are at most `μ^A` and those of `∂ₜ^i R_U` at most `λ_j^(-5/2)`, for `i ≤ q`.
The parent and its residual have Fourier support in balls of radius `2μ⁵` and `4μ⁵`, so
Bernstein's inequality gives all their spatial derivatives, for the velocity through the time
order `q + 1` and for the residual through the order `q` (bound (2.1) of the note). The calculus
of the earlier modules then bounds the label derivative of order `m` of each time derivative by
`C m · amplitude · D^(16 m)` with `D = μ⁹`, where the amplitude is an explicit polynomial in `D`.
Two elementary inequalities, `exists_scheduledFlowCoefficientPower` and
`exists_scheduledReciprocalPower`, bound these polynomials by one power `D^E`. The exponent `E`
and the constants `C m` depend on `q` and `A` only, not on the step or on the schedule.

## Main results

Step `n` of a scheduled construction builds the stage `n + 2` from its parent, the stage `n + 1`.
So `μ = λ_{n+1}` is the frequency of the parent and `λ = λ_{n+2}` that of the new wave.

* **definition** `TorusEuler.ScheduledEulerConstruction.scheduledParentCovector`: the field `κ/λ`
  of step `n`: the label covector of the new wave, transported by the flow of the parent from
  time zero, divided by the frequency `λ` of the new wave.
* **definition** `TorusEuler.ScheduledEulerConstruction.ScheduledParentCoefficientTimeBounds`:
  the bounds of step `n` at the time order `q`, with an exponent `E` and constants `C`. On the
  time slab of the child, at every time and label and for every label order `m`, the label
  derivatives of order `m` of the time derivatives through order `q + 1` of `F`, `G`, `M`, `κ/λ`
  and `λ²/|κ|²` are at most `C m · D^E · D^(16 m)`, and those of the time derivatives through
  order `q` of `R_U∘X` are at most `C m · D^E · λ^(-5/2) · D^(16 m)`. Here `D = μ⁹`.
* **family** `TorusEuler.ScheduledEulerConstruction.exists_scheduledParentCoefficientTimeBounds`:
  for all `q` and `A` there are `E` and nonnegative constants `C` such that, for every scheduled
  construction and every step `n` with `2 ≤ μ` whose parent satisfies the time bounds
  `StageTimeBounds q A (n + 1)`, the bounds above hold at the time order `q`.

## Relations

The Bernstein bounds for the parent are
`TorusEuler.ScheduledEulerConstruction.exists_scheduledParentMixedJetBounds`
(`Euler.Torus.Terminal.ScheduledParentJets`). The bounds for the coefficients with polynomial
amplitudes are `TorusEuler.InductiveEulerStage.OnSlab.exists_terminalStageCoefficientBounds` and
`TorusEuler.InductiveEulerStage.OnSlab.exists_terminalStageResidualPullbackBounds`
(`Euler.Torus.Terminal.StageCoefficientBounds`). Every bound has the form
`TorusEuler.TerminalMixedJetBound`, and the amplitudes are `TorusEuler.terminalFlowTimeAmplitude`
and `TorusEuler.terminalReciprocalTimeAmplitude`. The hypothesis on the parent is
`TorusEuler.InductiveEulerStages.StageTimeBounds`.

The structure `ScheduledParentCoefficientTimeBounds` is the hypothesis of the time bounds for the
transverse solve (`Euler.Torus.Terminal.ScheduledTransverseTime`), for the coefficients of the
relay (`Euler.Torus.Terminal.ScheduledRelayCoefficients`), for the coefficients of the sources
(`Euler.Torus.Terminal.ScheduledSourceCoefficients`) and for the mean
(`Euler.Torus.Terminal.ScheduledMeanBounds`). The theorem is applied once, in
`TorusEuler.ScheduledEulerConstruction.exists_scheduledProfileBounds`.

## What stays open

The bounds are conditional on the time bounds of the parent, `StageTimeBounds q A (n + 1)`. This
is the hypothesis of the induction on the time order, and it stays a hypothesis in
`exists_scheduledProfileBounds`. The condition `2 ≤ μ` holds for every selected step. The
constants `C m` and the exponent `E` are not computed. The note states these bounds in the
weighted norms of Appendix D of the paper, in which a label derivative carries a length. Here
every label derivative costs the explicit factor `D^16` instead.
-/

@[expose] public section

open Set

namespace TorusEuler.ScheduledEulerConstruction

noncomputable section

private theorem one_add_scale_pow_le {D : ℝ} (hD : 2 ≤ D) (B : ℕ) :
    1 + D * D ^ B ≤ D ^ (B + 2) := by
  have hD₁ : 1 ≤ D := one_le_two.trans hD
  have hBase : 1 ≤ D * D ^ B := one_le_mul_of_one_le_of_one_le hD₁ (one_le_pow₀ hD₁)
  calc
    _ ≤ 2 * (D * D ^ B) := by linarith only [hBase]
    _ ≤ D * (D * D ^ B) := mul_le_mul_of_nonneg_right hD (zero_le_one.trans hBase)
    _ = _ := by rw [pow_add, pow_two]; ring

/-- The mixed flow amplitude is bounded by a single parent-scale power. -/
theorem exists_scheduledFlowCoefficientPower (q B : ℕ) :
    ∃ E : ℕ, (B + 2) * q ≤ E ∧ ∀ {D : ℝ}, 2 ≤ D →
      terminalFlowTimeAmplitude q D (D ^ B) ≤ D ^ E := by
  let g := B + 1 + (B + 2) * q
  let f := 1 + g * q
  let E₀ := max g (1 + f)
  refine ⟨E₀ + 2, ?_, ?_⟩
  · have h : g ≤ E₀ := le_max_left _ _
    dsimp only [g] at h
    omega
  intro D hD
  have hD₁ : 1 ≤ D := one_le_two.trans hD
  have hD₀ : 0 ≤ D := zero_le_one.trans hD₁
  let M := D ^ B * D * (1 + D * D ^ B) ^ q
  let G := D * M ^ q
  have hM₀ : 0 ≤ M := by dsimp only [M]; positivity
  have hM : M ≤ D ^ g := by
    dsimp only [M, g]
    rw [pow_add D (B + 1), pow_add D B 1, pow_one, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (one_add_scale_pow_le hD B) q)
      (by positivity)
  have hG : G ≤ D ^ f := by
    dsimp only [G, f]
    rw [pow_add, pow_one, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM₀ hM q) hD₀
  have hDp : D * G ≤ D ^ (1 + f) := by rw [pow_add, pow_one]; exact mul_le_mul_of_nonneg_left hG hD₀
  have hgm : D ^ g ≤ D ^ E₀ := pow_le_pow_right₀ hD₁ (le_max_left _ _)
  have hgf : D ^ (1 + f) ≤ D ^ E₀ := pow_le_pow_right₀ hD₁ (le_max_right _ _)
  have hff : D ^ f ≤ D ^ E₀ := (pow_le_pow_right₀ hD₁ (by omega : f ≤ 1 + f)).trans hgf
  change M + G + D * G ≤ D ^ (E₀ + 2)
  calc
    _ ≤ D ^ E₀ + D ^ E₀ + D ^ E₀ :=
      add_le_add (add_le_add (hM.trans hgm) (hG.trans hff)) (hDp.trans hgf)
    _ = 3 * D ^ E₀ := by ring
    _ ≤ D ^ 2 * D ^ E₀ := mul_le_mul_of_nonneg_right
      ((by norm_num : (3 : ℝ) ≤ 2 ^ (2 : ℕ)).trans (pow_le_pow_left₀ zero_le_two hD 2))
      (pow_nonneg hD₀ _)
    _ = _ := by rw [pow_add, mul_comm]

/-- The reciprocal amplitude costs a power fixed by the input exponent and time order. -/
theorem exists_scheduledReciprocalPower (e q : ℕ) :
    ∃ E : ℕ, ∀ {D A : ℝ}, 2 ≤ D → 0 ≤ A → A ≤ D ^ e →
      terminalReciprocalTimeAmplitude A (D ^ 4) q ≤ D ^ E := by
  induction q with
  | zero =>
    exact ⟨4, fun _ _ _ => le_rfl⟩
  | succ q ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨e + 2 * E + 1, ?_⟩
    intro D A hD hA hAe
    let W := terminalReciprocalTimeAmplitude A (D ^ 4) q
    have hD₁ : 1 ≤ D := one_le_two.trans hD
    have hD₀ : 0 ≤ D := zero_le_one.trans hD₁
    have hW₀ : 0 ≤ W := terminalReciprocalTimeAmplitude_nonneg hA (pow_nonneg hD₀ _) q
    have hW : W ≤ D ^ E := hE hD hA hAe
    have hAWW : A * (W * W) ≤ D ^ (e + 2 * E) := by
      rw [pow_add, Nat.mul_comm 2 E, pow_mul, pow_two]
      exact mul_le_mul hAe (mul_le_mul hW hW hW₀ (pow_nonneg hD₀ _))
        (mul_nonneg hW₀ hW₀) (pow_nonneg hD₀ _)
    have hW' : W ≤ D ^ (e + 2 * E) :=
      hW.trans (pow_le_pow_right₀ hD₁ (by omega))
    change W + A * (W * W) ≤ D ^ (e + 2 * E + 1)
    rw [pow_add, pow_one]
    calc
      _ ≤ D ^ (e + 2 * E) + D ^ (e + 2 * E) := add_le_add hW' hAWW
      _ = D ^ (e + 2 * E) * 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD (pow_nonneg hD₀ _)

variable {P : InductiveEulerParameters}

/-- The transported carrier normalized at the launch frequency of the
selected child wave. In the notation of the paper this is the field `κ/λ` of step `n`: at the time
`t` and the label `x`, the label covector of the new wave carried along the flow of the parent
from time zero, divided by the frequency `λ_{n+2}` of the new wave. The bounds for the coefficients
of the step are stated for this field and for the reciprocal of its squared norm, and the time
bounds for the transverse solve and for the relay use it. -/
abbrev scheduledParentCovector (c : ScheduledEulerConstruction P) (n : ℕ) : Velocity :=
  fun t x => (P.frequency (n + 2))⁻¹ •
    labelWaveVector (c.construction.tip n).parent.flow 0 x (c.selectedStep n).selected.carrier t

/-- Actual time and space estimates for the coefficients in the selected
hierarchy. One exponent and one order function control the coefficients
and the old residual while retaining the latter's smallness.

The statement is for step `n`, on the time slab of its child, with `D = μ⁹` for the frequency
`μ = λ_{n+1}` of the parent. For the Jacobian of the flow of the parent (`forward`), its inverse
at the same label (`inverse`), the gradient of the parent along the flow (`gradient`), the field
`κ/λ` (`covector`) and the reciprocal of its squared norm (`reciprocal`), every label derivative
of order `m` of every time derivative of order at most `q + 1`, taken at a fixed label, is at most
`C m · D^E · D^(16 m)`. For the residual of the parent along the flow (`residual`) the same holds
for the time orders at most `q` with the bound `C m · D^E · λ_{n+2}^(-5/2) · D^(16 m)`.

These are the bounds of the paragraph on the coefficients in Section 2 of the auxiliary note, with
its bound (2.2) for the residual. The later modules of the step take this structure as their
hypothesis on the parent. It is a list of bounds; the theorem
`exists_scheduledParentCoefficientTimeBounds` proves them. -/
structure ScheduledParentCoefficientTimeBounds (c : ScheduledEulerConstruction P) (n q E : ℕ)
    (C : ℕ → ℝ) : Prop where
  forward : TerminalMixedJetBound 0 (c.construction.slab (n + 2)) (q + 1) 16
    (P.frequency (n + 1) ^ 9) ((P.frequency (n + 1) ^ 9) ^ E) C
    (fun t x => fderiv ℝ ((c.construction.tip n).parent.flow 0 t) x)
  inverse : TerminalMixedJetBound 0 (c.construction.slab (n + 2)) (q + 1) 16
    (P.frequency (n + 1) ^ 9) ((P.frequency (n + 1) ^ 9) ^ E) C
    (fun t x => fderiv ℝ ((c.construction.tip n).parent.flow t 0)
      ((c.construction.tip n).parent.flow 0 t x))
  gradient : TerminalMixedJetBound 0 (c.construction.slab (n + 2)) (q + 1) 16
    (P.frequency (n + 1) ^ 9) ((P.frequency (n + 1) ^ 9) ^ E) C
    (fun t x => fderiv ℝ ((c.construction.tip n).parent.velocity t)
      ((c.construction.tip n).parent.flow 0 t x))
  covector : TerminalMixedJetBound 0 (c.construction.slab (n + 2)) (q + 1) 16
    (P.frequency (n + 1) ^ 9) ((P.frequency (n + 1) ^ 9) ^ E) C (c.scheduledParentCovector n)
  reciprocal : TerminalMixedJetBound 0 (c.construction.slab (n + 2)) (q + 1) 16
    (P.frequency (n + 1) ^ 9) ((P.frequency (n + 1) ^ 9) ^ E) C
    (fun t x => (‖c.scheduledParentCovector n t x‖ ^ 2)⁻¹)
  residual : TerminalMixedJetBound 0 (c.construction.slab (n + 2)) q 16
    (P.frequency (n + 1) ^ 9)
    (((P.frequency (n + 1) ^ 9) ^ E) * P.frequency (n + 2) ^ (-(5 / 2) : ℝ)) C
    (fun t x => (c.construction.tip n).parent.residual t ((c.construction.tip n).parent.flow 0 t x))

set_option maxHeartbeats 2000000 in
/-- The scheduled parent time bounds supply all raw coefficient jets and
the pulled-back old residual of the exact selected child hierarchy.

For all `q` and `A` there are an exponent `E` and nonnegative constants `C m`, chosen before the
schedule, such that for every scheduled construction and every step `n`: if the frequency of the
parent is at least `2` and the parent satisfies the time bounds `StageTimeBounds q A (n + 1)` (its
time derivatives through order `q` are at most `λ_{n+1}^A`, those of its residual at most
`λ_{n+2}^(-5/2)`), then `ScheduledParentCoefficientTimeBounds n q E C` holds. So the coefficients
are controlled through the time order `q + 1` and the residual along the flow through the order
`q`, each by one power of `D = λ_{n+1}⁹`.

All time bounds of the profiles of the step start from this theorem
(`exists_scheduledProfileBounds`). The proof takes the Bernstein bounds of the parent, applies
the bounds for the flow coefficients and for the residual along the flow, whose amplitudes are
polynomials in `D`, and bounds these polynomials by the power `D^E`. -/
theorem exists_scheduledParentCoefficientTimeBounds (q A : ℕ) :
    ∃ (E : ℕ) (C : ℕ → ℝ), (∀ m, 0 ≤ C m) ∧
      ∀ {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P) (n : ℕ),
        2 ≤ P.frequency (n + 1) → c.construction.stages.StageTimeBounds q A (n + 1) →
        c.ScheduledParentCoefficientTimeBounds n q E C := by
  -- constants that depend on `q` and `A` only: the Bernstein bounds of the parent, the costs of
  -- the coefficients and of the residual, and the two exponents
  obtain ⟨B, K, _, hK, hParent⟩ := exists_scheduledParentMixedJetBounds q A
  obtain ⟨C, Ci, hC, hCi, hCoefficients⟩ :=
    InductiveEulerStage.OnSlab.exists_terminalStageCoefficientBounds K hK (q + 1)
  obtain ⟨Cr, hCr, hResidual⟩ :=
    InductiveEulerStage.OnSlab.exists_terminalStageResidualPullbackBounds K K hK hK q
  obtain ⟨E₁, hE₁, hFlowPower⟩ := exists_scheduledFlowCoefficientPower (q + 1) B
  obtain ⟨E₂, hRecPower⟩ := exists_scheduledReciprocalPower (2 * E₁) (q + 1)
  let E := max E₁ E₂
  let Ctot (m : ℕ) := C m + Ci m + Cr m
  refine ⟨E, Ctot, fun m => add_nonneg (add_nonneg (hC m) (hCi m)) (hCr m), ?_⟩
  intro P c n hParentFreq hTime
  -- the step: parent frequency `μ`, child frequency `ν`, scale `D = μ⁹`, child slab `[0, T]`
  let tip := c.construction.tip n
  let d := (c.selectedStep n).selected
  let μ := P.frequency (n + 1)
  let ν := P.frequency (n + 2)
  let D := μ ^ (9 : ℕ)
  let A₀ := D ^ B
  let T := c.construction.slab (n + 2)
  let cap := terminalFlowTimeAmplitude (q + 1) D A₀
  have hμ : 1 ≤ μ := one_le_two.trans hParentFreq
  have hμ₀ : 0 ≤ μ := zero_le_one.trans hμ
  have hD₂ : 2 ≤ D := (by norm_num : (2 : ℝ) ≤ 2 ^ (9 : ℕ)).trans
    (pow_le_pow_left₀ zero_le_two hParentFreq _)
  have hD : 1 ≤ D := one_le_two.trans hD₂
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hA₀ : 1 ≤ A₀ := one_le_pow₀ hD
  have hμD : μ ≤ D := le_self_pow₀ hμ (by decide : (9 : ℕ) ≠ 0)
  have hν : 0 < ν := zero_lt_one.trans_le d.child_frequency_ge_one
  have hR₀ : 0 ≤ ν ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hν.le _
  -- Bernstein bounds for the parent velocity and its residual, rewritten in the scale `D`
  obtain ⟨hUraw, hRraw⟩ := hParent c n hParentFreq hTime
  have hU : TerminalMixedJetBound 0 T (q + 1) 1 D A₀ K tip.parent.velocity := by
    have h₁ := TerminalMixedJetBound.of_parentBernstein hμ (pow_nonneg hμ₀ B) hK hUraw
    exact h₁.mono_amplitude hD₀ hK (pow_le_pow_left₀ hμ₀ hμD B)
  have hR : TerminalMixedJetBound 0 T q 1 D (ν ^ (-(5 / 2) : ℝ)) K tip.parent.residual :=
    TerminalMixedJetBound.of_parentBernstein hμ hR₀ hK hRraw
  -- the five flow coefficients, with the polynomial amplitude `cap`
  obtain ⟨hF, hG, hM, hκ, hι⟩ := hCoefficients (A := A₀) d.parent d.time_le_one hParentFreq
    hA₀ hν d.launch_time_mem d.label_launch_covector_norm hU
  -- the residual along the flow keeps the factor `ν^(-5/2)`
  have hRR : TerminalMixedJetBound 0 T q 6 D (ν ^ (-(5 / 2) : ℝ) * (1 + D * A₀)^q) Cr
      (fun t x => tip.parent.residual t (tip.parent.flow 0 t x)) := by
    have hR' : TerminalMixedJetBound 0 T q 1 D (ν ^ (-5 / 2 : ℝ)) K tip.parent.residual := by
      simpa only [neg_div] using hR
    have h := hResidual (A := A₀) d.parent d.time_le_one hParentFreq
      (zero_le_one.trans hA₀) (hU.mono_order (Nat.le_succ q)) hR'
    change TerminalMixedJetBound 0 T q 6 D (ν ^ (-5 / 2 : ℝ) * (1 + D * A₀)^q) Cr
      (fun t x => tip.parent.residual t (tip.parent.flow 0 t x)) at h
    simpa only [neg_div] using h
  -- the polynomial amplitudes are at most the power `D^E`
  have hCap₀ : 0 ≤ cap := by dsimp only [cap, terminalFlowTimeAmplitude]; positivity
  have hCap : cap ≤ D ^ E₁ := hFlowPower hD₂
  have hCapE : cap ≤ D ^ E := hCap.trans (pow_le_pow_right₀ hD (le_max_left _ _))
  have hCapSq : cap * cap ≤ D ^ (2 * E₁) := by
    rw [Nat.mul_comm 2 E₁, pow_mul, pow_two]
    exact mul_le_mul hCap hCap hCap₀ (pow_nonneg hD₀ _)
  have hRecE : terminalReciprocalTimeAmplitude (cap * cap) (D ^ 4) (q + 1) ≤ D ^ E :=
    (hRecPower hD₂ (mul_nonneg hCap₀ hCap₀) hCapSq).trans
      (pow_le_pow_right₀ hD (le_max_right _ _))
  have hResE : ν ^ (-(5 / 2) : ℝ) * (1 + D * A₀)^q ≤
      D ^ E * ν ^ (-(5 / 2) : ℝ) := by
    rw [mul_comm (D ^ E)]
    apply mul_le_mul_of_nonneg_left _ hR₀
    refine (pow_le_pow_left₀ (by positivity) (one_add_scale_pow_le hD₂ B) q).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hD
      ((Nat.mul_le_mul_left (B + 2) (Nat.le_succ q)).trans (hE₁.trans (le_max_left _ _)))
  have hCost (m : ℕ) : C m ≤ Ctot m := by dsimp only [Ctot]; linarith [hCi m, hCr m]
  have hCostI (m : ℕ) : Ci m ≤ Ctot m := by dsimp only [Ctot]; linarith [hC m, hCr m]
  have hCostR (m : ℕ) : Cr m ≤ Ctot m := by dsimp only [Ctot]; linarith [hC m, hCi m]
  have hAmp : 0 ≤ D ^ E := pow_nonneg hD₀ _
  have hAmpR : 0 ≤ D ^ E * ν ^ (-(5 / 2) : ℝ) := mul_nonneg hAmp hR₀
  -- enlarge the amplitudes, the slope and the constants to the common ones
  exact
    ⟨(hF.mono_amplitude hD₀ hC hCapE).mono_constant hD₀ hAmp hCost,
      (hG.mono_amplitude hD₀ hC hCapE).mono_constant hD₀ hAmp hCost,
      (hM.mono_amplitude hD₀ hC hCapE).mono_constant hD₀ hAmp hCost,
      (hκ.mono_amplitude hD₀ hC hCapE).mono_constant hD₀ hAmp hCost,
      (hι.mono_amplitude hD₀ hCi hRecE).mono_constant hD₀ hAmp hCostI,
      (((hRR.mono_amplitude hD₀ hCr hResE).mono_slope hD hAmpR hCr
        (by decide : 6 ≤ 16)).mono_constant hD₀ hAmpR hCostR)⟩

end

end TorusEuler.ScheduledEulerConstruction
