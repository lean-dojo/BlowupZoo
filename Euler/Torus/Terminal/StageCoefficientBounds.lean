/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalStageCoefficientBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.InductiveTransverseBudget
public import Euler.Torus.Induction.StageVelocityJetBounds
public import Euler.Torus.Terminal.FlowTimeCoefficients
public import Euler.Torus.Terminal.ReciprocalTimeBounds

/-!
# Time derivatives of the flow coefficients of one stage on a time slab

For one stage `U` with flow `X` on `[0, T]`, we bound the time derivatives at a fixed label of
`DₐX`, its inverse, `(∇U)∘X` and the normalized wave vector.
`TorusEuler.InductiveEulerStage.OnSlab.exists_terminalStageCoefficientBounds`: if `U` satisfies
`TerminalMixedJetBound 0 T q 1 D A W`, these four satisfy `TerminalMixedJetBound 0 T q 16 D B C`
with `B = terminalFlowTimeAmplitude q D A`. Here `D = λ_n⁹`, and `T ≤ 1`, `λ_n ≥ 2`, `A ≥ 1` are
assumed. `TorusEuler.InductiveEulerStage.OnSlab.exists_terminalStageResidualPullbackBounds` treats
the residual along the flow, and `Euler.Torus.Terminal.ScheduledParentCoefficients` applies both to
a scheduled step.

## Motivation

Take one stage `U` of the construction on a time slab `[0, T]`, with its flow `X`, and suppose
that the derivatives of `U` in time and space are bounded. How large are the time derivatives,
at a fixed label, of the coefficients along the flow: the Jacobian `DₐX`, its inverse, the
gradient `M = (∇U)∘X`, the transported wave vector divided by its frequency, the reciprocal of
its squared length, and the residual `R_U∘X`? This is the content of the paragraph on the time
derivatives of the coefficients in Section 2 of the auxiliary note on terminal smoothness, with
its bound (2.2). This module proves it for one stage, with explicit polynomial amplitudes. The
bounds for a step of a scheduled construction are derived from it. The module serves the
auxiliary theorem on terminal smoothness, not Theorem 1.1.

## The idea

The time derivative of order `ℓ` of `f∘X` at a fixed label is `(Dₜ^ℓ f)∘X` with the material
derivative `Dₜ = ∂ₜ + U·∇`. So the time derivatives of `M` and of `R_U∘X` are material derivatives
of `∇U` and of `R_U`, composed with the flow. Each material derivative multiplies the amplitude
by a factor `1 + D A`, where `A` bounds the velocity and `D = μ⁹` is the cost of a spatial
derivative, and the composition with the flow costs a fixed power of `D` for each label
derivative, as in Proposition 5.1 of the paper. A material derivative of `R_U` is a sum of
products with exactly one factor from the residual, so the factor `λ^(-5/2)` survives. The
Jacobian, its inverse and the wave vector solve the linear equations `∂ₜF = M F`, `∂ₜG = -G M`
and `∂ₜκ = -Mᵀκ` along each trajectory. Differentiating them `q` times in time gives products of
the time derivatives of `M` and of the coefficient itself, and the amplitude grows to a
polynomial `TorusEuler.terminalFlowTimeAmplitude`. For the reciprocal of `|κ|²/λ²` each time
derivative replaces a bound `W` by `W + A W²`, which is
`TorusEuler.terminalReciprocalTimeAmplitude`.

## Main results

* **lemma** `TorusEuler.TerminalMixedJetBound.of_parentBernstein`: if the spatial derivatives of
  order `n` of the time derivatives of order at most `q` of a field are at most `C n · A · μ^(5n)`,
  with `μ ≥ 1`, `A ≥ 0` and `C n ≥ 0`, then the field satisfies
  `TerminalMixedJetBound a b q 1 (μ⁹) A C`: one factor `μ⁹` for each spatial derivative.
* **family** `TorusEuler.InductiveEulerStage.OnSlab.exists_terminalStageCoefficientBounds`: for
  nonnegative constants `W` and a time order `q` there are nonnegative constants `C`, `Ci` such
  that, for every stage of index `n` of the induction on a slab `[0, T]` with `T ≤ 1` and
  `λ_n ≥ 2`, every `A ≥ 1`, and every frequency `freq > 0` that is the length of the transported
  wave vector at the label zero at some time of the slab: if the velocity satisfies
  `TerminalMixedJetBound 0 T q 1 D A W` with `D = λ_n⁹`, then `DₐX`, its inverse, `M` and the wave
  vector divided by `freq` satisfy `TerminalMixedJetBound 0 T q 16 D B C` with
  `B = terminalFlowTimeAmplitude q D A`, and the reciprocal of the squared length of the
  normalized wave vector satisfies it with the amplitude
  `terminalReciprocalTimeAmplitude (B * B) (D ^ 4) q` and the constants `Ci`.
* **family** `TorusEuler.InductiveEulerStage.OnSlab.exists_terminalStageResidualPullbackBounds`:
  for nonnegative constants `W`, `Wr` and a time order `q` there are nonnegative constants `C`
  such that, for every stage on a slab as above and every `A ≥ 0`: if the velocity satisfies
  `TerminalMixedJetBound 0 T q 1 D A W` and the residual satisfies
  `TerminalMixedJetBound 0 T q 1 D R Wr` with `R = λ_{n+1}^(-5/2)`, then the residual along the
  flow satisfies `TerminalMixedJetBound 0 T q 6 D (R * (1 + D * A) ^ q) C`.

## Relations

The bounds for the spatial derivatives of the velocity of a stage are
`TorusEuler.InductiveEulerStage.exists_velocity_jet_bounds`
(`Euler.Torus.Induction.StageVelocityJetBounds`). The coefficients of the flow at the time order
zero are `TorusEuler.exists_parent_coefficientJetBounds` (`Euler.Torus.Flow.ParentCoframeEstimates`)
and `TorusEuler.exists_forward_flowJetBounds` (`Euler.Torus.Flow.HigherVariations`). Their time
derivatives are `TorusEuler.exists_terminalFlowLinearJetBounds`
(`Euler.Torus.Terminal.FlowTimeCoefficients`), the reciprocal is
`TorusEuler.terminalMixedJetBound_inv_norm_sq` (`Euler.Torus.Terminal.ReciprocalTimeBounds`), and
the material derivatives along the flow are `TorusEuler.exists_terminalMaterialPullbackCost`
(`Euler.Torus.Terminal.MaterialCoefficientBounds`). The three results are used by
`TorusEuler.ScheduledEulerConstruction.exists_scheduledParentCoefficientTimeBounds`, which applies
them to the parent of a scheduled step and bounds the amplitudes by one power of `D`.

## What stays open

The bounds for the time and space derivatives of the velocity and of the residual of the stage
are hypotheses. For the parent of a scheduled step they come from
`TorusEuler.ScheduledEulerConstruction.exists_scheduledParentMixedJetBounds`. The amplitudes are
explicit polynomials in `D` and `A`; the constants `C`, `Ci` are not computed. The slope `16` in
the label derivatives is a fixed number, the same for all five coefficients.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

namespace TerminalMixedJetBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Old Fourier-band Bernstein bounds fit the mixed label calculus with
one spatial factor of the effective parent parameter `μ^9`.

Let `μ ≥ 1`, `A ≥ 0` and `C n ≥ 0`. If for every time order `i ≤ q`, every spatial order `n`, every
time of `[a, b]` and every point the derivative of order `n` of the time derivative of order `i`
of `f` is at most `C n · A · μ^(5n)`, then `TerminalMixedJetBound a b q 1 (μ ^ 9) A C f` holds: the
same bound with `μ^(9n)` in place of `μ^(5n)`.

The Bernstein bounds for a stage have the form of the hypothesis, with `μ⁵` the radius of its
Fourier band, and the calculus of the coefficients along the flow works with the scale `μ⁹`.
The proof is the inequality `μ^(5n) ≤ μ^(9n)`. -/
theorem of_parentBernstein {a b μ A : ℝ} {q : ℕ} {C : ℕ → ℝ} {f : ℝ → Vec3 → E}
    (hμ : 1 ≤ μ) (hA : 0 ≤ A) (hC : ∀ n, 0 ≤ C n)
    (h : ∀ i ≤ q, ∀ n, ∀ t ∈ Icc a b, ∀ x,
      ‖iteratedFDeriv ℝ n (slabTimeJet a b i f t) x‖ ≤ C n * A * μ ^ (5 * n)) :
    TerminalMixedJetBound a b q 1 (μ ^ 9) A C f := by
  intro i hi n t ht x
  rw [one_mul, ← pow_mul]
  exact (h i hi n t ht x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hμ (by omega)) (mul_nonneg (hC n) hA))

end TerminalMixedJetBound

namespace InductiveEulerStage.OnSlab

local notation "Time(" T ")" => Icc (0 : ℝ) T

set_option maxHeartbeats 1500000 in
/-- Parent admissibility on the selected slab turns Eulerian bounds
through order `q` into actual label-time bounds on all flow coefficients.

For nonnegative constants `W` and a time order `q` there are nonnegative constants `C` and `Ci`
with the following property. Let `parent` be a stage of index `n` of the induction on a slab
`[0, T]` with `T ≤ 1` and `λ_n ≥ 2`, with flow `X` and label covector `k`, let `A ≥ 1`, and let
`freq > 0` be the length of the transported wave vector at the label zero at a time `t₀` of the
slab. Put `D = λ_n⁹`. If the velocity satisfies `TerminalMixedJetBound 0 T q 1 D A W`, then the
Jacobian `F` of the flow, its inverse `G` at the same label, the gradient `M` of the velocity
along the flow and the wave vector divided by `freq` satisfy
`TerminalMixedJetBound 0 T q 16 D B C` with `B = terminalFlowTimeAmplitude q D A`, and the
reciprocal of the squared length of the normalized wave vector satisfies the same bound with the
amplitude `terminalReciprocalTimeAmplitude (B * B) (D ^ 4) q` and the constants `Ci`. In each bound
the time derivative is taken at a fixed label, up to the order `q`, and a label derivative costs
`D^16`.

These are the bounds for the coefficients in Section 2 of the auxiliary note, for one stage. The
bounds for a scheduled step apply them to its parent. The proof takes the spatial bounds of the
velocity of a stage, differentiates the linear equations of `F`, `G` and the wave vector in time,
and treats the reciprocal by the rule for the derivative of an inverse, starting from its bound
`D⁴` at the time order zero. -/
theorem exists_terminalStageCoefficientBounds (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n) (q : ℕ) :
    ∃ C Ci : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ (∀ n, 0 ≤ Ci n) ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {activation T A : ℝ}
        {parent : InductiveEulerStage P n activation} {hT : 0 < T} {k : Vec3}
        (_d : parent.OnSlab hT k), T ≤ 1 → 2 ≤ P.frequency n → 1 ≤ A →
        ∀ {freq t₀ : ℝ}, 0 < freq → t₀ ∈ Time(T) →
          ‖labelWaveVector parent.flow 0 0 k t₀‖ = freq →
          let D := P.frequency n ^ (9 : ℕ)
          let B := terminalFlowTimeAmplitude q D A
          let F := fun t x => fderiv ℝ (parent.flow 0 t) x
          let G := fun t x => fderiv ℝ (parent.flow t 0) (parent.flow 0 t x)
          let M := fun t x => fderiv ℝ (parent.velocity t) (parent.flow 0 t x)
          let κ := fun t x => freq⁻¹ • labelWaveVector parent.flow 0 x k t
          TerminalMixedJetBound 0 T q 1 D A W parent.velocity →
          TerminalMixedJetBound 0 T q 16 D B C F ∧
          TerminalMixedJetBound 0 T q 16 D B C G ∧
          TerminalMixedJetBound 0 T q 16 D B C M ∧
          TerminalMixedJetBound 0 T q 16 D B C κ ∧
          TerminalMixedJetBound 0 T q 16 D
            (terminalReciprocalTimeAmplitude (B * B) (D^4) q) Ci
            (fun t x => (‖κ t x‖ ^ 2)⁻¹) := by
  -- constants fixed before the stage: spatial bounds of a stage velocity, the costs of the time
  -- derivatives of the coefficients, and the costs of the reciprocal
  obtain ⟨R, hR, hBernstein⟩ := exists_velocity_jet_bounds
  obtain ⟨C, hC, hCoefficients⟩ := exists_terminalFlowLinearJetBounds R W hR hW q
  obtain ⟨S, hS, hBase⟩ := exists_parent_coefficientJetBounds R hR
  let H : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ := innerSL ℝ
  let Cκ := terminalMixedProductCost q H C C
  let Cr := terminalReciprocalTimeCost Cκ S q
  refine ⟨C, Cr, hC, terminalReciprocalTimeCost_nonneg (terminalMixedProductCost_nonneg q H hC hC) hS q, ?_⟩
  intro P n activation T A parent hT k d hT₁ hParent hA freq t₀ hf ht₀ hk D B F G M κ hUJ
  have hμ : 1 ≤ P.frequency n := one_le_two.trans hParent
  have hD : 1 ≤ D := one_le_pow₀ hμ
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hB : 0 ≤ B := by dsimp only [B, terminalFlowTimeAmplitude]; positivity
  let X := parent.flow
  let U := parent.velocity
  have hX := d.deformationOn.flow
  have hU := d.smooth_velocity
  have hper : ∀ t ∈ Time(T), SpatiallyPeriodic (U t) := fun t _ => parent.periodic_velocity t
  have hF (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) : ‖F t x‖ ≤ D :=
    (d.raw_coframe_norm_le_frequency_nine hParent ht x).1
  have hG (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) : ‖G t x‖ ≤ D :=
    (d.raw_coframe_norm_le_frequency_nine hParent ht x).2
  have hR' (i j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ i) (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) :
      ‖iteratedFDeriv ℝ j (U t) x‖ ≤ R i * D ^ j :=
    hBernstein parent hμ i j h₁ h₂ t (d.subset ht) x
  -- the Jacobian, its inverse, the gradient along the flow and the normalized wave vector
  obtain ⟨hFJ,hGJ,hMJ,hκJ⟩ :=
    hCoefficients hT hT₁ hD hA hX hU hper hF hG hR' hUJ k hf ht₀ hk
  refine ⟨hFJ,hGJ,hMJ,hκJ,?_⟩
  -- the reciprocal: the wave vector is smooth and does not vanish, the reciprocal is bounded by
  -- `D ^ 4` at the time order zero, and its time derivatives follow from those of the wave vector
  have hκreg : ContDiffOn ℝ ∞ (Function.uncurry κ) (Time(T) ×ˢ (univ : Set Vec3)) :=
    (hX.contDiffOn_transportedCovector hT hU hper k).const_smul freq⁻¹
  have hκnz (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) : κ t x ≠ 0 := by
    have h := hX.norm_normalizedLabelWaveVector_bounds hT (hU.of_le (by simp)) hper ht₀ ht x k hD hf hk
      (hF t₀ ht₀ 0) (hG t₀ ht₀ 0) (hF t ht x) (hG t ht x)
    exact (normalizedWaveNorm_ne_zero_and_inv_sq_le (zero_lt_one.trans_le hD) h.2.1).1
  have hrec : TerminalMixedJetBound 0 T 0 16 D (D^4) S
      (fun t x => (‖κ t x‖ ^ 2)⁻¹) := by
    apply TerminalMixedJetBound.of_zero
    intro j t ht x
    simpa only [κ, inv_sq_norm_inv_smul, ← pow_add, Nat.add_comm (16 * j) 4, mul_assoc] using
      (hBase hT hT₁ hD hX hU hper hF hG hR' k hf ht₀ hk j t ht x).2.2.2.2.2.1
  exact terminalMixedJetBound_inv_norm_sq hT hD₀ hB (pow_nonneg hD₀ _) hC hS hκreg hκnz hκJ hrec

set_option maxHeartbeats 900000 in
/-- The selected parent residual keeps its inverse next-frequency power
under label pullback, using only the available residual time orders.

For nonnegative constants `W`, `Wr` and a time order `q` there are nonnegative constants `C` with
the following property. Let `parent` be a stage of index `n` of the induction on a slab `[0, T]`
with `T ≤ 1` and `λ_n ≥ 2`, let `A ≥ 0`, and put `D = λ_n⁹` and `R = λ_{n+1}^(-5/2)`. If the
velocity satisfies `TerminalMixedJetBound 0 T q 1 D A W` and the residual satisfies
`TerminalMixedJetBound 0 T q 1 D R Wr`, then the residual along the flow,
`(t, a) ↦ R_U(t, X(t, a))`, satisfies `TerminalMixedJetBound 0 T q 6 D (R * (1 + D * A) ^ q) C`.

This is bound (2.2) of the auxiliary note for one stage: the residual along the flow keeps the
factor `λ_{n+1}^(-5/2)` in all its time derivatives up to the order `q`. The proof writes these
time derivatives as material derivatives of the residual composed with the flow, each of which
has exactly one factor from the residual, and uses the bounds for the label derivatives of the
flow. -/
theorem exists_terminalStageResidualPullbackBounds (W Wr : ℕ → ℝ)
    (hW : ∀ n, 0 ≤ W n) (hWr : ∀ n, 0 ≤ Wr n) (q : ℕ) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {activation T A : ℝ}
        {parent : InductiveEulerStage P n activation} {hT : 0 < T} {k : Vec3}
        (_d : parent.OnSlab hT k), T ≤ 1 → 2 ≤ P.frequency n → 0 ≤ A →
        let D := P.frequency n ^ (9 : ℕ)
        let R := P.frequency (n+1) ^ (-5 / 2 : ℝ)
        TerminalMixedJetBound 0 T q 1 D A W parent.velocity →
        TerminalMixedJetBound 0 T q 1 D R Wr parent.residual →
        TerminalMixedJetBound 0 T q 6 D (R * (1 + D * A)^q) C
          (fun t x => parent.residual t (parent.flow 0 t x)) := by
  obtain ⟨R, hR, hVel⟩ := exists_velocity_jet_bounds
  obtain ⟨F, hF, hFlow⟩ := exists_forward_flowJetBounds R hR
  obtain ⟨C, hC, hPull⟩ := exists_terminalMaterialPullbackCost (E := Vec3) W Wr F hW hWr hF q
  refine ⟨C,hC,?_⟩
  intro P n activation T A parent hT k d hT₁ hParent hA D B hU hRj
  have hμ : 1 ≤ P.frequency n := one_le_two.trans hParent
  have hD : 1 ≤ D := one_le_pow₀ hμ
  have hX := d.deformationOn.flow
  have hper (t : ℝ) (_ht : t ∈ Time(T)) := parent.periodic_velocity t
  have hFbound (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) :
      ‖fderiv ℝ (parent.flow 0 t) x‖ ≤ D := (d.raw_coframe_norm_le_frequency_nine hParent ht x).1
  have hGbound (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) :
      ‖fderiv ℝ (parent.flow t 0) (parent.flow 0 t x)‖ ≤ D :=
    (d.raw_coframe_norm_le_frequency_nine hParent ht x).2
  have hFlowBound (j : ℕ) (hj : 1 ≤ j) (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) :
      ‖iteratedFDeriv ℝ j (parent.flow 0 t) x‖ ≤ F j * D ^ (5*j) := by
    refine (hFlow hT hT₁ hD hX d.smooth_velocity hper hFbound hGbound
      (fun i _ k hk₁ hk₂ r hr y => hVel parent hμ i k (by omega) hk₂ r (d.subset hr) y)
      j hj t ht x).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (Nat.sub_le _ _)) (hF j)
  have hNext : 0 ≤ P.frequency (n+1) := by
    rw [P.frequency_step n]
    exact pow_nonneg (zero_le_one.trans hμ) _
  exact hPull (f := parent.residual) hT hD (Real.rpow_nonneg hNext _) hA hX d.smooth_velocity
    d.smooth_residual hper hU hRj hFlowBound

end InductiveEulerStage.OnSlab

end

end TorusEuler
