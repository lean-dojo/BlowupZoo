/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyInductiveTransverseBudget.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.TransverseBudgets
public import Euler.Torus.Induction.ParentGeometry
public import Euler.Torus.Induction.ParentVelocityEstimates

/-!
# The bound of the transverse solve over a stage of the induction

Over a stage of the induction, of frequency `λ_n ≥ 2`, each oscillation is bounded by its source at
the cost of `(λ_n^9)^20`.
`TorusEuler.InductiveEulerStage.OnSlab.exists_physicalTransverseSolveBudget_of_stage` gives
constants `A ≥ 30` and `Krec m` with `‖V_i‖_[m],γ + freq ‖𝗽_i‖_[m],γ ≤ Krec m (λ_n^9)^20 ‖f_i +
f_i^S‖_[m],γ` at levels `2 ≤ i ≤ N`, for `γ = |b|`. It needs a radius `ℓ ≤ (λ_n^9)^{-A}`, a wave
`(κ, b)` at the origin over the gradient of the stage, and a leading wave that vanishes before `t₀`
and outside the envelope. `Euler.Torus.Hierarchy.NormalizedTransverseBudget` uses it.

## Motivation

Does the bound of the transverse equation hold over the parents that the induction produces?
Part (ii) of Lemma 5.3 of the paper (Section 5.4), estimate (5.21), bounds the oscillation of
each level and its pressure by the source of the level, at the cost of a power of the parent
bound `D`. In the induction of Theorem 7.1 (Section 7) the parent of a step is the stage `U_n`
on the slab of the next step, and the paper takes `D = λ_n^9`. This module checks the hypotheses
of the general estimate for such a stage and derives the physical oscillatory solve budget from
the inductive parent stage: one of the inequalities of the recurrence from which the bounds of
Theorem 5.6 follow at every step of the construction of Theorem 1.1.

## The idea

A stage carries a bound `λ_n` for the Jacobians of its flow and of the inverse flow, a bound
`λ_n^9` for its velocity gradient, and a frequency support in the ball of radius `2 λ_n^5`.
Bernstein's inequality turns the frequency support and the gradient bound into bounds for all
derivatives of the velocity, `|D^j U_n| ≤ V_N (λ_n^9)^j` for `1 ≤ j ≤ N`. These are the standing
hypotheses of Section 5.1 with `D = λ_n^9`.

The velocity is odd, so its flow fixes the origin. Hence the velocity gradient at the origin is
the gradient along the trajectory of the label zero, and a wave vector that solves
`κ' = -(∇U_n)ᵀ κ` at the origin from its value at the activation time is the transported wave
vector `(D_a X)⁻ᵀ k` at the label zero. So the wave at the origin that the amplification theorems
provide is a wave at the origin in the sense of the hierarchy, and the general estimate applies
with the weight `γ = |b|`, the amplitude of that wave.

## Main results

* **family**
  `TorusEuler.InductiveEulerStage.OnSlab.exists_physicalTransverseSolveBudget_of_stage`:
  there are an exponent `A ≥ 30` and constants `Krec m ≥ 0` such that, for every stage `s` of
  index `n` on a slab `[0, T]` with `λ_n ≥ 2`, every `0 ≤ t₀ < T`, every radius
  `0 < ℓ ≤ (λ_n^9)^{-A}`, every wave `(κ, b)` at the origin on `[t₀, T]` over the gradient of the
  stage, with constant `λ_n^9`, `|κ(t₀)| = freq > 0` and `k = (D_a X(t₀))ᵀ κ(t₀)` at the label
  zero, and every expansion of depth `N ≥ 1` over the stage whose leading wave vanishes before
  `t₀` and outside the envelope of radius `ℓ`: at every order `m` and level `2 ≤ i ≤ N`,
  `‖V_i‖_[m],γ + freq ‖𝗽_i‖_[m],γ ≤ Krec m (λ_n^9)^20 ‖f_i + f_i^S‖_[m],γ`, with `γ = |b|`.
* **family** `TorusEuler.InductiveEulerStage.OnSlab.exists_raw_velocityJetBounds`: there are
  constants `V N ≥ 0` such that for every stage on a slab with `λ_n ≥ 2` the derivatives of order
  `1 ≤ j ≤ N` of the velocity are at most `V N (λ_n^9)^j`.
* **family** `TorusEuler.InductiveEulerStage.OnSlab.raw_coframe_norm_le_frequency_nine`: for
  `λ_n ≥ 2`, the Jacobians of the flow and of the inverse flow of the stage are at most `λ_n^9`.
* **family** `TorusEuler.InductiveEulerStage.OnSlab.raw_strain_norm_le_frequency_nine`: the
  velocity gradient of the stage is at most `λ_n^9` at every point.
* **family** `TorusEuler.InductiveEulerStage.OnSlab.flow_center_zero`: the flow of the stage
  fixes the origin.
* **family** `TorusEuler.InductiveEulerStage.OnSlab.centerWaveOn_labelWaveVector`: a wave at the
  origin over the gradient of the stage at `x = 0`, launched with
  `k = (D_a X(t₀))ᵀ κ(t₀)`, is a wave at the origin along the trajectory of the label zero with
  the transported wave vector.

## Relations

The general estimate is `TorusEuler.HierarchyTwistedProfile.exists_physicalTransverseSolveBudget`
(`Euler.Torus.Hierarchy.TransverseBudgets`); the main theorem here is its corollary for a stage.
The record of a stage on a slab is `TorusEuler.InductiveEulerStage.OnSlab`
(`Euler.Torus.Induction.ParentGeometry`), the Bernstein bound is
`TorusEuler.exists_parentVelocityJetBounds` (`Euler.Torus.Induction.ParentVelocityEstimates`), and
the wave at the origin is `TorusEuler.LocalizedAmplitude.CenterWaveOn`
(`Euler.Torus.Amplification.LocalizedSeed`). The table of norms is
`TorusEuler.HierarchyTwistedProfile.actualMeasuredLevels`. The main theorem is used in
`Euler.Torus.Hierarchy.NormalizedTransverseBudget`. `centerWaveOn_labelWaveVector` and
`centerCovector_eq_labelWaveVector` are used in `Euler.Torus.Induction.LaterStageAssembly`,
`Euler.Torus.Induction.LaterActivationJetBounds`, `Euler.Torus.Induction.ProfileBounds` and
`Euler.Torus.Hierarchy.SelectedPhysicalStageSeed`, and `raw_coframe_norm_le_frequency_nine` in
the folders `Induction` and `Terminal`.

## What stays open

The stage with its bounds, the wave at the origin with the two conditions (5.5), and the
expansion over the stage are inputs. The wave comes from the amplification theorems and the
stage from the induction. The constants `A` and `Krec m` are not computed. The statement is the
inequality "oscillation at most a constant times its source" of the recurrence; the bounds of the
levels follow only together with the other inequalities of the recurrence.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.InductiveEulerStage.OnSlab

variable {P : InductiveEulerParameters} {n : ℕ} {activation T : ℝ}
  {s : InductiveEulerStage P n activation} {hT : 0 < T} {k : Vec3}

/-- Both raw coframe operators obey the common parent coefficient scale.

Statement: for a stage `s` of index `n` on a slab `[0, T]` with `λ_n ≥ 2`, every time `t` of the
slab and every label `a`, the Jacobian of the flow `X(0, t)` at `a` and the Jacobian of the inverse
flow `X(t, 0)` at `X(0, t) a` have norm at most `λ_n^9`. This is the second half of (5.1) with
`D = λ_n^9`. The stage bounds both by `λ_n`, and `λ_n ≤ λ_n^9`. -/
theorem raw_coframe_norm_le_frequency_nine (d : s.OnSlab hT k) (hf : 2 ≤ P.frequency n)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) :
    ‖fderiv ℝ (s.flow 0 t) a‖ ≤ P.frequency n ^ 9 ∧
      ‖fderiv ℝ (s.flow t 0) (s.flow 0 t a)‖ ≤ P.frequency n ^ 9 := by
  have hPow : P.frequency n ≤ P.frequency n ^ 9 := calc
    _ = P.frequency n ^ (1 : ℕ) := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ P.frequency n) (by decide)
  obtain ⟨_, hF, hG⟩ := d.deformationOn.bounds t ht
  exact ⟨(hF a).2.trans hPow, (hG (s.flow 0 t a)).2.trans hPow⟩

/-- The material strain bound controls the raw velocity gradient at every
Eulerian point, using the inverse transition to select its label.

Statement: for a stage `s` of index `n` on a slab `[0, T]`, every time `t` of the slab and every
point `x`, `|∇U_n(t, x)| ≤ λ_n^9`. This is the first half of (5.1) with `D = λ_n^9`. The record of
the stage bounds the gradient along the flow, as a function of the label; every point is the
position of a label, so the bound holds at every point. -/
theorem raw_strain_norm_le_frequency_nine (d : s.OnSlab hT k)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3) : ‖fderiv ℝ (s.velocity t) x‖ ≤ P.frequency n ^ 9 := by
  let a := s.flow t 0 x
  have hx : s.flow 0 t a = x := (d.deformationOn.bounds t ht).1.2 x
  have hpa : (t, a, (0 : ℝ)) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  have hstrain : d.geometry.mean.strain (t, toUnitTorus a) = fderiv ℝ (s.velocity t) x := by
    rw [← d.geometry.mean.strain_value _ hpa, d.geometry.strain_value _ hpa]
    change fderiv ℝ (s.velocity t) (s.flow 0 t a) = _
    rw [hx]
  have h := d.geometry.mean.norm_strain_le (toUnitTorus a) t ht
  rwa [hstrain, d.strain_bound] at h

/-- Universal Bernstein constants bound all positive orders of the actual
parent velocity jets on every reduced slab.

Statement: there are constants `V N ≥ 0`, the same for all stages, such that for every stage `s`
of index `n` on a slab `[0, T]` with `λ_n ≥ 2`, all `1 ≤ j ≤ N`, all times of the slab and all
points, the derivative of order `j` of the velocity has norm at most `V N (λ_n^9)^j`. These are
the bounds `|U|_k ≤ C_k D^k` at the start of the proof of Proposition 5.1, with `D = λ_n^9`; the
estimate of the transverse solve takes them as a hypothesis. The proof is Bernstein's inequality
`exists_parentVelocityJetBounds` for the frequency support `2 λ_n^5 ≤ 4 λ_n^9` and the gradient
bound `λ_n^9`. -/
theorem exists_raw_velocityJetBounds :
    ∃ V : ℕ → ℝ, (∀ N, 0 ≤ V N) ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {activation T : ℝ}
        {s : InductiveEulerStage P n activation} {hT : 0 < T} {k : Vec3},
        (d : s.OnSlab hT k) → 2 ≤ P.frequency n →
        ∀ N j : ℕ, 1 ≤ j → j ≤ N → ∀ t ∈ Icc 0 T, ∀ x,
          ‖iteratedFDeriv ℝ j (s.velocity t) x‖ ≤ V N * (P.frequency n ^ 9) ^ j := by
  obtain ⟨V, hV, hJet⟩ := exists_parentVelocityJetBounds
  refine ⟨V, hV, ?_⟩
  intro P n activation T s hT k d hf N j hj₁ hjN t ht x
  have hf₁ : 1 ≤ P.frequency n := by linarith
  have hD₁ : 1 ≤ P.frequency n ^ 9 := one_le_pow₀ hf₁
  have hRadius : 2 * P.frequency n ^ 5 ≤ 4 * P.frequency n ^ 9 := calc
    _ ≤ 4 * P.frequency n ^ 5 :=
      mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (zero_le_one.trans hf₁) 5)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hf₁ (by decide : 5 ≤ 9)) (by norm_num)
  have hBand : RealTorusFourierBand (4 * (P.frequency n ^ 9)) (s.torusVelocity t) :=
    fun l hl => s.velocity_band t (d.subset ht) l (hRadius.trans_lt hl)
  exact hJet (s.torusVelocity t) hD₁ hBand (d.raw_strain_norm_le_frequency_nine ht) N j hj₁ hjN x

/-- The odd parent velocity fixes the center on the reduced slab.

Statement: for a stage on a slab `[0, T]` and every time `t` of the slab, the flow from time zero
satisfies `X(0, t) 0 = 0`. So the origin is the position of the label zero at all times, and the
waves, which are centred at the label zero, stay centred at the origin. The proof uses that the
flow of an odd velocity is odd. -/
theorem flow_center_zero (d : s.OnSlab hT k) {t : ℝ} (ht : t ∈ Icc 0 T) :
    s.flow 0 t 0 = 0 := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT
    (d.smooth_velocity.of_le (by simp)) (fun t _ => s.periodic_velocity t)
  have h := (d.deformationOn.flow.odd hK (fun t ht => s.odd_velocity t (d.subset ht))
    ⟨le_rfl, hT.le⟩ ht) (0 : Vec3)
  rw [neg_zero] at h
  apply PiLp.ext
  intro i
  have hi := congrArg (fun z : Vec3 => z i) h
  simp only [PiLp.neg_apply] at hi
  rw [PiLp.zero_apply]
  linarith

open HierarchyTwistedProfile

/-- The launch covector reproduces the actual central covector at every
active time.

Statement: let `κ` solve `κ' = -(∇U_n(t, 0))ᵀ κ` on `[t₀, T]` and let
`k = (D_a X(0, t₀)(0))ᵀ κ(t₀)`. Then `κ(t) = labelWaveVector s.flow 0 0 k t` for all
`t ∈ [t₀, T]`: `κ` is the transported wave vector `(D_a X)⁻ᵀ k` at the label zero. In the paper
this is the choice of `k_*` for which the wave vector at the origin has the prescribed value at
the activation time. The proof uses the evolution of the transported wave vector and that the
flow fixes the origin. -/
theorem centerCovector_eq_labelWaveVector (d : s.OnSlab hT k) {t₀ : ℝ}
    {κ : ℝ → Vec3} (ht₀ : t₀ ∈ Icc 0 T)
    (hLaunch : k = (fderiv ℝ (s.flow 0 t₀) (0 : Vec3)).adjoint (κ t₀))
    (hκ : ∀ t ∈ Icc t₀ T, HasDerivWithinAt κ
      (-((fderiv ℝ (s.velocity t) (0 : Vec3)).adjoint (κ t))) (Icc t₀ T) t)
    {t : ℝ} (ht : t ∈ Icc t₀ T) : κ t = labelWaveVector s.flow 0 0 k t := by
  have h := (d.deformationOn.flow.center_coframe_covector_eq hT
    (d.smooth_velocity.of_le (by simp)) (fun t _ => s.periodic_velocity t)
    (fun t ht => s.odd_velocity t (d.subset ht)) ht₀ hκ).2 t ht
  rw [labelWaveVector, d.flow_center_zero (Icc_subset_Icc_left ht₀.1 ht), hLaunch, h]

/-- The prescribed central wave is represented by the chosen launch
covector on the whole active slab.

Statement: let `(κ, b)` be a wave at the origin on `[t₀, T]` over the matrices `∇U_n(t, 0)`, with
constant `D`, and let `k = (D_a X(0, t₀)(0))ᵀ κ(t₀)`. Then `b` with the transported wave vector
`labelWaveVector s.flow 0 0 k` is a wave at the origin over the matrices
`∇U_n(t, X(0, t) 0)`, with the same constant. This is the form in which the estimates of the
hierarchy take the wave at the origin. The proof replaces `κ` by the transported wave vector
(`centerCovector_eq_labelWaveVector`) and the point `X(0, t) 0` by `0` (`flow_center_zero`) in
each clause. -/
theorem centerWaveOn_labelWaveVector (d : s.OnSlab hT k) {t₀ D : ℝ}
    {κ b : ℝ → Vec3} (ht₀ : t₀ ∈ Icc 0 T)
    (hLaunch : k = (fderiv ℝ (s.flow 0 t₀) (0 : Vec3)).adjoint (κ t₀))
    (hCenter : LocalizedAmplitude.CenterWaveOn (fun t => fderiv ℝ (s.velocity t) 0) κ b t₀ T D) :
    LocalizedAmplitude.CenterWaveOn (fun t => fderiv ℝ (s.velocity t) (s.flow 0 t 0))
      (fun t => labelWaveVector s.flow 0 0 k t) b t₀ T D := by
  have hsub : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc_left ht₀.1
  have hM : EqOn (fun t => fderiv ℝ (s.velocity t) 0)
      (fun t => fderiv ℝ (s.velocity t) (s.flow 0 t 0)) (Icc t₀ T) := by
    intro t ht
    dsimp only
    rw [d.flow_center_zero (hsub ht)]
  have hc := hCenter.congr_gradient hM
  have hk (t : ℝ) (ht : t ∈ Icc t₀ T) : κ t = labelWaveVector s.flow 0 0 k t :=
    d.centerCovector_eq_labelWaveVector ht₀ hLaunch hCenter.covector ht
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · have h := hc.covector t ht
    rw [hk t ht] at h
    exact h.congr_of_mem (fun r hr => (hk r hr).symm) ht
  · rw [← hk t ht]
    exact hc.nonzero t ht
  · rw [← hk t ht]
    exact hc.amplitude t ht
  · intro z hz hperp u v hu hv huv
    refine hc.stability z (fun t ht => ?_) (fun t ht => ?_) hu hv huv
    · rw [hk t ht]
      exact hz t ht
    · rw [hk t ht]
      exact hperp t ht
  · rw [← hk t ht]
    exact hc.coupling t ht

set_option maxHeartbeats 1500000 in
/-- The actual parent on the child slab supplies the oscillatory solve row
at all retained correction levels, using the center amplitude weight.

Statement: there are an exponent `A ≥ 30` and constants `Krec m ≥ 0` with the following
property. Let `s` be a stage of index `n` on a slab `[0, T]` with `λ_n ≥ 2`, let `0 ≤ t₀ < T`,
`0 < ℓ ≤ (λ_n^9)^{-A}` and `freq > 0`. Let `(κ, b)` be a wave at the origin on `[t₀, T]` over the
matrices `∇U_n(t, 0)` with constant `λ_n^9`, with `|κ(t₀)| = freq` and
`k = (D_a X(0, t₀)(0))ᵀ κ(t₀)`. Let `cfg` be an expansion of depth `N ≥ 1` over the stage whose
leading wave, with its pressure and its switching terms, vanishes before `t₀` and outside the
support of the envelope of radius `ℓ`. Then, in the table of the norms of Appendix D with the
weight `γ = |b|` on `[t₀, T]`, for every order `m` and every level `2 ≤ i ≤ N`,
`osc m i ≤ Krec m (λ_n^9)^20 · oscSource m i`, that is
`‖V_i‖_[m],γ + freq ‖𝗽_i‖_[m],γ ≤ Krec m (λ_n^9)^20 ‖f_i + f_i^S‖_[m],γ`.

This is part (ii) of Lemma 5.3, estimate (5.21), for the expansion over a stage of the
induction, with `D = λ_n^9` and the exponent `20`. It is the clause `oscSolve` of the recurrence
between the levels. The proof checks the hypotheses of
`HierarchyTwistedProfile.exists_physicalTransverseSolveBudget` with the lemmas of this module. -/
theorem exists_physicalTransverseSolveBudget_of_stage :
    ∃ (A : ℕ) (Krec : ℕ → ℝ), 30 ≤ A ∧ (∀ m, 0 ≤ Krec m) ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {activation T t₀ ℓ h freq : ℝ}
        {s : InductiveEulerStage P n activation} {hT : 0 < T} {k : Vec3} {κ b : ℝ → Vec3},
        (d : s.OnSlab hT k) → 2 ≤ P.frequency n →
        (ht₀ : 0 ≤ t₀) → (htT : t₀ < T) → 0 < ℓ → ℓ ≤ ((P.frequency n ^ 9) ^ A)⁻¹ →
        (hfreq : 0 < freq) → ‖κ t₀‖ = freq →
        k = (fderiv ℝ (s.flow 0 t₀) (0 : Vec3)).adjoint (κ t₀) →
        LocalizedAmplitude.CenterWaveOn (fun t => fderiv ℝ (s.velocity t) 0) κ b t₀ T
          (P.frequency n ^ 9) →
        ∀ {p : Pressure} {N : ℕ}, (cfg : PhysicalApproximationData d.geometry p N) → 1 ≤ N →
          cfg.leading.Inactive t₀ (tsupport (periodizeCentered (radialEnvelope ℓ))) →
          ∀ (hγ : ContinuousOn (fun t => ‖b t‖) (Icc t₀ T))
            (hγ₀ : ∀ t ∈ Icc t₀ T, 0 < ‖b t‖),
          let levels := actualMeasuredLevels cfg.operators cfg.profiles N cfg.leading.completionSwitch
            cfg.parentResidual freq hfreq.le ℓ h hT ht₀ htT.le (fun t => ‖b t‖) hγ hγ₀
          ∀ m i : ℕ, i ∈ Finset.Icc 2 N →
            levels.osc m i ≤ Krec m * (P.frequency n ^ 9) ^ 20 * levels.oscSource m i := by
  obtain ⟨V, hV, hJets⟩ := exists_raw_velocityJetBounds
  obtain ⟨A, Krec, hA, hKrec, hBudget⟩ := exists_physicalTransverseSolveBudget V hV
  refine ⟨A, Krec, hA, hKrec, ?_⟩
  intro P n activation T t₀ ℓ h freq s hT k κ b d hf ht₀ htT hℓ hEll hfreq hFreq hLaunch hCenter
    p N cfg hN hInactive hγ hγ₀
  have hD : 2 ≤ P.frequency n ^ 9 := hf.trans (by
    calc
      _ = P.frequency n ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ P.frequency n) (by decide : 1 ≤ 9))
  have ht : t₀ ∈ Icc 0 T := ⟨ht₀, htT.le⟩
  have hc := d.centerWaveOn_labelWaveVector ht hLaunch hCenter
  have hEq : ‖labelWaveVector s.flow 0 0 k t₀‖ = freq := by
    rw [← d.centerCovector_eq_labelWaveVector ht hLaunch hCenter.covector ⟨le_rfl, htT.le⟩, hFreq]
  exact hBudget (h := h) ht₀ htT hD hℓ hEll hfreq hEq d.geometry d.deformationOn.flow
    d.smooth_velocity (fun t _ => s.periodic_velocity t)
    (fun t ht a => (d.raw_coframe_norm_le_frequency_nine hf ht a).1)
    (fun t ht a => (d.raw_coframe_norm_le_frequency_nine hf ht a).2)
    (fun _ ht => d.raw_strain_norm_le_frequency_nine ht) (hJets d hf) hc cfg hN hInactive hγ hγ₀

end TorusEuler.InductiveEulerStage.OnSlab
