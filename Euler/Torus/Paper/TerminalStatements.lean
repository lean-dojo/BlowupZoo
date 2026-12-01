/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperTerminalStatements.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Limit.PeriodicEulerUniqueness
public import Euler.Torus.Limit.InductiveStages

/-!
# Section 8: the limit solution, its vorticity at the origin, its lifespan and its limits

## Motivation

What does the sequence of approximate solutions converge to, and what happens to the limit at
the time `T_∞` where the activation times accumulate? Section 8 of the paper (in the numbering
of the frozen manuscript) answers in four steps. Proposition 8.1: the stages converge, before
`T_∞`, in every `C^{m,1/2}` to a smooth odd solution of the Euler equations. Proposition 8.2: its
velocity stays bounded and its vorticity at the origin tends to infinity. Corollary 8.3: `T_∞`
is the maximal time of existence, and the time integrals of the suprema of the vorticity and of
the gradient diverge. Proposition 8.4: away from the origin the velocity and its time
derivative have limits in every `C^m`. Together these are Theorem 1.1. This module states the
four results for one and the same limit. Questions `euler-singular-time` and `euler-lifespan` of
the site.

## The idea

For a fixed order `m` and a time `S < T_∞`, only finitely many waves are active on `[0, S]` and the
orders `q_j` eventually exceed `m`, so by (7.4) the increments of the stages are summable in
`C([0, S]; C^{m,1/2})`. The residuals tend to zero, so the limit solves the Euler equations; a
pressure of mean zero is constructed for it. The velocity is bounded because the stages
converge uniformly on the closed interval `[0, T_∞]`. On `[t_j, t_{j+1}]` the gradient at the
origin contains the rank-one term of wave `j - 1`, whose curl has a component of size at least
`c λ_{j-1}^(1/8)` along the wave vector of wave `j`, while the curl of wave `j` has none; so the
vorticity at the origin tends to infinity. A smooth continuation past `T_∞` would have bounded
vorticity near `T_∞`, so there is none. Away from the origin the oscillations are supported in
balls that shrink to the lattice, so there the increments are summable up to `T_∞`. Uniqueness
of smooth periodic solutions identifies the limit with any maximal solution from the same
datum.

## Main results

* **definition** `TorusEuler.PaperLimitAgreement`: for stages, a time `T`, a velocity `u` and a
  pressure `p`: `(u, p)` is a smooth periodic Euler solution on `[0, T)`, odd at each time; `u(0)`
  is smooth, odd and divergence free and is the limit of the data of the stages in every
  `C^{m,1/2}`; `u` is continuous on `[0, T] × ℝ³` and is the uniform limit of the stages there; the
  stages converge to `u` in `C^{m,1/2}` uniformly on `[0, S]` for every `S < T` and every `m`; and
  every maximal smooth periodic solution with the datum `u(0)` exists at least until `T` and
  equals `u` on `[0, T)`.
* **family** `TorusEuler.InductiveEulerStages.paper_proposition_8_1`: Proposition 8.1. For every
  sequence of stages with the properties of Theorem 7.1 (`TorusEuler.InductiveEulerStages`),
  with `λ_0 ≥ 2`, whose activation times tend to a time `T > 0` that no final time `S_j` precedes,
  there are `u` and `p` with `PaperLimitAgreement`.
* **definition** `TorusEuler.PaperTerminalVelocityCurl`, `TorusEuler.PaperTerminalTime`,
  `TorusEuler.PaperTerminalOffOrigin`: the conclusions of Proposition 8.2 (bounded velocity on
  `[0, T)` and `|curl u(t, 0)| → ∞` as `t ↑ T`), of Corollary 8.3 (no smooth continuation, and both
  time integrals infinite) and of Proposition 8.4 (limits of `u` and of `∂ₜu` with all spatial
  derivatives on compact sets away from the lattice).
* **family** `TorusEuler.paper_section_8_of_inductiveEulerStages`: there is `N₀` such that for
  all stages and central waves with the properties of Theorem 7.1 and `λ_0 ≥ N₀` there are
  `T > 0`, `u` and `p` with: `T < S_j` for all `j`, `t_j → T`, and all four conclusions for this one
  solution.

## Relations

The solution and the three terminal conclusions come from
`TorusEuler.exists_theorem11Witness_of_inductiveEulerStages`
(`Euler.Torus.Limit.InductiveStages`), which is also what the main theorem
`TorusEuler.finiteTimeSingularity` uses. The convergence of Proposition 8.1 is
`TorusEuler.exists_inductive_periodicEulerSolution` (`Euler.Torus.Limit.PeriodicEulerLimit`),
and the comparison with a maximal solution is
`TorusEuler.IsEulerSolution.velocity_eq_on_common_interval`
(`Euler.Torus.Limit.PeriodicEulerUniqueness`). The notions `TorusEuler.IsEulerSolution`,
`TorusEuler.IsMaximalEulerSolution` and `TorusEuler.HasOffOriginLimits` are those of
`Euler.Torus.Statement`. The stages and central waves of the construction are
`TorusEuler.InductiveEulerConstruction.stages` and
`TorusEuler.InductiveEulerConstruction.centralWaves` (`Euler.Torus.Induction.StageConstruction`).
No other module uses the two theorems: the authors' ledger lists them under Propositions 8.1,
8.2, 8.4 and Corollary 8.3, and neither main theorem depends on them.

## What stays open

The stages and the central waves are hypotheses, in the form of two records; Theorem 7.1
supplies them. The paper takes the maximal solution of the datum from the classical theory;
here the solution is the limit of the stages, and the classical local existence theorem is not
used. Its maximality means that no smooth periodic solution on a longer interval agrees with
it on `[0, T)`, and the clause on maximal solutions adds that any other maximal solution from
the same datum coincides with it. The divergence of the vorticity integral is proved from the
lower bound at the origin on each interval `[t_j, t_{j+1})`, where the paper quotes the
Beale-Kato-Majda criterion. No rate of blowup is stated, and `N₀` is not computed.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace TorusEuler

/-- The limit in Proposition 8.1 and its agreement with any maximal
smooth periodic solution from the same datum.

For a sequence of stages `s`, a time `T`, a velocity `u` and a pressure `p` the record says:
`(u, p)` is a smooth periodic solution of the Euler equations on `[0, T)`, and `u(t)` is odd
there; the datum `u(0)` is smooth, odd and divergence free, and the data `U_j(0)` of the stages
converge to it in `C^{m,1/2}` for every `m`; `u` is continuous on the closed slab `[0, T] × ℝ³` and
the stages converge to it uniformly there; for every `S < T` and every `m` the norms
`‖U_j(t) - u(t)‖_{C^{m,1/2}}` tend to zero uniformly in `t ∈ [0, S]`; and every maximal solution
`(v, q)` on some `[0, T₁)` with `v(0) = u(0)` has `T₁ ≥ T` and `v = u` on `[0, T)`. This is the
conclusion of Proposition 8.1, with the last clause in the place of the paper's reference to
the maximal solution of the datum. -/
structure PaperLimitAgreement (s : InductiveEulerStages) (T : ℝ) (u : Velocity) (p : Pressure) : Prop where
  euler : IsEulerSolution T u p
  odd : ∀ t ∈ Ico 0 T, Function.Odd (u t)
  initial_smooth : ContDiff ℝ ∞ (u 0)
  initial_odd : Function.Odd (u 0)
  initial_divergence_free : ∀ x, divergence (u 0) x = 0
  initial_convergence : ∀ m : ℕ, Tendsto
    (fun j => spatialHolderHalfNorm m (s.velocity j 0 - u 0)) atTop (𝓝 0)
  continuousToTerminal : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Vec3))
  closed_velocity_limit : TendstoUniformlyOn (fun j => Function.uncurry (s.velocity j))
    (Function.uncurry u) atTop (Icc 0 T ×ˢ (univ : Set Vec3))
  prefix_convergence : ∀ S < T, ∀ m : ℕ, TendstoUniformlyOn
    (fun j t => spatialHolderHalfNorm m (s.velocity j t - u t)) (fun _ => 0) atTop (Icc 0 S)
  maximal_agreement : ∀ {T₁ : ℝ} {v : Velocity} {q : Pressure},
    IsMaximalEulerSolution T₁ v q → v 0 = u 0 → T ≤ T₁ ∧ EqOn v u (Ico 0 T)

/-- The bounded velocity and the full terminal central-curl limit of Proposition 8.2: there is
a constant that bounds the essential supremum of `|u(t)|` over the cell for all `t ∈ [0, T)`, and
`|curl u(t, 0)| → ∞` as `t → T` within `[0, T)`. The limit is a full limit, not along a sequence
of times. -/
def PaperTerminalVelocityCurl (T : ℝ) (u : Velocity) : Prop :=
  (∃ C : ℝ, ∀ t ∈ Ico 0 T, torusLInf (u t) ≤ ENNReal.ofReal C) ∧
    Tendsto (fun t => ‖curl (u t) 0‖) (𝓝[Ico 0 T] T) atTop

/-- The maximal lifespan and both integral conclusions of Corollary 8.3.
The endpoint is the same `T` as the limit of the activation times.

The proposition says: `(u, p)` is a solution on `[0, T)` that no smooth periodic solution on a
longer interval continues, and the integrals over `[0, T)` of the essential suprema of
`|curl u(t)|` and of `|∇u(t)|` are infinite. -/
def PaperTerminalTime (T : ℝ) (u : Velocity) (p : Pressure) : Prop :=
  IsMaximalEulerSolution T u p ∧
    (∫⁻ t in Ico 0 T, torusLInf (curl (u t))) = ⊤ ∧
    (∫⁻ t in Ico 0 T, torusLInf (fderiv ℝ (u t))) = ⊤

/-- Both off-origin spatial limits in Proposition 8.4: as `t → T` within `[0, T)`, the velocity
`u(t)` and its time derivative `∂ₜu(t)` converge, with their spatial derivatives up to any given
order, uniformly on every compact set that avoids the integer lattice. -/
def PaperTerminalOffOrigin (T : ℝ) (u : Velocity) : Prop :=
  HasOffOriginLimits T u ∧ HasOffOriginLimits T (timeDerivative T u)

namespace InductiveEulerStages

/-- Proposition 8.1 for the compatible stage data on its common terminal
slab. The maximal-solution comparison uses periodic Euler uniqueness.

Statement. Let `s` be a sequence of stages with `λ_0 ≥ 2`, and let `T > 0` be such that
`T ≤ S_j` for every `j` and the activation times tend to `T`. Then there are a velocity `u` and a
pressure `p` with `PaperLimitAgreement s T u p`: the stages converge to a smooth odd Euler
solution on `[0, T)`, in `C^{m,1/2}` uniformly on `[0, S]` for every `S < T`, their data converge to
its datum, and every maximal solution from that datum lives at least until `T` and agrees with
`u` on `[0, T)`.

Use. This is the first step of Section 8; the three terminal statements are made about the
same limit in `paper_section_8_of_inductiveEulerStages`.

Proof. The orders `q_j` tend to infinity, so the increment bound (7.4) and the vanishing of the
oscillations before their activation times give the convergence and the solution. For the
last clause, a maximal solution with the same datum agrees with `u` on the common interval by
uniqueness; if it ended before `T`, then `u` would continue it. -/
theorem paper_proposition_8_1 (s : InductiveEulerStages) {T : ℝ} (hT : 0 < T)
    (hSlab : ∀ j, T ≤ s.slab j) (hInit : 2 ≤ s.frequency 0)
    (hActivation : Tendsto s.activation atTop (𝓝 T)) :
    ∃ (u : Velocity) (p : Pressure), PaperLimitAgreement s T u p := by
  -- the frequencies increase to infinity, hence the orders `q_j` tend to infinity
  have hMono := frequencySchedule_frequency_mono s.exponentParameter s.order s.frequency
    s.exponentParameter_ge (one_le_two.trans hInit) s.frequency_step
  have hFreq := frequencySchedule_frequency_tendsto_atTop s.exponentParameter s.order s.frequency
    s.exponentParameter_ge (one_lt_two.trans_le hInit) s.frequency_step
  have hOrder := frequencySchedule_order_tendsto_atTop s.threshold s.frequency s.order
    s.initial_order s.initial_threshold hMono hFreq s.order_maximum
  have hCorrection (j m : ℕ) (hm : m ≤ s.order (j + 1)) (t : ℝ)
      (ht : t ∈ Icc 0 (s.slab (j + 1))) (x : Vec3) :
      ‖iteratedFDeriv ℝ m (s.velocity (j + 1) t - s.velocity j t - s.oscillation (j + 1) t) x‖
        ≤ (s.frequency (j + 1))⁻¹ := by
    have h := s.correction_bound j m hm t ht
    exact (norm_iteratedFDeriv_le_spatialHolderHalfNorm h.1 le_rfl x).trans h.2
  -- the limit of the stages is a smooth odd Euler solution on `[0, T)`, with a pressure
  obtain ⟨u, p, hEuler, hOdd, hContinuous, hLimit, hJets⟩ :=
    exists_inductive_periodicEulerSolution (U := s.velocity) hT hSlab hInit
      (s.frequency_square_gap hInit) hOrder hActivation s.smooth
      (fun j t _ => s.periodic_velocity j t) s.odd s.divergence_free
      s.oscillation_vanishes s.oscillation_bound hCorrection s.projected_residual s.residual_bound
  have hAt0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  -- convergence in `C^{m,1/2}`, uniformly on `[0, S]` for `S < T`
  have hPrefix (S : ℝ) (hST : S < T) (m : ℕ) : TendstoUniformlyOn
      (fun j t => spatialHolderHalfNorm m (s.velocity j t - u t))
      (fun _ => 0) atTop (Icc 0 S) := by
    obtain ⟨S', hSS', hS'T⟩ := exists_between (max_lt hST hT)
    exact ((hJets S' ((le_max_right _ _).trans_lt hSS') hS'T m).2).mono
      (Icc_subset_Icc_right ((le_max_left _ _).trans hSS'.le))
  refine ⟨u, p, hEuler, hOdd, hEuler.contDiff_velocity_slice hAt0, hOdd 0 hAt0,
    hEuler.incompressible 0 hAt0, ?_, hContinuous, hLimit, hPrefix, ?_⟩
  · intro m
    exact (hPrefix 0 hT m).tendsto_at (x := 0) ⟨le_rfl, le_rfl⟩
  -- a maximal solution with the same datum: uniqueness on the common interval
  · intro T₁ v q hMax h0
    have hEq := hMax.1.velocity_eq_on_common_interval hEuler h0
    have hLe : T ≤ T₁ := by
      by_contra! hSmall
      apply hMax.2 T hSmall
      refine ⟨u, p, hEuler, fun t ht => ?_⟩
      exact (hEq t (by simpa only [min_eq_left hSmall.le] using ht)).symm
    exact ⟨hLe, fun _ ht => hEq _ (by simpa only [min_eq_right hLe] using ht)⟩

end InductiveEulerStages

/-- Proposition 8.2, Corollary 8.3, and Proposition 8.4 for one and
the same limit in Proposition 8.1.

Statement. There is a number `N₀` such that for every sequence of stages `s` with central waves
`w` and `λ_0 ≥ N₀` there are a time `T > 0`, a velocity `u` and a pressure `p` such that `T < S_j`
for every `j`, the activation times tend to `T`, and for this one solution: the conclusion of
Proposition 8.1 holds; the velocity is bounded on `[0, T)` and `|curl u(t, 0)| → ∞` as `t ↑ T`;
`(u, p)` has no smooth periodic continuation and the time integrals of the suprema of the
vorticity and of the gradient are infinite; and `u` and `∂ₜu` have limits with all spatial
derivatives on compact sets away from the lattice.

Use. With the stages of Theorem 7.1 this is Theorem 1.1, in the four steps of Section 8.

Proof. The witness of Theorem 1.1 for the stages is the uniform limit of the stages on
`[0, T] × ℝ³`, and so is the limit of Proposition 8.1; hence the two velocities agree on `[0, T]`,
and the properties of each transfer to the other. -/
theorem paper_section_8_of_inductiveEulerStages :
    ∃ N₀ : ℝ, ∀ (s : InductiveEulerStages) (_w : InductiveEulerCentralWaves s),
      N₀ ≤ s.frequency 0 →
      ∃ (T : ℝ) (u : Velocity) (p : Pressure),
        0 < T ∧ (∀ j, T < s.slab j) ∧ Tendsto s.activation atTop (𝓝 T) ∧
        PaperLimitAgreement s T u p ∧ PaperTerminalVelocityCurl T u ∧
        PaperTerminalTime T u p ∧ PaperTerminalOffOrigin T u := by
  -- the witness of Theorem 1.1 for the stages, and the limit of Proposition 8.1
  obtain ⟨N, hN⟩ := exists_theorem11Witness_of_inductiveEulerStages
  refine ⟨N, fun s w hLarge => ?_⟩
  obtain ⟨hInit, T, u, p, hT, hSlab, hActivation, hWitness, hLimit⟩ := hN s w hLarge
  obtain ⟨v, q, hAgreement⟩ := s.paper_proposition_8_1 hT (fun j => (hSlab j).le) hInit hActivation
  -- both are uniform limits of the stages on `[0, T] × ℝ³`, so they are equal there
  have hEq (t : ℝ) (ht : t ∈ Icc 0 T) : u t = v t := by
    funext x
    exact tendsto_nhds_unique (hLimit.tendsto_at (x := (t, x)) ⟨ht, mem_univ x⟩)
      (hAgreement.closed_velocity_limit.tendsto_at (x := (t, x)) ⟨ht, mem_univ x⟩)
  have h0 : u 0 = v 0 := hEq 0 ⟨le_rfl, hT.le⟩
  rcases hWitness with
    ⟨hu0, _, hOdd0, hDiv0, hMax, _, hOdd, hGradient, hCurl, hBound, hCentral, hOff, hOffDt⟩
  refine ⟨T, u, p, hT, hSlab, hActivation, ?_, ⟨hBound, hCentral⟩, ⟨hMax, hCurl, hGradient⟩,
    ⟨hOff, hOffDt⟩⟩
  refine ⟨hMax.1, hOdd, hu0, hOdd0, hDiv0, ?_, ?_, hLimit, ?_, ?_⟩
  · simpa only [h0] using hAgreement.initial_convergence
  · exact hAgreement.continuousToTerminal.congr fun z hz => congrFun (hEq z.1 hz.1) z.2
  · intro S hST m
    exact (hAgreement.prefix_convergence S hST m).congr (Eventually.of_forall fun j t ht => by
      change spatialHolderHalfNorm m (s.velocity j t - v t) =
        spatialHolderHalfNorm m (s.velocity j t - u t)
      rw [hEq t ⟨ht.1, ht.2.trans hST.le⟩])
  · intro T₁ U P hMax₁ hInitial
    obtain ⟨hLe, hAgree⟩ := hAgreement.maximal_agreement hMax₁ (hInitial.trans h0)
    exact ⟨hLe, fun t ht => (hAgree ht).trans (hEq t (Ico_subset_Icc_self ht)).symm⟩

end TorusEuler
