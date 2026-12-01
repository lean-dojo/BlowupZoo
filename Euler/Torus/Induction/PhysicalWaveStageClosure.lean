/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PhysicalWaveStageClosure.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalApproximation
public import Euler.Torus.Induction.TruncatedChildInductiveStage
public import Euler.Torus.Launch.FirstWaveHierarchyInput

/-!
# Closing a step: the new stage, its wave, and the base and the step of the induction

From the expansion of a step, its truncation in frequency and the estimates for both, we assemble
the new stage, its flow and the new wave. If these estimates and the numerical conditions of the
step hold, `TorusEuler.exists_inductiveEulerStep_of_actualHierarchy` gives a step of the induction
over the tip of a finite sequence of steps, with the truncated field as its new stage.
`TorusEuler.exists_inductiveEulerBase_of_actualHierarchy` gives the base in the same way, for the
first wave over the stationary shear. `Euler.Torus.Induction.LaterStageAssembly` and
`Euler.Torus.Induction.FirstStageAssembly` apply them to the selected waves.

## Motivation

A step of the construction has an approximate solution `V`, from the finite expansion over the
parent `U_{j-1}`, its truncation `U_j = S_Λ V` in frequency, and estimates for both. Do these
give the new stage with the properties (T1) to (T3) of Theorem 7.1 of the paper, the wave
between the two stages with (T4) and (7.4), and so the next element of the induction? This
module carries items 5 and 6 of the proof of Theorem 7.1 (Subsection 7.2) in the form in which
the induction runs: from the fields of the expansion and of the truncation it produces the
base (the shear, `U_1` and the first wave) and a step (`U_j` and wave `j` over the last two
stages).

## The idea

Four things are assembled.

The flow. The truncated velocity is `V + v` with the Fourier tail `v = U_j - V`, a smooth
divergence-free field that is small in `C²`. Lemma 5.10 gives a flow of `V + v` whose Jacobians
are at most `C_step λ^{1/4}`, from bounds for the field `c = (D_a X)⁻¹ (W + v ∘ X)` in the
scaled label and phase variables: for its oscillatory part through order two and for its phase
average through order one. The tail does not depend on the phase. So it leaves the oscillatory
part of `c` unchanged and adds to the phase average the pull-back of `v`, whose bound costs one
derivative of the inverse deformation.

The new stage. The Eulerian estimates of the expansion before the cutoff (the size of `V` in
`C^{P,1/2}`, its residual, the oscillation, the mean part and the upper bound for the Hessian of
its pressure), the bounds of Proposition 5.11 for the cutoff and the flow above are the
hypotheses of the arithmetic of (T2), (T3) and (7.4). With them the truncated field, its
pressure and its flow form a stage.

The wave. At the origin `∇V = ∇U_{j-1} + χ̃ a ⊗ κ + E` with `|E| ≤ λ^{-1/3}`, and the tail adds
its gradient, at most `λ_{j+1}^{-5}`. The crossing of the wave gives the next activation time,
the switch equal to one from then on, the ratio of the couplings, and the strength between
`C⁻¹ λ^{1/4}` and `C λ^{1/4} L²` for a constant `C ≥ 18 e³`, by Proposition 2.6 in the numbering
of the frozen manuscript. The bound `π ≤ ν ≤ 4π` for the first coupling comes from the finite
sequence of the earlier steps. For the first wave the same facts come from Lemma 6.1, with the
switch identically one.

The base and the step are the records that hold these stages and waves.

## Main results

* **definition** `TorusEuler.TruncatedChildStage.PulledBackProfileJetBounds`: the bounds for the
  field `c` of Lemma 5.10 for a truncation `s` of `V`, with the tail `s.velocity - V` as the
  perturbation: smoothness, the oscillatory part at most `B D^p λ^{-5/4}` through order two and
  the phase average at most `B D^p λ^{-5/2}` through order one, in the scaled variables.
* **family** `TorusEuler.TruncatedChildStage.exists_childFlow_of_profile_jet_bounds`: under these
  bounds, the bounds of the cutoff, `K ε_Λ ≤ λ_{j+1}^{-5}` and `Γ D^b λ^{-1/12} ≤ 1`, the
  truncated velocity has a flow with both Jacobians at most `Γ D^b λ^{1/4}`.
* **family** `TorusEuler.TruncatedChildStage.PulledBackProfileJetBounds.of_uncut`: bounds for the
  field `c` without the tail, with the mean bound `M`, give `PulledBackProfileJetBounds` if
  `M + max D (D² + D₁) ε ≤ B D^p λ^{-5/2}`, where `ε` bounds `K ε_Λ` and `D₁` the derivative of
  the inverse deformation.
* **definition** `TorusEuler.PhysicalWaveApproximationBounds`: the Eulerian estimates of the
  expansion over a stage before the cutoff, at the frequencies of the schedule.
* **family** `TorusEuler.exists_inductiveEulerChild_of_physicalCutoff`: for every stage of index
  `n`, every truncation of `V` at `λ_{n+1}^5` with the bounds of the cutoff, the Eulerian
  estimates, a flow with Jacobians at most `C_step λ_{n+1}^{1/4}` and the numerical conditions
  of the step, there is a stage of index `n + 1` with the velocity and the pressure of the
  truncation, and (7.4) holds for the oscillation.
* **family** `TorusEuler.InductiveEulerWave.growingCrossingStrength`: for a crossing with the
  peak `λ^{-3/4}` and the scheduled ratios, `λ_0 ≥ e⁴` and `C ≥ 18 e³`, the strength at the
  crossing satisfies the bounds of (7.3).
* **family** `TorusEuler.exists_inductiveEulerStep_of_actualHierarchy`: over the tip of every
  finite sequence of steps, a selected later wave, its expansion, a truncation with the bounds
  of the cutoff, the Eulerian estimates, the bounds for `c`, the vanishing and the support of
  the oscillation and the splitting of `∇V` at the origin give a step of the induction.
* **family** `TorusEuler.exists_inductiveEulerBase_of_actualHierarchy`: the same data for the
  first wave over the stationary shear give the base of the induction.

## Relations

The arithmetic is that of `Euler.Torus.Induction.ChildEstimates` and of
`TorusEuler.TruncatedChildStage.scheduled_increment` and
`TorusEuler.TruncatedChildStage.scheduled_T2_T3` (`Euler.Torus.Induction.TruncatedChildStage`).
The flow lemma is `TorusEuler.ChildFlow.exists_childFlow_of_profile_jet_bounds`
(`Euler.Torus.Hierarchy.ChildFlow`). The stage is built by
`TorusEuler.InductiveEulerStage.ofTruncatedChildStage`
(`Euler.Torus.Induction.TruncatedChildInductiveStage`). The first wave at the origin is
`TorusEuler.FirstWaveOrigin.child_T4_center` (`Euler.Torus.Launch.FirstWaveHierarchyInput`).
The bound for the first coupling is `TorusEuler.InductiveEulerPrefix.later_wave_exit_coupling`
and the step record is completed by `TorusEuler.InductiveEulerStep.ofLaterWaveSelection`
(`Euler.Torus.Induction.StageConstruction`).

`Euler.Torus.Induction.FirstStageAssembly` and `Euler.Torus.Induction.LaterStageAssembly` apply
the last two theorems to the selected waves. `Euler.Torus.Induction.ScheduledPhysicalStage`
collects their hypotheses in one record, `Euler.Torus.Induction.StageProfileFlowBounds` proves
the bounds for `c` with `of_uncut`, `Euler.Torus.Induction.CutoffBudget` uses the existence of
the truncation, and `Euler.Torus.Paper.FlowBounds` uses the lemmas on the pulled-back field
for Lemma 5.10.

## What stays open

All estimates are hypotheses here: the Eulerian estimates of the expansion, the bounds of the
cutoff, the bounds for `c`, the splitting of `∇V` at the origin, and the numerical conditions
such as `C_step ≤ λ^{1/32}`. The modules of this folder that estimate a stage prove them, and
`Euler.Torus.Induction.UniformStageEstimates` shows that they hold together at every step of
one schedule.
-/

@[expose] public section

open Set UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace TorusEuler

open MovingWaveVector (PhysicalAmplification frame entry)
open LocalizedAmplitude (CenterWaveOn)
open HierarchyTwistedProfile

noncomputable section

namespace HierarchyTwistedProfile.PhysicalApproximationProperties

/-- Truncate the same Eulerian velocity and residual produced by the finite hierarchy. -/
theorem nonempty_cutoffStage {T : ℝ} {k : Vec3} {U : Velocity} {X : ℝ → Velocity} {q : Pressure}
    {hT : 0 < T} {d : ParentGeometry hT U X k} {P : ℕ}
    {b : PhysicalApproximationData d q P} (h : PhysicalApproximationProperties b)
    {ψ : Vec3 → ℝ} (hEven : Function.Even ψ) (Λ : ℝ) :
    Nonempty (TruncatedChildStage T Λ ψ b.velocity b.residual) :=
  nonempty_truncatedChildStage hT (b.potential h) h.velocity_smooth h.residual_smooth
    (fun t ht => (h.periodic t ht).1) (fun t ht => (h.periodic t ht).2.2.1)
    (fun t ht => (h.reflection t ht).1) h.divergence_free h.momentum_of_potential hEven

end HierarchyTwistedProfile.PhysicalApproximationProperties

/-- A flow of a velocity `u` on `[0, T]` with both Jacobians at most `C` is also such a flow of
every velocity that equals `u` at each time of `[0, T]`. -/
theorem ChildFlow.DeformationOn.congr_velocity {u v : Velocity} {Y : ℝ → Velocity} {T C : ℝ}
    (hY : ChildFlow.DeformationOn u Y T C)
    (hEq : ∀ t ∈ Icc 0 T, u t = v t) :
    ChildFlow.DeformationOn v Y T C := by
  refine ⟨⟨hY.flow.initial, ?_⟩, hY.lattice, hY.bounds⟩
  intro s hs x t ht
  rw [← hEq t ht]
  exact hY.flow.trajectory s hs x t ht

namespace TruncatedChildStage

open ChildFlow

/-- Smoothness and the scaled oscillatory and mean jet bounds of the
corrected profile pulled back by the parent flow. For a truncation `s` of an approximate
velocity `V`, a flow `X` of the parent and a profile `W` of time, label and phase, the record
is about the field `c = (D_a X)⁻¹ (W + v ∘ X)` of the proof of Lemma 5.10, where the
perturbation `v` is the Fourier tail `s.velocity - V`. It says that `c` is smooth on
`[0, T] × ℝ³ × ℝ`, and that at each time of `[0, T]`, in the label and phase variables scaled by
`ell` and `h`, the oscillatory part of `c` has all derivatives through order two at most
`B * D ^ p * freq ^ (-5/4)` and the phase average of `c` has all derivatives through order one at
most `B * D ^ p * freq ^ (-5/2)`. These are the hypotheses under which the flow lemma gives the
bound for the Jacobians of the flow of the truncated velocity, which is part of (T2). -/
structure PulledBackProfileJetBounds
    {T Λ : ℝ} {ψ : Vec3 → ℝ} {V RV : Velocity}
    (s : TruncatedChildStage T Λ ψ V RV) (X : ℝ → Velocity) (W : ℝ → Vec3 → ℝ → Vec3)
    (freq ell h B D : ℝ) (p : ℕ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry (pullbackField X W (fun t => s.velocity t - V t)))
    (Icc 0 T ×ˢ (univ : Set PhaseState))
  oscillation : ∀ t ∈ Icc 0 T,
    PhaseJetBound 2 (B * D ^ p * freq ^ (-5 / 4 : ℝ))
      (scaledPhaseProfile ell h
        (fun x => phaseOscillation (fun r => pullbackField X W (fun t => s.velocity t - V t) t (x, r))))
  mean : ∀ t ∈ Icc 0 T,
    PhaseJetBound 1 (B * D ^ p * freq ^ (-5 / 2 : ℝ))
      (scaledPhaseProfile ell h
        (fun x _ => phaseMean (fun r => pullbackField X W (fun t => s.velocity t - V t) t (x, r))))

/-- The deformation estimate for the actual cutoff velocity, using its cutoff
tail in the pulled-back profiles. Let `U` be a parent on `[0, T]`, `0 < T ≤ 1`, smooth of class
`C²`, periodic and divergence free, with a flow `X` whose Jacobians are at most `D ≥ 1`. Let
`V = U + W♮` be smooth and divergence free, for a profile `W` that is smooth, of period one in
the phase, invariant under the lattice shifts of label and phase, and of total divergence
zero. Let `s` be a truncation of `V` with the bounds of the cutoff at a depth `P ≥ 2`, with
`K` times its truncation error at most `next ^ (-5)` and `1 ≤ freq ≤ next`. Assume
`ell⁻¹ ≤ D ^ a`, `h = freq ^ (-1/2)`, `‖k‖ ≤ D * freq`, `max a 1 + (max a 1 + p) + 1 ≤ b`,
`1 + 40 * B ≤ Γ`, `Γ * D ^ b * freq ^ (-1/12) ≤ 1` and the bounds `hJets` for the pulled-back
field with the tail of `s`. Then the truncated velocity has a flow `Y` on `[0, T]` whose two
Jacobians are at most `Γ * D ^ b * freq ^ (1/4)`.

This is Lemma 5.10 applied to `v = U_j - V`, as in item 5 of the proof of Theorem 7.1; it gives
the bound for the deformation of the new stage. The proof checks that the tail is periodic,
differentiable and divergence free, applies `ChildFlow.exists_childFlow_of_profile_jet_bounds`,
and notes that `U + W♮ + v` is the truncated velocity. -/
theorem exists_childFlow_of_profile_jet_bounds
    {U V RV : Velocity} {X : ℝ → Velocity} {W : ℝ → Vec3 → ℝ → Vec3}
    {T Λ D freq next ell h B Γ C K : ℝ} {a p b P : ℕ} {k : Vec3} {ψ : Vec3 → ℝ}
    (s : TruncatedChildStage T Λ ψ V RV) (approximatePressure : ℝ → EndpointSmoothPotential)
    (hCutoff : s.CutoffBounds approximatePressure P C K)
    (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hDiv : ∀ t ∈ Icc 0 T, ∀ x, divergence (V t) x = 0)
    (hP : 2 ≤ P) (hNext : freq ≤ next)
    (hErr : ∀ t ∈ Icc 0 T, K * s.truncationError P t ≤ next ^ (-5 : ℝ))
    (hVeq : ∀ t ∈ Icc 0 T, ∀ x,
      V t x = U t x + transportedProfile (fun r => X r 0) k W t x)
    (hT : 0 < T) (hT₁ : T ≤ 1)
    (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t))
    (hUdiv : ∀ t ∈ Icc 0 T, ∀ x, divergence (U t) x = 0)
    (hX₂ : ∀ t ∈ Icc 0 T, ∀ x, ContDiffAt ℝ 2 (X 0 t) x)
    (hParent : ∀ t ∈ Icc 0 T, ∀ x : Vec3,
      ‖fderiv ℝ (X 0 t) x‖ ≤ D ∧ ‖fderiv ℝ (X t 0) x‖ ≤ D)
    (hD : 1 ≤ D) (hfreq : 1 ≤ freq) (hell : 0 < ell) (hB : 0 ≤ B)
    (hellSize : ell⁻¹ ≤ D ^ a) (hh : h = freq ^ (-1 / 2 : ℝ))
    (hk : ‖k‖ ≤ D * freq)
    (hb : max a 1 + (max a 1 + p) + 1 ≤ b) (hΓ : 1 + 40 * B ≤ Γ)
    (hsmall : Γ * D ^ b * freq ^ (-1 / 12 : ℝ) ≤ 1)
    (hW : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (Function.uncurry (W t)))
    (hWp : ∀ t ∈ Icc 0 T, ∀ x, Function.Periodic (W t x) 1)
    (hWskew : ∀ t ∈ Icc 0 T, ∀ (n : Fin 3 → ℤ) x r,
      W t (x + latticeVector n) (r + ⟪k, latticeVector n⟫_ℝ) = W t x r)
    (hWdiv : ∀ t ∈ Icc 0 T, ∀ x r,
      divergence (fun y => W t (X t 0 y) r) (X 0 t x) +
        ⟪(fderiv ℝ (X t 0) (X 0 t x)).adjoint k, deriv (W t x) r⟫_ℝ = 0)
    (hJets : PulledBackProfileJetBounds s X W freq ell h B D p) :
    ∃ Y : ℝ → Velocity, DeformationOn s.velocity Y T (Γ * D ^ b * freq ^ (1 / 4 : ℝ)) := by
  let v : Velocity := fun t => s.velocity t - V t
  obtain ⟨_, hTail⟩ := s.cutoffTail_for_childFlow approximatePressure hCutoff hV hDiv hP hfreq hNext hErr
  have hvper (t : ℝ) (ht : t ∈ Icc 0 T) : SpatiallyPeriodic (v t) :=
    (hTail t ht).1
  have hvdiv (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) :
      DifferentiableAt ℝ (v t) x ∧ divergence (v t) x = 0 :=
    ⟨((hTail t ht).2.2.1.1.differentiable (by norm_num)) x, (hTail t ht).2.1 x⟩
  obtain ⟨Y, hY⟩ := ChildFlow.exists_childFlow_of_profile_jet_bounds (v := v)
    hT hT₁ hX hU hper hUdiv hX₂ hParent hD hfreq hell hB hellSize hh hk hb hΓ hsmall
    hJets.smooth hW hWp hWskew hWdiv hvper hvdiv hJets.oscillation hJets.mean
  refine ⟨Y, hY.congr_velocity (fun t ht => funext fun x => ?_)⟩
  change U t x + transportedProfile (fun r => X r 0) k W t x +
    (s.velocity t x - V t x) = s.velocity t x
  rw [← hVeq t ht x]
  abel

end TruncatedChildStage

namespace ChildFlow

/-- The perturbation pulled back by the actual parent flow is jointly smooth. -/
theorem contDiffOn_pullbackField_of_parent
    {T : ℝ} {U v : Velocity} {X : ℝ → Velocity} {W : ℝ → Vec3 → ℝ → Vec3}
    (hT : 0 < T) (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t))
    (hW : ContDiffOn ℝ ∞ (Function.uncurry fun t => Function.uncurry (W t))
      (Icc 0 T ×ˢ (univ : Set PhaseState)))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (Icc 0 T ×ˢ (univ : Set Vec3))) :
    ContDiffOn ℝ ∞ (Function.uncurry (pullbackField X W v))
      (Icc 0 T ×ˢ (univ : Set PhaseState)) := by
  let sliceLabel (z : ℝ × PhaseState) : ℝ × Vec3 := (z.1, z.2.1)
  have hLabel : ContDiff ℝ ∞ sliceLabel :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hMapsLabel : MapsTo sliceLabel (Icc 0 T ×ˢ (univ : Set PhaseState))
      (Icc 0 T ×ˢ (univ : Set Vec3)) := fun z hz => ⟨hz.1, mem_univ _⟩
  have hF := (hX.contDiffOn_forwardLabelFlow hT hU hper).comp hLabel.contDiffOn hMapsLabel
  have hG := (hX.contDiffOn_inverseLabelDerivative hT hU hper).comp hLabel.contDiffOn hMapsLabel
  have hTail := hv.comp (contDiffOn_fst.prodMk hF) (fun z hz => ⟨hz.1, mem_univ _⟩)
  exact hG.clm_apply (hW.add hTail)

/-- The cutoff tail shifts the phase mean by its label-dependent pullback. -/
theorem phaseMean_pullbackField_eq_add
    {X : ℝ → Velocity} {W : ℝ → Vec3 → ℝ → Vec3} {v : Velocity} {t : ℝ} {x : Vec3}
    (hW : Continuous (W t x)) :
    phaseMean (fun r => pullbackField X W v t (x, r)) =
      phaseMean (fun r => pullbackField X W 0 t (x, r)) +
        (fderiv ℝ (X t 0) (X 0 t x)) (v t (X 0 t x)) := by
  let G := fderiv ℝ (X t 0) (X 0 t x)
  have heq : (fun r => pullbackField X W v t (x, r)) =
      fun r => G (W t x r) + G (v t (X 0 t x)) :=
    funext fun r => map_add G _ _
  have hf : Continuous (fun r => G (W t x r)) := (ContinuousLinearMap.continuous G).comp hW
  have hc : Continuous (fun _ : ℝ => G (v t (X 0 t x))) := continuous_const
  rw [heq, phaseMean_add hf hc, phaseMean_const]
  simp [pullbackField, G]

/-- The phase-independent cutoff tail contributes no oscillatory term. -/
theorem phaseOscillation_pullbackField_eq_uncut
    {X : ℝ → Velocity} {W : ℝ → Vec3 → ℝ → Vec3} {v : Velocity} {t : ℝ} {x : Vec3}
    (hW : Continuous (W t x)) :
    phaseOscillation (fun r => pullbackField X W v t (x, r)) =
      phaseOscillation (fun r => pullbackField X W 0 t (x, r)) := by
  funext r
  unfold phaseOscillation
  rw [phaseMean_pullbackField_eq_add hW]
  have heq : pullbackField X W v t (x, r) = pullbackField X W 0 t (x, r) +
      (fderiv ℝ (X t 0) (X 0 t x)) (v t (X 0 t x)) := by
    simp only [pullbackField, map_add, Pi.zero_apply, add_zero]
  simp only [heq]
  abel

end ChildFlow

open ContinuousLinearMap Set
open scoped ContDiff

namespace ChildFlow

/-- A phase-independent perturbation costs at most one derivative of the inverse
deformation and one derivative of the forward map. -/
theorem scaledPerturbation_phaseJetBound_one
    {A v : Vec3 → Vec3} {G : Vec3 → Vec3 →L[ℝ] Vec3}
    {ell h A₁ G₀ G₁ ε : ℝ}
    (hell : |ell| ≤ 1) (hA : Differentiable ℝ A) (hG : Differentiable ℝ G)
    (hA₁ : ∀ a, ‖fderiv ℝ A a‖ ≤ A₁) (hG₀ : ∀ a, ‖G a‖ ≤ G₀)
    (hG₁ : ∀ a, ‖fderiv ℝ G a‖ ≤ G₁)
    (hdv : Differentiable ℝ v) (hv₀ : ∀ a, ‖v a‖ ≤ ε) (hv₁ : ∀ a, ‖fderiv ℝ v a‖ ≤ ε) :
    PhaseJetBound 1 (max G₀ (G₀ * A₁ + G₁) * ε)
      (scaledPhaseProfile ell h (fun a _ => G a (v (A a)))) := by
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans (hv₀ 0)
  have hA₁₀ : 0 ≤ A₁ := (norm_nonneg _).trans (hA₁ 0)
  have hG₀₀ : 0 ≤ G₀ := (norm_nonneg _).trans (hG₀ 0)
  let F (a : Vec3) := G a (v (A a))
  let L := ell • ContinuousLinearMap.fst ℝ Vec3 ℝ
  have hProfile : scaledPhaseProfile ell h (fun a _ => G a (v (A a))) = F ∘ L := rfl
  have hL : ‖L‖ ≤ 1 := by
    change ‖ell • ContinuousLinearMap.fst ℝ Vec3 ℝ‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg ell) (ContinuousLinearMap.norm_fst_le _ _ _)).trans hell
  have hF₀ (a : Vec3) : ‖F a‖ ≤ G₀ * ε :=
    ((G a).le_opNorm _).trans (mul_le_mul (hG₀ a) (hv₀ _) (norm_nonneg _) hG₀₀)
  have hDeriv (a : Vec3) : HasFDerivAt F
      ((G a).comp ((fderiv ℝ v (A a)).comp (fderiv ℝ A a)) +
        (fderiv ℝ G a).flip (v (A a))) a :=
    (hG a).hasFDerivAt.clm_apply ((hdv (A a)).hasFDerivAt.comp a (hA a).hasFDerivAt)
  have hF₁ (a : Vec3) : ‖fderiv ℝ F a‖ ≤ (G₀ * A₁ + G₁) * ε := by
    rw [(hDeriv a).fderiv]
    refine (norm_add_le _ _).trans ?_
    have hComp : ‖(G a).comp ((fderiv ℝ v (A a)).comp (fderiv ℝ A a))‖ ≤
        G₀ * (ε * A₁) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hG₀ a) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hv₁ _) (hA₁ a) (norm_nonneg _) hε₀)) (norm_nonneg _) hG₀₀)
    have hFlip : ‖(fderiv ℝ G a).flip (v (A a))‖ ≤ G₁ * ε := by
      exact ((by simpa only [ContinuousLinearMap.opNorm_flip] using
        (fderiv ℝ G a).flip.le_opNorm (v (A a))) :
        ‖(fderiv ℝ G a).flip (v (A a))‖ ≤ ‖fderiv ℝ G a‖ * ‖v (A a)‖).trans
          (mul_le_mul (hG₁ a) (hv₀ _) (norm_nonneg _) ((norm_nonneg (fderiv ℝ G a)).trans (hG₁ a)))
    calc
      _ ≤ G₀ * (ε * A₁) + G₁ * ε := add_le_add hComp hFlip
      _ = _ := by ring
  rw [hProfile]
  intro j hj z
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    exact (hF₀ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε₀)
  · rw [norm_iteratedFDeriv_one, ((hDeriv (L z)).comp z L.hasFDerivAt).fderiv,
      ← (hDeriv (L z)).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hL).trans
        ((hF₁ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε₀)))

/-- The phase-independent tail costs at most one derivative of the inverse
deformation and one derivative of the forward map. -/
theorem scaledCutoffTail_phaseJetBound_one
    {A v : Vec3 → Vec3} {G : Vec3 → Vec3 →L[ℝ] Vec3}
    {ell h A₁ G₀ G₁ ε : ℝ}
    (hell : |ell| ≤ 1) (hA : Differentiable ℝ A) (hG : Differentiable ℝ G)
    (hA₁ : ∀ a, ‖fderiv ℝ A a‖ ≤ A₁) (hG₀ : ∀ a, ‖G a‖ ≤ G₀)
    (hG₁ : ∀ a, ‖fderiv ℝ G a‖ ≤ G₁)
    (hv : SpatialHolderHalf 2 v) (hε : spatialHolderHalfNorm 2 v ≤ ε) :
    PhaseJetBound 1 (max G₀ (G₀ * A₁ + G₁) * ε)
      (scaledPhaseProfile ell h (fun a _ => G a (v (A a)))) := by
  refine scaledPerturbation_phaseJetBound_one hell hA hG hA₁ hG₀ hG₁
    (hv.1.differentiable (by norm_num)) ?_ ?_
  · intro a
    simpa only [norm_iteratedFDeriv_zero] using
      (norm_iteratedFDeriv_le_spatialHolderHalfNorm hv (by decide : 0 ≤ 2) a).trans hε
  · intro a
    simpa only [norm_iteratedFDeriv_one] using
      (norm_iteratedFDeriv_le_spatialHolderHalfNorm hv (by decide : 1 ≤ 2) a).trans hε

end ChildFlow

namespace TruncatedChildStage

open Set ChildFlow
open scoped ContDiff

/-- Add two first-order bounds for differentiable profiles. -/
theorem phaseJetBound_one_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Vec3} {C D : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hF : PhaseJetBound 1 C f) (hG : PhaseJetBound 1 D g) :
    PhaseJetBound 1 (C + D) (f + g) := by
  intro j hj x
  interval_cases j
  · simp only [norm_iteratedFDeriv_zero, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add
      (by simpa only [norm_iteratedFDeriv_zero] using hF 0 (by decide) x)
      (by simpa only [norm_iteratedFDeriv_zero] using hG 0 (by decide) x))
  · rw [norm_iteratedFDeriv_one, fderiv_add (hf x) (hg x)]
    exact (norm_add_le _ _).trans (add_le_add
      (by simpa only [norm_iteratedFDeriv_one] using hF 1 le_rfl x)
      (by simpa only [norm_iteratedFDeriv_one] using hG 1 le_rfl x))

/-- Build the corrected pulled-back jet estimates from the uncut hierarchy.
The cutoff tail enters only the mean and its cost is controlled by the
first derivative of the inverse deformation along the parent flow. Let `s` be a truncation of
`V` with the bounds of the cutoff at a depth `P ≥ 2`, over a smooth periodic parent `U` on
`[0, T]` with flow `X`, and let `W` be a smooth profile. Assume `|ell| ≤ 1`; the Jacobians of the
flow are at most `D`; the derivative in the label of the inverse deformation along the flow is
at most `D₁`; `K` times the truncation error is at most `ε`; and the field `c` formed without
the tail has its oscillatory part at most `B * D ^ p * freq ^ (-5/4)` through order two and its
phase average at most `M` through order one, in the scaled variables. If
`M + max D (D * D + D₁) * ε ≤ B * D ^ p * freq ^ (-5/2)`, then `PulledBackProfileJetBounds` holds
for `s`, that is, for the field `c` formed with the tail.

The flow lemma is applied to the truncated velocity, so its hypotheses must hold with the tail;
the estimates of the expansion give them without it, and this statement bridges the two. In
the proof the tail does not depend on the phase, so it leaves the oscillatory part unchanged
and adds to the phase average the field `(D_a X)⁻¹ (v ∘ X)`, bounded through order one by
`scaledCutoffTail_phaseJetBound_one`. -/
theorem PulledBackProfileJetBounds.of_uncut
    {T Λ freq ell h B D D₁ M ε C K : ℝ} {p P : ℕ}
    {ψ : Vec3 → ℝ} {U V RV : Velocity} {X : ℝ → Velocity}
    {W : ℝ → Vec3 → ℝ → Vec3}
    (s : TruncatedChildStage T Λ ψ V RV)
    {approximatePressure : ℝ → EndpointSmoothPotential}
    (hCutoff : s.CutoffBounds approximatePressure P C K) (hP : 2 ≤ P)
    (hT : 0 < T) (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t))
    (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hW : ContDiffOn ℝ ∞ (Function.uncurry fun t => Function.uncurry (W t))
      (Icc 0 T ×ˢ (univ : Set PhaseState)))
    (hell : |ell| ≤ 1)
    (hParent : ∀ t ∈ Icc 0 T, ∀ x : Vec3,
      ‖fderiv ℝ (X 0 t) x‖ ≤ D ∧ ‖fderiv ℝ (X t 0) x‖ ≤ D)
    (hD₁ : ∀ t ∈ Icc 0 T, ∀ a : Vec3,
      ‖fderiv ℝ (fun x => fderiv ℝ (X t 0) (X 0 t x)) a‖ ≤ D₁)
    (hSize : ∀ t ∈ Icc 0 T, K * s.truncationError P t ≤ ε)
    (hosc : ∀ t ∈ Icc 0 T, PhaseJetBound 2 (B * D ^ p * freq ^ (-5 / 4 : ℝ))
      (scaledPhaseProfile ell h (fun x => phaseOscillation
        (fun r => pullbackField X W 0 t (x, r)))))
    (hmean : ∀ t ∈ Icc 0 T, PhaseJetBound 1 M
      (scaledPhaseProfile ell h (fun x _ => phaseMean (fun r => pullbackField X W 0 t (x, r)))))
    (hBudget : M + max D (D * D + D₁) * ε ≤ B * D ^ p * freq ^ (-5 / 2 : ℝ)) :
    PulledBackProfileJetBounds s X W freq ell h B D p := by
  -- the tail `v` of the truncation is smooth, and so is the pulled-back field formed with it
  let v : Velocity := fun t => s.velocity t - V t
  have hs : ContDiffOn ℝ ∞ (Function.uncurry s.velocity) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    s.smooth_velocity
  have hv : ContDiffOn ℝ ∞ (Function.uncurry v) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    hs.sub hV
  have hUncut := contDiffOn_pullbackField_of_parent hT hX hU hper hW
    (v := (0 : Velocity)) contDiffOn_const
  have hWphase (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) : Continuous (W t x) :=
    ((contDiff_spatialSlice hW ht).comp (contDiff_const.prodMk contDiff_id)).continuous
  refine ⟨contDiffOn_pullbackField_of_parent hT hX hU hper hW hv, ?_, ?_⟩
  -- the oscillatory part is that of the field without the tail
  · intro t ht
    have eqOsc : (fun x => phaseOscillation (fun r => pullbackField X W v t (x, r))) =
        fun x => phaseOscillation (fun r => pullbackField X W 0 t (x, r)) :=
      funext fun x => phaseOscillation_pullbackField_eq_uncut (hWphase t ht x)
    change PhaseJetBound 2 _ (scaledPhaseProfile ell h (fun x =>
      phaseOscillation (fun r => pullbackField X W v t (x, r))))
    rw [eqOsc]
    exact hosc t ht
  -- the phase average is that of the field without the tail plus the pull-back of the tail
  · intro t ht
    let A := X 0 t
    let G (x : Vec3) := fderiv ℝ (X t 0) (X 0 t x)
    let f (x : Vec3) (r : ℝ) := pullbackField X W 0 t (x, r)
    let mean : PhaseState → Vec3 := scaledPhaseProfile ell h (fun x _ => phaseMean (f x))
    let tail : PhaseState → Vec3 := scaledPhaseProfile ell h (fun x _ => G x (v t (A x)))
    let L : PhaseState →L[ℝ] Vec3 := ell • ContinuousLinearMap.fst ℝ Vec3 ℝ
    have hA : ContDiff ℝ ∞ A :=
      contDiff_spatialSlice (hX.contDiffOn_forwardLabelFlow hT hU hper) ht
    have hGjoint : ContDiffOn ℝ ∞ (Function.uncurry
        (fun t x => fderiv ℝ (X t 0) (X 0 t x))) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
      hX.contDiffOn_inverseLabelDerivative hT hU hper
    have hG : ContDiff ℝ ∞ G := contDiff_spatialSlice hGjoint ht
    have hf : ContDiff ℝ ∞ (Function.uncurry f) := contDiff_spatialSlice hUncut ht
    have hfMean : ContDiff ℝ ∞ (fun x => phaseMean (f x)) :=
      contDiffOn_univ.mp (contDiffOn_phaseMean (f := f) convex_univ uniqueDiffOn_univ hf.contDiffOn)
    have hMeanDiff : Differentiable ℝ mean :=
      (hfMean.comp L.contDiff).differentiable (by simp)
    have hTailSmooth : ContDiff ℝ ∞ tail :=
      (hG.clm_apply ((contDiff_spatialSlice hv ht).comp hA)).comp L.contDiff
    have hTailDiff := hTailSmooth.differentiable (by simp)
    -- the pull-back of the tail is bounded through order one by its `C^{2,1/2}` norm
    have hTailJet : PhaseJetBound 1 (max D (D * D + D₁) * ε) tail :=
      scaledCutoffTail_phaseJetBound_one hell (hA.differentiable (by simp))
        (hG.differentiable (by simp)) (fun x => (hParent t ht x).1)
        (fun x => (hParent t ht (A x)).2) (hD₁ t ht)
        (hCutoff.all_tails 2 hP t ht).1 ((hCutoff.tail_two t ht).trans (hSize t ht))
    have eqMean : scaledPhaseProfile ell h (fun x _ => phaseMean
        (fun r => pullbackField X W v t (x, r))) = mean + tail := by
      funext z
      exact phaseMean_pullbackField_eq_add (hWphase t ht (L z))
    change PhaseJetBound 1 _ (scaledPhaseProfile ell h (fun x _ =>
      phaseMean (fun r => pullbackField X W v t (x, r))))
    rw [eqMean]
    intro j hj z
    exact (phaseJetBound_one_add hMeanDiff hTailDiff (hmean t ht) hTailJet j hj z).trans hBudget

end TruncatedChildStage

namespace InductiveEulerWave

/-- The splitting of the gradient at the origin for the truncated velocity of a later step, on
the active interval of the wave: if `child = V + tail`, the gradient of `V` at the origin is the
gradient of the parent plus the switch times `amplitude ⊗ waveVector` of the crossing plus an
error at most `scale ^ (-1/3)`, and the tail has `C^{2,1/2}` norm at most the fifth inverse power
of the next frequency, then the child has the same splitting with the error increased by the
gradient of the tail, and the new error is at most `scale ^ (-1/4)`. It is the first conclusion
of `frequencySchedule_child_T4_center`, for a frequency `scale = μ ^ frequencyExponent b q`. -/
theorem growingCutoffCenter
    {I : Set ℝ} {t₀ μ T scale Ustar ratio half : ℝ}
    {w : PhysicalAmplification I t₀} {b q qNext : ℕ}
    {parent V child tail : Velocity} {E : ℝ → Vec3 →L[ℝ] Vec3}
    (d : w.GrowingCrossing T scale Ustar ratio)
    (hScale : scale = μ ^ frequencyExponent b q)
    (hμ : 2 ≤ μ) (hb : 1 ≤ b) (hhalf : d.crossing - t₀ ≤ half)
    (hChild : ∀ r ∈ w.activeSlab T, child r = V r + tail r)
    (hV : ∀ r ∈ w.activeSlab T, DifferentiableAt ℝ (V r) 0)
    (hTail : ∀ r ∈ w.activeSlab T, SpatialHolderHalf 2 (tail r) ∧
      spatialHolderHalfNorm 2 (tail r) ≤ (scale ^ frequencyExponent b qNext) ^ (-5 : ℝ))
    (hPre : ∀ r ∈ w.activeSlab T,
      fderiv ℝ (V r) 0 = fderiv ℝ (parent r) 0 +
        waveSwitch t₀ w.rate r • InnerProductSpace.rankOne ℝ (d.amplitude r) (d.waveVector r) + E r ∧
      ‖E r‖ ≤ scale ^ (-1 / 3 : ℝ)) :
    ∀ r ∈ w.activeSlab T,
      fderiv ℝ (child r) 0 = fderiv ℝ (parent r) 0 +
        waveSwitch t₀ w.rate r • InnerProductSpace.rankOne ℝ (d.amplitude r) (d.waveVector r) +
        (E r + fderiv ℝ (tail r) 0) ∧
      ‖E r + fderiv ℝ (tail r) 0‖ ≤ scale ^ (-1 / 4 : ℝ) := by
  subst scale
  exact (frequencySchedule_child_T4_center d hμ hb hhalf hChild hV hTail hPre).1

/-- The actual cutoff correction adds its spatial first jet to the central error
of the approximate velocity. The normalized crossing fixes the cutoff and ratio
of this same wave. -/
def ofGrowingCrossingCutoff
    {P : InductiveEulerParameters} {n depth : ℕ} {tOld t window Λ C K : ℝ}
    {ψ : Vec3 → ℝ} {V RV osc : Velocity} {rawError : ℝ → Vec3 →L[ℝ] Vec3}
    {w : PhysicalAmplification (Icc t (P.slab (n + 1) t)) t}
    (parent : InductiveEulerStage P n tOld) (child : InductiveEulerStage P (n + 1) t)
    (s : TruncatedChildStage (P.slab (n + 1) t) Λ ψ V RV)
    (hChild : child.velocity = s.velocity)
    (d : w.GrowingCrossing window (P.frequency (n + 1))
      (P.frequency (n + 1) ^ (-3 / 4 : ℝ))
      (couplingRatioOfGain (4 * Real.log (P.frequency (n + 3)))))
    (hμ : 2 ≤ P.frequency n) (ht : 0 ≤ t)
    (hSlab : w.clock window = P.slab (n + 1) t)
    (hHalf : d.crossing - t ≤ inductionHalfLength P.frequency n)
    (hGradient : EqOn w.gradient (fun r => fderiv ℝ (parent.velocity r) 0)
      (Icc t (P.slab (n + 1) t)))
    (hCenter : CenterWaveOn (fun r => fderiv ℝ (parent.velocity r) 0) d.waveVector d.amplitude t
      (P.slab (n + 1) t) (P.frequency n ^ 9))
    (hOsc : ∀ r ∈ Icc 0 (P.slab (n + 1) t), ∀ x, ‖osc r x‖ ≤ (P.frequency (n + 1))⁻¹)
    (hCorrection : ∀ m ≤ P.order (n + 1), ∀ r ∈ Icc 0 (P.slab (n + 1) t),
      let v := s.velocity r - parent.velocity r - osc r
      SpatialHolderHalf m v ∧ spatialHolderHalfNorm m v ≤ (P.frequency (n + 1))⁻¹)
    (hVanish : 2 ≤ n + 1 → ∀ r ∈ Icc 0 t, osc r = 0)
    (hSupport : ∀ r ∈ Icc 0 (P.slab (n + 1) t), ∀ x, osc r x ≠ 0 →
      ∃ z : Fin 3 → ℤ, dist (latticeVector z) x ≤ (P.frequency n)⁻¹)
    (approximatePressure : ℝ → EndpointSmoothPotential)
    (hCut : s.CutoffBounds approximatePressure depth C K) (hDepth : 2 ≤ depth)
    (hTail : ∀ r ∈ Icc 0 (P.slab (n + 1) t),
      K * s.truncationError depth r ≤ P.frequency (n + 2) ^ (-5 : ℝ))
    (hVSmooth : ContDiffOn ℝ ∞ (Function.uncurry V)
      (Icc 0 (P.slab (n + 1) t) ×ˢ (univ : Set Vec3)))
    (hApprox : ∀ r ∈ Icc t (P.slab (n + 1) t),
      fderiv ℝ (V r) 0 = fderiv ℝ (parent.velocity r) 0 +
        waveSwitch t w.rate r • InnerProductSpace.rankOne ℝ (d.amplitude r) (d.waveVector r) +
        rawError r ∧ ‖rawError r‖ ≤ P.frequency (n + 1) ^ (-1 / 3 : ℝ))
    (hStrength :
      P.strengthConstant⁻¹ * P.frequency (n + 1) ^ (1 / 4 : ℝ) ≤
        ‖d.waveVector d.crossing‖ * ‖d.amplitude d.crossing‖ ∧
      ‖d.waveVector d.crossing‖ * ‖d.amplitude d.crossing‖ ≤
        P.strengthConstant * P.frequency (n + 1) ^ (1 / 4 : ℝ) *
          (4 * Real.log (P.frequency (n + 3))) ^ 2)
    (hCoupling : Real.pi ≤ w.physicalNu d.waveVector d.amplitude d.crossing ∧
      w.physicalNu d.waveVector d.amplitude d.crossing ≤ 4 * Real.pi) :
    InductiveEulerWave P n parent child d.crossing := by
  let tail : Velocity := fun r => s.velocity r - V r
  have hActive : w.activeSlab window = Icc t (P.slab (n + 1) t) := by
    unfold PhysicalAmplification.activeSlab
    rw [hSlab]
  have hFull {r : ℝ} (hr : r ∈ w.activeSlab window) : r ∈ Icc 0 (P.slab (n + 1) t) := by
    rw [hActive] at hr
    exact ⟨ht.trans hr.1, hr.2⟩
  have hVSlice (r : ℝ) (hr : r ∈ w.activeSlab window) : DifferentiableAt ℝ (V r) 0 := by
    have hs := hVSmooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x (_ : x ∈ (univ : Set Vec3)) => mem_prod.mpr ⟨hFull hr, mem_univ x⟩)
    exact ((contDiffOn_univ.mp hs).differentiable (by simp)) 0
  have hChildSplit (r : ℝ) (_ : r ∈ w.activeSlab window) : child.velocity r = V r + tail r := by
    rw [hChild]
    dsimp only [tail]
    abel
  have hc := growingCutoffCenter
    (b := P.exponentParameter) (q := P.order (n + 1)) (qNext := P.order (n + 2))
    (E := rawError) (parent := parent.velocity)
    d (P.frequency_step n) hμ P.exponentParameter_ge hHalf hChildSplit hVSlice
    (fun r hr => ⟨(hCut.all_tails 2 hDepth r (hFull hr)).1,
      (hCut.tail_two r (hFull hr)).trans (by
        rw [← P.frequency_step (n + 1)]
        exact hTail r (hFull hr))⟩)
    (fun r hr => hApprox r (hActive ▸ hr))
  let E := fun r => rawError r + fderiv ℝ (tail r) 0
  refine
    { oscillation := osc
      waveVector := d.waveVector
      amplitude := d.amplitude
      cutoff := waveSwitch t w.rate
      error := E
      center := hCenter
      activation_step := ?_
      oscillation_bound := hOsc
      correction_bound := by simpa only [hChild] using hCorrection
      oscillation_vanishes := hVanish
      oscillation_support := hSupport
      gradient_split := ?_
      error_bound := ?_
      cutoff_complete := ?_
      strength_at_crossing := hStrength
      coupling_at_crossing := ?_
      ratio_at_crossing := ?_ }
  · exact ⟨sub_nonneg.mpr d.crossing_in_slab.1, hHalf⟩
  · intro r hr
    have h := (hc r (hActive.symm ▸ hr)).1
    simpa only [InnerProductSpace.rankOne_def] using h
  · intro r hr
    exact (hc r (hActive.symm ▸ hr)).2
  · exact fun r hr => d.waveSwitch_eq_one_after hr.1
  · have hAt := hGradient (hActive ▸ d.crossing_in_slab)
    simp only [PhysicalAmplification.physicalNu, hAt] at hCoupling
    exact hCoupling
  · have hAt := hGradient (hActive ▸ d.crossing_in_slab)
    have hRatio := d.crossing_ratio
    simp only [PhysicalAmplification.physicalNu, PhysicalAmplification.physicalEta, hAt] at hRatio
    exact hRatio

/-- The scheduled logarithmic gain and the common strength constant give the
crossing strength of the selected physical pair. Let `d` be a growing crossing of a wave of
frequency `λ = P.frequency (n + 1)` with the peak `λ ^ (-3/4)`, with the scheduled ratio of
couplings at its activation and the next scheduled ratio at its crossing. If
`exp 4 ≤ P.frequency 0` and `18 * exp 3 ≤ P.strengthConstant`, then at the crossing the strength
`‖κ‖ * ‖a‖` lies between `C⁻¹ * λ ^ (1/4)` and `C * λ ^ (1/4) * L ^ 2`, where `C` is the strength
constant and `L = 4 * log (P.frequency (n + 3))`. These are the strength bounds of (7.3), which
fix the growth rate of the next wave. The proof takes the bounds of Proposition 2.6 with the
constants `exp (-1) / 4` and `18 * exp 3` (`strength_bounds_for_next`) and enlarges them to
`C⁻¹` and `C`. -/
theorem growingCrossingStrength
    {P : InductiveEulerParameters} {n : ℕ} {t window peak : ℝ}
    {w : PhysicalAmplification (Icc t (P.slab (n + 1) t)) t}
    (d : w.GrowingCrossing window (P.frequency (n + 1)) peak
      (couplingRatioOfGain (4 * Real.log (P.frequency (n + 3)))))
    (hPeak : peak = P.frequency (n + 1) ^ (-3 / 4 : ℝ))
    (hLarge : Real.exp 4 ≤ P.frequency 0)
    (hConst : 18 * Real.exp 3 ≤ P.strengthConstant)
    (hRatio : w.ratio = couplingRatioOfGain (4 * Real.log (P.frequency (n + 2)))) :
    P.strengthConstant⁻¹ * P.frequency (n + 1) ^ (1 / 4 : ℝ) ≤
      ‖d.waveVector d.crossing‖ * ‖d.amplitude d.crossing‖ ∧
    ‖d.waveVector d.crossing‖ * ‖d.amplitude d.crossing‖ ≤
      P.strengthConstant * P.frequency (n + 1) ^ (1 / 4 : ℝ) *
        (4 * Real.log (P.frequency (n + 3))) ^ 2 := by
  have hBase : 1 < P.frequency 0 := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hLarge
  have hMono := frequencySchedule_frequency_mono P.exponentParameter P.order P.frequency
    P.exponentParameter_ge hBase.le P.frequency_step
  have hPos (i : ℕ) : 1 < P.frequency i := hBase.trans_le (hMono (Nat.zero_le i))
  have hL : 1 ≤ 4 * Real.log (P.frequency (n + 2)) := by
    have h := Real.log_le_log (Real.exp_pos 4) (hLarge.trans (hMono (Nat.zero_le (n + 2))))
    rw [Real.log_exp] at h
    linarith
  have hStep := (frequencySchedule_gain_ratio P.exponentParameter P.order P.frequency
    (fun i => 4 * Real.log (P.frequency (i + 1))) (n + 1) P.exponentParameter_ge
    (P.order_maximum (n + 1)).1.1 (hPos (n + 2)) (P.frequency_step (n + 2))
    (fun _ => rfl)).2
  have hScale : 0 < P.frequency (n + 1) := zero_lt_one.trans (hPos _)
  rw [show (-3 / 4 : ℝ) = -(3 / 4) by ring] at hPeak
  subst peak
  have hB := d.strength_bounds_for_next hScale hL hStep hRatio
  have hLower : P.strengthConstant⁻¹ ≤ Real.exp (-1) / 4 :=
    ((inv_le_inv₀ (zero_lt_two.trans_le P.strengthConstant_ge) (by positivity)).2 hConst).trans
      inductionCrossingStrengthConstants.2
  constructor
  · exact (mul_le_mul_of_nonneg_right hLower (Real.rpow_nonneg hScale.le _)).trans hB.1
  · exact hB.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hConst (Real.rpow_nonneg hScale.le _)) (sq_nonneg _))

end InductiveEulerWave

namespace InductiveEulerBase

/-- Assemble the stationary base and the actual truncated first wave.
The physical first wave has the constant-one cutoff and both activations are zero. -/
def ofFirstWaveCutoff
    {P : InductiveEulerParameters} {depth : ℕ} {tilt r h Λ C K Cstep : ℝ}
    {ψ : Vec3 → ℝ} {V RV osc oscRemainder mean : Velocity}
    (parent : InductiveEulerStage P 0 0) (child : InductiveEulerStage P 1 0)
    (s : TruncatedChildStage (P.slab 1 0) Λ ψ V RV)
    (hChild : child.velocity = s.velocity)
    (w : FirstWaveOrigin tilt (P.slab 1 0) (P.frequency 1))
    (hLife : P.LifetimeBounds) (hμ : 2 ≤ P.frequency 0)
    (hTilt : tilt = couplingRatioOfGain (4 * Real.log (P.frequency 3)))
    (hTiltSmall : |tilt| ≤ 1) (hL : 1 ≤ 4 * Real.log (P.frequency 3))
    (hParent : parent.velocity = fun _ => stationaryShear tilt)
    (hr : 0 < r) (hCell : 2 * r < 1 / 2) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hSmall : P.slab 1 0 * ‖stationaryShearGradient tilt‖ ≤ 1 / 8)
    (hCstep : Cstep ≤ P.frequency 1 ^ (1 / 32 : ℝ))
    (hOscillation : ∀ τ ∈ Icc 0 (P.slab 1 0), ∀ x, ‖osc τ x‖ ≤ (P.frequency 1)⁻¹)
    (hCorrection : ∀ m ≤ P.order 1, ∀ τ ∈ Icc 0 (P.slab 1 0),
      let v := s.velocity τ - parent.velocity τ - osc τ
      SpatialHolderHalf m v ∧ spatialHolderHalfNorm m v ≤ (P.frequency 1)⁻¹)
    (hSupport : ∀ τ ∈ Icc 0 (P.slab 1 0), ∀ x, osc τ x ≠ 0 →
      ∃ z : Fin 3 → ℤ, dist (latticeVector z) x ≤ (P.frequency 0)⁻¹)
    (approximatePressure : ℝ → EndpointSmoothPotential)
    (hCut : s.CutoffBounds approximatePressure depth C K) (hDepth : 2 ≤ depth)
    (hTail : ∀ τ ∈ Icc 0 (P.slab 1 0), K * s.truncationError depth τ ≤ P.frequency 2 ^ (-5 : ℝ))
    (hV : ∀ τ ∈ Icc 0 (P.slab 1 0), V τ = stationaryShear tilt +
      localizedTransportedProfile (fun u => stationaryShearFlow tilt (-u))
        (P.frequency 1 • EuclideanSpace.single 0 1) (firstWaveLeadingProfile tilt w.scale r h) τ +
      oscRemainder τ + mean τ)
    (hOsc : ∀ τ ∈ Icc 0 (P.slab 1 0), DifferentiableAt ℝ (oscRemainder τ) 0)
    (hMean : ∀ τ ∈ Icc 0 (P.slab 1 0), DifferentiableAt ℝ (mean τ) 0)
    (hRem : ∀ τ ∈ Icc 0 (P.slab 1 0), ‖fderiv ℝ (oscRemainder τ) 0‖ + ‖fderiv ℝ (mean τ) 0‖ ≤
      Cstep * P.frequency 1 ^ (-5 / 12 : ℝ)) :
    InductiveEulerBase P := by
  let tail : Velocity := fun τ => s.velocity τ - V τ
  let E := fun τ => fderiv ℝ (oscRemainder τ) 0 + fderiv ℝ (mean τ) 0 + fderiv ℝ (tail τ) 0
  have hMono := frequencySchedule_frequency_mono P.exponentParameter P.order P.frequency
    P.exponentParameter_ge (one_le_two.trans hμ) P.frequency_step
  have hExponent : 12 ≤ frequencyExponent P.exponentParameter (P.order 1) := by
    rw [P.initial_order]
    unfold frequencyExponent
    have h := Nat.mul_le_mul_left 320 P.exponentParameter_ge
    omega
  have hFreq : (2 : ℝ) ^ (12 : ℕ) ≤ P.frequency 1 := by
    rw [P.frequency_step 0]
    exact (pow_le_pow_left₀ zero_le_two hμ _).trans
      (pow_le_pow_right₀ (one_le_two.trans hμ) hExponent)
  have hFpos : 0 < P.frequency 1 := (zero_lt_two.trans_le hμ).trans_le (hMono (by decide))
  have hD : 2 ≤ P.frequency 0 ^ (9 : ℕ) :=
    hμ.trans (le_self_pow₀ (one_le_two.trans hμ) (by decide))
  have hChildSplit (τ : ℝ) (_ : τ ∈ Icc 0 (P.slab 1 0)) :
      child.velocity τ = V τ + tail τ := by
    rw [hChild]
    dsimp only [tail]
    abel
  have hTailBound (τ : ℝ) (hτ : τ ∈ Icc 0 (P.slab 1 0)) :
      SpatialHolderHalf 2 (tail τ) ∧ spatialHolderHalfNorm 2 (tail τ) ≤ P.frequency 2 ^ (-5 : ℝ) :=
    ⟨(hCut.all_tails 2 hDepth τ hτ).1, (hCut.tail_two τ hτ).trans (hTail τ hτ)⟩
  have hT4 := w.child_T4_center hFreq (hMono (by decide)) hr hCell hh hh₁ hSmall
    P.strengthConstant_ge hL (hLife.step 0).1.le hCstep hV hChildSplit hOsc hMean hRem hTailBound
  have hCenter := hT4.1
  have hDelay := hT4.2.1
  have hDelayUpper := hT4.2.2.1
  have hRatio := hT4.2.2.2.1
  have hνlo := hT4.2.2.2.2.1
  have hνhi := hT4.2.2.2.2.2.1
  have hStrengthLo := hT4.2.2.2.2.2.2.1
  have hStrengthHi := hT4.2.2.2.2.2.2.2
  refine {
    stationary := parent
    first := child
    wave := {
      oscillation := osc
      waveVector := w.covector
      amplitude := w.amplitude
      cutoff := fun _ => 1
      error := E
      center := ?_
      activation_step := ⟨hDelay, hDelayUpper⟩
      oscillation_bound := hOscillation
      correction_bound := by simpa only [hChild] using hCorrection
      oscillation_vanishes := fun hnone => by omega
      oscillation_support := hSupport
      gradient_split := ?_
      error_bound := fun τ hτ => (hCenter τ hτ).2
      cutoff_complete := fun _ _ => rfl
      strength_at_crossing := ⟨hStrengthLo, hStrengthHi⟩
      coupling_at_crossing := ?_
      ratio_at_crossing := ?_ }
    initial_coupling := ?_ }
  · rw [hParent]
    exact LocalizedAmplitude.firstWave_parentCenterWaveOn w hFpos hTiltSmall hSmall hD
  · intro τ hτ
    simpa only [hParent, stationaryShearGradient_origin, one_smul, InnerProductSpace.rankOne_def]
      using (hCenter τ hτ).1
  · rw [hParent, stationaryShearGradient_origin]
    exact ⟨hνlo, hνhi⟩
  · rw [hParent, stationaryShearGradient_origin, ← hTilt]
    exact hRatio
  · change entry (frame w.covector w.amplitude 0) (fderiv ℝ (parent.velocity 0) 0) 0 1 = 2 * Real.pi
    rw [hParent, stationaryShearGradient_origin]
    exact (w.initial_couplings hFpos).1

end InductiveEulerBase

/-- Attach the central proof and selected crossing to the same child produced
by the quantitative hierarchy cutoff. The exit coupling is taken from the
certified prefix. -/
def InductiveEulerStep.ofPhysicalHierarchyCutoff
    {P : InductiveEulerParameters} {n depth : ℕ} {hLife : P.LifetimeBounds} {tip : InductiveEulerTip P n}
    (pre : InductiveEulerPrefix P hLife n tip)
    (w : MovingWaveVector.LaterPhysicalWindow tip.older.velocity tip.parent.velocity tip.wave.waveVector
      tip.wave.amplitude tip.wave.error tip.nextActivation (P.slab (n + 2) tip.nextActivation))
    (d : MovingWaveVector.LaterWaveSelection tip.parent.velocity w.physical P.comparisonConstant
      (inductionHalfLength P.frequency (n + 1)) (P.frequency (n + 2))
      (4 * Real.log (P.frequency (n + 4))) (P.frequency (n + 1) ^ 9))
    {Λ C K : ℝ} {ψ : Vec3 → ℝ} {V RV osc : Velocity} {rawError : ℝ → Vec3 →L[ℝ] Vec3}
    (s : TruncatedChildStage (P.slab (n + 2) tip.nextActivation) Λ ψ V RV)
    (child : InductiveEulerStage P (n + 2) tip.nextActivation) (hChild : child.velocity = s.velocity)
    (hLarge : Real.exp 4 ≤ P.frequency 0) (hConst : 18 * Real.exp 3 ≤ P.strengthConstant)
    (hOsc : ∀ t ∈ Icc 0 (P.slab (n + 2) tip.nextActivation), ∀ x, ‖osc t x‖ ≤ (P.frequency (n + 2))⁻¹)
    (hCorrection : ∀ m ≤ P.order (n + 2), ∀ t ∈ Icc 0 (P.slab (n + 2) tip.nextActivation),
      let v := child.velocity t - tip.parent.velocity t - osc t
      SpatialHolderHalf m v ∧ spatialHolderHalfNorm m v ≤ (P.frequency (n + 2))⁻¹)
    (hVanish : ∀ t ∈ Icc 0 tip.nextActivation, osc t = 0)
    (hSupport : ∀ t ∈ Icc 0 (P.slab (n + 2) tip.nextActivation), ∀ x, osc t x ≠ 0 →
      ∃ z : Fin 3 → ℤ, dist (latticeVector z) x ≤ (P.frequency (n + 1))⁻¹)
    (approximatePressure : ℝ → EndpointSmoothPotential)
    (hCutoff : s.CutoffBounds approximatePressure depth C K) (hDepth : 2 ≤ depth)
    (hTail : ∀ t ∈ Icc 0 (P.slab (n + 2) tip.nextActivation),
      K * s.truncationError depth t ≤ P.frequency (n + 3) ^ (-5 : ℝ))
    (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (Icc 0 (P.slab (n + 2) tip.nextActivation) ×ˢ
      (univ : Set Vec3)))
    (hApprox : ∀ t ∈ Icc tip.nextActivation (P.slab (n + 2) tip.nextActivation),
      fderiv ℝ (V t) 0 = fderiv ℝ (tip.parent.velocity t) 0 +
        waveSwitch tip.nextActivation w.physical.rate t •
          InnerProductSpace.rankOne ℝ (d.crossing.amplitude t) (d.crossing.waveVector t) + rawError t ∧
      ‖rawError t‖ ≤ P.frequency (n + 2) ^ (-1 / 3 : ℝ)) :
    InductiveEulerStep tip := by
  have hInitial : 2 ≤ P.frequency 0 := by
    have h : (2 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact h.trans hLarge
  have hMono := frequencySchedule_frequency_mono P.exponentParameter P.order P.frequency
    P.exponentParameter_ge (one_le_two.trans hInitial) P.frequency_step
  have hμ : 2 ≤ P.frequency (n + 1) := hInitial.trans (hMono (Nat.zero_le _))
  have hRatio : w.physical.ratio = couplingRatioOfGain (4 * Real.log (P.frequency (n + 3))) := by
    unfold PhysicalAmplification.ratio PhysicalAmplification.firstCoupling
      PhysicalAmplification.thirdCoupling PhysicalAmplification.basis
    rw [w.preceding_vector_eq, w.preceding_amplitude_eq, w.older_gradient_eq]
    exact tip.wave.ratio_at_crossing
  have hStrength := InductiveEulerWave.growingCrossingStrength d.crossing rfl hLarge hConst hRatio
  have hAt : d.crossing.crossing ∈ Icc tip.nextActivation (P.slab (n + 2) tip.nextActivation) :=
    ⟨d.crossing.crossing_in_slab.1, d.crossing.crossing_in_slab.2.trans_eq d.clock_eq⟩
  have hCoupling := pre.later_wave_exit_coupling hLarge w d
  have hCoupling' : Real.pi ≤ w.physical.physicalNu d.crossing.waveVector d.crossing.amplitude d.crossing.crossing ∧
      w.physical.physicalNu d.crossing.waveVector d.crossing.amplitude d.crossing.crossing ≤ 4 * Real.pi := by
    simp only [PhysicalAmplification.physicalNu, w.parent_gradient_eq hAt]
    exact ⟨hCoupling.1,hCoupling.2.1⟩
  let wave := InductiveEulerWave.ofGrowingCrossingCutoff tip.parent child s hChild d.crossing
    hμ tip.next_activation_nonnegative d.clock_eq d.crossing_in_first_half w.parent_gradient_eq d.center
    hOsc (by simpa only [hChild] using hCorrection) (fun _ => hVanish) hSupport
    approximatePressure hCutoff hDepth hTail hV hApprox hStrength hCoupling'
  exact InductiveEulerStep.ofLaterWaveSelection tip w d child wave rfl rfl

section Scheduled

variable {P : InductiveEulerParameters} {n : ℕ} {activationOld activation : ℝ}

local notation "Tchild" => P.slab (n + 1) activation
local notation "Tparent" => P.slab n activationOld
local notation "parentFrequency" => P.frequency n
local notation "childFrequency" => P.frequency (n + 1)
local notation "nextFrequency" => P.frequency (n + 2)
local notation "order" => P.order (n + 1)
local notation "nextOrder" => P.order (n + 2)
local notation "depth" => 6 * frequencyExponent P.exponentParameter nextOrder

/-- Eulerian estimates of the finite hierarchy before the Fourier cutoff. For a parent stage of
index `n`, an approximate velocity `V` with residual `RV`, oscillation, mean part and pressure,
and constants `Cstep` and `Cmean`, the record holds on the time interval of the step: the bound
`1 + ‖V‖ ≤ 3 λ^{2(d+1)}` in `C^{d,1/2}` at the depth `d` of the step, which the truncation error
uses; `‖RV‖ ≤ λ_next^{-7/2}` in `C^{1,1/2}`, which is (7.11); the bound
`Cstep λ^{-5/4}` for the oscillation, which is (5.47); the bound
`Cmean D^{b(m+2)} λ^{-5/2}` for the mean part in `C^{m,1/2}` for every `m` up to the order of the
step, from (5.48); and the bound of the Hessian of the approximate pressure by that of the
parent pressure plus `Cstep λ^{-1/4}`, which is (5.49). Here `λ` is the frequency of the new
wave, `λ_next` the next frequency and `D` the ninth power of the parent frequency. The new
stage is obtained from a truncation of `V` under these estimates. -/
structure PhysicalWaveApproximationBounds
    (parent : InductiveEulerStage P n activationOld) (activation : ℝ)
    (V RV oscillation mean : Velocity) (approximatePressure : ℝ → EndpointSmoothPotential)
    (Cstep Cmean : ℝ) : Prop where
  velocity_size : ∀ t ∈ Icc 0 (P.slab (n + 1) activation),
    1 + spatialHolderHalfNorm depth (V t) ≤ 3 * childFrequency ^ (2 * (depth + 1))
  residual_size : ∀ t ∈ Icc 0 (P.slab (n + 1) activation),
    spatialHolderHalfNorm 1 (RV t) ≤ nextFrequency ^ (-7 / 2 : ℝ)
  oscillation_size : ∀ t ∈ Icc 0 (P.slab (n + 1) activation), ∀ x,
    ‖oscillation t x‖ ≤ Cstep * childFrequency ^ (-5 / 4 : ℝ)
  mean_size : ∀ m ≤ order, ∀ t ∈ Icc 0 (P.slab (n + 1) activation),
    SpatialHolderHalf m (mean t) ∧
      spatialHolderHalfNorm m (mean t) ≤
        Cmean * (parentFrequency ^ 9) ^ (P.exponentParameter * (m + 2)) *
          childFrequency ^ (-5 / 2 : ℝ)
  pressure_upper : ∀ t ∈ Icc 0 (P.slab (n + 1) activation), ∀ x v : Vec3,
    ⟪v, fderiv ℝ (gradient (approximatePressure t).lift) x v⟫_ℝ ≤
      ⟪v, fderiv ℝ (gradient (parent.pressure t)) x v⟫_ℝ +
        (Cstep * childFrequency ^ (-1 / 4 : ℝ)) * ‖v‖ ^ 2

private theorem physicalWave_schedule (hInitial : 2 ≤ P.frequency 0) :
    2 ≤ parentFrequency ∧ order ≤ nextOrder ∧ max 2 order ≤ depth := by
  have hMono := frequencySchedule_frequency_mono P.exponentParameter P.order P.frequency
    P.exponentParameter_ge (one_le_two.trans hInitial) P.frequency_step
  have hOrder := (frequencySchedule_order_steps P.threshold P.frequency P.order P.initial_order
    P.initial_threshold hMono P.order_maximum n).1
  have hExponent : nextOrder + 1 ≤ frequencyExponent P.exponentParameter nextOrder := by
    unfold frequencyExponent
    exact Nat.le_mul_of_pos_left _ (by have := P.exponentParameter_ge; positivity)
  have hDepth : 2 * (nextOrder + 1) ≤ depth := by omega
  exact ⟨hInitial.trans (hMono (Nat.zero_le n)), hOrder, max_le (by omega) (by omega)⟩

local notation "scheduledFrequency" => parentFrequency ^ frequencyExponent P.exponentParameter order
local notation "scheduledNext" => scheduledFrequency ^ frequencyExponent P.exponentParameter nextOrder

private theorem physicalWave_next_frequency :
    nextFrequency = scheduledNext := by
  rw [P.frequency_step (n + 1), P.frequency_step n]

/-- Apply the scheduled cutoff estimates to the same physical field on which
the deformation estimate is established. Let `parent` be a stage of index `n`, with frequency
`μ`, and write `λ` and `λ_next` for the next two frequencies and `d` for the depth of the step.
Let `s` be a truncation of `V` at the frequency `λ ^ 5` on the time interval of the new step,
which lies in that of the parent. Assume: the bounds of the cutoff for `s` with constants
`C ≥ 0` and `0 ≤ K ≤ μ`; the Eulerian estimates `hApprox` with `Cstep ≤ λ ^ (1/32)` and
`Cmean ≤ μ`; `2 ≤ P.frequency 0` and `max 2 ((2 * C) ^ 2) ≤ λ_next`; `V` is of class `C^{d,1/2}`
and equals the parent plus the oscillation plus the mean part; and the truncated velocity has
a flow whose Jacobians are at most `Cstep * λ ^ (1/4)`. Then there is a stage of index `n + 1`
whose velocity and pressure are those of `s`, the oscillation is at most `λ⁻¹`, and the rest of
the increment, `child - parent - oscillation`, is at most `λ⁻¹` in `C^{m,1/2}` for every `m` up to
the order of the step.

This is item 5 and the first half of item 6 of the proof of Theorem 7.1: (T1), (T2), (T3) and
(7.4) for the new velocity. Every step of the induction gets its new stage from it. The proof
bounds the truncation error by the size of `V`, applies the arithmetic of the scheduled
increment and of (T2) and (T3), and builds the stage with
`InductiveEulerStage.ofTruncatedChildStage`. -/
theorem exists_inductiveEulerChild_of_physicalCutoff
    (parent : InductiveEulerStage P n activationOld)
    {V RV oscillation mean : Velocity} {ψ : Vec3 → ℝ}
    (s : TruncatedChildStage Tchild (scheduledFrequency ^ 5) ψ V RV)
    (approximatePressure : ℝ → EndpointSmoothPotential)
    {C K Cstep Cmean : ℝ} {Y : ℝ → Velocity}
    (hB : s.CutoffBounds approximatePressure depth C K)
    (hApprox : PhysicalWaveApproximationBounds parent activation V RV oscillation mean
      approximatePressure Cstep Cmean)
    (hInitial : 2 ≤ P.frequency 0) (hSlab : Tchild ≤ Tparent)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hKμ : K ≤ parentFrequency) (hMeanμ : Cmean ≤ parentFrequency)
    (hCstep : Cstep ≤ childFrequency ^ (1 / 32 : ℝ))
    (hLarge : max 2 ((2 * C) ^ (2 : ℕ)) ≤ nextFrequency)
    (hV : ∀ t ∈ Icc 0 Tchild, SpatialHolderHalf depth (V t))
    (hSplit : ∀ t ∈ Icc 0 Tchild, V t = parent.velocity t + oscillation t + mean t)
    (hFlow : ChildFlow.DeformationOn s.velocity Y Tchild (Cstep * childFrequency ^ (1 / 4 : ℝ))) :
    ∃ child : InductiveEulerStage P (n + 1) activation,
      child.velocity = s.velocity ∧ child.pressure = s.pressure ∧
      (∀ t ∈ Icc 0 Tchild, ∀ x, ‖oscillation t x‖ ≤ childFrequency⁻¹) ∧
      ∀ m ≤ order, ∀ t ∈ Icc 0 Tchild, SpatialHolderHalf m (child.velocity t - parent.velocity t - oscillation t) ∧
        spatialHolderHalfNorm m (child.velocity t - parent.velocity t - oscillation t) ≤ childFrequency⁻¹ := by
  obtain ⟨hμ, hOrder, hDepth⟩ := physicalWave_schedule (P := P) (n := n) hInitial
  have hChildEq : childFrequency = scheduledFrequency := P.frequency_step n
  have hNextEq : nextFrequency = scheduledNext := physicalWave_next_frequency
  have hFreq : 1 ≤ scheduledFrequency := one_le_pow₀ (by linarith)
  -- the truncation error is small, by the size of `V` at the depth of the step
  have hErr (t : ℝ) (ht : t ∈ Icc 0 Tchild) :
      K * s.truncationError depth t ≤ scheduledNext ^ (-5 : ℝ) :=
    s.truncationError_le_next hμ P.exponentParameter_ge hKμ t (hV t ht)
      (by simpa only [hChildEq] using hApprox.velocity_size t ht)
  -- the increment bound (7.4) for the mean part and the tail
  have hInc := s.scheduled_increment approximatePressure hB hμ P.exponentParameter_ge hOrder
    ((le_max_right 2 order).trans hDepth) hMeanμ hK hV hSplit
    (by simpa only [hChildEq] using hApprox.mean_size) hErr
  have hParent (t : ℝ) (ht : t ∈ Icc 0 Tchild) (x : Vec3) : ‖parent.velocity t x‖ ≤ parentFrequency :=
    ((parent.torusVelocity t).norm_coe_le_norm _).trans (parent.velocity_bound t ⟨ht.1, ht.2.trans hSlab⟩)
  -- (T2) and (T3) for the truncated velocity, its flow, its residual and its pressure
  have hT := s.scheduled_T2_T3 approximatePressure hB hμ P.exponentParameter_ge hC hSlab
    (by simpa only [hChildEq] using hCstep) (by simpa only [hNextEq] using hLarge)
    (by simpa only [hChildEq] using hFlow) hParent
    (by simpa only [hChildEq] using hApprox.oscillation_size) (hInc 0 (Nat.zero_le _))
    (by simpa only [hNextEq] using hApprox.residual_size) hErr parent.pressure_hessian
    (by simpa only [hChildEq] using hApprox.pressure_upper)
  obtain ⟨hU, hY, hR, hPress⟩ := hT
  have hRadius : scheduledFrequency ^ (5 : ℕ) = childFrequency ^ (5 : ℕ) := by rw [hChildEq]
  have hInU (t : ℝ) (ht : t ∈ Icc 0 Tchild) : ‖s.torusVelocity t‖ ≤ childFrequency :=
    (hU t ht).trans_eq hChildEq.symm
  have hInFlow : ChildFlow.DeformationOn s.velocity Y Tchild childFrequency := by rwa [hChildEq]
  have hInR (t : ℝ) (ht : t ∈ Icc 0 Tchild) (x : Vec3) :
      ‖s.residual t x‖ ≤ nextFrequency ^ (-3 : ℝ) := by rw [hNextEq]; exact hR t ht x
  -- the stage with the velocity, the pressure and the flow of the truncation
  let child := InductiveEulerStage.ofTruncatedChildStage s rfl hRadius hInU hInFlow hInR hPress
  have hVel : child.velocity = s.velocity := InductiveEulerStage.ofTruncatedChildStage_velocity _ _ _ _ _ _ _
  have hPressEq : child.pressure = s.pressure :=
    InductiveEulerStage.ofTruncatedChildStage_pressure _ _ _ _ _ _ _
  have hOsc := (induction_child_oscillation_and_deformation_budget hFreq
    (by simpa only [hChildEq] using hCstep)).1
  refine ⟨child, hVel, hPressEq, fun t ht x => ?_, ?_⟩
  · rw [hChildEq]
    exact (hApprox.oscillation_size t ht x).trans (by simpa only [hChildEq] using hOsc)
  · simpa only [hChildEq,hVel] using hInc

/-- Close the next physical stage using the quantified profile jet bounds and its actual cutoff.
The deformation is obtained from the child-flow theorem on the same cutoff tail. -/
theorem exists_inductiveEulerChild_of_profileJets
    (parent : InductiveEulerStage P n activationOld)
    {V RV oscillation mean : Velocity} {ψ : Vec3 → ℝ}
    (s : TruncatedChildStage Tchild (scheduledFrequency ^ 5) ψ V RV)
    (approximatePressure : ℝ → EndpointSmoothPotential)
    (W : ℝ → Vec3 → ℝ → Vec3) {k : Vec3}
    {C K Cmean D ell h B Γ : ℝ} {a p bFlow : ℕ}
    (hCutoff : s.CutoffBounds approximatePressure depth C K)
    (hApprox : PhysicalWaveApproximationBounds parent activation V RV oscillation mean
      approximatePressure (Γ * D ^ bFlow) Cmean)
    (hInitial : 2 ≤ P.frequency 0) (hSlab : Tchild ≤ Tparent)
    (hT : 0 < Tchild) (hT₁ : Tchild ≤ 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hKμ : K ≤ parentFrequency) (hMeanμ : Cmean ≤ parentFrequency)
    (hCstep : Γ * D ^ bFlow ≤ childFrequency ^ (1 / 32 : ℝ))
    (hLarge : max 2 ((2 * C) ^ (2 : ℕ)) ≤ nextFrequency)
    (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (Icc 0 Tchild ×ˢ (univ : Set Vec3)))
    (hDiv : ∀ t ∈ Icc 0 Tchild, ∀ x, divergence (V t) x = 0)
    (hSplit : ∀ t ∈ Icc 0 Tchild, V t = parent.velocity t + oscillation t + mean t)
    (hVeq : ∀ t ∈ Icc 0 Tchild, ∀ x,
      V t x = parent.velocity t x + transportedProfile (fun r => parent.flow r 0) k W t x)
    (hDom : parentFrequency ≤ D) (hell : 0 < ell) (hB : 0 ≤ B)
    (hellSize : ell⁻¹ ≤ D ^ a) (hh : h = childFrequency ^ (-1 / 2 : ℝ))
    (hk : ‖k‖ ≤ D * childFrequency)
    (hb : max a 1 + (max a 1 + p) + 1 ≤ bFlow) (hΓ : 1 + 40 * B ≤ Γ)
    (hW : ∀ t ∈ Icc 0 Tchild, ContDiff ℝ ∞ (Function.uncurry (W t)))
    (hWp : ∀ t ∈ Icc 0 Tchild, ∀ x, Function.Periodic (W t x) 1)
    (hWskew : ∀ t ∈ Icc 0 Tchild, ∀ (m : Fin 3 → ℤ) x r,
      W t (x + latticeVector m) (r + ⟪k, latticeVector m⟫_ℝ) = W t x r)
    (hWdiv : ∀ t ∈ Icc 0 Tchild, ∀ x r,
      divergence (fun y => W t (parent.flow t 0 y) r) (parent.flow 0 t x) +
      ⟪(fderiv ℝ (parent.flow t 0) (parent.flow 0 t x)).adjoint k, deriv (W t x) r⟫_ℝ = 0)
    (hJets : s.PulledBackProfileJetBounds parent.flow W childFrequency ell h B D p) :
    ∃ child : InductiveEulerStage P (n + 1) activation,
      child.velocity = s.velocity ∧ child.pressure = s.pressure ∧
      (∀ t ∈ Icc 0 Tchild, ∀ x, ‖oscillation t x‖ ≤ childFrequency⁻¹) ∧
      ∀ m ≤ order, ∀ t ∈ Icc 0 Tchild, SpatialHolderHalf m (child.velocity t - parent.velocity t - oscillation t) ∧
        spatialHolderHalfNorm m (child.velocity t - parent.velocity t - oscillation t) ≤ childFrequency⁻¹ := by
  obtain ⟨hμ, _, hDepth⟩ := physicalWave_schedule (P := P) (n := n) hInitial
  have hChildEq : childFrequency = scheduledFrequency := P.frequency_step n
  have hNextEq : nextFrequency = scheduledNext := physicalWave_next_frequency
  have hFreq : 1 ≤ childFrequency := by rw [hChildEq]; exact one_le_pow₀ (by linarith)
  have hMono := frequencySchedule_frequency_mono P.exponentParameter P.order P.frequency
    P.exponentParameter_ge (one_le_two.trans hInitial) P.frequency_step
  have hNext : childFrequency ≤ nextFrequency := hMono (by omega)
  -- `V` is of class `C^{depth,1/2}`, and the truncation error is small
  have hVholder (t : ℝ) (ht : t ∈ Icc 0 Tchild) : SpatialHolderHalf depth (V t) := by
    have hP : SpatiallyPeriodic (V t) := by
      intro m x
      rw [← s.approximate_rep t ht, ← s.approximate_rep t ht,
        (toUnitTorus_eq_iff _ _).mpr ⟨m,rfl⟩]
    exact spatialHolderHalf_of_contDiff_periodic (contDiff_spatialSlice hV ht) hP depth
  have hErr (t : ℝ) (ht : t ∈ Icc 0 Tchild) : K * s.truncationError depth t ≤ nextFrequency ^ (-5 : ℝ) := by
    rw [hNextEq]
    exact s.truncationError_le_next hμ P.exponentParameter_ge hKμ t (hVholder t ht)
      (by simpa only [hChildEq] using hApprox.velocity_size t ht)
  -- the parent on the interval of the new step: its flow, its smoothness and its Jacobians
  have hSub : Icc 0 Tchild ⊆ Icc 0 Tparent := Icc_subset_Icc_right hSlab
  have hX : IsLabelFlowOn parent.velocity parent.flow (Icc 0 Tchild) := by
    refine ⟨fun t ht => parent.deformation.flow.initial t (hSub ht), ?_⟩
    intro t ht x r hr
    exact (parent.deformation.flow.trajectory t (hSub ht) x r (hSub hr)).mono hSub
  have hU : ContDiffOn ℝ ∞ (Function.uncurry parent.velocity) (Icc 0 Tchild ×ˢ (univ : Set Vec3)) :=
    parent.smooth_velocity.mono (prod_mono_left hSub)
  have hUper (t : ℝ) (_ : t ∈ Icc 0 Tchild) : SpatiallyPeriodic (parent.velocity t) :=
    parent.periodic_velocity t
  have hXsmooth := hX.contDiffOn_forwardLabelFlow hT hU hUper
  have hX2 (t : ℝ) (ht : t ∈ Icc 0 Tchild) (x : Vec3) : ContDiffAt ℝ 2 (parent.flow 0 t) x :=
    ((contDiff_spatialSlice hXsmooth ht).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hD (t : ℝ) (ht : t ∈ Icc 0 Tchild) (x : Vec3) :
      ‖fderiv ℝ (parent.flow 0 t) x‖ ≤ D ∧ ‖fderiv ℝ (parent.flow t 0) x‖ ≤ D :=
    ⟨((parent.deformation.bounds t (hSub ht)).2.1 x).2.trans hDom,
      ((parent.deformation.bounds t (hSub ht)).2.2 x).2.trans hDom⟩
  -- the smallness condition of the flow lemma, then the flow of the truncated velocity
  have hSmall : Γ * D ^ bFlow * childFrequency ^ (-1 / 12 : ℝ) ≤ 1 := calc
    _ ≤ childFrequency ^ (1 / 32 : ℝ) * childFrequency ^ (-1 / 12 : ℝ) :=
      mul_le_mul_of_nonneg_right hCstep (by positivity)
    _ = childFrequency ^ (-5 / 96 : ℝ) := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hFreq)]
      norm_num
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hFreq (by norm_num)
  obtain ⟨Y,hY⟩ := s.exists_childFlow_of_profile_jet_bounds approximatePressure
    hCutoff hV hDiv ((le_max_left 2 order).trans hDepth) hNext hErr hVeq hT hT₁
    hX (hU.of_le (by simp)) hUper (fun t ht => parent.divergence_free t (hSub ht)) hX2 hD
    ((one_le_two.trans hμ).trans hDom) hFreq hell hB hellSize hh hk hb hΓ hSmall
    hW hWp hWskew hWdiv hJets
  exact exists_inductiveEulerChild_of_physicalCutoff parent s approximatePressure hCutoff hApprox
    hInitial hSlab hC hK hKμ hMeanμ hCstep hLarge hVholder hSplit hY

open HierarchyTwistedProfile

/-- Close the child of the actual finite hierarchy on the physical graph.
The only remaining analytic inputs are the scalar budgets and the measured
Eulerian and pulled-back profile bounds. -/
theorem exists_inductiveEulerChild_of_actualHierarchy
    (parent : InductiveEulerStage P n activationOld) {k : Vec3}
    {hT : 0 < Tchild} {d : ParentGeometry hT parent.velocity parent.flow k}
    (b : PhysicalApproximationData d parent.pressure depth) (properties : PhysicalApproximationProperties b)
    {ψ : Vec3 → ℝ} (s : TruncatedChildStage Tchild (scheduledFrequency ^ 5) ψ b.velocity b.residual)
    {C K Cmean D ell h B Γ : ℝ} {a p bFlow : ℕ}
    (hCutoff : s.CutoffBounds (b.potential properties) depth C K)
    (hApprox : PhysicalWaveApproximationBounds parent activation
      b.velocity b.residual b.oscillation b.meanCorrection (b.potential properties) (Γ * D ^ bFlow) Cmean)
    (hInitial : 2 ≤ P.frequency 0) (hSlab : Tchild ≤ Tparent)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hKμ : K ≤ parentFrequency) (hMeanμ : Cmean ≤ parentFrequency)
    (hCstep : Γ * D ^ bFlow ≤ childFrequency ^ (1 / 32 : ℝ))
    (hLarge : max 2 ((2 * C) ^ (2 : ℕ)) ≤ nextFrequency)
    (hDom : parentFrequency ≤ D) (hell : 0 < ell) (hB : 0 ≤ B)
    (hellSize : ell⁻¹ ≤ D ^ a) (hh : h = childFrequency ^ (-1 / 2 : ℝ))
    (hk : ‖k‖ ≤ D * childFrequency)
    (hb : max a 1 + (max a 1 + p) + 1 ≤ bFlow) (hΓ : 1 + 40 * B ≤ Γ)
    (hJets : s.PulledBackProfileJetBounds parent.flow b.profileVelocity childFrequency ell h B D p) :
    ∃ child : InductiveEulerStage P (n + 1) activation,
      child.velocity = s.velocity ∧ child.pressure = s.pressure ∧
      (∀ t ∈ Icc 0 Tchild, ∀ x, ‖b.oscillation t x‖ ≤ childFrequency⁻¹) ∧
      ∀ m ≤ order, ∀ t ∈ Icc 0 Tchild,
        SpatialHolderHalf m (child.velocity t - parent.velocity t - b.oscillation t) ∧
        spatialHolderHalfNorm m (child.velocity t - parent.velocity t - b.oscillation t) ≤ childFrequency⁻¹ := by
  have hSplit (t : ℝ) (_ : t ∈ Icc 0 Tchild) :
      b.velocity t = parent.velocity t + b.oscillation t + b.meanCorrection t :=
    congrFun b.velocity_eq_parent_add_oscillation_add_mean t
  have hGraph (t : ℝ) (_ : t ∈ Icc 0 Tchild) (x : Vec3) :
      b.velocity t x = parent.velocity t x +
        transportedProfile (fun r => parent.flow r 0) k b.profileVelocity t x := rfl
  exact exists_inductiveEulerChild_of_profileJets parent s (b.potential properties) b.profileVelocity
    hCutoff hApprox hInitial hSlab hT b.time_le_one hC hK hKμ hMeanμ hCstep hLarge
    properties.velocity_smooth properties.divergence_free hSplit hGraph hDom hell hB
    hellSize hh hk hb hΓ b.profileVelocity_smooth (fun t _ => b.profileVelocity_periodic t)
    (fun t _ => b.profileVelocity_skew t) properties.profile_divergence hJets

end Scheduled

/-- Close a later step of the dependent induction from the actual graph of
the solved hierarchy and the preceding selected comparison. Let `tip` be the tip of a finite
sequence of steps `pre`, with parent of frequency `μ`, and let `λ` and `λ_next` be the next two
frequencies. Let `w` and `d` be the splitting of the gradient of the parent and the selected
pair with its crossing, let `b` be an expansion over the parent at the depth of the step with
its properties, and let `s` be a truncation of its approximate velocity at `λ ^ 5`. Assume:
the bounds of the cutoff for `s` with constants `C ≥ 0` and `0 ≤ K ≤ μ`; the Eulerian estimates
`hBounds` with the step constant `Γ * D ^ bFlow ≤ λ ^ (1/32)` and `Cmean ≤ μ`;
`exp 4 ≤ P.frequency 0`, `18 * exp 3 ≤ P.strengthConstant` and `max 2 ((2 * C) ^ 2) ≤ λ_next`; the
conditions on `D`, `ell`, `h`, `k`, `bFlow` and `Γ` of the flow lemma and the bounds `hJets` for
the pulled-back field; the oscillation vanishes up to the activation time and, where it does
not vanish, lies within `μ⁻¹` of the lattice; and on the active interval the gradient of the
approximate velocity at the origin is the gradient of the parent plus the switch times
`a ⊗ κ` of the selection plus an error at most `λ ^ (-1/3)`. Then there is a step of the
induction over `tip` whose new stage has the velocity and the pressure of `s` and whose wave
has the oscillation of `b`.

This closes the induction for a later wave: the step holds (T1) to (T3) for the new velocity
and (T4), (7.3) and (7.4) for the new wave. The proof builds the stage with
`exists_inductiveEulerChild_of_actualHierarchy`, bounds the truncation error, and assembles
the wave and the step with `InductiveEulerStep.ofPhysicalHierarchyCutoff`, which takes the
strength at the crossing from Proposition 2.6 and the first coupling from the earlier steps
of `pre`. -/
theorem exists_inductiveEulerStep_of_actualHierarchy
    {P : InductiveEulerParameters} {n : ℕ} {hLife : P.LifetimeBounds} {tip : InductiveEulerTip P n}
    (pre : InductiveEulerPrefix P hLife n tip)
    (w : MovingWaveVector.LaterPhysicalWindow tip.older.velocity tip.parent.velocity tip.wave.waveVector
      tip.wave.amplitude tip.wave.error tip.nextActivation (P.slab (n + 2) tip.nextActivation))
    (d : MovingWaveVector.LaterWaveSelection tip.parent.velocity w.physical P.comparisonConstant
      (inductionHalfLength P.frequency (n + 1)) (P.frequency (n + 2))
      (4 * Real.log (P.frequency (n + 4))) (P.frequency (n + 1) ^ 9))
    {k : Vec3} {hT : 0 < P.slab (n + 2) tip.nextActivation}
    {geom : ParentGeometry hT tip.parent.velocity tip.parent.flow k}
    (b : PhysicalApproximationData geom tip.parent.pressure
      (6 * frequencyExponent P.exponentParameter (P.order (n + 3))))
    (properties : PhysicalApproximationProperties b)
    {ψ : Vec3 → ℝ}
    (s : TruncatedChildStage (P.slab (n + 2) tip.nextActivation)
      ((P.frequency (n + 1) ^ frequencyExponent P.exponentParameter (P.order (n + 2))) ^ 5) ψ
      b.velocity b.residual)
    {C K Cmean D ell h B Γ : ℝ} {a p bFlow : ℕ}
    (hCutoff : s.CutoffBounds (b.potential properties)
      (6 * frequencyExponent P.exponentParameter (P.order (n + 3))) C K)
    (hBounds : PhysicalWaveApproximationBounds tip.parent tip.nextActivation
      b.velocity b.residual b.oscillation b.meanCorrection (b.potential properties) (Γ * D ^ bFlow) Cmean)
    (hLarge : Real.exp 4 ≤ P.frequency 0) (hStrength : 18 * Real.exp 3 ≤ P.strengthConstant)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hKμ : K ≤ P.frequency (n + 1)) (hMeanμ : Cmean ≤ P.frequency (n + 1))
    (hCstep : Γ * D ^ bFlow ≤ P.frequency (n + 2) ^ (1 / 32 : ℝ))
    (hNext : max 2 ((2 * C) ^ (2 : ℕ)) ≤ P.frequency (n + 3))
    (hDom : P.frequency (n + 1) ≤ D) (hell : 0 < ell) (hB : 0 ≤ B)
    (hellSize : ell⁻¹ ≤ D ^ a) (hh : h = P.frequency (n + 2) ^ (-1 / 2 : ℝ))
    (hk : ‖k‖ ≤ D * P.frequency (n + 2))
    (hb : max a 1 + (max a 1 + p) + 1 ≤ bFlow) (hΓ : 1 + 40 * B ≤ Γ)
    (hJets : s.PulledBackProfileJetBounds tip.parent.flow b.profileVelocity
      (P.frequency (n + 2)) ell h B D p)
    (hVanish : ∀ r ∈ Icc 0 tip.nextActivation, b.oscillation r = 0)
    (hSupport : ∀ r ∈ Icc 0 (P.slab (n + 2) tip.nextActivation), ∀ x, b.oscillation r x ≠ 0 →
      ∃ z : Fin 3 → ℤ, dist (latticeVector z) x ≤ (P.frequency (n + 1))⁻¹)
    (rawError : ℝ → Vec3 →L[ℝ] Vec3)
    (hCenter : ∀ r ∈ Icc tip.nextActivation (P.slab (n + 2) tip.nextActivation),
      fderiv ℝ (b.velocity r) 0 = fderiv ℝ (tip.parent.velocity r) 0 +
        waveSwitch tip.nextActivation w.physical.rate r •
          InnerProductSpace.rankOne ℝ (d.crossing.amplitude r) (d.crossing.waveVector r) + rawError r ∧
      ‖rawError r‖ ≤ P.frequency (n + 2) ^ (-1 / 3 : ℝ)) :
    ∃ step : InductiveEulerStep tip, step.child.velocity = s.velocity ∧ step.child.pressure = s.pressure ∧
      step.wave.oscillation = b.oscillation := by
  have hInitial : 2 ≤ P.frequency 0 := by
    have h : (2 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact h.trans hLarge
  obtain ⟨child, hChild, hPressure, hOsc, hCorrection⟩ :=
    exists_inductiveEulerChild_of_actualHierarchy tip.parent b properties s hCutoff hBounds
      hInitial (tip.next_slab_lt hLife).le hC hK hKμ hMeanμ hCstep hNext hDom hell hB
      hellSize hh hk hb hΓ hJets
  obtain ⟨hμ, _, hDepth⟩ := physicalWave_schedule (P := P) (n := n + 1) hInitial
  have hTail (r : ℝ) (hr : r ∈ Icc 0 (P.slab (n + 2) tip.nextActivation)) :
      K * s.truncationError (6 * frequencyExponent P.exponentParameter (P.order (n + 3))) r ≤
        P.frequency (n + 3) ^ (-5 : ℝ) := by
    rw [physicalWave_next_frequency (P := P) (n := n + 1)]
    apply s.truncationError_le_next hμ P.exponentParameter_ge hKμ r
    · exact spatialHolderHalf_of_contDiff_periodic
        (contDiff_spatialSlice properties.velocity_smooth hr) (properties.periodic r hr).1 _
    · simpa only [P.frequency_step (n + 1)] using hBounds.velocity_size r hr
  refine ⟨InductiveEulerStep.ofPhysicalHierarchyCutoff pre w d s child hChild hLarge hStrength
    hOsc hCorrection hVanish hSupport (b.potential properties) hCutoff
    ((le_max_left _ _).trans hDepth) hTail properties.velocity_smooth hCenter, hChild, hPressure, rfl⟩

/-- Close the base of the induction with the actual localized first wave and
the same pressure and cutoff used to establish its physical stage estimates. Let `parent` be a
stage of index zero whose velocity is the stationary shear with the tilt `tilt`, the scheduled
ratio `(4 log λ_3)⁻²`, with `|tilt| ≤ 1`, `1 ≤ 4 log λ_3` and `S_1 |B_s| ≤ 1/8`. Let `w` be the
pair of the first wave at the origin, `b` an expansion over the parent at the depth of the
first step with its properties, and `s` a truncation of its approximate velocity at `λ_1 ^ 5`.
Assume: the inequalities (7.7) and `2 ≤ λ_0`; the bounds of the cutoff for `s` with constants
`C ≥ 0` and `0 ≤ K ≤ λ_0`; the Eulerian estimates `hBounds` with the step constant
`Γ * D ^ bFlow ≤ λ_1 ^ (1/32)` and `Cmean ≤ λ_0`; `max 2 ((2 * C) ^ 2) ≤ λ_2`; the conditions of
the flow lemma and the bounds `hJets`; the oscillation lies within `λ_0⁻¹` of the lattice where
it does not vanish; the approximate velocity is the shear plus the periodized leading wave,
with an envelope of radius `radius` and `0 < 2 * radius < 1/2`, plus a remainder plus the mean
part; and the gradients at the origin of the remainder and of the mean part add up to at most
the step constant times `λ_1 ^ (-5/12)`. Then there is a base of the induction whose first stage
has the velocity and the pressure of `s`, whose stationary stage is `parent`, and whose wave
has the oscillation of `b`.

This is the case `j = 1` of the proof of Theorem 7.1, with the switch identically one and both
activation times zero. The proof builds the first stage with
`exists_inductiveEulerChild_of_actualHierarchy`, bounds the truncation error, and assembles
the base with `InductiveEulerBase.ofFirstWaveCutoff`, which takes the facts at the origin
from Lemma 6.1 in the form `FirstWaveOrigin.child_T4_center`. -/
theorem exists_inductiveEulerBase_of_actualHierarchy
    {P : InductiveEulerParameters} (parent : InductiveEulerStage P 0 0)
    {tilt radius : ℝ} {k : Vec3} {hT : 0 < P.slab 1 0}
    {geom : ParentGeometry hT parent.velocity parent.flow k}
    (b : PhysicalApproximationData geom parent.pressure
      (6 * frequencyExponent P.exponentParameter (P.order 2)))
    (properties : PhysicalApproximationProperties b)
    {ψ : Vec3 → ℝ}
    (s : TruncatedChildStage (P.slab 1 0)
      ((P.frequency 0 ^ frequencyExponent P.exponentParameter (P.order 1)) ^ 5) ψ b.velocity b.residual)
    (w : FirstWaveOrigin tilt (P.slab 1 0) (P.frequency 1))
    (hLife : P.LifetimeBounds) (hInitial : 2 ≤ P.frequency 0)
    {C K Cmean D ell h B Γ : ℝ} {a p bFlow : ℕ}
    (hCutoff : s.CutoffBounds (b.potential properties)
      (6 * frequencyExponent P.exponentParameter (P.order 2)) C K)
    (hBounds : PhysicalWaveApproximationBounds parent 0 b.velocity b.residual b.oscillation b.meanCorrection
      (b.potential properties) (Γ * D ^ bFlow) Cmean)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hKμ : K ≤ P.frequency 0) (hMeanμ : Cmean ≤ P.frequency 0)
    (hCstep : Γ * D ^ bFlow ≤ P.frequency 1 ^ (1 / 32 : ℝ))
    (hNext : max 2 ((2 * C) ^ (2 : ℕ)) ≤ P.frequency 2)
    (hDom : P.frequency 0 ≤ D) (hell : 0 < ell) (hB : 0 ≤ B)
    (hellSize : ell⁻¹ ≤ D ^ a) (hh : h = P.frequency 1 ^ (-1 / 2 : ℝ))
    (hk : ‖k‖ ≤ D * P.frequency 1)
    (hb : max a 1 + (max a 1 + p) + 1 ≤ bFlow) (hΓ : 1 + 40 * B ≤ Γ)
    (hJets : s.PulledBackProfileJetBounds parent.flow b.profileVelocity (P.frequency 1) ell h B D p)
    (hTilt : tilt = couplingRatioOfGain (4 * Real.log (P.frequency 3)))
    (hTiltSmall : |tilt| ≤ 1) (hL : 1 ≤ 4 * Real.log (P.frequency 3))
    (hParent : parent.velocity = fun _ => stationaryShear tilt)
    (hr : 0 < radius) (hCell : 2 * radius < 1 / 2)
    (hSmall : P.slab 1 0 * ‖stationaryShearGradient tilt‖ ≤ 1 / 8)
    (hSupport : ∀ τ ∈ Icc 0 (P.slab 1 0), ∀ x, b.oscillation τ x ≠ 0 →
      ∃ z : Fin 3 → ℤ, dist (latticeVector z) x ≤ (P.frequency 0)⁻¹)
    (oscillatoryRemainder : Velocity)
    (hSplit : ∀ τ ∈ Icc 0 (P.slab 1 0), b.velocity τ = stationaryShear tilt +
      localizedTransportedProfile (fun u => stationaryShearFlow tilt (-u))
        (P.frequency 1 • EuclideanSpace.single 0 1) (firstWaveLeadingProfile tilt w.scale radius h) τ +
      oscillatoryRemainder τ + b.meanCorrection τ)
    (hOsc : ∀ τ ∈ Icc 0 (P.slab 1 0), DifferentiableAt ℝ (oscillatoryRemainder τ) 0)
    (hRem : ∀ τ ∈ Icc 0 (P.slab 1 0), ‖fderiv ℝ (oscillatoryRemainder τ) 0‖ +
      ‖fderiv ℝ (b.meanCorrection τ) 0‖ ≤ (Γ * D ^ bFlow) * P.frequency 1 ^ (-5 / 12 : ℝ)) :
    ∃ base : InductiveEulerBase P, base.first.velocity = s.velocity ∧ base.first.pressure = s.pressure ∧
      base.stationary = parent ∧ base.wave.oscillation = b.oscillation := by
  have hSlab : P.slab 1 0 ≤ P.slab 0 0 := by
    rw [P.slab_succ, P.slab_zero]
    linarith [hLife.first]
  obtain ⟨child, hChild, hPressure, hOscillation, hCorrection⟩ :=
    exists_inductiveEulerChild_of_actualHierarchy parent b properties s hCutoff hBounds
      hInitial hSlab hC hK hKμ hMeanμ hCstep hNext hDom hell hB hellSize hh hk hb hΓ hJets
  obtain ⟨hμ, _, hDepth⟩ := physicalWave_schedule (P := P) (n := 0) hInitial
  have hTail (r : ℝ) (hr : r ∈ Icc 0 (P.slab 1 0)) :
      K * s.truncationError (6 * frequencyExponent P.exponentParameter (P.order 2)) r ≤
        P.frequency 2 ^ (-5 : ℝ) := by
    rw [physicalWave_next_frequency (P := P) (n := 0)]
    apply s.truncationError_le_next hμ P.exponentParameter_ge hKμ r
    · exact spatialHolderHalf_of_contDiff_periodic
        (contDiff_spatialSlice properties.velocity_smooth hr) (properties.periodic r hr).1 _
    · simpa only [P.frequency_step 0] using hBounds.velocity_size r hr
  have hFreq : 1 ≤ P.frequency 1 := by
    rw [P.frequency_step 0]
    exact one_le_pow₀ (one_le_two.trans hInitial)
  have hh₀ : 0 < h := by rw [hh]; exact Real.rpow_pos_of_pos (zero_lt_one.trans_le hFreq) _
  have hh₁ : h ≤ 1 := by rw [hh]; exact Real.rpow_le_one_of_one_le_of_nonpos hFreq (by norm_num)
  let base := InductiveEulerBase.ofFirstWaveCutoff parent child s hChild w hLife hμ hTilt hTiltSmall
    hL hParent hr hCell hh₀ hh₁ hSmall hCstep hOscillation
    (by simpa only [hChild] using hCorrection) hSupport (b.potential properties) hCutoff
    ((le_max_left _ _).trans hDepth) hTail hSplit hOsc
    (fun τ ht => (contDiff_spatialSlice properties.mean_smooth ht).differentiable (by simp) 0)
    hRem
  exact ⟨base, hChild, hPressure, rfl, rfl⟩

end

end TorusEuler
