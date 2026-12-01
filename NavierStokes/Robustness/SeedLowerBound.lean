/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Iteration.Correction.Initialization.CommonWindow
import NavierStokes.Robustness.PulseSeed
import Questions.NavierStokes

/-!
# Lower bounds for the primary pulse and for the term its time cutoff leaves

## Motivation

Question `force` (Hou's second question): where does the blowup need the force, and can the
force be removed? Each wave of the construction is switched on and off by a cutoff in time,
and the cutoff leaves a term in the equation of the wave that is kept in the residual, hence in
the force. This module asks: how large is the wave before it is cut, and so how large is that
term? The thought experiment of the site is `no-force` (remove the force). The module holds
the lower bounds for one pulse; the modules that use them reach the force.

## The idea

A pulse solves a linear ordinary differential equation in its own time, on a slot of that time.
The solution starts in the growing direction from a reference envelope, an explicit function
that is one at the middle of the slot and lies between two Gaussians in the band index away from
it. A comparison in a cone around the growing direction shows that the radial component of the
solution stays above a fixed multiple of the envelope on the whole slot. This needs the band to
be so large that the errors of the frame are small against the gap of the eigenvalue: the cone
condition. Multiplying a solution by a cutoff `ψ` gives a solution of the same equation with a
new source, `-ψ'` times the solution. The cutoff rises from zero to one on a window whose
length is a fixed part of the slot, so its derivative equals its mean slope at some point of the
window, and there the new source is at least that slope times the lower bound of the pulse.

In the paper: each oscillatory pulse of Section 7 is built from a solution of the linear pulse
equation (7.13) on a slot `[0, L_s]` of the pulse time `v`. The primary pulse of Lemma 7.4 is the
homogeneous solution that starts in the growing mode from the reference envelope `P` of (7.12);
the wave is this solution times the time cutoff `ψ` of (6.16). Lemma 7.4 compares the radial
component `x` of the uncut solution with `P` from both sides, (7.16) bounds `P` by two Gaussians,
and the term `ψ' x` that the cutoff leaves in the equation is kept in the residual (Section 7.4,
(7.40)). This module states the lower side with explicit constants. At every band `n` that
satisfies an explicit cone condition: on the whole slot, `x` is at least a fixed multiple of the
envelope, hence at least `pulseFloor`, a fixed multiple of `exp (-fastRate n²)`; and at one point
of the switch-on window the term `ψ' x` is at least `15 / (4 r0 T_g n²)` times `pulseFloor`.

## Main results

* **definition** `NavierStokes.SeedLowerBound.eigenGap`: `eigenGap lam u = λ / √(1 + (3u/2)²)`,
  a lower bound for the reference eigenvalue on the slot.
* **definition** `NavierStokes.SeedLowerBound.pulseFloor`:
  `pulseFloor M u r0 n = exp (-(E + 2C) (2 r0 T_g)) / 2 · exp (-fastRate M u r0 · n²)` with
  `C = modalConstant M u`, `E = dampingConstant M` and
  `PulseSeed.fastRate M u r0 = u · referenceMaxSlope M u · r0 · T_g / 4`.
* **definition** `NavierStokes.SeedLowerBound.ambientPrimary`: the homogeneous primary pulse of
  the first harmonic in ambient coordinates.
* **family** `NavierStokes.SeedLowerBound.radialPrimary_ge_envelope`: for a frame whose
  eigenvalue is the reference eigenvalue of `λ > 0`, `u ≥ 0`, whose coefficient is continuous on
  the slot, with modal errors at most `C / S` and damping within `E / S` of the reference
  damping, slot length `ell ≤ K S`, and `2 coneConstant (eigenGap λ u) C ≤ S`, the radial
  component of the primary pulse satisfies `primaryLower C E K · P v ≤ x v` on `[0, ell]`, where
  `primaryLower C E K = exp (-(E + 2C) K) / 2` and `P` is the reference envelope: the lower half
  of (7.21) with its constant.
* **general lemma** `NavierStokes.SeedLowerBound.exists_deriv_slotCutoff_on`: for every `ell > 0`
  the slot cutoff `ψ = GaussianTailFlat.slotCutoff ell` has derivative `15 / (2 ell)` at some point
  of the switch-on window `(ell/6, 3 ell/10)`.
* **general lemma** `NavierStokes.SeedLowerBound.cutAmbient_hasDerivAt`: for every frame, harmonic,
  initial datum, source `f` and differentiable `ψ`, at a point of the slot where the frame satisfies
  its kinematic identities and the coefficient and the source are continuous, the product of `ψ`
  and the ambient solution `W` of (7.13) solves (7.13) with the source `ψ f - ψ' W`.
  `NavierStokes.SeedLowerBound.cutPrimary_hasDerivAt` is the case of the homogeneous primary
  pulse: the cut pulse solves (7.13) with the source `-ψ' W`.
* **family** `NavierStokes.SeedLowerBound.family_radialPrimary_ge_envelope`,
  `NavierStokes.SeedLowerBound.family_radialPrimary_ge`,
  `NavierStokes.SeedLowerBound.family_exists_cutoffError_ge`: for every family
  `BasePhaseGeometry.FamilyData D h r0 u M` on large bands with `h ≥ 0`, `r0 > 0`, `M ≥ 1`,
  `0 < u ≤ M`, `1 / (2 r0) ≤ M` and `4 r0 T_g ≤ M`, every member of band `n` with
  `2 coneConstant (eigenGap (1/M) u) (modalConstant M u) ≤ n²`, every point of its carrier and
  every slot time: `primaryLower (modalConstant M u) (dampingConstant M) (2 r0 T_g) · P ≤ x`,
  hence `pulseFloor M u r0 n ≤ x`; and `ψ' x` is at least
  `15 / (4 r0 T_g n²) · pulseFloor M u r0 n` at some point of the switch-on window.
* **construction** `NavierStokes.SeedLowerBound.selected_lam_mem`,
  `NavierStokes.SeedLowerBound.selected_four_le`: the eigenvalue range `[1/M, M]` and the band
  `n ≥ 4` of every label of the selected construction
  `CorrectionInitialization.SelectedPrimary.phases`, for every budget and threshold.

## Relations

* Uses the two-sided comparison of Lemma 7.4 in the default library,
  `NavierStokes.PrimaryODE.primary_bounds`, the derivative of the ambient solution
  `PrimaryODE.ambientSolution_hasDerivAt`, and the Gaussian bound
  `NavierStokes.PulseSeed.le_envelope` of the envelope.
* Inside the module: `radialPrimary_ge_envelope` is the lower half of
  `NavierStokes.PrimaryODE.primary_bounds` with the gap `eigenGap`.
  `family_radialPrimary_ge_envelope` is `radialPrimary_ge_envelope` for the frames of a family.
  `family_radialPrimary_ge` follows from it and `pulseFloor_le`. `family_exists_cutoffError_ge`
  follows from `family_radialPrimary_ge` and `exists_deriv_slotCutoff_on`.
  `cutPrimary_hasDerivAt` is the case of `cutAmbient_hasDerivAt` with source zero.
* Used later: `NavierStokes.GaussianError.normalizedPulse_ge_envelope` is
  `family_radialPrimary_ge_envelope` for the pulses of the selected construction. From it
  `NavierStokes.GaussianError.norm_nativeGaussian_zero_ge` bounds the cutoff error of stage zero
  from below, and `NavierStokes.StageOscillation.exists_physical_oscillation_ge` and
  `NavierStokesR3.exists_gapped_flow_force_not_gevrey` reach the residual of every stage and the
  force. `NavierStokes.Amplification.family_seed_ratio` uses `family_radialPrimary_ge`.
  `NavierStokes.PhysicalOscillation.exists_goodPoint_graph_near` uses
  `exists_deriv_slotCutoff_on`. `NavierStokes.SlotScale.selected_lam_mul_length_ge` uses
  `selected_lam_mem`.

## What stays open

These are lower bounds for the radial component of one normalized, uncut pulse and for the term
`ψ' x` of its linear pulse equation. They are not lower bounds for the force of the constructed
flow: that the force contains this term, uncancelled by the other terms of the residual and by
the later correction stages, is not proved here. `NavierStokes.StageOscillation` proves it for
the residual of every stage, and `NavierStokes.StageWindow` for the force of a flow with a
waiting schedule of cutoff scales. The wave multiplies the normalized pulse by
`PartitionedCovariance.amplitude`, which is not bounded in this file
(`NavierStokes.GaussianError` bounds it from below). The cone condition `2 coneConstant … ≤ n²`
is explicit in `M` and `u`; it holds from some band on (`exists_band_threshold`), and that band
is not computed here. That the Gaussian error stored by stage zero
(`SelectedInitialExcluded.nativeGaussian`) is the source `-ψ' W` of `cutPrimary_hasDerivAt` is
not stated as a theorem: both are `ψ'` times the uncut pulse by their definitions. That a label
of a given band exists is not proved here (`NavierStokes.ResidualOscillation.exists_label_mask`
gives, in every large band, a label that is active in the chart of that band). The constants `M`
and `u` of the selected construction are chosen, not computed, so `pulseFloor` is a formula in
them and is not numerically computed.

## Implementation notes

`PrimaryCovarianceBounds.canonicalPrimaryPulse_bounds` already compares the canonical pulse with
Gaussians from both sides, for a given eigenvalue gap and given Gaussian rates, which the
covariance bounds obtain by compactness. Here the gap is `eigenGap` and the rate is that of
`GaussianEnvelope.reference_gaussian_bounds`, so every constant is a formula in `M`, `u`, `r0`
and `T_g`. The product rule is stated for the ambient solution, through
`PrimaryODE.ambientSolution_hasDerivAt`. The library calls the right-hand side `f` of (7.13) a
forcing (`PrimaryODE.FrameData.forcing`); it is the source of the linear pulse equation and not
the force of the flow.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The cutoff `ψ` of (6.16); Proposition 7.2 and Lemma 7.4: the envelope (7.12), the pulse
  equation (7.13), the Gaussian bounds (7.16) and the bounds (7.21); Section 7.4: the cutoff
  residual (7.40).
-/

open NavierStokes.PhaseCalculus (Slow)

noncomputable section

namespace NavierStokes.SeedLowerBound

open Set
open scoped InnerProductSpace

/-! ## The eigenvalue gap and the Gaussian exponent -/

/-- The number `λ / √(1 + (3u/2)²)`. On the slot the reference eigenvalue is `λ / √(1 + s²)`
with slot magnitude `s ∈ [u/2, 3u/2]`, so this is a lower bound for it
(`eigenGap_le_referenceEigenvalue`). -/
def eigenGap (lam u : ℝ) : ℝ := lam / Real.sqrt (1 + (3 * u / 2) ^ 2)

/-- The gap is positive for `λ > 0`. -/
theorem eigenGap_pos {lam : ℝ} (hlam : 0 < lam) (u : ℝ) : 0 < eigenGap lam u :=
  div_pos hlam (PulseGrowth.radius_pos _)

/-- The gap is nondecreasing in `λ`. -/
theorem eigenGap_mono {lam lam' : ℝ} (h : lam ≤ lam') (u : ℝ) :
    eigenGap lam u ≤ eigenGap lam' u :=
  div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

/-- For `λ ≥ 0`, `u ≥ 0` and `ell > 0`, the reference eigenvalue is at least the gap on the slot
`[0, ell]`. -/
theorem eigenGap_le_referenceEigenvalue {lam u ell v : ℝ} (hlam : 0 ≤ lam) (hu : 0 ≤ u)
    (hell : 0 < ell) (hv : v ∈ Icc 0 ell) :
    eigenGap lam u ≤ ViscousPropagator.referenceEigenvalue lam u ell v := by
  have hs := GaussianEnvelope.slotMagnitude_mem_interval hu hv
  have hs0 := PulseGrowth.slotMagnitude_nonneg hu hell hv.1
  apply div_le_div_of_nonneg_left hlam (PulseGrowth.radius_pos _)
  apply Real.sqrt_le_sqrt
  nlinarith [hs.2]

/-- The cone constant is nonincreasing in the gap. -/
theorem coneConstant_anti {g g' C : ℝ} (hg : 0 < g) (hgg : g ≤ g') (hC : 0 ≤ C) :
    GrowingMode.coneConstant g' C ≤ GrowingMode.coneConstant g C := by
  unfold GrowingMode.coneConstant
  exact div_le_div_of_nonneg_left (by positivity) hg hgg

/-! ## The slot cutoff -/

/-- For `ell > 0`, the slot cutoff `ψ` rises from `0` at `ell/6` to `1` at `3 ell/10`, so
`ψ' = 15 / (2 ell)` at some point of the switch-on window `(ell/6, 3 ell/10)`.

Why it matters: at this point the term `ψ' x` that the cutoff leaves is `15 / (2 ell)` times the
pulse, so a lower bound for the pulse gives one for the term.
Proof idea: the mean value theorem on `[ell/6, 3 ell/10]`. -/
theorem exists_deriv_slotCutoff_on {ell : ℝ} (hell : 0 < ell) :
    ∃ v ∈ Ioo (ell / 6) (3 * ell / 10),
      deriv (GaussianTailFlat.slotCutoff ell) v = 15 / (2 * ell) := by
  have hdiff : Differentiable ℝ (GaussianTailFlat.slotCutoff ell) :=
    (GaussianTailFlat.slotCutoff_contDiff ell).differentiable (by simp)
  obtain ⟨v, hv, hd⟩ := exists_deriv_eq_slope (GaussianTailFlat.slotCutoff ell)
    (show ell / 6 < 3 * ell / 10 by linarith) hdiff.continuous.continuousOn
    hdiff.differentiableOn
  have h0 : GaussianTailFlat.slotCutoff ell (ell / 6) = 0 :=
    GaussianTailFlat.slotCutoff_zero hell (by rw [abs_of_nonpos (by linarith)]; linarith)
  have h1 : GaussianTailFlat.slotCutoff ell (3 * ell / 10) = 1 :=
    GaussianTailFlat.slotCutoff_one hell (by rw [abs_of_nonpos (by linarith)]; linarith)
  refine ⟨v, hv, ?_⟩
  rw [hd, h0, h1, div_eq_div_iff (by linarith) (by positivity)]
  ring

/-! ## The cut pulse in ambient coordinates -/

section Ambient

variable {Q : Type} [NormedAddCommGroup Q] {a b : ℝ}

/-- The homogeneous primary pulse of the first harmonic in ambient coordinates: the ambient
reconstruction of `PrimaryODE.primary`, which starts from the profile `P` in the growing mode. -/
def ambientPrimary (hab : a ≤ b) (d : PrimaryODE.FrameData Q) (P : Q × ℝ → ℝ) (p : Q)
    (v : ℝ) : ℝ^3 :=
  PrimaryODE.ambientSolution hab d 1 (PrimaryODE.primarySeed a P) (fun _ ↦ 0) p v

/-- The base action of (7.6) commutes with multiplication by a scalar. -/
private theorem baseAction_smul (F : ℝ) (g : ℝ^2) (c : ℝ) (t : ℝ^3) :
    MovingFrameODE.baseAction F g (c • t) = c • MovingFrameODE.baseAction F g t := by
  ext i
  fin_cases i <;>
    simp [MovingFrameODE.baseAction, MovingFrameODE.pack, MovingFrameODE.tail,
      MovingFrameODE.unitTheta] <;> ring

/-- For a vector `t` tangent to `n`, the projected right-hand side of (7.13) at `s • t` with
source `s • f - s' • t` is `s` times the projected right-hand side at `t` with source `f`,
plus `s' • t`. -/
private theorem projectedRhs_cut {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n n' t Kt f : E) (δ s s' : ℝ) (ht : ⟪n, t⟫_ℝ = 0) :
    TangentProjection.projectedRhs n n' (s • t) (s • Kt) (s • f - s' • t) δ =
      s • TangentProjection.projectedRhs n n' t Kt f δ + s' • t := by
  simp only [TangentProjection.projectedRhs, TangentProjection.tangentProj, inner_smul_right,
    inner_sub_right, ht, mul_zero, sub_zero]
  module

/-- **The cut pulse solves the pulse equation with the cutoff error as source.** Let `W` be the
ambient solution of the pulse equation (7.13) of harmonic `j` on `[a, b]` with initial datum `x₀`
and source `f`, at a point `p` of a set `U` on which the coefficient and the source are
continuous along the slot and where the frame satisfies its kinematic identities, and let `ψ`
have derivative `ψ'` at `v ∈ [a, b]`. Then `ψ W` has at `v` the derivative that (7.13) prescribes
for the source `ψ v • f - ψ' • W v`.

Why it matters: it names the term that a cutoff in time leaves in the pulse equation, for every
source.
Proof idea: the product rule. The solution is tangent to the frame normal, and the right-hand
side of (7.13) is linear in the solution, so the factor `ψ` passes through it. -/
theorem cutAmbient_hasDerivAt (hab : a ≤ b) (d : PrimaryODE.FrameData Q) (j : ℤ)
    (x₀ : Q → PrimaryODE.State) (f : Q × ℝ → ℝ^3) {U : Set Q}
    (hA : ContinuousOn (d.coefficient j) (U ×ˢ Icc a b))
    (hf : ContinuousOn (d.forcing f) (U ×ˢ Icc a b))
    {p : Q} (hp : p ∈ U) (hk : d.Kinematics p (Icc a b)) {v : ℝ} (hv : v ∈ Icc a b)
    {ψ : ℝ → ℝ} {ψ' : ℝ} (hψ : HasDerivAt ψ ψ' v) :
    HasDerivAt (fun t ↦ ψ t • PrimaryODE.ambientSolution hab d j x₀ f p t)
      (TangentProjection.projectedRhs (d.normal (p, v)) (d.normalMotion (p, v))
        (ψ v • PrimaryODE.ambientSolution hab d j x₀ f p v)
        (MovingFrameODE.baseAction (d.F (p, v)) (d.shear (p, v))
          (ψ v • PrimaryODE.ambientSolution hab d j x₀ f p v))
        (ψ v • f (p, v) - ψ' • PrimaryODE.ambientSolution hab d j x₀ f p v)
        (d.damping j (p, v))) v := by
  have hW := PrimaryODE.ambientSolution_hasDerivAt hab d j x₀ f hA hf hp hk hv
  have htan : ⟪d.normal (p, v), PrimaryODE.ambientSolution hab d j x₀ f p v⟫_ℝ = 0 :=
    d.ambient_tangent (p, v) _
  rw [baseAction_smul, projectedRhs_cut _ _ _ _ _ _ _ _ htan]
  exact hψ.smul hW

/-- **The cut primary pulse fails the pulse equation by `ψ'` times the pulse.** Under the
hypotheses of `cutAmbient_hasDerivAt` on the frame, the product of a differentiable cutoff `ψ`
and the homogeneous primary pulse `W = ambientPrimary` has at `v ∈ [a, b]` the derivative that
(7.13) prescribes for the source `-ψ' • W v`: this is the term `ψ' t` of (7.40).

Why it matters: `-ψ' W` is the cutoff error of the primary pulse, the term whose size the lower
bounds of this module control.
Proof idea: `cutAmbient_hasDerivAt` with the source zero. -/
theorem cutPrimary_hasDerivAt (hab : a ≤ b) (d : PrimaryODE.FrameData Q) (P : Q × ℝ → ℝ)
    {U : Set Q} (hA : ContinuousOn (d.coefficient 1) (U ×ˢ Icc a b))
    {p : Q} (hp : p ∈ U) (hk : d.Kinematics p (Icc a b)) {v : ℝ} (hv : v ∈ Icc a b)
    {ψ : ℝ → ℝ} {ψ' : ℝ} (hψ : HasDerivAt ψ ψ' v) :
    HasDerivAt (fun t ↦ ψ t • ambientPrimary hab d P p t)
      (TangentProjection.projectedRhs (d.normal (p, v)) (d.normalMotion (p, v))
        (ψ v • ambientPrimary hab d P p v)
        (MovingFrameODE.baseAction (d.F (p, v)) (d.shear (p, v))
          (ψ v • ambientPrimary hab d P p v))
        (-(ψ' • ambientPrimary hab d P p v)) (d.damping 1 (p, v))) v := by
  have hf : ContinuousOn (d.forcing (fun _ ↦ 0)) (U ×ˢ Icc a b) := by
    simpa only [PrimaryODE.FrameData.forcing_zero_function] using
      (continuousOn_const : ContinuousOn (fun _ : Q × ℝ ↦ (0 : PrimaryODE.State))
        (U ×ˢ Icc a b))
  simpa only [ambientPrimary, smul_zero, zero_sub] using
    cutAmbient_hasDerivAt hab d 1 (PrimaryODE.primarySeed a P) (fun _ ↦ 0) hA hf hp hk hv hψ

end Ambient

/-! ## The pulse on one slot -/

section Pulse

variable {Q : Type} [NormedAddCommGroup Q] {ell lam u : ℝ}
  (hell : 0 < ell) (hlam : 0 < lam) (hu : 0 ≤ u)
  (d : PrimaryODE.FrameData Q) {U : Set Q}
  (hA : ContinuousOn (d.coefficient 1) (U ×ˢ Icc 0 ell)) {p : Q} (hp : p ∈ U)
  {S C E K : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hS : 0 < S)
  (hlarge : 2 * GrowingMode.coneConstant (eigenGap lam u) C ≤ S) (hslot : ell ≤ K * S)
  (heigen : ∀ v ∈ Icc 0 ell,
    d.eigenvalue (p, v) = ViscousPropagator.referenceEigenvalue lam u ell v)
  (herr : ∀ v ∈ Icc 0 ell,
    |d.error11 (p, v)| ≤ C / S ∧ |d.error12 (p, v)| ≤ C / S ∧
    |d.error21 (p, v)| ≤ C / S ∧ |d.error22 (p, v)| ≤ C / S)
  (hvisc : ∀ v ∈ Icc 0 ell,
    |d.viscosity (p, v) - ViscousPropagator.referenceViscosity lam u ell v| ≤ E / S)

include hlam hu hA hp hC hE hS hlarge hslot heigen herr hvisc

/-- **The pulse is at least a fixed multiple of its envelope.** Let the frame `d` have, at the
point `p` and on the slot `[0, ell]`, a continuous coefficient, the reference eigenvalue of
`λ > 0`, `u ≥ 0`, modal errors at most `C / S` and damping within `E / S` of the reference
damping, with `C ≥ 0`, `E ≥ 0`, `S > 0`, `ell ≤ K S` and `2 coneConstant (eigenGap λ u) C ≤ S`.
Then the radial component `x` of the primary pulse started from the reference envelope `P`
satisfies `primaryLower C E K · P v ≤ x v` for every `v ∈ [0, ell]`, with
`primaryLower C E K = exp (-(E + 2C) K) / 2`. This is the lower half of (7.21) with its
constant.

Why it matters: the lower bounds of this folder for the cutoff error, for the residual of the
stages and for the force all start from this bound for one pulse.
Proof idea: the two-sided comparison `PrimaryODE.primary_bounds` of the library (Lemma 7.4),
with the gap `eigenGap λ u`, which is a lower bound for the reference eigenvalue on the slot.
The envelope enters through its equation `P' = (λ - d_ref) P`. -/
@[answers force : family]
theorem radialPrimary_ge_envelope {v : ℝ} (hv : v ∈ Icc 0 ell) :
    PrimaryCovarianceBounds.primaryLower C E K * PrimaryPulseBounds.referenceP lam u ell v ≤
      PrimaryODE.radialPrimary hell.le d
        (fun z ↦ PrimaryPulseBounds.referenceP lam u ell z.2) p v := by
  have hdP (t : ℝ) (ht : t ∈ Icc 0 ell) :
      HasDerivAt (PrimaryPulseBounds.referenceP lam u ell)
        ((d.eigenvalue (p, t) - ViscousPropagator.referenceViscosity lam u ell t) *
          PrimaryPulseBounds.referenceP lam u ell t) t := by
    rw [heigen t ht]
    exact PrimaryPulseBounds.referenceP_hasDerivAt lam u ell t
  exact (PrimaryODE.primary_bounds hell.le d
    (fun z ↦ PrimaryPulseBounds.referenceP lam u ell z.2) hA hp (eigenGap_pos hlam u) hC hE hS
    hlarge (by simpa only [sub_zero] using hslot)
    (ViscousPropagator.referenceViscosity lam u ell)
    (fun t ht ↦ by
      rw [heigen t ht]
      exact eigenGap_le_referenceEigenvalue hlam.le hu hell ht) herr hvisc
    (fun t _ ↦ PrimaryPulseBounds.referenceP_pos lam u ell t) hdP v hv).2.1

end Pulse

/-! ## The pulses of a phase family -/

/-- The lower bound of a pulse of band `n`, for eigenvalues in `[1/M, M]`, schedule magnitude `u`
and slot radius `r0`: `primaryLower (modalConstant M u) (dampingConstant M) (2 r0 T_g)` times
`exp (-PulseSeed.fastRate M u r0 · n²)`. -/
def pulseFloor (M u r0 : ℝ) (n : ℕ) : ℝ :=
  PrimaryCovarianceBounds.primaryLower (BasePhaseGeometry.modalConstant M u)
    (BasePhaseGeometry.dampingConstant M) (2 * r0 * ChartScales.Tg) *
    Real.exp (-PulseSeed.fastRate M u r0 * ChartScales.S n)

/-- **The floor is below the multiple of the envelope.** For an eigenvalue `0 < lam ≤ M`,
`r₀ > 0`, `h ≥ 0`, a band `n ≥ 4` with slot length `L_s` and every slot time `v ∈ [0, L_s]`,
`pulseFloor M u r₀ n ≤ primaryLower (modalConstant M u) (dampingConstant M) (2 r₀ T_g) · P v`,
with `P` the reference envelope of eigenvalue `lam`. -/
theorem pulseFloor_le {lam u r0 h M : ℝ} {n : ℕ} (hlam : 0 < lam) (hlamM : lam ≤ M)
    (hr : 0 < r0) (hh : 0 ≤ h) (hn : 4 ≤ n) {v : ℝ}
    (hv : v ∈ Icc 0 (ChartScales.slotLength r0 h n)) :
    pulseFloor M u r0 n ≤
      PrimaryCovarianceBounds.primaryLower (BasePhaseGeometry.modalConstant M u)
          (BasePhaseGeometry.dampingConstant M) (2 * r0 * ChartScales.Tg) *
        PrimaryPulseBounds.referenceP lam u (ChartScales.slotLength r0 h n) v := by
  have hP := PulseSeed.le_envelope (u := u) hlam hr hh hn (b := 1 / 2) hv
    (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have hmono := mul_le_mul_of_nonneg_right (PulseSeed.fastRate_mono (u := u) hr.le hlamM)
    (sq_nonneg (n : ℝ))
  unfold pulseFloor
  refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) hP)
    (PrimaryCovarianceBounds.primaryLower_pos _ _ _).le
  simp only [ChartScales.S]
  linarith

/-- The lower bound is positive. -/
theorem pulseFloor_pos (M u r0 : ℝ) (n : ℕ) : 0 < pulseFloor M u r0 n :=
  mul_pos (PrimaryCovarianceBounds.primaryLower_pos _ _ _) (Real.exp_pos _)

/-- The band condition of `family_radialPrimary_ge` holds from some band on, which depends on
`M` and `u` only. -/
theorem exists_band_threshold (M u : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2 * GrowingMode.coneConstant (eigenGap (1 / M) u) (BasePhaseGeometry.modalConstant M u) ≤
        ChartScales.S n :=
  (PrimaryCovarianceBounds.eventually_slow_large _).imp fun _ h ↦ h.2

section Family

open BasePhaseGeometry

variable {ι : Type*} {D : PhaseJetBounds.Domain ι Slow} {h r0 u M : ℝ}
  (a : FamilyData D h r0 u M)
  (hh : 0 ≤ h) (hr : 0 < r0) (hM : 1 ≤ M) (hu : 0 < u) (huM : u ≤ M)
  (hL : 1 / (2 * r0) ≤ M) (hslot : 4 * r0 * ChartScales.Tg ≤ M)
  (hlarge : ∀ i, LargeBand h M u (a.band i))

include hh hr hM hu huM hL hslot hlarge

/-- **The pulses of a family relative to their envelopes.** Let `a` be a phase family
`FamilyData D h r0 u M` on large bands, with `h ≥ 0`, `r0 > 0`, `M ≥ 1`, `0 < u ≤ M`,
`1 / (2 r0) ≤ M` and `4 r0 T_g ≤ M`. For a member `i` of band `n = a.band i` with
`2 coneConstant (eigenGap (1/M) u) (modalConstant M u) ≤ n²`, the radial component `x` of the
primary pulse satisfies, at every point `p` of the carrier and every slot time
`v ∈ [0, a.length i]`,
`primaryLower (modalConstant M u) (dampingConstant M) (2 r0 T_g) · P v ≤ x v`, with `P` the
reference envelope of the member.

Why it matters: this is the form used for the pulses of the selected construction
(`NavierStokes.GaussianError.normalizedPulse_ge_envelope`).
Proof idea: `radialPrimary_ge_envelope` for the frame of the member. The family supplies the
error bounds with `S = n²`, and the gap of the member is at least `eigenGap (1/M) u`. -/
theorem family_radialPrimary_ge_envelope (i : ι) {p : Slow} (hp : p ∈ D.carrier i)
    (hband : 2 * GrowingMode.coneConstant (eigenGap (1 / M) u) (modalConstant M u) ≤
      ChartScales.S (a.band i))
    {v : ℝ} (hv : v ∈ Icc 0 (a.length i)) :
    PrimaryCovarianceBounds.primaryLower (modalConstant M u) (dampingConstant M)
        (2 * r0 * ChartScales.Tg) *
        PrimaryPulseBounds.referenceP (a.lam i) u (a.length i) v ≤
      PrimaryODE.radialPrimary (a.length_pos hr i).le (a.frame i)
        (fun z ↦ PrimaryPulseBounds.referenceP (a.lam i) u (a.length i) z.2) p v := by
  have hlen := a.length_pos hr i
  have hlam := a.lambda_pos hM i
  have hcst := error_constants_nonneg (u := u) hM
  have hS : 0 < ChartScales.S (a.band i) := by
    rw [← a.scale_eq i]
    exact zero_lt_one.trans_le (D.one_le_scale i)
  have hslotL : a.length i ≤ 2 * r0 * ChartScales.Tg * ChartScales.S (a.band i) :=
    (ChartScales.slotLength_bounds r0 h hr.le hh (hlarge i).four_le).2
  have hcone : 2 * GrowingMode.coneConstant (eigenGap (a.lam i) u) (modalConstant M u) ≤
      ChartScales.S (a.band i) :=
    (mul_le_mul_of_nonneg_left (coneConstant_anti
      (eigenGap_pos (one_div_pos.2 (zero_lt_one.trans_le hM)) u)
      (eigenGap_mono (a.lambda_bound i).1 u) hcst.2.1) (by norm_num)).trans hband
  exact radialPrimary_ge_envelope hlen hlam hu.le (a.frame i)
    (PrimaryTargetBounds.coefficient_continuous a hh hr hM hu huM hL hslot hlarge i) hp
    hcst.2.1 hcst.2.2 hS hcone hslotL (fun _ _ ↦ rfl)
    (fun t ht ↦ by
      simpa only [a.scale_eq i] using a.modal_errors hh hr hu huM hL hslot i (hlarge i) hp
        (a.interval_subset_slot hr i ht))
    (fun t ht ↦ by
      simpa only [a.scale_eq i] using a.damping_error hh hr hu huM hL hslot i (hlarge i) hp
        (a.interval_subset_slot hr i ht)) hv

/-- **Lower bound `pulseFloor` for the radial component of the pulses of a family.** Under the
hypotheses of `family_radialPrimary_ge_envelope`, `pulseFloor M u r0 n ≤ x v` at every point `p`
of the carrier and every slot time `v ∈ [0, a.length i]`, that is
`primaryLower (modalConstant M u) (dampingConstant M) (2 r0 T_g) · exp (-fastRate M u r0 · n²)
≤ x v`, with `fastRate = PulseSeed.fastRate`.

Why it matters: the bound no longer contains the envelope. It is an explicit Gaussian in the
band index.
Proof idea: `family_radialPrimary_ge_envelope` and `pulseFloor_le`. -/
theorem family_radialPrimary_ge (i : ι) {p : Slow} (hp : p ∈ D.carrier i)
    (hband : 2 * GrowingMode.coneConstant (eigenGap (1 / M) u) (modalConstant M u) ≤
      ChartScales.S (a.band i))
    {v : ℝ} (hv : v ∈ Icc 0 (a.length i)) :
    pulseFloor M u r0 (a.band i) ≤
      PrimaryODE.radialPrimary (a.length_pos hr i).le (a.frame i)
        (fun z ↦ PrimaryPulseBounds.referenceP (a.lam i) u (a.length i) z.2) p v := by
  exact (pulseFloor_le (a.lambda_pos hM i) (a.lambda_bound i).2 hr hh (hlarge i).four_le hv).trans
    (family_radialPrimary_ge_envelope a hh hr hM hu huM hL hslot hlarge i hp hband hv)

/-- **The cutoff error of a pulse of a family at band `n`.** Under the hypotheses of
`family_radialPrimary_ge`, there is a point `v` of the switch-on window
`(a.length i / 6, 3 a.length i / 10)` where the slot cutoff has derivative
`15 / (2 a.length i)` and `ψ' v · x v` is at least `15 / (4 r0 T_g n²) · pulseFloor M u r0 n`.

Why it matters: this bounds from below the term `ψ' x` that the time cutoff leaves, at one
slot time of every such pulse.
Proof idea: the point of `exists_deriv_slotCutoff_on`, the bound `family_radialPrimary_ge` at
that point, and `a.length i ≤ 2 r0 T_g n²`. -/
theorem family_exists_cutoffError_ge (i : ι) {p : Slow} (hp : p ∈ D.carrier i)
    (hband : 2 * GrowingMode.coneConstant (eigenGap (1 / M) u) (modalConstant M u) ≤
      ChartScales.S (a.band i)) :
    ∃ v ∈ Ioo (a.length i / 6) (3 * a.length i / 10),
      deriv (GaussianTailFlat.slotCutoff (a.length i)) v = 15 / (2 * a.length i) ∧
      15 / (4 * r0 * ChartScales.Tg * ChartScales.S (a.band i)) * pulseFloor M u r0 (a.band i) ≤
        deriv (GaussianTailFlat.slotCutoff (a.length i)) v *
          PrimaryODE.radialPrimary (a.length_pos hr i).le (a.frame i)
            (fun z ↦ PrimaryPulseBounds.referenceP (a.lam i) u (a.length i) z.2) p v := by
  have hlen := a.length_pos hr i
  obtain ⟨v, hv, hd⟩ := exists_deriv_slotCutoff_on hlen
  refine ⟨v, hv, hd, ?_⟩
  have hx := family_radialPrimary_ge a hh hr hM hu huM hL hslot hlarge i hp hband
    (v := v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hslotL : a.length i ≤ 2 * r0 * ChartScales.Tg * ChartScales.S (a.band i) :=
    (ChartScales.slotLength_bounds r0 h hr.le hh (hlarge i).four_le).2
  have hpre : 15 / (4 * r0 * ChartScales.Tg * ChartScales.S (a.band i)) ≤
      15 / (2 * a.length i) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos two_pos hlen) (by linarith)
  rw [hd]
  exact mul_le_mul hpre hx (pulseFloor_pos _ _ _ _).le
    (div_pos (by norm_num) (mul_pos two_pos hlen)).le

end Family

/-! ## The pulses of the selected construction -/

section Selected

open CorrectionInitialization

/-- On the unit slot, the first component of the normalized pulse is the radial component of the
primary pulse at the rescaled time `ell θ`. -/
theorem normalizedPulse_apply_zero {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {d : PrimaryODE.FrameData Q} {lam u ell : ℝ} (hell : 0 < ell) (U : Set Q)
    (hA : ContinuousOn (d.coefficient 1) (U ×ˢ Icc 0 ell)) {p : Q} (hp : p ∈ U) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    PrimaryPulseBounds.normalizedPulse d lam u ell (p, θ) 0 =
      PrimaryODE.radialPrimary hell.le d
        (fun z ↦ PrimaryPulseBounds.referenceP lam u ell z.2) p (ell * θ) := by
  have ht : ell * θ ∈ Icc 0 ell := ⟨mul_nonneg hell.le hθ.1, by nlinarith [hθ.2]⟩
  simp only [PrimaryPulseBounds.normalizedPulse]
  rw [PrimaryPulseBounds.fundamental_eq_primary hell U hA hp ht]
  rfl

/-- The eigenvalue of every label of the selected construction lies in `[1/M, M]`, with `M` the
constant of the prepared geometry, for every budget `B`, threshold `N0` and column `j`.

Why it matters: the bounds for the pulses of a family ask for eigenvalues in `[1/M, M]`.
Proof idea: the eigenvalue bound of the phase family of the prepared geometry. -/
theorem selected_lam_mem (B N0 : ℕ) (j : Fin 2) (L : SelectedPrimary.Label B N0) :
    1 / (SelectedPrimary.choice B N0).prepared.M ≤ (SelectedPrimary.phases B N0 j).lam L ∧
      (SelectedPrimary.phases B N0 j).lam L ≤ (SelectedPrimary.choice B N0).prepared.M :=
  (PrimaryGeometryAssembly.family SelectedPrimary.certificate SelectedPrimary.modulation
    (SelectedPrimary.choice B N0).prepared j).lambda_bound L

/-- Every label of the selected construction has band at least `4`, for every budget `B` and
threshold `N0`.

Why it matters: the bounds for the slot length hold from band four on.
Proof idea: every label lies in a large band of the prepared geometry. -/
theorem selected_four_le (B N0 : ℕ) (L : SelectedPrimary.Label B N0) :
    4 ≤ BaseChartJets.cellBand L :=
  ((SelectedPrimary.choice B N0).prepared.large _ L.property).four_le

end Selected

end NavierStokes.SeedLowerBound
