/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalSelectedRelayTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.SelectedLinearEstimates
public import Euler.Torus.Terminal.HierarchyRelayReadout
public import Euler.Torus.Terminal.HierarchyTime

/-!
# The divergence correction and the relay term of the expansion in the time norms

The divergence correction of a profile and the relay term of each level gain a factor `λ⁻¹` at the
cost of one order, also with time derivatives.
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedLinearTimeEstimates` proves
this in the weighted norms with the constant `L`, if the seven relay coefficients are at most `K`
and `terminalWaveRelayTimeOrderCost n * K^2 ≤ L`. It rests on
`TorusEuler.HierarchyTwistedProfile.construct_relayAtLevel_eq_waveRelayAt`, which writes the relay
term of the levels `2` to `P+1` as an explicit expression in the profile and the source of the level
below. `Euler.Torus.Terminal.ScheduledProfileBounds` applies it.

## Motivation

Lemma 5.5 of the paper has two bounds. The divergence correction `C[V]` of a transverse profile
is at most `λ⁻¹` times the profile at one more order (5.31), and so is the relay term
`(∂ₜ + M) C[V] + d𝗽`, with the source of `V` added on the right (5.32). The relay term is what
level `p - 1` of the expansion passes to the source of level `p`, and at the level `P + 1` it is
the linear part of the remainder. Do the two bounds hold for the time derivatives? The auxiliary
note on terminal smoothness uses this in Section 2, in the paragraph on the sources and the
expansion, where the oscillatory sources are differentiated in time in the expression that the
proof of Lemma 5.5 gives for the relay term. This module proves (5.31) and (5.32) in the weighted
norms `J_q` of the note, for the expansion over any parent geometry and at all levels up to
`P + 1`. The module serves the auxiliary theorem on terminal smoothness, not Theorem 1.1.

## The idea

By its definition the relay term contains the time derivative of the divergence correction. The
proof of Lemma 5.5 removes it. The correction is the curl `d × Q[V]` of a potential, and by (5.33)
the time derivative of `Q[V]` is a phase primitive of an expression in `V` and in the source `f`
of the transverse equation that `V` solves. With (5.16) for the pressure, the relay term becomes
an explicit expression in `V` and `f`: products with the seven coefficients of the relay, phase
primitives and one label derivative. The first theorem of this module proves that the relay
term of every level of the expansion is this expression in the profile and the source of the
level below. At level two the profile is the leading one, whose equation has no source, and the
term that the time cutoff leaves is subtracted separately.

For an expression of this form the time derivatives are easy to bound. A phase primitive and a
label derivative commute with the time derivative and cost one order. A product with a
coefficient costs the `J_q` norm of the coefficient, by the convolution inequality for the
factorial weights. The factor `λ⁻¹` is the one of the potential. The weight `1/γ` of the weighted
norm depends on the time only and multiplies each time derivative after it is taken, so it
passes through all these steps.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile.waveRelayPrecedingForce`: the source of the
  transverse equation of level `p - 1`, as it enters the relay term of level `p`: zero for
  `p = 2`, and for `p ≥ 3` the source `f + f^S` of (5.27) and (5.28) at the level `p - 1`.
* **family** `TorusEuler.HierarchyTwistedProfile.construct_relayAtLevel_eq_waveRelayAt`: for the
  profiles that a finite solver builds over coefficients `G`, `M`, `κ` that are independent of the
  phase, with `κ ≠ 0`, `∂ₜG = -G M` and `∂ₜκ = -Mᵀκ`, from a leading profile that solves its
  equation with the term of the time cutoff as source, and for `2 ≤ p ≤ P + 1`: the profile of
  level `p - 1` and its source have zero phase average, and the relay term of level `p` equals
  the explicit expression `waveRelayAt` in them, at every time, label and phase.
* **lemma** `TorusEuler.HierarchyTwistedProfile.timeJetSeminorm_waveRelay_le_of_eval`: if a
  profile `r` equals `waveRelayAt G M κ v f` for profiles `v`, `f` of zero phase average, and the
  seven coefficients of the relay are at most `K` in `J_q`, then for every bounded weight in time
  the `J_q` norm of order `n` of `r` is at most
  `terminalWaveRelayTimeOrderCost n · K² · λ⁻¹` times the sum of the `J_q` norms of order `n + 1` of
  `v` and `f`.
* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedLinearTimeEstimates`: for
  the expansion of depth `P` over a parent geometry, if the seven coefficients of the relay are
  at most `K` in `J_q` and `terminalWaveRelayTimeOrderCost n · K² ≤ L`, then in the weighted `J_q`:
  the divergence correction of every profile of zero phase average is at most `L λ⁻¹` times the
  profile at the order `n + 1`, and the relay term of each level `i` with `2 ≤ i ≤ P + 1` is at
  most `L λ⁻¹` times the sum of the entries of the table of norms, at the order `n + 1` and the
  level `i - 1`, for the oscillatory profile with its pressure and for its source.

## Relations

The expression `TorusEuler.HierarchyTwistedProfile.waveRelayAt` and the two identities behind the
first theorem,
`TorusEuler.HierarchyTwistedProfile.material_complete_add_labelGrad_apply_relay_of_momentum` and
`TorusEuler.HierarchyTwistedProfile.material_complete_add_labelGrad_sub_switch_apply_relay`, are
in `Euler.Torus.Hierarchy.TwistedRelayBounds`. The coefficients are
`TorusEuler.HierarchyTwistedProfile.WaveRelayTimeCoefficients` with the budget
`TorusEuler.HierarchyTwistedProfile.WaveRelayTimeCoefficientBudget`
(`Euler.Torus.Terminal.HierarchyRelayAssembly`), and the estimates for the two expressions are
`WaveRelayTimeCoefficients.completionProfile_timeJet_le` and
`WaveRelayTimeCoefficients.relayProfile_timeJet_le` (`Euler.Torus.Terminal.HierarchyRelayReadout`).
The statement without time derivatives is
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedLinearEstimates`
(`Euler.Torus.Hierarchy.SelectedLinearEstimates`). `selectedLinearTimeEstimates` is used by
`TorusEuler.ScheduledEulerConstruction.exists_scheduledProfileBounds`, with the coefficients from
`TorusEuler.ScheduledEulerConstruction.exists_scheduledWaveRelayTimeCoefficients`.

## What stays open

The bound for the seven coefficients of the relay is a hypothesis. For a scheduled step it is
proved in `Euler.Torus.Terminal.ScheduledRelayCoefficients`. The estimates lose one order in the
label and the phase and gain `λ⁻¹`; they do not use a time derivative of `M`, of the source or of
a mean beyond the order `q`.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)
local notation "SP" => HierarchyTwistedProfile T k ℝ

/-- The exact force in the preceding transverse equation. At level two,
the separately subtracted activation completion removes this force.

For the profiles `u` of an expansion of depth `P` and a level `p`, this is the source of the
transverse equation that the oscillatory profile of level `p - 1` solves: for `p ≥ 3` it is
`-(H - ⟨H⟩)` minus the advection of the phase by the means, with `H` the field of (5.25), (5.26)
at the level `p - 1`, which is `f + f^S` in the notation of (5.27) and (5.28); for `p = 2` it is
zero, because the leading profile solves the equation without source and the term that the time
cutoff leaves is subtracted from the relay term separately. It is the second argument of the
explicit expression for the relay term of level `p` in `construct_relayAtLevel_eq_waveRelayAt`. -/
def waveRelayPrecedingForce (A : HierarchyOperators VP SP)
    (u : HierarchyProfiles VP SP) (P : ℕ) (completionSwitch : VP) (p : ℕ) : VP :=
  let i := p - 1
  let H := A.sourceBeforeMean u P completionSwitch i
  if p = 2 then 0 else -(H - A.average H) - hierarchyAdvectionAtLevel P 1 i (A.meanPhaseProduct u)

set_option maxHeartbeats 2400000 in
/-- The selected relay identity holds also one level past the finite solve,
where it identifies the linear term of the exact depth remainder.

Let `G`, `M`, `κ` be coefficient profiles that do not depend on the phase, with `κ ≠ 0`,
`∂ₜG = -G M` and `∂ₜκ = -Mᵀκ` on `[0, T]`, and let `u` be the profiles that a finite solver `S`
builds to the depth `P`, where the divergence correction of `S` is the one given by the curl of
the potential. Assume that the leading profile and its pressure solve the transverse equation
with the source `activationForce`, which has zero phase average and is perpendicular to `κ`, that
`completionSwitch` is the divergence correction of that source, and that the leading pressure
and the pressures of the transverse solves have zero phase average. Then for every level `p`
with `2 ≤ p ≤ P + 1`: the oscillatory profile `u.V (p - 1)` and `waveRelayPrecedingForce` at `p`
have zero phase average, and the relay term of level `p`, which is
`(∂ₜ + M) C_{p-1} + d𝗽_{p-1}` minus `completionSwitch` when `p = 2`, equals
`waveRelayAt G M κ (u.V (p - 1)) F'` at every time of `[0, T]`, every label and every phase, with
`F'` that force.

The time estimates for the relay term are proved for the expression on the right, which has no
time derivative of the divergence correction. The proof separates `p = 2`, where the profile is
the leading one and the identity is the one for a profile with the source of the time cutoff,
from `p ≥ 3`, where the profile is the solution of the transverse solve of level `p - 1` and the
identity follows from its momentum equation. -/
theorem construct_relayAtLevel_eq_waveRelayAt (hT : 0 < T)
    (G M : MP) (κ : VP)
    (hGPhase : HierarchyPeriodicProfile.PhaseIndependent G.val.val)
    (hMPhase : HierarchyPeriodicProfile.PhaseIndependent M.val.val)
    (hκPhase : HierarchyPeriodicProfile.PhaseIndependent κ.val.val)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val.val.val (t, a, 0) ≠ 0)
    (hGdot : ∀ t ∈ Icc 0 T, ∀ a,
      HasDerivWithinAt (fun r => G.val.val.val (r, a, 0))
        (-((G.val.val.val (t, a, 0)).comp (M.val.val.val (t, a, 0)))) (Icc 0 T) t)
    (hκdot : ∀ t ∈ Icc 0 T, ∀ a, HasDerivWithinAt
      (fun r => κ.val.val.val (r, a, 0))
      (-((M.val.val.val (t, a, 0)).adjoint (κ.val.val.val (t, a, 0)))) (Icc 0 T) t)
    (S : FiniteHierarchySolvers (twistedHierarchyOperators hT G M κ))
    (hcomplete : ∀ v, S.complete v = complete hT G κ hκPhase hκ v)
    {P p : ℕ} (hp : p ∈ Finset.Icc 2 (P + 1)) (completionSwitch residual activationForce : VP)
    (hR : (twistedHierarchyOperators hT G M κ).average residual = residual)
    (leading : HierarchyTransverseOutput (twistedHierarchyOperators hT G M κ))
    (hLeading : let ops := twistedHierarchyOperators hT G M κ
      ops.material leading.V + ops.phaseGrad leading.p = activationForce)
    (hSwitch : completionSwitch = complete hT G κ hκPhase hκ activationForce)
    (hActivationMean : (twistedHierarchyOperators hT G M κ).average activationForce = 0)
    (hActivationTransverse : ∀ t ∈ Icc 0 T, ∀ a s,
      ⟪κ.val.val.val (t, a, 0), activationForce.val.val.val (t, a, s)⟫_ℝ = 0)
    (hLeadingP : ∀ t ∈ Icc 0 T, ∀ a, phaseMean (fun r => leading.p.val.val.val (t, a, r)) = 0)
    (hSelectedP : ∀ f hf, ∀ t ∈ Icc 0 T, ∀ a,
      phaseMean (fun r => (S.solveTransverse f hf).val.p.val.val.val (t, a, r)) = 0)
    :
    let ops := twistedHierarchyOperators hT G M κ
    let u := S.construct P completionSwitch residual hR leading
    let F' := waveRelayPrecedingForce ops u P completionSwitch p
    ops.average (u.V (p-1)) = 0 ∧ ops.average F' = 0 ∧
      ∀ t ∈ Icc 0 T, ∀ x, (ops.relayAtLevel u completionSwitch p).val.val.val (t,x) =
        waveRelayAt G M κ (u.V (p-1)) F' t x := by
  intro ops u F'
  let i := p - 1
  let H := ops.sourceBeforeMean u P completionSwitch i
  let F := -(H - ops.average H) - hierarchyAdvectionAtLevel P 1 i (ops.meanPhaseProduct u)
  let R := ops.relayAtLevel u completionSwitch p
  obtain ⟨h₂, hP⟩ := Finset.mem_Icc.mp hp
  have hiRetained : i ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩
  -- the divergence correction of level `i = p - 1` is the curl of the potential of `u.V i`
  have hC : u.C i = complete hT G κ hκPhase hκ (u.V i) :=
    (S.construct_completion hiRetained completionSwitch residual hR leading).trans (hcomplete _)
  -- a solution of the transverse equation is perpendicular to `κ`
  have transverseAt (o : HierarchyTransverseOutput ops) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3 × ℝ) :
      ⟪κ.val.val.val (t, x.1, 0), o.V.val.val.val (t, x)⟫_ℝ = 0 := by
    have h := transverse_of_phaseAdv_eq_zero hT G M κ o.V o.phaseAdv_V
      (t, x) ⟨ht, mem_univ _⟩
    rwa [hκPhase (t, x.1, 0) ⟨ht, mem_univ _⟩ x.2] at h
  change ops.average (u.V i) = 0 ∧ ops.average F' = 0 ∧
      ∀ t ∈ Icc 0 T, ∀ x, R.val.val.val (t, x) = waveRelayAt G M κ (u.V i) F' t x
  by_cases hp₂ : p = 2
  -- level two: the profile is the leading one, and the term of the time cutoff is its source
  · have hi : i = 1 := by dsimp [i]; omega
    obtain ⟨hv, hpr, _, _⟩ := S.construct_leading P completionSwitch residual hR leading
    have hV : u.V i = leading.V := by rw [hi]; exact hv
    have hpV : u.p i = leading.p := by rw [hi]; exact hpr
    have hf : F' = 0 := ite_eq_left hp₂
    refine ⟨hV.symm ▸ leading.average_V, hf.symm ▸ map_zero _, ?_⟩
    intro t ht x
    have hEval := material_complete_add_labelGrad_sub_switch_apply_relay hT G M κ
      leading.V activationForce leading.p hGPhase hMPhase hκPhase hκ
      leading.average_V hActivationMean hGdot hκdot
      (fun r hr a s => transverseAt leading r hr (a, s)) hActivationTransverse hLeadingP hLeading ht x
    change (ops.material (u.C i) + ops.labelGrad (u.p i) -
      (if p = 2 then completionSwitch else 0)).val.val.val (t, x) = _
    rw [hC, hV, hpV, ite_eq_left hp₂, hSwitch, hf]
    exact hEval
  -- higher levels: the profile is the transverse solve of level `i`, with its source
  · have hiCorrection : i ∈ Finset.Icc 2 P :=
      Finset.mem_Icc.mpr ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩
    obtain ⟨hf, hV, hpV⟩ := S.construct_transverse_selected hiCorrection
      completionSwitch residual hR leading
    let o := (S.solveTransverse F hf).val
    change u.V i = o.V at hV
    change u.p i = o.p at hpV
    have hf' : F' = F := ite_eq_right hp₂
    refine ⟨hV.symm ▸ o.average_V, hf'.symm ▸ hf, ?_⟩
    intro t ht x
    have hEval := material_complete_add_labelGrad_apply_relay_of_momentum hT G M κ
      o.V F o.p hGPhase hMPhase hκPhase hκ o.average_V hGdot hκdot
      (fun r hr a s => transverseAt o r hr (a, s)) (hSelectedP F hf)
      (S.solveTransverse F hf).property ht x
    change (ops.material (u.C i) + ops.labelGrad (u.p i) -
      (if p = 2 then completionSwitch else 0)).val.val.val (t, x) = _
    rw [hC, hV, hpV, ite_eq_right hp₂, sub_zero, hf']
    exact hEval

/-- The bundled phase average has zero value exactly when every
instantaneous phase integral vanishes. -/
theorem phaseMeanZero_of_profilePhaseAverage_eq_zero (hT : 0 < T) (v : VP)
    (hv : profilePhaseAverage hT v = 0) : PhaseMeanZero v := by
  intro t ht a
  have he := congrArg (fun u : VP => u.val.val.val (t,a,0)) hv
  change (HierarchySmoothProfile.profilePhaseAverage hT v.val.val).val (t,a,0) = 0 at he
  rw [HierarchySmoothProfile.profilePhaseAverage_apply hT v.val.val
    (show (t,a,(0 : ℝ)) ∈ hierarchyProfileSlab T from ⟨ht, mem_univ _⟩)] at he
  exact he

/-- The selected relay's exact weighted time estimate follows from the
canonical phase-integral representation.

Let `v`, `f`, `r` be vector profiles on `[0, T]` such that `v` and `f` have zero phase average and
`r` equals `waveRelayAt G M κ v f` at every time, label and phase. Let `C` be the coefficients of
the relay for `G`, `M`, `κ`, the label length `ell ≠ 0` and the frequency `freq > 0`, all at most
`K ≥ 0` in the norms `J_q` (`WaveRelayTimeCoefficientBudget C hT h q n K`). Then for every set of
times `A ⊆ [0, T]` and every weight `τ` that is bounded on `A`, the norm `J_q` of order `n` of `r`
with the weight `τ` is at most `terminalWaveRelayTimeOrderCost n · K² · freq⁻¹` times the sum of
the norms `J_q` of order `n + 1` of `v` and of `f` with the same weight.

This is the bound (5.32) of the paper for the time derivatives, for an abstract profile and its
source. The proof identifies `r` with the profile `relayProfile` built from the coefficients and
applies the estimate for that profile. -/
theorem timeJetSeminorm_waveRelay_le_of_eval (hT : 0 < T) (q : ℕ) (ell h : ℝ) (n : ℕ)
    (G M : MP) (κ v f r : VP) {freq : ℝ} (hfreq : 0 < freq) (hell : ell ≠ 0)
    (C : WaveRelayTimeCoefficients G M κ ell freq) {K : ℝ} (hK : 0 ≤ K)
    (hCoeff : WaveRelayTimeCoefficientBudget C hT h q n K)
    {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ) {B : ℝ} (hτ : ∀ t ∈ A, ‖τ t‖ ≤ B)
    (hv : profilePhaseAverage hT v = 0) (hf : profilePhaseAverage hT f = 0)
    (hEval : ∀ t ∈ Icc 0 T, ∀ x, r.val.val.val (t, x) = waveRelayAt G M κ v f t x) :
    timeJetSeminorm hT q (boundedWeightSeminorm False ell h n hT hA τ hτ) r ≤
      WaveRelayTimeCoefficients.terminalWaveRelayTimeOrderCost n * K ^ 2 * freq⁻¹ *
        (timeJetSeminorm hT q (boundedWeightSeminorm False ell h (n+1) hT hA τ hτ) v +
          timeJetSeminorm hT q (boundedWeightSeminorm False ell h (n+1) hT hA τ hτ) f) := by
  let hv' := phaseMeanZero_of_profilePhaseAverage_eq_zero hT v hv
  let hf' := phaseMeanZero_of_profilePhaseAverage_eq_zero hT f hf
  have he : r = C.relayProfile hT h v f hv' hf' := by
    apply HierarchyTwistedProfile.ext
    rintro ⟨t,x⟩ hx
    exact (hEval t hx.1 x).trans (C.relayProfile_eq_waveRelayAt hT h v f hv' hf' hell hfreq hx.1 x).symm
  rw [he]
  exact C.relayProfile_timeJet_le hT q h n hfreq hA τ hτ hK hCoeff v f hv' hf'

namespace PhysicalApproximationData

variable {U : Velocity} {X : ℝ → Velocity} {p : Pressure}
  {hT : 0 < T} {d : ParentGeometry hT U X k} {P : ℕ}

local notation "I" => Icc (0 : ℝ) T
local notation "J" => Set.prod I (univ : Set Vec3)

set_option maxHeartbeats 2700000 in
/-- One coefficient budget estimates the actual completion and all relays,
including the last linear term of the depth remainder.

Let `b` be the expansion of depth `P` over a parent geometry on `[0, T]`, for a smooth periodic
velocity `U` with label flow `X`, with the relations `LeadingRelayData` for its leading profile,
and let `γ` be continuous and positive on `[t₀, T]`. Let `C` be the coefficients of the relay of
the parent geometry for a label length `ell ≠ 0` and a frequency `freq > 0`, all at most `K ≥ 0`
in the norms `J_q` at the order `n`, and let `terminalWaveRelayTimeOrderCost n · K² ≤ L`. Write
`W` for the weighted norm `J_q` of the auxiliary note. Then for every profile `v` of zero phase
average the norm `W n` of its divergence correction is at most `L freq⁻¹ W (n + 1) v`, and for
every level `i` with `2 ≤ i ≤ P + 1` the relay term of level `i` is at most `L freq⁻¹` times the
sum of the entries `osc` and `oscSource` of the table of norms at the order `n + 1` and the level
`i - 1`.

These are the bounds (5.31) and (5.32) of Lemma 5.5 of the paper for the time derivatives through
order `q`, and the induction over the levels takes them as hypotheses. The level `P + 1` gives
the linear term of the remainder. The proof writes the divergence correction and the relay term
as the profiles built from the coefficients, by `construct_relayAtLevel_eq_waveRelayAt` for the
relay, and applies the estimates for these profiles with the weight `1/γ` on `[t₀, T]`. -/
theorem selectedLinearTimeEstimates (b : PhysicalApproximationData d p P) (lead : LeadingRelayData b)
    (hX : IsLabelFlowOn U X I) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (U t))
    (ell h : ℝ) (hell : ell ≠ 0) (q n : ℕ) {freq K L : ℝ} (hfreq : 0 < freq)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (C : WaveRelayTimeCoefficients d.inverse d.strain d.covector ell freq)
    (hCoeff : WaveRelayTimeCoefficientBudget C hT h q n K) (hK : 0 ≤ K)
    (hCap : WaveRelayTimeCoefficients.terminalWaveRelayTimeOrderCost n * K ^ 2 ≤ L) :
    let U₀ : ℕ → Seminorm ℝ VP := fun n => timeJetSeminorm hT q (unweightedSeminorm False ell h n hT)
    let Ulower : ℕ → Seminorm ℝ VP := fun n => timeJetSeminorm hT (q-1) (unweightedSeminorm False ell h n hT)
    let W : ℕ → Seminorm ℝ VP := fun n => timeJetSeminorm hT q
      (amplitudeSeminorm False ell h n hT ht₀ htT γ hγ hpos)
    let Q : ℕ → Seminorm ℝ SP := fun n => timeJetSeminorm hT q
      (amplitudeSeminorm False ell h n hT ht₀ htT γ hγ hpos)
    let s := HierarchyMeasuredLevels.ofProfilesWithMeanForce b.operators b.profiles P
      b.leading.completionSwitch b.parentResidual freq hfreq.le U₀ Ulower W Q
    (∀ v, b.operators.average v = 0 → W n (b.solvers.complete v) ≤ L * freq⁻¹ * W (n+1) v) ∧
    (∀ i ∈ Finset.Icc 2 (P+1), W n (b.operators.relayAtLevel b.profiles b.leading.completionSwitch i) ≤
      L * (freq⁻¹ * (s.osc (n+1) (i-1) + s.oscSource (n+1) (i-1)))) := by
  intro U₀ Ulower W Q s
  -- the weight `1/γ` on the times `[t₀, T]`, and the equations in time of the coefficients
  let A := Icc t₀ T
  have hA : A ⊆ I := Icc_subset_Icc_left ht₀
  let τ (t : ℝ) := (γ t)⁻¹
  have hτ := (inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hγ hpos).choose_spec
  have hGeom := transportedWaveRelay_coefficient_timeEquations hT hX (hU.of_le (by simp)) hper
    d.inverse d.strain d.covector (fun t ht a => d.inverse_value (t,a,0) ⟨ht,mem_univ _⟩)
    (fun t ht a => d.strain_value (t,a,0) ⟨ht,mem_univ _⟩)
    (fun t ht a => d.covector_value (t,a,0) ⟨ht,mem_univ _⟩)
  constructor
  -- the divergence correction is the completion profile built from the coefficients
  · intro v hv
    have he := C.completionProfile_eq_complete hT h v hv d.mean.inverse_independent
      d.oscillation.covector_independent d.oscillation.covector_ne_zero hell hfreq
    have h := C.completionProfile_timeJet_le hT q h n hfreq hA τ hτ hK hCoeff v
      (phaseMeanZero_of_profilePhaseAverage_eq_zero hT v hv)
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCap (inv_nonneg.mpr hfreq.le)) (apply_nonneg _ _))
  -- the relay term of level `i` is the explicit expression in `V_{i-1}` and its source `F`
  · intro i hi
    let F := waveRelayPrecedingForce b.operators b.profiles P b.leading.completionSwitch i
    have hData := construct_relayAtLevel_eq_waveRelayAt hT d.inverse d.strain d.covector
      d.mean.inverse_independent (parentStrain_phaseIndependent (d := d)) d.oscillation.covector_independent
      d.oscillation.covector_ne_zero hGeom.1 hGeom.2 b.solvers (fun _ => rfl) hi
      b.leading.completionSwitch b.parentResidual b.leading.leadingSwitch b.parentResidual_average b.leading.output
      b.leading.momentum lead.completion_switch lead.activation_mean lead.activation_transverse lead.pressure_mean
      (fun f hf' => (solveTransverse hT d.inverse d.strain d.covector d.oscillation f hf').pressure_mean)
    have h := timeJetSeminorm_waveRelay_le_of_eval hT q ell h n d.inverse d.strain d.covector
      (b.profiles.V (i-1)) F (b.operators.relayAtLevel b.profiles b.leading.completionSwitch i)
      hfreq hell C hK hCoeff hA τ hτ hData.1 hData.2.1 hData.2.2
    -- the two norms on the right are below the entries of the table of norms
    have hV : W (n+1) (b.profiles.V (i-1)) ≤ s.osc (n+1) (i-1) :=
      le_add_of_nonneg_right (mul_nonneg hfreq.le (apply_nonneg _ _))
    have hF : W (n+1) F = s.oscSource (n+1) (i-1) := by
      have hi' := (Finset.mem_Icc.mp hi).1
      have hcase : i - 1 = 1 ↔ i = 2 := by omega
      let H := b.operators.sourceBeforeMean b.profiles P b.leading.completionSwitch (i-1)
      let src := -(H - b.operators.average H) -
        hierarchyAdvectionAtLevel P 1 (i-1) (b.operators.meanPhaseProduct b.profiles)
      change W (n+1) (if i = 2 then 0 else src) = if i - 1 = 1 then 0 else W (n+1) src
      by_cases htwo : i = 2
      · rw [ite_eq_left htwo, ite_eq_left (hcase.mpr htwo), map_zero]
      · rw [ite_eq_right htwo, ite_eq_right (fun e => htwo (hcase.mp e))]
    rw [mul_assoc (WaveRelayTimeCoefficients.terminalWaveRelayTimeOrderCost n * K ^ 2)] at h
    refine h.trans (mul_le_mul hCap (mul_le_mul_of_nonneg_left
      (add_le_add hV hF.le) (inv_nonneg.mpr hfreq.le)) (mul_nonneg (inv_nonneg.mpr hfreq.le) ?_) ?_)
    · exact add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
    · exact (mul_nonneg (WaveRelayTimeCoefficients.terminalWaveRelayTimeOrderCost_nonneg n)
        (sq_nonneg K)).trans hCap

end PhysicalApproximationData

end

end TorusEuler.HierarchyTwistedProfile
