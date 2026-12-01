/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalHierarchyRelayAssembly.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.HierarchyRelayTime

/-!
# The divergence correction and the relay term as sums of primitive terms

The divergence correction `C[V]` and the relay term `(∂ₜ + M) C[V] + 𝐝𝗉` are written as `λ⁻¹` times
sums of terms of one shape: a coefficient row applied to a label derivative of the phase primitive
of a coefficient applied to a profile.
`TorusEuler.HierarchyTwistedProfile.WaveRelayTimeCoefficients.relayProfile` is the expression for
the relay term, with five terms for each label coordinate. The seven families of coefficients form
the structure `WaveRelayTimeCoefficients`. `Euler.Torus.Terminal.HierarchyRelayReadout` identifies
the two expressions with `TorusEuler.HierarchyTwistedProfile.complete` and
`TorusEuler.HierarchyTwistedProfile.waveRelayAt`, and bounds them in the time norms.

## Motivation

Lemma 5.5 of the paper bounds the divergence correction `C[V]` of an oscillatory profile `V` and
the relay term `(∂ₜ + M) C[V] + 𝐝𝗉` that a level of the expansion passes to the next one ((5.31)
and (5.32)), with the formula (5.33) for the time derivative of the potential. Section 2 of the
auxiliary note needs these bounds for the time derivatives of the profiles too, and observes
that the expressions contain only coefficients, one label derivative, phase primitives and the
fields. In which form should the two expressions be written so that their time derivatives can
be bounded term by term? This module fixes that form. It prepares the bounds (5.31) and (5.32)
in the time norms, for the auxiliary theorem on terminal smoothness.

## The idea

The potential `Q[V]` is `λ⁻¹` times the phase primitive of a coefficient applied to `V`, where
the coefficient depends on the normalized wave vector `κ/λ` only. The correction is the curl
`𝐝 × Q[V]` in the coordinates of the flow, which is a sum over the three label coordinates of
a row of the inverse flow gradient applied to a label derivative of the potential. By (5.33)
the time derivative of the potential is again a phase primitive of coefficients applied to `V`
and to the source `f` of the transverse equation, and by (5.16) so is the pressure `𝗉`. So both
`C[V]` and the relay term are `λ⁻¹` times a sum over the label coordinates of terms of one
shape: a coefficient row, applied to a label derivative, of the phase primitive, of a
coefficient applied to `V` or to `f`. There are seven families of coefficients. Four act
before the primitive, for the potential, its time derivative and the two parts of the pressure.
Three are rows that act after the label derivative, for the curl, for the terms with `M`, and
for the gradient of the pressure. All are independent of the phase.

## Main results

* **definition** `HierarchyTwistedProfile.WaveRelayTimeCoefficients`: the seven families of
  coefficients as profiles, each with the formula for its value in terms of the inverse flow
  gradient `G`, the matrix `M` and the normalized wave vector `κ/λ` at phase zero.
* **definition** `HierarchyTwistedProfile.WaveRelayTimeCoefficientBudget`: one constant `K`
  bounds the unweighted time norm of order `q` of all seven families, the four inner ones at
  the spatial order `n + 1` and the three rows at the order `n`.
* **definition** `HierarchyTwistedProfile.WaveRelayTimeCoefficients.completionProfile`: the
  expression for `C[V]`, with three terms.
* **definition** `HierarchyTwistedProfile.WaveRelayTimeCoefficients.relayProfile`: the expression
  for the relay term of a profile `V` with source `f`, with five terms for each label
  coordinate.

## Relations

The terms are `HierarchyTwistedProfile.relayPrimitiveTerm` of
`Euler.Torus.Terminal.HierarchyRelayTime`, and the formulas of the coefficients are those of
`Euler.Torus.Hierarchy.LinearRelayBounds` (`TorusEuler.hierarchyRelayPotentialCoefficient`,
`TorusEuler.hierarchyRelayTimeAmplitudeCoefficient`,
`TorusEuler.hierarchyRelayPressureAmplitudeCoefficient`,
`TorusEuler.hierarchyRelayPressureSourceCoefficient`, `TorusEuler.hierarchyRelayCurlRow`,
`TorusEuler.hierarchyRelayMaterialRow`, `TorusEuler.hierarchyRelayPressureRow`).
`Euler.Torus.Terminal.HierarchyRelayReadout` proves that the two expressions are the actual
divergence correction and the actual relay term, and bounds them in the time norms. The
coefficients are constructed and bounded in `Euler.Torus.Terminal.RelayCoefficientProfiles`
(`WaveRelayTimeCoefficients.ofLabelRegularity`,
`WaveRelayTimeCoefficients.exists_of_parentMixedJetBounds`).

## What stays open

This module contains definitions and the remark that four coefficients do not depend on the
phase. That the expressions equal the objects of the paper, and all bounds, are proved in the
modules named above. The existence of the coefficient profiles is not shown here.
-/

@[expose] public section

open Set Finset
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)
local notation "VProw" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] ℝ)
local notation "SProw" => HierarchyTwistedProfile T k (ℝ →L[ℝ] Vec3)

/-- Every row evaluates to its canonical value at the normalized covector.
The coefficient profiles are read at phase zero. The structure holds the seven families of
coefficients of the divergence correction and of the relay term, as profiles over the inverse
flow gradient `G`, the matrix `M` and the wave vector `κ`, for the label length `ell` and the
frequency `freq`. The fields `potential`, `potentialTime`, `pressureAmplitude` and
`pressureSource` are the coefficients, in terms of `κ / freq` and `M`, of the potential, of the
profile in the time derivative of the potential (5.33), and of the profile and of the source
in the pressure (5.16). The fields `curl i`, `material i` and `gradient i` are the rows, for
the label coordinate `i`, of the curl in the coordinates of the flow, of the two terms of the
relay term that contain `M`, and of the gradient of the pressure. The remaining fields say that
each profile has the stated value at every time of `[0, T]`, label and phase. The time
estimates for the relay term are stated for a term of this structure. -/
structure WaveRelayTimeCoefficients (G M : MP) (κ : VP) (ell freq : ℝ) where
  potential : MP
  potentialTime : MP
  pressureAmplitude : VProw
  pressureSource : VProw
  curl : Fin 3 → MP
  material : Fin 3 → MP
  gradient : Fin 3 → SProw
  potential_eq : ∀ t ∈ Icc 0 T, ∀ a s, potential.val.val.val (t,a,s) =
    hierarchyRelayPotentialCoefficient (freq⁻¹ • κ.val.val.val (t,a,0))
  potentialTime_eq : ∀ t ∈ Icc 0 T, ∀ a s, potentialTime.val.val.val (t,a,s) =
    hierarchyRelayTimeAmplitudeCoefficient (M.val.val.val (t,a,0)) (freq⁻¹ • κ.val.val.val (t,a,0))
  pressureAmplitude_eq : ∀ t ∈ Icc 0 T, ∀ a s, pressureAmplitude.val.val.val (t,a,s) =
    hierarchyRelayPressureAmplitudeCoefficient (M.val.val.val (t,a,0)) (freq⁻¹ • κ.val.val.val (t,a,0))
  pressureSource_eq : ∀ t ∈ Icc 0 T, ∀ a s, pressureSource.val.val.val (t,a,s) =
    hierarchyRelayPressureSourceCoefficient (freq⁻¹ • κ.val.val.val (t,a,0))
  curl_eq : ∀ i t, t ∈ Icc 0 T → ∀ a s, (curl i).val.val.val (t,a,s) =
    hierarchyRelayCurlRow ell (G.val.val.val (t,a,0)) i
  material_eq : ∀ i t, t ∈ Icc 0 T → ∀ a s, (material i).val.val.val (t,a,s) =
    hierarchyRelayMaterialRow ell (G.val.val.val (t,a,0)) (M.val.val.val (t,a,0)) i
  gradient_eq : ∀ i t, t ∈ Icc 0 T → ∀ a s, (gradient i).val.val.val (t,a,s) =
    hierarchyRelayPressureRow ell (G.val.val.val (t,a,0)) i

local notation "J[" hT "," q "," ell "," h "," n "]" =>
  timeJetSeminorm hT q (unweightedSeminorm False ell h n hT)

/-- A single finite-order constant bounds the normalized coefficients.
The inner primitive coefficients are used through one extra label order. Precisely:
`WaveRelayTimeCoefficientBudget R hT h q n K` says that the unweighted time norm of order `q` of
each of the seven families of `R` is at most `K`, at the spatial order `n + 1` for the four
coefficients that act before the phase primitive and at the order `n` for the three rows. It
is the hypothesis on the coefficients in the bounds `completionProfile_timeJet_le` and
`relayProfile_timeJet_le`. -/
structure WaveRelayTimeCoefficientBudget {G M : MP} {κ : VP} {ell freq : ℝ}
    (R : WaveRelayTimeCoefficients G M κ ell freq) (hT : 0 < T)
    (h : ℝ) (q n : ℕ) (K : ℝ) : Prop where
  potential : J[hT,q,ell,h,n+1] R.potential ≤ K
  potentialTime : J[hT,q,ell,h,n+1] R.potentialTime ≤ K
  pressureAmplitude : J[hT,q,ell,h,n+1] R.pressureAmplitude ≤ K
  pressureSource : J[hT,q,ell,h,n+1] R.pressureSource ≤ K
  curl : ∀ i, J[hT,q,ell,h,n] (R.curl i) ≤ K
  material : ∀ i, J[hT,q,ell,h,n] (R.material i) ≤ K
  gradient : ∀ i, J[hT,q,ell,h,n] (R.gradient i) ≤ K

namespace WaveRelayTimeCoefficients

variable {G M : HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)}
  {κ : HierarchyTwistedProfile T k Vec3} {ell freq : ℝ}
  (R : WaveRelayTimeCoefficients G M κ ell freq)

/-- The coefficient of the potential does not depend on the phase. -/
theorem potential_phaseIndependent : HierarchyPeriodicProfile.PhaseIndependent R.potential.val.val :=
  fun x hx s => (R.potential_eq x.1 hx.1 x.2.1 s).trans (R.potential_eq x.1 hx.1 x.2.1 x.2.2).symm

/-- The coefficient of the profile in the time derivative of the potential does not depend on
the phase. -/
theorem potentialTime_phaseIndependent : HierarchyPeriodicProfile.PhaseIndependent R.potentialTime.val.val :=
  fun x hx s => (R.potentialTime_eq x.1 hx.1 x.2.1 s).trans (R.potentialTime_eq x.1 hx.1 x.2.1 x.2.2).symm

/-- The coefficient of the profile in the pressure does not depend on the phase. -/
theorem pressureAmplitude_phaseIndependent :
    HierarchyPeriodicProfile.PhaseIndependent R.pressureAmplitude.val.val :=
  fun x hx s => (R.pressureAmplitude_eq x.1 hx.1 x.2.1 s).trans
    (R.pressureAmplitude_eq x.1 hx.1 x.2.1 x.2.2).symm

/-- The coefficient of the source in the pressure does not depend on the phase. -/
theorem pressureSource_phaseIndependent : HierarchyPeriodicProfile.PhaseIndependent R.pressureSource.val.val :=
  fun x hx s => (R.pressureSource_eq x.1 hx.1 x.2.1 s).trans
    (R.pressureSource_eq x.1 hx.1 x.2.1 x.2.2).symm

/-- The normalized completion written as its three scaled coordinate terms: for a profile `v`
with zero phase mean, `freq⁻¹` times the sum over the three label coordinates `i` of the curl
row `i` applied to the scaled label derivative `i` of the phase primitive of the potential
coefficient applied to `v`. It is the expression for the divergence correction `C[v]` whose
time derivatives are bounded term by term. `completionProfile_eq_complete` shows that it is the
divergence correction of the expansion. -/
def completionProfile (hT : 0 < T) (h : ℝ) (v : VP) (hv : PhaseMeanZero v) : VP :=
  freq⁻¹ • ∑ i : Fin 3,
    relayPrimitiveTerm hT ell h i v hv R.potential R.potential_phaseIndependent (R.curl i)

/-- The normalized relay written in the same coordinate terms as (5.31)–(5.33). For profiles `v`
and `f` with zero phase mean it is `freq⁻¹` times the sum over the three label coordinates of
five terms: the curl row applied to the label derivative of the primitive of the time
coefficient applied to `v` and of the potential coefficient applied to `f`, which together are
the curl of the time derivative of the potential; the row with `M` applied to the label
derivative of the potential of `v`; and the gradient row applied to the label derivative of the
two parts of the pressure, from `v` and from `f`. It is the expression for the relay term
`(∂ₜ + M) C[v] + 𝐝𝗉` of a profile `v` that solves the transverse equation with the source `f`.
`relayProfile_eq_waveRelayAt` identifies it with the relay term of the expansion, and
`relayProfile_timeJet_le` bounds it. -/
def relayProfile (hT : 0 < T) (h : ℝ) (v f : VP) (hv : PhaseMeanZero v) (hf : PhaseMeanZero f) : VP :=
  freq⁻¹ • ∑ i : Fin 3,
    ((relayPrimitiveTerm hT ell h i v hv R.potentialTime R.potentialTime_phaseIndependent (R.curl i) +
      relayPrimitiveTerm hT ell h i f hf R.potential R.potential_phaseIndependent (R.curl i)) +
      relayPrimitiveTerm hT ell h i v hv R.potential R.potential_phaseIndependent (R.material i) +
    (relayPrimitiveTerm hT ell h i v hv R.pressureAmplitude R.pressureAmplitude_phaseIndependent (R.gradient i) +
      relayPrimitiveTerm hT ell h i f hf R.pressureSource R.pressureSource_phaseIndependent (R.gradient i)))

end WaveRelayTimeCoefficients

end

end TorusEuler.HierarchyTwistedProfile
