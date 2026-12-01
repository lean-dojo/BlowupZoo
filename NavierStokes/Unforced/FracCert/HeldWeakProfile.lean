/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.HeldWeakProfileParts
public import NavierStokes.Unforced.Frac.NNicePairing
import PDE.Analysis.MeasureTheory.Integral.CollarEstimate
import PDE.Analysis.Complex.Definitions

/-!
# A held solution with zero multipliers is a weak rotating profile

## Motivation

The fixed point argument of the steady certificate ends with a parameter `p` at which the
total multipliers of the actuators vanish. This module shows that the field `W_p + u` is
then a weak rotating profile in the sense of the fractional chain, the proposition
`HeldWeakProfileStatement`. It serves the analogue with fractional dissipation of the
step "a certificate gives a weak profile" (question `unforced`).

## The idea

Both `W_p` and `u` are divergence free, in `L⁶`, with weak gradient in `L²`, so each is
the velocity of an element of `Freq.X`; let `U` be the sum of the two elements, with rate
`a = rotationRate p`. `U` is not zero because `W_p + u` is not zero almost everywhere.
With zero multipliers the held equation reads `D(W_p + u) + Λ + (∇(W_p + u))(W_p + u) + Q
= 0`, with `Λ` the sum of the two weak fractional powers and `Q` a gradient field in `L²`.
Pair with a nice field `φ`. Nice fields are solenoidal, so the term with `Q` vanishes.
The drift moves to `φ` as `driftAdjoint α a φ`, the powers move to `(-Δ)^α φ`, and the
quadratic term is `trilinear U U φ`. This is the weak equation of a rotating profile.

## Main results

* **all** `Breakdown.SteadyCert.heldWeakProfile`: the proposition
  `HeldWeakProfileStatement`: for a certificate, `p` in the box and a held solution of
  size at most `heldRadius` with `d.heldMultiplier p κ = 0`, a weak rotating profile
  exists (`FracCert.WeakRotatingProfileExists α`). Hypotheses: `EmbedWeakStatement`,
  `HeldNonzeroStatement`, `GradientOrthogonalStatement`,
  `QuadraticSquareIntegrableStatement`.
* **all** `Breakdown.SteadyCert.heldWeakProfile_of`: the same from eight statements: the
  first three above and `ProfileEmbedDataStatement`, `WeakPowerNiceStatement`,
  `DriftNicePairingStatement`, `HeldQuadraticL2Statement`, `NiceSolenoidalStatement`.
* **all** `Breakdown.SteadyCert.heldWeakProfile_of_power`: the same with
  `WeakPowerNiceStatement` as the only one of the five further statements left open.
* **all** `Breakdown.SteadyCert.HeldWeakProfileInternal.residual_eq`: the left side of the
  held equation written out: the two drift fields, the two powers,
  `(∇W_p + G)(W_p + u)`, the actuators times `d.heldMultiplier p κ`, and `Q`.
* and 1 further lemma: the pairing of two `L²` fields is integrable.

## Relations

`Breakdown.SteadyCert.HeldWeakProfileStatement` is defined in
`NavierStokes.Unforced.FracCert.StHeld`, the five further statements in
`NavierStokes.Unforced.FracCert.HeldWeakProfileParts`, and
`Breakdown.FracCert.IsWeakRotatingProfile` in `NavierStokes.Unforced.FracCert.StWeak`. The
hypotheses are proved by `Breakdown.SteadyCert.embedWeak`,
`Breakdown.SteadyCert.heldNonzero`, `Breakdown.SteadyCert.gradientOrthogonal` and
`Breakdown.SteadyCert.quadraticSquareIntegrable`. `NavierStokes.Unforced.FracCert.Main`
closes them (`Breakdown.SteadyCert.ChainInternal.heldWeakProfile_holds`) and passes the
result to `Breakdown.SteadyCert.certificateWeakProfile`.

## What stays open

Nothing inside the module beyond its four hypotheses, which the folder proves. The weak
profile exists for data that satisfy `Breakdown.SteadyCert.IsFracCert` and for a parameter
with zero multipliers; the statement does not say how far the profile is from the
approximate one.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace SteadyCert

namespace HeldWeakProfileInternal

theorem residual_eq {k N : ℕ} (d : FracCertData k N) (α : ℝ) (p : Fin k → ℝ) (u : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : Space → Space)
    (κ : Fin k → ℝ) (Q : Space → Space) (y : Space) :
    d.fullField α p u G H P κ y + G y (u y) + d.defect α p y + Q y =
      driftField α (d.rotationRate p) u G y
        + driftField α (d.rotationRate p) (d.profile p) (d.gradProfile p) y
        + P y + d.profilePower p y + (d.gradProfile p y + G y) (d.profile p y + u y)
        + ∑ i, d.heldMultiplier p κ i • d.actuator i y + Q y := by
  simp only [FracCertData.fullField, FracCertData.localField, FracCertData.splitField,
    FracCertData.defect, symProduct, FracCertData.heldMultiplier, add_smul, Finset.sum_add_distrib,
    add_apply, map_add, smul_smul]
  norm_num
  abel

end HeldWeakProfileInternal

open HeldWeakProfileInternal

theorem heldWeakProfile_of (h1 : EmbedWeakStatement) (h2 : HeldNonzeroStatement)
    (h3 : GradientOrthogonalStatement) (s1 : ProfileEmbedDataStatement) (s2 : WeakPowerNiceStatement)
    (s3 : DriftNicePairingStatement) (s4 : HeldQuadraticL2Statement) (s5 : NiceSolenoidalStatement) :
    HeldWeakProfileStatement := by
  intro α hα1 hα2 k N d hd p hp u G H P κ hsol hsize hzero
  obtain ⟨m1, m6, mG, iG, wG, dG⟩ := s1 α hα1 hα2 d hd p hp
  have hs := hsol.state.second
  obtain ⟨U₁, hU₁v, hU₁g⟩ := h1 (d.profile p) (d.gradProfile p) m1 m6 mG iG wG dG
  obtain ⟨U₂, hU₂v, hU₂g⟩ := h1 u G hs.measurable_velocity hs.velocity_six hs.measurable_gradient
    hs.gradient_two hs.weak_gradient hs.divergence
  have hv : (Freq.velocity (U₁ + U₂) : Space → Space) =ᵐ[volume] fun y => d.profile p y + u y := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (Freq.velocity U₁) (Freq.velocity U₂), hU₁v, hU₂v] with y h hy1 hy2
    rw [h, Pi.add_apply, hy1, hy2]
  refine ⟨d.rotationRate p, U₁ + U₂, ?_, ?_⟩
  · intro h0
    apply h2 α hα1 hα2 d hd p hp u G H P κ hsol hsize
    rw [h0, map_zero] at hv
    filter_upwards [hv, Lp.coeFn_zero Space 6 volume] with y h h'
    rw [← h, h']
    rfl
  intro φ hφ
  have hg : ∀ j, (Freq.partialX j (U₁ + U₂) : Space → Space) =ᵐ[volume]
      fun y => (d.gradProfile p y + G y) (unitVector j) := by
    intro j
    rw [map_add]
    filter_upwards [Lp.coeFn_add (Freq.partialX j U₁) (Freq.partialX j U₂), hU₁g j, hU₂g j]
      with y h hy1 hy2
    rw [h, Pi.add_apply, hy1, hy2]
    rfl
  have htri : Freq.trilinear (U₁ + U₂) (U₁ + U₂) φ =
      ∫ y, inner ℝ ((d.gradProfile p y + G y) (d.profile p y + u y)) (φ y) := by
    unfold Freq.trilinear
    apply integral_congr_ae
    have hg' : ∀ᵐ y ∂volume, ∀ j, (Freq.partialX j (U₁ + U₂) : Space → Space) y =
        (d.gradProfile p y + G y) (unitVector j) := ae_all_iff.2 hg
    filter_upwards [hv, hg'] with y h1y h2y
    simp only [h1y, h2y]
    exact Breakdown.Freq.Internal.Advection.sum_coord_inner _ _ _
  obtain ⟨Q, hQg, hQ⟩ := hsol.equation
  have hE : ∀ᵐ y ∂volume, driftField α (d.rotationRate p) u G y
      + driftField α (d.rotationRate p) (d.profile p) (d.gradProfile p) y
      + P y + d.profilePower p y + (d.gradProfile p y + G y) (d.profile p y + u y) + Q y = 0 := by
    filter_upwards [hQ] with y hy
    rw [residual_eq, hzero] at hy
    simpa using hy
  have hdU := hsol.state.drift
  have hdW := hd.profile_drift p hp
  have hP := hsol.state.power.1
  have hPp := (hd.profile_power p hp).1
  have hq := s4 α hα1 hα2 d hd p hp u G H hs
  have hQ2 : MemLp Q 2 volume := by
    refine ((((hdU.add hdW).add hP).add hPp).add hq).neg.ae_eq ?_
    filter_upwards [hE] with y hy
    exact neg_eq_of_add_eq_zero_right hy
  have hφs := s5 φ hφ
  have hφ2 := hφs.1
  have hQ0 := h3 Q φ hQg hQ2 hφs
  have hα0 : 0 < α := by linarith
  obtain ⟨iU, eU⟩ := s3 α (d.rotationRate p) hα0 u G hs.measurable_velocity hs.velocity_six
    hs.measurable_gradient hs.gradient_two hs.weak_gradient φ hφ
  obtain ⟨iW, eW⟩ := s3 α (d.rotationRate p) hα0 (d.profile p) (d.gradProfile p) m1 m6 mG iG wG φ hφ
  obtain ⟨jU, fU⟩ := s2 α hα1 hα2 u P hs.measurable_velocity hs.velocity_six hsol.state.power φ hφ
  obtain ⟨jW, fW⟩ := s2 α hα1 hα2 (d.profile p) (d.profilePower p) m1 m6 (hd.profile_power p hp) φ hφ
  have ia := MeasureTheory.integrable_inner_of_memLp_two hdU hφ2
  have ib := MeasureTheory.integrable_inner_of_memLp_two hdW hφ2
  have ic := MeasureTheory.integrable_inner_of_memLp_two hP hφ2
  have id' := MeasureTheory.integrable_inner_of_memLp_two hPp hφ2
  have ie := MeasureTheory.integrable_inner_of_memLp_two hq hφ2
  have iq := MeasureTheory.integrable_inner_of_memLp_two hQ2 hφ2
  have hsum : ∫ y, inner ℝ (driftField α (d.rotationRate p) u G y
      + driftField α (d.rotationRate p) (d.profile p) (d.gradProfile p) y
      + P y + d.profilePower p y + (d.gradProfile p y + G y) (d.profile p y + u y) + Q y) (φ y) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hE] with y hy
    rw [hy, inner_zero_left]
    rfl
  simp only [inner_add_left] at hsum
  have e5 := integral_add ((((ia.add ib).add ic).add id').add ie) iq
  have e4 := integral_add (((ia.add ib).add ic).add id') ie
  have e3 := integral_add ((ia.add ib).add ic) id'
  have e2 := integral_add (ia.add ib) ic
  have e1 := integral_add ia ib
  simp only [Pi.add_apply] at e1 e2 e3 e4 e5
  rw [e5, e4, e3, e2, e1] at hsum
  have hD : ∫ y, inner ℝ ((Freq.velocity (U₁ + U₂) : Space → Space) y)
      (FracCert.driftAdjoint α (d.rotationRate p) φ y) =
      (∫ y, inner ℝ (d.profile p y) (FracCert.driftAdjoint α (d.rotationRate p) φ y)) +
        ∫ y, inner ℝ (u y) (FracCert.driftAdjoint α (d.rotationRate p) φ y) := by
    rw [← integral_add iW iU]
    apply integral_congr_ae
    filter_upwards [hv] with y hy
    rw [hy, inner_add_left]
  have hA : ∫ y, inner ℝ ((Freq.velocity (U₁ + U₂) : Space → Space) y) (fractionalPowerAt α φ y) =
      (∫ y, inner ℝ (d.profile p y) (fractionalPowerAt α φ y)) +
        ∫ y, inner ℝ (u y) (fractionalPowerAt α φ y) := by
    rw [← integral_add jW jU]
    apply integral_congr_ae
    filter_upwards [hv] with y hy
    rw [hy, inner_add_left]
  rw [hD, hA, htri]
  linarith

theorem heldWeakProfile_of_power (h1 : EmbedWeakStatement) (h2 : HeldNonzeroStatement)
    (h3 : GradientOrthogonalStatement) (h4 : QuadraticSquareIntegrableStatement) (h5 : WeakPowerNiceStatement) :
    HeldWeakProfileStatement :=
  heldWeakProfile_of h1 h2 h3 profileEmbedData h5 driftNicePairing (heldQuadraticL2_of h4) niceSolenoidal

theorem heldWeakProfile (h1 : EmbedWeakStatement) (h2 : HeldNonzeroStatement)
    (h3 : GradientOrthogonalStatement) (h4 : QuadraticSquareIntegrableStatement) : HeldWeakProfileStatement :=
  heldWeakProfile_of_power h1 h2 h3 h4 weakPowerNice

end SteadyCert

end Breakdown
