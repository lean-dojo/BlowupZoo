/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Packets.Forward.Bounds
public import Euler.Analysis.Time.Gluing.Elapsed.Weight

/-!
# A fixed source budget for the joined transverse inverse

A budget collects the coefficient, time-length and propagator bounds of §3.2 (i) to (iii) that
the joined inverse of §3.4 needs. The radius guards are stated for unit forcing amplitude, so they
do not depend on the forcing, its amplitude, its shift or the recursive grade. Coercivity is
required only on the history interval `[0, τ]`, which is the interval `[0, t0]` of the paper.

## Main definitions

* `Budget`: the source-only constants and radius guards of the joined inverse.
* `Budget.fullProfile`: the profile glued from `1` on `[0, τ]` and `g` after `τ`.
* `Budget.velocityCost`, `Budget.derivativeCost`: the amplitude costs of the packet velocity and
  its time derivative.

## Main results

* `Budget.radius_bounds`: the budget radius is at least `1` and the coefficient radius.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.2 and 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2, 6.2, 7 and 13.1.
-/

public section

noncomputable section

namespace Euler.TransversePacketJoin

open Set ContinuousLinearMap Euler.TransversePacketProvider Euler.Gevrey Euler.ParameterWordGevrey
  Euler.FixedEvolutionSobolev Euler.TransverseFixedSobolev Euler.TimeLpGramSobolev
  Euler.TimeLpGramGevrey Euler.SourceCylinderForwardSobolev Euler.SourceForwardCoefficient
  Euler.LinearFundamentalExistence Euler.SourceCylinderTimeBounds Euler.LinearDuhamel
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (ℝ^3 →ᵇ U →L[ℝ] U) := inferInstance

variable
  (D : Data U) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (ι : Type*) [Fintype ι] (q : ℕ)

/-- Source-only quantitative data for the joined inverse, fixed once for all forcing profiles
and grades. -/
structure Budget extends SourceBudget D where
  /-- The propagator profile `g` of §3.2 (iii) on the forward interval, in elapsed time. -/
  g : C(Icc (0 : ℝ) (D.T-τ),ℝ)
  /-- The forward propagator profile g is positive at every elapsed time in [0,T-τ]. -/
  positive : ∀ t, 0 < g t
  /-- The forward propagator profile is normalized to one at elapsed time zero. -/
  initial_one : g ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ = 1
  /-- The constant in the derivative bounds of the pressure Hessian `H`. -/
  CH : ℝ
  /-- The constant in the propagator bound `C g(t) / g(s)`. -/
  C : ℝ
  /-- The radius of the forward inverse. -/
  Ri : ℝ
  /-- The radius of the joined inverse. -/
  R : ℝ
  /-- The history pressure-Hessian derivative amplitude CH is nonnegative. -/
  CH_nonneg : 0 ≤ CH
  /-- The forward propagator amplitude C is nonnegative. -/
  C_nonneg : 0 ≤ C
  /-- The history interval has length τ at most one. -/
  history_length : τ ≤ 1
  /-- At all history times and points, the order-n pressure-Hessian derivative is at most
  CH*Rc^n*(n!)². -/
  hessian_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (B.H.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ CH*majorant Rc 0 n
  /-- Twice the history block cost, including its Sobolev coefficient-radius loss, fits the
  joined radius R. -/
  history_weak :
    2*blockCost ι q τ Rc C₀ C₁ CH (D.initial τ hτ hτT.le).frameLower 1*
      (sobolevCoefficientRadius ι Rc+1) ≤ R
  /-- Twice the history Gram block cost with unit trace input and its radius loss fits R. -/
  history_strong :
    2*gramBlockCost ι q (D.initial τ hτ hτT.le).frameLower Rc C₀
      (accelerationBlockAmplitude ι q Rc C₀ C₁ 1 1)*(sobolevCoefficientRadius ι Rc+1) ≤ R
  /-- Twice the history Gram block cost with traceCost τ and its radius loss fits R uniformly. -/
  history_uniform :
    2*gramBlockCost ι q (D.initial τ hτ hτT.le).frameLower Rc C₀
      (accelerationBlockAmplitude ι q Rc C₀ C₁ 1 (traceCost τ)) *
          (sobolevCoefficientRadius ι Rc + 1) ≤ R
  /-- The tail Gram-inverse cost 2*gramCost(frameLower,C₀,1)*(Rc+1) fits Ri. -/
  forward_inverse : 2*gramCost (D.tail τ hτ.le hτT).frameLower C₀ 1*(Rc+1) ≤ Ri
  /-- The forcing coefficient radius derived from 4Ri fits the joined radius R. -/
  forcing_radius : sobolevCoefficientRadius ι (4*Ri) ≤ R
  /-- The tail forward Sobolev cost, including traceCost τ, forcing and coefficient-radius
  losses, fits R. -/
  forward_radius :
    2*forwardSobolevCost ι q (D.T-τ) C (traceCost τ)
      (forcingCost ι q Ri C₀*1) (18*Ri*C₀*C₁) (4*Ri)*(sobolevCoefficientRadius ι (4*Ri)+1) ≤ R
  /-- For elapsed times s ≤ t and ‖x‖ ≤ 1/2, the forward/backward tail propagator composition
  has norm at most C*g(t)/g(s). -/
  propagator : ∀ t s : Icc (0 : ℝ) (D.T-τ), s ≤ t → ∀ x : ℝ^3, ‖x‖ ≤ (1/2 : ℝ) →
    ‖((fundamentalPath (A := ℝ^3 →ᵇ U →L[ℝ] U) (D.T-τ) (sub_pos.mpr hτT).le
        (sourceGenerator (D.tail τ hτ.le hτT).frame (D.tail τ hτ.le hτT).frameDerivative
          (D.tail τ hτ.le hτT).frameLower (D.tail τ hτ.le hτT).frameLower_pos
          (D.tail τ hτ.le hτT).frame_lower)).forward t x).comp
      ((fundamentalPath (A := ℝ^3 →ᵇ U →L[ℝ] U) (D.T-τ) (sub_pos.mpr hτT).le
        (sourceGenerator (D.tail τ hτ.le hτT).frame (D.tail τ hτ.le hτT).frameDerivative
          (D.tail τ hτ.le hτT).frameLower (D.tail τ hτ.le hτT).frameLower_pos
          (D.tail τ hτ.le hτT).frame_lower)).backward s x)‖ ≤ C*g t/g s

namespace Budget

variable {D τ hτ hτT B ι q} (L : Budget D τ hτ hτT B ι q)

/-- The profile on `[0, T]`: equal to `1` on the history interval `[0, τ]` and to `g(t - τ)`
after it. -/
@[expose] def fullProfile : C(Icc (0 : ℝ) D.T,ℝ) :=
  Euler.ElapsedTimePathGluing.profile D.T τ hτ.le hτT.le L.g L.initial_one

/-- The full profile is positive. -/
theorem fullProfile_pos (t : Icc (0 : ℝ) D.T) : 0 < L.fullProfile t :=
  Euler.ElapsedTimePathGluing.profile_pos D.T τ hτ.le hτT.le L.g L.initial_one L.positive t

/-- The budget radius is at least `1` and at least the coefficient radius. -/
theorem radius_bounds : 1 ≤ L.R ∧ sobolevCoefficientRadius ι L.Rc ≤ L.R :=
  weak_radius_bounds ι q τ L.Rc L.C₀ L.C₁ L.CH (D.initial τ hτ hτT.le).frameLower 1 L.R
    hτ.le L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg L.CH_nonneg zero_le_one L.history_weak

/-- The amplitude cost of the joined packet velocity. -/
@[expose] def velocityCost : ℝ :=
  3*sobolevCoefficientAmplitude ι q L.Rc L.C₀*traceCost τ+
    3*sobolevCoefficientAmplitude ι q L.Rc L.C₀

/-- The amplitude cost of the time derivative of the joined packet velocity. -/
@[expose] def derivativeCost : ℝ :=
  3*sobolevCoefficientAmplitude ι q L.Rc L.C₁*traceCost τ+
    3*sobolevCoefficientAmplitude ι q L.Rc L.C₀+
      physicalCost ι q L.Ri L.C₀ L.C₁ 1 1

end Budget
end Euler.TransversePacketJoin
