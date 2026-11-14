/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Equation.Parity
public import Euler.Correction.Inviscid.Correction.Uniqueness

/-!
# Odd parity of the inviscid correction

The parent flows of the construction are odd, and §3.5 derives the parity of each coefficient from
the uniqueness of the linear inverses. The same holds for the inviscid correction equation, (3.51)
with `ν = 0`. When the metric and linear coefficients are even, the quadratic coefficients odd, and
the approximation and residual odd, the odd reflection of a solution with zero initial value is
again a solution. Uniqueness then makes the correction and its pressure odd.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.InviscidCorrectionParity

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CorrectionOperators Euler.CorrectionStabilityBudget Euler.InviscidCorrectionUniqueness
  Euler.VolterraConvolution Euler.CylinderReflection Euler.SobolevReflection Euler.CorrectionParity
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every zero-initial inviscid correction is odd under the
source's parity hypotheses on the prescribed fields and coefficients.
The reflected path solves the same equation, and the metric-energy
uniqueness theorem identifies it with the original. -/
theorem inviscid_correction_odd {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period q (Icc (0 : ℝ) T)) (B : StabilityBudget period hT D)
    (hG : ∀ t x, (D.metric.coefficient t).coefficient (-x) = (D.metric.coefficient t).coefficient x)
    (hL : ∀ t x, (D.linear.coefficient t).coefficient (-x) = (D.linear.coefficient t).coefficient x)
    (hQ : ∀ t i x, ((D.quadratic i).coefficient t).coefficient (-x) =
      -((D.quadratic i).coefficient t).coefficient x)
    (hzOdd : ∀ t, oddReflection period (q + 1) (D.approximation t) = D.approximation t)
    (hrOdd : ∀ t, oddReflection period q (D.residual t) = D.residual t)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hi : u ⟨0, le_rfl, hT⟩ = 0)
    (hu : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r ↦ value period (extendPath T hT u r))
        (value period
            ((D.coefficients period hq).apply ⟨t, ht.1.le, ht.2.le⟩ (u ⟨t, ht.1.le, ht.2.le⟩))) t)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : ∀ t, value period (u t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∀ t, oddReflection period (q + 1) (u t) = u t := by
  let v := (oddReflection period (q + 1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u
  have hv0 : v ⟨0, le_rfl, hT⟩ = 0 := by
    change oddReflection period (q + 1) (u ⟨0, le_rfl, hT⟩) = 0
    rw [hi, map_zero]
  have hv : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r ↦ value period (extendPath T hT v r))
        (value period
            ((D.coefficients period hq).apply ⟨t, ht.1.le, ht.2.le⟩ (v ⟨t, ht.1.le, ht.2.le⟩)))
            t := by
    intro t ht
    let τ : Icc (0 : ℝ) T := ⟨t, ht.1.le, ht.2.le⟩
    have hd :=
        ((reflection period).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hu t ht)).neg
    have he := congrArg (value period (q := q))
      (correction_source_oddReflection period hq D τ (hG τ) (hL τ) (hQ τ) (hzOdd τ) (hrOdd τ) (u τ))
    rw [value_oddReflection] at he
    convert! hd using 1
    · funext r
      change value period (oddReflection period (q + 1) (u (projIcc 0 T hT r))) =
        -reflection period (value period (u (projIcc 0 T hT r)))
      exact value_oddReflection period _
    · exact he.symm
  have hvd : ∀ t, value period (v t) ∈ divergenceFreeSpace period D.κ D.direction := by
    intro t
    exact oddReflection_divergenceFree period D.κ D.direction (u t) (hud t)
  have he := inviscid_correction_unique period hq T hT D B u v (hi.trans hv0.symm) hu hv hz hud hvd
  intro t
  exact (congrArg (fun f ↦ f t) he).symm

end Euler.InviscidCorrectionParity
