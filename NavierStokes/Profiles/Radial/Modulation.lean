/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import CAS.ExactTactic
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Rapid radial modulation

Proposition C.2 modulates the angular profile multiplicatively and the axial profile additively,
`E · exp(A(X, η, n log X) / n)` and `U + B(X, η, n log X) / n` in equation (C.12), with primitives
periodic in the phase. The results are the chain rules for the rapid phase, the exact angular and
axial shear identities, and the zero-mean periodic primitive that prescribes them.
`uniform_modulatedE_eta_jets` and its axial counterpart show that every fixed parameter derivative
of the modulated profiles is within `C_k / n` of the unmodulated one on a compact set of radii.
Frequencies are positive real numbers, so the results cover the positive integers used in the paper.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition C.2: the modulation (C.12) with the primitives (C.11), the shears (C.13) and the
  bound (C.14).
-/

public section

noncomputable section

namespace NavierStokes.RadialModulation

open Set MeasureTheory
open scoped ContDiff Topology

/-- Points `(X, η, θ)` of radius, parameter and phase. -/
abbrev PhasePoint := ℝ × ℝ × ℝ
/-- A profile in the radius and the parameter. -/
abbrev BaseProfile := ℝ → ℝ → ℝ
/-- A primitive in the radius, the parameter and the phase. -/
abbrev PrimitiveProfile := PhasePoint → ℝ

/-- The point on the graph of the rapid phase `θ = n log X`. -/
@[expose] def phasePoint (n X η : ℝ) : PhasePoint := (X, η, n * Real.log X)
/-- The radial partial derivative of a primitive. -/
@[expose] def partialX (A : PrimitiveProfile) (z : PhasePoint) : ℝ := fderiv ℝ A z (1, 0, 0)
/-- The phase partial derivative of a primitive. -/
@[expose] def partialTheta (A : PrimitiveProfile) (z : PhasePoint) : ℝ := fderiv ℝ A z (0, 0, 1)

/-- The angular profile modulated multiplicatively, `E · exp(A(X, η, n log X) / n)`. -/
@[expose] def modulatedE (n : ℝ) (E : BaseProfile) (A : PrimitiveProfile) (X η : ℝ) : ℝ :=
  E X η * Real.exp (A (phasePoint n X η) / n)

/-- The axial profile modulated additively, `U + B(X, η, n log X) / n`. -/
@[expose] def modulatedU (n : ℝ) (U : BaseProfile) (B : PrimitiveProfile) (X η : ℝ) : ℝ :=
  U X η + B (phasePoint n X η) / n

/-- The modulated angular profile is smooth at every nonzero radius. -/
theorem modulatedE_contDiffAt
    (E : BaseProfile) (A : PrimitiveProfile) (n X η : ℝ)
    (hE : ContDiff ℝ ∞ (Function.uncurry E)) (hA : ContDiff ℝ ∞ A) (hX : X ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (modulatedE n E A)) (X, η) := by
  have hgraph : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ phasePoint n z.1 z.2) (X, η) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk
      (contDiffAt_const.mul (contDiffAt_fst.log hX)))
  exact hE.contDiffAt.mul (((hA.contDiffAt.comp (X, η) hgraph).div_const n).exp)

/-- The modulated axial profile is smooth at every nonzero radius. -/
theorem modulatedU_contDiffAt
    (U : BaseProfile) (B : PrimitiveProfile) (n X η : ℝ)
    (hU : ContDiff ℝ ∞ (Function.uncurry U)) (hB : ContDiff ℝ ∞ B) (hX : X ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (modulatedU n U B)) (X, η) := by
  have hgraph : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ phasePoint n z.1 z.2) (X, η) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk
      (contDiffAt_const.mul (contDiffAt_fst.log hX)))
  exact hU.contDiffAt.add ((hB.contDiffAt.comp (X, η) hgraph).div_const n)

/-- The rapid radial phase contributes exactly `(n/X) A_θ`. -/
private theorem phase_hasDerivAt_X
    (A : PrimitiveProfile) (n X η : ℝ) (hX : X ≠ 0)
    (hA : DifferentiableAt ℝ A (phasePoint n X η)) :
    HasDerivAt (fun r ↦ A (phasePoint n r η))
      (partialX A (phasePoint n X η) +
        (n / X) * partialTheta A (phasePoint n X η)) X := by
  have hg := (hasDerivAt_id X).prodMk
    ((hasDerivAt_const X η).prodMk ((Real.hasDerivAt_log hX).const_mul n))
  have hc := hA.hasFDerivAt.comp_hasDerivAt X hg
  have hv : (1, (0, n * X⁻¹)) =
      (1, 0, 0) + (n / X) • ((0, 0, 1) : PhasePoint) := by cas
  rw [hv, map_add, map_smul] at hc
  simpa only [id_eq, phasePoint, Function.comp_def, partialX, partialTheta, smul_eq_mul] using hc

/-- Exact angular shear: the only error after the primitive prescription is
the slow radial derivative of `A`, divided by frequency. -/
theorem angular_shear_exact
    (E : BaseProfile) (A : PrimitiveProfile) (n X η aL : ℝ)
    (hn : n ≠ 0) (hX : X ≠ 0) (hE0 : E X η ≠ 0)
    (hE : DifferentiableAt ℝ (fun r ↦ E r η) X)
    (hA : DifferentiableAt ℝ A (phasePoint n X η))
    (hprescribed : partialTheta A (phasePoint n X η) =
      -(aL - (1 - 2 * X * deriv (fun r ↦ E r η) X / E X η)) / 2) :
    1 - 2 * X * deriv (fun r ↦ modulatedE n E A r η) X / modulatedE n E A X η =
      aL - 2 * X * partialX A (phasePoint n X η) / n := by
  have modulatedE_hasDerivAt_X (E : BaseProfile) (A : PrimitiveProfile) (n X η : ℝ) (hn : n ≠ 0)
      (hX : X ≠ 0)
      (hE : DifferentiableAt ℝ (fun r ↦ E r η) X)
      (hA : DifferentiableAt ℝ A (phasePoint n X η)) :
      HasDerivAt (fun r ↦ modulatedE n E A r η)
        (Real.exp (A (phasePoint n X η) / n) *
          (deriv (fun r ↦ E r η) X + E X η *
            (partialX A (phasePoint n X η) / n + partialTheta A (phasePoint n X η) / X))) X := by
    have hd := hE.hasDerivAt.mul (((phase_hasDerivAt_X A n X η hX hA).div_const n).exp)
    apply hd.congr_deriv
    cas
  rw [(modulatedE_hasDerivAt_X E A n X η hn hX hE hA).deriv]
  unfold modulatedE
  rw [hprescribed]
  cas

/-- Exact axial shear, including the multiplicative correction caused by the
changed angular velocity in its denominator. -/
theorem axial_shear_exact
    (E U : BaseProfile) (A B : PrimitiveProfile) (n X η bL : ℝ)
    (hn : n ≠ 0) (hX : X ≠ 0) (hE0 : E X η ≠ 0)
    (hU : DifferentiableAt ℝ (fun r ↦ U r η) X)
    (hB : DifferentiableAt ℝ B (phasePoint n X η))
    (hprescribed : partialTheta B (phasePoint n X η) =
      E X η * (bL - 2 * X * deriv (fun r ↦ U r η) X / E X η) / 2) :
    2 * X * deriv (fun r ↦ modulatedU n U B r η) X / modulatedE n E A X η =
      (bL + 2 * X * partialX B (phasePoint n X η) / (n * E X η)) /
        Real.exp (A (phasePoint n X η) / n) := by
  have modulatedU_hasDerivAt_X (U : BaseProfile) (B : PrimitiveProfile) (n X η : ℝ) (hn : n ≠ 0)
      (hX : X ≠ 0)
      (hU : DifferentiableAt ℝ (fun r ↦ U r η) X)
      (hB : DifferentiableAt ℝ B (phasePoint n X η)) :
      HasDerivAt (fun r ↦ modulatedU n U B r η)
        (deriv (fun r ↦ U r η) X + partialX B (phasePoint n X η) / n +
          partialTheta B (phasePoint n X η) / X) X := by
    have hd := hU.hasDerivAt.add ((phase_hasDerivAt_X B n X η hX hB).div_const n)
    apply hd.congr_deriv
    cas
  rw [(modulatedU_hasDerivAt_X U B n X η hn hX hU hB).deriv]
  unfold modulatedE
  rw [hprescribed]
  cas

/-- The primitive is an interval integral. -/
@[expose] def periodicPrimitive (q : ℝ → ℝ) (θ : ℝ) : ℝ := intervalIntegral q 0 θ volume

/-- Zero mean is precisely what removes the drift of the integral primitive. -/
theorem periodicPrimitive_periodic
    (q : ℝ → ℝ) (hq : Continuous q) (hperiodic : Function.Periodic q 1)
    (hzero : intervalIntegral q 0 1 volume = 0) :
    Function.Periodic (periodicPrimitive q) 1 := by
  intro θ
  simpa only [periodicPrimitive, zero_add, hzero, add_zero] using
    hperiodic.intervalIntegral_add_eq_add 0 θ (fun a b ↦ hq.intervalIntegrable a b)

/-- Subtracting the primitive's mean fixes the zero-mean normalization. -/
@[expose] def zeroMeanPrimitive (q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  periodicPrimitive q θ - intervalIntegral (periodicPrimitive q) 0 1 volume

/-- The zero-mean primitive of a continuous function has derivative the function. -/
theorem zeroMeanPrimitive_hasDerivAt
    (q : ℝ → ℝ) (hq : Continuous q) (θ : ℝ) :
    HasDerivAt (zeroMeanPrimitive q) (q θ) θ := by
  have periodicPrimitive_hasDerivAt (q : ℝ → ℝ) (hq : Continuous q) (θ : ℝ) :
      HasDerivAt (periodicPrimitive q) (q θ) θ :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 θ)
      hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  exact (periodicPrimitive_hasDerivAt q hq θ).sub_const _

/-! ### Uniform bounds for every fixed parameter jet -/

/-- Coordinates are amplitude, radius, parameter, periodic angle. -/
abbrev FamilyPoint := ℝ × PhasePoint

/-- The parameter direction in family coordinates. -/
private def etaDirection : FamilyPoint := (0, 0, 1, 0)
/-- The amplitude direction in family coordinates. -/
private def amplitudeDirection : FamilyPoint := (1, 0, 0, 0)

/-- Iterated directional derivatives in the parameter coordinate. -/
def etaJet : ℕ → (FamilyPoint → ℝ) → FamilyPoint → ℝ
  | 0, F => F
  | k + 1, F => fun z ↦ fderiv ℝ (etaJet k F) z etaDirection

/-- Parameter jets of a smooth family are smooth. -/
private theorem etaJet_contDiff (F : FamilyPoint → ℝ) (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    ContDiff ℝ ∞ (etaJet k F) := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

/-- A smooth periodic family varies by `C_k/n` in each fixed η derivative,
uniformly on compact radius/parameter sets and all angles. The constant is
proved to exist by compactness of the next derivative, then the MVT. -/
theorem uniform_periodic_family_eta_jets
    (F : FamilyPoint → ℝ) (hF : ContDiff ℝ ∞ F)
    (hperiodic : ∀ ε X η, Function.Periodic (fun θ ↦ F (ε, X, η, θ)) 1)
    (KX Kη : Set ℝ) (hKX : IsCompact KX) (hKη : IsCompact Kη) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 1 ≤ n → ∀ X ∈ KX, ∀ η ∈ Kη, ∀ θ : ℝ,
      |iteratedDeriv k (fun e ↦ F (1 / n, X, e, θ)) η -
        iteratedDeriv k (fun e ↦ F (0, X, e, θ)) η| ≤ C / n := by
  have etaJet_eq_iteratedDeriv (F : FamilyPoint → ℝ) (hF : ContDiff ℝ ∞ F) (k : ℕ) (ε X η θ : ℝ) :
      iteratedDeriv k (fun e ↦ F (ε, X, e, θ)) η = etaJet k F (ε, X, η, θ) := by
    induction k generalizing η with
    | zero => rfl
    | succ k ih =>
      rw [iteratedDeriv_succ]
      rw [show iteratedDeriv k (fun e ↦ F (ε, X, e, θ)) =
        (fun e ↦ etaJet k F (ε, X, e, θ)) from funext ih]
      have hd := ((etaJet_contDiff F hF k).differentiable (by simp) (ε, X, η, θ)).hasFDerivAt
      have hg := (hasDerivAt_const η ε).prodMk
        ((hasDerivAt_const η X).prodMk
          ((hasDerivAt_id η).prodMk (hasDerivAt_const η θ)))
      exact (hd.comp_hasDerivAt η hg).deriv
  have hj := etaJet_contDiff F hF k
  have hdj : ContDiff ℝ ∞ (fderiv ℝ (etaJet k F)) := hj.fderiv_right (by simp)
  have hd : Continuous (fun z ↦ fderiv ℝ (etaJet k F) z amplitudeDirection) :=
    (hdj.clm_apply contDiff_const).continuous
  have hcompact : IsCompact ((Icc (0 : ℝ) 1) ×ˢ (KX ×ˢ (Kη ×ˢ Icc (0 : ℝ) 1))) :=
    isCompact_Icc.prod (hKX.prod (hKη.prod isCompact_Icc))
  obtain ⟨C₀, hC₀⟩ := hcompact.exists_bound_of_continuousOn hd.continuousOn
  let C := max C₀ 0
  have hlocal : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ X ∈ KX, ∀ η ∈ Kη,
      ∀ θ ∈ Icc (0 : ℝ) 1,
      |etaJet k F (ε, X, η, θ) - etaJet k F (0, X, η, θ)| ≤ C * ε := by
    intro ε hε X hX η hη θ hθ
    have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun a ↦ etaJet k F (a, X, η, θ))
          (fderiv ℝ (etaJet k F) (s, X, η, θ) amplitudeDirection) (Icc (0 : ℝ) 1) s := by
      intro s _
      have hg := (hasDerivAt_id s).prodMk (hasDerivAt_const s ((X, η, θ) : PhasePoint))
      exact (((hj.differentiable (by simp) (s, X, η, θ)).hasFDerivAt).comp_hasDerivAt
        s hg).hasDerivWithinAt
    have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ (etaJet k F) (s, X, η, θ) amplitudeDirection‖ ≤ C := by grind
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (convex_Icc (0 : ℝ) 1) (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩) hε
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hε.1] using hm
  refine ⟨C, le_max_right _ _, ?_⟩
  intro n hn X hX η hη θ
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hε : 1 / n ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg zero_le_one hn0.le, (div_le_one hn0).mpr hn⟩
  have hθ : Int.fract θ ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩
  have heq : ∀ ε, (fun e ↦ F (ε, X, e, θ)) = (fun e ↦ F (ε, X, e, Int.fract θ)) := by
    intro ε
    funext e
    symm
    simpa only [Int.fract, mul_one] using
      (hperiodic ε X e).sub_int_mul_eq (x := θ) (Int.floor θ)
  rw [heq (1 / n), heq 0, etaJet_eq_iteratedDeriv F hF, etaJet_eq_iteratedDeriv F hF]
  have h := hlocal (1 / n) hε X hX η hη (Int.fract θ) hθ
  simpa only [mul_one_div] using h

/-- The angular modulation with the amplitude `1/n` replaced by a free coordinate. -/
@[expose] def angularFamily (E : BaseProfile) (A : PrimitiveProfile) (z : FamilyPoint) : ℝ :=
  E z.2.1 z.2.2.1 * Real.exp (z.1 * A z.2)

/-- The axial modulation with the amplitude `1/n` replaced by a free coordinate. -/
@[expose] def axialFamily (U : BaseProfile) (B : PrimitiveProfile) (z : FamilyPoint) : ℝ :=
  U z.2.1 z.2.2.1 + z.1 * B z.2

/-- Uniform `O(1/n)` closeness in every fixed η derivative of E. Taking `KX = [Xa,Xb]` with
`0 < Xa` gives the compact positive annulus of Proposition C.2. -/
theorem uniform_modulatedE_eta_jets
    (E : BaseProfile) (A : PrimitiveProfile)
    (hE : ContDiff ℝ ∞ (Function.uncurry E)) (hA : ContDiff ℝ ∞ A)
    (hperiodic : ∀ X η, Function.Periodic (fun θ ↦ A (X, η, θ)) 1)
    (KX Kη : Set ℝ) (hKX : IsCompact KX) (hKη : IsCompact Kη) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 1 ≤ n → ∀ X ∈ KX, ∀ η ∈ Kη,
      |iteratedDeriv k (modulatedE n E A X) η - iteratedDeriv k (E X) η| ≤ C / n := by
  have hF : ContDiff ℝ ∞ (angularFamily E A) := by
    unfold angularFamily
    change ContDiff ℝ ∞ (fun z : FamilyPoint ↦
      (Function.uncurry E) (z.2.1, z.2.2.1) * Real.exp (z.1 * A z.2))
    have hbase : ContDiff ℝ ∞ (fun z : FamilyPoint ↦ (z.2.1, z.2.2.1)) :=
      contDiff_snd.fst.prodMk contDiff_snd.snd.fst
    exact (hE.comp hbase).mul ((contDiff_fst.mul (hA.comp contDiff_snd)).exp)
  have hP : ∀ ε X η, Function.Periodic (fun θ ↦ angularFamily E A (ε, X, η, θ)) 1 := by
    intro ε X η θ
    simp only [angularFamily, hperiodic X η θ]
  obtain ⟨C, hC, hbound⟩ := uniform_periodic_family_eta_jets
    (angularFamily E A) hF hP KX Kη hKX hKη k
  refine ⟨C, hC, ?_⟩
  intro n hn X hX η hη
  unfold modulatedE
  simpa only [angularFamily, phasePoint, zero_mul, Real.exp_zero, mul_one,
    div_eq_mul_inv, one_mul, mul_comm (n⁻¹)] using hbound n hn X hX η hη (n * Real.log X)

/-- Uniform `O(1/n)` closeness in every fixed η derivative of U. -/
theorem uniform_modulatedU_eta_jets
    (U : BaseProfile) (B : PrimitiveProfile)
    (hU : ContDiff ℝ ∞ (Function.uncurry U)) (hB : ContDiff ℝ ∞ B)
    (hperiodic : ∀ X η, Function.Periodic (fun θ ↦ B (X, η, θ)) 1)
    (KX Kη : Set ℝ) (hKX : IsCompact KX) (hKη : IsCompact Kη) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 1 ≤ n → ∀ X ∈ KX, ∀ η ∈ Kη,
      |iteratedDeriv k (modulatedU n U B X) η - iteratedDeriv k (U X) η| ≤ C / n := by
  have hF : ContDiff ℝ ∞ (axialFamily U B) := by
    unfold axialFamily
    change ContDiff ℝ ∞ (fun z : FamilyPoint ↦
      (Function.uncurry U) (z.2.1, z.2.2.1) + z.1 * B z.2)
    have hbase : ContDiff ℝ ∞ (fun z : FamilyPoint ↦ (z.2.1, z.2.2.1)) :=
      contDiff_snd.fst.prodMk contDiff_snd.snd.fst
    exact (hU.comp hbase).add (contDiff_fst.mul (hB.comp contDiff_snd))
  have hP : ∀ ε X η, Function.Periodic (fun θ ↦ axialFamily U B (ε, X, η, θ)) 1 := by
    intro ε X η θ
    simp only [axialFamily, hperiodic X η θ]
  obtain ⟨C, hC, hbound⟩ := uniform_periodic_family_eta_jets
    (axialFamily U B) hF hP KX Kη hKX hKη k
  refine ⟨C, hC, ?_⟩
  intro n hn X hX η hη
  unfold modulatedU
  simpa only [axialFamily, phasePoint, zero_mul, add_zero,
    div_eq_mul_inv, one_mul, mul_comm (n⁻¹)] using hbound n hn X hX η hη (n * Real.log X)

end NavierStokes.RadialModulation
