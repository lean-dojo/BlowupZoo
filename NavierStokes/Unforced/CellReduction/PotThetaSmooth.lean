/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.PotThetaScalar
public import NavierStokes.Unforced.CertCell.ShapeFieldWeak

/-!
# A vector potential is jointly `C¹` and has a weak second derivative

Two things are asked of the vector potentials `θ` and `φ`: to be `C¹` in time and space together,
and to have their classical second derivative as weak one.
`Breakdown.PotentialShape.vectorPotential_contDiff_of` and
`Breakdown.PotentialShape.vectorPotential_weakSecond_of` derive both, for every pick of a potential
series, from `ScalarSmoothAwayFromOrigin` and `ScalarSmoothNearOrigin`.
`NavierStokes.Unforced.CellReduction.PotTheta` and `NavierStokes.Unforced.CellReduction.PotPhi` use
them.

## Motivation

The adjoint defect bridge asks that the vector potentials `θ` and `φ` be `C¹` in time and
space together, and that their classical second derivative be the weak one. This module
derives both from the smoothness of the potential scalars. It serves the potentials of the
adjoint defect in the cell layer, for the clause `adjoint_defect` of the extended
certificate (question `unforced`).

## The idea

A scalar that is `C¹` everywhere, with a gradient that is Lipschitz on a ball about the
origin and on every annulus, has a gradient that is Lipschitz on every ball. So each
potential scalar, and each component of a pick, is `C¹` with a gradient that is Lipschitz
on balls. At a fixed time the vector potential is the real part of a sum of fields
`g₊ e₊ + g₋ e₋ + g₀ e₀` with fixed complex vectors; each is a key field in the sense of the
shape modules, and such fields have their classical second derivative as weak second
derivative. In time each scalar is `e^{2πinσ}` times its value at time zero, which gives the
joint smoothness.

## Main results

* **all** `Breakdown.PotentialShape.vectorPotential_contDiff_of`: from
  `ScalarSmoothAwayFromOrigin` and `ScalarSmoothNearOrigin`, for valid shape parameters and a
  pick with `IsPotentialPick h F pick`, the vector potential is `C¹` in `(σ, y)`.
* **all** `Breakdown.PotentialShape.vectorPotential_weakSecond_of`: under the same hypotheses,
  at each time each partial derivative of the vector potential has the matching part of the
  classical second derivative as weak gradient.
* **all** `Breakdown.PotentialShape.scalar_smooth_of`,
  `Breakdown.PotentialShape.component_smooth_of`: a potential scalar that is admissible on
  the axis, and each component of a pick, is `C¹` with a gradient that is Lipschitz on every
  closed ball.
* **general lemma** `Breakdown.PotentialShape.Internal.slopeOn_closedBall_of_pieces`: a continuous
  function that is Lipschitz on the ball of radius `δ` and on the annuli
  `δ/2 ≤ |y| ≤ R` is Lipschitz on every ball.
* **general lemma** `Breakdown.PotentialShape.Internal.keyField_smooth`: three scalars that are `C¹`
  with gradients Lipschitz on balls give a field `coordsOfComponents` with
  `IsKeyFieldSmooth`.

There are 7 further definitions and lemmas.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.PotThetaScalar` and
`NavierStokes.Unforced.CertCell.ShapeFieldWeak`, from which the weak second derivative of a
key field comes. `Breakdown.PotentialShape.thetaPotentialRegular_of` and
`Breakdown.PotentialShape.phiPotentialRegular_of` use the results.

The module uses the shared lemma `Breakdown.weakGradient_congr_ae` of
`NavierStokes.Unforced.Space.Measure`.

The module uses the shared lemmas `Breakdown.PotentialShape.scalarValue_time` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

## What stays open

Nothing: the statements are proved for every pick, given the two smoothness propositions
as hypotheses.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace PotentialShape

open CertCell CertCell.GivenShape AdjointDefect

namespace Internal

/-- A continuous function that is Lipschitz on the ball of radius `δ` and on the annuli
`δ/2 ≤ |y| ≤ R` is Lipschitz on every ball. -/
theorem slopeOn_closedBall_of_pieces {E : Type*} [NormedAddCommGroup E] {G : Space → E} (hc : Continuous G)
    {δ : ℝ} (hδ : 0 < δ) {L₁ : NNReal} (h₁ : LipschitzOnWith L₁ G (Metric.closedBall 0 δ))
    (h₂ : ∀ R : ℝ, ∃ L : NNReal, LipschitzOnWith L G {y : Space | δ / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R}) (R : ℝ) :
    ∃ L : NNReal, LipschitzOnWith L G (Metric.closedBall 0 R) := by
  obtain ⟨L₂, hL₂⟩ := h₂ R
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn hc.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  refine ⟨max L₁ L₂ + Real.toNNReal (8 * max M 0 / δ), LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have hK : ((max L₁ L₂ + Real.toNNReal (8 * max M 0 / δ) : NNReal) : ℝ) =
      max (L₁ : ℝ) L₂ + 8 * max M 0 / δ := by
    rw [NNReal.coe_add, NNReal.coe_max, Real.coe_toNNReal _ (by positivity)]
  rw [hK]
  have hd0 : 0 ≤ dist x y := dist_nonneg
  have hL1 : (L₁ : ℝ) ≤ max (L₁ : ℝ) L₂ := le_max_left _ _
  have hL2 : (L₂ : ℝ) ≤ max (L₁ : ℝ) L₂ := le_max_right _ _
  have hL0 : 0 ≤ max (L₁ : ℝ) L₂ := le_trans L₁.2 hL1
  have hB : 0 ≤ 8 * max M 0 / δ * dist x y := by positivity
  by_cases hfar : δ / 4 ≤ dist x y
  · have h1 : dist (G x) (G y) ≤ 2 * max M 0 := by
      rw [dist_eq_norm]
      have e1 := norm_sub_le (G x) (G y)
      have e2 := (hM x hx).trans (le_max_left M 0)
      have e3 := (hM y hy).trans (le_max_left M 0)
      linarith
    have h2 : 2 * max M 0 ≤ 8 * max M 0 / δ * dist x y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      nlinarith
    have h3 : 0 ≤ max (L₁ : ℝ) L₂ * dist x y := mul_nonneg hL0 hd0
    nlinarith
  · rw [not_le] at hfar
    have habs := abs_norm_sub_norm_le x y
    rw [← dist_eq_norm] at habs
    have hab := abs_le.1 habs
    by_cases hin : ‖x‖ ≤ δ / 2 ∨ ‖y‖ < δ / 2
    · have hxδ : x ∈ Metric.closedBall (0 : Space) δ := by
        rw [mem_closedBall_zero_iff]
        rcases hin with h | h <;> linarith
      have hyδ : y ∈ Metric.closedBall (0 : Space) δ := by
        rw [mem_closedBall_zero_iff]
        rcases hin with h | h <;> linarith
      have e := h₁.dist_le_mul x hxδ y hyδ
      have e2 : (L₁ : ℝ) * dist x y ≤ max (L₁ : ℝ) L₂ * dist x y := mul_le_mul_of_nonneg_right hL1 hd0
      nlinarith
    · rw [not_or, not_le, not_lt] at hin
      have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
      have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 hy
      have e := hL₂.dist_le_mul x ⟨hin.1.le, hxR⟩ y ⟨hin.2, hyR⟩
      have e2 : (L₂ : ℝ) * dist x y ≤ max (L₁ : ℝ) L₂ * dist x y := mul_le_mul_of_nonneg_right hL2 hd0
      nlinarith

def plusCoords : Fin 3 → ℂ := ![1 / 2, 1 / (2 * Complex.I), 0]

def minusCoords : Fin 3 → ℂ := ![1 / 2, -(1 / (2 * Complex.I)), 0]

def axialCoords : Fin 3 → ℂ := ![0, 0, 1]

theorem coordsOfComponents_eq_smul (a b c : ℂ) :
    coordsOfComponents a b c = a • plusCoords + b • minusCoords + c • axialCoords := by
  funext i
  fin_cases i <;> simp [coordsOfComponents, plusCoords, minusCoords, axialCoords] <;> field_simp; ring_nf;
    simp only [Complex.I_sq]; ring

def scaleToVector (u : Fin 3 → ℂ) : ℂ →L[ℝ] (Fin 3 → ℂ) := (ContinuousLinearMap.id ℝ ℂ).smulRight u

theorem smulRight_eq_comp (u : Fin 3 → ℂ) (X : Space →L[ℝ] ℂ) : X.smulRight u = (scaleToVector u).comp X := by
  ext v i
  simp [scaleToVector]

theorem slopeOn_smulRight {g : Space → ℂ} {s : Set Space} {L : NNReal} (u : Fin 3 → ℂ)
    (h : LipschitzOnWith L (fderiv ℝ g) s) :
    LipschitzOnWith (‖ContinuousLinearMap.compL ℝ Space ℂ (Fin 3 → ℂ) (scaleToVector u)‖₊ * L)
      (fun y => (fderiv ℝ g y).smulRight u) s := by
  have e : (fun y => (fderiv ℝ g y).smulRight u) =
      fun y => ContinuousLinearMap.compL ℝ Space ℂ (Fin 3 → ℂ) (scaleToVector u) (fderiv ℝ g y) := by
    funext y
    rw [smulRight_eq_comp]
    rfl
  rw [e]
  exact (ContinuousLinearMap.compL ℝ Space ℂ (Fin 3 → ℂ) (scaleToVector u)).lipschitzWith.comp_lipschitzOnWith h

/-- Three scalars that are `C¹` with gradients Lipschitz on balls give a field `coordsOfComponents`
with `IsKeyFieldSmooth`. -/
theorem keyField_smooth {gp gn gz : Space → ℂ}
    (hp : ContDiff ℝ 1 gp ∧ ∀ R : ℝ, ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ gp) (Metric.closedBall 0 R))
    (hn : ContDiff ℝ 1 gn ∧ ∀ R : ℝ, ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ gn) (Metric.closedBall 0 R))
    (hz : ContDiff ℝ 1 gz ∧ ∀ R : ℝ, ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ gz) (Metric.closedBall 0 R)) :
    IsKeyFieldSmooth (fun y => coordsOfComponents (gp y) (gn y) (gz y)) := by
  have e : (fun y => coordsOfComponents (gp y) (gn y) (gz y)) =
      fun y => gp y • plusCoords + gn y • minusCoords + gz y • axialCoords := by
    funext y
    exact coordsOfComponents_eq_smul _ _ _
  rw [e]
  have hd : ∀ y, HasFDerivAt (fun y => gp y • plusCoords + gn y • minusCoords + gz y • axialCoords)
      ((fderiv ℝ gp y).smulRight plusCoords + (fderiv ℝ gn y).smulRight minusCoords +
        (fderiv ℝ gz y).smulRight axialCoords) y := fun y =>
    ((((hp.1.differentiable one_ne_zero) y).hasFDerivAt.smul_const plusCoords).add
      (((hn.1.differentiable one_ne_zero) y).hasFDerivAt.smul_const minusCoords)).add
      (((hz.1.differentiable one_ne_zero) y).hasFDerivAt.smul_const axialCoords)
  refine ⟨((hp.1.smul contDiff_const).add (hn.1.smul contDiff_const)).add (hz.1.smul contDiff_const), fun R => ?_⟩
  have hf : fderiv ℝ (fun y => gp y • plusCoords + gn y • minusCoords + gz y • axialCoords) =
      fun y => (fderiv ℝ gp y).smulRight plusCoords + (fderiv ℝ gn y).smulRight minusCoords +
        (fderiv ℝ gz y).smulRight axialCoords := by
    funext y
    exact (hd y).fderiv
  rw [hf]
  obtain ⟨L1, h1⟩ := hp.2 R
  obtain ⟨L2, h2⟩ := hn.2 R
  obtain ⟨L3, h3⟩ := hz.2 R
  exact ⟨_, ((slopeOn_smulRight plusCoords h1).add (slopeOn_smulRight minusCoords h2)).add
    (slopeOn_smulRight axialCoords h3)⟩

end Internal

theorem scalar_smooth_of (hoff : ScalarSmoothAwayFromOrigin) (hnear : ScalarSmoothNearOrigin) {h : ℕ}
    {P : ShapeParams} {κ : FieldKey} {M : ℤ} {withSine : Bool} {S : PotScalar} (σ : ℝ) (hP : IsShapeParams P)
    (hS : IsPotentialScalar 2 h S) (hA : AxisAdmissible M withSine S) :
    ContDiff ℝ 1 (scalarValue P κ M withSine S σ) ∧
      ∀ R : ℝ, ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ (scalarValue P κ M withSine S σ)) (Metric.closedBall 0 R) := by
  obtain ⟨hc, hl⟩ := hoff P κ M withSine S σ hP hS.smooth_class hA
  obtain ⟨h0, δ, hδ, L₁, hL₁⟩ := hnear P κ M withSine S σ hP hS.smooth_class hA hS.start_order
  have hcd : ContDiff ℝ 1 (scalarValue P κ M withSine S σ) := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y = 0
    · subst hy
      exact h0
    · exact hc y hy
  exact ⟨hcd, Internal.slopeOn_closedBall_of_pieces (hcd.continuous_fderiv one_ne_zero) hδ hL₁
    fun R => hl (δ / 2) R (by positivity)⟩

theorem component_smooth_of (hoff : ScalarSmoothAwayFromOrigin) (hnear : ScalarSmoothNearOrigin) {h : ℕ}
    {P : ShapeParams} {F : PotentialSeries} {pick : PotKeyData → PotComponent → PotScalar} (hP : IsShapeParams P)
    (hF : IsPotentialPick h F pick) {κ : FieldKey} (hκ : κ ∈ F.keys) (c : PotComponent) (σ : ℝ) :
    ContDiff ℝ 1 (componentValue P κ (pick (F.data κ)) c σ) ∧
      ∀ R : ℝ, ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ (componentValue P κ (pick (F.data κ)) c σ))
        (Metric.closedBall 0 R) :=
  scalar_smooth_of hoff hnear σ hP (hF.scalar κ hκ c) (axisAdmissible_of_pick hF P.azimuthOrder hκ c)

/-- If `ScalarSmoothAwayFromOrigin` and `ScalarSmoothNearOrigin` hold, the vector potential
`vectorPotential P F pick` is `C¹` in `(σ, y)`. It assumes valid shape parameters `P` and
`IsPotentialPick h F pick`. The two hypotheses say that a potential scalar
`scalarValue P κ M withSine S σ` with `IsJetClass 1 1 S.amp` and `AxisAdmissible M withSine S` is
`C¹` with Lipschitz gradient on every annulus away from the origin and, under a vanishing condition
at the start of its amplitude, on a ball about the origin. -/
theorem vectorPotential_contDiff_of (hoff : ScalarSmoothAwayFromOrigin) (hnear : ScalarSmoothNearOrigin) {h : ℕ}
    {P : ShapeParams} {F : PotentialSeries} {pick : PotKeyData → PotComponent → PotScalar} (hP : IsShapeParams P)
    (hF : IsPotentialPick h F pick) :
    ContDiff ℝ 1 (fun z : ℝ × Space => vectorPotential P F pick z.1 z.2) := by
  have key : ∀ κ c σ y, componentValue P κ (pick (F.data κ)) c σ y =
      Complex.exp (((2 * Real.pi * (labelTime κ.label : ℝ) * σ : ℝ) : ℂ) * Complex.I) *
        componentValue P κ (pick (F.data κ)) c 0 y := fun κ c σ y => scalarValue_time _ _ _ _ _ _ _
  have e : (fun z : ℝ × Space => vectorPotential P F pick z.1 z.2) = fun z => realPartVec (∑ κ ∈ F.keys,
      ((Complex.exp (((2 * Real.pi * (labelTime κ.label : ℝ) * z.1 : ℝ) : ℂ) * Complex.I) *
          componentValue P κ (pick (F.data κ)) .plus 0 z.2) • Internal.plusCoords +
        (Complex.exp (((2 * Real.pi * (labelTime κ.label : ℝ) * z.1 : ℝ) : ℂ) * Complex.I) *
          componentValue P κ (pick (F.data κ)) .minus 0 z.2) • Internal.minusCoords +
        (Complex.exp (((2 * Real.pi * (labelTime κ.label : ℝ) * z.1 : ℝ) : ℂ) * Complex.I) *
          componentValue P κ (pick (F.data κ)) .axial 0 z.2) • Internal.axialCoords)) := by
    funext z
    simp only [vectorPotential]
    congr 1
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Internal.coordsOfComponents_eq_smul, key κ .plus z.1, key κ .minus z.1, key κ .axial z.1]
  rw [e]
  refine realPartVec.contDiff.comp (ContDiff.sum fun κ hκ => ?_)
  have he : ContDiff ℝ 1 fun z : ℝ × Space =>
      Complex.exp (((2 * Real.pi * (labelTime κ.label : ℝ) * z.1 : ℝ) : ℂ) * Complex.I) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const)
  have hc : ∀ c, ContDiff ℝ 1 fun z : ℝ × Space => componentValue P κ (pick (F.data κ)) c 0 z.2 := fun c =>
    (component_smooth_of hoff hnear hP hF hκ c 0).1.comp contDiff_snd
  exact (((he.mul (hc .plus)).smul contDiff_const).add ((he.mul (hc .minus)).smul contDiff_const)).add
    ((he.mul (hc .axial)).smul contDiff_const)

/-- If `ScalarSmoothAwayFromOrigin` and `ScalarSmoothNearOrigin` hold, each partial derivative of
the vector potential has a weak gradient at each time `σ`. For `A = vectorPotential P F pick σ` and
every `j`, the weak gradient of `y ↦ fderiv ℝ A y e_j` is `y ↦ (secondDeriv A y).flip e_j`, the
matching part of the classical second derivative. It assumes valid shape parameters `P` and
`IsPotentialPick h F pick`. -/
theorem vectorPotential_weakSecond_of (hoff : ScalarSmoothAwayFromOrigin) (hnear : ScalarSmoothNearOrigin) {h : ℕ}
    {P : ShapeParams} {F : PotentialSeries} {pick : PotKeyData → PotComponent → PotScalar} (hP : IsShapeParams P)
    (hF : IsPotentialPick h F pick) (σ : ℝ) (j : Fin 3) :
    IsWeakGradient (fun y => fderiv ℝ (vectorPotential P F pick σ) y (unitVector j))
      (fun y => (secondDeriv (vectorPotential P F pick σ) y).flip (unitVector j)) := by
  set f : FieldKey → Space → Fin 3 → ℂ := fun κ y =>
    coordsOfComponents (componentValue P κ (pick (F.data κ)) .plus σ y)
      (componentValue P κ (pick (F.data κ)) .minus σ y) (componentValue P κ (pick (F.data κ)) .axial σ y) with hfdef
  have hf : ∀ κ ∈ F.keys, IsKeyFieldSmooth (f κ) := fun κ hκ =>
    Internal.keyField_smooth (component_smooth_of hoff hnear hP hF hκ .plus σ)
      (component_smooth_of hoff hnear hP hF hκ .minus σ) (component_smooth_of hoff hnear hP hF hκ .axial σ)
  have hV : vectorPotential P F pick σ = fun x => realPartVec (∑ κ ∈ F.keys, f κ x) := rfl
  have hw := CertCell.GivenShape.Internal.weakSecondDeriv_of_keys hf j
  rw [hV]
  refine weakGradient_congr_ae hw ?_
  set L := ContinuousLinearMap.compL ℝ Space (Fin 3 → ℂ) Space realPartVec with hLdef
  have hLapp : ∀ X : Space →L[ℝ] (Fin 3 → ℂ), L X = realPartVec.comp X := fun X => rfl
  have hW : ∀ y, fderiv ℝ (fun x => realPartVec (∑ κ ∈ F.keys, f κ x)) y = ∑ κ ∈ F.keys, L (fderiv ℝ (f κ) y) := by
    intro y
    have hs : HasFDerivAt (fun x => ∑ κ ∈ F.keys, f κ x) (∑ κ ∈ F.keys, fderiv ℝ (f κ) y) y :=
      HasFDerivAt.fun_sum fun κ hκ => (((hf κ hκ).smooth.differentiable one_ne_zero) y).hasFDerivAt
    rw [← map_sum, hLapp]
    exact (realPartVec.hasFDerivAt.comp y hs).fderiv
  have hWf : (fun x => fderiv ℝ (fun x => realPartVec (∑ κ ∈ F.keys, f κ x)) x) =
      fun x => ∑ κ ∈ F.keys, L (fderiv ℝ (f κ) x) := funext hW
  have hall : ∀ᵐ y ∂(volume : Measure Space), ∀ κ ∈ F.keys, DifferentiableAt ℝ (fderiv ℝ (f κ)) y :=
    (Filter.eventually_all_finset F.keys).2 fun κ hκ =>
      ae_differentiableAt_of_slopeOn (hf κ hκ).gradient_slope_bound
  filter_upwards [hall] with y hy
  have hd : HasFDerivAt (fun x => ∑ κ ∈ F.keys, L (fderiv ℝ (f κ) x))
      (∑ κ ∈ F.keys, L.comp (fderiv ℝ (fun x => fderiv ℝ (f κ) x) y)) y :=
    HasFDerivAt.fun_sum fun κ hκ => L.hasFDerivAt.comp y (hy κ hκ).hasFDerivAt
  simp only [secondDeriv]
  rw [hWf, hd.fderiv]

end PotentialShape

end Breakdown
