/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.StAngularMode
public import NavierStokes.Unforced.FracCell.StCircleWeak
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis
public import PDE.Analysis.MeasureTheory.IntervalIntegral

/-!
# The angular column of the gradient mode in terms of the velocity mode

For a field with a weak gradient, each angular mode of the derivative along a circle about the axis
is `i k` times the mode `w` of the field plus the turning of the frame.
`Breakdown.CellCert.CellFormula.angularMode` shows that if `CircleWeakStatement` holds, then
`AngularModeStatement` holds: three such identities for every field of second order, at almost every
`(r, z)` with `r > 0`. The first is `r · gradMode G 0 1 = i k w_0 - w_1`.
`NavierStokes.Unforced.FracCell.ModeTurn` and five other modules use it.

## Motivation

In the cylindrical frame the derivative of a field along a circle about the axis is not an
independent quantity. For a Fourier mode in the angle it is the mode of the field times `i k`,
plus the turning of the frame, divided by `r`. This module proves that relation for a field
with a weak gradient. It is one of the linear relations between the data of an admissible field
in a cell. It serves the analogue with fractional dissipation, and the cell layer of the
unforced chain uses its lemmas too (question `unforced`).

## The idea

Let `(v, G, H)` be a field of second order, `n` a mode index and `k = n m`. Write `w_a` for the
mode `modeVec m n v r z a` of the frame component `a` (`0` for `e_r`, `1` for `e_θ`, `2` for
`e_z`). The mode `gradMode m n G a 1` is that of `⟨G e_θ, e_a⟩`. At almost every `(r, z)` with
`r > 0`:
`r · gradMode G 0 1 = i k w_0 - w_1`, `r · gradMode G 1 1 = i k w_1 + w_0`,
`r · gradMode G 2 1 = i k w_2`.
For a smooth field this is the derivative in `θ` of `v_r e_r + v_θ e_θ + v_z e_z`, with
`∂_θ e_r = e_θ` and `∂_θ e_θ = -e_r`. For a weak gradient the proof uses the integration by
parts on almost every circle (`CircleWeakStatement`). Each Cartesian component `⟨v, e_l⟩` has
the weak gradient `gc G l`, and the test weight on the circle is
`wt k a l θ = e^{-ikθ} (e_a(θ))_l`. Its derivative produces the factor `-i k` and the derivative
`turnUnit` of the frame.

## Main results

* **all** `Breakdown.CellCert.CellFormula.angularMode`: if `CircleWeakStatement` holds, then
  `AngularModeStatement` holds: the three identities above, for every field of second order,
  every `n`, and almost every `(r, z)` with `r > 0`.
* **all** `Breakdown.CellCert.CellFormula.Internal.AngularMode.point`: the three identities at
  one point `(r, z)`, for any `v` and `G`, if the Cartesian components of `v` and the angular
  components of `gc G l` are integrable on the circle through `(r, z)` and the integration by
  parts with the weights `wt` holds on that circle.
* **definition** `Breakdown.CellCert.CellFormula.Internal.AngularMode.fc`,
  `Breakdown.CellCert.CellFormula.Internal.AngularMode.gc`: `fc v l y = ⟨v(y), e_l⟩`, the
  Cartesian component, and `gc G l y = ∑_i ⟨G(y) e_i, e_l⟩ e_i`, its gradient
  (`Breakdown.CellCert.CellFormula.Internal.AngularMode.gc_inner`).
* **definition** `Breakdown.CellCert.CellFormula.Internal.AngularMode.wt`:
  `wt k a l θ = e^{-ikθ} (e_a(θ))_l`, with `(e_0, e_1, e_2) = (e_r, e_θ, e_z)`.
* **general lemma** `Breakdown.CellCert.CellFormula.Internal.AngularMode.wt_smooth`,
  `Breakdown.CellCert.CellFormula.Internal.AngularMode.wt_periodic`: the weight is smooth, and
  for an integer `k` it has period `2π`.
* **general lemma** `Breakdown.CellCert.CellFormula.Internal.AngularMode.loc_col`,
  `Breakdown.loc_inner` (in `NavierStokes.Unforced.Space.Measure`): a column `G e_i` of a measurable
  matrix field with integrable `entrySq` is locally integrable, and so is the inner product of a
  locally integrable field with a fixed vector.

The other 19 public declarations are steps: expansions in the Cartesian basis, the derivative
`turnUnit` of the frame, the derivative of the weight, and the two sides of the identity for
one component (`mode_eq`, `grad_eq`).

## Relations

The statement `Breakdown.CellCert.CellFormula.AngularModeStatement` is in
`NavierStokes.Unforced.FracCell.StAngularMode`. The theorem is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`,
`NavierStokes.Unforced.FracCell.ModeTurn`, `NavierStokes.Unforced.FracCell.RadialAxisCross`,
`NavierStokes.Unforced.FracCell.SharpYSharpField` and
`NavierStokes.Unforced.FracCell.StrainFaceHeightTurn`. The pointwise lemma and the helpers are
used by `NavierStokes.Unforced.CertCell.AssemblyBandTurned`,
`NavierStokes.Unforced.CertCell.LocalModeIntegrable` and
`NavierStokes.Unforced.CertCell.PatchModeWeak`.

## What stays open

`Breakdown.CellCert.CellEnergy.CircleWeakStatement` is a hypothesis here. It is proved in
`NavierStokes.Unforced.FracCell.CircleWeak` (`Breakdown.CellCert.CellEnergy.circleWeak`).
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis CellEnergy

namespace Internal.AngularMode

def turnUnit (θ : ℝ) : Fin 3 → Space := ![angularUnit θ, -radialUnit θ, 0]

def fc (v : Space → Space) (l : Fin 3) (y : Space) : ℝ := inner ℝ (v y) (unitVector l)

def gc (G : Space → (Space →L[ℝ] Space)) (l : Fin 3) (y : Space) : Space :=
  ∑ i : Fin 3, inner ℝ (G y (unitVector i)) (unitVector l) • unitVector i

/-- The test weight on a circle about the axis: the phase `e^{-ikθ}` times the Cartesian component
`l` of the frame vector `frameUnit θ a`. The frame is `(e_r, e_θ, e_z)` for `a = 0, 1, 2`, so
`wt k a l θ = e^{-ikθ} (e_a(θ))_l`. -/
def wt (k : ℝ) (a l : Fin 3) (θ : ℝ) : ℂ :=
  Complex.exp (-(k * θ : ℝ) * Complex.I) * ((frameUnit θ a l : ℝ) : ℂ)

theorem inner_comp (u w : Space) : inner ℝ u w = ∑ l : Fin 3, w l * inner ℝ u (unitVector l) := by
  conv_lhs => rw [vec_expand w]
  simp only [inner_sum, real_inner_smul_right]

theorem gc_inner (G : Space → (Space →L[ℝ] Space)) (l : Fin 3) (y w : Space) :
    inner ℝ (gc G l y) w = ∑ i : Fin 3, inner ℝ (G y (unitVector i)) (unitVector l) * w i := by
  simp only [gc, sum_inner, real_inner_smul_left, unit_inner]

theorem mat_inner (M : Space →L[ℝ] Space) (u w : Space) :
    inner ℝ (M u) w = ∑ l : Fin 3, w l * inner ℝ (∑ i : Fin 3, inner ℝ (M (unitVector i)) (unitVector l) • unitVector i) u := by
  rw [inner_comp (M u) w]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  conv_lhs => rw [vec_expand u]
  simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, unit_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem unit_hasDeriv (a l : Fin 3) (θ : ℝ) :
    HasDerivAt (fun t => frameUnit t a l) (turnUnit θ a l) θ := by
  fin_cases a <;> fin_cases l <;>
    simp [frameUnit, turnUnit, radialUnit, angularUnit, axialUnit]
  all_goals first
    | exact Real.hasDerivAt_cos θ
    | exact Real.hasDerivAt_sin θ
    | exact (Real.hasDerivAt_sin θ).neg
    | exact hasDerivAt_const θ _

theorem exp_hasDeriv (k θ : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (-(k * t : ℝ) * Complex.I))
      (Complex.exp (-(k * θ : ℝ) * Complex.I) * (-(k : ℂ) * Complex.I)) θ := by
  have hlin : HasDerivAt (fun t : ℝ => (-(k * t : ℝ) * Complex.I : ℂ)) (-(k : ℂ) * Complex.I) θ := by
    have h1 := ((hasDerivAt_id θ).const_mul k).ofReal_comp.neg.mul_const Complex.I
    exact (h1 : HasDerivAt (fun t : ℝ => (-(k * t : ℝ) * Complex.I : ℂ)) _ θ).congr_deriv (by simp)
  exact hlin.cexp

theorem wt_hasDeriv (k : ℝ) (a l : Fin 3) (θ : ℝ) :
    HasDerivAt (wt k a l) (Complex.exp (-(k * θ : ℝ) * Complex.I) *
      (-(k : ℂ) * Complex.I * ((frameUnit θ a l : ℝ) : ℂ) + ((turnUnit θ a l : ℝ) : ℂ))) θ := by
  have h := (exp_hasDeriv k θ).mul (unit_hasDeriv a l θ).ofReal_comp
  refine (h : HasDerivAt (wt k a l) _ θ).congr_deriv ?_
  ring

theorem wt_deriv (k : ℝ) (a l : Fin 3) (θ : ℝ) :
    deriv (wt k a l) θ = Complex.exp (-(k * θ : ℝ) * Complex.I) *
      (-(k : ℂ) * Complex.I * ((frameUnit θ a l : ℝ) : ℂ) + ((turnUnit θ a l : ℝ) : ℂ)) :=
  (wt_hasDeriv k a l θ).deriv

theorem wt_smooth (k : ℝ) (a l : Fin 3) : ContDiff ℝ ∞ (wt k a l) := by
  have hE : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (-(k * t : ℝ) * Complex.I)) := by
    have hlin : ContDiff ℝ ∞ (fun t : ℝ => (-(k * t : ℝ) * Complex.I : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).neg.mul contDiff_const
    exact Complex.contDiff_exp.comp hlin
  exact hE.mul (Complex.ofRealCLM.contDiff.comp (CellAnalysis.unit_smooth a l))

theorem wt_periodic (j : ℤ) (a l : Fin 3) : Function.Periodic (wt (j : ℝ) a l) (2 * Real.pi) := by
  intro θ
  simp only [wt]
  have e := CellAnalysis.unit_periodic a l θ
  simp only at e
  rw [e]
  congr 1
  have : (-(((j : ℝ) * (θ + 2 * Real.pi) : ℝ) : ℂ)) * Complex.I =
      -(((j : ℝ) * θ : ℝ) : ℂ) * Complex.I + ((-j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem int_sum {F : Fin 3 → ℝ → ℂ} (h : ∀ l, IntervalIntegrable (F l) volume 0 (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ l : Fin 3, F l θ =
      ∑ l : Fin 3, ∫ θ in (0 : ℝ)..(2 * Real.pi), F l θ :=
  intervalIntegral.integral_finsetSum fun l _ => h l

theorem frameVec_eq (θ : ℝ) (u : Space) (b : Fin 3) :
    frameVec θ u b = ∑ l : Fin 3, frameUnit θ b l * inner ℝ u (unitVector l) := by
  rw [← inner_comp]
  fin_cases b <;> rfl

theorem frameMat_eq (θ : ℝ) (r : ℝ) (G : Space → (Space →L[ℝ] Space)) (y : Space) (a : Fin 3) :
    r * frameMat θ (G y) a 1 = ∑ l : Fin 3, frameUnit θ a l * (r * inner ℝ (gc G l y) (angularUnit θ)) := by
  have e : frameMat θ (G y) a 1 = inner ℝ (G y (angularUnit θ)) (frameUnit θ a) := rfl
  rw [e, mat_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [gc]
  ring

theorem mode_eq (m : ℕ) (n : ℤ) (v : Space → Space) (r z : ℝ) (b : Fin 3) :
    modeVec m n v r z b = (1 / (2 * Real.pi) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∑ l : Fin 3, wt (azimuth m n) b l θ * ((fc v l (cylPoint r θ z) : ℝ) : ℂ) := by
  simp only [modeVec]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [frameVec_eq, wt, fc, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem grad_eq (m : ℕ) (n : ℤ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (a : Fin 3) (r z : ℝ)
    (hf : ∀ l, IntervalIntegrable (fun θ => fc v l (cylPoint r θ z)) volume 0 (2 * Real.pi))
    (hg : ∀ l, IntervalIntegrable (fun θ => inner ℝ (gc G l (cylPoint r θ z)) (angularUnit θ))
      volume 0 (2 * Real.pi))
    (hid : ∀ l, ∫ θ in (0 : ℝ)..(2 * Real.pi), wt (azimuth m n) a l θ *
        ((r * inner ℝ (gc G l (cylPoint r θ z)) (angularUnit θ) : ℝ) : ℂ) =
      -∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (wt (azimuth m n) a l) θ * ((fc v l (cylPoint r θ z) : ℝ) : ℂ)) :
    (r : ℂ) * gradMode m n G a 1 (r, z) = (1 / (2 * Real.pi) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∑ l : Fin 3, -deriv (wt (azimuth m n) a l) θ * ((fc v l (cylPoint r θ z) : ℝ) : ℂ) := by
  have hI : ∀ l, IntervalIntegrable (fun θ => wt (azimuth m n) a l θ *
      ((r * inner ℝ (gc G l (cylPoint r θ z)) (angularUnit θ) : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
    fun l => intervalIntegrable_continuous_mul_ofReal ((hg l).const_mul r) (wt_smooth _ a l).continuous
  have hJ : ∀ l, IntervalIntegrable (fun θ => -deriv (wt (azimuth m n) a l) θ *
      ((fc v l (cylPoint r θ z) : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
    fun l => intervalIntegrable_continuous_mul_ofReal (hf l) ((wt_smooth _ a l).continuous_deriv (by simp)).neg
  rw [int_sum hJ]
  have step : ∀ l, ∫ θ in (0 : ℝ)..(2 * Real.pi), -deriv (wt (azimuth m n) a l) θ *
      ((fc v l (cylPoint r θ z) : ℝ) : ℂ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), wt (azimuth m n) a l θ *
        ((r * inner ℝ (gc G l (cylPoint r θ z)) (angularUnit θ) : ℝ) : ℂ) := by
    intro l
    simp only [neg_mul, intervalIntegral.integral_neg]
    rw [hid l]
  simp only [step]
  rw [← int_sum hI]
  simp only [gradMode, modeMat]
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h := congrArg (fun x : ℝ => (x : ℂ)) (frameMat_eq θ r G (cylPoint r θ z) a)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h
  simp only [wt]
  calc (r : ℂ) * (Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
          ((frameMat θ (G (cylPoint r θ z)) a 1 : ℝ) : ℂ))
      = Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
          ((r : ℂ) * ((frameMat θ (G (cylPoint r θ z)) a 1 : ℝ) : ℂ)) := by ring
    _ = _ := by
      rw [h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      push_cast
      ring

/-- On one circle, `r · gradMode G a 1` is `i k` times the velocity mode plus the turning of the
frame. The hypotheses are that the Cartesian components of `v` and the angular components of
`gc G l` are integrable on the circle through `(r, z)` and that the integration by parts against the
weights `e^{-ikθ} (e_a(θ))_l`, with `k = azimuth m n`, holds on it. The proof writes both sides as
averages over the circle, the left one by `grad_eq`, and compares the integrands through the
derivative of the weight, `wt_deriv`. -/
theorem point (m : ℕ) (n : ℤ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (r z : ℝ)
    (hf : ∀ l, IntervalIntegrable (fun θ => fc v l (cylPoint r θ z)) volume 0 (2 * Real.pi))
    (hg : ∀ l, IntervalIntegrable (fun θ => inner ℝ (gc G l (cylPoint r θ z)) (angularUnit θ))
      volume 0 (2 * Real.pi))
    (hid : ∀ a l, ∫ θ in (0 : ℝ)..(2 * Real.pi), wt (azimuth m n) a l θ *
        ((r * inner ℝ (gc G l (cylPoint r θ z)) (angularUnit θ) : ℝ) : ℂ) =
      -∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (wt (azimuth m n) a l) θ * ((fc v l (cylPoint r θ z) : ℝ) : ℂ)) :
    (r : ℂ) * gradMode m n G 0 1 (r, z) =
          ((azimuth m n : ℂ) * Complex.I) * modeVec m n v r z 0 - modeVec m n v r z 1 ∧
      (r : ℂ) * gradMode m n G 1 1 (r, z) =
          ((azimuth m n : ℂ) * Complex.I) * modeVec m n v r z 1 + modeVec m n v r z 0 ∧
      (r : ℂ) * gradMode m n G 2 1 (r, z) = ((azimuth m n : ℂ) * Complex.I) * modeVec m n v r z 2 := by
  have hT : ∀ b, IntervalIntegrable (fun θ => ∑ l : Fin 3, wt (azimuth m n) b l θ *
      ((fc v l (cylPoint r θ z) : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
    fun b => intervalIntegrable_sum_fin_three fun l => intervalIntegrable_continuous_mul_ofReal (hf l) (wt_smooth _ b l).continuous
  simp only [mode_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [grad_eq m n v G 0 r z hf hg (hid 0), average_two_pi_mul_add_mul (hT 0) (hT 1) ((azimuth m n : ℂ) * Complex.I) (-1)]
    · ring
    · intro θ
      simp only [wt_deriv, wt, turnUnit, frameUnit, Fin.sum_univ_three]
      simp
      ring
  · rw [grad_eq m n v G 1 r z hf hg (hid 1), average_two_pi_mul_add_mul (hT 1) (hT 0) ((azimuth m n : ℂ) * Complex.I) 1]
    · ring
    · intro θ
      simp only [wt_deriv, wt, turnUnit, frameUnit, Fin.sum_univ_three]
      simp
      ring
  · rw [grad_eq m n v G 2 r z hf hg (hid 2), average_two_pi_mul_add_mul (hT 2) (hT 2) ((azimuth m n : ℂ) * Complex.I) 0]
    · ring
    · intro θ
      simp only [wt_deriv, wt, turnUnit, frameUnit, Fin.sum_univ_three]
      simp
      ring

theorem loc_col {G : Space → (Space →L[ℝ] Space)} (hG : AEStronglyMeasurable G volume)
    (h2 : Integrable (fun y => entrySq (G y))) (i : Fin 3) :
    LocallyIntegrable (fun y => G y (unitVector i)) volume := by
  have hs : AEStronglyMeasurable (fun y => G y (unitVector i)) volume :=
    (ContinuousLinearMap.apply ℝ Space (unitVector i)).continuous.comp_aestronglyMeasurable hG
  have hsq : Integrable (fun y => ‖G y (unitVector i)‖ ^ 2) volume :=
    h2.mono' (hs.norm.pow 2) (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum (f := fun i => ‖G y (unitVector i)‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i))
  exact ((memLp_two_iff_integrable_sq_norm hs).2 hsq).locallyIntegrable (by norm_num)

end Internal.AngularMode

open Internal.AngularMode in
theorem angularMode (hC : CircleWeakStatement) : AngularModeStatement := by
  intro m v G _ hs n
  have locv : LocallyIntegrable v volume := hs.velocity_six.locallyIntegrable (by norm_num)
  have locG := loc_col hs.measurable_gradient hs.gradient_two
  have locf : ∀ l, LocallyIntegrable (fc v l) volume := fun l => loc_inner locv (unitVector l)
  have locg : ∀ l, LocallyIntegrable (gc G l) volume := by
    intro l
    unfold gc
    refine locallyIntegrable_finsetSum Finset.univ fun i _ => ?_
    exact locallyIntegrable_iff.2 fun K hK =>
      ((loc_inner (locG i) (unitVector l)).integrableOn_isCompact hK).smul_const _
  have hweak : ∀ l, ∀ φ : Space → ℝ, IsTestScalar φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) * fc v l y = -∫ y, φ y * inner ℝ (gc G l y) (unitVector j) := by
    intro l φ hφ j
    have hw := hs.weak_gradient φ hφ j
    have hcont : Continuous (fun y => fderiv ℝ φ y (unitVector j)) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsupp : HasCompactSupport (fun y => fderiv ℝ φ y (unitVector j)) :=
      (hφ.2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] ℝ => L (unitVector j)) (by simp)
    have hi1 := locv.integrable_smul_left_of_hasCompactSupport hcont hsupp
    have hi2 := (locG j).integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2
    set L : Space →L[ℝ] ℝ := innerSL ℝ (unitVector l)
    calc ∫ y, fderiv ℝ φ y (unitVector j) * fc v l y
        = ∫ y, L (fderiv ℝ φ y (unitVector j) • v y) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          simp [L, fc, innerSL_apply_apply, real_inner_comm]
      _ = L (∫ y, fderiv ℝ φ y (unitVector j) • v y) := L.integral_comp_comm hi1
      _ = -L (∫ y, φ y • G y (unitVector j)) := by rw [hw, map_neg]
      _ = -∫ y, L (φ y • G y (unitVector j)) := by rw [L.integral_comp_comm hi2]
      _ = -∫ y, φ y * inner ℝ (gc G l y) (unitVector j) := by
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          simp only [gc_inner]
          simp [L, innerSL_apply_apply, real_inner_comm, unitVector]
  have hK := fun l => hC (fc v l) (gc G l) (locf l) (locg l) (hweak l)
  have hk : azimuth m n = ((n * m : ℤ) : ℝ) := by
    simp [azimuth]
  have hint := Filter.eventually_all.2 fun l => (hK l).1
  have hid := Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun l =>
    (hK l).2 (wt (azimuth m n) a l) (wt_smooth _ a l) (hk ▸ wt_periodic _ a l)
  filter_upwards [hint, hid] with p h1 h2 hr
  obtain ⟨r, z⟩ := p
  exact point m n v G r z (fun l => (h1 l hr).1) (fun l => (h1 l hr).2) (fun a l => h2 a l hr)

end Breakdown.CellCert.CellFormula
