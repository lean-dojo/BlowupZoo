/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.InstanceStatements
public import NavierStokes.Unforced.CertCell.CellLayerClosed
public import NavierStokes.Unforced.Cert.CoerciveRotation
import PDE.Analysis.Calculus.Deriv
import PDE.Analysis.Scalar.Inequalities

/-!
# A curl potential by rotation, for shape fields with a nonzero azimuthal wavenumber

A shape field `F` whose keys have azimuthal label of absolute value `k ≥ 1` has an explicit curl
potential `A = G × T`, with `G` a rotated copy of `F` and `T(y) = e_z × y`.
`Breakdown.CellReduction.Instantiation.Internal.FieldPot.typeOne_pack` shows `curl A = F` with
`|A| ≤ C/(1 + |y|)²` and `|∇A| ≤ C/(1 + |y|)³`, for valid data of high order at least three, given
`FieldDecayOrderHolds`. Here `G(y) = Rot(-s) F(Rot(s) y)/(k m)` with `s = -π/(2 k m)` and the
azimuth order `m`. `Breakdown.CellReduction.Instantiation.fieldPotential_holds_of` uses it.

## Motivation

Each adjoint field needs a curl potential `A` with `curl A = ζ` and decay. For the part of a
shape field with azimuthal label of absolute value `k ≥ 1` there is an explicit choice. This
module constructs it and proves its regularity and its decay. It serves the cell chain, in
the step from a cell system to an extended certificate (question `unforced`).

## The idea

Split the shape field `F` by the absolute value `k` of the azimuthal label of its keys. For
`k ≥ 1` and the azimuth order `m`, every key of `F` picks up a phase with the wavenumber
`± k m` under a rotation about the axis. Let `G(y) = (1/(k m)) Rot(-s) F(Rot(s) y)` with the
quarter period `s = -π/(2 k m)`. Then `(T·∇)G = F + e_z × G` for the rotation field
`T(y) = e_z × y = (-y₁, y₀, 0)`: a rotation by a quarter period turns the derivative in the
angle into the field itself. `G` is divergence free. The potential is `A = G × T`, in
coordinates `(-G₂ y₀, -G₂ y₁, G₀ y₀ + G₁ y₁)`. A computation gives `curl A = F` from the
relation for `(T·∇)G` and `div G = 0`. If `F` decays with the order three, then `A` is at
most `C/(1 + |y|)²` and its gradient at most `C/(1 + |y|)³`.

## Main results

* **all** `Breakdown.CellReduction.Instantiation.Internal.FieldPot.typeOne_pack`: assume
  `FieldDecayOrderHolds`. For valid shape parameters and field data whose keys all have the
  azimuthal label of absolute value `k ≥ 1` and high order at least three, the field
  `A = G × T` above satisfies `PotentialPack F A C` for some `C`.
* **definition** `Breakdown.CellReduction.Instantiation.Internal.FieldPot.PotentialPack`: `A`
  is jointly `C¹`, has period one in time, `curl (A σ) = F σ`, `|A| ≤ C/(1 + |y|)²`,
  `|∂σA| ≤ C/(1 + |y|)²` and `|∇A| ≤ C/(1 + |y|)³`.
* **definition** `Breakdown.CellReduction.Instantiation.Internal.FieldPot.keysAt`: the field
  data restricted to the keys with a given `k`.
* **general lemma** `Breakdown.CellReduction.Instantiation.Internal.FieldPot.shapeField_fiber`: the
  shape field is the sum over `k` of the shape fields of the restricted data.
* **definition** `Breakdown.CellReduction.Instantiation.Internal.FieldPot.axisPot`,
  `Breakdown.CellReduction.Instantiation.Internal.FieldPot.turnVec`,
  `Breakdown.CellReduction.Instantiation.Internal.FieldPot.axisCross`: the field `G` for a
  number `M` in place of `k m`, the map `w ↦ (-w₁, w₀, 0)`, and the product `G × T`.
* **general lemma** `Breakdown.CellReduction.Instantiation.Internal.FieldPot.axisPot_dirDeriv`,
  `Breakdown.CellReduction.Instantiation.Internal.FieldPot.axisPot_div`: the relation
  `(T·∇)G = F + e_z × G` at a point where `G` is differentiable, and `div G = 0`.
* **general lemma** `Breakdown.CellReduction.Instantiation.Internal.FieldPot.curl_axisCross`: if `G`
  is differentiable at `y` with `(T·∇)G = F + e_z × G` and zero trace of the derivative, then
  `curl (G × T) = F` at `y`.
* **general lemma** `Breakdown.CellReduction.Instantiation.Internal.FieldPot.pack_of_cross`,
  `Breakdown.CellReduction.Instantiation.Internal.FieldPot.pack_sum`: the bounds of `G × T`
  from bounds of `G` with one more order of decay, and the sum of finitely many packs.

and 27 further declarations.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.InstanceStatements`,
`NavierStokes.Unforced.CertCell.CellLayerClosed` and
`NavierStokes.Unforced.Cert.CoerciveRotation`. The curl is
`Breakdown.AdjointDefect.curlAt`. `Breakdown.CellReduction.Instantiation.fieldPotential_holds_of`
uses `typeOne_pack`, `keysAt`, `shapeField_fiber` and `pack_sum`, and
`NavierStokes.Unforced.CellReduction.InstFieldPotentialStream` imports the module.

## What stays open

The main result takes the decay statement `FieldDecayOrderHolds` as a hypothesis;
`Breakdown.CellReduction.Instantiation.fieldDecayOrder_holds` proves it. The keys with
azimuthal label zero are not treated here.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff RealInnerProductSpace Topology
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

open CertCell CertCell.GivenShape

namespace Internal

namespace FieldPot

open Coercive.RotationInternal

/-- The field data `D` restricted to the keys whose azimuthal label `κ.label.1` has absolute value
`k`. -/
def keysAt (D : TimeFieldData) (k : ℕ) : TimeFieldData :=
  ⟨D.keys.filter (fun κ => κ.label.1.natAbs = k), D.amp⟩

theorem mem_keysAt {D : TimeFieldData} {k : ℕ} {κ : FieldKey} :
    κ ∈ (keysAt D k).keys ↔ κ ∈ D.keys ∧ κ.label.1.natAbs = k := Finset.mem_filter

theorem keysAt_valid {D : TimeFieldData} (hD : IsTimeFieldData D) (k : ℕ) :
    IsTimeFieldData (keysAt D k) := by
  have hn : ∀ κ : FieldKey, κ.negKey.label.1.natAbs = κ.label.1.natAbs := by
    intro κ
    simp [FieldKey.negKey]
  have hf : ∀ κ : FieldKey, κ.flipKey.label.1.natAbs = κ.label.1.natAbs := by
    intro κ
    simp [FieldKey.flipKey, labelFlip]
  have h1 : ∀ κ, κ ∈ (keysAt D k).keys → κ ∈ D.keys := fun κ hκ => (mem_keysAt.1 hκ).1
  exact
    { keys_neg := fun κ => by rw [mem_keysAt, mem_keysAt, hn, hD.keys_neg κ]
      keys_flip := fun κ => by rw [mem_keysAt, mem_keysAt, hf, hD.keys_flip κ]
      neg_radial := fun κ hκ => hD.neg_radial κ (h1 κ hκ)
      neg_polar := fun κ hκ => hD.neg_polar κ (h1 κ hκ)
      neg_stream := fun κ hκ => hD.neg_stream κ (h1 κ hκ)
      neg_swirl := fun κ hκ => hD.neg_swirl κ (h1 κ hκ)
      neg_axisCoef := fun κ hκ => hD.neg_axisCoef κ (h1 κ hκ)
      neg_orders := fun κ hκ => hD.neg_orders κ (h1 κ hκ)
      flip_radial := fun κ hκ => hD.flip_radial κ (h1 κ hκ)
      flip_polar := fun κ hκ => hD.flip_polar κ (h1 κ hκ)
      flip_orders := fun κ hκ => hD.flip_orders κ (h1 κ hκ)
      stream_odd := fun κ hκ => hD.stream_odd κ (h1 κ hκ)
      swirl_odd := fun κ hκ => hD.swirl_odd κ (h1 κ hκ)
      radial_class := fun κ hκ => hD.radial_class κ (h1 κ hκ)
      polar_class := fun κ hκ => hD.polar_class κ (h1 κ hκ)
      lowOrder_ge := fun κ hκ => hD.lowOrder_ge κ (h1 κ hκ)
      stream_class := fun κ hκ => hD.stream_class κ (h1 κ hκ)
      swirl_class := fun κ hκ => hD.swirl_class κ (h1 κ hκ)
      stream_origin := fun κ hκ => hD.stream_origin κ (h1 κ hκ)
      swirl_origin := fun κ hκ => hD.swirl_origin κ (h1 κ hκ)
      highOrder_pos := fun κ hκ => hD.highOrder_pos κ (h1 κ hκ) }

/-- The shape field `shapeInfoField P D` is the sum over `k` of the shape fields of the restricted
data `keysAt D k`. Here `k` runs over the absolute values of the azimuthal labels `κ.label.1` of the
keys of `D`. -/
theorem shapeField_fiber (P : ShapeParams) (D : TimeFieldData) (σ : ℝ) (y : Space) :
    shapeInfoField P D σ y = ∑ k ∈ D.keys.image (fun κ => κ.label.1.natAbs), shapeInfoField P (keysAt D k) σ y := by
  simp only [shapeInfoField, complexField, ← map_sum]
  congr 1
  exact (Finset.sum_fiberwise_of_maps_to (fun κ hκ => Finset.mem_image_of_mem _ hκ) _).symm

theorem rotL_norm_le (φ : ℝ) : ‖axialRotCLM φ‖ ≤ 1 :=
  (axialRotEquiv φ).toLinearIsometry.norm_toContinuousLinearMap_le

def turnVec (w : Space) : Space := (-(w 1)) • unitVector 0 + (w 0) • unitVector 1

theorem rotate_smul (φ : ℝ) (c : ℂ) (w : Fin 3 → ℂ) : rotateVec φ (c • w) = c • rotateVec φ w := by
  ext i
  fin_cases i <;> simp [rotateVec] <;> ring

theorem hasDerivAt_rot {V : ℝ → Space} {V' : Space} {u : ℝ} (h : HasDerivAt V V' u) :
    HasDerivAt (fun v => axialRot v (V v)) (axialRot u V' + turnVec (axialRot u (V u))) u := by
  have hc : ∀ i : Fin 3, HasDerivAt (fun v => V v i) (V' i) u := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u h
  have h0 := (((Real.hasDerivAt_cos u).mul (hc 0)).sub ((Real.hasDerivAt_sin u).mul (hc 1))).smul_const
    (unitVector 0)
  have h1 := (((Real.hasDerivAt_sin u).mul (hc 0)).add ((Real.hasDerivAt_cos u).mul (hc 1))).smul_const
    (unitVector 1)
  have h2 := (hc 2).smul_const (unitVector 2)
  refine HasDerivAt.congr_deriv ((h0.add h1).add h2) ?_
  apply space_ext
  · simp [turnVec, rot_coord0, rot_coord1, unitVector_apply]
    ring
  · simp [turnVec, rot_coord0, rot_coord1, unitVector_apply]
    ring
  · simp [turnVec, rot_coord2, unitVector_apply]

theorem field_rot {P : ShapeParams} {D : TimeFieldData} (hD : IsTimeFieldData D) (σ v : ℝ) (y : Space) :
    shapeInfoField P D σ (axialRot v y) = axialRot v (realPartVec (∑ κ ∈ D.keys,
      Complex.exp ((((labelAzimuth P.azimuthOrder κ.label : ℝ) * v : ℝ) : ℂ) * Complex.I) •
        keyVector P κ (D.amp κ) σ y)) := by
  have hrot := shapeParts_closed.key_rotation
  have hsum : ∀ w : FieldKey → Space, axialRot v (∑ κ ∈ D.keys, w κ) = ∑ κ ∈ D.keys, axialRot v (w κ) := by
    intro w
    simp only [← axialRotCLM_apply, map_sum]
  simp only [shapeInfoField, complexField, map_sum, hsum]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [hrot P D κ σ v y hD hκ, ← Breakdown.CertCell.GivenShape.Internal.realPartVec_rotateVec, rotate_smul]
  rfl

def rotShift (M : ℝ) : ℝ := -(Real.pi / (2 * M))

def axisPot (M : ℝ) (F : ℝ → Space → Space) (σ : ℝ) (y : Space) : Space :=
  (1 / M) • axialRot (-rotShift M) (F σ (axialRot (rotShift M) y))

def phaseSum (P : ShapeParams) (D : TimeFieldData) (M σ : ℝ) (y : Space) (u : ℝ) : Space :=
  (1 / M) • realPartVec (∑ κ ∈ D.keys,
    Complex.exp ((((labelAzimuth P.azimuthOrder κ.label : ℝ) * (rotShift M + u) : ℝ) : ℂ) * Complex.I) •
      keyVector P κ (D.amp κ) σ y)

theorem axisPot_rot {P : ShapeParams} {D : TimeFieldData} (hD : IsTimeFieldData D) (M σ u : ℝ) (y : Space) :
    axisPot M (shapeInfoField P D) σ (axialRot u y) = axialRot u (phaseSum P D M σ y u) := by
  rw [axisPot, ← axialRot_add, field_rot hD, ← axialRot_add, phaseSum, axialRot_smul]
  congr 2
  ring

theorem axisPot_eq {P : ShapeParams} {D : TimeFieldData} (hD : IsTimeFieldData D) (M σ : ℝ) (y : Space) :
    axisPot M (shapeInfoField P D) σ y = phaseSum P D M σ y 0 := by
  have h := axisPot_rot (P := P) hD M σ 0 y
  rwa [axialRot_zero, axialRot_zero] at h

theorem hasDerivAt_phaseSum (P : ShapeParams) (D : TimeFieldData) (M σ : ℝ) (y : Space) (u : ℝ) :
    HasDerivAt (phaseSum P D M σ y)
      ((1 / M) • realPartVec (∑ κ ∈ D.keys,
        (Complex.exp ((((labelAzimuth P.azimuthOrder κ.label : ℝ) * (rotShift M + u) : ℝ) : ℂ) * Complex.I) *
          (((labelAzimuth P.azimuthOrder κ.label : ℝ) : ℂ) * Complex.I)) • keyVector P κ (D.amp κ) σ y)) u := by
  have hs := HasDerivAt.fun_sum (u := D.keys) (fun κ _ =>
    (hasDerivAt_cexp_mul_add_mul_I (labelAzimuth P.azimuthOrder κ.label : ℝ) (rotShift M) u).smul_const
      (keyVector P κ (D.amp κ) σ y))
  exact (realPartVec.hasFDerivAt.comp_hasDerivAt u hs).const_smul (1 / M)

theorem phase_at_shift (a : ℤ) (k m : ℕ) (hk : a.natAbs = k) (hk1 : 1 ≤ k) (hm : 0 < m) :
    (1 / ((k : ℝ) * m) : ℝ) • (Complex.exp ((((labelAzimuth m (a, 0) : ℝ) * (rotShift ((k : ℝ) * m) + 0) : ℝ) : ℂ) *
      Complex.I) * (((labelAzimuth m (a, 0) : ℝ) : ℂ) * Complex.I)) = 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : (k : ℝ) * m ≠ 0 := by positivity
  rcases Int.natAbs_eq a with h | h <;> rw [hk] at h <;> subst h
  · have e : ((labelAzimuth m ((k : ℤ), 0) : ℤ) : ℝ) * (rotShift ((k : ℝ) * m) + 0) = -(Real.pi / 2) := by
      simp only [labelAzimuth, rotShift]
      push_cast
      field_simp
      ring
    rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [labelAzimuth]
    rw [Complex.real_smul]
    have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    push_cast
    field_simp
    linear_combination -Complex.I_mul_I
  · have e : ((labelAzimuth m (-(k : ℤ), 0) : ℤ) : ℝ) * (rotShift ((k : ℝ) * m) + 0) = Real.pi / 2 := by
      simp only [labelAzimuth, rotShift]
      push_cast
      field_simp
      ring
    rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [labelAzimuth]
    rw [Complex.real_smul]
    have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    push_cast
    field_simp
    linear_combination -Complex.I_mul_I

theorem phaseSum_deriv_zero {P : ShapeParams} {D : TimeFieldData} {k : ℕ} (hk : ∀ κ ∈ D.keys, κ.label.1.natAbs = k)
    (hk1 : 1 ≤ k) (hm : 0 < P.azimuthOrder) (σ : ℝ) (y : Space) :
    (1 / ((k : ℝ) * P.azimuthOrder)) • realPartVec (∑ κ ∈ D.keys,
        (Complex.exp ((((labelAzimuth P.azimuthOrder κ.label : ℝ) * (rotShift ((k : ℝ) * P.azimuthOrder) + 0) : ℝ) : ℂ) *
          Complex.I) * (((labelAzimuth P.azimuthOrder κ.label : ℝ) : ℂ) * Complex.I)) • keyVector P κ (D.amp κ) σ y) =
      shapeInfoField P D σ y := by
  rw [← map_smul, Finset.smul_sum, shapeInfoField, complexField]
  congr 1
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [← smul_assoc]
  have h := phase_at_shift κ.label.1 k P.azimuthOrder (hk κ hκ) hk1 hm
  have e : labelAzimuth P.azimuthOrder κ.label = labelAzimuth P.azimuthOrder (κ.label.1, 0) := rfl
  rw [e, h, one_smul]

theorem axisPot_dirDeriv {P : ShapeParams} {D : TimeFieldData} (hD : IsTimeFieldData D) {k : ℕ}
    (hk : ∀ κ ∈ D.keys, κ.label.1.natAbs = k) (hk1 : 1 ≤ k) (hm : 0 < P.azimuthOrder) (σ : ℝ) (y : Space)
    (hG : DifferentiableAt ℝ (axisPot ((k : ℝ) * P.azimuthOrder) (shapeInfoField P D) σ) y) :
    fderiv ℝ (axisPot ((k : ℝ) * P.azimuthOrder) (shapeInfoField P D) σ) y (turnVec y) =
      shapeInfoField P D σ y + turnVec (axisPot ((k : ℝ) * P.azimuthOrder) (shapeInfoField P D) σ y) := by
  set M : ℝ := (k : ℝ) * P.azimuthOrder with hMdef
  have h1 : HasDerivAt (fun u => axialRot u y) (turnVec y) 0 := by
    have := hasDerivAt_rot (hasDerivAt_const (0 : ℝ) y)
    simpa [axialRot_zero, turnVec] using this
  have h2 : HasDerivAt (fun u => axisPot M (shapeInfoField P D) σ (axialRot u y))
      (fderiv ℝ (axisPot M (shapeInfoField P D) σ) y (turnVec y)) 0 :=
    hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (axialRot_zero y).symm
  have h3 := hasDerivAt_rot (hasDerivAt_phaseSum P D M σ y 0)
  have hfun : (fun u => axisPot M (shapeInfoField P D) σ (axialRot u y)) =
      fun u => axialRot u (phaseSum P D M σ y u) := funext fun u => axisPot_rot hD M σ u y
  rw [hfun] at h2
  rw [h2.unique h3, axialRot_zero, axialRot_zero, ← axisPot_eq hD, phaseSum_deriv_zero hk hk1 hm]

theorem div_smul_realPart_sum (s : Finset FieldKey) (c : FieldKey → ℂ) (f : FieldKey → Space → Fin 3 → ℂ) (a : ℝ)
    (y : Space) (hf : ∀ κ ∈ s, DifferentiableAt ℝ (f κ) y) (h0 : ∀ κ ∈ s, complexDivergence (f κ) y = 0) :
    divergenceAt (fun y' => a • realPartVec (∑ κ ∈ s, c κ • f κ y')) y = 0 := by
  have hd : HasFDerivAt (fun y' => a • realPartVec (∑ κ ∈ s, c κ • f κ y'))
      (a • realPartVec.comp (∑ κ ∈ s, c κ • fderiv ℝ (f κ) y)) y := by
    have hs := HasFDerivAt.fun_sum (u := s) (fun κ hκ => ((hf κ hκ).hasFDerivAt.const_smul (c κ)))
    exact (realPartVec.hasFDerivAt.comp y hs).const_smul a
  simp only [divergenceAt, hd.fderiv]
  have e : ∀ i : Fin 3, ((a • realPartVec.comp (∑ κ ∈ s, c κ • fderiv ℝ (f κ) y)) (unitVector i)) i =
      a * (∑ κ ∈ s, c κ * fderiv ℝ (f κ) y (unitVector i) i).re := by
    intro i
    simp [realPartVec]
  simp only [e, ← Finset.mul_sum, ← Complex.re_sum]
  rw [Finset.sum_comm]
  have h1 : ∑ κ ∈ s, ∑ i : Fin 3, c κ * fderiv ℝ (f κ) y (unitVector i) i = 0 := by
    refine Finset.sum_eq_zero fun κ hκ => ?_
    rw [← Finset.mul_sum]
    have := h0 κ hκ
    simp only [complexDivergence] at this
    rw [this, mul_zero]
  rw [h1]
  simp

theorem axisPot_div {P : ShapeParams} {D : TimeFieldData} (hD : IsTimeFieldData D) (hP : IsShapeParams P)
    (M σ : ℝ) (y : Space) : divergenceAt (axisPot M (shapeInfoField P D) σ) y = 0 := by
  have hfun : axisPot M (shapeInfoField P D) σ = fun y' => phaseSum P D M σ y' 0 :=
    funext fun y' => axisPot_eq hD M σ y'
  rw [hfun]
  refine div_smul_realPart_sum D.keys _ (fun κ => keyVector P κ (D.amp κ) σ) (1 / M) y (fun κ hκ => ?_)
    (fun κ hκ => shapeParts_closed.key_divergence P D κ σ y hP hD hκ)
  by_cases h1 : κ.label.1 = 0
  · exact ((shapeParts_closed.type_two_smooth P D κ σ hP hD hκ h1).smooth.differentiable (by norm_num)) y
  · exact ((shapeParts_closed.type_one_smooth P D κ σ hP hD hκ h1).smooth.differentiable (by norm_num)) y

def axisCross (g y : Space) : Space :=
  (-(g 2 * y 0)) • unitVector 0 + (-(g 2 * y 1)) • unitVector 1 + (g 0 * y 0 + g 1 * y 1) • unitVector 2

theorem axisCross_apply (g y : Space) :
    axisCross g y 0 = -(g 2 * y 0) ∧ axisCross g y 1 = -(g 2 * y 1) ∧ axisCross g y 2 = g 0 * y 0 + g 1 * y 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [axisCross, unitVector_apply]

theorem axisCross_norm (g y : Space) : ‖axisCross g y‖ ≤ 4 * ‖g‖ * ‖y‖ := by
  have hu : ∀ i : Fin 3, ‖unitVector i‖ = 1 := fun i => by simp [unitVector]
  have a0 := coord_abs_le g 0
  have a1 := coord_abs_le g 1
  have a2 := coord_abs_le g 2
  have b0 := coord_abs_le y 0
  have b1 := coord_abs_le y 1
  have hg := norm_nonneg g
  have hy := norm_nonneg y
  calc ‖axisCross g y‖ ≤ |g 2 * y 0| + |g 2 * y 1| + |g 0 * y 0 + g 1 * y 1| := by
        refine (norm_add₃_le).trans ?_
        simp only [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_neg]
        exact le_refl _
    _ ≤ ‖g‖ * ‖y‖ + ‖g‖ * ‖y‖ + (‖g‖ * ‖y‖ + ‖g‖ * ‖y‖) := by
        refine add_le_add (add_le_add ?_ ?_) ((abs_add_le _ _).trans (add_le_add ?_ ?_)) <;>
          rw [abs_mul] <;> exact mul_le_mul (by assumption) (by assumption) (abs_nonneg _) hg
    _ ≤ 4 * ‖g‖ * ‖y‖ := by nlinarith [mul_nonneg hg hy]

def axisCrossL : Space →L[ℝ] Space →L[ℝ] Space :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ axisCross
      (fun a b y => by apply space_ext <;> simp [axisCross_apply] <;> ring)
      (fun c a y => by apply space_ext <;> simp [axisCross_apply] <;> ring)
      (fun g a b => by apply space_ext <;> simp [axisCross_apply] <;> ring)
      (fun c g a => by apply space_ext <;> simp [axisCross_apply] <;> ring))
    4 (fun g y => axisCross_norm g y)

theorem axisCrossL_apply (g y : Space) : axisCrossL g y = axisCross g y := rfl

/-- If `G` is differentiable at `y` with `(T·∇)G = F + e_z × G` and zero trace of the derivative
there, then `curl (G × T) = F` at `y`. Here `T(v) = e_z × v = (-v₁, v₀, 0)` is the rotation field
about the axis, and `F` is a vector of `ℝ³`. -/
theorem curl_axisCross {G : Space → Space} {G' : Space →L[ℝ] Space} {y F : Space} (hG : HasFDerivAt G G' y)
    (hdir : G' (turnVec y) = F + turnVec (G y)) (hdiv : ∑ i : Fin 3, G' (unitVector i) i = 0) :
    AdjointDefect.curlAt (fun v => axisCross (G v) v) y = F := by
  have hA : HasFDerivAt (fun v => axisCrossL (G v) v)
      (axisCrossL.precompR Space (G y) (ContinuousLinearMap.id ℝ Space) + axisCrossL.precompL Space G' y) y :=
    axisCrossL.hasFDerivAt_of_bilinear hG (hasFDerivAt_id y)
  have hfun : (fun v => axisCross (G v) v) = fun v => axisCrossL (G v) v := rfl
  rw [hfun, AdjointDefect.curlAt, hA.fderiv]
  have hT : turnVec y = (-(y 1)) • unitVector 0 + (y 0) • unitVector 1 := rfl
  rw [hT, map_add, map_smul, map_smul] at hdir
  have d0 := congrArg (fun w : Space => w 0) hdir
  have d1 := congrArg (fun w : Space => w 1) hdir
  have d2 := congrArg (fun w : Space => w 2) hdir
  simp only [Fin.sum_univ_three] at hdiv
  simp [turnVec, unitVector_apply] at d0 d1 d2
  apply space_ext
  · simp [axisCrossL_apply, axisCross_apply, unitVector_apply]
    linear_combination d0 + y 1 * hdiv
  · simp [axisCrossL_apply, axisCross_apply, unitVector_apply]
    linear_combination d1 - y 0 * hdiv
  · simp [axisCrossL_apply, axisCross_apply, unitVector_apply]
    linear_combination d2

/-- The property that `A` is a curl potential of `F` with decay and the constant `C`. That is, `A`
is jointly `C¹` and has period one in time, `curl (A σ) = F σ`, `|A| ≤ C/(1 + |y|)²`,
`|∂σA| ≤ C/(1 + |y|)²` and `|∇A| ≤ C/(1 + |y|)³`. -/
structure PotentialPack (F A : ℝ → Space → Space) (C : ℝ) : Prop where
  smooth : ContDiff ℝ 1 (fun z : ℝ × Space => A z.1 z.2)
  periodic : IsTimePeriodic A
  curl : ∀ σ y, AdjointDefect.curlAt (A σ) y = F σ y
  bound : ∀ σ y, ‖A σ y‖ ≤ C / (1 + ‖y‖) ^ 2 ∧ ‖deriv (fun s => A s y) σ‖ ≤ C / (1 + ‖y‖) ^ 2 ∧
    ‖fderiv ℝ (A σ) y‖ ≤ C / (1 + ‖y‖) ^ 3

theorem time_smooth {A : ℝ → Space → Space} (h : ContDiff ℝ 1 (fun z : ℝ × Space => A z.1 z.2)) (y : Space) :
    ContDiff ℝ 1 (fun s => A s y) :=
  h.comp (contDiff_id.prodMk contDiff_const)

theorem pack_sum {ι : Type*} (s : Finset ι) (F A : ι → ℝ → Space → Space) (C : ι → ℝ)
    (h : ∀ i ∈ s, PotentialPack (F i) (A i) (C i)) :
    PotentialPack (fun σ y => ∑ i ∈ s, F i σ y) (fun σ y => ∑ i ∈ s, A i σ y) (∑ i ∈ s, C i) := by
  refine ⟨ContDiff.sum fun i hi => (h i hi).smooth, fun σ y => ?_, fun σ y => ?_, fun σ y => ?_⟩
  · exact Finset.sum_congr rfl fun i hi => (h i hi).periodic σ y
  · have hd : ∀ i ∈ s, DifferentiableAt ℝ (A i σ) y := fun i hi =>
      (contDiff_slice (h i hi).smooth σ).differentiable (by norm_num) y
    rw [AdjointDefect.curlAt, fderiv_fun_sum hd]
    rw [← Finset.sum_congr rfl fun i hi => (h i hi).curl σ y]
    simp only [AdjointDefect.curlAt, FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum,
      Finset.sum_add_distrib, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
  · have hd : ∀ i ∈ s, DifferentiableAt ℝ (A i σ) y := fun i hi =>
      (contDiff_slice (h i hi).smooth σ).differentiable (by norm_num) y
    have ht : ∀ i ∈ s, DifferentiableAt ℝ (fun s' => A i s' y) σ := fun i hi =>
      (time_smooth (h i hi).smooth y).differentiable (by norm_num) σ
    refine ⟨?_, ?_, ?_⟩
    · refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun i hi => ((h i hi).bound σ y).1
    · rw [deriv_fun_sum ht]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun i hi => ((h i hi).bound σ y).2.1
    · rw [fderiv_fun_sum hd]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun i hi => ((h i hi).bound σ y).2.2

theorem pack_of_cross {F G : ℝ → Space → Space} {K : ℝ} (hK : 0 ≤ K)
    (hG : ContDiff ℝ 1 (fun z : ℝ × Space => G z.1 z.2)) (hper : IsTimePeriodic G)
    (hb : ∀ σ y, ‖G σ y‖ ≤ K / (1 + ‖y‖) ^ 3 ∧ ‖deriv (fun s => G s y) σ‖ ≤ K / (1 + ‖y‖) ^ 3 ∧
      ‖fderiv ℝ (G σ) y‖ ≤ K / (1 + ‖y‖) ^ 4)
    (hcurl : ∀ σ y, AdjointDefect.curlAt (fun v => axisCross (G σ v) v) y = F σ y) :
    PotentialPack F (fun σ y => axisCross (G σ y) y) (8 * K) := by
  have hK8 : K ≤ 8 * K := by linarith
  refine ⟨?_, fun σ y => ?_, hcurl, fun σ y => ?_⟩
  · exact axisCrossL.isBoundedBilinearMap.contDiff.comp (hG.prodMk contDiff_snd)
  · simp only [hper σ y]
  obtain ⟨b1, b2, b3⟩ := hb σ y
  have hr := norm_nonneg y
  have hGd : HasFDerivAt (G σ) (fderiv ℝ (G σ) y) y :=
    ((contDiff_slice hG σ).differentiable (by norm_num) y).hasFDerivAt
  have hGt : HasDerivAt (fun s => G s y) (deriv (fun s => G s y) σ) σ :=
    ((time_smooth hG y).differentiable (by norm_num) σ).hasDerivAt
  refine ⟨?_, ?_, ?_⟩
  · calc ‖axisCross (G σ y) y‖ ≤ 4 * ‖G σ y‖ * ‖y‖ := axisCross_norm _ _
      _ ≤ 4 * (K / (1 + ‖y‖) ^ 3) * ‖y‖ := by gcongr
      _ = 4 * (K / (1 + ‖y‖) ^ (2 + 1) * ‖y‖) := by ring
      _ ≤ 4 * (K / (1 + ‖y‖) ^ 2) := by gcongr; exact div_one_add_pow_succ_mul_le K _ 2 hK hr
      _ ≤ 8 * K / (1 + ‖y‖) ^ 2 := by
        rw [mul_div_assoc]
        gcongr
        norm_num
  · have hd : HasDerivAt (fun s => axisCross (G s y) y) (axisCross (deriv (fun s => G s y) σ) y) σ :=
      (axisCrossL.flip y).hasFDerivAt.comp_hasDerivAt σ hGt
    rw [hd.deriv]
    calc ‖axisCross (deriv (fun s => G s y) σ) y‖ ≤ 4 * ‖deriv (fun s => G s y) σ‖ * ‖y‖ := axisCross_norm _ _
      _ ≤ 4 * (K / (1 + ‖y‖) ^ 3) * ‖y‖ := by gcongr
      _ = 4 * (K / (1 + ‖y‖) ^ (2 + 1) * ‖y‖) := by ring
      _ ≤ 4 * (K / (1 + ‖y‖) ^ 2) := by gcongr; exact div_one_add_pow_succ_mul_le K _ 2 hK hr
      _ ≤ 8 * K / (1 + ‖y‖) ^ 2 := by
        rw [mul_div_assoc]
        gcongr
        norm_num
  · have hA : HasFDerivAt (fun v => axisCrossL (G σ v) v)
        (axisCrossL.precompR Space (G σ y) (ContinuousLinearMap.id ℝ Space) +
          axisCrossL.precompL Space (fderiv ℝ (G σ) y) y) y :=
      axisCrossL.hasFDerivAt_of_bilinear hGd (hasFDerivAt_id y)
    have hfun : (fun v => axisCross (G σ v) v) = fun v => axisCrossL (G σ v) v := rfl
    show ‖fderiv ℝ (fun v => axisCross (G σ v) v) y‖ ≤ _
    rw [hfun, hA.fderiv]
    have hpos : 0 ≤ 8 * K / (1 + ‖y‖) ^ 3 := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hpos fun v => ?_
    have hv : (axisCrossL.precompR Space (G σ y) (ContinuousLinearMap.id ℝ Space) +
        axisCrossL.precompL Space (fderiv ℝ (G σ) y) y) v =
        axisCross (G σ y) v + axisCross (fderiv ℝ (G σ) y v) y := rfl
    rw [hv]
    have e1 := axisCross_norm (G σ y) v
    have e2 := axisCross_norm (fderiv ℝ (G σ) y v) y
    have e3 := ContinuousLinearMap.le_opNorm (fderiv ℝ (G σ) y) v
    have hv := norm_nonneg v
    have f1 : ‖fderiv ℝ (G σ) y‖ * ‖y‖ ≤ K / (1 + ‖y‖) ^ 3 := by
      calc ‖fderiv ℝ (G σ) y‖ * ‖y‖ ≤ K / (1 + ‖y‖) ^ (3 + 1) * ‖y‖ := by gcongr
        _ ≤ K / (1 + ‖y‖) ^ 3 := div_one_add_pow_succ_mul_le K _ 3 hK hr
    calc ‖axisCross (G σ y) v + axisCross (fderiv ℝ (G σ) y v) y‖
        ≤ 4 * ‖G σ y‖ * ‖v‖ + 4 * (‖fderiv ℝ (G σ) y‖ * ‖v‖) * ‖y‖ := by
          refine (norm_add_le _ _).trans (add_le_add e1 (e2.trans ?_))
          gcongr
      _ = 4 * (‖G σ y‖ + ‖fderiv ℝ (G σ) y‖ * ‖y‖) * ‖v‖ := by ring
      _ ≤ 4 * (K / (1 + ‖y‖) ^ 3 + K / (1 + ‖y‖) ^ 3) * ‖v‖ := by gcongr
      _ = 8 * K / (1 + ‖y‖) ^ 3 * ‖v‖ := by ring

/-- A shape field with azimuthal labels of absolute value `k ≥ 1` has a curl potential by rotation,
with decay. If `FieldDecayOrderHolds` holds, the shape parameters and field data are valid and every
key has high order at least three, then `fun σ y => axisCross (axisPot (k m) F σ y) y`, with `m` the
azimuth order and `F` the shape field, satisfies `PotentialPack` for some `C`. The proof applies
`pack_of_cross` to `G = axisPot (k m) F`: its bounds come from the decay of order three of `F`, and
`curl (G × T) = F` from `curl_axisCross` with `axisPot_dirDeriv` and `axisPot_div`. -/
theorem typeOne_pack (hdec : FieldDecayOrderHolds) {P : ShapeParams} {D : TimeFieldData} (hP : IsShapeParams P)
    (hD : IsTimeFieldData D) {k : ℕ} (hk : ∀ κ ∈ D.keys, κ.label.1.natAbs = k) (hk1 : 1 ≤ k)
    (hi : ∀ κ ∈ D.keys, 3 ≤ (D.amp κ).highOrder) :
    ∃ C, PotentialPack (shapeInfoField P D)
      (fun σ y => axisCross (axisPot ((k : ℝ) * P.azimuthOrder) (shapeInfoField P D) σ y) y) C := by
  have hm := hP.azimuthOrder_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hm0 : (0 : ℝ) < P.azimuthOrder := by exact_mod_cast hm
  obtain ⟨hF, hFper, -, -⟩ := shapeParts_closed.field_smooth P D hP hD
  obtain ⟨C, hC⟩ := hdec P D 3 hP hD hi
  have hC0 : 0 ≤ C := by
    have h := (hC 0 0).1
    simp only [norm_zero, add_zero, one_pow, div_one] at h
    exact (norm_nonneg _).trans h
  set M : ℝ := (k : ℝ) * P.azimuthOrder with hMdef
  have hM : 0 < M := mul_pos hk0 hm0
  set s : ℝ := rotShift M with hsdef
  have hG : ContDiff ℝ 1 (fun z : ℝ × Space => axisPot M (shapeInfoField P D) z.1 z.2) := by
    have hin : ContDiff ℝ 1 (fun z : ℝ × Space => (z.1, axialRotCLM s z.2)) :=
      contDiff_fst.prodMk ((axialRotCLM s).contDiff.comp contDiff_snd)
    exact ((axialRotCLM (-s)).contDiff.comp (hF.comp hin)).const_smul (1 / M)
  have hper : IsTimePeriodic (axisPot M (shapeInfoField P D)) := fun σ y => by
    simp only [axisPot, hFper σ _]
  refine ⟨8 * (C / M), pack_of_cross (by positivity) hG hper (fun σ y => ?_) (fun σ y => ?_)⟩
  · obtain ⟨c1, c2, c3, -⟩ := hC σ (axialRot s y)
    rw [rot_norm] at c1 c2 c3
    have hFd : HasFDerivAt (shapeInfoField P D σ) (fderiv ℝ (shapeInfoField P D σ) (axialRotCLM s y)) (axialRotCLM s y) :=
      ((contDiff_slice hF σ).differentiable (by norm_num) _).hasFDerivAt
    have hGd : HasFDerivAt (axisPot M (shapeInfoField P D) σ)
        ((1 / M) • ((axialRotCLM (-s)).comp ((fderiv ℝ (shapeInfoField P D σ) (axialRotCLM s y)).comp (axialRotCLM s)))) y :=
      ((axialRotCLM (-s)).hasFDerivAt.comp y (hFd.comp y (axialRotCLM s).hasFDerivAt)).const_smul (1 / M)
    have hFt : HasDerivAt (fun s' => shapeInfoField P D s' (axialRotCLM s y))
        (deriv (fun s' => shapeInfoField P D s' (axialRotCLM s y)) σ) σ :=
      ((time_smooth hF _).differentiable (by norm_num) σ).hasDerivAt
    have hGt : HasDerivAt (fun s' => axisPot M (shapeInfoField P D) s' y)
        ((1 / M) • axialRotCLM (-s) (deriv (fun s' => shapeInfoField P D s' (axialRotCLM s y)) σ)) σ :=
      ((axialRotCLM (-s)).hasFDerivAt.comp_hasDerivAt σ hFt).const_smul (1 / M)
    have hinv : 0 < 1 / M := by positivity
    refine ⟨?_, ?_, ?_⟩
    · calc ‖axisPot M (shapeInfoField P D) σ y‖ = 1 / M * ‖shapeInfoField P D σ (axialRot s y)‖ := by
            rw [axisPot, norm_smul, rot_norm, Real.norm_of_nonneg hinv.le]
        _ ≤ 1 / M * (C / (1 + ‖y‖) ^ 3) := by gcongr
        _ = C / M / (1 + ‖y‖) ^ 3 := by ring
    · rw [hGt.deriv, norm_smul, axialRotCLM_apply, rot_norm, Real.norm_of_nonneg hinv.le]
      calc 1 / M * ‖deriv (fun s' => shapeInfoField P D s' (axialRotCLM s y)) σ‖ ≤ 1 / M * (C / (1 + ‖y‖) ^ 3) := by
            gcongr
            exact c2
        _ = C / M / (1 + ‖y‖) ^ 3 := by ring
    · rw [hGd.fderiv, norm_smul, Real.norm_of_nonneg hinv.le]
      have e1 := ContinuousLinearMap.opNorm_comp_le (axialRotCLM (-s))
        ((fderiv ℝ (shapeInfoField P D σ) (axialRotCLM s y)).comp (axialRotCLM s))
      have e2 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ (shapeInfoField P D σ) (axialRotCLM s y)) (axialRotCLM s)
      have r1 := rotL_norm_le (-s)
      have r2 := rotL_norm_le s
      have hn := norm_nonneg (fderiv ℝ (shapeInfoField P D σ) (axialRotCLM s y))
      have hn2 := norm_nonneg ((fderiv ℝ (shapeInfoField P D σ) (axialRotCLM s y)).comp (axialRotCLM s))
      have : ‖(axialRotCLM (-s)).comp ((fderiv ℝ (shapeInfoField P D σ) (axialRotCLM s y)).comp (axialRotCLM s))‖ ≤
          ‖fderiv ℝ (shapeInfoField P D σ) (axialRotCLM s y)‖ := by
        calc _ ≤ ‖axialRotCLM (-s)‖ * ‖(fderiv ℝ (shapeInfoField P D σ) (axialRotCLM s y)).comp (axialRotCLM s)‖ := e1
          _ ≤ 1 * (‖fderiv ℝ (shapeInfoField P D σ) (axialRotCLM s y)‖ * 1) := by
              gcongr
              exact e2.trans (by gcongr)
          _ = _ := by ring
      calc 1 / M * ‖(axialRotCLM (-s)).comp ((fderiv ℝ (shapeInfoField P D σ) (axialRotCLM s y)).comp (axialRotCLM s))‖
          ≤ 1 / M * (C / (1 + ‖y‖) ^ 4) := by
            gcongr
            exact this.trans c3
        _ = C / M / (1 + ‖y‖) ^ 4 := by ring
  · have hGd : DifferentiableAt ℝ (axisPot M (shapeInfoField P D) σ) y :=
      (contDiff_slice hG σ).differentiable (by norm_num) y
    refine curl_axisCross hGd.hasFDerivAt (axisPot_dirDeriv hD hk hk1 hm σ y hGd) ?_
    have := axisPot_div hD hP M σ y
    simpa [divergenceAt] using this

end FieldPot

end Internal

end Instantiation

end CellReduction

end Breakdown
