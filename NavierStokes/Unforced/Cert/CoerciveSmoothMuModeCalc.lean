/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveSmoothMuMeasure
public import NavierStokes.Unforced.Cert.CoerciveField
public import PDE.Analysis.MeasureTheory.IntervalIntegral

/-!
# The modes of the time derivative and of the angular derivative of a smooth perturbation

In a mode, differentiation in time and along the rotation about the axis becomes multiplication by a
frequency. For a smooth perturbation `v`, `Breakdown.Coercive.Internal.ModeCalc.time_mode` gives
`(∂_σ v)_ι = 2π i ι₁ v_ι`, and `Breakdown.Coercive.Internal.ModeCalc.azim_mode` gives
`(azimField v)_ι = i ι₂ v_ι + J v_ι` with `J x = (-x₂, x₁, 0)`. Here `azimField v` is the derivative
of `v` in the direction `(-y₂, y₁, 0)`, the generator of the rotations.
`NavierStokes.Unforced.Cert.CoerciveSmoothMuTransport` and
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuTransport` use both formulas.

## Motivation

In a mode, differentiation in time and along the rotation about the axis should become
multiplication by a frequency. This module proves the two formulas. They produce the shifted
frequency in the velocity-weighted estimate. It serves the coercive theorems (chains coercive
and cell; question `unforced`).

## The idea

Let `v` be a smooth perturbation. `timeField v` is `∂σv`, and `azimField v` is the derivative
of `v` in the direction `e_φ(y) = (-y₂, y₁, 0)`, the generator of the rotations about the axis.
A mode is an average against `e^{-i(2π n τ + k φ)}` over time shifts `τ` and rotations `φ`, with
the components of the field rotated back. Integration by parts in `τ` over one period gives
`(∂σv)_ι = 2π i n v_ι`. Integration by parts in `φ` over `[0, 2π]` gives
`(azimField v)_ι = i k v_ι + J v_ι` with `J x = (-x₂, x₁, 0)` (`rotZ`); the second term comes
from the rotation of the components. The boundary terms vanish because `v` has period one in
time and the rotation has period `2π`.

## Main results

* **all** `Breakdown.Coercive.Internal.ModeCalc.time_mode`: for a smooth perturbation `v`,
  `modeVel ι (timeField v) σ y = 2π i ι₁ · modeVel ι v σ y`.
* **all** `Breakdown.Coercive.Internal.ModeCalc.azim_mode`: for a smooth perturbation `v`,
  `modeVel ι (azimField v) σ y = i ι₂ · modeVel ι v σ y + rotZ (modeVel ι v σ y)`.
* **definition** `Breakdown.Coercive.Internal.ModeCalc.timeField`,
  `Breakdown.Coercive.Internal.ModeCalc.azimField`,
  `Breakdown.Coercive.Internal.ModeCalc.rotZ`: the two derivatives and the map `J`.
* **definition** `Breakdown.Coercive.Internal.ModeCalc.rotCoord`, with
  `Breakdown.Coercive.Internal.ModeCalc.rotCoord_apply`: the continuous linear functional
  `w ↦ (axialRot φ w)ᵢ`.
* **general lemma** `Breakdown.Coercive.Internal.ModeCalc.mode_shift_coord`: the same in `φ` when
  the derivative of the component `k` is `A_k + c g_l`: the mode average of `A_k` is `i ι₂` times
  that of `g_k` minus `c` times that of `g_l`.
* **general lemma** `Breakdown.Coercive.Internal.ModeCalc.rot_hasDerivAt`,
  `Breakdown.Coercive.Internal.ModeCalc.field_hasDerivAt`: the derivative of
  `φ ↦ axialRot φ y` is `e_φ(axialRot φ y)`, and the derivative of `φ ↦ v s (axialRot φ y)` is
  `azimField v s (axialRot φ y)`.

and 17 further lemmas: the coordinates of the rotation, the derivatives of the exponentials,
the exchange of the two integrals, and the derivative in `φ` of each rotated component.

* **general lemma** `Breakdown.Coercive.Internal.ModeCalc.timeField_continuous`, in the last section
  of the file: basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveSmoothMuMeasure` and
`NavierStokes.Unforced.Cert.CoerciveField`. The two formulas are used by
`NavierStokes.Unforced.Cert.CoerciveSmoothMuTransport`,
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuTransport` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceMuTransport`.

The module uses the shared lemmas `Breakdown.modeAverage_tau_ibp` and
`Breakdown.modeAverage_phi_ibp` of `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`.

## What stays open

Nothing: the formulas hold for every smooth perturbation, at every time and point.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.ModeCalc

def rotZ (x : Fin 3 → ℂ) : Fin 3 → ℂ := ![-x 1, x 0, 0]

def timeField (v : ℝ → Space → Space) (σ : ℝ) (y : Space) : Space := deriv (fun s => v s y) σ

def azimField (v : ℝ → Space → Space) (σ : ℝ) (y : Space) : Space :=
  fderiv ℝ (v σ) y (-(y 1) • unitVector 0 + y 0 • unitVector 1)

def rotCoord (φ : ℝ) (i : Fin 3) : Space →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => axialRot φ w i
      map_add' := fun a c => by simp [Breakdown.Coercive.RotationInternal.axialRot_map_add]
      map_smul' := fun a c => by simp [axialRot_smul] }

theorem rotCoord_apply (φ : ℝ) (i : Fin 3) (w : Space) : rotCoord φ i w = axialRot φ w i := rfl

theorem time_hasDerivAt (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (σ : ℝ) (x : Space)
    (φ : ℝ) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => axialRot (-φ) (v (σ + s) x) i) (axialRot (-φ) (timeField v (σ + t) x) i) t := by
  have hd : Differentiable ℝ (fun z : ℝ × Space => v z.1 z.2) := hv.smooth.differentiable (by simp)
  have h0 : DifferentiableAt ℝ (fun s => v s x) (σ + t) :=
    (hd.comp (differentiable_id.prodMk (differentiable_const x))) (σ + t)
  have h1 : HasDerivAt (fun s => v (σ + s) x) (timeField v (σ + t) x) t :=
    h0.hasDerivAt.comp_const_add σ t
  exact (rotCoord (-φ) i).hasFDerivAt.comp_hasDerivAt t h1

/-- For a smooth perturbation `v`, `modeVel ι (timeField v) σ y = 2π i ι₁ · modeVel ι v σ y`. Here
`timeField v σ y` is the derivative of `v` in time at `(σ, y)`. -/
theorem time_mode (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ) (σ : ℝ)
    (y : Space) :
    modeVel ι (timeField v) σ y = fun i => ((2 * Real.pi * ι.1 : ℝ) * Complex.I) * modeVel ι v σ y i := by
  funext i
  have hvc : Continuous (fun z : ℝ × Space => v z.1 z.2) := hv.smooth.continuous
  have hTc : Continuous (fun z : ℝ × Space => timeField v z.1 z.2) := by
    have hd : Differentiable ℝ (fun z : ℝ × Space => v z.1 z.2) := hv.smooth.differentiable (by simp)
    have e : (fun z : ℝ × Space => timeField v z.1 z.2)
        = fun z : ℝ × Space => fderiv ℝ (fun z : ℝ × Space => v z.1 z.2) z (1, 0) := by
      funext z
      unfold timeField
      have h := (hd (z.1, z.2)).hasFDerivAt.comp_hasDerivAt z.1
        ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
      exact h.deriv
    rw [e]
    exact ((hv.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
  refine modeAverage_tau_ibp ι (fun τ φ j => axialRot (-φ) (v (σ + τ) (axialRot φ y)) j)
    (fun τ φ j => axialRot (-φ) (timeField v (σ + τ) (axialRot φ y)) j) i
    (integrand_continuous hvc σ y i)
    (integrand_continuous hTc σ y i)
    (fun τ φ => time_hasDerivAt P v hv σ (axialRot φ y) φ i τ) ?_
  intro φ
  show axialRot (-φ) (v (σ + 1) (axialRot φ y)) i = axialRot (-φ) (v (σ + 0) (axialRot φ y)) i
  rw [add_zero, hv.periodic σ]

theorem rot_hasDerivAt (y : Space) (φ : ℝ) :
    HasDerivAt (fun t => axialRot t y) (-(axialRot φ y 1) • unitVector 0 + axialRot φ y 0 • unitVector 1) φ := by
  have hc : HasDerivAt (fun t => Real.cos t * y 0 - Real.sin t * y 1) (-Real.sin φ * y 0 - Real.cos φ * y 1) φ :=
    ((Real.hasDerivAt_cos φ).mul_const (y 0)).sub ((Real.hasDerivAt_sin φ).mul_const (y 1))
  have hs : HasDerivAt (fun t => Real.sin t * y 0 + Real.cos t * y 1) (Real.cos φ * y 0 + -Real.sin φ * y 1) φ :=
    ((Real.hasDerivAt_sin φ).mul_const (y 0)).add ((Real.hasDerivAt_cos φ).mul_const (y 1))
  have h : HasDerivAt (fun t => axialRot t y)
      ((-Real.sin φ * y 0 - Real.cos φ * y 1) • (unitVector 0 : Space)
        + (Real.cos φ * y 0 + -Real.sin φ * y 1) • (unitVector 1 : Space)) φ :=
    ((hc.smul_const (unitVector 0 : Space)).add (hs.smul_const (unitVector 1 : Space))).add_const
      (y 2 • (unitVector 2 : Space))
  convert h using 1
  ext j
  fin_cases j <;> simp [axialRot, unitVector] <;> ring

theorem field_hasDerivAt (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (s : ℝ) (y : Space)
    (φ : ℝ) :
    HasDerivAt (fun t => v s (axialRot t y)) (azimField v s (axialRot φ y)) φ := by
  have hd : Differentiable ℝ (v s) :=
    (hv.smooth.comp (contDiff_prodMk_right s)).differentiable (by simp)
  exact (hd (axialRot φ y)).hasFDerivAt.comp_hasDerivAt φ (rot_hasDerivAt y φ)

theorem azim_deriv0 (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (s : ℝ) (y : Space)
    (φ : ℝ) :
    HasDerivAt (fun t => axialRot (-t) (v s (axialRot t y)) 0) (axialRot (-φ) (azimField v s (axialRot φ y)) 0 + axialRot (-φ) (v s (axialRot φ y)) 1) φ := by
  have hu := field_hasDerivAt P v hv s y φ
  have h0 := coord_hasDerivAt hu 0
  have h1 := coord_hasDerivAt hu 1
  have h2 := coord_hasDerivAt hu 2
  have e : (fun t => axialRot (-t) (v s (axialRot t y)) 0)
      = fun t => Real.cos t * v s (axialRot t y) 0 + Real.sin t * v s (axialRot t y) 1 := by
    funext t
    rw [rot_coord0, Real.cos_neg, Real.sin_neg]
    ring
  rw [e]
  refine HasDerivAt.congr_deriv (((Real.hasDerivAt_cos φ).mul h0).add ((Real.hasDerivAt_sin φ).mul h1)) ?_
  simp only [rot_coord0, rot_coord1, Real.cos_neg, Real.sin_neg]
  ring

theorem azim_deriv1 (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (s : ℝ) (y : Space)
    (φ : ℝ) :
    HasDerivAt (fun t => axialRot (-t) (v s (axialRot t y)) 1) (axialRot (-φ) (azimField v s (axialRot φ y)) 1 - axialRot (-φ) (v s (axialRot φ y)) 0) φ := by
  have hu := field_hasDerivAt P v hv s y φ
  have h0 := coord_hasDerivAt hu 0
  have h1 := coord_hasDerivAt hu 1
  have h2 := coord_hasDerivAt hu 2
  have e : (fun t => axialRot (-t) (v s (axialRot t y)) 1)
      = fun t => -Real.sin t * v s (axialRot t y) 0 + Real.cos t * v s (axialRot t y) 1 := by
    funext t
    rw [rot_coord1, Real.cos_neg, Real.sin_neg]
  rw [e]
  refine HasDerivAt.congr_deriv ((((Real.hasDerivAt_sin φ).neg).mul h0).add ((Real.hasDerivAt_cos φ).mul h1)) ?_
  simp only [rot_coord0, rot_coord1, Real.cos_neg, Real.sin_neg, Pi.neg_apply]
  ring

theorem azim_deriv2 (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (s : ℝ) (y : Space)
    (φ : ℝ) :
    HasDerivAt (fun t => axialRot (-t) (v s (axialRot t y)) 2) (axialRot (-φ) (azimField v s (axialRot φ y)) 2) φ := by
  have hu := field_hasDerivAt P v hv s y φ
  have h0 := coord_hasDerivAt hu 0
  have h1 := coord_hasDerivAt hu 1
  have h2 := coord_hasDerivAt hu 2
  have e : (fun t => axialRot (-t) (v s (axialRot t y)) 2) = fun t => v s (axialRot t y) 2 := by
    funext t
    rw [rot_coord2]
  rw [e]
  refine HasDerivAt.congr_deriv h2 ?_
  rw [rot_coord2]

theorem modeAverage_congr_point {β γ : Type*} (ι : ℤ × ℤ) (f : ℝ → ℝ → β → ℝ) (g : ℝ → ℝ → γ → ℝ) (b : β) (c : γ)
    (h : ∀ τ φ, f τ φ b = g τ φ c) : modeAverage ι f b = modeAverage ι g c := by
  unfold modeAverage
  simp_rw [h]

/-- If `∂_φ g_k = A_k + c g_l` and `g` is `2π`-periodic in `φ`, then `modeAverage ι A k = i ι₂ ·
modeAverage ι g k - c · modeAverage ι g l`. Here `g` and `A` are functions of `(τ, φ)` with three
components, each continuous in `(τ, φ)`, and the periodicity is `g τ (2π) j = g τ 0 j`. This is
integration by parts in `φ` in the mode average. -/
theorem mode_shift_coord (ι : ℤ × ℤ) (g A : ℝ → ℝ → Fin 3 → ℝ) (k l : Fin 3) (c : ℝ)
    (hg : ∀ j, Continuous fun p : ℝ × ℝ => g p.1 p.2 j) (hA : ∀ j, Continuous fun p : ℝ × ℝ => A p.1 p.2 j)
    (hd : ∀ τ φ, HasDerivAt (fun t => g τ t k) (A τ φ k + c * g τ φ l) φ)
    (hper : ∀ τ j, g τ (2 * Real.pi) j = g τ 0 j) :
    modeAverage ι A k = ((ι.2 : ℝ) * Complex.I) * modeAverage ι g k - (c : ℂ) * modeAverage ι g l := by
  have e1 : modeAverage ι A k = modeAverage ι (fun τ φ (_ : Unit) => (A τ φ k + c * g τ φ l) + (-c) * g τ φ l) () :=
    modeAverage_congr_point ι _ _ k () fun τ φ => by ring
  have e2 := Internal.Field.modeAverage_add ι (fun τ φ (_ : Unit) => A τ φ k + c * g τ φ l) (fun τ φ (_ : Unit) => (-c) * g τ φ l) ()
    ((hA k).add (continuous_const.mul (hg l))) (continuous_const.mul (hg l))
  have e3 := modeAverage_phi_ibp ι (fun τ φ (_ : Unit) => g τ φ k) (fun τ φ (_ : Unit) => A τ φ k + c * g τ φ l) ()
    (hg k) ((hA k).add (continuous_const.mul (hg l))) hd (fun τ => hper τ k)
  have e4 := modeAverage_const_mul ι (-c) (fun τ φ (_ : Unit) => g τ φ l) ()
  have e5 : modeAverage ι (fun τ φ (_ : Unit) => g τ φ k) () = modeAverage ι g k :=
    modeAverage_congr_point ι _ _ () k fun τ φ => rfl
  have e6 : modeAverage ι (fun τ φ (_ : Unit) => g τ φ l) () = modeAverage ι g l :=
    modeAverage_congr_point ι _ _ () l fun τ φ => rfl
  rw [e1, e2, e3, e4, e5, e6]
  push_cast
  ring

theorem rot_period (y : Space) : axialRot (2 * Real.pi) y = y := by
  ext j
  fin_cases j <;> simp [axialRot, unitVector]

theorem rot_neg_period (y : Space) : axialRot (-(2 * Real.pi)) y = y := by
  ext j
  fin_cases j <;> simp [axialRot, unitVector]

theorem azimField_continuous (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) :
    Continuous (fun z : ℝ × Space => azimField v z.1 z.2) := by
  have hG : Continuous (fun z : ℝ × Space => fderiv ℝ (v z.1) z.2) :=
    (contDiff_fderiv_slice (n := 0) hv.smooth
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).continuous
  have hJ : Continuous (fun z : ℝ × Space => -(z.2 1) • (unitVector 0 : Space) + z.2 0 • (unitVector 1 : Space)) := by
    fun_prop
  exact hG.clm_apply hJ

/-- The mode of the angular derivative of a smooth perturbation is `i ι₂` times the mode, plus a
quarter turn of its first two components. That is, `modeVel ι (azimField v) σ y = i ι₂ · modeVel ι v
σ y + rotZ (modeVel ι v σ y)`, where `azimField v` is the derivative of `v` in the direction
`(-y₂, y₁, 0)` and `rotZ x = (-x₂, x₁, 0)`. The proof applies `mode_shift_coord`, an integration by
parts in the angle, to each of the three components, with the derivatives `azim_deriv0`,
`azim_deriv1` and `azim_deriv2` of the rotated components and the period `2π` of the rotation. -/
theorem azim_mode (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ) (σ : ℝ)
    (y : Space) :
    modeVel ι (azimField v) σ y = fun i => ((ι.2 : ℝ) * Complex.I) * modeVel ι v σ y i + rotZ (modeVel ι v σ y) i := by
  have hvc : Continuous (fun z : ℝ × Space => v z.1 z.2) := hv.smooth.continuous
  have hg := fun j => integrand_continuous hvc σ y j
  have hA := fun j => integrand_continuous (azimField_continuous P v hv) σ y j
  have hper : ∀ τ j, axialRot (-(2 * Real.pi)) (v (σ + τ) (axialRot (2 * Real.pi) y)) j
      = axialRot (-0) (v (σ + τ) (axialRot 0 y)) j := fun τ j => by
    rw [rot_period, rot_neg_period, neg_zero, Breakdown.Coercive.RotationInternal.axialRot_zero, Breakdown.Coercive.RotationInternal.axialRot_zero]
  funext i
  fin_cases i
  · have h := mode_shift_coord ι (fun τ φ j => axialRot (-φ) (v (σ + τ) (axialRot φ y)) j)
      (fun τ φ j => axialRot (-φ) (azimField v (σ + τ) (axialRot φ y)) j) 0 1 1 hg hA
      (fun τ φ => by simpa using azim_deriv0 P v hv (σ + τ) y φ) hper
    have h' : modeVel ι (azimField v) σ y 0 = ((ι.2 : ℝ) : ℂ) * Complex.I * modeVel ι v σ y 0
        - ((1 : ℝ) : ℂ) * modeVel ι v σ y 1 := h
    have hr : rotZ (modeVel ι v σ y) 0 = -(modeVel ι v σ y 1) := rfl
    change modeVel ι (azimField v) σ y 0 = ((ι.2 : ℝ) * Complex.I) * modeVel ι v σ y 0 + rotZ (modeVel ι v σ y) 0
    rw [h', hr]
    push_cast
    ring
  · have h := mode_shift_coord ι (fun τ φ j => axialRot (-φ) (v (σ + τ) (axialRot φ y)) j)
      (fun τ φ j => axialRot (-φ) (azimField v (σ + τ) (axialRot φ y)) j) 1 0 (-1) hg hA
      (fun τ φ => by simpa [sub_eq_add_neg] using azim_deriv1 P v hv (σ + τ) y φ) hper
    have h' : modeVel ι (azimField v) σ y 1 = ((ι.2 : ℝ) : ℂ) * Complex.I * modeVel ι v σ y 1
        - (((-1) : ℝ) : ℂ) * modeVel ι v σ y 0 := h
    have hr : rotZ (modeVel ι v σ y) 1 = modeVel ι v σ y 0 := rfl
    change modeVel ι (azimField v) σ y 1 = ((ι.2 : ℝ) * Complex.I) * modeVel ι v σ y 1 + rotZ (modeVel ι v σ y) 1
    rw [h', hr]
    push_cast
    ring
  · have h := mode_shift_coord ι (fun τ φ j => axialRot (-φ) (v (σ + τ) (axialRot φ y)) j)
      (fun τ φ j => axialRot (-φ) (azimField v (σ + τ) (axialRot φ y)) j) 2 2 0 hg hA
      (fun τ φ => by simpa using azim_deriv2 P v hv (σ + τ) y φ) hper
    have h' : modeVel ι (azimField v) σ y 2 = ((ι.2 : ℝ) : ℂ) * Complex.I * modeVel ι v σ y 2
        - ((0 : ℝ) : ℂ) * modeVel ι v σ y 2 := h
    have hr : rotZ (modeVel ι v σ y) 2 = 0 := rfl
    change modeVel ι (azimField v) σ y 2 = ((ι.2 : ℝ) * Complex.I) * modeVel ι v σ y 2 + rotZ (modeVel ι v σ y) 2
    rw [h', hr]
    push_cast
    ring

end Internal.ModeCalc

end Coercive

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Coercive.Internal.ModeCalc

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- For a smooth perturbation `v` of period `P` (`IsSmoothPerturbation P v`), the time derivative
`(σ, y) ↦ timeField v σ y` is continuous on `ℝ × ℝ³`. -/
theorem timeField_continuous (P : ℝ) (v : ℝ → Breakdown.Space → Breakdown.Space) (hv : IsSmoothPerturbation P v) :
    Continuous (fun z : ℝ × Breakdown.Space => timeField v z.1 z.2) := by
  have hd : Differentiable ℝ (fun z : ℝ × Breakdown.Space => v z.1 z.2) := hv.smooth.differentiable (by simp)
  have e : (fun z : ℝ × Breakdown.Space => timeField v z.1 z.2)
      = fun z : ℝ × Breakdown.Space => fderiv ℝ (fun z : ℝ × Breakdown.Space => v z.1 z.2) z (1, 0) := by
    funext z
    unfold timeField
    have h := (hd (z.1, z.2)).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
    exact h.deriv
  rw [e]
  exact ((hv.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)

end Breakdown.Coercive.Internal.ModeCalc
