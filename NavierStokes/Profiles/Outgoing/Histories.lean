/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public import NavierStokes.Profiles.Pulse.CorrectedPulseAmplitude
public import NavierStokes.Profiles.Outgoing.Schedule.Pressure
public import NavierStokes.Profiles.Histories.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Histories of the corrected outgoing fields

The five cumulative integrals `M, I, J, S, Π` of (4.15) for the corrected outgoing profile of
Proposition A.4, in the global logarithmic radius `y` with normalized `X = e^y`. Smoothness is
smoothness in `(y, η)`; the radial axis is not in the domain. Every history starts with the
integral of the explicit ideal past of (A.7), `U = 4η` and `E = P f(η) X^{1/10}`, and then
integrates the corrected angular field and the axial field; the axial amplitude is any smooth
function of the parameter. From the histories come the transport field `W`, the stocks and the lags
`Q_s`, `N_s` of (4.9). `I` and `J` omit the common factor `√2`. For an entrance radius `X_R`
the physical factors are `X_R` for `M, S` and `X_R √(2 X_R)` for `I, J`, and they cancel
from both normalized lags.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition A.4: the integrals (4.15) and the lags of (4.9) for its profile, with the ideal past
  (A.7).
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
open NavierStokes.OutgoingSchedule NavierStokes.OutgoingTail
open NavierStokes.UniformAngularReset
open NavierStokes.StressAlgebra

namespace NavierStokes.OutgoingHistories

/-- Points `(y, η)` of the logarithmic plane. -/
abbrev Point := ℝ × ℝ
/-- Real fields on the logarithmic plane. -/
abbrev Field := Point → ℝ
/-- The radial partial derivative `∂_y`. -/
noncomputable abbrev dY := ProfileHistories.radialPartial
/-- The parameter partial derivative `∂_η`. -/
noncomputable abbrev dEta := ProfileHistories.parameterPartial

/-- The whole log-coordinate plane `(y, η)`, which does not contain the axis `X = 0`. -/
noncomputable def logDomain : ProfileHistories.RadialDomain where
  carrier := univ
  isOpen := isOpen_univ
  scale_mem := by intros; trivial

/-- `∂_y f` is the derivative in `y` of a smooth field. -/
theorem dY_hasDerivAt {f : Field} (hf : ContDiff ℝ ∞ f) (p : Point) :
    HasDerivAt (fun y ↦ f (y, p.2)) (dY f p) p.1 :=
  ProfileHistories.radialPartial_hasDerivAt logDomain hf.contDiffOn (mem_univ p)

/-- `∂_η f` is the derivative in `η` of a smooth field. -/
theorem dEta_hasDerivAt {f : Field} (hf : ContDiff ℝ ∞ f) (p : Point) :
    HasDerivAt (fun eta ↦ f (p.1, eta)) (dEta f p) p.2 :=
  ProfileHistories.parameterPartial_hasDerivAt logDomain hf.contDiffOn (mem_univ p)

/-- `∂_y f` as a one-variable derivative. -/
theorem dY_eq_deriv {f : Field} (hf : ContDiff ℝ ∞ f) (p : Point) :
    dY f p = deriv (fun y ↦ f (y, p.2)) p.1 := (dY_hasDerivAt hf p).deriv.symm

/-- `∂_η f` as a one-variable derivative. -/
theorem dEta_eq_deriv {f : Field} (hf : ContDiff ℝ ∞ f) (p : Point) :
    dEta f p = deriv (fun eta ↦ f (p.1, eta)) p.2 := (dEta_hasDerivAt hf p).deriv.symm

/-- `∂_y` of a smooth field is smooth. -/
theorem dY_smooth {f : Field} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dY f) :=
  contDiffOn_univ.mp (ProfileHistories.radialPartial_smooth logDomain hf.contDiffOn)

/-- `∂_η` of a smooth field is smooth. -/
theorem dEta_smooth {f : Field} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dEta f) :=
  contDiffOn_univ.mp (ProfileHistories.parameterPartial_smooth logDomain hf.contDiffOn)

/-- A fixed incoming integral plus a finite log-coordinate integral. -/
@[expose] noncomputable def history (initial : ℝ → ℝ) (f : Field) (p : Point) : ℝ :=
  initial p.2 + ProfileHistories.primitive f p

/-- A history of smooth data is smooth. -/
private theorem prefix_smooth {initial : ℝ → ℝ} {f : Field}
    (hi : ContDiff ℝ ∞ initial) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (history initial f) :=
  (hi.comp contDiff_snd).add
    (contDiffOn_univ.mp (ProfileHistories.primitive_smooth logDomain hf.contDiffOn))

/-- The `y` derivative of a history is its density. -/
private theorem prefix_hasDerivAt {initial : ℝ → ℝ} {f : Field}
    (hf : ContDiff ℝ ∞ f) (p : Point) :
    HasDerivAt (fun y ↦ history initial f (y, p.2)) (f p) p.1 := by
  unfold history
  exact
    (ProfileHistories.primitive_hasDerivAt logDomain hf.contDiffOn (mem_univ p)).const_add
      (initial p.2)

/-- `∂_η` of a history is the derivative of the initial value plus the primitive of `∂_η f`. -/
private theorem dEta_prefix {initial : ℝ → ℝ} {f : Field}
    (hi : ContDiff ℝ ∞ initial) (hf : ContDiff ℝ ∞ f) (p : Point) :
    dEta (history initial f) p = deriv initial p.2 + ProfileHistories.primitive (dEta f) p := by
  have hd := ((hi.differentiable (by simp) p.2).hasDerivAt).add
    (ProfileHistories.parameterPartial_hasDerivAt logDomain
      (ProfileHistories.primitive_smooth logDomain hf.contDiffOn) (mem_univ p))
  have he := (dEta_hasDerivAt (prefix_smooth hi hf) p).unique hd
  rw [ProfileHistories.parameterPartial_primitive logDomain hf.contDiffOn (mem_univ p)] at he
  exact he

/-- The `y` derivative of `∂_η` of a history is `∂_η` of the density. -/
theorem dEta_prefix_hasDerivAt {initial : ℝ → ℝ} {f : Field}
    (hi : ContDiff ℝ ∞ initial) (hf : ContDiff ℝ ∞ f) (p : Point) :
    HasDerivAt (fun y ↦ dEta (history initial f) (y, p.2)) (dEta f p) p.1 := by
  have hd := (ProfileHistories.primitive_hasDerivAt logDomain
    (dEta_smooth hf).contDiffOn (mem_univ p)).const_add (deriv initial p.2)
  convert! hd using 1
  funext y
  exact dEta_prefix hi hf (y, p.2)

/-- Product rule for `∂_η`. -/
private theorem dEta_mul {f g : Field} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : Point) :
    dEta (fun q ↦ f q * g q) p = dEta f p * g p + f p * dEta g p :=
  (dEta_hasDerivAt (hf.mul hg) p).unique ((dEta_hasDerivAt hf p).mul (dEta_hasDerivAt hg p))

/-- The normalized radius `X = e^y`. -/
@[expose] noncomputable def X (p : Point) : ℝ := Real.exp p.1

/-- `X > 0`. -/
theorem X_pos (p : Point) : 0 < X p := Real.exp_pos _
/-- `X` is smooth. -/
private theorem X_smooth : ContDiff ℝ ∞ X := contDiff_fst.exp
/-- `∂_y X = X`. -/
private theorem X_hasDerivAt (p : Point) : HasDerivAt (fun y ↦ X (y, p.2)) (X p) p.1 :=
  Real.hasDerivAt_exp p.1
/-- `∂_η X = 0`. -/
private theorem dEta_X (p : Point) : dEta X p = 0 :=
  (dEta_hasDerivAt X_smooth p).unique (hasDerivAt_const p.2 (Real.exp p.1))

variable {d : TailData} {K : ℝ}

/-- The corrected angular field `E`. -/
@[expose] noncomputable def E (w : ResetWitness d K) : Field := correctedAngular d w.coefficients
/-- The axial field `U` with amplitude `Amp`. -/
@[expose] noncomputable def U (d : TailData) (Amp : ℝ → ℝ) : Field := axial d.core Amp
/-- The angular momentum `H = e^{y/2} E`, without the factor `√2`. -/
@[expose] noncomputable def H (w : ResetWitness d K) (p : Point) : ℝ := Real.exp (p.1 / 2) * E w p

/-- Density `X U` of `M`. -/
@[expose]
noncomputable def massWeight (d : TailData) (Amp : ℝ → ℝ) (p : Point) : ℝ := X p * U d Amp p
/-- Density `X H` of `I`. -/
@[expose] noncomputable def angularWeight (w : ResetWitness d K) (p : Point) : ℝ := X p * H w p
/-- Density `X U H` of `J`. -/
noncomputable def transportWeight (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  X p * (U d Amp p * H w p)
/-- The energy density `U^2 - E^2/2`. -/
@[expose] noncomputable def energyDensity (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  U d Amp p ^ 2 - E w p ^ 2 / 2
/-- Density `X (U^2 - E^2/2)` of `S`. -/
@[expose] noncomputable def energyWeight (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  X p * energyDensity w Amp p
/-- Density `E^2/2` of `Π`. -/
@[expose] noncomputable def pressureWeight (w : ResetWitness d K) (p : Point) : ℝ := E w p ^ 2 / 2

/-- Ideal-past value `4η` of `M` at `y = 0`. -/
@[expose] noncomputable def initialM (eta : ℝ) : ℝ := 4 * eta
/-- Ideal-past value `(5/8) P f(η)` of `I` at `y = 0`. -/
noncomputable def initialI (d : TailData) (eta : ℝ) : ℝ := (5 / 8) * d.core.P * shape eta
/-- Ideal-past value `(5/2) P η f(η)` of `J` at `y = 0`. -/
noncomputable def initialJ (d : TailData) (eta : ℝ) : ℝ := (5 / 2) * d.core.P * eta * shape eta
/-- Ideal-past value `16 η^2 - (5/12) P^2 f(η)^2` of `S` at `y = 0`. -/
@[expose] noncomputable def initialS (d : TailData) (eta : ℝ) : ℝ :=
  16 * eta ^ 2 - (5 / 12) * d.core.P ^ 2 * shape eta ^ 2
/-- Value of `Π` at `y = 0`: the axis pressure plus the ideal-past integral. -/
@[expose] noncomputable def initialPi (d : TailData) (eta : ℝ) : ℝ :=
  SchedulePressure.axisPressure d eta + (5 / 2) * d.core.P ^ 2 * shape eta ^ 2

/-- The mass history `M`. -/
@[expose]
noncomputable def M (d : TailData) (Amp : ℝ → ℝ) : Field := history initialM (massWeight d Amp)
/-- The angular history `I`. -/
@[expose]
noncomputable def I (w : ResetWitness d K) : Field := history (initialI d) (angularWeight w)
/-- The transport history `J`. -/
@[expose] noncomputable def J (w : ResetWitness d K) (Amp : ℝ → ℝ) : Field :=
    history (initialJ d) (transportWeight w Amp)
/-- The energy history `S`. -/
@[expose] noncomputable def S (w : ResetWitness d K) (Amp : ℝ → ℝ) : Field :=
    history (initialS d) (energyWeight w Amp)
/-- The pressure history `Π`. -/
@[expose]
noncomputable def Pi (w : ResetWitness d K) : Field := history (initialPi d) (pressureWeight w)

/-- `E` is smooth. -/
theorem E_smooth (w : ResetWitness d K) : ContDiff ℝ ∞ (E w) :=
  correctedAngular_contDiff d w.coefficients w.smooth
/-- `E > 0`. -/
theorem E_pos (w : ResetWitness d K) (p : Point) : 0 < E w p := w.positive p
/-- `U` is smooth for smooth `Amp`. -/
theorem U_smooth (d : TailData) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (U d Amp) := axial_contDiff d.core ha
/-- `H` is smooth. -/
theorem H_smooth (w : ResetWitness d K) : ContDiff ℝ ∞ (H w) :=
  (contDiff_fst.div_const 2).exp.mul (E_smooth w)
/-- `H > 0`. -/
theorem H_pos (w : ResetWitness d K) (p : Point) : 0 < H w p :=
  mul_pos (Real.exp_pos _) (E_pos w p)

/-- `X H = e^{3y/2} E`. -/
theorem angularWeight_eq (w : ResetWitness d K) (p : Point) :
    angularWeight w p = Real.exp (3 * p.1 / 2) * E w p := by
  unfold angularWeight X H
  cas

/-- The mass density is smooth. -/
private theorem massWeight_smooth (d : TailData) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (massWeight d Amp) := X_smooth.mul (U_smooth d ha)
/-- The angular density is smooth. -/
private theorem angularWeight_smooth (w : ResetWitness d K) : ContDiff ℝ ∞ (angularWeight w) :=
  X_smooth.mul (H_smooth w)
/-- The transport density is smooth. -/
private theorem transportWeight_smooth (w : ResetWitness d K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) : ContDiff ℝ ∞ (transportWeight w Amp) :=
  X_smooth.mul ((U_smooth d ha).mul (H_smooth w))
/-- The energy density is smooth. -/
theorem energyDensity_smooth (w : ResetWitness d K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) : ContDiff ℝ ∞ (energyDensity w Amp) :=
  ((U_smooth d ha).pow 2).sub (((E_smooth w).pow 2).div_const 2)
/-- The weighted energy density is smooth. -/
theorem energyWeight_smooth (w : ResetWitness d K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) : ContDiff ℝ ∞ (energyWeight w Amp) :=
  X_smooth.mul (energyDensity_smooth w ha)
/-- The pressure density is smooth. -/
private theorem pressureWeight_smooth (w : ResetWitness d K) : ContDiff ℝ ∞ (pressureWeight w) :=
  ((E_smooth w).pow 2).div_const 2

/-- `initialM` is smooth. -/
private theorem initialM_smooth : ContDiff ℝ ∞ initialM := contDiff_const.mul contDiff_id
/-- `initialI` is smooth. -/
private theorem initialI_smooth (d : TailData) : ContDiff ℝ ∞ (initialI d) :=
    contDiff_const.mul shape_contDiff
/-- `initialJ` is smooth. -/
private theorem initialJ_smooth (d : TailData) : ContDiff ℝ ∞ (initialJ d) :=
  (contDiff_const.mul contDiff_id).mul shape_contDiff
/-- `initialS` is smooth. -/
theorem initialS_smooth (d : TailData) : ContDiff ℝ ∞ (initialS d) :=
  (contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul (shape_contDiff.pow 2))

/-- `M` is smooth. -/
theorem M_smooth (d : TailData) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (M d Amp) := prefix_smooth initialM_smooth (massWeight_smooth d ha)
/-- `I` is smooth. -/
theorem I_smooth (w : ResetWitness d K) : ContDiff ℝ ∞ (I w) :=
  prefix_smooth (initialI_smooth d) (angularWeight_smooth w)
/-- `J` is smooth. -/
theorem J_smooth (w : ResetWitness d K) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (J w Amp) := prefix_smooth (initialJ_smooth d) (transportWeight_smooth w ha)
/-- `S` is smooth. -/
theorem S_smooth (w : ResetWitness d K) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (S w Amp) := prefix_smooth (initialS_smooth d) (energyWeight_smooth w ha)
/-- `Π` is smooth. -/
theorem Pi_smooth (w : ResetWitness d K) : ContDiff ℝ ∞ (Pi w) :=
  prefix_smooth ((SchedulePressure.axisPressure_contDiff d).add
    (contDiff_const.mul (shape_contDiff.pow 2))) (pressureWeight_smooth w)

/-- `∂_y I = X H`. -/
theorem I_hasDerivAt (w : ResetWitness d K) (p : Point) :
    HasDerivAt (fun y ↦ I w (y, p.2)) (X p * H w p) p.1 :=
  prefix_hasDerivAt (angularWeight_smooth w) p
/-- `∂_y S = X (U^2 - E^2/2)`. -/
theorem S_hasDerivAt (w : ResetWitness d K) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) (p : Point) :
    HasDerivAt (fun y ↦ S w Amp (y, p.2)) (X p * energyDensity w Amp p) p.1 :=
  prefix_hasDerivAt (energyWeight_smooth w ha) p
/-- `∂_y Π = E^2/2`. -/
theorem Pi_hasDerivAt (w : ResetWitness d K) (p : Point) :
    HasDerivAt (fun y ↦ Pi w (y, p.2)) (E w p ^ 2 / 2) p.1 :=
  prefix_hasDerivAt (pressureWeight_smooth w) p

/-- `∂_y ∂_η S` by the product rule. -/
theorem dEta_S_hasDerivAt (w : ResetWitness d K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) (p : Point) :
    HasDerivAt (fun y ↦ dEta (S w Amp) (y, p.2))
      (X p * (2 * U d Amp p * dEta (U d Amp) p - E w p * dEta (E w) p)) p.1 := by
  have he := (dEta_hasDerivAt (energyDensity_smooth w ha) p).unique
    (((dEta_hasDerivAt (U_smooth d ha) p).pow 2).sub
      (((dEta_hasDerivAt (E_smooth w) p).pow 2).div_const 2))
  have hw : dEta (energyWeight w Amp) p = X p *
      (2 * U d Amp p * dEta (U d Amp) p - E w p * dEta (E w) p) := by
    unfold energyWeight
    rw [dEta_mul X_smooth (energyDensity_smooth w ha), dEta_X, zero_mul, zero_add]
    rw [he]
    ring
  have hd := dEta_prefix_hasDerivAt (initialS_smooth d) (energyWeight_smooth w ha) p
  rwa [hw] at hd

/-! ## Transport and the two lags -/

/-- `X W`, the transport field times the radius. -/
@[expose] noncomputable def XW (d : TailData) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  X p - 2 * axialExponent d.h * p.2 * M d Amp p - coordinateFactor p.2 * dEta (M d Amp) p
/-- The transport field `W` of (4.8). -/
@[expose] noncomputable def W (d : TailData) (Amp : ℝ → ℝ) (p : Point) : ℝ := XW d Amp p / X p
/-- The mean axial velocity `M / X`. -/
@[expose] noncomputable def Ubar (d : TailData) (Amp : ℝ → ℝ) (p : Point) : ℝ := M d Amp p / X p

/-- The angular source `H S_q`. -/
@[expose] noncomputable def angularSource (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  -W d Amp p * dY (H w) p - d.h * (1 - 2 * p.2 * U d Amp p) * H w p -
    (axialExponent d.h * p.2 + coordinateFactor p.2 * U d Amp p) * dEta (H w) p

/-- The angular source rate `S_q` of (4.9). -/
@[expose] noncomputable def Sq (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
    angularSource w Amp p / H w p

/-- The angular stock `X H Q_s`. -/
noncomputable def angularStock (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  -(XW d Amp p * H w p) + (1 - d.h) * I w p - axialExponent d.h * p.2 * dEta (I w) p -
    coordinateFactor p.2 * dEta (J w Amp) p + 2 * (d.h - axialExponent d.h) * p.2 * J w Amp p

/-- The axial stock `X N_s`. -/
noncomputable def axialStock (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  -(XW d Amp p * U d Amp p) + axialExponent d.h * (M d Amp p - p.2 * dEta (M d Amp) p) +
    4 * d.h * p.2 * S w Amp p - coordinateFactor p.2 * dEta (S w Amp) p +
      X p * (4 * velocityExponent d.h * p.2 * Pi w p - coordinateFactor p.2 * dEta (Pi w) p)

/-- The angular lag `Q_s`. -/
@[expose] noncomputable def Qs (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  angularStock w Amp p / (X p * H w p)
/-- The axial lag `N_s`. -/
noncomputable def Ns (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
    axialStock w Amp p / X p

/-- `X W` is smooth. -/
private theorem XW_smooth (d : TailData) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (XW d Amp) :=
  (X_smooth.sub ((contDiff_const.mul contDiff_snd).mul (M_smooth d ha))).sub
    ((contDiff_const.sub (contDiff_snd.pow 2)).mul (dEta_smooth (M_smooth d ha)))
/-- `W` is smooth. -/
theorem W_smooth (d : TailData) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (W d Amp) := (XW_smooth d ha).div X_smooth (fun p ↦ (X_pos p).ne')
/-- The mean axial velocity is smooth. -/
theorem Ubar_smooth (d : TailData) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (Ubar d Amp) := (M_smooth d ha).div X_smooth (fun p ↦ (X_pos p).ne')

/-- `X W = X · W`. -/
private theorem XW_eq_mul_W (d : TailData) (Amp : ℝ → ℝ) (p : Point) :
    XW d Amp p = X p * W d Amp p := by cas

/-- `∂_η (M/X) = ∂_η M / X`, for any amplitude, since `X` has no parameter dependence. -/
theorem Ubar_parameter (d : TailData) {Amp : ℝ → ℝ} (p : Point) :
    dEta (Ubar d Amp) p = dEta (M d Amp) p / X p := by
  have hX : DifferentiableAt ℝ X p := X_smooth.differentiable (by simp) p
  have hid : (fun q ↦ Ubar d Amp q * X q) = M d Amp := by
    funext q
    exact div_mul_cancel₀ _ (X_pos q).ne'
  by_cases hM : DifferentiableAt ℝ (M d Amp) p
  · have hU : DifferentiableAt ℝ (Ubar d Amp) p := by
      change DifferentiableAt ℝ (fun q ↦ M d Amp q * (X q)⁻¹) p
      exact hM.mul (hX.inv (X_pos p).ne')
    have hd := fderiv_fun_mul hU hX
    rw [hid] at hd
    have hval := congrArg (fun L : Point →L[ℝ] ℝ ↦ L (0, 1)) hd
    change dEta (M d Amp) p = Ubar d Amp p * dEta X p +
      X p * dEta (Ubar d Amp) p at hval
    rw [dEta_X, mul_zero, zero_add] at hval
    exact (eq_div_iff (X_pos p).ne').mpr (by simpa only [mul_comm] using hval.symm)
  · have hU : ¬ DifferentiableAt ℝ (Ubar d Amp) p := by
      intro hU
      have hprod : DifferentiableAt ℝ (fun q ↦ Ubar d Amp q * X q) p := hU.mul hX
      rw [hid] at hprod
      exact hM hprod
    change fderiv ℝ (Ubar d Amp) p (0, 1) = fderiv ℝ (M d Amp) p (0, 1) / X p
    rw [fderiv_zero_of_not_differentiableAt hU, fderiv_zero_of_not_differentiableAt hM]
    simp

/-- `W = 1 - 2 k η Ū - c(η) ∂_η Ū` with `Ū = M/X`. -/
theorem W_formula (d : TailData) {Amp : ℝ → ℝ} (p : Point) :
    W d Amp p = 1 - 2 * axialExponent d.h * p.2 * Ubar d Amp p -
      coordinateFactor p.2 * dEta (Ubar d Amp) p := by
  rw [Ubar_parameter d]
  unfold W XW Ubar
  field_simp [(X_pos p).ne']

/-- `Q_s` is smooth. -/
theorem Qs_smooth (w : ResetWitness d K) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (Qs w Amp) :=
  ((((((XW_smooth d ha).mul (H_smooth w)).neg.add
    (contDiff_const.mul (I_smooth w))).sub
      ((contDiff_const.mul contDiff_snd).mul (dEta_smooth (I_smooth w)))).sub
        ((contDiff_const.sub (contDiff_snd.pow 2)).mul (dEta_smooth (J_smooth w ha)))).add
          ((contDiff_const.mul contDiff_snd).mul (J_smooth w ha))).div (X_smooth.mul (H_smooth w))
    (fun p ↦ (mul_pos (X_pos p) (H_pos w p)).ne')
/-- `N_s` is smooth. -/
theorem Ns_smooth (w : ResetWitness d K) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (Ns w Amp) :=
  ((((((XW_smooth d ha).mul (U_smooth d ha)).neg.add
    (contDiff_const.mul ((M_smooth d ha).sub (contDiff_snd.mul (dEta_smooth (M_smooth d ha)))))).add
      ((contDiff_const.mul contDiff_snd).mul (S_smooth w ha))).sub
        ((contDiff_const.sub (contDiff_snd.pow 2)).mul (dEta_smooth (S_smooth w ha)))).add
          (X_smooth.mul (((contDiff_const.mul contDiff_snd).mul (Pi_smooth w)).sub
            ((contDiff_const.sub (contDiff_snd.pow 2)).mul (dEta_smooth (Pi_smooth w)))))).div
    X_smooth (fun p ↦ (X_pos p).ne')

/-- The `y` derivative of the angular stock is `X` times the source. -/
private theorem angularStock_hasDerivAt (w : ResetWitness d K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) (p : Point) :
    HasDerivAt (fun y ↦ angularStock w Amp (y, p.2)) (X p * angularSource w Amp p) p.1 := by
  have hdM : HasDerivAt (fun y ↦ dEta (M d Amp) (y, p.2)) (X p * dEta (U d Amp) p) p.1 := by
    have hd := dEta_prefix_hasDerivAt initialM_smooth (massWeight_smooth d ha) p
    unfold massWeight at hd
    rwa [dEta_mul X_smooth (U_smooth d ha), dEta_X, zero_mul, zero_add] at hd
  have hdI : HasDerivAt (fun y ↦ dEta (I w) (y, p.2)) (X p * dEta (H w) p) p.1 := by
    have hd := dEta_prefix_hasDerivAt (initialI_smooth d) (angularWeight_smooth w) p
    unfold angularWeight at hd
    rwa [dEta_mul X_smooth (H_smooth w), dEta_X, zero_mul, zero_add] at hd
  have hdJ : HasDerivAt (fun y ↦ dEta (J w Amp) (y, p.2))
      (X p * (dEta (U d Amp) p * H w p + U d Amp p * dEta (H w) p)) p.1 := by
    have hd := dEta_prefix_hasDerivAt (initialJ_smooth d) (transportWeight_smooth w ha) p
    unfold transportWeight at hd
    rwa [dEta_mul X_smooth ((U_smooth d ha).mul (H_smooth w)), dEta_X, zero_mul, zero_add,
      dEta_mul (U_smooth d ha) (H_smooth w)] at hd
  have hM : HasDerivAt (fun y ↦ M d Amp (y, p.2)) (X p * U d Amp p) p.1 :=
    prefix_hasDerivAt (massWeight_smooth d ha) p
  have hJ : HasDerivAt (fun y ↦ J w Amp (y, p.2)) (X p * (U d Amp p * H w p)) p.1 :=
    prefix_hasDerivAt (transportWeight_smooth w ha) p
  have hXW : HasDerivAt (fun y ↦ XW d Amp (y, p.2))
      (X p * (1 - 2 * axialExponent d.h * p.2 * U d Amp p -
        coordinateFactor p.2 * dEta (U d Amp) p)) p.1 := by
    convert! ((X_hasDerivAt p).sub (hM.const_mul (2 * axialExponent d.h * p.2))).sub
      (hdM.const_mul (coordinateFactor p.2)) using 1
    ring
  have hd := ((((hXW.mul (dY_hasDerivAt (H_smooth w) p)).neg.add
    ((I_hasDerivAt w p).const_mul (1 - d.h))).sub
      (hdI.const_mul (axialExponent d.h * p.2))).sub
        (hdJ.const_mul (coordinateFactor p.2))).add
          (hJ.const_mul (2 * (d.h - axialExponent d.h) * p.2))
  change HasDerivAt (fun y ↦ angularStock w Amp (y, p.2)) _ p.1 at hd
  apply hd.congr_deriv
  rw [XW_eq_mul_W]
  unfold angularSource
  ring

/-- The angular row of (4.16) in Lemma 4.3: the lag `Q_s` of (4.9) written through the histories
`I`, `J` and their `η`-derivatives. -/
theorem Qs_integrated (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) :
    Qs w Amp p = -W d Amp p +
      ((1 - d.h) * I w p - axialExponent d.h * p.2 * dEta (I w) p -
        coordinateFactor p.2 * dEta (J w Amp) p +
          2 * (d.h - axialExponent d.h) * p.2 * J w Amp p) / (X p * H w p) := by
  unfold Qs angularStock
  rw [XW_eq_mul_W]
  field_simp [(X_pos p).ne', (H_pos w p).ne']; ring

/-- The axial row of (4.16) in Lemma 4.3, for the same corrected fields as `Qs`. -/
theorem Ns_integrated (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) :
    Ns w Amp p = -W d Amp p * U d Amp p +
      axialExponent d.h * (M d Amp p - p.2 * dEta (M d Amp) p) / X p +
        (4 * d.h * p.2 * S w Amp p - coordinateFactor p.2 * dEta (S w Amp) p) / X p +
          4 * velocityExponent d.h * p.2 * Pi w p - coordinateFactor p.2 * dEta (Pi w) p := by
  unfold Ns axialStock
  rw [XW_eq_mul_W]
  field_simp [(X_pos p).ne']; ring

/-- `Q_s` solves `Q_s' = S_q - (1 + l) Q_s` of (4.9). -/
theorem Qs_hasDerivAt (w : ResetWitness d K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) (p : Point) :
    HasDerivAt (fun y ↦ Qs w Amp (y, p.2))
      (Sq w Amp p - (1 + dY (H w) p / H w p) * Qs w Amp p) p.1 := by
  have hd := (angularStock_hasDerivAt w ha p).fun_div
    ((X_hasDerivAt p).fun_mul (dY_hasDerivAt (H_smooth w) p))
      (mul_ne_zero (X_pos p).ne' (H_pos w p).ne')
  change HasDerivAt (fun y ↦ Qs w Amp (y, p.2)) _ p.1 at hd
  apply hd.congr_deriv
  unfold Sq Qs
  field_simp [(X_pos p).ne', (H_pos w p).ne']

/-- The source `S_q` in the form of (4.9), with logarithmic derivatives written as ratios. -/
theorem Sq_formula (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) :
    Sq w Amp p = -W d Amp p * (dY (H w) p / H w p) - d.h * (1 - 2 * p.2 * U d Amp p) -
      (axialExponent d.h * p.2 + coordinateFactor p.2 * U d Amp p) * (dEta (E w) p / E w p) := by
  unfold Sq angularSource
  rw [(dEta_hasDerivAt (H_smooth w) p).unique
    ((dEta_hasDerivAt (E_smooth w) p).const_mul (Real.exp (p.1 / 2)))]
  unfold H
  field_simp [(Real.exp_pos (p.1 / 2)).ne', (E_pos w p).ne']

/-! ## The incoming values and the unchanged pre-pulse region -/

/-- Up to the core endpoint `E` is the core angular profile. -/
theorem E_before (w : ResetWitness d K) (eta : ℝ) {y : ℝ} (hy : y ≤ d.core.endpoint) :
    E w (y, eta) = angular d.core.P d.core.dropLength d.core.lam (y, eta) := by
  have hout : y ∉ Ioo (d.releaseStart - 4) d.releaseStart := by
    intro h
    linarith [last_four_after_flatten d, flattenEnd_gt_core d, h.1]
  rw [E, correctedAngular_unchanged d w.coefficients eta hout, finalAngular_before d eta hy]

/-- On the ideal past `E = P f(η) e^{y/10}`. -/
theorem E_ideal (w : ResetWitness d K) (eta : ℝ) {y : ℝ} (hy : y ≤ 0) :
    E w (y, eta) = d.core.P * shape eta * Real.exp (y / 10) := by
  rw [E_before w eta (hy.trans (SchedulePressure.endpoint_pos d).le)]
  exact angular_ideal d.core.dropLength_pos.le hy

/-- On the ideal past `U = 4η`. -/
theorem U_ideal (d : TailData) (Amp : ℝ → ℝ) (eta : ℝ) {y : ℝ} (hy : y ≤ 0) :
    U d Amp (y, eta) = 4 * eta := axial_ideal d.core Amp eta hy

/-- Before the pulse `U` is the drop coefficient times `η`. -/
theorem U_before_pulse (d : TailData) (Amp : ℝ → ℝ) (eta : ℝ) {y : ℝ} (hy : y ≤ d.core.pulseStart) :
    U d Amp (y, eta) = dropCoefficient d.core.m y * eta := axial_before_pulse d.core Amp eta hy

/-- `M` is the mass moment of the core. -/
theorem M_eq_massMoment (d : TailData) (Amp : ℝ → ℝ) (y eta : ℝ) :
    M d Amp (y, eta) = massMoment d.core Amp eta y := by rfl

/-- A history at `y = 0` is its initial value. -/
@[simp] private theorem history_zero (initial : ℝ → ℝ) (f : Field) (eta : ℝ) :
    history initial f (0, eta) = initial eta := by simp [history, ProfileHistories.primitive]

/-- `∂_η` of a history at `y = 0` is the derivative of the initial value. -/
private theorem dEta_history_zero {initial : ℝ → ℝ} {f : Field}
    (hi : ContDiff ℝ ∞ initial) (hf : ContDiff ℝ ∞ f) (eta : ℝ) :
    dEta (history initial f) (0, eta) = deriv initial eta := by
  rw [dEta_prefix hi hf]
  simp [ProfileHistories.primitive]

/-- The incoming angular lag is fixed by the ideal-past integrals. -/
theorem Qs_initial (w : ResetWitness d K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) (eta : ℝ) :
    Qs w Amp (0, eta) =
      ((3 / 5) * (4 * (1 - 2 * d.h * eta ^ 2) - 1) - d.h * (1 - 8 * eta ^ 2) +
        (axialExponent d.h + 4 * coordinateFactor eta) * eta *
          (2 * eta / (1 + eta ^ 2))) / (8 / 5) := by
  have hM : dEta (M d Amp) (0, eta) = 4 := by
    rw [M, dEta_history_zero initialM_smooth (massWeight_smooth d ha)]
    unfold initialM; cas
  have hI : dEta (I w) (0, eta) = ((5 / 8) * d.core.P) *
      (shape eta * (-(2 * eta / (1 + eta ^ 2)))) := by
    rw [I, dEta_history_zero (initialI_smooth d) (angularWeight_smooth w)]
    exact ((UniformAngularReset.shape_hasDerivAt eta).const_mul ((5 / 8) * d.core.P)).deriv
  have hJ : dEta (J w Amp) (0, eta) = ((5 / 2) * d.core.P) * shape eta +
      ((5 / 2) * d.core.P * eta) * (shape eta * (-(2 * eta / (1 + eta ^ 2)))) := by
    rw [J, dEta_history_zero (initialJ_smooth d) (transportWeight_smooth w ha)]
    unfold initialJ
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id eta).const_mul ((5 / 2) * d.core.P)).fun_mul
        (UniformAngularReset.shape_hasDerivAt eta)).deriv
  rw [Qs_integrated]
  simp only [W, XW]
  rw [hM, hI, hJ]
  simp only [M, I, J, history_zero, X, H, E_ideal w eta le_rfl, zero_div,
    Real.exp_zero, one_mul, mul_one, div_one]
  unfold initialM initialI initialJ axialExponent coordinateFactor
  field_simp [d.core.P_pos.ne', (shape_pos eta).ne']
  ring

/-! ## Exact endpoint cancellation for the common fields -/

/-- After the core endpoint `U = 0`. -/
theorem U_after_endpoint (d : TailData) (Amp : ℝ → ℝ) (eta : ℝ)
    {y : ℝ} (hy : d.core.endpoint ≤ y) : U d Amp (y, eta) = 0 :=
  axial_after_pulse d.core Amp eta hy

/-- After the core endpoint `M = 0`. -/
theorem M_after_endpoint (d : TailData) (Amp : ℝ → ℝ) (eta : ℝ)
    {y : ℝ} (hy : d.core.endpoint ≤ y) : M d Amp (y, eta) = 0 :=
  massMoment_after_pulse d.core Amp eta hy

/-- After the core endpoint `J = 0`. -/
theorem J_after_endpoint (w : ResetWitness d K) (Amp : ℝ → ℝ) (eta : ℝ)
    {y : ℝ} (hy : d.core.endpoint ≤ y) : J w Amp (y, eta) = 0 := by
  have he : Real.sqrt 2 * J w Amp (y, eta) = 0 := by
    rw [← angularMoment_after_pulse d.core Amp eta hy]
    unfold J history ProfileHistories.primitive angularMoment
    rw [mul_add, ← intervalIntegral.integral_const_mul]
    congr 1
    · unfold initialJ
      ring
    · refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hEU : E w (t, eta) * U d Amp (t, eta) =
          angular d.core.P d.core.dropLength d.core.lam (t, eta) * U d Amp (t, eta) := by
        by_cases ht : t ≤ d.core.endpoint
        · rw [E_before w eta ht]
        · simp [U_after_endpoint d Amp eta (le_of_not_ge ht)]
      have hw : transportWeight w Amp (t, eta) = angularWeight w (t, eta) * U d Amp (t, eta) := by
        cas
      dsimp only
      rw [hw, angularWeight_eq, mul_assoc, hEU]
      unfold U
      ring
  exact (mul_eq_zero.mp he).resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'

/-- After the core endpoint `∂_η M = 0`. -/
theorem dEta_M_after_endpoint (d : TailData) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) (eta : ℝ)
    {y : ℝ} (hy : d.core.endpoint ≤ y) : dEta (M d Amp) (y, eta) = 0 := by
  simp [dEta_eq_deriv (M_smooth d ha), M_after_endpoint d Amp _ hy]

/-- After the core endpoint `∂_η J = 0`. -/
theorem dEta_J_after_endpoint (w : ResetWitness d K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) (eta : ℝ) {y : ℝ} (hy : d.core.endpoint ≤ y) :
    dEta (J w Amp) (y, eta) = 0 := by
  simp [dEta_eq_deriv (J_smooth w ha), J_after_endpoint w Amp _ hy]

/-- After the core endpoint `W = 1`. -/
theorem W_after_endpoint (d : TailData) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) (eta : ℝ)
    {y : ℝ} (hy : d.core.endpoint ≤ y) : W d Amp (y, eta) = 1 := by
  simp [W, XW, M_after_endpoint d Amp eta hy, dEta_M_after_endpoint d ha eta hy, (X_pos _).ne']

/-- After the core endpoint `Q_s = -1 + (1 - h) I / (X H)` up to the `η` terms. -/
theorem Qs_after_endpoint (w : ResetWitness d K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) (eta : ℝ) {y : ℝ} (hy : d.core.endpoint ≤ y) :
    Qs w Amp (y, eta) = -1 +
      ((1 - d.h) * I w (y, eta) - axialExponent d.h * eta * dEta (I w) (y, eta)) /
        (Real.exp (3 * y / 2) * E w (y, eta)) := by
  rw [Qs_integrated, W_after_endpoint d ha eta hy, J_after_endpoint w Amp eta hy,
    dEta_J_after_endpoint w ha eta hy]
  have he := angularWeight_eq w (y, eta)
  change X (y, eta) * H w (y, eta) = _ at he
  rw [he]
  ring

/-- The axial lag after the core endpoint. -/
theorem Ns_after_endpoint (w : ResetWitness d K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) (eta : ℝ) {y : ℝ} (hy : d.core.endpoint ≤ y) :
    Ns w Amp (y, eta) =
      (4 * d.h * eta * S w Amp (y, eta) - coordinateFactor eta * dEta (S w Amp) (y, eta)) /
        Real.exp y + 4 * velocityExponent d.h * eta * Pi w (y, eta) -
          coordinateFactor eta * dEta (Pi w) (y, eta) := by
  rw [Ns_integrated, U_after_endpoint d Amp eta hy, M_after_endpoint d Amp eta hy,
    dEta_M_after_endpoint d ha eta hy]
  simp only [X, mul_zero, sub_zero, zero_div, zero_add]

/-! ## Identification with improper past integrals -/

/-- `∫_{-∞}^y f = ∫_{-∞}^0 f + ∫_0^y f`. -/
private theorem past_integral {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : IntegrableOn f (Iic (0 : ℝ))) (y : ℝ) :
    (∫ t in Iic y, f t) = (∫ t in Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..y, f t := by
  have hy : IntegrableOn f (Iic y) := by
    by_cases hy : 0 ≤ y
    · rw [← Iic_union_Ioc_eq_Iic hy]
      exact h0.union hf.integrableOn_Ioc
    · exact h0.mono_set (Iic_subset_Iic.mpr (le_of_not_ge hy))
  have he := intervalIntegral.integral_Iic_sub_Iic h0 hy
  linarith

/-- An exponential past `a e^{by}` with `b > 0` integrates to `a/b`. -/
private theorem exponential_past {f : ℝ → ℝ} (a b : ℝ) (hb : 0 < b)
    (he : ∀ y ≤ 0, f y = a * Real.exp (b * y)) :
    IntegrableOn f (Iic (0 : ℝ)) ∧ (∫ t in Iic (0 : ℝ), f t) = a / b := by
  refine ⟨IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hb 0).const_mul a)
    (fun t ht ↦ (he t ht).symm) measurableSet_Iic, ?_⟩
  calc
    _ = ∫ t in Iic (0 : ℝ), a * Real.exp (b * t) :=
      setIntegral_congr_fun measurableSet_Iic (fun t ht ↦ he t ht)
    _ = _ := by rw [integral_const_mul, integral_exp_mul_Iic hb]; simp [div_eq_mul_inv]

/-- On the ideal past the angular density is `P f(η) e^{8y/5}`. -/
private theorem angularWeight_ideal (w : ResetWitness d K) (eta : ℝ) {y : ℝ} (hy : y ≤ 0) :
    angularWeight w (y, eta) = (d.core.P * shape eta) * Real.exp ((8 / 5 : ℝ) * y) := by
  rw [angularWeight_eq, E_ideal w eta hy]
  cas

/-- The ideal past of the angular density integrates to `initialI`. -/
theorem angular_past (w : ResetWitness d K) (eta : ℝ) :
    IntegrableOn (fun y ↦ angularWeight w (y, eta)) (Iic (0 : ℝ)) ∧
      (∫ y in Iic (0 : ℝ), angularWeight w (y, eta)) = initialI d eta := by
  have he := exponential_past (f := fun y ↦ angularWeight w (y, eta))
    (d.core.P * shape eta) (8 / 5) (by norm_num) (fun y hy ↦ angularWeight_ideal w eta hy)
  refine ⟨he.1, he.2.trans ?_⟩
  unfold initialI
  ring

/-- On the ideal past `e^{by} E^2/2 = (P^2 f^2/2) e^{(b + 1/5) y}`. -/
private theorem weighted_square_ideal (w : ResetWitness d K) (b eta : ℝ) {y : ℝ} (hy : y ≤ 0) :
    Real.exp (b * y) * E w (y, eta) ^ 2 / 2 =
      (d.core.P ^ 2 * shape eta ^ 2 / 2) * Real.exp ((b + 1 / 5) * y) := by
  rw [E_ideal w eta hy]
  cas

/-- The ideal past of the energy density integrates to `initialS`. -/
theorem energy_past (w : ResetWitness d K) (Amp : ℝ → ℝ) (eta : ℝ) :
    IntegrableOn (fun y ↦ energyWeight w Amp (y, eta)) (Iic (0 : ℝ)) ∧
      (∫ y in Iic (0 : ℝ), energyWeight w Amp (y, eta)) = initialS d eta := by
  have hu := exponential_past (f := fun y ↦ Real.exp y * U d Amp (y, eta) ^ 2)
    (16 * eta ^ 2) 1 (by norm_num) (by
      intro y hy
      rw [U_ideal d Amp eta hy, one_mul]
      ring)
  have he := exponential_past (f := fun y ↦ Real.exp y * E w (y, eta) ^ 2 / 2)
    (d.core.P ^ 2 * shape eta ^ 2 / 2) (6 / 5) (by norm_num) (by
      intro y hy
      simpa only [one_mul, show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num] using
        weighted_square_ideal w 1 eta hy)
  have hf : (fun y ↦ energyWeight w Amp (y, eta)) =
      (fun y ↦ Real.exp y * U d Amp (y, eta) ^ 2 - Real.exp y * E w (y, eta) ^ 2 / 2) := by cas
  rw [hf]
  refine ⟨hu.1.sub he.1, ?_⟩
  rw [integral_sub hu.1 he.1, hu.2, he.2]
  unfold initialS
  ring

/-- `M` is the improper past integral `∫_{-∞}^y e^t U`. -/
theorem M_eq_integral (d : TailData) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) (y eta : ℝ) :
    M d Amp (y, eta) = ∫ t in Iic y, Real.exp t * U d Amp (t, eta) := by
  have hp := exponential_past (f := fun y ↦ massWeight d Amp (y, eta)) (4 * eta) 1 (by norm_num)
    (fun y hy ↦ by simp [massWeight, U_ideal d Amp eta hy, X, mul_comm])
  have he := past_integral (f := fun t ↦ massWeight d Amp (t, eta))
    ((massWeight_smooth d ha).continuous.comp (continuous_id.prodMk continuous_const)) hp.1 y
  rw [hp.2, div_one] at he
  exact he.symm

/-- `I` is the improper past integral `∫_{-∞}^y e^{3t/2} E`. -/
theorem I_eq_integral (w : ResetWitness d K) (y eta : ℝ) :
    I w (y, eta) = ∫ t in Iic y, Real.exp (3 * t / 2) * E w (t, eta) := by
  simp_rw [← fun t ↦ angularWeight_eq w (t, eta)]
  rw [past_integral (f := fun t ↦ angularWeight w (t, eta))
    ((angularWeight_smooth w).continuous.comp (continuous_id.prodMk continuous_const))
    (angular_past w eta).1 y, (angular_past w eta).2]
  rfl

/-- `J` is the improper past integral `∫_{-∞}^y e^{3t/2} E U`. -/
theorem J_eq_integral (w : ResetWitness d K) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) (y eta : ℝ) :
    J w Amp (y, eta) = ∫ t in Iic y, Real.exp (3 * t / 2) * E w (t, eta) * U d Amp (t, eta) := by
  have he : (fun t ↦ Real.exp (3 * t / 2) * E w (t, eta) * U d Amp (t, eta)) =
      (fun t ↦ transportWeight w Amp (t, eta)) := by
    funext t
    unfold transportWeight X H
    cas
  rw [he]
  have hp := exponential_past (f := fun y ↦ transportWeight w Amp (y, eta))
    (4 * eta * (d.core.P * shape eta)) (8 / 5) (by norm_num) fun y hy ↦ by
      have hw : transportWeight w Amp (y, eta) = U d Amp (y, eta) * angularWeight w (y, eta) := by
        cas
      rw [hw, U_ideal d Amp eta hy, angularWeight_ideal w eta hy]
      ring
  have hi := past_integral (f := fun t ↦ transportWeight w Amp (t, eta))
    ((transportWeight_smooth w ha).continuous.comp (continuous_id.prodMk continuous_const)) hp.1 y
  rw [hp.2] at hi
  rw [J, history, ProfileHistories.primitive, hi, initialJ]
  ring

/-- `S` is the improper past integral of `e^t (U^2 - E^2/2)`. -/
theorem S_eq_integral (w : ResetWitness d K) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) (y eta : ℝ) :
    S w Amp (y, eta) =
        ∫ t in Iic y, Real.exp t * (U d Amp (t, eta) ^ 2 - E w (t, eta) ^ 2 / 2) := by
  have hi := past_integral (f := fun t ↦ energyWeight w Amp (t, eta))
    ((energyWeight_smooth w ha).continuous.comp (continuous_id.prodMk continuous_const))
    (energy_past w Amp eta).1 y
  rw [(energy_past w Amp eta).2] at hi
  exact hi.symm

/-- `Π` is the axis pressure plus `∫_{-∞}^y E^2/2`. -/
theorem Pi_eq_past_integral (w : ResetWitness d K) (y eta : ℝ) :
    Pi w (y, eta) = SchedulePressure.axisPressure d eta +
      ∫ t in Iic y, E w (t, eta) ^ 2 / 2 := by
  have hp := exponential_past (f := fun y ↦ pressureWeight w (y, eta))
    (d.core.P ^ 2 * shape eta ^ 2 / 2) (1 / 5) (by norm_num)
    fun y hy ↦ by simpa [pressureWeight] using weighted_square_ideal w 0 eta hy
  have hi := past_integral (f := fun t ↦ pressureWeight w (t, eta))
    ((pressureWeight_smooth w).continuous.comp (continuous_id.prodMk continuous_const)) hp.1 y
  change Pi w (y, eta) = SchedulePressure.axisPressure d eta +
    ∫ t in Iic y, pressureWeight w (t, eta)
  rw [hi, hp.2]
  unfold Pi history ProfileHistories.primitive initialPi
  ring

/-! ## The same corrected field fixes the canonical pressure -/

/-- `E^2` is integrable in `y`. -/
private theorem E_square_integrable (w : ResetWitness d K) (eta : ℝ) :
    Integrable (fun y ↦ E w (y, eta) ^ 2) := by
  let changeE : ℝ → ℝ := fun y ↦ E w (y, eta) ^ 2 - finalAngular d (y, eta) ^ 2
  have hc : Continuous changeE :=
    (((E_smooth w).continuous.comp (continuous_id.prodMk continuous_const)).pow 2).sub
      (((finalAngular_contDiff d).continuous.comp (continuous_id.prodMk continuous_const)).pow 2)
  have hs : support changeE ⊆ Icc (d.releaseStart - 4) d.releaseStart := by
    intro y hy
    by_contra hn
    apply hy
    have hout : y ∉ Ioo (d.releaseStart - 4) d.releaseStart := fun hm ↦ hn ⟨hm.1.le, hm.2.le⟩
    simp [changeE, E, correctedAngular_unchanged d w.coefficients eta hout]
  have hi : Integrable changeE := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs)
  convert! hi.add (SchedulePressure.angular_square_integrable d eta) using 1
  funext y
  dsimp [changeE]
  ring

/-- `Π = -(1/2) ∫_y^∞ E^2`, the canonical pressure. -/
theorem Pi_eq_future_integral (w : ResetWitness d K) (y eta : ℝ) :
    Pi w (y, eta) = -(1 / 2 : ℝ) * ∫ t in Ioi y, E w (t, eta) ^ 2 := by
  have hi := E_square_integrable w eta
  have hs := intervalIntegral.integral_Iic_add_Ioi
    (hi.integrableOn (s := Iic y)) (hi.integrableOn (s := Ioi y))
  have he := w.pressure_neutral eta
  change (∫ y, E w (y, eta) ^ 2 - finalAngular d (y, eta) ^ 2) = 0 at he
  rw [integral_sub hi (SchedulePressure.angular_square_integrable d eta)] at he
  rw [Pi_eq_past_integral, integral_div]
  unfold SchedulePressure.axisPressure
  linarith

/-- The rate `2η / (1 + η^2)` of the shape `f(η)`. -/
@[expose] noncomputable def shapeRate (eta : ℝ) : ℝ := 2 * eta / (1 + eta ^ 2)

/-! ## Entrance-radius factors -/

/-- The physical radius `X_R e^y`. -/
@[expose] noncomputable def physicalX (XR : ℝ) (p : Point) : ℝ := XR * X p

/-- The first stock `p_1 = X_R e^y Q_s / (1 - 2hη^2)`. -/
@[expose] noncomputable def p1 (XR : ℝ) (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  physicalX XR p * Qs w Amp p / (1 - 2 * d.h * p.2 ^ 2)
/-- The second stock `p_2 = X_R e^y N_s / ((1 - 2hη^2) E)`. -/
@[expose] noncomputable def p2 (XR : ℝ) (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  physicalX XR p * Ns w Amp p / ((1 - 2 * d.h * p.2 ^ 2) * E w p)

/-- `p_1` is linear in `X_R`. -/
theorem p1_dilation (XR : ℝ) (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) :
    p1 XR w Amp p = XR * p1 1 w Amp p := by cas

end NavierStokes.OutgoingHistories
