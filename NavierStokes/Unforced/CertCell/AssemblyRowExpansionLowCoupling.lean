/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowOrbit
public import NavierStokes.Unforced.CertCell.CellCalculusStatements
public import NavierStokes.Unforced.CertCell.BridgeStatements
public import NavierStokes.Unforced.Cert.ExtendedCoerciveStatement
public import NavierStokes.Unforced.CertCell.ClassSupportLinks
public import NavierStokes.Unforced.CertCell.ModeOffLattice
public import NavierStokes.Unforced.CertCell.LabelArithmetic
public import NavierStokes.Unforced.CertCell.ModeShiftRotate
public import NavierStokes.Unforced.CertCell.ModeShiftRotateTensor
public import NavierStokes.Unforced.CertCell.ModeConjugate
public import NavierStokes.Unforced.Cert.CoerciveCurlEnergy
public import NavierStokes.Unforced.Cert.CoerciveModeDerivative
import PDE.Analysis.Scalar.Sums

/-!
# The modes of the coupling field as a finite sum over the harmonics of the profile

The linearized equation couples the perturbation with the given profile `W` through
`curl v × W + curl W × v`. The main result is
`Breakdown.CertCell.Assembly.Internal.RowIdentity.labelVel_coupling_plane`: almost everywhere, the
mode `ι` of this field is a finite sum, over the labels `α` of `W`, of the modes `ι - α` of the
perturbation times the modes `α` of `W` and `curl W`. The hypotheses are a finite harmonic expansion
of `W` and the mode class of the symmetries.
`Breakdown.CertCell.Assembly.Internal.RowIdentity.labelVel_right_plane` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowRight` uses the formula.

## Motivation

The linearized equation couples the perturbation with the given profile `W` through the field
`curl v × W + curl W × v`. The row identity needs the mode of this field in time and angle,
written with the modes of the perturbation and of the profile. This module proves the
formula. It serves the cell calculus of the chain from a cell system (question `unforced`):
the row identity of the row moment expansion.

## The idea

The given profile is a finite sum of harmonics (`IsHarmonicExpansion`), and so is its
vorticity. At a point of the half plane, on the orbit of the point under time shifts and
rotations, the coupling field is a product of these finite sums with the fields of the
perturbation. The mean of a function times one harmonic `Re(e^{iβ·} c)`, against the phase of
`ξ`, is half the mode `ξ - β` times `c` plus half the mode `ξ + β` times the conjugate of
`c`. The set of harmonics is symmetric, so the two halves add up. A harmonic that is not the
harmonic of a label contributes nothing: then `ξ - β` is not on the lattice of labels either,
and the modes of a perturbation off the lattice vanish by the twisted symmetry of the mode
class. What remains is a sum over the labels `α` whose harmonic belongs to the profile.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.RowIdentity.labelVel_coupling_plane`: for a
  perturbation with mode class of order `m`, a profile `W` with `IsWeakSecondDerivState` and
  a harmonic expansion over `S`, and the set `L` of labels with harmonic in `S`: for almost
  every point of the half plane with `r > 0` the mode `ι` of the coupling field is
  `∑_{α ∈ L} ∑_{j,l} ε_ijl (curl G_{ι-α, j} W_{α, l} + (curl W)_{α, j} v_{ι-α, l})`.

This is the only public declaration. The module has 39 private declarations: the mean
against a phase, its linearity, the product rule above, the expansion of the profile on an
orbit, and the transfer of the vanishing of a mode along an orbit.

## Relations

The module uses the slices of space-time along orbits from
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowOrbit`, the vanishing of the modes off
the lattice from `NavierStokes.Unforced.CertCell.ClassSupportLinks` and
`NavierStokes.Unforced.CertCell.ModeOffLattice`, and the behaviour of modes under shifts and
rotations from `NavierStokes.Unforced.CertCell.ModeShiftRotate`.
`Breakdown.CertCell.Assembly.Internal.RowIdentity.labelVel_right_plane` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowRight` uses the formula.

## What stays open

The finite harmonic expansion of the given profile and the mode class of the symmetries are
hypotheses; a cell system supplies them through its conditions on the given shape.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set

noncomputable section

namespace Breakdown.CertCell.Assembly.Internal.RowIdentity

open Breakdown Breakdown.CertCell CellCalculus CellCert CellCert.CellAnalysis
open _root_.Breakdown.Coercive.Internal.ModeRotation (expFactor boxMeasure iter_eq_prod norm_expFactor continuous_expFactor)
open _root_.Breakdown.Coercive (axialRotationHolds_proof)

private def phaseFactor (β : ℤ × ℤ) (τ φ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * β.1 * τ + β.2 * φ : ℝ) : ℂ) * Complex.I)

private def modeMean (ξ : ℤ × ℤ) (a : ℝ → ℝ → ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), expFactor ξ τ φ * ((a τ φ : ℝ) : ℂ)

private theorem norm_phaseFactor (β : ℤ × ℤ) (τ φ : ℝ) : ‖phaseFactor β τ φ‖ = 1 := by
  unfold phaseFactor
  exact Complex.norm_exp_ofReal_mul_I _

private theorem continuous_phaseFactor (β : ℤ × ℤ) : Continuous (fun q : ℝ × ℝ => phaseFactor β q.1 q.2) := by
  unfold phaseFactor
  fun_prop

private theorem expFactor_mul_phaseFactor (ξ β : ℤ × ℤ) (τ φ : ℝ) :
    expFactor ξ τ φ * phaseFactor β τ φ = expFactor (ξ - β) τ φ := by
  unfold expFactor phaseFactor
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  push_cast
  ring

private theorem expFactor_mul_conj_phaseFactor (ξ β : ℤ × ℤ) (τ φ : ℝ) :
    expFactor ξ τ φ * conj (phaseFactor β τ φ) = expFactor (ξ + β) τ φ := by
  unfold expFactor phaseFactor
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Prod.fst_add, Prod.snd_add, Int.cast_add]
  push_cast
  ring

private theorem integrable_expFactor_mul {ξ : ℤ × ℤ} {a : ℝ → ℝ → ℝ}
    (ha : Integrable (fun q : ℝ × ℝ => a q.1 q.2) boxMeasure) :
    Integrable (fun q : ℝ × ℝ => expFactor ξ q.1 q.2 * ((a q.1 q.2 : ℝ) : ℂ)) boxMeasure := by
  refine ha.norm.mono' ((continuous_expFactor ξ).aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable ha.1)) ?_
  refine Filter.Eventually.of_forall fun q => ?_
  simp only [norm_mul, norm_expFactor, one_mul, Complex.norm_real, le_refl]

private theorem modeMean_eq_integral {ξ : ℤ × ℤ} {a : ℝ → ℝ → ℝ}
    (ha : Integrable (fun q : ℝ × ℝ => a q.1 q.2) boxMeasure) :
    modeMean ξ a = (1 / (2 * Real.pi) : ℂ) * ∫ q, expFactor ξ q.1 q.2 * ((a q.1 q.2 : ℝ) : ℂ) ∂boxMeasure := by
  unfold modeMean
  rw [iter_eq_prod (fun τ φ => expFactor ξ τ φ * ((a τ φ : ℝ) : ℂ)) (integrable_expFactor_mul ha)]

private theorem modeMean_sum {κ : Type*} (s : Finset κ) (ξ : ℤ × ℤ) (g : κ → ℝ → ℝ → ℝ)
    (hg : ∀ k ∈ s, Integrable (fun q : ℝ × ℝ => g k q.1 q.2) boxMeasure) :
    modeMean ξ (fun τ φ => ∑ k ∈ s, g k τ φ) = ∑ k ∈ s, modeMean ξ (g k) := by
  have hs : Integrable (fun q : ℝ × ℝ => ∑ k ∈ s, g k q.1 q.2) boxMeasure := integrable_finsetSum _ hg
  rw [modeMean_eq_integral hs]
  rw [Finset.sum_congr rfl fun k hk => modeMean_eq_integral (ξ := ξ) (hg k hk), ← Finset.mul_sum,
    ← integral_finsetSum _ fun k hk => integrable_expFactor_mul (hg k hk)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [Complex.ofReal_sum, Finset.mul_sum]

private theorem modeMean_const_mul (ξ : ℤ × ℤ) (r : ℝ) (a : ℝ → ℝ → ℝ) :
    modeMean ξ (fun τ φ => r * a τ φ) = (r : ℂ) * modeMean ξ a := by
  unfold modeMean
  simp_rw [Complex.ofReal_mul, mul_left_comm (expFactor ξ _ _) (r : ℂ), intervalIntegral.integral_const_mul]
  ring

private theorem modeMean_add {ξ : ℤ × ℤ} {a b : ℝ → ℝ → ℝ}
    (ha : Integrable (fun q : ℝ × ℝ => a q.1 q.2) boxMeasure)
    (hb : Integrable (fun q : ℝ × ℝ => b q.1 q.2) boxMeasure) :
    modeMean ξ (fun τ φ => a τ φ + b τ φ) = modeMean ξ a + modeMean ξ b := by
  rw [modeMean_eq_integral (ha.add hb), modeMean_eq_integral ha, modeMean_eq_integral hb, ← mul_add,
    ← integral_add (integrable_expFactor_mul ha) (integrable_expFactor_mul hb)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [Complex.ofReal_add, mul_add]

private theorem integrable_mul_re_phase {a : ℝ → ℝ → ℝ} (ha : Integrable (fun q : ℝ × ℝ => a q.1 q.2) boxMeasure)
    (β : ℤ × ℤ) (c : ℂ) :
    Integrable (fun q : ℝ × ℝ => a q.1 q.2 * (phaseFactor β q.1 q.2 * c).re) boxMeasure := by
  refine ha.mul_bdd (c := ‖c‖) ?_ (Filter.Eventually.of_forall fun q => ?_)
  · exact (Complex.continuous_re.comp ((continuous_phaseFactor β).mul continuous_const)).aestronglyMeasurable
  · refine (Real.norm_eq_abs _).le.trans ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul, norm_phaseFactor, one_mul]

private theorem modeMean_mul_re_phase {a : ℝ → ℝ → ℝ} (ha : Integrable (fun q : ℝ × ℝ => a q.1 q.2) boxMeasure)
    (ξ β : ℤ × ℤ) (c : ℂ) :
    modeMean ξ (fun τ φ => a τ φ * (phaseFactor β τ φ * c).re)
      = (1 / 2 : ℂ) * (c * modeMean (ξ - β) a + conj c * modeMean (ξ + β) a) := by
  rw [modeMean_eq_integral (integrable_mul_re_phase ha β c), modeMean_eq_integral ha,
    modeMean_eq_integral ha]
  have h1 := integrable_expFactor_mul (ξ := ξ - β) ha
  have h2 := integrable_expFactor_mul (ξ := ξ + β) ha
  have e : (fun q : ℝ × ℝ => expFactor ξ q.1 q.2 * ((a q.1 q.2 * (phaseFactor β q.1 q.2 * c).re : ℝ) : ℂ))
      = fun q => (1 / 2 : ℂ) * (c * (expFactor (ξ - β) q.1 q.2 * ((a q.1 q.2 : ℝ) : ℂ))
          + conj c * (expFactor (ξ + β) q.1 q.2 * ((a q.1 q.2 : ℝ) : ℂ))) := by
    funext q
    rw [← expFactor_mul_phaseFactor, ← expFactor_mul_conj_phaseFactor, Complex.ofReal_mul,
      Complex.re_eq_add_conj, map_mul]
    ring
  rw [e, integral_const_mul, integral_add (h1.const_mul c) (h2.const_mul _), integral_const_mul,
    integral_const_mul]
  ring

private theorem crossVec_axialRot (φ : ℝ) (a b : Space) (i : Fin 3) :
    axialRot φ (CellCalculus.crossVec a b) i
      = ∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l * axialRot φ a j * axialRot φ b l := by
  have h := Real.sin_sq_add_cos_sq φ
  fin_cases i <;>
  simp [axialRot, CellCalculus.crossVec, unitVector, Fin.sum_univ_three, alternatingSymbol]
  · ring
  · ring
  · linear_combination (a 1 * b 0 - a 0 * b 1) * h

private theorem labelHarmonic_sub (m : ℕ) (ι α : ℤ × ℤ) :
    labelHarmonic m ι - labelHarmonic m α = labelHarmonic m (ι - α) := by
  ext <;> simp [labelHarmonic, labelTime, labelAzimuth] <;> ring

private theorem boxMeasure_eq_Icc :
    (volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) = boxMeasure := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)),
    ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))]

private theorem integrableOn_Icc_of_box {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (h : Integrable f boxMeasure) : IntegrableOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
  rw [IntegrableOn, boxMeasure_eq_Icc]
  exact h

private theorem rot_expansion {X : ℝ → Space → Space} (hXp : IsTimePeriodic X)
    (hXc : Continuous (fun z : ℝ × Space => X z.1 z.2)) {S : Finset (ℤ × ℤ)}
    (hspan : ∀ σ x i, X σ x i = ∑ β ∈ S, (modeVel β X σ x i).re) (y : Space) (τ φ : ℝ) (l : Fin 3) :
    axialRot (-φ) (X τ (axialRot φ y)) l = ∑ β ∈ S, (phaseFactor β τ φ * modeVel β X 0 y l).re := by
  have hrot : ∀ β : ℤ × ℤ, modeVel β X τ (axialRot φ y) = fun i =>
      phaseFactor β τ φ * ∑ j : Fin 3, ((axialRot φ (unitVector j) i : ℝ) : ℂ) * modeVel β X 0 y j := by
    intro β
    have h := Bridge.modeShiftRotate X hXp β 0 τ φ y
      (integrableOn_Icc_of_box (Coercive.Internal.ModeRotation.integrable_box_of_continuous (continuous_orbit hXc 0 y)))
    rw [zero_add] at h
    exact h
  set u : Space := ∑ k : Fin 3, (∑ β ∈ S, (phaseFactor β τ φ * modeVel β X 0 y k).re) • unitVector k with hu
  have hXu : X τ (axialRot φ y) = axialRot φ u := by
    ext i
    rw [hspan, axialRot_apply φ u i]
    simp_rw [hrot, hu, sum_unit_apply, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
    rw [mul_left_comm, Complex.re_ofReal_mul]
  rw [hXu, Coercive.rot_inv axialRotationHolds_proof, hu,
    sum_unit_apply]

private theorem modeMean_pair {a b : ℝ → ℝ → ℝ} (ha : Integrable (fun q : ℝ × ℝ => a q.1 q.2) boxMeasure)
    (hb : Integrable (fun q : ℝ × ℝ => b q.1 q.2) boxMeasure) (r : ℝ) (ξ β : ℤ × ℤ) (c d : ℂ) :
    modeMean ξ (fun τ φ => r * (a τ φ * (phaseFactor β τ φ * c).re + b τ φ * (phaseFactor β τ φ * d).re))
      = (r : ℂ) * ((1 / 2 : ℂ) * (c * modeMean (ξ - β) a + conj c * modeMean (ξ + β) a)
        + (1 / 2 : ℂ) * (d * modeMean (ξ - β) b + conj d * modeMean (ξ + β) b)) := by
  rw [modeMean_const_mul, modeMean_add (integrable_mul_re_phase ha β c) (integrable_mul_re_phase hb β d),
    modeMean_mul_re_phase ha, modeMean_mul_re_phase hb]

private theorem conj_modeVel (β : ℤ × ℤ) (X : ℝ → Space → Space) (σ : ℝ) (x : Space) (k : Fin 3) :
    conj (modeVel β X σ x k) = modeVel (-β) X σ x k :=
  (modeAverage_neg β _ k).symm

private theorem modeVel_zero_eq (X : ℝ → Space → Space) (η : ℤ × ℤ) (y : Space) (k : Fin 3) :
    modeVel η X 0 y k = modeMean η (fun τ φ => axialRot (-φ) (X τ (axialRot φ y)) k) := by
  unfold modeVel modeAverage modeMean
  simp only [zero_add]
  rfl

/-- At a point `y`, the mode `ξ` of the coupling field is a sum over the harmonics `β ∈ S` of the
profile. For a profile `W` with `IsWeakSecondDerivState` and a harmonic expansion over `S`, and `v`,
`G` integrable on the orbit of `y`, the mode is `∑_{β ∈ S} ∑_{j,l} ε_ijl (curl G_{ξ-β, j} W_{β, l} +
(curl W)_{β, j} v_{ξ-β, l})`. The proof expands `W` and its vorticity on the orbit by
`rot_expansion`, takes the mean of each product with `modeMean_pair`, which gives half the mode
`ξ - β` and half the mode `ξ + β`, and adds the two halves by the symmetry of `S`. -/
private theorem coupling_at_point {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {B : ℝ}
    (hW : CoerciveWeak.IsWeakSecondDerivState W HW B) {S : Finset (ℤ × ℤ)} (hS : Bridge.IsHarmonicExpansion S W HW)
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)} (y : Space)
    (hvy : Integrable (fun q : ℝ × ℝ => v q.1 (axialRot q.2 y)) boxMeasure)
    (hGy : Integrable (fun q : ℝ × ℝ => G q.1 (axialRot q.2 y)) boxMeasure) (ξ : ℤ × ℤ) (i : Fin 3) :
    modeVel ξ (couplingField W v G) 0 y i = ∑ β ∈ S, ∑ j : Fin 3, ∑ l : Fin 3, (alternatingSymbol i j l : ℂ) *
      (curlOfGrad (modeGrad (ξ - β) G 0 y) j * modeVel β W 0 y l
        + modeVel β (vorticityOf W) 0 y j * modeVel (ξ - β) v 0 y l) := by
  have hvy0 : Integrable (fun q : ℝ × ℝ => v (0 + q.1) (axialRot q.2 y)) boxMeasure := by
    simpa only [zero_add] using hvy
  have hGy0 : Integrable (fun q : ℝ × ℝ => G (0 + q.1) (axialRot q.2 y)) boxMeasure := by
    simpa only [zero_add] using hGy
  obtain ⟨A, hA⟩ : ∃ A : Fin 3 → ℝ → ℝ → ℝ,
      A = fun j τ φ => axialRot (-φ) (curlVec (G τ (axialRot φ y))) j := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Fin 3 → ℝ → ℝ → ℝ, V = fun l τ φ => axialRot (-φ) (v τ (axialRot φ y)) l := ⟨_, rfl⟩
  have hAi : ∀ j, Integrable (fun q : ℝ × ℝ => A j q.1 q.2) boxMeasure := by
    intro j
    have e : (fun q : ℝ × ℝ => A j q.1 q.2) = fun q => ∑ a : Fin 3, ∑ b : Fin 3, alternatingSymbol j a b *
        axialRot (-q.2) (G (0 + q.1) (axialRot q.2 y) (axialRot q.2 (unitVector a))) b := by
      funext q
      rw [hA, zero_add]
      beta_reduce
      rw [← curlVec_conj]
    rw [e]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (_root_.Breakdown.Coercive.Internal.ModeRotation.integrable_gradComponent axialRotationHolds_proof
        (z := (0, y)) hGy0 (b, a)).const_mul _
  have hVi : ∀ l, Integrable (fun q : ℝ × ℝ => V l q.1 q.2) boxMeasure := by
    intro l
    have h := _root_.Breakdown.Coercive.Internal.ModeRotation.integrable_velComponent axialRotationHolds_proof
      (z := (0, y)) hvy0 l
    subst hV
    simpa only [zero_add] using h
  have hAm : ∀ η j, modeMean η (A j) = curlOfGrad (modeGrad η G 0 y) j := by
    intro η j
    have hc : curlOfGrad (modeGrad η G 0 y) = modeVel η (fun s x => curlVec (G s x)) 0 y :=
      _root_.Breakdown.Coercive.Internal.CurlEnergy.curlOfGrad_modeGrad_eq η (z := (0, y)) hGy0
    rw [hc, modeVel_zero_eq]
    subst hA
    rfl
  have hVm : ∀ η l, modeMean η (V l) = modeVel η v 0 y l := by
    intro η l
    rw [modeVel_zero_eq]
    subst hV
    rfl
  have hWexp := rot_expansion hW.periodic hW.smooth.continuous hS.field_span y
  have hωexp := rot_expansion (CellCalculus.periodic_vorticity hW.periodic) (CellCalculus.continuous_vorticity hW.smooth)
    (CellCalculus.vorticity_span hW hS) y
  obtain ⟨g, hg⟩ : ∃ g : Fin 3 → Fin 3 → ℤ × ℤ → ℝ → ℝ → ℝ, g = fun j l β τ φ =>
      alternatingSymbol i j l * (A j τ φ * (phaseFactor β τ φ * modeVel β W 0 y l).re
        + V l τ φ * (phaseFactor β τ φ * modeVel β (vorticityOf W) 0 y j).re) := ⟨_, rfl⟩
  have hgi : ∀ j l β, Integrable (fun q : ℝ × ℝ => g j l β q.1 q.2) boxMeasure := by
    intro j l β
    subst hg
    exact ((integrable_mul_re_phase (hAi j) β _).add (integrable_mul_re_phase (hVi l) β _)).const_mul _
  have hpt : ∀ τ φ, axialRot (-φ) (couplingField W v G τ (axialRot φ y)) i
      = ∑ j : Fin 3, ∑ l : Fin 3, ∑ β ∈ S, g j l β τ φ := by
    intro τ φ
    unfold couplingField
    rw [Breakdown.Coercive.RotationInternal.axialRot_map_add, PiLp.add_apply, crossVec_axialRot, crossVec_axialRot, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hWexp, hωexp, hg, hA, hV]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    ring
  obtain ⟨t, ht⟩ : ∃ t : Fin 3 → Fin 3 → ℤ × ℤ → ℂ, t = fun j l β => (alternatingSymbol i j l : ℂ) *
      (curlOfGrad (modeGrad (ξ - β) G 0 y) j * modeVel β W 0 y l
        + modeVel β (vorticityOf W) 0 y j * modeVel (ξ - β) v 0 y l) := ⟨_, rfl⟩
  have hterm : ∀ j l β, modeMean ξ (g j l β) = (1 / 2 : ℂ) * t j l β + (1 / 2 : ℂ) * t j l (-β) := by
    intro j l β
    have e := modeMean_pair (hAi j) (hVi l) (alternatingSymbol i j l) ξ β
      (modeVel β W 0 y l) (modeVel β (vorticityOf W) 0 y j)
    have eg : g j l β = fun τ φ => alternatingSymbol i j l * (A j τ φ * (phaseFactor β τ φ * modeVel β W 0 y l).re
        + V l τ φ * (phaseFactor β τ φ * modeVel β (vorticityOf W) 0 y j).re) := by
      rw [hg]
    rw [eg, e, hAm, hAm, hVm, hVm, conj_modeVel, conj_modeVel, ht]
    simp only [sub_neg_eq_add]
    ring
  have hsum : modeMean ξ (fun τ φ => ∑ j : Fin 3, ∑ l : Fin 3, ∑ β ∈ S, g j l β τ φ)
      = ∑ j : Fin 3, ∑ l : Fin 3, ∑ β ∈ S, modeMean ξ (g j l β) := by
    refine (modeMean_sum Finset.univ ξ (fun j τ φ => ∑ l : Fin 3, ∑ β ∈ S, g j l β τ φ)
      fun j _ => integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun β _ => hgi j l β).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (modeMean_sum Finset.univ ξ (fun l τ φ => ∑ β ∈ S, g j l β τ φ)
      fun l _ => integrable_finsetSum _ fun β _ => hgi j l β).trans ?_
    exact Finset.sum_congr rfl fun l _ => modeMean_sum S ξ (fun β τ φ => g j l β τ φ) fun β _ => hgi j l β
  rw [modeVel_zero_eq, show (fun τ φ => axialRot (-φ) (couplingField W v G τ (axialRot φ y)) i)
    = fun τ φ => ∑ j : Fin 3, ∑ l : Fin 3, ∑ β ∈ S, g j l β τ φ from funext fun τ => funext fun φ => hpt τ φ,
    hsum]
  simp_rw [hterm]
  have hhalf : ∀ j l, ∑ β ∈ S, ((1 / 2 : ℂ) * t j l β + (1 / 2 : ℂ) * t j l (-β)) = ∑ β ∈ S, t j l β := by
    intro j l
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_neg_of_symmetric hS.symmetric (fun β => t j l β)]
    ring
  simp_rw [hhalf]
  rw [ht]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

private theorem integrable_apply_rot {M : ℝ × ℝ → (Space →L[ℝ] Space)} (hM : Integrable M boxMeasure) (j : Fin 3) :
    Integrable (fun q : ℝ × ℝ => M q (axialRot q.2 (unitVector j))) boxMeasure := by
  refine hM.norm.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
  · have hc : Continuous (fun r : (ℝ × ℝ) × (Space →L[ℝ] Space) => r.2 (axialRot r.1.2 (unitVector j))) := by
      unfold axialRot
      fun_prop
    exact hc.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hM.1)
  · refine ((M q).le_opNorm _).trans ?_
    rw [Coercive.norm_axialRot axialRotationHolds_proof, unitVector,
      PiLp.norm_single, norm_one, mul_one]

private theorem modeVel_zero_of_shift {v : ℝ → Space → Space} (hv : IsTimePeriodic v) {y : Space}
    (hvy : Integrable (fun q : ℝ × ℝ => v q.1 (axialRot q.2 y)) boxMeasure) (η : ℤ × ℤ) (s : ℝ × ℝ)
    (hs : modeVel η v s.1 (axialRot s.2 y) = 0) : modeVel η v 0 y = 0 := by
  have h := Bridge.modeShiftRotate v hv η 0 s.1 s.2 y
    (integrableOn_Icc_of_box (by simpa only [zero_add] using hvy))
  rw [zero_add, hs] at h
  refine rotC_eq_zero s.2 fun k => ?_
  have hk := congrFun h k
  rw [Pi.zero_apply] at hk
  exact (mul_eq_zero.1 hk.symm).resolve_left (Complex.exp_ne_zero _)

private theorem modeGrad_zero_of_shift {G : ℝ → Space → (Space →L[ℝ] Space)} (hG : IsTimePeriodic G) {y : Space}
    (hGy : Integrable (fun q : ℝ × ℝ => G q.1 (axialRot q.2 y)) boxMeasure) (η : ℤ × ℤ) (s : ℝ × ℝ)
    (hs : modeGrad η G s.1 (axialRot s.2 y) = 0) : modeGrad η G 0 y = 0 := by
  have hGy0 : Integrable (fun q : ℝ × ℝ => G (0 + q.1) (axialRot q.2 y)) boxMeasure := by
    simpa only [zero_add] using hGy
  have h := Bridge.modeShiftRotateTensor.1 G hG η 0 s.1 s.2 y
    (fun j => integrableOn_Icc_of_box (integrable_apply_rot hGy0 j))
  rw [zero_add, hs] at h
  have hrow : ∀ a b : Fin 3, ∑ c : Fin 3, ((axialRot s.2 (unitVector c) b : ℝ) : ℂ) * modeGrad η G 0 y (a, c) = 0 := by
    intro a b
    have hvec := rotC_eq_zero s.2 (c := fun a => ∑ c : Fin 3,
      ((axialRot s.2 (unitVector c) b : ℝ) : ℂ) * modeGrad η G 0 y (a, c)) (fun i => by
        have hk := congrFun h (i, b)
        rw [Pi.zero_apply] at hk
        have hk' := (mul_eq_zero.1 hk.symm).resolve_left (Complex.exp_ne_zero _)
        rw [← hk']
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        push_cast
        ring)
    exact congrFun hvec a
  funext ab
  obtain ⟨a, b⟩ := ab
  have hvec := rotC_eq_zero s.2 (c := fun c => modeGrad η G 0 y (a, c)) (fun i => hrow a i)
  exact congrFun hvec b

private theorem curlComp_gradArray (m : ℕ) (κ : ℤ × ℤ) (G : ℝ → Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) (j : Fin 3) :
    curlComp (gradArray m κ G p) j = curlOfGrad (modeGrad (labelHarmonic m κ) G 0 (planePoint p)) j := by
  simp only [curlComp, curlOfGrad, gradArray, gradAt, labelGrad, CellCert.permSign_eq_alternatingSymbol]


/-- Almost everywhere, the mode `ι` of the coupling field is a finite sum over the labels of the
profile. For a perturbation with mode class of order `m`, a profile `W` with
`IsWeakSecondDerivState` and a harmonic expansion over `S`, and the set `L` of labels with harmonic
in `S`, the mode at almost every `p` with `r > 0` is `∑_{α ∈ L} ∑_{j,l} ε_ijl (curl G_{ι-α, j} W_{α,
l} + (curl W)_{α, j} v_{ι-α, l})`. The proof applies `coupling_at_point` at `planePoint p` and drops
the harmonics `β` that belong to no label, because then the modes `ι - β` of the perturbation are
off the lattice and vanish. -/
theorem labelVel_coupling_plane {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) {m : ℕ} (hclass : Bridge.IsModeClass Γ m)
    {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {B : ℝ}
    (hW : CoerciveWeak.IsWeakSecondDerivState W HW B) {S : Finset (ℤ × ℤ)} (hS : Bridge.IsHarmonicExpansion S W HW)
    (L : Finset (ℤ × ℤ)) (hL : ∀ α, α ∈ L ↔ labelHarmonic m α ∈ S) (ι : ℤ × ℤ) :
    ∀ᵐ p : ℝ × ℝ, 0 < p.1 → ∀ i : Fin 3,
      labelVel m ι (couplingField W v G) p i = ∑ α ∈ L, ∑ j : Fin 3, ∑ l : Fin 3, (alternatingSymbol i j l : ℂ) *
        (curlComp (gradArray m (ι - α) G p) j * labelVel m α W p l
          + labelVel m α (vorticityOf W) p j * velAt m (ι - α) v l p) := by
  obtain ⟨hlv, hlG, -⟩ := _root_.Breakdown.Coercive.perturbationLocalIntegrabilityHolds_proof Γ P v G H g hv
  have hsv := ae_slice_integrable hlv
  have hsG := ae_slice_integrable hlG
  have hCS := Bridge.classSupport (Bridge.modeOffLattice Bridge.modeShiftRotate Bridge.modeShiftRotateTensor)
    Bridge.labelArithmetic
  have hinj := (Bridge.labelArithmetic m hclass.order_pos).1
  have hz : ∀ η : ℤ × ℤ, ∀ᵐ p : ℝ × ℝ, 0 < p.1 → ∀ᵐ s ∂_root_.Breakdown.CertCell.Instance.Internal.MomentUpper.sliceMeasure,
      (¬ IsLatticeHarmonic m η → modeVel η v s.1 (axialRot s.2 (planePoint p)) = 0 ∧
        modeGrad η G s.1 (axialRot s.2 (planePoint p)) = 0) := by
    intro η
    refine ae_slice_of_ae (Q := fun z => ¬ IsLatticeHarmonic m η → modeVel η v z.1 z.2 = 0 ∧
      modeGrad η G z.1 z.2 = 0) ?_
    by_cases hη : IsLatticeHarmonic m η
    · exact Filter.Eventually.of_forall fun z h => absurd hη h
    · filter_upwards [hCS Γ m P v G H g hclass hv η hη] with z hz' _ using ⟨hz'.1, hz'.2.1⟩
  have := ae_neBot.2 Breakdown.CertCell.Assembly.Internal.RowIdentity.sliceMeasure_ne_zero
  filter_upwards [hsv, hsG, ae_all_iff.2 hz] with p h1 h2 h3
  intro hp i
  have hvy : Integrable (fun q : ℝ × ℝ => v q.1 (axialRot q.2 (planePoint p))) boxMeasure := h1 hp
  have hGy : Integrable (fun q : ℝ × ℝ => G q.1 (axialRot q.2 (planePoint p))) boxMeasure := h2 hp
  have hoff : ∀ η, ¬ IsLatticeHarmonic m η →
      modeVel η v 0 (planePoint p) = 0 ∧ modeGrad η G 0 (planePoint p) = 0 := by
    intro η hη
    obtain ⟨s, hs⟩ := (h3 η hp).exists
    exact ⟨modeVel_zero_of_shift hv.periodic_velocity hvy η s (hs hη).1,
      modeGrad_zero_of_shift hv.periodic_gradient hGy η s (hs hη).2⟩
  have hpt := coupling_at_point hW hS (planePoint p) hvy hGy (labelHarmonic m ι) i
  change modeVel (labelHarmonic m ι) (couplingField W v G) 0 (planePoint p) i = _
  rw [hpt]
  have hsub : L.image (labelHarmonic m) ⊆ S := by
    intro β hβ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hβ
    exact (hL α).1 hα
  rw [← Finset.sum_subset hsub ?_, Finset.sum_image fun a _ b _ hab => hinj hab]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [labelHarmonic_sub]
    simp only [curlComp_gradArray]
    rfl
  · intro β hβS hβ
    have hnl : ¬ IsLatticeHarmonic m β := by
      rintro ⟨α, rfl⟩
      exact hβ (Finset.mem_image.2 ⟨α, (hL α).2 hβS, rfl⟩)
    have hnl' : ¬ IsLatticeHarmonic m (labelHarmonic m ι - β) := by
      rintro ⟨γ, hγ⟩
      refine hnl ⟨ι - γ, ?_⟩
      rw [← labelHarmonic_sub, hγ]
      abel
    obtain ⟨h0v, h0G⟩ := hoff _ hnl'
    simp [h0v, h0G, curlOfGrad]

end Breakdown.CertCell.Assembly.Internal.RowIdentity
