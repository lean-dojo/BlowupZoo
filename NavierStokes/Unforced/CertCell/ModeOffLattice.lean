/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements
public import NavierStokes.Unforced.Cert.CoerciveModeRotation
public import NavierStokes.Unforced.Cert.CoerciveModeDerivative
public import NavierStokes.Unforced.Cert.CoerciveGain
public import NavierStokes.Unforced.Cert.CoerciveRotation
public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof

/-!
# Modes whose index is not fixed by a symmetry of the perturbation vanish

If a perturbation is invariant under a rotation by `α` about the axis combined with a time shift
`s`, its modes of index `ξ` vanish whenever `e^{i(ξ₂ α + 2π ξ₁ s)} ≠ 1`.
`Breakdown.CertCell.Bridge.modeOffLattice` proves this, the proposition `ModeOffLatticeHolds`, for
the modes of `v`, `G` and `H` at almost every point of space-time, given `ModeShiftRotateHolds` and
`ModeShiftRotateTensorHolds`. `Breakdown.CertCell.modeDensityBridge_closed` passes it to
`Breakdown.CertCell.Bridge.classSupport`, so that only the modes on the lattice of the symmetry
class remain.

## Motivation

A perturbation of the symmetry class is invariant under a rotation about the axis combined
with a time shift. Then only the modes on a sublattice of indices can be different from
zero, and the sums over all indices reduce to sums over labels. This module proves the
vanishing of the other modes. It serves the passage from space-time integrals to forms on
the half plane in the cell layer (question `unforced`).

## The idea

Suppose `v (σ + s, R_α y) = R_α (v (σ, y))` almost everywhere. By the shift and rotation rule
the mode `ξ` of `v` at `(σ + s, R_α y)` is the phase `e^{i(2π ξ₁ s + ξ₂ α)}` times the rotated
mode at `(σ, y)`. By the invariance it is also the rotated mode itself. If the phase is not
`1`, the rotated mode vanishes, hence the mode. The real and imaginary parts of the mode of
`G` are the weak gradient of the real and imaginary parts of the mode of `v`, and the same
holds one order higher. A weak gradient of a function that vanishes almost everywhere
vanishes almost everywhere. So the modes of `G` and `H` vanish too.

## Main results

* **all** `Breakdown.CertCell.Bridge.modeOffLattice`: the proposition `ModeOffLatticeHolds`,
  under the hypotheses `ModeShiftRotateHolds` and `ModeShiftRotateTensorHolds`. For a
  perturbation with `v (σ + s, R_α y) = R_α (v (σ, y))` almost everywhere and an index `ξ`
  with `e^{i(ξ₂ α + 2π ξ₁ s)} ≠ 1`, the modes `ξ` of `v`, `G` and `H` vanish at almost every
  point of space-time.

The nine other declarations are private: the vanishing of a vector whose rotation vanishes,
the vanishing of the weak gradient of a null function, the mode of the shifted and rotated
field, and the vanishing of the velocity mode.

## Relations

The statement is defined in `NavierStokes.Unforced.CertCell.BridgeStatements`. The proof uses
`Breakdown.Coercive.modeDerivativeHolds_of` of the folder `Cert` for the modes of weak
derivatives and the shift and rotation rule of `NavierStokes.Unforced.CertCell.ModeShiftRotate`.
The second hypothesis is not referred to in the proof. The result is used in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`, where it is passed to
`Breakdown.CertCell.Bridge.classSupport` to obtain
`Breakdown.CertCell.Bridge.ClassSupportHolds`, and in
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpand` and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowCoupling`.

## What stays open

Nothing: the statement is proved for every perturbation with the stated invariance. The two
hypotheses are statements about modes that
`NavierStokes.Unforced.CertCell.ModeShiftRotate` and
`NavierStokes.Unforced.CertCell.ModeShiftRotateTensor` prove.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

namespace Internal.OffLattice

open Coercive Coercive.ModeDerivative.Internal

private theorem reVec_zero : reVec (0 : Fin 3 → ℂ) = 0 := by
  simp [reVec]

private theorem imVec_zero : imVec (0 : Fin 3 → ℂ) = 0 := by
  simp [imVec]

private theorem rot_comm (hRot : Coercive.AxialRotationHolds) (a b : ℝ) (y : Space) :
    axialRot a (axialRot b y) = axialRot b (axialRot a y) := by
  rw [← hRot.2.1, ← hRot.2.1, add_comm]

private theorem orbit_integrableOn {v : ℝ → Space → Space} {z : ℝ × Space}
    (hz : Integrable (fun p : ℝ × ℝ => v (z.1 + p.1) (axialRot p.2 z.2)) angleMeasure) :
    IntegrableOn (fun p : ℝ × ℝ => v (z.1 + p.1) (axialRot p.2 z.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  have e : angleMeasure = (volume : Measure (ℝ × ℝ)).restrict
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_restrict _ _
  have h2 : IntegrableOn (fun p : ℝ × ℝ => v (z.1 + p.1) (axialRot p.2 z.2))
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
    rw [IntegrableOn, ← e]
    exact hz
  refine h2.congr_set_ae ?_
  rw [Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc.symm Ioc_ae_eq_Icc.symm

private theorem shifted_mode (hRot : Coercive.AxialRotationHolds) {v : ℝ → Space → Space} (ξ : ℤ × ℤ)
    (α s : ℝ) {z : ℝ × Space}
    (hz : Integrable (fun p : ℝ × ℝ => v (z.1 + p.1) (axialRot p.2 z.2)) angleMeasure)
    (ht : ∀ᵐ p ∂angleMeasure,
      v (z.1 + p.1 + s) (axialRot α (axialRot p.2 z.2)) = axialRot α (v (z.1 + p.1) (axialRot p.2 z.2)))
    (i : Fin 3) :
    modeVel ξ v (z.1 + s) (axialRot α z.2) i =
      ∑ j : Fin 3, ((axialRot α (unitVector j) i : ℝ) : ℂ) * modeVel ξ v z.1 z.2 j := by
  set E := Coercive.Internal.ModeRotation.expFactor ξ
  set a : Fin 3 → ℝ → ℝ → ℝ := fun j τ φ => axialRot (-φ) (v (z.1 + τ) (axialRot φ z.2)) j
  set r : Fin 3 → ℝ := fun j => axialRot α (unitVector j) i
  have hint : ∀ j, Integrable (fun p : ℝ × ℝ => E p.1 p.2 * ((a j p.1 p.2 : ℝ) : ℂ)) angleMeasure := by
    intro j
    have ha := Coercive.Internal.ModeRotation.integrable_velComponent hRot hz j
    refine ha.norm.mono' ((Coercive.Internal.ModeRotation.continuous_expFactor ξ).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable ha.1)) ?_
    refine Filter.Eventually.of_forall fun p => ?_
    simp only [E, norm_mul, Coercive.Internal.ModeRotation.norm_expFactor, one_mul, Complex.norm_real]
    exact le_rfl
  have hsum : Integrable (fun p : ℝ × ℝ => E p.1 p.2 * ((∑ j, r j * a j p.1 p.2 : ℝ) : ℂ))
      angleMeasure := by
    have hf : (fun p : ℝ × ℝ => E p.1 p.2 * ((∑ j, r j * a j p.1 p.2 : ℝ) : ℂ)) =
        fun p => ∑ j, (r j : ℂ) * (E p.1 p.2 * ((a j p.1 p.2 : ℝ) : ℂ)) := by
      funext p
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hf]
    exact integrable_finsetSum _ fun j _ => (hint j).const_mul _
  have hae : (fun p : ℝ × ℝ => E p.1 p.2 *
        ((axialRot (-p.2) (v (z.1 + s + p.1) (axialRot p.2 (axialRot α z.2))) i : ℝ) : ℂ)) =ᵐ[angleMeasure]
      fun p => E p.1 p.2 * ((∑ j, r j * a j p.1 p.2 : ℝ) : ℂ) := by
    filter_upwards [ht] with p hp
    congr 2
    rw [show z.1 + s + p.1 = z.1 + p.1 + s by ring, rot_comm hRot p.2 α, hp, rot_comm hRot (-p.2) α]
    exact axialRot_apply α _ i
  have hF1 : Integrable (fun p : ℝ × ℝ => E p.1 p.2 *
      ((axialRot (-p.2) (v (z.1 + s + p.1) (axialRot p.2 (axialRot α z.2))) i : ℝ) : ℂ)) angleMeasure :=
    hsum.congr hae.symm
  have hL := iterated_intervalIntegral_eq (F := fun τ φ => E τ φ *
      ((axialRot (-φ) (v (z.1 + s + τ) (axialRot φ (axialRot α z.2))) i : ℝ) : ℂ)) hF1
  have hR := iterated_intervalIntegral_eq (F := fun τ φ => E τ φ * ((∑ j, r j * a j τ φ : ℝ) : ℂ)) hsum
  have hS := Coercive.Internal.ModeRotation.modeAverage_sum ξ r a
    (fun j => Coercive.Internal.ModeRotation.integrable_velComponent hRot hz j)
  calc modeVel ξ v (z.1 + s) (axialRot α z.2) i
      = (1 / (2 * Real.pi) : ℂ) * ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          E τ φ * ((axialRot (-φ) (v (z.1 + s + τ) (axialRot φ (axialRot α z.2))) i : ℝ) : ℂ) := rfl
    _ = (1 / (2 * Real.pi) : ℂ) * ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          E τ φ * ((∑ j, r j * a j τ φ : ℝ) : ℂ) := by
        rw [hL, hR, integral_congr_ae hae]
    _ = (1 / (2 * Real.pi) : ℂ) * ∑ j, (r j : ℂ) * ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          E τ φ * ((a j τ φ : ℝ) : ℂ) := by
        rw [hS]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        show _ = (r j : ℂ) * ((1 / (2 * Real.pi) : ℂ) * ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          E τ φ * ((a j τ φ : ℝ) : ℂ))
        ring

private theorem velocity_zero (hS : ModeShiftRotateHolds) {Γ : Set Symmetry} {P : ℝ}
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hv : IsPerturbation Γ P v G H g) (α s : ℝ)
    (hinv : ∀ᵐ z : ℝ × Space, v (z.1 + s) (axialRot α z.2) = axialRot α (v z.1 z.2)) (ξ : ℤ × ℤ)
    (hξ : Complex.exp (((ξ.2 * α + 2 * Real.pi * ξ.1 * s : ℝ) : ℂ) * Complex.I) ≠ 1) :
    ∀ᵐ z : ℝ × Space, modeVel ξ v z.1 z.2 = 0 := by
  have hRot := Coercive.axialRotationHolds_proof
  obtain ⟨hvl, -, -⟩ := Coercive.perturbationLocalIntegrabilityHolds_proof Γ P v G H g hv
  have hI := ae_integrable_shiftRot hRot hv.measurable_velocity hvl
  have hT : ∀ᵐ z : ℝ × Space, ∀ᵐ p ∂angleMeasure,
      v (z.1 + p.1 + s) (axialRot α (axialRot p.2 z.2)) = axialRot α (v (z.1 + p.1) (axialRot p.2 z.2)) :=
    Measure.ae_ae_of_ae_prod ((quasiMeasurePreserving_shiftRot hRot).ae hinv)
  filter_upwards [hI, hT] with z hz ht
  have e1 := hS v hv.periodic_velocity ξ z.1 s α z.2 (orbit_integrableOn hz)
  have hph : (2 * Real.pi * ξ.1 * s + ξ.2 * α : ℝ) = ξ.2 * α + 2 * Real.pi * ξ.1 * s := by ring
  rw [hph] at e1
  refine rotC_eq_zero α fun i => ?_
  have e2 := congrFun e1 i
  rw [shifted_mode hRot ξ α s hz ht i] at e2
  have e3 : (Complex.exp (((ξ.2 * α + 2 * Real.pi * ξ.1 * s : ℝ) : ℂ) * Complex.I) - 1) *
      ∑ j : Fin 3, ((axialRot α (unitVector j) i : ℝ) : ℂ) * modeVel ξ v z.1 z.2 j = 0 := by
    linear_combination -e2
  rcases mul_eq_zero.1 e3 with h | h
  · exact absurd (sub_eq_zero.1 h) hξ
  · exact h

end Internal.OffLattice

open Internal.OffLattice Coercive.ModeDerivative.Internal in
/-- `ModeShiftRotateHolds` and `ModeShiftRotateTensorHolds` imply `ModeOffLatticeHolds`. The
conclusion: for a perturbation with `v (σ + s, axialRot α y) = axialRot α (v (σ, y))` almost
everywhere and an index `ξ` with `e^{i(ξ₂ α + 2π ξ₁ s)} ≠ 1`, the modes `ξ` of `v`, `G` and `H`
vanish at almost every point of space-time. The proof does not use the second hypothesis. -/
theorem modeOffLattice (hS : ModeShiftRotateHolds) (_hT : ModeShiftRotateTensorHolds) :
    ModeOffLatticeHolds := by
  intro Γ P v G H g hv α s hinv ξ hξ
  have hRot := Coercive.axialRotationHolds_proof
  obtain ⟨hD1, hD2, -⟩ := Coercive.modeDerivativeHolds_of hRot Coercive.perturbationLocalIntegrabilityHolds_proof
    Γ P v G H g hv ξ
  have hV := velocity_zero hS hv α s hinv ξ hξ
  have hV' : ∀ᵐ σ, ∀ᵐ y, modeVel ξ v σ y = 0 := by
    rw [Measure.volume_eq_prod] at hV
    exact Measure.ae_ae_of_ae_prod hV
  have hG' : ∀ᵐ σ, ∀ᵐ y, modeGrad ξ G σ y = 0 := by
    filter_upwards [hV', hD1] with σ h0 h1
    have hr := weak_zero h1.1 (by filter_upwards [h0] with y hy; rw [hy, reVec_zero])
    have hi := weak_zero h1.2 (by filter_upwards [h0] with y hy; rw [hy, imVec_zero])
    filter_upwards [hr, hi] with y a b
    exact Coercive.entries_zero a b
  have hH' : ∀ᵐ σ, ∀ᵐ y, modeSecondDeriv ξ H σ y = 0 := by
    filter_upwards [hG', hD2] with σ h0 h2
    have hl : ∀ l : Fin 3, ∀ᵐ y, (fun ij : Fin 3 × Fin 3 => modeSecondDeriv ξ H σ y (ij.1, ij.2, l)) = 0 := by
      intro l
      have hcol : ∀ᵐ y, (fun i => modeGrad ξ G σ y (i, l)) = 0 := by
        filter_upwards [h0] with y hy
        funext i
        rw [hy]
        rfl
      have hr := weak_zero (h2 l).1 (by filter_upwards [hcol] with y hy; rw [hy, reVec_zero])
      have hi := weak_zero (h2 l).2 (by filter_upwards [hcol] with y hy; rw [hy, imVec_zero])
      filter_upwards [hr, hi] with y a b
      exact Coercive.entries_zero a b
    filter_upwards [ae_all_iff.2 hl] with y hy
    funext ijl
    exact congrFun (hy ijl.2.2) (ijl.1, ijl.2.1)
  have hG : ∀ᵐ z : ℝ × Space, modeGrad ξ G z.1 z.2 = 0 := by
    have h := ae_zero_of_ae_ae (Coercive.GainInternal.modeGrad_aesm hRot ξ G hv.measurable_gradient).norm
      (by filter_upwards [hG'] with σ hσ; filter_upwards [hσ] with y hy; rw [hy, norm_zero])
    filter_upwards [h] with z hz
    exact norm_eq_zero.1 hz
  have hH : ∀ᵐ z : ℝ × Space, modeSecondDeriv ξ H z.1 z.2 = 0 := by
    have h := ae_zero_of_ae_ae (Coercive.GainInternal.modeSecondDeriv_aesm hRot ξ H hv.measurable_secondDeriv).norm
      (by filter_upwards [hH'] with σ hσ; filter_upwards [hσ] with y hy; rw [hy, norm_zero])
    filter_upwards [h] with z hz
    exact norm_eq_zero.1 hz
  filter_upwards [hV, hG, hH] with z a b c
  exact ⟨a, b, c⟩

end Bridge

end CertCell

end Breakdown
