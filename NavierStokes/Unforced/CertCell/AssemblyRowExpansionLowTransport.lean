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
public import NavierStokes.Unforced.Cert.CoerciveFrequencySeminormTransportModes
public import NavierStokes.Unforced.CertCell.ModeShiftRotate
public import NavierStokes.Unforced.CertCell.ModeShiftRotateTensor

/-!
# The modes of the transport part of a perturbation on the half plane

A perturbation carries a field `g` that stands for `(1/P) ∂_σ v + ½ v + ½ (y·∇) v` and is given only
by a weak identity. For `P > 0`,
`Breakdown.CertCell.Assembly.Internal.RowIdentity.labelVel_transport_plane` gives its modes at
almost every `(r, z)` with `r > 0`: `(i ω + ½) v_ι + ½ (r G_ι e_r + z G_ι e_z)`, where
`ω = labelTimeFreq P ι`. The proof carries the vanishing of the transport defect along an orbit to
the half plane. `Breakdown.CertCell.Assembly.Internal.RowIdentity.labelVel_right_plane` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowRight` uses the formula.

## Motivation

A perturbation carries a field `g` that stands for `(1/P) ∂_σ v + ½ v + ½ (y·∇) v`; it is
given only by a weak identity. The row identity needs the modes of `g` in time and angle at
the points of the half plane. This module proves the formula. It serves the cell calculus of
the chain from a cell system (question `unforced`): the row identity of the row moment
expansion.

## The idea

For each harmonic `ξ` the transport defect is
`(2π i ξ₁ / P + ½) v_ξ + ½ ∑_j G_ξ(·, e_j) y_j - g_ξ`. It vanishes at almost every point of
space (a result of the coercive part of the library). Under a rotation by `φ` about the axis
the defect is multiplied by a phase and rotated, so it vanishes at a point if it vanishes at
one point of the orbit. Almost every point of the half plane has such an orbit point. At the
point `(r, 0, z)` the sum over `j` is `r G_ξ(·, e_0) + z G_ξ(·, e_2)`.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.RowIdentity.labelVel_transport_plane`: for a
  perturbation with period `P > 0`, for almost every `p` with `p.1 > 0` and every component
  `a`: `labelVel m ι g p a = (i · labelTimeFreq P ι + ½) velAt m ι v a p +
  ½ (p.1 · gradAt m ι G a 0 p + p.2 · gradAt m ι G a 2 p)`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.RowIdentity.transportDefect_rotate`: for
  periodic `v`, `G`, `g` that are integrable on the orbit of `y`, the transport defect at
  `rot_φ y` is `e^{i ξ₂ φ}` times the rotation of the defect at `y`.
* **lemma**
  `Breakdown.CertCell.Assembly.Internal.RowIdentity.transportDefect_eq_zero_of_rotate`: under
  the same hypotheses, if the defect vanishes at `rot_φ y` it vanishes at `y`.

And 4 further lemmas: an identity for rotated coordinates, the slice measure as a restriction
of the volume, and integrability on a slice.

## Relations

`transportDefect` and its vanishing almost everywhere come from
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormTransportModes`; the behaviour of modes
under rotations from `NavierStokes.Unforced.CertCell.ModeShiftRotate` and
`NavierStokes.Unforced.CertCell.ModeShiftRotateTensor`; the passage to orbits from
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowOrbit`.
`Breakdown.CertCell.Assembly.Internal.RowIdentity.labelVel_right_plane` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowRight` uses the formula.

The module uses the shared lemmas `Breakdown.rotC_eq_zero` of
`NavierStokes.Unforced.Cert.CoerciveStatementLemmas`, and `Breakdown.CertCell.planePoint_coord` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

## What stays open

Nothing beyond the definition of a perturbation and `P > 0`.
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory Set

noncomputable section

namespace Breakdown.CertCell.Assembly.Internal.RowIdentity

open Breakdown Breakdown.CertCell CellCalculus CellCert CellCert.CellAnalysis
open Instance.Internal.MomentUpper Coercive.RotationInternal Coercive.FrequencySeminorm.Internal

theorem rotate_column_dot (φ : ℝ) (b : Fin 3) (y : Space) :
    ∑ j : Fin 3, axialRot φ (unitVector b) j * axialRot φ y j = y b := by
  rw [Fin.sum_univ_three, rot_coord0, rot_coord1, rot_coord2,
    rot_coord0, rot_coord1, rot_coord2]
  fin_cases b
  · simp [unitVector]
    linear_combination y 0 * Real.cos_sq_add_sin_sq φ
  · simp [unitVector]
    linear_combination y 1 * Real.cos_sq_add_sin_sq φ
  · simp [unitVector]

/-- For periodic `v`, `G`, `g` integrable on the orbit of `y`, the transport defect at
`axialRot φ y` is `e^{i ξ₂ φ}` times the rotated defect at `y`. Both defects are taken at the time
`0`, and the rotation is by the angle `φ`. -/
theorem transportDefect_rotate {P : ℝ} {ξ : ℤ × ℤ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hvp : IsTimePeriodic v) (hGp : IsTimePeriodic G) (hgp : IsTimePeriodic g) {y : Space}
    (hvi : IntegrableOn (fun q : ℝ × ℝ => v (0 + q.1) (axialRot q.2 y))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)))
    (hGi : ∀ j : Fin 3, IntegrableOn
      (fun q : ℝ × ℝ => G (0 + q.1) (axialRot q.2 y) (axialRot q.2 (unitVector j)))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)))
    (hgi : IntegrableOn (fun q : ℝ × ℝ => g (0 + q.1) (axialRot q.2 y))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)))
    (φ : ℝ) (i : Fin 3) :
    transportDefect P ξ v G g 0 (axialRot φ y) i =
      Complex.exp (((2 * Real.pi * ξ.1 * 0 + ξ.2 * φ : ℝ) : ℂ) * Complex.I) *
        ∑ a : Fin 3, ((axialRot φ (unitVector a) i : ℝ) : ℂ) * transportDefect P ξ v G g 0 y a := by
  have hV := Bridge.modeShiftRotate v hvp ξ 0 0 φ y hvi
  have hG := Bridge.modeShiftRotateTensor.1 G hGp ξ 0 0 φ y hGi
  have hg := Bridge.modeShiftRotate g hgp ξ 0 0 φ y hgi
  rw [add_zero] at hV hG hg
  have hK : ∀ b : Fin 3, ∑ j : Fin 3, ((axialRot φ (unitVector b) j : ℝ) : ℂ) * ((axialRot φ y j : ℝ) : ℂ)
      = ((y b : ℝ) : ℂ) := fun b => by exact_mod_cast rotate_column_dot φ b y
  have hmid : ∑ j : Fin 3, modeGrad ξ G 0 (axialRot φ y) (i, j) * ((axialRot φ y j : ℝ) : ℂ)
      = Complex.exp (((2 * Real.pi * ξ.1 * 0 + ξ.2 * φ : ℝ) : ℂ) * Complex.I) *
        ∑ a : Fin 3, ((axialRot φ (unitVector a) i : ℝ) : ℂ) *
          ∑ b : Fin 3, modeGrad ξ G 0 y (a, b) * ((y b : ℝ) : ℂ) := by
    rw [hG]
    simp only [← hK]
    simp only [Fin.sum_univ_three, Complex.ofReal_mul]
    ring
  simp only [transportDefect]
  rw [hmid]
  simp only [hV, hg, Fin.sum_univ_three]
  ring

/-- For periodic `v`, `G`, `g` that are integrable on the orbit of `y`, if the transport defect at
the time `0` vanishes at `axialRot φ y`, then it vanishes at `y`. -/
theorem transportDefect_eq_zero_of_rotate {P : ℝ} {ξ : ℤ × ℤ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hvp : IsTimePeriodic v) (hGp : IsTimePeriodic G) (hgp : IsTimePeriodic g) {y : Space}
    (hvi : IntegrableOn (fun q : ℝ × ℝ => v (0 + q.1) (axialRot q.2 y))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)))
    (hGi : ∀ j : Fin 3, IntegrableOn
      (fun q : ℝ × ℝ => G (0 + q.1) (axialRot q.2 y) (axialRot q.2 (unitVector j)))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)))
    (hgi : IntegrableOn (fun q : ℝ × ℝ => g (0 + q.1) (axialRot q.2 y))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)))
    (φ : ℝ) (h : transportDefect P ξ v G g 0 (axialRot φ y) = 0) :
    transportDefect P ξ v G g 0 y = 0 := by
  refine rotC_eq_zero φ fun i => ?_
  have e := transportDefect_rotate (P := P) (ξ := ξ) hvp hGp hgp hvi hGi hgi φ i
  rw [h, Pi.zero_apply] at e
  exact (mul_eq_zero.1 e.symm).resolve_left (Complex.exp_ne_zero _)

theorem integrableOn_of_slice {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (h : Integrable f sliceMeasure) : IntegrableOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
  have h2 : IntegrableOn f (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (2 * Real.pi)) := by
    rw [IntegrableOn, ← Breakdown.CertCell.Assembly.Internal.RowIdentity.sliceMeasure_eq]
    exact h
  refine h2.congr_set_ae ?_
  rw [Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc.symm Ioc_ae_eq_Icc.symm

theorem column_of_slice {G : ℝ → Space → (Space →L[ℝ] Space)} {y : Space}
    (h : Integrable (fun s : ℝ × ℝ => G s.1 (axialRot s.2 y)) sliceMeasure) (j : Fin 3) :
    Integrable (fun s : ℝ × ℝ => G s.1 (axialRot s.2 y) (axialRot s.2 (unitVector j))) sliceMeasure := by
  have hc : Continuous (fun x : (ℝ × ℝ) × (Space →L[ℝ] Space) => x.2 (axialRot x.1.2 (unitVector j))) := by
    refine continuous_snd.clm_apply ?_
    unfold axialRot
    fun_prop
  have hm : AEStronglyMeasurable
      (fun s : ℝ × ℝ => G s.1 (axialRot s.2 y) (axialRot s.2 (unitVector j))) sliceMeasure :=
    hc.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk h.aestronglyMeasurable)
  refine Integrable.mono' h.norm hm (Filter.Eventually.of_forall fun s => ?_)
  calc ‖G s.1 (axialRot s.2 y) (axialRot s.2 (unitVector j))‖
      ≤ ‖G s.1 (axialRot s.2 y)‖ * ‖axialRot s.2 (unitVector j)‖ := (G _ _).le_opNorm _
    _ = ‖G s.1 (axialRot s.2 y)‖ := by
      rw [rot_norm]
      simp [unitVector]

/-- For a perturbation `(v, G, H, g)` with period `P > 0`, the modes of the transport part `g` on
the half plane are given by those of `v` and `G`. For almost every `p` with `p.1 > 0` and every
component `a`, `labelVel m ι g p a = (i · labelTimeFreq P ι + ½) velAt m ι v a p + ½ (p.1 · gradAt m
ι G a 0 p + p.2 · gradAt m ι G a 2 p)`. -/
theorem labelVel_transport_plane {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) (hP : 0 < P) (m : ℕ) (ι : ℤ × ℤ) :
    ∀ᵐ p : ℝ × ℝ, 0 < p.1 → ∀ a : Fin 3,
      labelVel m ι g p a = ((labelTimeFreq P ι : ℂ) * Complex.I + 1 / 2) * velAt m ι v a p
        + (1 / 2 : ℂ) * ((p.1 : ℂ) * gradAt m ι G a 0 p + (p.2 : ℂ) * gradAt m ι G a 2 p) := by
  obtain ⟨hvl, hGl, -⟩ := Coercive.perturbationLocalIntegrabilityHolds_proof Γ P v G H g hv
  have hgl := derivative_locallyIntegrable hv
  have h0 := ae_transportDefect hv hP (labelHarmonic m ι) 0
  have hcov : ∀ᵐ p : ℝ × ℝ, 0 < p.1 → ∀ φ : ℝ,
      transportDefect P (labelHarmonic m ι) v G g 0 (axialRot φ (planePoint p)) = 0 →
        transportDefect P (labelHarmonic m ι) v G g 0 (planePoint p) = 0 := by
    filter_upwards [ae_slice_integrable hvl, ae_slice_integrable hGl, ae_slice_integrable hgl]
      with p hpv hpG hpg hp φ hE
    refine transportDefect_eq_zero_of_rotate hv.periodic_velocity hv.periodic_gradient
      hv.periodic_derivative ?_ (fun j => ?_) ?_ φ hE
    · simpa only [zero_add] using integrableOn_of_slice (hpv hp)
    · simpa only [zero_add] using integrableOn_of_slice (column_of_slice (hpG hp) j)
    · simpa only [zero_add] using integrableOn_of_slice (hpg hp)
  filter_upwards [ae_plane_of_ae_space h0 hcov] with p hp hp1 a
  have h := congrFun (hp hp1) a
  obtain ⟨c0, c1, c2⟩ := planePoint_coord p
  simp only [transportDefect, Pi.zero_apply, Fin.sum_univ_three, c0, c1, c2, Complex.ofReal_zero,
    mul_zero, add_zero] at h
  simp only [labelVel, velAt, gradAt, labelGrad, labelTimeFreq]
  simp only [labelHarmonic] at h ⊢
  push_cast at h ⊢
  linear_combination -h

end Breakdown.CertCell.Assembly.Internal.RowIdentity
