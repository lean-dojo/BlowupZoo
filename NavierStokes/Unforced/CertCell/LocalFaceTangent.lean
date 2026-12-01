/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalFieldDefs2
public import NavierStokes.Unforced.CertCell.LocalModeWeak
public import NavierStokes.Unforced.CertCell.LocalModeIntegrable
public import NavierStokes.Unforced.FracCert.SecondTraceSolenoidal
import PDE.Analysis.Scalar.Definitions

/-!
# The tangential gradient mode on a radial face, by integration by parts along the face

On a radial face of a cell, the entries `G_{a2}` of the gradient mode are derivatives of the
velocity mode along the face, and their face moments reduce to a side moment of the velocity mode
and two corner values. The main result is `Breakdown.CertCell.LocalField.localRadialTangent`: this
holds for a cell layout, a locally admissible field and every radial side except one on the axis.
`NavierStokes.Unforced.CertCell.LocalStrainFace` uses it, and
`NavierStokes.Unforced.CertCell.RowsMatchNormalRadial` uses `localModeThirdSwap` and
`localRadialStripIbp`.

## Motivation

On a radial face `r = const` of a cell the entries `G_{a2}` of the gradient mode are
derivatives of the velocity mode along the face. Their face moments must be reduced to
moments of the velocity mode and to values at the two corners of the face. The module
proves this for local fields of second order, the proposition
`LocalRadialTangentStatement`, with the symmetry of the mixed second derivative and the
integration by parts on a strip that it needs. It serves the cell calculus of the cell
layer (question `unforced`).

## The idea

The second derivative of a field of second order is symmetric, so the modes `T_{a20}` and
`T_{a02}` agree almost everywhere. The strip expression of the velocity mode,
`V/(c - o) + (r - o)/(c - o) G_{a0}`, has the weak derivative in `z` given by the strip
expression of `(G_{a2}, T_{a02})`. So for a test function `h` that vanishes at `z₁` and `z₂`
the integral of the first times `h'` plus the second times `h` is zero. For a polynomial
`t`, which does not vanish at the ends, the same integration by parts leaves the corner
values: the face moment of `(G_{a2}, T_{a20})` against `t` is `t(z₂)` times the corner value
at `z₂` minus `t(z₁)` times the corner value at `z₁` minus the side velocity value for
`t'`.

## Main results

* **all** `Breakdown.CertCell.LocalField.localRadialTangent`: the proposition
  `LocalRadialTangentStatement`: for a cell layout, a locally admissible field, a radial
  side `e` (not the side on the axis) and a polynomial `t`, the radial face moment of
  `(G_{a2}, T_{a20})` against `t` equals
  `t(z₂) cornerValue(e, 1) - t(z₁) cornerValue(e, 0) - sideVelocityValue(t')`.
* **all** `Breakdown.CertCell.LocalField.localRadialTangent_of`: the same from
  `LocalRadialStripIbpStatement`.
* **all** `Breakdown.CertCell.LocalField.localRadialStripIbp`: the proposition
  `LocalRadialStripIbpStatement`: for a local field and a radial side of a valid cell box
  (level `c`, other level `o`), the two strip expressions are integrable on the rectangle,
  and for smooth `h` with `h(z₁) = h(z₂) = 0` the integral of the first times `h'` plus
  the second times `h` is zero.
* **all** `Breakdown.CertCell.LocalField.localRadialStripIbp_of`: the same from the
  proposition `StripIbpStatement` of the library for fractional dissipation.
* **all** `Breakdown.CertCell.LocalField.localModeThirdSwap`: the proposition
  `LocalModeThirdSwapStatement`: for almost every `(r, z)` with `r > 0`,
  `modeThird m n H a 2 0 = modeThird m n H a 0 2`.

The other 15 declarations are private: the symmetry of the second derivative, integrability
of modes with an affine weight, and the integration by parts of a strip moment against a
polynomial.

## Relations

The module uses `NavierStokes.Unforced.CertCell.LocalModeWeak` (the weak identities of the
modes), `NavierStokes.Unforced.CertCell.LocalModeIntegrable` and
`NavierStokes.Unforced.FracCert.SecondTraceSolenoidal`;
`Breakdown.CellCert.CellFormula.StripIbpStatement` is defined in
`NavierStokes.Unforced.FracCell.StrainFaceRadialTangent`. `localRadialTangent` is used in
`NavierStokes.Unforced.CertCell.LocalStrainFace`; `localModeThirdSwap` and
`localRadialStripIbp` in `NavierStokes.Unforced.CertCell.RowsMatchNormalRadial`.

## What stays open

Nothing: the propositions are proved for every local field of second order.
-/

@[expose] public section

open scoped ContDiff Real
open MeasureTheory Set Filter Topology

noncomputable section

namespace Breakdown.CertCell.LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula
  CellCert.CellAnalysis.LowEntry.Internal

private theorem secondEntrySymm {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsLocalSecondOrderField v G H) :
    ∀ᵐ y ∂volume, ∀ i j : Fin 3, H y (unitVector j) (unitVector i) = H y (unitVector i) (unitVector j) := by
  have hm : ∀ i j : Fin 3, AEStronglyMeasurable (fun y => H y (unitVector i) (unitVector j)) volume :=
    fun i j => (hs.measurable_second.apply_continuousLinearMap (unitVector i)).apply_continuousLinearMap
      (unitVector j)
  have hloc : ∀ i j : Fin 3, LocallyIntegrable (fun y => H y (unitVector i) (unitVector j)) volume := by
    intro i j
    have h2 : MemLp (fun y => H y (unitVector i) (unitVector j)) 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm (hm i j)).2 (hs.second_two.mono' ((hm i j).norm.pow 2) ?_)
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (Finset.single_le_sum (f := fun k => ‖H y (unitVector i) (unitVector k)‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun a => ∑ k : Fin 3, ‖H y (unitVector a) (unitVector k)‖ ^ 2)
          (fun a _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i))
    exact h2.locallyIntegrable (by norm_num)
  have key : ∀ i j : Fin 3, ∀ φ : Space → ℝ, IsTestScalar φ →
      ∫ y, φ y • H y (unitVector j) (unitVector i) =
        ∫ y, partialOf i (partialOf j φ) y • v y := by
    intro i j φ hφ
    have e1 := hs.weak_second φ hφ i j
    have e2 := hs.weak_gradient (partialOf j φ)
      (SecondTraceSolenoidalInternal.test_dirDeriv hφ j) i
    have e3 : ∫ y, φ y • H y (unitVector j) (unitVector i) =
        -∫ y, fderiv ℝ φ y (unitVector j) • G y (unitVector i) := by
      rw [e1, neg_neg]
    rw [e3]
    exact e2.symm
  have hij : ∀ i j : Fin 3, ∀ᵐ y ∂volume,
      H y (unitVector j) (unitVector i) = H y (unitVector i) (unitVector j) := by
    intro i j
    refine ae_eq_of_integral_contDiff_smul_eq (hloc j i) (hloc i j) fun φ hφ hcφ => ?_
    rw [key i j φ ⟨hφ, hcφ⟩, key j i φ ⟨hφ, hcφ⟩, SecondTraceSolenoidalInternal.dirDeriv_comm hφ]
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  exact hij i

/-- The proposition `LocalModeThirdSwapStatement`. For a local field of second order
(`IsLocalSecondOrderField v G H`) and almost every `(r, z)` with `r > 0`,
`modeThird m n H a 2 0 = modeThird m n H a 0 2`. -/
theorem localModeThirdSwap : LocalModeThirdSwapStatement := by
  intro m v G H hs n a
  have h1 : ∀ᵐ q ∂muU, ∀ i j : Fin 3,
      H (cylArg q) (unitVector j) (unitVector i) = H (cylArg q) (unitVector i) (unitVector j) :=
    qmp.ae (secondEntrySymm hs)
  rw [muU_def] at h1
  have h2 := Measure.ae_ae_of_ae_prod h1
  rw [ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)] at h2
  filter_upwards [h2] with p hp hp1
  have hp' := hp ⟨hp1, trivial⟩
  rw [Breakdown.CellCert.CellFormula.RadialTangentInternal.third_Ioo, Breakdown.CellCert.CellFormula.RadialTangentInternal.third_Ioo]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hp'] with θ hθ
  have hθ' : ∀ i j : Fin 3, H (cylPoint p.1 θ p.2) (unitVector j) (unitVector i) =
      H (cylPoint p.1 θ p.2) (unitVector i) (unitVector j) := hθ
  simp only [frameThird]
  rw [Breakdown.CellCert.CellFormula.RadialTangentInternal.sym_all _ hθ' (frameUnit θ 0) (frameUnit θ 2)]

end Breakdown.CertCell.LocalField

namespace Breakdown.CertCell.LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula
  CellCert.CellAnalysis.LowEntry.Internal

/-- `StripIbpStatement` implies `LocalRadialStripIbpStatement`. The conclusion is for a local field
of second order and a radial side of a valid cell box that is not on the axis, with level `c` and
other level `o`. The strip expressions `modeVec m n v r z a/(c - o) + ((r - o)/(c - o)) gradMode m n
G a 0` and `gradMode m n G a 2/(c - o) + ((r - o)/(c - o)) modeThird m n H a 0 2` are integrable on
the rectangle, and for smooth `h` with `h(z₁) = h(z₂) = 0` the integral of the first times `h'` plus
the second times `h` is zero. -/
theorem localRadialStripIbp_of (hS : StripIbpStatement) : LocalRadialStripIbpStatement := by
  intro m v G H hs K hK n a c o hco
  have hr := hK.r_order
  have hz := hK.z_order
  have hstrip := localModeStripIntegrable m v G H hs n K.r₂ (-K.z₂) K.z₂
  have iV : IntegrableOn (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) K.rect :=
    (hstrip.1 a).mono_set (CellCert.CellAnalysis.rect_sub K hK)
  have iG2 : IntegrableOn (gradMode m n G a 2) K.rect := (hstrip.2 a 2).mono_set (CellCert.CellAnalysis.rect_sub K hK)
  have iG0 := Breakdown.CellCert.CellFormula.RadialTangentInternal.phi_mode K hK m n hs.measurable_gradient hs.gradient_two a 0 c o hco
  have iS : IntegrableOn (fun p : ℝ × ℝ => (((p.1 - o) / (c - o) : ℝ) : ℂ) * modeThird m n H a 0 2 p) K.rect :=
    Breakdown.CellCert.CellFormula.RadialTangentInternal.phi_mode K hK m n (hs.measurable_second.apply_continuousLinearMap axialUnit)
      (CellCert.CellAnalysis.axial_sq hs.measurable_second hs.second_two) a 0 c o hco
  have iV' : IntegrableOn (fun p : ℝ × ℝ => ((1 / (c - o) : ℝ) : ℂ) * modeVec m n v p.1 p.2 a) K.rect :=
    iV.const_mul _
  have iG2' : IntegrableOn (fun p : ℝ × ℝ => ((1 / (c - o) : ℝ) : ℂ) * gradMode m n G a 2 p) K.rect :=
    iG2.const_mul _
  refine ⟨iV'.add iG0, iG2'.add iS, fun h hh h1 h2 => ?_⟩
  have W := localModeWeakIdentity m v G H hs n a
  have e1 := hS (fun p => modeVec m n v p.1 p.2 a) (gradMode m n G a 2) (fun _ => 1 / (c - o)) K.r₁ K.r₂ K.z₁ K.z₂
    hr.1 hr.2 hz.2 contDiff_const iV' iG2' (fun ψ q1 q2 q3 => (W ψ q1 q2 q3).2.1) h hh h1 h2
  have e2 := hS (gradMode m n G a 0) (modeThird m n H a 0 2) (fun r => (r - o) / (c - o)) K.r₁ K.r₂ K.z₁ K.z₂
    hr.1 hr.2 hz.2 ((contDiff_id.sub contDiff_const).div_const _) iG0 iS (fun ψ q1 q2 q3 => (W ψ q1 q2 q3).2.2.2)
    h hh h1 h2
  have hdc : Continuous (deriv h) := hh.continuous_deriv (by simp)
  have j1 : IntegrableOn (fun p : ℝ × ℝ => (((1 / (c - o)) * deriv h p.2 : ℝ) : ℂ) * modeVec m n v p.1 p.2 a
      + (((1 / (c - o)) * h p.2 : ℝ) : ℂ) * gradMode m n G a 2 p) K.rect :=
    (Breakdown.CellCert.CellFormula.RadialTangentInternal.int_mix K (f := fun _ => 1 / (c - o)) iV' hdc).add
      (Breakdown.CellCert.CellFormula.RadialTangentInternal.int_mix K (f := fun _ => 1 / (c - o)) iG2' hh.continuous)
  have j2 : IntegrableOn (fun p : ℝ × ℝ => (((p.1 - o) / (c - o) * deriv h p.2 : ℝ) : ℂ) * gradMode m n G a 0 p
      + (((p.1 - o) / (c - o) * h p.2 : ℝ) : ℂ) * modeThird m n H a 0 2 p) K.rect :=
    (Breakdown.CellCert.CellFormula.RadialTangentInternal.int_mix K (f := fun r => (r - o) / (c - o)) iG0 hdc).add
      (Breakdown.CellCert.CellFormula.RadialTangentInternal.int_mix K (f := fun r => (r - o) / (c - o)) iS hh.continuous)
  have e : (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ) : ℂ) * modeVec m n v p.1 p.2 a
                + (((p.1 - o) / (c - o) : ℝ) : ℂ) * gradMode m n G a 0 p) * ((deriv h p.2 : ℝ) : ℂ)
              + (((1 / (c - o) : ℝ) : ℂ) * gradMode m n G a 2 p
                + (((p.1 - o) / (c - o) : ℝ) : ℂ) * modeThird m n H a 0 2 p) * ((h p.2 : ℝ) : ℂ))) =
      fun p => ((((1 / (c - o)) * deriv h p.2 : ℝ) : ℂ) * modeVec m n v p.1 p.2 a
        + (((1 / (c - o)) * h p.2 : ℝ) : ℂ) * gradMode m n G a 2 p)
        + ((((p.1 - o) / (c - o) * deriv h p.2 : ℝ) : ℂ) * gradMode m n G a 0 p
        + (((p.1 - o) / (c - o) * h p.2 : ℝ) : ℂ) * modeThird m n H a 0 2 p) := by
    funext p
    push_cast
    ring
  rw [e, integral_add j1 j2]
  have e1' : ∫ p in K.rect, ((((1 / (c - o)) * deriv h p.2 : ℝ) : ℂ) * modeVec m n v p.1 p.2 a
      + (((1 / (c - o)) * h p.2 : ℝ) : ℂ) * gradMode m n G a 2 p) = 0 := e1
  have e2' : ∫ p in K.rect, ((((p.1 - o) / (c - o) * deriv h p.2 : ℝ) : ℂ) * gradMode m n G a 0 p
      + (((p.1 - o) / (c - o) * h p.2 : ℝ) : ℂ) * modeThird m n H a 0 2 p) = 0 := e2
  rw [e1', e2', add_zero]

/-- The strip expressions of a radial side of a cell integrate by parts in `z`, for a local field of
second order. With `c` the level of the side and `o` that of the opposite side (the inner side only
if `r₁ ≠ 0`), `V/(c - o) + (r - o)/(c - o) G_{a0}` and `G_{a2}/(c - o) + (r - o)/(c - o) T_{a02}`
are integrable on the rectangle, and the integral of the first times `h'` plus the second times `h`
is zero for smooth `h` with `h(z₁) = h(z₂) = 0`. The proof is `localRadialStripIbp_of` applied to
`stripIbp_holds`. -/
theorem localRadialStripIbp : LocalRadialStripIbpStatement :=
  localRadialStripIbp_of stripIbp_holds

end Breakdown.CertCell.LocalField

namespace Breakdown.CertCell.LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula
  CellCert.CellAnalysis.LowEntry.Internal

/-- `LocalRadialStripIbpStatement` implies `LocalRadialTangentStatement`. The conclusion is for a
cell layout `L`, a locally admissible field `x`, a radial side `e` that is not on the axis and a
polynomial `t`. The radial face moment of `(L.gradModeOf n x a 2, L.secondModeOf n x a 2 0)` on the
side `e` against `t` equals `t(z₂) * L.cornerValue n x s 1 a - t(z₁) * L.cornerValue n x s 0 a -
L.sideVelocityValue n x e a (deriv t)`, with `s = CellLayout.sideRadialIndex e`. -/
theorem localRadialTangent_of (hI : LocalRadialStripIbpStatement) : LocalRadialTangentStatement := by
  intro k N c K S B L hL x hx n e a t he hax ht
  obtain ⟨q, hq⟩ := ht
  have hK := hL.box_valid
  have hf : IsLocalSecondOrderField x.1 x.2.1 x.2.2.1 := hx.1
  have hz : K.z₁ < K.z₂ := hK.z_order.2
  have hr : K.r₁ < K.r₂ := hK.r_order.2
  have hsw := Breakdown.CellCert.CellFormula.RadialTangentInternal.swap_on hK (localModeThirdSwap L.order _ _ _ hf n a)
  unfold CellLayout.cornerValue CellLayout.sideVelocityValue radialFaceMoment CellLayout.sideRadialIndex
  rw [ite_eq_left he]
  simp only [CellLayout.gradModeOf, CellLayout.secondModeOf, hL.box_eq]
  obtain he0 | he1 : e.val = 0 ∨ e.val = 1 := by omega
  · have hne := hax he0
    simp only [he0, ite_true, eq_false (show (0 : Fin 2) ≠ 1 by decide), ite_false]
    have hRr : Icc (min K.r₁ K.r₂) (max K.r₁ K.r₂) ×ˢ Icc K.z₁ K.z₂ = K.rect := by
      rw [min_eq_left hr.le, max_eq_right hr.le]; rfl
    obtain ⟨i1, i2, i3⟩ := hI L.order _ _ _ hf K hK n a K.r₁ K.r₂ (Or.inl ⟨rfl, rfl, hne⟩)
    rw [← hRr] at i1 i2 i3 hsw
    exact Breakdown.CellCert.CellFormula.RadialTangentInternal.hbase hz i1 i2 hsw i3 q t hq
  · simp only [he1, one_ne_zero, ite_false, ite_true, eq_false (show (1 : Fin 2) ≠ 0 by decide)]
    have hRr : Icc (min K.r₂ K.r₁) (max K.r₂ K.r₁) ×ˢ Icc K.z₁ K.z₂ = K.rect := by
      rw [min_eq_right hr.le, max_eq_left hr.le]; rfl
    obtain ⟨i1, i2, i3⟩ := hI L.order _ _ _ hf K hK n a K.r₂ K.r₁ (Or.inr ⟨rfl, rfl⟩)
    rw [← hRr] at i1 i2 i3 hsw
    exact Breakdown.CellCert.CellFormula.RadialTangentInternal.hbase hz i1 i2 hsw i3 q t hq

/-- The proposition `LocalRadialTangentStatement`: a radial face moment of the gradient mode reduces
to two corner values and a side moment of the velocity mode. For a cell layout `L`, a locally
admissible field `x`, a radial side `e` that is not on the axis and a polynomial `t`, the radial
face moment of `(L.gradModeOf n x a 2, L.secondModeOf n x a 2 0)` on the side `e` against `t` equals
`t(z₂) * L.cornerValue n x s 1 a - t(z₁) * L.cornerValue n x s 0 a - L.sideVelocityValue n x e a
(deriv t)`, with `s = CellLayout.sideRadialIndex e`. -/
theorem localRadialTangent : LocalRadialTangentStatement :=
  localRadialTangent_of localRadialStripIbp

end Breakdown.CertCell.LocalField
