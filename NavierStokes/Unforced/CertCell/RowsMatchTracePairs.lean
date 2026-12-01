/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowsMatchKeyData
public import NavierStokes.Unforced.CertCell.GaugePlaneFlipFacts
public import NavierStokes.Unforced.CertCell.LocalModeWeak
public import NavierStokes.Unforced.CertCell.LocalModeIntegrable
public import NavierStokes.Unforced.CertCell.LocalRadialTrace
public import NavierStokes.Unforced.CertCell.LocalHeightWeak
public import NavierStokes.Unforced.FracCell.MeshGaugeLinearPotential
public import NavierStokes.Unforced.FracCell.SegmentModesHeight
public import NavierStokes.Unforced.FracCell.SegmentModesPressure
public import NavierStokes.Unforced.FracCell.MeshDataAffineModes
public import NavierStokes.Unforced.FracCell.CylModeWeak
import PDE.Analysis.MeasureTheory.Integrability
import PDE.Analysis.MeasureTheory.Integral

/-!
# The modes of a local field of second order form weak pairs in `r` and in `z`

The independence of a trace from the strip holds for a pair `(F, dF)` in which `dF` is a weak
derivative of `F` with suitable integrability. For a local field of second order,
`Breakdown.CertCell.Assembly.Internal.TraceLocal.vel_radial` shows that the velocity mode of a
component `a` with `gradMode m n G a 0` is such a pair in `r`, `IsRadialWeakPair`. The same is shown
in `z`, for the gradient modes, for the mixed second derivative at a corner and for the modes of a
pressure potential. `Breakdown.CertCell.Assembly.Internal.TraceLocal.trace_local` in
`NavierStokes.Unforced.CertCell.RowsMatchTrace` uses these results.

## Motivation

The independence of a trace from the strip used to compute it holds for a pair `(F, dF)` in
which `dF` is a weak derivative of `F` with suitable integrability. This module shows that
the angular modes of a local field of second order, of its gradient and of a pressure
potential are such pairs. It serves the trace independence in the proof that the rows match
the fields, in the cell layer (question `unforced`).

## The idea

`IsRadialWeakPair F dF` asks that `F` and `r · dF` are integrable on every rectangle
`[0, R] × [-Z, Z]`, that `dF` is integrable away from the axis, and that
`∫ ∂ᵣψ · F = -∫ ψ · dF` for smooth `ψ` with compact support in `r > 0`. `IsHeightWeakPair`
is the analogue in `z` with a weight, and `IsMixedWeakQuad` the one for a function with its
two first derivatives and the mixed second derivative. For a local field of second order
the integrability is that of its modes on strips, and the weak identities are those of the
modes: the mode of the `r`-derivative of a component in the cylindrical frame is the
`r`-derivative of the mode. Away from the axis the weight `r` can be removed. For a gradient
field `Q` the modes of its potential, shifted by a constant, pair with the modes of the
radial and axial components of `Q`.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.TraceLocal.vel_radial`,
  `Breakdown.CertCell.Assembly.Internal.TraceLocal.vel_height`: for a local field of second
  order `(v, G, H)`, the velocity mode of a component `a` with `gradMode m n G a 0` is a
  radial weak pair, and with `gradMode m n G a 2` a height weak pair of weight one.
* **all** `Breakdown.CertCell.Assembly.Internal.TraceLocal.grad_radial`,
  `Breakdown.CertCell.Assembly.Internal.TraceLocal.grad_height`: `gradMode m n G a 0` with
  `modeThird m n H a 0 0` is a radial weak pair, and `gradMode m n G a 2` with
  `modeThird m n H a 2 2` a height weak pair of weight `r`.
* **all** `Breakdown.CertCell.Assembly.Internal.TraceLocal.corner_quad`: the velocity mode
  with `gradMode m n G a 0`, `gradMode m n G a 2` and `modeThird m n H a 0 2` is a mixed weak
  quadruple.
* **all** `Breakdown.CertCell.Assembly.Internal.TraceLocal.pres_radial`,
  `Breakdown.CertCell.Assembly.Internal.TraceLocal.pres_height`: for a gradient field `Q` and
  a real `e`, the mode of `potentialOf Q - e` with the mode of the radial component of `Q`
  is a radial weak pair, and with the mode of the axial component a height weak pair of
  weight `r`.

The other 5 public declarations are steps: integrability of the modes on rectangles
(`modes_rect`), multiplying by and removing the weight `r`, and local integrability of a
gradient field and of its shifted potential.

## Relations

The module uses the weak identities and the integrability of modes from
`NavierStokes.Unforced.CertCell.LocalModeWeak`,
`NavierStokes.Unforced.CertCell.LocalModeIntegrable`,
`NavierStokes.Unforced.CertCell.LocalRadialTrace` and
`NavierStokes.Unforced.CertCell.LocalHeightWeak`, and the modes of a potential from the
fractional cell folder. Its results are used by
`Breakdown.CertCell.Assembly.Internal.TraceLocal.trace_local` in
`NavierStokes.Unforced.CertCell.RowsMatchTrace`.

## What stays open

Nothing: the statements are proved for every local field of second order and every gradient
field.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace Breakdown.CertCell.Assembly.Internal.TraceLocal

open Breakdown.SteadyCert Breakdown.CellCert Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open Breakdown.CertCell.LocalField
open Breakdown.FracInternal.MeshDataAffineModes Breakdown.CellCert.CellAnalysis.LowEntry.Internal
open Breakdown.FracInternal.SegmentHeight Breakdown.FracInternal.SegmentRefl

variable {v : Space → Space} {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}

theorem modes_rect (hs : IsLocalSecondOrderField v G H) (m : ℕ) (n : ℤ) (r₁ r₂ z₁ z₂ : ℝ) :
    (∀ a : Fin 3, IntegrableOn (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) (Icc r₁ r₂ ×ˢ Icc z₁ z₂)) ∧
    (∀ a b : Fin 3, IntegrableOn (gradMode m n G a b) (Icc r₁ r₂ ×ˢ Icc z₁ z₂)) ∧
    (∀ a b c : Fin 3, IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * modeThird m n H a b c p)
      (Icc r₁ r₂ ×ˢ Icc z₁ z₂)) := by
  refine ⟨fun a => ?_, fun a b => ?_, fun a b c => ?_⟩
  · obtain ⟨C, hC⟩ := velKernel_pi m n a
    refine int_rect (C := C) (fun p => ?_) (fun R => ?_) r₁ r₂ z₁ z₂
    · exact mode_refl _ C hC (velKernel_per m n a) v p.1 p.2
    · exact (localModeStripIntegrable m v G H hs n R (-R) R).1 a
  · obtain ⟨C, hC⟩ := gradKernel_pi m n a b
    refine int_rect (C := C) (fun p => ?_) (fun R => ?_) r₁ r₂ z₁ z₂
    · exact mode_refl _ C hC (gradKernel_per m n a b) G p.1 p.2
    · exact (localModeStripIntegrable m v G H hs n R (-R) R).2 a b
  · obtain ⟨C, hC⟩ := thirdKernel_pi m n a b c
    refine int_rect (C := -C) (fun p => ?_) (fun R => ?_) r₁ r₂ z₁ z₂
    · show ((-p.1 : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          thirdKernel m n a b c θ (H (cylPoint (-p.1) θ p.2))) =
        -C * ((p.1 : ℂ) * ((1 / (2 * Real.pi) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          thirdKernel m n a b c θ (H (cylPoint p.1 θ p.2))))
      rw [mode_refl _ C hC (thirdKernel_per m n a b c) H p.1 p.2]
      push_cast
      ring
    · exact weighted_strip (loc_H hs.measurable_second hs.second_two) _ (thirdKernel_cont m n a b c)
        (thirdKernel_bound m n a b c) (thirdKernel_per m n a b c) R

theorem off_of_weighted {F : ℝ × ℝ → ℂ} {δ R Z : ℝ} (hδ : 0 < δ)
    (h : IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * F p) (Icc δ R ×ˢ Icc (-Z) Z)) :
    IntegrableOn F (Icc δ R ×ˢ Icc (-Z) Z) :=
  Breakdown.FracInternal.SegmentModes.off_axis_int (measurableSet_Icc.prod measurableSet_Icc) hδ
    (fun p hp => by rw [abs_of_pos (hδ.trans_le hp.1.1)]; exact hp.1.1) h

theorem vel_radial (hs : IsLocalSecondOrderField v G H) (m : ℕ) (n : ℤ) (a : Fin 3) :
    IsRadialWeakPair (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) (gradMode m n G a 0) :=
  ⟨fun R Z => ⟨(modes_rect hs m n 0 R (-Z) Z).1 a,
      integrableOn_fst_mul_of_isCompact (isCompact_Icc.prod isCompact_Icc) ((modes_rect hs m n 0 R (-Z) Z).2.1 a 0)⟩,
    fun δ R Z _ => (modes_rect hs m n δ R (-Z) Z).2.1 a 0,
    fun ψ hψ hc hpos => (localModeWeakIdentity m v G H hs n a ψ hψ hc hpos).1⟩

theorem vel_height (hs : IsLocalSecondOrderField v G H) (m : ℕ) (n : ℤ) (a : Fin 3) :
    IsHeightWeakPair (fun _ => 1) (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) (gradMode m n G a 2) := by
  have hrect := fun R Z : ℝ => modes_rect hs m n (-R) R (-Z) Z
  have hF : ∀ p : ℝ × ℝ, modeVec m n v (-p.1) p.2 a = (halfTurn m n * (unitSign a : ℂ)) * modeVec m n v p.1 p.2 a :=
    fun p => vel_refl m n v a p
  have hdF : ∀ p : ℝ × ℝ, gradMode m n G a 2 (-p.1, p.2) = (halfTurn m n * (unitSign a : ℂ)) * gradMode m n G a 2 p :=
    fun p => grad_refl2 m n G a p
  have hoff : ∀ δ R Z : ℝ, 0 < δ →
      IntegrableOn (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) {p : ℝ × ℝ | δ ≤ |p.1| ∧ |p.1| ≤ R ∧ |p.2| ≤ Z} ∧
      IntegrableOn (gradMode m n G a 2) {p : ℝ × ℝ | δ ≤ |p.1| ∧ |p.1| ≤ R ∧ |p.2| ≤ Z} :=
    fun δ R Z _ => ⟨((hrect R Z).1 a).mono_set (box_sub δ R Z), ((hrect R Z).2.1 a 2).mono_set (box_sub δ R Z)⟩
  refine ⟨fun R Z => ⟨?_, ?_⟩, hoff, height_ident_refl (mul_ne_zero (halfTurn_ne _ _) (sign_ne a)) hF hdF hoff
    (fun ψ hψ hc hpos => (localModeWeakIdentity m v G H hs n a ψ hψ hc hpos).2.1)⟩
  · simpa using (hrect R Z).1 a
  · simpa using (hrect R Z).2.1 a 2

theorem grad_radial (hs : IsLocalSecondOrderField v G H) (m : ℕ) (n : ℤ) (a : Fin 3) :
    IsRadialWeakPair (gradMode m n G a 0) (modeThird m n H a 0 0) :=
  ⟨fun R Z => ⟨(modes_rect hs m n 0 R (-Z) Z).2.1 a 0, (modes_rect hs m n 0 R (-Z) Z).2.2 a 0 0⟩,
    fun δ R Z hδ => off_of_weighted hδ ((modes_rect hs m n δ R (-Z) Z).2.2 a 0 0),
    fun ψ hψ hc hpos => Breakdown.CertCell.LocalField.Internal.localRadialWeakMode (m := m) hs a 0 n ψ hψ hc hpos⟩

theorem grad_height (hs : IsLocalSecondOrderField v G H) (m : ℕ) (n : ℤ) (a : Fin 3) :
    IsHeightWeakPair (fun r => r) (gradMode m n G a 2) (modeThird m n H a 2 2) := by
  have hrect := fun R Z : ℝ => modes_rect hs m n (-R) R (-Z) Z
  have hF : ∀ p : ℝ × ℝ, gradMode m n G a 2 (-p.1, p.2) = (halfTurn m n * (unitSign a : ℂ)) * gradMode m n G a 2 p :=
    fun p => grad_refl2 m n G a p
  have hdF : ∀ p : ℝ × ℝ, modeThird m n H a 2 2 (-p.1, p.2) =
      (halfTurn m n * (unitSign a : ℂ)) * modeThird m n H a 2 2 p :=
    fun p => third_refl22 m n H a p
  have hoff : ∀ δ R Z : ℝ, 0 < δ →
      IntegrableOn (gradMode m n G a 2) {p : ℝ × ℝ | δ ≤ |p.1| ∧ |p.1| ≤ R ∧ |p.2| ≤ Z} ∧
      IntegrableOn (modeThird m n H a 2 2) {p : ℝ × ℝ | δ ≤ |p.1| ∧ |p.1| ≤ R ∧ |p.2| ≤ Z} :=
    fun δ R Z hδ => ⟨((hrect R Z).2.1 a 2).mono_set (box_sub δ R Z),
      Breakdown.FracInternal.SegmentModes.off_axis_int (box_meas δ R Z) hδ (fun p hp => hp.1)
        (((hrect R Z).2.2 a 2 2).mono_set (box_sub δ R Z))⟩
  exact ⟨fun R Z => ⟨weighted_rect ((hrect R Z).2.1 a 2), (hrect R Z).2.2 a 2 2⟩, hoff,
    height_ident_refl (mul_ne_zero (halfTurn_ne _ _) (sign_ne a)) hF hdF hoff
      (fun ψ hψ hc hpos => Breakdown.CertCell.LocalField.Internal.localHeightSmoothWeak (m := m) hs n a 2 ψ hψ hc hpos)⟩

/-- For a local field of second order, the velocity mode with `gradMode m n G a 0`,
`gradMode m n G a 2` and `modeThird m n H a 0 2` is a mixed weak quadruple. That is,
`IsMixedWeakQuad` holds for `fun p => modeVec m n v p.1 p.2 a` and these three: they are its weak
derivatives in `r`, in `z` and in both, against smooth test functions with compact support in
`r > 0`, with the integrability that `IsMixedWeakQuad` asks. -/
theorem corner_quad (hs : IsLocalSecondOrderField v G H) (m : ℕ) (n : ℤ) (a : Fin 3) :
    IsMixedWeakQuad (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) (gradMode m n G a 0) (gradMode m n G a 2)
      (modeThird m n H a 0 2) :=
  ⟨fun R Z => ⟨(modes_rect hs m n 0 R (-Z) Z).1 a, (modes_rect hs m n 0 R (-Z) Z).2.1 a 2,
      integrableOn_fst_mul_of_isCompact (isCompact_Icc.prod isCompact_Icc) ((modes_rect hs m n 0 R (-Z) Z).2.1 a 0),
      (modes_rect hs m n 0 R (-Z) Z).2.2 a 0 2⟩,
    fun δ R Z hδ => ⟨(modes_rect hs m n δ R (-Z) Z).2.1 a 0,
      off_of_weighted hδ ((modes_rect hs m n δ R (-Z) Z).2.2 a 0 2)⟩,
    fun ψ hψ hc hpos => localModeWeakIdentity m v G H hs n a ψ hψ hc hpos⟩

theorem shifted_locInt {Q : Space → Space} (hG : IsGradientField Q) (e : ℝ) :
    LocallyIntegrable (fun y => potentialOf Q y - e) volume :=
  (Breakdown.FracInternal.MeshDataAffineModes.pot_locInt
    (MeshGaugeLinearPotential.potentialOf_spec Q hG)).sub (locallyIntegrable_const _)

theorem pres_radial {Q : Space → Space} (hG : IsGradientField Q) (m : ℕ) (n : ℤ) (e : ℝ) :
    IsRadialWeakPair (fun p : ℝ × ℝ => presMode m n (fun y => potentialOf Q y - e) p.1 p.2)
      (fun p : ℝ × ℝ => modeVec m n Q p.1 p.2 0) := by
  have hint := fun r₁ r₂ z₁ z₂ => Breakdown.CellCert.CellFormula.MeshDataAffineModes.gradient_modes_integrable m Q hG n e r₁ r₂ z₁ z₂
  refine ⟨fun R Z => ⟨(hint 0 R (-Z) Z).1, (hint 0 R (-Z) Z).2 0⟩,
    fun δ R Z hδ => off_of_weighted hδ ((hint δ R (-Z) Z).2 0), ?_⟩
  intro ψ hψ hc hpos
  have hw := (cylModeWeak ℝ (fun y => potentialOf Q y - e) (fun y => (innerSL ℝ (Q y) : Space →L[ℝ] ℝ))
    (shifted_locInt hG e) (SteadyCert.inner_locInt hG) (Breakdown.CellCert.CellFormula.pressure_weak hG e)
    (fun _ => ContinuousLinearMap.id ℝ ℝ) contDiff_const m n ψ hψ hc hpos).1
  have hpm : ∀ p : ℝ × ℝ, presMode m n (fun y => potentialOf Q y - e) p.1 p.2 = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
        ((ContinuousLinearMap.id ℝ ℝ (potentialOf Q (cylPoint p.1 θ p.2) - e) : ℝ) : ℂ) := fun p => rfl
  have hgm : ∀ p : ℝ × ℝ, modeVec m n Q p.1 p.2 0 = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
        ((ContinuousLinearMap.id ℝ ℝ ((innerSL ℝ (Q (cylPoint p.1 θ p.2)) : Space →L[ℝ] ℝ)
          (radialUnit θ)) : ℝ) : ℂ) := by
    intro p
    simp only [ContinuousLinearMap.id_apply, innerSL_apply_apply]
    rfl
  simp only [hpm, hgm]
  exact integral_mul_const_mul_eq_neg _ hw

theorem pres_height {Q : Space → Space} (hG : IsGradientField Q) (m : ℕ) (n : ℤ) (e : ℝ) :
    IsHeightWeakPair (fun r => r) (fun p : ℝ × ℝ => presMode m n (fun y => potentialOf Q y - e) p.1 p.2)
      (fun p : ℝ × ℝ => modeVec m n Q p.1 p.2 2) := by
  have hrect := fun R Z : ℝ => Breakdown.CellCert.CellFormula.MeshDataAffineModes.gradient_modes_integrable m Q hG n e (-R) R (-Z) Z
  have hF : ∀ p : ℝ × ℝ, presMode m n (fun y => potentialOf Q y - e) (-p.1) p.2 =
      halfTurn m n * presMode m n (fun y => potentialOf Q y - e) p.1 p.2 := fun p => pres_refl' m n _ p
  have hdF : ∀ p : ℝ × ℝ, modeVec m n Q (-p.1) p.2 2 = halfTurn m n * modeVec m n Q p.1 p.2 2 := by
    intro p
    have := vel_refl m n Q 2 p
    rw [sign_two, mul_one] at this
    exact this
  have hoff : ∀ δ R Z : ℝ, 0 < δ →
      IntegrableOn (fun p : ℝ × ℝ => presMode m n (fun y => potentialOf Q y - e) p.1 p.2)
        {p : ℝ × ℝ | δ ≤ |p.1| ∧ |p.1| ≤ R ∧ |p.2| ≤ Z} ∧
      IntegrableOn (fun p : ℝ × ℝ => modeVec m n Q p.1 p.2 2) {p : ℝ × ℝ | δ ≤ |p.1| ∧ |p.1| ≤ R ∧ |p.2| ≤ Z} :=
    fun δ R Z hδ => ⟨(hrect R Z).1.mono_set (box_sub δ R Z),
      Breakdown.FracInternal.SegmentModes.off_axis_int (box_meas δ R Z) hδ (fun p hp => hp.1)
        (((hrect R Z).2 2).mono_set (box_sub δ R Z))⟩
  refine ⟨fun R Z => ⟨weighted_rect (hrect R Z).1, (hrect R Z).2 2⟩, hoff,
    height_ident_refl (halfTurn_ne _ _) hF hdF hoff ?_⟩
  intro ψ hψ hc hpos
  have hw := (cylModeWeak ℝ (fun y => potentialOf Q y - e) (fun y => (innerSL ℝ (Q y) : Space →L[ℝ] ℝ))
    (shifted_locInt hG e) (SteadyCert.inner_locInt hG) (Breakdown.CellCert.CellFormula.pressure_weak hG e)
    (fun _ => ContinuousLinearMap.id ℝ ℝ) contDiff_const m n ψ hψ hc hpos).2
  have hpm : ∀ p : ℝ × ℝ, presMode m n (fun y => potentialOf Q y - e) p.1 p.2 = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
        ((ContinuousLinearMap.id ℝ ℝ (potentialOf Q (cylPoint p.1 θ p.2) - e) : ℝ) : ℂ) := fun p => rfl
  have hgm : ∀ p : ℝ × ℝ, modeVec m n Q p.1 p.2 2 = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
        ((ContinuousLinearMap.id ℝ ℝ ((innerSL ℝ (Q (cylPoint p.1 θ p.2)) : Space →L[ℝ] ℝ)
          axialUnit) : ℝ) : ℂ) := by
    intro p
    simp only [ContinuousLinearMap.id_apply, innerSL_apply_apply]
    rfl
  simp only [hpm, hgm]
  exact integral_mul_const_mul_eq_neg _ hw

end Breakdown.CertCell.Assembly.Internal.TraceLocal
