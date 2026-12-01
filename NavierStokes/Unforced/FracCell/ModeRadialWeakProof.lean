/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.ModeRadialWeak
public import NavierStokes.Unforced.FracCell.ModeWeakIdentity
public import NavierStokes.Unforced.FracCell.ModeHeightAxis
public import PDE.Analysis.Calculus.FDeriv
public import PDE.Analysis.MeasureTheory.Integrability
public import PDE.Analysis.MeasureTheory.Product
public import PDE.Analysis.Scalar.Inequalities.Basic
public import PDE.Analysis.Topology.Compactness
public import PDE.Analysis.Topology.Continuity

/-!
# The weak radial derivative of a velocity mode on a cell: proof

On the rectangle of a cell, `gradMode m n G a 0` is the weak derivative in `r` of the velocity mode,
also when the cell touches the axis. `Breakdown.CellCert.CellAnalysis.modeRadialWeak` proves it for
a field of second order: `∫ (ψ'(r) modeVec m n v r z a + ψ(r) gradMode m n G a 0) t(z) = 0` over the
rectangle, for `ψ` of class `C¹` with `ψ(r₁) = ψ(r₂) = 0` and `t` continuous.
`NavierStokes.Unforced.FracCell.RadialAxisCross` uses it, and
`NavierStokes.Unforced.FracCell.RadialMixedWeak` uses the general form `rect_psi`.

## Motivation

On the rectangle of a cell, the gradient mode with second index `0` is the weak derivative in
`r` of the velocity mode, against `C¹` functions of `r` that vanish at the two radial ends
(`ModeRadialWeakStatement`). This module proves it, also for cells that touch the axis. It
serves the analogue with fractional dissipation (question `unforced`), and the cell layer of
the unforced chain reaches it too.

## The idea

The weak identity for modes holds against smooth functions with compact support in `r > 0`.
Take a product of a smooth function `α` of `r` supported inside `(r₁, r₂)` and a function of
`z`; since the functions of `z` are arbitrary, the identity holds on almost every line of
constant `z`, hence on the rectangle against any continuous `t(z)`. Mollification passes from
smooth `α` to `C¹` functions with compact support in `(r₁, r₂)`, by dominated convergence. A
`C¹` function `ψ` that vanishes at `r₁` and `r₂` is cut off near the ends by smooth
transitions; `ψ` is at most a constant times the distance to the end, which bounds the terms
with the derivative of the cutoff, also at `r₁ = 0` where only `w g` is integrable for a
weight `w` comparable to `r - r₁`.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.modeRadialWeak`: `ModeRadialWeakStatement` holds: for
  a cell box, a field of second order, `n` and `a`: the velocity mode is integrable on the
  rectangle, `lineWeight` times `gradMode m n G a 0` is integrable on it, and for `ψ` of class
  `C¹` with `ψ(r₁) = ψ(r₂) = 0` and `t` continuous,
  `∫ (ψ'(r) modeVec m n v r z a + ψ(r) gradMode m n G a 0) t(z) = 0` over the rectangle.
* **general lemma** `Breakdown.CellCert.CellAnalysis.ModeRadialWeakInternal.rect_psi`: the general
  form: for a pair `(F, g)` with the weak identity in `r` against smooth test functions
  supported in `r > 0`, `F` integrable and `w g` integrable on `[r₁, r₂] × [z₁, z₂]` for a
  continuous weight `w` with `r - r₁ ≤ (1 + r₂ - r₁) w(r)`, the identity holds for `C¹`
  functions `ψ` vanishing at `r₁` and `r₂`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.ModeRadialWeakInternal.rect_smooth`,
  `Breakdown.CellCert.CellAnalysis.ModeRadialWeakInternal.rect_c1`: the two earlier steps, for
  smooth and for `C¹` functions with compact support in `(r₁, r₂)`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.ModeRadialWeakInternal.limit_zero`: a dominated
  convergence lemma for sequences of such identities.
* **general lemma** `Breakdown.CellCert.CellAnalysis.ModeRadialWeakInternal.vel_on`,
  `Breakdown.CellCert.CellAnalysis.ModeRadialWeakInternal.grad_on`: a velocity mode of `v` in
  `L⁶` is integrable on `[0, R] × [-Z, Z]`; `r` times a gradient mode of a locally integrable `G`
  is integrable there.

There are 14 further lemmas on supports, cutoffs and integrability.

## Relations

`Breakdown.CellCert.CellAnalysis.ModeRadialWeakStatement` is defined in
`NavierStokes.Unforced.FracCell.ModeRadialWeak`. The proof uses
`Breakdown.CellCert.CellFormula.modeWeakIdentity` and
`Breakdown.FracInternal.ModeHeightAxis.vel_int`. `modeRadialWeak` is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`,
`NavierStokes.Unforced.FracCell.RadialAxisCross`,
`NavierStokes.Unforced.FracCell.SharpEnergyVelocityCoef` and modules `StrainFace*`;
`rect_psi` by `NavierStokes.Unforced.FracCell.RadialMixedWeak` and modules of `CertCell`.

## What stays open

Nothing: the statement is proved for every field of second order.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff Convolution
open MeasureTheory Filter Topology Set

noncomputable section

namespace Breakdown.CellCert.CellAnalysis.ModeRadialWeakInternal

open SteadyCert Real
open Breakdown.FracInternal.ModeHeightAxis Breakdown.CellCert.CellAnalysis.LowEntry.Internal

theorem vel_on {m : ℕ} {v : Space → Space} (hv : MemLp v 6 volume) (n : ℤ) (a : Fin 3) (R Z : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) (Icc 0 R ×ˢ Icc (-Z) Z) := by
  have h := (vel_int R Z hv (velKernel m n a) (velKernel_cont m n a) (velKernel_bound m n a)).const_mul
    (1 / (2 * π) : ℂ)
  exact IntegrableOn.congr_fun h (fun p _ => (modeVec_eq m n v a p).symm) (measurableSet_Icc.prod measurableSet_Icc)

theorem grad_on {m : ℕ} {G : Space → (Space →L[ℝ] Space)} (hG : LocallyIntegrable G volume) (n : ℤ) (a : Fin 3)
    (R Z : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * gradMode m n G a 0 p) (Icc 0 R ×ˢ Icc (-Z) Z) := by
  have h := (weighted_int R Z hG (gradKernel m n a 0) (gradKernel_cont m n a 0)
    (gradKernel_bound m n a 0)).const_mul (1 / (2 * π) : ℂ)
  refine IntegrableOn.congr_fun h (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
  simp only [gradMode_eq]
  ring

theorem grad_meas {m : ℕ} {G : Space → (Space →L[ℝ] Space)} (hG : AEStronglyMeasurable G volume) (n : ℤ)
    (a : Fin 3) (R Z : ℝ) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => gradMode m n G a 0 p) (volume.restrict (Icc 0 R ×ˢ Icc (-Z) Z)) := by
  have h := ((kmeas hG (gradKernel m n a 0) (gradKernel_cont m n a 0)).mono_measure (restrict_Icc_prod_le_restrict_Ioi_prod R Z)).const_mul
    (1 / (2 * π) : ℂ)
  refine h.congr (Eventually.of_forall fun p => ?_)
  simp only [gradMode_eq]

section Generic

variable {F g : ℝ × ℝ → ℂ}

theorem weight_int {X : ℝ × ℝ → ℂ} (hX : ∀ Z, IntegrableOn X (univ ×ˢ Icc (-Z) Z)) {β : ℝ → ℝ}
    (hβ : Continuous β) (hc : HasCompactSupport β) :
    Integrable (fun p : ℝ × ℝ => (β p.2 : ℂ) * X p) := by
  obtain ⟨Z, hZ⟩ := exists_subset_Icc_neg_of_isCompact hc.isCompact
  obtain ⟨C, hC⟩ := hβ.bounded_above_of_compact_support hc
  have h1 : IntegrableOn (fun p : ℝ × ℝ => (β p.2 : ℂ) * X p) (univ ×ˢ Icc (-Z) Z) :=
    (hX Z).bdd_mul (c := C) (Complex.continuous_ofReal.comp (hβ.comp continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => by simpa using hC p.2)
  refine h1.integrable_of_forall_notMem_eq_zero (fun p hp => ?_)
  have : p.2 ∉ tsupport β := fun h => hp ⟨trivial, hZ h⟩
  simp [image_eq_zero_of_notMem_tsupport this]

theorem slice_ae (hF : ∀ R Z, IntegrableOn F (Icc 0 R ×ˢ Icc (-Z) Z))
    (hg : ∀ R Z, IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * g p) (Icc 0 R ×ˢ Icc (-Z) Z))
    (hW : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, 0 < p.1) →
      ∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * F p = -∫ p, (ψ p : ℂ) * g p)
    {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α) {R : ℝ} (hs : tsupport α ⊆ Ioo 0 R) :
    ∀ᵐ z ∂(volume : Measure ℝ), ∫ r, (((deriv α r : ℝ) : ℂ) * F (r, z) + (α r : ℂ) * g (r, z)) = 0 := by
  have hα1 : ContDiff ℝ 1 α := hα.of_le (by exact_mod_cast le_top)
  have hP := integrableOn_deriv_mul_and_mul_of_tsupport hF hg hα1 hs
  have hPZ : ∀ Z, IntegrableOn (fun p : ℝ × ℝ => ((deriv α p.1 : ℝ) : ℂ) * F p + (α p.1 : ℂ) * g p)
      (univ ×ˢ Icc (-Z) Z) := fun Z => (hP Z).1.add (hP Z).2
  have hprod : ∀ Z, Integrable (fun p : ℝ × ℝ => ((deriv α p.1 : ℝ) : ℂ) * F p + (α p.1 : ℂ) * g p)
      ((volume : Measure ℝ).prod (volume.restrict (Icc (-Z) Z))) := by
    intro Z
    have := hPZ Z
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at this
    exact this
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ ?_
  · rw [locallyIntegrable_iff]
    intro k hk
    obtain ⟨Z, hZ⟩ := exists_subset_Icc_neg_of_isCompact hk
    exact IntegrableOn.mono_set ((hprod Z).integral_prod_right) hZ
  · intro β hβ hβc
    have hβ1 : Differentiable ℝ β := hβ.differentiable (by simp)
    have hα1' : Differentiable ℝ α := hα.differentiable (by simp)
    have hΦ := hW (fun q : ℝ × ℝ => α q.1 * β q.2) ((hα.comp contDiff_fst).mul (hβ.comp contDiff_snd))
      (by
        refine HasCompactSupport.intro (hc.isCompact.prod hβc.isCompact) (fun p hp => ?_)
        by_cases h1 : p.1 ∈ tsupport α
        · have h2 : p.2 ∉ tsupport β := fun h2 => hp ⟨h1, h2⟩
          simp [image_eq_zero_of_notMem_tsupport h2]
        · simp [image_eq_zero_of_notMem_tsupport h1])
      (by
        intro p hp
        have : p.1 ∈ tsupport α := by
          by_contra h1
          have hz : (fun q : ℝ × ℝ => α q.1 * β q.2) =ᶠ[𝓝 p] 0 := by
            have hev : ∀ᶠ q in 𝓝 p, α q.1 = 0 :=
              (continuous_fst.tendsto p).eventually (notMem_tsupport_iff_eventuallyEq.1 h1)
            filter_upwards [hev] with q hq
            simp [hq]
          exact notMem_tsupport_iff_eventuallyEq.2 hz hp
        exact (hs this).1)
    simp only [fderiv_fst_mul_snd_apply_one_zero hα1' hβ1] at hΦ
    have i1 := weight_int (fun Z => (hP Z).1) hβ.continuous hβc
    have i2 := weight_int (fun Z => (hP Z).2) hβ.continuous hβc
    have hsum : ∫ p : ℝ × ℝ, (β p.2 : ℂ) * (((deriv α p.1 : ℝ) : ℂ) * F p + (α p.1 : ℂ) * g p) = 0 := by
      have e : (fun p : ℝ × ℝ => (β p.2 : ℂ) * (((deriv α p.1 : ℝ) : ℂ) * F p + (α p.1 : ℂ) * g p)) =
          fun p => (β p.2 : ℂ) * (((deriv α p.1 : ℝ) : ℂ) * F p) + (β p.2 : ℂ) * ((α p.1 : ℂ) * g p) := by
        funext p; ring
      rw [e, integral_add i1 i2]
      have e1 : (fun p : ℝ × ℝ => (β p.2 : ℂ) * (((deriv α p.1 : ℝ) : ℂ) * F p)) =
          fun p => ((deriv α p.1 * β p.2 : ℝ) : ℂ) * F p := by
        funext p; push_cast; ring
      have e2 : (fun p : ℝ × ℝ => (β p.2 : ℂ) * ((α p.1 : ℂ) * g p)) =
          fun p => ((α p.1 * β p.2 : ℝ) : ℂ) * g p := by
        funext p; push_cast; ring
      rw [e1, e2, hΦ]
      ring
    have hint : Integrable (fun p : ℝ × ℝ => (β p.2 : ℂ) * (((deriv α p.1 : ℝ) : ℂ) * F p + (α p.1 : ℂ) * g p)) := by
      have := i1.add i2
      refine this.congr (Eventually.of_forall fun p => ?_)
      simp only [Pi.add_apply]
      ring
    rw [Measure.volume_eq_prod] at hint hsum
    rw [integral_prod_symm _ hint] at hsum
    rw [← hsum]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [← integral_smul]
    rfl


theorem rect_smooth (hF : ∀ R Z, IntegrableOn F (Icc 0 R ×ˢ Icc (-Z) Z))
    (hg : ∀ R Z, IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * g p) (Icc 0 R ×ˢ Icc (-Z) Z))
    (hW : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, 0 < p.1) →
      ∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * F p = -∫ p, (ψ p : ℂ) * g p)
    {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α) {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁)
    (hs : tsupport α ⊆ Ioo r₁ r₂) (z₁ z₂ : ℝ) {t : ℝ → ℝ} (ht : Continuous t) :
    ∫ p in Icc r₁ r₂ ×ˢ Icc z₁ z₂, (((deriv α p.1 : ℝ) : ℂ) * F p + ((α p.1 : ℝ) : ℂ) * g p) * ((t p.2 : ℝ) : ℂ)
      = 0 := by
  have hs' : tsupport α ⊆ Ioo 0 r₂ := fun x hx => ⟨h0.trans_lt (hs hx).1, (hs hx).2⟩
  have hz := slice_ae hF hg hW hα hc hs'
  have hα1 : ContDiff ℝ 1 α := hα.of_le (by exact_mod_cast le_top)
  have hP := integrableOn_deriv_mul_and_mul_of_tsupport hF hg hα1 hs'
  set Z := |z₁| + |z₂| with hZdef
  have hZ : Icc z₁ z₂ ⊆ Icc (-Z) Z := fun x hx =>
    ⟨by linarith [hx.1, neg_abs_le z₁, abs_nonneg z₂], by linarith [hx.2, le_abs_self z₂, abs_nonneg z₁]⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (ht.continuousOn (s := Icc z₁ z₂))
  have hmS : MeasurableSet (univ ×ˢ Icc z₁ z₂ : Set (ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Icc
  have hI : IntegrableOn (fun p : ℝ × ℝ =>
      (((deriv α p.1 : ℝ) : ℂ) * F p + ((α p.1 : ℝ) : ℂ) * g p) * ((t p.2 : ℝ) : ℂ)) (univ ×ˢ Icc z₁ z₂) := by
    have h1 : IntegrableOn (fun p : ℝ × ℝ => (((deriv α p.1 : ℝ) : ℂ) * F p + ((α p.1 : ℝ) : ℂ) * g p))
        (univ ×ˢ Icc z₁ z₂) :=
      IntegrableOn.mono_set ((hP Z).1.add (hP Z).2) (prod_mono subset_rfl hZ)
    exact Integrable.mul_bdd (c := B) h1
      (Complex.continuous_ofReal.comp (ht.comp continuous_snd)).aestronglyMeasurable
      ((ae_restrict_iff' hmS).2 (Eventually.of_forall fun p hp => by simpa using hB p.2 hp.2))
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmS (prod_mono (subset_univ _) subset_rfl)]
  · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hI
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hI]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_of_ae hz] with z hz'
    rw [integral_mul_const, hz', zero_mul]
  · intro p hp
    have : p.1 ∉ tsupport α := fun h => hp.2 ⟨⟨(hs h).1.le, (hs h).2.le⟩, hp.1.2⟩
    simp [image_eq_zero_of_notMem_tsupport this, deriv_of_notMem_tsupport this]

/-- Dominated convergence for a sequence of identities
`∫ p in S, (d k p.1 * F p + a k p.1 * g p) * t p.2 = 0`: the identity holds for the limits `d0`,
`a0`. Here `d k → d0` and `a k → a0` almost everywhere on `S`, with `|a k p.1| ≤ C * w p.1` and
`|d k p.1| ≤ C` on `S`. Also `F` and `w p.1 * g p` are integrable on `S`, `w ≥ 0` on `S`, and `t` is
continuous and bounded on `S`. -/
theorem limit_zero {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {w t : ℝ → ℝ} {B C : ℝ} (hC : 0 ≤ C)
    (hF : IntegrableOn F S) (hg : IntegrableOn (fun p : ℝ × ℝ => (w p.1 : ℂ) * g p) S)
    (hgm : AEStronglyMeasurable g (volume.restrict S)) (hw : ∀ p ∈ S, 0 ≤ w p.1)
    (ht : Continuous t) (htB : ∀ p ∈ S, |t p.2| ≤ B)
    (a d : ℕ → ℝ → ℝ) (a0 d0 : ℝ → ℝ) (ha : ∀ k, Continuous (a k)) (hd : ∀ k, Continuous (d k))
    (hab : ∀ k, ∀ p ∈ S, |a k p.1| ≤ C * w p.1) (hdb : ∀ k, ∀ p ∈ S, |d k p.1| ≤ C)
    (hlim : ∀ᵐ p ∂(volume.restrict S), Tendsto (fun k => a k p.1) atTop (𝓝 (a0 p.1)) ∧
      Tendsto (fun k => d k p.1) atTop (𝓝 (d0 p.1)))
    (hzero : ∀ k, ∫ p in S, (((d k p.1 : ℝ) : ℂ) * F p + ((a k p.1 : ℝ) : ℂ) * g p) * ((t p.2 : ℝ) : ℂ) = 0) :
    ∫ p in S, (((d0 p.1 : ℝ) : ℂ) * F p + ((a0 p.1 : ℝ) : ℂ) * g p) * ((t p.2 : ℝ) : ℂ) = 0 := by
  have hbd : ∀ k, ∀ p ∈ S, ‖(((d k p.1 : ℝ) : ℂ) * F p + ((a k p.1 : ℝ) : ℂ) * g p) * ((t p.2 : ℝ) : ℂ)‖ ≤
      (C * ‖F p‖ + C * ‖(w p.1 : ℂ) * g p‖) * B := by
    intro k p hp
    have h1 : ‖((d k p.1 : ℝ) : ℂ) * F p‖ ≤ C * ‖F p‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hdb k p hp) (norm_nonneg _)
    have h2 : ‖((a k p.1 : ℝ) : ℂ) * g p‖ ≤ C * ‖(w p.1 : ℂ) * g p‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hw p hp), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hab k p hp) (norm_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ((norm_add_le _ _).trans (add_le_add h1 h2)) (htB p hp) (abs_nonneg _) (by positivity)
  have hT := tendsto_integral_of_dominated_convergence
    (fun p : ℝ × ℝ => (C * ‖F p‖ + C * ‖(w p.1 : ℂ) * g p‖) * B)
    (F := fun k p => (((d k p.1 : ℝ) : ℂ) * F p + ((a k p.1 : ℝ) : ℂ) * g p) * ((t p.2 : ℝ) : ℂ))
    (f := fun p => (((d0 p.1 : ℝ) : ℂ) * F p + ((a0 p.1 : ℝ) : ℂ) * g p) * ((t p.2 : ℝ) : ℂ))
    (μ := volume.restrict S)
    (fun k => ((((Complex.continuous_ofReal.comp ((hd k).comp continuous_fst)).aestronglyMeasurable.mul hF.1).add
      ((Complex.continuous_ofReal.comp ((ha k).comp continuous_fst)).aestronglyMeasurable.mul hgm)).mul
      (Complex.continuous_ofReal.comp (ht.comp continuous_snd)).aestronglyMeasurable))
    (((hF.norm.const_mul C).add (hg.norm.const_mul C)).mul_const B)
    (fun k => (ae_restrict_iff' hS).2 (Eventually.of_forall fun p hp => hbd k p hp))
    (hlim.mono fun p hp => ((((Complex.continuous_ofReal.tendsto _).comp hp.2).mul_const (F p)).add
      (((Complex.continuous_ofReal.tendsto _).comp hp.1).mul_const (g p))).mul_const _)
  have e : (fun k => ∫ p in S, (((d k p.1 : ℝ) : ℂ) * F p + ((a k p.1 : ℝ) : ℂ) * g p) * ((t p.2 : ℝ) : ℂ)) =
      fun _ => 0 := funext hzero
  rw [e] at hT
  exact tendsto_nhds_unique hT tendsto_const_nhds

def bumpSeq (δ : ℝ) (hδ : 0 < δ) (k : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := δ * (1 / ((k : ℝ) + 1)) / 2
  rOut := δ * (1 / ((k : ℝ) + 1))
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : 0 < δ * (1 / ((k : ℝ) + 1)) := by positivity
    linarith

theorem rect_c1 (hF : ∀ R Z, IntegrableOn F (Icc 0 R ×ˢ Icc (-Z) Z))
    (hg : ∀ R Z, IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * g p) (Icc 0 R ×ˢ Icc (-Z) Z))
    (hW : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, 0 < p.1) →
      ∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * F p = -∫ p, (ψ p : ℂ) * g p)
    {r₁ r₂ z₁ z₂ : ℝ} (h0 : 0 ≤ r₁) {w : ℝ → ℝ} (hwc : Continuous w) (hwpos : ∀ r, 0 < r → 0 < w r)
    (hwn : ∀ r ∈ Icc r₁ r₂, 0 ≤ w r)
    (hFr : IntegrableOn F (Icc r₁ r₂ ×ˢ Icc z₁ z₂))
    (hgr : IntegrableOn (fun p : ℝ × ℝ => (w p.1 : ℂ) * g p) (Icc r₁ r₂ ×ˢ Icc z₁ z₂))
    (hgm : AEStronglyMeasurable g (volume.restrict (Icc r₁ r₂ ×ˢ Icc z₁ z₂)))
    {α : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ Ioo r₁ r₂)
    {t : ℝ → ℝ} (ht : Continuous t) :
    ∫ p in Icc r₁ r₂ ×ˢ Icc z₁ z₂, (((deriv α p.1 : ℝ) : ℂ) * F p + ((α p.1 : ℝ) : ℂ) * g p) * ((t p.2 : ℝ) : ℂ)
      = 0 := by
  obtain ⟨δ, hδ, hδs⟩ := hc.isCompact.exists_cthickening_subset_open isOpen_Ioo hs
  set Kδ := Metric.cthickening δ (tsupport α) with hKδ
  have hKc : IsCompact Kδ := hc.isCompact.cthickening
  set ρ := bumpSeq δ hδ with hρ
  set a : ℕ → ℝ → ℝ := fun k => (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] α with ha
  have hαc := hα.continuous
  have hdc : Continuous (deriv α) := hα.continuous_deriv le_rfl
  have hloc : ∀ k, LocallyIntegrable ((ρ k).normed volume) volume := fun k =>
    ((ρ k).integrable_normed).locallyIntegrable
  have hsmooth : ∀ k, ContDiff ℝ ∞ (a k) := fun k =>
    (ρ k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ k).contDiff_normed hαc.locallyIntegrable
  have hcs : ∀ k, HasCompactSupport (a k) := fun k =>
    (ρ k).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hc
  have hrO : ∀ k, (ρ k).rOut ≤ δ := by
    intro k
    show δ * (1 / ((k : ℝ) + 1)) ≤ δ
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    nlinarith
  have hsupp : ∀ k, Function.support (a k) ⊆ Kδ := by
    intro k x hx
    have h1 := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx
    rw [(ρ k).support_normed_eq] at h1
    obtain ⟨u, hu, s, hs', rfl⟩ := h1
    refine Metric.mem_cthickening_of_dist_le _ s δ _ (subset_tsupport _ hs') ?_
    rw [Metric.mem_ball, dist_zero_right] at hu
    rw [Real.dist_eq, add_sub_cancel_right, ← Real.norm_eq_abs]
    exact hu.le.trans (hrO k)
  have hts : ∀ k, tsupport (a k) ⊆ Ioo r₁ r₂ := fun k =>
    (closure_minimal (hsupp k) Metric.isClosed_cthickening).trans hδs
  have hzero : ∀ k, ∫ p in Icc r₁ r₂ ×ˢ Icc z₁ z₂,
      (((deriv (a k) p.1 : ℝ) : ℂ) * F p + ((a k p.1 : ℝ) : ℂ) * g p) * ((t p.2 : ℝ) : ℂ) = 0 := fun k =>
    rect_smooth hF hg hW (hsmooth k) (hcs k) h0 (hts k) z₁ z₂ ht
  have hder : ∀ k x, deriv (a k) x = ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] deriv α) x :=
    fun k x => (HasCompactSupport.hasDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (hloc k) hc hα x).deriv
  have hrT : Tendsto (fun k => (ρ k).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul δ
    rw [mul_zero] at this
    exact this
  obtain ⟨Mα, hMα⟩ := hαc.bounded_above_of_compact_support hc
  obtain ⟨Dα, hDα⟩ := hdc.bounded_above_of_compact_support hc.deriv
  have hMα0 : 0 ≤ Mα := (norm_nonneg _).trans (hMα 0)
  have hDα0 : 0 ≤ Dα := (norm_nonneg _).trans (hDα 0)
  have hconvb : ∀ k (f : ℝ → ℝ) (M : ℝ), 0 ≤ M → Continuous f → (∀ x, ‖f x‖ ≤ M) → ∀ x,
      |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x| ≤ M := by
    intro k f M hM hf hfM x
    have := dist_convolution_le (μ := volume) (z₀ := (0 : ℝ)) (x₀ := x) hM (ρ k).support_normed_eq.subset
      (fun y => (ρ k).nonneg_normed y) (ρ k).integral_normed hf.aestronglyMeasurable
      (fun y _ => by rw [dist_zero_right]; exact hfM y)
    rwa [dist_zero_right, Real.norm_eq_abs] at this
  have hwK : ContinuousOn (fun x => 1 / w x) Kδ := by
    refine ContinuousOn.div continuousOn_const hwc.continuousOn (fun x hx => ?_)
    have := hδs hx
    exact (hwpos x (h0.trans_lt this.1)).ne'
  obtain ⟨Cw, hCw⟩ := hKc.exists_bound_of_continuousOn hwK
  set C := Mα * max Cw 0 + Dα with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hab : ∀ k, ∀ p ∈ Icc r₁ r₂ ×ˢ Icc z₁ z₂, |a k p.1| ≤ C * w p.1 := by
    intro k p hp
    have hwp := hwn p.1 hp.1
    by_cases hK : p.1 ∈ Kδ
    · have hw0 : 0 < w p.1 := hwpos p.1 (h0.trans_lt (hδs hK).1)
      have h1 : 1 ≤ max Cw 0 * w p.1 := by
        have h2 : 1 / w p.1 ≤ max Cw 0 := by
          have := hCw p.1 hK
          rw [Real.norm_eq_abs] at this
          exact (le_abs_self _).trans (this.trans (le_max_left _ _))
        rw [div_le_iff₀ hw0] at h2
        linarith
      calc |a k p.1| ≤ Mα := hconvb k α Mα hMα0 hαc hMα p.1
        _ ≤ Mα * (max Cw 0 * w p.1) := le_mul_of_one_le_right hMα0 h1
        _ ≤ C * w p.1 := by rw [hCdef]; nlinarith
    · have : a k p.1 = 0 := by
        by_contra hne
        exact hK (hsupp k hne)
      rw [this, abs_zero]
      exact mul_nonneg hC0 hwp
  have hdb : ∀ k, ∀ p ∈ Icc r₁ r₂ ×ˢ Icc z₁ z₂, |deriv (a k) p.1| ≤ C := by
    intro k p _
    rw [hder]
    refine (hconvb k (deriv α) Dα hDα0 hdc hDα p.1).trans ?_
    rw [hCdef]
    have : 0 ≤ Mα * max Cw 0 := mul_nonneg hMα0 (le_max_right _ _)
    linarith
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (ht.continuousOn (s := Icc z₁ z₂))
  refine limit_zero (measurableSet_Icc.prod measurableSet_Icc) hC0 hFr hgr hgm (fun p hp => hwn p.1 hp.1) ht
    (B := B) (fun p hp => by simpa using hB p.2 hp.2) a (fun k => deriv (a k)) α (deriv α)
    (fun k => (hsmooth k).continuous) (fun k => (hsmooth k).continuous_deriv (by simp)) hab hdb
    (Eventually.of_forall fun p => ⟨ContDiffBump.convolution_tendsto_right_of_continuous hrT hαc p.1, ?_⟩) hzero
  simp only [hder]
  exact ContDiffBump.convolution_tendsto_right_of_continuous hrT hdc p.1

/-- A weak identity in `r` against smooth functions supported in `r > 0` extends to `C¹` functions
vanishing at `r₁` and `r₂`. If `F` and `w g` are integrable on `[r₁, r₂] × [z₁, z₂]`, `0 ≤ r₁ < r₂`,
for a continuous weight `w` with `r - r₁ ≤ (1 + r₂ - r₁) w(r)`, then `∫ (ψ'(r) F + ψ(r) g) t(z) = 0`
over the rectangle for continuous `t`. The proof cuts `ψ` off smoothly near the ends, applies
`rect_c1` and passes to the limit with `limit_zero`, since `|ψ|` is at most a constant times the
distance to each end. -/
theorem rect_psi (hF : ∀ R Z, IntegrableOn F (Icc 0 R ×ˢ Icc (-Z) Z))
    (hg : ∀ R Z, IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * g p) (Icc 0 R ×ˢ Icc (-Z) Z))
    (hW : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, 0 < p.1) →
      ∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * F p = -∫ p, (ψ p : ℂ) * g p)
    {r₁ r₂ z₁ z₂ : ℝ} (h0 : 0 ≤ r₁) (h12 : r₁ < r₂) {w : ℝ → ℝ} (hwc : Continuous w)
    (hwpos : ∀ r, 0 < r → 0 < w r) (hwn : ∀ r ∈ Icc r₁ r₂, 0 ≤ w r)
    (hwl : ∀ r ∈ Icc r₁ r₂, r - r₁ ≤ (1 + (r₂ - r₁)) * w r)
    (hFr : IntegrableOn F (Icc r₁ r₂ ×ˢ Icc z₁ z₂))
    (hgr : IntegrableOn (fun p : ℝ × ℝ => (w p.1 : ℂ) * g p) (Icc r₁ r₂ ×ˢ Icc z₁ z₂))
    (hgm : AEStronglyMeasurable g (volume.restrict (Icc r₁ r₂ ×ˢ Icc z₁ z₂)))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψ1 : ψ r₁ = 0) (hψ2 : ψ r₂ = 0) {t : ℝ → ℝ} (ht : Continuous t) :
    ∫ p in Icc r₁ r₂ ×ˢ Icc z₁ z₂, (((deriv ψ p.1 : ℝ) : ℂ) * F p + ((ψ p.1 : ℝ) : ℂ) * g p) * ((t p.2 : ℝ) : ℂ)
      = 0 := by
  -- Setup: `L` is `r₂ - r₁`, `S` is `Real.smoothTransition`, and `D` bounds `deriv S`.
  set L := r₂ - r₁ with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  set S := Real.smoothTransition with hSdef
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  have hSd : Differentiable ℝ S := hS.differentiable (by simp)
  have hS'c : Continuous (deriv S) := hS.continuous_deriv (by simp)
  have hS01 : ∀ x, |S x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x
  obtain ⟨D, hD⟩ := hS'c.bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc (fun x hx => deriv_smoothTransition_zero_of_lt_or_lt (by simpa only [mem_Icc, not_and_or, not_le] using hx)))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  -- On `Icc r₁ r₂`, `M` bounds `deriv ψ`. Since `ψ` vanishes at `r₁` and `r₂`,
  -- `|ψ r| ≤ M * (r - r₁)` and `|ψ r| ≤ M * (r₂ - r)` (`hleft`, `hright`).
  have hψd : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hψ.continuous_deriv le_rfl).continuousOn (s := Icc r₁ r₂))
  set M := max Mψ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hmvt : ∀ x y, r₁ ≤ x → x ≤ y → y ≤ r₂ → |ψ y - ψ x| ≤ M * (y - x) := by
    intro x y hx hxy hy
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := ψ) (f' := deriv ψ) (C := M)
      (fun u _ => (hψd u).hasDerivAt.hasDerivWithinAt)
      (fun u hu => (hMψ u ⟨hx.trans hu.1, hu.2.le.trans hy⟩).trans (le_max_left _ _)) y ⟨hxy, le_rfl⟩
    rwa [Real.norm_eq_abs] at this
  have hleft : ∀ r ∈ Icc r₁ r₂, |ψ r| ≤ M * (r - r₁) := fun r hr => by
    have := hmvt r₁ r le_rfl hr.1 hr.2
    rwa [hψ1, sub_zero] at this
  have hright : ∀ r ∈ Icc r₁ r₂, |ψ r| ≤ M * (r₂ - r) := fun r hr => by
    have := hmvt r r₂ hr.1 hr.2 le_rfl
    rwa [hψ2, zero_sub, abs_neg] at this
  -- The cutoff `η k` vanishes outside `Icc (r₁ + δ k) (r₂ - δ k)`, and `a k` is `ψ` times `η k`:
  -- continuously differentiable, with support in `Ioo r₁ r₂`.
  set δ : ℕ → ℝ := fun k => L / ((k : ℝ) + 4) with hδdef
  have hδ : ∀ k, 0 < δ k := fun k => by positivity
  set η : ℕ → ℝ → ℝ := fun k r => S ((r - r₁) / δ k - 1) * S ((r₂ - r) / δ k - 1) with hηdef
  set a : ℕ → ℝ → ℝ := fun k r => ψ r * η k r with hadef
  have hη : ∀ k, ContDiff ℝ ∞ (η k) := fun k =>
    (hS.comp (((contDiff_id.sub contDiff_const).div_const _).sub contDiff_const)).mul
      (hS.comp (((contDiff_const.sub contDiff_id).div_const _).sub contDiff_const))
  have ha1 : ∀ k, ContDiff ℝ 1 (a k) := fun k => hψ.mul ((hη k).of_le (by exact_mod_cast le_top))
  have hηz : ∀ k r, r ∉ Icc (r₁ + δ k) (r₂ - δ k) → η k r = 0 := by
    intro k r hr
    have hd := hδ k
    rcases not_and_or.1 hr with h | h
    · have : (r - r₁) / δ k - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hd]
        linarith [not_le.1 h]
      simp only [hηdef, hSdef, Real.smoothTransition.zero_of_nonpos this, zero_mul]
    · have : (r₂ - r) / δ k - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hd]
        linarith [not_le.1 h]
      simp only [hηdef, hSdef, Real.smoothTransition.zero_of_nonpos this, mul_zero]
  have hac : ∀ k, HasCompactSupport (a k) := fun k =>
    HasCompactSupport.intro (K := Icc (r₁ + δ k) (r₂ - δ k)) isCompact_Icc
      (fun r hr => by simp only [hadef, hηz k r hr, mul_zero])
  have hats : ∀ k, tsupport (a k) ⊆ Ioo r₁ r₂ := by
    intro k
    refine (closure_minimal (fun r hr => ?_) (isClosed_Icc (a := r₁ + δ k) (b := r₂ - δ k))).trans
      (fun r hr => ⟨by linarith [hr.1, hδ k], by linarith [hr.2, hδ k]⟩)
    by_contra hn
    exact hr (by simp only [hadef, hηz k r hn, mul_zero])
  -- By `rect_c1` the identity of the statement holds with `a k` in place of `ψ` (`hzero`), and
  -- `hderiv` is the product rule for `deriv (a k)`.
  have hzero : ∀ k, ∫ p in Icc r₁ r₂ ×ˢ Icc z₁ z₂,
      (((deriv (a k) p.1 : ℝ) : ℂ) * F p + ((a k p.1 : ℝ) : ℂ) * g p) * ((t p.2 : ℝ) : ℂ) = 0 := fun k =>
    rect_c1 hF hg hW h0 hwc hwpos hwn hFr hgr hgm (ha1 k) (hac k) (hats k) ht
  have hderiv : ∀ k r, deriv (a k) r = deriv ψ r * η k r +
      (ψ r * (deriv S ((r - r₁) / δ k - 1) * (1 / δ k) * S ((r₂ - r) / δ k - 1)) -
        ψ r * (deriv S ((r₂ - r) / δ k - 1) * (1 / δ k) * S ((r - r₁) / δ k - 1))) := by
    intro k r
    have h1 : HasDerivAt (fun r => (r - r₁) / δ k - 1) (1 / δ k) r :=
      (((hasDerivAt_id r).sub_const r₁).div_const (δ k)).sub_const 1
    have h2 : HasDerivAt (fun r => (r₂ - r) / δ k - 1) (-1 / δ k) r :=
      (((hasDerivAt_id r).const_sub r₂).div_const (δ k)).sub_const 1
    have h3 := ((hSd _).hasDerivAt.comp r h1).mul ((hSd _).hasDerivAt.comp r h2)
    have h4 := (hψd r).hasDerivAt.mul h3
    rw [(show HasDerivAt (a k) _ r from h4).deriv]
    simp only [hηdef, Function.comp_def, Pi.mul_apply]
    ring
  -- Uniformly in `k`, `|a k p.1| ≤ (M * (1 + L) + (M + 4 * M * D)) * w p.1` on the rectangle, by
  -- `hleft` and the hypothesis `hwl`.
  have hab : ∀ k, ∀ p ∈ Icc r₁ r₂ ×ˢ Icc z₁ z₂, |a k p.1| ≤ (M * (1 + L) + (M + 4 * M * D)) * w p.1 := by
    intro k p hp
    have hr := hp.1
    have hη1 : |η k p.1| ≤ 1 := by
      simp only [hηdef, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hS01 _)).trans (hS01 _)
    have h1 : |a k p.1| ≤ |ψ p.1| := by
      simp only [hadef, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hη1
    have h2 : M * (p.1 - r₁) ≤ M * ((1 + L) * w p.1) := mul_le_mul_of_nonneg_left (hwl p.1 hr) hM0
    have h3 : 0 ≤ (M + 4 * M * D) * w p.1 := mul_nonneg (by positivity) (hwn p.1 hr)
    nlinarith [hleft p.1 hr]
  -- The same constant bounds `|deriv (a k) p.1|`: where `deriv S` is not zero,
  -- `|ψ p.1| ≤ M * (2 * δ k)`, which absorbs the factor `1 / δ k`.
  have hdb : ∀ k, ∀ p ∈ Icc r₁ r₂ ×ˢ Icc z₁ z₂, |deriv (a k) p.1| ≤ M * (1 + L) + (M + 4 * M * D) := by
    intro k p hp
    have hr := hp.1
    rw [hderiv]
    have hη1 : |η k p.1| ≤ 1 := by
      simp only [hηdef, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hS01 _)).trans (hS01 _)
    have e1 : |deriv ψ p.1 * η k p.1| ≤ M := by
      rw [abs_mul]
      have := (hMψ p.1 hr).trans (le_max_left Mψ 0)
      rw [Real.norm_eq_abs] at this
      exact (mul_le_mul this hη1 (abs_nonneg _) hM0).trans (by rw [mul_one])
    have e2 := abs_mul_mul_one_div_mul_le (p := ψ p.1) (s := deriv S ((p.1 - r₁) / δ k - 1)) (q := S ((r₂ - p.1) / δ k - 1))
      (hδ k) (hS01 _) (by simpa using hD _) (fun hs0 => by
        have hin : (p.1 - r₁) / δ k - 1 ∈ Icc (0 : ℝ) 1 := by
          by_contra hn; exact hs0 (deriv_smoothTransition_zero_of_lt_or_lt (by simpa only [mem_Icc, not_and_or, not_le] using hn))
        have : p.1 - r₁ ≤ 2 * δ k := by
          have := hin.2
          rw [sub_le_iff_le_add, div_le_iff₀ (hδ k)] at this
          linarith
        exact (hleft p.1 hr).trans (mul_le_mul_of_nonneg_left this hM0)) hM0 hD0
    have e3 := abs_mul_mul_one_div_mul_le (p := ψ p.1) (s := deriv S ((r₂ - p.1) / δ k - 1)) (q := S ((p.1 - r₁) / δ k - 1))
      (hδ k) (hS01 _) (by simpa using hD _) (fun hs0 => by
        have hin : (r₂ - p.1) / δ k - 1 ∈ Icc (0 : ℝ) 1 := by
          by_contra hn; exact hs0 (deriv_smoothTransition_zero_of_lt_or_lt (by simpa only [mem_Icc, not_and_or, not_le] using hn))
        have : r₂ - p.1 ≤ 2 * δ k := by
          have := hin.2
          rw [sub_le_iff_le_add, div_le_iff₀ (hδ k)] at this
          linarith
        exact (hright p.1 hr).trans (mul_le_mul_of_nonneg_left this hM0)) hM0 hD0
    have hML : 0 ≤ M * (1 + L) := mul_nonneg hM0 (by linarith)
    calc _ ≤ |deriv ψ p.1 * η k p.1| + (|ψ p.1 * (deriv S ((p.1 - r₁) / δ k - 1) * (1 / δ k) *
            S ((r₂ - p.1) / δ k - 1))| + |ψ p.1 * (deriv S ((r₂ - p.1) / δ k - 1) * (1 / δ k) *
            S ((p.1 - r₁) / δ k - 1))|) := (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
      _ ≤ M + (2 * M * D + 2 * M * D) := add_le_add e1 (add_le_add e2 e3)
      _ ≤ _ := by linarith
  have hnull : ∀ c : ℝ, ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ c := by
    intro c
    have h : (volume : Measure (ℝ × ℝ)) ({c} ×ˢ univ) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with p hp
    exact fun hc => hp ⟨hc, trivial⟩
  -- For `r ∈ Ioo r₁ r₂` and `k` large, `a k` equals `ψ` near `r`.
  have hev : ∀ r ∈ Ioo r₁ r₂, ∀ᶠ k in atTop, a k =ᶠ[𝓝 r] ψ := by
    intro r hr
    have hε : 0 < min (r - r₁) (r₂ - r) := lt_min (by linarith [hr.1]) (by linarith [hr.2])
    obtain ⟨N, hN⟩ := exists_nat_gt (3 * L / min (r - r₁) (r₂ - r))
    refine eventually_atTop.2 ⟨N, fun k hk => ?_⟩
    have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : 3 * δ k < min (r - r₁) (r₂ - r) := by
      simp only [hδdef]
      rw [div_lt_iff₀ hε] at hN
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    have hm1 := min_le_left (r - r₁) (r₂ - r)
    have hm2 := min_le_right (r - r₁) (r₂ - r)
    have hd := hδ k
    filter_upwards [Metric.ball_mem_nhds r hd] with y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have u1 : 1 ≤ (y - r₁) / δ k - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hd]; linarith
    have u2 : 1 ≤ (r₂ - y) / δ k - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hd]; linarith
    simp only [hadef, hηdef, hSdef, Real.smoothTransition.one_of_one_le u1,
      Real.smoothTransition.one_of_one_le u2, mul_one]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (ht.continuousOn (s := Icc z₁ z₂))
  have hC0 : 0 ≤ M * (1 + L) + (M + 4 * M * D) := by
    have : 0 ≤ 1 + L := by linarith
    positivity
  -- Now `limit_zero` passes to the limit in `hzero`: `hab` and `hdb` are the bounds, and `a k p.1`,
  -- `deriv (a k) p.1` converge almost everywhere by `hev`.
  refine limit_zero (measurableSet_Icc.prod measurableSet_Icc) hC0 hFr hgr hgm (fun p hp => hwn p.1 hp.1) ht
    (B := B) (fun p hp => by simpa using hB p.2 hp.2) a (fun k => deriv (a k)) ψ (deriv ψ)
    (fun k => (ha1 k).continuous) (fun k => (ha1 k).continuous_deriv le_rfl) hab hdb ?_ hzero
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc), ae_restrict_of_ae (hnull r₁),
    ae_restrict_of_ae (hnull r₂)] with p hp h1 h2
  have hr : p.1 ∈ Ioo r₁ r₂ := ⟨lt_of_le_of_ne hp.1.1 (Ne.symm h1), lt_of_le_of_ne hp.1.2 h2⟩
  have hk := hev p.1 hr
  exact ⟨tendsto_const_nhds.congr' (hk.mono fun k hk' => hk'.eq_of_nhds.symm),
    tendsto_const_nhds.congr' (hk.mono fun k hk' => hk'.deriv_eq.symm)⟩

end Generic

end Breakdown.CellCert.CellAnalysis.ModeRadialWeakInternal

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert
open Breakdown.CellCert.CellAnalysis.ModeRadialWeakInternal

theorem modeRadialWeak : ModeRadialWeakStatement := by
  intro K hK m v G H hs n a
  have hG2 : MemLp G 2 volume := SteadyCert.memLp_grad hs.measurable_gradient hs.gradient_two
  have hGl : LocallyIntegrable G volume := hG2.locallyIntegrable (by norm_num)
  have hF := vel_on (m := m) hs.velocity_six n a
  have hg := grad_on (m := m) hGl n a
  have hW : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, 0 < p.1) →
      ∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * modeVec m n v p.1 p.2 a =
        -∫ p, (ψ p : ℂ) * gradMode m n G a 0 p :=
    fun ψ h1 h2 h3 => (CellFormula.modeWeakIdentity m v G H hs n a ψ h1 h2 h3).1
  have h0 : 0 ≤ K.r₁ := hK.r_order.1
  have h12 : K.r₁ < K.r₂ := hK.r_order.2
  have hz0 : 0 ≤ K.z₁ := hK.z_order.1
  have hsub : K.rect ⊆ Icc 0 K.r₂ ×ˢ Icc (-K.z₂) K.z₂ := fun p hp =>
    ⟨⟨h0.trans hp.1.1, hp.1.2⟩, ⟨by linarith [hp.2.1, hp.2.2], hp.2.2⟩⟩
  have hFr : IntegrableOn (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) K.rect :=
    IntegrableOn.mono_set (hF K.r₂ K.z₂) hsub
  have hgr := LowEntry.Internal.gradMode_int K hK m n hs.measurable_gradient hs.gradient_two a 0
  refine ⟨hFr, hgr, ?_⟩
  intro ψ hψ hψ1 hψ2 t ht
  have hgm : AEStronglyMeasurable (fun p : ℝ × ℝ => gradMode m n G a 0 p) (volume.restrict K.rect) :=
    (grad_meas hs.measurable_gradient n a K.r₂ K.z₂).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hwpos : ∀ r, 0 < r → 0 < K.lineWeight r := by
    intro r hr
    simp only [CellBox.lineWeight]
    split_ifs <;> linarith
  have hwn : ∀ r ∈ Icc K.r₁ K.r₂, 0 ≤ K.lineWeight r := by
    intro r hr
    simp only [CellBox.lineWeight]
    split_ifs <;> linarith [hr.1]
  have hwl : ∀ r ∈ Icc K.r₁ K.r₂, r - K.r₁ ≤ (1 + (K.r₂ - K.r₁)) * K.lineWeight r := by
    intro r hr
    simp only [CellBox.lineWeight]
    split_ifs with h
    · rw [h, sub_zero]
      have : 0 ≤ r := h0.trans hr.1
      nlinarith
    · linarith [hr.2]
  exact rect_psi hF hg hW h0 h12 (lineWeight_cont K) hwpos hwn hwl hFr hgr hgm hψ hψ1 hψ2 ht

end Breakdown.CellCert.CellAnalysis
