/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.EnergyHeightParts
public import NavierStokes.Unforced.FracCell.ModeHeightLine
public import NavierStokes.Unforced.FracCell.CylModeWeak
public import NavierStokes.Unforced.FracCell.LowEntry
public import NavierStokes.Unforced.FracCell.ModeHeightAxis
public import PDE.Analysis.Calculus.FDeriv
public import PDE.Analysis.MeasureTheory.Integrability
public import PDE.Analysis.MeasureTheory.Integral
public import PDE.Analysis.MeasureTheory.Product
public import PDE.Analysis.MeasureTheory.Product.IteratedIntegral

/-!
# The height derivative of a gradient mode is a mode of the second derivative, weakly

## Motivation

The energy of one cell is estimated through the angular modes of the gradient of a field and
their derivatives in the half plane. This module proves that, on the rectangle of a cell,
the derivative in `z` of a mode of the gradient is the corresponding mode of the second
derivative, tested against products `t(r) s(z)` with `s` vanishing at the two heights. It
serves the analogue with fractional dissipation (question `unforced`), in the bound for one
cell, and through `NavierStokes.Unforced.CertCell.LocalHeightWeak` also the cell layer of the
unforced equations.

## The idea

For a field of second order `(v, G, H)`, `H` is the weak derivative of `G` on `ℝ³`. Taking
angular modes on circles about the axis turns this into a weak identity in the half plane
against smooth test functions `ψ` with compact support in `r > 0`:
`∫ ∂_z ψ · Ĝ_{ab} = -∫ ψ · Ĥ_{ab,z}` (`NavierStokes.Unforced.FracCell.CylModeWeak`). With
`ψ = r φ(r) χ(z)` this is a weak identity for the weighted modes `F = r Ĝ_{ab}` and
`D = r Ĥ_{ab,z}`, which are integrable on bounded sets. A slicing argument gives, for almost
every `r > 0`, the one dimensional statement: for `s` of class `C¹` with
`s(z₁) = s(z₂) = 0`, `∫_{z₁}^{z₂} (s D + s' F) dz = 0`. The one dimensional step uses that a
locally integrable `C` with `∫ χ' C = -∫ χ B` for all test functions `χ` differs from a
primitive of `B` by a constant. Integrating in `r` against a continuous weight gives the
claim. At the axis the weight `t` must have the form `r t₀(r)`, which supplies the factor
`r`; away from the axis one divides by `r`.

## Main results

* **all** `Breakdown.CellCert.CellEnergy.heightModeWeak`: the proposition
  `HeightModeWeakStatement`. For every field of second order `(v, G, H)`, valid box `K`,
  mode `n` and components `a`, `b`, the pair `gradMode m n G a b`,
  `heightGradMode m n H a b` is a `HeightWeakPair K`: for continuous `t`, `s` (with
  `t r = r * t₀ r` for a continuous `t₀` if the box touches the axis) the products with
  `t(r) s(z)` are integrable on `K.rect`, and if `s` is `C¹` with `s K.z₁ = s K.z₂ = 0` then
  `∫_rect t s · Ĥ = -∫_rect t s' · Ĝ`.
* **all** `Breakdown.FracInternal.HeightModeWeak.weak_smooth`,
  `Breakdown.FracInternal.HeightModeWeak.prod_weak`: the weak identity for the modes of a
  field of second order against a smooth `ψ` supported in `r > 0`, and its form for the
  weighted modes against products.
* **all** `Breakdown.FracInternal.HeightModeWeak.weighted_modes`: `r Ĝ_{ab}` and
  `r Ĥ_{ab,z}` are integrable on `[0, R] × [-Z, Z]`.
* **general lemma** `PDE.Analysis.setIntegral_prod_eq_integral_integral` (in `PDE.Analysis.MeasureTheory.Product`),
  `PDE.Analysis.setIntegral_prod_eq_integral_integral_symm` (in `PDE.Analysis.MeasureTheory.Product`): an integral over a product set is
  an iterated integral, in either order.
* **general lemma** `Breakdown.FracInternal.HeightModeWeak.weight_split`: a continuous weight `t`
  that is `r t₀(r)` at the axis, or any continuous weight away from the axis, is `r T(r)` on
  `[K.r₁, K.r₂]` with `T` continuous.
* **construction** `Breakdown.FracInternal.HeightModeWeak.colQ`: the linear functional
  `M ↦ ⟨M e_b, e_a⟩` in the frame of a point `q` of the plane, smooth in `q`
  (`Breakdown.FracInternal.HeightModeWeak.colQ_smooth`).

There are 25 further lemmas on integrability, on columns of matrix fields and on the frame.

## Relations

The statement and the notion `HeightWeakPair` are in
`NavierStokes.Unforced.FracCell.EnergyHeightParts`. The proof uses
`NavierStokes.Unforced.FracCell.CylModeWeak`, `NavierStokes.Unforced.FracCell.ModeHeightAxis`
and `NavierStokes.Unforced.FracCell.LowEntry`.
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` uses the theorem, and
`NavierStokes.Unforced.CertCell.LocalHeightWeak` uses the lemmas for fields that are of
second order only locally.

The module uses the shared lemmas `PDE.Analysis.setIntegral_smul_add_deriv_smul_eq_zero` of
`PDE.Analysis.MeasureTheory.Integral`, and `PDE.Analysis.ae_slice_weak_deriv_integral_eq_zero` of
`PDE.Analysis.MeasureTheory.Product.IteratedIntegral`.

## What stays open

Nothing: the statement is proved for every field of second order and every valid box.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory Set

noncomputable section

namespace Breakdown.FracInternal.HeightModeWeak

open Breakdown.CellCert.CellAnalysis.Internal.ModeHeightLine

end Breakdown.FracInternal.HeightModeWeak

namespace Breakdown.FracInternal.HeightModeWeak

open Breakdown.CellCert Breakdown.CellCert.CellAnalysis Breakdown.SteadyCert

end Breakdown.FracInternal.HeightModeWeak

namespace Breakdown.FracInternal.HeightModeWeak

open Breakdown.CellCert Breakdown.CellCert.CellAnalysis Breakdown.SteadyCert Breakdown.CellCert.CellFormula

def unitAt (q : ℝ × ℝ) : Fin 3 → Space :=
  ![EuclideanSpace.single 0 q.1 + EuclideanSpace.single 1 q.2,
    EuclideanSpace.single 0 (-q.2) + EuclideanSpace.single 1 q.1, axialUnit]

theorem unitAt_circle (θ : ℝ) : unitAt (Real.cos θ, Real.sin θ) = frameUnit θ := rfl

def angQ (a : Fin 3) (q : ℝ × ℝ) : Space →L[ℝ] ℝ :=
  ∑ k : Fin 3, unitAt q a k • EuclideanSpace.proj k

theorem angQ_circle (a : Fin 3) (θ : ℝ) (u : Space) :
    angQ a (Real.cos θ, Real.sin θ) u = inner ℝ u (frameUnit θ a) := by
  simp [angQ, unitAt_circle, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem unitAt_coord_smooth (a k : Fin 3) : ContDiff ℝ ∞ (fun q : ℝ × ℝ => unitAt q a k) := by
  fin_cases a <;> fin_cases k <;>
    simp [unitAt, axialUnit] <;>
    first | exact contDiff_const | exact contDiff_fst | exact contDiff_snd | exact contDiff_snd.neg

theorem unitAt_smooth (a : Fin 3) : ContDiff ℝ ∞ (fun q : ℝ × ℝ => unitAt q a) :=
  (contDiff_piLp 2).2 fun k => unitAt_coord_smooth a k

theorem angQ_smooth (a : Fin 3) : ContDiff ℝ ∞ (angQ a) := by
  unfold angQ
  exact ContDiff.sum fun k _ => (unitAt_coord_smooth a k).smul contDiff_const

/-- The linear functional `M ↦ ⟨M (unitAt q b), unitAt q a⟩` for a point `q` of the plane. For
`q = (cos θ, sin θ)` the vectors `unitAt q` are the frame `(e_r, e_θ, e_z)` at the angle `θ`. It is
smooth in `q` (`Breakdown.FracInternal.HeightModeWeak.colQ_smooth`). -/
def colQ (a b : Fin 3) (q : ℝ × ℝ) : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  (angQ a q).comp (ContinuousLinearMap.apply ℝ Space (unitAt q b))

theorem colQ_smooth (a b : Fin 3) : ContDiff ℝ ∞ (colQ a b) :=
  (angQ_smooth a).clm_comp ((ContinuousLinearMap.apply ℝ Space).contDiff.comp (unitAt_smooth b))

theorem colQ_circle (a b : Fin 3) (θ : ℝ) (M : Space →L[ℝ] Space) :
    colQ a b (Real.cos θ, Real.sin θ) M = inner ℝ (M (frameUnit θ b)) (frameUnit θ a) := by
  simp only [colQ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [angQ_circle, unitAt_circle]

theorem memLp_col {G : Space → (Space →L[ℝ] Space)} (hm : AEStronglyMeasurable G volume)
    (hi : Integrable (fun y => entrySq (G y))) (j : Fin 3) : MemLp (fun y => G y (unitVector j)) 2 volume := by
  have hmj : AEStronglyMeasurable (fun y => G y (unitVector j)) volume :=
    hm.apply_continuousLinearMap (unitVector j)
  refine (memLp_two_iff_integrable_sq_norm hmj).2 (hi.mono' (hmj.norm.pow 2) (Filter.Eventually.of_forall fun y => ?_))
  simp only [Real.norm_eq_abs, abs_pow, sq_abs]
  unfold entrySq
  exact Finset.single_le_sum (f := fun i => ‖G y (unitVector i)‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)

theorem weak_smooth {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H) (n : ℤ) (a b : Fin 3)
    (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hpos : ∀ p ∈ tsupport ψ, 0 < p.1) :
    ∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * gradMode m n G a b p =
      -∫ p, (ψ p : ℂ) * modeThird m n H a b 2 p := by
  have hGc : ∀ j, LocallyIntegrable (fun y => G y (unitVector j)) volume := fun j =>
    (memLp_col hs.measurable_gradient hs.gradient_two j).locallyIntegrable (by norm_num)
  have hG : LocallyIntegrable G volume := loc_of_cols hs.measurable_gradient hGc
  have hHc : ∀ j, LocallyIntegrable (fun y => H y (unitVector j)) volume := fun j =>
    loc_of_cols (hs.measurable_second.apply_continuousLinearMap (unitVector j)) fun i =>
      (memLp_col2 hs.measurable_second hs.second_two j i).locallyIntegrable (by norm_num)
  have hweakG : ∀ φ : Space → ℝ, IsTestScalar φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) • G y = -∫ y, φ y • H y (unitVector j) := by
    intro φ hφ j
    have hd : Continuous (fun y => fderiv ℝ φ y (unitVector j)) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have i1 : Integrable (fun y => fderiv ℝ φ y (unitVector j) • G y) volume :=
      hG.integrable_smul_left_of_hasCompactSupport hd (hφ.2.fderiv_apply (𝕜 := ℝ) _)
    have i2 : Integrable (fun y => φ y • H y (unitVector j)) volume :=
      (hHc j).integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2
    have key : ∀ i, (∫ y, fderiv ℝ φ y (unitVector j) • G y) (unitVector i) =
        (-∫ y, φ y • H y (unitVector j)) (unitVector i) := by
      intro i
      rw [neg_apply, ContinuousLinearMap.integral_apply i1, ContinuousLinearMap.integral_apply i2]
      simpa using hs.weak_second φ hφ i j
    refine ContinuousLinearMap.ext fun u => ?_
    rw [vec_expand u]
    simp only [map_sum, map_smul, key]
  have hgm : ∀ p : ℝ × ℝ, gradMode m n G a b p = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
        (colQ a b (Real.cos θ, Real.sin θ) (G (cylPoint p.1 θ p.2)) : ℂ) := by
    intro p
    simp only [gradMode, modeMat, colQ_circle]
    rfl
  have hth : ∀ p : ℝ × ℝ, modeThird m n H a b 2 p = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
        (colQ a b (Real.cos θ, Real.sin θ) (H (cylPoint p.1 θ p.2) axialUnit) : ℂ) := by
    intro p
    simp only [modeThird, colQ_circle]
    rfl
  simp only [hth, hgm]
  have : CompleteSpace (Space →L[ℝ] Space) := complete_of_proper
  exact integral_mul_const_mul_eq_neg _ (cylModeWeak (Space →L[ℝ] Space) G H hG hHc hweakG (colQ a b) (colQ_smooth a b) m n ψ
    hψ hc hpos).2

theorem weighted_modes {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H) (n : ℤ) (a b : Fin 3)
    (R Z : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * gradMode m n G a b p) (Icc 0 R ×ˢ Icc (-Z) Z) ∧
      IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * modeThird m n H a b 2 p) (Icc 0 R ×ˢ Icc (-Z) Z) := by
  have hGl : LocallyIntegrable G volume := loc_of_cols hs.measurable_gradient fun j =>
    (memLp_col hs.measurable_gradient hs.gradient_two j).locallyIntegrable (by norm_num)
  have hHl : LocallyIntegrable (fun y => H y axialUnit) volume :=
    loc_of_cols (hs.measurable_second.apply_continuousLinearMap (unitVector 2)) fun i =>
      (memLp_col2 hs.measurable_second hs.second_two 2 i).locallyIntegrable (by norm_num)
  have w1 := FracInternal.ModeHeightAxis.weighted_int R Z hGl (LowEntry.Internal.gradKernel m n a b)
    (LowEntry.Internal.gradKernel_cont m n a b) (LowEntry.Internal.gradKernel_bound m n a b)
  have w2 := FracInternal.ModeHeightAxis.weighted_int R Z hHl (LowEntry.Internal.gradKernel m n a b)
    (LowEntry.Internal.gradKernel_cont m n a b) (LowEntry.Internal.gradKernel_bound m n a b)
  have hthird : ∀ p, modeThird m n H a b 2 p = gradMode m n (fun y => H y axialUnit) a b p := fun p => rfl
  constructor
  · have e : (fun p : ℝ × ℝ => (p.1 : ℂ) * gradMode m n G a b p) = fun p => (1 / (2 * Real.pi) : ℂ) *
        ((p.1 : ℂ) * ∫ θ in Ioo (-Real.pi) Real.pi, LowEntry.Internal.gradKernel m n a b θ (G (cylPoint p.1 θ p.2))) := by
      funext p; rw [LowEntry.Internal.gradMode_eq]; ring
    rw [e]
    exact w1.const_mul _
  · have e : (fun p : ℝ × ℝ => (p.1 : ℂ) * modeThird m n H a b 2 p) = fun p => (1 / (2 * Real.pi) : ℂ) *
        ((p.1 : ℂ) * ∫ θ in Ioo (-Real.pi) Real.pi,
          LowEntry.Internal.gradKernel m n a b θ (H (cylPoint p.1 θ p.2) axialUnit)) := by
      funext p; rw [hthird, LowEntry.Internal.gradMode_eq]; ring
    rw [e]
    exact w2.const_mul _

theorem prod_weak {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H) (n : ℤ) (a b : Fin 3)
    (φ χ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioi 0)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∫ p, ((φ p.1 * deriv χ p.2 : ℝ) : ℂ) * ((p.1 : ℂ) * gradMode m n G a b p) =
      -∫ p, ((φ p.1 * χ p.2 : ℝ) : ℂ) * ((p.1 : ℂ) * modeThird m n H a b 2 p) := by
  set u : ℝ → ℝ := fun r => φ r * r with hu_def
  have hu : ContDiff ℝ ∞ u := hφ.mul contDiff_id
  have hus : tsupport u ⊆ tsupport φ := tsupport_mul_subset_left
  have huc : HasCompactSupport u := hφc.mul_right
  set ψ : ℝ × ℝ → ℝ := fun q => u q.1 * χ q.2 with hψ_def
  have hψ : ContDiff ℝ ∞ ψ := (hu.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have hψsub : tsupport ψ ⊆ tsupport u ×ˢ tsupport χ := by
    refine closure_minimal (fun q hq => ?_) ((isClosed_tsupport _).prod (isClosed_tsupport _))
    have hq' : u q.1 * χ q.2 ≠ 0 := hq
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hq'), subset_tsupport _ (right_ne_zero_of_mul hq')⟩
  have hψc : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (huc.isCompact.prod hχc.isCompact) (fun q hq => ?_)
    by_contra hne
    exact hq (hψsub (subset_tsupport _ hne))
  have hpos : ∀ p ∈ tsupport ψ, 0 < p.1 := fun p hp => hφs (hus (hψsub hp).1)
  have key := weak_smooth hs n a b ψ hψ hψc hpos
  have e1 : (fun p : ℝ × ℝ => ((φ p.1 * deriv χ p.2 : ℝ) : ℂ) * ((p.1 : ℂ) * gradMode m n G a b p)) =
      fun p => ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * gradMode m n G a b p := by
    funext p
    rw [hψ_def, fderiv_fst_mul_snd_apply_zero_one_of_contDiff hu hχ p, hu_def]
    push_cast
    ring
  have e2 : (fun p : ℝ × ℝ => ((φ p.1 * χ p.2 : ℝ) : ℂ) * ((p.1 : ℂ) * modeThird m n H a b 2 p)) =
      fun p => (ψ p : ℂ) * modeThird m n H a b 2 p := by
    funext p
    simp only [hψ_def, hu_def]
    push_cast
    ring
  rw [e1, e2]
  exact key

/-- A continuous weight `t` is `r T(r)` on `[K.r₁, K.r₂]` with `T` continuous, if `0 < K.r₁` or if
`t r = r * t₀ r` for all `r` with `t₀` continuous. -/
theorem weight_split (K : CellBox) (t : ℝ → ℝ) (ht : Continuous t)
    (hax : 0 < K.r₁ ∨ ∃ t₀ : ℝ → ℝ, Continuous t₀ ∧ ∀ r, t r = r * t₀ r) :
    ∃ T : ℝ → ℝ, Continuous T ∧ ∀ r ∈ Icc K.r₁ K.r₂, t r = r * T r := by
  rcases hax with h | ⟨t₀, h0, h1⟩
  · refine ⟨fun r => t r / max r K.r₁, ht.div (continuous_id.max continuous_const)
      (fun r => (lt_of_lt_of_le h (le_max_right _ _)).ne'), fun r hr => ?_⟩
    have hr0 : r ≠ 0 := (lt_of_lt_of_le h hr.1).ne'
    simp only
    rw [max_eq_left hr.1]
    field_simp
  · exact ⟨t₀, h0, fun r _ => h1 r⟩

end Breakdown.FracInternal.HeightModeWeak

namespace Breakdown.CellCert.CellEnergy

open CellAnalysis SteadyCert FracInternal.HeightModeWeak

theorem heightModeWeak : HeightModeWeakStatement := by
  intro m v G H hs K hK n a b t s ht hsc hax
  obtain ⟨T, hT, hTt⟩ := weight_split K t ht hax
  set Fw : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * gradMode m n G a b p with hFw
  set Dw : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * heightGradMode m n H a b p with hDw
  have hF : ∀ R Z : ℝ, IntegrableOn Fw (Icc 0 R ×ˢ Icc (-Z) Z) := fun R Z => (weighted_modes hs n a b R Z).1
  have hD : ∀ R Z : ℝ, IntegrableOn Dw (Icc 0 R ×ˢ Icc (-Z) Z) := fun R Z => (weighted_modes hs n a b R Z).2
  have hrect : K.rect ⊆ Icc 0 K.r₂ ×ˢ Icc (-K.z₂) K.z₂ := fun p hp => by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := (hp : p ∈ Icc K.r₁ K.r₂ ×ˢ Icc K.z₁ K.z₂)
    exact ⟨⟨hK.r_order.1.trans h1, h2⟩, ⟨by linarith [hK.z_order.1], h4⟩⟩
  have hRc : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc
  have hRm : MeasurableSet K.rect := measurableSet_Icc.prod measurableSet_Icc
  have hFr : IntegrableOn Fw K.rect := (hF _ _).mono_set hrect
  have hDr : IntegrableOn Dw K.rect := (hD _ _).mono_set hrect
  have conv : ∀ (k : ℝ → ℝ) (W : ℝ × ℝ → ℂ), Set.EqOn (fun p : ℝ × ℝ => ((t p.1 * k p.2 : ℝ) : ℂ) * W p)
      (fun p => ((T p.1 * k p.2 : ℝ) : ℂ) * ((p.1 : ℂ) * W p)) K.rect := by
    intro k W p hp
    simp only
    rw [hTt p.1 hp.1]
    push_cast
    ring
  have int_of : ∀ (k : ℝ → ℝ), Continuous k → ∀ W : ℝ × ℝ → ℂ,
      IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * W p) K.rect →
      IntegrableOn (fun p : ℝ × ℝ => ((t p.1 * k p.2 : ℝ) : ℂ) * W p) K.rect := by
    intro k hk W hW
    refine (hW.continuousOn_mul (Complex.continuous_ofReal.comp
      ((hT.comp continuous_fst).mul (hk.comp continuous_snd))).continuousOn hRc).congr_fun ?_ hRm
    intro p hp
    exact (conv k W hp).symm
  refine ⟨int_of s hsc _ hFr, int_of s hsc _ hDr, fun hs1 hs0 hs2 => ?_⟩
  have hdsc : Continuous (deriv s) := hs1.continuous_deriv le_rfl
  have hw : ∀ φ χ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ p, ((φ p.1 * deriv χ p.2 : ℝ) : ℂ) * Fw p = -∫ p, ((φ p.1 * χ p.2 : ℝ) : ℂ) * Dw p :=
    fun φ χ h1 h2 h3 h4 h5 => prod_weak hs n a b φ χ h1 h2 h3 h4 h5
  have hz := ae_slice_weak_deriv_integral_eq_zero hF hD hw hK.z_order.2.le s hs1 hs0 hs2
  have iD : IntegrableOn (fun p : ℝ × ℝ => ((T p.1 * s p.2 : ℝ) : ℂ) * Dw p) K.rect :=
    hDr.continuousOn_mul (Complex.continuous_ofReal.comp
      ((hT.comp continuous_fst).mul (hsc.comp continuous_snd))).continuousOn hRc
  have iF : IntegrableOn (fun p : ℝ × ℝ => ((T p.1 * deriv s p.2 : ℝ) : ℂ) * Fw p) K.rect :=
    hFr.continuousOn_mul (Complex.continuous_ofReal.comp
      ((hT.comp continuous_fst).mul (hdsc.comp continuous_snd))).continuousOn hRc
  rw [setIntegral_congr_fun hRm (conv s _), setIntegral_congr_fun hRm (conv (deriv s) _)]
  apply eq_neg_of_add_eq_zero_left
  have iDF : IntegrableOn (fun p : ℝ × ℝ => ((T p.1 * s p.2 : ℝ) : ℂ) * Dw p +
      ((T p.1 * deriv s p.2 : ℝ) : ℂ) * Fw p) K.rect := iD.add iF
  rw [← integral_add iD iF, CellBox.rect, setIntegral_prod_eq_integral_integral iDF]
  have hae : ∀ᵐ r ∂(volume.restrict (Ioc K.r₁ K.r₂)),
      (∫ z in Icc K.z₁ K.z₂, (((T r * s z : ℝ) : ℂ) * Dw (r, z) + ((T r * deriv s z : ℝ) : ℂ) * Fw (r, z))) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hz] with r hr hmem
    have h0 := hr (lt_of_le_of_lt hK.r_order.1 hmem.1)
    have e : (fun z => ((T r * s z : ℝ) : ℂ) * Dw (r, z) + ((T r * deriv s z : ℝ) : ℂ) * Fw (r, z)) =
        fun z => (T r : ℂ) * (((s z : ℝ) : ℂ) * Dw (r, z) + ((deriv s z : ℝ) : ℂ) * Fw (r, z)) := by
      funext z; push_cast; ring
    rw [e, integral_const_mul, h0, mul_zero]
  rw [integral_Icc_eq_integral_Ioc]
  exact integral_eq_zero_of_ae hae

end Breakdown.CellCert.CellEnergy
