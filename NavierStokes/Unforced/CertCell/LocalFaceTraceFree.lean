/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalFieldDefs2
public import NavierStokes.Unforced.CertCell.LocalModeIntegrable
public import NavierStokes.Unforced.CertCell.LocalRelationsB
public import PDE.Analysis.MeasureTheory.AlmostEverywhere
public import PDE.Analysis.Scalar.Definitions

/-!
# The traces of the gradient mode on the faces of a cell add up to zero

A field of second order is divergence free, so on each face of a cell the face moments of the
diagonal entries `G_{00}`, `G_{11}`, `G_{22}` of the gradient mode cancel. The main result is
`Breakdown.CertCell.LocalField.localFaceTraceFree`: for a cell layout and a locally admissible
field, the three radial face moments against a polynomial add up to zero, and so do the three height
face moments. For the face index `i = 0` the cell must not touch the axis.
`NavierStokes.Unforced.CertCell.LocalStrainFace` uses the theorem, and
`NavierStokes.Unforced.CertCell.RowsMatchNormalHeight` and
`NavierStokes.Unforced.CertCell.RowsMatchNormalRadial` use `grad_trace_zero` and `third_trace_zero`.

## Motivation

A field of second order is divergence free, so the trace of its gradient vanishes. On the
faces of a cell this gives one linear relation between the strain moments: the face moments
of the diagonal entries `G_{00}`, `G_{11}`, `G_{22}` add up to zero. The module proves this
for local fields, the proposition `LocalFaceTraceFreeStatement`. It serves the cell
calculus of the cell layer (question `unforced`).

## The idea

The divergence condition says that `∑_a ⟨G e_a, e_a⟩ = 0` almost everywhere. The trace is
invariant under the rotation of the frame, so the sum of the diagonal entries of the
gradient mode is zero almost everywhere on the rectangle. Differentiating the condition
weakly gives the same for the second derivative: `∑_a T_{aac} = 0` for each direction `c`.
A face moment is an integral over the cell of a combination of the mode and of its normal
derivative, so the sum over `a` of the face moments of `(G_{aa}, T_{aac})` is the integral
of zero. Integrability of the modes, with the line weight for the second derivative, lets
the sum pass inside the integral.

## Main results

* **all** `Breakdown.CertCell.LocalField.localFaceTraceFree`: the proposition
  `LocalFaceTraceFreeStatement`: for a cell layout, a locally admissible field, a face index
  `i` and a polynomial `t`, the sum over `a` of the radial face moments of
  `(G_{aa}, T_{aa0})` is zero (for the inner face only if `r₁ ≠ 0`), and the sum over `a` of
  the height face moments of `(G_{aa}, T_{aa2})` is zero.
* **all** `Breakdown.CertCell.LocalField.localFaceHeightTraceFree`: the statement for the
  height faces alone.
* **all** `Breakdown.CertCell.LocalField.Internal.FaceTraceFree.grad_trace_zero`,
  `Breakdown.CertCell.LocalField.Internal.FaceTraceFree.third_trace_zero`: for a local field
  and a valid cell box, `∑_a gradMode a a = 0` and `∑_a modeThird a a c = 0` almost
  everywhere on the rectangle.
* **all** `Breakdown.CertCell.LocalField.Internal.FaceTraceFree.second_trace_zero`: for
  almost every `y`, `∑_i ⟨H(e_j, e_i), e_i⟩ = 0`.
* **all** `Breakdown.CertCell.LocalField.Internal.FaceTraceFree.third_weighted_int`,
  `Breakdown.CertCell.LocalField.Internal.FaceTraceFree.grad_rect_int`: the line weight
  times `modeThird a b c`, and `gradMode a b`, are integrable on the rectangle.

There are 3 further declarations, on the local integrability of the gradient and of the
second derivative and on the integrability of the gradient mode on a cell at the axis.

## Relations

The module uses the lemmas `radial_zero` and `height_zero` of
`NavierStokes.Unforced.FracCell.StrainFaceFaceTraceFree` (through
`NavierStokes.Unforced.CertCell.LocalFieldDefs2`), and
`NavierStokes.Unforced.CertCell.LocalModeIntegrable` and
`NavierStokes.Unforced.CertCell.LocalRelationsB`. `localFaceTraceFree` and
`localFaceHeightTraceFree` are used in `NavierStokes.Unforced.CertCell.LocalStrainFace`; the
trace lemmas in `NavierStokes.Unforced.CertCell.RowsMatchNormalHeight` and
`NavierStokes.Unforced.CertCell.RowsMatchNormalRadial`.

## What stays open

Nothing: the propositions are proved for every locally admissible field.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace Breakdown.CertCell.LocalField.Internal.FaceTraceFree

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula Real
open CellCert.CellFormula.Internal.StrainFaceFaceTraceFree

theorem gradient_column_locInt {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (h : IsLocalSecondOrderField v G H) (j : Fin 3) :
    LocallyIntegrable (fun y => G y (unitVector j)) volume := by
  have hm : AEStronglyMeasurable (fun y => G y (unitVector j)) volume :=
    h.measurable_gradient.apply_continuousLinearMap _
  have h2 : MemLp (fun y => G y (unitVector j)) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
    refine h.gradient_two.mono' (hm.norm.pow 2) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact Finset.single_le_sum (f := fun i : Fin 3 => ‖G y (unitVector i)‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)
  exact h2.locallyIntegrable (by norm_num)

/-- For a local field of second order `(v, G, H)` and every `j`, `∑ i, ⟨H y (e_j) (e_i), e_i⟩ = 0`
for almost every `y`, with `e_i = unitVector i`. -/
theorem second_trace_zero {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (h : IsLocalSecondOrderField v G H) (j : Fin 3) :
    ∀ᵐ y ∂volume, ∑ i : Fin 3, inner ℝ (H y (unitVector j) (unitVector i)) (unitVector i) = 0 := by
  have hl : ∀ i : Fin 3, LocallyIntegrable (fun y => H y (unitVector j) (unitVector i)) volume :=
    fun i => (memLp_col2 h.measurable_second h.second_two j i).locallyIntegrable (by norm_num)
  have hli : ∀ i : Fin 3, LocallyIntegrable
      (fun y => inner ℝ (H y (unitVector j) (unitVector i)) (unitVector i)) volume := fun i => by
    refine (hl i).mono (((hl i).aestronglyMeasurable).inner aestronglyMeasurable_const)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    simp [unitVector]
  have hT : LocallyIntegrable
      (fun y => ∑ i : Fin 3, inner ℝ (H y (unitVector j) (unitVector i)) (unitVector i)) volume := by
    simp only [Fin.sum_univ_three]
    exact ((hli 0).add (hli 1)).add (hli 2)
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hT fun ψ hψ hψc => ?_
  have htest : IsTestScalar ψ := ⟨hψ, hψc⟩
  have hdc := smooth_dir_scalar hψ (unitVector j)
  have hds := Breakdown.FundSol.hasCompactSupport_fderiv_apply hψc (unitVector j)
  have hpair : ∀ i : Fin 3, ∫ y, ψ y * inner ℝ (H y (unitVector j) (unitVector i)) (unitVector i) =
      -∫ y, fderiv ℝ ψ y (unitVector j) * inner ℝ (G y (unitVector i)) (unitVector i) := by
    intro i
    have e := congrArg (fun w : Space => inner ℝ w (unitVector i)) (h.weak_second ψ htest i j)
    have hg := (gradient_column_locInt h i).integrable_smul_left_of_hasCompactSupport hdc.continuous hds
    have hh := (hl i).integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
    simp only [inner_neg_left] at e
    rw [real_inner_comm (unitVector i), real_inner_comm (unitVector i), ← integral_inner hg,
      ← integral_inner hh] at e
    simp only [real_inner_smul_right, inner_unit,
      unit_inner'] at e ⊢
    linarith
  have hI : ∀ i : Fin 3,
      Integrable (fun y => ψ y * inner ℝ (H y (unitVector j) (unitVector i)) (unitVector i)) := fun i => by
    have := (hli i).integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
    simpa [smul_eq_mul] using this
  have hJ : ∀ i : Fin 3,
      Integrable (fun y => fderiv ℝ ψ y (unitVector j) * inner ℝ (G y (unitVector i)) (unitVector i)) :=
    fun i => DriftPowerSolenoidalInternal.integrable_pair (gradient_column_locInt h i)
      hdc.continuous hds (unitVector i)
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hI i), Finset.sum_congr rfl (fun i _ => hpair i),
    Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hJ i)]
  have e2 : (fun y => ∑ i : Fin 3, fderiv ℝ ψ y (unitVector j) * inner ℝ (G y (unitVector i)) (unitVector i))
      =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [h.divergence] with y hy
    rw [← Finset.mul_sum, hy, mul_zero]
  rw [integral_congr_ae e2]
  simp

theorem grad_trace_zero (K : CellBox) (hK : IsCellBox K) {m : ℕ} {v : Space → Space}
    {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (h : IsLocalSecondOrderField v G H) (n : ℤ) :
    ∀ᵐ p ∂(volume.restrict K.rect), ∑ a : Fin 3, gradMode m n G a a p = 0 := by
  filter_upwards [ae_restrict_of_ae (localModeTrace m v G H h n), ae_restrict_of_ae ae_fst_ne_zero,
    ae_restrict_mem (CellCert.CellAnalysis.rect_meas K)] with p h1 h2 h3
  exact h1 (lt_of_le_of_ne (le_trans hK.r_order.1 h3.1.1) (Ne.symm h2))

theorem third_trace_zero (K : CellBox) (hK : IsCellBox K) {m : ℕ} {v : Space → Space}
    {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (h : IsLocalSecondOrderField v G H) (n : ℤ) (c : Fin 3) :
    ∀ᵐ p ∂(volume.restrict K.rect), ∑ a : Fin 3, modeThird m n H a a c p = 0 := by
  have hd := CellCert.CellFormula.Internal.PlaneDeleted.cyl_ae (ae_all_iff.2 (second_trace_zero h))
  filter_upwards [circ_int K hK (locSecond h), ae_restrict_of_ae hd] with p hp hdp
  obtain ⟨hpos, hint⟩ := hp
  have hI : ∀ a : Fin 3, Integrable (fun θ => thirdKernel m n a a c θ (H (cylPoint p.1 θ p.2)))
      (volume.restrict (Ioo (-π) π)) := fun a => by
    refine Integrable.mono' hint.norm ?_ (ae_of_all _ fun θ => thirdKernel_bound m n a a c θ _)
    exact (thirdKernel_cont m n a a c).comp_aestronglyMeasurable
      (f := fun θ => (θ, H (cylPoint p.1 θ p.2)))
      (measurable_id.aestronglyMeasurable.prodMk hint.aestronglyMeasurable)
  have e : ∑ a : Fin 3, modeThird m n H a a c p = (1 / (2 * π) : ℂ) *
      ∫ θ in Ioo (-π) π, ∑ a : Fin 3, thirdKernel m n a a c θ (H (cylPoint p.1 θ p.2)) := by
    rw [integral_finsetSum _ (fun a _ => hI a), Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => third_eq m n H a a c p
  rw [e, integral_eq_zero_of_ae, mul_zero]
  filter_upwards [hdp hpos] with θ hθ
  have e2 : ∑ a : Fin 3, thirdKernel m n a a c θ (H (cylPoint p.1 θ p.2)) =
      Complex.exp (-((azimuth m n * θ : ℝ) : ℂ) * Complex.I) *
        ((∑ a : Fin 3, frameThird θ (H (cylPoint p.1 θ p.2)) a a c : ℝ) : ℂ) := by
    simp only [thirdKernel, Complex.ofReal_sum, Finset.mul_sum]
  rw [e2, third_trace]
  simp [hθ]

theorem third_weighted_int (K : CellBox) (hK : IsCellBox K) {m : ℕ} {v : Space → Space}
    {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (h : IsLocalSecondOrderField v G H) (n : ℤ) (a b c : Fin 3) :
    IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * modeThird m n H a b c p) K.rect := by
  have hm := LowEntry.Internal.mode_int K hK (locSecond h) (thirdKernel m n a b c)
    (thirdKernel_cont m n a b c) (thirdKernel_bound m n a b c)
  have e : (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * modeThird m n H a b c p) = fun p =>
      (1 / (2 * π) : ℂ) * ((K.lineWeight p.1 : ℂ) *
        ∫ θ in Ioo (-π) π, thirdKernel m n a b c θ (H (cylPoint p.1 θ p.2))) := by
    funext p
    rw [third_eq]
    ring
  rw [e]
  exact hm.const_mul _

theorem grad_rect_int (K : CellBox) (hK : IsCellBox K) {m : ℕ} {v : Space → Space}
    {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (h : IsLocalSecondOrderField v G H) (n : ℤ) (a b : Fin 3) :
    IntegrableOn (gradMode m n G a b) K.rect :=
  ((localModeStripIntegrable m v G H h n K.r₂ K.z₁ K.z₂).2 a b).mono_set
    (prod_mono (Icc_subset_Icc_left hK.r_order.1) subset_rfl)

end Breakdown.CertCell.LocalField.Internal.FaceTraceFree

namespace Breakdown.CertCell.LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula
open CellCert.CellFormula.Internal.StrainFaceFaceTraceFree Internal.FaceTraceFree

/-- For a cell layout `L` and a locally admissible field `x`, the height face moments of the
diagonal gradient modes add up to zero. Precisely, for every `n`, face index `i` and polynomial `t`,
the sum over `a` of `heightFaceMoment L.box (L.gradModeOf n x a a) (L.secondModeOf n x a a 2) i t`
is zero. -/
theorem localFaceHeightTraceFree {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars)
    (B : CellBases) (L : CellLayout) (hL : IsCellLayout c K S B L) (x : FieldTuple k) (hx : IsLocalAdmissible x)
    (n : ℤ) (i : Fin 2) (t : ℝ → ℝ) (htp : IsPolyFun t) :
    heightFaceMoment L.box (L.gradModeOf n x 0 0) (L.secondModeOf n x 0 0 2) i t
        + heightFaceMoment L.box (L.gradModeOf n x 1 1) (L.secondModeOf n x 1 1 2) i t
        + heightFaceMoment L.box (L.gradModeOf n x 2 2) (L.secondModeOf n x 2 2 2) i t = 0 := by
  have hK : IsCellBox K := hL.box_valid
  have hf : IsLocalSecondOrderField x.1 x.2.1 x.2.2.1 := hx.1
  have ht : Continuous t := by
    obtain ⟨q, hq⟩ := htp
    rw [show t = fun u => q.eval u from funext hq]
    exact q.continuous
  have hz : K.z₁ ≤ K.z₂ := hK.z_order.2.le
  have hGw : ∀ a b : Fin 3,
      IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * gradMode L.order n x.2.1 a b p) K.rect :=
    fun a b => ((localModeIntegrable L.order x.1 x.2.1 x.2.2.1 hf K hK n a).2 b)
  have hH : ∀ a b e : Fin 3, IntegrableOn
      (fun p => (K.lineWeight p.1 : ℂ) * modeThird L.order n x.2.2.1 a b e p) K.rect :=
    fun a b e => third_weighted_int K hK hf n a b e
  rw [hL.box_eq]
  simp only [CellLayout.gradModeOf, CellLayout.secondModeOf]
  unfold heightFaceMoment
  split_ifs with h1
  · exact height_zero K K.z₂ K.z₁ (by rw [min_eq_right hz, max_eq_left hz]; rfl)
      (fun a => gradMode L.order n x.2.1 a a) (fun a => modeThird L.order n x.2.2.1 a a 2) t
      (fun a => height_int K (hGw a a) (hH a a 2) _ _ ht)
      (grad_trace_zero K hK hf n) (third_trace_zero K hK hf n 2)
  · exact height_zero K K.z₁ K.z₂ (by rw [min_eq_left hz, max_eq_right hz]; rfl)
      (fun a => gradMode L.order n x.2.1 a a) (fun a => modeThird L.order n x.2.2.1 a a 2) t
      (fun a => height_int K (hGw a a) (hH a a 2) _ _ ht)
      (grad_trace_zero K hK hf n) (third_trace_zero K hK hf n 2)

/-- The proposition `LocalFaceTraceFreeStatement`: the face moments of the diagonal gradient modes
of a locally admissible field add up to zero. For a cell layout `L` of a box `K`, a locally
admissible field `x`, every `n`, a polynomial `t` and a face index `i` with `K.r₁ ≠ 0` if `i = 0`,
the sum over `a` of `radialFaceMoment L.box (L.gradModeOf n x a a) (L.secondModeOf n x a a 0) i t`
is zero, and so is the sum over `a` of `heightFaceMoment L.box (L.gradModeOf n x a a)
(L.secondModeOf n x a a 2) i t`. -/
theorem localFaceTraceFree : LocalFaceTraceFreeStatement := by
  intro k N c K S B L hL x hx n i t htp hi
  refine ⟨?_, localFaceHeightTraceFree c K S B L hL x hx n i t htp⟩
  have hK : IsCellBox K := hL.box_valid
  have hf : IsLocalSecondOrderField x.1 x.2.1 x.2.2.1 := hx.1
  have ht : Continuous t := by
    obtain ⟨q, hq⟩ := htp
    rw [show t = fun u => q.eval u from funext hq]
    exact q.continuous
  have hr : K.r₁ ≤ K.r₂ := hK.r_order.2.le
  have hG : ∀ a b : Fin 3, IntegrableOn (gradMode L.order n x.2.1 a b) K.rect :=
    fun a b => grad_rect_int K hK hf n a b
  have hH : ∀ a b e : Fin 3, IntegrableOn
      (fun p => (K.lineWeight p.1 : ℂ) * modeThird L.order n x.2.2.1 a b e p) K.rect :=
    fun a b e => third_weighted_int K hK hf n a b e
  rw [hL.box_eq]
  simp only [CellLayout.gradModeOf, CellLayout.secondModeOf]
  unfold radialFaceMoment
  split_ifs with h1
  · exact radial_zero K K.r₂ K.r₁ (by rw [min_eq_right hr, max_eq_left hr]; rfl)
      (fun a => gradMode L.order n x.2.1 a a) (fun a => modeThird L.order n x.2.2.1 a a 0) t
      (fun a => radial_int K (hG a a) (hH a a 0) (fun h => h) ht)
      (grad_trace_zero K hK hf n) (third_trace_zero K hK hf n 0)
  · have h0 : i = 0 := by omega
    have hr0 : K.r₁ ≠ 0 := hi h0
    exact radial_zero K K.r₁ K.r₂ (by rw [min_eq_left hr, max_eq_right hr]; rfl)
      (fun a => gradMode L.order n x.2.1 a a) (fun a => modeThird L.order n x.2.2.1 a a 0) t
      (fun a => radial_int K (hG a a) (hH a a 0) (fun h => absurd h hr0) ht)
      (grad_trace_zero K hK hf n) (third_trace_zero K hK hf n 0)

end Breakdown.CertCell.LocalField
