/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StrainFaceDefs
public import NavierStokes.Unforced.FracCell.LowEntry
public import NavierStokes.Unforced.FracCell.PlaneDeleted
public import NavierStokes.Unforced.FracCell.AngularFrame
public import NavierStokes.Unforced.FracCert.DriftPowerSolenoidal
public import PDE.Analysis.MeasureTheory.AlmostEverywhere
public import PDE.Analysis.MeasureTheory.IntervalIntegral
public import PDE.Analysis.Scalar.Definitions

/-!
# The diagonal face moments of the gradient add up to zero, away from the axis face

The gradient of a field of second order has trace zero almost everywhere, and this passes to its
face moments. If `AxisGradModeIntegrableStatement` holds,
`Breakdown.CellCert.CellFormula.faceTraceFree_of` shows that the moments of `G₀₀`, `G₁₁` and `G₂₂`
add up to zero on the radial face `i` and on the height face `i`, where `K.r₁ ≠ 0` if `i = 0`. This
holds for an admissible tuple in a valid cell layout and polynomial test functions.
`NavierStokes.Unforced.FracCell.AxisGradModeIntegrable` proves the hypothesis, which concerns cells
with `r₁ = 0`, and `NavierStokes.Unforced.FracCell.StrainFaceGuarded` uses the theorem.

## Motivation

The gradient of a divergence-free field has trace zero. Does this pass to the moments of its
three diagonal entries on a face of a cell, which are integrals over strips of the cell? This
module proves it for each face, except the inner radial face of a cell that touches the axis.
The row of one diagonal entry is defined through this identity. It serves the analogue with
fractional dissipation, in the bound for one cell (question `unforced`). The cell layer of
the unforced equations reuses its lemmas.

## The idea

For a field of second order the trace of the gradient `G` vanishes almost everywhere. Testing
the weak identity between `G` and the second derivative `H` gives
`∑ᵢ ⟨H(eⱼ, eᵢ), eᵢ⟩ = 0` almost everywhere for each `j` (`second_trace`). The trace does not
change under the rotation to the frame `(r, θ, z)`, so the angular modes satisfy
`∑ₐ G_{aa} = 0` and `∑ₐ H_{aac} = 0` for almost every `(r, z)` of the cell (`grad_sum`,
`third_sum`). A face moment is linear in the pair of modes, so the sum of the three diagonal
moments is the integral of a function that vanishes almost everywhere (`radial_zero`,
`height_zero`). The integrability of the strip integrands is checked first (`radial_int`,
`height_int`, `third_int`). On a cell that touches the axis the modes of the gradient are
integrable with the weight `r` only; the hypothesis `AxisGradModeIntegrableStatement`
supplies the integrability without the weight that the radial faces need.

## Main results

* **all** `Breakdown.CellCert.CellFormula.faceTraceFree_of`: assume
  `AxisGradModeIntegrableStatement`. For every admissible tuple in a valid cell layout, every
  mode `n`, every polynomial test function and each of the four faces, except the inner
  radial face when `r₁ = 0`: the face moments of `G₀₀`, `G₁₁` and `G₂₂` add up to zero.
* **definition** `Breakdown.CellCert.CellFormula.AxisGradModeIntegrableStatement`: for every
  field of second order and every cell with `r₁ = 0`, each angular mode of the gradient is
  integrable on the rectangle of the cell.
* **all** `Breakdown.CellCert.CellFormula.Internal.StrainFaceFaceTraceFree.second_trace`:
  for a field of second order and each `j`, `∑ᵢ ⟨H(eⱼ, eᵢ), eᵢ⟩ = 0` almost everywhere.
* **all** `Breakdown.CellCert.CellFormula.Internal.StrainFaceFaceTraceFree.grad_sum`,
  `Breakdown.CellCert.CellFormula.Internal.StrainFaceFaceTraceFree.third_sum`: for a field
  of second order and almost every point of the rectangle of a cell, `∑ₐ gradMode a a = 0`
  and `∑ₐ modeThird a a c = 0`.
* **general lemma** `Breakdown.CellCert.CellFormula.Internal.StrainFaceFaceTraceFree.radial_zero`,
  `Breakdown.CellCert.CellFormula.Internal.StrainFaceFaceTraceFree.height_zero`: if three
  pairs `(F_a, dF_a)` have integrable strip integrands and `∑ₐ F_a = 0`, `∑ₐ dF_a = 0` almost
  everywhere on the rectangle, then the three strip moments add up to zero.
* **general lemma** `Breakdown.CellCert.CellFormula.Internal.StrainFaceFaceTraceFree.mat_trace`,
  `Breakdown.CellCert.CellFormula.Internal.StrainFaceFaceTraceFree.third_trace`: the trace of
  a matrix, and of a bilinear map in its last two arguments, computed in the frame equals
  the trace in Cartesian coordinates.
* **general lemma** `Breakdown.CellCert.CellFormula.Internal.StrainFaceFaceTraceFree.circ_int`: for
  a locally integrable `X` on space and almost every `(r, z)` of the rectangle, `r > 0` and
  `θ ↦ X(r, θ, z)` is integrable on `(-π, π)`.

The other 13 public declarations are steps of these proofs: local integrability of `G` and
`H`, a kernel form of `modeThird`, and the integrability of the strip integrands.

## Relations

The module uses `Breakdown.SteadyCert.IsSecondOrderField` and lemmas of
`NavierStokes.Unforced.FracCell.LowEntry`, `NavierStokes.Unforced.FracCell.PlaneDeleted`,
`NavierStokes.Unforced.FracCell.AngularFrame` and
`NavierStokes.Unforced.FracCert.DriftPowerSolenoidal`.
`NavierStokes.Unforced.FracCell.StrainFaceGuarded` uses `faceTraceFree_of` and the lemmas on
the height faces. `NavierStokes.Unforced.FracCell.AxisGradModeIntegrable` proves the
hypothesis (`Breakdown.CellCert.CellFormula.axisGradModeIntegrable_holds`).
`NavierStokes.Unforced.CertCell.LocalFaceTraceFree` proves the same identity for the local
fields of the cell layer with the lemmas of this module.

## What stays open

The inner radial face of a cell on the axis is excluded. The integrability of the gradient
modes on cells that touch the axis is a hypothesis here; it is proved in
`NavierStokes.Unforced.FracCell.AxisGradModeIntegrable`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace Breakdown.CellCert.CellFormula.Internal.StrainFaceFaceTraceFree

open SteadyCert Assembly CellAnalysis Real

theorem mat_trace (θ : ℝ) (M : Space →L[ℝ] Space) :
    ∑ a : Fin 3, frameMat θ M a a = ∑ i : Fin 3, inner ℝ (M (unitVector i)) (unitVector i) := by
  simp only [CellEnergy.Internal.AngularFrame.mat_expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, CellAnalysis.ts_orth]
  simp [Finset.sum_ite_eq]

theorem third_trace (θ : ℝ) (H : Space →L[ℝ] Space →L[ℝ] Space) (c : Fin 3) :
    ∑ a : Fin 3, frameThird θ H a a c =
      ∑ j : Fin 3, frameUnit θ c j * ∑ i : Fin 3, inner ℝ (H (unitVector j) (unitVector i)) (unitVector i) := by
  have e : ∀ a, frameThird θ H a a c = frameMat θ (H (frameUnit θ c)) a a := fun a => rfl
  simp only [e, mat_trace]
  conv_lhs => rw [vec_expand (frameUnit θ c)]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, sum_inner, real_inner_smul_left]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum]

theorem second_trace {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (h : IsSecondOrderField m v G H) (j : Fin 3) :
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
  have hT : LocallyIntegrable (fun y => ∑ i : Fin 3, inner ℝ (H y (unitVector j) (unitVector i)) (unitVector i))
      volume := by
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
    have hg := (SteadyCert.col_li h i).integrable_smul_left_of_hasCompactSupport
      hdc.continuous hds
    have hh := (hl i).integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
    simp only [inner_neg_left] at e
    rw [real_inner_comm (unitVector i), real_inner_comm (unitVector i), ← integral_inner hg,
      ← integral_inner hh] at e
    simp only [real_inner_smul_right, inner_unit,
      unit_inner'] at e ⊢
    linarith
  have hI : ∀ i : Fin 3, Integrable (fun y => ψ y * inner ℝ (H y (unitVector j) (unitVector i)) (unitVector i)) :=
    fun i => by
      have := (hli i).integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
      simpa [smul_eq_mul] using this
  have hJ : ∀ i : Fin 3, Integrable (fun y => fderiv ℝ ψ y (unitVector j) * inner ℝ (G y (unitVector i)) (unitVector i)) :=
    fun i => DriftPowerSolenoidalInternal.integrable_pair (SteadyCert.col_li h i)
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

/-- For a locally integrable `X` and almost every `(r, z)` in the rectangle of a valid cell box,
`r > 0` and `θ ↦ X (cylPoint r θ z)` is integrable on `(-π, π)`. -/
theorem circ_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : CellBox) (hK : IsCellBox K)
    {X : Space → E} (hX : LocallyIntegrable X volume) :
    ∀ᵐ p ∂(volume.restrict K.rect), 0 < p.1 ∧
      Integrable (fun θ => X (cylPoint p.1 θ p.2)) (volume.restrict (Ioo (-π) π)) := by
  set R : ℝ := 2 * K.r₂ + K.z₂ with hR
  set g : Space → E := (Metric.closedBall (0 : Space) R).indicator X with hg
  have hgi : Integrable g :=
    (hX.integrableOn_isCompact (isCompact_closedBall 0 R)).integrable_indicator measurableSet_closedBall
  have hgm : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => g (LowEntry.Internal.cylArg q))
      LowEntry.Internal.muU :=
    hgi.aestronglyMeasurable.comp_quasiMeasurePreserving LowEntry.Internal.qmp
  have hfm : AEMeasurable (fun q : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal q.1.1 * ‖g (LowEntry.Internal.cylArg q)‖ₑ) LowEntry.Internal.muU :=
    (ENNReal.measurable_ofReal.comp measurable_fst.fst).aemeasurable.mul hgm.eNorm
  have hlin : ∫⁻ q, ENNReal.ofReal q.1.1 * ‖g (LowEntry.Internal.cylArg q)‖ₑ ∂LowEntry.Internal.muU ≠ ⊤ := by
    rw [LowEntry.Internal.key (fun y => ‖g y‖ₑ)]
    exact hgi.2.ne
  rw [LowEntry.Internal.muU_def] at hgm hfm hlin
  rw [lintegral_prod _ hfm] at hlin
  have h1 := ae_lt_top' hfm.lintegral_prod_right' hlin
  have h2 := hgm.prodMk_left
  have hle : volume.restrict K.rect ≤ volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    refine Measure.restrict_mono_ae ?_
    have hsub : K.rect ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := fun p hp => ⟨le_trans hK.r_order.1 hp.1.1, trivial⟩
    refine hsub.eventuallySubset.trans ?_
    have : (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) : Set (ℝ × ℝ)) =ᵐ[volume] Ici (0 : ℝ) ×ˢ (univ : Set ℝ) :=
      Measure.set_prod_ae_eq Ioi_ae_eq_Ici .rfl
    exact this.symm.subset
  have h0 : ∀ᵐ p ∂(volume.restrict K.rect), p.1 ≠ 0 := ae_restrict_of_ae ae_fst_ne_zero
  filter_upwards [ae_mono hle h1, ae_mono hle h2, h0, ae_restrict_mem (CellAnalysis.rect_meas K)]
    with p hp1 hp2 hp0 hpr
  have hpos : 0 < p.1 := lt_of_le_of_ne (le_trans hK.r_order.1 hpr.1.1) (Ne.symm hp0)
  refine ⟨hpos, ?_⟩
  have hball : ∀ θ, cylPoint p.1 θ p.2 ∈ Metric.closedBall (0 : Space) R := by
    intro θ
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (CellAnalysis.cyl_norm _ _ _).trans ?_
    have h2' : 0 ≤ p.2 := le_trans hK.z_order.1 hpr.2.1
    rw [abs_of_nonneg hpos.le, abs_of_nonneg h2', hR]
    linarith [hpr.1.2, hpr.2.2]
  have heq : (fun θ => g (LowEntry.Internal.cylArg (p, θ))) = fun θ => X (cylPoint p.1 θ p.2) := by
    funext θ
    show g (cylPoint p.1 θ p.2) = X (cylPoint p.1 θ p.2)
    rw [hg, Set.indicator_of_mem (hball θ)]
  rw [← heq]
  refine ⟨hp2, ?_⟩
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hp1
  exact ENNReal.lt_top_of_mul_ne_top_right hp1.ne (by simpa using hpos)

def thirdKernel (m : ℕ) (n : ℤ) (a b c : Fin 3) (θ : ℝ) (M : Space →L[ℝ] Space →L[ℝ] Space) : ℂ :=
  Complex.exp (-((azimuth m n * θ : ℝ) : ℂ) * Complex.I) * (frameThird θ M a b c : ℂ)

theorem thirdKernel_cont (m : ℕ) (n : ℤ) (a b c : Fin 3) :
    Continuous (fun q : ℝ × (Space →L[ℝ] Space →L[ℝ] Space) => thirdKernel m n a b c q.1 q.2) := by
  have hu : ∀ d : Fin 3, Continuous fun θ : ℝ => frameUnit θ d := fun d => CellAnalysis.unit_cont d
  have hf : Continuous fun q : ℝ × (Space →L[ℝ] Space →L[ℝ] Space) => frameThird q.1 q.2 a b c := by
    unfold frameThird
    exact ((continuous_snd.clm_apply ((hu c).comp continuous_fst)).clm_apply
      ((hu b).comp continuous_fst)).inner ((hu a).comp continuous_fst)
  unfold thirdKernel
  fun_prop

theorem thirdKernel_bound (m : ℕ) (n : ℤ) (a b c : Fin 3) (θ : ℝ) (M : Space →L[ℝ] Space →L[ℝ] Space) :
    ‖thirdKernel m n a b c θ M‖ ≤ ‖M‖ := by
  unfold thirdKernel
  rw [norm_mul, LowEntry.Internal.phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  unfold frameThird
  refine (abs_real_inner_le_norm _ _).trans ?_
  have ha := CellAnalysis.unit_norm θ a
  have hb := CellAnalysis.unit_norm θ b
  have hc := CellAnalysis.unit_norm θ c
  have h1 := M.le_opNorm₂ (frameUnit θ c) (frameUnit θ b)
  have e : ∀ d, frameUnit θ d = ![radialUnit θ, angularUnit θ, axialUnit] d := fun d => rfl
  simp only [e] at h1 ⊢
  calc ‖M (![radialUnit θ, angularUnit θ, axialUnit] c) (![radialUnit θ, angularUnit θ, axialUnit] b)‖ *
        ‖![radialUnit θ, angularUnit θ, axialUnit] a‖
      ≤ (‖M‖ * 1 * 1) * 1 := by
        gcongr
        refine h1.trans ?_
        gcongr
    _ = ‖M‖ := by ring

theorem third_eq (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a b c : Fin 3) (p : ℝ × ℝ) :
    modeThird m n H a b c p =
      (1 / (2 * π) : ℂ) * ∫ θ in Ioo (-π) π, thirdKernel m n a b c θ (H (cylPoint p.1 θ p.2)) := by
  unfold modeThird
  rw [integral_eq_integral_Ioo_of_periodic]
  · rfl
  · intro θ
    simp only [CellAnalysis.phase_per, CellAnalysis.cyl_period, frameThird, frameUnit, CellAnalysis.radial_per,
      CellAnalysis.ang_per]

theorem grad_sum (K : CellBox) (hK : IsCellBox K) {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (h : IsSecondOrderField m v G H) (n : ℤ) :
    ∀ᵐ p ∂(volume.restrict K.rect), ∑ a : Fin 3, gradMode m n G a a p = 0 := by
  have hd := PlaneDeleted.cyl_ae h.divergence
  filter_upwards [circ_int K hK (SteadyCert.locG h), ae_restrict_of_ae hd] with p hp hdp
  obtain ⟨hpos, hint⟩ := hp
  have hI : ∀ a : Fin 3, Integrable (fun θ => LowEntry.Internal.gradKernel m n a a θ (G (cylPoint p.1 θ p.2)))
      (volume.restrict (Ioo (-π) π)) := fun a => by
    refine Integrable.mono' hint.norm ?_ (ae_of_all _ fun θ => LowEntry.Internal.gradKernel_bound m n a a θ _)
    exact (LowEntry.Internal.gradKernel_cont m n a a).comp_aestronglyMeasurable
      (f := fun θ => (θ, G (cylPoint p.1 θ p.2)))
      (measurable_id.aestronglyMeasurable.prodMk hint.aestronglyMeasurable)
  have e : ∑ a : Fin 3, gradMode m n G a a p = (1 / (2 * π) : ℂ) *
      ∫ θ in Ioo (-π) π, ∑ a : Fin 3, LowEntry.Internal.gradKernel m n a a θ (G (cylPoint p.1 θ p.2)) := by
    rw [integral_finsetSum _ (fun a _ => hI a), Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => LowEntry.Internal.gradMode_eq m n G a a p
  rw [e, integral_eq_zero_of_ae, mul_zero]
  filter_upwards [hdp hpos] with θ hθ
  have e2 : ∑ a : Fin 3, LowEntry.Internal.gradKernel m n a a θ (G (cylPoint p.1 θ p.2)) =
      Complex.exp (-((azimuth m n * θ : ℝ) : ℂ) * Complex.I) *
        ((∑ a : Fin 3, frameMat θ (G (cylPoint p.1 θ p.2)) a a : ℝ) : ℂ) := by
    simp only [LowEntry.Internal.gradKernel, Complex.ofReal_sum, Finset.mul_sum]
  rw [e2, mat_trace, hθ]
  simp

theorem third_sum (K : CellBox) (hK : IsCellBox K) {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (h : IsSecondOrderField m v G H) (n : ℤ) (c : Fin 3) :
    ∀ᵐ p ∂(volume.restrict K.rect), ∑ a : Fin 3, modeThird m n H a a c p = 0 := by
  have hd := PlaneDeleted.cyl_ae (ae_all_iff.2 (second_trace h))
  filter_upwards [circ_int K hK (SteadyCert.second_loc h), ae_restrict_of_ae hd] with p hp hdp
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

theorem third_int (K : CellBox) (hK : IsCellBox K) {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (h : IsSecondOrderField m v G H) (n : ℤ) (a b c : Fin 3) :
    IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * modeThird m n H a b c p) K.rect := by
  have hm := LowEntry.Internal.mode_int K hK (SteadyCert.second_loc h) (thirdKernel m n a b c) (thirdKernel_cont m n a b c)
    (thirdKernel_bound m n a b c)
  have e : (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * modeThird m n H a b c p) = fun p => (1 / (2 * π) : ℂ) *
      ((K.lineWeight p.1 : ℂ) * ∫ θ in Ioo (-π) π, thirdKernel m n a b c θ (H (cylPoint p.1 θ p.2))) := by
    funext p; rw [third_eq]; ring
  rw [e]
  exact hm.const_mul _

theorem weighted (K : CellBox) {X : ℝ × ℝ → ℂ}
    (hX : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * X p) K.rect) {o : ℝ} (ho : K.r₁ = 0 → o = 0)
    {w : ℝ × ℝ → ℂ} (hw : Continuous w) :
    IntegrableOn (fun p => ((p.1 - o : ℝ) : ℂ) * w p * X p) K.rect := by
  by_cases h0 : K.r₁ = 0
  · have e : (fun p : ℝ × ℝ => ((p.1 - o : ℝ) : ℂ) * w p * X p) =
        fun p => w p * ((K.lineWeight p.1 : ℂ) * X p) := by
      funext p
      simp only [CellBox.lineWeight, h0, ite_true, ho h0, sub_zero]
      ring
    rw [e]
    exact IntegrableOn.continuousOn_mul hw.continuousOn hX (CellAnalysis.rect_compact K)
  · have e : (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * X p) = X := by
      funext p
      simp [CellBox.lineWeight, h0]
    rw [e] at hX
    have hc : Continuous fun p : ℝ × ℝ => ((p.1 - o : ℝ) : ℂ) * w p := by fun_prop
    exact IntegrableOn.continuousOn_mul hc.continuousOn hX (CellAnalysis.rect_compact K)

theorem radial_int (K : CellBox) {F dF : ℝ × ℝ → ℂ} (hF : IntegrableOn F K.rect)
    (hdF : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * dF p) K.rect) {c o : ℝ} (ho : K.r₁ = 0 → o = 0)
    {t : ℝ → ℝ} (ht : Continuous t) :
    IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.1 - o) / (c - o) : ℝ) : ℂ) * dF p) *
      ((t p.2 : ℝ) : ℂ)) K.rect := by
  have h1 : IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * ((t p.2 : ℝ) : ℂ)) * F p) K.rect := by
    have hc : Continuous fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * ((t p.2 : ℝ) : ℂ)) := by fun_prop
    exact IntegrableOn.continuousOn_mul hc.continuousOn hF (CellAnalysis.rect_compact K)
  have h2 := weighted K hdF ho (w := fun p : ℝ × ℝ => (((1 / (c - o) : ℝ)) : ℂ) * ((t p.2 : ℝ) : ℂ))
    (by fun_prop)
  refine (h1.add h2).congr_fun (fun p _ => ?_) (CellAnalysis.rect_meas K)
  simp only [Pi.add_apply]
  push_cast
  ring

theorem height_int (K : CellBox) {F dF : ℝ × ℝ → ℂ} (hF : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * F p) K.rect)
    (hdF : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * dF p) K.rect) (c o : ℝ)
    {t : ℝ → ℝ} (ht : Continuous t) :
    IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dF p) *
      ((p.1 * t p.1 : ℝ) : ℂ)) K.rect := by
  have h1 := weighted K hF (o := 0) (fun _ => rfl)
    (w := fun p : ℝ × ℝ => (((1 / (c - o) : ℝ)) : ℂ) * ((t p.1 : ℝ) : ℂ)) (by fun_prop)
  have h2 := weighted K hdF (o := 0) (fun _ => rfl)
    (w := fun p : ℝ × ℝ => ((((p.2 - o) / (c - o) : ℝ)) : ℂ) * ((t p.1 : ℝ) : ℂ)) (by fun_prop)
  refine (h1.add h2).congr_fun (fun p _ => ?_) (CellAnalysis.rect_meas K)
  simp only [Pi.add_apply]
  push_cast
  ring

theorem sum3 {s : Set (ℝ × ℝ)} {g : Fin 3 → ℝ × ℝ → ℂ} (hg : ∀ a, IntegrableOn (g a) s)
    (h0 : ∀ᵐ p ∂(volume.restrict s), g 0 p + g 1 p + g 2 p = 0) :
    (∫ p in s, g 0 p) + (∫ p in s, g 1 p) + ∫ p in s, g 2 p = 0 := by
  rw [← integral_add (hg 0) (hg 1), ← integral_add (f := fun p => g 0 p + g 1 p) ((hg 0).add (hg 1)) (hg 2)]
  exact integral_eq_zero_of_ae h0

theorem radial_zero (K : CellBox) (c o : ℝ) (hs : Icc (min c o) (max c o) ×ˢ Icc K.z₁ K.z₂ = K.rect)
    (F dF : Fin 3 → ℝ × ℝ → ℂ) (t : ℝ → ℝ)
    (hI : ∀ a, IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * F a p
      + (((p.1 - o) / (c - o) : ℝ) : ℂ) * dF a p) * ((t p.2 : ℝ) : ℂ)) K.rect)
    (hF : ∀ᵐ p ∂(volume.restrict K.rect), ∑ a : Fin 3, F a p = 0)
    (hdF : ∀ᵐ p ∂(volume.restrict K.rect), ∑ a : Fin 3, dF a p = 0) :
    radialStripMoment c o K.z₁ K.z₂ (F 0) (dF 0) t + radialStripMoment c o K.z₁ K.z₂ (F 1) (dF 1) t
      + radialStripMoment c o K.z₁ K.z₂ (F 2) (dF 2) t = 0 := by
  unfold radialStripMoment
  rw [hs, ← mul_add, ← mul_add, sum3 hI, mul_zero]
  filter_upwards [hF, hdF] with p h1 h2
  simp only [Fin.sum_univ_three] at h1 h2
  linear_combination ((((1 / (c - o) : ℝ)) : ℂ) * ((t p.2 : ℝ) : ℂ)) * h1
    + ((((p.1 - o) / (c - o) : ℝ) : ℂ) * ((t p.2 : ℝ) : ℂ)) * h2

theorem height_zero (K : CellBox) (c o : ℝ) (hs : Icc K.r₁ K.r₂ ×ˢ Icc (min c o) (max c o) = K.rect)
    (F dF : Fin 3 → ℝ × ℝ → ℂ) (t : ℝ → ℝ)
    (hI : ∀ a, IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * F a p
      + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dF a p) * ((p.1 * t p.1 : ℝ) : ℂ)) K.rect)
    (hF : ∀ᵐ p ∂(volume.restrict K.rect), ∑ a : Fin 3, F a p = 0)
    (hdF : ∀ᵐ p ∂(volume.restrict K.rect), ∑ a : Fin 3, dF a p = 0) :
    heightStripMoment c o K.r₁ K.r₂ (fun r => r) (F 0) (dF 0) t
      + heightStripMoment c o K.r₁ K.r₂ (fun r => r) (F 1) (dF 1) t
      + heightStripMoment c o K.r₁ K.r₂ (fun r => r) (F 2) (dF 2) t = 0 := by
  unfold heightStripMoment
  rw [hs, ← mul_add, ← mul_add, sum3 hI, mul_zero]
  filter_upwards [hF, hdF] with p h1 h2
  simp only [Fin.sum_univ_three] at h1 h2
  linear_combination ((((1 / (c - o) : ℝ)) : ℂ) * ((p.1 * t p.1 : ℝ) : ℂ)) * h1
    + ((((p.2 - o) / (c - o) : ℝ) : ℂ) * ((p.1 * t p.1 : ℝ) : ℂ)) * h2

end Breakdown.CellCert.CellFormula.Internal.StrainFaceFaceTraceFree

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis Internal.StrainFaceFaceTraceFree

def AxisGradModeIntegrableStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
      ∀ K : CellBox, IsCellBox K → K.r₁ = 0 → ∀ (n : ℤ) (a b : Fin 3), IntegrableOn (gradMode m n G a b) K.rect

theorem faceTraceFree_of (hA : AxisGradModeIntegrableStatement) {k N : ℕ} (c : FracCellData k N) (K : CellBox)
    (S : CellScalars) (B : CellBases) (L : CellLayout) (hL : IsCellLayout c K S B L) (x : FieldTuple k)
    (hx : IsAdmissible c x) (n : ℤ) (i : Fin 2) (t : ℝ → ℝ) (htp : IsPolyFun t) (hi : i = 0 → K.r₁ ≠ 0) :
    radialFaceMoment L.box (L.gradModeOf n x 0 0) (L.secondModeOf n x 0 0 0) i t
        + radialFaceMoment L.box (L.gradModeOf n x 1 1) (L.secondModeOf n x 1 1 0) i t
        + radialFaceMoment L.box (L.gradModeOf n x 2 2) (L.secondModeOf n x 2 2 0) i t = 0 ∧
      heightFaceMoment L.box (L.gradModeOf n x 0 0) (L.secondModeOf n x 0 0 2) i t
        + heightFaceMoment L.box (L.gradModeOf n x 1 1) (L.secondModeOf n x 1 1 2) i t
        + heightFaceMoment L.box (L.gradModeOf n x 2 2) (L.secondModeOf n x 2 2 2) i t = 0 := by
  have hK : IsCellBox K := hL.box_valid
  have hf : IsSecondOrderField L.order x.1 x.2.1 x.2.2.1 := by rw [hL.order_eq]; exact hx.1
  have ht : Continuous t := by
    obtain ⟨q, hq⟩ := htp
    rw [show t = fun u => q.eval u from funext hq]
    exact q.continuous
  have hr : K.r₁ ≤ K.r₂ := hK.r_order.2.le
  have hz : K.z₁ ≤ K.z₂ := hK.z_order.2.le
  have hG : ∀ a b : Fin 3, IntegrableOn (gradMode L.order n x.2.1 a b) K.rect := by
    intro a b
    by_cases h0 : K.r₁ = 0
    · exact hA _ _ _ _ hf K hK h0 n a b
    · have := LowEntry.Internal.gradMode_int K hK L.order n hf.measurable_gradient hf.gradient_two a b
      have e : (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * gradMode L.order n x.2.1 a b p) =
          gradMode L.order n x.2.1 a b := by
        funext p
        simp [CellBox.lineWeight, h0]
      rwa [e] at this
  have hGw : ∀ a b : Fin 3, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * gradMode L.order n x.2.1 a b p) K.rect :=
    fun a b => LowEntry.Internal.gradMode_int K hK L.order n hf.measurable_gradient hf.gradient_two a b
  have hH : ∀ a b e : Fin 3, IntegrableOn
      (fun p => (K.lineWeight p.1 : ℂ) * modeThird L.order n x.2.2.1 a b e p) K.rect :=
    fun a b e => third_int K hK hf n a b e
  rw [hL.box_eq]
  simp only [CellLayout.gradModeOf, CellLayout.secondModeOf]
  constructor
  · unfold radialFaceMoment
    split_ifs with h1
    · exact radial_zero K K.r₂ K.r₁ (by rw [min_eq_right hr, max_eq_left hr]; rfl)
        (fun a => gradMode L.order n x.2.1 a a) (fun a => modeThird L.order n x.2.2.1 a a 0) t
        (fun a => radial_int K (hG a a) (hH a a 0) (fun h => h) ht)
        (grad_sum K hK hf n) (third_sum K hK hf n 0)
    · have h0 : i = 0 := by omega
      have hr0 : K.r₁ ≠ 0 := hi h0
      exact radial_zero K K.r₁ K.r₂ (by rw [min_eq_left hr, max_eq_right hr]; rfl)
        (fun a => gradMode L.order n x.2.1 a a) (fun a => modeThird L.order n x.2.2.1 a a 0) t
        (fun a => radial_int K (hG a a) (hH a a 0) (fun h => absurd h hr0) ht)
        (grad_sum K hK hf n) (third_sum K hK hf n 0)
  · unfold heightFaceMoment
    split_ifs with h1
    · exact height_zero K K.z₂ K.z₁ (by rw [min_eq_right hz, max_eq_left hz]; rfl)
        (fun a => gradMode L.order n x.2.1 a a) (fun a => modeThird L.order n x.2.2.1 a a 2) t
        (fun a => height_int K (hGw a a) (hH a a 2) _ _ ht)
        (grad_sum K hK hf n) (third_sum K hK hf n 2)
    · exact height_zero K K.z₁ K.z₂ (by rw [min_eq_left hz, max_eq_right hz]; rfl)
        (fun a => gradMode L.order n x.2.1 a a) (fun a => modeThird L.order n x.2.2.1 a a 2) t
        (fun a => height_int K (hGw a a) (hH a a 2) _ _ ht)
        (grad_sum K hK hf n) (third_sum K hK hf n 2)

end Breakdown.CellCert.CellFormula
