/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.VelocityTailSt
public import NavierStokes.Unforced.FracCell.CylIntegral
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis
import PDE.Analysis.MeasureTheory.Integral

/-!
# Velocity modes are measurable and square integrable on a cell

## Motivation

The velocity tail estimate and the pair form of a cell use the angular modes of the velocity
as functions on the rectangle of the cell. They need these modes to be measurable and square
integrable with the weight `lineWeight`. This module proves it. It serves the analogue with
fractional dissipation (question `unforced`), and the cell layer of the unforced chain
reaches it too.

## The idea

The velocity of a field of second order is in `L⁶`, not in `L²`. On a ball of radius `R` the
function `1 + ‖v‖⁶` is integrable and bounds `‖v‖²`. The points `cylPoint r θ z` with `(r, z)`
in the rectangle lie in the ball of radius `r₂ + z₂`. By the Cauchy inequality in the angle,
the square of a mode is at most `2π` times the angular integral of that bound, and the change
to cylindrical coordinates gives the integrability of `r ‖mode‖²`. If the cell does not
touch the axis, `lineWeight = 1 ≤ r / r₁`.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.modeVelSquare`: `ModeVelSquareStatement` holds: for a
  cell box, a field of second order, `n` and `a`, the mode `(r, z) ↦ modeVec m n v r z a` is
  measurable on the rectangle and `lineWeight ‖modeVec‖²` is integrable on it.
* **definition** `Breakdown.CellCert.CellAnalysis.ModeVelSquareInternal.kern`: the integrand of
  a velocity mode as a function of `((r, z), θ)`;
  `Breakdown.CellCert.CellAnalysis.ModeVelSquareInternal.mode_eq` writes the mode as its
  integral over `(-π, π]`.
* **definition** `Breakdown.CellCert.CellAnalysis.ModeVelSquareInternal.bump`: `1 + ‖v‖⁶` on the
  closed ball of radius `R` and zero outside; it is integrable for a field of second order
  (`Breakdown.CellCert.CellAnalysis.ModeVelSquareInternal.bump_integrable`).
* **all** `Breakdown.CellCert.CellAnalysis.ModeVelSquareInternal.mode_integrable_p`:
  `r ‖modeVec m n v r z a‖²` is integrable on the rectangle of a cell box.
* **general lemma** `Breakdown.CellCert.CellAnalysis.frameVec_abs` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`),
  `Breakdown.CellCert.CellAnalysis.ModeVelSquareInternal.cylPoint_norm`: `|frameVec θ u a| ≤ ‖u‖`
  and `‖cylPoint r θ z‖ = √(r² + z²)`.

There are 14 further lemmas on the frame, on measurability and on the kernel.

## Relations

`Breakdown.CellCert.CellAnalysis.ModeVelSquareStatement` is defined in
`NavierStokes.Unforced.FracCell.VelocityTailSt`. The module uses the cylindrical chart of
`NavierStokes.Unforced.FracCell.CylIntegral`. Among the modules that import it, `modeVelSquare` is
used by `NavierStokes.Unforced.FracCell.CellAnalysisAssembly`,
`NavierStokes.Unforced.FracCell.RadialAxisCross` and
`NavierStokes.Unforced.FracCell.SharpCoefTail`, and the lemmas on the kernel by the modules
`LayoutRow*`.

The module uses the shared lemma `Breakdown.CellCert.Spectral.Internal.CylIntegral.symm_qmp` of
`NavierStokes.Unforced.FracCell.CylIntegral`.

## What stays open

Nothing: the statement is proved for every field of second order.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Spectral.Internal.CylIntegral

namespace ModeVelSquareInternal

def kern (m : ℕ) (n : ℤ) (v : Space → Space) (a : Fin 3) (x : (ℝ × ℝ) × ℝ) : ℂ :=
  Complex.exp (-(azimuth m n * x.2 : ℝ) * Complex.I) *
    (frameVec x.2 (v (cylPoint x.1.1 x.2 x.1.2)) a : ℂ)

theorem kern_periodic (m : ℕ) (n : ℤ) (v : Space → Space) (a : Fin 3) (p : ℝ × ℝ) :
    Function.Periodic (fun θ => kern m n v a (p, θ)) (2 * Real.pi) := by
  intro θ
  have h1 : radialUnit (θ + 2 * Real.pi) = radialUnit θ := by simp [radialUnit]
  have h2 : angularUnit (θ + 2 * Real.pi) = angularUnit θ := by simp [angularUnit]
  have h3 : cylPoint p.1 (θ + 2 * Real.pi) p.2 = cylPoint p.1 θ p.2 := by simp [cylPoint]
  have h5 : Complex.exp (-(azimuth m n * (θ + 2 * Real.pi) : ℝ) * Complex.I) =
      Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) := by
    have e : -((azimuth m n * (θ + 2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        -((azimuth m n * θ : ℝ) : ℂ) * Complex.I +
          ((-(n * (m : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [azimuth]
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [kern, frameVec, h1, h2, h3, h5]

theorem mode_eq (m : ℕ) (n : ℤ) (v : Space → Space) (a : Fin 3) (p : ℝ × ℝ) :
    modeVec m n v p.1 p.2 a =
      (1 / (2 * Real.pi) : ℂ) * ∫ θ in Ioc (-Real.pi) Real.pi, kern m n v a (p, θ) := by
  have hper := (kern_periodic m n v a p).intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper
  rw [← intervalIntegral.integral_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]), ← hper]
  rfl

theorem vel_comp_meas {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H) :
    AEStronglyMeasurable (fun x => v (toSpace (cylMap.symm x))) (volume.restrict cylMap.target) :=
  hs.measurable_velocity.comp_quasiMeasurePreserving
    (toSpace_mp.quasiMeasurePreserving.comp Spectral.Internal.CylIntegral.symm_qmp)

theorem kern_meas {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H) (n : ℤ)
    (a : Fin 3) :
    AEStronglyMeasurable (kern m n v a)
      ((volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))).prod
        (volume.restrict (Ioc (-Real.pi) Real.pi))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hset : (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ×ˢ Ioc (-Real.pi) Real.pi =ᵐ[volume]
      swapEquiv ⁻¹' cylMap.target := by
    rw [swapEquiv_preimage]
    exact Measure.set_prod_ae_eq .rfl Ioo_ae_eq_Ioc.symm
  rw [Measure.restrict_congr_set hset]
  have hmp := swapEquiv_mp.restrict_preimage_emb swapEquiv.measurableEmbedding cylMap.target
  have hΨ : Continuous fun q : ℝ × Space =>
      Complex.exp (-(azimuth m n * q.1 : ℝ) * Complex.I) * (frameVec q.1 q.2 a : ℂ) := by
    have := frameVec_cont a
    fun_prop
  have hk := hΨ.comp_aestronglyMeasurable
      ((continuous_snd.comp continuous_fst).aestronglyMeasurable.prodMk (vel_comp_meas hs))
  refine (hk.comp_measurePreserving hmp).congr (Filter.Eventually.of_forall fun x => ?_)
  obtain ⟨⟨r, z⟩, θ⟩ := x
  simp only [Function.comp_apply, swapEquiv_apply, kern]
  rw [Spectral.Internal.CylIntegral.symm_apply, toSpace_apply]
  rfl

theorem mode_meas {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H) (n : ℤ)
    (a : Fin 3) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a)
      (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) := by
  have h := (kern_meas hs n a).integral_prod_right'
  have e : (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) = fun p =>
      (1 / (2 * Real.pi) : ℂ) * ∫ θ in Ioc (-Real.pi) Real.pi, kern m n v a (p, θ) :=
    funext (mode_eq m n v a)
  rw [e]
  exact h.const_mul _

def bump (R : ℝ) (v : Space → Space) (y : Space) : ℝ :=
  (Metric.closedBall (0 : Space) R).indicator (fun y => 1 + ‖v y‖ ^ 6) y

theorem bump_integrable {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H) (R : ℝ) :
    Integrable (bump R v) := by
  have h6 : Integrable (fun y => ‖v y‖ ^ 6) :=
    (show MemLp v ((6 : ℕ) : ENNReal) volume by exact_mod_cast hs.velocity_six).integrable_norm_pow
      (by norm_num)
  have hc : IntegrableOn (fun _ : Space => (1 : ℝ)) (Metric.closedBall (0 : Space) R) :=
    integrableOn_const (measure_closedBall_lt_top).ne
  exact (hc.add h6.integrableOn).integrable_indicator Metric.isClosed_closedBall.measurableSet

theorem cylPoint_norm (r θ z : ℝ) : ‖cylPoint r θ z‖ = Real.sqrt (r ^ 2 + z ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_three, cylPoint, PiLp.single_apply, sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem kern_sq {K : CellBox} (hK : IsCellBox K) (m : ℕ) (n : ℤ) (v : Space → Space) (a : Fin 3)
    (x : (ℝ × ℝ) × ℝ) (hx : x.1 ∈ K.rect) :
    ‖kern m n v a x‖ ^ 2 ≤ bump (K.r₂ + K.z₂) v (cylPoint x.1.1 x.2 x.1.2) := by
  have hr0 : 0 ≤ x.1.1 := le_trans hK.r_order.1 hx.1.1
  have hz0 : 0 ≤ x.1.2 := le_trans hK.z_order.1 hx.2.1
  have hball : cylPoint x.1.1 x.2 x.1.2 ∈ Metric.closedBall (0 : Space) (K.r₂ + K.z₂) := by
    rw [mem_closedBall_zero_iff, cylPoint_norm, Real.sqrt_le_iff]
    constructor
    · linarith [hx.1.2, hx.2.2]
    · nlinarith [hx.1.2, hx.2.2]
  rw [bump, Set.indicator_of_mem hball]
  unfold kern
  rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  set t := ‖v (cylPoint x.1.1 x.2 x.1.2)‖
  have ht : 0 ≤ t := norm_nonneg _
  have h1 : |frameVec x.2 (v (cylPoint x.1.1 x.2 x.1.2)) a| ^ 2 ≤ t ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (frameVec_abs _ _ _) 2
  nlinarith [sq_nonneg (t ^ 3 - t), sq_nonneg (t ^ 2 - 1), sq_nonneg t]

theorem mode_integrable_p {K : CellBox} (hK : IsCellBox K) {m : ℕ} {v : Space → Space}
    {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hs : IsSecondOrderField m v G H) (n : ℤ) (a : Fin 3) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * ‖modeVec m n v p.1 p.2 a‖ ^ 2) K.rect := by
  have hp := Real.pi_pos
  set R := K.r₂ + K.z₂
  have hF : Integrable (bump R v) := bump_integrable hs R
  have hG : Integrable (fun w => bump R v (toSpace w)) :=
    (toSpace_mp.integrable_comp_emb toSpace.measurableEmbedding).mpr hF
  have hH := change_integrable hG
  have h1 : IntegrableOn
      ((fun x : (ℝ × ℝ) × ℝ => x.1.1 * bump R v (toSpace (cylMap.symm x))) ∘ swapEquiv)
      (swapEquiv ⁻¹' cylMap.target) :=
    (swapEquiv_mp.integrableOn_comp_preimage swapEquiv.measurableEmbedding).mpr hH
  rw [swapEquiv_preimage] at h1
  have h2 : IntegrableOn
      ((fun x : (ℝ × ℝ) × ℝ => x.1.1 * bump R v (toSpace (cylMap.symm x))) ∘ swapEquiv)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ×ˢ Ioc (-Real.pi) Real.pi) :=
    h1.congr_set_ae (Measure.set_prod_ae_eq .rfl Ioo_ae_eq_Ioc.symm)
  have h3 : IntegrableOn (fun x : (ℝ × ℝ) × ℝ => x.1.1 * bump R v (cylPoint x.1.1 x.2 x.1.2))
      ((Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ×ˢ Ioc (-Real.pi) Real.pi) := by
    refine h2.congr_fun (fun x _ => ?_)
      ((measurableSet_Ioi.prod MeasurableSet.univ).prod measurableSet_Ioc)
    obtain ⟨⟨r, z⟩, θ⟩ := x
    simp only [Function.comp_apply, swapEquiv_apply]
    rw [Spectral.Internal.CylIntegral.symm_apply, toSpace_apply]
    rfl
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h3
  have hB := h3.integral_prod_left
  have hsl := h3.prod_right_ae
  have hks := (kern_meas hs n a).prodMk_left
  have hT : MeasurableSet ((Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∩ K.rect) :=
    (measurableSet_Ioi.prod MeasurableSet.univ).inter (measurableSet_Icc.prod measurableSet_Icc)
  have hsub : (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∩ K.rect ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
    inter_subset_left
  have hhalf : IntegrableOn (fun p : ℝ × ℝ => p.1 * ‖modeVec m n v p.1 p.2 a‖ ^ 2)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∩ K.rect) := by
    have hB' : IntegrableOn
        (fun q : ℝ × ℝ => ∫ θ in Ioc (-Real.pi) Real.pi, q.1 * bump R v (cylPoint q.1 θ q.2))
        ((Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∩ K.rect) :=
      IntegrableOn.mono_set hB hsub
    refine (hB'.const_mul (1 / (2 * Real.pi))).mono'
      (continuous_fst.aestronglyMeasurable.mul
        (((mode_meas hs n a).mono_measure (Measure.restrict_mono hsub le_rfl)).norm.pow 2)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hsl,
      ae_restrict_of_ae_restrict_of_subset hsub hks, ae_restrict_mem hT] with q hq hk hqS
    have hpos : 0 < q.1 := hqS.1.1
    have hgi : IntegrableOn (fun θ => bump R v (cylPoint q.1 θ q.2)) (Ioc (-Real.pi) Real.pi) := by
      refine (hq.const_mul (q.1⁻¹)).congr (ae_of_all _ fun θ => ?_)
      simp only []
      field_simp
    have hcs := sq_norm_setIntegral_le_two_pi_setIntegral hk hgi (fun θ => kern_sq hK m n v a (q, θ) hqS.2)
    have e1 : ∫ θ in Ioc (-Real.pi) Real.pi, q.1 * bump R v (cylPoint q.1 θ q.2) =
        q.1 * ∫ θ in Ioc (-Real.pi) Real.pi, bump R v (cylPoint q.1 θ q.2) :=
      integral_const_mul _ _
    have hn : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    show ‖q.1 * ‖modeVec m n v q.1 q.2 a‖ ^ 2‖ ≤
      1 / (2 * Real.pi) * ∫ θ in Ioc (-Real.pi) Real.pi, q.1 * bump R v (cylPoint q.1 θ q.2)
    rw [e1, Real.norm_of_nonneg (by positivity), mode_eq, norm_mul, mul_pow, hn]
    calc q.1 * ((1 / (2 * Real.pi)) ^ 2 * ‖∫ θ in Ioc (-Real.pi) Real.pi, kern m n v a (q, θ)‖ ^ 2)
        ≤ q.1 * ((1 / (2 * Real.pi)) ^ 2 *
            (2 * Real.pi * ∫ θ in Ioc (-Real.pi) Real.pi, bump R v (cylPoint q.1 θ q.2))) := by
          gcongr
      _ = 1 / (2 * Real.pi) * (q.1 * ∫ θ in Ioc (-Real.pi) Real.pi, bump R v (cylPoint q.1 θ q.2)) := by
          field_simp
  refine hhalf.of_forall_sdiff_eq_zero (measurableSet_Icc.prod measurableSet_Icc) fun p hp => ?_
  have h1 : K.r₁ ≤ p.1 := hp.1.1.1
  have h2 : ¬ (0 < p.1) := fun h => hp.2 ⟨⟨h, trivial⟩, hp.1⟩
  have h3 : p.1 = 0 := le_antisymm (not_lt.mp h2) (le_trans hK.r_order.1 h1)
  simp [h3]

end ModeVelSquareInternal

open ModeVelSquareInternal in
theorem modeVelSquare : ModeVelSquareStatement := by
  intro K hK m v G H hs n a
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a)
      (volume.restrict K.rect) := (mode_meas hs n a).mono_measure (rect_le K hK)
  refine ⟨hmeas, ?_⟩
  have hI := mode_integrable_p hK hs n a
  have hrect : MeasurableSet K.rect := measurableSet_Icc.prod measurableSet_Icc
  by_cases h0 : K.r₁ = 0
  · refine hI.congr_fun (fun p _ => ?_) hrect
    simp [CellBox.lineWeight, h0]
  · have hr : 0 < K.r₁ := lt_of_le_of_ne hK.r_order.1 (Ne.symm h0)
    refine (hI.const_mul (K.r₁⁻¹)).mono' ?_ ?_
    · have e : (fun p : ℝ × ℝ => K.lineWeight p.1 * ‖modeVec m n v p.1 p.2 a‖ ^ 2) =
          fun p => ‖modeVec m n v p.1 p.2 a‖ ^ 2 := by
        funext p
        simp [CellBox.lineWeight, h0]
      rw [e]
      exact hmeas.norm.pow 2
    · filter_upwards [ae_restrict_mem hrect] with p hp
      have hp1 : K.r₁ ≤ p.1 := hp.1.1
      simp only [CellBox.lineWeight, h0, ite_false, one_mul]
      rw [Real.norm_of_nonneg (by positivity)]
      have hq : 1 ≤ K.r₁⁻¹ * p.1 := by
        rw [← div_eq_inv_mul, one_le_div hr]
        exact hp1
      have hx : 0 ≤ ‖modeVec m n v p.1 p.2 a‖ ^ 2 := by positivity
      nlinarith

end Breakdown.CellCert.CellAnalysis
