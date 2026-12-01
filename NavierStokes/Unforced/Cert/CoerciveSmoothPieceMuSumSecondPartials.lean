/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsSumSecondPartialsField
public import NavierStokes.Unforced.Cert.CoerciveSmoothPairingSplitClass
public import NavierStokes.Unforced.Cert.CoerciveFieldModes
import PDE.Analysis.Scalar.Inequalities

/-!
# The Laplacian term of one velocity mode: integration by parts against a weight

The Laplacian term `Re(i a v_ι · conj (-Δv)_ι)` of a velocity mode has no sign, but its integral
over `ℝ³` costs only the gradient of the weight `a`.
`Breakdown.Coercive.Internal.ModeSumSecondPartials.sumSecondPartials_mode_bound` bounds the integral
in absolute value by `∫ |∇a| |(∇v)_ι| |v_ι|` at almost every time of `[0, 1]`, under two
propositions taken as hypotheses. They are `ModeSquareSumHolds` and
`WeightedSumSecondPartialsPairingHolds`, for a smooth perturbation `v` and a real Lipschitz `a` with
`(1 + |y|)² |a| ≤ B` and `(1 + |y|) |∇a| ≤ B`.
`NavierStokes.Unforced.Cert.CoerciveSmoothMuTransport`,
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuTransport` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceMuTransport` use it.

## Motivation

The velocity estimates pair the mode `v_ι` times `i` times a real weight with the mode of
`-Δv`. This term has no sign, but it should cost only the gradient of the weight. This module
proves the bound at almost every time, for a smooth perturbation. The library writes the
Laplacian as the sum of the second partial derivatives. It serves the coercive theorems
(chains coercive and cell; question `unforced`).

## The idea

Let `p` and `q` be the real and the imaginary part of `v_ι(σ, ·)`. The mode of `-Δv` is
`-(Δp + i Δq)`, because the Laplacian of a mode is the mode of the Laplacian. So
`Re(i a v_ι · conj (-Δv)_ι) = a (Δp · q - Δq · p)`. Integration by parts against the weight
`a` turns `∫ a (Δp · q - Δq · p)` into `-∫ Σ_l ∂_l a (∂_l p · q - ∂_l q · p)`: the terms with
`∇p · ∇q` cancel. The result is at most `∫ |∇a| |(∇v)_ι| |v_ι|`. The integration by parts
needs integrability, which follows from `(1 + |y|)² |a| ≤ B`, `(1 + |y|) |∇a| ≤ B` and the
square integrability over a period of the modes of `v/(1 + |y|)`, `∇v` and `Δv`; it holds
for almost every time of a period.

## Main results

* **all** `Breakdown.Coercive.Internal.ModeSumSecondPartials.sumSecondPartials_mode_bound`:
  assume `ModeSquareSumHolds` and `WeightedSumSecondPartialsPairingHolds`, a smooth
  perturbation `v` and a Lipschitz weight `a` with `(1 + |y|)² |a| ≤ B` and
  `(1 + |y|) |∇a| ≤ B`. Then for every mode `ι` and almost every `σ` of `[0, 1]`, the functions
  `Re(i a v_ι · conj (-Δv)_ι)` and `|∇a| |(∇v)_ι| |v_ι|` are integrable over `ℝ³`, and the
  absolute value of the integral of the first is at most the integral of the second.

The module has no further public declarations; eleven private lemmas carry the algebra of the
real and imaginary parts and the bound on one time slice.

## Relations

The module uses
`Breakdown.Coercive.Internal.SmoothPieceEpsSumSecondPartials.field_mode_sumSecondPartials`,
`Breakdown.Coercive.Internal.SmoothPairingClass.negSsp_solenoidal_self` and
`Breakdown.Coercive.Internal.SmoothWeightSplit.scaledField_square`.
`NavierStokes.Unforced.Cert.CoerciveSmoothMuTransport`,
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuTransport` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceMuTransport` use the bound for the Laplacian
term of the transport bounds.

## What stays open

The bound is conditional on `Breakdown.Coercive.ModeSquareSumHolds` and
`Breakdown.Coercive.WeightedSumSecondPartialsPairingHolds`, which other modules prove.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.ModeSumSecondPartials

private theorem modeVel_neg_apply (ι : ℤ × ℤ) (X : ℝ → Space → Space) (σ : ℝ) (y : Space) (i : Fin 3) :
    modeVel ι (fun s x => -X s x) σ y i = -modeVel ι X σ y i := by
  have e : ∀ τ φ : ℝ, axialRot (-φ) (-X (σ + τ) (axialRot φ y)) i
      = -axialRot (-φ) (X (σ + τ) (axialRot φ y)) i := by
    intro τ φ
    have h := (SmoothBaseInternal.rotMap (-φ)).map_neg (X (σ + τ) (axialRot φ y))
    rw [SmoothBaseInternal.rotMap_apply, SmoothBaseInternal.rotMap_apply] at h
    rw [h]
    rfl
  simp only [modeVel, modeAverage, e, Complex.ofReal_neg, mul_neg, intervalIntegral.integral_neg]

private theorem cnormSq_parts (x : Fin 3 → ℂ) (P Q : Space)
    (hx : ∀ i, x i = ((P i : ℝ) : ℂ) + ((Q i : ℝ) : ℂ) * Complex.I) :
    cnormSq x = ‖P‖ ^ 2 + ‖Q‖ ^ 2 := by
  simp only [cnormSq, hx, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm,
    Complex.normSq_apply]
  simp
  ring

private theorem cnormSq_neg_parts (x : Fin 3 → ℂ) (P Q : Space)
    (hx : ∀ i, x i = -(((P i : ℝ) : ℂ) + ((Q i : ℝ) : ℂ) * Complex.I)) :
    cnormSq x = ‖P‖ ^ 2 + ‖Q‖ ^ 2 := by
  simp only [cnormSq, hx, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm,
    Complex.normSq_apply]
  simp
  ring

private theorem continuous_ssp {f : Space → Space} (hf : ContDiff ℝ 2 f) :
    Continuous (fun y => secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ f x) y)) := by
  have h1 : ContDiff ℝ 1 (fun x => fderiv ℝ f x) := hf.fderiv_right (by norm_num)
  have h2 : Continuous (fun x => fderiv ℝ (fun x => fderiv ℝ f x) x) := h1.continuous_fderiv (by norm_num)
  unfold secondDerivTrace
  exact continuous_finsetSum _ fun j _ => (h2.clm_apply continuous_const).clm_apply continuous_const

private theorem inner_pair_le (A B P Q : Space) :
    |inner ℝ A Q - inner ℝ B P| ≤ ‖A‖ * ‖Q‖ + ‖B‖ * ‖P‖ :=
  (abs_sub _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

private theorem slice_bound (hSsp : WeightedSumSecondPartialsPairingHolds) {P : ℝ}
    {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (a : Space → ℝ) {K : NNReal}
    (ha : LipschitzWith K a) {B : ℝ} (haB : ∀ y, (1 + ‖y‖) ^ 2 * |a y| ≤ B)
    (hgB : ∀ y, (1 + ‖y‖) * ‖fderiv ℝ a y‖ ≤ B) (ι : ℤ × ℤ) (σ : ℝ)
    (hV : Integrable (fun y => cnormSq (modeVel ι (scaledField v) σ y)))
    (hG : Integrable (fun y => cnormSq (modeGrad ι (gradField v) σ y)))
    (hH : Integrable (fun y => cnormSq (modeVel ι (fun s x => -secondDerivTrace (secondDerivField v s x)) σ y))) :
      Integrable (fun y => (Complex.I * (a y : ℂ) * cdot (modeVel ι v σ y)
        (modeVel ι (fun s x => -secondDerivTrace (secondDerivField v s x)) σ y)).re) ∧
      Integrable (fun y => ‖fderiv ℝ a y‖ * gradAmp (gradField v) ι σ y * velAmp v ι σ y) ∧
      |∫ y, (Complex.I * (a y : ℂ) * cdot (modeVel ι v σ y)
          (modeVel ι (fun s x => -secondDerivTrace (secondDerivField v s x)) σ y)).re|
        ≤ ∫ y, ‖fderiv ℝ a y‖ * gradAmp (gradField v) ι σ y * velAmp v ι σ y := by
  obtain ⟨hp2, hq2, hLp, hLq⟩ := SmoothPieceEpsSumSecondPartials.field_mode_sumSecondPartials hv.smooth ι σ
  have hfv : ContDiff ℝ ∞ fun p : ℝ × ℝ × Space => v (σ + p.1) p.2.2 :=
    hv.smooth.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd.snd)
  obtain ⟨-, -, hDp0, hDq0⟩ := SmoothBaseInternal.mode_field ι (f := fun τ _ => v (σ + τ)) hfv
  set p : Space → Space := fun y => reVec (modeVel ι v σ y) with hp_def
  set q : Space → Space := fun y => imVec (modeVel ι v σ y) with hq_def
  have hDp : ∀ y, fderiv ℝ p y = reMat (modeGrad ι (gradField v) σ y) := fun y => hDp0 y
  have hDq : ∀ y, fderiv ℝ q y = imMat (modeGrad ι (gradField v) σ y) := fun y => hDq0 y
  set Lp : Space → Space := fun y => secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ p x) y) with hLp_def
  set Lq : Space → Space := fun y => secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ q x) y) with hLq_def
  have hB0 : 0 ≤ B := le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (haB 0)
  have hXi : ∀ y i, modeVel ι v σ y i = ((p y i : ℝ) : ℂ) + ((q y i : ℝ) : ℂ) * Complex.I := by
    intro y i
    simp only [hp_def, hq_def]
    rw [reVec_apply, imVec_apply, Complex.re_add_im]
  have hLi : ∀ y i, modeVel ι (fun s x => -secondDerivTrace (secondDerivField v s x)) σ y i
      = -(((Lp y i : ℝ) : ℂ) + ((Lq y i : ℝ) : ℂ) * Complex.I) := by
    intro y i
    rw [modeVel_neg_apply]
    simp only [hLp_def, hLq_def]
    rw [hLp y, hLq y, reVec_apply, imVec_apply, Complex.re_add_im]
  have e1 : ∀ y, (Complex.I * (a y : ℂ) * cdot (modeVel ι v σ y)
      (modeVel ι (fun s x => -secondDerivTrace (secondDerivField v s x)) σ y)).re
      = a y * (inner ℝ (Lp y) (q y) - inner ℝ (Lq y) (p y)) := fun y =>
    re_I_cdot _ _ _ _ _ _ _ (hXi y) (hLi y)
  have eV : ∀ y, cnormSq (modeVel ι v σ y) = ‖p y‖ ^ 2 + ‖q y‖ ^ 2 := fun y => cnormSq_parts _ _ _ (hXi y)
  have eH : ∀ y, cnormSq (modeVel ι (fun s x => -secondDerivTrace (secondDerivField v s x)) σ y)
      = ‖Lp y‖ ^ 2 + ‖Lq y‖ ^ 2 := fun y => cnormSq_neg_parts _ _ _ (hLi y)
  have eG : ∀ y, cnormSq (modeGrad ι (gradField v) σ y)
      = ∑ l : Fin 3, (‖fderiv ℝ p y (unitVector l)‖ ^ 2 + ‖fderiv ℝ q y (unitVector l)‖ ^ 2) := by
    intro y
    rw [← SmoothBaseInternal.matNorm_re_im, ← hDp y, ← hDq y, Finset.sum_add_distrib]
    rfl
  have eW : ∀ y, cnormSq (modeVel ι (scaledField v) σ y)
      = (‖p y‖ ^ 2 + ‖q y‖ ^ 2) / (1 + ‖y‖) ^ 2 := by
    intro y
    have h : cnormSq (modeVel ι (scaledField v) σ y)
        = ((1 + ‖y‖)⁻¹) ^ 2 * cnormSq (modeVel ι v σ y) := by
      simp only [cnormSq, modeVel_scaledField, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, Finset.mul_sum]
    rw [h, eV y, inv_pow, inv_mul_eq_div]
  have hW : Integrable (fun y => (‖p y‖ ^ 2 + ‖q y‖ ^ 2) / (1 + ‖y‖) ^ 2) :=
    hV.congr (Filter.Eventually.of_forall eW)
  have hpc : Continuous p := hp2.continuous
  have hqc : Continuous q := hq2.continuous
  have hpd : Continuous (fun y => fderiv ℝ p y) := hp2.continuous_fderiv (by norm_num)
  have hqd : Continuous (fun y => fderiv ℝ q y) := hq2.continuous_fderiv (by norm_num)
  have hLpc : Continuous Lp := continuous_ssp hp2
  have hLqc : Continuous Lq := continuous_ssp hq2
  have hac : Continuous a := ha.continuous
  have hDam : AEStronglyMeasurable (fun y => ‖fderiv ℝ a y‖) volume :=
    (measurable_fderiv ℝ a).norm.aestronglyMeasurable
  have hr : ∀ y : Space, (1 : ℝ) ≤ 1 + ‖y‖ := fun y => le_add_of_nonneg_right (norm_nonneg _)
  have hra : ∀ y, (1 + ‖y‖) * |a y| ≤ B := by
    intro y
    have h1 : (1 + ‖y‖) * |a y| ≤ (1 + ‖y‖) ^ 2 * |a y| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      nlinarith [hr y]
    exact h1.trans (haB y)
  have hmatSq : ∀ y, ‖fderiv ℝ p y‖ ^ 2 + ‖fderiv ℝ q y‖ ^ 2 ≤ 3 * cnormSq (modeGrad ι (gradField v) σ y) := by
    intro y
    rw [eG y, Finset.sum_add_distrib]
    have h1 := opNorm_sq_le_matSq (fderiv ℝ p y)
    have h2 := opNorm_sq_le_matSq (fderiv ℝ q y)
    unfold matSq at h1 h2
    linarith
  have hGn : ∀ y, 0 ≤ cnormSq (modeGrad ι (gradField v) σ y) := fun y => by
    rw [eG y]; positivity
  have int1 : Integrable (fun y => a y * (inner ℝ (secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ p x) y)) (q y)
      - inner ℝ (secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ q x) y)) (p y))) := by
    refine (((hH.add hW).const_mul B).div_const 2).mono'
      (hac.mul (((continuous_inner).comp (hLpc.prodMk hqc)).sub
        ((continuous_inner).comp (hLqc.prodMk hpc)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    show ‖a y * (inner ℝ (Lp y) (q y) - inner ℝ (Lq y) (p y))‖ ≤ _
    have k1 := mul_mul_le_half_mul_add_sq (abs_nonneg (a y)) (hr y) (norm_nonneg (Lp y)) (norm_nonneg (q y)) (hra y)
    have k2 := mul_mul_le_half_mul_add_sq (abs_nonneg (a y)) (hr y) (norm_nonneg (Lq y)) (norm_nonneg (p y)) (hra y)
    rw [Real.norm_eq_abs, abs_mul, Pi.add_apply, eH y]
    calc |a y| * |inner ℝ (Lp y) (q y) - inner ℝ (Lq y) (p y)|
        ≤ |a y| * (‖Lp y‖ * ‖q y‖ + ‖Lq y‖ * ‖p y‖) :=
          mul_le_mul_of_nonneg_left (inner_pair_le _ _ _ _) (abs_nonneg _)
      _ = |a y| * (‖Lp y‖ * ‖q y‖) + |a y| * (‖Lq y‖ * ‖p y‖) := by ring
      _ ≤ B * (‖Lp y‖ ^ 2 + ‖q y‖ ^ 2 / (1 + ‖y‖) ^ 2) / 2
          + B * (‖Lq y‖ ^ 2 + ‖p y‖ ^ 2 / (1 + ‖y‖) ^ 2) / 2 := add_le_add k1 k2
      _ = B * (‖Lp y‖ ^ 2 + ‖Lq y‖ ^ 2 + (‖p y‖ ^ 2 + ‖q y‖ ^ 2) / (1 + ‖y‖) ^ 2) / 2 := by ring
  have hXc : Continuous (fun y => ‖fderiv ℝ p y‖ * ‖q y‖ + ‖fderiv ℝ q y‖ * ‖p y‖) :=
    (hpd.norm.mul hqc.norm).add (hqd.norm.mul hpc.norm)
  have hXn : ∀ y, 0 ≤ ‖fderiv ℝ p y‖ * ‖q y‖ + ‖fderiv ℝ q y‖ * ‖p y‖ := fun y => by positivity
  have gradBound : ∀ c y, 0 ≤ c → (1 + ‖y‖) * c ≤ B →
      c * (‖fderiv ℝ p y‖ * ‖q y‖ + ‖fderiv ℝ q y‖ * ‖p y‖)
        ≤ B * (3 * cnormSq (modeGrad ι (gradField v) σ y) + (‖p y‖ ^ 2 + ‖q y‖ ^ 2) / (1 + ‖y‖) ^ 2) / 2 := by
    intro c y hc hcB
    have k1 := mul_mul_le_half_mul_add_sq hc (hr y) (norm_nonneg (fderiv ℝ p y)) (norm_nonneg (q y)) hcB
    have k2 := mul_mul_le_half_mul_add_sq hc (hr y) (norm_nonneg (fderiv ℝ q y)) (norm_nonneg (p y)) hcB
    have hf := hmatSq y
    calc c * (‖fderiv ℝ p y‖ * ‖q y‖ + ‖fderiv ℝ q y‖ * ‖p y‖)
        = c * (‖fderiv ℝ p y‖ * ‖q y‖) + c * (‖fderiv ℝ q y‖ * ‖p y‖) := by ring
      _ ≤ B * (‖fderiv ℝ p y‖ ^ 2 + ‖q y‖ ^ 2 / (1 + ‖y‖) ^ 2) / 2
          + B * (‖fderiv ℝ q y‖ ^ 2 + ‖p y‖ ^ 2 / (1 + ‖y‖) ^ 2) / 2 := add_le_add k1 k2
      _ = B * ((‖fderiv ℝ p y‖ ^ 2 + ‖fderiv ℝ q y‖ ^ 2) + (‖p y‖ ^ 2 + ‖q y‖ ^ 2) / (1 + ‖y‖) ^ 2) / 2 := by
          ring
      _ ≤ B * (3 * cnormSq (modeGrad ι (gradField v) σ y) + (‖p y‖ ^ 2 + ‖q y‖ ^ 2) / (1 + ‖y‖) ^ 2) / 2 := by
          gcongr
  have hGW : Integrable (fun y => B * (3 * cnormSq (modeGrad ι (gradField v) σ y)
      + (‖p y‖ ^ 2 + ‖q y‖ ^ 2) / (1 + ‖y‖) ^ 2) / 2) :=
    (((hG.const_mul 3).add hW).const_mul B).div_const 2
  have int2 : Integrable (fun y => ‖fderiv ℝ a y‖ * (‖fderiv ℝ p y‖ * ‖q y‖ + ‖fderiv ℝ q y‖ * ‖p y‖)) := by
    refine hGW.mono' (hDam.mul hXc.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hXn y))]
    exact gradBound _ y (norm_nonneg _) (hgB y)
  have int3 : Integrable (fun y => |a y| * (‖fderiv ℝ p y‖ * ‖q y‖ + ‖fderiv ℝ q y‖ * ‖p y‖) / (1 + ‖y‖)) := by
    refine hGW.mono' (((hac.abs.mul hXc).div (continuous_const.add continuous_norm)
        (fun y => by show (1 : ℝ) + ‖y‖ ≠ 0; positivity)).aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
    have h0 : 0 ≤ |a y| * (‖fderiv ℝ p y‖ * ‖q y‖ + ‖fderiv ℝ q y‖ * ‖p y‖) := mul_nonneg (abs_nonneg _) (hXn y)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (by positivity))]
    exact (div_le_self h0 (hr y)).trans (gradBound _ y (abs_nonneg _) (hra y))
  have eGA : ∀ y, gradAmp (gradField v) ι σ y
      = Real.sqrt (∑ l : Fin 3, (‖fderiv ℝ p y (unitVector l)‖ ^ 2 + ‖fderiv ℝ q y (unitVector l)‖ ^ 2)) := by
    intro y
    unfold gradAmp
    rw [eG y]
  have eVA : ∀ y, velAmp v ι σ y = Real.sqrt (‖p y‖ ^ 2 + ‖q y‖ ^ 2) := by
    intro y
    unfold velAmp
    rw [eV y]
  have hGAc : Continuous (fun y => gradAmp (gradField v) ι σ y) := by
    rw [funext eGA]
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun l _ =>
      ((hpd.clm_apply continuous_const).norm.pow 2).add ((hqd.clm_apply continuous_const).norm.pow 2))
  have hVAc : Continuous (fun y => velAmp v ι σ y) := by
    rw [funext eVA]
    exact Real.continuous_sqrt.comp ((hpc.norm.pow 2).add (hqc.norm.pow 2))
  have intE : Integrable (fun y => ‖fderiv ℝ a y‖ * gradAmp (gradField v) ι σ y * velAmp v ι σ y) := by
    refine (((hG.add hW).const_mul B).div_const 2).mono'
      ((hDam.mul hGAc.aestronglyMeasurable).mul hVAc.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    have hGA0 : 0 ≤ gradAmp (gradField v) ι σ y := Real.sqrt_nonneg _
    have hVA0 : 0 ≤ velAmp v ι σ y := Real.sqrt_nonneg _
    have k := mul_mul_le_half_mul_add_sq (norm_nonneg (fderiv ℝ a y)) (hr y) hGA0 hVA0 (hgB y)
    have s1 : gradAmp (gradField v) ι σ y ^ 2 = cnormSq (modeGrad ι (gradField v) σ y) := by
      unfold gradAmp; exact Real.sq_sqrt (hGn y)
    have s2 : velAmp v ι σ y ^ 2 = ‖p y‖ ^ 2 + ‖q y‖ ^ 2 := by
      rw [eVA y]; exact Real.sq_sqrt (by positivity)
    rw [s1, s2] at k
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]
    exact k
  refine ⟨int1.congr (Filter.Eventually.of_forall fun y => (e1 y).symm), intE, ?_⟩
  have hL := hSsp a K p q ha hp2 hq2 int1 int2 int3
  have eI : (∫ y, (Complex.I * (a y : ℂ) * cdot (modeVel ι v σ y)
      (modeVel ι (fun s x => -secondDerivTrace (secondDerivField v s x)) σ y)).re)
      = ∫ y, a y * (inner ℝ (secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ p x) y)) (q y)
        - inner ℝ (secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ q x) y)) (p y)) :=
    integral_congr_ae (Filter.Eventually.of_forall e1)
  rw [eI, hL, abs_neg, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le intE (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, eGA y, eVA y, mul_assoc]
  exact flux_sum_le _ _ _ _ _

/-- If `ModeSquareSumHolds` and `WeightedSumSecondPartialsPairingHolds` hold, the Laplacian term of
a velocity mode is bounded by the gradient of the weight. Let `v` be a smooth perturbation and `a` a
Lipschitz weight with `(1 + |y|)² |a| ≤ B` and `(1 + |y|) |∇a| ≤ B`. Then for every mode `ι` and
almost every `σ` of `[0, 1]`, the functions `Re(i a v_ι · conj (-Δv)_ι)` and `|∇a| |(∇v)_ι| |v_ι|`
are integrable over `ℝ³`, and the absolute value of the integral of the first is at most the
integral of the second. -/
theorem sumSecondPartials_mode_bound (hPars : ModeSquareSumHolds) (hSsp : WeightedSumSecondPartialsPairingHolds) {P : ℝ}
    {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (a : Space → ℝ) {K : NNReal}
    (ha : LipschitzWith K a) {B : ℝ} (haB : ∀ y, (1 + ‖y‖) ^ 2 * |a y| ≤ B)
    (hgB : ∀ y, (1 + ‖y‖) * ‖fderiv ℝ a y‖ ≤ B) (ι : ℤ × ℤ) :
    ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Integrable (fun y => (Complex.I * (a y : ℂ) * cdot (modeVel ι v σ y)
        (modeVel ι (fun s x => -secondDerivTrace (secondDerivField v s x)) σ y)).re) ∧
      Integrable (fun y => ‖fderiv ℝ a y‖ * gradAmp (gradField v) ι σ y * velAmp v ι σ y) ∧
      |∫ y, (Complex.I * (a y : ℂ) * cdot (modeVel ι v σ y)
          (modeVel ι (fun s x => -secondDerivTrace (secondDerivField v s x)) σ y)).re|
        ≤ ∫ y, ‖fderiv ℝ a y‖ * gradAmp (gradField v) ι σ y * velAmp v ι σ y := by
  have hVs := ModeL2Internal.integrable_cnormSq_modeVel hPars (SmoothWeightSplit.scaledField_square hv) ι
  have hN := SmoothPairingClass.negSsp_solenoidal_self hv
  have hHs := ModeL2Internal.integrable_cnormSq_modeVel hPars
    (X := fun s x => -secondDerivTrace (secondDerivField v s x)) ⟨hN.1, hN.2.1, hN.2.2.1⟩ ι
  have hgc : Continuous (fun z : ℝ × Space => gradField v z.1 z.2) := by
    have h1 : ContDiff ℝ 2 (fun z : ℝ × Space => fderiv ℝ (v z.1) z.2) :=
      ContDiff.fderiv (f := fun (z : ℝ × Space) (y : Space) => v z.1 y) (g := fun z => z.2)
        (hv.smooth.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (BaseDensityInternal.top_add_le 2)
    exact h1.continuous
  have hg2 : periodLIntegral (fun σ y => matSq (gradField v σ y)) < ⊤ := by
    refine lt_top_of_le (by norm_num : (0 : ℝ) ≤ 3) (fun σ y => ?_)
      (hv.derivatives_finite 1 le_rfl)
    rw [SmoothBaseInternal.norm_iter_one]
    exact matNorm_le _
  have hGs := FieldModes.integrable_cnormSq_modeGrad hPars hgc.aestronglyMeasurable
    (FieldModes.gradField_periodic hv.periodic) hg2 ι
  filter_upwards [hVs.prod_right_ae, hGs.prod_right_ae, hHs.prod_right_ae] with σ h1 h2 h3
  exact slice_bound hSsp hv a ha haB hgB ι σ h1 h2 h3

end Internal.ModeSumSecondPartials

end Coercive

end Breakdown
