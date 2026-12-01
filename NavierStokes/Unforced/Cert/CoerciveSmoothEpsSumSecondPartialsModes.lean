/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveNodes
public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsSumSecondPartialsMode
public import NavierStokes.Unforced.Cert.CoerciveSmoothEpsSumSecondPartialsSquare
import PDE.Analysis.Complex.NormSq
import PDE.Analysis.Scalar.Powers

/-!
# The viscous term of the eps pairing for a Lipschitz weight

The eps pairing pairs the curl mode of the viscous term `−Δv` with `i a ω_ι`, where `ω_ι` is the
curl mode of `v` and `a` a bounded Lipschitz weight with bounded gradient. If
`WeightedSumSecondPartialsPairingHolds` holds,
`Breakdown.Coercive.Internal.SmoothEpsSumSecondPartials.mode_lower` bounds this pairing from below
by `−∫ ‖∇a‖ |∇ω_ι| |ω_ι|`, for a smooth perturbation `v` at each time. The second derivatives
cancel, and only the gradient of the weight remains.
`NavierStokes.Unforced.Cert.CoerciveSmoothEpsSumSecondPartials` and
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCore` use the bound for mode weights and for piece
weights.

## Motivation

In the eps pairing the viscous term `−Δv` of the right side is paired with `i a ω_ι`, where
`ω_ι` is the curl mode of `v` and `a` is a weight. This module bounds that pairing from below
for every bounded Lipschitz weight with bounded gradient. It is the general statement behind
the viscous term for mode weights and for piece weights. It serves the coercive estimate of
a certificate (question `unforced`). The chains coercive and cell reach it.

## The idea

At a fixed time write `ω_ι = p + i q` with real vector fields `p`, `q` on `ℝ³`. The curl mode of
`−Δv` is `−(Δp + i Δq)`. So `Re(i a ω_ι · conj(ω_ι(−Δv))) = a (Δp · q − Δq · p)`. The weighted
form of the second identity of Green gives
`∫ a (Δp · q − Δq · p) = −∫ Σ_l ∂_l a (∂_l p · q − ∂_l q · p)`, and the integrand on the right is
at most `‖∇a‖ |∇ω_ι| |ω_ι|` in absolute value. The second derivatives cancel; only the gradient
of the weight remains. The hypotheses of integrability hold because the entries of the modes
of `∇v`, `∇²v` and `∇Δv` are square integrable in space at each time.

## Main results

* **all** `Breakdown.Coercive.Internal.SmoothEpsSumSecondPartials.mode_lower`: if
  `WeightedSumSecondPartialsPairingHolds` holds, then for a smooth perturbation `v`, a
  Lipschitz weight `a` with `|a| ≤ A` and `‖∇a‖ ≤ A_d`, a mode `ι` and a time `σ`,
  `−∫ ‖∇a‖ |∇ω_ι| |ω_ι| ≤ ∫ Re(i a ω_ι · conj(ω_ι(−Δv)))`, with integrals over `ℝ³`.
* **all** `Breakdown.Coercive.Internal.SmoothEpsSumSecondPartials.curl_sumSecondPartials_mode`:
  for a smooth perturbation, each component of the curl mode of `−Δv` is `−(Δp + i Δq)`.
* **definition** `Breakdown.Coercive.Internal.SmoothEpsSumSecondPartials.vortRe`,
  `Breakdown.Coercive.Internal.SmoothEpsSumSecondPartials.vortIm`: the real and imaginary
  parts `p`, `q` of the curl mode, as vector fields on `ℝ³`.
* **definition** `Breakdown.Coercive.Internal.SmoothEpsSumSecondPartials.sspOf`,
  `Breakdown.Coercive.Internal.SmoothEpsSumSecondPartials.sspAmp`: the Laplacian of a field
  on `ℝ³`, as the trace of its second derivative, and the amplitude of the curl mode of `−Δv`.
* **all** `Breakdown.Coercive.Internal.SmoothEpsSumSecondPartials.fderiv_vortRe_apply`,
  `Breakdown.Coercive.Internal.SmoothEpsSumSecondPartials.fderiv_vortIm_apply`: for a smooth
  perturbation the partial derivatives of `p` and `q` are the real and imaginary parts of the
  curl contraction of the second derivative mode.
* **all** `Breakdown.Coercive.Internal.SmoothEpsSumSecondPartials.memLp_vortAmp`,
  `Breakdown.Coercive.Internal.SmoothEpsSumSecondPartials.memLp_vortGradAmp`,
  `Breakdown.Coercive.Internal.SmoothEpsSumSecondPartials.memLp_sspAmp`: for a smooth
  perturbation, at each time the amplitudes `|ω_ι|`, `|∇ω_ι|` and that of the curl mode of `Δv`
  are in `L²(ℝ³)`.

There are 30 further lemmas: norms of the real and imaginary parts, bounds of the curl
contractions, and integrability of the products that enter the identity.

## Relations

The proposition `Breakdown.Coercive.WeightedSumSecondPartialsPairingHolds` is defined in
`NavierStokes.Unforced.Cert.CoerciveNodes`. The facts on `p` and `q` come from
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsSumSecondPartialsMode`, and the square
integrability from `NavierStokes.Unforced.Cert.CoerciveSmoothEpsSumSecondPartialsSquare`. The
main result is used by `Breakdown.Coercive.SmoothEpsInternal.epsSumSecondPartials_lower` and
in `NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCore` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsSumSecondPartials`.

The module uses the shared lemmas `Breakdown.re_I_cdot` of
`NavierStokes.Unforced.Cert.CoerciveStatementLemmas`, and `Breakdown.flux_sum_le` of
`NavierStokes.Unforced.Space.Coord`.

## What stays open

The proposition on the weighted pairing is a hypothesis here. The bound holds at each time
for every smooth perturbation and every weight as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothEpsSumSecondPartials

def vortRe (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : Space :=
  ∑ i : Fin 3, (curlOfGrad (modeGrad ι (gradField v) σ y) i).re • unitVector i

def vortIm (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : Space :=
  ∑ i : Fin 3, (curlOfGrad (modeGrad ι (gradField v) σ y) i).im • unitVector i

def sspOf (f : Space → Space) (y : Space) : Space :=
  secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ f x) y)

theorem vortRe_contDiff {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ)
    (σ : ℝ) : ContDiff ℝ 2 (vortRe v ι σ) := by
  exact Internal.SmoothPieceEpsSumSecondPartials.vortRe_contDiff hv ι σ

theorem vortIm_contDiff {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ)
    (σ : ℝ) : ContDiff ℝ 2 (vortIm v ι σ) := by
  exact Internal.SmoothPieceEpsSumSecondPartials.vortIm_contDiff hv ι σ

theorem fderiv_vortRe_apply {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ)
    (σ : ℝ) (y : Space) (l : Fin 3) :
    fderiv ℝ (vortRe v ι σ) y (unitVector l) =
      ∑ i : Fin 3, (curlGradOfSecondDeriv (modeSecondDeriv ι (secondDerivField v) σ y) (i, l)).re • unitVector i := by
  exact Internal.SmoothPieceEpsSumSecondPartials.fderiv_vortRe_apply hv ι σ y l

theorem fderiv_vortIm_apply {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ)
    (σ : ℝ) (y : Space) (l : Fin 3) :
    fderiv ℝ (vortIm v ι σ) y (unitVector l) =
      ∑ i : Fin 3, (curlGradOfSecondDeriv (modeSecondDeriv ι (secondDerivField v) σ y) (i, l)).im • unitVector i := by
  exact Internal.SmoothPieceEpsSumSecondPartials.fderiv_vortIm_apply hv ι σ y l

/-- For a smooth perturbation `v`, each component of the curl mode `ι` of `−Δv` is `−(Δp + i Δq)`.
Here `p = vortRe v ι σ` and `q = vortIm v ι σ` are the real and the imaginary part of the curl mode
`ι` of `v`. -/
theorem curl_sumSecondPartials_mode {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ)
    (σ : ℝ) (y : Space) (i : Fin 3) :
    curlOfGrad (modeGrad ι (gradField (fun s x => -secondDerivTrace (secondDerivField v s x))) σ y) i =
      -(((sspOf (vortRe v ι σ) y i : ℝ) : ℂ) + ((sspOf (vortIm v ι σ) y i : ℝ) : ℂ) * Complex.I) := by
  exact Internal.SmoothPieceEpsSumSecondPartials.curl_sumSecondPartials_mode hv ι σ y i

theorem vortRe_apply (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) (i : Fin 3) :
    vortRe v ι σ y i = (curlOfGrad (modeGrad ι (gradField v) σ y) i).re := by
  unfold vortRe
  exact sum_unit_apply _ i

theorem vortIm_apply (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) (i : Fin 3) :
    vortIm v ι σ y i = (curlOfGrad (modeGrad ι (gradField v) σ y) i).im := by
  unfold vortIm
  exact sum_unit_apply _ i

theorem vortAmp_eq (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) :
    vortAmp (gradField v) ι σ y = Real.sqrt (‖vortRe v ι σ y‖ ^ 2 + ‖vortIm v ι σ y‖ ^ 2) := by
  unfold vortAmp cnormSq
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vortRe_apply, vortIm_apply, sq_norm_eq_re_sq_add_im_sq]

theorem vortGradAmp_eq {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ)
    (σ : ℝ) (y : Space) :
    vortGradAmp (secondDerivField v) ι σ y = Real.sqrt (∑ l : Fin 3,
      (‖fderiv ℝ (vortRe v ι σ) y (unitVector l)‖ ^ 2 + ‖fderiv ℝ (vortIm v ι σ) y (unitVector l)‖ ^ 2)) := by
  unfold vortGradAmp cnormSq
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fderiv_vortRe_apply hv, fderiv_vortIm_apply hv, norm_coordVec, norm_coordVec,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq_norm_eq_re_sq_add_im_sq]

theorem continuous_sspOf {f : Space → Space} (hf : ContDiff ℝ 2 f) : Continuous (sspOf f) := by
  have h1 : ContDiff ℝ 1 (fun x => fderiv ℝ f x) := hf.fderiv_right (by norm_num)
  have h2 : Continuous (fun x => fderiv ℝ (fun x => fderiv ℝ f x) x) := h1.continuous_fderiv (by norm_num)
  unfold sspOf secondDerivTrace
  exact continuous_finsetSum _ fun j _ => (h2.clm_apply continuous_const).clm_apply continuous_const

def sspAmp (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  Real.sqrt (cnormSq (curlOfGrad (modeGrad ι (gradField (fun s x => -secondDerivTrace (secondDerivField v s x))) σ y)))

theorem norm_vortRe_le (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) :
    ‖vortRe v ι σ y‖ ≤ vortAmp (gradField v) ι σ y := by
  rw [vortAmp_eq]
  exact le_sqrt_sq_add_sq_of_nonneg _ _ (norm_nonneg _)

theorem norm_vortIm_le (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) :
    ‖vortIm v ι σ y‖ ≤ vortAmp (gradField v) ι σ y := by
  rw [vortAmp_eq, add_comm]
  exact le_sqrt_sq_add_sq_of_nonneg _ _ (norm_nonneg _)

theorem norm_fderiv_vortRe_le {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ)
    (σ : ℝ) (y : Space) : ‖fderiv ℝ (vortRe v ι σ) y‖ ≤ vortGradAmp (secondDerivField v) ι σ y := by
  refine (opNorm_le_cols _).trans ?_
  rw [vortGradAmp_eq hv]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ => le_add_of_nonneg_right (sq_nonneg _))

theorem norm_fderiv_vortIm_le {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ)
    (σ : ℝ) (y : Space) : ‖fderiv ℝ (vortIm v ι σ) y‖ ≤ vortGradAmp (secondDerivField v) ι σ y := by
  refine (opNorm_le_cols _).trans ?_
  rw [vortGradAmp_eq hv]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ => le_add_of_nonneg_left (sq_nonneg _))

theorem norm_sspOf_vortRe_le {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ)
    (σ : ℝ) (y : Space) : ‖sspOf (vortRe v ι σ) y‖ ≤ sspAmp v ι σ y := by
  rw [← Real.sqrt_sq (norm_nonneg _), sspAmp]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq, cnormSq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq_norm_eq_re_sq_add_im_sq, curl_sumSecondPartials_mode hv]
  simp
  positivity

theorem norm_sspOf_vortIm_le {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ)
    (σ : ℝ) (y : Space) : ‖sspOf (vortIm v ι σ) y‖ ≤ sspAmp v ι σ y := by
  rw [← Real.sqrt_sq (norm_nonneg _), sspAmp]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq, cnormSq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq_norm_eq_re_sq_add_im_sq, curl_sumSecondPartials_mode hv]
  simp
  positivity

theorem norm_symbol_mul_le {κ : Type*} [Fintype κ] (i j l : Fin 3) (x : κ → ℂ) (k : κ) :
    ‖(alternatingSymbol i j l : ℂ) * x k‖ ≤ ∑ t, ‖x t‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (abs_alternatingSymbol_le _ _ _)).trans
    (Finset.single_le_sum (fun t _ => norm_nonneg (x t)) (Finset.mem_univ k))

theorem norm_curlOfGrad_le (g : Fin 3 × Fin 3 → ℂ) (i : Fin 3) : ‖curlOfGrad g i‖ ≤ 9 * ∑ t, ‖g t‖ := by
  unfold curlOfGrad
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun l _ => norm_symbol_mul_le i j l g (l, j))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring_nf
  exact le_rfl

theorem norm_curlGradOfSecondDeriv_le (h : Fin 3 × Fin 3 × Fin 3 → ℂ) (il : Fin 3 × Fin 3) :
    ‖curlGradOfSecondDeriv h il‖ ≤ 9 * ∑ t, ‖h t‖ := by
  unfold curlGradOfSecondDeriv
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun m _ => norm_symbol_mul_le il.1 j m h (m, il.2, j))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring_nf
  exact le_rfl

theorem sqrt_cnormSq_le {κ : Type*} [Fintype κ] (x : κ → ℂ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ k, ‖x k‖ ≤ B) :
    Real.sqrt (cnormSq x) ≤ Real.sqrt (Fintype.card κ) * B := by
  calc Real.sqrt (cnormSq x) ≤ Real.sqrt (∑ _k : κ, B ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hB k) 2)
    _ = Real.sqrt (Fintype.card κ) * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB0]

theorem memLp_vortAmp {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ) (σ : ℝ) :
    MemLp (vortAmp (gradField v) ι σ) 2 volume := by
  have hS : MemLp (fun y => ∑ t, ‖modeGrad ι (gradField v) σ y t‖) 2 volume :=
    memLp_finsetSum _ fun t _ => (Internal.SmoothEpsSumSecondPartialsSquare.memLp_grad_entry hv ι σ t).norm
  have hB := (hS.const_mul 9).const_mul (Real.sqrt (Fintype.card (Fin 3)))
  have hc : Continuous (vortAmp (gradField v) ι σ) := by
    have e : vortAmp (gradField v) ι σ = fun y => Real.sqrt (‖vortRe v ι σ y‖ ^ 2 + ‖vortIm v ι σ y‖ ^ 2) :=
      funext fun y => vortAmp_eq v ι σ y
    rw [e]
    exact (((vortRe_contDiff hv ι σ).continuous.norm.pow 2).add
      ((vortIm_contDiff hv ι σ).continuous.norm.pow 2)).sqrt
  refine hB.of_le hc.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have h0 : 0 ≤ ∑ t, ‖modeGrad ι (gradField v) σ y t‖ := Finset.sum_nonneg fun t _ => norm_nonneg _
  have hA : 0 ≤ vortAmp (gradField v) ι σ y := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hA, Real.norm_of_nonneg (by positivity)]
  exact sqrt_cnormSq_le _ (by positivity) fun i => norm_curlOfGrad_le _ i

theorem memLp_vortGradAmp {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ)
    (σ : ℝ) : MemLp (vortGradAmp (secondDerivField v) ι σ) 2 volume := by
  have hS : MemLp (fun y => ∑ t, ‖modeSecondDeriv ι (secondDerivField v) σ y t‖) 2 volume :=
    memLp_finsetSum _ fun t _ => (Internal.SmoothEpsSumSecondPartialsSquare.memLp_secondDeriv_entry hv ι σ t).norm
  have hB := (hS.const_mul 9).const_mul (Real.sqrt (Fintype.card (Fin 3 × Fin 3)))
  have hc : Continuous (vortGradAmp (secondDerivField v) ι σ) := by
    have e : vortGradAmp (secondDerivField v) ι σ = fun y => Real.sqrt (∑ l : Fin 3,
        (‖fderiv ℝ (vortRe v ι σ) y (unitVector l)‖ ^ 2 + ‖fderiv ℝ (vortIm v ι σ) y (unitVector l)‖ ^ 2)) :=
      funext fun y => vortGradAmp_eq hv ι σ y
    rw [e]
    have hpd := (vortRe_contDiff hv ι σ).continuous_fderiv (by norm_num)
    have hqd := (vortIm_contDiff hv ι σ).continuous_fderiv (by norm_num)
    exact (continuous_finsetSum _ fun l _ => ((hpd.clm_apply continuous_const).norm.pow 2).add
      ((hqd.clm_apply continuous_const).norm.pow 2)).sqrt
  refine hB.of_le hc.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have h0 : 0 ≤ ∑ t, ‖modeSecondDeriv ι (secondDerivField v) σ y t‖ := Finset.sum_nonneg fun t _ => norm_nonneg _
  have hA : 0 ≤ vortGradAmp (secondDerivField v) ι σ y := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hA, Real.norm_of_nonneg (by positivity)]
  exact sqrt_cnormSq_le _ (by positivity) fun il => norm_curlGradOfSecondDeriv_le _ il

theorem sspAmp_eq {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ) (σ : ℝ)
    (y : Space) : sspAmp v ι σ y = Real.sqrt (‖sspOf (vortRe v ι σ) y‖ ^ 2 + ‖sspOf (vortIm v ι σ) y‖ ^ 2) := by
  unfold sspAmp cnormSq
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq_norm_eq_re_sq_add_im_sq, curl_sumSecondPartials_mode hv]
  simp

theorem memLp_sspAmp {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ) (σ : ℝ) :
    MemLp (sspAmp v ι σ) 2 volume := by
  have hS : MemLp (fun y => ∑ t, ‖modeGrad ι (gradField (fun s x => -secondDerivTrace (secondDerivField v s x))) σ y t‖)
      2 volume :=
    memLp_finsetSum _ fun t _ => (Internal.SmoothEpsSumSecondPartialsSquare.memLp_sspGrad_entry hv ι σ t).norm
  have hB := (hS.const_mul 9).const_mul (Real.sqrt (Fintype.card (Fin 3)))
  have hc : Continuous (sspAmp v ι σ) := by
    rw [funext fun y => sspAmp_eq hv ι σ y]
    exact (((continuous_sspOf (vortRe_contDiff hv ι σ)).norm.pow 2).add
      ((continuous_sspOf (vortIm_contDiff hv ι σ)).norm.pow 2)).sqrt
  refine hB.of_le hc.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have h0 : 0 ≤ ∑ t, ‖modeGrad ι (gradField (fun s x => -secondDerivTrace (secondDerivField v s x))) σ y t‖ :=
    Finset.sum_nonneg fun t _ => norm_nonneg _
  have hA : 0 ≤ sspAmp v ι σ y := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hA, Real.norm_of_nonneg (by positivity)]
  exact sqrt_cnormSq_le _ (by positivity) fun i => norm_curlOfGrad_le _ i

theorem integrable_amp_pair {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ)
    (σ : ℝ) :
    Integrable (fun y => vortGradAmp (secondDerivField v) ι σ y * vortAmp (gradField v) ι σ y) :=
  (memLp_vortGradAmp hv ι σ).integrable_mul (memLp_vortAmp hv ι σ)

theorem integrable_grad_pair {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ)
    (σ : ℝ) :
    Integrable (fun y => ‖fderiv ℝ (vortRe v ι σ) y‖ * ‖vortIm v ι σ y‖
      + ‖fderiv ℝ (vortIm v ι σ) y‖ * ‖vortRe v ι σ y‖) := by
  have hp := vortRe_contDiff hv ι σ
  have hq := vortIm_contDiff hv ι σ
  refine ((integrable_amp_pair hv ι σ).const_mul 2).mono'
    (((hp.continuous_fderiv (by norm_num)).norm.mul hq.continuous.norm).add
      ((hq.continuous_fderiv (by norm_num)).norm.mul hp.continuous.norm)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have hA := Real.sqrt_nonneg (cnormSq (curlOfGrad (modeGrad ι (gradField v) σ y)))
  have hG := Real.sqrt_nonneg (cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι (secondDerivField v) σ y)))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), two_mul]
  exact add_le_add (mul_le_mul (norm_fderiv_vortRe_le hv ι σ y) (norm_vortIm_le v ι σ y) (norm_nonneg _) hG)
    (mul_le_mul (norm_fderiv_vortIm_le hv ι σ y) (norm_vortRe_le v ι σ y) (norm_nonneg _) hG)

/-- The function `|Δp| |q| + |Δq| |p|` of the viscous term is integrable on `ℝ³` at every time. Here
`v` is a smooth perturbation and `p = vortRe v ι σ`, `q = vortIm v ι σ` are the real and imaginary
parts of its curl mode. The proof bounds the function by `2 · sspAmp · vortAmp`, using
`norm_sspOf_vortRe_le`, `norm_sspOf_vortIm_le`, `norm_vortRe_le` and `norm_vortIm_le`, and the
product is integrable because both amplitudes are in `L²(ℝ³)` (`memLp_sspAmp`, `memLp_vortAmp`). -/
theorem integrable_ssp_pair {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ)
    (σ : ℝ) :
    Integrable (fun y => ‖sspOf (vortRe v ι σ) y‖ * ‖vortIm v ι σ y‖
      + ‖sspOf (vortIm v ι σ) y‖ * ‖vortRe v ι σ y‖) := by
  have hp := vortRe_contDiff hv ι σ
  have hq := vortIm_contDiff hv ι σ
  have hI : Integrable (fun y => sspAmp v ι σ y * vortAmp (gradField v) ι σ y) :=
    (memLp_sspAmp hv ι σ).integrable_mul (memLp_vortAmp hv ι σ)
  refine (hI.const_mul 2).mono'
    (((continuous_sspOf hp).norm.mul hq.continuous.norm).add
      ((continuous_sspOf hq).norm.mul hp.continuous.norm)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have hL : 0 ≤ sspAmp v ι σ y := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), two_mul]
  exact add_le_add (mul_le_mul (norm_sspOf_vortRe_le hv ι σ y) (norm_vortIm_le v ι σ y) (norm_nonneg _) hL)
    (mul_le_mul (norm_sspOf_vortIm_le hv ι σ y) (norm_vortRe_le v ι σ y) (norm_nonneg _) hL)

/-- For one mode, the viscous term of the eps pairing is at least `−∫ ‖∇a‖ |∇ω_ι| |ω_ι|`. Precisely,
under `WeightedSumSecondPartialsPairingHolds`, for a smooth perturbation `v`, a Lipschitz `a` with
`|a| ≤ A`, `‖∇a‖ ≤ Ad`, a mode `ι` and a time `σ`: `−∫ ‖∇a‖ |∇ω_ι| |ω_ι| ≤ ∫ Re(i a ω_ι · conj(curl
(∇(−Δv))_ι))` over `ℝ³`, with `ω_ι` the curl mode of `v`. The proof writes the integrand as
`a (Δp · q − Δq · p)` with `p = vortRe`, `q = vortIm`, applies the hypothesis, which moves one
derivative to the weight, and bounds the new integrand by `flux_sum_le`. -/
theorem mode_lower (hSsp : WeightedSumSecondPartialsPairingHolds) {P : ℝ} {v : ℝ → Space → Space}
    (hv : IsSmoothPerturbation P v) {a : Space → ℝ} {K : NNReal} (ha : LipschitzWith K a) {A Ad : ℝ}
    (haB : ∀ y, |a y| ≤ A) (hgB : ∀ y, ‖fderiv ℝ a y‖ ≤ Ad) (ι : ℤ × ℤ) (σ : ℝ) :
    -(∫ y, ‖fderiv ℝ a y‖ * vortGradAmp (secondDerivField v) ι σ y * vortAmp (gradField v) ι σ y) ≤
      ∫ y, (Complex.I * (a y : ℂ) * cdot (curlOfGrad (modeGrad ι (gradField v) σ y))
        (curlOfGrad (modeGrad ι (gradField (fun s x => -secondDerivTrace (secondDerivField v s x))) σ y))).re := by
  have hp := vortRe_contDiff hv ι σ
  have hq := vortIm_contDiff hv ι σ
  have hac : Continuous a := ha.continuous
  have hpc : Continuous (vortRe v ι σ) := hp.continuous
  have hqc : Continuous (vortIm v ι σ) := hq.continuous
  have hpd : Continuous (fun y => fderiv ℝ (vortRe v ι σ) y) := hp.continuous_fderiv (by norm_num)
  have hqd : Continuous (fun y => fderiv ℝ (vortIm v ι σ) y) := hq.continuous_fderiv (by norm_num)
  have hpl := continuous_sspOf hp
  have hql := continuous_sspOf hq
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (haB 0)
  have hAd0 : 0 ≤ Ad := (norm_nonneg _).trans (hgB 0)
  have e1 : ∀ y, (Complex.I * (a y : ℂ) * cdot (curlOfGrad (modeGrad ι (gradField v) σ y))
      (curlOfGrad (modeGrad ι (gradField (fun s x => -secondDerivTrace (secondDerivField v s x))) σ y))).re =
      a y * (inner ℝ (sspOf (vortRe v ι σ) y) (vortIm v ι σ y)
        - inner ℝ (sspOf (vortIm v ι σ) y) (vortRe v ι σ y)) := by
    intro y
    refine re_I_cdot _ _ _ (vortRe v ι σ y) (vortIm v ι σ y) _ _ (fun i => ?_)
      (fun i => curl_sumSecondPartials_mode hv ι σ y i)
    rw [vortRe_apply, vortIm_apply, Complex.re_add_im]
  have hX : ∀ (D E : Space → Space) y, |inner ℝ (D y) (vortIm v ι σ y) - inner ℝ (E y) (vortRe v ι σ y)|
      ≤ ‖D y‖ * ‖vortIm v ι σ y‖ + ‖E y‖ * ‖vortRe v ι σ y‖ := fun D E y =>
    (abs_sub _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  have int1 : Integrable (fun y => a y * (inner ℝ (secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ (vortRe v ι σ) x) y))
      (vortIm v ι σ y) - inner ℝ (secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ (vortIm v ι σ) x) y)) (vortRe v ι σ y))) := by
    refine ((integrable_ssp_pair hv ι σ).const_mul A).mono'
      (hac.mul (((continuous_inner).comp (hpl.prodMk hqc)).sub
        ((continuous_inner).comp (hql.prodMk hpc)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (haB y) (hX (sspOf (vortRe v ι σ)) (sspOf (vortIm v ι σ)) y) (abs_nonneg _) hA0
  have hgm : AEStronglyMeasurable (fun y => ‖fderiv ℝ a y‖) volume :=
    (measurable_fderiv ℝ a).norm.aestronglyMeasurable
  have hXc : Continuous (fun y => ‖fderiv ℝ (vortRe v ι σ) y‖ * ‖vortIm v ι σ y‖
      + ‖fderiv ℝ (vortIm v ι σ) y‖ * ‖vortRe v ι σ y‖) :=
    (hpd.norm.mul hqc.norm).add (hqd.norm.mul hpc.norm)
  have hXn : ∀ y, 0 ≤ ‖fderiv ℝ (vortRe v ι σ) y‖ * ‖vortIm v ι σ y‖
      + ‖fderiv ℝ (vortIm v ι σ) y‖ * ‖vortRe v ι σ y‖ := fun y => by positivity
  have int2 : Integrable (fun y => ‖fderiv ℝ a y‖ * (‖fderiv ℝ (vortRe v ι σ) y‖ * ‖vortIm v ι σ y‖
      + ‖fderiv ℝ (vortIm v ι σ) y‖ * ‖vortRe v ι σ y‖)) := by
    refine ((integrable_grad_pair hv ι σ).const_mul Ad).mono' (hgm.mul hXc.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hXn y))]
    exact mul_le_mul_of_nonneg_right (hgB y) (hXn y)
  have int3 : Integrable (fun y => |a y| * (‖fderiv ℝ (vortRe v ι σ) y‖ * ‖vortIm v ι σ y‖
      + ‖fderiv ℝ (vortIm v ι σ) y‖ * ‖vortRe v ι σ y‖) / (1 + ‖y‖)) := by
    refine ((integrable_grad_pair hv ι σ).const_mul A).mono'
      (((hac.abs.mul hXc).div (continuous_const.add continuous_norm)
        (fun y => (add_pos_of_pos_of_nonneg one_pos (norm_nonneg y)).ne')).aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
    have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
    have h0 : 0 ≤ |a y| * (‖fderiv ℝ (vortRe v ι σ) y‖ * ‖vortIm v ι σ y‖
      + ‖fderiv ℝ (vortIm v ι σ) y‖ * ‖vortRe v ι σ y‖) := mul_nonneg (abs_nonneg _) (hXn y)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (by positivity))]
    exact (div_le_self h0 h1).trans (mul_le_mul_of_nonneg_right (haB y) (hXn y))
  have hL := hSsp a K (vortRe v ι σ) (vortIm v ι σ) ha hp hq int1 int2 int3
  have eR : (∫ y, (Complex.I * (a y : ℂ) * cdot (curlOfGrad (modeGrad ι (gradField v) σ y))
      (curlOfGrad (modeGrad ι (gradField (fun s x => -secondDerivTrace (secondDerivField v s x))) σ y))).re) =
      ∫ y, a y * (inner ℝ (secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ (vortRe v ι σ) x) y))
      (vortIm v ι σ y) - inner ℝ (secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ (vortIm v ι σ) x) y)) (vortRe v ι σ y)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => e1 y)
  rw [eR, hL, neg_le_neg_iff]
  have hamp := integrable_amp_pair hv ι σ
  have hpt : ∀ y, |∑ l : Fin 3, fderiv ℝ a y (unitVector l)
      * (inner ℝ (fderiv ℝ (vortRe v ι σ) y (unitVector l)) (vortIm v ι σ y)
        - inner ℝ (fderiv ℝ (vortIm v ι σ) y (unitVector l)) (vortRe v ι σ y))|
      ≤ ‖fderiv ℝ a y‖ * vortGradAmp (secondDerivField v) ι σ y * vortAmp (gradField v) ι σ y := by
    intro y
    rw [vortGradAmp_eq hv, vortAmp_eq, mul_assoc]
    exact flux_sum_le _ _ _ _ _
  have hampn : ∀ y, 0 ≤ vortGradAmp (secondDerivField v) ι σ y * vortAmp (gradField v) ι σ y := fun y =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have intE : Integrable (fun y => ‖fderiv ℝ a y‖ * vortGradAmp (secondDerivField v) ι σ y * vortAmp (gradField v) ι σ y) := by
    refine (hamp.const_mul Ad).mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · have := hgm.mul hamp.aestronglyMeasurable
      refine this.congr (Filter.Eventually.of_forall fun y => ?_)
      simp only [Pi.mul_apply, mul_assoc]
    · rw [Real.norm_eq_abs, mul_assoc, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hampn y))]
      exact mul_le_mul_of_nonneg_right (hgB y) (hampn y)
  have hSm : AEStronglyMeasurable (fun y => ∑ l : Fin 3, fderiv ℝ a y (unitVector l)
      * (inner ℝ (fderiv ℝ (vortRe v ι σ) y (unitVector l)) (vortIm v ι σ y)
        - inner ℝ (fderiv ℝ (vortIm v ι σ) y (unitVector l)) (vortRe v ι σ y))) volume := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun l _ => ?_
    refine (measurable_fderiv_apply_const ℝ a (unitVector l)).aestronglyMeasurable.mul ?_
    exact (((continuous_inner).comp ((hpd.clm_apply continuous_const).prodMk hqc)).sub
      ((continuous_inner).comp ((hqd.clm_apply continuous_const).prodMk hpc))).aestronglyMeasurable
  have intS := intE.mono' hSm (Filter.Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]
    exact hpt y)
  exact integral_mono intS intE fun y => (le_abs_self _).trans (hpt y)

end Internal.SmoothEpsSumSecondPartials

end Coercive

end Breakdown
