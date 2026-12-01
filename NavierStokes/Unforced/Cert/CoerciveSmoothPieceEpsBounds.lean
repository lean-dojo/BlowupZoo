/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoercivePieceAbsorbMeasure
public import NavierStokes.Unforced.Cert.CoerciveRotation

/-!
# Bounds for the modes of a decaying profile and for its suprema over times and rotations

For a profile `W` with `|∇ʲW(σ, y)| ≤ D/(1 + |y|)^(j+1)`, `j ≤ 2`, we bound the amplitudes of its
modes and its suprema over times and rotations in terms of `D` and `|y|`.
`Breakdown.Coercive.Internal.SmoothPieceEps.gradAmp_le`, for example, bounds the amplitude of every
mode of `∇W` at `y` by `9D/(1 + |y|)²`, where the factor counts the components.
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsNeg` and
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuNeg` use the bounds for the rest and block terms of
the piece estimates.

## Motivation

The rest and block terms of the piece estimates contain amplitudes of the modes of the
profile `W` and suprema of `W` over all times and rotations. How large are they? This module
bounds them by the decay constant of `W`. It serves the coercive theorems (chains coercive and
cell; question `unforced`), and the cell layer uses the general bounds.

## The idea

Assume `|∇ʲW(σ, y)| ≤ D/(1 + |y|)^(j+1)` for `j ≤ 2`. A mode average of a function bounded by
`K` is bounded by `K`, and a rotation about the axis keeps `|y|`. So the amplitude of every
mode of `W` at `y` is at most `3D/(1 + |y|)`, of `∇W` at most `9D/(1 + |y|)²`, and of `∇²W`
at most `27D/(1 + |y|)³`; the factors count the components. The map `curlVec` is linear with
`|curlVec G| ≤ 27 ‖G‖`, which gives bounds for the modes of `curl W` and of `∇ curl W`. The
suprema over times and rotations satisfy `frameSpeedSup W a y ≤ D + (½ + 2|a|) |y|`,
`vortSup W y ≤ 27D/(1 + |y|)²` and `vortGradSup W y ≤ 27D/(1 + |y|)³`.

## Main results

* **general lemma** `Breakdown.modeAverage_norm_le` (in
  `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`),
  `Breakdown.Coercive.Internal.SmoothPieceEps.sqrt_cnormSq_le`: a mode average of a function bounded
  by `K` has norm at most `K`; a vector with `n` components of norm at most `K` has amplitude at
  most `n K`.
* **all** `Breakdown.Coercive.Internal.SmoothPieceEps.velAmp_le`,
  `Breakdown.Coercive.Internal.SmoothPieceEps.gradAmp_le`,
  `Breakdown.Coercive.Internal.SmoothPieceEps.secondDerivAmp_le`: the three bounds of the
  amplitudes of the modes of `W`, `∇W` and `∇²W`, for every `W` with the decay above.
* **all** `Breakdown.Coercive.Internal.SmoothPieceEps.vortAmp_le`,
  `Breakdown.Coercive.Internal.SmoothPieceEps.vortGradAmp_le`: the amplitudes of the modes of
  `curl W` and of `∇ curl W` are at most `144D/(1 + |y|)²` and `729D/(1 + |y|)³`.
* **all** `Breakdown.Coercive.Internal.SmoothPieceEps.frameSpeedSup_le`,
  `Breakdown.Coercive.Internal.SmoothPieceEps.vortSup_le`,
  `Breakdown.Coercive.Internal.SmoothPieceEps.vortGradSup_le`: the three bounds of the suprema;
  the last one for a `C²` profile.
* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceEps.frameSpeedSup_nonneg`,
  `Breakdown.Coercive.Internal.SmoothPieceEps.vortSup_nonneg`,
  `Breakdown.Coercive.Internal.SmoothPieceEps.vortGradSup_nonneg`, `Breakdown.decay_const_nonneg`
  (in `NavierStokes.Unforced.Space.Coord`): the suprema are nonnegative, and the decay constant `D`
  is nonnegative.
* **definition** `Breakdown.Coercive.Internal.SmoothPieceEps.curlLinear`, with
  `Breakdown.Coercive.Internal.SmoothPieceEps.curlLinear_apply`,
  `Breakdown.Coercive.Internal.SmoothPieceEps.curlVec_add`,
  `Breakdown.Coercive.Internal.SmoothPieceEps.curlVec_smul` and `Breakdown.norm_curlVec_le` (in
  `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`): `curlVec` as a continuous linear map, and
  `‖curlVec G‖ ≤ 27 ‖G‖`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceEps.norm_perp_le`,
  `Breakdown.norm_rot_unit` (in `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`),
  `Breakdown.coord_abs_le` (in `NavierStokes.Unforced.Space.Coord`), `Breakdown.norm_unitVector` (in
  `NavierStokes.Unforced.Space.Coord`): `|(-x₂, x₁, 0)| ≤ 2 |x|`, the rotated unit vectors and the
  unit vectors have norm one, and `|xᵢ| ≤ ‖x‖`.

The module has no further public declarations.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoercivePieceAbsorbMeasure` and
`NavierStokes.Unforced.Cert.CoerciveRotation`. The bounds are used by
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsNeg`,
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuNeg`, the modules
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageRestEps` and
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageRestMu` of the passage to the limit,
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps`, and by
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow` of the cell layer.

## What stays open

Nothing: the lemmas are proved as stated. The constants are not sharp.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothPieceEps

theorem sqrt_cnormSq_le {β : Type*} [Fintype β] (x : β → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ b, ‖x b‖ ≤ K) : Real.sqrt (cnormSq x) ≤ Fintype.card β * K := by
  have hc : (1 : ℝ) ≤ Fintype.card β ∨ Fintype.card β = 0 := by
    rcases Nat.eq_zero_or_pos (Fintype.card β) with h0 | h0
    · right; exact_mod_cast h0
    · left; exact_mod_cast h0
  have hs : cnormSq x ≤ Fintype.card β * K ^ 2 := by
    unfold cnormSq
    calc ∑ b, ‖x b‖ ^ 2 ≤ ∑ _b : β, K ^ 2 :=
          Finset.sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) (h b) 2
      _ = Fintype.card β * K ^ 2 := by simp [Finset.sum_const, Finset.card_univ]
  rcases hc with hc | hc
  · have : cnormSq x ≤ (Fintype.card β * K) ^ 2 := by
      calc cnormSq x ≤ Fintype.card β * K ^ 2 := hs
        _ ≤ (Fintype.card β * K) ^ 2 := by nlinarith [sq_nonneg K]
    calc Real.sqrt (cnormSq x) ≤ Real.sqrt ((Fintype.card β * K) ^ 2) := Real.sqrt_le_sqrt this
      _ = Fintype.card β * K := Real.sqrt_sq (by positivity)
  · rw [hc] at hs ⊢
    simp only [Nat.cast_zero, zero_mul] at hs ⊢
    rw [Real.sqrt_eq_zero'.2 hs]

section Amplitudes

variable (W : ℝ → Space → Space) {D : ℝ}
  (hD : ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
include hD

theorem velAmp_le (α : ℤ × ℤ) (σ : ℝ) (y : Space) : velAmp W α σ y ≤ 3 * (D / (1 + ‖y‖)) := by
  have hb : ∀ s x, ‖W s x‖ ≤ D / (1 + ‖x‖) := fun s x => by
    have := hD s x 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero, zero_add, pow_one] at this
  have hK : 0 ≤ D / (1 + ‖y‖) := le_trans (norm_nonneg _) (hb 0 y)
  have := sqrt_cnormSq_le (modeVel α W σ y) hK fun i => by
    refine modeAverage_norm_le α _ i fun τ φ => ?_
    refine le_trans (coord_abs_le _ i) ?_
    rw [rot_norm]
    have := hb (σ + τ) (axialRot φ y)
    rwa [rot_norm] at this
  simpa [velAmp] using this

theorem gradAmp_le (α : ℤ × ℤ) (σ : ℝ) (y : Space) :
    gradAmp (gradField W) α σ y ≤ 9 * (D / (1 + ‖y‖) ^ 2) := by
  have hb : ∀ s x, ‖fderiv ℝ (W s) x‖ ≤ D / (1 + ‖x‖) ^ 2 := fun s x => by
    have := hD s x 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at this
  have hK : 0 ≤ D / (1 + ‖y‖) ^ 2 := le_trans (norm_nonneg _) (hb 0 y)
  have := sqrt_cnormSq_le (modeGrad α (gradField W) σ y) hK fun ij => by
    refine modeAverage_norm_le α _ ij fun τ φ => ?_
    refine le_trans (coord_abs_le _ _) ?_
    rw [rot_norm]
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    rw [norm_rot_unit, mul_one]
    have := hb (σ + τ) (axialRot φ y)
    rwa [rot_norm] at this
  simpa [gradAmp] using this

theorem secondDerivAmp_le (α : ℤ × ℤ) (σ : ℝ) (y : Space) :
    secondDerivAmp (secondDerivField W) α σ y ≤ 27 * (D / (1 + ‖y‖) ^ 3) := by
  have hb : ∀ s x, ‖fderiv ℝ (fun x => fderiv ℝ (W s) x) x‖ ≤ D / (1 + ‖x‖) ^ 3 := fun s x => by
    have := hD s x 2 le_rfl
    have e : ‖iteratedFDeriv ℝ 1 (fderiv ℝ (W s)) x‖ = ‖iteratedFDeriv ℝ (1 + 1) (W s) x‖ :=
      norm_iteratedFDeriv_fderiv
    rw [norm_iteratedFDeriv_one] at e
    rw [show (fun x => fderiv ℝ (W s) x) = fderiv ℝ (W s) from rfl, e]
    simpa using this
  have hK : 0 ≤ D / (1 + ‖y‖) ^ 3 := le_trans (norm_nonneg _) (hb 0 y)
  have := sqrt_cnormSq_le (modeSecondDeriv α (secondDerivField W) σ y) hK fun ijl => by
    refine modeAverage_norm_le α _ ijl fun τ φ => ?_
    refine le_trans (coord_abs_le _ _) ?_
    rw [rot_norm]
    refine le_trans (ContinuousLinearMap.le_opNorm₂ _ _ _) ?_
    rw [norm_rot_unit, norm_rot_unit, mul_one, mul_one]
    have := hb (σ + τ) (axialRot φ y)
    rwa [rot_norm] at this
  simpa [secondDerivAmp] using this

theorem vortAmp_le (α : ℤ × ℤ) (σ : ℝ) (y : Space) :
    vortAmp (gradField W) α σ y ≤ 16 * (9 * (D / (1 + ‖y‖) ^ 2)) := by
  have h1 := gradAmp_le W hD α σ y
  have h0 : 0 ≤ gradAmp (gradField W) α σ y := Real.sqrt_nonneg _
  unfold vortAmp
  calc Real.sqrt (cnormSq (curlOfGrad (modeGrad α (gradField W) σ y)))
      ≤ Real.sqrt (16 ^ 2 * cnormSq (modeGrad α (gradField W) σ y)) :=
        Real.sqrt_le_sqrt (le_trans (Internal.PieceAbsorb.cnormSq_curlOfGrad_le _)
          (mul_le_mul_of_nonneg_right (by norm_num) (cnorm_nonneg _)))
    _ = 16 * gradAmp (gradField W) α σ y := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; rfl
    _ ≤ 16 * (9 * (D / (1 + ‖y‖) ^ 2)) := by linarith

theorem vortGradAmp_le (α : ℤ × ℤ) (σ : ℝ) (y : Space) :
    vortGradAmp (secondDerivField W) α σ y ≤ 27 * (27 * (D / (1 + ‖y‖) ^ 3)) := by
  have h1 := secondDerivAmp_le W hD α σ y
  unfold vortGradAmp
  calc Real.sqrt (cnormSq (curlGradOfSecondDeriv (modeSecondDeriv α (secondDerivField W) σ y)))
      ≤ Real.sqrt (27 ^ 2 * cnormSq (modeSecondDeriv α (secondDerivField W) σ y)) :=
        Real.sqrt_le_sqrt (le_trans (Internal.PieceAbsorb.cnormSq_curlGradOfSecondDeriv_le _)
          (mul_le_mul_of_nonneg_right (by norm_num) (cnorm_nonneg _)))
    _ = 27 * secondDerivAmp (secondDerivField W) α σ y := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; rfl
    _ ≤ 27 * (27 * (D / (1 + ‖y‖) ^ 3)) := by linarith

end Amplitudes

section Sups

theorem frameSpeedSup_nonneg (W : ℝ → Space → Space) (a : ℝ) (y : Space) : 0 ≤ frameSpeedSup W a y :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem vortSup_nonneg (W : ℝ → Space → Space) (y : Space) : 0 ≤ vortSup W y :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem vortGradSup_nonneg (W : ℝ → Space → Space) (y : Space) : 0 ≤ vortGradSup W y :=
  Real.iSup_nonneg fun _ => norm_nonneg _


theorem norm_perp_le (x : Space) : ‖-(x 1) • unitVector 0 + x 0 • unitVector 1‖ ≤ 2 * ‖x‖ := by
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_smul, norm_smul, norm_unitVector, norm_unitVector, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_neg]
  linarith [coord_abs_le x 0, coord_abs_le x 1]

variable (W : ℝ → Space → Space) {D : ℝ}
  (hD : ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
include hD

theorem frameSpeedSup_le (a : ℝ) (y : Space) :
    frameSpeedSup W a y ≤ D + (1 / 2 + 2 * |a|) * ‖y‖ := by
  have hD0 := decay_const_nonneg W hD
  refine Real.iSup_le (fun p => ?_) (by positivity)
  have hb : ‖W p.1 (axialRot p.2 y)‖ ≤ D := by
    have := hD p.1 (axialRot p.2 y) 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, zero_add, pow_one] at this
    refine le_trans this (div_le_self hD0 ?_)
    linarith [norm_nonneg (axialRot p.2 y)]
  have hr := rot_norm p.2 y
  refine le_trans (norm_sub_le _ _) ?_
  refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hr]
  have hp := norm_perp_le (axialRot p.2 y)
  rw [hr] at hp
  have : |a| * ‖-(axialRot p.2 y 1) • unitVector 0 + axialRot p.2 y 0 • unitVector 1‖ ≤ |a| * (2 * ‖y‖) :=
    mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith [abs_nonneg a, norm_nonneg y]

theorem vortSup_le (y : Space) : vortSup W y ≤ 27 * (D / (1 + ‖y‖) ^ 2) := by
  have hD0 := decay_const_nonneg W hD
  refine Real.iSup_le (fun p => ?_) (by positivity)
  refine le_trans (norm_curlVec_le _) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have := hD p.1 (axialRot p.2 y) 1 (by norm_num)
  rwa [norm_iteratedFDeriv_one, rot_norm] at this

end Sups

theorem curlVec_add (G K : Space →L[ℝ] Space) : curlVec (G + K) = curlVec G + curlVec K := by
  unfold curlVec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [add_apply, PiLp.add_apply]
  ring

theorem curlVec_smul (c : ℝ) (G : Space →L[ℝ] Space) : curlVec (c • G) = c • curlVec G := by
  unfold curlVec
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

def curlLinear : (Space →L[ℝ] Space) →L[ℝ] Space :=
  LinearMap.mkContinuous
    { toFun := curlVec
      map_add' := curlVec_add
      map_smul' := curlVec_smul } 27 fun G => norm_curlVec_le G

theorem curlLinear_apply (G : Space →L[ℝ] Space) : curlLinear G = curlVec G := rfl

theorem vortGradSup_le (W : ℝ → Space → Space) {D : ℝ}
    (hD : ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (y : Space) :
    vortGradSup W y ≤ 27 * (D / (1 + ‖y‖) ^ 3) := by
  have hD0 := decay_const_nonneg W hD
  refine Real.iSup_le (fun p => ?_) (by positivity)
  have hWs : ContDiff ℝ 2 (W p.1) := by
    have : (W p.1) = (fun z : ℝ × Space => W z.1 z.2) ∘ (fun x : Space => (p.1, x)) := rfl
    rw [this]
    exact hW.comp (contDiff_const.prodMk contDiff_id)
  have hdiff : Differentiable ℝ (fderiv ℝ (W p.1)) :=
    (hWs.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : (fun x => curlVec (fderiv ℝ (W p.1) x)) = (curlLinear ∘ fderiv ℝ (W p.1)) := rfl
  rw [e, (curlLinear.hasFDerivAt.comp _ (hdiff _).hasFDerivAt).fderiv]
  refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
  refine mul_le_mul (LinearMap.mkContinuous_norm_le _ (by norm_num) _) ?_ (norm_nonneg _) (by norm_num)
  have h2 := hD p.1 (axialRot p.2 y) 2 le_rfl
  have e2 : ‖iteratedFDeriv ℝ 1 (fderiv ℝ (W p.1)) (axialRot p.2 y)‖
      = ‖iteratedFDeriv ℝ (1 + 1) (W p.1) (axialRot p.2 y)‖ := norm_iteratedFDeriv_fderiv
  rw [norm_iteratedFDeriv_one] at e2
  rw [e2]
  simpa [rot_norm] using h2

end Internal.SmoothPieceEps

end Coercive

end Breakdown
