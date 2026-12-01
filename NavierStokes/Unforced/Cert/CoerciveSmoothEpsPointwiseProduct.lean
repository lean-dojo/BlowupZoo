/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsRestDefs
public import NavierStokes.Unforced.Cert.CoerciveSmoothMuWave
import PDE.Analysis.Complex.Exponential
import PDE.Analysis.Complex.Numbers
import PDE.Analysis.Topology.Continuity

/-!
# The modes of a product with a profile that has finitely many harmonics

For a continuous field `K` of linear maps and a field `u` with finitely many harmonics in time and
angle, the modes of `K u` are a finite convolution in the mode index.
`Breakdown.Coercive.Internal.SmoothEpsPointwise.mode_product_vec` states it: if the rotated shifts
of `u` at a point are `d + Σ_{α ∈ s} e^{i(2π α₁ τ + α₂ φ)} c_α`, the mode `ι` of `K u` there is
`K_ι d + Σ_{α ∈ s} K_{ι−α} c_α`. `Breakdown.Coercive.Internal.SmoothEpsPointwise.velW_expansion`
expands a profile with finitely many harmonics in this way, and
`NavierStokes.Unforced.Cert.CoerciveSmoothEpsPointwiseModes` uses both.

## Motivation

The linearized equation multiplies the perturbation by the profile and its derivatives. The
coercive theorems assume that the profile has finitely many harmonics in time and angle.
This module computes the modes of such a product. It serves the coercive estimate of a
certificate (question `unforced`). The chains coercive and cell reach it.

## The idea

Let `W = Re W_{(0,0)} + Σ_{α ∈ s} Re W_α` for a finite set `s` of harmonics that is closed under
`α ↦ −α`. The mode `−α` of a real field is the conjugate of the mode `α`. So the rotated and
shifted field is a finite Fourier series in the shift `τ` and the angle `φ`:
`R_{−φ} W(σ + τ, R_φ y) = mean W(y) + Σ_{α ∈ s} e^{i(2π α₁ τ + α₂ φ)} W_α(σ, y)`. The same holds for
the gradient and for the curl of `W`. If `u` has such a series with coefficients `d` and `c_α`,
the mode `ι` of a product `K u` is `K_ι d + Σ_α K_{ι−α} c_α`: a convolution in the index of the
mode. Its amplitude is at most `|K_ι| |d| + Σ_α |c_α| |K_{ι−α}|`.

## Main results

* **general lemma** `Breakdown.Coercive.Internal.SmoothEpsPointwise.mode_product_vec`: for a
  continuous field `K` of linear maps and a field `u` whose rotated shifts have the finite
  series with coefficients `d`, `c_α`, the mode `ι` of `K u` is
  `Σ_j (K_ι(i, j) d_j + Σ_α K_{ι−α}(i, j) c_α(j))`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothEpsPointwise.cnorm3_product_le`: the
  amplitude of such a sum is at most `|g_ι| |d| + Σ_α |c_α| |g_{ι−α}|`.
* **all** `Breakdown.Coercive.Internal.SmoothEpsPointwise.velW_expansion`,
  `Breakdown.Coercive.Internal.SmoothEpsPointwise.gradW_expansion`,
  `Breakdown.Coercive.Internal.SmoothEpsPointwise.vortW_expansion`: for a periodic profile of
  class `C²` with the harmonics `s` (and a bounded gradient for the last two), the finite
  series of the rotated shifts of `W`, of `∇W` and of `curl W`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothEpsPointwise.grad_bound_of_decay`: a profile
  with `‖∇ʲW‖ ≤ D/(1 + |y|)^(j+1)` for `j ≤ 2` has a bounded gradient.
* **general lemma** `Breakdown.Coercive.Internal.SmoothEpsPointwise.modeGrad_vort_eq`: for `v` of
  class `C²`, the gradient mode of the vorticity is the curl contraction of the second derivative
  mode.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsRestDefs` and
`NavierStokes.Unforced.Cert.CoerciveSmoothMuWave`. Its results are used in
`NavierStokes.Unforced.Cert.CoerciveSmoothEpsPointwiseModes`,
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionParts` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsTransport`. That the mode `−α` of the
velocity is the conjugate of the mode `α` is taken from
`Breakdown.Coercive.Internal.SmoothPieceMuDivergence.modeVel_neg`.

The module uses the shared lemma `Breakdown.Coercive.Internal.MuSmooth.cnorm3_real` of
`NavierStokes.Unforced.Cert.CoerciveSmoothMuWave`.

## What stays open

The expansion of the profile in finitely many harmonics is a hypothesis of each statement.
In the coercive theorems it is a clause of the validity of the flow bounds, for mode
weights, and of the admissibility of the weights, for piece weights.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothEpsPointwise

open Internal.SmoothPieceEpsCore Internal.MuSmooth Internal.PieceAbsorb

theorem grad_bound_of_decay {W : ℝ → Space → Space}
    (hD : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) :
    ∃ B, ∀ s x, ‖fderiv ℝ (W s) x‖ ≤ B := by
  obtain ⟨D, hD⟩ := hD
  refine ⟨|D|, fun s x => ?_⟩
  have h := hD s x 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at h
  refine h.trans ?_
  have hp : 1 ≤ (1 + ‖x‖) ^ (1 + 1) := one_le_pow₀ (by linarith [norm_nonneg x])
  calc D / (1 + ‖x‖) ^ (1 + 1) ≤ |D| / (1 + ‖x‖) ^ (1 + 1) :=
        div_le_div_of_nonneg_right (le_abs_self D) (by positivity)
    _ ≤ |D| := div_le_self (abs_nonneg D) hp

theorem velW_expansion {W : ℝ → Space → Space} (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2))
    (hWp : IsTimePeriodic W) (s : Finset (ℤ × ℤ)) (hs : ∀ α ∈ s, -α ∈ s)
    (hh : ∀ σ y i, W σ y i = (modeVel (0, 0) W σ y i).re + ∑ α ∈ s, (modeVel α W σ y i).re)
    (σ τ φ : ℝ) (y : Space) (j : Fin 3) :
    ((axialRot (-φ) (W (σ + τ) (axialRot φ y)) j : ℝ) : ℂ)
      = ((meanField W y j : ℝ) : ℂ)
        + ∑ α ∈ s, Complex.exp (((2 * Real.pi * α.1 * τ + α.2 * φ : ℝ) : ℂ) * Complex.I) * modeVel α W σ y j := by
  rw [rot_field_expansion hW.continuous hWp s hh σ τ φ y j, Complex.ofReal_add]
  congr 1
  · unfold meanField
    rw [sum_unit_apply (fun k => (modeVel (0, 0) W 0 y k).re) j, modeVel_mean_shift hWp σ y j]
  · exact ofReal_sum_re_eq_sum_of_conj s hs _ fun α => by rw [exp_neg_index_eq_conj_exp, Breakdown.Coercive.Internal.SmoothPieceMuDivergence.modeVel_neg, map_mul]

theorem gradW_expansion {W : ℝ → Space → Space} (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2))
    {B : ℝ} (hB : ∀ s y, ‖fderiv ℝ (W s) y‖ ≤ B) (hWp : IsTimePeriodic W) (s : Finset (ℤ × ℤ))
    (hs : ∀ α ∈ s, -α ∈ s)
    (hh : ∀ σ y i, W σ y i = (modeVel (0, 0) W σ y i).re + ∑ α ∈ s, (modeVel α W σ y i).re)
    (σ τ φ : ℝ) (y : Space) (i j : Fin 3) :
    ((axialRot (-φ) (fderiv ℝ (W (σ + τ)) (axialRot φ y) (axialRot φ (unitVector j))) i : ℝ) : ℂ)
      = ((fderiv ℝ (meanField W) y (unitVector j) i : ℝ) : ℂ)
        + ∑ α ∈ s, Complex.exp (((2 * Real.pi * α.1 * τ + α.2 * φ : ℝ) : ℂ) * Complex.I)
          * modeGrad α (gradField W) σ y (i, j) := by
  rw [grad_expansion hW hB hWp s hh σ τ φ y i j, Complex.ofReal_add]
  congr 1
  · rw [meanField_fderiv_apply hW hB hWp σ y i j]
  · exact ofReal_sum_re_eq_sum_of_conj s hs _ fun α => by rw [exp_neg_index_eq_conj_exp, modeGrad_neg, map_mul]

theorem vortW_expansion {W : ℝ → Space → Space} (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2))
    {B : ℝ} (hB : ∀ s y, ‖fderiv ℝ (W s) y‖ ≤ B) (hWp : IsTimePeriodic W) (s : Finset (ℤ × ℤ))
    (hs : ∀ α ∈ s, -α ∈ s)
    (hh : ∀ σ y i, W σ y i = (modeVel (0, 0) W σ y i).re + ∑ α ∈ s, (modeVel α W σ y i).re)
    (σ τ φ : ℝ) (y : Space) (j : Fin 3) :
    ((axialRot (-φ) (vortField W (σ + τ) (axialRot φ y)) j : ℝ) : ℂ)
      = ((curlVec (fderiv ℝ (meanField W) y) j : ℝ) : ℂ)
        + ∑ α ∈ s, Complex.exp (((2 * Real.pi * α.1 * τ + α.2 * φ : ℝ) : ℂ) * Complex.I)
          * curlOfGrad (modeGrad α (gradField W) σ y) j := by
  unfold vortField
  rw [← curlVec_conj φ _ j, curlVec_apply]
  push_cast
  simp_rw [gradW_expansion hW hB hWp s hs hh σ τ φ y]
  unfold curlOfGrad
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  simp only [Fin.sum_univ_three, Finset.sum_add_distrib]
  simp only [mul_left_comm]
  push_cast
  rfl

/-- The component `i` of the mode `ι` of `K u` at `(σ, y)` is
`Σ_j (K_ι(i, j) d_j + Σ_α K_{ι−α}(i, j) c_α(j))`, with the modes `K_κ = modeGrad κ K`. Here `K` is a
continuous field of linear maps, and the rotated shifts of `u` at `(σ, y)` have the finite series
`d_j + Σ_{α ∈ s} e^{i(2π α₁ τ + α₂ φ)} c_α(j)` in the shift `τ` and the angle `φ`. -/
theorem mode_product_vec (s : Finset (ℤ × ℤ)) (K : ℝ → Space → (Space →L[ℝ] Space))
    (hK : Continuous fun z : ℝ × Space => K z.1 z.2) (u : ℝ → Space → Space) (σ : ℝ) (y : Space)
    (d : Fin 3 → ℝ) (c : ℤ × ℤ → Fin 3 → ℂ)
    (hU : ∀ τ φ : ℝ, ∀ j : Fin 3, ((axialRot (-φ) (u (σ + τ) (axialRot φ y)) j : ℝ) : ℂ)
        = (d j : ℂ) + ∑ α ∈ s, Complex.exp (((2 * Real.pi * α.1 * τ + α.2 * φ : ℝ) : ℂ) * Complex.I) * c α j)
    (ι : ℤ × ℤ) (i : Fin 3) :
    modeVel ι (fun σ y => K σ y (u σ y)) σ y i
      = ∑ j : Fin 3, (modeGrad ι K σ y (i, j) * (d j : ℂ)
        + ∑ α ∈ s, modeGrad (ι - α) K σ y (i, j) * c α j) := by
  set E : ℤ × ℤ → ℝ → ℝ → ℂ := fun κ τ φ =>
    Complex.exp (-(((2 * Real.pi * κ.1 * τ + κ.2 * φ : ℝ) : ℂ) * Complex.I)) with hEdef
  set Kc : Fin 3 → ℝ → ℝ → ℂ := fun j τ φ =>
    ((axialRot (-φ) (K (σ + τ) (axialRot φ y) (axialRot φ (unitVector j))) i : ℝ) : ℂ) with hKdef
  have hKc : ∀ j, Continuous fun p : ℝ × ℝ => Kc j p.1 p.2 := by
    intro j
    have h0 : Continuous fun p : ℝ × ℝ => K (σ + p.1) (axialRot p.2 y) :=
      hK.comp ((continuous_const.add continuous_fst).prodMk
        (continuous_axialRot_of continuous_snd continuous_const))
    have h1 : Continuous fun p : ℝ × ℝ => K (σ + p.1) (axialRot p.2 y) (axialRot p.2 (unitVector j)) :=
      h0.clm_apply (continuous_axialRot_of continuous_snd continuous_const)
    have h2 := continuous_axialRot_of continuous_snd.neg h1
    exact Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp h2)
  have hEc : ∀ κ, Continuous fun p : ℝ × ℝ => E κ p.1 p.2 := fun κ => continuous_cexp_neg_pair_mul_I κ
  have hmg : ∀ κ j, modeGrad κ K σ y (i, j) = (1 / (2 * Real.pi) : ℂ) * boxInt (fun τ φ => E κ τ φ * Kc j τ φ) :=
    fun κ j => rfl
  have hpt : ∀ τ φ, E ι τ φ * ((axialRot (-φ) (K (σ + τ) (axialRot φ y) (u (σ + τ) (axialRot φ y))) i : ℝ) : ℂ)
      = ∑ j : Fin 3, ((d j : ℂ) * (E ι τ φ * Kc j τ φ)
        + ∑ α ∈ s, c α j * (E (ι - α) τ φ * Kc j τ φ)) := by
    intro τ φ
    rw [rot_apply_clm]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hU τ φ j]
    have hx : ∀ α, E (ι - α) τ φ
        = E ι τ φ * Complex.exp (((2 * Real.pi * α.1 * τ + α.2 * φ : ℝ) : ℂ) * Complex.I) :=
      fun α => (exp_neg_mul_exp_index_sub ι α τ φ).symm
    simp_rw [hx]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · simp only [hKdef]
      ring
    · refine Finset.sum_congr rfl fun α _ => ?_
      simp only [hKdef]
      ring
  have hlhs : modeVel ι (fun σ y => K σ y (u σ y)) σ y i
      = (1 / (2 * Real.pi) : ℂ) * boxInt (fun τ φ => ∑ j : Fin 3, ((d j : ℂ) * (E ι τ φ * Kc j τ φ)
        + ∑ α ∈ s, c α j * (E (ι - α) τ φ * Kc j τ φ))) := by
    rw [← funext fun τ => funext fun φ => hpt τ φ]
    rfl
  have hc1 : ∀ κ j, Continuous fun p : ℝ × ℝ => E κ p.1 p.2 * Kc j p.1 p.2 := fun κ j => (hEc κ).mul (hKc j)
  rw [hlhs, boxInt_sum _ _ (fun j => ((continuous_const.mul (hc1 ι j)).add
    (continuous_finsetSum _ fun α _ => continuous_const.mul (hc1 (ι - α) j))))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [boxInt_add _ _ (continuous_const.mul (hc1 ι j))
    (continuous_finsetSum _ fun α _ => continuous_const.mul (hc1 (ι - α) j)),
    boxInt_sum _ _ (fun α => continuous_const.mul (hc1 (ι - α) j)), boxInt_const_mul]
  simp_rw [boxInt_const_mul, hmg]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun α _ => by ring

theorem cnorm3_product_le (s : Finset (ℤ × ℤ)) (g : ℤ × ℤ → Fin 3 × Fin 3 → ℂ) (d : Space)
    (c : ℤ × ℤ → Fin 3 → ℂ) (ι : ℤ × ℤ) :
    cnorm3 (fun i => ∑ j : Fin 3, (g ι (i, j) * ((d j : ℝ) : ℂ) + ∑ α ∈ s, g (ι - α) (i, j) * c α j))
      ≤ Real.sqrt (cnormSq (g ι)) * ‖d‖ + ∑ α ∈ s, cnorm3 (c α) * Real.sqrt (cnormSq (g (ι - α))) := by
  have hsplit : (fun i => ∑ j : Fin 3, (g ι (i, j) * ((d j : ℝ) : ℂ) + ∑ α ∈ s, g (ι - α) (i, j) * c α j))
      = (fun i => ∑ j : Fin 3, g ι (i, j) * ((d j : ℝ) : ℂ))
        + ∑ α ∈ s, (fun i => ∑ j : Fin 3, g (ι - α) (i, j) * c α j) := by
    funext i
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib, Finset.sum_comm (s := s)]
  rw [hsplit]
  refine (cnorm3_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (cnorm3_mat_le (g ι) _).trans (le_of_eq ?_)
    rw [MuSmooth.cnorm3_real]
  · refine (cnorm3_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [mul_comm]
    exact cnorm3_mat_le (g (ι - α)) _

/-- For `v` of class `C²`, the gradient mode of the vorticity is the curl contraction of the second
derivative mode. -/
theorem modeGrad_vort_eq {v : ℝ → Space → Space} (hv : ContDiff ℝ 2 (fun z : ℝ × Space => v z.1 z.2))
    (κ : ℤ × ℤ) (σ : ℝ) (y : Space) :
    modeGrad κ (fun s x => fderiv ℝ (vortField v s) x) σ y = curlGradOfSecondDeriv (modeSecondDeriv κ (secondDerivField v) σ y) := by
  funext il
  obtain ⟨i, l⟩ := il
  have hpt : ∀ τ φ : ℝ, axialRot (-φ) (fderiv ℝ (vortField v (σ + τ)) (axialRot φ y) (axialRot φ (unitVector l))) i
      = ∑ jm : Fin 3 × Fin 3, alternatingSymbol i jm.1 jm.2
        * axialRot (-φ) (secondDerivField v (σ + τ) (axialRot φ y) (axialRot φ (unitVector l))
          (axialRot φ (unitVector jm.1))) jm.2 := by
    intro τ φ
    have e := vortGrad_eq hv (σ + τ) (axialRot φ y)
    have e' : fderiv ℝ (vortField v (σ + τ)) (axialRot φ y)
        = Internal.SmoothPieceEps.curlLinear.comp (fderiv ℝ (fderiv ℝ (v (σ + τ))) (axialRot φ y)) := e
    rw [e', ContinuousLinearMap.comp_apply, Internal.SmoothPieceEps.curlLinear_apply,
      ← curlVec_conj, Fintype.sum_prod_type]
    rfl
  have hc : Continuous (fun z : ℝ × Space => secondDerivField v z.1 z.2) := cont_secondDerivField hv
  have hint : ∀ jm : Fin 3 × Fin 3, Integrable (fun p : ℝ × ℝ =>
      axialRot (-p.2) (secondDerivField v (σ + p.1) (axialRot p.2 y) (axialRot p.2 (unitVector l))
        (axialRot p.2 (unitVector jm.1))) jm.2) Internal.ModeRotation.boxMeasure := by
    intro jm
    apply ModeRotation.integrable_box_of_continuous
    have h0 : Continuous fun p : ℝ × ℝ => secondDerivField v (σ + p.1) (axialRot p.2 y) :=
      hc.comp ((continuous_const.add continuous_fst).prodMk
        (continuous_axialRot_of continuous_snd continuous_const))
    have h1 := (h0.clm_apply (continuous_axialRot_of (w := fun _ : ℝ × ℝ => unitVector l)
      continuous_snd continuous_const)).clm_apply
      (continuous_axialRot_of (w := fun _ : ℝ × ℝ => unitVector jm.1) continuous_snd
        continuous_const)
    exact (PiLp.continuous_apply 2 _ jm.2).comp (continuous_axialRot_of continuous_snd.neg h1)
  unfold modeGrad curlGradOfSecondDeriv modeSecondDeriv
  simp only [Internal.ModeRotation.modeAverage_eq]
  simp only [hpt]
  rw [Internal.ModeRotation.modeAverage_sum κ (fun jm : Fin 3 × Fin 3 => alternatingSymbol i jm.1 jm.2) _ hint,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

end Internal.SmoothEpsPointwise

end Coercive

end Breakdown
