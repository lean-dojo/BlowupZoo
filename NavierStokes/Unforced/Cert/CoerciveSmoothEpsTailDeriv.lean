/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothMuWave
public import NavierStokes.Unforced.Cert.CoerciveSmoothMuDecay
public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsBounds

/-!
# The curl of the mean field of the profile and its gradient are bounded

## Motivation

The rest of the eps estimate has coefficients that contain the curl of the mean field of
the profile and the gradient of that curl. To show that the rest has a finite integral,
both must be bounded. This module proves it for a profile with decay. It serves the coercive
estimate of a certificate (question `unforced`). The chains coercive and cell reach it.

## The idea

The mean field is the mode `(0, 0)` of the profile `W`: its average over one period of time
and over all rotations about the axis. The gradient of the mean is the average of the
rotated gradient, so it is bounded when `∇W` is, and so is its curl. If `‖∇²W‖ ≤ D`, the mean
value inequality gives `‖∇W(s, a) − ∇W(s, c)‖ ≤ D |a − c|`, and the average keeps this bound for
each entry of the gradient of the mean. So the curl of the mean is Lipschitz, and the norm
of the derivative of a Lipschitz function is at most its Lipschitz constant.

## Main results

* **all** `Breakdown.Coercive.Internal.SmoothEpsTailDeriv.meanField_curl_bounds`: for a
  periodic profile `W` of class `C²` with `‖∇ʲW‖ ≤ D/(1 + |y|)^(j+1)` for `j ≤ 2`, there is `B ≥ 0`
  such that the curl of the mean field and the gradient of that curl have norm at most `B` at
  every point.
* **all** `Breakdown.Coercive.Internal.SmoothEpsTailDeriv.meanField_fderiv_entry_sub`: for a
  periodic profile of class `C²` with `‖∇W‖ ≤ D` and `‖∇²W‖ ≤ D`, each entry of the gradient of the
  mean field changes by at most `D |x − y|` between two points `x`, `y`.
* **all** `Breakdown.Coercive.Internal.SmoothEpsTailDeriv.slice_fderiv_sub_le`: for a profile
  of class `C²` with `‖∇²W‖ ≤ D`, `‖∇W(s, a) − ∇W(s, c)‖ ≤ D |a − c|`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothEpsTailDeriv.norm_curlVec_le`: if all entries
  of a linear map `G` of `ℝ³` are at most `c` in absolute value, then `|curl G| ≤ 27 c`.
* **general lemma** `Breakdown.continuous_fderiv_slice` (in `NavierStokes.Unforced.Space.Calculus`),
  `Breakdown.Coercive.Internal.SmoothEpsTailDeriv.gradIntegrand_continuous`: the space derivative of
  a time slice is continuous in `(s, z)`; and the integrand of the gradient mode is continuous in
  the shift and the angle.

## Relations

`Breakdown.meanField` is defined in `NavierStokes.Unforced.Cert.CoerciveStatement`. The
module uses the formula for the gradient of the mean field and its decay from
`NavierStokes.Unforced.Cert.CoerciveSmoothMuWave` and
`NavierStokes.Unforced.Cert.CoerciveSmoothMuDecay`. The main result is used in
`NavierStokes.Unforced.Cert.CoerciveSmoothEpsTail` and
`NavierStokes.Unforced.Cert.CoerciveDensityPassageRestBoundEps`. That the space derivative
of a time slice is jointly continuous is taken from `Breakdown.continuous_fderiv_slice` of
`NavierStokes.Unforced.Space.Calculus`.

The module uses the shared lemma `Breakdown.abs_alternatingSymbol_le` of
`NavierStokes.Unforced.Cert.CoerciveStatementLemmas`.

## What stays open

Nothing: the bounds hold for every profile with the stated properties. The main result
states only that a bound `B` exists.
-/

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothEpsTailDeriv

theorem norm_curlVec_le (G : Space →L[ℝ] Space) {c : ℝ} (h : ∀ j l, |G (unitVector j) l| ≤ c) :
    ‖curlVec G‖ ≤ 27 * c := by
  have hin : ∀ i j : Fin 3, |∑ l : Fin 3, alternatingSymbol i j l * G (unitVector j) l| ≤ 3 * c := by
    intro i j
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l : Fin 3, |alternatingSymbol i j l * G (unitVector j) l| ≤ ∑ _l : Fin 3, c := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [abs_mul]
          calc |alternatingSymbol i j l| * |G (unitVector j) l| ≤ 1 * c :=
                mul_le_mul (abs_alternatingSymbol_le i j l) (h j l) (abs_nonneg _) zero_le_one
            _ = c := one_mul c
      _ = 3 * c := by simp
  have hmid : ∀ i : Fin 3, |∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l * G (unitVector j) l| ≤ 9 * c := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin 3, |∑ l : Fin 3, alternatingSymbol i j l * G (unitVector j) l| ≤ ∑ _j : Fin 3, 3 * c :=
          Finset.sum_le_sum fun j _ => hin i j
      _ = 9 * c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  unfold curlVec
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin 3, ‖(∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l * G (unitVector j) l) • unitVector i‖
      ≤ ∑ _i : Fin 3, 9 * c := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, norm_unitVector, mul_one, Real.norm_eq_abs]
        exact hmid i
    _ = 27 * c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem gradIntegrand_continuous {W : ℝ → Space → Space}
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (σ : ℝ) (x : Space) (l j : Fin 3) :
    Continuous (fun p : ℝ × ℝ =>
      axialRot (-p.2) (gradField W (σ + p.1) (axialRot p.2 x) (axialRot p.2 (unitVector j))) l) := by
  have h1 : Continuous (fun p : ℝ × ℝ => fderiv ℝ (W (σ + p.1)) (axialRot p.2 x)) :=
    (continuous_fderiv_slice hW).comp ((continuous_const.add continuous_fst).prodMk
      (continuous_axialRot_of continuous_snd continuous_const))
  have h2 : Continuous (fun p : ℝ × ℝ =>
      fderiv ℝ (W (σ + p.1)) (axialRot p.2 x) (axialRot p.2 (unitVector j))) :=
    h1.clm_apply (continuous_axialRot_of continuous_snd continuous_const)
  exact (PiLp.continuous_apply 2 _ l).comp (continuous_axialRot_of continuous_snd.neg h2)

theorem slice_fderiv_sub_le {W : ℝ → Space → Space} (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2))
    {D : ℝ} (hD2 : ∀ s z, ‖fderiv ℝ (fderiv ℝ (W s)) z‖ ≤ D) (s : ℝ) (a c : Space) :
    ‖fderiv ℝ (W s) a - fderiv ℝ (W s) c‖ ≤ D * ‖a - c‖ := by
  have hs : ContDiff ℝ 2 (W s) := hW.comp (contDiff_const.prodMk contDiff_id)
  have hdiff : Differentiable ℝ (fderiv ℝ (W s)) :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff z) (fun z _ => hD2 s z) convex_univ
    (Set.mem_univ c) (Set.mem_univ a)

theorem meanField_fderiv_entry_sub {W : ℝ → Space → Space}
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W) {D : ℝ}
    (hD1 : ∀ s z, ‖fderiv ℝ (W s) z‖ ≤ D) (hD2 : ∀ s z, ‖fderiv ℝ (fderiv ℝ (W s)) z‖ ≤ D)
    (x y : Space) (j l : Fin 3) :
    |fderiv ℝ (meanField W) x (unitVector j) l - fderiv ℝ (meanField W) y (unitVector j) l| ≤ D * ‖x - y‖ := by
  rw [Internal.MuSmooth.meanField_fderiv_apply hW hD1 hWp 0 x l j,
    Internal.MuSmooth.meanField_fderiv_apply hW hD1 hWp 0 y l j, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold modeGrad
  rw [Internal.MuSmooth.Decay.modeAverage_sub]
  · refine modeAverage_norm_le _ _ (l, j) fun τ φ => ?_
    dsimp only
    rw [← PiLp.sub_apply, Internal.MuSmooth.Decay.rot_sub]
    refine (coord_abs_le _ l).trans ?_
    rw [rot_norm, ← sub_apply]
    refine ((gradField W (0 + τ) (axialRot φ x) - gradField W (0 + τ) (axialRot φ y)).le_opNorm _).trans ?_
    rw [rot_norm, norm_unitVector, mul_one]
    unfold gradField
    refine (slice_fderiv_sub_le hW hD2 _ _ _).trans ?_
    rw [Internal.MuSmooth.Decay.rot_sub, rot_norm]
  · exact gradIntegrand_continuous hW 0 x l j
  · exact gradIntegrand_continuous hW 0 y l j

theorem meanField_curl_bounds {W : ℝ → Space → Space}
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W) {D : ℝ}
    (hD : ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖curlVec (fderiv ℝ (meanField W) y)‖ ≤ B ∧
      ‖fderiv ℝ (fun x => curlVec (fderiv ℝ (meanField W) x)) y‖ ≤ B := by
  have hD0 : 0 ≤ D := by
    have h := hD 0 0 0 (by norm_num)
    have : 0 ≤ D / (1 + ‖(0 : Space)‖) ^ (0 + 1) := (norm_nonneg _).trans h
    simpa using this
  have hD1' : ∀ s z, ‖fderiv ℝ (W s) z‖ ≤ D / (1 + ‖z‖) ^ 2 := fun s z => by
    have h := hD s z 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at h
  have hD1 : ∀ s z, ‖fderiv ℝ (W s) z‖ ≤ D := fun s z =>
    (hD1' s z).trans (div_le_self hD0 (one_le_pow₀ (by linarith [norm_nonneg z])))
  have hD2 : ∀ s z, ‖fderiv ℝ (fderiv ℝ (W s)) z‖ ≤ D := fun s z => by
    have h := hD s z 2 le_rfl
    have e : ‖fderiv ℝ (fderiv ℝ (W s)) z‖ = ‖iteratedFDeriv ℝ 2 (W s) z‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    rw [e]
    exact h.trans (div_le_self hD0 (one_le_pow₀ (by linarith [norm_nonneg z])))
  refine ⟨27 * (12 * D), by positivity, fun y => ⟨?_, ?_⟩⟩
  · refine norm_curlVec_le _ fun j l => ?_
    have hA := Internal.MuSmooth.Decay.meanField_fderiv_le hW hD1' hD0 y
    calc |fderiv ℝ (meanField W) y (unitVector j) l| ≤ ‖fderiv ℝ (meanField W) y (unitVector j)‖ :=
          coord_abs_le _ l
      _ ≤ ‖fderiv ℝ (meanField W) y‖ * ‖unitVector j‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (meanField W) y‖ := by rw [norm_unitVector, mul_one]
      _ ≤ 12 * D / (1 + ‖y‖) ^ 2 := hA
      _ ≤ 12 * D := div_le_self (by positivity) (one_le_pow₀ (by linarith [norm_nonneg y]))
  · have hincr : ∀ x, ‖curlVec (fderiv ℝ (meanField W) x) - curlVec (fderiv ℝ (meanField W) y)‖
        ≤ 27 * D * ‖x - y‖ := fun x => by
      have e : curlVec (fderiv ℝ (meanField W) x) - curlVec (fderiv ℝ (meanField W) y)
          = curlVec (fderiv ℝ (meanField W) x - fderiv ℝ (meanField W) y) :=
        (map_sub Internal.SmoothPieceEps.curlLinear _ _).symm
      rw [e]
      have h := norm_curlVec_le (fderiv ℝ (meanField W) x - fderiv ℝ (meanField W) y) (c := D * ‖x - y‖)
        fun j l => by
          rw [sub_apply, PiLp.sub_apply]
          exact meanField_fderiv_entry_sub hW hWp hD1 hD2 x y j l
      linarith
    have h := norm_fderiv_le_of_lip' ℝ (f := fun x => curlVec (fderiv ℝ (meanField W) x)) (x₀ := y)
      (C := 27 * D) (by positivity) (Filter.Eventually.of_forall hincr)
    linarith

end Internal.SmoothEpsTailDeriv

end Coercive

end Breakdown
