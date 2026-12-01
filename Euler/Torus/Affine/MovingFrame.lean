/-
Copyright 2026 Anthropic, PBC
SPDX-License-Identifier: Apache-2.0

The within-interval norm derivative, coordinate cross-product derivative and frame
decomposition adapt the argument in
`sources/ccpoint-lean/CCPoint/Lib/R02/FrameMotionAux.lean`.

Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/MovingFrame.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Limit.CurlProjection
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

/-!
# The moving frame of a wave and its equations (Lemma 2.2)

A wave vector `k ≠ 0` and an amplitude `a ≠ 0` with `k · a = 0` give the orthonormal frame
`E₁ = k/|k|`, `E₂ = a/|a|`, `E₃ = E₁ × E₂`. If they solve the wave equations over a trace-free `B`,
`TorusEuler.hasDerivWithinAt_movingFrame` gives `E₁' = -ν E₂ - γ E₃`, `E₂' = ν E₁ - η E₃`,
`E₃' = γ E₁ + η E₂` and `(log(|k| |a|))' = E₃ · B E₃`, with entries `ν`, `γ`, `η` of `B` in the
frame. `Euler.Torus.Amplification.MovingCoordinateWaveVector` uses these equations.

## Motivation

How does the orthonormal frame of a wave turn, and how does the strength of its shear change?
This is Lemma 2.2 of the paper (Subsection 2.1). Let `B(t)` have trace zero, and let `k ≠ 0`
and `a ≠ 0` solve the wave equations (2.1) with `B` in the place of `D`.
Put `E₁ = k/|k|`, `E₂ = a/|a|`, `E₃ = E₁ × E₂`, `B_ij = E_i · B E_j`, `σ = |k| |a|`, `ν = B₁₂` and
`η = B₃₂`. Then, equation (2.2),
`E₁' = -ν E₂ - B₁₃ E₃`, `E₂' = ν E₁ - η E₃`, `E₃' = B₁₃ E₁ + η E₂` and `(log σ)' = B₃₃`.
A wave that has evolved over the background `B` becomes part of the background of the next
wave, and the next wave is studied in this frame. The two couplings `ν` and `η` decide whether
and for how long it grows (Subsection 2.2), and `σ` is the strength of the shear that amplifies
it. This module proves the lemma.

## The idea

Write `k' = |k| w` with `w = -Bᵀ E₁`. Then `(k/|k|)' = w - (E₁ · w) E₁`, the part of `w`
perpendicular to `E₁`, and `(log |k|)' = E₁ · w = -B₁₁`. Expanding `Bᵀ E₁` in the frame gives
`E₁' = -B₁₂ E₂ - B₁₃ E₃`. In the same way `a' = |a| (-B E₂ + 2 B₁₂ E₁)`, because
`p_w |k| = 2 |a| B₁₂`, and therefore `E₂' = B₁₂ E₁ - B₃₂ E₃` and `(log |a|)' = -B₂₂`. The product
rule for the cross product gives `E₃'`. Finally `(log σ)' = -B₁₁ - B₂₂ = B₃₃`, because the trace
of `B` is zero. No symmetry of `B' + B²` is used.

## Main results

* **family** `TorusEuler.orthonormal_movingFrame`: for `k ≠ 0` and `a ≠ 0` in `ℝ³` with
  `k · a = 0`, the vectors `k/|k|`, `a/|a|` and their cross product are orthonormal.
* **family** `TorusEuler.hasDerivWithinAt_movingFrame`: the equations (2.2) at one time `t` of a
  set `s` of times. Let `B` be a linear map of `ℝ³` with trace zero, let `k(t) ≠ 0`, `a(t) ≠ 0`
  and `k(t) · a(t) = 0`, and let `k` and `a` have at `t` the derivatives `-Bᵀ k` and
  `-B a + (2 k · B a / |k|²) k`. Then at `t`, with `ν = E₁ · B E₂`, `γ = E₁ · B E₃` and
  `η = E₃ · B E₂`: `E₁' = -ν E₂ - γ E₃`, `E₂' = ν E₁ - η E₃`, `E₃' = γ E₁ + η E₂`, and
  `log(|k| |a|)` has the derivative `E₃ · B E₃`. All derivatives are taken within `s`.
* **lemma** `TorusEuler.frameExpansion`: a vector of `ℝ³` is the sum of its components along
  three orthonormal vectors.

## Relations

The cross product is `TorusEuler.cross3` (`Euler.Torus.Limit.CurlProjection`).
`TorusEuler.PaperAffine.movingFrameDerivatives` (`Euler.Torus.Paper.AffineStatements`) states
Lemma 2.2 on an interval, in the form of the paper, from the two theorems of this module. The
frame equations are the starting point of the amplification
(`Euler.Torus.Amplification.MovingCoordinateWaveVector`,
`Euler.Torus.Amplification.MovingAmplitudeCoefficients`,
`Euler.Torus.Amplification.PhysicalAmplification`), of the choice of the first and of the later
waves (`Euler.Torus.Launch.FirstWaveInitialization`, `Euler.Torus.Launch.FrameCouplingVariation`)
and of the lower bound for the vorticity at the origin
(`Euler.Torus.Limit.InductiveVorticityBounds`). `frameExpansion` is also used in
`Euler.Torus.Amplification.MovingCoordinateWaveVector` and
`Euler.Torus.Amplification.MovingAmplitudeCoefficients`, for the coordinates of a wave vector and
of an amplitude in the frame of the preceding wave. Declarations of this module are adapted from an
earlier Lean development, which the header comment of the file names.

## What stays open

The statement is at one time and for the value `B` of the background at that time: no
regularity of `B` in time is needed. The conditions `k ≠ 0`, `a ≠ 0` and `k · a = 0` at that time
are hypotheses, and `TorusEuler.affineWave_propagation` (`Euler.Torus.Affine.Propagation`)
supplies them on an interval. Nothing is estimated here: the sizes of the couplings and of the
strength are the subject of the folder `Amplification`.
-/

@[expose] public section

open scoped InnerProductSpace
open NormedSpace (normalize norm_smul_normalize norm_normalize)

namespace TorusEuler

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem normDerivOfScaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℝ → E} {w : E} {s : Set ℝ} {t : ℝ}
    (hv : HasDerivWithinAt v (‖v t‖ • w) s t) (hzero : v t ≠ 0) :
    HasDerivWithinAt (fun u => ‖v u‖)
      (‖v t‖ * ⟪normalize (v t), w⟫_ℝ) s t := by
  have hn : 0 < ‖v t‖ := norm_pos_iff.mpr hzero
  have hsqrt := hv.norm_sq.sqrt (by positivity)
  have hfun : (fun u => Real.sqrt (‖v u‖ ^ 2)) = fun u => ‖v u‖ := by
    funext u
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hfun, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  refine hsqrt.congr_deriv ?_
  rw [real_inner_smul_right, NormedSpace.normalize, real_inner_smul_left]
  field_simp

private theorem normalizeDerivOfScaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℝ → E} {w : E} {s : Set ℝ} {t : ℝ}
    (hv : HasDerivWithinAt v (‖v t‖ • w) s t) (hzero : v t ≠ 0) :
    HasDerivWithinAt (fun u => normalize (v u))
      (w - ⟪normalize (v t), w⟫_ℝ • normalize (v t)) s t := by
  have hn : ‖v t‖ ≠ 0 := norm_ne_zero_iff.mpr hzero
  refine (((normDerivOfScaled hv hzero).inv hn).smul hv).congr_deriv ?_
  change ‖v t‖⁻¹ • (‖v t‖ • w) +
      (-(‖v t‖ * ⟪normalize (v t), w⟫_ℝ) / ‖v t‖ ^ 2) • v t = _
  rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hsmul : ⟪normalize (v t), w⟫_ℝ • normalize (v t) =
      (⟪normalize (v t), w⟫_ℝ * ‖v t‖⁻¹) • v t :=
    smul_smul _ _ _
  rw [hsmul]
  have hcoeff : -(‖v t‖ * ⟪normalize (v t), w⟫_ℝ) / ‖v t‖ ^ 2 =
      -(⟪normalize (v t), w⟫_ℝ * ‖v t‖⁻¹) := by
    field_simp
  rw [hcoeff, neg_smul, sub_eq_add_neg]

private theorem logNormDerivOfScaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℝ → E} {w : E} {s : Set ℝ} {t : ℝ}
    (hv : HasDerivWithinAt v (‖v t‖ • w) s t) (hzero : v t ≠ 0) :
    HasDerivWithinAt (fun u => Real.log ‖v u‖) ⟪normalize (v t), w⟫_ℝ s t := by
  have hn := norm_ne_zero_iff.mpr hzero
  exact ((normDerivOfScaled hv hzero).log hn).congr_deriv (mul_div_cancel_left₀ _ hn)

/-- The product rule for the cross product in `ℝ³`: if `u` and `v` have the derivatives `u'` and
`v'` at `t` within a set `s`, then `r ↦ cross3 (u r) (v r)` has the derivative
`cross3 u' (v t) + cross3 (u t) v'` at `t` within `s`. It gives the derivative of the third axis
`E₃ = E₁ × E₂` of the frame of a wave. -/
theorem hasDerivWithinAt_cross3 {u v : ℝ → ℝ³} {u' v' : ℝ³} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun r => cross3 (u r) (v r)) (cross3 u' (v t) + cross3 (u t) v') s t := by
  have hu' := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hu
  have hv' := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hv
  have d₀ := (((hu' 1).mul (hv' 2)).sub ((hu' 2).mul (hv' 1))).smul_const
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have d₁ := (((hu' 2).mul (hv' 0)).sub ((hu' 0).mul (hv' 2))).smul_const
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have d₂ := (((hu' 0).mul (hv' 1)).sub ((hu' 1).mul (hv' 0))).smul_const
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have h := (d₀.add d₁).add d₂
  refine (h.congr_deriv ?_).congr (fun r _ => ?_) ?_ <;>
    ext i <;> fin_cases i <;> simp [cross3, cross_apply, Function.comp_apply] <;> ring

private theorem inner_eq_dot (u v : ℝ³) : ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private theorem inner_cross3_right (u v : ℝ³) : ⟪v, cross3 u v⟫_ℝ = 0 := by
  rw [inner_eq_dot, cross3, WithLp.ofLp_toLp]
  exact dot_cross_self u.ofLp v.ofLp

private theorem orthonormal_cross3 {u v : ℝ³} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) : Orthonormal ℝ ![u, v, cross3 u v] := by
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hww : ⟪cross3 u v, cross3 u v⟫_ℝ = 1 := by
    simp only [inner_eq_dot] at huu hvv huv
    rw [inner_eq_dot, cross3, WithLp.ofLp_toLp, cross_dot_cross, huu, hvv, huv]
    ring
  have hvu : ⟪v, u⟫_ℝ = 0 := (real_inner_comm u v).trans huv
  have hwu : ⟪cross3 u v, u⟫_ℝ = 0 := (real_inner_comm _ _).trans (inner_cross3_left u v)
  have hwv : ⟪cross3 u v, v⟫_ℝ = 0 := (real_inner_comm _ _).trans (inner_cross3_right u v)
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue,
      Fin.reduceFinMk, ite_true, ite_false, Fin.reduceEq, Matrix.head_cons, Matrix.tail_cons,
      huu, hvv, hww, huv, hvu, hwu, hwv,
      inner_cross3_left, inner_cross3_right]

/-- The wave vector and the transverse amplitude determine the oriented orthonormal frame
of Lemma 2.2. Precisely, for `k ≠ 0` and `a ≠ 0` in `ℝ³` with `⟪k, a⟫ = 0`, the three vectors
`k / ‖k‖`, `a / ‖a‖` and their cross product are orthonormal. This is the frame `(E₁, E₂, E₃)` of
the paper, in which the gradient of the older waves is written when the next wave is studied.
The two unit vectors are perpendicular, and the cross product of two perpendicular unit
vectors is a unit vector perpendicular to both. -/
theorem orthonormal_movingFrame {k a : ℝ³} (hk : k ≠ 0) (ha : a ≠ 0)
    (hperp : ⟪k, a⟫_ℝ = 0) :
    Orthonormal ℝ ![normalize k, normalize a, cross3 (normalize k) (normalize a)] := by
  refine orthonormal_cross3 (norm_normalize hk) (norm_normalize ha) ?_
  simp [NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right, hperp]

/-- A vector of `ℝ³` is the sum of its components along an orthonormal frame of three vectors:
`v = (e₀ · v) e₀ + (e₁ · v) e₁ + (e₂ · v) e₂`. The frame equations (2.2) expand `Bᵀ E₁` and `B E₂`
with it, and the coordinates of a wave vector and of an amplitude in the frame of the preceding
wave are read off from it. Three orthonormal vectors of `ℝ³` are an orthonormal basis, and the
statement is Mathlib's expansion in such a basis. -/
theorem frameExpansion {e : Fin 3 → ℝ³} (he : Orthonormal ℝ e) (v : ℝ³) :
    v = ⟪e 0, v⟫_ℝ • e 0 + ⟪e 1, v⟫_ℝ • e 1 + ⟪e 2, v⟫_ℝ • e 2 := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ ℝ³ := by simp
  have hspan := (he.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
  have h := (OrthonormalBasis.mk he hspan).sum_repr' v
  simpa only [OrthonormalBasis.coe_mk, Fin.sum_univ_three] using h.symm

private theorem trace_frame {e : Fin 3 → ℝ³} (he : Orthonormal ℝ e) (B : ℝ³ →L[ℝ] ℝ³) :
    LinearMap.trace ℝ ℝ³ B.toLinearMap =
      ⟪e 0, B (e 0)⟫_ℝ + ⟪e 1, B (e 1)⟫_ℝ + ⟪e 2, B (e 2)⟫_ℝ := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ ℝ³ := by simp
  have hspan := (he.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
  simpa only [Fin.sum_univ_three, OrthonormalBasis.coe_mk, ContinuousLinearMap.coe_coe] using
    LinearMap.trace_eq_sum_inner B.toLinearMap (OrthonormalBasis.mk he hspan)

private theorem cross3_frameDerivative {u v : ℝ³} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (ν γ η : ℝ) :
    cross3 ((-ν) • v - γ • cross3 u v) v + cross3 u (ν • u - η • cross3 u v) =
      γ • u + η • v := by
  have huu : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    rw [← inner_eq_dot, real_inner_self_eq_norm_sq, hu, one_pow]
  have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [← inner_eq_dot, real_inner_self_eq_norm_sq, hv, one_pow]
  have huv' : u.ofLp ⬝ᵥ v.ofLp = 0 := (inner_eq_dot u v).symm.trans huv
  apply WithLp.ofLp_injective
  simp only [cross3, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
    map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, cross_self, smul_zero, zero_sub,
    cross_cross_eq_smul_sub_smul, cross_cross_eq_smul_sub_smul', huv', huu, hvv, zero_smul,
    one_smul, zero_sub, smul_neg, neg_neg]

/-- The three frame axes and logarithmic strength satisfy (2.2) of Lemma 2.2.
Taking derivatives within `s` allows one-sided derivatives at interval endpoints. Precisely,
let `B` be a linear map of `ℝ³` with trace zero and `t` a time of the set `s`. Let `k t ≠ 0`,
`a t ≠ 0` and `⟪k t, a t⟫ = 0`, and let `k` and `a` have at `t`, within `s`, the derivatives
`-Bᵀ (k t)` and `-B (a t) + (2 ⟪k t, B (a t)⟫ / ‖k t‖²) • k t`. Put `E₁ = k / ‖k‖`,
`E₂ = a / ‖a‖` and `E₃ = E₁ × E₂`, and at the time `t` let `ν = ⟪E₁, B E₂⟫`, `γ = ⟪E₁, B E₃⟫` and
`η = ⟪E₃, B E₂⟫`. Then at `t`, within `s`, `E₁' = -ν E₂ - γ E₃`, `E₂' = ν E₁ - η E₃`,
`E₃' = γ E₁ + η E₂`, and `log (‖k‖ ‖a‖)` has the derivative `⟪E₃, B E₃⟫`. In the notation of the
paper `ν = B₁₂`, `γ = B₁₃` and `η = B₃₂` are entries of `B` in the frame, and the last statement
is `(log σ)' = B₃₃`. The couplings `ν` and `η` govern the growth of the next wave, so the
amplification of Subsection 2.2 and the choice of each later wave start from these equations.
The proof differentiates the two normalized vectors, expands `Bᵀ E₁` and `B E₂` in the frame,
uses the product rule for the cross product, and for the strength uses that the trace of `B`
in the frame is zero. -/
theorem hasDerivWithinAt_movingFrame {k a : ℝ → ℝ³} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (B : ℝ³ →L[ℝ] ℝ³) (htrace : LinearMap.trace ℝ ℝ³ B.toLinearMap = 0)
    (hk₀ : k t ≠ 0) (ha₀ : a t ≠ 0) (hperp : ⟪k t, a t⟫_ℝ = 0)
    (hk : HasDerivWithinAt k (-(B.adjoint (k t))) s t)
    (ha : HasDerivWithinAt a
      (-(B (a t)) + (2 * ⟪k t, B (a t)⟫_ℝ / ‖k t‖ ^ 2) • k t) s t) :
    let E₁ := fun u => normalize (k u)
    let E₂ := fun u => normalize (a u)
    let E₃ := fun u => cross3 (E₁ u) (E₂ u)
    let ν := ⟪E₁ t, B (E₂ t)⟫_ℝ
    let γ := ⟪E₁ t, B (E₃ t)⟫_ℝ
    let η := ⟪E₃ t, B (E₂ t)⟫_ℝ
    HasDerivWithinAt E₁ ((-ν) • E₂ t - γ • E₃ t) s t ∧
    HasDerivWithinAt E₂ (ν • E₁ t - η • E₃ t) s t ∧
    HasDerivWithinAt E₃ (γ • E₁ t + η • E₂ t) s t ∧
    HasDerivWithinAt (fun u => Real.log (‖k u‖ * ‖a u‖)) ⟪E₃ t, B (E₃ t)⟫_ℝ s t := by
  dsimp only
  -- the frame `x`, `y`, `z` at the time `t` and the three entries `ν`, `γ`, `η` of `B` in it
  set x := normalize (k t)
  set y := normalize (a t)
  set z := cross3 x y
  set ν := ⟪x, B y⟫_ℝ
  set γ := ⟪x, B z⟫_ℝ
  set η := ⟪z, B y⟫_ℝ
  have he := orthonormal_movingFrame hk₀ ha₀ hperp
  have hx : ‖x‖ = 1 := he.norm_eq_one 0
  have hy : ‖y‖ = 1 := he.norm_eq_one 1
  have hxy : ⟪x, y⟫_ℝ = 0 := he.inner_eq_zero (i := 0) (j := 1) (by decide)
  have hyx : ⟪y, x⟫_ℝ = 0 := (real_inner_comm _ _).trans hxy
  -- the expansions of `Bᵀ x` and of `B y` in the frame
  have hBAdjoint : B.adjoint x = ⟪x, B x⟫_ℝ • x + ν • y + γ • z := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm x] using frameExpansion he (B.adjoint x)
  have hBy : B y = ν • x + ⟪y, B y⟫_ℝ • y + η • z := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] using
      frameExpansion he (B y)
  -- both wave equations in the form `v' = ‖v‖ • w`
  have hk' : HasDerivWithinAt k (‖k t‖ • (-(B.adjoint x))) s t := by
    apply hk.congr_deriv
    rw [smul_neg, ← map_smul, norm_smul_normalize]
  set w := -(B y) + (2 * ν) • x with hw
  have ha' : HasDerivWithinAt a (‖a t‖ • w) s t := by
    apply ha.congr_deriv
    have hcoef : 2 * ⟪k t, B (a t)⟫_ℝ / ‖k t‖ ^ 2 * ‖k t‖ = ‖a t‖ * (2 * ν) := by
      have hnk := norm_ne_zero_iff.mpr hk₀
      have hinner : ⟪k t, B (a t)⟫_ℝ = ‖k t‖ * (‖a t‖ * ν) := by
        rw [← real_inner_smul_right, ← map_smul, norm_smul_normalize, ← real_inner_smul_left,
          norm_smul_normalize]
      rw [hinner]
      field_simp
    have hB : ‖a t‖ • B y = B (a t) := by rw [← map_smul, norm_smul_normalize]
    rw [hw, smul_add, smul_neg, hB, smul_smul, ← hcoef, ← smul_smul, norm_smul_normalize]
  have hinner₁ : ⟪x, -(B.adjoint x)⟫_ℝ = -⟪x, B x⟫_ℝ := by
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, real_inner_comm x (B x)]
  have hinner₂ : ⟪y, w⟫_ℝ = -⟪y, B y⟫_ℝ := by
    rw [hw, inner_add_right, inner_neg_right, real_inner_smul_right, hyx, mul_zero, add_zero]
  -- a unit vector `v / ‖v‖` has as derivative the part of `w` perpendicular to it
  have hE₁ : HasDerivWithinAt (fun u => normalize (k u)) ((-ν) • y - γ • z) s t := by
    refine (normalizeDerivOfScaled hk' hk₀).congr_deriv ?_
    change -(B.adjoint x) - ⟪x, -(B.adjoint x)⟫_ℝ • x = _
    rw [hinner₁, hBAdjoint]
    module
  have hE₂ : HasDerivWithinAt (fun u => normalize (a u)) (ν • x - η • z) s t := by
    refine (normalizeDerivOfScaled ha' ha₀).congr_deriv ?_
    change w - ⟪y, w⟫_ℝ • y = _
    rw [hinner₂, hw]
    nth_rw 1 [hBy]
    module
  -- the third axis by the product rule for the cross product
  refine ⟨hE₁, hE₂, (hasDerivWithinAt_cross3 hE₁ hE₂).congr_deriv
    (cross3_frameDerivative hx hy hxy ν γ η), ?_⟩
  -- the strength: `(log ‖k‖)' + (log ‖a‖)' = -B₁₁ - B₂₂ = B₃₃`, since the trace of `B` is zero
  have htr := trace_frame he B
  rw [htrace] at htr
  change 0 = ⟪x, B x⟫_ℝ + ⟪y, B y⟫_ℝ + ⟪z, B z⟫_ℝ at htr
  have hlog := (logNormDerivOfScaled hk' hk₀).add (logNormDerivOfScaled ha' ha₀)
  change HasDerivWithinAt _ (⟪x, -(B.adjoint x)⟫_ℝ + ⟪y, w⟫_ℝ) s t at hlog
  rw [hinner₁, hinner₂] at hlog
  have hne := Filter.inter_mem (hk.continuousWithinAt.eventually_ne hk₀)
    (ha.continuousWithinAt.eventually_ne ha₀)
  have hEq : (fun u => Real.log (‖k u‖ * ‖a u‖)) =ᶠ[nhdsWithin t s]
      fun u => Real.log ‖k u‖ + Real.log ‖a u‖ := by
    filter_upwards [hne] with u hu
    exact Real.log_mul (norm_ne_zero_iff.mpr hu.1) (norm_ne_zero_iff.mpr hu.2)
  exact (hlog.congr_of_eventuallyEq_of_mem hEq ht).congr_deriv (by linarith)

end TorusEuler
