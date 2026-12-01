/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalTimeAdvection.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.MixedDerivatives
public import Euler.Torus.Terminal.TimeGraphCalculus
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Time derivatives of the advection term

The time derivative of order `q` of the advection term `(w·∇)v` of smooth fields is the binomial sum
of the terms `(∂ₜ^(q-i) w·∇) ∂ₜ^i v`. `TorusEuler.norm_slabTimeJet_slabAdvection_and_fderiv_le`
bounds it for `v = w = u`: if `∂ₜ^i u`, `D ∂ₜ^i u`, `D² ∂ₜ^i u` are at most `A`, `B`, `C` for
`i ≤ q`, then `∂ₜ^q ((u·∇)u)` is at most `2^q B A` and its gradient at most `2^q (B B + C A)`.
`Euler.Torus.Terminal.ParentTime` uses it for the derivative of order `q + 1` of the velocity of a
stage.

## Motivation

The velocity `U` of a stage satisfies `∂ₜU = R_U - ℙ((U·∇)U)`, equation (7.5) of the paper. To
bound the time derivative of order `q + 1` of `U` from the lower orders, as the auxiliary note on
terminal smoothness does in Section 2, in the paragraph on the time derivatives of the parent,
one differentiates this equation `q` times in time. What are the time derivatives of the
advection term `(U·∇)U`, and how large are they and their first spatial derivative? This module
gives the Leibniz rule and the two bounds. The first spatial derivative is needed because the
Leray projection is bounded with one derivative to spare. The module serves the
auxiliary theorem on terminal smoothness, not Theorem 1.1.

## The idea

At a fixed point the advection term is a bilinear expression in the gradient of one field and
the value of another, both smooth in time. The Leibniz rule gives
`∂ₜ^q ((w·∇)v) = ∑_{i ≤ q} C(q, i) (∂ₜ^(q-i) w·∇) ∂ₜ^i v`, where the time derivative commutes with
the spatial gradient because the fields are smooth in time and space together. If the time
derivatives of `u` up to the order `q` are at most `A`, their gradients at most `B` and their
second derivatives at most `C`, each term of the sum for `(u·∇)u` is at most `B A`, and its
gradient at most `B B + C A` by the product rule. The binomial coefficients add up to `2^q`.

## Main results

* **definition** `TorusEuler.slabAdvection`: the field `(t, x) ↦ D(v t)(x) (w t x)`, which is
  `(w·∇)v` in the usual notation.
* **lemma** `TorusEuler.slabTimeJet_slabAdvection`: for `v`, `w` smooth on `[0, T] × ℝ³`, `T > 0`,
  at every time of `[0, T]` and every point, the time derivative of order `q` of `(w·∇)v` within
  `[0, T]` is `∑_{i ≤ q} C(q, i) (∂ₜ^(q-i) w·∇) ∂ₜ^i v`.
* **lemma** `TorusEuler.norm_fderiv_slabAdvection_le`: for `v` of class `C²` and `w`
  differentiable, `|D((w·∇)v)| ≤ |Dv| |Dw| + |D²v| |w|` at every point.
* **lemma** `TorusEuler.norm_slabTimeJet_slabAdvection_and_fderiv_le`: for `u` smooth on
  `[0, T] × ℝ³` and a time `t` of `[0, T]`, if for all `i ≤ q` and all points `|∂ₜ^i u| ≤ A`,
  `|D ∂ₜ^i u| ≤ B` and `|D² ∂ₜ^i u| ≤ C`, with `B, C ≥ 0`, then at every point
  `|∂ₜ^q ((u·∇)u)| ≤ 2^q B A` and `|D ∂ₜ^q ((u·∇)u)| ≤ 2^q (B B + C A)`.

## Relations

The time derivative at a fixed point is `TorusEuler.slabTimeJet`
(`Euler.Torus.Terminal.TimeJet`). The Leibniz rule for a bilinear map is
`TorusEuler.iteratedDerivWithin_bilinear` (`Euler.Torus.Terminal.TimeGraphCalculus`), and the
commutation of the time derivative with the spatial gradient is
`TorusEuler.terminal_iteratedDerivWithin_fderiv_comm` (`Euler.Torus.Terminal.MixedDerivatives`).
The module is used by `Euler.Torus.Terminal.ParentTime`: the bound
`norm_slabTimeJet_slabAdvection_and_fderiv_le`, with the smoothness and the periodicity of the
advection term, gives the bound for `∂ₜ^(q+1) U` in
`TorusEuler.InductiveEulerStage.exists_slabTimeJet_succ_velocity_bound`.

## What stays open

The bounds for the time derivatives of `u` and for their first two spatial derivatives are
hypotheses. For a stage they come from the induction on the time order and from Bernstein's
inequality in the Fourier band of the stage, in `Euler.Torus.Terminal.ParentTime`. The Leray
projection is not applied here.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

/-- Eulerian advection, with the differentiated vector field first. For two fields `v` and `w`
that depend on time, `slabAdvection v w` is the field whose value at `(t, x)` is the spatial
derivative of `v t` at `x` applied to `w t x`: the term `(w·∇)v`. With `v = w = u` it is the
advection term of the Euler equations, whose time derivatives enter the time derivatives of the
velocity of a stage. -/
abbrev slabAdvection (v w : Velocity) : Velocity := fun t x => fderiv ℝ (v t) x (w t x)

/-- If `v` and `w` are smooth on the closed slab `[0, T] × ℝ³`, with `T > 0`, then so is the
advection term `(w·∇)v`. -/
theorem smooth_slabAdvection {T : ℝ} {v w : Velocity} (hT : 0 < T)
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Icc 0 T ×ˢ (univ : Set Vec3))) :
    ContDiffOn ℝ ∞ (Function.uncurry (slabAdvection v w)) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
  (terminal_contDiffOn_spaceDerivative hT hv).clm_apply hw

/-- If `v` is differentiable and `v` and `w` are periodic with respect to the integer lattice,
then the advection term `(w·∇)v` is periodic. -/
theorem slabAdvection_periodic {v w : Vec3 → Vec3} (hv : Differentiable ℝ v)
    (hpv : SpatiallyPeriodic v) (hpw : SpatiallyPeriodic w) :
    SpatiallyPeriodic (fun x => fderiv ℝ v x (w x)) := by
  intro k x
  change (fderiv ℝ v (x + latticeVector k)) (w (x + latticeVector k)) = (fderiv ℝ v x) (w x)
  rw [hpv.fderiv hv k x, hpw k x]

/-- The exact binomial rule for differentiation of advection at a fixed point.

Let `v` and `w` be smooth on `[0, T] × ℝ³`, with `T > 0`. Then for every order `q`, every time `t`
of `[0, T]` and every point `x`, the time derivative of order `q` of `(w·∇)v` at `(t, x)`, taken
at the fixed point within `[0, T]`, is the sum over `i ≤ q` of the binomial coefficient
`C(q, i)` times `(∂ₜ^(q-i) w·∇) ∂ₜ^i v` at `(t, x)`.

The bounds for the time derivatives of the advection term follow from this formula. The proof
is the Leibniz rule for the bilinear map that applies a matrix to a vector, with the fact that
the time derivative commutes with the spatial gradient. -/
theorem slabTimeJet_slabAdvection {T : ℝ} {v w : Velocity} (hT : 0 < T)
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (q : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3) :
    slabTimeJet 0 T q (slabAdvection v w) t x =
      ∑ i ∈ Finset.range (q + 1), q.choose i •
        slabAdvection (slabTimeJet 0 T i v) (slabTimeJet 0 T (q - i) w) t x := by
  let B : (Vec3 →L[ℝ] Vec3) →L[ℝ] Vec3 →L[ℝ] Vec3 :=
    (ContinuousLinearMap.apply ℝ Vec3).flip
  have hGrad : ContDiffOn ℝ ∞ (fun r => fderiv ℝ (v r) x) (Icc 0 T) :=
    contDiffOn_timeSlice (f := fun r y => fderiv ℝ (v r) y)
      (terminal_contDiffOn_spaceDerivative hT hv) x
  have hW := contDiffOn_timeSlice hw x
  have hh := iteratedDerivWithin_bilinear B (uniqueDiffOn_Icc hT) ht hGrad hW q
  change slabTimeJet 0 T q (slabAdvection v w) t x = ∑ i ∈ Finset.range (q + 1),
    q.choose i • (slabTimeJet 0 T i (fun r y => fderiv ℝ (v r) y) t x)
      (slabTimeJet 0 T (q - i) w t x) at hh
  simpa only [terminal_iteratedDerivWithin_fderiv_comm hT hv _ ht, slabAdvection] using hh

/-- One spatial derivative of an advective term costs either one derivative
on each factor or a second derivative of the differentiated factor.

For a vector field `v` of class `C²` and a differentiable vector field `w` on `ℝ³`, at every
point `x` the norm of the derivative of `(w·∇)v` is at most `|Dv(x)| |Dw(x)| + |D²v(x)| |w(x)|`.
This is the pointwise bound for the gradient of each term of the Leibniz rule in time. The proof
is the product rule for the derivative of `y ↦ Dv(y) (w y)`. -/
theorem norm_fderiv_slabAdvection_le {v w : Vec3 → Vec3}
    (hv : ContDiff ℝ 2 v) (hw : Differentiable ℝ w) (x : Vec3) :
    ‖fderiv ℝ (fun y => fderiv ℝ v y (w y)) x‖ ≤
      ‖fderiv ℝ v x‖ * ‖fderiv ℝ w x‖ + ‖iteratedFDeriv ℝ 2 v x‖ * ‖w x‖ := by
  have hd := ((hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  let M := fderiv ℝ v x
  let W := fderiv ℝ w x
  let G := fderiv ℝ (fderiv ℝ v) x
  have hG : ‖G‖ = ‖iteratedFDeriv ℝ 2 v x‖ := by
    simpa only [G, norm_iteratedFDeriv_one] using
      (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := v) (x := x) (n := 1))
  rw [(hd.clm_apply (hw x).hasFDerivAt).fderiv, ← hG]
  change ‖M.comp W + G.flip (w x)‖ ≤ ‖M‖ * ‖W‖ + ‖G‖ * ‖w x‖
  exact (norm_add_le _ _).trans (add_le_add (M.opNorm_comp_le W)
    (by simpa only [ContinuousLinearMap.opNorm_flip] using G.flip.le_opNorm (w x)))

private theorem sum_choose_mul_real (q : ℕ) (A : ℝ) :
    ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * A = 2 ^ q * A := by
  rw [← Finset.sum_mul]
  rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

/-- A time derivative of the self-advection needs only time jets through the
same order and spatial jets through order two.

Let `u` be smooth on `[0, T] × ℝ³`, `T > 0`, and let `t` be a time of `[0, T]`. Assume that for
every `i ≤ q` and every point the time derivative `∂ₜ^i u` at the time `t` is at most `A` in
norm, its spatial derivative at most `B` and its second spatial derivative at most `C`, with
`B ≥ 0` and `C ≥ 0`. Then at every point `x` the time derivative of order `q` of `(u·∇)u` is at
most `2^q B A` in norm, and its spatial derivative is at most `2^q (B B + C A)`.

The bound for the time derivative of order `q + 1` of the velocity of a stage uses both
inequalities, the second because the Leray projection is estimated with one spatial derivative.
The proof writes the time derivative by the Leibniz rule, bounds each of its `q + 1` terms and
the gradient of each term, and sums the binomial coefficients. -/
theorem norm_slabTimeJet_slabAdvection_and_fderiv_le {T : ℝ} {u : Velocity} (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (q : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) {A B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hU : ∀ i ≤ q, ∀ x, ‖slabTimeJet 0 T i u t x‖ ≤ A)
    (hD : ∀ i ≤ q, ∀ x, ‖fderiv ℝ (slabTimeJet 0 T i u t) x‖ ≤ B)
    (hD₂ : ∀ i ≤ q, ∀ x, ‖iteratedFDeriv ℝ 2 (slabTimeJet 0 T i u t) x‖ ≤ C)
    (x : Vec3) :
    ‖slabTimeJet 0 T q (slabAdvection u u) t x‖ ≤ 2 ^ q * (B * A) ∧
    ‖fderiv ℝ (slabTimeJet 0 T q (slabAdvection u u) t) x‖ ≤ 2 ^ q * (B * B + C * A) := by
  let ujet (i : ℕ) := slabTimeJet 0 T i u t
  let term (i : ℕ) (y : Vec3) := fderiv ℝ (ujet i) y (ujet (q - i) y)
  let sum (y : Vec3) := ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) • term i y
  -- the Leibniz rule: the time derivative is the binomial sum of the terms
  have hSum : slabTimeJet 0 T q (slabAdvection u u) t = sum := by
    funext y
    simp only [sum, term, ujet, Nat.cast_smul_eq_nsmul]
    exact slabTimeJet_slabAdvection hT hu hu q ht y
  have hTermSmooth (i : ℕ) : ContDiff ℝ ∞ (term i) := by
    have hi := slabTimeJet_slice_smooth hT hu i ht
    have hj := slabTimeJet_slice_smooth hT hu (q - i) ht
    exact (hi.fderiv_right (m := ∞) (by simp)).clm_apply hj
  -- each term is at most `B * A`, and its gradient at most `B * B + C * A`
  have hTerm (i : ℕ) (hi : i ∈ Finset.range (q + 1)) : ‖term i x‖ ≤ B * A := by
    have hiq : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact ((fderiv ℝ (ujet i) x).le_opNorm _).trans
      (mul_le_mul (hD i hiq x) (hU (q - i) (Nat.sub_le _ _) x) (norm_nonneg _) hB)
  have hTermD (i : ℕ) (hi : i ∈ Finset.range (q + 1)) :
      ‖fderiv ℝ (term i) x‖ ≤ B * B + C * A := by
    have hiq : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hiS := slabTimeJet_slice_smooth hT hu i ht
    have hjS := slabTimeJet_slice_smooth hT hu (q - i) ht
    refine (norm_fderiv_slabAdvection_le (hiS.of_le (by simp)) (hjS.differentiable (by simp)) x).trans ?_
    exact add_le_add
      (mul_le_mul (hD i hiq x) (hD (q - i) (Nat.sub_le _ _) x) (norm_nonneg _) hB)
      (mul_le_mul (hD₂ i hiq x) (hU (q - i) (Nat.sub_le _ _) x) (norm_nonneg _) hC)
  -- sum the terms and their gradients; the binomial coefficients add up to `2 ^ q`
  constructor
  · rw [hSum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i hi => ?_).trans_eq (sum_choose_mul_real q _)
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hTerm i hi) (Nat.cast_nonneg _)
  · rw [hSum]
    have hd (i : ℕ) (_ : i ∈ Finset.range (q + 1)) :
        DifferentiableAt ℝ (fun y => (q.choose i : ℝ) • term i y) x := by
      change DifferentiableAt ℝ ((q.choose i : ℝ) • term i) x
      exact ((hTermSmooth i).differentiable (by simp) x).const_smul _
    change ‖fderiv ℝ (fun y => ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) • term i y) x‖ ≤ _
    rw [fderiv_fun_sum hd]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i hi => ?_).trans_eq (sum_choose_mul_real q _)
    change ‖fderiv ℝ ((q.choose i : ℝ) • term i) x‖ ≤ _
    rw [fderiv_const_smul ((hTermSmooth i).differentiable (by simp) x),
      norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hTermD i hi) (Nat.cast_nonneg _)

end

end TorusEuler
