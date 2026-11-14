/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Main
import PDE.Analysis.Normed.PiLp.CompareExp
import PDE.FDeriv.PartialDeriv
import PDE.FDeriv.PartialDeriv.Energy
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Elementary facts about the objects of the statement

Coordinates in the plane `R2`: inner products with the basis vectors (`inner_e_left`,
`inner_e_right`) and between two vectors (`inner_coord`), the squared norm (`normSq_coord`), the
decomposition `v = v₀ e₀ + v₁ e₁` (`eq_smul_e_add_smul_e`) and the bounds `‖v‖ ≤ |v₀| + |v₁|`,
`‖a e₀ + b e₁‖ ≤ |a| + |b|` and `‖L‖ ≤ |L e₀| + |L e₁|`. The coordinates of the derivative of a
planar field (`fderiv_coord_apply`, `fderiv_e_apply_eq_pd`). The components and the smoothness of
the rotated gradient `perpGrad`, which vanishes off the support of the stream function
(`perpGrad_eq_zero_of_notMem_tsupport`), advection as a Fréchet derivative (`advect_eq_fderiv`),
and the time derivative of a field that vanishes at a point for all times. Along a `Staircase` the
heights, the stage and the height of the current stage all tend to infinity
(`Staircase.tendsto_A`, `Staircase.tendsto_stage`, `Staircase.tendsto_A_stage`).
-/

public section

noncomputable section
open Real Set Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup

open PDE

/-- `⟨e_i, v⟩ = v_i`. -/
theorem inner_e_left (v : R2) (i : Fin 2) : inner ℝ (e i) v = v i := by
  simp [e, EuclideanSpace.inner_single_left]

/-- `⟨v, e_i⟩ = v_i`. -/
theorem inner_e_right (v : R2) (i : Fin 2) : inner ℝ v (e i) = v i := by
  simp [e, EuclideanSpace.inner_single_right]

/-- The inner product in coordinates, `⟨v, w⟩ = v₀ w₀ + v₁ w₁`. -/
theorem inner_coord (v w : R2) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The squared norm in coordinates, `‖v‖² = v₀² + v₁²`. -/
theorem normSq_coord (v : R2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Every plane vector is `v = v₀ e₀ + v₁ e₁`. -/
theorem eq_smul_e_add_smul_e (v : R2) : v = v 0 • e 0 + v 1 • e 1 := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [e]

/-- In the plane, `‖v‖ ≤ |v₀| + |v₁|`. -/
theorem norm_le_abs_add_abs (v : R2) : ‖v‖ ≤ |v 0| + |v 1| :=
  (PiLp.norm_le_sum_norm v).trans_eq (Fin.sum_univ_two _)

/-- `‖a e₀ + b e₁‖ ≤ |a| + |b|`. -/
theorem norm_smul_e_add_smul_e_le (a b : ℝ) : ‖a • (e 0 : R2) + b • e 1‖ ≤ |a| + |b| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h0 : ‖(e 0 : R2)‖ = 1 := by simp [e]
  have h1 : ‖(e 1 : R2)‖ = 1 := by simp [e]
  rw [h0, h1, mul_one, mul_one]

/-- The norm of a linear form on the plane is at most `|L e₀| + |L e₁|`. -/
theorem norm_le_abs_apply_e_add (L : R2 →L[ℝ] ℝ) : ‖L‖ ≤ |L (e 0)| + |L (e 1)| :=
  L.norm_le_sum_norm_apply_single.trans_eq (Fin.sum_univ_two _)

/-- The derivative of the coordinate `y ↦ u y i` of a planar field, applied to `v`, is the
coordinate `(Du(x) v)_i`. -/
theorem fderiv_coord_apply {u : R2 → R2} {x : R2} (hu : DifferentiableAt ℝ u x) (v : R2)
    (i : Fin 2) : fderiv ℝ (fun y ↦ u y i) x v = fderiv ℝ u x v i := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  have hfun : (fun y ↦ u y i) = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ u := rfl
  rw [hfun, h]
  rfl

/-- The entries of the derivative of a planar field are the partials of its coordinates,
`(Du(x) e_k)_i = ∂_k u_i (x)`. -/
theorem fderiv_e_apply_eq_pd {u : R2 → R2} {x : R2} (hu : DifferentiableAt ℝ u x) (k i : Fin 2) :
    fderiv ℝ u x (e k) i = pd k (fun y ↦ u y i) x :=
  partialDeriv_apply k i hu

/-- The components of the rotated gradient `perpGrad ψ = (-∂₁ψ, ∂₀ψ)`. -/
theorem perpGrad_apply (ψ : R2 → ℝ) (x : R2) :
    (perpGrad ψ x) 0 = -pd 1 ψ x ∧ (perpGrad ψ x) 1 = pd 0 ψ x := by
  constructor <;> simp [perpGrad, e]

/-- The rotated gradient of a smooth function is smooth. -/
theorem contDiff_perpGrad {ψ : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (perpGrad ψ) := by
  have hpd : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i ψ) := fun i ↦ contDiff_top_iteratedPartialDeriv hψ [i]
  unfold perpGrad
  exact ((hpd 1).neg.smul contDiff_const).add ((hpd 0).smul contDiff_const)

/-- The rotated gradient vanishes off the topological support. -/
theorem perpGrad_eq_zero_of_notMem_tsupport (ψ : R2 → ℝ) {x : R2} (hx : x ∉ tsupport ψ) :
    perpGrad ψ x = 0 := by
  simp [perpGrad, pd, fderiv_of_notMem_tsupport ℝ hx]

/-- Advection `u · ∇g` is the derivative of `g` applied to `u`. -/
theorem advect_eq_fderiv (u : R2 → R2) (g : R2 → ℝ) (x : R2) :
    advect u g x = fderiv ℝ g x (u x) := by
  conv_rhs => rw [eq_smul_e_add_smul_e (u x)]
  simp only [map_add, map_smul, smul_eq_mul, advect, pd]

/-- Advection commutes with constant multiples. -/
theorem advect_const_mul (u : R2 → R2) (c : ℝ) (f : R2 → ℝ) (x : R2) :
    advect u (fun y ↦ c * f y) x = c * advect u f x := by
  simp only [advect, pd]
  rw [show (fun y ↦ c * f y) = c • f from rfl, fderiv_const_smul_field]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Advection is additive in the advected function at points of differentiability. -/
theorem advect_add_apply (u : R2 → R2) {f g : R2 → ℝ} {x : R2} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : advect u (fun y ↦ f y + g y) x =
      advect u f x + advect u g x := by
  simp only [advect, pd]
  rw [show (fun y ↦ f y + g y) = f + g from rfl, fderiv_add hf hg]
  simp only [add_apply]
  ring

/-- If all partial derivatives of the components of `v` at `x` are at most `b`, then
`‖Dv(x)‖ ≤ 4b`. -/
theorem norm_fderiv_le_four_mul {v : R2 → R2} {x : R2} (hv : DifferentiableAt ℝ v x)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i k : Fin 2, |pd k (fun y ↦ v y i) x| ≤ b) : ‖fderiv ℝ v x‖ ≤ 4 * b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hw : w = (w 0) • e 0 + (w 1) • e 1 := eq_smul_e_add_smul_e w
  have hcol : ∀ k : Fin 2, ‖fderiv ℝ v x (e k)‖ ≤ 2 * b := by
    intro k
    have hdec := eq_smul_e_add_smul_e (fderiv ℝ v x (e k))
    rw [hdec]
    refine (norm_smul_e_add_smul_e_le _ _).trans ?_
    rw [fderiv_e_apply_eq_pd hv k 0, fderiv_e_apply_eq_pd hv k 1]
    linarith [h 0 k, h 1 k]
  have hc : ∀ i : Fin 2, |w i| ≤ ‖w‖ := fun i ↦ by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le w i
  have h0 := hc 0
  have h1 := hc 1
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul]
  calc ‖w 0 • fderiv ℝ v x (e 0) + w 1 • fderiv ℝ v x (e 1)‖
      ≤ |w 0| * ‖fderiv ℝ v x (e 0)‖ + |w 1| * ‖fderiv ℝ v x (e 1)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖w‖ * (2 * b) + ‖w‖ * (2 * b) :=
        add_le_add (mul_le_mul h0 (hcol 0) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul h1 (hcol 1) (norm_nonneg _) (norm_nonneg _))
    _ = 4 * b * ‖w‖ := by ring

/-- A field that vanishes at `x` for all times of `[0, T)` has zero time derivative there. -/
theorem pdt_eq_zero_of_forall_mem_Ico (F : ℝ → R2 → ℝ) (T t : ℝ) (ht : t ∈ Ico 0 T) (x : R2)
    (h : ∀ s ∈ Ico 0 T, F s x = 0) : pdt F t x = 0 := by
  unfold pdt
  have hev : (fun s ↦ F s x) =ᶠ[𝓝[Ici 0] t] (fun _ ↦ (0 : ℝ)) := by
    have hm : Iio T ∈ 𝓝[Ici (0 : ℝ)] t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)
    filter_upwards [hm, self_mem_nhdsWithin] with s hs hs0
    exact h s ⟨hs0, hs⟩
  rw [hev.derivWithin_eq (h t ht), derivWithin_fun_const]
  rfl

namespace Staircase

/-- The heights of a staircase tend to infinity, by their superexponential growth. -/
theorem tendsto_A {Tst : ℝ} (S : Staircase Tst) : Tendsto S.A atTop atTop := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (S.superexp 2)
  set N' := max N 1
  have hstep : ∀ n, N' ≤ n → 2 * S.A n ≤ S.A (n + 1) := by
    intro n hn
    have h := hN n (le_trans (le_max_left _ _) hn)
    have h1 : (1 : ℕ) ≤ n := le_trans (le_max_right _ _) hn
    have h2 : (2 : ℝ) ≤ 2 ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h1
    nlinarith [S.A_pos n]
  have hgrow : ∀ j : ℕ, 2 ^ j * S.A N' ≤ S.A (N' + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hstep (N' + j) (Nat.le_add_right _ _)
      rw [← add_assoc]
      calc (2 : ℝ) ^ (j + 1) * S.A N' = 2 * (2 ^ j * S.A N') := by ring
        _ ≤ 2 * S.A (N' + j) := by nlinarith
        _ ≤ S.A (N' + j + 1) := this
  have hshift : Tendsto (fun j ↦ S.A (N' + j)) atTop atTop := by
    refine tendsto_atTop_mono hgrow ?_
    exact Tendsto.atTop_mul_const (S.A_pos N') (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have := (tendsto_add_atTop_iff_nat N').1 (by simpa [add_comm] using hshift)
  exact this

/-- The stage of a staircase tends to infinity as `τ ↑ Tst`. -/
theorem tendsto_stage {Tst : ℝ} (S : Staircase Tst) : Tendsto S.stage (𝓝[<] Tst) atTop := by
  rw [tendsto_atTop]
  intro n
  have hn : S.t n < Tst := S.t_lt n
  filter_upwards [Ioo_mem_nhdsLT hn] with τ hτ
  have hbdd : BddAbove {m | S.t m ≤ τ} := by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (S.t_tendsto.eventually (Ioi_mem_nhds hτ.2))
    refine ⟨M, fun m hm ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have := hM m hlt.le
    exact absurd (lt_of_lt_of_le this hm) (lt_irrefl _)
  exact le_csSup hbdd hτ.1.le

/-- The height of the current step tends to infinity as `τ ↑ Tst`. -/
theorem tendsto_A_stage {Tst : ℝ} (S : Staircase Tst) :
    Tendsto (fun τ ↦ S.A (S.stage τ)) (𝓝[<] Tst) atTop :=
  S.tendsto_A.comp S.tendsto_stage

end Staircase

end BoussinesqBlowup
