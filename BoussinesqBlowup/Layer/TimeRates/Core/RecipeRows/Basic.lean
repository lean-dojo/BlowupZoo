/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit

public import BoussinesqBlowup.Layer.NodeJets
import BoussinesqBlowup.Kit.MixedBounds
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Time rows and linear equations

Defines the time rows `FunTimeRows` and `CoefTimeRows`, bounds on all time derivatives up to a
given order, the background data `BgTimeData` they are measured against, and the growth
`rowG c n = c ^ ((n + 2)²)` that absorbs factorials and binomial sums. The rows pass through sums
and continuous linear and bilinear maps (`funTimeRows_add_smul`, `funTimeRows_clm`,
`funTimeRows_bilinear`). `ode_timeRows` bounds the time derivatives of solutions of linear ordinary
differential equations by `odeBound`, and `timeRows_Xt_of_jets` gives the time rows of a phase
polynomial transported by a velocity from row bounds on its jets at the origin.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Time data of the background at order `j` with rate `L`: bounds on the time derivatives up to
order `j` of the velocity, temperature, their linear parts `D` and `G`, on the ball of radius 2 and
globally, each time derivative costing a factor `L`, with `K.P ≤ L` and `K.P² ≤ L`. -/
structure BgTimeData (κ : ℝ) (p : LayerParams) (B : Background) (K : S4Const) (j : ℕ)
    (L : ℝ) : Prop where
  /-- The Taylor constant of the background is at most the rate, `K.P ≤ L`. -/
  P_le : K.P ≤ L
  /-- `K.P² ≤ L`. -/
  P2_le : K.P ^ 2 ≤ L
  /-- On the ball of radius 2, `‖∂ₜ^i U_c‖_(C^k) ≤ L ^ (k + 1 + i)`. -/
  dtU : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ (c : Fin 2), ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Metric.ball (0 : R2) 2) k
      (fun x ↦ iteratedDerivWithin i (fun s ↦ B.U s x c) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (L ^ (k + 1 + i))
  /-- On the ball of radius 2, `‖∂ₜ^i Th‖_(C^k) ≤ L ^ (k + 1 + i)`. -/
  dtTh : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Metric.ball (0 : R2) 2) k
      (fun x ↦ iteratedDerivWithin i (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (L ^ (k + 1 + i))
  /-- On the ball of radius 2, `‖∂ₜ^i U_c‖_(C^k) ≤ K.P ^ (k + 1) L ^ i`, the split form with the
  spatial weight `K.P`. -/
  dtU' : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ (c : Fin 2), ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Metric.ball (0 : R2) 2) k
      (fun x ↦ iteratedDerivWithin i (fun s ↦ B.U s x c) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ i)
  /-- On the ball of radius 2, `‖∂ₜ^i Th‖_(C^k) ≤ K.P ^ (k + 1) L ^ i`. -/
  dtTh' : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Metric.ball (0 : R2) 2) k
      (fun x ↦ iteratedDerivWithin i (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ i)
  /-- Globally, `‖∂ₜ^i U_c‖_(C^k) ≤ K.P ^ (k + 1) L ^ i`. -/
  dtUG : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ (c : Fin 2), ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ B.U s x c) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (K.P ^ (k + 1) * L ^ i)
  /-- Globally, `‖∂ₜ^i Th‖_(C^k) ≤ K.P ^ (k + 1) L ^ i`. -/
  dtThG : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (K.P ^ (k + 1) * L ^ i)
  /-- The velocity gradient `D` at the origin is smooth in time on the stage. -/
  smoothD : ContDiffOn ℝ ∞ (fun s ↦ B.D s) (Icc B.tIn B.τ)
  /-- `‖∂ₜ^i D‖ ≤ L ^ (i + 1)`. -/
  dtD : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ‖iteratedDerivWithin i (fun s ↦ B.D s) (Icc B.tIn B.τ) t‖ ≤
    L ^ (i + 1)
  /-- `‖∂ₜ^i D‖ ≤ 4 K.P² L ^ i`. -/
  dtD' : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ‖iteratedDerivWithin i (fun s ↦ B.D s) (Icc B.tIn B.τ) t‖ ≤
    4 * K.P ^ 2 * L ^ i
  /-- The temperature gradient `G` at the origin is smooth in time on the stage. -/
  smoothG : ContDiffOn ℝ ∞ (fun s ↦ B.G s) (Icc B.tIn B.τ)
  /-- `‖∂ₜ^i G‖ ≤ L ^ (i + 1)`. -/
  dtG : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ‖iteratedDerivWithin i (fun s ↦ B.G s) (Icc B.tIn B.τ) t‖ ≤
    L ^ (i + 1)
  /-- `‖∂ₜ^i G‖ ≤ 4 K.P² L ^ i`. -/
  dtG' : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ‖iteratedDerivWithin i (fun s ↦ B.G s) (Icc B.tIn B.τ) t‖ ≤
    4 * K.P ^ 2 * L ^ i

/-- The combinatorial growth `c ^ ((n + 2)²)` of the time rows of order `n`, which absorbs
factorials and binomial sums. -/
@[expose] def rowG (c : ℝ) (n : ℕ) : ℝ := c ^ ((n + 2) ^ 2)

/-- A function of time and space is jointly smooth on `J × ℝ²`. -/
@[expose] def EnvSmooth (J : Set ℝ) (g : ℝ → R2 → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (J ×ˢ univ)

/-- The realized temperature and vorticity of a presentation whose coefficients and phase are
jointly smooth are jointly smooth. -/
theorem time_rates_force_ends_aux_real_smooth {a b : ℝ} (X : ℝ → R2 → ℝ) (N : ℝ) (P : Pres2)
    (hX : EnvSmooth (Icc a b) X) (hP : ∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc a b) (P.th.g l q) ∧
      EnvSmooth (Icc a b) (P.om.g l q)) :
    EnvSmooth (Icc a b) (Pres2.realTh X N P) ∧ EnvSmooth (Icc a b) (Pres2.realOm X N P) := by
  have hph : ∀ (l : ℕ) (q : Fin 2), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Pres2.phase X N l q z.1 z.2)
      (Icc a b ×ˢ univ) := fun l q ↦ by
    unfold Pres2.phase; exact (contDiffOn_const.mul hX).add contDiffOn_const
  constructor
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Pres2.realTh X N P z.1 z.2) _
    unfold Pres2.realTh
    exact ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦
        (hP l q).1.mul (Real.contDiff_sin.comp_contDiffOn (hph l q))
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Pres2.realOm X N P z.1 z.2) _
    unfold Pres2.realOm
    exact ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦
        (hP l q).2.mul (Real.contDiff_cos.comp_contDiffOn (hph l q))

/-- Time rows of a function of time with values in a normed space: smooth on `J`, with
`‖∂ₜ^j' a‖ ≤ c j'` for `j' ≤ jm`. -/
@[expose] def FunTimeRows {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (J : Set ℝ)
    (a : ℝ → E) (jm : ℕ)
    (c : ℕ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ a J ∧ ∀ j' ≤ jm, ∀ t ∈ J, ‖iteratedDerivWithin j' a J t‖ ≤ c j'

/-- Time rows of a coefficient function on a set `S`: jointly smooth on `J × ℝ²`, with
`‖∂ₜ^j' a(t)‖_(C^k)` on `S` at most `c j' k t` for `j' ≤ jm` and every `k`. -/
@[expose]
def CoefTimeRows (J : Set ℝ) (S : Set R2) (a : ℝ → R2 → ℝ) (jm : ℕ) (c : ℕ → ℕ → ℝ → ℝ) : Prop :=
  EnvSmooth J a ∧ ∀ j' ≤ jm, ∀ (k : ℕ), ∀ t ∈ J,
    Analysis.cnormOn S k (fun x ↦ iteratedDerivWithin j' (fun s ↦ a s x) J t) ≤
      ENNReal.ofReal (c j' k t)

/-- `FunTimeRows` of a sum has the sum of the rows, and of a multiple `r f` the rows `|r| c`. -/
theorem funTimeRows_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b)
    (f g : ℝ → E) (jm : ℕ) (c c' : ℕ → ℝ) (hf : FunTimeRows (Icc a b) f jm c)
    (hg : FunTimeRows (Icc a b) g jm c')
    (r : ℝ) :
    FunTimeRows (Icc a b) (fun t ↦ f t + g t) jm (fun n ↦ c n + c' n) ∧
    FunTimeRows (Icc a b) (fun t ↦ r • f t) jm (fun n ↦ |r| * c n) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨hfs, hfb⟩ := hf
  obtain ⟨hgs, hgb⟩ := hg
  have hfn : ∀ (n : ℕ), ∀ t ∈ Icc a b, ContDiffWithinAt ℝ n f (Icc a b) t :=
    fun n t ht ↦ (hfs t ht).of_le (by exact_mod_cast le_top)
  have hgn : ∀ (n : ℕ), ∀ t ∈ Icc a b, ContDiffWithinAt ℝ n g (Icc a b) t :=
    fun n t ht ↦ (hgs t ht).of_le (by exact_mod_cast le_top)
  refine ⟨⟨hfs.add hgs, fun j' hj' t ht ↦ ?_⟩, ⟨contDiffOn_const.smul hfs, fun j' hj' t ht ↦ ?_⟩⟩
  · rw [iteratedDerivWithin_fun_add ht hU (hfn j' t ht) (hgn j' t ht)]
    exact (norm_add_le _ _).trans (add_le_add (hfb j' hj' t ht) (hgb j' hj' t ht))
  · rw [iteratedDerivWithin_fun_const_smul ht hU r (hfn j' t ht), norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hfb j' hj' t ht) (abs_nonneg r)

/-- Leibniz rule for `FunTimeRows` through a continuous bilinear map `B`: rows
`‖B‖ Σ C(n, i) c i c' (n - i)`. -/
theorem funTimeRows_bilinear {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {a b : ℝ} (hab : a < b)
    (B : E →L[ℝ] F →L[ℝ] G)
    (f : ℝ → E) (g : ℝ → F) (jm : ℕ) (c c' : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hf : FunTimeRows (Icc a b) f jm c) (hg : FunTimeRows (Icc a b) g jm c') :
    FunTimeRows (Icc a b) (fun t ↦ B (f t) (g t)) jm
      (fun n ↦ ‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * c i * c' (n - i)) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨hfs, hfb⟩ := hf
  obtain ⟨hgs, hgb⟩ := hg
  refine ⟨(B.contDiff.comp_contDiffOn hfs).clm_apply hgs, fun n hn t ht ↦ ?_⟩
  rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have h := ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear B (N := ((n : ℕ) : ℕ∞ω))
    (hfs.of_le (by exact_mod_cast le_top)) (hgs.of_le (by exact_mod_cast le_top)) hU ht
      (n := n) le_rfl
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (norm_nonneg B))
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : ‖iteratedFDerivWithin ℝ i f (Icc a b) t‖ ≤ c i := by
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    exact hfb i (hi'.trans hn) t ht
  have h2 : ‖iteratedFDerivWithin ℝ (n - i) g (Icc a b) t‖ ≤ c' (n - i) := by
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    exact hgb (n - i) ((Nat.sub_le n i).trans hn) t ht
  have h12 := mul_le_mul h1 h2 (norm_nonneg _) (hc i)
  calc (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f (Icc a b) t‖ * ‖iteratedFDerivWithin ℝ
        (n - i) g (Icc a b) t‖
      = (n.choose i : ℝ) * (‖iteratedFDerivWithin ℝ i f (Icc a b) t‖ * ‖iteratedFDerivWithin ℝ
        (n - i) g (Icc a b) t‖) := by
        linarith
    _ ≤ (n.choose i : ℝ) * (c i * c' (n - i)) := mul_le_mul_of_nonneg_left h12 (by positivity)
    _ = (n.choose i : ℝ) * c i * c' (n - i) := by ring

/-- `FunTimeRows` through a continuous linear map `Lm`: rows `‖Lm‖ c`. -/
theorem funTimeRows_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a < b) (Lm : E →L[ℝ] F) (f : ℝ → E) (jm : ℕ) (c : ℕ → ℝ)
    (hf : FunTimeRows (Icc a b) f jm c) :
    FunTimeRows (Icc a b) (fun t ↦ Lm (f t)) jm (fun n ↦ ‖Lm‖ * c n) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨hfs, hfb⟩ := hf
  refine ⟨Lm.contDiff.comp_contDiffOn hfs, fun n hn t ht ↦ ?_⟩
  have hfn : ContDiffWithinAt ℝ (n : ℕ) f (Icc a b) t := (hfs t ht).of_le (by exact_mod_cast le_top)
  have h1 : iteratedDerivWithin n (fun y ↦ Lm (f y)) (Icc a b) t =
      Lm (iteratedDerivWithin n f (Icc a b) t) := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      show (fun y ↦ Lm (f y)) = Lm ∘ f from rfl,
      ContinuousLinearMap.iteratedFDerivWithin_comp_left Lm hfn hU ht le_rfl]
    rfl
  rw [h1]
  exact (Lm.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hfb n hn t ht) (norm_nonneg _))

/-- The bounds on the time derivatives of a solution of a linear equation `y' = A y`, given bounds
`α i` on the derivatives of `A` and `M` on `y`: defined by the Leibniz recursion of
`y^(n+1) = Σ C(n, a) A^(a) y^(n-a)`. -/
def odeBound (α : ℕ → ℝ) (M : ℝ) : ℕ → ℝ
  | 0 => M
  | n + 1 => ∑ a : Fin (n + 1), (n.choose a.val : ℝ) * α a.val * odeBound α M (n - a.val)
  decreasing_by omega

/-- The recursion of `odeBound` written as a sum over `range (n + 1)`. -/
private theorem ode_timeRows_aux_succ (α : ℕ → ℝ) (M : ℝ) (n : ℕ) :
    odeBound α M (n + 1) = ∑ a ∈ Finset.range (n + 1),
      (n.choose a : ℝ) * α a * odeBound α M (n - a) := by
  rw [odeBound, Finset.sum_range (fun a ↦ (n.choose a : ℝ) * α a * odeBound α M (n - a))]

/-- `odeBound` is nonnegative for nonnegative data. -/
private theorem ode_timeRows_aux_nonneg (α : ℕ → ℝ) (M : ℝ) (hα : ∀ i, 0 ≤ α i) (hM : 0 ≤ M) :
    ∀ n, 0 ≤ odeBound α M n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa [odeBound] using hM
    · rw [ode_timeRows_aux_succ]
      exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (mul_nonneg (by positivity) (hα a)) (ih _ (by
        norm_num))

/-- A solution of a linear equation `Z' = G Z + h` with smooth `G` and `h` on an interval is smooth
there. -/
theorem ode_timeRows_inhom_aux_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b)
    (Z : ℝ → E) (G : ℝ → E →L[ℝ] E) (h : ℝ → E) (hG : ContDiffOn ℝ ∞ G (Icc a b))
    (hh : ContDiffOn ℝ ∞ h (Icc a b))
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (G t (Z t) + h t) (Icc a b) t) :
      ContDiffOn ℝ ∞ Z (Icc a b) := by
  have hU := uniqueDiffOn_Icc hab
  have hderiv : ∀ t ∈ Icc a b, derivWithin Z (Icc a b) t = G t (Z t) + h t :=
    fun t ht ↦ (hZ t ht).derivWithin (hU t ht)
  have hdiff : DifferentiableOn ℝ Z (Icc a b) := fun t ht ↦ (hZ t ht).differentiableWithinAt
  have key : ∀ n : ℕ, ContDiffOn ℝ n Z (Icc a b) := by
    intro n
    induction n with
    | zero => exact contDiffOn_zero.2 hdiff.continuousOn
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from by push_cast; rfl]
      refine (contDiffOn_succ_iff_derivWithin hU).2 ⟨hdiff, by simp, ?_⟩
      have hGn : ContDiffOn ℝ n G (Icc a b) := hG.of_le (by exact_mod_cast le_top)
      have hhn : ContDiffOn ℝ n h (Icc a b) := hh.of_le (by exact_mod_cast le_top)
      exact ((hGn.clm_apply ih).add hhn).congr fun t ht ↦ hderiv t ht
  exact contDiffOn_infty.2 key

/-- A solution of a linear equation `Z' = G Z` with smooth `G` on an interval is smooth there. -/
theorem ode_timeRows_aux_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b)
    (Z : ℝ → E) (G : ℝ → E →L[ℝ] E) (hG : ContDiffOn ℝ ∞ G (Icc a b))
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (G t (Z t)) (Icc a b) t) : ContDiffOn ℝ ∞ Z (Icc a b) :=
  ode_timeRows_inhom_aux_contDiffOn hab Z G (fun _ ↦ 0) hG contDiffOn_const fun t ht ↦ by grind

/-- Time derivatives of a solution of a linear equation: if `y' = A(t) y` on `[a, b]` with
`‖∂ₜ^i A‖ ≤ α i` for `i ≤ m`, then `y` is smooth and `‖∂ₜ^i y(t)‖ ≤ odeBound α ‖y t‖ i` for
`i ≤ m + 1`. -/
theorem ode_timeRows {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (hab : a < b)
    (y : ℝ → E) (A : ℝ → E →L[ℝ] E) (hA : ContDiffOn ℝ ∞ A (Icc a b))
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (A t (y t)) (Icc a b) t)
    (m : ℕ) (α : ℕ → ℝ) (hα0 : ∀ i, 0 ≤ α i)
    (hα : ∀ i ≤ m, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i A (Icc a b) t‖ ≤ α i) :
    ContDiffOn ℝ ∞ y (Icc a b) ∧
      ∀ i ≤ m + 1, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i y (Icc a b) t‖ ≤ odeBound α ‖y t‖ i := by
  have hU := uniqueDiffOn_Icc hab
  have hyC := ode_timeRows_aux_contDiffOn hab y A hA hy
  refine ⟨hyC, ?_⟩
  have hderiv : ∀ t ∈ Icc a b, derivWithin y (Icc a b) t = A t (y t) :=
    fun t ht ↦ (hy t ht).derivWithin (hU t ht)
  have hsucc : ∀ i, ∀ t ∈ Icc a b, iteratedDerivWithin (i + 1) y (Icc a b) t =
      iteratedDerivWithin i (fun s ↦ A s (y s)) (Icc a b) t := by
    intro i t ht
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr (fun s hs ↦ hderiv s hs) ht]
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi t ht
    rcases i with _ | n
    · simp [odeBound]
    · rw [hsucc n t ht, ode_timeRows_aux_succ]
      have hn : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
      have hLeib := norm_iteratedFDerivWithin_clm_apply (𝕜 := ℝ) (hA.of_le hn) (hyC.of_le hn) hU ht
          (n := n) le_rfl
      rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      refine hLeib.trans (Finset.sum_le_sum fun r hr ↦ ?_)
      have hr' : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
          norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      have h1 := hα r (by omega) t ht
      have h2 := ih (n - r) (by omega) (by omega) t ht
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (norm_nonneg _)
        (mul_nonneg (by positivity) (hα0 r))

/-- If `α i ≤ α₀ Λ ^ (i + 1)`, then `odeBound α M i ≤ M i! (3(α₀ + 1) Λ) ^ i`: each derivative costs
a factor of the rate. -/
theorem odeBound_geometric (α : ℕ → ℝ) (M α₀ Λ : ℝ) (hM : 0 ≤ M) (hα₀ : 0 ≤ α₀) (hΛ : 1 ≤ Λ)
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ α₀ * Λ ^ (i + 1)) :
    ∀ i, odeBound α M i ≤ M * (i.factorial : ℝ) * (3 * (α₀ + 1) * Λ) ^ i := by
  set K : ℝ := 3 * (α₀ + 1) with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hK0 : 0 < K := by linarith
  have hsum : ∀ n : ℕ, ∑ a ∈ Finset.range (n + 1),
      (n.choose a : ℝ) * ((n - a).factorial : ℝ) * (K⁻¹) ^ a ≤
      (n.factorial : ℝ) * 2 := by
    intro n
    have hrw : ∀ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * ((n - a).factorial : ℝ) * (K⁻¹) ^ a =
        (n.factorial : ℝ) * ((K⁻¹) ^ a / (a.factorial : ℝ)) := by
      intro a ha
      have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have h : ((n.choose a : ℕ) : ℝ) * ((n - a).factorial : ℝ) * (a.factorial : ℝ) =
          (n.factorial : ℝ) := by
        rw [mul_assoc, mul_comm ((n - a).factorial : ℝ), ← mul_assoc];
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha'
      have hf : (a.factorial : ℝ) ≠ 0 := by positivity
      rw [← h]; field_simp
    rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum]
    have hgeo : ∑ a ∈ Finset.range (n + 1), (K⁻¹) ^ a / (a.factorial : ℝ) ≤ 2 := by
      calc ∑ a ∈ Finset.range (n + 1), (K⁻¹) ^ a / (a.factorial : ℝ)
          ≤ ∑ a ∈ Finset.range (n + 1), ((1 : ℝ) / 2) ^ a := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have h1 : (K⁻¹) ^ a / (a.factorial : ℝ) ≤ (K⁻¹) ^ a := div_le_self (by positivity)
              (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero a))
            refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ a)
            rw [inv_le_comm₀ hK0 (by norm_num)]; linarith
        _ ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
            have : (0 : ℝ) < ((1 : ℝ) / 2) ^ (n + 1) := by positivity
            have h2 : (((1 : ℝ) / 2) ^ (n + 1) - 1) / ((1 : ℝ) / 2 - 1) =
                2 * (1 - ((1 : ℝ) / 2) ^ (n + 1)) := by ring
            rw [h2]; linarith
    calc (n.factorial : ℝ) * ∑ a ∈ Finset.range (n + 1), (K⁻¹) ^ a / (a.factorial : ℝ)
        ≤ (n.factorial : ℝ) * 2 := by gcongr
        _ = (n.factorial : ℝ) * 2 := rfl
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | n
    · simp [odeBound]
    · rw [ode_timeRows_aux_succ]
      have hterm : ∀ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * α a * odeBound α M (n - a) ≤
          M * Λ ^ (n + 1) * K ^ n * α₀ *
            ((n.choose a : ℝ) * ((n - a).factorial : ℝ) * (K⁻¹) ^ a) := by
        intro a ha
        have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        have hY := ih (n - a) (by omega)
        have hpow : Λ ^ (a + 1) * Λ ^ (n - a) = Λ ^ (n + 1) := by rw [← pow_add]; congr 1; omega
        have hKpow : K ^ (n - a) * K ^ a = K ^ n := by rw [← pow_add]; congr 1; omega
        have hKinv : K ^ (n - a) = K ^ n * (K⁻¹) ^ a := by
          rw [← hKpow, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hK0.ne'), mul_one]
        calc (n.choose a : ℝ) * α a * odeBound α M (n - a)
            ≤ (n.choose a : ℝ) * (α₀ * Λ ^ (a + 1)) *
              (M * ((n - a).factorial : ℝ) * (K * Λ) ^ (n - a)) := by
              gcongr
              · exact ode_timeRows_aux_nonneg α M (fun i ↦ (hα i).1) hM _
              · exact (hα a).2
          _ = M * (Λ ^ (a + 1) * Λ ^ (n - a)) * K ^ (n - a) * α₀ *
              ((n.choose a : ℝ) * ((n - a).factorial : ℝ)) := by
              rw [mul_pow K Λ (n - a)]; ring
          _ = M * Λ ^ (n + 1) * K ^ n * α₀ *
              ((n.choose a : ℝ) * ((n - a).factorial : ℝ) * (K⁻¹) ^ a) := by
              grind
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      calc M * Λ ^ (n + 1) * K ^ n * α₀ * ∑ a ∈ Finset.range (n + 1),
            (n.choose a : ℝ) * ((n - a).factorial : ℝ) * (K⁻¹) ^ a
          ≤ M * Λ ^ (n + 1) * K ^ n * α₀ * ((n.factorial : ℝ) * 2) := by gcongr; exact hsum n
        _ ≤ M * ((n + 1).factorial : ℝ) * (K * Λ) ^ (n + 1) := by
            rw [mul_pow K Λ (n + 1), Nat.factorial_succ, Nat.cast_mul]
            have h2 : α₀ * 2 ≤ K := by rw [hK]; linarith
            have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
            calc M * Λ ^ (n + 1) * K ^ n * α₀ * ((n.factorial : ℝ) * 2)
                = (M * Λ ^ (n + 1) * (n.factorial : ℝ) * K ^ n) * (α₀ * 2) * 1 := by ring
              _ ≤ (M * Λ ^ (n + 1) * (n.factorial : ℝ) * K ^ n) * K * ((n + 1 : ℕ) : ℝ) := by gcongr
              _ = M * (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) *
                  (K ^ (n + 1) * Λ ^ (n + 1)) := by ring

/-- Derivatives of order at least 2 at the origin of a degree 1 Taylor polynomial vanish. -/
theorem Xt_le_gauge_aux_taylor1 (g : R2 → ℝ) (a b : ℕ) (hab : 2 ≤ a + b) :
    Analysis.mixedPartial a b (Analysis.taylorTrunc 1 g) 0 = 0 := by
  rw [Analysis.taylorTrunc_eq_sum_monom 1 g]
  unfold Analysis.mixedPartial
  rw [Analysis.iterPartial_finset_sum _ _ (fun i _ ↦ ContDiff.sum fun j _ ↦
      Analysis.const_mul_monom_contDiff _ _ _)]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Analysis.iterPartial_finset_sum _ _ (fun j _ ↦ Analysis.const_mul_monom_contDiff _ _ _)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have := Analysis.mixedPartial_const_mul_monom_zero a b j (i - j)
    (Analysis.mixedPartial j (i - j) g 0 / ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)))
  unfold Analysis.mixedPartial at this
  rw [this, ite_eq_right]
  have hi' := Finset.mem_range.1 hi
  have hj' := Finset.mem_range.1 hj
  omega

/-- Under the stage and gauge hypotheses the phase polynomials are bounded by the square of the
gauge, `‖R.Xt t‖ ≤ gauge²`. -/
theorem Xt_le_gauge {κ : ℝ} {B : Background} (p : LayerParams) (R : RecipeKin κ p.M B)
    (K : S4Const) {Nprev C : ℝ}
    (hS : S4Hyp R p K) (hG : GaugeHyp κ p B K Nprev C) :
    ∀ t ∈ Icc B.tIn B.τ, ‖R.Xt t‖ ≤ p.gauge C ^ 2 := by
  intro t ht
  set X := R.X t
  have hX := hS.phaseHX t ht
  have hψ : 0 < p.psi0 := hG.psi0_pos
  have hγ : 0 < p.gammaStar := by unfold LayerParams.gammaStar; positivity
  have hell : 0 < p.ell := by
    unfold LayerParams.ell; exact Real.rpow_pos_of_pos
        (by unfold LayerParams.N; exact Real.exp_pos _) _
  have hg1 : 1 ≤ p.gauge C := K.P_one.trans hG.P
  have hg0 : 0 ≤ p.gauge C := zero_le_one.trans hg1
  have hentry : ∀ ij : Analysis.Idx p.M,
      R.Xt t ij = Analysis.mixedPartial ij.val.1 ij.val.2 X 0 := by
    intro ij
    have h := congrFun (Analysis.D3_1_jet_eval p.M (R.Xt t)) ij
    rw [← h]; rfl
  have hXs : ContDiff ℝ ∞ X := uLayer_decay_X_aux R t
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ij ↦ ?_
  rw [hentry, Real.norm_eq_abs]
  set a : ℕ := (ij.val.1 : ℕ)
  set b : ℕ := (ij.val.2 : ℕ)
  rcases Nat.lt_or_ge (a + b) 2 with hlt | hge
  · rcases Nat.eq_zero_or_pos (a + b) with h0 | h1
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      have hodd := hX.odd 0
      rw [neg_zero] at hodd
      have hX0 : X 0 = 0 := by linarith
      rw [ha0, hb0]
      change |iteratedPartialDeriv [] X 0| ≤ _
      simp only [iteratedPartialDeriv_word, hX0, abs_zero]
      positivity
    · have hgs := hX.grad_upper
      have hpd : ∀ i : Fin 2, |pd i X 0| ≤ p.gammaStar := by
        intro i
        calc |pd i X 0| = |fderiv ℝ X 0 (e i)| := rfl
          _ ≤ ‖fderiv ℝ X 0‖ * ‖(e i : R2)‖ := by
            rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ p.gammaStar * 1 := by
            refine mul_le_mul hgs ?_ (norm_nonneg _) hγ.le
            simp [e]
          _ = p.gammaStar := mul_one _
      have hcase : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
      rcases hcase with ⟨ha1, hb0⟩ | ⟨ha0, hb1⟩
      · rw [ha1, hb0]
        calc |Analysis.mixedPartial 1 0 X 0| = |pd 0 X 0| := rfl
          _ ≤ p.gammaStar := hpd 0
          _ ≤ p.gauge C ^ 2 := hG.gammaStar.trans (by nlinarith)
      · rw [ha0, hb1]
        calc |Analysis.mixedPartial 0 1 X 0| = |pd 1 X 0| := rfl
          _ ≤ p.gammaStar := hpd 1
          _ ≤ p.gauge C ^ 2 := hG.gammaStar.trans (by nlinarith)
  · have hj : a + b ≤ p.M + 2 := by have := ij.property; omega
    have hnl := hX.nonlin (a + b) hj
    set Y : R2 → ℝ := fun x ↦ X x - Analysis.taylorTrunc 1 X x with hYdef
    have hT1s : ContDiff ℝ ∞ (Analysis.taylorTrunc 1 X) := brace_split_aux_taylor 1 X
    have hsplit : Analysis.mixedPartial a b X 0 = Analysis.mixedPartial a b Y 0 := by
      have hXeq : X = fun x ↦ Y x + Analysis.taylorTrunc 1 X x := by funext x; simp [hYdef]
      have hYs : ContDiff ℝ ∞ Y := hXs.sub hT1s
      conv_lhs => rw [hXeq]
      unfold Analysis.mixedPartial
      rw [Analysis.iterPartial_add (hYs.of_le (by exact_mod_cast le_top))
          (hT1s.of_le (by exact_mod_cast le_top)) _ le_rfl]
      change iteratedPartialDeriv _ Y 0 + Analysis.mixedPartial a b (Analysis.taylorTrunc 1 X) 0 = _
      rw [Xt_le_gauge_aux_taylor1 X a b hge, add_zero]
    rw [hsplit]
    have h0 : (0 : R2) ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)) :=
      Metric.mem_ball_self (by positivity)
    have hb0 : 0 ≤ K.CX * (p.gammaStar * p.ell) ^ (max (3 - (a + b)) 0) := by
      have := K.CX_pos; positivity
    have hle := Evolution.abs_iterPartial_le_of_cnormOn hb0 hnl
        (List.replicate a 0 ++ List.replicate b 1) (by simp) 0 h0
    refine hle.trans ?_
    have hCX : K.CX ≤ p.gauge C := hG.CX
    have hℓ'g : p.gammaStar * p.ell ≤ p.gauge C := by
      have h1 : p.ell ≤ 1 := by
        unfold LayerParams.ell
        exact Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith [Real.add_one_le_exp (p.Λ / (p.m0 + p.β)), hG.N_ge,
          Real.exp_one_gt_d9]) (by linarith [p.β_pos])
      calc p.gammaStar * p.ell ≤ p.gammaStar * 1 := by gcongr
        _ ≤ p.gauge C := by rw [mul_one]; exact hG.gammaStar
    have hpow : (p.gammaStar * p.ell) ^ (max (3 - (a + b)) 0) ≤ p.gauge C := by
      rcases Nat.eq_zero_or_pos (max (3 - (a + b)) 0) with h0' | hpos
      · rw [h0', pow_zero]; exact hg1
      · have h1 : max (3 - (a + b)) 0 = 1 := by omega
        rw [h1, pow_one]; exact hℓ'g
    calc K.CX * (p.gammaStar * p.ell) ^ (max (3 - (a + b)) 0) ≤ p.gauge C * p.gauge C :=
          mul_le_mul hCX hpow (by positivity) hg0
      _ = p.gauge C ^ 2 := by ring

/-- `n! c ^ n ≤ rowG c n` for `c ≥ 2`. -/
theorem timeRows_Xt_aux_fact (c : ℝ) (hc : 2 ≤ c) (n : ℕ) :
    (n.factorial : ℝ) * c ^ n ≤ rowG c n := by
  unfold rowG
  have hc1 : 1 ≤ c := by linarith
  induction n with
  | zero => simpa using one_le_pow₀ (n := 4) hc1
  | succ n ih =>
    have h1 : ((n : ℝ) + 1) * c ≤ c ^ (2 * n + 5) := by
      have h2 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
      have h3 : (2 : ℝ) ^ n ≤ c ^ n := pow_le_pow_left₀ (by norm_num) hc n
      calc ((n : ℝ) + 1) * c ≤ c ^ n * c := by gcongr; exact h2.trans h3
        _ = c ^ (n + 1) := by ring
        _ ≤ c ^ (2 * n + 5) := pow_le_pow_right₀ hc1 (by omega)
    calc (((n + 1).factorial : ℕ) : ℝ) * c ^ (n + 1) =
          (((n : ℝ) + 1) * c) * ((n.factorial : ℝ) * c ^ n) := by
          rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ c ^ (2 * n + 5) * c ^ ((n + 2) ^ 2) := mul_le_mul h1 ih (by positivity) (by positivity)
      _ = c ^ ((n + 1 + 2) ^ 2) := by rw [← pow_add]; congr 1; ring

/-- Time and space derivatives commute for a jointly smooth function. -/
theorem timeRows_Xt_aux_comm {a b : ℝ} (hab : a < b) (w : List (Fin 2)) :
    ∀ (H : ℝ → R2 → ℝ), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H z.1 z.2) (Icc a b ×ˢ univ) →
    ∀ (n : ℕ), ∀ t ∈ Icc a b, ∀ x : R2,
      iteratedDerivWithin n (fun s ↦ iteratedPartialDeriv w (H s) x) (Icc a b) t =
        iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin n (fun s ↦ H s y) (Icc a b) t) x := by
  induction w with
  | nil => intro H _ n t _ x; rfl
  | cons i w ih =>
    intro H hH n t ht x
    have hK := (Kit.iterPartial_slice_contDiffOn H a b hH w).1
    have h1 := Kit.norm_iteratedFDerivWithin_le_of_mixed_aux_comm a b hab
      (fun z : ℝ × R2 ↦ iteratedPartialDeriv w (H z.1) z.2) hK i n t ht x
    have h2 : (fun y ↦ iteratedDerivWithin n (fun s ↦ iteratedPartialDeriv w (H s) y) (Icc a b) t) =
        iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin n (fun s ↦ H s y) (Icc a b) t) := by
      cas
    change iteratedDerivWithin n (fun s ↦ ∂[i] (iteratedPartialDeriv w (H s)) x) (Icc a b) t =
      ∂[i] (iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin n (fun s ↦ H s y) (Icc a b) t)) x
    rw [← h2]
    exact h1

/-- A `C^k` bound on `∂ₜ^n H` on the ball of radius 2 bounds the time derivatives of each Taylor
coefficient `mixedPartial p q (H s) 0` with `p + q ≤ k`. -/
theorem timeRows_Xt_aux_jet {a b : ℝ} (hab : a < b) (H : ℝ → R2 → ℝ)
    (hH : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H z.1 z.2) (Icc a b ×ˢ univ)) (n p q k : ℕ)
    (hpq : p + q ≤ k)
    {t : ℝ} (ht : t ∈ Icc a b) {Lb : ℝ} (hLb : 0 ≤ Lb)
    (hrow : Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦
      iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) t) ≤
      ENNReal.ofReal Lb) :
    |iteratedDerivWithin n (fun s ↦ Analysis.mixedPartial p q (H s) 0) (Icc a b) t| ≤ Lb := by
  unfold Analysis.mixedPartial
  rw [timeRows_Xt_aux_comm hab _ H hH n t ht 0]
  exact Evolution.abs_iterPartial_le_of_cnormOn hLb hrow _ (by simp; omega) 0
      (Metric.mem_ball_self (by norm_num))

/-- The partial derivatives at the origin of the background velocity are the entries of `B.D t`. -/
theorem timeRows_Xt_aux_D (B : Background) (hB : B.WellFormed) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ)
    (m c : Fin 2) :
    ∂[c] (fun y ↦ B.U t y m) 0 = (B.D t (e c)) m := by
  have hd : DifferentiableAt ℝ (B.U t) 0 :=
    ((contDiff_U B hB t ht).differentiable (by simp)).differentiableAt
  have hcomp : (fun y ↦ B.U t y m) = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m) ∘ (B.U t) := rfl
  unfold PDE.partialDeriv Background.D
  rw [hcomp, fderiv_comp _ (ContinuousLinearMap.differentiableAt _) hd, ContinuousLinearMap.fderiv]
  rfl

/-- Time derivatives commute with a continuous linear map. -/
theorem timeRows_Xt_aux_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Lm : E →L[ℝ] F) {f : ℝ → E} {s : Set ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffWithinAt ℝ n f s x)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    iteratedDerivWithin n (fun y ↦ Lm (f y)) s x = Lm (iteratedDerivWithin n f s x) := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    show (fun y ↦ Lm (f y)) = Lm ∘ f from rfl,
      ContinuousLinearMap.iteratedFDerivWithin_comp_left Lm hf hs hx le_rfl]
  rfl

/-- Each coefficient of a polynomial is at most its norm. -/
private theorem timeRows_Xt_aux_abs_coeff {l : ℕ} (G : Analysis.Poly l)
    (p q : ℕ) : |G.coeff p q| ≤ ‖G‖ := by
  unfold Analysis.Poly.coeff
  split_ifs with h
  · exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm G _)
  · simp

/-- Reindexing a double sum with a box indicator as a sum over the box. -/
private theorem timeRows_Xt_aux_box (l i j : ℕ) (hi : i ≤ l) (hj : j ≤ l) (c y : ℕ → ℕ → ℝ) :
    ∑ a : Fin (l + 1), ∑ b : Fin (l + 1), c a b * (if (a : ℕ) ≤ i ∧ (b : ℕ) ≤ j then y a b else 0) =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), c a b * y a b := by
  have hfil : ∀ n ≤ l, (Finset.range (l + 1)).filter (fun b ↦ b ≤ n) = Finset.range (n + 1) := by
    grind
  rw [Fin.sum_univ_eq_sum_range (fun a ↦
      ∑ b : Fin (l + 1), c a b * (if a ≤ i ∧ (b : ℕ) ≤ j then y a b else 0)) (l + 1)]
  have hin : ∀ a : ℕ, ∑ b : Fin (l + 1), c a b * (if a ≤ i ∧ (b : ℕ) ≤ j then y a b else 0) =
      if a ≤ i then ∑ b ∈ Finset.range (j + 1), c a b * y a b else 0 := by
    intro a
    rw [Fin.sum_univ_eq_sum_range (fun b ↦ c a b * (if a ≤ i ∧ b ≤ j then y a b else 0)) (l + 1)]
    by_cases ha : a ≤ i
    · rw [ite_eq_left ha, ← hfil j hj, Finset.sum_filter]
      exact Finset.sum_congr rfl fun b _ ↦ by by_cases hb : b ≤ j <;> simp [ha, hb]
    · rw [ite_eq_right ha]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  rw [Finset.sum_congr rfl fun a _ ↦ hin a, ← hfil i hi, Finset.sum_filter]

/-- The truncated transport equation for the phase polynomial written with a family of linear maps
`E θ` on `Analysis.Poly l` with coefficients `κ θ` of size at most `2 ^ l`, one for each component,
coefficient and Taylor index of the velocity. -/
private theorem timeRows_Xt_aux_E (k l : ℕ) :
    ∃ (E : Fin 2 × Analysis.Idx l × Fin (l + 1) × Fin (l + 1) →
      (Analysis.Poly l →L[ℝ] Analysis.Poly l))
      (κ : Fin 2 × Analysis.Idx l × Fin (l + 1) × Fin (l + 1) → ℝ),
      (∀ θ, |κ θ| ≤ 2 ^ l) ∧
      (∀ θ (G : Analysis.Poly l) (ij' : Analysis.Idx l), E θ G ij' =
        if ij' = θ.2.1 ∧ (θ.2.2.1 : ℕ) ≤ θ.2.1.val.1 ∧ (θ.2.2.2 : ℕ) ≤ θ.2.1.val.2 then
          κ θ * G.coeff ((θ.2.1.val.1 : ℕ) - θ.2.2.1 + (1 - (θ.1 : ℕ)))
              ((θ.2.1.val.2 : ℕ) - θ.2.2.2 + (θ.1 : ℕ))
        else 0) ∧
      (∀ (u : ℝ → R2 → R2) (s : ℝ) (G : Analysis.Poly l),
        Analysis.truncField k l u s G = ∑ θ,
              Analysis.truncJet k (u s) θ.1 θ.2.2.1 θ.2.2.2 • E θ G) := by
  classical
  let κ : Fin 2 × Analysis.Idx l × Fin (l + 1) × Fin (l + 1) → ℝ := fun θ ↦
    -((((θ.2.1.val.1 : ℕ).choose θ.2.2.1 : ℕ) : ℝ) * (((θ.2.1.val.2 : ℕ).choose θ.2.2.2 : ℕ) : ℝ))
  let Ef : Fin 2 × Analysis.Idx l × Fin (l + 1) × Fin (l + 1) → Analysis.Poly l →
      Analysis.Poly l := fun θ G ij' ↦
    if ij' = θ.2.1 ∧ (θ.2.2.1 : ℕ) ≤ θ.2.1.val.1 ∧ (θ.2.2.2 : ℕ) ≤ θ.2.1.val.2 then
      κ θ * G.coeff ((θ.2.1.val.1 : ℕ) - θ.2.2.1 + (1 - (θ.1 : ℕ)))
          ((θ.2.1.val.2 : ℕ) - θ.2.2.2 + (θ.1 : ℕ))
    else 0
  have hlin : ∀ θ, IsLinearMap ℝ (Ef θ) := fun θ ↦
    ⟨fun G G' ↦ by
      funext ij'
      simp only [Ef, Pi.add_apply]
      split_ifs
      · rw [Analysis.D3_2_linear_aux1]; ring
      · simp,
     fun c G ↦ by
      funext ij'
      simp only [Ef, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · rw [Analysis.D3_2_linear_aux2]; ring
      · simp⟩
  let E : Fin 2 × Analysis.Idx l × Fin (l + 1) × Fin (l + 1) →
      (Analysis.Poly l →L[ℝ] Analysis.Poly l) := fun θ ↦
    LinearMap.toContinuousLinearMap ((hlin θ).mk' _)
  have hE : ∀ θ G ij', E θ G ij' = Ef θ G ij' := fun θ G ij' ↦ by simp [E]
  refine ⟨E, κ, fun θ ↦ ?_, fun θ G ij' ↦ hE θ G ij', fun u s G ↦ ?_⟩
  · obtain ⟨m, ⟨⟨i, j⟩, hij⟩, a, b⟩ := θ
    simp only [κ, abs_neg]
    have hij' : (i : ℕ) + j ≤ l := hij
    rw [abs_of_nonneg (by positivity)]
    have h2 : (((i : ℕ).choose a : ℕ) : ℝ) ≤ 2 ^ (i : ℕ) := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    have h3 : (((j : ℕ).choose b : ℕ) : ℝ) ≤ 2 ^ (j : ℕ) := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    calc (((i : ℕ).choose a : ℕ) : ℝ) * (((j : ℕ).choose b : ℕ) : ℝ) ≤ 2 ^ (i : ℕ) * 2 ^ (j : ℕ) :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = 2 ^ ((i : ℕ) + j) := by rw [pow_add]
      _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hij'
  · funext ij'
    obtain ⟨⟨i', j'⟩, hij'⟩ := ij'
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hE, Ef]
    simp only [Fintype.sum_prod_type]
    have hi'l : (i' : ℕ) ≤ l := by have h := hij'; simp only at h; omega
    have hj'l : (j' : ℕ) ≤ l := by have h := hij'; simp only at h; omega
    have hch : ∀ a ≤ (i' : ℕ), ∀ b ≤ (j' : ℕ),
        ((((i' : ℕ).choose a : ℕ) : ℝ) * (((j' : ℕ).choose b : ℕ) : ℝ)) =
          (((i' : ℕ).factorial : ℝ) * ((j' : ℕ).factorial : ℝ) /
            ((a.factorial : ℝ) * (b.factorial : ℝ))) /
            ((((i' : ℕ) - a).factorial : ℝ) * ((((j' : ℕ) - b).factorial : ℝ))) := by
      intro a ha b hb
      rw [Nat.cast_choose ℝ ha, Nat.cast_choose ℝ hb]
      field_simp
    have hcollapse : ∀ m : Fin 2, ∑ ij : Analysis.Idx l, ∑ a : Fin (l + 1), ∑ b : Fin (l + 1),
        Analysis.truncJet k (u s) m a b *
          (if (⟨(i', j'), hij'⟩ : Analysis.Idx l) = ij ∧
              (a : ℕ) ≤ ij.val.1 ∧ (b : ℕ) ≤ ij.val.2 then
            κ (m, ij, a, b) * G.coeff ((ij.val.1 : ℕ) - a + (1 - (m : ℕ)))
                ((ij.val.2 : ℕ) - b + (m : ℕ)) else 0) =
        ∑ a ∈ Finset.range (i' + 1), ∑ b ∈ Finset.range (j' + 1),
          Analysis.truncJet k (u s) m a b *
                (-((((i' : ℕ).choose a : ℕ) : ℝ) * (((j' : ℕ).choose b : ℕ) : ℝ)) *
            G.coeff ((i' : ℕ) - a + (1 - (m : ℕ))) ((j' : ℕ) - b + (m : ℕ))) := by
      intro m
      rw [Finset.sum_eq_single_of_mem (⟨(i', j'), hij'⟩ : Analysis.Idx l) (Finset.mem_univ _)
          (fun ij _ hne ↦
        Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
          rw [ite_eq_right (fun h ↦ hne h.1.symm), mul_zero])]
      simp only [true_and]
      exact timeRows_Xt_aux_box l i' j' hi'l hj'l (fun a b ↦ Analysis.truncJet k (u s) m a b)
        (fun a b ↦ -((((i' : ℕ).choose a : ℕ) : ℝ) * (((j' : ℕ).choose b : ℕ) : ℝ)) *
          G.coeff ((i' : ℕ) - a + (1 - (m : ℕ))) ((j' : ℕ) - b + (m : ℕ)))
    refine Eq.trans ?_ (Finset.sum_congr rfl (fun m _ ↦ (hcollapse m).symm))
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, add_zero,
        Analysis.truncField,
      Analysis.Poly.ofFn, sub_eq_add_neg]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [hch a (by simp only [Finset.mem_range] at ha; omega) b
          (by simp only [Finset.mem_range] at hb; omega)]
      ring
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [hch a (by simp only [Finset.mem_range] at ha; omega) b
          (by simp only [Finset.mem_range] at hb; omega)]
      ring

/-- There are at most `2 (M + 1) ^ 4` jet indices `θ`, so a sum of `2 ^ M X` over them, `X ≥ 0`,
is at most `2 ^ (M + 1) (M + 1) ^ 4 X`. -/
private theorem timeRows_Xt_aux_sum_le (M : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ∑ _θ : Fin 2 × Analysis.Idx M × Fin (M + 1) × Fin (M + 1), 2 ^ M * X ≤
      2 ^ (M + 1) * ((M : ℝ) + 1) ^ 4 * X := by
  have h1 : Fintype.card (Analysis.Idx M) ≤ (M + 1) * (M + 1) := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp [Fintype.card_prod, Fintype.card_fin]
  have h2 : Fintype.card (Fin 2 × Analysis.Idx M × Fin (M + 1) × Fin (M + 1)) ≤
      2 * (M + 1) ^ 4 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc 2 * (Fintype.card (Analysis.Idx M) * ((M + 1) * (M + 1)))
        ≤ 2 * ((M + 1) * (M + 1) * ((M + 1) * (M + 1))) := by gcongr
      _ = 2 * (M + 1) ^ 4 := by ring
  have h3 : ((Fintype.card (Fin 2 × Analysis.Idx M × Fin (M + 1) × Fin (M + 1)) : ℕ) : ℝ) ≤
      2 * ((M : ℝ) + 1) ^ 4 := by
    exact_mod_cast h2
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hX
  calc ((Fintype.card (Fin 2 × Analysis.Idx M × Fin (M + 1) × Fin (M + 1)) : ℕ) : ℝ) * 2 ^ M
      ≤ (2 * ((M : ℝ) + 1) ^ 4) * 2 ^ M := by gcongr
    _ = 2 ^ (M + 1) * ((M : ℝ) + 1) ^ 4 := by ring

/-- The truncated transport equation of the phase polynomial as a linear equation `X' = A X`:
`A s = ∑ θ, (truncated jet θ of U s) • E θ` with the maps `E θ` of `timeRows_Xt_aux_E`. The
matrix `A` is smooth in time when the truncated jets of `U` are, and its time derivatives are the
same combinations of the time derivatives of the jets. -/
private theorem timeRows_Xt_aux_matrix {M : ℕ} {tIn τ : ℝ} (hab : tIn < τ) (U : ℝ → R2 → R2)
    (hjs : ∀ (m : Fin 2) (p q : ℕ),
      ContDiffOn ℝ ∞ (fun s ↦ Analysis.truncJet M (U s) m p q) (Icc tIn τ)) :
    ∃ (E : Fin 2 × Analysis.Idx M × Fin (M + 1) × Fin (M + 1) →
        (Analysis.Poly M →L[ℝ] Analysis.Poly M))
      (κ : Fin 2 × Analysis.Idx M × Fin (M + 1) × Fin (M + 1) → ℝ)
      (A : ℝ → (Analysis.Poly M →L[ℝ] Analysis.Poly M)),
      (∀ θ, |κ θ| ≤ 2 ^ M) ∧
      (∀ θ (G : Analysis.Poly M) (ij' : Analysis.Idx M), E θ G ij' =
        if ij' = θ.2.1 ∧ (θ.2.2.1 : ℕ) ≤ θ.2.1.val.1 ∧ (θ.2.2.2 : ℕ) ≤ θ.2.1.val.2 then
          κ θ * G.coeff ((θ.2.1.val.1 : ℕ) - θ.2.2.1 + (1 - (θ.1 : ℕ)))
              ((θ.2.1.val.2 : ℕ) - θ.2.2.2 + (θ.1 : ℕ))
        else 0) ∧
      (∀ s G, A s G = Analysis.truncField M M U s G) ∧ ContDiffOn ℝ ∞ A (Icc tIn τ) ∧
      ∀ (n : ℕ), ∀ t ∈ Icc tIn τ, iteratedDerivWithin n A (Icc tIn τ) t =
        ∑ θ, iteratedDerivWithin n
          (fun s ↦ Analysis.truncJet M (U s) θ.1 θ.2.2.1 θ.2.2.2) (Icc tIn τ) t • E θ := by
  have hU := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  let cv : ℝ → (Fin 2 × Analysis.Idx M × Fin (M + 1) × Fin (M + 1) → ℝ) :=
    fun s θ ↦ Analysis.truncJet M (U s) θ.1 θ.2.2.1 θ.2.2.2
  have hcv : ContDiffOn ℝ ∞ cv (Icc tIn τ) := contDiffOn_pi.2 fun θ ↦ hjs θ.1 θ.2.2.1 θ.2.2.2
  obtain ⟨E, κ, hκ, hE, hEsum⟩ := timeRows_Xt_aux_E M M
  let Λ : (Fin 2 × Analysis.Idx M × Fin (M + 1) × Fin (M + 1) → ℝ) →L[ℝ]
      (Analysis.Poly M →L[ℝ] Analysis.Poly M) :=
    ∑ θ, (ContinuousLinearMap.proj θ).smulRight (E θ)
  have hΛ : ∀ v, Λ v = ∑ θ, v θ • E θ := by
    intro v; simp only [Λ, sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply]
  refine ⟨E, κ, fun s ↦ Λ (cv s), hκ, hE, fun s G ↦ ?_, Λ.contDiff.comp_contDiffOn hcv,
    fun n t ht ↦ ?_⟩
  · rw [hEsum U s G]
    change (Λ (cv s)) G = _
    rw [hΛ, sum_apply]
    rfl
  · have h1 : iteratedDerivWithin n (fun s ↦ Λ (cv s)) (Icc tIn τ) t =
        Λ (iteratedDerivWithin n cv (Icc tIn τ) t) :=
      timeRows_Xt_aux_clm Λ ((hcv t ht).of_le (hle n)) hU ht
    rw [h1, hΛ]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    congr 1
    exact (timeRows_Xt_aux_clm (ContinuousLinearMap.proj θ) ((hcv t ht).of_le (hle n)) hU
      ht).symm

/-- Weighted time-derivative rows of a phase polynomial transported by `U`. The coefficient of
total degree `d` carries a weight `w d ≥ 1`. Let the jets of `U` at the origin of order `k ≤ M`
have time rows `J k n`, and let a rate `r n ≤ Λ ^ (n + 1)` dominate the rows `L ^ (n + 1)` of the
linear part `D` and the weighted rows: `J k n w (d + 1 - k) ≤ r n w d` for `2 ≤ k ≤ d ≤ M`. Then
the coefficient `ij` of the `j'`-th time derivative is at most
`rowG (3 (α₀ + 1)) j' Λ ^ j' w (deg ij) MX`. -/
private theorem timeRows_Xt_aux_weighted {M : ℕ} {tIn τ : ℝ} (hab : tIn < τ) (U : ℝ → R2 → R2)
    (Xt : ℝ → Analysis.Poly M)
    (hXt : Analysis.SolvesTrunc M M U (Icc tIn τ) Xt) (hM1 : 1 ≤ M) {α₀ : ℝ}
    (hα₀ : α₀ = 2 ^ (M + 1) * ((M : ℝ) + 1) ^ 4)
    (hjs : ∀ (m : Fin 2) (p q : ℕ),
      ContDiffOn ℝ ∞ (fun s ↦ Analysis.truncJet M (U s) m p q) (Icc tIn τ))
    (h0 : ∀ s ∈ Icc tIn τ, ∀ m : Fin 2, U s 0 m = 0) (D : ℝ → R2 →L[ℝ] R2)
    (hD : ∀ s ∈ Icc tIn τ, ∀ m c : Fin 2, ∂[c] (fun y ↦ U s y m) 0 = (D s (e c)) m)
    (hDs : ContDiffOn ℝ ∞ D (Icc tIn τ)) (j : ℕ) {L : ℝ}
    (hDb : ∀ n ≤ j, ∀ t ∈ Icc tIn τ, ‖iteratedDerivWithin n D (Icc tIn τ) t‖ ≤ L ^ (n + 1))
    (J : ℕ → ℕ → ℝ)
    (hjet : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ M → ∀ n ≤ j, ∀ t ∈ Icc tIn τ,
      |iteratedDerivWithin n (fun s ↦ Analysis.mixedPartial p q (fun x ↦ U s x m) 0)
          (Icc tIn τ) t| ≤ J (p + q) n)
    (w r : ℕ → ℝ) (Λ : ℝ) (hw : ∀ d, 1 ≤ w d) (hΛ : 1 ≤ Λ)
    (hrΛ : ∀ n, 0 ≤ r n ∧ r n ≤ Λ ^ (n + 1)) (hLr : ∀ n ≤ j, L ^ (n + 1) ≤ r n)
    (hJw : ∀ k d n : ℕ, 2 ≤ k → k ≤ d → d ≤ M → n ≤ j → J k n * w (d + 1 - k) ≤ r n * w d)
    (MX : ℝ) (hMX : ∀ s ∈ Icc tIn τ, ‖Xt s‖ ≤ MX) :
    ∀ j' ≤ j + 1, ∀ t ∈ Icc tIn τ, ∀ ij : Analysis.Idx M,
      |iteratedDerivWithin j' Xt (Icc tIn τ) t ij| ≤
        rowG (3 * (α₀ + 1)) j' * Λ ^ j' * w ((ij.val.1 : ℕ) + (ij.val.2 : ℕ)) * MX := by
  have hα₀0 : 0 ≤ α₀ := by rw [hα₀]; positivity
  have hc2 : (2 : ℝ) ≤ 3 * (α₀ + 1) := by linarith
  have hU := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  let cv : ℝ → (Fin 2 × Analysis.Idx M × Fin (M + 1) × Fin (M + 1) → ℝ) :=
    fun s θ ↦ Analysis.truncJet M (U s) θ.1 θ.2.2.1 θ.2.2.2
  have hrow : ∀ θ : Fin 2 × Analysis.Idx M × Fin (M + 1) × Fin (M + 1), ∀ n ≤ j, ∀ t ∈ Icc tIn τ,
      (θ.2.2.1 : ℕ) + θ.2.2.2 ≤ M →
        |iteratedDerivWithin n (fun s ↦ cv s θ) (Icc tIn τ) t| ≤
          J ((θ.2.2.1 : ℕ) + θ.2.2.2) n := by
    intro θ n hn t ht
    obtain ⟨m, ij, a, b⟩ := θ
    intro hr
    have hfun : (fun s ↦ cv s (m, ij, a, b)) = fun s ↦
        Analysis.mixedPartial a b (fun x ↦ U s x m) 0 := by
      funext s; simp [cv, Analysis.truncJet, hr, Analysis.vjet]
    rw [hfun]
    exact hjet m a b hr n hn t ht
  have hrow0 : ∀ θ : Fin 2 × Analysis.Idx M × Fin (M + 1) × Fin (M + 1), ∀ (n : ℕ), ∀ t ∈ Icc tIn τ,
      (θ.2.2.1 : ℕ) + θ.2.2.2 = 0 → iteratedDerivWithin n (fun s ↦ cv s θ) (Icc tIn τ) t = 0 := by
    intro θ n t ht hr
    obtain ⟨m, ij, a, b⟩ := θ
    have ha : (a : ℕ) = 0 := by simp only at hr; omega
    have hb : (b : ℕ) = 0 := by simp only at hr; omega
    have hEq : Set.EqOn (fun s ↦ cv s (m, ij, a, b)) (fun _ ↦ (0 : ℝ)) (Icc tIn τ) := by
      intro s hs
      simp [cv, Analysis.truncJet, ha, hb, Analysis.vjet, Analysis.mixedPartial,
          iteratedPartialDeriv_word, h0 s hs m]
    rw [iteratedDerivWithin_congr hEq ht, iteratedDerivWithin_const]; simp
  have hrow1 : ∀ θ : Fin 2 × Analysis.Idx M × Fin (M + 1) × Fin (M + 1), ∀ n ≤ j, ∀ t ∈ Icc tIn τ,
      (θ.2.2.1 : ℕ) + θ.2.2.2 = 1 → |iteratedDerivWithin n (fun s ↦ cv s θ) (Icc tIn τ) t| ≤
        L ^ (1 + n) := by
    intro θ n hn t ht hr
    obtain ⟨m, ij, a, b⟩ := θ
    obtain ⟨c, hc⟩ : ∃ c : Fin 2, ∀ s ∈ Icc tIn τ, cv s (m, ij, a, b) = (D s (e c)) m := by
      simp only at hr
      rcases Nat.eq_zero_or_pos (a : ℕ) with ha | ha
      · have hb : (b : ℕ) = 1 := by omega
        refine ⟨1, fun s hs ↦ ?_⟩
        rw [← hD s hs m 1]
        simp [cv, Analysis.truncJet, ha, hb, hM1, Analysis.vjet, Analysis.mixedPartial,
            iteratedPartialDeriv_word]
      · have ha' : (a : ℕ) = 1 := by omega
        have hb : (b : ℕ) = 0 := by omega
        refine ⟨0, fun s hs ↦ ?_⟩
        rw [← hD s hs m 0]
        simp [cv, Analysis.truncJet, ha', hb, hM1, Analysis.vjet, Analysis.mixedPartial,
            iteratedPartialDeriv_word]
    let Lm : (R2 →L[ℝ] R2) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m).comp (ContinuousLinearMap.apply ℝ R2 (e c))
    have hEq : Set.EqOn (fun s ↦ cv s (m, ij, a, b)) (fun s ↦ Lm (D s)) (Icc tIn τ) :=
      fun s hs ↦ hc s hs
    rw [iteratedDerivWithin_congr hEq ht, timeRows_Xt_aux_clm Lm ((hDs t ht).of_le (hle n)) hU ht]
    change |((iteratedDerivWithin n D (Icc tIn τ) t) (e c)) m| ≤ _
    refine (abs_apply_le_norm _ m).trans ?_
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have he : ‖(e c : R2)‖ = 1 := by simp [e]
    rw [he, mul_one, add_comm]
    exact hDb n hn t ht
  obtain ⟨E, κ, A, hκ, hE, hAeq, hA, hAder⟩ := timeRows_Xt_aux_matrix hab U hjs
  have hw0 : ∀ d, 0 < w d := fun d ↦ zero_lt_one.trans_le (hw d)
  have hcoef : ∀ θ (d d' : ℕ), 0 ≤ (w d)⁻¹ * |κ θ| * w d' := fun θ d d' ↦
    mul_nonneg (mul_nonneg (inv_nonneg.2 (hw0 d).le) (abs_nonneg _)) (hw0 d').le
  let dg : Analysis.Idx M → ℕ := fun ij ↦ (ij.val.1 : ℕ) + (ij.val.2 : ℕ)
  let W : Analysis.Poly M →L[ℝ] Analysis.Poly M :=
    ContinuousLinearMap.pi fun ij ↦ (w (dg ij)) • ContinuousLinearMap.proj ij
  let Wi : Analysis.Poly M →L[ℝ] Analysis.Poly M :=
    ContinuousLinearMap.pi fun ij ↦ (w (dg ij))⁻¹ • ContinuousLinearMap.proj ij
  have hW : ∀ G ij, W G ij = w (dg ij) * G ij := fun G ij ↦ by simp [W]
  have hWi : ∀ G ij, Wi G ij = (w (dg ij))⁻¹ * G ij := fun G ij ↦ by simp [Wi]
  have hWWi : ∀ G, W (Wi G) = G := fun G ↦ by
    funext ij; rw [hW, hWi, ← mul_assoc, mul_inv_cancel₀ (hw0 _).ne', one_mul]
  have hWcoeff : ∀ (G : Analysis.Poly M) (p' q' : ℕ), (W G).coeff p' q' =
      w (p' + q') * G.coeff p' q' := by
    intro G p' q'
    unfold Analysis.Poly.coeff
    split_ifs with h
    · rw [hW]
    · simp
  obtain ⟨Lm, hLm⟩ :
      ∃ Lm : (Analysis.Poly M →L[ℝ] Analysis.Poly M) →L[ℝ] (Analysis.Poly M →L[ℝ] Analysis.Poly M),
      ∀ T, Lm T = Wi.comp (T.comp W) :=
    ⟨((ContinuousLinearMap.compL ℝ (Analysis.Poly M) (Analysis.Poly M) (Analysis.Poly M)) Wi).comp
      ((ContinuousLinearMap.compL ℝ (Analysis.Poly M) (Analysis.Poly M) (Analysis.Poly M)).flip W),
        fun T ↦ rfl⟩
  let Aw : ℝ → (Analysis.Poly M →L[ℝ] Analysis.Poly M) := fun s ↦ Lm (A s)
  have hAw : ContDiffOn ℝ ∞ Aw (Icc tIn τ) := Lm.contDiff.comp_contDiffOn hA
  have hLmE : ∀ θ : Fin 2 × Analysis.Idx M × Fin (M + 1) × Fin (M + 1),
      ((θ.2.2.1 : ℕ) ≤ θ.2.1.val.1 ∧ (θ.2.2.2 : ℕ) ≤ θ.2.1.val.2 →
        ‖Lm (E θ)‖ ≤ (w (dg θ.2.1))⁻¹ * |κ θ| * w (dg θ.2.1 + 1 - ((θ.2.2.1 : ℕ) + θ.2.2.2))) ∧
      (¬((θ.2.2.1 : ℕ) ≤ θ.2.1.val.1 ∧ (θ.2.2.2 : ℕ) ≤ θ.2.1.val.2) → Lm (E θ) = 0) := by
    intro θ
    obtain ⟨m, ij, a, b⟩ := θ
    constructor
    · intro _
      have hb0 := hcoef (m, ij, a, b) (dg ij) (dg ij + 1 - ((a : ℕ) + b))
      rw [hLm]
      refine ContinuousLinearMap.opNorm_le_bound _ hb0 fun G ↦ ?_
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hb0 (norm_nonneg G))).2 fun ij' ↦ ?_
      rw [Real.norm_eq_abs, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hWi, hE]
      simp only
      split_ifs with h
      · rw [h.1, hWcoeff, abs_mul, abs_mul, abs_mul,
            abs_of_pos (inv_pos.2 (hw0 _)), abs_of_pos (hw0 _)]
        have hsrc : (ij.val.1 : ℕ) - a + (1 - (m : ℕ)) + ((ij.val.2 : ℕ) - b + (m : ℕ)) =
            dg ij + 1 - ((a : ℕ) + b) := by
          have hm : (m : ℕ) ≤ 1 := by omega
          simp only [dg]; omega
        rw [hsrc]
        have hc := timeRows_Xt_aux_abs_coeff G ((ij.val.1 : ℕ) - a + (1 - (m : ℕ)))
            ((ij.val.2 : ℕ) - b + (m : ℕ))
        calc (w (dg ij))⁻¹ * (|κ (m, ij, a, b)| * (w (dg ij + 1 - ((a : ℕ) + b)) *
              |G.coeff ((ij.val.1 : ℕ) - a + (1 - (m : ℕ))) ((ij.val.2 : ℕ) - b + (m : ℕ))|))
            = ((w (dg ij))⁻¹ * |κ (m, ij, a, b)| * w (dg ij + 1 - ((a : ℕ) + b))) *
              |G.coeff ((ij.val.1 : ℕ) - a + (1 - (m : ℕ))) ((ij.val.2 : ℕ) - b + (m : ℕ))|
                := by ring
          _ ≤ ((w (dg ij))⁻¹ * |κ (m, ij, a, b)| * w (dg ij + 1 - ((a : ℕ) + b))) * ‖G‖ :=
              mul_le_mul_of_nonneg_left hc hb0
      · rw [mul_zero, abs_zero]; exact mul_nonneg hb0 (norm_nonneg G)
    · intro hcond
      have hE0 : E (m, ij, a, b) = 0 := by
        ext G ij'
        rw [hE, ite_eq_right (fun h ↦ hcond h.2), zero_apply, Pi.zero_apply]
      rw [hE0, map_zero]
  have hwrow : ∀ θ : Fin 2 × Analysis.Idx M × Fin (M + 1) × Fin (M + 1), ∀ n ≤ j, ∀ t ∈ Icc tIn τ,
      (θ.2.2.1 : ℕ) ≤ θ.2.1.val.1 ∧ (θ.2.2.2 : ℕ) ≤ θ.2.1.val.2 →
      |iteratedDerivWithin n (fun s ↦ cv s θ) (Icc tIn τ) t| *
          w (dg θ.2.1 + 1 - ((θ.2.2.1 : ℕ) + θ.2.2.2)) ≤ r n * w (dg θ.2.1) := by
    intro θ n hn t ht hcond
    obtain ⟨m, ij, a, b⟩ := θ
    have hd : (a : ℕ) + b ≤ dg ij := by simp only [dg]; simp only at hcond; omega
    have hdM : dg ij ≤ M := ij.property
    rcases Nat.lt_or_ge ((a : ℕ) + b) 2 with hr | hr
    · rcases Nat.lt_or_ge ((a : ℕ) + b) 1 with hr0 | hr1
      · rw [hrow0 (m, ij, a, b) n t ht (by simp only; omega), abs_zero, zero_mul]
        exact mul_nonneg (hrΛ n).1 (hw0 _).le
      · have hr1' : (a : ℕ) + b = 1 := by omega
        have h1 := hrow1 (m, ij, a, b) n hn t ht hr1'
        have hsame : dg ij + 1 - ((a : ℕ) + b) = dg ij := by omega
        rw [hsame]
        refine mul_le_mul_of_nonneg_right (h1.trans ?_) (hw0 _).le
        rw [add_comm]
        exact hLr n hn
    · exact (mul_le_mul_of_nonneg_right (hrow (m, ij, a, b) n hn t ht (by simp only; omega))
        (hw0 _).le).trans (hJw _ _ n hr hd hdM hn)
  have hαAw : ∀ n ≤ j, ∀ t ∈ Icc tIn τ, ‖iteratedDerivWithin n Aw (Icc tIn τ) t‖ ≤ α₀ * r n := by
    intro n hn t ht
    have h1 : iteratedDerivWithin n Aw (Icc tIn τ) t = Lm (iteratedDerivWithin n A (Icc tIn τ) t) :=
      timeRows_Xt_aux_clm Lm ((hA t ht).of_le (hle n)) hU ht
    rw [h1, hAder n t ht, map_sum]
    simp only [map_smul]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ θ : Fin 2 × Analysis.Idx M × Fin (M + 1) × Fin (M + 1),
        ‖iteratedDerivWithin n (fun s ↦ cv s θ) (Icc tIn τ) t • Lm (E θ)‖ ≤ 2 ^ M * r n := by
      intro θ
      rw [norm_smul, Real.norm_eq_abs]
      by_cases hcond : (θ.2.2.1 : ℕ) ≤ θ.2.1.val.1 ∧ (θ.2.2.2 : ℕ) ≤ θ.2.1.val.2
      · have h2 := (hLmE θ).1 hcond
        have h3 := hwrow θ n hn t ht hcond
        calc |iteratedDerivWithin n (fun s ↦ cv s θ) (Icc tIn τ) t| * ‖Lm (E θ)‖
            ≤ |iteratedDerivWithin n (fun s ↦ cv s θ) (Icc tIn τ) t| *
                ((w (dg θ.2.1))⁻¹ * |κ θ| * w (dg θ.2.1 + 1 - ((θ.2.2.1 : ℕ) + θ.2.2.2))) :=
              mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ = (w (dg θ.2.1))⁻¹ * |κ θ| *
                (|iteratedDerivWithin n (fun s ↦ cv s θ) (Icc tIn τ) t| *
                  w (dg θ.2.1 + 1 - ((θ.2.2.1 : ℕ) + θ.2.2.2))) := by ring
          _ ≤ (w (dg θ.2.1))⁻¹ * |κ θ| * (r n * w (dg θ.2.1)) :=
              mul_le_mul_of_nonneg_left h3 (mul_nonneg (inv_nonneg.2 (hw0 _).le) (abs_nonneg _))
          _ = |κ θ| * r n * ((w (dg θ.2.1))⁻¹ * w (dg θ.2.1)) := by ring
          _ = |κ θ| * r n := by rw [inv_mul_cancel₀ (hw0 _).ne', mul_one]
          _ ≤ 2 ^ M * r n := mul_le_mul_of_nonneg_right (hκ θ) (hrΛ n).1
      · rw [(hLmE θ).2 hcond, norm_zero, mul_zero]
        exact mul_nonneg (by positivity) (hrΛ n).1
    refine (Finset.sum_le_sum fun θ _ ↦ hterm θ).trans ?_
    rw [hα₀]
    exact timeRows_Xt_aux_sum_le M (hrΛ n).1
  have hy : ∀ s ∈ Icc tIn τ, HasDerivWithinAt Xt (A s (Xt s)) (Icc tIn τ) s := by
    intro s hs; rw [hAeq]; exact hXt s hs
  have hXC := ode_timeRows_aux_contDiffOn hab Xt A hA hy
  let yw : ℝ → Analysis.Poly M := fun s ↦ Wi (Xt s)
  have hyw : ∀ s ∈ Icc tIn τ, HasDerivWithinAt yw (Aw s (yw s)) (Icc tIn τ) s := by
    intro s hs
    have h := Wi.hasFDerivAt.comp_hasDerivWithinAt s (hy s hs)
    have hval : Wi (A s (Xt s)) = Aw s (yw s) := by
      change Wi (A s (Xt s)) = Lm (A s) (Wi (Xt s))
      rw [hLm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hWWi]
    rw [← hval]; exact h
  obtain ⟨_, hywrows⟩ := ode_timeRows hab yw Aw hAw hyw j (fun n ↦ α₀ * r n)
    (fun n ↦ mul_nonneg hα₀0 (hrΛ n).1) hαAw
  have hMX0 : ∀ t ∈ Icc tIn τ, 0 ≤ MX := fun t ht ↦ (norm_nonneg _).trans (hMX t ht)
  intro i hi t ht ij
  have hgeo := odeBound_geometric (fun n ↦ α₀ * r n) ‖yw t‖ α₀ Λ (norm_nonneg _) hα₀0 hΛ
    (fun n ↦ ⟨mul_nonneg hα₀0 (hrΛ n).1, mul_le_mul_of_nonneg_left (hrΛ n).2 hα₀0⟩) i
  have h1 : ‖iteratedDerivWithin i yw (Icc tIn τ) t‖ ≤
      ‖yw t‖ * (i.factorial : ℝ) * (3 * (α₀ + 1) * Λ) ^ i :=
    (hywrows i hi t ht).trans hgeo
  have h2 : iteratedDerivWithin i yw (Icc tIn τ) t = Wi (iteratedDerivWithin i Xt (Icc tIn τ) t) :=
    timeRows_Xt_aux_clm Wi ((hXC t ht).of_le (hle i)) hU ht
  have h3 : iteratedDerivWithin i Xt (Icc tIn τ) t ij =
      w (dg ij) * (iteratedDerivWithin i yw (Icc tIn τ) t) ij := by
    rw [h2, hWi, ← mul_assoc, mul_inv_cancel₀ (hw0 _).ne', one_mul]
  have h4 : ‖yw t‖ ≤ MX := by
    refine (pi_norm_le_iff_of_nonneg (hMX0 t ht)).2 fun ij' ↦ ?_
    change ‖Wi (Xt t) ij'‖ ≤ MX
    rw [hWi, norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos (hw0 _)]
    calc (w (dg ij'))⁻¹ * ‖Xt t ij'‖ ≤ 1 * ‖Xt t ij'‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (hw _)) (norm_nonneg _)
      _ ≤ MX := by rw [one_mul]; exact (norm_le_pi_norm _ ij').trans (hMX t ht)
  have hK0 : 0 ≤ 3 * (α₀ + 1) * Λ := mul_nonneg (by linarith) (zero_le_one.trans hΛ)
  rw [h3, abs_mul, abs_of_pos (hw0 _)]
  have h5 : |iteratedDerivWithin i yw (Icc tIn τ) t ij| ≤
      MX * (i.factorial : ℝ) * (3 * (α₀ + 1) * Λ) ^ i := by
    refine ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ ij)).trans (h1.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _))
      (pow_nonneg hK0 i)
  calc w (dg ij) * |iteratedDerivWithin i yw (Icc tIn τ) t ij|
      ≤ w (dg ij) * (MX * (i.factorial : ℝ) * (3 * (α₀ + 1) * Λ) ^ i) :=
        mul_le_mul_of_nonneg_left h5 (hw0 _).le
    _ = ((i.factorial : ℝ) * (3 * (α₀ + 1)) ^ i) * Λ ^ i * w (dg ij) * MX := by
      rw [mul_pow]; ring
    _ ≤ rowG (3 * (α₀ + 1)) i * Λ ^ i * w (dg ij) * MX :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (timeRows_Xt_aux_fact _ hc2 i) (pow_nonneg (zero_le_one.trans hΛ) i)) (hw0 _).le)
        (hMX0 t ht)

/-- Time-derivative rows of a phase polynomial transported by `U`, from row bounds on the jets of
`U` at the origin and on its linear part `D`. -/
theorem timeRows_Xt_of_jets {M : ℕ} {tIn τ : ℝ} (hab : tIn < τ) (U : ℝ → R2 → R2)
    (Xt : ℝ → Analysis.Poly M)
    (hXt : Analysis.SolvesTrunc M M U (Icc tIn τ) Xt) (hM1 : 1 ≤ M) {α₀ : ℝ}
    (hα₀ : α₀ = 2 ^ (M + 1) * ((M : ℝ) + 1) ^ 4)
    (hjs : ∀ (m : Fin 2) (p q : ℕ),
      ContDiffOn ℝ ∞ (fun s ↦ Analysis.truncJet M (U s) m p q) (Icc tIn τ))
    (h0 : ∀ s ∈ Icc tIn τ, ∀ m : Fin 2, U s 0 m = 0) (D : ℝ → R2 →L[ℝ] R2)
    (hD : ∀ s ∈ Icc tIn τ, ∀ m c : Fin 2, ∂[c] (fun y ↦ U s y m) 0 = (D s (e c)) m)
    (hDs : ContDiffOn ℝ ∞ D (Icc tIn τ)) (j : ℕ) {L : ℝ} (hL1 : 1 ≤ L)
    (hDb : ∀ n ≤ j, ∀ t ∈ Icc tIn τ, ‖iteratedDerivWithin n D (Icc tIn τ) t‖ ≤ L ^ (n + 1))
    (hjet : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ M → ∀ n ≤ j, ∀ t ∈ Icc tIn τ,
      |iteratedDerivWithin n (fun s ↦ Analysis.mixedPartial p q (fun x ↦ U s x m) 0)
          (Icc tIn τ) t| ≤
        L ^ (p + q + 1 + n))
    (MX : ℝ) (hMX : ∀ s ∈ Icc tIn τ, ‖Xt s‖ ≤ MX) :
    ContDiffOn ℝ ∞ Xt (Icc tIn τ) ∧
      ∀ j' ≤ j + 1, ∀ t ∈ Icc tIn τ,
        (∀ ij : Analysis.Idx M, |iteratedDerivWithin j' Xt (Icc tIn τ) t ij| ≤
            rowG (3 * (α₀ + 1)) j' * L ^ j' * L ^ (2 * ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1))
              * MX) ∧
        ‖iteratedDerivWithin j' Xt (Icc tIn τ) t‖ ≤
          rowG (3 * (α₀ + 1)) j' * L ^ ((M + 1) * j') * MX := by
  have hα₀0 : 0 ≤ α₀ := by rw [hα₀]; positivity
  have hc2 : (2 : ℝ) ≤ 3 * (α₀ + 1) := by linarith
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  obtain ⟨_, _, A, _, _, hAeq, hA, _⟩ := timeRows_Xt_aux_matrix hab U hjs
  have hXC : ContDiffOn ℝ ∞ Xt (Icc tIn τ) :=
    ode_timeRows_aux_contDiffOn hab Xt A hA fun s hs ↦ by rw [hAeq]; exact hXt s hs
  refine ⟨hXC, fun i hi t ht ↦ ⟨fun ij ↦ ?_, ?_⟩⟩
  · -- The coefficient rows: the weight `L ^ (2 (d - 1))` and the rate `L ^ (n + 1)`.
    exact timeRows_Xt_aux_weighted hab U Xt hXt hM1 hα₀ hjs h0 D hD hDs j hDb
      (fun k n ↦ L ^ (k + 1 + n)) hjet (fun d ↦ L ^ (2 * (d - 1))) (fun n ↦ L ^ (n + 1)) L
      (fun _ ↦ one_le_pow₀ hL1) hL1 (fun _ ↦ ⟨pow_nonneg hL0 _, le_rfl⟩) (fun _ _ ↦ le_rfl)
      (fun k d n hk hkd _ _ ↦ by
        show L ^ (k + 1 + n) * L ^ (2 * (d + 1 - k - 1)) ≤ L ^ (n + 1) * L ^ (2 * (d - 1))
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ hL1 (by omega))
      MX hMX i hi t ht ij
  · -- The norm rows: no weight, and the rate `L ^ (M + n + 1)`.
    have hrow := timeRows_Xt_aux_weighted hab U Xt hXt hM1 hα₀ hjs h0 D hD hDs j hDb
      (fun k n ↦ L ^ (k + 1 + n)) hjet (fun _ ↦ 1) (fun n ↦ L ^ (M + (n + 1))) (L ^ (M + 1))
      (fun _ ↦ le_rfl) (one_le_pow₀ hL1)
      (fun n ↦ ⟨pow_nonneg hL0 _, by
        rw [← pow_mul]; exact pow_le_pow_right₀ hL1 (by nlinarith)⟩)
      (fun n _ ↦ pow_le_pow_right₀ hL1 (by omega))
      (fun k d n _ hkd hdM _ ↦ by
        show L ^ (k + 1 + n) * 1 ≤ L ^ (M + (n + 1)) * 1
        rw [mul_one, mul_one]
        exact pow_le_pow_right₀ hL1 (by omega))
      MX hMX i hi t ht
    have hG0 : 0 ≤ rowG (3 * (α₀ + 1)) i :=
      (by positivity : (0 : ℝ) ≤ (i.factorial : ℝ) * (3 * (α₀ + 1)) ^ i).trans
        (timeRows_Xt_aux_fact _ hc2 i)
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hG0 (pow_nonneg hL0 _))
      ((norm_nonneg _).trans (hMX t ht)))).2 fun ij ↦ ?_
    rw [Real.norm_eq_abs, pow_mul]
    have h := hrow ij
    simp only [mul_one] at h
    exact h

/-- Split time-derivative rows of a phase polynomial transported by `U`: the variant of
`timeRows_Xt_of_jets` whose jet bounds separate the spatial weight `P` from the time rate `L`. -/
theorem timeRows_Xt_split_of_jets {M : ℕ} {tIn τ : ℝ} (hab : tIn < τ) (U : ℝ → R2 → R2)
    (Xt : ℝ → Analysis.Poly M)
    (hXt : Analysis.SolvesTrunc M M U (Icc tIn τ) Xt) (hM1 : 1 ≤ M) {α₀ : ℝ}
    (hα₀ : α₀ = 2 ^ (M + 1) * ((M : ℝ) + 1) ^ 4)
    (hjs : ∀ (m : Fin 2) (p q : ℕ),
      ContDiffOn ℝ ∞ (fun s ↦ Analysis.truncJet M (U s) m p q) (Icc tIn τ))
    (h0 : ∀ s ∈ Icc tIn τ, ∀ m : Fin 2, U s 0 m = 0) (D : ℝ → R2 →L[ℝ] R2)
    (hD : ∀ s ∈ Icc tIn τ, ∀ m c : Fin 2, ∂[c] (fun y ↦ U s y m) 0 = (D s (e c)) m)
    (hDs : ContDiffOn ℝ ∞ D (Icc tIn τ)) (j : ℕ) {P L : ℝ} (hP1 : 1 ≤ P) (hL1 : 1 ≤ L)
    (hDb : ∀ n ≤ j, ∀ t ∈ Icc tIn τ, ‖iteratedDerivWithin n D (Icc tIn τ) t‖ ≤ L ^ (n + 1))
    (hjet : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ M → ∀ n ≤ j, ∀ t ∈ Icc tIn τ,
      |iteratedDerivWithin n (fun s ↦ Analysis.mixedPartial p q (fun x ↦ U s x m) 0)
          (Icc tIn τ) t| ≤
        P ^ (p + q + 1) * L ^ n)
    (MX : ℝ) (hMX : ∀ s ∈ Icc tIn τ, ‖Xt s‖ ≤ MX) :
    ∀ j' ≤ j + 1, ∀ t ∈ Icc tIn τ, ∀ ij : Analysis.Idx M,
      |iteratedDerivWithin j' Xt (Icc tIn τ) t ij| ≤
        rowG (3 * (α₀ + 1)) j' * (L + P ^ 2) ^ j' * P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1)
          * MX := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hLΛ : L ≤ L + P ^ 2 := le_add_of_nonneg_right (sq_nonneg P)
  intro j' hj' t ht ij
  -- The weight `P ^ (d - 1)` and the rate `(L + P ^ 2) L ^ n`.
  exact timeRows_Xt_aux_weighted hab U Xt hXt hM1 hα₀ hjs h0 D hD hDs j hDb
    (fun k n ↦ P ^ (k + 1) * L ^ n) hjet (fun d ↦ P ^ (d - 1)) (fun n ↦ (L + P ^ 2) * L ^ n)
    (L + P ^ 2) (fun _ ↦ one_le_pow₀ hP1) (hL1.trans hLΛ)
    (fun n ↦ ⟨mul_nonneg (hL0.trans hLΛ) (pow_nonneg hL0 n), by
      rw [pow_succ' (L + P ^ 2) n]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLΛ n) (hL0.trans hLΛ)⟩)
    (fun n _ ↦ by
      rw [pow_succ' L n]
      exact mul_le_mul_of_nonneg_right hLΛ (pow_nonneg hL0 n))
    (fun k d n hk hkd _ _ ↦ by
      show P ^ (k + 1) * L ^ n * P ^ (d + 1 - k - 1) ≤ (L + P ^ 2) * L ^ n * P ^ (d - 1)
      have hexp : P ^ (k + 1) * P ^ (d + 1 - k - 1) = P ^ 2 * P ^ (d - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc P ^ (k + 1) * L ^ n * P ^ (d + 1 - k - 1)
          = (P ^ (k + 1) * P ^ (d + 1 - k - 1)) * L ^ n := by ring
        _ = P ^ 2 * L ^ n * P ^ (d - 1) := by rw [hexp]; ring
        _ ≤ (L + P ^ 2) * L ^ n * P ^ (d - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL0)
            (pow_nonneg hL0 n)) (pow_nonneg (zero_le_one.trans hP1) _))
    MX hMX j' hj' t ht ij

end Layer
end BoussinesqBlowup
