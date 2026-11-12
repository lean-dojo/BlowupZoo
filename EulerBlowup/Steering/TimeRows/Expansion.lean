/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.Analysis.Calculus.PowerBounds
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import EulerBlowup.Steering.Flow
import CAS.CEGA
import BoussinesqBlowup.Layer.Amplitude.Kinematics
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Time rows of the steering velocity and vorticity

We define the steering vorticity `omSt` and the kinematic data `SteerTimeDataKin`: a smooth steering
angle and node path with bounded derivatives. The `n`-th time derivative of `a(σ) G(y - c(σ))` is a
sum of at most `3 ^ n` terms `p.1(τ) ∂^{p.2} G(y - c τ)` (`steer_timeRows_s_rd_1_aux_iter`), which
bounds the `C^k` norms of the time derivatives of the steering velocity `vSt` and of `omSt`
(`steer_timeRows_s_rd_1_aux_v`, `steer_timeRows_s_rd_1_aux_om`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace ReducedSystem

open PDE

/-- Vorticity of the ring steering flow, the planar curl of `vSt`. -/
@[expose] def omSt (g : RingGeom) (η : ℝ → ℝ) (xc : ℝ → R2) (ψ : ℝ → ℝ) (t : ℝ) : R2 → ℝ :=
  vorPhi (vSt g η xc ψ t)

/-- Kinematic data of the steering on `[0, T)` up to order `j`: the steering angle `ψ` and the node
path `xc` are smooth, `|ψ| ≤ 1/2`, the node stays within `r₀ / 2` of the core centre, the
derivatives of `ψ` of orders 1 to `j + 1` are at most `Ψb` and those of `xc` of orders 1 to `j` are
at most `Xb`. -/
structure SteerTimeDataKin (g : RingGeom) (ψ : ℝ → ℝ) (xc : ℝ → R2) (T : ℝ) (j : ℕ)
    (Ψb Xb : ℝ) : Prop where
  /-- The steering angle is smooth on `[0, T)`. -/
  psi_smooth : ContDiffOn ℝ ∞ ψ (Ico 0 T)
  /-- The node path is smooth on `[0, T)`. -/
  xc_smooth : ContDiffOn ℝ ∞ xc (Ico 0 T)
  /-- The derivative of `ψ` is its right derivative on `[0, ∞)`. -/
  psi_deriv : ∀ t ∈ Ico 0 T, deriv ψ t = derivWithin ψ (Ici 0) t
  /-- The steering angle stays in `[-1/2, 1/2]`. -/
  psi_small : ∀ t ∈ Ico 0 T, |ψ t| ≤ 1 / 2
  /-- The node stays within `r₀ / 2` of the core centre. -/
  xc_near : ∀ t ∈ Ico 0 T, ‖xc t‖ ≤ g.r₀ / 2
  /-- The bound `Ψb` is nonnegative. -/
  Ψb_nonneg : 0 ≤ Ψb
  /-- The bound `Xb` is nonnegative. -/
  Xb_nonneg : 0 ≤ Xb
  /-- Derivatives of `ψ` of orders 1 to `j + 1` are at most `Ψb`. -/
  psi_bound : ∀ t ∈ Ico 0 T, ∀ i : ℕ, 1 ≤ i → i ≤ j + 1 → |iteratedDerivWithin i ψ (Ici 0) t| ≤ Ψb
  /-- Derivatives of `xc` of orders 1 to `j` are at most `Xb`. -/
  xc_bound : ∀ t ∈ Ico 0 T, ∀ i : ℕ, 1 ≤ i → i ≤ j → ‖iteratedDerivWithin i xc (Ici 0) t‖ ≤ Xb

/-- The derivative of `f` at `y` in direction `v` is `v 0 ∂_0 f + v 1 ∂_1 f`. -/
theorem steer_timeRows_s_rd_1_aux_basis (f : R2 → ℝ) (y v : R2) :
    fderiv ℝ f y v = v 0 * ∂[0] f y + v 1 * ∂[1] f y :=
  (fderiv_apply_eq_sum_smul_partialDeriv f y v).trans (Fin.sum_univ_two _)

/-- A component of the derivative of a curve is the derivative of that component. -/
theorem steer_timeRows_s_rd_1_aux_dcomp {S : Set ℝ} {c : ℝ → R2} {s : ℝ}
    (hc : DifferentiableWithinAt ℝ c S s)
    (hU : UniqueDiffWithinAt ℝ S s) (m : Fin 2) :
    (derivWithin c S s) m = derivWithin (fun s' ↦ c s' m) S s := by
  have h := hc.hasDerivWithinAt
  have h1 : HasDerivWithinAt (fun s' ↦ WithLp.ofLp (c s')) (WithLp.ofLp (derivWithin c S s)) S s :=
    (PiLp.continuousLinearEquiv 2
      ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s h
  have hp : HasDerivWithinAt (fun s' ↦ c s' m) ((derivWithin c S s) m) S s :=
    (hasDerivWithinAt_pi.1 h1) m
  exact (hp.derivWithin hU).symm

/-- Chain rule for one term `α(σ) ∂^w G(y - c(σ))`: its time derivative is `α' ∂^w G` minus `α c_0'`
and `α c_1'` times the next spatial derivatives of `G`. -/
private theorem steer_timeRows_s_rd_1_aux_term {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {c : ℝ → R2}
    (hc : ContDiffOn ℝ ∞ c I)
    {G : R2 → ℝ} (hG : ContDiff ℝ ∞ G) {α : ℝ → ℝ} (hα : ContDiffOn ℝ ∞ α I)
    (w : List (Fin 2)) (y : R2)
    {τ : ℝ} (hτ : τ ∈ I) :
    HasDerivWithinAt (fun σ ↦ α σ * iteratedPartialDeriv w G (y - c σ))
      (derivWithin α I τ * iteratedPartialDeriv w G (y - c τ)
        + -(α τ * derivWithin (fun s ↦ c s 0) I τ) * iteratedPartialDeriv
          ((0 : Fin 2) :: w) G (y - c τ)
        + -(α τ * derivWithin (fun s ↦ c s 1) I τ) * iteratedPartialDeriv ((1 : Fin 2) :: w) G
          (y - c τ)) I τ := by
  have hGw : ContDiff ℝ ∞ (iteratedPartialDeriv w G) := contDiff_top_iteratedPartialDeriv hG w
  have hGd : Differentiable ℝ (iteratedPartialDeriv w G) := hGw.differentiable (by simp)
  have hcd : DifferentiableWithinAt ℝ c I τ := (hc τ hτ).differentiableWithinAt (by simp)
  have hαd : DifferentiableWithinAt ℝ α I τ := (hα τ hτ).differentiableWithinAt (by simp)
  have hc' : HasDerivWithinAt c (derivWithin c I τ) I τ := hcd.hasDerivWithinAt
  have hin : HasDerivWithinAt (fun σ ↦ y - c σ) (-derivWithin c I τ) I τ := hc'.const_sub y
  have hcomp : HasDerivWithinAt (fun σ ↦ iteratedPartialDeriv w G (y - c σ))
      (fderiv ℝ (iteratedPartialDeriv w G) (y - c τ) (-derivWithin c I τ)) I τ :=
    (hGd (y - c τ)).hasFDerivAt.comp_hasDerivWithinAt τ hin
  have hval : fderiv ℝ (iteratedPartialDeriv w G) (y - c τ) (-derivWithin c I τ)
      = -(derivWithin (fun s ↦ c s 0) I τ) * iteratedPartialDeriv ((0 : Fin 2) :: w) G (y - c τ)
        + -(derivWithin (fun s ↦ c s 1) I τ) * iteratedPartialDeriv ((1 : Fin 2) :: w) G
          (y - c τ) := by
    rw [steer_timeRows_s_rd_1_aux_basis, ← steer_timeRows_s_rd_1_aux_dcomp hcd (hI τ hτ) 0,
        ← steer_timeRows_s_rd_1_aux_dcomp hcd (hI τ hτ) 1]
    simp only [PiLp.neg_apply, neg_mul]
    rfl
  rw [hval] at hcomp
  have h := (hαd.hasDerivWithinAt).mul hcomp
  exact h.congr_deriv (by ring)

/-- The chain rule of `steer_timeRows_s_rd_1_aux_term` applied to a finite sum of such terms, which
replaces each term by three new ones. -/
private theorem steer_timeRows_s_rd_1_aux_step {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {c : ℝ → R2}
    (hc : ContDiffOn ℝ ∞ c I)
    {G : R2 → ℝ} (hG : ContDiff ℝ ∞ G) (y : R2) {τ : ℝ} (hτ : τ ∈ I) :
    ∀ L : List ((ℝ → ℝ) × List (Fin 2)), (∀ p ∈ L, ContDiffOn ℝ ∞ p.1 I) →
      HasDerivWithinAt (fun σ ↦
        (L.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦ p.1 σ * iteratedPartialDeriv p.2 G (y - c σ))).sum)
        ((L.flatMap (fun p : (ℝ → ℝ) × List (Fin 2) ↦
            [(derivWithin p.1 I, p.2),
             (fun σ ↦ -(p.1 σ * derivWithin (fun s ↦ c s 0) I σ), (0 : Fin 2) :: p.2),
             (fun σ ↦ -(p.1 σ * derivWithin (fun s ↦ c s 1) I σ), (1 : Fin 2) :: p.2)])).map
          (fun p : (ℝ → ℝ) × List (Fin 2) ↦ p.1 τ * iteratedPartialDeriv p.2 G (y - c τ))).sum I τ
  | [], _ => by simpa using hasDerivWithinAt_const τ I (0 : ℝ)
  | p :: L, hL => by
      have hp : ContDiffOn ℝ ∞ p.1 I := hL p (by simp)
      have ih := steer_timeRows_s_rd_1_aux_step hI hc hG y hτ L (fun q hq ↦
          hL q (List.mem_cons_of_mem _ hq))
      have h1 := steer_timeRows_s_rd_1_aux_term hI hc hG hp p.2 y hτ
      have h := h1.add ih
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
          List.sum_append, List.map_nil,
        List.sum_nil, add_zero]
      refine h.congr_deriv ?_
      ring

/-- The coefficients produced by one differentiation step are smooth and their spatial words grow by
at most one letter. -/
private theorem steer_timeRows_s_rd_1_aux_step_smooth {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {c : ℝ → R2}
    (hc : ContDiffOn ℝ ∞ c I)
    (L : List ((ℝ → ℝ) × List (Fin 2))) (hL : ∀ p ∈ L, ContDiffOn ℝ ∞ p.1 I) :
    ∀ q ∈ L.flatMap (fun p : (ℝ → ℝ) × List (Fin 2) ↦
        [(derivWithin p.1 I, p.2),
         (fun σ ↦ -(p.1 σ * derivWithin (fun s ↦ c s 0) I σ), (0 : Fin 2) :: p.2),
         (fun σ ↦ -(p.1 σ * derivWithin (fun s ↦ c s 1) I σ), (1 : Fin 2) :: p.2)]),
      ContDiffOn ℝ ∞ q.1 I ∧ ∃ p ∈ L, q.2.length ≤ p.2.length + 1 := by
  intro q hq
  rw [List.mem_flatMap] at hq
  obtain ⟨p, hp, hq⟩ := hq
  have hps := hL p hp
  have hcm : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun σ ↦ derivWithin (fun s ↦ c s m) I σ) I := fun m ↦
    ((contDiffOn_euclidean.1 hc) m).derivWithin hI (by norm_cast)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨hps.derivWithin hI (by norm_cast), p, hp, by simp⟩
  · exact ⟨(hps.mul (hcm 0)).neg, p, hp, by simp⟩
  · exact ⟨(hps.mul (hcm 1)).neg, p, hp, by simp⟩

/-- A list map that sends each entry to three entries triples the length. -/
private theorem steer_timeRows_s_rd_1_aux_len3 (f : ((ℝ → ℝ) × List (Fin 2)) →
    List ((ℝ → ℝ) × List (Fin 2)))
    (hf : ∀ p, (f p).length = 3) : ∀ L : List ((ℝ → ℝ) × List (Fin 2)),
      (L.flatMap f).length = 3 * L.length
  | [] => by simp
  | p :: L => by cas

/-- The `n`-th time derivative of `a(σ) G(y - c(σ))` is a sum of at most `3 ^ n` terms
`p.1(τ) ∂^{p.2} G(y - c τ)` with words of length at most `n` and coefficients whose derivatives at
`t` are at most `(2 ^ N (1 + Xb)) ^ n B0`. -/
private theorem steer_timeRows_s_rd_1_aux_iter {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {c : ℝ → R2}
    (hc : ContDiffOn ℝ ∞ c I)
    {G : R2 → ℝ} (hG : ContDiff ℝ ∞ G) {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a I)
    {t : ℝ} (ht : t ∈ I) (N : ℕ) {B0 Xb : ℝ} (hB0 : 0 ≤ B0) (hXb : 0 ≤ Xb)
    (haB : ∀ i ≤ N, |iteratedDerivWithin i a I t| ≤ B0)
    (hcB : ∀ i, 1 ≤ i → i ≤ N → ∀ m : Fin 2, |iteratedDerivWithin i (fun s ↦ c s m) I t| ≤ Xb) :
    ∀ n ≤ N, ∃ L : List ((ℝ → ℝ) × List (Fin 2)),
      L.length ≤ 3 ^ n ∧
      (∀ p ∈ L, ContDiffOn ℝ ∞ p.1 I ∧ p.2.length ≤ n ∧
        ∀ i ≤ N - n, |iteratedDerivWithin i p.1 I t| ≤ (2 ^ N * (1 + Xb)) ^ n * B0) ∧
      ∀ y : R2, ∀ τ ∈ I, iteratedDerivWithin n (fun σ ↦ a σ * G (y - c σ)) I τ =
        (L.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
          p.1 τ * iteratedPartialDeriv p.2 G (y - c τ))).sum := by
  intro n
  induction n with
  | zero =>
      intro _
      refine ⟨[(a, [])], by simp, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        refine ⟨ha, by simp, fun i hi ↦ ?_⟩
        simpa using haB i (by omega)
      · intro y τ _
        simp [iteratedPartialDeriv_word]
  | succ n ih =>
      intro hn
      obtain ⟨L, hLlen, hLp, hLid⟩ := ih (by omega)
      have hfac1 : (1 : ℝ) ≤ 2 ^ N * (1 + Xb) := by
        have : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
        nlinarith
      set Bn : ℝ := (2 ^ N * (1 + Xb)) ^ n * B0 with hBn
      have hBn0 : 0 ≤ Bn := by positivity
      have hBnle : Bn ≤ (2 ^ N * (1 + Xb)) ^ (n + 1) * B0 := by
        rw [hBn, pow_succ]
        have :=
          mul_le_mul_of_nonneg_left hfac1 (by positivity : (0 : ℝ) ≤ (2 ^ N * (1 + Xb)) ^ n * B0)
        linarith
      refine ⟨L.flatMap (fun p : (ℝ → ℝ) × List (Fin 2) ↦
          [(derivWithin p.1 I, p.2),
           (fun σ ↦ -(p.1 σ * derivWithin (fun s ↦ c s 0) I σ), (0 : Fin 2) :: p.2),
           (fun σ ↦ -(p.1 σ * derivWithin (fun s ↦ c s 1) I σ), (1 : Fin 2) :: p.2)]), ?_, ?_, ?_⟩
      · rw [steer_timeRows_s_rd_1_aux_len3 _ (fun _ ↦ rfl), pow_succ]; linarith
      · intro q hq
        have hsm := steer_timeRows_s_rd_1_aux_step_smooth hI hc L (fun p hp ↦ (hLp p hp).1) q hq
        rw [List.mem_flatMap] at hq
        obtain ⟨p, hp, hq⟩ := hq
        obtain ⟨hps, hpw, hpB⟩ := hLp p hp
        have hcm : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun σ ↦
            derivWithin (fun s ↦ c s m) I σ) I := fun m ↦
          ((contDiffOn_euclidean.1 hc) m).derivWithin hI (by norm_cast)
        have hprod : ∀ m : Fin 2, ∀ i ≤ N - (n + 1),
            |iteratedDerivWithin i (fun σ ↦ -(p.1 σ * derivWithin (fun s ↦ c s m) I σ)) I t| ≤
              (2 ^ N * (1 + Xb)) ^ (n + 1) * B0 := by
          intro m i hi
          rw [iteratedDerivWithin_fun_neg, abs_neg,
            show (fun σ ↦ p.1 σ * derivWithin (fun s ↦ c s m) I σ) =
              p.1 * (fun σ ↦ derivWithin (fun s ↦ c s m) I σ) from rfl,
            iteratedDerivWithin_mul ht hI ((hps t ht).of_le (by exact_mod_cast le_top))
              (((hcm m) t ht).of_le (by exact_mod_cast le_top))]
          have hterm : ∀ r ∈ Finset.range (i + 1),
              |(i.choose r : ℝ) * iteratedDerivWithin r p.1 I t *
                iteratedDerivWithin (i - r) (fun σ ↦ derivWithin (fun s ↦ c s m) I σ) I t| ≤
                  (i.choose r : ℝ) * (Bn * Xb) := by
            intro r hr
            have hr' : r ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
            rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 := hpB r (by omega)
            have h2 : |iteratedDerivWithin (i - r) (fun σ ↦ derivWithin (fun s ↦ c s m) I σ) I t| ≤
                Xb := by
              rw [← iteratedDerivWithin_succ']
              exact hcB (i - r + 1) (by omega) (by omega) m
            exact mul_le_mul h1 h2 (abs_nonneg _) hBn0
          calc |∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) * iteratedDerivWithin r p.1 I t *
                  iteratedDerivWithin (i - r) (fun σ ↦ derivWithin (fun s ↦ c s m) I σ) I t|
              ≤ ∑ r ∈ Finset.range (i + 1), |(i.choose r : ℝ) * iteratedDerivWithin r p.1 I t *
                  iteratedDerivWithin (i - r) (fun σ ↦ derivWithin (fun s ↦ c s m) I σ) I t| :=
                    Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) * (Bn * Xb) := Finset.sum_le_sum hterm
            _ = 2 ^ i * (Bn * Xb) := by
                rw [← Finset.sum_mul]
                congr 1
                have := Nat.sum_range_choose i
                exact_mod_cast this
            _ ≤ 2 ^ N * (Bn * (1 + Xb)) := by
                refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) ?_ (by positivity)
                    (by positivity)
                nlinarith
            _ = (2 ^ N * (1 + Xb)) ^ (n + 1) * B0 := by rw [hBn]; ring
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · refine ⟨hsm.1, by simp; omega, fun i hi ↦ ?_⟩
          rw [← iteratedDerivWithin_succ']
          exact (hpB (i + 1) (by omega)).trans hBnle
        · exact ⟨hsm.1, by simp; omega, hprod 0⟩
        · exact ⟨hsm.1, by simp; omega, hprod 1⟩
      · intro y τ hτ
        rw [iteratedDerivWithin_succ]
        have heq : Set.EqOn (iteratedDerivWithin n (fun σ ↦ a σ * G (y - c σ)) I)
            (fun σ ↦
              (L.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
                p.1 σ * iteratedPartialDeriv p.2 G (y - c σ))).sum) I :=
          fun σ hσ ↦ hLid y σ hσ
        rw [derivWithin_congr heq (heq hτ)]
        exact (steer_timeRows_s_rd_1_aux_step hI hc hG y hτ L (fun p hp ↦ (hLp p hp).1)).derivWithin
            (hI τ hτ)

/-- A finite sum of terms `p.1 t ∂^{p.2} G(y - c t)` is smooth in `y`. -/
private theorem steer_timeRows_s_rd_1_aux_sum_smooth {G : R2 → ℝ} (hG : ContDiff ℝ ∞ G)
    (t : ℝ) (c : ℝ → R2) :
    ∀ L : List ((ℝ → ℝ) × List (Fin 2)),
      ContDiff ℝ ∞ (fun y ↦
        (L.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦ p.1 t * iteratedPartialDeriv p.2 G (y - c t))).sum)
  | [] => by simpa using contDiff_const
  | p :: L => by
      have h1 : ContDiff ℝ ∞ (fun y ↦ p.1 t * iteratedPartialDeriv p.2 G (y - c t)) :=
        contDiff_const.mul ((contDiff_top_iteratedPartialDeriv hG p.2).comp
          (contDiff_id.sub contDiff_const))
      simpa [List.map_cons, List.sum_cons] using h1.add
          (steer_timeRows_s_rd_1_aux_sum_smooth hG t c L)

/-- Spatial derivatives of such a sum fall on `G`, prepending the word `v` to each term. -/
private theorem steer_timeRows_s_rd_1_aux_sum_iter {G : R2 → ℝ} (hG : ContDiff ℝ ∞ G)
    (t : ℝ) (c : ℝ → R2)
    (v : List (Fin 2)) :
    ∀ L : List ((ℝ → ℝ) × List (Fin 2)), ∀ x : R2,
      iteratedPartialDeriv v (fun y ↦
        (L.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
          p.1 t * iteratedPartialDeriv p.2 G (y - c t))).sum) x =
        (L.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
          p.1 t * iteratedPartialDeriv (v ++ p.2) G (x - c t))).sum
  | [], x => by
      simp only [List.map_nil, List.sum_nil]
      rw [Analysis.iterPartial_zero]
  | p :: L, x => by
      have h1 : ContDiff ℝ ∞ (fun y ↦ p.1 t * iteratedPartialDeriv p.2 G (y - c t)) :=
        contDiff_const.mul ((contDiff_top_iteratedPartialDeriv hG p.2).comp
          (contDiff_id.sub contDiff_const))
      have h2 := steer_timeRows_s_rd_1_aux_sum_smooth hG t c L
      have hfun :
          (fun y ↦
            ((p :: L).map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
              p.1 t * iteratedPartialDeriv p.2 G (y - c t))).sum)
          = fun y ↦ (fun y ↦ p.1 t * iteratedPartialDeriv p.2 G (y - c t)) y
              + (fun y ↦
                (L.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
                  p.1 t * iteratedPartialDeriv p.2 G (y - c t))).sum) y := by
        rfl
      rw [hfun, Analysis.iterPartial_add (h1.of_le (by exact_mod_cast le_top))
          (h2.of_le (by exact_mod_cast le_top)) v le_rfl]
      simp only [List.map_cons, List.sum_cons]
      rw [steer_timeRows_s_rd_1_aux_sum_iter hG t c v L x, Analysis.iterPartial_const_mul]
      congr 1
      simp only
      rw [(cnorm_comp_sub_const 0 (iteratedPartialDeriv p.2 G) (c t)).1 v,
        Analysis.iterPartial_append]

/-- The `C^k` norm of a sum of `L.length` terms with words of length at most `n` and coefficients at
most `Bmax` is at most `L.length Bmax ‖G‖_{C^{k + n}}`. -/
private theorem steer_timeRows_s_rd_1_aux_sum_bound {G : R2 → ℝ} (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) (k n : ℕ) (t : ℝ) (c : ℝ → R2)
    {Bmax : ℝ} (hBmax : 0 ≤ Bmax) (L : List ((ℝ → ℝ) × List (Fin 2)))
    (hL : ∀ p ∈ L, p.2.length ≤ n ∧ |p.1 t| ≤ Bmax) :
    Analysis.cnorm k (fun y ↦
      (L.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦ p.1 t * iteratedPartialDeriv p.2 G (y - c t))).sum) ≤
      ENNReal.ofReal (L.length * Bmax * Analysis.cn (k + n) G) := by
  have hGfin : Analysis.cnorm (k + n) G ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hG.of_le (by exact_mod_cast le_top)) hGc).ne
  refine Analysis.cnorm_le_of_forall_le fun v hv x ↦ ?_
  rw [steer_timeRows_s_rd_1_aux_sum_iter hG t c v L x]
  have hterm : ∀ p ∈ L, |p.1 t * iteratedPartialDeriv (v ++ p.2) G (x - c t)| ≤
      Bmax * Analysis.cn (k + n) G := by
    intro p hp
    obtain ⟨hw, hb⟩ := hL p hp
    rw [abs_mul]
    refine mul_le_mul hb (Analysis.abs_iterPartial_le_cn hGfin _ (by simp; omega) _)
        (abs_nonneg _) hBmax
  have : ∀ L' : List ((ℝ → ℝ) × List (Fin 2)),
      (∀ p ∈ L', |p.1 t * iteratedPartialDeriv (v ++ p.2) G (x - c t)| ≤
        Bmax * Analysis.cn (k + n) G) →
      |(L'.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
          p.1 t * iteratedPartialDeriv (v ++ p.2) G (x - c t))).sum| ≤
        L'.length * Bmax * Analysis.cn (k + n) G := by
    intro L'
    induction L' with
    | nil => intro _; simp
    | cons p L' ih =>
        intro h
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
        have hp := h p (by simp)
        have hL' := ih (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))
        calc |p.1 t * iteratedPartialDeriv (v ++ p.2) G (x - c t) +
                (L'.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
                  p.1 t * iteratedPartialDeriv (v ++ p.2) G (x - c t))).sum|
            ≤ Bmax * Analysis.cn (k + n) G + L'.length * Bmax * Analysis.cn (k + n) G :=
              (abs_add_le _ _).trans (add_le_add hp hL')
          _ = (L'.length + 1) * Bmax * Analysis.cn (k + n) G := by ring
  exact this L hterm

/-- Leibniz bound `‖B S‖_{C^k} ≤ 2 ^ k ‖B‖_{C^k} b` for a smooth compactly supported `B` and
`‖S‖_{C^k} ≤ b`. -/
theorem steer_timeRows_s_rd_1_aux_mul_bound (k : ℕ) {B S : R2 → ℝ} (hB : ContDiff ℝ ∞ B)
    (hBc : HasCompactSupport B)
    (hS : ContDiff ℝ ∞ S) {b : ℝ} (hb : 0 ≤ b) (hSb : Analysis.cnorm k S ≤ ENNReal.ofReal b) :
    Analysis.cnorm k (fun y ↦ B y * S y) ≤ ENNReal.ofReal (2 ^ k * Analysis.cn k B * b) := by
  have hBfin : Analysis.cnorm k B ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hB.of_le (by exact_mod_cast le_top)) hBc).ne
  have hSfin : Analysis.cnorm k S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSb
  have hPfin : Analysis.cnorm k (fun y ↦ B y * S y) ≠ ⊤ :=
    (Analysis.cnorm_lt_top ((hB.mul hS).of_le (by exact_mod_cast le_top)) hBc.mul_right).ne
  have h1 := Analysis.cn_mul_le (hB.of_le (by exact_mod_cast le_top))
      (hS.of_le (by exact_mod_cast le_top)) hBfin hSfin
  have hS' : Analysis.cn k S ≤ b := (Analysis.cnorm_le_ofReal_iff hSfin hb).1 hSb
  have h0 : 0 ≤ 2 ^ k * Analysis.cn k B := by have := Analysis.cn_nonneg k B; positivity
  exact (Analysis.cnorm_le_ofReal_iff hPfin (by positivity)).2
      (h1.trans (mul_le_mul_of_nonneg_left hS' h0))

/-- Near a point of `[0, T)` the sets `[0, T)` and `[0, ∞)` agree. -/
theorem steer_timeRows_s_rd_1_aux_Ico_Ici {T t : ℝ} (ht : t ∈ Ico 0 T) :
    (Ico 0 T : Set ℝ) =ᶠ[𝓝 t] Ici 0 := by
  have hT : Iio T ∈ 𝓝 t := Iio_mem_nhds ht.2
  refine Filter.eventuallyEqSet_iff.2 (Filter.mem_of_superset hT fun y hy ↦ ?_)
  simp only [mem_Iio] at hy
  simp only [mem_Ico, mem_Ici, mem_ofPred_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy⟩⟩

/-- Every iterated derivative within `I` of a smooth curve is smooth on `I`. -/
private theorem steer_timeRows_s_rd_1_aux_ismooth {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {c : ℝ → R2}
    (hc : ContDiffOn ℝ ∞ c I) :
    ∀ n : ℕ, ContDiffOn ℝ ∞ (iteratedDerivWithin n c I) I
  | 0 => by simpa using hc
  | n + 1 => by
      have h := (steer_timeRows_s_rd_1_aux_ismooth hI hc n).derivWithin hI (m := ∞) (by norm_cast)
      rw [iteratedDerivWithin_succ]; exact h

/-- Iterated derivatives of a curve in the plane are taken componentwise. -/
theorem steer_timeRows_s_rd_1_aux_icomp {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {c : ℝ → R2}
    (hc : ContDiffOn ℝ ∞ c I) (m : Fin 2) :
    ∀ n : ℕ, ∀ τ ∈ I, iteratedDerivWithin n (fun σ ↦ c σ m) I τ = (iteratedDerivWithin n c I τ) m
  | 0, τ, _ => by simp
  | n + 1, τ, hτ => by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
      have heq : Set.EqOn (iteratedDerivWithin n (fun σ ↦ c σ m) I) (fun σ ↦
          (iteratedDerivWithin n c I σ) m) I :=
        fun σ hσ ↦ steer_timeRows_s_rd_1_aux_icomp hI hc m n σ hσ
      rw [derivWithin_congr heq (heq hτ)]
      have hd : DifferentiableWithinAt ℝ (iteratedDerivWithin n c I) I τ :=
        ((steer_timeRows_s_rd_1_aux_ismooth hI hc n) τ hτ).differentiableWithinAt (by simp)
      exact (steer_timeRows_s_rd_1_aux_dcomp hd (hI τ hτ) m).symm

/-- Time row of a product `B(y) ∂_t^{j'} (a(τ) G(y - c τ))`: smooth, compactly supported, with `C^k`
norm at most `2 ^ k ‖B‖_{C^k} 3 ^ {j'} (2 ^ {j'} (1 + Xb)) ^ {j'} B0 ‖G‖_{C^{k + j'}}`. -/
theorem steer_timeRows_s_rd_1_aux_rowBG {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {c : ℝ → R2}
    (hc : ContDiffOn ℝ ∞ c I)
    {G : R2 → ℝ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) {B : R2 → ℝ}
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a I) {t : ℝ} (ht : t ∈ I) (j' k : ℕ) {B0 Xb : ℝ}
    (hB0 : 0 ≤ B0) (hXb : 0 ≤ Xb)
    (haB : ∀ i ≤ j', |iteratedDerivWithin i a I t| ≤ B0)
    (hcB : ∀ i, 1 ≤ i → i ≤ j' → ∀ m : Fin 2, |iteratedDerivWithin i (fun s ↦ c s m) I t| ≤ Xb) :
    ContDiff ℝ ∞ (fun y ↦ B y * iteratedDerivWithin j' (fun τ ↦ a τ * G (y - c τ)) I t) ∧
    HasCompactSupport (fun y ↦ B y * iteratedDerivWithin j' (fun τ ↦ a τ * G (y - c τ)) I t) ∧
    Analysis.cnorm k (fun y ↦ B y * iteratedDerivWithin j' (fun τ ↦ a τ * G (y - c τ)) I t) ≤
      ENNReal.ofReal (2 ^ k * Analysis.cn k B *
        (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * B0) * Analysis.cn (k + j') G)) := by
  obtain ⟨L, hLlen, hLp, hLid⟩ :=
    steer_timeRows_s_rd_1_aux_iter hI hc hG ha ht j' hB0 hXb haB hcB j' le_rfl
  set Bmax : ℝ := (2 ^ j' * (1 + Xb)) ^ j' * B0
  have hBmax0 : 0 ≤ Bmax := by positivity
  have hLb : ∀ p ∈ L, p.2.length ≤ j' ∧ |p.1 t| ≤ Bmax := fun p hp ↦
    ⟨(hLp p hp).2.1, by simpa using (hLp p hp).2.2 0 (Nat.zero_le _)⟩
  have hfun : (fun y ↦ B y * iteratedDerivWithin j' (fun τ ↦ a τ * G (y - c τ)) I t) =
      fun y ↦
        B y * (L.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
          p.1 t * iteratedPartialDeriv p.2 G (y - c t))).sum := by
    cas
  rw [hfun]
  have hSs := steer_timeRows_s_rd_1_aux_sum_smooth hG t c L
  have hS := steer_timeRows_s_rd_1_aux_sum_bound hG hGc k j' t c hBmax0 L hLb
  have hSn : 0 ≤ (L.length : ℝ) * Bmax * Analysis.cn (k + j') G :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBmax0) (Analysis.cn_nonneg _ _)
  refine ⟨hB.mul hSs, hBc.mul_right, (steer_timeRows_s_rd_1_aux_mul_bound k hB hBc hSs hSn hS).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
  have h1 : (L.length : ℝ) ≤ 3 ^ j' := by exact_mod_cast hLlen
  have h2 : (L.length : ℝ) * Bmax * Analysis.cn (k + j') G ≤
      3 ^ j' * Bmax * Analysis.cn (k + j') G :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hBmax0) (Analysis.cn_nonneg _ _)
  have h3 : 0 ≤ 2 ^ k * Analysis.cn k B := by have := Analysis.cn_nonneg k B; positivity
  exact mul_le_mul_of_nonneg_left h2 h3

/-- Time rows of the steering velocity: every time derivative of order `j' ≤ j` of a component of
`vSt` has `C^k` norm at most `C Ψb (1 + Xb) ^ {j'}`. -/
theorem steer_timeRows_s_rd_1_aux_v (g : RingGeom) (η : ℝ → ℝ)
    (hη : SteerCutoff η) (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (ψ : ℝ → ℝ) (xc : ℝ → R2) (Ψb Xb : ℝ),
      SteerTimeDataKin g ψ xc T j Ψb Xb →
      ∀ j' ≤ j, ∀ t ∈ Ico 0 T, ∀ i : Fin 2,
        Analysis.cnorm k (fun y ↦ iteratedDerivWithin j' (fun τ ↦ (vSt g η xc ψ τ y) i) (Ici 0) t) ≤
          ENNReal.ofReal (C * Ψb * (1 + Xb) ^ j') := by
  obtain ⟨Hs, Hc, Hz0⟩ := steerH_contDiff_compact η hη g.R₀ g.R₀_pos
  obtain ⟨hpd, hq⟩ := pd_perpGrad_contDiff_compact (ReducedSystem.steerH η g.R₀) Hs Hc g.R₀ Hz0
  have Hz : ∀ (j : Fin 2) (x : R2), g.R₀ < ‖x‖ → pd j (ReducedSystem.steerH η g.R₀) x = 0 :=
    fun j x hx ↦ (hpd j).2.2 x hx
  obtain ⟨Φ, hΦs, hΦc, hΦ⟩ := exists_smooth_inv_rad g
  have hQs : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ perpGrad (ReducedSystem.steerH η g.R₀) x i) :=
    fun i ↦ (hq i).1
  have hQc : ∀ i : Fin 2, HasCompactSupport (fun x ↦ perpGrad (ReducedSystem.steerH η g.R₀) x i) :=
    fun i ↦ (hq i).2.1
  have hG2s : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x : R2 ↦
      x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).mul (hQs i)
  have hG2c : ∀ i : Fin 2, HasCompactSupport (fun x : R2 ↦
      x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i) := fun i ↦
    (hQc i).mul_left
  have hrads : ContDiff ℝ ∞ (fun y : R2 ↦ g.rad y) := by
    change ContDiff ℝ ∞ (fun y : R2 ↦ g.r₀ + y 1); fun_prop
  have hB1s : ContDiff ℝ ∞ (fun y : R2 ↦ Φ y * g.rad y) := hΦs.mul hrads
  have hB1c : HasCompactSupport (fun y : R2 ↦ Φ y * g.rad y) := hΦc.mul_right
  set AG : ℝ := ∑ i : Fin 2,
      (Analysis.cn (k + j) (fun x ↦ perpGrad (ReducedSystem.steerH η g.R₀) x i) +
    Analysis.cn (k + j) (fun x : R2 ↦ x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i)) with hAG
  have hAG0 : 0 ≤ AG := Finset.sum_nonneg fun i _ ↦
      add_nonneg (Analysis.cn_nonneg _ _) (Analysis.cn_nonneg _ _)
  set CB : ℝ := 2 ^ k * Analysis.cn k (fun y : R2 ↦ Φ y * g.rad y) +
      2 ^ k * Analysis.cn k Φ with hCB
  have hCB0 : 0 ≤ CB := by
    have := Analysis.cn_nonneg k (fun y : R2 ↦ Φ y * g.rad y); have :=
      Analysis.cn_nonneg k Φ; positivity
  refine ⟨CB * 3 ^ j * 2 ^ (j * j) * AG, by positivity, ?_⟩
  intro T ψ xc Ψb Xb hD j' hj' t ht i
  have hΨ0 := hD.Ψb_nonneg
  have hX0 := hD.Xb_nonneg
  have hI : UniqueDiffOn ℝ (Ico (0 : ℝ) T) := uniqueDiffOn_Ico 0 T
  have htI : t ∈ Ico (0 : ℝ) T := ht
  have hxcI : ContDiffOn ℝ ∞ xc (Ico 0 T) := hD.xc_smooth
  set a : ℝ → ℝ := derivWithin ψ (Ici 0) with hadef
  have haI : ContDiffOn ℝ ∞ a (Ico 0 T) :=
    (hD.psi_smooth.derivWithin (uniqueDiffOn_Ico 0 T) (by norm_cast)).congr
      (fun τ hτ ↦ by
        rw [hadef]; exact derivWithin_congr_set (steer_timeRows_s_rd_1_aux_Ico_Ici hτ).symm)
  have hset : ∀ τ ∈ Ico (0 : ℝ) T, (Ico 0 T : Set ℝ) =ᶠ[𝓝 τ] Ici 0 :=
    fun τ hτ ↦ steer_timeRows_s_rd_1_aux_Ico_Ici hτ
  have haB : ∀ r ≤ j', |iteratedDerivWithin r a (Ico 0 T) t| ≤ Ψb := by
    intro r hr
    rw [iteratedDerivWithin_congr_set (f := a) (hset t htI) r, hadef, ← iteratedDerivWithin_succ']
    exact hD.psi_bound t ht (r + 1) (by omega) (by omega)
  have hcB : ∀ s, 1 ≤ s → s ≤ j' →
      ∀ m : Fin 2, |iteratedDerivWithin s (fun σ ↦ xc σ m) (Ico 0 T) t| ≤ Xb := by
    intro s hs1 hs2 m
    rw [steer_timeRows_s_rd_1_aux_icomp hI hxcI m s t htI,
        iteratedDerivWithin_congr_set (f := xc) (hset t htI) s]
    have h1 : |(iteratedDerivWithin s xc (Ici 0) t) m| ≤ ‖iteratedDerivWithin s xc (Ici 0) t‖ := by
      have := PiLp.norm_apply_le (iteratedDerivWithin s xc (Ici 0) t) m;
          rwa [Real.norm_eq_abs] at this
    exact h1.trans (hD.xc_bound t ht s hs1 (by omega))
  obtain ⟨L₁, hL₁len, hL₁p, hL₁id⟩ :=
    steer_timeRows_s_rd_1_aux_iter hI hxcI (hQs i) haI htI j' hΨ0 hX0 haB hcB j' le_rfl
  obtain ⟨L₂, hL₂len, hL₂p, hL₂id⟩ :=
    steer_timeRows_s_rd_1_aux_iter hI hxcI (hG2s i) haI htI j' hΨ0 hX0 haB hcB j' le_rfl
  set Bmax : ℝ := (2 ^ j' * (1 + Xb)) ^ j' * Ψb with hBmax
  have hBmax0 : 0 ≤ Bmax := by positivity
  have hL₁b : ∀ p ∈ L₁, p.2.length ≤ j' ∧ |p.1 t| ≤ Bmax := fun p hp ↦
    ⟨(hL₁p p hp).2.1, by simpa using (hL₁p p hp).2.2 0 (Nat.zero_le _)⟩
  have hL₂b : ∀ p ∈ L₂, p.2.length ≤ j' ∧ |p.1 t| ≤ Bmax := fun p hp ↦
    ⟨(hL₂p p hp).2.1, by simpa using (hL₂p p hp).2.2 0 (Nat.zero_le _)⟩
  have hS₁ := steer_timeRows_s_rd_1_aux_sum_bound (hQs i) (hQc i) k j' t xc hBmax0 L₁ hL₁b
  have hS₂ := steer_timeRows_s_rd_1_aux_sum_bound (hG2s i) (hG2c i) k j' t xc hBmax0 L₂ hL₂b
  have hS₁s := steer_timeRows_s_rd_1_aux_sum_smooth (hQs i) t xc L₁
  have hS₂s := steer_timeRows_s_rd_1_aux_sum_smooth (hG2s i) t xc L₂
  have hEq : ∀ y : R2, Set.EqOn (fun τ ↦ (vSt g η xc ψ τ y) i)
      (fun τ ↦ (Φ y * g.rad y) * (a τ * perpGrad (ReducedSystem.steerH η g.R₀) (y - xc τ) i)
        - Φ y * (a τ * ((y - xc τ) 1 * perpGrad (ReducedSystem.steerH η g.R₀) (y - xc τ) i)))
          (Ico 0 T) := by
    intro y τ hτ
    have hxτ : ‖xc τ‖ ≤ g.r₀ / 2 := hD.xc_near τ hτ
    have hv := vSt_eq_smul_perpGrad g η Hs Hz Φ hΦ xc ψ τ hxτ y
    have hψ' : deriv ψ τ = a τ := by rw [hadef]; exact hD.psi_deriv τ hτ
    change (vSt g η xc ψ τ y) i = _
    rw [hv, PiLp.smul_apply, smul_eq_mul, hψ']
    simp only [RingGeom.rc, RingGeom.rad, Ring3D.rr, PiLp.sub_apply]
    ring
  have hfun : (fun y ↦ iteratedDerivWithin j' (fun τ ↦ (vSt g η xc ψ τ y) i) (Ici 0) t) = fun y ↦
      (Φ y * g.rad y) * (L₁.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
        p.1 t * iteratedPartialDeriv p.2 (fun x ↦ perpGrad (ReducedSystem.steerH η g.R₀) x i)
          (y - xc t))).sum
      + (-1) *
        (Φ y * (L₂.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
          p.1 t * iteratedPartialDeriv p.2 (fun x : R2 ↦
            x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i) (y - xc t))).sum) := by
    funext y
    rw [← iteratedDerivWithin_congr_set (hset t htI) j',
        iteratedDerivWithin_congr (hEq y) htI]
    have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by
      exact_mod_cast le_top
    have hc1 : ContDiffWithinAt ℝ j' (fun τ ↦
        a τ * perpGrad (ReducedSystem.steerH η g.R₀) (y - xc τ) i) (Ico 0 T) t :=
      ((haI.mul (((hQs i).comp_contDiffOn (contDiffOn_const.sub hxcI)))) t htI).of_le (hle j')
    have hc2 : ContDiffWithinAt ℝ j' (fun τ ↦
        a τ * ((y - xc τ) 1 * perpGrad (ReducedSystem.steerH η g.R₀) (y - xc τ) i)) (Ico 0 T) t :=
      ((haI.mul (((hG2s i).comp_contDiffOn (contDiffOn_const.sub hxcI)))) t htI).of_le (hle j')
    rw [show (fun τ ↦ Φ y * g.rad y * (a τ * perpGrad (ReducedSystem.steerH η g.R₀) (y - xc τ) i) -
          Φ y * (a τ * ((y - xc τ) 1 * perpGrad (ReducedSystem.steerH η g.R₀) (y - xc τ) i)))
        = (fun τ ↦ Φ y * g.rad y * (a τ * perpGrad (ReducedSystem.steerH η g.R₀) (y - xc τ) i)) -
          (fun τ ↦
            Φ y *
              (a τ * ((y - xc τ) 1 * perpGrad
                (ReducedSystem.steerH η g.R₀) (y - xc τ) i))) from rfl,
      iteratedDerivWithin_sub htI hI (contDiffWithinAt_const.mul hc1)
        (contDiffWithinAt_const.mul hc2),
      iteratedDerivWithin_const_mul htI hI _ hc1, iteratedDerivWithin_const_mul htI hI _ hc2,
      hL₁id y t htI, hL₂id y t htI]
    ring
  rw [hfun]
  have hSn₁ : 0 ≤ (L₁.length : ℝ) * Bmax * Analysis.cn (k + j') (fun x ↦
      perpGrad (ReducedSystem.steerH η g.R₀) x i) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBmax0) (Analysis.cn_nonneg _ _)
  have hSn₂ : 0 ≤ (L₂.length : ℝ) * Bmax * Analysis.cn (k + j')
      (fun x : R2 ↦ x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBmax0) (Analysis.cn_nonneg _ _)
  have hP₁ := steer_timeRows_s_rd_1_aux_mul_bound k hB1s hB1c hS₁s hSn₁ hS₁
  have hP₂ := steer_timeRows_s_rd_1_aux_mul_bound k hΦs hΦc hS₂s hSn₂ hS₂
  have hP₁s : ContDiff ℝ ∞ (fun y ↦ (Φ y * g.rad y) * (L₁.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
      p.1 t * iteratedPartialDeriv p.2 (fun x ↦ perpGrad (ReducedSystem.steerH η g.R₀) x i)
        (y - xc t))).sum) := hB1s.mul hS₁s
  have hP₂s : ContDiff ℝ ∞ (fun y ↦ Φ y * (L₂.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
      p.1 t * iteratedPartialDeriv p.2 (fun x : R2 ↦
        x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i)
        (y - xc t))).sum) := hΦs.mul hS₂s
  have hP₁fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hP₁
  have hP₂fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hP₂
  have hneg : ContDiff ℝ ∞ (fun y ↦ (-1 : ℝ) * (Φ y * (L₂.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
      p.1 t * iteratedPartialDeriv p.2 (fun x : R2 ↦
        x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i)
        (y - xc t))).sum)) :=
    contDiff_const.mul hP₂s
  have hnegfin : Analysis.cnorm k (fun y ↦
      (-1 : ℝ) * (Φ y * (L₂.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
      p.1 t * iteratedPartialDeriv p.2 (fun x : R2 ↦
        x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i)
        (y - xc t))).sum)) ≠ ⊤ := by
    rw [show (fun y ↦ (-1 : ℝ) * (Φ y * (L₂.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
      p.1 t * iteratedPartialDeriv p.2 (fun x : R2 ↦
        x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i)
        (y - xc t))).sum)) =
      fun y ↦ Φ y * ((-1 : ℝ) * (L₂.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
      p.1 t * iteratedPartialDeriv p.2 (fun x : R2 ↦
        x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i)
        (y - xc t))).sum) by funext y; ring]
    exact (Analysis.cnorm_lt_top
        ((hΦs.mul (contDiff_const.mul hS₂s)).of_le (by exact_mod_cast le_top))
        hΦc.mul_right).ne
  have hsum := Analysis.cn_add_le (hP₁s.of_le (by exact_mod_cast le_top))
      (hneg.of_le (by exact_mod_cast le_top)) hP₁fin hnegfin
  have hfinal : Analysis.cnorm k (fun y ↦
      (Φ y * g.rad y) * (L₁.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
      p.1 t * iteratedPartialDeriv p.2 (fun x ↦ perpGrad (ReducedSystem.steerH η g.R₀) x i)
        (y - xc t))).sum
      + (-1) * (Φ y * (L₂.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
      p.1 t * iteratedPartialDeriv p.2 (fun x : R2 ↦
        x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i)
        (y - xc t))).sum)) ≠ ⊤ :=
    (Analysis.cnorm_lt_top ((hP₁s.add hneg).of_le (by exact_mod_cast le_top))
      ((hB1c.mul_right).add (hΦc.mul_right).mul_left)).ne
  refine (Analysis.cnorm_le_ofReal_iff hfinal (by
    have :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCB0 (by positivity : (0 : ℝ) ≤ 3 ^ j))
          (by positivity : (0 : ℝ) ≤ 2 ^ (j * j))) hAG0)
          (mul_nonneg hΨ0 (by positivity : (0 : ℝ) ≤ (1 + Xb) ^ j'))
    linarith [this])).2 (hsum.trans ?_)
  have hB1n := Analysis.cn_nonneg k (fun y : R2 ↦ Φ y * g.rad y)
  have hΦn := Analysis.cn_nonneg k Φ
  have h1 := (Analysis.cnorm_le_ofReal_iff hP₁fin (mul_nonneg (by positivity) hSn₁)).1 hP₁
  have h2' := (Analysis.cnorm_le_ofReal_iff hP₂fin (mul_nonneg (by positivity) hSn₂)).1 hP₂
  have h2 : Analysis.cn k (fun y ↦ (-1 : ℝ) * (Φ y * (L₂.map (fun p : (ℝ → ℝ) × List (Fin 2) ↦
      p.1 t * iteratedPartialDeriv p.2 (fun x : R2 ↦
        x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i)
        (y - xc t))).sum))
      ≤ 2 ^ k * Analysis.cn k Φ * (L₂.length * Bmax * Analysis.cn (k + j')
        (fun x : R2 ↦ x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i)) := by
    rw [Analysis.cn_smul]; simpa using h2'
  refine (add_le_add h1 h2).trans ?_
  have hQfin : Analysis.cnorm (k + j) (fun x ↦ perpGrad (ReducedSystem.steerH η g.R₀) x i) ≠ ⊤ :=
    (Analysis.cnorm_lt_top ((hQs i).of_le (by exact_mod_cast le_top)) (hQc i)).ne
  have hG2fin : Analysis.cnorm (k + j)
      (fun x : R2 ↦ x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i) ≠ ⊤ :=
    (Analysis.cnorm_lt_top ((hG2s i).of_le (by exact_mod_cast le_top)) (hG2c i)).ne
  have hm1 : Analysis.cn (k + j') (fun x ↦ perpGrad (ReducedSystem.steerH η g.R₀) x i) ≤ AG := by
    refine (Analysis.cn_mono (by omega) hQfin).trans ?_
    rw [hAG, Fin.sum_univ_two]
    have := Analysis.cn_nonneg (k + j)
        (fun x : R2 ↦ x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x 0)
    have := Analysis.cn_nonneg (k + j)
        (fun x : R2 ↦ x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x 1)
    have := Analysis.cn_nonneg (k + j) (fun x ↦ perpGrad (ReducedSystem.steerH η g.R₀) x 0)
    have := Analysis.cn_nonneg (k + j) (fun x ↦ perpGrad (ReducedSystem.steerH η g.R₀) x 1)
    fin_cases i <;> simp <;> linarith
  have hm2 : Analysis.cn (k + j') (fun x : R2 ↦ x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i) ≤
      AG := by
    refine (Analysis.cn_mono (by omega) hG2fin).trans ?_
    rw [hAG, Fin.sum_univ_two]
    have := Analysis.cn_nonneg (k + j)
        (fun x : R2 ↦ x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x 0)
    have := Analysis.cn_nonneg (k + j)
        (fun x : R2 ↦ x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x 1)
    have := Analysis.cn_nonneg (k + j) (fun x ↦ perpGrad (ReducedSystem.steerH η g.R₀) x 0)
    have := Analysis.cn_nonneg (k + j) (fun x ↦ perpGrad (ReducedSystem.steerH η g.R₀) x 1)
    fin_cases i <;> simp <;> linarith
  have hlen : ∀ L : List ((ℝ → ℝ) × List (Fin 2)), L.length ≤ 3 ^ j' →
      (L.length : ℝ) ≤ 3 ^ j := fun L hL ↦ by
    have : (L.length : ℝ) ≤ (3 : ℝ) ^ j' := by exact_mod_cast hL
    exact this.trans (pow_le_pow_right₀ (by norm_num) hj')
  have hBm : Bmax ≤ 2 ^ (j * j) * Ψb * (1 + Xb) ^ j' := by
    rw [hBmax, mul_pow, ← pow_mul]
    have : (2 : ℝ) ^ (j' * j') ≤ 2 ^ (j * j) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hj' hj')
    have h0 : 0 ≤ (1 + Xb) ^ j' := by positivity
    nlinarith [mul_nonneg hΨ0 h0]
  calc 2 ^ k * Analysis.cn k (fun y : R2 ↦ Φ y * g.rad y) *
        (L₁.length * Bmax * Analysis.cn (k + j') (fun x ↦
          perpGrad (ReducedSystem.steerH η g.R₀) x i))
      + 2 ^ k * Analysis.cn k Φ * (L₂.length * Bmax * Analysis.cn (k + j')
        (fun x : R2 ↦ x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i))
      ≤ 2 ^ k * Analysis.cn k (fun y : R2 ↦ Φ y * g.rad y) *
        (3 ^ j * (2 ^ (j * j) * Ψb * (1 + Xb) ^ j') * AG)
        + 2 ^ k * Analysis.cn k Φ * (3 ^ j * (2 ^ (j * j) * Ψb * (1 + Xb) ^ j') * AG) := by
        have hR0 : (0 : ℝ) ≤ 3 ^ j * (2 ^ (j * j) * Ψb * (1 + Xb) ^ j') := by positivity
        have X1 : (L₁.length : ℝ) * Bmax * Analysis.cn (k + j') (fun x ↦
            perpGrad (ReducedSystem.steerH η g.R₀) x i)
            ≤ 3 ^ j * (2 ^ (j * j) * Ψb * (1 + Xb) ^ j') * AG :=
          mul_le_mul (mul_le_mul (hlen L₁ hL₁len) hBm hBmax0 (by positivity)) hm1
            (Analysis.cn_nonneg _ _) hR0
        have X2 : (L₂.length : ℝ) * Bmax * Analysis.cn (k + j')
            (fun x : R2 ↦ x 1 * perpGrad (ReducedSystem.steerH η g.R₀) x i)
            ≤ 3 ^ j * (2 ^ (j * j) * Ψb * (1 + Xb) ^ j') * AG :=
          mul_le_mul (mul_le_mul (hlen L₂ hL₂len) hBm hBmax0 (by positivity)) hm2
            (Analysis.cn_nonneg _ _) hR0
        exact add_le_add (mul_le_mul_of_nonneg_left X1 (by positivity))
            (mul_le_mul_of_nonneg_left X2 (by positivity))
    _ = CB * 3 ^ j * 2 ^ (j * j) * AG * Ψb * (1 + Xb) ^ j' := by rw [hCB]; ring

/-- Partial derivative of `s B(y) G(y - z)` by the product rule. -/
private theorem steer_timeRows_s_rd_1_aux_pdBG {B G : R2 → ℝ} (hB : ContDiff ℝ ∞ B)
    (hG : ContDiff ℝ ∞ G)
    (s : ℝ) (z : R2) (m : Fin 2) (y : R2) :
    pd m (fun y ↦ s * (B y * G (y - z))) y = s * (∂[m] B y * G (y - z) + B y * ∂[m] G (y - z)) := by
  have hBd : Differentiable ℝ B := hB.differentiable (by simp)
  have hGs : ContDiff ℝ ∞ (fun y ↦ G (y - z)) := hG.comp (contDiff_id.sub contDiff_const)
  have hGd : Differentiable ℝ (fun y ↦ G (y - z)) := hGs.differentiable (by simp)
  have htr : ∂[m] (fun y ↦ G (y - z)) = fun y ↦ ∂[m] G (y - z) :=
    (cnorm_comp_sub_const 0 G z).1 [m]
  change ∂[m] (fun y ↦ s * (B y * G (y - z))) y = _
  rw [Analysis.partialDeriv_const_mul, PDE.Analysis.partialDeriv_mul_eq hBd hGd, htr]

/-- Iterated derivatives within a set of a finite sum of functions are the sums of their iterated
derivatives. -/
theorem steer_timeRows_s_rd_1_aux_idw_sum {u : Set ℝ} (hu : UniqueDiffOn ℝ u) {x : ℝ}
    (hx : x ∈ u) (n : ℕ) :
    ∀ L : List (ℝ → ℝ), (∀ f ∈ L, ContDiffWithinAt ℝ n f u x) →
      ContDiffWithinAt ℝ n (fun τ ↦ (L.map (fun f ↦ f τ)).sum) u x ∧
      iteratedDerivWithin n (fun τ ↦ (L.map (fun f ↦ f τ)).sum) u x =
        (L.map (fun f ↦ iteratedDerivWithin n f u x)).sum
  | [], _ => by simp [contDiffWithinAt_const]
  | f :: L, hL => by
      have hf := hL f (by simp)
      obtain ⟨hrest, ih⟩ := steer_timeRows_s_rd_1_aux_idw_sum hu hx n L (fun g hg ↦
          hL g (List.mem_cons_of_mem _ hg))
      simp only [List.map_cons, List.sum_cons]
      refine ⟨hf.add hrest, ?_⟩
      rw [show (fun τ ↦ f τ + (L.map (fun f ↦ f τ)).sum) = f + fun τ ↦
          (L.map (fun f ↦ f τ)).sum from rfl,
        iteratedDerivWithin_add hx hu hf hrest, ih]

/-- A finite sum of smooth compactly supported functions with `C^k` norms at most `p.2` is smooth,
compactly supported and has `C^k` norm at most the sum of the `p.2`. -/
theorem steer_timeRows_s_rd_1_aux_cn_list (k : ℕ) : ∀ L : List ((R2 → ℝ) × ℝ),
    (∀ p ∈ L, ContDiff ℝ ∞ p.1 ∧ HasCompactSupport p.1 ∧
      Analysis.cnorm k p.1 ≤ ENNReal.ofReal p.2 ∧ 0 ≤ p.2) →
    ContDiff ℝ ∞ (fun y ↦ (L.map (fun p : (R2 → ℝ) × ℝ ↦ p.1 y)).sum) ∧
    HasCompactSupport (fun y ↦ (L.map (fun p : (R2 → ℝ) × ℝ ↦ p.1 y)).sum) ∧
    Analysis.cnorm k (fun y ↦ (L.map (fun p : (R2 → ℝ) × ℝ ↦ p.1 y)).sum) ≤
      ENNReal.ofReal (L.map (fun p : (R2 → ℝ) × ℝ ↦ p.2)).sum ∧
    0 ≤ (L.map (fun p : (R2 → ℝ) × ℝ ↦ p.2)).sum
  | [] => by
      intro _
      refine ⟨by simpa using contDiff_const, ?_, ?_, by simp⟩
      · simp only [List.map_nil, List.sum_nil]
        exact (HasCompactSupport.zero : HasCompactSupport (0 : R2 → ℝ))
      · simp only [List.map_nil, List.sum_nil]
        have : Analysis.cnorm k (fun _ : R2 ↦ (0 : ℝ)) = 0 := by
          unfold Analysis.cnorm; simp [Analysis.iterPartial_zero]
        rw [this]; exact bot_le
  | p :: L => by
      intro hL
      obtain ⟨hc, hs, hbnd, hb0⟩ :=
        steer_timeRows_s_rd_1_aux_cn_list k L (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))
      obtain ⟨hca, hsa, hba, hba0⟩ := hL p (by simp)
      simp only [List.map_cons, List.sum_cons]
      refine ⟨hca.add hc, hsa.add hs, ?_, add_nonneg hba0 hb0⟩
      have hafin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hba
      have hsfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbnd
      have hsumfin : Analysis.cnorm k (fun y ↦
          p.1 y + (L.map (fun p : (R2 → ℝ) × ℝ ↦ p.1 y)).sum) ≠ ⊤ :=
        (Analysis.cnorm_lt_top ((hca.add hc).of_le (by exact_mod_cast le_top)) (hsa.add hs)).ne
      rw [Analysis.cnorm_le_ofReal_iff hsumfin (add_nonneg hba0 hb0)]
      refine (Analysis.cn_add_le (hca.of_le (by exact_mod_cast le_top))
          (hc.of_le (by exact_mod_cast le_top)) hafin hsfin).trans ?_
      exact add_le_add ((Analysis.cnorm_le_ofReal_iff hafin hba0).1 hba)
          ((Analysis.cnorm_le_ofReal_iff hsfin hb0).1 hbnd)

/-- Time rows of the steering vorticity: every time derivative of order `j' ≤ j` of `omSt` has `C^k`
norm at most `C Ψb (1 + Xb) ^ {j'}`. -/
theorem steer_timeRows_s_rd_1_aux_om (g : RingGeom) (η : ℝ → ℝ)
    (hη : SteerCutoff η) (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (ψ : ℝ → ℝ) (xc : ℝ → R2) (Ψb Xb : ℝ),
      SteerTimeDataKin g ψ xc T j Ψb Xb →
      ∀ j' ≤ j, ∀ t ∈ Ico 0 T,
        Analysis.cnorm k (fun y ↦ iteratedDerivWithin j' (fun τ ↦ omSt g η xc ψ τ y) (Ici 0) t) ≤
          ENNReal.ofReal (C * Ψb * (1 + Xb) ^ j') := by
  obtain ⟨Hs, Hc, Hz0⟩ := steerH_contDiff_compact η hη g.R₀ g.R₀_pos
  obtain ⟨hpd, hq⟩ := pd_perpGrad_contDiff_compact (ReducedSystem.steerH η g.R₀) Hs Hc g.R₀ Hz0
  have Hz : ∀ (j : Fin 2) (x : R2), g.R₀ < ‖x‖ → pd j (ReducedSystem.steerH η g.R₀) x = 0 :=
    fun j x hx ↦ (hpd j).2.2 x hx
  obtain ⟨Φ, hΦs, hΦc, hΦ⟩ := exists_smooth_inv_rad g
  obtain ⟨Q, hQdef⟩ : ∃ Q : Fin 2 → R2 → ℝ, Q = fun i x ↦
      perpGrad (ReducedSystem.steerH η g.R₀) x i := ⟨_, rfl⟩
  obtain ⟨G2, hG2def⟩ : ∃ G2 : Fin 2 → R2 → ℝ, G2 = fun i x ↦ x 1 * Q i x := ⟨_, rfl⟩
  obtain ⟨dQ, hdQdef⟩ : ∃ dQ : Fin 2 → Fin 2 → R2 → ℝ, dQ = fun m i ↦ ∂[m] (Q i) := ⟨_, rfl⟩
  obtain ⟨dG2, hdG2def⟩ : ∃ dG2 : Fin 2 → Fin 2 → R2 → ℝ, dG2 = fun m i ↦ ∂[m] (G2 i) := ⟨_, rfl⟩
  obtain ⟨B1, hB1def⟩ : ∃ B1 : R2 → ℝ, B1 = fun y ↦ Φ y * g.rad y := ⟨_, rfl⟩
  obtain ⟨nΦ, hnΦdef⟩ : ∃ nΦ : R2 → ℝ, nΦ = fun y ↦ -Φ y := ⟨_, rfl⟩
  obtain ⟨dB1, hdB1def⟩ : ∃ dB1 : Fin 2 → R2 → ℝ, dB1 = fun m ↦ ∂[m] B1 := ⟨_, rfl⟩
  obtain ⟨dN, hdNdef⟩ : ∃ dN : Fin 2 → R2 → ℝ, dN = fun m ↦ ∂[m] nΦ := ⟨_, rfl⟩
  have hQs : ∀ i, ContDiff ℝ ∞ (Q i) := fun i ↦ by rw [hQdef]; exact (hq i).1
  have hQc : ∀ i, HasCompactSupport (Q i) := fun i ↦ by rw [hQdef]; exact (hq i).2.1
  have hG2s : ∀ i, ContDiff ℝ ∞ (G2 i) := fun i ↦ by
    rw [hG2def]; exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).mul (hQs i)
  have hG2c : ∀ i, HasCompactSupport (G2 i) := fun i ↦ by rw [hG2def]; exact (hQc i).mul_left
  have hdQs : ∀ m i, ContDiff ℝ ∞ (dQ m i) := fun m i ↦ by
    rw [hdQdef]; exact contDiff_top_iteratedPartialDeriv (hQs i) [m]
  have hdQc : ∀ m i, HasCompactSupport (dQ m i) := fun m i ↦ by
    rw [hdQdef]; exact HasCompactSupport.iteratedPartialDeriv (hQc i) [m]
  have hdG2s : ∀ m i, ContDiff ℝ ∞ (dG2 m i) := fun m i ↦ by
    rw [hdG2def]; exact contDiff_top_iteratedPartialDeriv (hG2s i) [m]
  have hdG2c : ∀ m i, HasCompactSupport (dG2 m i) := fun m i ↦ by
    rw [hdG2def]; exact HasCompactSupport.iteratedPartialDeriv (hG2c i) [m]
  have hrads : ContDiff ℝ ∞ (fun y : R2 ↦ g.rad y) := by
    change ContDiff ℝ ∞ (fun y : R2 ↦ g.r₀ + y 1); fun_prop
  have hB1s : ContDiff ℝ ∞ B1 := by rw [hB1def]; exact hΦs.mul hrads
  have hB1c : HasCompactSupport B1 := by rw [hB1def]; exact hΦc.mul_right
  have hnΦs : ContDiff ℝ ∞ nΦ := by rw [hnΦdef]; exact hΦs.neg
  have hnΦc : HasCompactSupport nΦ := by rw [hnΦdef]; exact hΦc.neg
  have hdB1s : ∀ m, ContDiff ℝ ∞ (dB1 m) := fun m ↦ by
    rw [hdB1def]; exact contDiff_top_iteratedPartialDeriv hB1s [m]
  have hdB1c : ∀ m, HasCompactSupport (dB1 m) := fun m ↦ by
    rw [hdB1def]; exact HasCompactSupport.iteratedPartialDeriv hB1c [m]
  have hdNs : ∀ m, ContDiff ℝ ∞ (dN m) := fun m ↦ by
    rw [hdNdef]; exact contDiff_top_iteratedPartialDeriv hnΦs [m]
  have hdNc : ∀ m, HasCompactSupport (dN m) := fun m ↦ by
    rw [hdNdef]; exact HasCompactSupport.iteratedPartialDeriv hnΦc [m]
  set CC : ℝ := 2 ^ k * 3 ^ j * 2 ^ (j * j) *
    (Analysis.cn k (fun y ↦ (1 : ℝ) * dB1 0 y) * Analysis.cn (k + j) (Q 1) +
      Analysis.cn k (fun y ↦ (1 : ℝ) * B1 y) * Analysis.cn (k + j) (dQ 0 1)
     + Analysis.cn k (fun y ↦ (1 : ℝ) * dN 0 y) * Analysis.cn (k + j) (G2 1) +
       Analysis.cn k (fun y ↦ (1 : ℝ) * nΦ y) * Analysis.cn (k + j) (dG2 0 1)
     + Analysis.cn k (fun y ↦ (-1 : ℝ) * dB1 1 y) * Analysis.cn (k + j) (Q 0) +
       Analysis.cn k (fun y ↦ (-1 : ℝ) * B1 y) * Analysis.cn (k + j) (dQ 1 0)
     + Analysis.cn k (fun y ↦ (-1 : ℝ) * dN 1 y) * Analysis.cn (k + j) (G2 0) +
       Analysis.cn k (fun y ↦ (-1 : ℝ) * nΦ y) * Analysis.cn (k + j) (dG2 1 0)) with hCC
  have hcn0 : ∀ (n : ℕ) (f : R2 → ℝ), 0 ≤ Analysis.cn n f := fun n f ↦ Analysis.cn_nonneg n f
  have hCC0 : 0 ≤ CC := by
    rw [hCC]
    have := hcn0 k (fun y ↦ (1 : ℝ) * dB1 0 y); have := hcn0 (k + j) (Q 1); have :=
      hcn0 k (fun y ↦ (1 : ℝ) * B1 y); have := hcn0 (k + j) (dQ 0 1)
    have := hcn0 k (fun y ↦ (1 : ℝ) * dN 0 y); have := hcn0 (k + j) (G2 1); have :=
      hcn0 k (fun y ↦ (1 : ℝ) * nΦ y); have := hcn0 (k + j) (dG2 0 1)
    have := hcn0 k (fun y ↦ (-1 : ℝ) * dB1 1 y); have := hcn0 (k + j) (Q 0); have :=
      hcn0 k (fun y ↦ (-1 : ℝ) * B1 y); have := hcn0 (k + j) (dQ 1 0)
    have := hcn0 k (fun y ↦ (-1 : ℝ) * dN 1 y); have := hcn0 (k + j) (G2 0); have :=
      hcn0 k (fun y ↦ (-1 : ℝ) * nΦ y); have := hcn0 (k + j) (dG2 1 0)
    positivity
  refine ⟨CC, hCC0, ?_⟩
  intro T ψ xc Ψb Xb hD j' hj' t ht
  have hΨ0 := hD.Ψb_nonneg
  have hX0 := hD.Xb_nonneg
  have hI : UniqueDiffOn ℝ (Ico (0 : ℝ) T) := uniqueDiffOn_Ico 0 T
  have htI : t ∈ Ico (0 : ℝ) T := ht
  have hxcI : ContDiffOn ℝ ∞ xc (Ico 0 T) := hD.xc_smooth
  set a : ℝ → ℝ := derivWithin ψ (Ici 0) with hadef
  have haI : ContDiffOn ℝ ∞ a (Ico 0 T) :=
    (hD.psi_smooth.derivWithin (uniqueDiffOn_Ico 0 T) (by norm_cast)).congr
      (fun τ hτ ↦ by
        rw [hadef]; exact derivWithin_congr_set (steer_timeRows_s_rd_1_aux_Ico_Ici hτ).symm)
  have hset : ∀ τ ∈ Ico (0 : ℝ) T, (Ico 0 T : Set ℝ) =ᶠ[𝓝 τ] Ici 0 :=
    fun τ hτ ↦ steer_timeRows_s_rd_1_aux_Ico_Ici hτ
  have haB : ∀ r ≤ j', |iteratedDerivWithin r a (Ico 0 T) t| ≤ Ψb := by
    intro r hr
    rw [iteratedDerivWithin_congr_set (f := a) (hset t htI) r, hadef, ← iteratedDerivWithin_succ']
    exact hD.psi_bound t ht (r + 1) (by omega) (by omega)
  have hcB : ∀ s, 1 ≤ s → s ≤ j' →
      ∀ m : Fin 2, |iteratedDerivWithin s (fun σ ↦ xc σ m) (Ico 0 T) t| ≤ Xb := by
    intro s hs1 hs2 m
    rw [steer_timeRows_s_rd_1_aux_icomp hI hxcI m s t htI,
        iteratedDerivWithin_congr_set (f := xc) (hset t htI) s]
    have h1 : |(iteratedDerivWithin s xc (Ici 0) t) m| ≤ ‖iteratedDerivWithin s xc (Ici 0) t‖ := by
      have := PiLp.norm_apply_le (iteratedDerivWithin s xc (Ici 0) t) m;
          rwa [Real.norm_eq_abs] at this
    exact h1.trans (hD.xc_bound t ht s hs1 (by omega))
  have hv : ∀ τ ∈ Ico (0 : ℝ) T, ∀ i : Fin 2, (fun y ↦ (vSt g η xc ψ τ y) i) =
      fun y ↦ a τ * (B1 y * Q i (y - xc τ)) + a τ * (nΦ y * G2 i (y - xc τ)) := by
    intro τ hτ i
    funext y
    have hxτ : ‖xc τ‖ ≤ g.r₀ / 2 := hD.xc_near τ hτ
    have hvv := vSt_eq_smul_perpGrad g η Hs Hz Φ hΦ xc ψ τ hxτ y
    have hψ' : deriv ψ τ = a τ := by rw [hadef]; exact hD.psi_deriv τ hτ
    rw [hvv, PiLp.smul_apply, smul_eq_mul, hψ', hB1def, hnΦdef, hG2def, hQdef]
    simp only [RingGeom.rc, RingGeom.rad, Ring3D.rr, PiLp.sub_apply]
    ring
  have hpdv : ∀ τ ∈ Ico (0 : ℝ) T, ∀ (i m : Fin 2) (y : R2), pd m (fun y ↦ (vSt g η xc ψ τ y) i) y =
      a τ * (dB1 m y * Q i (y - xc τ) + B1 y * dQ m i (y - xc τ)) +
        a τ * (dN m y * G2 i (y - xc τ) + nΦ y * dG2 m i (y - xc τ)) := by
    intro τ hτ i m y
    rw [hv τ hτ i]
    have hd1 : Differentiable ℝ (fun y ↦ a τ * (B1 y * Q i (y - xc τ))) :=
      (contDiff_const.mul (hB1s.mul ((hQs i).comp (contDiff_id.sub contDiff_const)))).differentiable
        (by simp)
    have hd2 : Differentiable ℝ (fun y ↦ a τ * (nΦ y * G2 i (y - xc τ))) :=
      (contDiff_const.mul (hnΦs.mul
        ((hG2s i).comp (contDiff_id.sub contDiff_const)))).differentiable (by simp)
    change PDE.partialDeriv m _ y = _
    rw [Analysis.partialDeriv_add hd1 hd2]
    change pd m (fun y ↦ a τ * (B1 y * Q i (y - xc τ))) y +
        pd m (fun y ↦ a τ * (nΦ y * G2 i (y - xc τ))) y = _
    rw [steer_timeRows_s_rd_1_aux_pdBG hB1s (hQs i), steer_timeRows_s_rd_1_aux_pdBG hnΦs (hG2s i),
        hdB1def, hdQdef, hdNdef, hdG2def]
  have hom : ∀ y : R2, Set.EqOn (fun τ ↦ omSt g η xc ψ τ y)
      (fun τ ↦ ([fun τ ↦ ((1 : ℝ) * dB1 0 y) * (a τ * Q 1 (y - xc τ)), fun τ ↦
        ((1 : ℝ) * B1 y) * (a τ * dQ 0 1 (y - xc τ)),
                 fun τ ↦ ((1 : ℝ) * dN 0 y) * (a τ * G2 1 (y - xc τ)), fun τ ↦
                   ((1 : ℝ) * nΦ y) * (a τ * dG2 0 1 (y - xc τ)),
                 fun τ ↦ ((-1 : ℝ) * dB1 1 y) * (a τ * Q 0 (y - xc τ)), fun τ ↦
                   ((-1 : ℝ) * B1 y) * (a τ * dQ 1 0 (y - xc τ)),
                 fun τ ↦ ((-1 : ℝ) * dN 1 y) * (a τ * G2 0 (y - xc τ)), fun τ ↦
                   ((-1 : ℝ) * nΦ y) * (a τ * dG2 1 0 (y - xc τ))].map
          (fun f : ℝ → ℝ ↦ f τ)).sum) (Ico 0 T) := by
    intro y τ hτ
    change vorPhi (vSt g η xc ψ τ) y = _
    simp only [vorPhi, curl2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hpdv τ hτ 1 0 y, hpdv τ hτ 0 1 y]
    ring
  have hrow :=
    fun (s : ℝ) {B : R2 → ℝ} (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) {G : R2 → ℝ}
        (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) ↦
    steer_timeRows_s_rd_1_aux_rowBG hI hxcI hG hGc
      (contDiff_const.mul hB : ContDiff ℝ ∞ (fun y ↦ s * B y)) hBc.mul_left haI htI j' k
      hΨ0 hX0 haB hcB
  have r1 := hrow 1 (hdB1s 0) (hdB1c 0) (hQs 1) (hQc 1)
  have r2 := hrow 1 hB1s hB1c (hdQs 0 1) (hdQc 0 1)
  have r3 := hrow 1 (hdNs 0) (hdNc 0) (hG2s 1) (hG2c 1)
  have r4 := hrow 1 hnΦs hnΦc (hdG2s 0 1) (hdG2c 0 1)
  have r5 := hrow (-1) (hdB1s 1) (hdB1c 1) (hQs 0) (hQc 0)
  have r6 := hrow (-1) hB1s hB1c (hdQs 1 0) (hdQc 1 0)
  have r7 := hrow (-1) (hdNs 1) (hdNc 1) (hG2s 0) (hG2c 0)
  have r8 := hrow (-1) hnΦs hnΦc (hdG2s 1 0) (hdG2c 1 0)
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hcw : ∀ (y : R2) (s : ℝ) (G : R2 → ℝ), ContDiff ℝ ∞ G →
      ContDiffWithinAt ℝ j' (fun τ ↦ s * (a τ * G (y - xc τ))) (Ico 0 T) t := fun y s G hG ↦
    ((contDiffOn_const.mul (haI.mul (hG.comp_contDiffOn (contDiffOn_const.sub hxcI)))) t htI).of_le
      (hle j')
  have hfun : (fun y ↦ iteratedDerivWithin j' (fun τ ↦ omSt g η xc ψ τ y) (Ici 0) t) = fun y ↦
      ([((fun y ↦ ((1 : ℝ) * (dB1 0) y) * iteratedDerivWithin j' (fun τ ↦
        a τ * (Q 1) (y - xc τ)) (Ico 0 T) t),
        (2 ^ k * Analysis.cn k (fun y ↦ (1 : ℝ) * (dB1 0) y) *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (Q 1)))),
      ((fun y ↦ ((1 : ℝ) * (B1) y) * iteratedDerivWithin j' (fun τ ↦
        a τ * (dQ 0 1) (y - xc τ)) (Ico 0 T) t),
        (2 ^ k * Analysis.cn k (fun y ↦ (1 : ℝ) * (B1) y) *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (dQ 0 1)))),
      ((fun y ↦ ((1 : ℝ) * (dN 0) y) * iteratedDerivWithin j' (fun τ ↦
        a τ * (G2 1) (y - xc τ)) (Ico 0 T) t),
        (2 ^ k * Analysis.cn k (fun y ↦ (1 : ℝ) * (dN 0) y) *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (G2 1)))),
      ((fun y ↦ ((1 : ℝ) * (nΦ) y) * iteratedDerivWithin j' (fun τ ↦
        a τ * (dG2 0 1) (y - xc τ)) (Ico 0 T) t),
        (2 ^ k * Analysis.cn k (fun y ↦ (1 : ℝ) * (nΦ) y) *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (dG2 0 1)))),
      ((fun y ↦ ((-1 : ℝ) * (dB1 1) y) * iteratedDerivWithin j' (fun τ ↦
        a τ * (Q 0) (y - xc τ)) (Ico 0 T) t),
        (2 ^ k * Analysis.cn k (fun y ↦ (-1 : ℝ) * (dB1 1) y) *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (Q 0)))),
      ((fun y ↦ ((-1 : ℝ) * (B1) y) * iteratedDerivWithin j' (fun τ ↦
        a τ * (dQ 1 0) (y - xc τ)) (Ico 0 T) t),
        (2 ^ k * Analysis.cn k (fun y ↦ (-1 : ℝ) * (B1) y) *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (dQ 1 0)))),
      ((fun y ↦ ((-1 : ℝ) * (dN 1) y) * iteratedDerivWithin j' (fun τ ↦
        a τ * (G2 0) (y - xc τ)) (Ico 0 T) t),
        (2 ^ k * Analysis.cn k (fun y ↦ (-1 : ℝ) * (dN 1) y) *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (G2 0)))),
      ((fun y ↦ ((-1 : ℝ) * (nΦ) y) * iteratedDerivWithin j' (fun τ ↦
        a τ * (dG2 1 0) (y - xc τ)) (Ico 0 T) t),
        (2 ^ k * Analysis.cn k (fun y ↦ (-1 : ℝ) * (nΦ) y) *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (dG2 1 0))))].map
        (fun p : (R2 → ℝ) × ℝ ↦ p.1 y)).sum := by
    funext y
    rw [← iteratedDerivWithin_congr_set (hset t htI) j',
        iteratedDerivWithin_congr (hom y) htI]
    rw [(steer_timeRows_s_rd_1_aux_idw_sum hI htI j' _ ?_).2]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [iteratedDerivWithin_const_mul htI hI _ (hcw y 1 _ (hQs 1) |> fun h ↦ by simpa using h),
        iteratedDerivWithin_const_mul htI hI _ (hcw y 1 _ (hdQs 0 1) |> fun h ↦ by simpa using h),
        iteratedDerivWithin_const_mul htI hI _ (hcw y 1 _ (hG2s 1) |> fun h ↦ by simpa using h),
        iteratedDerivWithin_const_mul htI hI _ (hcw y 1 _ (hdG2s 0 1) |> fun h ↦ by simpa using h),
        iteratedDerivWithin_const_mul htI hI _ (hcw y 1 _ (hQs 0) |> fun h ↦ by simpa using h),
        iteratedDerivWithin_const_mul htI hI _ (hcw y 1 _ (hdQs 1 0) |> fun h ↦ by simpa using h),
        iteratedDerivWithin_const_mul htI hI _ (hcw y 1 _ (hG2s 0) |> fun h ↦ by simpa using h),
        iteratedDerivWithin_const_mul htI hI _ (hcw y 1 _ (hdG2s 1 0) |> fun h ↦ by simpa using h)]
    · intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
          exact hcw y _ _ (by first | exact hQs _ | exact hdQs _ _ | exact hG2s _ | exact hdG2s _ _)
  rw [hfun]
  have hlist :=
    steer_timeRows_s_rd_1_aux_cn_list k
        [((fun y ↦ ((1 : ℝ) * (dB1 0) y) * iteratedDerivWithin j' (fun τ ↦
          a τ * (Q 1) (y - xc τ)) (Ico 0 T) t),
        (2 ^ k * Analysis.cn k (fun y ↦ (1 : ℝ) * (dB1 0) y) *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (Q 1)))),
      ((fun y ↦ ((1 : ℝ) * (B1) y) * iteratedDerivWithin j' (fun τ ↦
        a τ * (dQ 0 1) (y - xc τ)) (Ico 0 T) t),
        (2 ^ k * Analysis.cn k (fun y ↦ (1 : ℝ) * (B1) y) *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (dQ 0 1)))),
      ((fun y ↦ ((1 : ℝ) * (dN 0) y) * iteratedDerivWithin j' (fun τ ↦
        a τ * (G2 1) (y - xc τ)) (Ico 0 T) t),
        (2 ^ k * Analysis.cn k (fun y ↦ (1 : ℝ) * (dN 0) y) *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (G2 1)))),
      ((fun y ↦ ((1 : ℝ) * (nΦ) y) * iteratedDerivWithin j' (fun τ ↦
        a τ * (dG2 0 1) (y - xc τ)) (Ico 0 T) t),
        (2 ^ k * Analysis.cn k (fun y ↦ (1 : ℝ) * (nΦ) y) *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (dG2 0 1)))),
      ((fun y ↦ ((-1 : ℝ) * (dB1 1) y) * iteratedDerivWithin j' (fun τ ↦
        a τ * (Q 0) (y - xc τ)) (Ico 0 T) t),
        (2 ^ k * Analysis.cn k (fun y ↦ (-1 : ℝ) * (dB1 1) y) *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (Q 0)))),
      ((fun y ↦ ((-1 : ℝ) * (B1) y) * iteratedDerivWithin j' (fun τ ↦
        a τ * (dQ 1 0) (y - xc τ)) (Ico 0 T) t),
        (2 ^ k * Analysis.cn k (fun y ↦ (-1 : ℝ) * (B1) y) *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (dQ 1 0)))),
      ((fun y ↦ ((-1 : ℝ) * (dN 1) y) * iteratedDerivWithin j' (fun τ ↦
        a τ * (G2 0) (y - xc τ)) (Ico 0 T) t),
        (2 ^ k * Analysis.cn k (fun y ↦ (-1 : ℝ) * (dN 1) y) *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (G2 0)))),
      ((fun y ↦ ((-1 : ℝ) * (nΦ) y) * iteratedDerivWithin j' (fun τ ↦
        a τ * (dG2 1 0) (y - xc τ)) (Ico 0 T) t),
        (2 ^ k * Analysis.cn k (fun y ↦ (-1 : ℝ) * (nΦ) y) *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (dG2 1 0))))] (by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    have hb0 : ∀ (f : R2 → ℝ) (G : R2 → ℝ), 0 ≤
        2 ^ k * Analysis.cn k f *
          (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') G) :=
      fun f G ↦ by have := hcn0 k f; have := hcn0 (k + j') G; positivity
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨r1.1, r1.2.1, r1.2.2, hb0 _ _⟩
    · exact ⟨r2.1, r2.2.1, r2.2.2, hb0 _ _⟩
    · exact ⟨r3.1, r3.2.1, r3.2.2, hb0 _ _⟩
    · exact ⟨r4.1, r4.2.1, r4.2.2, hb0 _ _⟩
    · exact ⟨r5.1, r5.2.1, r5.2.2, hb0 _ _⟩
    · exact ⟨r6.1, r6.2.1, r6.2.2, hb0 _ _⟩
    · exact ⟨r7.1, r7.2.1, r7.2.2, hb0 _ _⟩
    · exact ⟨r8.1, r8.2.1, r8.2.2, hb0 _ _⟩)
  refine hlist.2.2.1.trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h3 : (3 : ℝ) ^ j' ≤ 3 ^ j := pow_le_pow_right₀ (by norm_num) hj'
  have h22 : ((2 : ℝ) ^ j' * (1 + Xb)) ^ j' ≤ 2 ^ (j * j) * (1 + Xb) ^ j' := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hj' hj'))
        (by positivity)
  have hone : ∀ (f : R2 → ℝ) (G : R2 → ℝ), ContDiff ℝ ∞ G → HasCompactSupport G →
      2 ^ k * Analysis.cn k f * (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') G)
        ≤ (2 ^ k * 3 ^ j * 2 ^ (j * j) * (Analysis.cn k f * Analysis.cn (k + j) G)) *
          (Ψb * (1 + Xb) ^ j') := by
    intro f G hG hGc
    have hfin : Analysis.cnorm (k + j) G ≠ ⊤ :=
      (Analysis.cnorm_lt_top (hG.of_le (by exact_mod_cast le_top)) hGc).ne
    have hm : Analysis.cn (k + j') G ≤ Analysis.cn (k + j) G := Analysis.cn_mono (by omega) hfin
    have hf0 := hcn0 k f
    have hG0 := hcn0 (k + j') G
    calc 2 ^ k * Analysis.cn k f * (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) *
        Analysis.cn (k + j') G)
        ≤ 2 ^ k * Analysis.cn k f * (3 ^ j *
          (2 ^ (j * j) * (1 + Xb) ^ j' * Ψb) * Analysis.cn (k + j) G) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (mul_le_mul h3 (mul_le_mul_of_nonneg_right h22 hΨ0)
              (by positivity) (by positivity)) hm hG0 (by positivity)
      _ = (2 ^ k * 3 ^ j * 2 ^ (j * j) * (Analysis.cn k f * Analysis.cn (k + j) G)) *
          (Ψb * (1 + Xb) ^ j') := by ring
  have e1 := hone (fun y ↦ (1 : ℝ) * dB1 0 y) (Q 1) (hQs 1) (hQc 1)
  have e2 := hone (fun y ↦ (1 : ℝ) * B1 y) (dQ 0 1) (hdQs 0 1) (hdQc 0 1)
  have e3 := hone (fun y ↦ (1 : ℝ) * dN 0 y) (G2 1) (hG2s 1) (hG2c 1)
  have e4 := hone (fun y ↦ (1 : ℝ) * nΦ y) (dG2 0 1) (hdG2s 0 1) (hdG2c 0 1)
  have e5 := hone (fun y ↦ (-1 : ℝ) * dB1 1 y) (Q 0) (hQs 0) (hQc 0)
  have e6 := hone (fun y ↦ (-1 : ℝ) * B1 y) (dQ 1 0) (hdQs 1 0) (hdQc 1 0)
  have e7 := hone (fun y ↦ (-1 : ℝ) * dN 1 y) (G2 0) (hG2s 0) (hG2c 0)
  have e8 := hone (fun y ↦ (-1 : ℝ) * nΦ y) (dG2 1 0) (hdG2s 1 0) (hdG2c 1 0)
  have hsum :=
    add_le_add
        (add_le_add
          (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add e1 e2) e3) e4) e5) e6) e7) e8
  refine le_trans (le_of_eq (by ring)) (hsum.trans (le_of_eq ?_))
  rw [hCC]; ring

end ReducedSystem
end EulerBlowup.Ring
