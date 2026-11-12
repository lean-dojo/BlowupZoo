/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.MixedBounds
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import EulerBlowup.Layer.TimeRatesNodes
import CAS.CEGA
import BoussinesqBlowup.Layer.TimeRates.NodesB.PieceRows.DuhamelRows
import BoussinesqBlowup.Layer.TimeRates.T3.PhaseRows.Amplitudes
import EulerBlowup.Layer.Recipe.Smoothness.GoodForce
import EulerBlowup.Steering.TimeRows.Expansion
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Velocity rows at a moving node

Time rows of a source and of a point that move with the node (`timeRows_movingSource_ring`,
`timeRows_movingPoint_ring`), and of the velocity `KN`, its gradient and its jets at a site that
moves with the node (`KN_movingNode_siteGrad_rows`, `KN_movingNode_jets_rows`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {g : RingGeom}

/-- Translation preserves the `C^k` norm. -/
private theorem timeRows_movingSource_ring_s_cyl_8_aux_cnorm_tr (a : R2) (k : ℕ) (f : R2 → ℝ) :
    Analysis.cnorm k (fun y ↦ f (a + y)) = Analysis.cnorm k f := by
  unfold Analysis.cnorm
  apply le_antisymm
  · refine iSup₂_le fun w hw ↦ iSup_le fun x ↦ ?_
    rw [iteratedPartialDeriv_comp_const_add f a w x]
    exact le_iSup₂_of_le w hw (le_iSup (fun y ↦ (‖iteratedPartialDeriv w f y‖₊ : ℝ≥0∞)) (a + x))
  · refine iSup₂_le fun w hw ↦ iSup_le fun x ↦ ?_
    have : iteratedPartialDeriv w f x = iteratedPartialDeriv w (fun y ↦ f (a + y)) (x - a) := by
      rw [iteratedPartialDeriv_comp_const_add f a w (x - a), add_sub_cancel]
    rw [this]
    exact le_iSup₂_of_le w hw
        (le_iSup (fun y ↦ (‖iteratedPartialDeriv w (fun y ↦ f (a + y)) y‖₊ : ℝ≥0∞)) (x - a))

/-- Spatial partial derivatives of a jointly smooth field are jointly smooth. -/
private theorem timeRows_movingSource_ring_s_cyl_8_aux_pd_env {a b : ℝ} (hab : a < b)
    {H : ℝ → R2 → ℝ}
    (hH : Layer.EnvSmooth (Icc a b) H)
    (m : Fin 2) : Layer.EnvSmooth (Icc a b) (fun s y ↦ ∂[m] (H s) y) := by
  have h := Layer.piece_jointSmooth_auxJ_fderiv (uniqueDiffOn_Icc hab)
      (g := H) hH (EuclideanSpace.single m (1 : ℝ))
  exact h

/-- Chain rule for `H(s, c(s) + x)`: the time derivative of `H` plus `c'` paired with the spatial
gradient. -/
private theorem timeRows_movingSource_ring_s_cyl_8_aux_chain {a b : ℝ} (hab : a < b)
    {H : ℝ → R2 → ℝ}
    (hH : Layer.EnvSmooth (Icc a b) H)
    {c : ℝ → R2} (hc : ContDiffOn ℝ ∞ c (Icc a b)) (x : R2) (s : ℝ) (hs : s ∈ Icc a b) :
    derivWithin (fun s' ↦ H s' (c s' + x)) (Icc a b) s =
      derivWithin (fun s' ↦ H s' (c s + x)) (Icc a b) s +
        (derivWithin (fun s' ↦ c s' 0) (Icc a b) s * ∂[0] (H s) (c s + x) +
          derivWithin (fun s' ↦ c s' 1) (Icc a b) s * ∂[1] (H s) (c s + x)) := by
  have hU := uniqueDiffOn_Icc hab
  set G : ℝ × R2 → ℝ := fun z ↦ H z.1 z.2
  have hGs : ContDiffOn ℝ ∞ G (Icc a b ×ˢ univ) := hH
  have hd : HasFDerivWithinAt G (fderivWithin ℝ G (Icc a b ×ˢ univ) (s, c s + x)) (Icc a b ×ˢ univ)
      (s, c s + x) :=
    (hGs.differentiableOn (by simp) (s, c s + x) ⟨hs, mem_univ _⟩).hasFDerivWithinAt
  have hcd : HasDerivWithinAt c (derivWithin c (Icc a b) s) (Icc a b) s :=
    ((hc.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hγ : HasDerivWithinAt (fun s' : ℝ ↦ ((s', c s' + x) : ℝ × R2)) ((1 : ℝ),
      derivWithin c (Icc a b) s) (Icc a b) s := by
    have h2 : HasDerivWithinAt (fun s' ↦ c s' + x) (derivWithin c (Icc a b) s) (Icc a b) s := by
      simpa using hcd.add_const x
    exact (hasDerivAt_id s).hasDerivWithinAt.prodMk h2
  have hmaps : MapsTo (fun s' : ℝ ↦ ((s', c s' + x) : ℝ × R2)) (Icc a b) (Icc a b ×ˢ univ) :=
    fun s' hs' ↦ ⟨hs', mem_univ _⟩
  have hcomp := hd.comp_hasDerivWithinAt s hγ hmaps
  rw [show (fun s' ↦ H s' (c s' + x)) = G ∘ (fun s' : ℝ ↦ ((s', c s' + x) : ℝ × R2)) from rfl,
    hcomp.derivWithin (hU s hs)]
  have hsplit : ((1 : ℝ), derivWithin c (Icc a b) s) = ((1 : ℝ), (0 : R2)) +
      ((0 : ℝ), derivWithin c (Icc a b) s) := by simp
  rw [hsplit, map_add]
  rw [(Kit.fderivWithin_prod_fst_eq_derivWithin a b hab G hGs s hs (c s + x)).2,
    Kit.iteratedFDerivWithin_eq_zero_of_flat_aux_slice_x a b G hGs s hs (c s + x),
    ReducedSystem.steer_timeRows_s_rd_1_aux_basis]
  have hc0 := ReducedSystem.steer_timeRows_s_rd_1_aux_dcomp
      ((hc.differentiableOn (by simp)) s hs) (hU s hs)
      (0 : Fin 2)
  have hc1 := ReducedSystem.steer_timeRows_s_rd_1_aux_dcomp
      ((hc.differentiableOn (by simp)) s hs) (hU s hs)
      (1 : Fin 2)
  rw [← hc0, ← hc1]

/-- Time rows of a field read along a moving point, `H(s, c(s) + x)`:
`A₀ (1 + 2 ^ (J + Kx + 2) Ξc Λ) ^ n Θ ^ n Λ ^ k`, from time rows of `H` and bounds `Ξc Θ ^ i` on the
derivatives of `c`. -/
theorem timeRows_movingSource_ring_s_cyl_8_aux_shiftRows {a b : ℝ} (hab : a < b) (c : ℝ → R2)
    (hc : ContDiffOn ℝ ∞ c (Icc a b))
    (Kx : ℕ) (Ξc Θ Λ : ℝ) (hΞc : 0 ≤ Ξc) (hΘ : 0 ≤ Θ) (hΛ : 0 ≤ Λ) :
    ∀ (n : ℕ) (H : ℝ → R2 → ℝ) (J : ℕ) (A₀ : ℝ), 0 ≤ A₀ → Layer.EnvSmooth (Icc a b) H →
      (∀ j ≤ J, ∀ k, j + k ≤ J + Kx → ∀ s ∈ Icc a b,
        Analysis.cnorm k (fun y ↦ iteratedDerivWithin j (fun s' ↦ H s' y) (Icc a b) s) ≤
          ENNReal.ofReal (A₀ * Θ ^ j * Λ ^ k)) →
      (∀ i, 1 ≤ i → i ≤ J → ∀ s ∈ Icc a b, ∀ m : Fin 2,
        |iteratedDerivWithin i (fun s' ↦ c s' m) (Icc a b) s| ≤ Ξc * Θ ^ i) →
      n ≤ J → ∀ k, n + k ≤ J + Kx → ∀ s ∈ Icc a b,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ H s' (c s' + x)) (Icc a b) s) ≤
          ENNReal.ofReal (A₀ * (1 + 2 ^ (J + Kx + 2) * Ξc * Λ) ^ n * Θ ^ n * Λ ^ k) := by
  have hU := uniqueDiffOn_Icc hab
  intro n
  induction n with
  | zero =>
      intro H J A₀ _ _ hrows _ _ k hk s hs
      simp only [iteratedDerivWithin_zero, pow_zero, mul_one]
      rw [timeRows_movingSource_ring_s_cyl_8_aux_cnorm_tr (c s) k (H s)]
      have h := hrows 0 (Nat.zero_le _) k (by omega) s hs
      simpa only [iteratedDerivWithin_zero, pow_zero, mul_one] using h
  | succ n ih =>
      intro H J A₀ hA₀ hH hrows hcb hnJ k hk s hs
      set DH : ℝ → R2 → ℝ := fun s' y ↦ derivWithin (fun s'' ↦ H s'' y) (Icc a b) s'
      set cd : Fin 2 → ℝ → ℝ := fun m s' ↦ derivWithin (fun s'' ↦ c s'' m) (Icc a b) s'
      set H₁ : ℝ → R2 → ℝ := fun s' y ↦ DH s' y + (cd 0 s' * ∂[0] (H s') y +
        cd 1 s' * ∂[1] (H s') y)
      have hDHs : Layer.EnvSmooth (Icc a b) DH := by
        have h := Kit.contDiffOn_iteratedDerivWithin_slice_fst a b hab (fun z ↦ H z.1 z.2) hH 1
        change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ derivWithin (fun s'' ↦ H s'' z.2) (Icc a b) z.1)
            (Icc a b ×ˢ univ)
        refine h.congr fun z _ ↦ ?_
        simp only [iteratedDerivWithin_one]
      have hpd : ∀ m : Fin 2, Layer.EnvSmooth (Icc a b) (fun s' y ↦ ∂[m] (H s') y) :=
        fun m ↦ timeRows_movingSource_ring_s_cyl_8_aux_pd_env hab hH m
      have hcm : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun s' ↦ c s' m) (Icc a b) :=
        fun m ↦ (contDiffOn_piLp (𝕜 := ℝ) 2).mp hc m
      have hcds : ∀ m : Fin 2, ContDiffOn ℝ ∞ (cd m) (Icc a b) :=
        fun m ↦ (hcm m).derivWithin hU (by simp)
      have hcdE : ∀ m : Fin 2, Layer.EnvSmooth (Icc a b) (fun s' (_ : R2) ↦ cd m s') := fun m ↦
        (hcds m).comp contDiffOn_fst (fun z hz ↦ hz.1)
      have hH₁s : Layer.EnvSmooth (Icc a b) H₁ := by
        change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H₁ z.1 z.2) (Icc a b ×ˢ univ)
        exact hDHs.add (((hcdE 0).mul (hpd 0)).add ((hcdE 1).mul (hpd 1)))
      have hcb' : ∀ (m : Fin 2) (i : ℕ), i + 1 ≤ J → ∀ s' ∈ Icc a b,
          |iteratedDerivWithin i (cd m) (Icc a b) s'| ≤ Ξc * Θ ^ (i + 1) := by
        intro m i hi s' hs'
        have h := hcb (i + 1) (Nat.le_add_left 1 i) hi s' hs' m
        rw [iteratedDerivWithin_succ'] at h
        exact h
      set A₁ : ℝ := A₀ * (1 + 2 ^ (J + Kx + 2) * Ξc * Λ) * Θ with hA₁
      have hA₁0 : 0 ≤ A₁ := by positivity
      have hrows₁ : ∀ j ≤ J - 1, ∀ k', j + k' ≤ (J - 1) + Kx → ∀ s' ∈ Icc a b,
          Analysis.cnorm k' (fun y ↦ iteratedDerivWithin j (fun s'' ↦ H₁ s'' y) (Icc a b) s') ≤
            ENNReal.ofReal (A₁ * Θ ^ j * Λ ^ k') := by
        intro j hj k' hk' s' hs'
        have hjJ : j + 1 ≤ J := by omega
        have tDH : ∀ y, ContDiffOn ℝ ∞ (fun s'' ↦ DH s'' y) (Icc a b) :=
          fun y ↦ Layer.timeRows_mul_fun_aux_tslice hab DH hDHs y
        have tpd : ∀ (m : Fin 2) y, ContDiffOn ℝ ∞ (fun s'' ↦ ∂[m] (H s'') y) (Icc a b) :=
          fun m y ↦ Layer.timeRows_mul_fun_aux_tslice hab _ (hpd m) y
        have tprod : ∀ (m : Fin 2) y,
            ContDiffOn ℝ ∞ (fun s'' ↦ cd m s'' * ∂[m] (H s'') y) (Icc a b) :=
          fun m y ↦ (hcds m).mul (tpd m y)
        have cw : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a b) →
            ContDiffWithinAt ℝ (j : ℕ) f (Icc a b) s' :=
          fun hf ↦ (hf s' hs').of_le (by exact_mod_cast le_top)
        have e1 : ∀ y, iteratedDerivWithin j (fun s'' ↦ DH s'' y) (Icc a b) s' =
            iteratedDerivWithin (j + 1) (fun s'' ↦ H s'' y) (Icc a b) s' := fun y ↦ by
          rw [iteratedDerivWithin_succ']
        have e2 : ∀ (m : Fin 2) y,
            iteratedDerivWithin j (fun s'' ↦ cd m s'' * ∂[m] (H s'') y) (Icc a b) s' =
            ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * (iteratedDerivWithin i (cd m) (Icc a b) s' *
              ∂[m] (fun y' ↦ iteratedDerivWithin (j - i) (fun s'' ↦ H s'' y') (Icc a b) s') y) := by
          intro m y
          have hmul := iteratedDerivWithin_mul hs' hU (cw (hcds m)) (cw (tpd m y))
          have hfg : (fun s'' ↦ cd m s'' * ∂[m] (H s'') y) =
              (fun s'' ↦ cd m s'') * (fun s'' ↦ ∂[m] (H s'') y) := rfl
          rw [hfg, hmul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Kit.norm_iteratedFDerivWithin_le_of_mixed_aux_comm a b hab (fun z ↦ H z.1 z.2)
              hH m (j - i) s' hs' y]
          ring
        have efun : (fun y ↦ iteratedDerivWithin j (fun s'' ↦ H₁ s'' y) (Icc a b) s') = fun y ↦
            iteratedDerivWithin (j + 1) (fun s'' ↦ H s'' y) (Icc a b) s' +
            (∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * (iteratedDerivWithin i (cd 0) (Icc a b) s' *
                ∂[0] (fun y' ↦ iteratedDerivWithin (j - i) (fun s'' ↦ H s'' y') (Icc a b) s') y) +
              ∑ i ∈ Finset.range (j + 1),
                (j.choose i : ℝ) * (iteratedDerivWithin i (cd 1) (Icc a b) s' *
                ∂[1] (fun y' ↦ iteratedDerivWithin (j - i) (fun s'' ↦ H s'' y') (Icc a b) s')
                  y)) := by
          funext y
          change iteratedDerivWithin j (fun s'' ↦ DH s'' y + (cd 0 s'' * ∂[0] (H s'') y +
            cd 1 s'' * ∂[1] (H s'') y)) (Icc a b) s' = _
          rw [iteratedDerivWithin_fun_add hs' hU (cw (tDH y))
              ((cw (tprod 0 y)).add (cw (tprod 1 y))),
            iteratedDerivWithin_fun_add hs' hU (cw (tprod 0 y)) (cw (tprod 1 y)), e1, e2, e2]
        have xsm : ∀ i, ContDiff ℝ ∞ (fun y' ↦
            iteratedDerivWithin i (fun s'' ↦ H s'' y') (Icc a b) s') :=
          fun i ↦ Layer.timeRows_mul_fun_aux_xsmooth hab H hH i s' hs'
        have b1 : Analysis.cnorm k' (fun y ↦
            iteratedDerivWithin (j + 1) (fun s'' ↦ H s'' y) (Icc a b) s') ≤
            ENNReal.ofReal (A₀ * Θ ^ (j + 1) * Λ ^ k') := hrows (j + 1) hjJ k' (by omega) s' hs'
        have bterm : ∀ (m : Fin 2), ∀ i ∈ Finset.range (j + 1),
            ContDiff ℝ ∞ (fun y ↦ (j.choose i : ℝ) * (iteratedDerivWithin i (cd m) (Icc a b) s' *
                ∂[m] (fun y' ↦ iteratedDerivWithin (j - i) (fun s'' ↦ H s'' y') (Icc a b) s') y)) ∧
            Analysis.cnorm k' (fun y ↦
              (j.choose i : ℝ) * (iteratedDerivWithin i (cd m) (Icc a b) s' *
                ∂[m] (fun y' ↦ iteratedDerivWithin (j - i) (fun s'' ↦ H s'' y') (Icc a b) s') y)) ≤
              ENNReal.ofReal ((j.choose i : ℝ) *
                (Ξc * Θ ^ (i + 1) * (A₀ * Θ ^ (j - i) * Λ ^ (k' + 1)))) := by
          intro m i hi
          have hi' : i ≤ j := by have := Finset.mem_range.mp hi; omega
          have hpdsm :
              ContDiff ℝ ∞ (∂[m] (fun y' ↦
                iteratedDerivWithin (j - i) (fun s'' ↦ H s'' y') (Icc a b) s')) :=
            contDiff_top_iteratedPartialDeriv (xsm (j - i)) [m]
          have hpdb :
              Analysis.cnorm k' (∂[m] (fun y' ↦
                iteratedDerivWithin (j - i) (fun s'' ↦ H s'' y') (Icc a b) s')) ≤
              ENNReal.ofReal (A₀ * Θ ^ (j - i) * Λ ^ (k' + 1)) := by
            have h1 := Layer.taylor_rem_ball_aux_cnorm_iter k' [m] (fun y' ↦
                iteratedDerivWithin (j - i) (fun s'' ↦ H s'' y') (Icc a b) s')
            exact h1.trans (hrows (j - i) (by omega) (k' + 1) (by omega) s' hs')
          have e : (fun y ↦ (j.choose i : ℝ) * (iteratedDerivWithin i (cd m) (Icc a b) s' *
              ∂[m] (fun y' ↦ iteratedDerivWithin (j - i) (fun s'' ↦ H s'' y') (Icc a b) s') y)) =
              fun y ↦ ((j.choose i : ℝ) * iteratedDerivWithin i (cd m) (Icc a b) s') *
                ∂[m] (fun y' ↦ iteratedDerivWithin (j - i)
                  (fun s'' ↦ H s'' y') (Icc a b) s') y := by
            grind
          rw [e]
          refine ⟨contDiff_const.mul hpdsm,
              (BoussinesqBlowup.Layer.cnorm_const_mul_le_of_le (by positivity) hpdb _).trans
            (ENNReal.ofReal_le_ofReal ?_)⟩
          rw [abs_mul, Nat.abs_cast]
          have := hcb' m i (by omega) s' hs'
          calc (j.choose i : ℝ) * |iteratedDerivWithin i (cd m) (Icc a b) s'| * (A₀ * Θ ^
              (j - i) * Λ ^ (k' + 1))
              ≤ (j.choose i : ℝ) * (Ξc * Θ ^ (i + 1)) *
                (A₀ * Θ ^ (j - i) * Λ ^ (k' + 1)) := by gcongr
            _ = _ := by ring
        have bsum : ∀ m : Fin 2,
            ContDiff ℝ ∞ (fun y ↦ ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * (iteratedDerivWithin i (cd m) (Icc a b) s' *
                ∂[m] (fun y' ↦ iteratedDerivWithin (j - i) (fun s'' ↦ H s'' y') (Icc a b) s') y)) ∧
            Analysis.cnorm k' (fun y ↦ ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * (iteratedDerivWithin i (cd m) (Icc a b) s' *
                ∂[m] (fun y' ↦ iteratedDerivWithin (j - i) (fun s'' ↦ H s'' y') (Icc a b) s') y)) ≤
              ENNReal.ofReal (2 ^ j * Ξc * A₀ * Θ ^ (j + 1) * Λ ^ (k' + 1)) := by
          intro m
          refine ⟨ContDiff.sum fun i hi ↦ (bterm m i hi).1, ?_⟩
          calc _ ≤ ∑ i ∈ Finset.range (j + 1), Analysis.cnorm k' (fun y ↦
              (j.choose i : ℝ) * (iteratedDerivWithin i (cd m) (Icc a b) s' *
                  ∂[m] (fun y' ↦ iteratedDerivWithin (j - i)
                    (fun s'' ↦ H s'' y') (Icc a b) s') y)) :=
                Analysis.cnorm_finset_sum_le k' _ (j + 1) (fun i hi ↦
                  ((bterm m i (Finset.mem_range.mpr hi)).1).of_le
                  (by exact_mod_cast le_top))
            _ ≤ ∑ i ∈ Finset.range (j + 1),
                ENNReal.ofReal ((j.choose i : ℝ) *
                  (Ξc * Θ ^ (i + 1) * (A₀ * Θ ^ (j - i) * Λ ^ (k' + 1)))) :=
                Finset.sum_le_sum fun i hi ↦ (bterm m i hi).2
            _ = ENNReal.ofReal (∑ i ∈ Finset.range (j + 1),
                (j.choose i : ℝ) * (Ξc * Θ ^ (i + 1) * (A₀ * Θ ^ (j - i) * Λ ^ (k' + 1)))) :=
                (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity).symm
            _ = ENNReal.ofReal (2 ^ j * Ξc * A₀ * Θ ^ (j + 1) * Λ ^ (k' + 1)) := by
                congr 1
                have : ∀ i ∈ Finset.range (j + 1),
                    (j.choose i : ℝ) * (Ξc * Θ ^ (i + 1) * (A₀ * Θ ^ (j - i) * Λ ^ (k' + 1))) =
                    (j.choose i : ℝ) * (Ξc * A₀ * Θ ^ (j + 1) * Λ ^ (k' + 1)) := by
                  intro i hi
                  have hi' : i ≤ j := by have := Finset.mem_range.mp hi; omega
                  rw [show Θ ^ (j + 1) = Θ ^ (i + 1) * Θ ^
                      (j - i) by rw [← pow_add]; congr 1; omega]
                  ring
                rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
                have h2 : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
                  exact_mod_cast Nat.sum_range_choose j
                rw [h2]; ring
        rw [efun]
        have hkTop : (k' : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
        refine (Analysis.cnorm_add_le ((xsm (j + 1)).of_le hkTop)
            (((bsum 0).1.add (bsum 1).1).of_le hkTop)).trans ?_
        refine (add_le_add b1
            ((Analysis.cnorm_add_le ((bsum 0).1.of_le hkTop) ((bsum 1).1.of_le hkTop)).trans
          (add_le_add (bsum 0).2 (bsum 1).2))).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hp2 : (2 : ℝ) ^ j ≤ 2 ^ (J + Kx + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        calc A₀ * Θ ^ (j + 1) * Λ ^ k' + (2 ^ j * Ξc * A₀ * Θ ^ (j + 1) * Λ ^ (k' + 1) +
            2 ^ j * Ξc * A₀ * Θ ^ (j + 1) * Λ ^ (k' + 1))
            = A₀ * Θ ^ (j + 1) * Λ ^ k' +
              2 * 2 ^ j * (Ξc * A₀ * Θ ^ (j + 1) * Λ ^ (k' + 1)) := by ring
          _ ≤ A₀ * Θ ^ (j + 1) * Λ ^ k' + 2 * 2 ^ (J + Kx + 1) *
              (Ξc * A₀ * Θ ^ (j + 1) * Λ ^ (k' + 1)) := by gcongr
          _ = A₁ * Θ ^ j * Λ ^ k' := by rw [hA₁]; ring
      have hchain : ∀ x, ∀ s' ∈ Icc a b, derivWithin (fun s'' ↦ H s'' (c s'' + x)) (Icc a b) s' =
          H₁ s' (c s' + x) :=
        fun x s' hs' ↦ timeRows_movingSource_ring_s_cyl_8_aux_chain hab hH hc x s' hs'
      have efun : (fun x ↦ iteratedDerivWithin (n + 1) (fun s' ↦ H s' (c s' + x)) (Icc a b) s) =
          fun x ↦ iteratedDerivWithin n (fun s' ↦ H₁ s' (c s' + x)) (Icc a b) s := by
        funext x
        rw [iteratedDerivWithin_succ']
        exact iteratedDerivWithin_congr (fun s' hs' ↦ hchain x s' hs') hs
      rw [efun]
      have hcb₁ : ∀ i, 1 ≤ i → i ≤ J - 1 → ∀ s' ∈ Icc a b, ∀ m : Fin 2,
          |iteratedDerivWithin i (fun s'' ↦ c s'' m) (Icc a b) s'| ≤ Ξc * Θ ^ i :=
        fun i hi hiJ s' hs' m ↦ hcb i hi (by omega) s' hs' m
      have h := ih H₁ (J - 1) A₁ hA₁0 hH₁s hrows₁ hcb₁ (by omega) k (by omega) s hs
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have hq : (1 + 2 ^ (J - 1 + Kx + 2) * Ξc * Λ) ≤ (1 + 2 ^ (J + Kx + 2) * Ξc * Λ) := by
        have : (2 : ℝ) ^ (J - 1 + Kx + 2) ≤ 2 ^ (J + Kx + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hx : 0 ≤ Ξc * Λ := by positivity
        nlinarith
      calc A₁ * (1 + 2 ^ (J - 1 + Kx + 2) * Ξc * Λ) ^ n * Θ ^ n * Λ ^ k
          ≤ A₁ * (1 + 2 ^ (J + Kx + 2) * Ξc * Λ) ^ n * Θ ^ n * Λ ^ k := by gcongr
        _ = A₀ * (1 + 2 ^ (J + Kx + 2) * Ξc * Λ) ^ (n + 1) * Θ ^ (n + 1) * Λ ^ k := by
          rw [hA₁]; ring

/-- Time rows of a source that moves with the node: `Φ(s, x - xc(s))` is jointly smooth and its
`n`-th time derivative has derivatives of order `|w|` at most `Cc A ((1 + Ξc Λ) Θ) ^ n Λ ^ |w|`. -/
theorem timeRows_movingSource_ring (nt nx : ℕ) : ∃ Cc : ℝ, 0 ≤ Cc ∧
    ∀ {a b : ℝ}, a < b → ∀ (Φ : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Φ z.1 z.2) (Icc a b ×ˢ univ) →
    ∀ (xc : ℝ → R2), ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (A Θ Λ Ξc : ℝ), 0 ≤ A → 0 ≤ Θ → 1 ≤ Λ → 0 ≤ Ξc →
      (∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + nx → ∀ s ∈ Icc a b, ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun σ ↦ Φ σ x) (Icc a b) s) y| ≤
            A * Θ ^ n * Λ ^ w.length) →
      (∀ n, 1 ≤ n → n ≤ nt → ∀ s ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) s‖ ≤ Ξc * Θ ^ n) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Φ z.1 (z.2 - xc z.1)) (Icc a b ×ˢ univ) ∧
      ∀ (n : ℕ) (w : List (Fin 2)), n ≤ nt → n + w.length ≤ nt + nx → ∀ s ∈ Icc a b, ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun σ ↦ Φ σ (x - xc σ)) (Icc a b) s) y| ≤
          Cc * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length := by
  refine ⟨(2 ^ (nt + nx + 2)) ^ nt, by positivity, ?_⟩
  intro a b hab Φ hΦ xc hxc A Θ Λ Ξc hA hΘ hΛ1 hΞc hrows hpath
  have hΛ0 : 0 ≤ Λ := by linarith
  set c : ℝ → R2 := fun s ↦ -xc s with hcdef
  have hc : ContDiffOn ℝ ∞ c (Icc a b) := hxc.neg
  have hfun : ∀ (σ : ℝ) (x : R2), x - xc σ = c σ + x := fun σ x ↦ by
    rw [hcdef]; simp only; rw [neg_add_eq_sub]
  refine ⟨?_, ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (z.1, z.2 - xc z.1)) (Icc a b ×ˢ univ) :=
      contDiffOn_fst.prodMk (contDiffOn_snd.sub (hxc.comp contDiffOn_fst fun z hz ↦ hz.1))
    exact hΦ.comp h1 fun z hz ↦ ⟨hz.1, mem_univ _⟩
  intro n w hn hnw s hs y
  have hrowsC : ∀ j ≤ nt, ∀ k, j + k ≤ nt + nx → ∀ s' ∈ Icc a b,
      Analysis.cnorm k (fun y' ↦ iteratedDerivWithin j (fun s'' ↦ Φ s'' y') (Icc a b) s') ≤
        ENNReal.ofReal (A * Θ ^ j * Λ ^ k) := by
    intro j hj k hk s' hs'
    refine Analysis.cnorm_le_of_forall_le fun v hv z ↦ ?_
    refine (hrows j hj v (by omega) s' hs' z).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ1 hv) (by positivity)
  have hcb : ∀ i, 1 ≤ i → i ≤ nt → ∀ s' ∈ Icc a b, ∀ m : Fin 2,
      |iteratedDerivWithin i (fun s'' ↦ c s'' m) (Icc a b) s'| ≤ Ξc * Θ ^ i := by
    intro i hi hin s' hs' m
    rw [BoussinesqBlowup.Layer.duhamelNodeVec_rows_aux_coord hab c hc m i hs']
    have hneg : iteratedDerivWithin i c (Icc a b) s' = -iteratedDerivWithin i xc (Icc a b) s' := by
      rw [hcdef]
      change iteratedDerivWithin i (-xc) (Icc a b) s' = _
      exact iteratedDerivWithin_neg xc
    rw [hneg]
    have h1 : |(-iteratedDerivWithin i xc (Icc a b) s') m| ≤
        ‖iteratedDerivWithin i xc (Icc a b) s'‖ := by
      rw [show (-iteratedDerivWithin i xc (Icc a b) s') m =
          -((iteratedDerivWithin i xc (Icc a b) s') m) from rfl, abs_neg,
        ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le _ m
    exact h1.trans (hpath i hi hin s' hs')
  have heng := timeRows_movingSource_ring_s_cyl_8_aux_shiftRows hab c hc nx Ξc Θ Λ hΞc hΘ hΛ0 n Φ nt
      A hA hΦ hrowsC hcb hn
    w.length hnw s hs
  have hfn : (fun x ↦ iteratedDerivWithin n (fun σ ↦ Φ σ (x - xc σ)) (Icc a b) s) =
      fun x ↦ iteratedDerivWithin n (fun σ ↦ Φ σ (c σ + x)) (Icc a b) s := by grind
  rw [hfn]
  have h0 : 0 ≤ A * (1 + 2 ^ (nt + nx + 2) * Ξc * Λ) ^ n * Θ ^ n * Λ ^ w.length := by positivity
  refine (Analysis.abs_iterPartial_le_of_cnorm_le h0 heng w le_rfl y).trans ?_
  have hbase : 1 + 2 ^ (nt + nx + 2) * Ξc * Λ ≤ 2 ^ (nt + nx + 2) * (1 + Ξc * Λ) := by
    have h2 : (1 : ℝ) ≤ 2 ^ (nt + nx + 2) := one_le_pow₀ (by norm_num)
    nlinarith
  calc A * (1 + 2 ^ (nt + nx + 2) * Ξc * Λ) ^ n * Θ ^ n * Λ ^ w.length
      ≤ A * (2 ^ (nt + nx + 2) * (1 + Ξc * Λ)) ^ n * Θ ^ n * Λ ^ w.length := by gcongr
    _ = (2 ^ (nt + nx + 2)) ^ n * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length := by
      rw [mul_pow, mul_pow]; ring
    _ ≤ (2 ^ (nt + nx + 2)) ^ nt * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length := by
        gcongr
        · exact one_le_pow₀ (by norm_num)

/-- Time rows of a field read at the moving node: `Ψ(s, xc(s))` is smooth with `n`-th derivative at
most `Cc A ((1 + Ξc Λ) Θ) ^ n`. -/
theorem timeRows_movingPoint_ring (nt : ℕ) : ∃ Cc : ℝ, 0 ≤ Cc ∧
    ∀ {a b : ℝ}, a < b → ∀ (Ψ : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (Icc a b ×ˢ univ) →
    ∀ (xc : ℝ → R2), ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (A Θ Λ Ξc : ℝ), 0 ≤ A → 0 ≤ Θ → 1 ≤ Λ → 0 ≤ Ξc →
      (∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt → ∀ s ∈ Icc a b, ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun σ ↦ Ψ σ x) (Icc a b) s) y| ≤
            A * Θ ^ n * Λ ^ w.length) →
      (∀ n, 1 ≤ n → n ≤ nt → ∀ s ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) s‖ ≤ Ξc * Θ ^ n) →
      ContDiffOn ℝ ∞ (fun s ↦ Ψ s (xc s)) (Icc a b) ∧
      ∀ n ≤ nt, ∀ s ∈ Icc a b,
        |iteratedDerivWithin n (fun σ ↦ Ψ σ (xc σ)) (Icc a b) s| ≤
            Cc * A * ((1 + Ξc * Λ) * Θ) ^ n := by
  obtain ⟨Cc, hCc, h⟩ := timeRows_movingSource_ring nt 0
  refine ⟨Cc, hCc, ?_⟩
  intro a b hab Ψ hΨ xc hxc A Θ Λ Ξc hA hΘ hΛ1 hΞc hrows hpath
  have hpath' : ∀ n, 1 ≤ n → n ≤ nt →
      ∀ s ∈ Icc a b, ‖iteratedDerivWithin n (fun s ↦ -xc s) (Icc a b) s‖ ≤ Ξc * Θ ^ n := by
    intro n hn hnn s hs
    rw [show (fun s ↦ -xc s) = -xc from rfl, iteratedDerivWithin_neg xc, norm_neg]
    exact hpath n hn hnn s hs
  have hrows' : ∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + 0 → ∀ s ∈ Icc a b, ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun σ ↦ Ψ σ x) (Icc a b) s) y| ≤
          A * Θ ^ n * Λ ^ w.length :=
    fun n hn w hw ↦ hrows n hn w (by omega)
  obtain ⟨hsm, hb⟩ := h hab Ψ hΨ (fun s ↦ -xc s) hxc.neg A Θ Λ Ξc hA hΘ hΛ1 hΞc hrows' hpath'
  have hfun : ∀ σ, Ψ σ (xc σ) = Ψ σ ((0 : R2) - -xc σ) := fun σ ↦ by simp
  refine ⟨?_, fun n hn s hs ↦ ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc a b) :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    exact (hsm.comp h1 fun s hs ↦ ⟨hs, mem_univ _⟩).congr fun σ _ ↦ hfun σ
  · have h2 := hb n [] hn (by simpa using hn) s hs 0
    simp only [iteratedPartialDeriv_word, List.length_nil, pow_zero, mul_one] at h2
    rw [show (fun σ ↦ Ψ σ (xc σ)) = fun σ ↦ Ψ σ ((0 : R2) - -xc σ) from funext hfun]
    exact h2

/-- Iterated time derivatives of a jointly smooth vorticity supported in the closed ball of radius
`R₀` are jointly smooth and supported there. -/
private theorem KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_dfam {a b R₀ : ℝ} (hab : a < b)
    (Om : ℝ → R2 → ℝ)
    (hOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Icc a b ×ˢ univ))
    (hsupp : ∀ t ∈ Icc a b, tsupport (Om t) ⊆ Metric.closedBall (0 : R2) R₀) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ iteratedDerivWithin n (fun s ↦ Om s z.2) (Icc a b) z.1)
      (Icc a b ×ˢ univ) ∧
    ∀ t ∈ Icc a b, tsupport (fun y ↦ iteratedDerivWithin n (fun s ↦ Om s y) (Icc a b) t) ⊆
      Metric.closedBall (0 : R2) R₀ := by
  refine ⟨Kit.contDiffOn_iteratedDerivWithin_slice_fst a b hab (fun z ↦ Om z.1 z.2)
      hOm n, fun t ht ↦ ?_⟩
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  by_contra hx'
  refine hx (iteratedDerivWithin_eq_zero_of_eqOn_zero ht n fun s hs ↦ ?_)
  exact image_eq_zero_of_notMem_tsupport fun h' ↦ hx' (hsupp s hs h')

/-- Shifting time by `a` commutes with the derivative within the window. -/
private theorem KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_shift {a b : ℝ} (hab : a < b)
    (φ : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Ico a b)
    (hφ : DifferentiableWithinAt ℝ φ (Icc a b) t) :
    derivWithin (fun τ ↦ φ (a + τ)) (Ici 0) (t - a) = derivWithin φ (Icc a b) t := by
  have hs : t - a ∈ Icc 0 (b - a) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e1 : derivWithin (fun τ ↦ φ (a + τ)) (Ici 0) (t - a) =
      derivWithin (fun τ ↦ φ (a + τ)) (Icc 0 (b - a)) (t - a) := by
    apply derivWithin_congr_set
    have hlt : t - a < b - a := by linarith [ht.2]
    filter_upwards [Iio_mem_nhds hlt] with τ hτ
    simp only [mem_Ici, mem_Icc, mem_Iio, eq_iff_iff] at hτ ⊢
    exact ⟨fun h1 ↦ ⟨h1, le_of_lt hτ⟩, fun h2 ↦ h2.1⟩
  rw [e1]
  have hφ' : HasDerivWithinAt φ (derivWithin φ (Icc a b) t) (Icc a b) (a + (t - a)) := by
    rw [add_sub_cancel]; exact hφ.hasDerivWithinAt
  have hid : HasDerivWithinAt (fun τ : ℝ ↦ a + τ) 1 (Icc 0 (b - a)) (t - a) :=
    (hasDerivWithinAt_id _ _).const_add a
  have hcomp := hφ'.scomp (t - a) hid (fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hcomp' : HasDerivWithinAt (fun τ ↦ φ (a + τ)) (derivWithin φ (Icc a b) t)
      (Icc 0 (b - a)) (t - a) := by
    simpa [Function.comp_def, one_smul] using hcomp
  exact hcomp'.derivWithin (uniqueDiffOn_Icc (by linarith) _ hs)

/-- The velocity law commutes with iterated time derivatives on the half-plane, for vorticities
supported in a fixed disc. -/
private theorem KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_Kcomm (r₀ : ℝ) (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts r₀ K)
    {a b R₀ : ℝ} (hab : a < b) (hR : R₀ < r₀) :
    ∀ (n : ℕ) (Om : ℝ → R2 → ℝ), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ t ∈ Icc a b, tsupport (Om t) ⊆ Metric.closedBall (0 : R2) R₀) →
      ∀ t ∈ Icc a b, ∀ y ∈ Ring3D.halfPlane r₀, ∀ m : Fin 2,
        iteratedDerivWithin n (fun s ↦ K (Om s) y m) (Icc a b) t =
          K (fun y' ↦ iteratedDerivWithin n (fun s ↦ Om s y') (Icc a b) t) y m := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have h1 : ∀ (Om : ℝ → R2 → ℝ), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ t ∈ Icc a b, tsupport (Om t) ⊆ Metric.closedBall (0 : R2) R₀) →
      ∀ t ∈ Icc a b, ∀ y ∈ Ring3D.halfPlane r₀, ∀ m : Fin 2,
        derivWithin (fun s ↦ K (Om s) y m) (Icc a b) t =
          K (fun y' ↦ derivWithin (fun s ↦ Om s y') (Icc a b) t) y m := by
    intro Om hOm hsupp
    obtain ⟨hOm1, hsupp1⟩ := KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_dfam hab Om hOm hsupp 1
    simp only [iteratedDerivWithin_one] at hOm1 hsupp1
    have hW := pjw_s_pot_6_aux2_K_closed_era r₀ K hK a b R₀ hab hR Om hOm hsupp
    have hW1 := pjw_s_pot_6_aux2_K_closed_era r₀ K hK a b R₀ hab hR _ hOm1 hsupp1
    have hslW : ∀ y ∈ Ring3D.halfPlane r₀, ∀ m : Fin 2,
        ContDiffOn ℝ ∞ (fun s ↦ K (Om s) y m) (Icc a b) := by
      intro y hy m
      have hc :=
        hW.comp (contDiffOn_id.prodMk contDiffOn_const : ContDiffOn ℝ ∞
            (fun s : ℝ ↦ (s, y)) (Icc a b))
        (fun s hs ↦ ⟨hs, hy⟩)
      exact (contDiffOn_euclidean.1 hc) m
    have hslW1 : ∀ y ∈ Ring3D.halfPlane r₀, ∀ m : Fin 2,
        ContDiffOn ℝ ∞ (fun s ↦ K (fun y' ↦ derivWithin (fun s ↦ Om s y') (Icc a b) s) y m)
          (Icc a b) := by
      intro y hy m
      have hc :=
        hW1.comp (contDiffOn_id.prodMk contDiffOn_const : ContDiffOn ℝ ∞
            (fun s : ℝ ↦ (s, y)) (Icc a b))
        (fun s hs ↦ ⟨hs, hy⟩)
      exact (contDiffOn_euclidean.1 hc) m
    have hslOm : ∀ y' : R2, ContDiffOn ℝ ∞ (fun s ↦ Om s y') (Icc a b) :=
      fun y' ↦ Layer.timeRows_mul_fun_aux_tslice hab Om hOm y'
    have hmap1 : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ (a + z.1, z.2)) :=
      (contDiff_const.add contDiff_fst).prodMk contDiff_snd
    have hOmS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om (a + z.1) z.2) (Ico 0 (b - a) ×ˢ univ) := by
      refine hOm.comp hmap1.contDiffOn ?_
      intro z hz
      exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, mem_univ _⟩
    have hsS : ∀ s ∈ Ico 0 (b - a), tsupport (Om (a + s)) ⊆ Metric.closedBall (0 : R2) R₀ :=
      fun s hs ↦
      hsupp (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hpar := (hK.param (b - a) R₀ hR (fun s ↦ Om (a + s)) hOmS hsS).2
    have hIco : ∀ t ∈ Ico a b, ∀ y ∈ Ring3D.halfPlane r₀, ∀ m : Fin 2,
        derivWithin (fun s ↦ K (Om s) y m) (Icc a b) t =
          K (fun y' ↦ derivWithin (fun s ↦ Om s y') (Icc a b) t) y m := by
      intro t ht y hy m
      have htc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
      have hs : t - a ∈ Ico 0 (b - a) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h := hpar (t - a) hs y hy m
      unfold pdt at h
      have eL : derivWithin (fun τ ↦ K (Om (a + τ)) y m) (Ici 0) (t - a) =
          derivWithin (fun s ↦ K (Om s) y m) (Icc a b) t :=
        KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_shift hab (fun s ↦ K (Om s) y m) ht
          (((hslW y hy m) t htc).differentiableWithinAt (by simp))
      have eR : (fun y' ↦ derivWithin (fun τ ↦ Om (a + τ) y') (Ici 0) (t - a)) =
          fun y' ↦ derivWithin (fun s ↦ Om s y') (Icc a b) t := by
        funext y'
        exact KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_shift hab (fun s ↦ Om s y') ht
          (((hslOm y') t htc).differentiableWithinAt (by simp))
      rw [← eL, h, eR]
    intro t ht y hy m
    rcases lt_or_ge t b with hlt | hge
    · exact hIco t ⟨ht.1, hlt⟩ y hy m
    · have htb : t = b := le_antisymm ht.2 hge
      rw [htb]
      have hbm : b ∈ Icc a b := right_mem_Icc.2 hab.le
      have hfc : ContinuousWithinAt (fun s ↦
          derivWithin (fun s ↦ K (Om s) y m) (Icc a b) s) (Icc a b) b :=
        ((hslW y hy m).continuousOn_derivWithin hU (by simp)) b hbm
      have hgc : ContinuousWithinAt (fun s ↦
          K (fun y' ↦ derivWithin (fun s ↦ Om s y') (Icc a b) s) y m) (Icc a b) b :=
        (hslW1 y hy m).continuousOn b hbm
      have hne : (𝓝[Ioo a b] b).NeBot := by
        refine mem_closure_iff_nhdsWithin_neBot.mp ?_
        rw [closure_Ioo hab.ne]; exact hbm
      have hf' := hfc.tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
      have hg' := hgc.tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
      have heq : (fun s ↦ derivWithin (fun s ↦ K (Om s) y m) (Icc a b) s) =ᶠ[𝓝[Ioo a b] b]
          fun s ↦ K (fun y' ↦ derivWithin (fun s ↦ Om s y') (Icc a b) s) y m :=
        eventually_nhdsWithin_of_forall fun s hs ↦ hIco s ⟨hs.1.le, hs.2⟩ y hy m
      exact tendsto_nhds_unique (hf'.congr' heq) hg'
  intro n
  induction n with
  | zero =>
    intro Om _ _ t _ y _ m
    simp only [iteratedDerivWithin_zero]
  | succ n ih =>
    intro Om hOm hsupp t ht y hy m
    obtain ⟨hOmn, hsuppn⟩ := KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_dfam hab Om hOm hsupp n
    rw [iteratedDerivWithin_succ]
    have heq : EqOn (iteratedDerivWithin n (fun s ↦ K (Om s) y m) (Icc a b))
        (fun s ↦ K (fun y' ↦ iteratedDerivWithin n (fun s ↦ Om s y') (Icc a b) s) y m) (Icc a b) :=
      fun s hs ↦ ih Om hOm hsupp s hs y hy m
    rw [derivWithin_congr heq (heq ht), h1 _ hOmn hsuppn t ht y hy m]
    have hfun :
        (fun y' ↦ derivWithin (fun s ↦
          iteratedDerivWithin n (fun s ↦ Om s y') (Icc a b) s) (Icc a b) t) =
        fun y' ↦ iteratedDerivWithin (n + 1) (fun s ↦ Om s y') (Icc a b) t := by
      funext y'; rw [iteratedDerivWithin_succ]
    rw [hfun]

/-- Time rows of the velocity law: the `n`-th time derivative of `K(Ω)` has `C^k` norm on the
half-plane at most `C` times that of the `n`-th time derivative of `Ω`. -/
private theorem KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_Krows (r₀ : ℝ) (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts r₀ K)
    {R₀ : ℝ} (hR : R₀ < r₀) (k : ℕ) : ∃ C : ℝ≥0, ∀ {a b : ℝ}, a < b → ∀ Om : ℝ → R2 → ℝ,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ t ∈ Icc a b, tsupport (Om t) ⊆ Metric.closedBall (0 : R2) R₀) →
      ∀ (n : ℕ), ∀ t ∈ Icc a b, ∀ m : Fin 2,
        Analysis.cnormOn (Ring3D.halfPlane r₀) k (fun y ↦
          iteratedDerivWithin n (fun s ↦ K (Om s) y m) (Icc a b) t) ≤
          C * Analysis.cnorm k (fun y ↦ iteratedDerivWithin n (fun s ↦ Om s y) (Icc a b) t) := by
  obtain ⟨C, hC⟩ := hK.cbound R₀ hR k
  refine ⟨C, ?_⟩
  intro a b hab Om hOm hsupp n t ht m
  obtain ⟨_, hsuppn⟩ := KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_dfam hab Om hOm hsupp n
  have hsm : ContDiff ℝ ∞ (fun y ↦ iteratedDerivWithin n (fun s ↦ Om s y) (Icc a b) t) :=
    Layer.timeRows_mul_fun_aux_xsmooth hab Om hOm n t ht
  have hcpt : HasCompactSupport (fun y ↦ iteratedDerivWithin n (fun s ↦ Om s y) (Icc a b) t) :=
    (isCompact_closedBall (0 : R2) R₀).of_isClosed_subset (isClosed_tsupport _) (hsuppn t ht)
  have hb := hC _ ⟨hsm, hcpt, hsuppn t ht⟩ m
  rw [BoussinesqBlowup.cnorm, Analysis.cnormOn_univ] at hb
  have heq : EqOn (fun y ↦ iteratedDerivWithin n (fun s ↦ K (Om s) y m) (Icc a b) t)
      (fun y ↦ K (fun y' ↦ iteratedDerivWithin n (fun s ↦ Om s y') (Icc a b) t) y m)
        (Ring3D.halfPlane r₀) :=
    fun y hy ↦ KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_Kcomm r₀ K hK hab hR n Om hOm
      hsupp t ht y hy m
  rw [BoussinesqBlowup.Evolution.cnormOn_congr (Ring3D.s_cyl_4_aux_ce_open r₀) heq k]
  exact hb

/-- `Ω / r` is jointly smooth and supported in the closed ball of radius `R₀`. -/
private theorem KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_divSmooth {r₀ a b R₀ : ℝ} (hR : R₀ < r₀)
    (Om : ℝ → R2 → ℝ)
    (hOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Icc a b ×ˢ univ))
    (hsupp : ∀ t ∈ Icc a b, tsupport (Om t) ⊆ Metric.closedBall (0 : R2) R₀) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2 / Ring3D.rr r₀ z.2) (Icc a b ×ˢ univ) ∧
    ∀ t ∈ Icc a b, tsupport (fun y ↦ Om t y / Ring3D.rr r₀ y) ⊆ Metric.closedBall (0 : R2) R₀ := by
  constructor
  · intro z hz
    by_cases hr : Ring3D.rr r₀ z.2 ≠ 0
    · have hrr : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ Ring3D.rr r₀ z.2) := by
        unfold Ring3D.rr; fun_prop
      exact (hOm z hz).div hrr.contDiffAt.contDiffWithinAt hr
    · push Not at hr
      have hout : z.2 ∉ Metric.closedBall (0 : R2) R₀ := by
        intro hin
        have h1 : |z.2 1| ≤ ‖z.2‖ := by
          have := PiLp.norm_apply_le z.2 1
          simpa [Real.norm_eq_abs] using this
        have h2 : ‖z.2‖ ≤ R₀ := by simpa using hin
        have h3 : z.2 1 = -r₀ := by unfold Ring3D.rr at hr; linarith
        rw [h3, abs_neg] at h1
        have : |r₀| ≤ R₀ := h1.trans h2
        linarith [le_abs_self r₀]
      have hV : (Metric.closedBall (0 : R2) R₀)ᶜ ∈ 𝓝 z.2 :=
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds hout
      have hzero : (fun z : ℝ × R2 ↦ Om z.1 z.2 / Ring3D.rr r₀ z.2) =ᶠ[𝓝[Icc a b ×ˢ univ] z]
          fun _ ↦ 0 := by
        have hA : ∀ᶠ w in 𝓝[Icc a b ×ˢ univ] z, w ∈ Icc a b ×ˢ (univ : Set R2) :=
          self_mem_nhdsWithin
        have hB : ∀ᶠ w in 𝓝[Icc a b ×ˢ univ] z, w ∈ Prod.snd ⁻¹' (Metric.closedBall (0 : R2) R₀)ᶜ :=
          mem_nhdsWithin_of_mem_nhds (continuousAt_snd.preimage_mem_nhds hV)
        have h2 : ∀ᶠ w in 𝓝[Icc a b ×ˢ univ] z, w.1 ∈ Icc a b ∧
            w.2 ∈ (Metric.closedBall (0 : R2) R₀)ᶜ :=
          (hA.and hB).mono fun w hw ↦ ⟨hw.1.1, hw.2⟩
        refine h2.mono fun w hw ↦ ?_
        have : Om w.1 w.2 = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ hw.2 (hsupp w.1 hw.1 h')
        simp only [this, zero_div]
      exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero (by grind)
  · intro t ht
    refine (Layer.tsupport_subset_tsupport_of_eq_zero (g := Om t) fun y hy ↦ ?_).trans (hsupp t ht)
    rw [image_eq_zero_of_notMem_tsupport hy, zero_div]

/-- The same time rows for the velocity law applied to `Ω / r`. -/
private theorem KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_KrowsDiv (r₀ : ℝ)
    (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts r₀ K)
    {R₀ : ℝ} (hR : R₀ < r₀) (k : ℕ) : ∃ C : ℝ≥0, ∀ {a b : ℝ}, a < b → ∀ Om : ℝ → R2 → ℝ,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ t ∈ Icc a b, tsupport (Om t) ⊆ Metric.closedBall (0 : R2) R₀) →
      ∀ (n : ℕ), ∀ t ∈ Icc a b, ∀ m : Fin 2,
        Analysis.cnormOn (Ring3D.halfPlane r₀) k
            (fun y ↦ iteratedDerivWithin n (fun s ↦
              K (fun y' ↦ Om s y' / Ring3D.rr r₀ y') y m) (Icc a b) t) ≤
          C * Analysis.cnorm k (fun y ↦ iteratedDerivWithin n (fun s ↦ Om s y) (Icc a b) t) := by
  obtain ⟨C, hC⟩ := hK.cbound_div R₀ hR k
  refine ⟨C, ?_⟩
  intro a b hab Om hOm hsupp n t ht m
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨hOd, hsd⟩ := KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_divSmooth (a := a)
      (b := b) hR Om hOm hsupp
  obtain ⟨_, hsuppn⟩ := KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_dfam hab Om hOm hsupp n
  have hsm : ContDiff ℝ ∞ (fun y ↦ iteratedDerivWithin n (fun s ↦ Om s y) (Icc a b) t) :=
    Layer.timeRows_mul_fun_aux_xsmooth hab Om hOm n t ht
  have hcpt : HasCompactSupport (fun y ↦ iteratedDerivWithin n (fun s ↦ Om s y) (Icc a b) t) :=
    (isCompact_closedBall (0 : R2) R₀).of_isClosed_subset (isClosed_tsupport _) (hsuppn t ht)
  have hb := hC _ ⟨hsm, hcpt, hsuppn t ht⟩ m
  rw [BoussinesqBlowup.cnorm, Analysis.cnormOn_univ] at hb
  have hdiv : ∀ y' : R2, iteratedDerivWithin n (fun s ↦ Om s y' / Ring3D.rr r₀ y') (Icc a b) t =
      iteratedDerivWithin n (fun s ↦ Om s y') (Icc a b) t / Ring3D.rr r₀ y' := by
    intro y'
    have hsl : ContDiffWithinAt ℝ n (fun s ↦ Om s y') (Icc a b) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab Om hOm y') t ht).of_le (by exact_mod_cast le_top)
    have e : (fun s ↦ Om s y' / Ring3D.rr r₀ y') = fun s ↦ (Ring3D.rr r₀ y')⁻¹ * Om s y' := by cas
    rw [e, iteratedDerivWithin_const_mul ht hU _ hsl, div_eq_inv_mul]
  have heq :
      EqOn (fun y ↦ iteratedDerivWithin n (fun s ↦
        K (fun y' ↦ Om s y' / Ring3D.rr r₀ y') y m) (Icc a b) t)
      (fun y ↦
        K (fun y' ↦ iteratedDerivWithin n (fun s ↦ Om s y') (Icc a b) t / Ring3D.rr r₀ y') y m)
      (Ring3D.halfPlane r₀) := by
    intro y hy
    have h1 := KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_Kcomm r₀ K hK hab hR n (fun s y' ↦
        Om s y' / Ring3D.rr r₀ y') hOd hsd t ht y hy m
    change iteratedDerivWithin n (fun s ↦ K (fun y' ↦ Om s y' / Ring3D.rr r₀ y') y m)
        (Icc a b) t = _
    rw [h1]
    have hfun : (fun y' ↦ iteratedDerivWithin n (fun s ↦ Om s y' / Ring3D.rr r₀ y') (Icc a b) t) =
        fun y' ↦ iteratedDerivWithin n (fun s ↦ Om s y') (Icc a b) t / Ring3D.rr r₀ y' :=
          funext hdiv
    rw [hfun]
  rw [BoussinesqBlowup.Evolution.cnormOn_congr (Ring3D.s_cyl_4_aux_ce_open r₀) heq k]
  exact hb

/-- A smooth compactly supported bump equal to 1 near the core disc, supported in the disc of radius
`2 R₀` inside the half-plane. -/
theorem KN_movingNode_siteGrad_rows_s_cyl_4_aux_bump (rg : RingGeom) :
    ∃ χ : R2 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ Metric.closedBall (0 : R2) (2 * rg.R₀) ∧
    (∀ y ∈ Metric.closedBall (0 : R2) rg.R₀, χ y = 1) ∧
    (∀ y ∈ Metric.ball (0 : R2) rg.R₀, χ =ᶠ[𝓝 y] fun _ ↦ 1) ∧
    tsupport χ ⊆ Ring3D.halfPlane rg.r₀ := by
  have hR := rg.R₀_pos
  let χ : ContDiffBump (0 : R2) := ⟨rg.R₀, 2 * rg.R₀, hR, by linarith⟩
  have hts : tsupport χ ⊆ Metric.closedBall (0 : R2) (2 * rg.R₀) := by
    rw [χ.tsupport_eq]
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, hts, fun y hy ↦
      χ.one_of_mem_closedBall hy, fun y hy ↦ ?_, ?_⟩
  · filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  · intro y hy
    have h1 := hts hy
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |y 1| ≤ ‖y‖ := by have := PiLp.norm_apply_le y 1; simpa [Real.norm_eq_abs] using this
    have h3 := rg.R₀_le
    change -rg.r₀ < y 1
    have := (abs_le.mp h2).1
    linarith

/-- The bump times a jointly smooth velocity on the half-plane is jointly smooth on the plane. -/
theorem KN_movingNode_siteGrad_rows_s_cyl_4_aux_glob {r₀ a b : ℝ} {Kd : ℝ → R2 → R2}
    (hKd : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Kd z.1 z.2) (Icc a b ×ˢ Ring3D.halfPlane r₀))
    {χ : R2 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχH : tsupport χ ⊆ Ring3D.halfPlane r₀) (m : Fin 2) :
    Layer.EnvSmooth (Icc a b) (fun s y ↦ χ y * Kd s y m) := by
  have hH : IsOpen (Ring3D.halfPlane r₀) := Ring3D.s_cyl_4_aux_ce_open r₀
  rintro ⟨s₀, y₀⟩ hz
  by_cases hy : y₀ ∈ Ring3D.halfPlane r₀
  · have hm : ContDiffWithinAt ℝ ∞ (fun z : ℝ × R2 ↦ χ z.2 * Kd z.1 z.2 m)
        (Icc a b ×ˢ Ring3D.halfPlane r₀) (s₀, y₀) := by
      have h1 : ContDiffWithinAt ℝ ∞ (fun z : ℝ × R2 ↦ Kd z.1 z.2 m)
          (Icc a b ×ˢ Ring3D.halfPlane r₀) (s₀, y₀) :=
        (contDiffWithinAt_euclidean.mp (hKd (s₀, y₀) ⟨hz.1, hy⟩)) m
      exact (hχ.comp contDiff_snd).contDiffAt.contDiffWithinAt.mul h1
    refine hm.mono_of_mem_nhdsWithin ?_
    rw [nhdsWithin_prod_eq]
    exact Filter.prod_mem_prod self_mem_nhdsWithin (by rw [nhdsWithin_univ]; exact hH.mem_nhds hy)
  · have hz2 : y₀ ∉ tsupport χ := fun hh ↦ hy (hχH hh)
    have hev : (fun w : ℝ × R2 ↦ χ w.2 * Kd w.1 w.2 m) =ᶠ[𝓝 (s₀, y₀)] fun _ ↦ 0 := by
      have ho : IsOpen ((tsupport χ)ᶜ) := (isClosed_tsupport χ).isOpen_compl
      filter_upwards [(ho.preimage continuous_snd).mem_nhds hz2] with w hw
      have : χ w.2 = 0 := image_eq_zero_of_notMem_tsupport hw
      simp [this]
    exact (contDiffWithinAt_const.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) (by
      have : χ y₀ = 0 := image_eq_zero_of_notMem_tsupport hz2; simp [this]))

/-- Pointwise time rows of the bumped velocity law of `F / r` from `C^k` time rows `B` of `F`:
`C aχ B`. -/
private theorem KN_movingNode_siteGrad_rows_s_cyl_4_aux_rows0 (r₀ : ℝ) (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts r₀ K)
    {R₀ : ℝ} (hR : R₀ < r₀) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (F : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ t ∈ Icc a b, tsupport (F t) ⊆ Metric.closedBall (0 : R2) R₀) →
    ∀ (χ : R2 → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Ring3D.halfPlane r₀ → ∀ (aχ : ℝ), 0 ≤ aχ →
      (∀ k' ≤ k, Analysis.cnorm k' χ ≤ ENNReal.ofReal aχ) →
    ∀ (n : ℕ), ∀ s ∈ Icc a b, ∀ (m : Fin 2) (B : ℝ), 0 ≤ B →
      Analysis.cnorm k (fun y ↦ iteratedDerivWithin n (fun σ ↦ F σ y) (Icc a b) s) ≤
        ENNReal.ofReal B →
      ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
        |iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin n
            (fun σ ↦ χ y * K (fun y' ↦ F σ y' / Ring3D.rr r₀ y') y m) (Icc a b) s) y| ≤
              C * aχ * B := by
  obtain ⟨Cd, hCd⟩ := KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_KrowsDiv r₀ K hK hR k
  refine ⟨2 ^ k * Cd, by positivity, ?_⟩
  intro a b hab F hF hFs χ hχ hχH aχ haχ hχb n s hs m B hB hFB w hw y
  have hH : IsOpen (Ring3D.halfPlane r₀) := Ring3D.s_cyl_4_aux_ce_open r₀
  set Kn : R2 → ℝ := fun y ↦
      iteratedDerivWithin n (fun σ ↦ K (fun y' ↦ F σ y' / Ring3D.rr r₀ y') y m) (Icc a b) s with hKn
  have hfun :
      (fun y ↦ iteratedDerivWithin n (fun σ ↦
        χ y * K (fun y' ↦ F σ y' / Ring3D.rr r₀ y') y m) (Icc a b) s) =
      fun y ↦ χ y * Kn y := by cas
  rw [hfun]
  obtain ⟨_, hFds⟩ := KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_dfam hab F hF hFs n
  set Fn : R2 → ℝ := fun y' ↦ iteratedDerivWithin n (fun σ ↦ F σ y') (Icc a b) s with hFn
  have hFn_s : ContDiff ℝ ∞ Fn := Layer.timeRows_mul_fun_aux_xsmooth hab F hF n s hs
  have hFn_supp : tsupport Fn ⊆ Metric.closedBall (0 : R2) R₀ := hFds s hs
  have hsrc : (fun y' ↦ iteratedDerivWithin n (fun σ ↦ F σ y' / Ring3D.rr r₀ y') (Icc a b) s) =
      fun y' ↦ Fn y' / Ring3D.rr r₀ y' := by cas
  obtain ⟨hOd, hOds⟩ := KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_divSmooth (a := a)
      (b := b) hR F hF hFs
  have hEq : EqOn Kn (fun y ↦ K (fun y' ↦ Fn y' / Ring3D.rr r₀ y') y m) (Ring3D.halfPlane r₀) := by
    intro y hy
    have h1 := KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_Kcomm r₀ K hK hab hR n
      (fun σ y' ↦ F σ y' / Ring3D.rr r₀ y') hOd hOds s hs y hy m
    rw [hKn]
    change iteratedDerivWithin n (fun σ ↦ K (fun y' ↦ F σ y' / Ring3D.rr r₀ y') y m) (Icc a b) s = _
    rw [h1, hsrc]
  have hsrc_s : ContDiff ℝ ∞ (fun y' ↦ Fn y' / Ring3D.rr r₀ y') := by
    have h1 := (KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_divSmooth (a := a)
        (b := b) hR (fun _ y ↦ Fn y)
      ((hFn_s.comp contDiff_snd).contDiffOn) (fun _ _ ↦ hFn_supp)).1
    have h2 : ContDiffOn ℝ ∞ (fun y' : R2 ↦ Fn y' / Ring3D.rr r₀ y') univ := by
      have hmap : ContDiff ℝ ∞ (fun y' : R2 ↦ ((a : ℝ), y')) := contDiff_const.prodMk contDiff_id
      refine (h1.comp hmap.contDiffOn fun y' _ ↦
          ⟨left_mem_Icc.mpr hab.le, mem_univ _⟩).congr fun y' _ ↦ rfl
    exact contDiffOn_univ.mp h2
  have hsrc_ts : tsupport (fun y' ↦ Fn y' / Ring3D.rr r₀ y') ⊆ Metric.closedBall (0 : R2) R₀ := by
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    by_contra hy'
    apply hy
    have : Fn y = 0 := image_eq_zero_of_notMem_tsupport fun hh ↦ hy' (hFn_supp hh)
    simp [this]
  have hballH : Metric.closedBall (0 : R2) R₀ ⊆ Ring3D.halfPlane r₀ := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have h2 : |y 1| ≤ ‖y‖ := by have := PiLp.norm_apply_le y 1; simpa [Real.norm_eq_abs] using this
    change -r₀ < y 1
    have := (abs_le.mp h2).1
    linarith
  have hadm : Ring3D.AdmSrc r₀ (fun y' ↦ Fn y' / Ring3D.rr r₀ y') :=
    ⟨hsrc_s, IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) R₀)
      (isClosed_tsupport _) hsrc_ts,
      hsrc_ts.trans hballH⟩
  have hKsm : ContDiffOn ℝ ∞ (fun y ↦ K (fun y' ↦ Fn y' / Ring3D.rr r₀ y') y m)
      (Ring3D.halfPlane r₀) :=
    contDiffOn_euclidean.mp (hK.smooth _ hadm) m
  have hχH' : Analysis.cnormOn (Ring3D.halfPlane r₀) k χ ≤ ENNReal.ofReal aχ :=
    (Analysis.cnormOn_mono_set (Set.subset_univ _) k χ).trans
      ((Analysis.cnormOn_univ k χ).le.trans (hχb k le_rfl))
  have hKb : Analysis.cnormOn (Ring3D.halfPlane r₀) k (fun y ↦
      K (fun y' ↦ Fn y' / Ring3D.rr r₀ y') y m) ≤
      ENNReal.ofReal ((Cd : ℝ) * B) := by
    rw [← BoussinesqBlowup.Evolution.cnormOn_congr hH hEq k]
    refine (hCd hab F hF hFs n s hs m).trans ?_
    rw [ENNReal.ofReal_mul Cd.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right hFB _
  have hprodEq : EqOn (fun y ↦ χ y * Kn y) (fun y ↦ χ y * K (fun y' ↦ Fn y' / Ring3D.rr r₀ y') y m)
      (Ring3D.halfPlane r₀) := fun y hy ↦ by simp only [hEq hy]
  have hprod : Analysis.cnormOn (Ring3D.halfPlane r₀) k (fun y ↦ χ y * Kn y) ≤
      ENNReal.ofReal (2 ^ k * aχ * (Cd * B)) := by
    rw [BoussinesqBlowup.Evolution.cnormOn_congr hH hprodEq k]
    exact BoussinesqBlowup.Evolution.cnormOn_mul_le hH hχ.contDiffOn hKsm haχ
        (by positivity) hχH' hKb
  by_cases hy : y ∈ Ring3D.halfPlane r₀
  · have := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (by positivity) hprod w hw y hy
    calc |iteratedPartialDeriv w (fun y ↦ χ y * Kn y) y| ≤ 2 ^ k * aχ * (Cd * B) := this
      _ = 2 ^ k * Cd * aχ * B := by ring
  · have hts : tsupport (fun y ↦ χ y * Kn y) ⊆ Ring3D.halfPlane r₀ := by
      refine (closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport χ)).trans hχH
      by_contra hz'
      exact hz (by simp [image_eq_zero_of_notMem_tsupport hz'])
    have hy' : y ∉ tsupport (iteratedPartialDeriv w (fun y ↦ χ y * Kn y)) :=
      fun hh ↦ hy (hts ((tsupport_iteratedPartialDeriv_subset w _) hh))
    rw [image_eq_zero_of_notMem_tsupport hy', abs_zero]
    positivity

/-- Time rows of the node gradient of `KN T`, for any operator `T` that maps smooth sources
supported in the ball of radius `R₀` to fields smooth on the half plane and obeys the cut-off rows
bound. -/
private theorem KN_movingNode_siteGrad_rows_of_op (rg : RingGeom) (T : (R2 → ℝ) → R2 → R2)
    (hTs : ∀ {a b : ℝ}, a < b → ∀ (F : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ t ∈ Icc a b, tsupport (F t) ⊆ Metric.closedBall (0 : R2) rg.R₀) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T (F z.1) z.2) (Icc a b ×ˢ Ring3D.halfPlane rg.r₀))
    (hT0 : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a b : ℝ}, a < b → ∀ (F : ℝ → R2 → ℝ),
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) →
        (∀ t ∈ Icc a b, tsupport (F t) ⊆ Metric.closedBall (0 : R2) rg.R₀) →
      ∀ (χ : R2 → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Ring3D.halfPlane rg.r₀ → ∀ (aχ : ℝ), 0 ≤ aχ →
        (∀ k' ≤ k, Analysis.cnorm k' χ ≤ ENNReal.ofReal aχ) →
      ∀ (n : ℕ), ∀ s ∈ Icc a b, ∀ (m : Fin 2) (B : ℝ), 0 ≤ B →
        Analysis.cnorm k (fun y ↦ iteratedDerivWithin n (fun σ ↦ F σ y) (Icc a b) s) ≤
          ENNReal.ofReal B →
        ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
          |iteratedPartialDeriv w (fun y ↦
              iteratedDerivWithin n (fun σ ↦ χ y * T (F σ) y m) (Icc a b) s) y| ≤
            C * aχ * B)
    (nt : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ s ∈ Icc a b, rg.NodeOK (xc s)) →
              ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (h : ℝ → R2 → ℝ) (ℓ' : ℝ), 0 < ℓ' → ℓ' ≤ rg.R₀ / 2 →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ h z.1 z.2) (Icc a b ×ˢ univ) →
              (∀ s ∈ Icc a b, tsupport (h s) ⊆ Metric.ball (0 : R2) ℓ') →
    ∀ (A Θ Λ Ξc : ℝ), 0 ≤ A → 0 ≤ Θ → 1 ≤ Λ → 0 ≤ Ξc →
      (∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + 2 → ∀ s ∈ Icc a b, ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun σ ↦ h σ x) (Icc a b) s) y| ≤
            A * Θ ^ n * Λ ^ w.length) →
      (∀ n, 1 ≤ n → n ≤ nt → ∀ s ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) s‖ ≤ Ξc * Θ ^ n) →
      ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (fun x ↦ KN T (xc s) (h s) x) 0) (Icc a b) ∧
      ∀ n ≤ nt, ∀ s ∈ Icc a b,
        ‖iteratedDerivWithin n (fun σ ↦ fderiv ℝ (fun x ↦ KN T (xc σ) (h σ) x) 0) (Icc a b) s‖ ≤
          C * A * Λ * ((1 + Ξc * Λ) ^ 2 * Θ) ^ n := by
  obtain ⟨Cc4, hCc40, hMS⟩ := timeRows_movingSource_ring nt 2
  obtain ⟨Cc3, hCc30, hMP⟩ := timeRows_movingPoint_ring nt
  obtain ⟨χ, hχs, hχc, _, _, hχ1', hχH⟩ := KN_movingNode_siteGrad_rows_s_cyl_4_aux_bump rg
  have hχfin : ∀ k, Analysis.cnorm k χ ≠ ⊤ :=
    fun k ↦ (Analysis.cnorm_lt_top (hχs.of_le (by exact_mod_cast le_top)) hχc).ne
  set aχ : ℝ := ∑ k ∈ Finset.range (nt + 3), (Analysis.cnorm k χ).toReal
  have haχ0 : 0 ≤ aχ := Finset.sum_nonneg fun k _ ↦ ENNReal.toReal_nonneg
  have hχb : ∀ k ≤ nt + 2, Analysis.cnorm k χ ≤ ENNReal.ofReal aχ := by
    intro k hk
    rw [← ENNReal.ofReal_toReal (hχfin k)]
    exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun k ↦ (Analysis.cnorm k χ).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_range.mpr (by omega)))
  choose Cr hCr0 hCr using hT0
  set C₀ : ℝ := ∑ k ∈ Finset.range (nt + 3), Cr k
  have hC₀0 : 0 ≤ C₀ := Finset.sum_nonneg fun k _ ↦ hCr0 k
  have hCrle : ∀ k ≤ nt + 2, Cr k ≤ C₀ := fun k hk ↦
    Finset.single_le_sum (f := Cr) (fun k _ ↦ hCr0 k) (Finset.mem_range.mpr (by omega))
  refine ⟨4 * Cc3 * (C₀ * aχ * Cc4), by positivity, ?_⟩
  intro a b hab xc hxc hxcs h ℓ' hℓ hℓR hh hhs A Θ Λ Ξc hA hΘ hΛ hΞ hrows hpath
  have hH : IsOpen (Ring3D.halfPlane rg.r₀) := Ring3D.s_cyl_4_aux_ce_open rg.r₀
  set F : ℝ → R2 → ℝ := fun s y ↦ h s (y - xc s)
  obtain ⟨hFs, hFrows⟩ := hMS hab h hh xc hxcs A Θ Λ Ξc hA hΘ hΛ hΞ hrows hpath
  have hFsupp : ∀ t ∈ Icc a b, tsupport (F t) ⊆ Metric.closedBall (0 : R2) rg.R₀ := by
    intro t ht
    have hcl : IsClosed ((fun y : R2 ↦ y - xc t) ⁻¹' tsupport (h t)) :=
      (isClosed_tsupport _).preimage (by fun_prop)
    have hsub : Function.support (F t) ⊆ (fun y : R2 ↦ y - xc t) ⁻¹' tsupport (h t) :=
      fun y (hy : F t y ≠ 0) ↦ (subset_tsupport (h t) hy : y - xc t ∈ tsupport (h t))
    refine (closure_minimal hsub hcl).trans ?_
    intro y (hy : y - xc t ∈ tsupport (h t))
    have h1 : y - xc t ∈ Metric.ball (0 : R2) ℓ' := hhs t ht hy
    rw [Metric.mem_ball, dist_zero_right] at h1
    rw [Metric.mem_closedBall, dist_zero_right]
    have h2 : ‖xc t‖ ≤ rg.R₀ / 2 := hxc t ht
    have := norm_add_le (y - xc t) (xc t)
    rw [sub_add_cancel] at this
    linarith
  have hFcn : ∀ n ≤ nt, ∀ k, n + k ≤ nt + 2 → ∀ s ∈ Icc a b,
      Analysis.cnorm k (fun y ↦ iteratedDerivWithin n (fun σ ↦ F σ y) (Icc a b) s) ≤
        ENNReal.ofReal (Cc4 * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ k) := by
    intro n hn k hk s hs
    refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
    refine (hFrows n w hn (by omega) s hs y).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ hw) (by positivity)
  have hKera := hTs hab F hFs hFsupp
  set Ψ0 : Fin 2 → ℝ → R2 → ℝ := fun m s y ↦ χ y * T (F s) y m with hΨ0
  have hΨ0s : ∀ m, Layer.EnvSmooth (Icc a b) (Ψ0 m) := fun m ↦
    KN_movingNode_siteGrad_rows_s_cyl_4_aux_glob hKera hχs hχH m
  have hΨ0rows : ∀ m, ∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + 2 → ∀ s ∈ Icc a b, ∀ y : R2,
      |iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin n (fun σ ↦ Ψ0 m σ y) (Icc a b) s) y| ≤
        C₀ * aχ * (Cc4 * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length) := by
    intro m n hn w hw s hs y
    have h1 := hCr w.length hab F hFs hFsupp χ hχs hχH aχ haχ0
        (fun k' hk' ↦ hχb k' (by omega)) n s hs m
      (Cc4 * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length) (by positivity)
        (hFcn n hn w.length (by omega) s hs) w le_rfl y
    refine h1.trans ?_
    have : Cr w.length ≤ C₀ := hCrle _ (by omega)
    have hpos : 0 ≤ aχ * (Cc4 * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length) := by positivity
    nlinarith
  set Ψ : Fin 2 → Fin 2 → ℝ → R2 → ℝ := fun m j s y ↦ pd j (Ψ0 m s) y
  have hΨs : ∀ m j, Layer.EnvSmooth (Icc a b) (Ψ m j) :=
    fun m j ↦ Layer.timeRows_recip_aux_pd (Ψ0 m) (hΨ0s m) j
  have hΨrows : ∀ m j, ∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt → ∀ s ∈ Icc a b, ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun σ ↦ Ψ m j σ x) (Icc a b) s) y| ≤
        (C₀ * aχ * Cc4 * A * Λ) * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length := by
    intro m j n hn w hw s hs y
    have hcomm : (fun x ↦ iteratedDerivWithin n (fun σ ↦ Ψ m j σ x) (Icc a b) s) =
        pd j (fun x ↦ iteratedDerivWithin n (fun σ ↦ Ψ0 m σ x) (Icc a b) s) := by
      funext x
      exact (Layer.timeRows_recip_aux_comm hab j n (Ψ0 m) (hΨ0s m) s hs x).symm
    rw [hcomm, Layer.iteratedPartialDeriv_pd]
    have h1 := hΨ0rows m n hn (w ++ [j]) (by simp; omega) s hs y
    refine h1.trans (le_of_eq ?_)
    simp [pow_succ]; ring
  have hΘ1 : 0 ≤ (1 + Ξc * Λ) * Θ := by positivity
  have hpath1 : ∀ n, 1 ≤ n → n ≤ nt → ∀ s ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) s‖ ≤
      Ξc * ((1 + Ξc * Λ) * Θ) ^ n := by
    intro n hn1 hn s hs
    refine (hpath n hn1 hn s hs).trans (mul_le_mul_of_nonneg_left ?_ hΞ)
    exact pow_le_pow_left₀ hΘ (le_mul_of_one_le_left hΘ (by nlinarith)) n
  have hent : ∀ m j, ContDiffOn ℝ ∞ (fun s ↦ Ψ m j s (xc s)) (Icc a b) ∧
      ∀ n ≤ nt, ∀ s ∈ Icc a b, |iteratedDerivWithin n (fun σ ↦ Ψ m j σ (xc σ)) (Icc a b) s| ≤
        Cc3 * (C₀ * aχ * Cc4 * A * Λ) * ((1 + Ξc * Λ) * ((1 + Ξc * Λ) * Θ)) ^ n := fun m j ↦
    hMP hab (Ψ m j) (hΨs m j) xc hxcs (C₀ * aχ * Cc4 * A * Λ) ((1 + Ξc * Λ) * Θ) Λ Ξc
      (by positivity) hΘ1 hΛ hΞ
      (hΨrows m j) hpath1
  set Kd : ℝ → R2 → R2 := fun s y ↦ T (F s) y with hKd
  have hKNeq : ∀ s, (fun x ↦ KN T (xc s) (h s) x) = fun x ↦ Kd s (xc s + x) := by
    intro s; funext x
    rw [hKd]; unfold KN
    rfl
  have hxcH : ∀ s ∈ Icc a b, xc s ∈ Metric.ball (0 : R2) rg.R₀ := by
    intro s hs; rw [Metric.mem_ball, dist_zero_right]; have :=
      hxc s hs; unfold RingGeom.NodeOK at this
    linarith [rg.R₀_pos]
  have hballH : Metric.ball (0 : R2) rg.R₀ ⊆ Ring3D.halfPlane rg.r₀ := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have h2 : |y 1| ≤ ‖y‖ := by have := PiLp.norm_apply_le y 1; simpa [Real.norm_eq_abs] using this
    change -rg.r₀ < y 1
    have := (abs_le.mp h2).1
    have := rg.R₀_le; have := rg.r₀_pos
    linarith
  have hKds : ∀ s ∈ Icc a b, ContDiffOn ℝ ∞ (Kd s) (Ring3D.halfPlane rg.r₀) := by
    intro s hs
    have hmap : ContDiff ℝ ∞ (fun y : R2 ↦ (s, y)) := contDiff_const.prodMk contDiff_id
    exact hKera.comp hmap.contDiffOn fun y hy ↦ ⟨hs, hy⟩
  have hentry : ∀ s ∈ Icc a b, ∀ m j : Fin 2,
      (fderiv ℝ (fun x ↦ KN T (xc s) (h s) x) 0 (e j)) m = Ψ m j s (xc s) := by
    intro s hs m j
    have hxs : xc s ∈ Ring3D.halfPlane rg.r₀ := hballH (hxcH s hs)
    have hdiff : DifferentiableAt ℝ (Kd s) (xc s) :=
      ((hKds s hs).differentiableOn (by simp)).differentiableAt (hH.mem_nhds hxs)
    rw [hKNeq s, fderiv_comp_add_left, add_zero]
    have hproj : fderiv ℝ (fun y ↦ Kd s y m) (xc s) =
        (EuclideanSpace.proj m : R2 →L[ℝ] ℝ).comp (fderiv ℝ (Kd s) (xc s)) :=
      ((EuclideanSpace.proj m : R2 →L[ℝ] ℝ).hasFDerivAt.comp (xc s) hdiff.hasFDerivAt).fderiv
    have h1 : (fderiv ℝ (Kd s) (xc s) (e j)) m = fderiv ℝ (fun y ↦ Kd s y m) (xc s) (e j) := by
      rw [hproj]; rfl
    rw [h1]
    have hev : Ψ0 m s =ᶠ[𝓝 (xc s)] fun y ↦ Kd s y m := by
      filter_upwards [hχ1' (xc s) (hxcH s hs)] with y hy
      simp [hΨ0, hKd, hy]
    change _ = pd j (Ψ0 m s) (xc s)
    unfold pd
    rw [hev.fderiv_eq]
  set E : Fin 2 → Fin 2 → (R2 →L[ℝ] R2) :=
    fun m j ↦ (EuclideanSpace.proj j : R2 →L[ℝ] ℝ).smulRight (e m) with hE
  have hEnorm : ∀ m j, ‖E m j‖ ≤ 1 := by
    intro m j
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [hE]
    simp only [ContinuousLinearMap.smulRight_apply, one_mul]
    rw [norm_smul]
    have h1 : ‖(EuclideanSpace.proj j : R2 →L[ℝ] ℝ) v‖ ≤ ‖v‖ := by
      have := PiLp.norm_apply_le v j; simpa using this
    have h2 : ‖e m‖ = 1 := by unfold e; simp
    rw [h2, mul_one]; exact h1
  have hdecomp : ∀ T : R2 →L[ℝ] R2, T = ∑ m : Fin 2, ∑ j : Fin 2, ((T (e j)) m) • E m j := by
    intro T
    ext v i
    have hv : v = (v 0) • e 0 + (v 1) • e 1 := by
      ext k; fin_cases k <;> simp [e]
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, hE, Fin.sum_univ_two, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    fin_cases i <;> simp [e] <;> ring
  set G : ℝ → (R2 →L[ℝ] R2) := fun s ↦ fderiv ℝ (fun x ↦ KN T (xc s) (h s) x) 0 with hG
  have hGeq : EqOn G (fun s ↦ ∑ m : Fin 2, ∑ j : Fin 2, (Ψ m j s (xc s)) • E m j) (Icc a b) := by
    intro s hs
    rw [hG]; dsimp only
    rw [hdecomp (fderiv ℝ (fun x ↦ KN T (xc s) (h s) x) 0)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hentry s hs m j]
  set c : ℕ → ℝ := fun n ↦ Cc3 * (C₀ * aχ * Cc4 * A * Λ) * ((1 + Ξc * Λ) ^ 2 * Θ) ^ n with hc
  have hterm : ∀ m j, Layer.FunTimeRows (Icc a b) (fun s ↦ (Ψ m j s (xc s)) • E m j) nt c := by
    intro m j
    obtain ⟨hsm, hbd⟩ := hent m j
    have hfr : Layer.FunTimeRows (Icc a b) (fun s ↦ Ψ m j s (xc s)) nt c := by
      refine ⟨hsm, fun n hn s hs ↦ ?_⟩
      rw [Real.norm_eq_abs, hc]
      have := hbd n hn s hs
      calc |iteratedDerivWithin n (fun σ ↦ Ψ m j σ (xc σ)) (Icc a b) s|
          ≤ Cc3 * (C₀ * aχ * Cc4 * A * Λ) * ((1 + Ξc * Λ) * ((1 + Ξc * Λ) * Θ)) ^ n := this
        _ = Cc3 * (C₀ * aχ * Cc4 * A * Λ) * ((1 + Ξc * Λ) ^ 2 * Θ) ^ n := by ring
    have hL := Layer.funTimeRows_clm hab ((1 : ℝ →L[ℝ] ℝ).smulRight (E m j)) _ nt c hfr
    have hnorm : ‖(1 : ℝ →L[ℝ] ℝ).smulRight (E m j)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ ?_
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_mul]
      rw [norm_smul]
      nlinarith [hEnorm m j, norm_nonneg r, norm_nonneg (E m j)]
    refine ⟨hL.1, fun n hn s hs ↦ (hL.2 n hn s hs).trans ?_⟩
    have hc0 : 0 ≤ c n := by rw [hc]; positivity
    nlinarith [norm_nonneg ((1 : ℝ →L[ℝ] ℝ).smulRight (E m j))]
  have hsum : Layer.FunTimeRows (Icc a b) (fun s ↦ ∑ m : Fin 2, ∑ j : Fin 2,
      (Ψ m j s (xc s)) • E m j) nt
      (fun n ↦ (c n + c n) + (c n + c n)) := by
    have h0 := (Layer.funTimeRows_add_smul hab _ _ nt c c (hterm 0 0) (hterm 0 1) 0).1
    have h1 := (Layer.funTimeRows_add_smul hab _ _ nt c c (hterm 1 0) (hterm 1 1) 0).1
    have h := (Layer.funTimeRows_add_smul hab _ _ nt _ _ h0 h1 0).1
    refine ⟨h.1.congr fun s _ ↦ by simp [Fin.sum_univ_two], fun n hn s hs ↦ ?_⟩
    have := h.2 n hn s hs
    refine le_of_eq_of_le ?_ this
    congr 1
    apply iteratedDerivWithin_congr (fun s _ ↦ by simp [Fin.sum_univ_two]) hs
  refine ⟨hsum.1.congr hGeq, fun n hn s hs ↦ ?_⟩
  rw [iteratedDerivWithin_congr hGeq hs]
  refine (hsum.2 n hn s hs).trans (le_of_eq ?_)
  rw [hc]; ring

/-- Time rows of the velocity gradient at a moving site: the gradient at the node of the recentred
velocity law of `h / r` is smooth in time with `n`-th derivative at most
`C A Λ ((1 + Ξc Λ)² Θ) ^ n`. -/
theorem KN_movingNode_siteGrad_rows (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts rg.r₀ Kop) (nt : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ s ∈ Icc a b, rg.NodeOK (xc s)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (h : ℝ → R2 → ℝ) (ℓ' : ℝ), 0 < ℓ' → ℓ' ≤ rg.R₀ / 2 →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ h z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ s ∈ Icc a b, tsupport (h s) ⊆ Metric.ball (0 : R2) ℓ') →
    ∀ (A Θ Λ Ξc : ℝ), 0 ≤ A → 0 ≤ Θ → 1 ≤ Λ → 0 ≤ Ξc →
      (∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + 2 → ∀ s ∈ Icc a b, ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun σ ↦ h σ x) (Icc a b) s) y| ≤
            A * Θ ^ n * Λ ^ w.length) →
      (∀ n, 1 ≤ n → n ≤ nt → ∀ s ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) s‖ ≤ Ξc * Θ ^ n) →
      ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (fun x ↦
            KN Kop (xc s) (fun y ↦ h s y / rg.radN (xc s) y) x) 0) (Icc a b) ∧
      ∀ n ≤ nt, ∀ s ∈ Icc a b,
        ‖iteratedDerivWithin n (fun σ ↦
            fderiv ℝ (fun x ↦ KN Kop (xc σ) (fun y ↦ h σ y / rg.radN (xc σ) y) x) 0) (Icc a b) s‖ ≤
          C * A * Λ * ((1 + Ξc * Λ) ^ 2 * Θ) ^ n := by
  have hR : rg.R₀ < rg.r₀ := by have := rg.R₀_le; have := rg.r₀_pos; linarith
  obtain ⟨C, hC0, hT⟩ := KN_movingNode_siteGrad_rows_of_op rg (fun f y ↦
      Kop (fun y' ↦ f y' / Ring3D.rr rg.r₀ y') y)
    (fun hab F hF hFs ↦ by
      obtain ⟨hOd, hOds⟩ := KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_divSmooth hR F hF hFs
      exact pjw_s_pot_6_aux2_K_closed_era rg.r₀ Kop hK _ _ rg.R₀ hab hR _ hOd hOds)
    (KN_movingNode_siteGrad_rows_s_cyl_4_aux_rows0 rg.r₀ Kop hK hR) nt
  refine ⟨C, hC0, fun hab xc hxc hxcs h ℓ' hℓ hℓR hh hhs A Θ Λ Ξc hA hΘ hΛ hΞ hrows hpath ↦ ?_⟩
  have hKN : (fun s ↦ fderiv ℝ (fun x ↦ KN Kop (xc s) (fun y ↦ h s y / rg.radN (xc s) y) x) 0) =
      fun s ↦ fderiv ℝ (fun x ↦
        KN (fun f y ↦ Kop (fun y' ↦ f y' / Ring3D.rr rg.r₀ y') y) (xc s) (h s) x) 0 := by
    funext s; congr 2; funext x; unfold KN; congr 1; funext y
    simp only [RingGeom.radN, RingGeom.rad, add_sub_cancel]
  rw [hKN]
  exact hT hab xc hxc hxcs h ℓ' hℓ hℓR hh hhs A Θ Λ Ξc hA hΘ hΛ hΞ hrows hpath

/-- Pointwise time rows of the bumped velocity law of `F`, without the weight `1 / r`. -/
theorem KN_movingNode_siteGrad_rows'_s_cyl_4_aux_rows0 (r₀ : ℝ) (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts r₀ K)
    {R₀ : ℝ} (hR : R₀ < r₀) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (F : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ t ∈ Icc a b, tsupport (F t) ⊆ Metric.closedBall (0 : R2) R₀) →
    ∀ (χ : R2 → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Ring3D.halfPlane r₀ → ∀ (aχ : ℝ), 0 ≤ aχ →
      (∀ k' ≤ k, Analysis.cnorm k' χ ≤ ENNReal.ofReal aχ) →
    ∀ (n : ℕ), ∀ s ∈ Icc a b, ∀ (m : Fin 2) (B : ℝ), 0 ≤ B →
      Analysis.cnorm k (fun y ↦ iteratedDerivWithin n (fun σ ↦ F σ y) (Icc a b) s) ≤
        ENNReal.ofReal B →
      ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
        |iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin n
            (fun σ ↦ χ y * K (F σ) y m) (Icc a b) s) y| ≤ C * aχ * B := by
  obtain ⟨Cd, hCd⟩ := KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_Krows r₀ K hK hR k
  refine ⟨2 ^ k * Cd, by positivity, ?_⟩
  intro a b hab F hF hFs χ hχ hχH aχ haχ hχb n s hs m B hB hFB w hw y
  have hH : IsOpen (Ring3D.halfPlane r₀) := Ring3D.s_cyl_4_aux_ce_open r₀
  set Kn : R2 → ℝ := fun y ↦ iteratedDerivWithin n (fun σ ↦ K (F σ) y m) (Icc a b) s with hKn
  have hfun : (fun y ↦ iteratedDerivWithin n (fun σ ↦ χ y * K (F σ) y m) (Icc a b) s) =
      fun y ↦ χ y * Kn y := by cas
  rw [hfun]
  obtain ⟨_, hFds⟩ := KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_dfam hab F hF hFs n
  set Fn : R2 → ℝ := fun y' ↦ iteratedDerivWithin n (fun σ ↦ F σ y') (Icc a b) s
  have hFn_s : ContDiff ℝ ∞ Fn := Layer.timeRows_mul_fun_aux_xsmooth hab F hF n s hs
  have hFn_supp : tsupport Fn ⊆ Metric.closedBall (0 : R2) R₀ := hFds s hs
  have hEq : EqOn Kn (fun y ↦ K Fn y m) (Ring3D.halfPlane r₀) := by
    intro y hy
    have h1 := KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_Kcomm r₀ K hK hab hR n F hF
        hFs s hs y hy m
    rw [hKn]
    change iteratedDerivWithin n (fun σ ↦ K (F σ) y m) (Icc a b) s = _
    rw [h1]
  have hballH : Metric.closedBall (0 : R2) R₀ ⊆ Ring3D.halfPlane r₀ := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have h2 : |y 1| ≤ ‖y‖ := by have := PiLp.norm_apply_le y 1; simpa [Real.norm_eq_abs] using this
    change -r₀ < y 1
    have := (abs_le.mp h2).1
    linarith
  have hadm : Ring3D.AdmSrc r₀ Fn :=
    ⟨hFn_s, IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) R₀)
      (isClosed_tsupport _) hFn_supp,
      hFn_supp.trans hballH⟩
  have hKsm : ContDiffOn ℝ ∞ (fun y ↦ K Fn y m) (Ring3D.halfPlane r₀) :=
    contDiffOn_euclidean.mp (hK.smooth _ hadm) m
  have hχH' : Analysis.cnormOn (Ring3D.halfPlane r₀) k χ ≤ ENNReal.ofReal aχ :=
    (Analysis.cnormOn_mono_set (Set.subset_univ _) k χ).trans
      ((Analysis.cnormOn_univ k χ).le.trans (hχb k le_rfl))
  have hKb : Analysis.cnormOn (Ring3D.halfPlane r₀) k (fun y ↦ K Fn y m) ≤
      ENNReal.ofReal ((Cd : ℝ) * B) := by
    rw [← BoussinesqBlowup.Evolution.cnormOn_congr hH hEq k]
    refine (hCd hab F hF hFs n s hs m).trans ?_
    rw [ENNReal.ofReal_mul Cd.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right hFB _
  have hprodEq : EqOn (fun y ↦ χ y * Kn y) (fun y ↦ χ y * K Fn y m)
      (Ring3D.halfPlane r₀) := fun y hy ↦ by simp only [hEq hy]
  have hprod : Analysis.cnormOn (Ring3D.halfPlane r₀) k (fun y ↦ χ y * Kn y) ≤
      ENNReal.ofReal (2 ^ k * aχ * (Cd * B)) := by
    rw [BoussinesqBlowup.Evolution.cnormOn_congr hH hprodEq k]
    exact BoussinesqBlowup.Evolution.cnormOn_mul_le hH hχ.contDiffOn hKsm haχ
        (by positivity) hχH' hKb
  by_cases hy : y ∈ Ring3D.halfPlane r₀
  · have := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (by positivity) hprod w hw y hy
    calc |iteratedPartialDeriv w (fun y ↦ χ y * Kn y) y| ≤ 2 ^ k * aχ * (Cd * B) := this
      _ = 2 ^ k * Cd * aχ * B := by ring
  · have hts : tsupport (fun y ↦ χ y * Kn y) ⊆ Ring3D.halfPlane r₀ := by
      refine (closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport χ)).trans hχH
      by_contra hz'
      exact hz (by simp [image_eq_zero_of_notMem_tsupport hz'])
    have hy' : y ∉ tsupport (iteratedPartialDeriv w (fun y ↦ χ y * Kn y)) :=
      fun hh ↦ hy (hts ((tsupport_iteratedPartialDeriv_subset w _) hh))
    rw [image_eq_zero_of_notMem_tsupport hy', abs_zero]
    positivity

/-- The same site gradient time rows for the recentred velocity law of `h` itself. -/
theorem KN_movingNode_siteGrad_rows' (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts rg.r₀ Kop) (nt : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ s ∈ Icc a b, rg.NodeOK (xc s)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (h : ℝ → R2 → ℝ) (ℓ' : ℝ), 0 < ℓ' → ℓ' ≤ rg.R₀ / 2 →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ h z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ s ∈ Icc a b, tsupport (h s) ⊆ Metric.ball (0 : R2) ℓ') →
    ∀ (A Θ Λ Ξc : ℝ), 0 ≤ A → 0 ≤ Θ → 1 ≤ Λ → 0 ≤ Ξc →
      (∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + 2 → ∀ s ∈ Icc a b, ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun σ ↦ h σ x) (Icc a b) s) y| ≤
            A * Θ ^ n * Λ ^ w.length) →
      (∀ n, 1 ≤ n → n ≤ nt → ∀ s ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) s‖ ≤ Ξc * Θ ^ n) →
      ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (fun x ↦ KN Kop (xc s) (h s) x) 0) (Icc a b) ∧
      ∀ n ≤ nt, ∀ s ∈ Icc a b,
        ‖iteratedDerivWithin n (fun σ ↦ fderiv ℝ (fun x ↦ KN Kop (xc σ) (h σ) x) 0) (Icc a b) s‖ ≤
          C * A * Λ * ((1 + Ξc * Λ) ^ 2 * Θ) ^ n := by
  have hR : rg.R₀ < rg.r₀ := by have := rg.R₀_le; have := rg.r₀_pos; linarith
  exact KN_movingNode_siteGrad_rows_of_op rg Kop
    (fun hab F hF hFs ↦ pjw_s_pot_6_aux2_K_closed_era rg.r₀ Kop hK _ _ rg.R₀ hab hR F hF hFs)
    (KN_movingNode_siteGrad_rows'_s_cyl_4_aux_rows0 rg.r₀ Kop hK hR) nt

/-- Iterated spatial partial derivatives commute with iterated time derivatives for a jointly smooth
field. -/
theorem KN_movingNode_jets_rows_aux_commW {a b : ℝ} (hab : a < b) (Φ : ℝ → R2 → ℝ)
    (hΦ : Layer.EnvSmooth (Icc a b) Φ) :
    ∀ (w : List (Fin 2)) (n : ℕ), ∀ s ∈ Icc a b, ∀ y : R2,
      iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun σ ↦ Φ σ x) (Icc a b) s) y =
        iteratedDerivWithin n (fun σ ↦ iteratedPartialDeriv w (Φ σ) y) (Icc a b) s
  | [], n, s, _, y => rfl
  | i :: w, n, s, hs, y => by
    have ih :
        (fun x ↦ iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun σ ↦ Φ σ x) (Icc a b) s) x) =
        fun x ↦ iteratedDerivWithin n (fun σ ↦ iteratedPartialDeriv w (Φ σ) x) (Icc a b) s :=
      funext fun x ↦ KN_movingNode_jets_rows_aux_commW hab Φ hΦ w n s hs x
    have hΦw : Layer.EnvSmooth (Icc a b) (fun σ x ↦ iteratedPartialDeriv w (Φ σ) x) :=
      (Kit.iterPartial_slice_contDiffOn Φ a b hΦ w).1
    change pd i (iteratedPartialDeriv w (fun x ↦
        iteratedDerivWithin n (fun σ ↦ Φ σ x) (Icc a b) s)) y =
      iteratedDerivWithin n (fun σ ↦ pd i (iteratedPartialDeriv w (Φ σ)) y) (Icc a b) s
    rw [show iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun σ ↦ Φ σ x) (Icc a b) s) =
        fun x ↦ iteratedDerivWithin n (fun σ ↦ iteratedPartialDeriv w (Φ σ) x) (Icc a b) s from ih]
    exact Layer.timeRows_recip_aux_comm hab i n _ hΦw s hs y

/-- Time rows of the velocity jets near a moving node: on the ball of radius `R₀ / 2`, the `n`-th
time derivative of each spatial derivative of order `|w|` of the recentred velocity of `h / r` is at
most `C A ((1 + Ξc Λ)² Θ) ^ n Λ ^ |w|`. -/
theorem KN_movingNode_jets_rows (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts rg.r₀ Kop) (nt kx : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ s ∈ Icc a b, rg.NodeOK (xc s)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (h : ℝ → R2 → ℝ) (ℓ' : ℝ), 0 < ℓ' → ℓ' ≤ rg.R₀ / 2 →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ h z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ s ∈ Icc a b, tsupport (h s) ⊆ Metric.ball (0 : R2) ℓ') →
    ∀ (A Θ Λ Ξc : ℝ), 0 ≤ A → 0 ≤ Θ → 1 ≤ Λ → 0 ≤ Ξc →
      (∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + kx → ∀ s ∈ Icc a b, ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun σ ↦ h σ x) (Icc a b) s) y| ≤
            A * Θ ^ n * Λ ^ w.length) →
      (∀ n, 1 ≤ n → n ≤ nt → ∀ s ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) s‖ ≤ Ξc * Θ ^ n) →
      ∀ m : Fin 2,
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
            (KN Kop (xc z.1) (fun y ↦ h z.1 y / rg.radN (xc z.1) y) z.2) m)
          (Icc a b ×ˢ Metric.ball (0 : R2) (rg.R₀ / 2)) ∧
        (∀ (w : List (Fin 2)), ∀ x ∈ Metric.ball (0 : R2) (rg.R₀ / 2),
          ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w
              (fun x ↦ (KN Kop (xc s) (fun y ↦ h s y / rg.radN (xc s) y) x) m) x) (Icc a b)) ∧
        (∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + kx →
            ∀ s ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) (rg.R₀ / 2),
          |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
              (fun σ ↦ (KN Kop (xc σ) (fun y ↦ h σ y / rg.radN (xc σ) y) x) m) (Icc a b) s) x| ≤
            C * A * ((1 + Ξc * Λ) ^ 2 * Θ) ^ n * Λ ^ w.length) ∧
        (∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + kx →
              ∀ s ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) (rg.R₀ / 2),
          |iteratedDerivWithin n (fun σ ↦ iteratedPartialDeriv w
              (fun x ↦ (KN Kop (xc σ) (fun y ↦ h σ y / rg.radN (xc σ) y) x) m) x) (Icc a b) s| ≤
            C * A * ((1 + Ξc * Λ) ^ 2 * Θ) ^ n * Λ ^ w.length) := by
  obtain ⟨Cc4, hCc40, hMS⟩ := timeRows_movingSource_ring nt kx
  obtain ⟨Cc5, hCc50, hMS2⟩ := timeRows_movingSource_ring nt kx
  have hR : rg.R₀ < rg.r₀ := by have := rg.R₀_le; have := rg.r₀_pos; linarith
  obtain ⟨χ, hχs, hχc, _, hχ1, _, hχH⟩ := KN_movingNode_siteGrad_rows_s_cyl_4_aux_bump rg
  have hχfin : ∀ k, Analysis.cnorm k χ ≠ ⊤ :=
    fun k ↦ (Analysis.cnorm_lt_top (hχs.of_le (by exact_mod_cast le_top)) hχc).ne
  set aχ : ℝ := ∑ k ∈ Finset.range (nt + kx + 1), (Analysis.cnorm k χ).toReal
  have haχ0 : 0 ≤ aχ := Finset.sum_nonneg fun k _ ↦ ENNReal.toReal_nonneg
  have hχb : ∀ k ≤ nt + kx, Analysis.cnorm k χ ≤ ENNReal.ofReal aχ := by
    intro k hk
    rw [← ENNReal.ofReal_toReal (hχfin k)]
    exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun k ↦ (Analysis.cnorm k χ).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_range.mpr (by omega)))
  have hrows0 := fun k ↦ KN_movingNode_siteGrad_rows_s_cyl_4_aux_rows0 rg.r₀ Kop hK hR k
  choose Cr hCr0 hCr using hrows0
  set C₀ : ℝ := ∑ k ∈ Finset.range (nt + kx + 1), Cr k
  have hC₀0 : 0 ≤ C₀ := Finset.sum_nonneg fun k _ ↦ hCr0 k
  have hCrle : ∀ k ≤ nt + kx, Cr k ≤ C₀ := fun k hk ↦
    Finset.single_le_sum (f := Cr) (fun k _ ↦ hCr0 k) (Finset.mem_range.mpr (by omega))
  refine ⟨Cc5 * (C₀ * aχ * Cc4), by positivity, ?_⟩
  intro a b hab xc hxc hxcs h ℓ' _ hℓR hh hhs A Θ Λ Ξc hA hΘ hΛ hΞ hrows hpath m
  set F : ℝ → R2 → ℝ := fun s y ↦ h s (y - xc s) with hFdef
  obtain ⟨hFs, hFrows⟩ := hMS hab h hh xc hxcs A Θ Λ Ξc hA hΘ hΛ hΞ hrows hpath
  have hFsupp : ∀ t ∈ Icc a b, tsupport (F t) ⊆ Metric.closedBall (0 : R2) rg.R₀ := by
    intro t ht
    have hcl : IsClosed ((fun y : R2 ↦ y - xc t) ⁻¹' tsupport (h t)) :=
      (isClosed_tsupport _).preimage (by fun_prop)
    have hsub : Function.support (F t) ⊆ (fun y : R2 ↦ y - xc t) ⁻¹' tsupport (h t) :=
      fun y (hy : F t y ≠ 0) ↦ (subset_tsupport (h t) hy : y - xc t ∈ tsupport (h t))
    refine (closure_minimal hsub hcl).trans ?_
    intro y (hy : y - xc t ∈ tsupport (h t))
    have h1 : y - xc t ∈ Metric.ball (0 : R2) ℓ' := hhs t ht hy
    rw [Metric.mem_ball, dist_zero_right] at h1
    rw [Metric.mem_closedBall, dist_zero_right]
    have h2 : ‖xc t‖ ≤ rg.R₀ / 2 := hxc t ht
    have := norm_add_le (y - xc t) (xc t)
    rw [sub_add_cancel] at this
    linarith
  have hFcn : ∀ n ≤ nt, ∀ k, n + k ≤ nt + kx → ∀ s ∈ Icc a b,
      Analysis.cnorm k (fun y ↦ iteratedDerivWithin n (fun σ ↦ F σ y) (Icc a b) s) ≤
        ENNReal.ofReal (Cc4 * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ k) := by
    intro n hn k hk s hs
    refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
    refine (hFrows n w hn (by omega) s hs y).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ hw) (by positivity)
  obtain ⟨hOd, hOds⟩ := KN_movingNode_siteGrad_rows_s_cyl_4_aux_l1_divSmooth (a := a)
      (b := b) hR F hFs hFsupp
  have hKera := pjw_s_pot_6_aux2_K_closed_era rg.r₀ Kop hK a b rg.R₀ hab hR _ hOd hOds
  set Ψ0 : ℝ → R2 → ℝ := fun s y ↦ χ y * Kop (fun y' ↦ F s y' / Ring3D.rr rg.r₀ y') y m
  have hΨ0s : Layer.EnvSmooth (Icc a b) Ψ0 :=
    KN_movingNode_siteGrad_rows_s_cyl_4_aux_glob hKera hχs hχH m
  have hΨ0rows : ∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + kx → ∀ s ∈ Icc a b, ∀ y : R2,
      |iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin n (fun σ ↦ Ψ0 σ y) (Icc a b) s) y| ≤
        (C₀ * aχ * Cc4 * A) * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length := by
    intro n hn w hw s hs y
    have h1 := hCr w.length hab F hFs hFsupp χ hχs hχH aχ haχ0
        (fun k' hk' ↦ hχb k' (by omega)) n s hs m
      (Cc4 * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length) (by positivity)
        (hFcn n hn w.length (by omega) s hs) w le_rfl y
    refine h1.trans ?_
    have hle : Cr w.length ≤ C₀ := hCrle _ (by omega)
    have hpos : 0 ≤ aχ * (Cc4 * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length) := by positivity
    calc Cr w.length * aχ * (Cc4 * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length)
        = Cr w.length * (aχ * (Cc4 * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length)) := by ring
      _ ≤ C₀ * (aχ * (Cc4 * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length)) :=
        mul_le_mul_of_nonneg_right hle hpos
      _ = _ := by ring
  have hnxcs : ContDiffOn ℝ ∞ (fun s ↦ -xc s) (Icc a b) := hxcs.neg
  have hΘ1 : 0 ≤ (1 + Ξc * Λ) * Θ := by positivity
  have hpath1 : ∀ n, 1 ≤ n → n ≤ nt → ∀ s ∈ Icc a b,
      ‖iteratedDerivWithin n (fun s ↦ -xc s) (Icc a b) s‖ ≤ Ξc * ((1 + Ξc * Λ) * Θ) ^ n := by
    intro n hn1 hn s hs
    rw [iteratedDerivWithin_fun_neg, norm_neg]
    refine (hpath n hn1 hn s hs).trans (mul_le_mul_of_nonneg_left ?_ hΞ)
    exact pow_le_pow_left₀ hΘ (le_mul_of_one_le_left hΘ (by nlinarith)) n
  obtain ⟨hGs, hGrows⟩ := hMS2 hab Ψ0 hΨ0s (fun s ↦ -xc s) hnxcs (C₀ * aχ * Cc4 * A)
      ((1 + Ξc * Λ) * Θ) Λ Ξc
    (by positivity) hΘ1 hΛ hΞ hΨ0rows hpath1
  set u : ℝ → R2 → ℝ := fun s x ↦ (KN Kop (xc s) (fun y ↦ h s y / rg.radN (xc s) y) x) m
  have hagree : ∀ s ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) (rg.R₀ / 2), u s x =
      Ψ0 s (x - -xc s) := by
    intro s hs x hx
    have hx' : x + xc s ∈ Metric.closedBall (0 : R2) rg.R₀ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_zero_right] at hx
      have h1 := norm_add_le x (xc s)
      have h2 : ‖xc s‖ ≤ rg.R₀ / 2 := hxc s hs
      linarith
    have hχx : χ (x + xc s) = 1 := hχ1 _ hx'
    change (KN Kop (xc s) (fun y ↦ h s y / rg.radN (xc s) y) x) m =
      χ (x - -xc s) * (Kop (fun y' ↦ F s y' / Ring3D.rr rg.r₀ y') (x - -xc s)) m
    rw [sub_neg_eq_add, hχx, one_mul]
    have hKNeq : (fun x ↦ KN Kop (xc s) (fun y ↦ h s y / rg.radN (xc s) y) x) =
        fun x ↦ Kop (fun y' ↦ F s y' / Ring3D.rr rg.r₀ y') (xc s + x) := by
      funext x
      unfold KN
      congr 1
      funext y
      simp only [hFdef, RingGeom.radN, RingGeom.rad, add_sub_cancel]
    rw [show KN Kop (xc s) (fun y ↦ h s y / rg.radN (xc s) y) x =
        (fun x ↦ KN Kop (xc s) (fun y ↦ h s y / rg.radN (xc s) y) x) x from rfl, hKNeq,
          add_comm x (xc s)]
  have hV : IsOpen (Metric.ball (0 : R2) (rg.R₀ / 2)) := Metric.isOpen_ball
  have hslice : ∀ (w : List (Fin 2)), ∀ x ∈ Metric.ball (0 : R2) (rg.R₀ / 2),
      ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w (fun x ↦ u s x) x) (Icc a b) := by
    intro w x hx
    have hGw := (Kit.iterPartial_slice_contDiffOn (fun s x ↦ Ψ0 s (x - -xc s)) a b hGs w).1
    have hsl : ContDiffOn ℝ ∞ (fun s ↦
        iteratedPartialDeriv w (fun x ↦ Ψ0 s (x - -xc s)) x) (Icc a b) :=
      hGw.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, Set.mem_univ _⟩)
    exact hsl.congr fun σ hσ ↦
        Layer.iteratedPartialDeriv_congr_of_eqOn hV (fun z hz ↦ hagree σ hσ z hz) w x hx
  refine ⟨hGs.mono (Set.prod_mono le_rfl (Set.subset_univ _)) |>.congr (fun z hz ↦
      hagree z.1 hz.1 z.2 hz.2), hslice, ?_, ?_⟩
  · intro n hn w hw s hs x hx
    rw [Layer.timeRows_parA_aux_onV hV u (fun s x ↦ Ψ0 s (x - -xc s)) hagree n s hs w x hx]
    calc _ ≤ Cc5 * (C₀ * aχ * Cc4 * A) * ((1 + Ξc * Λ) * ((1 + Ξc * Λ) * Θ)) ^ n * Λ ^ w.length :=
          hGrows n w hn hw s hs x
      _ = _ := by ring
  · intro n hn w hw s hs x hx
    have e1 : ∀ σ ∈ Icc a b, iteratedPartialDeriv w (fun x ↦ u σ x) x =
        iteratedPartialDeriv w (fun x ↦ Ψ0 σ (x - -xc σ)) x :=
      fun σ hσ ↦ Layer.iteratedPartialDeriv_congr_of_eqOn hV (fun z hz ↦ hagree σ hσ z hz) w x hx
    rw [iteratedDerivWithin_congr e1 hs,
        ← KN_movingNode_jets_rows_aux_commW hab (fun s x ↦ Ψ0 s (x - -xc s)) hGs w n s hs x]
    calc _ ≤ Cc5 * (C₀ * aχ * Cc4 * A) * ((1 + Ξc * Λ) * ((1 + Ξc * Λ) * Θ)) ^ n * Λ ^ w.length :=
          hGrows n w hn hw s hs x
      _ = _ := by ring

end Layer
end Ring
end EulerBlowup
