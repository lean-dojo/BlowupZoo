/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
public import EulerBlowup.Steering.TimeRows

public import EulerBlowup.SolutionConstruction.ForceSum
public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.BackgroundRows
public import EulerBlowup.Steering.TimeRows.Expansion
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
# Constants of the ring force rows

The explicit constants that the time regularity of the ring force is stated with. `CshapeBase`
bounds all derivatives of a smooth profile that is periodic in its parameters and vanishes outside a
ball (`ShapeHyp`), which applies to the base layer profiles `baseGθ`, `baseGΨ`, `baseGU`, `baseGω`.
From these come the base constants `CbaseR`, `CbaseS`, `PbaseR`, the swirl constant `CgamR`, the
steering constants `CsteerR`, `EsteerR`, the budgets `EbudR`, `EbudRT`, and the profile threshold
`NthrProfR` beyond which `CprofR³ ≤ log N`. `PsiBar`, `XBar`, `PsiMax`, `XMax` bound the time
derivatives of ψ and of the centre along the tower.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
open PDE

/-- Iterated derivatives within `[0, T₂]` and within `[0, ∞)` agree before `T₂`. -/
theorem rowConst_aux_setv (f : ℝ → R2) (T₂ t : ℝ) (ht : t < T₂) (j : ℕ) :
    iteratedDerivWithin j f (Icc 0 T₂) t = iteratedDerivWithin j f (Ici 0) t := by
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_congr_set]
  filter_upwards [Iio_mem_nhds ht] with s hs
  apply propext
  show s ∈ Icc 0 T₂ ↔ s ∈ Ici 0
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_Iio.1 hs).le⟩⟩

/-- A directional derivative of a smooth profile inherits its periodicity in the parameters and its
vanishing outside the ball of radius `ρ`. -/
private theorem rowConst_aux_dir (Q : R2 × R2 → ℝ) (hQ : ContDiff ℝ ∞ Q) (v : R2 × R2) (p₀ p₁ : ℝ)
    (hper0 : ∀ (n : ℤ) (b' x : R2), Q (b' + ((n : ℝ) * p₀) • e 0, x) = Q (b', x))
    (hper1 : ∀ (n : ℤ) (b' x : R2), Q (b' + ((n : ℝ) * p₁) • e 1, x) = Q (b', x))
    (ρ : ℝ) (hvan : ∀ (b' x : R2), ρ < ‖x‖ → Q (b', x) = 0) :
    ContDiff ℝ ∞ (fun q ↦ fderiv ℝ Q q v) ∧
    (∀ (n : ℤ) (b' x : R2), fderiv ℝ Q (b' + ((n : ℝ) * p₀) • e 0, x) v = fderiv ℝ Q (b', x) v) ∧
    (∀ (n : ℤ) (b' x : R2), fderiv ℝ Q (b' + ((n : ℝ) * p₁) • e 1, x) v = fderiv ℝ Q (b', x) v) ∧
    (∀ (b' x : R2), ρ < ‖x‖ → fderiv ℝ Q (b', x) v = 0) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ Q) := (contDiff_infty_iff_fderiv.mp hQ).2
  have hshift : ∀ (u : R2), (∀ b' x : R2, Q (b' + u, x) = Q (b', x)) →
      ∀ b' x : R2, fderiv ℝ Q (b' + u, x) v = fderiv ℝ Q (b', x) v := by
    intro u hu b' x
    have hfun : Q = fun q ↦ Q (q + ((u, (0 : R2)) : R2 × R2)) := by
      funext q
      obtain ⟨b'', x''⟩ := q
      change Q (b'', x'') = Q (b'' + u, x'' + 0)
      rw [add_zero, hu]
    conv_rhs => rw [hfun]
    rw [fderiv_comp_add_right]
    simp
  refine ⟨(ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp h1, fun n b' x ↦ hshift _ (hper0 n) b' x,
    fun n b' x ↦ hshift _ (hper1 n) b' x, fun b' x hx ↦ ?_⟩
  apply congrFun (congrArg DFunLike.coe ((hasFDerivAt_zero_of_eventually_const (0 : ℝ) ?_).fderiv))
      v |>.trans ?_
  · have hopen : IsOpen {q : R2 × R2 | ρ < ‖q.2‖} := isOpen_lt continuous_const
        (continuous_norm.comp continuous_snd)
    filter_upwards [hopen.mem_nhds (show ((b', x) : R2 × R2) ∈
        {q : R2 × R2 | ρ < ‖q.2‖} from hx)] with q hq
    obtain ⟨b'', x''⟩ := q
    exact hvan b'' x'' hq
  · rfl

/-- A continuous function periodic in the parameter and vanishing outside a ball in `x` is
bounded. -/
private theorem rowConst_aux_bdd (ρ p₀ p₁ : ℝ) (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (R : R2 × R2 → ℝ)
    (hR : Continuous R)
    (hper0 : ∀ (n : ℤ) (b' x : R2), R (b' + ((n : ℝ) * p₀) • e 0, x) = R (b', x))
    (hper1 : ∀ (n : ℤ) (b' x : R2), R (b' + ((n : ℝ) * p₁) • e 1, x) = R (b', x))
    (hvan : ∀ (b' x : R2), ρ < ‖x‖ → R (b', x) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (b' x : R2), |R (b', x)| ≤ M := by
  set Kb : Set R2 := {b' : R2 | b' 0 ∈ Icc 0 p₀ ∧ b' 1 ∈ Icc 0 p₁}
  have hKbc : IsCompact Kb := by
    have hcl : IsClosed Kb := by
      have h0 : Continuous fun b' : R2 ↦ b' 0 := by fun_prop
      have h1 : Continuous fun b' : R2 ↦ b' 1 := by fun_prop
      exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)
    refine (isCompact_closedBall (0 : R2) (p₀ + p₁)).of_isClosed_subset hcl fun b' hb' ↦ ?_
    rw [mem_closedBall_zero_iff]
    have hdec := norm_smul_e_add_smul_e_le (b' 0) (b' 1)
    have heq : b' = (b' 0) • (e 0 : R2) + (b' 1) • (e 1 : R2) := by ext i; fin_cases i <;> simp [e]
    rw [heq]
    refine hdec.trans ?_
    rw [abs_of_nonneg hb'.1.1, abs_of_nonneg hb'.2.1]
    linarith [hb'.1.2, hb'.2.2]
  have hK : IsCompact (Kb ×ˢ Metric.closedBall (0 : R2) ρ) := hKbc.prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hR.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun b' x ↦ ?_⟩
  by_cases hx : ρ < ‖x‖
  · rw [hvan b' x hx, abs_zero]; exact le_max_right _ _
  · set c0 : ℝ := toIcoMod hp₀ 0 (b' 0)
    set c1 : ℝ := toIcoMod hp₁ 0 (b' 1)
    have hm0 : c0 ∈ Ico (0 : ℝ) (0 + p₀) := toIcoMod_mem_Ico hp₀ 0 (b' 0)
    have hm1 : c1 ∈ Ico (0 : ℝ) (0 + p₁) := toIcoMod_mem_Ico hp₁ 0 (b' 1)
    have hd0 : c0 + (toIcoDiv hp₀ 0 (b' 0) : ℝ) * p₀ = b' 0 := by
      have := toIcoMod_add_toIcoDiv_zsmul hp₀ 0 (b' 0); rw [zsmul_eq_mul] at this; exact this
    have hd1 : c1 + (toIcoDiv hp₁ 0 (b' 1) : ℝ) * p₁ = b' 1 := by
      have := toIcoMod_add_toIcoDiv_zsmul hp₁ 0 (b' 1); rw [zsmul_eq_mul] at this; exact this
    set b'' : R2 := c0 • (e 0 : R2) + c1 • (e 1 : R2) with hb''
    have hb''0 : b'' 0 = c0 := by simp [hb'', e]
    have hb''1 : b'' 1 = c1 := by simp [hb'', e]
    have heq : b' = b'' + ((toIcoDiv hp₀ 0 (b' 0) : ℝ) * p₀) • e 0 +
        ((toIcoDiv hp₁ 0 (b' 1) : ℝ) * p₁) • e 1 := by
      ext i; fin_cases i <;> simp [hb'', e] <;> linarith
    have hval : R (b', x) = R (b'', x) := by grind
    rw [hval]
    have hx' : x ∈ Metric.closedBall (0 : R2) ρ := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact not_lt.1 hx
    have hmem : b'' ∈ Kb := ⟨by rw [hb''0]; exact ⟨hm0.1, by linarith [hm0.2]⟩,
        by rw [hb''1]; exact ⟨hm1.1, by linarith [hm1.2]⟩⟩
    have := hM (b'', x) ⟨hmem, hx'⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)

/-- All derivatives of a smooth profile periodic in the parameter and vanishing outside a ball are
bounded. -/
private theorem rowConst_aux_fbdd (Q : R2 × R2 → ℝ) (hQ : ContDiff ℝ ∞ Q) (ρ p₀ p₁ : ℝ)
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hper0 : ∀ (n : ℤ) (b' x : R2), Q (b' + ((n : ℝ) * p₀) • e 0, x) = Q (b', x))
    (hper1 : ∀ (n : ℤ) (b' x : R2), Q (b' + ((n : ℝ) * p₁) • e 1, x) = Q (b', x))
    (hvan : ∀ (b' x : R2), ρ < ‖x‖ → Q (b', x) = 0) (i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : R2 × R2, ‖iteratedFDeriv ℝ i Q z‖ ≤ M := by
  have hcont : Continuous fun z ↦ ‖iteratedFDeriv ℝ i Q z‖ :=
    (hQ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  have hshift : ∀ (u : R2), (∀ b' x : R2, Q (b' + u, x) = Q (b', x)) →
      ∀ b' x : R2, iteratedFDeriv ℝ i Q (b' + u, x) = iteratedFDeriv ℝ i Q (b', x) := by
    intro u hu b' x
    have hfun : Q = fun q ↦ Q (q + ((u, (0 : R2)) : R2 × R2)) := by
      funext q
      obtain ⟨b'', x''⟩ := q
      change Q (b'', x'') = Q (b'' + u, x'' + 0)
      rw [add_zero, hu]
    conv_rhs => rw [hfun]
    rw [iteratedFDeriv_comp_add_right]
    simp
  obtain ⟨M, hM0, hM⟩ := rowConst_aux_bdd ρ p₀ p₁ hp₀ hp₁ (fun z ↦ ‖iteratedFDeriv ℝ i Q z‖) hcont
    (fun n b' x ↦ by show ‖_‖ = ‖_‖; rw [hshift _ (hper0 n)]) (fun n b' x ↦ by
      show ‖_‖ = ‖_‖; rw [hshift _ (hper1 n)])
    (fun b' x hx ↦ by
      show ‖iteratedFDeriv ℝ i Q (b', x)‖ = 0
      have hopen : IsOpen {q : R2 × R2 | ρ < ‖q.2‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
      have hev : Q =ᶠ[𝓝 ((b', x) : R2 × R2)] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hopen.mem_nhds (show ((b', x) : R2 × R2) ∈
            {q : R2 × R2 | ρ < ‖q.2‖} from hx)] with q hq
        obtain ⟨b'', x''⟩ := q
        exact hvan b'' x'' hq
      rw [← iteratedFDerivWithin_univ, (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq
          (hvan b' x hx),
        iteratedFDerivWithin_univ, iteratedFDeriv_fun_zero]
      simp)
  exact ⟨M, hM0, fun z ↦ by have := hM z.1 z.2; rwa [abs_of_nonneg (norm_nonneg _)] at this⟩

/-- Iterated spatial partials of such a profile are again such profiles. -/
private theorem rowConst_aux_xiter (ρ p₀ p₁ : ℝ) : ∀ (w : List (Fin 2)) (Q : R2 × R2 → ℝ),
    ContDiff ℝ ∞ Q →
    (∀ (n : ℤ) (b' x : R2), Q (b' + ((n : ℝ) * p₀) • e 0, x) = Q (b', x)) →
    (∀ (n : ℤ) (b' x : R2), Q (b' + ((n : ℝ) * p₁) • e 1, x) = Q (b', x)) →
    (∀ (b' x : R2), ρ < ‖x‖ → Q (b', x) = 0) →
    ∃ R : R2 × R2 → ℝ, ContDiff ℝ ∞ R ∧
      (∀ (n : ℤ) (b' x : R2), R (b' + ((n : ℝ) * p₀) • e 0, x) = R (b', x)) ∧
      (∀ (n : ℤ) (b' x : R2), R (b' + ((n : ℝ) * p₁) • e 1, x) = R (b', x)) ∧
      (∀ (b' x : R2), ρ < ‖x‖ → R (b', x) = 0) ∧
      ∀ (b' x : R2), iteratedPartialDeriv w (fun y ↦ Q (b', y)) x = R (b', x)
  | [], Q, hQ, hper0, hper1, hvan => ⟨Q, hQ, hper0, hper1, hvan, fun _ _ ↦ rfl⟩
  | j :: w, Q, hQ, hper0, hper1, hvan => by
    obtain ⟨R', hR', hper0', hper1', hvan', hid'⟩ :=
      rowConst_aux_xiter ρ p₀ p₁ w Q hQ hper0 hper1 hvan
    obtain ⟨hR, hperR0, hperR1, hvanR⟩ :=
      rowConst_aux_dir R' hR' ((0 : R2), EuclideanSpace.single j (1 : ℝ)) p₀ p₁
        hper0' hper1' ρ hvan'
    refine ⟨fun q ↦ fderiv ℝ R' q ((0 : R2), EuclideanSpace.single j (1 : ℝ)), hR, hperR0, hperR1,
        hvanR, fun b' x ↦ ?_⟩
    change ∂[j] (iteratedPartialDeriv w (fun y ↦ Q (b', y))) x = _
    have hfun : iteratedPartialDeriv w (fun y ↦ Q (b', y)) = fun y ↦ R' (b', y) :=
      funext fun y ↦ hid' b' y
    rw [hfun]
    unfold PDE.partialDeriv
    have hd : HasFDerivAt R' (fderiv ℝ R' (b', x)) (b', x) :=
      (hR'.differentiable (by simp) (b', x)).hasFDerivAt
    have hι : HasFDerivAt (fun y : R2 ↦ ((b', y) : R2 × R2)) (ContinuousLinearMap.inr ℝ R2 R2) x :=
      hasFDerivAt_prodMk_right b' x
    have hc : HasFDerivAt (fun y : R2 ↦ R' (b', y))
        ((fderiv ℝ R' (b', x)).comp (ContinuousLinearMap.inr ℝ R2 R2)) x :=
      hd.comp x hι
    rw [hc.fderiv]
    simp

/-- One constant bounds the derivatives up to order `n` of all spatial partials up to order `k` of
such a profile. -/
private theorem rowConst_aux_shapeConst (Q : R2 × R2 → ℝ) (hQ : ContDiff ℝ ∞ Q) (ρ p₀ p₁ : ℝ)
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hper0 : ∀ (n : ℤ) (b' x : R2), Q (b' + ((n : ℝ) * p₀) • e 0, x) = Q (b', x))
    (hper1 : ∀ (n : ℤ) (b' x : R2), Q (b' + ((n : ℝ) * p₁) • e 1, x) = Q (b', x))
    (hvan : ∀ (b' x : R2), ρ < ‖x‖ → Q (b', x) = 0) (k n : ℕ) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ w : List (Fin 2), w.length ≤ k →
      ∃ R : R2 × R2 → ℝ, ContDiff ℝ ∞ R ∧
      (∀ (b' x : R2), iteratedPartialDeriv w (fun y ↦ Q (b', y)) x = R (b', x)) ∧
        ∀ i ≤ n, ∀ z : R2 × R2, ‖iteratedFDeriv ℝ i R z‖ ≤ Cw := by
  classical
  have hw : ∀ w : List (Fin 2), ∃ C : ℝ, 0 ≤ C ∧ ∃ R : R2 × R2 → ℝ, ContDiff ℝ ∞ R ∧
      (∀ (b' x : R2), iteratedPartialDeriv w (fun y ↦ Q (b', y)) x = R (b', x)) ∧
      ∀ i ≤ n, ∀ z : R2 × R2, ‖iteratedFDeriv ℝ i R z‖ ≤ C := by
    intro w
    obtain ⟨R, hR, hR0, hR1, hRv, hid⟩ := rowConst_aux_xiter ρ p₀ p₁ w Q hQ hper0 hper1 hvan
    obtain ⟨C, hC0, hC⟩ := timeReg_bgTimeData_aux_unif n (fun i C ↦
        ∀ z : R2 × R2, ‖iteratedFDeriv ℝ i R z‖ ≤ C)
      (fun i C C' hCC' h z ↦ (h z).trans hCC')
      (fun i _ ↦ rowConst_aux_fbdd R hR ρ p₀ p₁ hp₀ hp₁ hR0 hR1 hRv i)
    exact ⟨C, hC0, R, hR, hid, hC⟩
  choose Cq hCq0 Rq hRq hidq hbq using hw
  set Wk : Finset (List (Fin 2)) := (Finset.range (k + 1)).biUnion
    (fun l ↦ (Finset.univ : Finset (Fin l → Fin 2)).image (fun v ↦ List.ofFn v)) with hWk
  have hWmem : ∀ w : List (Fin 2), w.length ≤ k → w ∈ Wk := by
    intro w hwl
    simp only [hWk, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_univ, true_and]
    exact ⟨w.length, by omega, w.get, List.ofFn_get w⟩
  refine ⟨∑ w ∈ Wk, Cq w, Finset.sum_nonneg fun w _ ↦ hCq0 w, fun w hwl ↦
      ⟨Rq w, hRq w, hidq w, fun i hi z ↦ ?_⟩⟩
  exact (hbq w i hi z).trans (Finset.single_le_sum (fun w' _ ↦ hCq0 w') (hWmem w hwl))

/-- A profile `Q(b', x)` that is smooth, periodic in `b'` with periods `p₀`, `p₁`, and zero for
`|x| > ρ`. -/
@[expose] def ShapeHyp (Q : R2 × R2 → ℝ) (ρ p₀ p₁ : ℝ) : Prop :=
  ContDiff ℝ ∞ Q ∧ 0 < p₀ ∧ 0 < p₁ ∧
    (∀ (n : ℤ) (b' x : R2), Q (b' + ((n : ℝ) * p₀) • e 0, x) = Q (b', x)) ∧
    (∀ (n : ℤ) (b' x : R2), Q (b' + ((n : ℝ) * p₁) • e 1, x) = Q (b', x)) ∧
    (∀ (b' x : R2), ρ < ‖x‖ → Q (b', x) = 0)

open Classical in
/-- The constant of `rowConst_aux_shapeConst` for a profile with `ShapeHyp`, 0 otherwise. -/
noncomputable def CshapeBase (Q : R2 × R2 → ℝ) (ρ p₀ p₁ : ℝ) (k n : ℕ) : ℝ :=
  if h : ShapeHyp Q ρ p₀ p₁ then
    Classical.choose (rowConst_aux_shapeConst Q h.1 ρ p₀ p₁ h.2.1 h.2.2.1 h.2.2.2.1
        h.2.2.2.2.1 h.2.2.2.2.2 k n)
  else 0

/-- `CshapeBase` is nonnegative. -/
theorem CshapeBase_nonneg (Q : R2 × R2 → ℝ) (ρ p₀ p₁ : ℝ) (k n : ℕ) :
    0 ≤ CshapeBase Q ρ p₀ p₁ k n := by
  classical
  unfold CshapeBase
  split_ifs with h
  · exact (Classical.choose_spec (rowConst_aux_shapeConst Q h.1 ρ p₀ p₁ h.2.1 h.2.2.1 h.2.2.2.1
        h.2.2.2.2.1 h.2.2.2.2.2 k n)).1
  · exact le_rfl

/-- Under `ShapeHyp`, `CshapeBase` bounds the derivatives up to order `n` of the spatial partials up
to order `k`. -/
theorem CshapeBase_spec (Q : R2 × R2 → ℝ) (ρ p₀ p₁ : ℝ) (h : ShapeHyp Q ρ p₀ p₁) (k n : ℕ) :
    ∀ w : List (Fin 2), w.length ≤ k →
      ∃ R : R2 × R2 → ℝ, ContDiff ℝ ∞ R ∧
      (∀ (b' x : R2), iteratedPartialDeriv w (fun y ↦ Q (b', y)) x = R (b', x)) ∧
        ∀ i ≤ n, ∀ z : R2 × R2, ‖iteratedFDeriv ℝ i R z‖ ≤ CshapeBase Q ρ p₀ p₁ k n := by
  classical
  unfold CshapeBase
  rw [dite_eq_left h]
  exact (Classical.choose_spec (rowConst_aux_shapeConst Q h.1 ρ p₀ p₁ h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2 k n)).2

/-- The base swirl profile `sin(N₀ (⟨e₂(b₀), x⟩ + b₁)) f(x / ℓ₀)` as a function of the parameters
and the point. -/
@[expose] def baseGθ (Pr : Profiles) (N₀ ℓ₀ : ℝ) : R2 × R2 → ℝ :=
  fun q ↦ Real.sin (N₀ * (inner ℝ (frameE2 (q.1 0)) q.2 + q.1 1)) * Pr.f (ℓ₀⁻¹ • q.2)

/-- The base stream profile with cosine in place of sine. -/
@[expose] def baseGΨ (Pr : Profiles) (N₀ ℓ₀ : ℝ) : R2 × R2 → ℝ :=
  fun q ↦ Real.cos (N₀ * (inner ℝ (frameE2 (q.1 0)) q.2 + q.1 1)) * Pr.f (ℓ₀⁻¹ • q.2)

/-- The base velocity profile, the stream velocity of `baseGΨ` scaled by `r₀`. -/
@[expose] def baseGU (g : RingGeom) (Pr : Profiles) (N₀ ℓ₀ : ℝ) : R2 × R2 → R2 :=
  fun q ↦ g.r₀ • (-((Ring3D.rr g.r₀ q.2)⁻¹) • perpGrad (fun y ↦ baseGΨ Pr N₀ ℓ₀ (q.1, y)) q.2)

/-- The base vorticity profile, `-(1/r) Lop baseGΨ` scaled by `r₀`. -/
@[expose] def baseGω (g : RingGeom) (Pr : Profiles) (N₀ ℓ₀ : ℝ) : R2 × R2 → ℝ :=
  fun q ↦ g.r₀ * (-((Ring3D.rr g.r₀ q.2)⁻¹) * Ring3D.Lop g.r₀ (fun y ↦
    baseGΨ Pr N₀ ℓ₀ (q.1, y)) q.2)

/-- `max (F 0, ..., F m, a)`. -/
@[expose] def supUpTo (F : ℕ → ℝ) (m : ℕ) (a : ℝ) : ℝ :=
  max ((Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)) F) a

/-- `a ≤ supUpTo F m a`. -/
theorem le_supUpTo (F : ℕ → ℝ) (m : ℕ) (a : ℝ) : a ≤ supUpTo F m a := le_max_right _ _

/-- `F l ≤ supUpTo F m a` for `l ≤ m`. -/
theorem apply_le_supUpTo (F : ℕ → ℝ) (m : ℕ) (a : ℝ) (l : ℕ) (hl : l ≤ m) : F l ≤ supUpTo F m a :=
  le_trans (Finset.le_sup' F (Finset.mem_range.2 (Nat.lt_succ_of_le hl))) (le_max_left _ _)

/-- The constant of the base layer rows at time order `j'` and space order `k`. -/
@[expose]
noncomputable def CbaseR (Pr : Profiles) (g : RingGeom) (ℓ₀ N₀ A₀ Θ₀ κc Tstar : ℝ) (Ψ X : ℕ → ℝ)
    (j' k : ℕ) : ℝ :=
  let D : ℝ := supUpTo Ψ j' 1
  let Xb : ℝ := supUpTo X j' 0
  let Dall : ℝ := 4 * D ^ 2 * (j'.factorial : ℝ) * (Xb + 1)
  let Cst : ℝ := 2 ^ j' * ((j'.factorial : ℝ) * (2 * Dall) ^ j')
  let FbΩ : ℝ := (|κc * A₀| * |Tstar| + |κc * A₀| * ((j'.factorial : ℝ) * D ^ j')) / N₀ ^ 2
  Cst * (|Θ₀| * CshapeBase (baseGθ Pr N₀ ℓ₀) ℓ₀ (2 * π) (2 * π / N₀) k j' +
    FbΩ * (CshapeBase (baseGω g Pr N₀ ℓ₀) ℓ₀ (2 * π) (2 * π / N₀) k j' +
      CshapeBase (fun q ↦ baseGU g Pr N₀ ℓ₀ q 0) ℓ₀ (2 * π) (2 * π / N₀) k j' +
      CshapeBase (fun q ↦ baseGU g Pr N₀ ℓ₀ q 1) ℓ₀ (2 * π) (2 * π / N₀) k j'))

/-- `CbaseR` is nonnegative. -/
private theorem CbaseR_nonneg (Pr : Profiles) (g : RingGeom) (ℓ₀ N₀ A₀ Θ₀ κc Tstar : ℝ)
    (Ψ X : ℕ → ℝ) (j' k : ℕ) :
    0 ≤ CbaseR Pr g ℓ₀ N₀ A₀ Θ₀ κc Tstar Ψ X j' k := by
  unfold CbaseR
  have hD : 1 ≤ supUpTo Ψ j' 1 := le_supUpTo _ _ _
  have hX : 0 ≤ supUpTo X j' 0 := le_supUpTo _ _ _
  have h1 := CshapeBase_nonneg (baseGθ Pr N₀ ℓ₀) ℓ₀ (2 * π) (2 * π / N₀) k j'
  have h2 := CshapeBase_nonneg (baseGω g Pr N₀ ℓ₀) ℓ₀ (2 * π) (2 * π / N₀) k j'
  have h3 := CshapeBase_nonneg (fun q ↦ baseGU g Pr N₀ ℓ₀ q 0) ℓ₀ (2 * π) (2 * π / N₀) k j'
  have h4 := CshapeBase_nonneg (fun q ↦ baseGU g Pr N₀ ℓ₀ q 1) ℓ₀ (2 * π) (2 * π / N₀) k j'
  positivity

/-- `CbaseR` without the centre factor. -/
@[expose]
noncomputable def CbaseR0 (Pr : Profiles) (g : RingGeom) (ℓ₀ N₀ A₀ Θ₀ κc Tstar : ℝ) (Ψ : ℕ → ℝ)
    (j' k : ℕ) : ℝ :=
  let D : ℝ := supUpTo Ψ j' 1
  let Dall0 : ℝ := 4 * D ^ 2 * (j'.factorial : ℝ)
  let Cst0 : ℝ := 2 ^ j' * ((j'.factorial : ℝ) * (2 * Dall0) ^ j')
  let FbΩ : ℝ := (|κc * A₀| * |Tstar| + |κc * A₀| * ((j'.factorial : ℝ) * D ^ j')) / N₀ ^ 2
  Cst0 * (|Θ₀| * CshapeBase (baseGθ Pr N₀ ℓ₀) ℓ₀ (2 * π) (2 * π / N₀) k j' +
    FbΩ * (CshapeBase (baseGω g Pr N₀ ℓ₀) ℓ₀ (2 * π) (2 * π / N₀) k j' +
      CshapeBase (fun q ↦ baseGU g Pr N₀ ℓ₀ q 0) ℓ₀ (2 * π) (2 * π / N₀) k j' +
      CshapeBase (fun q ↦ baseGU g Pr N₀ ℓ₀ q 1) ℓ₀ (2 * π) (2 * π / N₀) k j'))

/-- `CbaseR0` is nonnegative. -/
private theorem CbaseR0_nonneg (Pr : Profiles) (g : RingGeom) (ℓ₀ N₀ A₀ Θ₀ κc Tstar : ℝ)
    (Ψ : ℕ → ℝ) (j' k : ℕ) :
    0 ≤ CbaseR0 Pr g ℓ₀ N₀ A₀ Θ₀ κc Tstar Ψ j' k := by
  unfold CbaseR0
  have hD : 1 ≤ supUpTo Ψ j' 1 := le_supUpTo _ _ _
  have h1 := CshapeBase_nonneg (baseGθ Pr N₀ ℓ₀) ℓ₀ (2 * π) (2 * π / N₀) k j'
  have h2 := CshapeBase_nonneg (baseGω g Pr N₀ ℓ₀) ℓ₀ (2 * π) (2 * π / N₀) k j'
  have h3 := CshapeBase_nonneg (fun q ↦ baseGU g Pr N₀ ℓ₀ q 0) ℓ₀ (2 * π) (2 * π / N₀) k j'
  have h4 := CshapeBase_nonneg (fun q ↦ baseGU g Pr N₀ ℓ₀ q 1) ℓ₀ (2 * π) (2 * π / N₀) k j'
  positivity

/-- `CbaseR = CbaseR0 (supUpTo X j' 0 + 1)^j'`. -/
theorem CbaseR_eq (Pr : Profiles) (g : RingGeom) (ℓ₀ N₀ A₀ Θ₀ κc Tstar : ℝ)
    (Ψ X : ℕ → ℝ) (j' k : ℕ) :
    CbaseR Pr g ℓ₀ N₀ A₀ Θ₀ κc Tstar Ψ X j' k = CbaseR0 Pr g ℓ₀ N₀ A₀ Θ₀ κc Tstar Ψ j' k *
      (supUpTo X j' 0 + 1) ^ j' := by
  unfold CbaseR CbaseR0
  simp only []
  rw [show (2 * (4 * supUpTo Ψ j' 1 ^ 2 * (j'.factorial : ℝ) * (supUpTo X j' 0 + 1))) ^ j' =
      (2 * (4 * supUpTo Ψ j' 1 ^ 2 * (j'.factorial : ℝ))) ^ j' * (supUpTo X j' 0 + 1) ^
        j' by rw [← mul_pow]; ring_nf]
  ring

/-- The shape part of the base constant: the sum of `CshapeBase` over the base profiles. -/
@[expose] noncomputable def CbaseS (Pr : Profiles) (g : RingGeom) (ℓ₀ N₀ : ℝ) (k j' : ℕ) : ℝ :=
  CshapeBase (baseGθ Pr N₀ ℓ₀) ℓ₀ (2 * π) (2 * π / N₀) k j' +
    (CshapeBase (baseGω g Pr N₀ ℓ₀) ℓ₀ (2 * π) (2 * π / N₀) k j' +
      CshapeBase (fun q ↦ baseGU g Pr N₀ ℓ₀ q 0) ℓ₀ (2 * π) (2 * π / N₀) k j' +
      CshapeBase (fun q ↦ baseGU g Pr N₀ ℓ₀ q 1) ℓ₀ (2 * π) (2 * π / N₀) k j')

/-- `CbaseS` is nonnegative. -/
theorem CbaseS_nonneg (Pr : Profiles) (g : RingGeom) (ℓ₀ N₀ : ℝ) (k j' : ℕ) :
    0 ≤ CbaseS Pr g ℓ₀ N₀ k j' := by
  unfold CbaseS
  have h1 := CshapeBase_nonneg (baseGθ Pr N₀ ℓ₀) ℓ₀ (2 * π) (2 * π / N₀) k j'
  have h2 := CshapeBase_nonneg (baseGω g Pr N₀ ℓ₀) ℓ₀ (2 * π) (2 * π / N₀) k j'
  have h3 := CshapeBase_nonneg (fun q ↦ baseGU g Pr N₀ ℓ₀ q 0) ℓ₀ (2 * π) (2 * π / N₀) k j'
  have h4 := CshapeBase_nonneg (fun q ↦ baseGU g Pr N₀ ℓ₀ q 1) ℓ₀ (2 * π) (2 * π / N₀) k j'
  linarith

/-- The parameter part of the base constant. -/
noncomputable def PbaseR (N₀ A₀ Θ₀ κc Tstar : ℝ) (Ψ : ℕ → ℝ) (j' : ℕ) : ℝ :=
  let D : ℝ := supUpTo Ψ j' 1
  let Dall0 : ℝ := 4 * D ^ 2 * (j'.factorial : ℝ)
  let Cst0 : ℝ := 2 ^ j' * ((j'.factorial : ℝ) * (2 * Dall0) ^ j')
  let FbΩ : ℝ := (|κc * A₀| * |Tstar| + |κc * A₀| * ((j'.factorial : ℝ) * D ^ j')) / N₀ ^ 2
  Cst0 * (|Θ₀| + FbΩ)

/-- `PbaseR` is nonnegative. -/
theorem PbaseR_nonneg (N₀ A₀ Θ₀ κc Tstar : ℝ) (Ψ : ℕ → ℝ) (j' : ℕ) :
    0 ≤ PbaseR N₀ A₀ Θ₀ κc Tstar Ψ j' := by
  unfold PbaseR
  have hD : 1 ≤ supUpTo Ψ j' 1 := le_supUpTo _ _ _
  positivity

/-- `CbaseR0 ≤ PbaseR CbaseS`. -/
theorem CbaseR0_le (Pr : Profiles) (g : RingGeom) (ℓ₀ N₀ A₀ Θ₀ κc Tstar : ℝ)
    (Ψ : ℕ → ℝ) (j' k : ℕ) :
    CbaseR0 Pr g ℓ₀ N₀ A₀ Θ₀ κc Tstar Ψ j' k ≤
      PbaseR N₀ A₀ Θ₀ κc Tstar Ψ j' * CbaseS Pr g ℓ₀ N₀ k j' := by
  have h1 := CshapeBase_nonneg (baseGθ Pr N₀ ℓ₀) ℓ₀ (2 * π) (2 * π / N₀) k j'
  have h2 := CshapeBase_nonneg (baseGω g Pr N₀ ℓ₀) ℓ₀ (2 * π) (2 * π / N₀) k j'
  have h3 := CshapeBase_nonneg (fun q ↦ baseGU g Pr N₀ ℓ₀ q 0) ℓ₀ (2 * π) (2 * π / N₀) k j'
  have h4 := CshapeBase_nonneg (fun q ↦ baseGU g Pr N₀ ℓ₀ q 1) ℓ₀ (2 * π) (2 * π / N₀) k j'
  have hD : 1 ≤ supUpTo Ψ j' 1 := le_supUpTo _ _ _
  have hC :
      0 ≤
      2 ^ j' * ((j'.factorial : ℝ) * (2 * (4 * supUpTo Ψ j' 1 ^ 2 * (j'.factorial : ℝ))) ^ j') := by
    positivity
  have hF : 0 ≤ (|κc * A₀| * |Tstar| + |κc * A₀| * ((j'.factorial : ℝ) * supUpTo Ψ j' 1 ^ j')) /
      N₀ ^ 2 := by positivity
  have hΘ : 0 ≤ |Θ₀| := abs_nonneg _
  unfold CbaseR0 PbaseR CbaseS
  simp only []
  set C := 2 ^ j' * ((j'.factorial : ℝ) * (2 * (4 * supUpTo Ψ j' 1 ^ 2 * (j'.factorial : ℝ))) ^ j')
  set F := (|κc * A₀| * |Tstar| + |κc * A₀| * ((j'.factorial : ℝ) * supUpTo Ψ j' 1 ^ j')) / N₀ ^ 2
  set a := CshapeBase (baseGθ Pr N₀ ℓ₀) ℓ₀ (2 * π) (2 * π / N₀) k j'
  set bb := CshapeBase (baseGω g Pr N₀ ℓ₀) ℓ₀ (2 * π) (2 * π / N₀) k j'
  set c := CshapeBase (fun q ↦ baseGU g Pr N₀ ℓ₀ q 0) ℓ₀ (2 * π) (2 * π / N₀) k j'
  set d := CshapeBase (fun q ↦ baseGU g Pr N₀ ℓ₀ q 1) ℓ₀ (2 * π) (2 * π / N₀) k j'
  nlinarith [mul_nonneg hC (mul_nonneg hF h1),
      mul_nonneg hC (mul_nonneg hΘ (add_nonneg (add_nonneg h2 h3) h4))]

/-- `CbaseR` with the parameters read off the tower. -/
@[expose]
noncomputable def CbaseRT (Pr : Profiles) (g : RingGeom) (b : Tower.RingBaseParams g) (κc : ℝ)
    (T : Tower.TowerData g κc Pr)
    (Ψ X : ℕ → ℝ) (j' k : ℕ) : ℝ :=
  CbaseR Pr g b.ell0 T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar Ψ X j' k

/-- `CbaseRT` unfolded. -/
@[simp] theorem CbaseRT_eq (Pr : Profiles) (g : RingGeom) (b : Tower.RingBaseParams g) (κc : ℝ)
    (T : Tower.TowerData g κc Pr)
    (Ψ X : ℕ → ℝ) (j' k : ℕ) :
    CbaseRT Pr g b κc T Ψ X j' k = CbaseR Pr g b.ell0 T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc
      T.pl.Tstar Ψ X j' k := by rfl

/-- `CbaseRT` is nonnegative. -/
theorem CbaseRT_nonneg (Pr : Profiles) (g : RingGeom) (b : Tower.RingBaseParams g) (κc : ℝ)
    (T : Tower.TowerData g κc Pr)
    (Ψ X : ℕ → ℝ) (j' k : ℕ) : 0 ≤ CbaseRT Pr g b κc T Ψ X j' k :=
      CbaseR_nonneg _ _ _ _ _ _ _ _ _ _ _ _

/-- The `C^k` norm of the background swirl. -/
@[expose] noncomputable def CgamR (g : RingGeom) (b : Tower.RingBaseParams g) (k : ℕ) : ℝ :=
  (cnorm k b.GamBar).toReal

/-- `CgamR` is nonnegative. -/
theorem CgamR_nonneg (g : RingGeom) (b : Tower.RingBaseParams g) (k : ℕ) : 0 ≤ CgamR g b k :=
  ENNReal.toReal_nonneg

/-- When finite, the `C^k` norm of the background swirl is `CgamR`. -/
theorem cnorm_gamBar_eq (g : RingGeom) (b : Tower.RingBaseParams g) (k : ℕ)
    (h : cnorm k b.GamBar < ⊤) :
    cnorm k b.GamBar = ENNReal.ofReal (CgamR g b k) := by
  unfold CgamR; rw [ENNReal.ofReal_toReal h.ne]

/-- The budget of the base and steering rows up to order `n`: one plus the sum of the base, steering
and swirl constants. -/
@[expose] noncomputable def EbudR (Pr : Profiles) (g : RingGeom) (b : Tower.RingBaseParams g)
    (N₀ A₀ Θ₀ κc Tstar : ℝ) (Ψ : ℕ → ℝ)
    (Csteer : ℕ → ℕ → ℝ) (n : ℕ) (β : ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.range (n + Layer.kmaxβ β + 3), ∑ j' ∈ Finset.range (n + 1),
    (CbaseR0 Pr g b.ell0 N₀ A₀ Θ₀ κc Tstar Ψ j' k + Csteer j' k * Ψ (j' + 1) ^
      (j' + 1) + CgamR g b k)

/-- `EbudR ≥ 1`. -/
theorem EbudR_one_le (Pr : Profiles) (g : RingGeom) (b : Tower.RingBaseParams g)
    (N₀ A₀ Θ₀ κc Tstar : ℝ) (Ψ : ℕ → ℝ)
    (Csteer : ℕ → ℕ → ℝ) (hCst : ∀ j' k, 0 ≤ Csteer j' k) (hΨ : ∀ l, 0 ≤ Ψ l) (n : ℕ) (β : ℝ) :
    1 ≤ EbudR Pr g b N₀ A₀ Θ₀ κc Tstar Ψ Csteer n β := by
  unfold EbudR
  have h : 0 ≤ ∑ k ∈ Finset.range (n + Layer.kmaxβ β + 3), ∑ j' ∈ Finset.range (n + 1),
      (CbaseR0 Pr g b.ell0 N₀ A₀ Θ₀ κc Tstar Ψ j' k + Csteer j' k * Ψ (j' + 1) ^
        (j' + 1) + CgamR g b k) :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j' _ ↦
      add_nonneg (add_nonneg (CbaseR0_nonneg _ _ _ _ _ _ _ _ _ _ _)
        (mul_nonneg (hCst _ _) (pow_nonneg (hΨ _) _)))
        (CgamR_nonneg _ _ _)
  linarith

/-- The profile constant: one plus the sum of the shape, steering and swirl constants up to the
orders the rows need. -/
@[expose]
noncomputable def CprofR (Pr : Profiles) (g : RingGeom) (b : Tower.RingBaseParams g) (N₀ : ℝ)
    (Csteer : ℕ → ℕ → ℝ) (β : ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.range (Layer.kmaxβ β + 3 * Tower.m0β β + 9),
    ((∑ j' ∈ Finset.range (Tower.m0β β + 2),
      (CbaseS Pr g b.ell0 N₀ k j' + Csteer j' k)) + CgamR g b k)

/-- `CprofR ≥ 1`. -/
theorem one_le_CprofR (Pr : Profiles) (g : RingGeom) (b : Tower.RingBaseParams g) (N₀ : ℝ)
    (Csteer : ℕ → ℕ → ℝ)
    (hCst : ∀ j' k, 0 ≤ Csteer j' k) (β : ℝ) : 1 ≤ CprofR Pr g b N₀ Csteer β := by
  unfold CprofR
  have h1 : 0 ≤ ∑ k ∈ Finset.range (Layer.kmaxβ β + 3 * Tower.m0β β + 9),
      ((∑ j' ∈ Finset.range (Tower.m0β β + 2), (CbaseS Pr g b.ell0 N₀ k j' + Csteer j' k)) +
        CgamR g b k) :=
    Finset.sum_nonneg fun k _ ↦ add_nonneg
      (Finset.sum_nonneg fun j' _ ↦ add_nonneg (CbaseS_nonneg _ _ _ _ _ _) (hCst _ _))
        (CgamR_nonneg _ _ _)
  linarith

/-- Each summand of `CprofR` is at most `CprofR`. -/
theorem summand_le_CprofR (Pr : Profiles) (g : RingGeom) (b : Tower.RingBaseParams g) (N₀ : ℝ)
    (Csteer : ℕ → ℕ → ℝ)
    (hCst : ∀ j' k, 0 ≤ Csteer j' k) (β : ℝ) {k j' : ℕ}
    (hk : k ≤ Layer.kmaxβ β + 3 * Tower.m0β β + 8)
    (hj : j' ≤ Tower.m0β β + 1) :
    CbaseS Pr g b.ell0 N₀ k j' + Csteer j' k + CgamR g b k ≤ CprofR Pr g b N₀ Csteer β := by
  unfold CprofR
  have hin : k ∈ Finset.range (Layer.kmaxβ β + 3 * Tower.m0β β + 9) := Finset.mem_range.2 (by omega)
  have hjn : j' ∈ Finset.range (Tower.m0β β + 2) := Finset.mem_range.2 (by omega)
  have h1 : CbaseS Pr g b.ell0 N₀ k j' + Csteer j' k ≤ ∑ j'' ∈ Finset.range (Tower.m0β β + 2),
      (CbaseS Pr g b.ell0 N₀ k j'' + Csteer j'' k) :=
    Finset.single_le_sum (f := fun j'' ↦ CbaseS Pr g b.ell0 N₀ k j'' + Csteer j'' k)
      (fun j'' _ ↦ add_nonneg (CbaseS_nonneg _ _ _ _ _ _) (hCst _ _)) hjn
  have h2 : (∑ j'' ∈ Finset.range (Tower.m0β β + 2), (CbaseS Pr g b.ell0 N₀ k j'' + Csteer j'' k)) +
      CgamR g b k ≤
      ∑ k' ∈ Finset.range (Layer.kmaxβ β + 3 * Tower.m0β β + 9),
        ((∑ j'' ∈ Finset.range (Tower.m0β β + 2), (CbaseS Pr g b.ell0 N₀ k' j'' + Csteer j'' k')) +
          CgamR g b k') :=
    Finset.single_le_sum (f := fun k' ↦
      (∑ j'' ∈ Finset.range (Tower.m0β β + 2),
        (CbaseS Pr g b.ell0 N₀ k' j'' + Csteer j'' k')) + CgamR g b k')
      (fun k' _ ↦ add_nonneg (Finset.sum_nonneg fun j'' _ ↦
        add_nonneg (CbaseS_nonneg _ _ _ _ _ _) (hCst _ _)) (CgamR_nonneg _ _ _)) hin
  linarith

/-- The frequency threshold `exp (max 1 (CprofR³))`. -/
noncomputable def NthrProfR (Pr : Profiles) (g : RingGeom) (b : Tower.RingBaseParams g) (N₀ : ℝ)
    (Csteer : ℕ → ℕ → ℝ) (β : ℝ) : ℝ :=
  Real.exp (max 1 (CprofR Pr g b N₀ Csteer β ^ 3))

/-- Beyond `NthrProfR`, `CprofR³ ≤ log N` and `log N ≥ 1`. -/
theorem NthrProfR_spec (Pr : Profiles) (g : RingGeom) (b : Tower.RingBaseParams g) (N₀ : ℝ)
    (Csteer : ℕ → ℕ → ℝ) (β : ℝ)
    {N : ℝ} (hN : NthrProfR Pr g b N₀ Csteer β ≤ N) : CprofR Pr g b N₀ Csteer β ^ 3 ≤ Real.log N ∧
    1 ≤ Real.log N := by
  have hpos : 0 < NthrProfR Pr g b N₀ Csteer β := Real.exp_pos _
  have h : max 1 (CprofR Pr g b N₀ Csteer β ^ 3) ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (hpos.trans_le hN)]; exact hN
  exact ⟨(le_max_right _ _).trans h, (le_max_left _ _).trans h⟩

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles}

open Classical in
/-- The constant of the steering residual time rows of `ReducedSystem.steer_timeRows_kinRes`. -/
@[expose] noncomputable def CsteerR (g : RingGeom) (η : ℝ → ℝ) (j k : ℕ) : ℝ :=
  if h : ReducedSystem.SteerCutoff η then
    Classical.choose (ReducedSystem.steer_timeRows_kinRes g η h j k) else 0

open Classical in
/-- The constant of the steering kinematic time rows of `ReducedSystem.steer_timeRows_kin`. -/
@[expose] noncomputable def CsteerKinR (g : RingGeom) (η : ℝ → ℝ) (j k : ℕ) : ℝ :=
  if h : ReducedSystem.SteerCutoff η then
    Classical.choose (ReducedSystem.steer_timeRows_kin g η h j k) else 0

/-- The steering kinematic row bound in terms of the bounds `Ψ` on ψ and `X` on the centre. -/
@[expose]
noncomputable def EsteerKinR (g : RingGeom) (b : Tower.RingBaseParams g) (η : ℝ → ℝ) (Ψ X : ℕ → ℝ)
    (j' k : ℕ) : ℝ :=
  CsteerKinR g η j' k * Ψ (j' + 1) * (1 + Ψ (j' + 1)) * (1 + X (j' + 1)) ^ (j' + 1) *
    (1 + CgamR g b (k + j' + 2))

/-- The steering residual row bound in terms of `Ψ` and `X`. -/
@[expose]
noncomputable def EsteerR (g : RingGeom) (b : Tower.RingBaseParams g) (η : ℝ → ℝ) (Ψ X : ℕ → ℝ)
    (j' k : ℕ) : ℝ :=
  CsteerR g η j' k * Ψ (j' + 2) * (1 + Ψ (j' + 2)) * (1 + X (j' + 1)) ^ (j' + 1) *
    (1 + CgamR g b (k + j' + 2)) +
    CsteerR g η j' k * (1 + CgamR g b (k + j' + 2)) ^ 2

/-- The supremum over the tower of the `j'`-th time derivative of ψ, at least 1. -/
@[expose] noncomputable def PsiBar (T : Tower.TowerData g κc Pr) (j' : ℕ) : ℝ :=
  max 1 (sSup ((fun t ↦ |iteratedDerivWithin j' T.pl.ψ (Ici 0) t|) '' Ico 0 T.pl.Tstar))

/-- The supremum over the tower of the `j'`-th time derivative of the centre, at least 0. -/
@[expose] noncomputable def XBar (T : Tower.TowerData g κc Pr) (j' : ℕ) : ℝ :=
  max 0 (sSup ((fun t ↦ ‖iteratedDerivWithin j' T.xc (Ici 0) t‖) '' Ico 0 T.pl.Tstar))

/-- `max (PsiBar 0, ..., PsiBar i, 1)`. -/
@[expose]
noncomputable def PsiMax (T : Tower.TowerData g κc Pr) (i : ℕ) : ℝ := supUpTo (PsiBar T) i 1
/-- `max (XBar 0, ..., XBar i, 0)`. -/
@[expose] noncomputable def XMax (T : Tower.TowerData g κc Pr) (i : ℕ) : ℝ := supUpTo (XBar T) i 0

/-- `PsiBar ≥ 1`. -/
theorem one_le_PsiBar (T : Tower.TowerData g κc Pr) (j' : ℕ) : 1 ≤ PsiBar T j' := le_max_left _ _
/-- `PsiMax ≥ 1`. -/
theorem one_le_PsiMax (T : Tower.TowerData g κc Pr) (i : ℕ) : 1 ≤ PsiMax T i := le_supUpTo _ _ _
/-- `XMax ≥ 0`. -/
theorem XMax_nonneg (T : Tower.TowerData g κc Pr) (i : ℕ) : 0 ≤ XMax T i := le_supUpTo _ _ _

/-- The budget of the tower, `3 EbudR + 2` with the tower's parameters. -/
@[expose]
noncomputable def EbudRT (b : Tower.RingBaseParams g) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (n : ℕ) (β : ℝ) : ℝ :=
  3 * EbudR Pr g b T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar (PsiBar T)
    (CsteerKinR g η) n β + 2

end SolutionConstruction
end Ring
end EulerBlowup
