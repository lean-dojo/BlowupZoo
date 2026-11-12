/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.StageStep.StepRecords.RunFacts.ParkingTime

public import BoussinesqBlowup.Original.SolutionConstruction.ForceSum
import CAS.CEGA
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
# The staircase and the gradient readout

The parking times and flat values of a tower satisfying `TowerSpec` form a staircase
(`StaircaseFacts`, `staircase_facts`, `staircaseOf`): times increasing to `Tstar` and heights
growing faster than any geometric sequence. `readout_grad` shows that at every time `τ < Tstar` the
designed temperature has a point where its gradient is at least half the height of the current
step, and that these heights tend to infinity. The proof writes the temperature during stage `k` as
a finite sum of layers (`designed_theta_fin`), reads each layer's gradient at the origin and at a
second point (`parked_site_grad`, `growing_site_grad_two_points`, `parked_sum_two_points`) and
bounds the errors (`readout_errors_small`). The threshold `NthrShear` absorbs the shear constants
(`shear_absorb`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace SolutionConstruction

open Layer Tower PDE

variable {κ : ℝ} {Pr : Profiles}

/-- The staircase facts of a tower: `t 0 = 0`, strictly increasing times below `Tstar` converging to
it, positive flat values, and `Aflat (n + 1) ≥ q^n Aflat n` eventually for every `q`. -/
structure StaircaseFacts (T : TowerData κ Pr) : Prop where
  /-- The tower starts at time `0`. -/
  t_zero : T.t 0 = 0
  /-- The parking times strictly increase. -/
  t_strictMono : StrictMono T.t
  /-- Every parking time is below `Tstar`. -/
  t_lt : ∀ n, T.t n < T.Tstar
  /-- The parking times converge to `Tstar`. -/
  t_tendsto : Tendsto T.t atTop (𝓝 T.Tstar)
  /-- The flat values are positive. -/
  A_pos : ∀ n, 0 < T.Aflat n
  /-- The flat values grow faster than any geometric sequence. -/
  superexp : ∀ q : ℝ, ∀ᶠ n in atTop, T.Aflat (n + 1) ≥ q ^ n * T.Aflat n

/-- The staircase of a tower, with steps at the parking times and heights the flat values. -/
@[expose] def staircaseOf (T : TowerData κ Pr) (h : StaircaseFacts T) : Staircase T.Tstar :=
  ⟨T.t, T.Aflat, h.t_zero, h.t_strictMono, h.t_lt, h.t_tendsto, h.A_pos, h.superexp⟩

/-- The blowup time of a tower with the staircase facts is positive, since `0 = t 0 < Tstar`. -/
theorem StaircaseFacts.Tstar_pos {T : TowerData κ Pr} (h : StaircaseFacts T) : 0 < T.Tstar := by
  rw [← h.t_zero]
  exact h.t_lt 0

/-- The flat values of a tower with the shared specification are positive. -/
theorem staircase_facts_Apos_aux (NStar : ℝ → ℝ)
    (T : TowerData κ Pr) (hT : TowerSpecCore NStar T) (n : ℕ) : 0 < T.Aflat n :=
  (hT.state (n + 1) (by omega)).Aflat_pos n (by omega)

/-- `Aflat (n + 1) = rho (n + 1) Aflat n`. -/
theorem staircase_facts_succ_aux (NStar Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n : ℕ) :
    T.Aflat (n + 1) = T.rho (n + 1) * T.Aflat n := by
  have h := staircase_facts_Apos_aux NStar T hT.toCore n
  unfold TowerData.rho
  rw [Nat.add_sub_cancel]
  field_simp

/-- `Aflat n ≥ 1e10^n Aflat 0`. -/
theorem staircase_facts_geom_aux (NStar Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n : ℕ) :
    (1e10 : ℝ) ^ n * T.Aflat 0 ≤ T.Aflat n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [staircase_facts_succ_aux NStar Cg T hT n]
    have hρ := (theta_bounded_red_aux NStar Cg T hT (n + 1) (by omega)).S7_rho (n + 1)
        (by omega) le_rfl
    have h0 := staircase_facts_Apos_aux NStar T hT.toCore 0
    calc (1e10 : ℝ) ^ (n + 1) * T.Aflat 0 = 1e10 * ((1e10 : ℝ) ^ n * T.Aflat 0) := by ring
      _ ≤ T.rho (n + 1) * T.Aflat n :=
        mul_le_mul hρ ih (by positivity) (le_trans (by norm_num) hρ)

/-- A tower satisfying `TowerSpec` has the staircase facts. -/
theorem staircase_facts (NStar Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    StaircaseFacts T := by
  obtain ⟨_, _, hlt, htend⟩ := Tstar_le NStar Cg T hT
  have hred := theta_bounded_red_aux NStar Cg T hT
  have hApos := staircase_facts_Apos_aux NStar T hT.toCore
  refine ⟨(hred 1 le_rfl).t_zero, ?_, hlt, htend, hApos, ?_⟩
  · intro a b hab
    exact (hred (b + 1) (by omega)).t_mono (show a ≤ b + 1 by omega) (show b ≤ b + 1 by omega) hab
  · intro q
    have hκ := hT.klog.1
    have h0 := hApos 0
    have htt : Tendsto (fun n : ℕ ↦ κ * T.Aflat 0 * (1e10 : ℝ) ^ n) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos hκ h0) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    filter_upwards [htt.eventually_ge_atTop (max |q| 1), eventually_ge_atTop 1] with n hn hn1
    have hfrak : max |q| 1 ≤ T.frakA n := by
      refine le_trans hn ?_
      unfold TowerData.frakA
      have := staircase_facts_geom_aux NStar Cg T hT n
      nlinarith
    have h1 : 1 ≤ T.frakA n := le_trans (le_max_right _ _) hfrak
    have hgap := (hred (n + 1) (by omega)).S7_gap (n + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hgap
    have hexp : (n : ℝ) ≤ 2.5 + 3.17 * (((n + 1 : ℕ) : ℝ) - 2) := by
      push_cast
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have hrho : (max |q| 1) ^ n ≤ T.rho (n + 1) :=
      calc (max |q| 1) ^ n ≤ T.frakA n ^ n := pow_le_pow_left₀ (by positivity) hfrak n
        _ = T.frakA n ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ T.frakA n ^ (2.5 + 3.17 * (((n + 1 : ℕ) : ℝ) - 2)) :=
          Real.rpow_le_rpow_of_exponent_le h1 hexp
        _ ≤ Real.exp 67 * T.frakA n ^ (2.5 + 3.17 * (((n + 1 : ℕ) : ℝ) - 2)) :=
          le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))
        _ ≤ T.rho (n + 1) := hgap
    rw [staircase_facts_succ_aux NStar Cg T hT n]
    have hAn := hApos n
    calc q ^ n * T.Aflat n ≤ |q| ^ n * T.Aflat n := by
          rw [← abs_pow]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hAn.le
      _ ≤ (max |q| 1) ^ n * T.Aflat n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) n) hAn.le
      _ ≤ T.rho (n + 1) * T.Aflat n := mul_le_mul_of_nonneg_right hrho hAn.le

/-- The stage of the staircase is `k` on `[t k, t (k + 1))`. -/
theorem stage_eq (T : TowerData κ Pr) (h : StaircaseFacts T) (k : ℕ) (τ : ℝ)
    (hτ : τ ∈ Ico (T.t k) (T.t (k + 1))) :
    (staircaseOf T h).stage τ = k := by
  unfold Staircase.stage
  have hmono : StrictMono (staircaseOf T h).t := h.t_strictMono
  have ht : (staircaseOf T h).t = T.t := rfl
  rw [ht] at hmono ⊢
  have hset : {n : ℕ | T.t n ≤ τ} = Set.Iic k := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · intro hn
      by_contra hlt
      push Not at hlt
      have : T.t (k + 1) ≤ T.t n := hmono.monotone (by omega)
      linarith [hτ.2]
    · intro hn
      exact (hmono.monotone hn).trans hτ.1
  rw [hset]
  exact csSup_Iic

/-- The gradient vector of a linear form has norm at most the norm of the form. -/
theorem designed_theta_fin_aux_opnorm (L : R2 →L[ℝ] ℝ) :
    ‖(L (e 0)) • (e 0 : R2) + (L (e 1)) • e 1‖ ≤ ‖L‖ := by
  set v : R2 := (L (e 0)) • (e 0 : R2) + (L (e 1)) • e 1 with hv
  have hv0 : v 0 = L (e 0) := by simp [hv, e]
  have hv1 : v 1 = L (e 1) := by simp [hv, e]
  have hLv : L v = ‖v‖ ^ 2 := by
    have hdec := eq_smul_e_add_smul_e v
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hv0, ← hv1]
    rw [EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]; ring
  by_cases h0 : v = 0
  · rw [h0, norm_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖v‖ := norm_pos_iff.2 h0
    have h1 : ‖v‖ ^ 2 ≤ ‖L‖ * ‖v‖ := by
      rw [← hLv]; exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using L.le_opNorm v)
    nlinarith

/-- During stage `k` the designed temperature is the finite sum of the smooth layers `0` to `k + 1`,
and the gradient of that sum bounds the gradient size of the temperature at every point. -/
theorem designed_theta_fin (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : τ ∈ Ico (T.t k) (T.t (k + 1))) :
    (∀ x, Designed.theta T τ x = ∑ m ∈ Finset.range (k + 2), T.θL m τ x) ∧
    (∀ m ≤ k + 1, ContDiff ℝ ∞ (T.θL m τ)) ∧
    (∀ x₀ : R2, ‖∑ m ∈ Finset.range (k + 2), siteGrad (fun y ↦ T.θL m τ (x₀ + y))‖ ≤
      gradSize (Designed.theta T τ) x₀) := by
  classical
  have hmono : Monotone T.t := by
    intro a b hab
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact ((theta_bounded_red_aux NStar Cg T hT (b + 1) (by omega)).t_mono
        (show a ≤ b + 1 by omega) (show b ≤ b + 1 by omega) h).le
  have hins : ∀ m, m < k + 2 → T.tIn m ≤ τ :=
    fun m hm ↦ le_trans (hmono (show m - 1 ≤ k by omega)) hτ.1
  have hnot : ∀ m, k + 2 ≤ m → ¬ T.tIn m ≤ τ := by
    intro m hm
    have hlt : τ < T.t (k + 1) := hτ.2
    exact not_le.2 (lt_of_lt_of_le hlt (hmono (show k + 1 ≤ m - 1 by omega)))
  have hsum : ∀ x, Designed.theta T τ x = ∑ m ∈ Finset.range (k + 2), T.θL m τ x := by
    intro x
    unfold Designed.theta
    rw [tsum_eq_sum (s := Finset.range (k + 2)) (fun m hm ↦ ?_)]
    · exact Finset.sum_congr rfl fun m hm ↦ by rw [ite_eq_left (hins m (Finset.mem_range.1 hm))]
    · rw [ite_eq_right (hnot m (by have := Finset.mem_range.not.1 hm; omega))]
  have hsmooth : ∀ m ≤ k + 1, ContDiff ℝ ∞ (T.θL m τ) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | hm1
    · subst h0
      have hfun : T.θL 0 τ = fun x ↦
          T.base.Theta0 * Real.sin (inner ℝ (T.xi 0 τ) x) * Pr.χ0 (rot (-(T.ψ τ)) x) :=
        funext fun x ↦ hT.base.theta0 τ hτ0 x
      rw [hfun]
      exact (contDiff_const.mul (Real.contDiff_sin.comp (innerSL ℝ (T.xi 0 τ)).contDiff)).mul
        (Pr.hχ.smooth.comp (stepFacts_suppliers_aux_rot_contDiff _))
    · have hm0 : m ≠ 0 := by omega
      have hI : T.t (k + 2) ∈ T.I (k + 2) := ⟨le_rfl, hmono (by omega)⟩
      obtain ⟨-, -, ⟨R, hKin, hAmp, K, hS4, hG, -⟩, -⟩ :=
        hT.older (k + 2) (by omega) (T.t (k + 2)) hI m hm1 (by omega)
      obtain ⟨hDsel, hrun⟩ := hT.run (k + 1) (by omega)
      have htin : T.tIn m ≤ τ := hins m (by omega)
      have hτ2 : τ ≤ T.t (k + 2) := le_trans hτ.2.le (hmono (by omega))
      have hreal := hrun.realised m hm1 (by omega) R hKin τ ⟨htin, hτ2⟩
      have hN : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right hm0]
      have hthr : Layer.NthrUniform Pr (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N := by
        rw [← hN]; exact (hNuni _ (T.P m).β_pos).trans (hT.thresholds m hm1)
      have hcut :=
        (Layer.nthrUniform_spec Pr (T.P m).β (Cg (T.P m).β) (T.P m) rfl hthr R K
            (T.N (m - 1)) hG hS4 hAmp).2.1
      have hθeq : T.θL m τ = thetaLayer Pr (T.P m) R (T.N (m - 1)) τ := funext fun x ↦ (hreal x).1
      have hcomp : ContDiffOn ℝ ∞ ((fun z : ℝ × R2 ↦ if (T.bg m (T.t (k + 2))).tIn ≤ z.1 then
          thetaLayer Pr (T.P m) R (T.N (m - 1)) z.1 z.2 else 0) ∘ fun y : R2 ↦ (τ, y)) univ :=
        hcut.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y _ ↦
              ⟨show τ ≤ T.t (k + 2) from hτ2, mem_univ _⟩)
      have h2 : ContDiffOn ℝ ∞ (T.θL m τ) univ := hcomp.congr fun y _ ↦ by
        simp only [Function.comp_apply,
            ite_eq_left (show (T.bg m (T.t (k + 2))).tIn ≤ τ from htin), hθeq]
      exact contDiffOn_univ.1 h2
  refine ⟨hsum, hsmooth, fun x₀ ↦ ?_⟩
  have hθfun : Designed.theta T τ = fun x ↦ ∑ m ∈ Finset.range (k + 2), T.θL m τ x := funext hsum
  have hdiff : ∀ m ∈ Finset.range (k + 2), DifferentiableAt ℝ (T.θL m τ) x₀ := fun m hm ↦
    ((hsmooth m (by have := Finset.mem_range.1 hm; omega)).differentiable
      (by simp)).differentiableAt
  have hfd : fderiv ℝ (Designed.theta T τ) x₀ = ∑ m ∈ Finset.range (k + 2),
      fderiv ℝ (T.θL m τ) x₀ := by
    rw [hθfun]; exact fderiv_fun_sum hdiff
  have hsite : ∀ m ∈ Finset.range (k + 2), siteGrad (fun y ↦ T.θL m τ (x₀ + y)) =
      (fderiv ℝ (T.θL m τ) x₀ (e 0)) • e 0 + (fderiv ℝ (T.θL m τ) x₀ (e 1)) • e 1 := by
    intro m _
    unfold siteGrad pd
    rw [fderiv_comp_add_left, add_zero]
  set L := fderiv ℝ (Designed.theta T τ) x₀
  have hvec : ∑ m ∈ Finset.range (k + 2), siteGrad (fun y ↦ T.θL m τ (x₀ + y)) =
      (L (e 0)) • e 0 + (L (e 1)) • e 1 := by
    rw [Finset.sum_congr rfl hsite, Finset.sum_add_distrib, ← Finset.sum_smul,
        ← Finset.sum_smul, hfd]
    simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [hvec]
  exact designed_theta_fin_aux_opnorm L

/-- A rotation of the plane is differentiable. -/
private theorem parked_site_grad_aux_rot_diff (a : ℝ) : Differentiable ℝ (rot a) := by
  have h0 : Differentiable ℝ fun x : R2 ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiable
  have h1 : Differentiable ℝ fun x : R2 ↦ x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiable
  unfold rot
  exact (((h0.const_mul _).sub (h1.const_mul _)).smul_const _).add
    (((h0.const_mul _).add (h1.const_mul _)).smul_const _)

/-- A rotation fixes the origin. -/
private theorem parked_site_grad_aux_rot_zero (a : ℝ) : rot a 0 = 0 := by
  unfold rot; simp

/-- The derivative at the origin of `Θ0 sin ⟨ξ, x⟩ χ (rot a x)` is `Θ0 ξ`, because the sine vanishes
there. -/
theorem parked_site_grad_aux_fderiv (Θ0 a : ℝ) (ξ : R2) (χ : R2 → ℝ) (hχ : IsCoreCutoff χ) :
    fderiv ℝ (fun x : R2 ↦ Θ0 * Real.sin (inner ℝ ξ x) * χ (rot a x)) 0 = Θ0 • innerSL ℝ ξ := by
  have hin : HasFDerivAt (fun x : R2 ↦ inner ℝ ξ x) (innerSL ℝ ξ) 0 := (innerSL ℝ ξ).hasFDerivAt
  have hsin : HasFDerivAt (fun x : R2 ↦ Real.sin (inner ℝ ξ x))
      (Real.cos (inner ℝ ξ (0 : R2)) • innerSL ℝ ξ) 0 :=
    (Real.hasDerivAt_sin _).comp_hasFDerivAt 0 hin
  have hg : HasFDerivAt (fun x : R2 ↦ Θ0 * Real.sin (inner ℝ ξ x))
      (Θ0 • (Real.cos (inner ℝ ξ (0 : R2)) • innerSL ℝ ξ)) 0 :=
    hsin.const_mul Θ0
  have hχd : DifferentiableAt ℝ (fun x : R2 ↦ χ (rot a x)) 0 :=
    ((hχ.smooth.differentiable (by simp)).comp (parked_site_grad_aux_rot_diff a)).differentiableAt
  have hh := hχd.hasFDerivAt
  have hprod := hg.mul hh
  have h0 : Θ0 * Real.sin (inner ℝ ξ (0 : R2)) = 0 := by simp
  have h1 : χ (rot a 0) = 1 := by
    rw [parked_site_grad_aux_rot_zero]; exact hχ.one_on_core 0 (by simp)
  have hfun : (fun x : R2 ↦ Θ0 * Real.sin (inner ℝ ξ x) * χ (rot a x)) =
      (fun x : R2 ↦ Θ0 * Real.sin (inner ℝ ξ x)) * fun x ↦ χ (rot a x) := rfl
  rw [hfun, hprod.fderiv, h0, h1, zero_smul, zero_add, one_smul, inner_zero_right,
      Real.cos_zero, one_smul]

/-- The gradient at the origin of the base temperature is exactly `Theta 0 · xi 0`. -/
private theorem parked_site_grad_aux_base (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (τ : ℝ) (hτ : 0 ≤ τ) :
    siteGrad (T.θL 0 τ) = T.Theta 0 τ • T.xi 0 τ := by
  have hfun : T.θL 0 τ = fun x ↦
      T.base.Theta0 * Real.sin (inner ℝ (T.xi 0 τ) x) * Pr.χ0 (rot (-(T.ψ τ)) x) :=
    funext fun x ↦ hT.base.theta0 τ hτ x
  have hΘ : T.Theta 0 τ = T.base.Theta0 := by unfold TowerData.Theta; simp
  unfold siteGrad pd
  rw [hfun, parked_site_grad_aux_fderiv _ _ _ _ Pr.hχ, hΘ]
  have hc : ∀ i : Fin 2, (T.base.Theta0 • innerSL ℝ (T.xi 0 τ)) (e i) =
      T.base.Theta0 * (T.xi 0 τ) i := by
    intro i
    rw [smul_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1
    have := EuclideanSpace.inner_single_right (𝕜 := ℝ) i (1 : ℝ) (T.xi 0 τ)
    simpa [e] using this
  rw [hc 0, hc 1]
  conv_rhs => rw [eq_smul_e_add_smul_e (T.xi 0 τ)]
  rw [smul_add, smul_smul, smul_smul]

/-- The ramp, growth, `whatD` and wave vector of a matching recipe are those of the tower. -/
theorem parked_site_grad_aux_ident (T : TowerData κ Pr) (m : ℕ) (hm : 1 ≤ m) (τ' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hKin : T.IsKinOn m τ' R) (t : ℝ)
    (ht : t ∈ Icc (T.tIn m) τ') :
    Layer.ramp Pr (T.bg m τ') (T.N (m - 1)) = T.ramp m ∧ R.growth t = T.growth m t ∧
    R.whatD t = T.whatD m t ∧
      R.xi (T.P m).N t = T.xi m t := by
  have hm0 : m ≠ 0 := by omega
  have hN : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right hm0]
  have h0 : T.tIn m ∈ Icc (T.tIn m) τ' := ⟨le_rfl, ht.1.trans ht.2⟩
  have hR := hKin.Rhat_eq (T.tIn m) h0 t ht
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change R.Rhat t (T.tIn m) (e 0) 0 = T.Rhat m t (T.tIn m) (e 0) 0; rw [hR]
  · change R.Rhat t (T.tIn m) (e 0) 1 = T.Rhat m t (T.tIn m) (e 0) 1; rw [hR]
  · have hX : Analysis.Poly.eval (R.Xt t) = T.X m t := funext fun x ↦ hKin.X_eq t ht x
    have hxiN : R.xiN t = T.xiN m t := by
      unfold RecipeKin.xiN Layer.xiN
      rw [TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
      simp only [TowerData.xiN, ite_eq_right hm0]
    unfold RecipeKin.xi TowerData.xi
    rw [hxiN, hN]

/-- After parking, each layer's gradient at the origin is `Theta m · xi m` up to `N m^(-β) Agrad m`.
-/
theorem parked_site_grad (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ∀ m : ℕ, ∀ τ ∈ Ico 0 T.Tstar, T.t m ≤ τ →
      ‖siteGrad (T.θL m τ) - T.Theta m τ • T.xi m τ‖ ≤ T.N m ^ (-(T.P m).β) * T.Agrad m τ := by
  intro m τ hτ htm
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0
    rw [parked_site_grad_aux_base NStar Cg T hT τ hτ.1, sub_self, norm_zero]
    have : 0 ≤ T.Agrad 0 τ := by unfold TowerData.Agrad; positivity
    have hN0 : 0 ≤ T.N 0 := by
      unfold TowerData.N
      simp only [ite_true]
      have h1 := hT.base.N0_ge
      have h2 : κ * T.base.A0 = 1e5 := hT.base.normalisation
      rw [h2] at h1; linarith [Real.sqrt_nonneg (1e5 : ℝ)]
    exact mul_nonneg (Real.rpow_nonneg hN0 _) this
  have hm0 : m ≠ 0 := by omega
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have htin : T.tIn m ≤ τ := le_trans (hmono (show m - 1 ≤ m by omega)) htm
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, τ < T.t k₀ := by
    have := hτ.2; unfold TowerData.Tstar at this; exact (lt_ciSup_iff hbdd).1 this
  set k' := max k₀ m
  have hk1 : 1 ≤ k' := le_trans hm (le_max_right _ _)
  have htk' : τ ≤ T.t (k' + 1) := le_trans hk₀.le (hmono (by omega))
  obtain ⟨hD, hrun⟩ := hT.run k' hk1
  have hI : T.t (k' + 1) ∈ T.I (k' + 1) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R, hKin, hAmp, K, _, _, -⟩, -⟩ :=
    hT.older (k' + 1) (by omega) (T.t (k' + 1)) hI m hm (by omega)
  obtain ⟨tv, hSO⟩ := hT.sizes (k' + 1) (by omega) (T.t (k' + 1)) hI m hm (by omega) R hKin
  have hera : τ ∈ Icc (T.bg m (T.t (k' + 1))).tIn (T.bg m (T.t (k' + 1))).τ := ⟨htin, htk'⟩
  have hreal := hrun.realised m hm (by omega) R hKin τ ⟨htin, htk'⟩
  obtain ⟨hramp, hgr, -, hxi⟩ :=
    parked_site_grad_aux_ident T m hm (T.t (k' + 1)) R hKin τ ⟨htin, htk'⟩
  have hN : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right hm0]
  have hNpos : 0 < (T.P m).N := Real.exp_pos _
  have hramp1 : T.ramp m τ = 1 := by
    unfold TowerData.ramp
    apply Pr.hw.one
    have hre := (theta_bounded_red_aux NStar Cg T hT m hm).ramp_end m hm le_rfl
    have hNprev : 0 < T.N (m - 1) := by
      unfold TowerData.N
      split
      · have h1 := hT.base.N0_ge
        have h2 : κ * T.base.A0 = 1e5 := hT.base.normalisation
        rw [h2] at h1
        have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
        linarith
      · exact Real.exp_pos _
    have hdt : (T.N (m - 1))⁻¹ ≤ τ - T.tIn m := by linarith
    calc (1 : ℝ) = T.N (m - 1) * (T.N (m - 1))⁻¹ := by field_simp
      _ ≤ T.N (m - 1) * (τ - T.tIn m) := mul_le_mul_of_nonneg_left hdt hNprev.le
  have hgr0 : 0 ≤ R.growth τ := (hAmp τ hera).1
  have hRT : R.Theta (Layer.ramp Pr (T.bg m (T.t (k' + 1))) (T.N (m - 1))) (T.P m).thetaSeed τ =
      (T.P m).thetaSeed * R.growth τ := by
    simp only [RecipeKin.Theta]; rw [hramp, hramp1]; ring
  have hTT : T.Theta m τ = -((T.P m).thetaSeed * R.growth τ) := by
    simp only [TowerData.Theta, ite_eq_right hm0, TowerData.sgnAmp, hramp1, ← hgr]; ring
  have hseed : 0 < (T.P m).thetaSeed := Real.rpow_pos_of_pos hNpos _
  have hA : T.Agrad m τ = (T.P m).thetaSeed * R.growth τ * ‖T.xi m τ‖ := by
    unfold TowerData.Agrad; rw [hTT, abs_neg, abs_of_nonneg (mul_nonneg hseed.le hgr0)]
  have hsg := hSO.site_grad τ hera
  rw [hRT, hxi] at hsg
  have hθeq : T.θL m τ = thetaLayer Pr (T.P m) R (T.N (m - 1)) τ := funext fun x ↦ (hreal x).1
  have hrew : siteGrad (T.θL m τ) - T.Theta m τ • T.xi m τ =
      siteGrad (thetaLayer Pr (T.P m) R (T.N (m - 1)) τ) +
        ((T.P m).thetaSeed * R.growth τ) • T.xi m τ := by
    cas
  rw [hrew, hN, hA]
  calc ‖siteGrad (thetaLayer Pr (T.P m) R (T.N (m - 1)) τ) +
        ((T.P m).thetaSeed * R.growth τ) • T.xi m τ‖
      ≤ (T.P m).N ^ (-(T.P m).β) * (R.growth τ * (T.P m).thetaSeed * ‖T.xi m τ‖) := hsg
    _ = (T.P m).N ^ (-(T.P m).β) * ((T.P m).thetaSeed * R.growth τ * ‖T.xi m τ‖) := by ring

/-- `e^3 ≤ 21`. -/
theorem growing_site_grad_two_points_aux_exp3 : Real.exp 3 ≤ 21 := by cega

/-- An entry of a linear map is at most its norm. -/
private theorem growing_site_grad_two_points_aux_coord (L : R2 →L[ℝ] R2) : L (e 0) 0 ≤ ‖L‖ := by
  have h1 : |L (e 0) 0| ≤ ‖L (e 0)‖ := by
    have := PiLp.norm_apply_le (L (e 0)) 0
    rwa [Real.norm_eq_abs] at this
  have h2 : ‖L (e 0)‖ ≤ ‖L‖ := by
    have := L.le_opNorm (e 0)
    have he : ‖(e 0 : R2)‖ = 1 := by simp [e]
    rwa [he, mul_one] at this
  exact (le_abs_self _).trans (h1.trans h2)

/-- The growing child's temperature gradient is `Theta ξ` at the origin and `-Theta ξ` at the point
`x_h = π ξ / |ξ|^2` half a wavelength away, each up to `E = N^(-β) (Agrad + 21 |ξ| θseed)`. -/
theorem growing_site_grad_two_points (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) (τ : ℝ)
    (hτ : τ ∈ Ico (T.t k) (T.t (k + 1))) :
    let ξ := T.xi (k + 1) τ
    let xh : R2 := (Real.pi / ‖ξ‖ ^ 2) • ξ
    let E := T.N (k + 1) ^ (-(T.P (k + 1)).β) *
      (T.Agrad (k + 1) τ + 21 * ‖ξ‖ * (T.P (k + 1)).thetaSeed)
    ‖siteGrad (T.θL (k + 1) τ) - T.Theta (k + 1) τ • ξ‖ ≤ E ∧
    ‖siteGrad (fun y ↦ T.θL (k + 1) τ (xh + y)) + T.Theta (k + 1) τ • ξ‖ ≤ E := by
  intro ξ xh E
  have hm1 : 1 ≤ k + 1 := by omega
  have hm0 : k + 1 ≠ 0 := by omega
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  obtain ⟨hD, hrun⟩ := hT.run (k + 1) hm1
  have hI : T.t (k + 2) ∈ T.I (k + 2) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R, hKin, hAmp, K, hS4, hG, -⟩, -⟩ :=
    hT.older (k + 2) (by omega) (T.t (k + 2)) hI (k + 1) hm1 (by omega)
  obtain ⟨tv, hSO⟩ := hT.sizes (k + 2) (by omega) (T.t (k + 2)) hI (k + 1) hm1 (by omega) R hKin
  have htin : T.tIn (k + 1) ≤ τ := hτ.1
  have htk2 : τ ≤ T.t (k + 2) := hτ.2.le.trans (hmono (by omega))
  have hera : τ ∈ Icc (T.bg (k + 1) (T.t (k + 2))).tIn (T.bg (k + 1) (T.t (k + 2))).τ :=
    ⟨htin, htk2⟩
  have hreal := hrun.realised (k + 1) hm1 (by omega) R hKin τ ⟨htin, htk2⟩
  obtain ⟨_, hgr, -, hxi⟩ :=
    parked_site_grad_aux_ident T (k + 1) hm1 (T.t (k + 2)) R hKin τ ⟨htin, htk2⟩
  have hN : T.N (k + 1) = (T.P (k + 1)).N := by unfold TowerData.N; rw [ite_eq_right hm0]
  have hNpos : 0 < (T.P (k + 1)).N := Real.exp_pos _
  have hthr : Classical.choose (Layer.layer_at_xHalf Pr (T.P (k + 1)).β (Cg (T.P (k + 1)).β)) ≤
      (T.P (k + 1)).N := by
    have h1 := (Tower.thr4_spec Pr Cg Kexp (T.P (k + 1)).β).2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : Tower.thr4Of Pr Cg Kexp (T.P (k + 1)).β ≤
        Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg (T.P (k + 1)).β :=
      le_max_left _ _
    have h3 := hNdom _ (T.P (k + 1)).β_pos
    have h4 := hT.thresholds (k + 1) hm1
    rw [hN] at h4
    linarith
  have hiv :=
    ((Classical.choose_spec (Layer.layer_at_xHalf Pr (T.P (k + 1)).β (Cg (T.P (k + 1)).β)))
    (T.P (k + 1)) rfl hthr R K (T.N (k + 1 - 1)) hG hS4 hAmp τ hera).1
  have hsg := hSO.site_grad τ hera
  have hθeq : T.θL (k + 1) τ = thetaLayer Pr (T.P (k + 1)) R (T.N (k + 1 - 1)) τ :=
    funext fun x ↦ (hreal x).1
  have hRT : R.Theta (Layer.ramp Pr (T.bg (k + 1) (T.t (k + 2))) (T.N (k + 1 - 1)))
      (T.P (k + 1)).thetaSeed τ =
      T.ramp (k + 1) τ * (T.P (k + 1)).thetaSeed * R.growth τ := by rfl
  have hTT : T.Theta (k + 1) τ = -(T.ramp (k + 1) τ * (T.P (k + 1)).thetaSeed * R.growth τ) := by
    simp only [TowerData.Theta, ite_eq_right hm0, TowerData.sgnAmp, ← hgr]; ring
  have hxh : xh = xHalf (T.P (k + 1)) R τ := by
    change (Real.pi / ‖T.xi (k + 1) τ‖ ^ 2) • T.xi (k + 1) τ = _
    unfold Layer.xHalf; rw [hxi]
  have hw01 := wb_mem_Icc Pr (T.N (k + 1 - 1) * (τ - T.tIn (k + 1)))
  have hw0 : 0 ≤ T.ramp (k + 1) τ := hw01.1
  have hgr0 : 0 ≤ R.growth τ := (hAmp τ hera).1
  have hseed : 0 < (T.P (k + 1)).thetaSeed := Real.rpow_pos_of_pos hNpos _
  have hA : T.Agrad (k + 1) τ = T.ramp (k + 1) τ * (T.P (k + 1)).thetaSeed * R.growth τ * ‖ξ‖ := by
    change |T.Theta (k + 1) τ| * ‖T.xi (k + 1) τ‖ = _
    rw [hTT, abs_neg, abs_of_nonneg (by positivity)]
  obtain ⟨-, -, -, hburn, -⟩ := (hT.state (k + 2) (by omega)).2.birth (k + 1) hm1 (by omega)
  have hNprev : 0 < T.N (k + 1 - 1) := by
    unfold TowerData.N
    split
    · have h1 := hT.base.N0_ge
      have h2 : κ * T.base.A0 = 1e5 := hT.base.normalisation
      rw [h2] at h1
      have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
      linarith
    · exact Real.exp_pos _
  have hkey : R.growth τ * (T.P (k + 1)).thetaSeed * ‖ξ‖ ≤ T.Agrad (k + 1) τ +
      21 * ‖ξ‖ * (T.P (k + 1)).thetaSeed := by
    rw [hA]
    have hξ0 : 0 ≤ ‖ξ‖ := norm_nonneg _
    rcases le_or_gt τ (T.tIn (k + 1) + (T.N (k + 1 - 1))⁻¹) with h | h
    · have hR := hburn τ ⟨htin, h⟩
      have hg : R.growth τ ≤ 21 := by
        rw [hgr]
        exact (growing_site_grad_two_points_aux_coord _).trans
            (hR.trans growing_site_grad_two_points_aux_exp3)
      have h1 : (1 - T.ramp (k + 1) τ) * (R.growth τ * (T.P (k + 1)).thetaSeed * ‖ξ‖) ≤
          1 * (21 * (T.P (k + 1)).thetaSeed * ‖ξ‖) :=
        mul_le_mul (by linarith) (by gcongr) (by positivity) zero_le_one
      nlinarith
    · have hr1 : T.ramp (k + 1) τ = 1 := by
        unfold TowerData.ramp
        apply Pr.hw.one
        have hdt : (T.N (k + 1 - 1))⁻¹ ≤ τ - T.tIn (k + 1) := by linarith
        calc (1 : ℝ) = T.N (k + 1 - 1) * (T.N (k + 1 - 1))⁻¹ := by field_simp
          _ ≤ T.N (k + 1 - 1) * (τ - T.tIn (k + 1)) := mul_le_mul_of_nonneg_left hdt hNprev.le
      rw [hr1]
      nlinarith
  have hE : (T.P (k + 1)).N ^ (-(T.P (k + 1)).β) *
      (R.growth τ * (T.P (k + 1)).thetaSeed * ‖R.xi (T.P (k + 1)).N τ‖) ≤ E := by
    rw [hxi]
    change _ ≤ T.N (k + 1) ^ (-(T.P (k + 1)).β) *
        (T.Agrad (k + 1) τ + 21 * ‖ξ‖ * (T.P (k + 1)).thetaSeed)
    rw [hN]
    exact mul_le_mul_of_nonneg_left hkey (Real.rpow_nonneg hNpos.le _)
  constructor
  · have hrew : siteGrad (T.θL (k + 1) τ) - T.Theta (k + 1) τ • ξ =
        siteGrad (thetaLayer Pr (T.P (k + 1)) R (T.N (k + 1 - 1)) τ) +
          R.Theta (Layer.ramp Pr (T.bg (k + 1) (T.t (k + 2))) (T.N (k + 1 - 1)))
            (T.P (k + 1)).thetaSeed τ •
            R.xi (T.P (k + 1)).N τ := by
      rw [hθeq, hTT, hRT, hxi, neg_smul, sub_neg_eq_add]
    rw [hrew]; exact hsg.trans hE
  · have hrew : siteGrad (fun y ↦ T.θL (k + 1) τ (xh + y)) + T.Theta (k + 1) τ • ξ =
        siteGrad (fun y ↦ thetaLayer Pr (T.P (k + 1)) R (T.N (k + 1 - 1)) τ
          (xHalf (T.P (k + 1)) R τ + y)) -
          R.Theta (Layer.ramp Pr (T.bg (k + 1) (T.t (k + 2))) (T.N (k + 1 - 1)))
            (T.P (k + 1)).thetaSeed τ •
            R.xi (T.P (k + 1)).N τ := by
      rw [hθeq, hxh, hTT, hRT, hxi, neg_smul, ← sub_eq_add_neg]
    rw [hrew]; exact hiv.trans hE

/-- The smallness of a built layer above its threshold: `N^(-β/2) ≤ 0.0064`,
`gauge N^(-β/2) ≤ 0.0064`, `N^(-β) ≤ 1e-4`, `κ ≤ gauge` and `gauge^2 N^(-β/2) ≤ 2e-3`. -/
theorem parked_sum_two_points_aux_layer (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (m : ℕ) (hm : 1 ≤ m) :
    0 < κ ∧ 1 ≤ (T.P m).gauge (Cg (T.P m).β) ∧ (T.P m).gammaStar ≤ (T.P m).gauge (Cg (T.P m).β) ∧
      T.N m ^ (-((T.P m).β / 2)) ≤ 0.0064 ∧
      (T.P m).gauge (Cg (T.P m).β) * T.N m ^ (-((T.P m).β / 2)) ≤ 0.0064 ∧
      T.N m ^ (-(T.P m).β) ≤ 1e-4 ∧ κ ≤ (T.P m).gauge (Cg (T.P m).β) ∧
      (T.P m).gauge (Cg (T.P m).β) ^ 2 * T.N m ^ (-((T.P m).β / 2)) ≤ 2e-3 := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have hI : T.t m ∈ T.I m := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R, _, _, K, _, hG, -⟩, -⟩ := hT.older m hm (T.t m) hI m hm le_rfl
  have hN : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right (by omega)]
  have hNpos : 0 < (T.P m).N := Real.exp_pos _
  have hg1 : 1 ≤ (T.P m).gauge (Cg (T.P m).β) := hG.Nprev.1.trans hG.Nprev.2
  have hC : 0 ≤ Cg (T.P m).β := by
    by_contra hC
    push Not at hC
    have hlog : 1 < Real.log (T.P m).N := by
      have h := SolutionConstruction.theta_bounded_logN_aux NStar Cg T hT m hm
      rw [hN] at h
      have h2 : (1 : ℝ) ≤ 2 ^ (m - 1) := one_le_pow₀ (by norm_num)
      linarith
    have := Real.rpow_lt_one_of_one_lt_of_neg hlog hC
    unfold LayerParams.gauge at hg1
    linarith
  have hthr : Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg (T.P m).β ≤ (T.P m).N := by
    rw [← hN]; exact (hNdom _ (T.P m).β_pos).trans (hT.thresholds m hm)
  obtain ⟨-, habs⟩ := Tower.nstar_spec (Tower.thr4Of Pr Cg Kexp) Cg (T.P m).β (T.P m).N
      (T.P m).β_pos hC hthr
  have h12 := habs.abs12
  have hgp : Tower.gaugeP (Cg (T.P m).β) (T.P m).N = (T.P m).gauge (Cg (T.P m).β) := rfl
  rw [hgp] at h12
  set X := (T.P m).gauge (Cg (T.P m).β) * (T.P m).N ^ (-((T.P m).β / 2))
  have hNβ : 0 ≤ (T.P m).N ^ (-((T.P m).β / 2)) := Real.rpow_nonneg hNpos.le _
  have hX0 : 0 ≤ X := mul_nonneg (by linarith) hNβ
  have h7 : (2.645 : ℝ) ≤ Real.sqrt 7 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h3 : 3 * 2.645 * X ≤ 3 * Real.sqrt 7 * X := by nlinarith
  have hXle : X ≤ 0.0064 := by linarith
  have hhalf : (T.P m).N ^ (-((T.P m).β / 2)) ≤ 0.0064 := by nlinarith
  have hsq : (T.P m).N ^ (-(T.P m).β) = ((T.P m).N ^ (-((T.P m).β / 2))) ^ 2 := by cas
  have h13 := habs.abs13
  rw [hgp] at h13
  rw [hN]
  refine ⟨hG.kappa.1, hg1, hG.gammaStar, hhalf, hXle, ?_, hG.kappa.2.1, h13⟩
  rw [hsq]; nlinarith

set_option maxHeartbeats 800000 in
-- 291654 heartbeats: 22 `omega`, 7 `nlinarith`, 20 `linarith`; 278-line proof, 6-line statement
/-- The older layers together have nearly the same gradient at the origin and at `x_h`: the
difference is at most `1e-2 Agrad k`. -/
theorem parked_sum_two_points (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) (τ : ℝ)
    (hτ : τ ∈ Ico (T.t k) (T.t (k + 1))) :
    let ξ := T.xi (k + 1) τ
    let xh : R2 := (Real.pi / ‖ξ‖ ^ 2) • ξ
    ‖∑ m ∈ Finset.range (k + 1), (siteGrad (fun y ↦ T.θL m τ (xh + y)) - siteGrad (T.θL m τ))‖ ≤
      1e-2 * T.Agrad k τ := by
  intro ξ xh
  have hmono : Monotone T.t := by
    intro a b hab
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact ((theta_bounded_red_aux NStar Cg T hT (b + 1) (by omega)).t_mono
        (show a ≤ b + 1 by omega) (show b ≤ b + 1 by omega) h).le
  have hτ0 : 0 ≤ τ := by
    have := hmono (Nat.zero_le k)
    rw [(theta_bounded_red_aux NStar Cg T hT 1 le_rfl).t_zero] at this
    exact this.trans hτ.1
  have hI : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R, hKin, hAmp, K, hS4, hG, -⟩, -⟩ :=
    hT.older (k + 1) (by omega) (T.t (k + 1)) hI (k + 1) (by omega) le_rfl
  have htin : T.tIn (k + 1) ≤ τ := by simpa [TowerData.tIn] using hτ.1
  have hera : τ ∈ Icc (T.bg (k + 1) (T.t (k + 1))).tIn (T.bg (k + 1) (T.t (k + 1))).τ :=
    ⟨htin, hτ.2.le⟩
  set Th : R2 → ℝ := T.Thlt (k + 1) τ with hThdef
  have hBTh : (T.bg (k + 1) (T.t (k + 1))).Th τ = Th := by
    funext x; simp only [TowerData.bg, min_eq_left hτ.2.le, hThdef]
  obtain ⟨hκ, hg1, hγ, hhalf, hX, hNβ, hκP, h13⟩ :=
    parked_sum_two_points_aux_layer NStar Cg Kexp hNdom T hT (k + 1) (by omega)
  set P := (T.P (k + 1)).gauge (Cg (T.P (k + 1)).β) with hPdef
  have hP0 : 0 ≤ P := by linarith
  have hKP : K.P ≤ P := hG.P
  have hM : Analysis.cnormOn (Metric.ball (0 : R2) 2) 2 Th ≤ ENNReal.ofReal (P ^ 3) := by
    have h := hS4.taylorTh τ hera 2 (by omega)
    rw [hBTh] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    change K.P ^ 3 ≤ P ^ 3
    by_cases hK0 : 0 ≤ K.P
    · exact pow_le_pow_left₀ hK0 hKP 3
    · push Not at hK0
      have : K.P ^ 3 ≤ 0 := by
        have : K.P ^ 3 = K.P * K.P ^ 2 := by ring
        rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hK0.le (sq_nonneg _)
      linarith [pow_nonneg hP0 3]
  have hsm := (designed_theta_fin NStar Cg hNuni T hT k τ hτ0 hτ).2.1
  have hThs : ContDiff ℝ ∞ Th := by
    have : Th = fun x ↦ ∑ m ∈ Finset.range (k + 1), T.θL m τ x := by rw [hThdef]; rfl
    rw [this]
    exact ContDiff.sum fun m hm ↦ hsm m (by have := Finset.mem_range.1 hm; omega)
  have hpd_s : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i Th) := fun i ↦
    (hThs.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
  have hpd_d : ∀ i : Fin 2, Differentiable ℝ (pd i Th) := fun i ↦ (hpd_s i).differentiable (by simp)
  have hsecond : ∀ i j : Fin 2, ∀ x ∈ Metric.ball (0 : R2) 2, |pd j (pd i Th) x| ≤ P ^ 3 := by
    intro i j x hx
    have := Evolution.abs_iterPartial_le_of_cnormOn (pow_nonneg hP0 3) hM [j, i] (by simp) x hx
    have hrw : iteratedPartialDeriv [j, i] Th x = pd j (pd i Th) x := rfl
    rwa [hrw] at this
  have hgradbd : ∀ i : Fin 2, ∀ x ∈ Metric.ball (0 : R2) 2, ‖fderiv ℝ (pd i Th) x‖ ≤ 2 * P ^ 3 := by
    intro i x hx
    refine (BoussinesqBlowup.norm_le_abs_apply_e_add _).trans ?_
    have h0 := hsecond i 0 x hx
    have h1 := hsecond i 1 x hx
    unfold pd at h0 h1 ⊢
    linarith
  have hm0 : k + 1 ≠ 0 := by omega
  have hN : T.N (k + 1) = (T.P (k + 1)).N := by unfold TowerData.N; rw [ite_eq_right hm0]
  have hNpos : 0 < (T.P (k + 1)).N := Real.exp_pos _
  obtain ⟨-, -, -, hxi⟩ := parked_site_grad_aux_ident T (k + 1) (by omega) (T.t (k + 1)) R hKin τ
      ⟨htin, hτ.2.le⟩
  have hst := (hS4.stretch τ hera).1
  have hξlow : (T.P (k + 1)).N * (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖ξ‖ := by
    change _ ≤ ‖T.xi (k + 1) τ‖
    rw [← hxi]; unfold RecipeKin.xi
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
    exact mul_le_mul_of_nonneg_left hst hNpos.le
  have hlogN : 316 ≤ Real.log (T.P (k + 1)).N := by
    have h := SolutionConstruction.theta_bounded_logN_aux NStar Cg T hT (k + 1) (by omega)
    rw [hN] at h
    have h2 : (1 : ℝ) ≤ 2 ^ (k + 1 - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hNbig : (1000 : ℝ) ≤ (T.P (k + 1)).N := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ Real.log (T.P (k + 1)).N by linarith)
    rw [Real.exp_log hNpos] at this; nlinarith
  have h2r : (0.7 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
  have hξpos : 0 < ‖ξ‖ := by nlinarith
  have hξbig : (700 : ℝ) ≤ ‖ξ‖ := by nlinarith
  have hxh_norm : ‖xh‖ = Real.pi / ‖ξ‖ := by
    change ‖(Real.pi / ‖ξ‖ ^ 2) • ξ‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hxh_ball : xh ∈ Metric.ball (0 : R2) 2 := by
    rw [Metric.mem_ball, dist_zero_right, hxh_norm, div_lt_iff₀ hξpos]
    nlinarith [Real.pi_lt_four]
  have h0_ball : (0 : R2) ∈ Metric.ball (0 : R2) 2 := Metric.mem_ball_self two_pos
  have hmv : ∀ i : Fin 2, |pd i Th xh - pd i Th 0| ≤ 2 * P ^ 3 * ‖xh‖ := by
    intro i
    have := (convex_ball (0 : R2) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hpd_d i) x) (fun x hx ↦ hgradbd i x hx) h0_ball hxh_ball
    rw [sub_zero, Real.norm_eq_abs] at this
    exact this
  have hdiff : ∀ x : R2, ∀ m ∈ Finset.range (k + 1), DifferentiableAt ℝ (T.θL m τ) x := fun x m hm ↦
    ((hsm m (by have := Finset.mem_range.1 hm; omega)).differentiable (by simp)).differentiableAt
  have hfd : ∀ x : R2, fderiv ℝ Th x = ∑ m ∈ Finset.range (k + 1), fderiv ℝ (T.θL m τ) x := by
    intro x
    have : Th = fun y ↦ ∑ m ∈ Finset.range (k + 1), T.θL m τ y := by rw [hThdef]; rfl
    rw [this]; exact fderiv_fun_sum (hdiff x)
  have hG : ∀ x : R2, ∑ m ∈ Finset.range (k + 1), siteGrad (fun y ↦ T.θL m τ (x + y)) =
      (pd 0 Th x) • e 0 + (pd 1 Th x) • e 1 := by
    intro x
    have hsite : ∀ m ∈ Finset.range (k + 1), siteGrad (fun y ↦ T.θL m τ (x + y)) =
        (fderiv ℝ (T.θL m τ) x (e 0)) • e 0 + (fderiv ℝ (T.θL m τ) x (e 1)) • e 1 := by
      intro m _; unfold siteGrad pd; rw [fderiv_comp_add_left, add_zero]
    rw [Finset.sum_congr rfl hsite, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul]
    unfold pd
    rw [hfd x]
    simp only [FunLike.coe_sum, Finset.sum_apply]
  have hG0 : ∑ m ∈ Finset.range (k + 1), siteGrad (T.θL m τ) = (pd 0 Th 0) • e 0 +
      (pd 1 Th 0) • e 1 := by
    have := hG 0
    simpa only [zero_add] using this
  have hLHS : ‖∑ m ∈ Finset.range (k + 1),
      (siteGrad (fun y ↦ T.θL m τ (xh + y)) - siteGrad (T.θL m τ))‖ ≤
      4 * P ^ 3 * ‖xh‖ := by
    rw [Finset.sum_sub_distrib, hG xh, hG0]
    have hvec : (pd 0 Th xh) • (e 0 : R2) + (pd 1 Th xh) • e 1 -
        ((pd 0 Th 0) • e 0 + (pd 1 Th 0) • e 1) =
        (pd 0 Th xh - pd 0 Th 0) • e 0 + (pd 1 Th xh - pd 1 Th 0) • e 1 := by
      rw [sub_smul, sub_smul]; abel
    rw [hvec]
    have he : ∀ i : Fin 2, ‖(e i : R2)‖ = 1 := fun i ↦ by simp [e]
    calc ‖(pd 0 Th xh - pd 0 Th 0) • (e 0 : R2) + (pd 1 Th xh - pd 1 Th 0) • e 1‖
        ≤ ‖(pd 0 Th xh - pd 0 Th 0) • (e 0 : R2)‖ + ‖(pd 1 Th xh - pd 1 Th 0) • (e 1 : R2)‖ :=
          norm_add_le _ _
      _ = |pd 0 Th xh - pd 0 Th 0| + |pd 1 Th xh - pd 1 Th 0| := by
          rw [norm_smul, norm_smul, he 0, he 1, mul_one, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 2 * P ^ 3 * ‖xh‖ + 2 * P ^ 3 * ‖xh‖ := add_le_add (hmv 0) (hmv 1)
      _ = 4 * P ^ 3 * ‖xh‖ := by ring
  have hxh_le : ‖xh‖ ≤ 4.5 * (T.P (k + 1)).N⁻¹ := by
    rw [hxh_norm, div_le_iff₀ hξpos]
    have : Real.pi ≤ 3.15 := by linarith [Real.pi_lt_d2]
    have hNinv : (T.P (k + 1)).N⁻¹ * ‖ξ‖ ≥ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hξlow (inv_nonneg.2 hNpos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul] at this
    nlinarith
  have hthr : Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg (T.P (k + 1)).β ≤ (T.P (k + 1)).N := by
    rw [← hN]; exact (hNdom _ (T.P (k + 1)).β_pos).trans (hT.thresholds (k + 1) (by omega))
  have hC : 0 ≤ Cg (T.P (k + 1)).β := by
    by_contra hC'
    push Not at hC'
    have hlog1 : 1 < Real.log (T.P (k + 1)).N := by linarith
    have := Real.rpow_lt_one_of_one_lt_of_neg hlog1 hC'
    have : P < 1 := by rw [hPdef]; unfold LayerParams.gauge; exact this
    linarith
  obtain ⟨-, habs⟩ := Tower.nstar_spec (Tower.thr4Of Pr Cg Kexp) Cg (T.P (k + 1)).β (T.P (k + 1)).N
      (T.P (k + 1)).β_pos hC hthr
  have habs1 := habs.abs1 P hP0 (le_of_eq rfl)
  rw [hN] at hX hhalf h13
  have hNh0 : 0 ≤ (T.P (k + 1)).N ^ (-((T.P (k + 1)).β / 2)) := Real.rpow_nonneg hNpos.le _
  have hhalf_le : (T.P (k + 1)).N ^ (-(1 / 2 : ℝ)) ≤ (T.P (k + 1)).N ^ (-((T.P (k + 1)).β / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [(T.P (k + 1)).β_le])
  have hfull_le : (T.P (k + 1)).N ^ (-(1 / 2 : ℝ)) ≤ (T.P (k + 1)).N ^ (-(T.P (k + 1)).β) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [(T.P (k + 1)).β_le])
  have hsqβ : (T.P (k + 1)).N ^ (-(T.P (k + 1)).β) =
      (T.P (k + 1)).N ^ (-((T.P (k + 1)).β / 2)) * (T.P (k + 1)).N ^ (-((T.P (k + 1)).β / 2)) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have hP4 : P ^ 4 * (T.P (k + 1)).N⁻¹ ≤ 6.4e-6 := by
    have h1 : P ^ 4 * (T.P (k + 1)).N⁻¹ = (2 * P * (T.P (k + 1)).N⁻¹) * (P ^ 3 / 2) := by ring
    have h2 : (2 * P * (T.P (k + 1)).N⁻¹) * (P ^ 3 / 2) ≤
        (T.P (k + 1)).N ^ (-(T.P (k + 1)).β) * (P ^ 3 / 2) :=
      mul_le_mul_of_nonneg_right (habs1.trans hfull_le) (by positivity)
    have h3 : (T.P (k + 1)).N ^ (-(T.P (k + 1)).β) * (P ^ 3 / 2) =
        ((P ^ 2 * (T.P (k + 1)).N ^ (-((T.P (k + 1)).β / 2))) *
          (P * (T.P (k + 1)).N ^ (-((T.P (k + 1)).β / 2)))) / 2 := by
      rw [hsqβ]; ring
    have h4 : (P ^ 2 * (T.P (k + 1)).N ^ (-((T.P (k + 1)).β / 2))) *
        (P * (T.P (k + 1)).N ^ (-((T.P (k + 1)).β / 2))) ≤
        2e-3 * 0.0064 := mul_le_mul h13 hX (mul_nonneg hP0 hNh0) (by norm_num)
    rw [h1]
    refine h2.trans ?_
    rw [h3]
    linarith
  have hAw : Real.exp (-(1e-6 : ℝ)) * T.Aflat k ≤ T.Agrad k τ := by
    have hW := hT.windows (k + 1) (by omega) (T.t (k + 1)) hI k (by omega)
    have hu : τ ∈ Icc (T.tIn k) (T.t (k + 1)) :=
      ⟨le_trans (hmono (show k - 1 ≤ k by omega)) hτ.1, hτ.2.le⟩
    have hg := (hW.grad τ hu hτ.1).1
    have hA : 0 < T.Aflat k :=
      (theta_bounded_red_aux NStar Cg T hT (k + 1) (by omega)).Aflat_pos k (by omega)
    rwa [le_div_iff₀ hA] at hg
  have he : (0.99 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by cega
  have hAkP : 0.69 ≤ T.Agrad k τ * P := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      have hN0pos : 0 < T.base.N0 := by
        have h1 := hT.base.N0_ge
        have h2 : κ * T.base.A0 = 1e5 := hT.base.normalisation
        rw [h2] at h1
        have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
        linarith
      have hA0pos : 0 < T.base.A0 := by
        have h2 : κ * T.base.A0 = 1e5 := hT.base.normalisation
        by_contra h; push Not at h
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hκ.le h]
      have hA0 : T.Aflat 0 = T.base.A0 := by
        unfold TowerData.Aflat TowerData.Agrad
        have hΘ : T.Theta 0 (T.t 0) = T.base.Theta0 := by unfold TowerData.Theta; simp
        have hξ0 : ‖T.xi 0 (T.t 0)‖ = |T.base.N0| := by
          have hf : ‖frameE2 (T.ψ (T.t 0))‖ = 1 := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
            simp only [frameE2, Real.norm_eq_abs, sq_abs]
            simp [e, Real.sin_sq_add_cos_sq]
          simp only [TowerData.xi, TowerData.xiN, TowerData.N, ite_true, norm_smul,
              Real.norm_eq_abs, hf, mul_one]
        rw [hΘ, hξ0, BaseParams.Theta0, abs_neg, abs_div, abs_of_pos hN0pos, abs_of_pos hA0pos,
          div_mul_cancel₀ _ hN0pos.ne']
      have hnorm : κ * T.base.A0 = 1e5 := hT.base.normalisation
      rw [hA0] at hAw
      have hAP : 1e5 ≤ T.base.A0 * P :=
        calc (1e5 : ℝ) = T.base.A0 * κ := by rw [← hnorm, mul_comm]
          _ ≤ T.base.A0 * P := mul_le_mul_of_nonneg_left hκP hA0pos.le
      have h1 : 0.99 * T.base.A0 ≤ T.Agrad 0 τ :=
        (mul_le_mul_of_nonneg_right he hA0pos.le).trans hAw
      calc (0.69 : ℝ) ≤ 0.99 * 1e5 := by norm_num
        _ ≤ 0.99 * (T.base.A0 * P) := mul_le_mul_of_nonneg_left hAP (by norm_num)
        _ = (0.99 * T.base.A0) * P := by ring
        _ ≤ T.Agrad 0 τ * P := mul_le_mul_of_nonneg_right h1 hP0
    · have hIk : T.t k ∈ T.I k := ⟨le_rfl, hmono (by omega)⟩
      obtain ⟨-, -, ⟨R', hKin', _, K', hS4', _, -⟩, -⟩ := hT.older k hk (T.t k) hIk k hk le_rfl
      obtain ⟨tv, hSO⟩ := hT.sizes k hk (T.t k) hIk k hk le_rfl R' hKin'
      have htink : T.tIn k ≤ T.t k := hmono (show k - 1 ≤ k by omega)
      obtain ⟨hramp', hgr', -, hxi'⟩ :=
        parked_site_grad_aux_ident T k hk (T.t k) R' hKin' (T.t k) ⟨htink, le_rfl⟩
      have hk0 : k ≠ 0 := by omega
      have hNk : T.N k = (T.P k).N := by unfold TowerData.N; rw [ite_eq_right hk0]
      have hNkpos : 0 < (T.P k).N := Real.exp_pos _
      have hNk1 : 1 ≤ (T.P k).N := by
        have hlog := SolutionConstruction.theta_bounded_logN_aux NStar Cg T hT k hk
        rw [hNk] at hlog
        have h2 : (0 : ℝ) < 2 ^ (k - 1) := pow_pos (by norm_num) _
        exact (Real.log_nonneg_iff hNkpos).1 (by linarith)
      have hTT : |T.Theta k (T.t k)| = (T.P k).thetaPark := by
        have : T.Theta k (T.t k) =
            -(R'.Theta (Layer.ramp Pr (T.bg k (T.t k)) (T.N (k - 1)))
              (T.P k).thetaSeed (T.t k)) := by
          simp only [TowerData.Theta, ite_eq_right hk0, TowerData.sgnAmp,
              RecipeKin.Theta, hramp', hgr']; ring
        rw [this, abs_neg, hSO.parked_amp]
        exact abs_of_nonneg (Real.rpow_nonneg hNkpos.le _)
      have hst' := (hS4'.stretch (T.t k) ⟨htink, le_rfl⟩).1
      have hξk : (T.P k).N * (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.xi k (T.t k)‖ := by
        rw [← hxi']; unfold RecipeKin.xi
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNkpos]
        exact mul_le_mul_of_nonneg_left hst' hNkpos.le
      have hβexp : 1 ≤ (T.P k).thetaPark * (T.P k).N := by
        unfold LayerParams.thetaPark
        rw [← Real.rpow_add_one hNkpos.ne']
        exact Real.one_le_rpow hNk1 (by linarith [(T.P k).β_pos])
      have hAflat : 0.7 ≤ T.Aflat k := by
        unfold TowerData.Aflat TowerData.Agrad
        rw [hTT]
        have h20 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
        calc (0.7 : ℝ) ≤ 1 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
          _ ≤ ((T.P k).thetaPark * (T.P k).N) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hβexp h20
          _ = (T.P k).thetaPark * ((T.P k).N * (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
          _ ≤ (T.P k).thetaPark * ‖T.xi k (T.t k)‖ :=
              mul_le_mul_of_nonneg_left hξk (Real.rpow_nonneg hNkpos.le _)
      have hAk : 0.99 * 0.7 ≤ T.Agrad k τ :=
        (mul_le_mul he hAflat (by norm_num) (Real.exp_pos _).le).trans hAw
      have hAk0 : 0 ≤ T.Agrad k τ := by unfold TowerData.Agrad; positivity
      nlinarith [mul_le_mul hAk hg1 (by norm_num) hAk0]
  have hPpos : 0 < P := by linarith
  refine le_of_mul_le_mul_right ?_ hPpos
  calc ‖∑ m ∈ Finset.range (k + 1),
        (siteGrad (fun y ↦ T.θL m τ (xh + y)) - siteGrad (T.θL m τ))‖ * P
      ≤ (4 * P ^ 3 * ‖xh‖) * P := mul_le_mul_of_nonneg_right hLHS hP0
    _ ≤ (4 * P ^ 3 * (4.5 * (T.P (k + 1)).N⁻¹)) * P := by gcongr
    _ = 18 * (P ^ 4 * (T.P (k + 1)).N⁻¹) := by ring
    _ ≤ 18 * 6.4e-6 := by linarith [hP4]
    _ ≤ 1e-2 * T.Agrad k τ * P := by linarith [hAkP]

/-- The errors of the readout are small: `N m^(-β) ≤ 1e-4` for every layer, the child's error is at
most `1e-3 Agrad k`, and the parent's gradient is at least `e^(-1e-6) Aflat k`. -/
theorem readout_errors_small (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) (τ : ℝ)
    (hτ : τ ∈ Ico (T.t k) (T.t (k + 1))) :
    (∀ m, 1 ≤ m → T.N m ^ (-(T.P m).β) ≤ 1e-4) ∧
    21 * ‖T.xi (k + 1) τ‖ * (T.P (k + 1)).thetaSeed * T.N (k + 1) ^ (-(T.P (k + 1)).β) ≤
      1e-3 * T.Agrad k τ ∧
    Real.exp (-(1e-6 : ℝ)) * T.Aflat k ≤ T.Agrad k τ := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  refine ⟨fun m hm ↦
      (parked_sum_two_points_aux_layer NStar Cg Kexp hNdom T hT m hm).2.2.2.2.2.1, ?_, ?_⟩
  swap
  · have ht' : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, hmono (by omega)⟩
    have hW := hT.windows (k + 1) (by omega) (T.t (k + 1)) ht' k (by omega)
    have hu : τ ∈ Icc (T.tIn k) (T.t (k + 1)) :=
      ⟨le_trans (hmono (show k - 1 ≤ k by omega)) hτ.1, hτ.2.le⟩
    have hg := (hW.grad τ hu hτ.1).1
    have hA : 0 < T.Aflat k :=
      (theta_bounded_red_aux NStar Cg T hT (k + 1) (by omega)).Aflat_pos k (by omega)
    rwa [le_div_iff₀ hA] at hg
  · obtain ⟨hκ, hg1, hγ, hhalf, hX, -, hκP, h13⟩ := parked_sum_two_points_aux_layer NStar Cg Kexp
        hNdom T hT (k + 1) (by omega)
    have hN : T.N (k + 1) = (T.P (k + 1)).N := by unfold TowerData.N; rw [ite_eq_right (by omega)]
    have hNpos : 0 < (T.P (k + 1)).N := Real.exp_pos _
    have hN1 : 1 ≤ (T.P (k + 1)).N := by
      have hlog := SolutionConstruction.theta_bounded_logN_aux NStar Cg T hT (k + 1) (by omega)
      rw [hN] at hlog
      have h2 : (0 : ℝ) < 2 ^ (k + 1 - 1) := pow_pos (by norm_num) _
      exact (Real.log_nonneg_iff hNpos).1 (by linarith)
    have ht' : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, hmono (by omega)⟩
    obtain ⟨hL, -, -, -⟩ := hT.older (k + 1) (by omega) (T.t (k + 1)) ht' (k + 1) (by omega) le_rfl
    have hstretch := hL.stretch τ ⟨by simpa [TowerData.tIn] using hτ.1, hτ.2.le⟩
    rw [hN] at hstretch
    have hseed : (T.P (k + 1)).thetaSeed ≤ (T.P (k + 1)).N ^ (-(1 : ℝ)) := by
      unfold LayerParams.thetaSeed
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hseed0 : 0 ≤ (T.P (k + 1)).thetaSeed := Real.rpow_nonneg hNpos.le _
    have hNβ0 : 0 ≤ (T.P (k + 1)).N ^ (-(T.P (k + 1)).β) := Real.rpow_nonneg hNpos.le _
    have hsq : (T.P (k + 1)).N ^ (-(T.P (k + 1)).β) =
        ((T.P (k + 1)).N ^ (-((T.P (k + 1)).β / 2))) ^ 2 := by
      cas
    have hinv : (T.P (k + 1)).N * (T.P (k + 1)).N ^ (-(1 : ℝ)) = 1 := by
      rw [Real.rpow_neg_one, mul_inv_cancel₀ hNpos.ne']
    have hAw : Real.exp (-(1e-6 : ℝ)) * T.Aflat k ≤ T.Agrad k τ := by
      have hW := hT.windows (k + 1) (by omega) (T.t (k + 1)) ht' k (by omega)
      have hu : τ ∈ Icc (T.tIn k) (T.t (k + 1)) :=
        ⟨le_trans (hmono (show k - 1 ≤ k by omega)) hτ.1, hτ.2.le⟩
      have hg := (hW.grad τ hu hτ.1).1
      have hA : 0 < T.Aflat k :=
        (theta_bounded_red_aux NStar Cg T hT (k + 1) (by omega)).Aflat_pos k (by omega)
      rwa [le_div_iff₀ hA] at hg
    have he : (0.99 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by cega
    have hLHS1 : 21 * ‖T.xi (k + 1) τ‖ * (T.P (k + 1)).thetaSeed * T.N (k + 1) ^
        (-(T.P (k + 1)).β) ≤
        21 * (T.P (k + 1)).gauge (Cg (T.P (k + 1)).β) * (T.P (k + 1)).N ^ (-(T.P (k + 1)).β) := by
      rw [hN]
      have h1 : ‖T.xi (k + 1) τ‖ * (T.P (k + 1)).thetaSeed ≤
          (T.P (k + 1)).gauge (Cg (T.P (k + 1)).β) := by
        calc ‖T.xi (k + 1) τ‖ * (T.P (k + 1)).thetaSeed
            ≤ ((T.P (k + 1)).gammaStar * (T.P (k + 1)).N) * (T.P (k + 1)).N ^ (-(1 : ℝ)) :=
              mul_le_mul hstretch hseed hseed0 (by nlinarith [norm_nonneg (T.xi (k + 1) τ)])
          _ = (T.P (k + 1)).gammaStar := by rw [mul_assoc, hinv, mul_one]
          _ ≤ _ := hγ
      calc 21 * ‖T.xi (k + 1) τ‖ * (T.P (k + 1)).thetaSeed * (T.P (k + 1)).N ^ (-(T.P (k + 1)).β)
          = 21 * (‖T.xi (k + 1) τ‖ * (T.P (k + 1)).thetaSeed) * (T.P (k + 1)).N ^
            (-(T.P (k + 1)).β) := by ring
        _ ≤ 21 * (T.P (k + 1)).gauge (Cg (T.P (k + 1)).β) * (T.P (k + 1)).N ^
            (-(T.P (k + 1)).β) := by gcongr
    set P := (T.P (k + 1)).gauge (Cg (T.P (k + 1)).β) with hPdef
    set Nh := (T.P (k + 1)).N ^ (-((T.P (k + 1)).β / 2)) with hNh
    have hhalf0 : 0 ≤ Nh := Real.rpow_nonneg hNpos.le _
    rw [hN] at hX hhalf h13
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      have hN0pos : 0 < T.base.N0 := by
        have h1 := hT.base.N0_ge
        have h2 : κ * T.base.A0 = 1e5 := hT.base.normalisation
        rw [h2] at h1
        have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
        linarith
      have hA0pos : 0 < T.base.A0 := by
        have h2 : κ * T.base.A0 = 1e5 := hT.base.normalisation
        by_contra h; push Not at h
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hκ.le h]
      have hA0 : T.Aflat 0 = T.base.A0 := by
        unfold TowerData.Aflat TowerData.Agrad
        have hΘ : T.Theta 0 (T.t 0) = T.base.Theta0 := by unfold TowerData.Theta; simp
        have hξ : ‖T.xi 0 (T.t 0)‖ = |T.base.N0| := by
          have hf : ‖frameE2 (T.ψ (T.t 0))‖ = 1 := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
            simp only [frameE2, Real.norm_eq_abs, sq_abs]
            simp [e, Real.sin_sq_add_cos_sq]
          simp only [TowerData.xi, TowerData.xiN, TowerData.N, ite_true, norm_smul,
              Real.norm_eq_abs, hf, mul_one]
        rw [hΘ, hξ, BaseParams.Theta0, abs_neg, abs_div, abs_of_pos hN0pos, abs_of_pos hA0pos,
          div_mul_cancel₀ _ hN0pos.ne']
      have hnorm : κ * T.base.A0 = 1e5 := hT.base.normalisation
      have hPpos : 0 < P := by linarith
      have hup :
          (21 * ‖T.xi (0 + 1) τ‖ * (T.P (0 + 1)).thetaSeed * T.N (0 + 1) ^ (-(T.P (0 + 1)).β)) *
          P ≤ 1 := by
        have h2 : (T.P (0 + 1)).N ^ (-(T.P (0 + 1)).β) = Nh * Nh := by rw [hNh, hsq, sq]
        have hA : (21 * P * (T.P (0 + 1)).N ^ (-(T.P (0 + 1)).β)) * P =
            21 * ((P ^ 2 * Nh) * Nh) := by
          grind
        have hB : (P ^ 2 * Nh) * Nh ≤ 2e-3 * 0.0064 := mul_le_mul h13 hhalf (hhalf0) (by norm_num)
        calc (21 * ‖T.xi (0 + 1) τ‖ * (T.P (0 + 1)).thetaSeed *
              T.N (0 + 1) ^ (-(T.P (0 + 1)).β)) * P
            ≤ (21 * P * (T.P (0 + 1)).N ^ (-(T.P (0 + 1)).β)) * P :=
              mul_le_mul_of_nonneg_right hLHS1 hPpos.le
          _ = 21 * ((P ^ 2 * Nh) * Nh) := hA
          _ ≤ 1 := by linarith
      have hdown : 99 ≤ (1e-3 * T.Agrad 0 τ) * P := by
        have hAτ : 0.99 * T.base.A0 ≤ T.Agrad 0 τ := by rw [hA0] at hAw; nlinarith [hAw, hA0pos]
        have hAP : 1e5 ≤ T.base.A0 * P := by rw [← hnorm]; nlinarith [hκP, hA0pos]
        nlinarith
      exact le_of_mul_le_mul_right (by linarith) hPpos
    · have hNh13 : Nh ≤ 2e-3 := by
        have : (1 : ℝ) ≤ P ^ 2 := by nlinarith
        nlinarith [h13, hhalf0]
      have hLHS : 21 * ‖T.xi (k + 1) τ‖ * (T.P (k + 1)).thetaSeed * T.N (k + 1) ^
          (-(T.P (k + 1)).β) ≤ 21 * (0.0064 * 2e-3) := by
        have h2 : (T.P (k + 1)).N ^ (-(T.P (k + 1)).β) = Nh * Nh := by rw [hNh, hsq, sq]
        have hA : 21 * P * (T.P (k + 1)).N ^ (-(T.P (k + 1)).β) = 21 * ((P * Nh) * Nh) := by
          rw [h2]; simp only [mul_assoc]
        have hB : (P * Nh) * Nh ≤ 0.0064 * 2e-3 := mul_le_mul hX hNh13 hhalf0 (by norm_num)
        calc 21 * ‖T.xi (k + 1) τ‖ * (T.P (k + 1)).thetaSeed * T.N (k + 1) ^ (-(T.P (k + 1)).β)
            ≤ 21 * P * (T.P (k + 1)).N ^ (-(T.P (k + 1)).β) := hLHS1
          _ = 21 * ((P * Nh) * Nh) := hA
          _ ≤ 21 * (0.0064 * 2e-3) := by linarith
      have hAflat : Real.sqrt 2⁻¹ ≤ T.Aflat k := by
        have hIk : T.t k ∈ T.I k := ⟨le_rfl, hmono (by omega)⟩
        obtain ⟨-, -, ⟨R, hKin, _, K, hS4, _, -⟩, -⟩ := hT.older k hk (T.t k) hIk k hk le_rfl
        obtain ⟨tv, hSO⟩ := hT.sizes k hk (T.t k) hIk k hk le_rfl R hKin
        have htin : T.tIn k ≤ T.t k := hmono (show k - 1 ≤ k by omega)
        obtain ⟨hramp, hgr, -, hxi⟩ :=
          parked_site_grad_aux_ident T k hk (T.t k) R hKin (T.t k) ⟨htin, le_rfl⟩
        have hk0 : k ≠ 0 := by omega
        have hNk : T.N k = (T.P k).N := by unfold TowerData.N; rw [ite_eq_right hk0]
        have hNkpos : 0 < (T.P k).N := Real.exp_pos _
        have hNk1 : 1 ≤ (T.P k).N := by
          have hlog := SolutionConstruction.theta_bounded_logN_aux NStar Cg T hT k hk
          rw [hNk] at hlog
          have h2 : (0 : ℝ) < 2 ^ (k - 1) := pow_pos (by norm_num) _
          exact (Real.log_nonneg_iff hNkpos).1 (by linarith)
        have hpa := hSO.parked_amp
        have hTT : |T.Theta k (T.t k)| = (T.P k).thetaPark := by
          have : T.Theta k (T.t k) =
              -(R.Theta (Layer.ramp Pr (T.bg k (T.t k)) (T.N (k - 1)))
                (T.P k).thetaSeed (T.t k)) := by
            simp only [TowerData.Theta, ite_eq_right hk0, TowerData.sgnAmp,
                RecipeKin.Theta, hramp, hgr]; ring
          rw [this, abs_neg, hpa]
          exact abs_of_nonneg (Real.rpow_nonneg hNkpos.le _)
        have hst := (hS4.stretch (T.t k) ⟨htin, le_rfl⟩).1
        have hξ : (T.P k).N * (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.xi k (T.t k)‖ := by
          rw [← hxi]; unfold RecipeKin.xi
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNkpos]
          exact mul_le_mul_of_nonneg_left hst hNkpos.le
        have h2 : Real.sqrt 2⁻¹ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        have hβexp : 1 ≤ (T.P k).thetaPark * (T.P k).N := by
          unfold LayerParams.thetaPark
          rw [← Real.rpow_add_one hNkpos.ne']
          exact Real.one_le_rpow hNk1 (by linarith [(T.P k).β_pos])
        unfold TowerData.Aflat TowerData.Agrad
        rw [hTT, h2]
        have h20 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
        calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := (one_mul _).symm
          _ ≤ ((T.P k).thetaPark * (T.P k).N) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hβexp h20
          _ = (T.P k).thetaPark * ((T.P k).N * (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
          _ ≤ (T.P k).thetaPark * ‖T.xi k (T.t k)‖ :=
              mul_le_mul_of_nonneg_left hξ (Real.rpow_nonneg hNkpos.le _)
      have hs : (0.7 : ℝ) ≤ Real.sqrt 2⁻¹ := by cega
      have h1 : 0.99 * 0.7 ≤ T.Agrad k τ :=
        (mul_le_mul he (hs.trans hAflat) (by norm_num) (Real.exp_pos _).le).trans hAw
      linarith

/-- Up to the end of stage `k`, each layer `m ≤ k` keeps its gradient size within `e^(-1e-6)` and
`e^0.123` of its flat value. -/
theorem readout_grad_aux_amp_window (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (k : ℕ) (τ : ℝ) (hτ : τ ∈ Icc (T.t k) (T.t (k + 1))) (m : ℕ) (hm : m ≤ k) :
    Real.exp (-(1e-6 : ℝ)) * T.Aflat m ≤ T.Agrad m τ ∧
    T.Agrad m τ ≤ Real.exp 0.123 * T.Aflat m := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have ht' : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, hmono (by omega)⟩
  have hW := hT.windows (k + 1) (by omega) (T.t (k + 1)) ht' m (by omega)
  have hu : τ ∈ Icc (T.tIn m) (T.t (k + 1)) :=
    ⟨le_trans (hmono (show m - 1 ≤ k by omega)) hτ.1, hτ.2⟩
  have hg := hW.grad τ hu (le_trans (hmono hm) hτ.1)
  have hA := staircase_facts_Apos_aux NStar T hT.toCore m
  rw [le_div_iff₀ hA] at hg
  rw [div_le_iff₀ hA] at hg
  exact ⟨hg.1, hg.2⟩

/-- The flat values below `k` sum to at most `2e-10 Aflat k`. -/
theorem readout_grad_aux_aflat_sum (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (k : ℕ) :
    ∑ m ∈ Finset.range k, T.Aflat m ≤ 2e-10 * T.Aflat k := by
  have hstep : ∀ n, T.Aflat n ≤ 1e-10 * T.Aflat (n + 1) := by
    intro n
    have hρ := (theta_bounded_red_aux NStar Cg T hT (n + 1) (by omega)).S7_rho (n + 1)
        (by omega) le_rfl
    have hA := staircase_facts_Apos_aux NStar T hT.toCore n
    unfold TowerData.rho at hρ
    rw [Nat.add_sub_cancel, le_div_iff₀ hA] at hρ
    nlinarith
  induction k with
  | zero =>
    rw [Finset.sum_range_zero]
    exact mul_nonneg (by norm_num) (staircase_facts_Apos_aux NStar T hT.toCore 0).le
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := hstep k
    have hA := staircase_facts_Apos_aux NStar T hT.toCore (k + 1)
    nlinarith

/-- During stage `k` the older gradient sizes sum to at most `1e-9 Agrad k`. -/
theorem readout_grad_aux_older_sum (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (k : ℕ) (τ : ℝ) (hτ : τ ∈ Icc (T.t k) (T.t (k + 1))) :
    ∑ m ∈ Finset.range k, T.Agrad m τ ≤ 1e-9 * T.Agrad k τ := by
  have hwin := readout_grad_aux_amp_window NStar Cg T hT k τ hτ
  have h1 : ∑ m ∈ Finset.range k, T.Agrad m τ ≤ Real.exp 0.123 * ∑ m ∈ Finset.range k,
      T.Aflat m := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm ↦ (hwin m (Finset.mem_range.1 hm).le).2
  have h2 := readout_grad_aux_aflat_sum NStar Cg T hT k
  have h3 := (hwin k le_rfl).1
  have he1 : Real.exp 0.123 ≤ 1.14 := by cega
  have he2 : Real.exp (1e-6) ≤ 1.001 := by cega
  have he3 : T.Aflat k ≤ Real.exp (1e-6) * T.Agrad k τ := by
    have hpos : 0 < Real.exp (1e-6 : ℝ) := Real.exp_pos _
    have : Real.exp (1e-6 : ℝ) * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k) = T.Aflat k := by cas
    nlinarith
  have hS : 0 ≤ ∑ m ∈ Finset.range k, T.Aflat m :=
    Finset.sum_nonneg fun m _ ↦ (staircase_facts_Apos_aux NStar T hT.toCore m).le
  have hAg : 0 ≤ T.Agrad k τ := by unfold TowerData.Agrad; positivity
  have c1 : ∑ m ∈ Finset.range k, T.Agrad m τ ≤ 1.14 * (2e-10 * T.Aflat k) :=
    h1.trans (mul_le_mul he1 h2 hS (by norm_num))
  have c2 : T.Aflat k ≤ 1.001 * T.Agrad k τ := he3.trans (mul_le_mul_of_nonneg_right he2 hAg)
  calc ∑ m ∈ Finset.range k, T.Agrad m τ ≤ 1.14 * (2e-10 * T.Aflat k) := c1
    _ ≤ 1.14 * (2e-10 * (1.001 * T.Agrad k τ)) := by gcongr
    _ ≤ 1e-9 * T.Agrad k τ := by nlinarith

/-- Every time in `[0, Tstar)` lies in some stage. -/
theorem readout_grad_aux_stage_exists (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (τ : ℝ) (hτ : τ ∈ Ico 0 T.Tstar) : ∃ k : ℕ, τ ∈ Ico (T.t k) (T.t (k + 1)) := by
  classical
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  have hex : ∃ n, τ < T.t n := by
    have := hτ.2; unfold TowerData.Tstar at this; exact (lt_ciSup_iff hbdd).1 this
  set k₀ := Nat.find hex
  have hk₀spec : τ < T.t k₀ := Nat.find_spec hex
  have ht0 : T.t 0 = 0 := (theta_bounded_red_aux NStar Cg T hT 1 le_rfl).t_zero
  have hk₀pos : 0 < k₀ := by grind
  refine ⟨k₀ - 1, ?_, by rwa [Nat.sub_add_cancel hk₀pos]⟩
  by_contra hlt
  push Not at hlt
  exact Nat.find_min hex (show k₀ - 1 < k₀ by omega) hlt

/-- The gradient readout: at every `τ < Tstar` some point has `|∇θ| ≥ A / 2` with `A` the height of
the current step, and these heights tend to infinity as `τ ↑ Tstar`. -/
theorem readout_grad (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (h : StaircaseFacts T) :
    (∀ τ ∈ Ico 0 T.Tstar, ∃ x,
      gradSize (Designed.theta T τ) x ≥ (staircaseOf T h).A ((staircaseOf T h).stage τ) / 2) ∧
    Tendsto (fun τ ↦ (staircaseOf T h).A ((staircaseOf T h).stage τ)) (𝓝[<] T.Tstar) atTop := by
  classical
  refine ⟨fun τ hτ ↦ ?_, Staircase.tendsto_A_stage (staircaseOf T h)⟩
  obtain ⟨k, hk⟩ := readout_grad_aux_stage_exists NStar Cg T hT τ hτ
  rw [stage_eq T h k τ hk]
  change ∃ x, gradSize (Designed.theta T τ) x ≥ T.Aflat k / 2
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  obtain ⟨-, -, hgrad⟩ := designed_theta_fin NStar Cg hNuni T hT k τ hτ.1 hk
  have hPark := parked_site_grad NStar Cg T hT
  obtain ⟨hG0, hG1⟩ := growing_site_grad_two_points NStar Cg Kexp hNdom T hT k τ hk
  have hS := parked_sum_two_points NStar Cg Kexp hNdom hNuni T hT k τ hk
  obtain ⟨hNβ, hramp, hwin⟩ := readout_errors_small NStar Cg Kexp hNdom T hT k τ hk
  have hold := readout_grad_aux_older_sum NStar Cg T hT k τ ⟨hk.1, hk.2.le⟩
  set ξ := T.xi (k + 1) τ with hξ
  set xh : R2 := (Real.pi / ‖ξ‖ ^ 2) • ξ
  set E := T.N (k + 1) ^ (-(T.P (k + 1)).β) *
      (T.Agrad (k + 1) τ + 21 * ‖ξ‖ * (T.P (k + 1)).thetaSeed) with hE
  set b : R2 := T.Theta (k + 1) τ • ξ with hb
  set g0 := siteGrad (T.θL (k + 1) τ)
  set g1 := siteGrad (fun y ↦ T.θL (k + 1) τ (xh + y))
  set a := ∑ m ∈ Finset.range (k + 1), siteGrad (T.θL m τ) with ha
  set a' := ∑ m ∈ Finset.range (k + 1), siteGrad (fun y ↦ T.θL m τ (xh + y)) with ha'
  set Ak := T.Agrad k τ with hAk
  set A1 := T.Agrad (k + 1) τ with hA1
  set Sold := ∑ m ∈ Finset.range k, T.Agrad m τ
  have hAk0 : 0 ≤ Ak := by rw [hAk]; unfold TowerData.Agrad; positivity
  have hA10 : 0 ≤ A1 := by rw [hA1]; unfold TowerData.Agrad; positivity
  have hSold0 : 0 ≤ Sold := Finset.sum_nonneg fun m _ ↦ by unfold TowerData.Agrad; positivity
  have hb_norm : ‖b‖ = A1 := by rw [hb, norm_smul, Real.norm_eq_abs, hA1, hξ]; rfl
  have hE_le : E ≤ 1e-4 * A1 + 1e-3 * Ak := by
    have h1 := hNβ (k + 1) (by omega)
    have : E = T.N (k + 1) ^ (-(T.P (k + 1)).β) * A1 +
        21 * ‖ξ‖ * (T.P (k + 1)).thetaSeed * T.N (k + 1) ^ (-(T.P (k + 1)).β) := by rw [hE]; ring
    rw [this]
    nlinarith [hramp]
  have hpark : ∀ m ∈ Finset.range (k + 1), ‖siteGrad (T.θL m τ) - T.Theta m τ • T.xi m τ‖ ≤
      1e-4 * T.Agrad m τ := by
    intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rcases Nat.eq_zero_or_pos m with h0 | hm1
    · subst h0
      rw [parked_site_grad_aux_base NStar Cg T hT τ hτ.1, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (by unfold TowerData.Agrad; positivity)
    · have h := hPark m τ hτ (le_trans (hmono hmk) hk.1)
      have hA0 : 0 ≤ T.Agrad m τ := by unfold TowerData.Agrad; positivity
      exact h.trans (mul_le_mul_of_nonneg_right (hNβ m hm1) hA0)
  have hamp : ∀ m, ‖T.Theta m τ • T.xi m τ‖ = T.Agrad m τ := fun m ↦ by
    rw [norm_smul, Real.norm_eq_abs]; rfl
  have ha_lo : Ak - Sold - 1e-4 * (Sold + Ak) ≤ ‖a‖ := by
    have hdev : ‖a - ∑ m ∈ Finset.range (k + 1), T.Theta m τ • T.xi m τ‖ ≤ 1e-4 * (Sold + Ak) := by
      rw [ha, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ m ∈ Finset.range (k + 1), ‖siteGrad (T.θL m τ) - T.Theta m τ • T.xi m τ‖
          ≤ ∑ m ∈ Finset.range (k + 1), 1e-4 * T.Agrad m τ := Finset.sum_le_sum hpark
        _ = 1e-4 * (Sold + Ak) := by rw [← Finset.mul_sum, Finset.sum_range_succ]
    have hc_lo : Ak - Sold ≤ ‖∑ m ∈ Finset.range (k + 1), T.Theta m τ • T.xi m τ‖ := by
      rw [Finset.sum_range_succ]
      have hold' : ‖∑ m ∈ Finset.range k, T.Theta m τ • T.xi m τ‖ ≤ Sold :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ ↦ hamp m))
      have := norm_sub_le (∑ m ∈ Finset.range k, T.Theta m τ • T.xi m τ + T.Theta k τ • T.xi k τ)
        (∑ m ∈ Finset.range k, T.Theta m τ • T.xi m τ)
      rw [add_sub_cancel_left, hamp k] at this
      linarith
    have := norm_sub_le a (a - ∑ m ∈ Finset.range (k + 1), T.Theta m τ • T.xi m τ)
    rw [sub_sub_cancel] at this
    linarith
  have ha_hi : ‖a‖ ≤ Ak + Sold + 1e-4 * (Sold + Ak) := by
    have hdev : ‖a - ∑ m ∈ Finset.range (k + 1), T.Theta m τ • T.xi m τ‖ ≤ 1e-4 * (Sold + Ak) := by
      rw [ha, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ m ∈ Finset.range (k + 1), ‖siteGrad (T.θL m τ) - T.Theta m τ • T.xi m τ‖
          ≤ ∑ m ∈ Finset.range (k + 1), 1e-4 * T.Agrad m τ := Finset.sum_le_sum hpark
        _ = 1e-4 * (Sold + Ak) := by rw [← Finset.mul_sum, Finset.sum_range_succ]
    have hc_hi : ‖∑ m ∈ Finset.range (k + 1), T.Theta m τ • T.xi m τ‖ ≤ Sold + Ak := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_congr rfl fun m _ ↦ hamp m, Finset.sum_range_succ]
    have := norm_sub_le (∑ m ∈ Finset.range (k + 1), T.Theta m τ • T.xi m τ)
      (∑ m ∈ Finset.range (k + 1), T.Theta m τ • T.xi m τ - a)
    rw [sub_sub_cancel, norm_sub_rev] at this
    linarith
  have hS0 : ∑ m ∈ Finset.range (k + 2), siteGrad (fun y ↦ T.θL m τ (0 + y)) = a + g0 := by
    have : ∀ m, (fun y ↦ T.θL m τ (0 + y)) = T.θL m τ := fun m ↦ by funext y; rw [zero_add]
    simp only [this]
    rw [Finset.sum_range_succ]
  have hS1 : ∑ m ∈ Finset.range (k + 2), siteGrad (fun y ↦ T.θL m τ (xh + y)) = a' + g1 := by
    rw [Finset.sum_range_succ]
  have hdiff : ‖a' - a‖ ≤ 1e-2 * Ak := by
    rw [ha', ha, ← Finset.sum_sub_distrib]; exact hS
  have hread0 : ‖a + g0‖ ≤ gradSize (Designed.theta T τ) 0 := by rw [← hS0]; exact hgrad 0
  have hread1 : ‖a' + g1‖ ≤ gradSize (Designed.theta T τ) xh := by rw [← hS1]; exact hgrad xh
  have hwin' : 0.99 * T.Aflat k ≤ Ak := by
    have he : (0.99 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by
      have := Real.add_one_le_exp (-(1e-6 : ℝ)); linarith
    have hA := staircase_facts_Apos_aux NStar T hT.toCore k
    nlinarith
  by_cases hbig : 3 * Ak ≤ A1
  · refine ⟨0, ?_⟩
    have : A1 - E - ‖a‖ ≤ ‖a + g0‖ := by
      have h1 : ‖g0‖ - ‖a‖ ≤ ‖a + g0‖ := by
        have := norm_sub_le (a + g0) a; rw [add_sub_cancel_left] at this; linarith
      have h2 : ‖b‖ - E ≤ ‖g0‖ := by
        have := norm_sub_le g0 (g0 - b); rw [sub_sub_cancel] at this; linarith [hG0]
      linarith [hb_norm]
    have hfin : T.Aflat k / 2 ≤ A1 - E - ‖a‖ := by
      linarith [hold, hE_le, ha_hi, hwin', hbig, hAk0, hSold0]
    exact le_trans (hfin.trans this) hread0 |>.ge
  · push Not at hbig
    have hsum : 2 * ‖a‖ - ‖a' - a‖ - E - E ≤ ‖a + g0‖ + ‖a' + g1‖ := by
      have h4 : ‖(a' - a) + ((g0 - b) + (g1 + b))‖ ≤ ‖a' - a‖ + (E + E) :=
        (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add hG0 hG1)))
      set X : R2 := (a' - a) + ((g0 - b) + (g1 + b)) with hX
      have h1 : ‖(a + g0) + (a' + g1)‖ ≤ ‖a + g0‖ + ‖a' + g1‖ := norm_add_le _ _
      have h2 : (a + g0) + (a' + g1) = (2 : ℝ) • a + X := by
        rw [hX, two_smul]; abel
      have h3 : ‖(2 : ℝ) • a‖ - ‖X‖ ≤ ‖(a + g0) + (a' + g1)‖ := by
        rw [h2]
        have := norm_sub_le ((2 : ℝ) • a + X) X
        rw [add_sub_cancel_right] at this; linarith
      have h5 : ‖(2 : ℝ) • a‖ = 2 * ‖a‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      linarith
    by_cases h01 : ‖a' + g1‖ ≤ ‖a + g0‖
    · refine ⟨0, ?_⟩
      have : T.Aflat k / 2 ≤ ‖a + g0‖ := by linarith
      exact (this.trans hread0).ge
    · push Not at h01
      refine ⟨xh, ?_⟩
      have : T.Aflat k / 2 ≤ ‖a' + g1‖ := by linarith
      exact (this.trans hread1).ge

/-- Above a threshold the shear constant times its log power times `N^(-1 + 2β) + N^(-4β)` is at
most `N^(-β)`. -/
theorem shear_absorb (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ p : LayerParams, p.β = β → Nthr ≤ p.N →
      Tower.CshOf Pr β Cg * Real.log p.N ^ Tower.CshOf Pr β Cg *
        (p.N ^ (-1 + 2 * p.β) + p.N ^ (-(4 * p.β))) ≤
        p.N ^ (-p.β) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  set C := Tower.CshOf Pr β Cg
  obtain ⟨N₀, hN₀⟩ := Layer.polylog_absorb (2 * C) C (3 * β) (by linarith)
  refine ⟨max N₀ 1, fun p hpβ hpN ↦ ?_⟩
  have hN1 : 1 ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := by linarith
  have h := hN₀ p.N ((le_max_left _ _).trans hpN)
  rw [hpβ]
  set L := Real.log p.N ^ C
  have ha : 0 ≤ p.N ^ (-1 + 2 * β) := Real.rpow_nonneg hNpos.le _
  have hb : 0 ≤ p.N ^ (-(4 * β)) := Real.rpow_nonneg hNpos.le _
  have hCL : C * L ≤ p.N ^ (3 * β) / 2 := by linarith
  have e1 : p.N ^ (3 * β) * p.N ^ (-(4 * β)) = p.N ^ (-β) := by cas
  have e2 : p.N ^ (3 * β) * p.N ^ (-1 + 2 * β) = p.N ^ (-1 + 5 * β) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have e3 : p.N ^ (-1 + 5 * β) ≤ p.N ^ (-β) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h1 : C * L * p.N ^ (-(4 * β)) ≤ p.N ^ (-β) / 2 := by nlinarith
  have h2 : C * L * p.N ^ (-1 + 2 * β) ≤ p.N ^ (-β) / 2 := by nlinarith
  calc C * L * (p.N ^ (-1 + 2 * β) + p.N ^ (-(4 * β)))
      = C * L * p.N ^ (-1 + 2 * β) + C * L * p.N ^ (-(4 * β)) := by ring
    _ ≤ p.N ^ (-β) / 2 + p.N ^ (-β) / 2 := add_le_add h2 h1
    _ = p.N ^ (-β) := by ring

/-- The threshold of `shear_absorb`. -/
def NthrShear (Pr : Profiles) (β Cg : ℝ) : ℝ := Classical.choose (shear_absorb Pr β Cg)

/-- Every frequency above `NthrShear` satisfies the bound of `shear_absorb`. -/
theorem nthrShear_spec (Pr : Profiles) (β Cg : ℝ) :
    ∀ p : LayerParams, p.β = β → NthrShear Pr β Cg ≤ p.N →
      Tower.CshOf Pr β Cg * Real.log p.N ^ Tower.CshOf Pr β Cg *
        (p.N ^ (-1 + 2 * p.β) + p.N ^ (-(4 * p.β))) ≤
        p.N ^ (-p.β) := by
  unfold NthrShear
  exact Classical.choose_spec (shear_absorb Pr β Cg)

end SolutionConstruction
end BoussinesqBlowup
