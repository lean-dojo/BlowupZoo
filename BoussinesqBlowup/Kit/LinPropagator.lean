/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Main
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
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
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
# Propagators of linear planar equations

`IsLinPropagator A J Φ` says that `Φ t s` sends the state of the linear equation `x' = A(t) x` at
time `s` to its state at time `t`, for times in `J`. For a matrix field `A` continuous on
`[t0, t1]` we prove that such propagators exist, are unique, satisfy the cocycle law and are
jointly continuous in their two times.

## Main results

* `Layer.linPropagator_exists`: every continuous field on `[t0, t1]` has a propagator there.
* `Layer.linPropagator_unique`: two propagators of the same continuous field agree.
* `Layer.linPropagator_cocycle`: `Φ t τ ∘ Φ τ s = Φ t s`.
* `Layer.linPropagator_jointly_continuous`: `(t, s) ↦ Φ t s` is continuous on
  `[t0, t1] × [t0, t1]`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Layer

/- Shortcut instance: from Mathlib v4.34 on, instance search for it times out. -/
/-- The space of linear maps of the plane is complete. -/
instance : CompleteSpace (R2 →L[ℝ] R2) := FiniteDimensional.completeSpace ℝ _

/-- `Φ` is the two-time propagator of the linear equation `x' = A(t) x` on the time set `J`: `Φ t s`
sends the state at time `s` to the state at time `t`. -/
structure IsLinPropagator (A : ℝ → (R2 →L[ℝ] R2)) (J : Set ℝ)
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) : Prop where
  /-- At equal times the propagator is the identity. -/
  init : ∀ s ∈ J, Φ s s = ContinuousLinearMap.id ℝ R2
  /-- For a fixed start `s`, the map `τ ↦ Φ τ s` solves `d/dτ Φ τ s = A τ ∘ Φ τ s` within `J`. -/
  eqn : ∀ s ∈ J, ∀ t ∈ J, HasDerivWithinAt (fun τ ↦ Φ τ s) ((A t).comp (Φ t s)) J t

/-- The radial retraction `x ↦ (R / max ‖x‖ R) • x` onto the ball of radius `R` is `2`-Lipschitz. It
makes the clamped vector field of `linPropagator_exists_sol_aux` globally Lipschitz. -/
theorem linPropagator_exists_clamp_aux {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : ℝ} (hR : 0 < R) (x y : V) :
    ‖(R / max ‖x‖ R) • x - (R / max ‖y‖ R) • y‖ ≤ 2 * ‖x - y‖ := by
  have hmx : R ≤ max ‖x‖ R := le_max_right _ _
  have hmy : R ≤ max ‖y‖ R := le_max_right _ _
  have hmx0 : 0 < max ‖x‖ R := hR.trans_le hmx
  have hmy0 : 0 < max ‖y‖ R := hR.trans_le hmy
  have hy : ‖y‖ ≤ max ‖y‖ R := le_max_left _ _
  have hdecomp : (R / max ‖x‖ R) • x - (R / max ‖y‖ R) • y
      = (R / max ‖x‖ R) • (x - y) + (R / max ‖x‖ R - R / max ‖y‖ R) • y := by
    rw [smul_sub, sub_smul]; abel
  have h1 : ‖(R / max ‖x‖ R) • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hmx0)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hmx0).2 hmx)
  have hmm : |max ‖y‖ R - max ‖x‖ R| ≤ ‖x - y‖ :=
    (abs_max_sub_max_le_abs _ _ _).trans (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y)
  have h2 : ‖(R / max ‖x‖ R - R / max ‖y‖ R) • y‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have : R / max ‖x‖ R - R / max ‖y‖ R
        = (R / max ‖x‖ R) * ((max ‖y‖ R - max ‖x‖ R) / max ‖y‖ R) := by grind
    rw [this, abs_mul, abs_of_pos (div_pos hR hmx0), abs_div, abs_of_pos hmy0]
    calc R / max ‖x‖ R * (|max ‖y‖ R - max ‖x‖ R| / max ‖y‖ R) * ‖y‖
        = (R / max ‖x‖ R) * |max ‖y‖ R - max ‖x‖ R| * (‖y‖ / max ‖y‖ R) := by ring
      _ ≤ 1 * ‖x - y‖ * 1 := by
          gcongr
          · exact (div_le_one hmx0).2 hmx
          · exact (div_le_one hmy0).2 hy
      _ = ‖x - y‖ := by ring
  rw [hdecomp]
  calc ‖(R / max ‖x‖ R) • (x - y) + (R / max ‖x‖ R - R / max ‖y‖ R) • y‖
      ≤ ‖(R / max ‖x‖ R) • (x - y)‖ + ‖(R / max ‖x‖ R - R / max ‖y‖ R) • y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add h1 h2
    _ = 2 * ‖x - y‖ := by ring

/-- The radial retraction onto the ball of radius `R` lands in that ball and does not increase the
norm. -/
private theorem linPropagator_exists_clamp_le_aux {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    {R : ℝ} (hR : 0 < R) (x : V) : ‖(R / max ‖x‖ R) • x‖ ≤ R ∧ ‖(R / max ‖x‖ R) • x‖ ≤ ‖x‖ := by
  have hmx : R ≤ max ‖x‖ R := le_max_right _ _
  have hmx0 : 0 < max ‖x‖ R := hR.trans_le hmx
  have hx : ‖x‖ ≤ max ‖x‖ R := le_max_left _ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hmx0)]
  refine ⟨?_, mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hmx0).2 hmx)⟩
  calc R / max ‖x‖ R * ‖x‖ = R * (‖x‖ / max ‖x‖ R) := by ring
    _ ≤ R * 1 := by gcongr; exact (div_le_one hmx0).2 hx
    _ = R := mul_one R

/-- The radial retraction onto the ball of radius `R` fixes every point of that ball. -/
private theorem linPropagator_exists_clamp_id_aux {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    {R : ℝ} (hR : 0 < R) (x : V) (hx : ‖x‖ ≤ R) : (R / max ‖x‖ R) • x = x := by cas

/-- Time reversal of a one-sided derivative: if `F` has derivative `φ` at `-s` within `(-∞, -s]`,
then `r ↦ F (-r)` has derivative `-φ` at `s` within `[s, ∞)`. Used for the backward Grönwall
estimate in `linPropagator_exists_sol_aux`. -/
private theorem linPropagator_exists_rev_aux {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ → V} {φ : V} {s : ℝ} (h : HasDerivWithinAt F φ (Iic (-s)) (-s)) :
    HasDerivWithinAt (fun r ↦ F (-r)) (-φ) (Ici s) s := by
  have hm : MapsTo Neg.neg (Ici s) (Iic (-s)) := fun r hr ↦ by simpa using hr
  exact (HasFDerivWithinAt.comp_hasDerivWithinAt s h.hasFDerivWithinAt
    (hasDerivAt_neg s).hasDerivWithinAt hm).congr_deriv (by simp)

/-- For `A` continuous on `[t0, t1]` and a start `s` in that interval, the equation `α' = A α` has a
solution on `[t0, t1]` with `α s = id`. Picard-Lindelöf is applied to a clamped field, and a
Grönwall bound in both time directions shows the clamp never acts. -/
private theorem linPropagator_exists_sol_aux (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ)
    (hA : ContinuousOn A (Icc t0 t1)) (s : ℝ) (hs : s ∈ Icc t0 t1) :
    ∃ α : ℝ → (R2 →L[ℝ] R2), α s = ContinuousLinearMap.id ℝ R2 ∧
      ∀ t ∈ Icc t0 t1, HasDerivWithinAt α ((A t).comp (α t)) (Icc t0 t1) t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc t0 t1, ‖A t‖ ≤ K :=
    ⟨max C 0, le_max_right _ _, fun t ht ↦ (hC t ht).trans (le_max_left _ _)⟩
  set I : R2 →L[ℝ] R2 := ContinuousLinearMap.id ℝ R2
  obtain ⟨T, hTdef⟩ : ∃ T, T = t1 - t0 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hTdef]; linarith [hs.1, hs.2]
  obtain ⟨Rb, hRbdef⟩ : ∃ Rb, Rb = (‖I‖ + 1) * Real.exp (K * T) := ⟨_, rfl⟩
  have hexp1 : 1 ≤ Real.exp (K * T) := Real.one_le_exp (by positivity)
  have hRb0 : 0 < Rb := by rw [hRbdef]; positivity
  have hRbG : ‖I‖ * Real.exp (K * T) < Rb := by rw [hRbdef]; nlinarith [norm_nonneg I]
  have hKRb : 0 ≤ K * Rb := mul_nonneg hK0 hRb0.le
  have hKRbT : 0 ≤ K * Rb * T := mul_nonneg hKRb hT0
  have h2K : 0 ≤ 2 * K := by positivity
  have hPL : IsPicardLindelof (fun t X ↦ (A t).comp ((Rb / max ‖X‖ Rb) • X))
      (⟨s, hs⟩ : Icc t0 t1) I ⟨K * Rb * T, hKRbT⟩ 0 ⟨K * Rb, hKRb⟩ ⟨2 * K, h2K⟩ :=
    { lipschitzOnWith := by
        intro t ht
        refine (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).lipschitzOnWith
        rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖A t‖ * ‖(Rb / max ‖x‖ Rb) • x - (Rb / max ‖y‖ Rb) • y‖ ≤ K * (2 * ‖x - y‖) :=
              mul_le_mul (hK t ht) (linPropagator_exists_clamp_aux hRb0 x y) (norm_nonneg _) hK0
          _ = ↑(⟨2 * K, h2K⟩ : NNReal) * ‖x - y‖ := by simp only; ring
      continuousOn := by fun_prop
      norm_le := by
        intro t ht x _
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        exact mul_le_mul (hK t ht) (linPropagator_exists_clamp_le_aux hRb0 x).1 (norm_nonneg _) hK0
      mul_max_le := by
        have hmax : max (t1 - s) (s - t0) ≤ T := by grind
        change K * Rb * max (t1 - s) (s - t0) ≤ K * Rb * T - 0
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left hmax hKRb }
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hcont : ContinuousOn α (Icc t0 t1) := fun t ht ↦ (hα t ht).continuousWithinAt
  have hbd : ∀ t ∈ Icc t0 t1, ∀ y : R2 →L[ℝ] R2,
      ‖(A t).comp ((Rb / max ‖y‖ Rb) • y)‖ ≤ K * ‖y‖ + 0 := by
    intro t ht y; rw [add_zero]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul (hK t ht) (linPropagator_exists_clamp_le_aux hRb0 y).2 (norm_nonneg _) hK0
  have hapr : ∀ t ∈ Icc t0 t1, ‖α t‖ ≤ ‖I‖ * Real.exp (K * T) := by
    intro t ht
    rcases le_total s t with hle | hle
    · have hsub : Icc s t1 ⊆ Icc t0 t1 := Icc_subset_Icc_left hs.1
      have hsub' : Ico s t1 ⊆ Icc t0 t1 := fun r hr ↦ hsub (Ico_subset_Icc_self hr)
      have est := norm_le_gronwallBound_of_norm_deriv_right_le (f := α)
        (f' := fun r ↦ (A r).comp ((Rb / max ‖α r‖ Rb) • α r)) (δ := ‖I‖) (K := K)
        (ε := 0) (a := s) (b := t1) (hcont.mono hsub)
        (fun r hr ↦ ((hα r (hsub' hr)).mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr))
        (by rw [hα0]) (fun r hr ↦ hbd r (hsub' hr) (α r)) t ⟨hle, ht.2⟩
      rw [gronwallBound_ε0] at est
      refine est.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by rw [hTdef]; linarith [ht.2, hs.1]) hK0)) (norm_nonneg _))
    · have hsub : Icc t0 s ⊆ Icc t0 t1 := Icc_subset_Icc_right hs.2
      have hmt : ∀ r ∈ Ico (-s) (-t0), -r ∈ Ioc t0 s :=
        fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hmI : MapsTo Neg.neg (Icc (-s) (-t0)) (Icc t0 t1) :=
        fun r hr ↦ hsub ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have est := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun r ↦ α (-r))
        (f' := fun r ↦ -((A (-r)).comp ((Rb / max ‖α (-r)‖ Rb) • α (-r)))) (δ := ‖I‖)
        (K := K) (ε := 0) (a := -s) (b := -t0) (hcont.comp continuousOn_neg hmI)
        (fun r hr ↦ linPropagator_exists_rev_aux
          ((((hα (-r) (hsub (Ioc_subset_Icc_self (hmt r hr)))).mono
          hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem (hmt r hr)))))
        (by simp [hα0])
        (fun r hr ↦ by
          rw [norm_neg]; exact hbd (-r) (hsub (Ioc_subset_Icc_self (hmt r hr))) (α (-r)))
        (-t) ⟨by linarith, by linarith [ht.1]⟩
      rw [gronwallBound_ε0] at est
      simp only [neg_neg] at est
      refine est.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by rw [hTdef]; linarith [ht.1, hs.2]) hK0)) (norm_nonneg _))
  refine ⟨α, hα0, fun t ht ↦ ?_⟩
  have hin : (Rb / max ‖α t‖ Rb) • α t = α t :=
    linPropagator_exists_clamp_id_aux hRb0 (α t) ((hapr t ht).trans hRbG.le)
  have h := hα t ht
  simp only [hin] at h
  exact h

/-- Every continuous matrix field `A` on `[t0, t1]` has a two-time propagator there. -/
theorem linPropagator_exists (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ)
    (hA : ContinuousOn A (Icc t0 t1)) :
    ∃ Φ : ℝ → ℝ → (R2 →L[ℝ] R2), IsLinPropagator A (Icc t0 t1) Φ := by
  classical
  choose! α hα0 hα using linPropagator_exists_sol_aux A t0 t1 hA
  exact ⟨fun t s ↦ α s t, ⟨fun s hs ↦ hα0 s hs, fun s hs t ht' ↦ hα s hs t ht'⟩⟩

/-- Two solutions of `Y' = A Y` on `[t0, t1]` that agree at one time agree on the whole interval,
for `A` continuous. -/
theorem linPropagator_unique_sol_aux (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ)
    (hA : ContinuousOn A (Icc t0 t1)) (Y Z : ℝ → (R2 →L[ℝ] R2)) (τ : ℝ) (hτ : τ ∈ Icc t0 t1)
    (hY : ∀ t ∈ Icc t0 t1, HasDerivWithinAt Y ((A t).comp (Y t)) (Icc t0 t1) t)
    (hZ : ∀ t ∈ Icc t0 t1, HasDerivWithinAt Z ((A t).comp (Z t)) (Icc t0 t1) t)
    (h0 : Y τ = Z τ) : ∀ t ∈ Icc t0 t1, Y t = Z t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hLip : ∀ t ∈ Icc t0 t1, LipschitzOnWith (Real.toNNReal C)
      (fun X : R2 →L[ℝ] R2 ↦ (A t).comp X) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le' fun X X' ↦ ?_).lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg _))
  have hYc : ContinuousOn Y (Icc t0 t1) := fun r hr ↦ (hY r hr).continuousWithinAt
  have hZc : ContinuousOn Z (Icc t0 t1) := fun r hr ↦ (hZ r hr).continuousWithinAt
  intro t ht
  rcases le_total τ t with hle | hle
  · have hsub : Icc τ t1 ⊆ Icc t0 t1 := Icc_subset_Icc_left hτ.1
    have hsub' : Ico τ t1 ⊆ Icc t0 t1 := fun r hr ↦ hsub (Ico_subset_Icc_self hr)
    exact ODE_solution_unique_of_mem_Icc_right (v := fun r X ↦ (A r).comp X) (s := fun _ ↦ univ)
      (fun r hr ↦ hLip r (hsub' hr)) (hYc.mono hsub)
      (fun r hr ↦ ((hY r (hsub' hr)).mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr))
      (fun _ _ ↦ mem_univ _) (hZc.mono hsub)
      (fun r hr ↦ ((hZ r (hsub' hr)).mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr))
      (fun _ _ ↦ mem_univ _) h0 ⟨hle, ht.2⟩
  · have hsub : Icc t0 τ ⊆ Icc t0 t1 := Icc_subset_Icc_right hτ.2
    have hsub' : Ioc t0 τ ⊆ Icc t0 t1 := fun r hr ↦ hsub (Ioc_subset_Icc_self hr)
    exact ODE_solution_unique_of_mem_Icc_left (v := fun r X ↦ (A r).comp X) (s := fun _ ↦ univ)
      (fun r hr ↦ hLip r (hsub' hr)) (hYc.mono hsub)
      (fun r hr ↦ ((hY r (hsub' hr)).mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hr))
      (fun _ _ ↦ mem_univ _) (hZc.mono hsub)
      (fun r hr ↦ ((hZ r (hsub' hr)).mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hr))
      (fun _ _ ↦ mem_univ _) h0 ⟨ht.1, hle⟩

/-- Two propagators of the same continuous field `A` on `[t0, t1]` coincide there. -/
theorem linPropagator_unique (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ)
    (hA : ContinuousOn A (Icc t0 t1)) (Φ Ψ : ℝ → ℝ → (R2 →L[ℝ] R2))
    (hΦ : IsLinPropagator A (Icc t0 t1) Φ) (hΨ : IsLinPropagator A (Icc t0 t1) Ψ) :
    ∀ s ∈ Icc t0 t1, ∀ t ∈ Icc t0 t1, Φ t s = Ψ t s := by
  intro s hs t ht
  exact linPropagator_unique_sol_aux A t0 t1 hA (fun τ ↦ Φ τ s) (fun τ ↦ Ψ τ s) s hs
    (hΦ.eqn s hs) (hΨ.eqn s hs) (by rw [hΦ.init s hs, hΨ.init s hs]) t ht

/-- The cocycle law `Φ t τ ∘ Φ τ s = Φ t s` for a propagator of a continuous field, at any three
times of the interval. -/
theorem linPropagator_cocycle (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ)
    (hA : ContinuousOn A (Icc t0 t1)) (Φ : ℝ → ℝ → (R2 →L[ℝ] R2))
    (hΦ : IsLinPropagator A (Icc t0 t1) Φ) :
    ∀ s ∈ Icc t0 t1, ∀ τ ∈ Icc t0 t1, ∀ t ∈ Icc t0 t1, (Φ t τ).comp (Φ τ s) = Φ t s := by
  intro s hs τ hτ t ht
  have hY : ∀ r ∈ Icc t0 t1, HasDerivWithinAt (fun r ↦ (Φ r τ).comp (Φ τ s))
      ((A r).comp ((Φ r τ).comp (Φ τ s))) (Icc t0 t1) r := fun r hr ↦
    ((hΦ.eqn τ hτ r hr).clm_comp (hasDerivWithinAt_const r (Icc t0 t1) (Φ τ s))).congr_deriv
      (by rw [ContinuousLinearMap.comp_zero, add_zero, ContinuousLinearMap.comp_assoc])
  exact linPropagator_unique_sol_aux A t0 t1 hA (fun r ↦ (Φ r τ).comp (Φ τ s)) (fun r ↦ Φ r s) τ hτ
    hY (hΦ.eqn s hs) (by simp only [hΦ.init τ hτ, ContinuousLinearMap.id_comp]) t ht

/-- `Φ s t` is the inverse of `Φ t s`. -/
theorem linPropagator_inv (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ) (hA : ContinuousOn A (Icc t0 t1))
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (hΦ : IsLinPropagator A (Icc t0 t1) Φ) :
    ∀ s ∈ Icc t0 t1, ∀ t ∈ Icc t0 t1, (Φ t s).comp (Φ s t) = ContinuousLinearMap.id ℝ R2 := by
  intro s hs t ht
  rw [linPropagator_cocycle A t0 t1 hA Φ hΦ t ht s hs t ht, hΦ.init t ht]

/-- The derivative of a propagator in its second time: `d/dσ Φ t σ` at `σ = s` is
`-(Φ t s ∘ A s)`. -/
theorem linPropagator_deriv_snd (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ)
    (hA : ContinuousOn A (Icc t0 t1))
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (hΦ : IsLinPropagator A (Icc t0 t1) Φ) :
    ∀ t ∈ Icc t0 t1, ∀ s ∈ Icc t0 t1,
      HasDerivWithinAt (fun σ ↦ Φ t σ) (-((Φ t s).comp (A s))) (Icc t0 t1) s := by
  intro t ht s hs
  have hc := linPropagator_cocycle A t0 t1 hA Φ hΦ
  have hi := linPropagator_inv A t0 t1 hA Φ hΦ
  have h1 : HasDerivWithinAt (fun σ ↦ Φ σ s) (A s) (Icc t0 t1) s := by
    have := hΦ.eqn s hs s hs
    rwa [hΦ.init s hs, ContinuousLinearMap.comp_id] at this
  have h2 := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (R2 →L[ℝ] R2)ˣ)
  have hpt : ((1 : (R2 →L[ℝ] R2)ˣ) : R2 →L[ℝ] R2) = Φ s s := by
    rw [Units.val_one, ContinuousLinearMap.one_def, hΦ.init s hs]
  have h3 := (h2.comp_hasDerivWithinAt_of_eq s h1 hpt).const_mul (Φ t s)
  have h3' : HasDerivWithinAt (fun σ ↦ Φ t s * Ring.inverse (Φ σ s)) (-((Φ t s).comp (A s)))
      (Icc t0 t1) s := by
    refine h3.congr_deriv ?_
    simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, inv_one,
      Units.val_one, one_mul, mul_one, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_neg]
  refine h3'.congr_of_mem (fun σ hσ ↦ ?_) hs
  have hu : Ring.inverse (Φ σ s) = Φ s σ := by
    have := Ring.inverse_unit (⟨Φ σ s, Φ s σ, hi s hs σ hσ, hi σ hσ s hs⟩ : (R2 →L[ℝ] R2)ˣ)
    simpa using this
  rw [hu, ContinuousLinearMap.mul_def, hc σ hσ s hs t ht]

/-- A propagator of a continuous field is jointly continuous in its two times on
`[t0, t1] × [t0, t1]`. -/
theorem linPropagator_jointly_continuous (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ)
    (hA : ContinuousOn A (Icc t0 t1))
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (hΦ : IsLinPropagator A (Icc t0 t1) Φ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Icc t0 t1 ×ˢ Icc t0 t1) := by
  rcases lt_or_ge t1 t0 with hlt | hle
  · rw [Icc_eq_empty_of_lt hlt, empty_prod]; exact continuousOn_empty _
  have ht0 : t0 ∈ Icc t0 t1 := left_mem_Icc.2 hle
  have hc := linPropagator_cocycle A t0 t1 hA Φ hΦ
  have h1 : ContinuousOn (fun t ↦ Φ t t0) (Icc t0 t1) := fun r hr ↦
    (hΦ.eqn t0 ht0 r hr).continuousWithinAt
  have h2 : ContinuousOn (fun s ↦ Φ t0 s) (Icc t0 t1) := fun r hr ↦
    (linPropagator_deriv_snd A t0 t1 hA Φ hΦ t0 ht0 r hr).continuousWithinAt
  have h : ContinuousOn (fun p : ℝ × ℝ ↦ (Φ p.1 t0).comp (Φ t0 p.2)) (Icc t0 t1 ×ˢ Icc t0 t1) :=
    (h1.comp continuousOn_fst fun _ ↦ And.left).clm_comp (h2.comp continuousOn_snd fun p hp ↦ hp.2)
  exact h.congr fun p hp ↦ (hc p.2 hp.2 t0 ht0 p.1 hp.1).symm

end Layer
end BoussinesqBlowup
