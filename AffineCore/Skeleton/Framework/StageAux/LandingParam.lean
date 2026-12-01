/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Param
import AffineCore.Framework.ODE.FieldData
import AffineCore.Framework.ODE.Hitting
import AffineCore.Framework.ODE.Flow
import AffineCore.Skeleton.Framework.StageSchema
public import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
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
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Continuity of the landing function in the kick strength

`ODE.continuousOn_param_of_solvesOn`: for a field `v0 + l v1` affine in a parameter `l`, with `C^1`
coefficients on an open set, the endpoint of the solutions from a common initial state depends
continuously on `l`. Applied to a stage without default branch, it gives the solutions of the stage
field for every kick strength in `[0, lamMax]` and a continuous landing function there.
-/

public section

noncomputable section

open Set Metric

namespace AffineCore.ODE

/-- For a field affine in a bounded parameter with `C^1` coefficients on an open set, the value at
`b` of the solution from `x0` at `a` is continuous in the parameter. -/
private theorem continuousOn_param_of_solvesOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v0 v1 : ℝ → E → E} {U : Set E} {a b Λ : ℝ} {P : Set ℝ}
    {sol : ℝ → ℝ → E} {x0 : E} (hab : a ≤ b) (hU : IsOpen U)
    (hv0 : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ v0 p.1 p.2) (univ ×ˢ U))
    (hv1 : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ v1 p.1 p.2) (univ ×ˢ U))
    (hP : ∀ l ∈ P, |l| ≤ Λ)
    (hsol : ∀ l ∈ P, SolvesOn (affineField v0 v1 l) U a b (sol l) ∧ sol l a = x0) :
    ContinuousOn (fun l ↦ sol l b) P := by
  intro l₀ hl₀
  obtain ⟨hx₀, hx₀a⟩ := hsol l₀ hl₀
  have hO : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hUO : Icc a b ×ˢ U ⊆ (univ : Set ℝ) ×ˢ U := Set.prod_mono (subset_univ _) le_rfl
  set T : Set E := sol l₀ '' Icc a b
  have hTc : IsCompact T := isCompact_Icc.image_of_continuousOn hx₀.cont
  have hTU : T ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hx₀.mem t ht
  obtain ⟨R0, hR0, S0, hS0c, hS0U, hball0, K0, L0, hlip0, -, -⟩ := field_data hO hv0 hU hTc hTU hUO
  obtain ⟨R1, hR1, S1, -, -, hball1, K1, L1, hlip1, -, hbdd1⟩ := field_data hO hv1 hU hS0c hS0U hUO
  have hS01 : S0 ⊆ S1 := fun x hx ↦ hball1 x hx (mem_closedBall_self hR1.le)
  set K : NNReal := K0 + Real.toNNReal Λ * K1
  have hlipK : ∀ l ∈ P, ∀ t ∈ Ioo a b, LipschitzOnWith K (affineField v0 v1 l t) S0 :=
    fun l hl t ht ↦
    lipschitzOnWith_affineField (hlip0 t (Ioo_subset_Icc_self ht))
      ((hlip1 t (Ioo_subset_Icc_self ht)).mono hS01) (hP l hl)
  have hL1 : 0 ≤ (L1 : ℝ) := L1.coe_nonneg
  have hB : ∀ t ∈ Ioo a b, ∀ z ∈ S0, ‖v1 t z‖ ≤ L1 :=
    fun t ht z hz ↦ hbdd1 t (Ioo_subset_Icc_self ht) z (hS01 hz)
  have hx₀S : ∀ t ∈ Icc a b, sol l₀ t ∈ S0 := fun t ht ↦
    hball0 _ ⟨t, ht, rfl⟩ (mem_closedBall_self hR0.le)
  set M : ℝ := L1 * (b - a) * Real.exp (K * (b - a)) with hM
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg hL1 (by linarith)) (Real.exp_pos _).le
  have hgron : ∀ l ∈ P, ∀ c ∈ Icc a b, (∀ t ∈ Ioo a c, sol l t ∈ S0) →
      dist (sol l c) (sol l₀ c) ≤ M * |l - l₀| := by
    intro l hl c hc hin
    obtain ⟨hx, hxa⟩ := hsol l hl
    have h1 := dist_le_of_param (a := a) (b := c)
      (fun t ht ↦ hlipK l hl t ⟨ht.1, lt_of_lt_of_le ht.2 hc.2⟩)
      (fun t ht z hz ↦ hB t ⟨ht.1, lt_of_lt_of_le ht.2 hc.2⟩ z hz)
      (hx.mono le_rfl hc.2) (hx₀.mono le_rfl hc.2) hin
      (fun t ht ↦ hx₀S t ⟨ht.1.le, ht.2.le.trans hc.2⟩) (hxa.trans hx₀a.symm) c ⟨hc.1, le_rfl⟩
    have h2 := PDE.Analysis.ODE.gronwallBound_le_add_mul_exp (δ := 0) (K := K)
        (ε := L1 * |l - l₀|) (x := c - a)
      K.coe_nonneg (mul_nonneg hL1 (abs_nonneg _))
    have h3 : (0 + L1 * |l - l₀| * (c - a)) * Real.exp (K * (c - a)) ≤ M * |l - l₀| := by
      rw [hM, zero_add]
      have hca : c - a ≤ b - a := by linarith [hc.2]
      have habs : 0 ≤ |l - l₀| := abs_nonneg _
      calc L1 * |l - l₀| * (c - a) * Real.exp (K * (c - a))
          ≤ L1 * |l - l₀| * (b - a) * Real.exp (K * (b - a)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hca (mul_nonneg hL1 habs))
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hca K.coe_nonneg)) (Real.exp_pos _).le
              (mul_nonneg (mul_nonneg hL1 habs) (by linarith [hc.1]))
        _ = L1 * (b - a) * Real.exp (K * (b - a)) * |l - l₀| := by ring
    exact h1.trans (h2.trans h3)
  have htube : ∀ l ∈ P, M * |l - l₀| < R0 / 2 →
      ∀ t ∈ Icc a b, dist (sol l t) (sol l₀ t) ≤ R0 / 2 := by
    intro l hl hsmall
    obtain ⟨hx, hxa⟩ := hsol l hl
    set g : ℝ → ℝ := fun t ↦ dist (sol l t) (sol l₀ t)
    have hgc : ContinuousOn g (Icc a b) :=
      (continuous_dist.comp_continuousOn (hx.cont.prodMk hx₀.cont))
    have hga : g a = 0 := by change dist (sol l a) (sol l₀ a) = 0; rw [hxa, hx₀a, dist_self]
    by_contra hbad
    push Not at hbad
    obtain ⟨t', ht', hgt'⟩ := hbad
    obtain ⟨hth, hgth, hbelow⟩ :=
      hitTime_spec (P := g) (c := R0 / 2) ht'.1 (hgc.mono (Icc_subset_Icc le_rfl ht'.2))
      (by rw [hga]; linarith) hgt'.le
    set th := hitTime g (R0 / 2) a t'
    have hthI : th ∈ Icc a b := ⟨hth.1.le, hth.2.trans ht'.2⟩
    have hin : ∀ t ∈ Ioo a th, sol l t ∈ S0 := by
      intro t ht
      have hlt : g t < R0 / 2 := hbelow t ⟨ht.1.le, ht.2⟩
      refine hball0 _ ⟨t, ⟨ht.1.le, ht.2.le.trans hthI.2⟩, rfl⟩ ?_
      rw [mem_closedBall]
      exact (le_of_lt hlt).trans (by linarith)
    have := hgron l hl th hthI hin
    have : g th ≤ M * |l - l₀| := this
    linarith
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min (R0 / (2 * (M + 1))) (ε / (M + 1)),
      lt_min (by positivity) (by positivity), fun l hl hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  have hM1 : 0 < M + 1 := by linarith
  have hlt1 : |l - l₀| < R0 / (2 * (M + 1)) := lt_of_lt_of_le hdist (min_le_left _ _)
  have hlt2 : |l - l₀| < ε / (M + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
  have hMl : M * |l - l₀| ≤ (M + 1) * |l - l₀| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hsmall : M * |l - l₀| < R0 / 2 := by
    have : (M + 1) * |l - l₀| < (M + 1) * (R0 / (2 * (M + 1))) := mul_lt_mul_of_pos_left hlt1 hM1
    have h' : (M + 1) * (R0 / (2 * (M + 1))) = R0 / 2 := by field_simp
    linarith
  have hin : ∀ t ∈ Ioo a b, sol l t ∈ S0 := by
    intro t ht
    refine hball0 _ ⟨t, Ioo_subset_Icc_self ht, rfl⟩ ?_
    rw [mem_closedBall]
    exact (htube l hl hsmall t (Ioo_subset_Icc_self ht)).trans (by linarith)
  have hfin := hgron l hl b ⟨hab, le_rfl⟩ hin
  have : (M + 1) * |l - l₀| < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hlt2 hM1
  have h' : (M + 1) * (ε / (M + 1)) = ε := by field_simp
  calc dist (sol l b) (sol l₀ b) ≤ M * |l - l₀| := hfin
    _ < ε := by linarith

end AffineCore.ODE

namespace AffineCore.Protocol.StageSetup

/-- For a stage with regular inputs and no default branch that ends after it starts, the landing
function is continuous on `[0, lamMax]`. -/
theorem landing_continuousOn_of_noDefault {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hnd : S.NoDefault pr th)
    (htb : S.tin ≤ S.tb pr th) :
    ContinuousOn (S.landing pr th) (Icc 0 S.inp.lamMax) := by
  have : FiniteDimensional ℝ (StageState (m + 1)) := inferInstance
  obtain ⟨f1, hf1, haff⟩ := affine_fieldAt H
  have hsol : ∀ l ∈ Icc 0 S.inp.lamMax,
      ODE.SolvesOn (ODE.affineField (S.fieldAt pr th 0) f1 l) (S.U th) S.tin (S.tb pr th)
        (S.family pr th l) ∧
        S.family pr th l S.tin = S.x0 := by
    intro l hl
    refine ⟨(Skeleton.StageAux.RunGlue.solvesOn_family H hnd hl).congr_field fun t _ ↦ ?_,
      StageLeaves.family_self l⟩
    simp only [ODE.affineField]
    exact haff l t _
  have hcont := ODE.continuousOn_param_of_solvesOn (Λ := S.inp.lamMax) htb (isOpen_U H)
      (smooth_fieldAt H 0) hf1
    (fun l hl ↦ by rw [abs_of_nonneg hl.1]; exact hl.2) hsol
  unfold landing
  exact (StageState.continuous_Omega (Fin.last m)).comp_continuousOn hcont

end AffineCore.Protocol.StageSetup

end
