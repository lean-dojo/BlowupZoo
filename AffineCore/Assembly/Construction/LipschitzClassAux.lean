/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Uniqueness.ClassicalWeak

import BoussinesqBlowup.Main
import BoussinesqBlowup.Hypotheses
import BoussinesqBlowup.Kit.ParamLinearOp
public import AffineCore.Design.Statement.Planar
import AffineCore.Cascade.Proofs.Planar.SubstVelocity
import BoussinesqBlowup.Kit.MixedBounds
import BoussinesqBlowup.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Classical solutions lie in the Lipschitz class

Helpers of `LipschitzClassBelowStatement.proof`, the Lipschitz-class clause of the
manuscript's Proposition 7.3. A classical Boussinesq solution whose temperature and velocity vanish
outside a fixed ball lies in the class `InLipschitzClass` on every `[0, τ]` with `0 < τ < T`
(`prop_7_3_lipschitzClass_of_classical`): it is locally Lipschitz, divergence free, with bounded
energy and gradient, and satisfies the weak form of the momentum equation tested against
divergence-free fields (`prop_7_3_lipschitzClass_solvesuWeak`).
`inLipschitzClass_of_substData` specialises this to the substituted fields of the assembly.
The class is the one in which the uniqueness clause of Theorem 1 is stated.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff ENNReal NNReal

namespace AffineCore.Construction.Assembly.LipschitzClassAux

open BoussinesqBlowup

/-- A function smooth on `[0, τ] × R2` is differentiable in space at every time of `[0, τ]`. -/
private theorem prop_7_3_lipschitzClass_section_differentiable {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {τ : ℝ} (g : ℝ → R2 → F)
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc 0 τ ×ˢ univ))
    (t : ℝ) (ht : t ∈ Icc 0 τ) : Differentiable ℝ (g t) := by
  have hc : ContDiffOn ℝ ∞ ((fun z : ℝ × R2 ↦ g z.1 z.2) ∘ (fun x : R2 ↦ (t, x))) univ :=
    hg.comp (contDiff_prodMk_right t).contDiffOn (fun x _ ↦ ⟨ht, mem_univ _⟩)
  have hc' : ContDiff ℝ ∞ (g t) := by
    rw [← contDiffOn_univ]
    exact hc
  exact hc'.differentiable (by norm_cast)

/-- The weak form of the momentum equation on `(0, τ)`: for every smooth compactly supported
divergence-free test field `φ`, the integral of `u ∂_t φ + (u ⊗ u) : ∇φ + (κ θ e_1 + f_u) · φ` over
space-time vanishes. -/
private def prop_7_3_lipschitzClass_WeakForm (κ τ : ℝ) (θ : ℝ → R2 → ℝ)
    (u fu : ℝ → R2 → R2) : Prop :=
  ∀ φ : ℝ × R2 → R2, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo 0 τ ×ˢ univ → (∀ z : ℝ × R2, div2 (fun y ↦ φ (z.1, y)) z.2 = 0) →
    ∫ z : ℝ × R2, ∑ i : Fin 2,
      ( (u z.1 z.2) i * deriv (fun s ↦ (φ (s, z.2)) i) z.1
        + ∑ j : Fin 2, (u z.1 z.2) i * (u z.1 z.2) j * pd j (fun y ↦ (φ (z.1, y)) i) z.2
        + (κ * θ z.1 z.2 * (if i = 1 then 1 else 0) + (fu z.1 z.2) i) * (φ z) i ) = 0

/-- Core of the Lipschitz-class statement: a classical solution with `θ` and `u` vanishing for
`‖x‖ ≥ R` on `[0, T)`, and satisfying the weak form on `(0, τ)` with `τ < T`, lies in
`InLipschitzClass κ τ`. -/
private theorem prop_7_3_lipschitzClass_core {κ T : ℝ} {θ p fθ : ℝ → R2 → ℝ} {u fu : ℝ → R2 → R2}
    (hCB : ClassicalBoussinesq κ T θ p u fu fθ)
    {R : ℝ} (hθs : ∀ t ∈ Ico 0 T, ∀ x : R2, R ≤ ‖x‖ → θ t x = 0)
    (hus : ∀ t ∈ Ico 0 T, ∀ x : R2, R ≤ ‖x‖ → u t x = 0)
    {τ : ℝ} (hτT : τ < T)
    (hweak : prop_7_3_lipschitzClass_WeakForm κ τ θ u fu) :
    InLipschitzClass κ τ θ u fθ fu := by
  have hIco : Icc 0 τ ⊆ Ico 0 T := Icc_subset_Ico_right hτT
  have hS : Icc 0 τ ×ˢ (univ : Set R2) ⊆ Ico 0 T ×ˢ univ := prod_mono hIco subset_rfl
  have hθsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θ z.1 z.2) (Icc 0 τ ×ˢ univ) := hCB.smoothθ.mono hS
  have husm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ u z.1 z.2) (Icc 0 τ ×ˢ univ) := hCB.smoothu.mono hS
  have huism : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (u z.1 z.2) i) (Icc 0 τ ×ˢ univ) :=
    fun i ↦ contDiffOn_euclidean.mp husm i
  have hθv : ∀ t ∈ Icc 0 τ, ∀ x : R2, R ≤ ‖x‖ → θ t x = 0 := fun t ht ↦ hθs t (hIco ht)
  have huiv : ∀ i : Fin 2, ∀ t ∈ Icc 0 τ, ∀ x : R2, R ≤ ‖x‖ → (u t x) i = 0 :=
    fun i t ht x hx ↦ by rw [hus t (hIco ht) x hx]; rfl
  obtain ⟨Mθ0, hMθ0, hθb0⟩ := Kit.paramLinearOp_contDiffOn_aux_bound 0 τ R θ hθsm hθv []
  have hθb1 : ∀ j : Fin 2, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 τ, ∀ x : R2, |pd j (θ t) x| ≤ M := fun j ↦
    Kit.paramLinearOp_contDiffOn_aux_bound 0 τ R θ hθsm hθv [j]
  choose Mθ1 hMθ1 hθb1 using hθb1
  have hub0 : ∀ i : Fin 2, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 τ, ∀ x : R2, |(u t x) i| ≤ M := fun i ↦
    Kit.paramLinearOp_contDiffOn_aux_bound 0 τ R (fun t x ↦ (u t x) i) (huism i) (huiv i) []
  choose Mu0 hMu0 hub0 using hub0
  have hub1 : ∀ i j : Fin 2, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 τ, ∀ x : R2,
      |pd j (fun y ↦ (u t y) i) x| ≤ M := fun i j ↦
    Kit.paramLinearOp_contDiffOn_aux_bound 0 τ R (fun t x ↦ (u t x) i) (huism i) (huiv i) [j]
  choose Mu1 hMu1 hub1 using hub1
  set VC : ℝ := (volume (Metric.closedBall (0 : R2) R)).toReal ^ (1 / 2 : ℝ)
  have hVC0 : 0 ≤ VC := by positivity
  set Mu1s : ℝ := Mu1 0 0 + Mu1 0 1 + Mu1 1 0 + Mu1 1 1 with hMu1s
  have hMu1s0 : 0 ≤ Mu1s := by
    have := hMu1 0 0; have := hMu1 0 1; have := hMu1 1 0; have := hMu1 1 1; positivity
  have hMu1le : ∀ i j : Fin 2, Mu1 i j ≤ Mu1s := by
    have := hMu1 0 0; have := hMu1 0 1; have := hMu1 1 0; have := hMu1 1 1
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
      simp only [hMu1s] <;> linarith
  set ME : ℝ := max (Mθ0 * VC) ((Mu0 0 + Mu0 1) * VC)
  set MD : ℝ := max (2 * (Mθ1 0 + Mθ1 1)) (4 * Mu1s)
  have hsecu : ∀ t ∈ Icc 0 τ, Differentiable ℝ (u t) :=
    fun t ht ↦ prop_7_3_lipschitzClass_section_differentiable u husm t ht
  refine ⟨?_, ⟨ME, fun t ht ↦ ?_⟩, ⟨MD, fun t ht x ↦ ?_⟩, fun t ht ↦ ?_, ?_, ?_⟩
  · have h := hθsm.prodMk husm
    exact (h.of_le (by norm_cast)).locallyLipschitzOn ((convex_Icc 0 τ).prod convex_univ)
  · obtain ⟨hmu, hmθ⟩ := hCB.finiteEnergy t (hIco ht)
    refine ⟨hmu, hmθ, ?_, ?_⟩
    · have h2 : eLpNorm (u t) 2 volume ≤ ENNReal.ofReal ((Mu0 0 + Mu0 1) * VC) := by
        refine BoussinesqBlowup.Kit.eLpNorm_two_le_of_vanish_outside (u t) (Mu0 0 + Mu0 1) R
            (by linarith [hMu0 0, hMu0 1])
          (fun x ↦ ?_) (fun x hx ↦ hus t (hIco ht) x hx) hmu.aestronglyMeasurable
        exact (norm_le_abs_add_abs _).trans (add_le_add (hub0 0 t ht x) (hub0 1 t ht x))
      calc (eLpNorm (u t) 2 volume).toReal ≤ (Mu0 0 + Mu0 1) * VC := by
            refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans ?_
            rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith [hMu0 0, hMu0 1]) hVC0)]
        _ ≤ ME := le_max_right _ _
    · have h2 : eLpNorm (θ t) 2 volume ≤ ENNReal.ofReal (Mθ0 * VC) := by
        refine BoussinesqBlowup.Kit.eLpNorm_two_le_of_vanish_outside (θ t) Mθ0 R hMθ0 (fun x ↦ ?_)
            (fun x hx ↦ hθs t (hIco ht) x hx)
          hmθ.aestronglyMeasurable
        have := hθb0 t ht x
        simpa [iteratedPartialDeriv_word, Real.norm_eq_abs] using this
      calc (eLpNorm (θ t) 2 volume).toReal ≤ Mθ0 * VC := by
            refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans ?_
            rw [ENNReal.toReal_ofReal (mul_nonneg hMθ0 hVC0)]
        _ ≤ ME := le_max_left _ _
  · refine ⟨?_, ?_⟩
    · have h : ∀ j : Fin 2, |pd j (θ t) x| ≤ Mθ1 0 + Mθ1 1 := by
        intro j
        fin_cases j
        · exact (hθb1 0 t ht x).trans (by linarith [hMθ1 1])
        · exact (hθb1 1 t ht x).trans (by linarith [hMθ1 0])
      exact (SolutionConstruction.uniq_classical_opn1 (θ t) x _
          (by linarith [hMθ1 0, hMθ1 1]) h).trans
        (le_max_left _ _)
    · have h : ∀ i j : Fin 2, |pd j (fun y ↦ (u t y) i) x| ≤ Mu1s :=
        fun i j ↦ (hub1 i j t ht x).trans (hMu1le i j)
      exact (BoussinesqBlowup.norm_fderiv_le_four_mul ((hsecu t ht) x) hMu1s0 h).trans
        (le_max_right _ _)
  · exact ae_of_all _ (hCB.divFree t (hIco ht))
  · have hmeas : MeasurableSet (Icc 0 τ ×ˢ (univ : Set R2)) := measurableSet_Icc.prod
        MeasurableSet.univ
    exact (ae_restrict_iff' hmeas).2 (ae_of_all _ fun z hz ↦ hCB.eqθ z.1 (hIco hz.1) z.2)
  · exact hweak

/-- A classical solution with a continuous force satisfies the weak form of the momentum equation on
`(0, τ)` for every `τ ≤ T`. -/
private theorem prop_7_3_lipschitzClass_solvesuWeak (κ T τ : ℝ) (θ p fθ : ℝ → R2 → ℝ)
    (u fu : ℝ → R2 → R2)
    (hCB : ClassicalBoussinesq κ T θ p u fu fθ)
    (hfu : ∀ i : Fin 2, ContinuousOn (fun z : ℝ × R2 ↦ fu z.1 z.2 i) (Ico 0 T ×ˢ univ))
    (hτT : τ ≤ T) :
    ∀ φ : ℝ × R2 → R2, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 τ ×ˢ univ →
      (∀ z : ℝ × R2, div2 (fun y ↦ φ (z.1, y)) z.2 = 0) →
      ∫ z : ℝ × R2, ∑ i : Fin 2,
        ( (u z.1 z.2) i * deriv (fun τ ↦ (φ (τ, z.2)) i) z.1
          + ∑ j : Fin 2, (u z.1 z.2) i * (u z.1 z.2) j * pd j (fun y ↦ (φ (z.1, y)) i) z.2
          + (κ * θ z.1 z.2 * (if i = 1 then 1 else 0) + (fu z.1 z.2) i) * (φ z) i ) = 0 :=
  fun φ hφ hφc hφs hφdiv ↦
    SolutionConstruction.uniq_classical_weak κ T τ hτT θ p u fu hCB.smoothu hCB.smoothp
      hCB.smoothθ.continuousOn hfu
      hCB.divFree hCB.equ
      φ hφ hφc hφs hφdiv

/-- A classical solution with continuous force whose temperature and velocity vanish outside a fixed
ball lies in the Lipschitz class on `[0, τ]` for every `0 < τ < T`. -/
private theorem prop_7_3_lipschitzClass_of_classical {κ T : ℝ} {θ p fθ : ℝ → R2 → ℝ}
    {u fu : ℝ → R2 → R2}
    (hCB : ClassicalBoussinesq κ T θ p u fu fθ)
    (hfu : ∀ i : Fin 2, ContinuousOn (fun z : ℝ × R2 ↦ fu z.1 z.2 i) (Ico 0 T ×ˢ univ))
    {R : ℝ} (hθs : ∀ t ∈ Ico 0 T, ∀ x : R2, R ≤ ‖x‖ → θ t x = 0)
    (hus : ∀ t ∈ Ico 0 T, ∀ x : R2, R ≤ ‖x‖ → u t x = 0) :
    ∀ τ < T, 0 < τ → InLipschitzClass κ τ θ u fθ fu :=
  fun τ hτT _ ↦ prop_7_3_lipschitzClass_core hCB hθs hus hτT
    (prop_7_3_lipschitzClass_solvesuWeak κ T τ θ p fθ u fu hCB hfu hτT.le)

/-- The Lipschitz-class clause for the substituted fields `Θ`, `substU Ψ` of the assembly, given
Proposition 3.3 (b), the substitution data and that they form a classical solution. -/
theorem inLipschitzClass_of_substData (h33b : Planar.SubstForcesStatement) {T : ℝ} {φ₀ : R2 → ℝ}
    {Θ Ψ : ℝ → R2 → ℝ} {R : ℝ}
    (hD : Planar.SubstData (Ico 0 T) φ₀ Θ Ψ R)
    (hCB : ClassicalBoussinesq 1 T Θ (Planar.substP φ₀ Θ Ψ) (Planar.substU Ψ)
      (Planar.substFu φ₀ Θ Ψ) (Planar.Rtheta Θ Ψ)) :
    ∀ τ < T, 0 < τ →
      InLipschitzClass 1 τ Θ (Planar.substU Ψ) (Planar.Rtheta Θ Ψ) (Planar.substFu φ₀ Θ Ψ) := by
  obtain ⟨-, -, -, hu_supp, -⟩ := Planar.SubstVelocityStatement.proof _ _ _ _ _ hD
  obtain ⟨-, -, -, -, -, -, -, -, hfu_smooth, -⟩ := h33b _ _ _ _ _ hD
  have hθs : ∀ t ∈ Ico 0 T, ∀ x : R2, R ≤ ‖x‖ → Θ t x = 0 :=
    fun t ht x hx ↦ (hD.2.2.2.2.2.2.2 t ht x hx).1
  exact prop_7_3_lipschitzClass_of_classical hCB (fun i ↦ (hfu_smooth i).continuousOn) hθs hu_supp

end AffineCore.Construction.Assembly.LipschitzClassAux
