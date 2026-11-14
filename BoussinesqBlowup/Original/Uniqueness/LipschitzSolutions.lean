/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Uniqueness.ClassicalWeak
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import PDE.FDeriv.PartialDeriv.Support

public import BoussinesqBlowup.Original.Uniqueness.LipschitzSolutions.LipschitzFields
import CAS.ExactTactic

/-!
# Uniqueness of Lipschitz solutions

Two weak solutions of the forced Boussinesq equations with the same data and force that are
Lipschitz in space and time agree (`uniqueness_lipschitz`). Testing the weak form against rotated
gradients gives increment identities for the differences of the velocities and the temperatures
(`uniqueness_lipschitz_auxUIncr`, `uniqueness_lipschitz_auxΘIncr`), hence the energy identity
`uniqueness_lipschitz_auxIncr` and the energy estimate `uniqueness_lipschitz_auxEnergy` without the
pressure, and Grönwall's inequality for an energy that starts at zero
(`eq_zero_of_energy_increment`, which `uniqueness_lipschitz_auxConclude` applies to the sum of the
two energies) closes the argument. The facts about Lipschitz square integrable fields, the
pressure and the force differences are in
`BoussinesqBlowup.Uniqueness.LipschitzSolutions.LipschitzFields`.

## The step: uniqueness

The ninth step of the construction proves that the blowup solution is unique in the Lipschitz
class: two solutions of the forced Boussinesq system with the same data and forces that are
Lipschitz in space and time agree. The step does not depend on the tower.

### Main results of the step

* `BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz`: two pairs with the same initial
  data and the same forces, both Lipschitz in space and time and with continuous velocity force,
  agree on `[0, T']`.
* `BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz_of_smoothForce`: the same when the
  velocity force has smooth components on `[0, T)`, for every `T' ∈ (0, T)`; the Outline's
  uniqueness step.
* `BoussinesqBlowup.SolutionConstruction.uniq_classical_weak`: a classical solution on `[0, Tst)`,
  smooth with a smooth pressure, satisfies the weak form of the velocity equation against every
  compactly supported smooth test field on `(0, T') × ℝ^2`.

### Place in the proof

The step uses the background `BoussinesqBlowup.Hypotheses` and `BoussinesqBlowup.Kit`, and it
imports `BoussinesqBlowup.Layer.Velocity` from the layers. The Outline applies
`uniqueness_lipschitz_of_smoothForce` to the designed solution.

## References

* D. Chae and H.-S. Nam, *Local existence and blow-up criterion for the Boussinesq equations*,
  Proc. Roy. Soc. Edinburgh Sect. A 127 (1997), no. 5, 935–946,
  [doi:10.1017/S0308210500026810](https://doi.org/10.1017/S0308210500026810). Local existence and
  uniqueness of smooth solutions of the Boussinesq equations.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace SolutionConstruction

open PDE

/-- The weak form of the velocity equation tested against `η (t) ∇^⊥ψ (x)`, rewritten as a weak time
derivative of the pairing `a (t) = ∫ u · ∇^⊥ψ`. -/
theorem uniqueness_lipschitz_auxSliceWeak (κ T' : ℝ) (hT' : 0 < T') (θ : ℝ → R2 → ℝ)
    (u : ℝ → R2 → R2) (fθ : ℝ → R2 → ℝ) (fu : ℝ → R2 → R2) (h : InLipschitzClass κ T' θ u fθ fu)
    (hfu : ContinuousOn (fun z : ℝ × R2 ↦ fu z.1 z.2) (Icc 0 T' ×ˢ univ))
    (ψ : R2 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ Ioo 0 T') :
    ∫ t, deriv η t * (∫ x, ∑ i : Fin 2, (u t x) i * (perpGrad ψ x) i) =
      ∫ t, η t * (-∫ x, ∑ i : Fin 2,
        ((∑ j : Fin 2, (u t x) i * (u t x) j * pd j (fun y ↦ (perpGrad ψ y) i) x)
          + (κ * θ t x * (if i = 1 then 1 else 0) + (fu t x) i) * (perpGrad ψ x) i)) := by
  classical
  set w : R2 → R2 := perpGrad ψ with hw_def
  have hw0 : (fun y ↦ (w y) 0) = fun y ↦ -pd 1 ψ y := by
    funext y; simp [hw_def, perpGrad, e]
  have hw1 : (fun y ↦ (w y) 1) = pd 0 ψ := by
    funext y; simp [hw_def, perpGrad, e]
  have hwC : ContDiff ℝ ∞ w :=
    (((contDiff_top_partialDeriv (i := 1) hψ).neg).smul contDiff_const).add
      ((contDiff_top_partialDeriv (i := 0) hψ).smul contDiff_const)
  have hwi : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y ↦ (w y) i) := fun i ↦
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp hwC
  have hwid : ∀ i : Fin 2, Differentiable ℝ (fun y ↦ (w y) i) := fun i ↦
    (hwi i).differentiable (by simp)
  have hpdw : ∀ i j : Fin 2, Continuous (pd j (fun y ↦ (w y) i)) := fun i j ↦
    (contDiff_top_partialDeriv (i := j) (hwi i)).continuous
  have hwzero : ∀ y, y ∉ tsupport ψ → w y = 0 := by
    intro y hy
    have h0 := lerayQ_ker_auxPdZero ψ y hy 0
    have h1 := lerayQ_ker_auxPdZero ψ y hy 1
    simp [hw_def, perpGrad, h0, h1]
  have hwtsupp : ∀ i : Fin 2, tsupport (fun y ↦ (w y) i) ⊆ tsupport ψ := fun i ↦
    closure_minimal (fun y hy ↦ by
      by_contra h'
      exact hy (by simp [hwzero y h'])) (isClosed_tsupport ψ)
  set φ : ℝ × R2 → R2 := fun z ↦ η z.1 • w z.2 with hφ_def
  have hφcomp : ∀ z : ℝ × R2, ∀ i : Fin 2, (φ z) i = η z.1 * (w z.2) i := by
    intro z i; simp [hφ_def]
  have hφC : ContDiff ℝ ∞ φ := (hη.comp contDiff_fst).smul (hwC.comp contDiff_snd)
  have hKc : IsCompact (tsupport η ×ˢ tsupport ψ) := hcη.prod hcψ
  have hφzero : ∀ z, z ∉ tsupport η ×ˢ tsupport ψ → φ z = 0 := by
    intro z hz
    rw [Set.mem_prod, not_and_or] at hz
    rcases hz with h1 | h2
    · simp [hφ_def, image_eq_zero_of_notMem_tsupport h1]
    · simp [hφ_def, hwzero z.2 h2]
  have hφK : HasCompactSupport φ := HasCompactSupport.intro hKc hφzero
  have hφT : tsupport φ ⊆ Ioo 0 T' ×ˢ univ := by
    have h1 : tsupport φ ⊆ tsupport η ×ˢ tsupport ψ :=
      closure_minimal (fun z hz ↦ by by_contra h'; exact hz (hφzero z h')) hKc.isClosed
    intro z hz
    exact ⟨hsη (h1 hz).1, mem_univ _⟩
  have hpd_cmul : ∀ (c : ℝ) (i j : Fin 2) (x : R2),
      pd j (fun y ↦ c * (w y) i) x = c * pd j (fun y ↦ (w y) i) x := by
    intro c i j x
    unfold pd
    rw [fderiv_const_mul ((hwid i) x)]
    simp
  have hφdiv : ∀ z : ℝ × R2, div2 (fun y ↦ φ (z.1, y)) z.2 = 0 := by
    intro z
    have e0 : (fun y ↦ (φ (z.1, y)) 0) = fun y ↦ η z.1 * (w y) 0 := funext fun y ↦ hφcomp _ 0
    have e1 : (fun y ↦ (φ (z.1, y)) 1) = fun y ↦ η z.1 * (w y) 1 := funext fun y ↦ hφcomp _ 1
    change pd 0 (fun y ↦ (φ (z.1, y)) 0) z.2 + pd 1 (fun y ↦ (φ (z.1, y)) 1) z.2 = 0
    rw [e0, e1, hpd_cmul, hpd_cmul, hw0, hw1]
    have hn : pd 0 (fun y ↦ -pd 1 ψ y) z.2 = -pd 0 (pd 1 ψ) z.2 := by
      unfold pd; rw [fderiv_fun_neg]; rfl
    rw [hn, lerayQ_ker_auxPdComm ψ hψ 0 1 z.2]
    ring
  have hderiv : ∀ (x : R2) (i : Fin 2) (t : ℝ),
      deriv (fun τ ↦ (φ (τ, x)) i) t = deriv η t * (w x) i := by
    intro x i t
    have : (fun τ ↦ (φ (τ, x)) i) = fun τ ↦ η τ * (w x) i := funext fun τ ↦ hφcomp _ i
    rw [this, deriv_mul_const_field]
  have hpdφ : ∀ (t : ℝ) (x : R2) (i j : Fin 2),
      pd j (fun y ↦ (φ (t, y)) i) x = η t * pd j (fun y ↦ (w y) i) x := by
    intro t x i j
    have : (fun y ↦ (φ (t, y)) i) = fun y ↦ η t * (w y) i := funext fun y ↦ hφcomp _ i
    rw [this, hpd_cmul]
  have hweak := h.solvesuWeak φ hφC hφK hφT hφdiv
  set A : ℝ → R2 → ℝ := fun t x ↦ ∑ i : Fin 2, (u t x) i * (w x) i with hA_def
  set B : ℝ → R2 → ℝ := fun t x ↦ ∑ i : Fin 2,
    ((∑ j : Fin 2, (u t x) i * (u t x) j * pd j (fun y ↦ (w y) i) x)
      + (κ * θ t x * (if i = 1 then 1 else 0) + (fu t x) i) * (w x) i) with hB_def
  have hsplit : ∀ z : ℝ × R2,
      (∑ i : Fin 2, ((u z.1 z.2) i * deriv (fun τ ↦ (φ (τ, z.2)) i) z.1
        + ∑ j : Fin 2, (u z.1 z.2) i * (u z.1 z.2) j * pd j (fun y ↦ (φ (z.1, y)) i) z.2
        + (κ * θ z.1 z.2 * (if i = 1 then 1 else 0) + (fu z.1 z.2) i) * (φ z) i))
      = deriv η z.1 * A z.1 z.2 + η z.1 * B z.1 z.2 := by
    intro z
    simp only [hderiv, hpdφ]
    simp only [hA_def, hB_def, hφcomp, Fin.sum_univ_two]
    ring
  set c : ℝ → ℝ := fun t ↦ max 0 (min t T')
  obtain ⟨hcu, hcθ, -, -⟩ := uniqueness_lipschitz_auxReg κ T' θ u fθ fu h
  have hUc : Continuous (fun z : ℝ × R2 ↦ u (c z.1) z.2) :=
    uniqueness_lipschitz_auxClampCont T' hT'.le u hcu
  have hΘc : Continuous (fun z : ℝ × R2 ↦ θ (c z.1) z.2) :=
    uniqueness_lipschitz_auxClampCont T' hT'.le θ hcθ
  have hFc : Continuous (fun z : ℝ × R2 ↦ fu (c z.1) z.2) :=
    uniqueness_lipschitz_auxClampCont T' hT'.le fu hfu
  have hUci : ∀ i : Fin 2, Continuous (fun z : ℝ × R2 ↦ (u (c z.1) z.2) i) := fun i ↦
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).continuous.comp hUc
  have hFci : ∀ i : Fin 2, Continuous (fun z : ℝ × R2 ↦ (fu (c z.1) z.2) i) := fun i ↦
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).continuous.comp hFc
  have hwci : ∀ i : Fin 2, Continuous (fun z : ℝ × R2 ↦ (w z.2) i) := fun i ↦
    ((hwi i).continuous).comp continuous_snd
  have hpdwc : ∀ i j : Fin 2, Continuous (fun z : ℝ × R2 ↦ pd j (fun y ↦ (w y) i) z.2) :=
    fun i j ↦ (hpdw i j).comp continuous_snd
  have hηc : Continuous (fun z : ℝ × R2 ↦ η z.1) := hη.continuous.comp continuous_fst
  have hη'c : Continuous (fun z : ℝ × R2 ↦ deriv η z.1) :=
    (hη.continuous_deriv (by simp)).comp continuous_fst
  set F1 : ℝ × R2 → ℝ := fun z ↦ deriv η z.1 * A (c z.1) z.2 with hF1_def
  set F2 : ℝ × R2 → ℝ := fun z ↦ η z.1 * B (c z.1) z.2 with hF2_def
  have hF1c : Continuous F1 := by
    simp only [hF1_def, hA_def]
    exact hη'c.mul (continuous_finsetSum _ fun i _ ↦ (hUci i).mul (hwci i))
  have hF2c : Continuous F2 := by
    simp only [hF2_def, hB_def]
    exact hηc.mul (continuous_finsetSum _ fun i _ ↦
      (continuous_finsetSum _ fun j _ ↦ ((hUci i).mul (hUci j)).mul (hpdwc i j)).add
        ((((continuous_const.mul hΘc).mul continuous_const).add (hFci i)).mul (hwci i)))
  have hcid : ∀ t, t ∈ Icc 0 T' → c t = t :=
    fun t ht ↦ (uniqueness_lipschitz_auxClamp T' hT'.le t).2 ht
  have hoff : ∀ t, t ∉ Icc 0 T' → η t = 0 ∧ deriv η t = 0 := by
    intro t ht
    have ht' : t ∉ tsupport η := fun h' ↦ ht (Ioo_subset_Icc_self (hsη h'))
    exact ⟨image_eq_zero_of_notMem_tsupport ht',
      Function.notMem_support.1 fun h' ↦ ht' (support_deriv_subset h')⟩
  have hclamp1 : ∀ t x, deriv η t * A (c t) x = deriv η t * A t x := by grind
  have hclamp2 : ∀ t x, η t * B (c t) x = η t * B t x := by
    intro t x
    by_cases ht : t ∈ Icc 0 T'
    · rw [hcid t ht]
    · rw [(hoff t ht).1]; ring
  have hF1zero : ∀ z, z ∉ tsupport η ×ˢ tsupport ψ → F1 z = 0 := by
    intro z hz
    rw [Set.mem_prod, not_and_or] at hz
    rcases hz with h1 | h2
    · simp [hF1_def, Function.notMem_support.1 fun h' ↦ h1 (support_deriv_subset h')]
    · simp [hF1_def, hA_def, hwzero z.2 h2]
  have hF2zero : ∀ z, z ∉ tsupport η ×ˢ tsupport ψ → F2 z = 0 := by
    intro z hz
    rw [Set.mem_prod, not_and_or] at hz
    rcases hz with h1 | h2
    · simp [hF2_def, image_eq_zero_of_notMem_tsupport h1]
    · have hw2 : ∀ i j, pd j (fun y ↦ (w y) i) z.2 = 0 := fun i j ↦
        lerayQ_ker_auxPdZero _ _ (fun h' ↦ h2 (hwtsupp i h')) j
      simp [hF2_def, hB_def, hwzero z.2 h2, hw2]
  have hF1i : Integrable F1 :=
    hF1c.integrable_of_hasCompactSupport (HasCompactSupport.intro hKc hF1zero)
  have hF2i : Integrable F2 :=
    hF2c.integrable_of_hasCompactSupport (HasCompactSupport.intro hKc hF2zero)
  have hptw : ∀ z : ℝ × R2,
      (∑ i : Fin 2, ((u z.1 z.2) i * deriv (fun τ ↦ (φ (τ, z.2)) i) z.1
        + ∑ j : Fin 2, (u z.1 z.2) i * (u z.1 z.2) j * pd j (fun y ↦ (φ (z.1, y)) i) z.2
        + (κ * θ z.1 z.2 * (if i = 1 then 1 else 0) + (fu z.1 z.2) i) * (φ z) i))
      = F1 z + F2 z := by
    intro z
    change _ = deriv η z.1 * A (c z.1) z.2 + η z.1 * B (c z.1) z.2
    rw [hsplit z, hclamp1, hclamp2]
  have hint : ∫ z : ℝ × R2, (F1 z + F2 z) = 0 :=
    (integral_congr_ae (Eventually.of_forall fun z ↦ (hptw z).symm)).trans hweak
  rw [integral_add hF1i hF2i] at hint
  have h1 : ∫ z : ℝ × R2, F1 z = ∫ t, deriv η t * (∫ x, A t x) := by
    rw [Measure.volume_eq_prod, integral_prod _ hF1i]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [hF1_def, hclamp1]
    exact integral_const_mul _ _
  have h2 : ∫ z : ℝ × R2, F2 z = ∫ t, η t * (∫ x, B t x) := by
    rw [Measure.volume_eq_prod, integral_prod _ hF2i]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [hF2_def, hclamp2]
    exact integral_const_mul _ _
  rw [h1, h2] at hint
  have h3 : ∫ t, η t * (-∫ x, B t x) = -∫ t, η t * (∫ x, B t x) := by
    rw [← integral_neg]
    simp only [mul_neg]
  change ∫ t, deriv η t * (∫ x, A t x) = ∫ t, η t * (-∫ x, B t x)
  rw [h3]
  linarith

/-- An almost everywhere statement on `[0, T] × ℝ^2` holds for almost every `x` at almost every
time. -/
private theorem uniqueness_lipschitz_auxSliceFTC_aux1 (p : ℝ × R2 → Prop) (T : ℝ)
    (h : ∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 T ×ˢ univ)), p z) :
    ∀ᵐ x ∂(volume : Measure R2), ∀ᵐ τ ∂((volume : Measure ℝ).restrict (Icc 0 T)), p (τ, x) := by
  have h1 : (volume : Measure (ℝ × R2)).restrict (Icc 0 T ×ˢ univ) =
      ((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure R2) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have h2 : ((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure R2) =
      Measure.map Prod.swap ((volume : Measure R2).prod
        ((volume : Measure ℝ).restrict (Icc 0 T))) :=
    Measure.prod_swap.symm
  rw [h1, h2] at h
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable h)

/-- For a locally Lipschitz `a` with `∂_t a = r` almost everywhere, almost every slice satisfies the
fundamental theorem of calculus. -/
private theorem uniqueness_lipschitz_auxSliceFTC (a r : ℝ → R2 → ℝ) (T : ℝ) (hT : 0 < T)
    (ha : LocallyLipschitzOn (Icc 0 T ×ˢ (univ : Set R2)) (fun z : ℝ × R2 ↦ a z.1 z.2))
    (hae : ∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 T ×ˢ univ)), pdt a z.1 z.2 = r z.1 z.2)
    (s₁ s₂ : ℝ) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ T) :
    ∀ᵐ x ∂(volume : Measure R2), IntervalIntegrable (fun τ ↦ r τ x) volume s₁ s₂ ∧
      a s₂ x - a s₁ x = ∫ τ in s₁..s₂, r τ x := by
  have h0 := uniqueness_lipschitz_auxSliceFTC_aux1 (fun z ↦ pdt a z.1 z.2 = r z.1 z.2) T hae
  filter_upwards [h0] with x hx
  obtain ⟨L, hL⟩ := exists_time_lipschitz_of_isCompact (fun z : ℝ × R2 ↦ a z.1 z.2) T ha {x}
    isCompact_singleton
  have hlip : LipschitzOnWith L (fun τ ↦ a τ x) (uIcc 0 T) := by
    rw [Set.uIcc_of_le hT.le]
    exact LipschitzOnWith.of_dist_le_mul fun t ht t' ht' ↦ hL x rfl t ht t' ht'
  have hac : AbsolutelyContinuousOnInterval (fun τ ↦ a τ x) 0 T :=
    hlip.absolutelyContinuousOnInterval
  have hsub : uIcc s₁ s₂ ⊆ uIcc 0 T := by
    rw [Set.uIcc_of_le hs, Set.uIcc_of_le hT.le]
    exact Icc_subset_Icc hs₁ hs₂
  have hac' := hac.mono hsub
  have hderiv : IntervalIntegrable (deriv fun τ ↦ a τ x) volume s₁ s₂ :=
    hac'.intervalIntegrable_deriv
  have hftc : ∫ τ in s₁..s₂, deriv (fun τ ↦ a τ x) τ = a s₂ x - a s₁ x := hac'.integral_deriv_eq_sub
  have hx' : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Icc 0 T → pdt a τ x = r τ x :=
    (ae_restrict_iff' measurableSet_Icc).1 hx
  have haeI : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Set.uIoc s₁ s₂ → deriv (fun τ ↦ a τ x) τ = r τ x := by
    filter_upwards [hx'] with τ hτ hmem
    rw [Set.uIoc_of_le hs] at hmem
    have hτT : τ ∈ Icc 0 T := ⟨hs₁.trans hmem.1.le, hmem.2.trans hs₂⟩
    have hτ0 : 0 < τ := hs₁.trans_lt hmem.1
    rw [← hτ hτT, pdt, derivWithin_of_mem_nhds (Ici_mem_nhds hτ0)]
  refine ⟨hderiv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 haeI), ?_⟩
  rw [← hftc]
  exact intervalIntegral.integral_congr_ae haeI

/-- The coordinates of a Lipschitz, square integrable field are Lipschitz and square integrable. -/
private theorem uniqueness_lipschitz_auxEnergy_comp (u : R2 → R2) (K : NNReal)
    (hu : LipschitzWith K u)
    (h2 : MemLp u 2 volume) (i : Fin 2) :
    LipschitzWith K (fun y ↦ (u y) i) ∧ MemLp (fun y ↦ (u y) i) 2 volume := by
  have hl : LipschitzWith K (fun y ↦ (u y) i) := LipschitzWith.of_dist_le_mul fun x y ↦
    (PiLp.dist_apply_le (u x) (u y) i).trans (hu.dist_le_mul x y)
  exact ⟨hl, h2.of_le hl.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; exact abs_apply_le_norm (u x) i)⟩

/-- `a p c` is integrable for `a`, `c` in `L^2` and bounded measurable `p`. -/
theorem integrable_mul_mul_of_memLp_two {n : ℕ} (a c p : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ)
    (ha : MemLp a 2 volume)
    (hc : MemLp c 2 volume) (hp : Measurable p) (hpC : ∀ x, |p x| ≤ C) :
    Integrable (fun x ↦ a x * p x * c x) volume := by
  have h1 : Integrable (a * c) volume := ha.integrable_mul hc
  have h2 := h1.bdd_mul hp.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hpC x))
  exact h2.congr (Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)

/-- `|2 x p y| ≤ M (x^2 + y^2)` for `|p| ≤ M`. -/
theorem abs_two_mul_mul_mul_le (x y p M : ℝ) (hp : |p| ≤ M) :
    |2 * (x * p * y)| ≤ M * (x ^ 2 + y ^ 2) := by
  rw [abs_mul, abs_two, abs_mul, abs_mul]
  have hxy : 2 * (|x| * |y|) ≤ x ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg (abs_nonneg x) (abs_nonneg y)),
    mul_nonneg ((abs_nonneg p).trans hp) (sub_nonneg.mpr hxy)]

/-- The energy estimate for the difference of two pairs of `M`-Lipschitz, square integrable fields
with divergence free velocities: the force terms paired with the difference are at most `8 M + |κ|`
times the energy of the difference. -/
theorem uniqueness_lipschitz_auxEnergy (κ : ℝ) (M : NNReal) (u₁ u₂ : R2 → R2) (θ₁ θ₂ : R2 → ℝ)
    (hu₁ : LipschitzWith M u₁) (hu₂ : LipschitzWith M u₂) (hθ₁ : LipschitzWith M θ₁)
    (hθ₂ : LipschitzWith M θ₂) (hu₁2 : MemLp u₁ 2 volume) (hu₂2 : MemLp u₂ 2 volume)
    (hθ₁2 : MemLp θ₁ 2 volume) (hθ₂2 : MemLp θ₂ 2 volume)
    (hdiv₂ : ∀ᵐ x ∂(volume : Measure R2), div2 u₂ x = 0) :
    2 * (∫ x, ∑ i : Fin 2,
        (-((∑ j : Fin 2, (u₂ x) j * pd j (fun y ↦ (u₂ y) i) x)
            - (∑ j : Fin 2, (u₁ x) j * pd j (fun y ↦ (u₁ y) i) x)
            - κ * (θ₂ x - θ₁ x) * (if i = 1 then 1 else 0))) * ((u₂ x) i - (u₁ x) i))
      + 2 * (∫ x, (advect u₁ θ₁ x - advect u₂ θ₂ x) * (θ₂ x - θ₁ x))
      ≤ (8 * (M : ℝ) + |κ|) * ((∫ x, ∑ i : Fin 2, ((u₂ x) i - (u₁ x) i) ^ 2) +
        ∫ x, (θ₂ x - θ₁ x) ^ 2) := by
  have hc1 := fun i ↦ uniqueness_lipschitz_auxEnergy_comp u₁ M hu₁ hu₁2 i
  have hc2 := fun i ↦ uniqueness_lipschitz_auxEnergy_comp u₂ M hu₂ hu₂2 i
  have hM0 : (0 : ℝ) ≤ M := M.2
  have hpm : ∀ (g : R2 → ℝ) (j : Fin 2), Measurable (pd j g) := fun g j ↦
    measurable_fderiv_apply_const ℝ g (e j)
  have hal : LipschitzWith (M + M) (fun y ↦ (u₂ y) 0 - (u₁ y) 0) := (hc2 0).1.sub (hc1 0).1
  have hbl : LipschitzWith (M + M) (fun y ↦ (u₂ y) 1 - (u₁ y) 1) := (hc2 1).1.sub (hc1 1).1
  have hdl : LipschitzWith (M + M) (fun y ↦ θ₂ y - θ₁ y) := hθ₂.sub hθ₁
  have ham : MemLp (fun y ↦ (u₂ y) 0 - (u₁ y) 0) 2 volume := (hc2 0).2.sub (hc1 0).2
  have hbm : MemLp (fun y ↦ (u₂ y) 1 - (u₁ y) 1) 2 volume := (hc2 1).2.sub (hc1 1).2
  have hdm : MemLp (fun y ↦ θ₂ y - θ₁ y) 2 volume := hθ₂2.sub hθ₁2
  have hTa := uniq_transport_zero u₂ (fun y ↦ (u₂ y) 0 - (u₁ y) 0) M (M + M) hu₂ hal hu₂2 ham hdiv₂
  have hTb := uniq_transport_zero u₂ (fun y ↦ (u₂ y) 1 - (u₁ y) 1) M (M + M) hu₂ hbl hu₂2 hbm hdiv₂
  have hTd := uniq_transport_zero u₂ (fun y ↦ θ₂ y - θ₁ y) M (M + M) hu₂ hdl hu₂2 hdm hdiv₂
  have hD : ∀ᵐ x ∂(volume : Measure R2), (∀ i, DifferentiableAt ℝ (fun y ↦ (u₁ y) i) x) ∧
      (∀ i, DifferentiableAt ℝ (fun y ↦ (u₂ y) i) x) ∧ DifferentiableAt ℝ θ₁ x ∧
      DifferentiableAt ℝ θ₂ x := by
    filter_upwards [(hc1 0).1.ae_differentiableAt_of_real, (hc1 1).1.ae_differentiableAt_of_real,
      (hc2 0).1.ae_differentiableAt_of_real, (hc2 1).1.ae_differentiableAt_of_real,
      hθ₁.ae_differentiableAt_of_real,
        hθ₂.ae_differentiableAt_of_real] with x h10 h11 h20 h21 ht1 ht2
    exact ⟨Fin.forall_fin_two.mpr ⟨h10, h11⟩, Fin.forall_fin_two.mpr ⟨h20, h21⟩, ht1, ht2⟩
  have hP : ∀ᵐ x ∂(volume : Measure R2),
      (∑ i : Fin 2, (-((∑ j : Fin 2, (u₂ x) j * pd j (fun y ↦ (u₂ y) i) x)
            - (∑ j : Fin 2, (u₁ x) j * pd j (fun y ↦ (u₁ y) i) x)
            - κ * (θ₂ x - θ₁ x) * (if i = 1 then 1 else 0))) * ((u₂ x) i - (u₁ x) i))
      = -(((u₂ x) 0 * pd 0 (fun y ↦ (u₂ y) 0 - (u₁ y) 0) x
            + (u₂ x) 1 * pd 1 (fun y ↦ (u₂ y) 0 - (u₁ y) 0) x) * ((u₂ x) 0 - (u₁ x) 0))
        - (((u₂ x) 0 * pd 0 (fun y ↦ (u₂ y) 1 - (u₁ y) 1) x
            + (u₂ x) 1 * pd 1 (fun y ↦ (u₂ y) 1 - (u₁ y) 1) x) * ((u₂ x) 1 - (u₁ x) 1))
        + (-(((u₂ x) 0 - (u₁ x) 0) * pd 0 (fun y ↦ (u₁ y) 0) x * ((u₂ x) 0 - (u₁ x) 0)
            + ((u₂ x) 1 - (u₁ x) 1) * pd 1 (fun y ↦ (u₁ y) 0) x * ((u₂ x) 0 - (u₁ x) 0)
            + ((u₂ x) 0 - (u₁ x) 0) * pd 0 (fun y ↦ (u₁ y) 1) x * ((u₂ x) 1 - (u₁ x) 1)
            + ((u₂ x) 1 - (u₁ x) 1) * pd 1 (fun y ↦ (u₁ y) 1) x * ((u₂ x) 1 - (u₁ x) 1))
          + (θ₂ x - θ₁ x) * κ * ((u₂ x) 1 - (u₁ x) 1)) := by
    filter_upwards [hD] with x hx
    obtain ⟨h1, h2, -, -⟩ := hx
    have hs : ∀ i j, pd j (fun y ↦ (u₂ y) i - (u₁ y) i) x
        = pd j (fun y ↦ (u₂ y) i) x - pd j (fun y ↦ (u₁ y) i) x :=
      fun i j ↦ pd_sub (h2 i) (h1 i) j
    simp only [Fin.sum_univ_two, Fin.isValue, hs,
        ite_eq_right (show (0:Fin 2) ≠ 1 by decide), ite_eq_left]
    ring
  have hQ : ∀ᵐ x ∂(volume : Measure R2),
      (advect u₁ θ₁ x - advect u₂ θ₂ x) * (θ₂ x - θ₁ x)
      = -(((u₂ x) 0 * pd 0 (fun y ↦ θ₂ y - θ₁ y) x + (u₂ x) 1 * pd 1 (fun y ↦ θ₂ y - θ₁ y) x)
            * (θ₂ x - θ₁ x))
        + -(((u₂ x) 0 - (u₁ x) 0) * pd 0 θ₁ x * (θ₂ x - θ₁ x)
            + ((u₂ x) 1 - (u₁ x) 1) * pd 1 θ₁ x * (θ₂ x - θ₁ x)) := by
    filter_upwards [hD] with x hx
    obtain ⟨-, -, h1, h2⟩ := hx
    have hs : ∀ j, pd j (fun y ↦ θ₂ y - θ₁ y) x = pd j θ₂ x - pd j θ₁ x :=
      fun j ↦ pd_sub h2 h1 j
    simp only [advect, Fin.isValue, hs]
    ring
  have hI := integrable_mul_mul_of_memLp_two (n := 2)
  have iTa : Integrable (fun x ↦ ((u₂ x) 0 * pd 0 (fun y ↦ (u₂ y) 0 - (u₁ y) 0) x
      + (u₂ x) 1 * pd 1 (fun y ↦ (u₂ y) 0 - (u₁ y) 0) x) * ((u₂ x) 0 - (u₁ x) 0)) volume := by
    refine ((hI _ _ _ _ (hc2 0).2 ham (hpm _ 0) (uniq_transport_zero_aux2 _ _ hal 0)).add
      (hI _ _ _ _ (hc2 1).2 ham (hpm _ 1) (uniq_transport_zero_aux2 _ _ hal 1))).congr ?_
    exact Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring
  have iTb : Integrable (fun x ↦ ((u₂ x) 0 * pd 0 (fun y ↦ (u₂ y) 1 - (u₁ y) 1) x
      + (u₂ x) 1 * pd 1 (fun y ↦ (u₂ y) 1 - (u₁ y) 1) x) * ((u₂ x) 1 - (u₁ x) 1)) volume := by
    refine ((hI _ _ _ _ (hc2 0).2 hbm (hpm _ 0) (uniq_transport_zero_aux2 _ _ hbl 0)).add
      (hI _ _ _ _ (hc2 1).2 hbm (hpm _ 1) (uniq_transport_zero_aux2 _ _ hbl 1))).congr ?_
    exact Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring
  have iTd : Integrable (fun x ↦ ((u₂ x) 0 * pd 0 (fun y ↦ θ₂ y - θ₁ y) x
      + (u₂ x) 1 * pd 1 (fun y ↦ θ₂ y - θ₁ y) x) * (θ₂ x - θ₁ x)) volume := by
    refine ((hI _ _ _ _ (hc2 0).2 hdm (hpm _ 0) (uniq_transport_zero_aux2 _ _ hdl 0)).add
      (hI _ _ _ _ (hc2 1).2 hdm (hpm _ 1) (uniq_transport_zero_aux2 _ _ hdl 1))).congr ?_
    exact Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring
  have iG1 : Integrable (fun x ↦
      -(((u₂ x) 0 - (u₁ x) 0) * pd 0 (fun y ↦ (u₁ y) 0) x * ((u₂ x) 0 - (u₁ x) 0)
          + ((u₂ x) 1 - (u₁ x) 1) * pd 1 (fun y ↦ (u₁ y) 0) x * ((u₂ x) 0 - (u₁ x) 0)
          + ((u₂ x) 0 - (u₁ x) 0) * pd 0 (fun y ↦ (u₁ y) 1) x * ((u₂ x) 1 - (u₁ x) 1)
          + ((u₂ x) 1 - (u₁ x) 1) * pd 1 (fun y ↦ (u₁ y) 1) x * ((u₂ x) 1 - (u₁ x) 1))
        + (θ₂ x - θ₁ x) * κ * ((u₂ x) 1 - (u₁ x) 1)) volume := by
    refine (((((hI _ _ _ _ ham ham (hpm _ 0) (uniq_transport_zero_aux2 _ _ (hc1 0).1 0)).add
      (hI _ _ _ _ hbm ham (hpm _ 1) (uniq_transport_zero_aux2 _ _ (hc1 0).1 1))).add
      (hI _ _ _ _ ham hbm (hpm _ 0) (uniq_transport_zero_aux2 _ _ (hc1 1).1 0))).add
      (hI _ _ _ _ hbm hbm (hpm _ 1) (uniq_transport_zero_aux2 _ _ (hc1 1).1 1))).neg.add
      (hI _ _ (fun _ ↦ κ) |κ| hdm hbm measurable_const (fun _ ↦ le_rfl))).congr ?_
    exact Eventually.of_forall fun x ↦ by simp only [Pi.add_apply, Pi.neg_apply]
  have iG2 : Integrable (fun x ↦ -(((u₂ x) 0 - (u₁ x) 0) * pd 0 θ₁ x * (θ₂ x - θ₁ x)
      + ((u₂ x) 1 - (u₁ x) 1) * pd 1 θ₁ x * (θ₂ x - θ₁ x))) volume := by
    refine (((hI _ _ _ _ ham hdm (hpm _ 0) (uniq_transport_zero_aux2 _ _ hθ₁ 0)).add
      (hI _ _ _ _ hbm hdm (hpm _ 1) (uniq_transport_zero_aux2 _ _ hθ₁ 1))).neg).congr ?_
    exact Eventually.of_forall fun x ↦ by simp only [Pi.add_apply, Pi.neg_apply]
  have iS : Integrable (fun x ↦ ∑ i : Fin 2, ((u₂ x) i - (u₁ x) i) ^ 2) volume := by
    refine (ham.integrable_sq.add hbm.integrable_sq).congr ?_
    exact Eventually.of_forall fun x ↦ by simp only [Pi.add_apply, Fin.sum_univ_two, Fin.isValue]
  have iD : Integrable (fun x ↦ (θ₂ x - θ₁ x) ^ 2) volume := hdm.integrable_sq
  have hIP : (∫ x, ∑ i : Fin 2, (-((∑ j : Fin 2, (u₂ x) j * pd j (fun y ↦ (u₂ y) i) x)
            - (∑ j : Fin 2, (u₁ x) j * pd j (fun y ↦ (u₁ y) i) x)
            - κ * (θ₂ x - θ₁ x) * (if i = 1 then 1 else 0))) * ((u₂ x) i - (u₁ x) i))
      = ∫ x, (-(((u₂ x) 0 - (u₁ x) 0) * pd 0 (fun y ↦ (u₁ y) 0) x * ((u₂ x) 0 - (u₁ x) 0)
            + ((u₂ x) 1 - (u₁ x) 1) * pd 1 (fun y ↦ (u₁ y) 0) x * ((u₂ x) 0 - (u₁ x) 0)
            + ((u₂ x) 0 - (u₁ x) 0) * pd 0 (fun y ↦ (u₁ y) 1) x * ((u₂ x) 1 - (u₁ x) 1)
            + ((u₂ x) 1 - (u₁ x) 1) * pd 1 (fun y ↦ (u₁ y) 1) x * ((u₂ x) 1 - (u₁ x) 1))
          + (θ₂ x - θ₁ x) * κ * ((u₂ x) 1 - (u₁ x) 1)) := by
    have iTa' : Integrable (fun x ↦ -(((u₂ x) 0 * pd 0 (fun y ↦ (u₂ y) 0 - (u₁ y) 0) x
        + (u₂ x) 1 * pd 1 (fun y ↦ (u₂ y) 0 - (u₁ y) 0) x) * ((u₂ x) 0 - (u₁ x) 0))) volume :=
      iTa.neg
    have iTab : Integrable (fun x ↦ -(((u₂ x) 0 * pd 0 (fun y ↦ (u₂ y) 0 - (u₁ y) 0) x
        + (u₂ x) 1 * pd 1 (fun y ↦ (u₂ y) 0 - (u₁ y) 0) x) * ((u₂ x) 0 - (u₁ x) 0))
        - (((u₂ x) 0 * pd 0 (fun y ↦ (u₂ y) 1 - (u₁ y) 1) x
        + (u₂ x) 1 * pd 1 (fun y ↦ (u₂ y) 1 - (u₁ y) 1) x) * ((u₂ x) 1 - (u₁ x) 1))) volume :=
      iTa'.sub iTb
    rw [integral_congr_ae hP, integral_add iTab iG1, integral_sub iTa' iTb, integral_neg]
    simp only [Fin.isValue] at hTa hTb
    rw [hTa, hTb]; ring
  have hIQ : (∫ x, (advect u₁ θ₁ x - advect u₂ θ₂ x) * (θ₂ x - θ₁ x))
      = ∫ x, -(((u₂ x) 0 - (u₁ x) 0) * pd 0 θ₁ x * (θ₂ x - θ₁ x)
            + ((u₂ x) 1 - (u₁ x) 1) * pd 1 θ₁ x * (θ₂ x - θ₁ x)) := by
    have iTd' : Integrable (fun x ↦ -(((u₂ x) 0 * pd 0 (fun y ↦ θ₂ y - θ₁ y) x
        + (u₂ x) 1 * pd 1 (fun y ↦ θ₂ y - θ₁ y) x) * (θ₂ x - θ₁ x))) volume := iTd.neg
    rw [integral_congr_ae hQ, integral_add iTd' iG2, integral_neg]
    simp only [Fin.isValue] at hTd
    rw [hTd]; ring
  rw [hIP, hIQ, ← integral_const_mul, ← integral_const_mul, ← integral_add (iG1.const_mul 2)
    (iG2.const_mul 2), ← integral_add iS iD, ← integral_const_mul]
  refine integral_mono ((iG1.const_mul 2).add (iG2.const_mul 2)) ((iS.add iD).const_mul _) ?_
  intro x
  have hb := fun i j ↦ uniq_transport_zero_aux2 (fun y ↦ (u₁ y) i) M (hc1 i).1 j x
  have hq := fun j ↦ uniq_transport_zero_aux2 θ₁ M hθ₁ j x
  have e1 :=
    abs_le.mp (abs_two_mul_mul_mul_le ((u₂ x) 0 - (u₁ x) 0) ((u₂ x) 0 - (u₁ x) 0)
    _ _ (hb 0 0))
  have e2 :=
    abs_le.mp (abs_two_mul_mul_mul_le ((u₂ x) 1 - (u₁ x) 1) ((u₂ x) 0 - (u₁ x) 0)
    _ _ (hb 0 1))
  have e3 :=
    abs_le.mp (abs_two_mul_mul_mul_le ((u₂ x) 0 - (u₁ x) 0) ((u₂ x) 1 - (u₁ x) 1)
    _ _ (hb 1 0))
  have e4 :=
    abs_le.mp (abs_two_mul_mul_mul_le ((u₂ x) 1 - (u₁ x) 1) ((u₂ x) 1 - (u₁ x) 1)
    _ _ (hb 1 1))
  have e5 := abs_le.mp (abs_two_mul_mul_mul_le (θ₂ x - θ₁ x) ((u₂ x) 1 - (u₁ x) 1)
    κ |κ| le_rfl)
  have e6 := abs_le.mp (abs_two_mul_mul_mul_le ((u₂ x) 0 - (u₁ x) 0) (θ₂ x - θ₁ x)
    _ _ (hq 0))
  have e7 := abs_le.mp (abs_two_mul_mul_mul_le ((u₂ x) 1 - (u₁ x) 1) (θ₂ x - θ₁ x)
    _ _ (hq 1))
  simp only [Fin.sum_univ_two, Fin.isValue]
  linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2, e6.1, e6.2, e7.1, e7.2,
    mul_nonneg hM0 (sq_nonneg ((u₂ x) 0 - (u₁ x) 0)),
      mul_nonneg hM0 (sq_nonneg ((u₂ x) 1 - (u₁ x) 1)),
    mul_nonneg hM0 (sq_nonneg (θ₂ x - θ₁ x)),
      mul_nonneg (abs_nonneg κ) (sq_nonneg ((u₂ x) 0 - (u₁ x) 0)),
    mul_nonneg (abs_nonneg κ) (sq_nonneg ((u₂ x) 1 - (u₁ x) 1))]

/-- Grönwall's inequality for an energy that starts at zero: if `y ≥ 0` on `[0, T]`, `y 0 = 0` and
`y s - y 0 = 2 ∫_0^s φ` for a rate `φ` integrable on `[0, T]` with `2 φ ≤ K y`, then `y` vanishes
on `[0, T]`. -/
theorem eq_zero_of_energy_increment (T K : ℝ) (y φ : ℝ → ℝ) (hy : ∀ s ∈ Icc 0 T, 0 ≤ y s)
    (hφ : IntegrableOn φ (Icc 0 T) volume)
    (hincr : ∀ s ∈ Icc 0 T, y s - y 0 = 2 * ∫ τ in (0 : ℝ)..s, φ τ) (hy0 : y 0 = 0)
    (hineq : ∀ τ ∈ Icc 0 T, 2 * φ τ ≤ K * y τ) :
    ∀ s ∈ Icc 0 T, y s = 0 := by
  intro s hs
  have hT : 0 ≤ T := hs.1.trans hs.2
  have hsub : ∀ r ∈ Icc 0 T, uIcc 0 r ⊆ Icc 0 T := fun r hr ↦ by
    rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
  have hy' : ∀ r ∈ Icc 0 T, y r = ∫ τ in (0 : ℝ)..r, 2 * φ τ := fun r hr ↦ by
    rw [intervalIntegral.integral_const_mul, ← hincr r hr, hy0, sub_zero]
  have hgT : IntegrableOn (fun τ ↦ 2 * φ τ) (uIcc 0 T) volume := by
    rw [uIcc_of_le hT]
    exact hφ.const_mul 2
  have hyc : ContinuousOn y (Icc 0 T) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) hgT
    rw [uIcc_of_le hT] at hc
    exact hc.congr fun r hr ↦ hy' r hr
  -- Grönwall needs a nonnegative constant: `2 φ ≤ K y ≤ max K 0 * y` because `y ≥ 0`
  have hineq' : ∀ r ∈ Icc 0 T, y r ≤ max K 0 * ∫ τ in (0 : ℝ)..r, y τ := by
    intro r hr
    have hrT : ∀ τ ∈ Icc 0 r, τ ∈ Icc 0 T := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans hr.2⟩
    rw [hy' r hr, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hr.1
      (hgT.mono_set ((hsub r hr).trans Icc_subset_uIcc)).intervalIntegrable
      ((hyc.mono (hsub r hr)).intervalIntegrable.const_mul (max K 0))
      fun τ hτ ↦ (hineq τ (hrT τ hτ)).trans
        (mul_le_mul_of_nonneg_right (le_max_left K 0) (hy τ (hrT τ hτ)))
  exact le_antisymm (uniq_gronwall y (max K 0) T (le_max_right K 0) hyc hineq' s hs) (hy s hs)

/-- Two nonnegative energies that start at zero, whose increments are twice the integrals of rates
bounded by `K` times their sum, vanish on `[0, T]`. -/
theorem uniqueness_lipschitz_auxConclude (T K : ℝ)
    (yu yθ φu φθ : ℝ → ℝ) (hyu : ∀ s ∈ Icc 0 T, 0 ≤ yu s) (hyθ : ∀ s ∈ Icc 0 T, 0 ≤ yθ s)
    (hφu : IntegrableOn φu (Icc 0 T) volume) (hφθ : IntegrableOn φθ (Icc 0 T) volume)
    (hu : ∀ s ∈ Icc 0 T, yu s - yu 0 = 2 * ∫ τ in (0 : ℝ)..s, φu τ)
    (hθ : ∀ s ∈ Icc 0 T, yθ s - yθ 0 = 2 * ∫ τ in (0 : ℝ)..s, φθ τ)
    (hu0 : yu 0 = 0) (hθ0 : yθ 0 = 0)
    (hineq : ∀ τ ∈ Icc 0 T, 2 * φu τ + 2 * φθ τ ≤ K * (yu τ + yθ τ)) :
    ∀ s ∈ Icc 0 T, yu s = 0 ∧ yθ s = 0 := by
  have hsub : ∀ s ∈ Icc 0 T, uIcc 0 s ⊆ Icc 0 T := fun s hs ↦ by
    rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
  have hy := eq_zero_of_energy_increment T K (fun s ↦ yu s + yθ s) (fun τ ↦ φu τ + φθ τ)
    (fun s hs ↦ add_nonneg (hyu s hs) (hyθ s hs)) (hφu.add hφθ)
    (fun s hs ↦ by
      show yu s + yθ s - (yu 0 + yθ 0) = 2 * ∫ τ in (0 : ℝ)..s, (φu τ + φθ τ)
      rw [intervalIntegral.integral_add (hφu.mono_set (hsub s hs)).intervalIntegrable
        (hφθ.mono_set (hsub s hs)).intervalIntegrable, mul_add, ← hu s hs, ← hθ s hs]
      ring)
    (by show yu 0 + yθ 0 = 0; rw [hu0, hθ0, add_zero])
    (fun τ hτ ↦ by
      show 2 * (φu τ + φθ τ) ≤ K * (yu τ + yθ τ)
      linarith [hineq τ hτ])
  intro s hs
  have h1 : yu s + yθ s = 0 := hy s hs
  have h2 := hyu s hs
  have h3 := hyθ s hs
  exact ⟨by linarith, by linarith⟩

/-- `∫ ⟨f, f⟩ = ‖f‖_2^2`. -/
private theorem uniqueness_lipschitz_auxIncrSq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin n) → E) (hf : MemLp f 2 volume) :
    ∫ x, inner ℝ (f x) (f x) = (eLpNorm f 2 volume).toReal ^ 2 := by
  have hfg : (fun x ↦ inner ℝ (f x) (f x)) =ᵐ[volume]
      fun x ↦ inner ℝ ((hf.toLp f : EuclideanSpace ℝ (Fin n) → E) x)
        ((hf.toLp f : EuclideanSpace ℝ (Fin n) → E) x) := by
    filter_upwards [hf.coeFn_toLp] with x h1
    rw [h1]
  rw [integral_congr_ae hfg, ← L2.inner_def, ← Lp.norm_toLp f hf, real_inner_self_eq_norm_sq]

/-- The pairing of two jointly measurable families is measurable in time. -/
private theorem uniqueness_lipschitz_auxIncrMeas {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (A Bf : ℝ → EuclideanSpace ℝ (Fin n) → E) (hA : Measurable (Function.uncurry A))
    (hB : Measurable (Function.uncurry Bf)) :
    Measurable (fun τ ↦ ∫ x, inner ℝ (A τ x) (Bf τ x)) := by
  have hm : Measurable (Function.uncurry fun τ x ↦ inner ℝ (A τ x) (Bf τ x)) := hA.inner hB
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right (ν := volume)
    hm.stronglyMeasurable).measurable

/-- A bounded measurable function is integrable on a bounded interval. -/
private theorem uniqueness_lipschitz_auxIncrBdd (f : ℝ → ℝ) (hf : Measurable f) (a b C : ℝ)
    (h : ∀ τ ∈ Icc a b, |f τ| ≤ C) : IntegrableOn f (Icc a b) volume := by
  refine Integrable.mono' (g := fun _ ↦ C) (integrable_const C) hf.aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun τ hτ ↦ by cas)

/-- If the increments of `V` pair with `V` like time integrals of `F` and `F` stays below `G` in
`L²`, then `V` is `G`-Lipschitz in time as an `L²` valued map. -/
theorem eLpNorm_sub_le_of_inner_increment {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (V F : ℝ → EuclideanSpace ℝ (Fin n) → E) (T G : ℝ) (hG : 0 ≤ G)
    (hFm : Measurable (Function.uncurry F))
    (hV : ∀ τ ∈ Icc 0 T, MemLp (V τ) 2 volume)
    (hF : ∀ τ ∈ Icc 0 T, MemLp (F τ) 2 volume ∧ (eLpNorm (F τ) 2 volume).toReal ≤ G)
    (hincr : ∀ s₁ s₂ s₃ : ℝ, s₁ ∈ Icc 0 T → s₂ ∈ Icc 0 T → s₃ ∈ Icc 0 T → s₁ ≤ s₂ →
      ∫ x, inner ℝ (V s₂ x - V s₁ x) (V s₃ x) = ∫ x, inner ℝ (∫ τ in s₁..s₂, F τ x) (V s₃ x))
    (s₁ s₂ : ℝ) (hs₁ : s₁ ∈ Icc 0 T) (hs₂ : s₂ ∈ Icc 0 T) (hle : s₁ ≤ s₂) :
    (eLpNorm (fun x ↦ V s₂ x - V s₁ x) 2 volume).toReal ≤ G * (s₂ - s₁) := by
  have hsub : Icc s₁ s₂ ⊆ Icc 0 T := Icc_subset_Icc hs₁.1 hs₂.2
  have hF' : ∀ τ ∈ Icc s₁ s₂, MemLp (F τ) 2 volume ∧ (eLpNorm (F τ) 2 volume).toReal ≤ G :=
    fun τ hτ ↦ hF τ (hsub hτ)
  have hV1 := hV s₁ hs₁
  have hV2 := hV s₂ hs₂
  have hW : MemLp (fun x ↦ V s₂ x - V s₁ x) 2 volume := hV2.sub hV1
  obtain ⟨hΦ, hΦb⟩ := uniq_minkowski_L2 F s₁ s₂ G hle hG hFm hF'
  generalize hΦe : (fun x ↦ ∫ τ in s₁..s₂, F τ x) = Φ at hΦ hΦb
  have e2 : ∫ x, inner ℝ (V s₂ x - V s₁ x) (V s₂ x) = ∫ x, inner ℝ (Φ x) (V s₂ x) := by
    rw [← hΦe]; exact hincr s₁ s₂ s₂ hs₁ hs₂ hs₂ hle
  have e1 : ∫ x, inner ℝ (V s₂ x - V s₁ x) (V s₁ x) = ∫ x, inner ℝ (Φ x) (V s₁ x) := by
    rw [← hΦe]; exact hincr s₁ s₂ s₁ hs₁ hs₂ hs₁ hle
  have iW2 := (integrable_inner_and_abs_integral_inner_le _ _ hW hV2).1
  have iW1 := (integrable_inner_and_abs_integral_inner_le _ _ hW hV1).1
  have iΦ2 := (integrable_inner_and_abs_integral_inner_le _ _ hΦ hV2).1
  have iΦ1 := (integrable_inner_and_abs_integral_inner_le _ _ hΦ hV1).1
  obtain ⟨-, hCS⟩ := integrable_inner_and_abs_integral_inner_le _ _ hΦ hW
  have hWW : ∫ x, inner ℝ (V s₂ x - V s₁ x) (V s₂ x - V s₁ x) =
      (∫ x, inner ℝ (V s₂ x - V s₁ x) (V s₂ x)) - ∫ x, inner ℝ (V s₂ x - V s₁ x) (V s₁ x) := by
    rw [← integral_sub iW2 iW1]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_sub_right _ _ _)
  have hΦW : ∫ x, inner ℝ (Φ x) (V s₂ x - V s₁ x) =
      (∫ x, inner ℝ (Φ x) (V s₂ x)) - ∫ x, inner ℝ (Φ x) (V s₁ x) := by
    rw [← integral_sub iΦ2 iΦ1]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_sub_right _ _ _)
  have hsq := uniqueness_lipschitz_auxIncrSq _ hW
  set nW := (eLpNorm (fun x ↦ V s₂ x - V s₁ x) 2 volume).toReal
  set nΦ := (eLpNorm Φ 2 volume).toReal
  have hnΦ0 : 0 ≤ nΦ := ENNReal.toReal_nonneg
  have hkey : nW ^ 2 ≤ nΦ * nW := by
    rw [← hsq, hWW, e2, e1, ← hΦW]
    exact (le_abs_self _).trans hCS
  have hle2 : nW ≤ nΦ := by nlinarith
  exact hle2.trans hΦb

/-- If the increments of `V` pair with `V` like time integrals of `F`, the energy of `V` grows by
twice the time integral of the `L²` pairing of `F` with `V`. -/
theorem integral_norm_sq_sub_eq_of_inner_increment {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (V F : ℝ → EuclideanSpace ℝ (Fin n) → E) (T B G : ℝ) (hG : 0 ≤ G)
    (hVm : Measurable (Function.uncurry V)) (hFm : Measurable (Function.uncurry F))
    (hV : ∀ τ ∈ Icc 0 T, MemLp (V τ) 2 volume ∧ (eLpNorm (V τ) 2 volume).toReal ≤ B)
    (hF : ∀ τ ∈ Icc 0 T, MemLp (F τ) 2 volume ∧ (eLpNorm (F τ) 2 volume).toReal ≤ G)
    (hincr : ∀ s₁ s₂ s₃ : ℝ, s₁ ∈ Icc 0 T → s₂ ∈ Icc 0 T → s₃ ∈ Icc 0 T → s₁ ≤ s₂ →
      ∫ x, inner ℝ (V s₂ x - V s₁ x) (V s₃ x) = ∫ x, inner ℝ (∫ τ in s₁..s₂, F τ x) (V s₃ x)) :
    IntegrableOn (fun τ ↦ ∫ x, inner ℝ (F τ x) (V τ x)) (Icc 0 T) volume ∧
    ∀ s ∈ Icc 0 T, (∫ x, ‖V s x‖ ^ 2) - (∫ x, ‖V 0 x‖ ^ 2) =
      2 * ∫ τ in (0 : ℝ)..s, ∫ x, inner ℝ (F τ x) (V τ x) := by
  have hφm : Measurable (fun τ ↦ ∫ x, inner ℝ (F τ x) (V τ x)) :=
    uniqueness_lipschitz_auxIncrMeas F V hFm hVm
  have hφb : ∀ τ ∈ Icc 0 T, |∫ x, inner ℝ (F τ x) (V τ x)| ≤ G * B := by
    intro τ hτ
    refine (integrable_inner_and_abs_integral_inner_le _ _ (hF τ hτ).1 (hV τ hτ).1).2.trans ?_
    exact mul_le_mul (hF τ hτ).2 (hV τ hτ).2 ENNReal.toReal_nonneg hG
  have hφi : IntegrableOn (fun τ ↦ ∫ x, inner ℝ (F τ x) (V τ x)) (Icc 0 T) volume :=
    uniqueness_lipschitz_auxIncrBdd _ hφm 0 T (G * B) hφb
  refine ⟨hφi, ?_⟩
  have hLip := eLpNorm_sub_le_of_inner_increment V F T G hG hFm (fun τ hτ ↦ (hV τ hτ).1) hF hincr
  have key : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ T →
      |(∫ x, ‖V s₂ x‖ ^ 2) - (∫ x, ‖V s₁ x‖ ^ 2) -
        ∫ τ in s₁..s₂, 2 * ∫ x, inner ℝ (F τ x) (V τ x)| ≤ (3 * G ^ 2) * (s₂ - s₁) ^ 2 := by
    intro s₁ s₂ h0 hle h2T
    have hs₁ : s₁ ∈ Icc 0 T := ⟨h0, hle.trans h2T⟩
    have hs₂ : s₂ ∈ Icc 0 T := ⟨h0.trans hle, h2T⟩
    have hsub : Icc s₁ s₂ ⊆ Icc 0 T := Icc_subset_Icc h0 h2T
    have hF' : ∀ τ ∈ Icc s₁ s₂, MemLp (F τ) 2 volume ∧ (eLpNorm (F τ) 2 volume).toReal ≤ G :=
      fun τ hτ ↦ hF τ (hsub hτ)
    obtain ⟨hV1, -⟩ := hV s₁ hs₁
    obtain ⟨hV2, -⟩ := hV s₂ hs₂
    have hW : MemLp (fun x ↦ V s₂ x - V s₁ x) 2 volume := hV2.sub hV1
    have hWb : (eLpNorm (fun x ↦ V s₂ x - V s₁ x) 2 volume).toReal ≤ G * (s₂ - s₁) :=
      hLip s₁ s₂ hs₁ hs₂ hle
    obtain ⟨hΦ, hΦb⟩ := uniq_minkowski_L2 F s₁ s₂ G hle hG hFm hF'
    have hfub := uniq_fubini_pairing F (V s₁) s₁ s₂ G hle hFm hF' hV1
    generalize hΦe : (fun x ↦ ∫ τ in s₁..s₂, F τ x) = Φ at hΦ hΦb
    have e2 : ∫ x, inner ℝ (V s₂ x - V s₁ x) (V s₂ x) = ∫ x, inner ℝ (Φ x) (V s₂ x) := by
      rw [← hΦe]; exact hincr s₁ s₂ s₂ hs₁ hs₂ hs₂ hle
    have e1 : ∫ x, inner ℝ (V s₂ x - V s₁ x) (V s₁ x) = ∫ x, inner ℝ (Φ x) (V s₁ x) := by
      rw [← hΦe]; exact hincr s₁ s₂ s₁ hs₁ hs₂ hs₁ hle
    have hfub' : ∫ x, inner ℝ (Φ x) (V s₁ x) =
        ∫ τ in s₁..s₂, ∫ x, inner ℝ (F τ x) (V s₁ x) := by grind
    have i22 := (integrable_inner_and_abs_integral_inner_le _ _ hV2 hV2).1
    have i11 := (integrable_inner_and_abs_integral_inner_le _ _ hV1 hV1).1
    have i12 := (integrable_inner_and_abs_integral_inner_le _ _ hV1 hV2).1
    have i21 := (integrable_inner_and_abs_integral_inner_le _ _ hV2 hV1).1
    have iΦ1 := (integrable_inner_and_abs_integral_inner_le _ _ hΦ hV1).1
    obtain ⟨iΦW, hΦWb⟩ := integrable_inner_and_abs_integral_inner_le _ _ hΦ hW
    have hy2 : (∫ x, ‖V s₂ x‖ ^ 2) = ∫ x, inner ℝ (V s₂ x) (V s₂ x) := by norm_num
    have hy1 : (∫ x, ‖V s₁ x‖ ^ 2) = ∫ x, inner ℝ (V s₁ x) (V s₁ x) := by norm_num
    have hA : ∫ x, inner ℝ (V s₂ x - V s₁ x) (V s₂ x) =
        (∫ x, inner ℝ (V s₂ x) (V s₂ x)) - ∫ x, inner ℝ (V s₁ x) (V s₂ x) := by
      rw [← integral_sub i22 i12]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_sub_left _ _ _)
    have hB' : ∫ x, inner ℝ (V s₂ x - V s₁ x) (V s₁ x) =
        (∫ x, inner ℝ (V s₂ x) (V s₁ x)) - ∫ x, inner ℝ (V s₁ x) (V s₁ x) := by
      rw [← integral_sub i21 i11]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_sub_left _ _ _)
    have hsym : ∫ x, inner ℝ (V s₁ x) (V s₂ x) = ∫ x, inner ℝ (V s₂ x) (V s₁ x) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
    have hsplit : ∫ x, inner ℝ (Φ x) (V s₂ x) =
        (∫ x, inner ℝ (Φ x) (V s₁ x)) + ∫ x, inner ℝ (Φ x) (V s₂ x - V s₁ x) := by
      rw [← integral_add iΦ1 iΦW]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      change inner ℝ (Φ x) (V s₂ x) = inner ℝ (Φ x) (V s₁ x) + inner ℝ (Φ x) (V s₂ x - V s₁ x)
      rw [← inner_add_right, add_sub_cancel]
    have hqW : |∫ x, inner ℝ (Φ x) (V s₂ x - V s₁ x)| ≤ (G * (s₂ - s₁)) * (G * (s₂ - s₁)) :=
      hΦWb.trans (mul_le_mul hΦb hWb ENNReal.toReal_nonneg (by positivity))
    obtain ⟨hψi, -⟩ := uniqueness_lipschitz_auxPairInt F (V s₁) s₁ s₂ G hFm hF' hV1
    have hdiff : ∀ τ ∈ Set.uIoc s₁ s₂, ‖(∫ x, inner ℝ (F τ x) (V τ x)) - ∫ x,
        inner ℝ (F τ x) (V s₁ x)‖
        ≤ G * (G * (s₂ - s₁)) := by
      intro τ hτ
      rw [uIoc_of_le hle] at hτ
      have hτI : τ ∈ Icc s₁ s₂ := Ioc_subset_Icc_self hτ
      have hτT : τ ∈ Icc 0 T := hsub hτI
      have hVτ := (hV τ hτT).1
      have iFτ := (integrable_inner_and_abs_integral_inner_le _ _ (hF τ hτT).1 hVτ).1
      have iF1 := (integrable_inner_and_abs_integral_inner_le _ _ (hF τ hτT).1 hV1).1
      obtain ⟨-, hcs⟩ := integrable_inner_and_abs_integral_inner_le _ _ (hF τ hτT).1 (hVτ.sub hV1)
      have heq : (∫ x, inner ℝ (F τ x) (V τ x)) - ∫ x, inner ℝ (F τ x) (V s₁ x) =
          ∫ x, inner ℝ (F τ x) (V τ x - V s₁ x) := by
        rw [← integral_sub iFτ iF1]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ (inner_sub_right _ _ _).symm)
      rw [heq, Real.norm_eq_abs]
      refine hcs.trans (mul_le_mul (hF τ hτT).2 ?_ ENNReal.toReal_nonneg hG)
      refine (hLip s₁ τ hs₁ hτT hτI.1).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith [hτI.2]) hG
    have hφI : IntervalIntegrable (fun τ ↦ ∫ x, inner ℝ (F τ x) (V τ x)) volume s₁ s₂ := by
      refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
      rw [uIcc_of_le hle]; exact hφi.mono_set hsub
    have hψI : IntervalIntegrable (fun τ ↦ ∫ x, inner ℝ (F τ x) (V s₁ x)) volume s₁ s₂ := by
      refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
      rw [uIcc_of_le hle]; exact hψi
    have hint : |(∫ τ in s₁..s₂, ∫ x, inner ℝ (F τ x) (V τ x)) -
        ∫ τ in s₁..s₂, ∫ x, inner ℝ (F τ x) (V s₁ x)| ≤ G * (G * (s₂ - s₁)) * (s₂ - s₁) := by
      rw [← intervalIntegral.integral_sub hφI hψI, ← Real.norm_eq_abs]
      have := intervalIntegral.norm_integral_le_of_norm_le_const hdiff
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at this
    rw [intervalIntegral.integral_const_mul, hy2, hy1]
    have hq := abs_le.mp hqW
    have hi := abs_le.mp hint
    rw [abs_le]
    constructor <;> nlinarith [hA, hB', hsym, hsplit, e1, e2, hfub']
  have hmain := uniq_eq_integral_of_sq_increments (fun s ↦ ∫ x, ‖V s x‖ ^ 2)
    (fun τ ↦ 2 * ∫ x, inner ℝ (F τ x) (V τ x)) T (3 * G ^ 2)
    (Integrable.const_mul hφi 2) key
  intro s hs
  have := hmain s hs
  rw [intervalIntegral.integral_const_mul] at this
  exact this

/-- The energy identity: if the increments of `V` paired with `V` are the paired time integrals of
`F`, then `‖V s‖^2 - ‖V 0‖^2 = 2 ∫_0^s ⟨F, V⟩`. -/
theorem uniqueness_lipschitz_auxIncr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (V F : ℝ → R2 → E) (T B G : ℝ) (hG : 0 ≤ G)
    (hVm : Measurable (Function.uncurry V)) (hFm : Measurable (Function.uncurry F))
    (hV : ∀ τ ∈ Icc 0 T, MemLp (V τ) 2 volume ∧ (eLpNorm (V τ) 2 volume).toReal ≤ B)
    (hF : ∀ τ ∈ Icc 0 T, MemLp (F τ) 2 volume ∧ (eLpNorm (F τ) 2 volume).toReal ≤ G)
    (hincr : ∀ s₁ s₂ s₃ : ℝ, s₁ ∈ Icc 0 T → s₂ ∈ Icc 0 T → s₃ ∈ Icc 0 T → s₁ ≤ s₂ →
      ∫ x, inner ℝ (V s₂ x - V s₁ x) (V s₃ x) = ∫ x, inner ℝ (∫ τ in s₁..s₂, F τ x) (V s₃ x)) :
    IntegrableOn (fun τ ↦ ∫ x, inner ℝ (F τ x) (V τ x)) (Icc 0 T) volume ∧
    ∀ s ∈ Icc 0 T, (∫ x, ‖V s x‖ ^ 2) - (∫ x, ‖V 0 x‖ ^ 2) =
      2 * ∫ τ in (0 : ℝ)..s, ∫ x, inner ℝ (F τ x) (V τ x) :=
  integral_norm_sq_sub_eq_of_inner_increment V F T B G hG hVm hFm hV hF hincr

/-- A product of continuous functions with one compactly supported is integrable. -/
theorem integrable_mul_mul_of_hasCompactSupport {n : ℕ} (a b c : EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hcc : HasCompactSupport c) :
    Integrable (fun x ↦ a x * b x * c x) volume :=
  ((ha.mul hb).mul hc).integrable_of_hasCompactSupport (hcc.mul_left (f := fun x ↦ a x * b x))

/-- `a p c` is integrable for continuous `a`, compactly supported continuous `c` and bounded `p`. -/
theorem integrable_mul_mul_of_abs_le_of_hasCompactSupport {n : ℕ}
    (a p c : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ) (ha : Continuous a)
    (hc : Continuous c) (hcc : HasCompactSupport c) (hp : Measurable p) (hpC : ∀ x, |p x| ≤ C) :
    Integrable (fun x ↦ a x * p x * c x) volume := by
  have h1 : Integrable (fun x ↦ a x * c x) volume :=
    (ha.mul hc).integrable_of_hasCompactSupport (hcc.mul_left (f := a))
  exact (h1.bdd_mul hp.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hpC x))).congr
    (Eventually.of_forall fun x ↦ by dsimp only; ring)

/-- A pointwise bound on the velocity residual `(V · ∇)V - κ Θ e_1 - F`. -/
private theorem uniqueness_lipschitz_auxOneSol_gbound (κ : ℝ) {M : NNReal} (V : R2 → R2)
    (hV : LipschitzWith M V) (Θ : R2 → ℝ) (F : R2 → R2) (x : R2) (i : Fin 2) :
    |(∑ j : Fin 2, (V x) j * pd j (fun y ↦ (V y) i) x) -
        κ * Θ x * (if i = 1 then 1 else 0) - (F x) i|
      ≤ 2 * M * ‖V x‖ + |κ| * ‖Θ x‖ + ‖F x‖ := by
  have h1 := uniqueness_lipschitz_auxQuadBound V hV x i
  have hif : |(if i = 1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  have h2 : |κ * Θ x * (if i = 1 then (1 : ℝ) else 0)| ≤ |κ| * ‖Θ x‖ := by
    rw [abs_mul, abs_mul, Real.norm_eq_abs]
    calc |κ| * |Θ x| * |(if i = 1 then (1 : ℝ) else 0)| ≤ |κ| * |Θ x| * 1 := by gcongr
      _ = |κ| * |Θ x| := mul_one _
  have h3 := abs_apply_le_norm (F x) i
  calc _ ≤ |(∑ j : Fin 2, (V x) j * pd j (fun y ↦ (V y) i) x) - κ * Θ x * (if i = 1 then 1 else 0)|
        + |(F x) i| := abs_sub _ _
    _ ≤ (|∑ j : Fin 2, (V x) j * pd j (fun y ↦ (V y) i) x| +
        |κ * Θ x * (if i = 1 then (1 : ℝ) else 0)|)
        + |(F x) i| := by gcongr; exact abs_sub _ _
    _ ≤ (2 * M * ‖V x‖ + |κ| * ‖Θ x‖) + ‖F x‖ := by gcongr
    _ = _ := by ring

/-- At one time, the spatial weak form against `∇^⊥ψ` after integrating the nonlinear term by parts.
-/
private theorem uniqueness_lipschitz_auxOneSol_slice (κ : ℝ) (M : NNReal) (V : R2 → R2) (Θ : R2 → ℝ)
    (F : R2 → R2) (hV : LipschitzWith M V) (hV2 : MemLp V 2 volume)
    (hdiv : ∀ᵐ x ∂(volume : Measure R2), div2 V x = 0) (hΘ : Continuous Θ) (hF : Continuous F)
    (ψ : R2 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun x ↦ ∑ i : Fin 2, ((∑ j : Fin 2, (V x) j * pd j (fun y ↦ (V y) i) x)
      - κ * Θ x * (if i = 1 then 1 else 0) - (F x) i) * (perpGrad ψ x) i) volume ∧
    -(∫ x, ∑ i : Fin 2, ((∑ j : Fin 2, (V x) i * (V x) j * pd j (fun y ↦ (perpGrad ψ y) i) x)
          + (κ * Θ x * (if i = 1 then 1 else 0) + (F x) i) * (perpGrad ψ x) i))
      = ∫ x, ∑ i : Fin 2, ((∑ j : Fin 2, (V x) j * pd j (fun y ↦ (V y) i) x)
      - κ * Θ x * (if i = 1 then 1 else 0) - (F x) i) * (perpGrad ψ x) i := by
  obtain ⟨hwc, hcw, -⟩ := lerayQ_ker_auxPerpMem ψ hψ hcψ
  have hwC : ContDiff ℝ ∞ (perpGrad ψ) := by
    change ContDiff ℝ ∞ (fun x ↦ -(pd 1 ψ x) • e 0 + (pd 0 ψ x) • e 1)
    exact (((contDiff_top_partialDeriv (i := 1) hψ).neg).smul contDiff_const).add
      ((contDiff_top_partialDeriv (i := 0) hψ).smul contDiff_const)
  have hwi : ∀ i : Fin 2, Continuous (fun x ↦ (perpGrad ψ x) i) := fun i ↦
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).continuous.comp hwc
  have hcwi : ∀ i : Fin 2, HasCompactSupport (fun x ↦ (perpGrad ψ x) i) := fun i ↦
    hcw.comp_left (g := fun v : R2 ↦ v i) (by simp)
  have hwci : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ (perpGrad ψ x) i) := fun i ↦
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp hwC
  have hpw : ∀ i j : Fin 2, Continuous (pd j (fun y ↦ (perpGrad ψ y) i)) := fun i j ↦
    (contDiff_top_partialDeriv (i := j) (hwci i)).continuous
  have hcpw : ∀ i j : Fin 2, HasCompactSupport (pd j (fun y ↦ (perpGrad ψ y) i)) := fun i j ↦
    IsCompact.of_isClosed_subset (hcwi i) (isClosed_tsupport _) (PDE.tsupport_partialDeriv_subset j)
  have hVi : ∀ i : Fin 2, Continuous (fun x ↦ (V x) i) := fun i ↦
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).continuous.comp hV.continuous
  have hFi : ∀ i : Fin 2, Continuous (fun x ↦ (F x) i) := fun i ↦
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).continuous.comp hF
  have hpm : ∀ (g : R2 → ℝ) (j : Fin 2), Measurable (pd j g) := fun g j ↦
    measurable_fderiv_apply_const ℝ g (e j)
  have hpb := fun i j x ↦ uniqueness_lipschitz_auxPdBoundV V hV x i j
  have iA : Integrable (fun x ↦ ∑ i : Fin 2, (∑ j : Fin 2, (V x) j * pd j (fun y ↦ (V y) i) x)
      * (perpGrad ψ x) i) volume := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have h := fun j ↦ integrable_mul_mul_of_abs_le_of_hasCompactSupport (fun x ↦ (V x) j)
      (pd j (fun y ↦ (V y) i)) (fun x ↦ (perpGrad ψ x) i) M (hVi j) (hwi i) (hcwi i) (hpm _ j)
      (fun x ↦ hpb i j x)
    refine ((h 0).add (h 1)).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Fin.sum_univ_two, Fin.isValue]
    ring
  have iC : Integrable (fun x ↦ ∑ i : Fin 2, (κ * Θ x * (if i = 1 then 1 else 0) + (F x) i)
      * (perpGrad ψ x) i) volume := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    refine Continuous.integrable_of_hasCompactSupport ?_
      ((hcwi i).mul_left (f := fun x ↦ κ * Θ x * (if i = 1 then 1 else 0) + (F x) i))
    exact (((continuous_const.mul hΘ).mul continuous_const).add (hFi i)).mul (hwi i)
  have iQ : Integrable (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      (V x) i * (V x) j * pd j (fun y ↦ (perpGrad ψ y) i) x) volume := by
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    exact integrable_mul_mul_of_hasCompactSupport _ _ _ (hVi i) (hVi j) (hpw i j) (hcpw i j)
  have hIBP := uniqueness_lipschitz_auxIBP V M hV hV2 hdiv (perpGrad ψ) hwC hcw
  refine ⟨(iA.sub iC).congr (Eventually.of_forall fun x ↦ ?_), ?_⟩
  · rw [Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · have hB :
        (∫ x, ∑ i : Fin 2, ((∑ j : Fin 2, (V x) i * (V x) j * pd j (fun y ↦ (perpGrad ψ y) i) x)
          + (κ * Θ x * (if i = 1 then 1 else 0) + (F x) i) * (perpGrad ψ x) i))
        = (∫ x, ∑ i : Fin 2, ∑ j : Fin 2, (V x) i * (V x) j * pd j (fun y ↦ (perpGrad ψ y) i) x)
          + ∫ x, ∑ i : Fin 2, (κ * Θ x * (if i = 1 then 1 else 0) + (F x) i) *
            (perpGrad ψ x) i := by
      rw [← integral_add iQ iC]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [Finset.sum_add_distrib]
    have hP : (∫ x, ∑ i : Fin 2, ((∑ j : Fin 2, (V x) j * pd j (fun y ↦ (V y) i) x)
          - κ * Θ x * (if i = 1 then 1 else 0) - (F x) i) * (perpGrad ψ x) i)
        = (∫ x, ∑ i : Fin 2, (∑ j : Fin 2, (V x) j * pd j (fun y ↦ (V y) i) x) * (perpGrad ψ x) i)
          - ∫ x, ∑ i : Fin 2, (κ * Θ x * (if i = 1 then 1 else 0) + (F x) i) *
            (perpGrad ψ x) i := by
      rw [← integral_sub iA iC]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hB, hP, hIBP]
    ring

/-- One solution tested against one rotated gradient: the increment of `∫ u · ∇^⊥ψ` from `s₁` to
`s₂` is minus the time integral of the paired residual. -/
theorem uniqueness_lipschitz_auxOneSol (κ T' : ℝ) (hT' : 0 < T') (θ : ℝ → R2 → ℝ)
    (u : ℝ → R2 → R2) (fθ : ℝ → R2 → ℝ) (fu : ℝ → R2 → R2) (h : InLipschitzClass κ T' θ u fθ fu)
    (hfu : ContinuousOn (fun z : ℝ × R2 ↦ fu z.1 z.2) (Icc 0 T' ×ˢ univ))
    (ψ : R2 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (s₁ s₂ : ℝ) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ T') :
    (∀ τ ∈ Icc 0 T', Integrable (fun x ↦
      ∑ i : Fin 2, ((∑ j : Fin 2, (u τ x) j * pd j (fun y ↦ (u τ y) i) x) -
        κ * θ τ x * (if i = 1 then 1 else 0) - (fu τ x) i) * (perpGrad ψ x) i) volume) ∧
    IntervalIntegrable (fun τ ↦
      ∫ x, ∑ i : Fin 2, ((∑ j : Fin 2, (u τ x) j * pd j (fun y ↦ (u τ y) i) x) -
        κ * θ τ x * (if i = 1 then 1 else 0) - (fu τ x) i) * (perpGrad ψ x) i)
      volume s₁ s₂ ∧
    (∫ x, ∑ i : Fin 2, (u s₂ x) i * (perpGrad ψ x) i) -
      (∫ x, ∑ i : Fin 2, (u s₁ x) i * (perpGrad ψ x) i) =
      -∫ τ in s₁..s₂, ∫ x, ∑ i : Fin 2,
        ((∑ j : Fin 2, (u τ x) j * pd j (fun y ↦ (u τ y) i) x) -
          κ * θ τ x * (if i = 1 then 1 else 0) - (fu τ x) i) * (perpGrad ψ x) i := by
  have hT0 : (0 : ℝ) ≤ T' := hT'.le
  obtain ⟨hucont, hθcont, -, M, hM⟩ := uniqueness_lipschitz_auxReg κ T' θ u fθ fu h
  obtain ⟨Eb, hEb⟩ := h.energy
  obtain ⟨hwc, hcw, -⟩ := lerayQ_ker_auxPerpMem ψ hψ hcψ
  have hfut : ∀ t ∈ Icc 0 T', Continuous (fu t) := fun t ht ↦
    hfu.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ _⟩
  have hsl : ∀ t ∈ Icc 0 T', _ := fun t ht ↦
    uniqueness_lipschitz_auxOneSol_slice κ M (u t) (θ t) (fu t) (hM t ht).2.1 (hEb t ht).1
      (h.divFree t ht) (hM t ht).2.2.continuous (hfut t ht) ψ hψ hcψ
  have hcl := fun τ ↦ uniqueness_lipschitz_auxClamp T' hT0 τ
  have hUc : Continuous (fun z : ℝ × R2 ↦ u (max 0 (min z.1 T')) z.2) :=
    uniqueness_lipschitz_auxClampCont T' hT0 u hucont
  have hΘc : Continuous (fun z : ℝ × R2 ↦ θ (max 0 (min z.1 T')) z.2) :=
    uniqueness_lipschitz_auxClampCont T' hT0 θ hθcont
  have hFc : Continuous (fun z : ℝ × R2 ↦ fu (max 0 (min z.1 T')) z.2) :=
    uniqueness_lipschitz_auxClampCont T' hT0 fu hfu
  set Hc : ℝ × R2 → ℝ := fun z ↦ ∑ i : Fin 2, ((∑ j : Fin 2, (u (max 0 (min z.1 T')) z.2) j
      * pd j (fun y ↦ (u (max 0 (min z.1 T')) y) i) z.2) - κ * θ (max 0 (min z.1 T')) z.2
      * (if i = 1 then 1 else 0) - (fu (max 0 (min z.1 T')) z.2) i) * (perpGrad ψ z.2) i with hHc
  have hHm : Measurable Hc := by
    have hp := fun i j ↦ uniqueness_lipschitz_auxMeasPdV (fun τ ↦ u (max 0 (min τ T'))) hUc i j
    have hc1 : ∀ j : Fin 2, Measurable (fun z : ℝ × R2 ↦ (u (max 0 (min z.1 T')) z.2) j) :=
      fun j ↦ ((EuclideanSpace.proj j : R2 →L[ℝ] ℝ).continuous.comp hUc).measurable
    have hf1 : ∀ j : Fin 2, Measurable (fun z : ℝ × R2 ↦ (fu (max 0 (min z.1 T')) z.2) j) :=
      fun j ↦ ((EuclideanSpace.proj j : R2 →L[ℝ] ℝ).continuous.comp hFc).measurable
    have hw1 : ∀ i : Fin 2, Measurable (fun z : ℝ × R2 ↦ (perpGrad ψ z.2) i) := fun i ↦
      (((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).continuous.comp hwc).comp continuous_snd).measurable
    rw [hHc]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    refine Measurable.mul (Measurable.sub (Measurable.sub ?_ ?_) (hf1 i)) (hw1 i)
    · exact Finset.measurable_sum _ fun j _ ↦ (hc1 j).mul (hp i j)
    · exact (hΘc.measurable.const_mul κ).mul measurable_const
  have hS : IsCompact (Icc 0 T' ×ˢ tsupport (perpGrad ψ)) := isCompact_Icc.prod hcw
  obtain ⟨Bu, hBu⟩ := hS.exists_bound_of_continuousOn
    (hucont.mono (prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨Bθ, hBθ⟩ := hS.exists_bound_of_continuousOn
    (hθcont.mono (prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨Bf, hBf⟩ := hS.exists_bound_of_continuousOn
    (hfu.mono (prod_mono Subset.rfl (subset_univ _)))
  set L : ℝ := 2 * (2 * M * Bu + |κ| * Bθ + Bf) with hL
  have hHb : ∀ z : ℝ × R2, ‖Hc z‖ ≤ L * ‖perpGrad ψ z.2‖ := by
    intro z
    rw [Real.norm_eq_abs, hHc]
    dsimp only
    by_cases hx : z.2 ∈ tsupport (perpGrad ψ)
    · have ht := (hcl z.1).1
      have hz : ((max 0 (min z.1 T')), z.2) ∈ Icc 0 T' ×ˢ tsupport (perpGrad ψ) := ⟨ht, hx⟩
      have bu := hBu _ hz
      have bθ := hBθ _ hz
      have bf := hBf _ hz
      dsimp only at bu bθ bf
      have hg : ∀ i : Fin 2, |(∑ j : Fin 2, (u (max 0 (min z.1 T')) z.2) j
          * pd j (fun y ↦ (u (max 0 (min z.1 T')) y) i) z.2) - κ * θ (max 0 (min z.1 T')) z.2
          * (if i = 1 then 1 else 0) - (fu (max 0 (min z.1 T')) z.2) i|
          ≤ 2 * M * Bu + |κ| * Bθ + Bf := by
        intro i
        refine (uniqueness_lipschitz_auxOneSol_gbound κ (u (max 0 (min z.1 T'))) (hM _ ht).2.1
          (θ (max 0 (min z.1 T'))) (fu (max 0 (min z.1 T'))) z.2 i).trans ?_
        gcongr
      have hw : ∀ i : Fin 2, |(perpGrad ψ z.2) i| ≤ ‖perpGrad ψ z.2‖ := fun i ↦
        abs_apply_le_norm _ i
      rw [Fin.sum_univ_two]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, hL]
      have hL0 : 0 ≤ 2 * M * Bu + |κ| * Bθ + Bf := (abs_nonneg _).trans (hg 0)
      nlinarith [mul_le_mul (hg 0) (hw 0) (abs_nonneg _) hL0,
        mul_le_mul (hg 1) (hw 1) (abs_nonneg _) hL0]
    · have h0 : perpGrad ψ z.2 = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]
  have hwn : Integrable (fun x ↦ L * ‖perpGrad ψ x‖) volume :=
    ((hwc.norm).integrable_of_hasCompactSupport hcw.norm).const_mul L
  have hPb : ∀ τ, ‖∫ x, Hc (τ, x)‖ ≤ ∫ x, L * ‖perpGrad ψ x‖ := fun τ ↦
    norm_integral_le_of_norm_le hwn (Eventually.of_forall fun x ↦ hHb (τ, x))
  have hPm : AEStronglyMeasurable (fun τ ↦ ∫ x, Hc (τ, x)) (volume.restrict (Icc 0 T')) :=
    (hHm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure R2))).aestronglyMeasurable
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc 0 T')) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hPc : IntegrableOn (fun τ ↦ ∫ x, Hc (τ, x)) (Icc 0 T') volume :=
    Integrable.mono' (integrable_const _) hPm (Eventually.of_forall hPb)
  have hb : IntegrableOn (fun τ ↦ ∫ x, ∑ i : Fin 2, ((∑ j : Fin 2, (u τ x) j
      * pd j (fun y ↦ (u τ y) i) x) - κ * θ τ x * (if i = 1 then 1 else 0) - (fu τ x) i)
      * (perpGrad ψ x) i) (Icc 0 T') volume := by
    refine hPc.congr_fun (fun τ hτ ↦ ?_) measurableSet_Icc
    rw [hHc]
    dsimp only
    rw [(hcl τ).2 hτ]
  obtain ⟨K, hK⟩ := uniqueness_lipschitz_auxALip T' θ u h.lip (perpGrad ψ) hwc hcw
  have hweak : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T' →
      ∫ t, deriv η t * (∫ x, ∑ i : Fin 2, (u t x) i * (perpGrad ψ x) i)
        = ∫ t, η t * (∫ x, ∑ i : Fin 2, ((∑ j : Fin 2, (u t x) j * pd j (fun y ↦ (u t y) i) x)
            - κ * θ t x * (if i = 1 then 1 else 0) - (fu t x) i) * (perpGrad ψ x) i) := by
    intro η hη hcη hsη
    rw [uniqueness_lipschitz_auxSliceWeak κ T' hT' θ u fθ fu h hfu ψ hψ hcψ η hη hcη hsη]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    beta_reduce
    by_cases ht : t ∈ Ioo 0 T'
    · rw [(hsl t (Ioo_subset_Icc_self ht)).2]
    · rw [(eq_zero_and_deriv_eq_zero_of_tsupport_subset η T' hsη t ht).1, zero_mul, zero_mul]
  have hmain := uniq_weak_deriv_1d _ _ T' hT' K hK hb hweak s₁ ⟨hs₁, hs.trans hs₂⟩ s₂
    ⟨hs₁.trans hs, hs₂⟩
  refine ⟨fun τ hτ ↦ (hsl τ hτ).1, ?_, hmain⟩
  refine (hb.mono_set fun τ hτ ↦ ?_).intervalIntegrable
  rw [uIcc_of_le hs] at hτ
  exact ⟨hs₁.trans hτ.1, hτ.2.trans hs₂⟩

/-- The pairing of a continuous field with a compactly supported one is integrable. -/
theorem integrable_sum_mul_of_hasCompactSupport {n : ℕ}
    (v w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hv : Continuous v)
    (hw : Continuous w)
    (hcw : HasCompactSupport w) : Integrable (fun x ↦ ∑ i : Fin n, (v x) i * (w x) i) volume := by
  have hc : Continuous (fun x ↦ ∑ i : Fin n, (v x) i * (w x) i) := by fun_prop
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hcw fun x hx ↦ ?_)
  simp [image_eq_zero_of_notMem_tsupport hx]

/-- `∑ a_i b_i = ⟨a, b⟩` in the plane. -/
private theorem uniqueness_lipschitz_auxSumInner (a b : R2) : ∑ i : Fin 2, a i * b i =
    inner ℝ a b := by
  rw [inner_coord, Fin.sum_univ_two]

/-- The coordinates of `∑ a_i e_i`. -/
private theorem uniqueness_lipschitz_auxVecComp (a : Fin 2 → ℝ) (k : Fin 2) :
    (∑ i : Fin 2, a i • e i : R2) k = a k := by
  fin_cases k <;> simp [e, Fin.sum_univ_two]

/-- The coordinates of the difference of the velocity forces. -/
private theorem uniqueness_lipschitz_auxFuComp (κ : ℝ) (u₁ u₂ : R2 → R2) (θ₁ θ₂ : R2 → ℝ)
    (x : R2) (k : Fin 2) :
    ((∑ i : Fin 2,
      (-((∑ j : Fin 2, (u₂ x) j * pd j (fun y ↦ (u₂ y) i) x) -
        (∑ j : Fin 2, (u₁ x) j * pd j (fun y ↦ (u₁ y) i) x) - κ * (θ₂ x - θ₁ x) *
        (if i = 1 then 1 else 0))) • e i)) k =
      (-((∑ j : Fin 2, (u₂ x) j * pd j (fun y ↦ (u₂ y) k) x) -
        (∑ j : Fin 2, (u₁ x) j * pd j (fun y ↦ (u₁ y) k) x) - κ * (θ₂ x - θ₁ x) *
        (if k = 1 then 1 else 0))) :=
  uniqueness_lipschitz_auxVecComp (fun i ↦
    (-((∑ j : Fin 2, (u₂ x) j * pd j (fun y ↦ (u₂ y) i) x) -
      (∑ j : Fin 2, (u₁ x) j * pd j (fun y ↦ (u₁ y) i) x) - κ * (θ₂ x - θ₁ x) *
      (if i = 1 then 1 else 0)))) k

/-- For the difference `w` of two solutions with the same force, `w (s₂) - w (s₁) - ∫ F_u` is
orthogonal to every rotated gradient. -/
theorem uniqueness_lipschitz_auxUorth (κ T' : ℝ) (hT' : 0 < T')
    (θ θ' : ℝ → R2 → ℝ) (u u' : ℝ → R2 → R2) (fθ : ℝ → R2 → ℝ) (fu : ℝ → R2 → R2)
    (hfu : ContinuousOn (fun z : ℝ × R2 ↦ fu z.1 z.2) (Icc 0 T' ×ˢ univ))
    (h : InLipschitzClass κ T' θ u fθ fu) (h' : InLipschitzClass κ T' θ' u' fθ fu)
    (Fu : ℝ → R2 → R2) (hFu : ∀ τ x, Fu τ x =
      (∑ i : Fin 2,
        (-((∑ j : Fin 2, (u' (max 0 (min τ T')) x) j * pd j (fun y ↦ (u' (max 0 (min τ T')) y) i) x)
          - (∑ j : Fin 2, (u (max 0 (min τ T')) x) j * pd j (fun y ↦ (u (max 0 (min τ T')) y) i) x)
          - κ * (θ' (max 0 (min τ T')) x - θ (max 0 (min τ T')) x) *
          (if i = 1 then 1 else 0))) • e i))
    (G : ℝ) (hFm : Measurable (Function.uncurry Fu))
    (hF2 : ∀ τ ∈ Icc 0 T', MemLp (Fu τ) 2 volume ∧ (eLpNorm (Fu τ) 2 volume).toReal ≤ G)
    (s₁ s₂ : ℝ) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ T')
    (ψ : R2 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    ∫ x, inner ℝ (u' s₂ x - u s₂ x - (u' s₁ x - u s₁ x) - ∫ τ in s₁..s₂, Fu τ x)
      (perpGrad ψ x) = 0 := by
  obtain ⟨hI, hII, hE⟩ := uniqueness_lipschitz_auxOneSol κ T' hT' θ u fθ fu h hfu ψ hψ hcψ
      s₁ s₂ hs₁ hs hs₂
  obtain ⟨hI', hII', hE'⟩ :=
    uniqueness_lipschitz_auxOneSol κ T' hT' θ' u' fθ fu h' hfu ψ hψ hcψ s₁ s₂ hs₁ hs hs₂
  obtain ⟨hwc, hwsupp, hw2⟩ := lerayQ_ker_auxPerpMem ψ hψ hcψ
  obtain ⟨-, -, -, M, hM⟩ := uniqueness_lipschitz_auxReg κ T' θ u fθ fu h
  obtain ⟨-, -, -, M', hM'⟩ := uniqueness_lipschitz_auxReg κ T' θ' u' fθ fu h'
  have hs₁T : s₁ ∈ Icc 0 T' := ⟨hs₁, hs.trans hs₂⟩
  have hs₂T : s₂ ∈ Icc 0 T' := ⟨hs₁.trans hs, hs₂⟩
  have hpt : ∀ τ ∈ Icc s₁ s₂, ∀ x,
      (∑ i : Fin 2, ((∑ j : Fin 2, (u τ x) j * pd j (fun y ↦ (u τ y) i) x) -
        κ * θ τ x * (if i = 1 then 1 else 0) - (fu τ x) i) * (perpGrad ψ x) i) -
      (∑ i : Fin 2, ((∑ j : Fin 2, (u' τ x) j * pd j (fun y ↦ (u' τ y) i) x) -
        κ * θ' τ x * (if i = 1 then 1 else 0) - (fu τ x) i) * (perpGrad ψ x) i) =
      inner ℝ (Fu τ x) (perpGrad ψ x) := by
    intro τ hτ x
    have hc : max 0 (min τ T') = τ :=
      (uniqueness_lipschitz_auxClamp T' hT'.le τ).2 ⟨hs₁.trans hτ.1, hτ.2.trans hs₂⟩
    rw [hFu, hc, ← uniqueness_lipschitz_auxSumInner]
    simp only [uniqueness_lipschitz_auxFuComp]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdiff : ∫ τ in s₁..s₂,
      ((∫ x, ∑ i : Fin 2, ((∑ j : Fin 2, (u τ x) j * pd j (fun y ↦ (u τ y) i) x) -
        κ * θ τ x * (if i = 1 then 1 else 0) - (fu τ x) i) * (perpGrad ψ x) i) -
      (∫ x, ∑ i : Fin 2, ((∑ j : Fin 2, (u' τ x) j * pd j (fun y ↦ (u' τ y) i) x) -
        κ * θ' τ x * (if i = 1 then 1 else 0) - (fu τ x) i) * (perpGrad ψ x) i)) =
      ∫ τ in s₁..s₂, ∫ x, inner ℝ (Fu τ x) (perpGrad ψ x) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hs] at hτ
    have h1 := hI τ ⟨hs₁.trans hτ.1, hτ.2.trans hs₂⟩
    have h2 := hI' τ ⟨hs₁.trans hτ.1, hτ.2.trans hs₂⟩
    dsimp only
    rw [← integral_sub h1 h2]
    exact integral_congr_ae (Eventually.of_forall (hpt τ hτ))
  have hfub := uniq_fubini_pairing Fu (perpGrad ψ) s₁ s₂ G hs hFm
    (fun τ hτ ↦ hF2 τ ⟨hs₁.trans hτ.1, hτ.2.trans hs₂⟩) hw2
  have hA : ∀ s ∈ Icc 0 T', (∫ x, ∑ i : Fin 2, (u' s x) i * (perpGrad ψ x) i) -
      (∫ x, ∑ i : Fin 2, (u s x) i * (perpGrad ψ x) i) = ∫ x,
        inner ℝ (u' s x - u s x) (perpGrad ψ x) := by
    intro s hs
    rw [← integral_sub
      (integrable_sum_mul_of_hasCompactSupport _ _ (hM' s hs).2.1.continuous hwc hwsupp)
      (integrable_sum_mul_of_hasCompactSupport _ _ (hM s hs).2.1.continuous hwc hwsupp)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← uniqueness_lipschitz_auxSumInner, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply]
    ring
  have hΦ2 :=
    (uniq_minkowski_L2 Fu s₁ s₂ G hs ?hG hFm (fun τ hτ ↦ hF2 τ ⟨hs₁.trans hτ.1, hτ.2.trans hs₂⟩)).1
  case hG => exact le_trans ENNReal.toReal_nonneg (hF2 s₁ hs₁T).2
  have hint1 : Integrable (fun x ↦
      inner ℝ (u' s₂ x - u s₂ x - (u' s₁ x - u s₁ x)) (perpGrad ψ x)) volume := by
    have hm : MemLp (fun x ↦ u' s₂ x - u s₂ x - (u' s₁ x - u s₁ x)) 2 volume :=
      ((h'.energy.choose_spec s₂ hs₂T).1.sub (h.energy.choose_spec s₂ hs₂T).1).sub
        ((h'.energy.choose_spec s₁ hs₁T).1.sub (h.energy.choose_spec s₁ hs₁T).1)
    exact (integrable_inner_and_abs_integral_inner_le _ _ hm hw2).1
  have hint2 : Integrable (fun x ↦ inner ℝ (∫ τ in s₁..s₂, Fu τ x) (perpGrad ψ x)) volume :=
    (integrable_inner_and_abs_integral_inner_le _ _ hΦ2 hw2).1
  have hsplit : ∫ x, inner ℝ (u' s₂ x - u s₂ x - (u' s₁ x - u s₁ x) - ∫ τ in s₁..s₂, Fu τ x)
      (perpGrad ψ x) =
      (∫ x, inner ℝ (u' s₂ x - u s₂ x - (u' s₁ x - u s₁ x)) (perpGrad ψ x)) -
      ∫ x, inner ℝ (∫ τ in s₁..s₂, Fu τ x) (perpGrad ψ x) := by
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [inner_sub_left]
  have hint3 : ∀ s ∈ Icc 0 T',
      Integrable (fun x ↦ inner ℝ (u' s x - u s x) (perpGrad ψ x)) volume :=
    fun s hs ↦ (integrable_inner_and_abs_integral_inner_le _ _
      ((h'.energy.choose_spec s hs).1.sub (h.energy.choose_spec s hs).1) hw2).1
  have hL : ∫ x, inner ℝ (u' s₂ x - u s₂ x - (u' s₁ x - u s₁ x)) (perpGrad ψ x) =
      (∫ x, inner ℝ (u' s₂ x - u s₂ x) (perpGrad ψ x)) - ∫ x,
        inner ℝ (u' s₁ x - u s₁ x) (perpGrad ψ x) := by
    rw [← integral_sub (hint3 s₂ hs₂T) (hint3 s₁ hs₁T)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [inner_sub_left]
  rw [hsplit, hL, ← hA s₂ hs₂T, ← hA s₁ hs₁T, hfub, ← hdiff, intervalIntegral.integral_sub hII hII']
  linarith [hE, hE']

/-- The increment identity for the velocity difference: its increments paired with `w (s₃)` are the
paired time integrals of `F_u`. -/
theorem uniqueness_lipschitz_auxUIncr (κ T' : ℝ) (hT' : 0 < T')
    (θ θ' : ℝ → R2 → ℝ) (u u' : ℝ → R2 → R2) (fθ : ℝ → R2 → ℝ) (fu : ℝ → R2 → R2)
    (hfu : ContinuousOn (fun z : ℝ × R2 ↦ fu z.1 z.2) (Icc 0 T' ×ˢ univ))
    (h : InLipschitzClass κ T' θ u fθ fu) (h' : InLipschitzClass κ T' θ' u' fθ fu)
    (Fu : ℝ → R2 → R2) (hFu : ∀ τ x, Fu τ x =
      (∑ i : Fin 2,
        (-((∑ j : Fin 2, (u' (max 0 (min τ T')) x) j * pd j (fun y ↦ (u' (max 0 (min τ T')) y) i) x)
          - (∑ j : Fin 2, (u (max 0 (min τ T')) x) j * pd j (fun y ↦ (u (max 0 (min τ T')) y) i) x)
          - κ * (θ' (max 0 (min τ T')) x - θ (max 0 (min τ T')) x) *
          (if i = 1 then 1 else 0))) • e i))
    (G : ℝ) (hFm : Measurable (Function.uncurry Fu))
    (hF2 : ∀ τ ∈ Icc 0 T', MemLp (Fu τ) 2 volume ∧ (eLpNorm (Fu τ) 2 volume).toReal ≤ G)
    (Vu : ℝ → R2 → R2) (hVu : ∀ s x, Vu s x = u' (max 0 (min s T')) x - u (max 0 (min s T')) x) :
    ∀ s₁ s₂ s₃ : ℝ, s₁ ∈ Icc 0 T' → s₂ ∈ Icc 0 T' → s₃ ∈ Icc 0 T' → s₁ ≤ s₂ →
      ∫ x, inner ℝ (Vu s₂ x - Vu s₁ x) (Vu s₃ x) = ∫ x,
        inner ℝ (∫ τ in s₁..s₂, Fu τ x) (Vu s₃ x) := by
  intro s₁ s₂ s₃ hs₁ hs₂ hs₃ hs
  obtain ⟨-, -, -, M, hM⟩ := uniqueness_lipschitz_auxReg κ T' θ u fθ fu h
  obtain ⟨-, -, -, M', hM'⟩ := uniqueness_lipschitz_auxReg κ T' θ' u' fθ fu h'
  have hV : ∀ s ∈ Icc 0 T', (Vu s) = fun x ↦ u' s x - u s x := fun s hs ↦ by grind
  have hfacts : ∀ s ∈ Icc 0 T', LipschitzWith (M' + M) (fun x ↦ u' s x - u s x) ∧
      MemLp (fun x ↦ u' s x - u s x) 2 volume ∧
      (∀ᵐ x ∂(volume : Measure R2), div2 (fun x ↦ u' s x - u s x) x = 0) := fun s hs ↦
    ⟨(hM' s hs).2.1.sub (hM s hs).2.1,
     (h'.energy.choose_spec s hs).1.sub (h.energy.choose_spec s hs).1,
     uniqueness_lipschitz_auxDivSub (u s) (u' s) M M' (hM s hs).2.1 (hM' s hs).2.1 (h.divFree s hs)
       (h'.divFree s hs)⟩
  have hΦ2 := (uniq_minkowski_L2 Fu s₁ s₂ G hs (le_trans ENNReal.toReal_nonneg (hF2 s₁ hs₁).2) hFm
    (fun τ hτ ↦ hF2 τ ⟨hs₁.1.trans hτ.1, hτ.2.trans hs₂.2⟩)).1
  rw [hV s₁ hs₁, hV s₂ hs₂, hV s₃ hs₃]
  refine uniqueness_lipschitz_auxHodge _ _ _ _ (M' + M) (M' + M) (M' + M) (hfacts s₁ hs₁).1
    (hfacts s₂ hs₂).1 (hfacts s₃ hs₃).1 (hfacts s₁ hs₁).2.1 (hfacts s₂ hs₂).2.1 hΦ2
      (hfacts s₃ hs₃).2.1
    (hfacts s₁ hs₁).2.2 (hfacts s₂ hs₂).2.2 (hfacts s₃ hs₃).2.2 fun ψ hψ hcψ ↦ ?_
  exact uniqueness_lipschitz_auxUorth κ T' hT' θ θ' u u' fθ fu hfu h h' Fu hFu G hFm
      hF2 s₁ s₂ hs₁.1 hs
    hs₂.2 ψ hψ hcψ

/-- The temperature of a locally Lipschitz pair is locally Lipschitz. -/
private theorem uniqueness_lipschitz_auxLipTheta (T' : ℝ) (θ : ℝ → R2 → ℝ) (u : ℝ → R2 → R2)
    (hlip : LocallyLipschitzOn (Icc 0 T' ×ˢ univ) (fun z : ℝ × R2 ↦ (θ z.1 z.2, u z.1 z.2))) :
    LocallyLipschitzOn (Icc 0 T' ×ˢ (univ : Set R2)) (fun z : ℝ × R2 ↦ θ z.1 z.2) := by
  intro z hz
  obtain ⟨K, t, ht, hK⟩ := hlip hz
  exact ⟨1 * K, t, ht, LipschitzWith.prod_fst.comp_lipschitzOnWith hK⟩

/-- In the Lipschitz class the temperature equation holds almost everywhere. -/
private theorem uniqueness_lipschitz_auxThetaAE (κ T' : ℝ) (θ : ℝ → R2 → ℝ) (u : ℝ → R2 → R2)
    (fθ : ℝ → R2 → ℝ) (fu : ℝ → R2 → R2) (h : InLipschitzClass κ T' θ u fθ fu) :
    ∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 T' ×ˢ univ)),
      pdt θ z.1 z.2 = (fun t x ↦ fθ t x - advect (u t) (θ t) x) z.1 z.2 := by
  filter_upwards [h.solvesθAE] with z hz
  linarith

/-- The increment identity for the temperature difference. -/
theorem uniqueness_lipschitz_auxΘIncr (κ T' : ℝ) (hT' : 0 < T')
    (θ θ' : ℝ → R2 → ℝ) (u u' : ℝ → R2 → R2) (fθ : ℝ → R2 → ℝ) (fu : ℝ → R2 → R2)
    (h : InLipschitzClass κ T' θ u fθ fu) (h' : InLipschitzClass κ T' θ' u' fθ fu)
    (Fθ : ℝ → R2 → ℝ) (hFθ : ∀ τ x, Fθ τ x =
      (advect (u (max 0 (min τ T'))) (θ (max 0 (min τ T'))) x -
        advect (u' (max 0 (min τ T'))) (θ' (max 0 (min τ T'))) x))
    (Vθ : ℝ → R2 → ℝ) (hVθ : ∀ s x, Vθ s x = θ' (max 0 (min s T')) x - θ (max 0 (min s T')) x) :
    ∀ s₁ s₂ s₃ : ℝ, s₁ ∈ Icc 0 T' → s₂ ∈ Icc 0 T' → s₃ ∈ Icc 0 T' → s₁ ≤ s₂ →
      ∫ x, inner ℝ (Vθ s₂ x - Vθ s₁ x) (Vθ s₃ x) = ∫ x,
        inner ℝ (∫ τ in s₁..s₂, Fθ τ x) (Vθ s₃ x) := by
  intro s₁ s₂ s₃ hs₁ hs₂ _ hs
  have h1 := uniqueness_lipschitz_auxSliceFTC θ (fun t x ↦ fθ t x - advect (u t) (θ t) x) T' hT'
    (uniqueness_lipschitz_auxLipTheta T' θ u h.lip)
      (uniqueness_lipschitz_auxThetaAE κ T' θ u fθ fu h)
    s₁ s₂ hs₁.1 hs hs₂.2
  have h2 := uniqueness_lipschitz_auxSliceFTC θ' (fun t x ↦ fθ t x - advect (u' t) (θ' t) x) T' hT'
    (uniqueness_lipschitz_auxLipTheta T' θ' u' h'.lip)
      (uniqueness_lipschitz_auxThetaAE κ T' θ' u' fθ fu h')
    s₁ s₂ hs₁.1 hs hs₂.2
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with x hx hx'
  congr 1
  rw [hVθ, hVθ, (uniqueness_lipschitz_auxClamp T' hT'.le s₂).2 hs₂,
    (uniqueness_lipschitz_auxClamp T' hT'.le s₁).2 hs₁]
  have : θ' s₂ x - θ s₂ x - (θ' s₁ x - θ s₁ x) = (θ' s₂ x - θ' s₁ x) - (θ s₂ x - θ s₁ x) := by ring
  rw [this, hx.2, hx'.2, ← intervalIntegral.integral_sub hx'.1 hx.1]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hs] at hτ
  have hc : max 0 (min τ T') = τ :=
    (uniqueness_lipschitz_auxClamp T' hT'.le τ).2 ⟨hs₁.1.trans hτ.1, hτ.2.trans hs₂.2⟩
  rw [hFθ, hc]
  ring

/-- Uniqueness in the Lipschitz class: two pairs with the same initial data and the same forces,
both Lipschitz in space and time and with continuous velocity force, agree on `[0, T']`. -/
theorem uniqueness_lipschitz (κ T' : ℝ) (hT' : 0 < T')
    (θ θ' : ℝ → R2 → ℝ) (u u' : ℝ → R2 → R2) (fθ : ℝ → R2 → ℝ) (fu : ℝ → R2 → R2)
    (hfu : ContinuousOn (fun z : ℝ × R2 ↦ fu z.1 z.2) (Icc 0 T' ×ˢ univ))
    (h : InLipschitzClass κ T' θ u fθ fu) (h' : InLipschitzClass κ T' θ' u' fθ fu)
    (h0 : θ' 0 = θ 0) (h0' : u' 0 = u 0) :
    ∀ t ∈ Icc 0 T', θ' t = θ t ∧ u' t = u t := by
  obtain ⟨hcu, hcθ, -, M, hM⟩ := uniqueness_lipschitz_auxReg κ T' θ u fθ fu h
  obtain ⟨hcu', hcθ', -, M', hM'⟩ := uniqueness_lipschitz_auxReg κ T' θ' u' fθ fu h'
  obtain ⟨Me, hMe⟩ := h.energy
  obtain ⟨Me', hMe'⟩ := h'.energy
  have hT0 : (0 : ℝ) ≤ T' := hT'.le
  have h0T : (0 : ℝ) ∈ Icc 0 T' := ⟨le_rfl, hT0⟩
  have hcI : ∀ τ : ℝ, max 0 (min τ T') ∈ Icc 0 T' :=
    fun τ ↦ (uniqueness_lipschitz_auxClamp T' hT0 τ).1
  have hcid : ∀ τ ∈ Icc 0 T', max 0 (min τ T') = τ := fun τ hτ ↦
    (uniqueness_lipschitz_auxClamp T' hT0 τ).2 hτ
  set Mx : NNReal := max M M'
  set Eb : ℝ := max Me Me'
  have hLu : ∀ τ, LipschitzWith Mx (u (max 0 (min τ T'))) := fun τ ↦
    (hM _ (hcI τ)).2.1.weaken (le_max_left _ _)
  have hLu' : ∀ τ, LipschitzWith Mx (u' (max 0 (min τ T'))) := fun τ ↦
    (hM' _ (hcI τ)).2.1.weaken (le_max_right _ _)
  have hLθ : ∀ τ, LipschitzWith Mx (θ (max 0 (min τ T'))) := fun τ ↦
    (hM _ (hcI τ)).2.2.weaken (le_max_left _ _)
  have hLθ' : ∀ τ, LipschitzWith Mx (θ' (max 0 (min τ T'))) := fun τ ↦
    (hM' _ (hcI τ)).2.2.weaken (le_max_right _ _)
  have h2u : ∀ τ, MemLp (u (max 0 (min τ T'))) 2 volume ∧
      (eLpNorm (u (max 0 (min τ T'))) 2 volume).toReal ≤ Eb := fun τ ↦
    ⟨(hMe _ (hcI τ)).1, (hMe _ (hcI τ)).2.2.1.trans (le_max_left _ _)⟩
  have h2θ : ∀ τ, MemLp (θ (max 0 (min τ T'))) 2 volume ∧
      (eLpNorm (θ (max 0 (min τ T'))) 2 volume).toReal ≤ Eb := fun τ ↦
    ⟨(hMe _ (hcI τ)).2.1, (hMe _ (hcI τ)).2.2.2.trans (le_max_left _ _)⟩
  have h2u' : ∀ τ, MemLp (u' (max 0 (min τ T'))) 2 volume ∧
      (eLpNorm (u' (max 0 (min τ T'))) 2 volume).toReal ≤ Eb := fun τ ↦
    ⟨(hMe' _ (hcI τ)).1, (hMe' _ (hcI τ)).2.2.1.trans (le_max_right _ _)⟩
  have h2θ' : ∀ τ, MemLp (θ' (max 0 (min τ T'))) 2 volume ∧
      (eLpNorm (θ' (max 0 (min τ T'))) 2 volume).toReal ≤ Eb := fun τ ↦
    ⟨(hMe' _ (hcI τ)).2.1, (hMe' _ (hcI τ)).2.2.2.trans (le_max_right _ _)⟩
  have hU := uniqueness_lipschitz_auxClampCont T' hT0 u hcu
  have hU' := uniqueness_lipschitz_auxClampCont T' hT0 u' hcu'
  have hΘ := uniqueness_lipschitz_auxClampCont T' hT0 θ hcθ
  have hΘ' := uniqueness_lipschitz_auxClampCont T' hT0 θ' hcθ'
  obtain ⟨Fu, hFu⟩ : ∃ Fu : ℝ → R2 → R2, ∀ τ x, Fu τ x =
      (∑ i : Fin 2,
        (-((∑ j : Fin 2, (u' (max 0 (min τ T')) x) j * pd j (fun y ↦ (u' (max 0 (min τ T')) y) i) x)
          - (∑ j : Fin 2, (u (max 0 (min τ T')) x) j * pd j (fun y ↦ (u (max 0 (min τ T')) y) i) x)
          - κ * (θ' (max 0 (min τ T')) x - θ (max 0 (min τ T')) x) * (if i = 1 then 1 else 0))) •
        e i) :=
    ⟨fun τ x ↦
        (∑ i : Fin 2,
          (-((∑ j : Fin 2, (u' (max 0 (min τ T')) x) j * pd j (fun y ↦
            (u' (max 0 (min τ T')) y) i) x) -
        (∑ j : Fin 2, (u (max 0 (min τ T')) x) j * pd j (fun y ↦ (u (max 0 (min τ T')) y) i) x) -
        κ * (θ' (max 0 (min τ T')) x - θ (max 0 (min τ T')) x) * (if i = 1 then 1 else 0))) • e i),
        fun _ _ ↦ rfl⟩
  obtain ⟨Fθ, hFθ⟩ : ∃ Fθ : ℝ → R2 → ℝ, ∀ τ x, Fθ τ x =
      (advect (u (max 0 (min τ T'))) (θ (max 0 (min τ T'))) x -
        advect (u' (max 0 (min τ T'))) (θ' (max 0 (min τ T'))) x) :=
    ⟨fun τ x ↦ (advect (u (max 0 (min τ T'))) (θ (max 0 (min τ T'))) x -
        advect (u' (max 0 (min τ T'))) (θ' (max 0 (min τ T'))) x), fun _ _ ↦ rfl⟩
  obtain ⟨Vu, hVu⟩ : ∃ Vu : ℝ → R2 → R2, ∀ s x, Vu s x = u' (max 0 (min s T')) x -
      u (max 0 (min s T')) x :=
    ⟨fun s x ↦ u' (max 0 (min s T')) x - u (max 0 (min s T')) x, fun _ _ ↦ rfl⟩
  obtain ⟨Vθ, hVθ⟩ : ∃ Vθ : ℝ → R2 → ℝ, ∀ s x, Vθ s x = θ' (max 0 (min s T')) x -
      θ (max 0 (min s T')) x :=
    ⟨fun s x ↦ θ' (max 0 (min s T')) x - θ (max 0 (min s T')) x, fun _ _ ↦ rfl⟩
  have hFu_eq : Fu = fun τ x ↦
      (∑ i : Fin 2,
        (-((∑ j : Fin 2, (u' (max 0 (min τ T')) x) j * pd j (fun y ↦ (u' (max 0 (min τ T')) y) i) x)
          - (∑ j : Fin 2, (u (max 0 (min τ T')) x) j * pd j (fun y ↦ (u (max 0 (min τ T')) y) i) x)
          - κ * (θ' (max 0 (min τ T')) x - θ (max 0 (min τ T')) x) * (if i = 1 then 1 else 0))) •
        e i) := funext fun τ ↦ funext fun x ↦ hFu τ x
  have hFθ_eq : Fθ = fun τ x ↦
      (advect (u (max 0 (min τ T'))) (θ (max 0 (min τ T'))) x -
        advect (u' (max 0 (min τ T'))) (θ' (max 0 (min τ T'))) x) :=
    funext fun τ ↦ funext fun x ↦ hFθ τ x
  have hVu_eq : Vu = fun s x ↦ u' (max 0 (min s T')) x - u (max 0 (min s T')) x :=
    funext fun s ↦ funext fun x ↦ hVu s x
  have hVθ_eq : Vθ = fun s x ↦ θ' (max 0 (min s T')) x - θ (max 0 (min s T')) x :=
    funext fun s ↦ funext fun x ↦ hVθ s x
  have hFm : Measurable (Function.uncurry Fu) := by
    rw [hFu_eq]
    exact uniqueness_lipschitz_auxFuMeas κ (fun τ ↦ u (max 0 (min τ T'))) (fun τ ↦
        u' (max 0 (min τ T')))
      (fun τ ↦ θ (max 0 (min τ T'))) (fun τ ↦ θ' (max 0 (min τ T'))) hU hU' hΘ hΘ'
  have hFθm : Measurable (Function.uncurry Fθ) := by
    rw [hFθ_eq]
    exact uniqueness_lipschitz_auxFθMeas (fun τ ↦ u (max 0 (min τ T'))) (fun τ ↦
        u' (max 0 (min τ T')))
      (fun τ ↦ θ (max 0 (min τ T'))) (fun τ ↦ θ' (max 0 (min τ T'))) hU hU' hΘ hΘ'
  have hVum : Measurable (Function.uncurry Vu) := by
    rw [hVu_eq]; exact (hU'.sub hU).measurable
  have hVθm : Measurable (Function.uncurry Vθ) := by
    rw [hVθ_eq]; exact (hΘ'.sub hΘ).measurable
  have hGu : ∀ τ ∈ Icc 0 T', MemLp (Fu τ) 2 volume ∧
      (eLpNorm (Fu τ) 2 volume).toReal ≤ (8 * Mx + 4 * |κ|) * Eb := by
    intro τ _
    have hm : AEStronglyMeasurable (Fu τ) volume := (hFm.of_uncurry_left).aestronglyMeasurable
    have he : Fu τ = fun x ↦
        (∑ i : Fin 2,
          (-((∑ j : Fin 2, (u' (max 0 (min τ T')) x) j * pd j (fun y ↦
            (u' (max 0 (min τ T')) y) i) x) -
        (∑ j : Fin 2, (u (max 0 (min τ T')) x) j * pd j (fun y ↦ (u (max 0 (min τ T')) y) i) x) -
        κ * (θ' (max 0 (min τ T')) x - θ (max 0 (min τ T')) x) * (if i = 1 then 1 else 0))) •
          e i) := funext (hFu τ)
    rw [he] at hm ⊢
    exact uniqueness_lipschitz_auxFuL2 κ Eb _ _ _ _ (hLu τ) (hLu' τ) (h2u τ).1 (h2u' τ).1 (h2θ τ).1
      (h2θ' τ).1 (h2u τ).2 (h2u' τ).2 (h2θ τ).2 (h2θ' τ).2 hm
  have hGθ : ∀ τ ∈ Icc 0 T', MemLp (Fθ τ) 2 volume ∧
      (eLpNorm (Fθ τ) 2 volume).toReal ≤ (4 * Mx) * Eb := by
    intro τ _
    have hm : AEStronglyMeasurable (Fθ τ) volume := (hFθm.of_uncurry_left).aestronglyMeasurable
    have he : Fθ τ = fun x ↦ (advect (u (max 0 (min τ T'))) (θ (max 0 (min τ T'))) x -
        advect (u' (max 0 (min τ T'))) (θ' (max 0 (min τ T'))) x) := funext (hFθ τ)
    rw [he] at hm ⊢
    exact uniqueness_lipschitz_auxFθL2 Eb _ _ _ _ (hLθ τ) (hLθ' τ) (h2u τ).1 (h2u' τ).1 (h2u τ).2
      (h2u' τ).2 hm
  have hBu : ∀ τ ∈ Icc 0 T', MemLp (Vu τ) 2 volume ∧
      (eLpNorm (Vu τ) 2 volume).toReal ≤ Eb + Eb := by
    intro τ _
    rw [show Vu τ = fun x ↦ u' (max 0 (min τ T')) x - u (max 0 (min τ T')) x from funext (hVu τ)]
    exact memLp_two_sub_le _ _ _ _ (h2u' τ).1 (h2u τ).1 (h2u' τ).2 (h2u τ).2
  have hBθ : ∀ τ ∈ Icc 0 T', MemLp (Vθ τ) 2 volume ∧
      (eLpNorm (Vθ τ) 2 volume).toReal ≤ Eb + Eb := by
    intro τ _
    rw [show Vθ τ = fun x ↦ θ' (max 0 (min τ T')) x - θ (max 0 (min τ T')) x from funext (hVθ τ)]
    exact memLp_two_sub_le _ _ _ _ (h2θ' τ).1 (h2θ τ).1 (h2θ' τ).2 (h2θ τ).2
  have hincrU := uniqueness_lipschitz_auxUIncr κ T' hT' θ θ' u u' fθ fu hfu h h' Fu hFu
      _ hFm hGu Vu hVu
  have hincrΘ := uniqueness_lipschitz_auxΘIncr κ T' hT' θ θ' u u' fθ fu h h' Fθ hFθ Vθ hVθ
  have hEb0 : 0 ≤ Eb := le_trans (le_trans ENNReal.toReal_nonneg (hMe 0 h0T).2.2.1)
      (le_max_left _ _)
  obtain ⟨hIu, hEu⟩ := uniqueness_lipschitz_auxIncr Vu Fu T' (Eb + Eb) ((8 * Mx + 4 * |κ|) * Eb)
    (by positivity) hVum hFm hBu hGu hincrU
  obtain ⟨hIθ, hEθ⟩ := uniqueness_lipschitz_auxIncr Vθ Fθ T' (Eb + Eb) ((4 * Mx) * Eb)
    (by positivity) hVθm hFθm hBθ hGθ hincrΘ
  have hineq : ∀ τ ∈ Icc 0 T', 2 * (∫ x, inner ℝ (Fu τ x) (Vu τ x)) +
      2 * (∫ x, inner ℝ (Fθ τ x) (Vθ τ x)) ≤
      (8 * (Mx : ℝ) + |κ|) * ((∫ x, ‖Vu τ x‖ ^ 2) + ∫ x, ‖Vθ τ x‖ ^ 2) := by
    intro τ hτ
    have l1 := hLu τ; have l2 := hLu' τ; have l3 := hLθ τ; have l4 := hLθ' τ
    rw [hcid τ hτ] at l1 l2 l3 l4
    have hE5 := uniqueness_lipschitz_auxEnergy κ Mx (u τ) (u' τ) (θ τ) (θ' τ) l1 l2 l3
        l4 (hMe τ hτ).1
      (hMe' τ hτ).1 (hMe τ hτ).2.1 (hMe' τ hτ).2.1 (h'.divFree τ hτ)
    have eFu : ∀ x, inner ℝ (Fu τ x) (Vu τ x) =
        ∑ i : Fin 2,
          (-((∑ j : Fin 2, (u' τ x) j * pd j (fun y ↦ (u' τ y) i) x) -
            (∑ j : Fin 2, (u τ x) j * pd j (fun y ↦ (u τ y) i) x) - κ * (θ' τ x - θ τ x) *
            (if i = 1 then 1 else 0))) * ((u' τ x) i - (u τ x) i) := by
      intro x
      rw [← uniqueness_lipschitz_auxSumInner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hFu, hVu, hcid τ hτ, uniqueness_lipschitz_auxFuComp, PiLp.sub_apply]
    have eVu : ∀ x, ‖Vu τ x‖ ^ 2 = ∑ i : Fin 2, ((u' τ x) i - (u τ x) i) ^ 2 := by
      intro x
      rw [hVu, hcid τ hτ, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have eFθ : ∀ x, inner ℝ (Fθ τ x) (Vθ τ x) =
        (advect (u τ) (θ τ) x - advect (u' τ) (θ' τ) x) * (θ' τ x - θ τ x) := by
      intro x
      rw [hFθ, hVθ, hcid τ hτ]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have eVθ : ∀ x, ‖Vθ τ x‖ ^ 2 = (θ' τ x - θ τ x) ^ 2 := by
      intro x
      rw [hVθ, hcid τ hτ, Real.norm_eq_abs, sq_abs]
    simp_rw [eFu, eVu, eFθ, eVθ]
    exact hE5
  have hyu : ∀ s ∈ Icc 0 T', 0 ≤ ∫ x, ‖Vu s x‖ ^ 2 :=
    fun _ _ ↦ integral_nonneg fun _ ↦ by positivity
  have hyθ : ∀ s ∈ Icc 0 T', 0 ≤ ∫ x, ‖Vθ s x‖ ^ 2 :=
    fun _ _ ↦ integral_nonneg fun _ ↦ by positivity
  have hVu0 : (∫ x, ‖Vu 0 x‖ ^ 2) = 0 := by
    have : ∀ x, Vu 0 x = 0 := fun x ↦ by rw [hVu, hcid 0 h0T, h0', sub_self]
    simp [this]
  have hVθ0 : (∫ x, ‖Vθ 0 x‖ ^ 2) = 0 := by
    have : ∀ x, Vθ 0 x = 0 := fun x ↦ by rw [hVθ, hcid 0 h0T, h0, sub_self]
    simp [this]
  have hconc := uniqueness_lipschitz_auxConclude T' (8 * (Mx : ℝ) + |κ|)
    (fun s ↦ ∫ x, ‖Vu s x‖ ^ 2) (fun s ↦ ∫ x, ‖Vθ s x‖ ^ 2)
    (fun τ ↦ ∫ x, inner ℝ (Fu τ x) (Vu τ x)) (fun τ ↦ ∫ x, inner ℝ (Fθ τ x) (Vθ τ x))
    hyu hyθ hIu hIθ hEu hEθ hVu0 hVθ0 hineq
  intro t ht
  obtain ⟨hzu, hzθ⟩ := hconc t ht
  have key_u : (fun x ↦ u' t x - u t x) = fun _ ↦ (0 : R2) := by
    have hm : MemLp (fun x ↦ u' t x - u t x) 2 volume := (hMe' t ht).1.sub (hMe t ht).1
    have hint : Integrable (fun x ↦ ‖u' t x - u t x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
    have hz : (∫ x, ‖u' t x - u t x‖ ^ 2) = 0 := by
      rw [← hzu]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      beta_reduce
      rw [hVu, hcid t ht]
    have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg ‖u' t x - u t x‖) hint).1 hz
    have hae' : (fun x ↦ u' t x - u t x) =ᵐ[volume] fun _ ↦ (0 : R2) := by
      filter_upwards [hae] with x hx
      simpa using hx
    exact (Continuous.ae_eq_iff_eq (μ := volume)
      ((hM' t ht).2.1.continuous.sub (hM t ht).2.1.continuous) continuous_const).1 hae'
  have key_θ : (fun x ↦ θ' t x - θ t x) = fun _ ↦ (0 : ℝ) := by
    have hm : MemLp (fun x ↦ θ' t x - θ t x) 2 volume := (hMe' t ht).2.1.sub (hMe t ht).2.1
    have hint : Integrable (fun x ↦ ‖θ' t x - θ t x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
    have hz : (∫ x, ‖θ' t x - θ t x‖ ^ 2) = 0 := by
      rw [← hzθ]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      beta_reduce
      rw [hVθ, hcid t ht]
    have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg ‖θ' t x - θ t x‖) hint).1 hz
    have hae' : (fun x ↦ θ' t x - θ t x) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae] with x hx
      simpa using hx
    exact (Continuous.ae_eq_iff_eq (μ := volume)
      ((hM' t ht).2.2.continuous.sub (hM t ht).2.2.continuous) continuous_const).1 hae'
  constructor
  · funext x
    have := congr_fun key_θ x
    exact sub_eq_zero.1 this
  · funext x
    have := congr_fun key_u x
    exact sub_eq_zero.1 this

/-- Uniqueness with smooth forces: if the components of the velocity force `fu` are smooth forces
on `[0, T)` and `(θ, u)` lies in the Lipschitz class up to every `T' ∈ (0, T)`, then every pair in
the Lipschitz class up to such a `T'` with the same forces and initial data agrees with `(θ, u)` on
`[0, T']`. -/
theorem uniqueness_lipschitz_of_smoothForce {κ T : ℝ}
    {θ fθ : ℝ → R2 → ℝ} {u fu : ℝ → R2 → R2}
    (hfu : ∀ i : Fin 2, SmoothForce T (fun z : ℝ × R2 ↦ fu z.1 z.2 i))
    (h : ∀ T' < T, 0 < T' → InLipschitzClass κ T' θ u fθ fu) :
    ∀ T' < T, 0 < T' → ∀ θ' u', InLipschitzClass κ T' θ' u' fθ fu →
      θ' 0 = θ 0 → u' 0 = u 0 → ∀ t ∈ Icc 0 T', θ' t = θ t ∧ u' t = u t := by
  intro T' hT' hT'0 θ' u' h' h0 h0'
  have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ fu z.1 z.2) (Ico 0 T ×ˢ univ) :=
    contDiffOn_euclidean.mpr fun i ↦ (hfu i).smooth
  exact uniqueness_lipschitz κ T' hT'0 θ θ' u u' fθ fu
    (hsm.continuousOn.mono (prod_mono (Icc_subset_Ico_right hT') subset_rfl)) (h T' hT' hT'0) h'
    h0 h0'

end SolutionConstruction
end BoussinesqBlowup
