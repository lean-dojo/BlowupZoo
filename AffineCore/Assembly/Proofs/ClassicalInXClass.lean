/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Uniqueness.ClassicalWeak
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

public import AffineCore.Assembly.Statement.Uniqueness
import AffineCore.Assembly.Proofs.LipschitzFieldFacts
import PDE.Analysis.Calculus.Support.Parametric
import AffineCore.Assembly.Construction.AssembledFields
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The solution of Theorem 1 lies in the class `InXClass`

A classical solution with buoyancy constant `1` and smooth forces, in the Lipschitz class below `T`,
whose temperature, vorticity and forces vanish outside a fixed ball and whose velocity is the
Biot–Savart velocity of its vorticity, is in `InXClass` on every `[0, τ]` with `τ < T` and solves
`SolvesX` with its own data (`ClassicalInXClassStatement.proof`). The pressure distribution is
integration against `p` (`presOf`), and the weak equations follow by integrating the classical ones
against test functions.
-/

public section

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace AffineCore

open BoussinesqBlowup

namespace Assembly

namespace ClassicalInXClassStatement

/-- The time direction `(1, 0)` of space-time. -/
private def vT : ℝ × R2 := ((1 : ℝ), (0 : R2))

/-- The space direction `(0, e_j)` of space-time. -/
private def vX (j : Fin 2) : ℝ × R2 := ((0 : ℝ), e j)

/-- Where `G` is differentiable at `(t, x)`, the time slice `s ↦ G (s, x)` has derivative
`DG (t, x)` in the time direction. -/
private theorem hasDerivAt_tslice {G : ℝ × R2 → ℝ} {t : ℝ} {x : R2}
    (h : DifferentiableAt ℝ G (t, x)) :
    HasDerivAt (fun s ↦ G (s, x)) (fderiv ℝ G (t, x) vT) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ((s, x) : ℝ × R2)) vT t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact h.hasFDerivAt.comp_hasDerivAt t h1

/-- Where `G` is differentiable at `(t, x)`, the spatial partial derivative of the slice is
`DG (t, x)` in direction `(0, e_j)`. -/
private theorem pd_xslice {G : ℝ × R2 → ℝ} {t : ℝ} {x : R2}
    (h : DifferentiableAt ℝ G (t, x)) (j : Fin 2) :
    pd j (fun y ↦ G (t, y)) x = fderiv ℝ G (t, x) (vX j) := by
  have h1 : HasFDerivAt (fun y : R2 ↦ ((t, y) : ℝ × R2)) (ContinuousLinearMap.inr ℝ ℝ R2) x :=
    hasFDerivAt_prodMk_right t x
  have h2 : HasFDerivAt (fun y : R2 ↦ G (t, y))
      ((fderiv ℝ G (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ R2)) x :=
    h.hasFDerivAt.comp x h1
  rw [pd, h2.fderiv]
  simp [vX]

/-- A directional derivative of `φ` is supported in the support of `φ`. -/
private theorem tsupport_fderiv_apply_subset (φ : ℝ × R2 → ℝ) (v : ℝ × R2) :
    tsupport (fun z ↦ fderiv ℝ φ z v) ⊆ tsupport φ := by
  refine (tsupport_comp_subset (g := fun L : (ℝ × R2) →L[ℝ] ℝ ↦ L v) (by simp) _).trans ?_
  exact tsupport_fderiv_subset ℝ

/-- Integration by parts in time: for `A` of class `C^1` on `U` and `φ` of class `C^1` supported in
`U`, `∫ (∂_t A φ + A ∂_t φ) = 0`. -/
private theorem integral_tderiv_mul_eq_zero {U : Set (ℝ × R2)} (hU : IsOpen U)
    {A φ : ℝ × R2 → ℝ}
    (hA : ContDiffOn ℝ 1 A U) (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ U) :
    ∫ z, (fderiv ℝ A z vT * φ z + A z * fderiv ℝ φ z vT) = 0 := by
  set F : ℝ × R2 → ℝ := fun z ↦ fderiv ℝ A z vT * φ z +
      A z * fderiv ℝ φ z vT with hF
  have hφ' : Continuous fun z ↦ fderiv ℝ φ z vT :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hFc : Continuous F := by
    refine (SolutionConstruction.uniq_classical_cmul hU _ _ ?_ hφ.continuous hsub).add
      (SolutionConstruction.uniq_classical_cmul hU _ _ hA.continuousOn hφ'
        ((tsupport_fderiv_apply_subset φ vT).trans hsub))
    exact ((hA.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
  have hFsupp : ∀ z ∉ tsupport φ, F z = 0 := fun z hz ↦ by
    have h1 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    have h2 : fderiv ℝ φ z vT = 0 := by rw [fderiv_of_notMem_tsupport ℝ hz]; rfl
    simp [hF, h1, h2]
  have hFcs : HasCompactSupport F := HasCompactSupport.intro hcφ hFsupp
  have hFi : Integrable F (volume : Measure (ℝ × R2)) := hFc.integrable_of_hasCompactSupport hFcs
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, ∀ z ∈ tsupport φ, z.1 ∈ Icc a b := by
    have hK : IsCompact (Prod.fst '' tsupport φ) := hcφ.image continuous_fst
    obtain ⟨b, hb⟩ := hK.isBounded.bddAbove
    obtain ⟨a, ha⟩ := hK.isBounded.bddBelow
    exact ⟨a, b, fun z hz ↦ ⟨ha ⟨z, hz, rfl⟩, hb ⟨z, hz, rfl⟩⟩⟩
  have hslice : ∀ x : R2, ∫ t, F (t, x) = 0 := by
    intro x
    have hzero : ∀ t, (t, x) ∉ tsupport φ → A (t, x) * φ (t, x) = 0 := fun t ht ↦ by
      rw [image_eq_zero_of_notMem_tsupport ht, mul_zero]
    have hderiv : ∀ t, HasDerivAt (fun s ↦ A (s, x) * φ (s, x)) (F (t, x)) t := by
      intro t
      by_cases ht : (t, x) ∈ U
      · have hAd : DifferentiableAt ℝ A (t, x) := (hA.differentiableOn one_ne_zero).differentiableAt
            (hU.mem_nhds ht)
        have hφd : DifferentiableAt ℝ φ (t, x) := (hφ.differentiable one_ne_zero).differentiableAt
        have := (hasDerivAt_tslice hAd).mul (hasDerivAt_tslice hφd)
        simp only [hF]
        exact this
      · have ht' : (t, x) ∉ tsupport φ := fun h ↦ ht (hsub h)
        rw [hFsupp _ ht']
        refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
        have hev : ∀ᶠ s in 𝓝 t, (s, x) ∉ tsupport φ := by
          have ho : IsOpen {s : ℝ | (s, x) ∈ (tsupport φ)ᶜ} :=
            (isClosed_tsupport φ).isOpen_compl.preimage (Continuous.prodMk_left x)
          exact ho.mem_nhds ht'
        filter_upwards [hev] with s hs
        exact hzero s hs
    have hFx : Continuous fun t ↦ F (t, x) := hFc.comp (Continuous.prodMk_left x)
    have hFxs : HasCompactSupport fun t ↦ F (t, x) :=
      HasCompactSupport.intro isCompact_Icc fun t ht ↦ hFsupp _ fun h ↦ ht (hab _ h)
    have hbot : Tendsto (fun s ↦ A (s, x) * φ (s, x)) atBot (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot a] with s hs
      exact (hzero s fun h ↦ (not_le.2 hs) (hab _ h).1).symm
    have htop : Tendsto (fun s ↦ A (s, x) * φ (s, x)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop b] with s hs
      exact (hzero s fun h ↦ (not_le.2 hs) (hab _ h).2).symm
    have := integral_of_hasDerivAt_of_tendsto hderiv
        (hFx.integrable_of_hasCompactSupport hFxs) hbot htop
    simpa using this
  rw [Measure.volume_eq_prod, integral_prod_symm F hFi]
  simp [hslice]

/-- A directional derivative of a compactly supported function is compactly supported. -/
private theorem hasCompactSupport_fderiv_apply {φ : ℝ × R2 → ℝ}
    (hcφ : HasCompactSupport φ) (v : ℝ × R2) :
    HasCompactSupport fun z ↦ fderiv ℝ φ z v :=
  HasCompactSupport.intro' hcφ (isClosed_tsupport φ) fun z hz ↦ by
    rw [fderiv_of_notMem_tsupport ℝ hz]; rfl

/-- Integration by parts in space on a time slab: `∫ ∂_j P φ = -∫ P ∂_j φ` for `P` of class `C^1`
and a smooth compactly supported test function inside the slab. -/
private theorem integral_xderiv_mul_eq {I : Set ℝ} (hI : IsOpen I)
    {P φ : ℝ × R2 → ℝ}
    (hP : ContDiffOn ℝ 1 P (I ×ˢ univ)) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ I ×ˢ univ) (j : Fin 2) :
    ∫ z, fderiv ℝ P z (vX j) * φ z = -∫ z,
      P z * fderiv ℝ φ z (vX j) := by
  have hU : IsOpen (I ×ˢ (univ : Set R2)) := hI.prod isOpen_univ
  have hφ' : Continuous fun z ↦ fderiv ℝ φ z (vX j) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi1 : Integrable (fun z ↦ fderiv ℝ P z (vX j) * φ z)
      (volume : Measure (ℝ × R2)) :=
    SolutionConstruction.uniq_classical_integrable hU _ _
      ((hP.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
      hφ.continuous hcφ hsub
  have hi2 : Integrable (fun z ↦ P z * fderiv ℝ φ z (vX j))
      (volume : Measure (ℝ × R2)) :=
    SolutionConstruction.uniq_classical_integrable hU _ _ hP.continuousOn hφ'
      (hasCompactSupport_fderiv_apply hcφ _)
      ((tsupport_fderiv_apply_subset φ _).trans hsub)
  have hslice : ∀ t, ∫ x, fderiv ℝ P (t, x) (vX j) * φ (t, x) = -∫ x,
      P (t, x) * fderiv ℝ φ (t, x) (vX j) := by
    intro t
    by_cases ht : t ∈ I
    · have hPd : ∀ x, DifferentiableAt ℝ P (t, x) := fun x ↦
        (hP.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds ⟨ht, mem_univ _⟩)
      have hφd : ∀ x, DifferentiableAt ℝ φ (t, x) :=
        fun x ↦ (hφ.differentiable (by simp)).differentiableAt
      have hPs : ContDiff ℝ 1 fun y : R2 ↦ P (t, y) := by
        rw [contDiff_iff_contDiffAt]
        intro x
        exact (hP.contDiffAt (hU.mem_nhds ⟨ht, mem_univ _⟩)).comp x
            (contDiffAt_const.prodMk contDiffAt_id)
      have hφs : ContDiff ℝ ∞ fun y : R2 ↦ φ (t, y) := hφ.comp (contDiff_const.prodMk contDiff_id)
      have key := Assembly.LipschitzFieldFactsStatement.clause_i_ibp (fun y ↦ P (t, y))
          hPs.locallyLipschitz
          (fun y ↦ φ (t, y)) hφs
        (HasCompactSupport.slice_snd hcφ t) j
      have e1 : (fun x ↦ fderiv ℝ P (t, x) (vX j) * φ (t, x)) = fun x ↦
          pd j (fun y ↦ P (t, y)) x * φ (t, x) := by
        funext x; rw [pd_xslice (hPd x)]
      have e2 : (fun x ↦ P (t, x) * fderiv ℝ φ (t, x) (vX j)) = fun x ↦
          P (t, x) * pd j (fun y ↦ φ (t, y)) x := by
        funext x; rw [pd_xslice (hφd x)]
      rw [e1, e2, key, neg_neg]
    · have hz : ∀ x : R2, (t, x) ∉ tsupport φ := fun x h ↦ ht (hsub h).1
      have e1 : (fun x ↦ fderiv ℝ P (t, x) (vX j) * φ (t, x)) = fun _ ↦ 0 := by
        funext x; rw [image_eq_zero_of_notMem_tsupport (hz x), mul_zero]
      have e2 : (fun x ↦ P (t, x) * fderiv ℝ φ (t, x) (vX j)) = fun _ ↦ 0 := by
        funext x; rw [fderiv_of_notMem_tsupport ℝ (hz x)]; simp
      rw [e1, e2]; simp
  rw [Measure.volume_eq_prod, integral_prod _ hi1, integral_prod _ hi2, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall hslice)

open scoped Distributions in
/-- The pressure distribution on the open slab given by integration against `p`. -/
private def presOf (τ : ℝ) (p : ℝ → R2 → ℝ) : Distribution (slabOpen τ) ℝ ⊤ :=
  ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℝ
    {S : Set (TestFunction (slabOpen τ) ℝ ⊤) | IsCompact S}
    (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ) (volume : Measure (ℝ × R2))
      (fun z : ℝ × R2 ↦ p z.1 z.2))

/-- For locally integrable `p`, the distribution `theorem1_xClass_presOf τ p` evaluates a test
function `g` to `∫ p g`. -/
private theorem presOf_apply {τ : ℝ} {p : ℝ → R2 → ℝ}
    (hp : LocallyIntegrableOn (fun z : ℝ × R2 ↦ p z.1 z.2) (slabOpen τ : Set (ℝ × R2)) volume)
    (g : TestFunction (slabOpen τ) ℝ ⊤) : presOf τ p g = ∫ z : ℝ × R2,
      p z.1 z.2 * g z := by
  rw [presOf, ContinuousLinearMap.toUniformConvergenceCLM_apply,
    TestFunction.integralAgainstBilinCLM_eq_integral hp]
  simp [mul_comm]

/-- The order `1` is at most `∞` in `WithTop ℕ∞`. -/
private theorem one_le_infty : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast le_top

/-- A classical solution on `[0, T)` satisfies the weak momentum equation `InXClassX2With` on
`[0, τ]` with the pressure distribution of `p`, for `τ ≤ T`. -/
private theorem x2With (T τ : ℝ) (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2)
    (hCB : ClassicalBoussinesq 1 T θ p u fu fθ) (hτT : τ ≤ T) :
    InXClassX2With τ θ u fu (presOf τ p) := by
  intro Φ hΦ hcΦ hsupp dΦ hdΦ
  set U : Set (ℝ × R2) := Ioo 0 T ×ˢ univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hUT : U ⊆ Ico 0 T ×ˢ univ := prod_mono Ioo_subset_Ico_self subset_rfl
  have hsubU : tsupport Φ ⊆ U := hsupp.trans (prod_mono (Ioo_subset_Ioo_right hτT) subset_rfl)
  set Φc : Fin 2 → ℝ × R2 → ℝ := fun i z ↦ (Φ z) i with hΦc
  have hΦci : ∀ i, ContDiff ℝ ∞ (Φc i) :=
    fun i ↦ (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp hΦ
  have hcΦci : ∀ i, HasCompactSupport (Φc i) := fun i ↦
    hcΦ.comp_left (g := fun v : R2 ↦ v i) rfl
  have htsΦci : ∀ i, tsupport (Φc i) ⊆ U := fun i ↦
    (tsupport_comp_subset (g := fun v : R2 ↦ v i) rfl Φ).trans hsubU
  have hΦcd : ∀ i z, DifferentiableAt ℝ (Φc i) z :=
    fun i z ↦ ((hΦci i).differentiable (by simp)).differentiableAt
  set Uc : Fin 2 → ℝ × R2 → ℝ := fun i z ↦ (u z.1 z.2) i with hUc
  set P : ℝ × R2 → ℝ := fun z ↦ p z.1 z.2
  have hUci : ∀ i, ContDiffOn ℝ 1 (Uc i) U := fun i ↦
    ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hCB.smoothu.of_le one_le_infty)).mono hUT
  have hP : ContDiffOn ℝ 1 P U := (hCB.smoothp.of_le one_le_infty).mono hUT
  have hUcd : ∀ i, ∀ z ∈ U, DifferentiableAt ℝ (Uc i) z := fun i z hz ↦
    ((hUci i).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hPd : ∀ z ∈ U, DifferentiableAt ℝ P z := fun z hz ↦
    (hP.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  set F : Fin 2 → ℝ × R2 → ℝ :=
    fun i z ↦ fderiv ℝ (Uc i) z vT * Φc i z +
        Uc i z * fderiv ℝ (Φc i) z vT with hF
  set G : Fin 2 → ℝ × R2 → ℝ := fun i z ↦ fderiv ℝ P z (vX i) * Φc i z with hG
  set H : Fin 2 → ℝ × R2 → ℝ := fun i z ↦ P z * fderiv ℝ (Φc i) z (vX i) with hH
  have hFint : ∀ i, Integrable (F i) (volume : Measure (ℝ × R2)) := fun i ↦
    (SolutionConstruction.uniq_classical_integrable hU _ _
      (((hUci i).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
      (hΦci i).continuous (hcΦci i) (htsΦci i)).add
    (SolutionConstruction.uniq_classical_integrable hU _ _ (hUci i).continuousOn
      ((hΦci i).continuous_fderiv (by simp) |>.clm_apply continuous_const)
      (hasCompactSupport_fderiv_apply (hcΦci i) vT)
        ((tsupport_fderiv_apply_subset _ _).trans (htsΦci i)))
  have hGint : ∀ i, Integrable (G i) (volume : Measure (ℝ × R2)) := fun i ↦
    SolutionConstruction.uniq_classical_integrable hU _ _
      ((hP.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
      (hΦci i).continuous (hcΦci i) (htsΦci i)
  have hHint : ∀ i, Integrable (H i) (volume : Measure (ℝ × R2)) := fun i ↦
    SolutionConstruction.uniq_classical_integrable hU _ _ hP.continuousOn
      ((hΦci i).continuous_fderiv (by simp) |>.clm_apply continuous_const)
      (hasCompactSupport_fderiv_apply (hcΦci i) _)
        ((tsupport_fderiv_apply_subset _ _).trans (htsΦci i))
  have hF0 : ∀ i, ∫ z, F i z = 0 := fun i ↦
    integral_tderiv_mul_eq_zero hU (hUci i)
      ((hΦci i).of_le one_le_infty) (hcΦci i) (htsΦci i)
  have hGH : ∀ i, ∫ z, G i z = -∫ z, H i z := fun i ↦
    integral_xderiv_mul_eq isOpen_Ioo hP (hΦci i) (hcΦci i) (htsΦci i) i
  have hpoint : ∀ z : ℝ × R2,
      (∑ i : Fin 2, ( -((u z.1 z.2) i * deriv (fun s ↦ (Φ (s, z.2)) i) z.1)
        + (advect (u z.1) (fun y ↦ (u z.1 y) i) z.2 -
          θ z.1 z.2 * (if i = 1 then 1 else 0) - (fu z.1 z.2) i)
          * (Φ z) i ))
        = -(F 0 z + F 1 z) - (G 0 z + G 1 z) := by
    intro z
    have hder : ∀ i, deriv (fun s ↦ (Φ (s, z.2)) i) z.1 =
        fderiv ℝ (Φc i) z vT := fun i ↦
      (hasDerivAt_tslice (hΦcd i z)).deriv
    have hmom : ∀ i, (advect (u z.1) (fun y ↦ (u z.1 y) i) z.2 -
        θ z.1 z.2 * (if i = 1 then 1 else 0)
        - (fu z.1 z.2) i) * (Φ z) i = (-fderiv ℝ (Uc i) z vT -
          fderiv ℝ P z (vX i)) * Φc i z := by
      intro i
      by_cases hz : z ∈ tsupport Φ
      · have hzU : z ∈ U := hsubU hz
        have ht0 : 0 < z.1 := hzU.1.1
        have ht : z.1 ∈ Ico 0 T := ⟨ht0.le, hzU.1.2⟩
        have heq := hCB.equ z.1 ht z.2 i
        have hpdt : pdt (fun s y ↦ (u s y) i) z.1 z.2 = fderiv ℝ (Uc i) z vT := by
          rw [pdt, derivWithin_of_mem_nhds (Ici_mem_nhds ht0)]
          exact (hasDerivAt_tslice (hUcd i z hzU)).deriv
        have hpd : pd i (p z.1) z.2 = fderiv ℝ P z (vX i) :=
          pd_xslice (G := P) (hPd z hzU) i
        rw [hpdt, hpd] at heq
        have : advect (u z.1) (fun y ↦ (u z.1 y) i) z.2 -
            θ z.1 z.2 * (if i = 1 then 1 else 0) - (fu z.1 z.2) i
            = -fderiv ℝ (Uc i) z vT - fderiv ℝ P z (vX i) := by
              linarith
        rw [this]
      · have h0 : (Φ z) i = 0 := by rw [image_eq_zero_of_notMem_tsupport hz]; rfl
        have h0' : Φc i z = 0 := h0
        rw [h0, h0', mul_zero, mul_zero]
    simp only [Fin.sum_univ_two, hder, hmom]
    simp only [hF, hG, hΦc, hUc]
    ring
  have hpres : presOf τ p dΦ = ∫ z : ℝ × R2, P z * dΦ z := by
    refine presOf_apply ?_ dΦ
    refine (hCB.smoothp.continuousOn.mono ?_).locallyIntegrableOn ?_
    · change (Ioo 0 τ ×ˢ (univ : Set R2)) ⊆ Ico 0 T ×ˢ univ
      exact prod_mono ((Ioo_subset_Ioo_right hτT).trans Ioo_subset_Ico_self) subset_rfl
    · change MeasurableSet (Ioo 0 τ ×ˢ (univ : Set R2))
      exact measurableSet_Ioo.prod MeasurableSet.univ
  have hdiv : ∀ z : ℝ × R2, P z * dΦ z = H 0 z + H 1 z := by
    intro z
    rw [hdΦ z, div2, pd_xslice (G := Φc 0) (hΦcd 0 z),
        pd_xslice (G := Φc 1) (hΦcd 1 z)]
    simp only [hH]
    ring
  have h1 : Integrable (fun a ↦ -(F 0 a + F 1 a)) (volume : Measure (ℝ × R2)) :=
    ((hFint 0).add (hFint 1)).neg
  have h2 : Integrable (fun a ↦ G 0 a + G 1 a) (volume : Measure (ℝ × R2)) :=
    (hGint 0).add (hGint 1)
  rw [integral_congr_ae (ae_of_all _ hpoint), hpres, integral_congr_ae (ae_of_all _ hdiv),
    integral_sub h1 h2, integral_neg, integral_add (hFint 0) (hFint 1),
      integral_add (hGint 0) (hGint 1),
    integral_add (hHint 0) (hHint 1), hF0 0, hF0 1, hGH 0, hGH 1]
  ring

/-- The Lipschitz class gives the weak temperature equation `InXClassX1`. -/
private theorem x1OfLipschitzClass (τ : ℝ) (θ fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2)
    (hL : InLipschitzClass 1 τ θ u fθ fu) : InXClassX1 τ θ u fθ :=
  hL.solvesθAE

/-- A family continuous on `[0, T) × ℝ²` and vanishing outside radius `R` converges to its initial
value in `L²` as `t → 0⁺`. -/
private theorem x3OfSupport {E : Type*} [NormedAddCommGroup E] (T τ R : ℝ)
    (g : ℝ → R2 → E)
    (hτ : 0 < τ) (hτT : τ < T)
    (hsm : ContinuousOn (fun z : ℝ × R2 ↦ g z.1 z.2) (Ico 0 T ×ˢ univ))
    (hR : ∀ t ∈ Ico 0 T, ∀ x : R2, R < ‖x‖ → g t x = 0) :
    Tendsto (fun t : ℝ ↦ eLpNorm (g t - g 0) 2 (volume : Measure R2)) (𝓝[>] 0) (𝓝 0) := by
  have hK : IsCompact (Icc 0 τ ×ˢ Metric.closedBall (0 : R2) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKsub : Icc 0 τ ×ˢ Metric.closedBall (0 : R2) R ⊆ Ico 0 T ×ˢ (univ : Set R2) :=
    prod_mono (Icc_subset_Ico_right hτT) (subset_univ _)
  have huc : UniformContinuousOn (fun z : ℝ × R2 ↦ g z.1 z.2)
      (Icc 0 τ ×ˢ Metric.closedBall (0 : R2) R) :=
    hK.uniformContinuousOn_of_continuous (hsm.mono hKsub)
  have hzero : ∀ t ∈ Icc 0 τ, ∀ x, x ∉ Metric.closedBall (0 : R2) R → g t x = 0 := by
    intro t ht x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hR t ⟨ht.1, ht.2.trans_lt hτT⟩ x hx
  have h0τ : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.le⟩
  have hμ : volume (Metric.closedBall (0 : R2) R) ≠ ⊤ :=
    (isCompact_closedBall (0 : R2) R).measure_lt_top.ne
  set C : ENNReal := volume (Metric.closedBall (0 : R2) R) ^ (2 : ENNReal).toReal⁻¹
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hμ
  have hbound : ∀ (η : ℝ) (t : ℝ), t ∈ Icc 0 τ →
      (∀ x ∈ Metric.closedBall (0 : R2) R, ‖g t x - g 0 x‖ ≤ η) →
      eLpNorm (g t - g 0) 2 (volume : Measure R2) ≤ C * ENNReal.ofReal η := by
    intro η t ht hη
    have hsupp : Function.support (g t - g 0) ⊆ Metric.closedBall (0 : R2) R := by
      intro x hx
      by_contra hxB
      exact hx (by simp [hzero t ht x hxB, hzero 0 h0τ x hxB])
    have hc : ∀ s ∈ Icc 0 τ, Continuous (g s) := fun s hs ↦
      hsm.comp_continuous (Continuous.prodMk_right s) fun x ↦
        ⟨⟨hs.1, hs.2.trans_lt hτT⟩, mem_univ x⟩
    have hgm : AEStronglyMeasurable (g t - g 0) (volume : Measure R2) :=
      ((hc t ht).sub (hc 0 h0τ)).aestronglyMeasurable
    rw [← eLpNorm_restrict_eq_of_support_subset hgm hsupp]
    have h := eLpNorm_le_of_ae_bound (μ := volume.restrict (Metric.closedBall (0 : R2) R))
      (p := 2) (f := g t - g 0) (C := η) hgm.restrict
      ((ae_restrict_mem measurableSet_closedBall).mono fun x hx ↦ by cas)
    rwa [Measure.restrict_apply_univ] at h
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη0, hηε⟩ : ∃ η : ℝ, 0 < η ∧ C * ENNReal.ofReal η ≤ ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, h ▸ le_top⟩
    · refine ⟨ε.toReal / (C.toReal + 1), div_pos (ENNReal.toReal_pos hε.ne' h) (by positivity), ?_⟩
      calc C * ENNReal.ofReal (ε.toReal / (C.toReal + 1))
          = ENNReal.ofReal C.toReal * ENNReal.ofReal (ε.toReal / (C.toReal + 1)) := by cas
        _ = ENNReal.ofReal (C.toReal * (ε.toReal / (C.toReal + 1))) :=
            (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
        _ ≤ ENNReal.ofReal ε.toReal := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : C.toReal / (C.toReal + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
            calc C.toReal * (ε.toReal / (C.toReal + 1))
                = ε.toReal * (C.toReal / (C.toReal + 1)) := by ring
              _ ≤ ε.toReal * 1 := by gcongr
              _ = ε.toReal := mul_one _
        _ = ε := ENNReal.ofReal_toReal h
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc η hη0
  filter_upwards [Ioo_mem_nhdsGT (lt_min hτ hδ0)] with t ht
  have htI : t ∈ Icc 0 τ := ⟨ht.1.le, (ht.2.trans_le (min_le_left _ _)).le⟩
  refine (hbound η t htI fun x hx ↦ ?_).trans hηε
  have hd : dist ((t, x) : ℝ × R2) ((0 : ℝ), x) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact max_lt (ht.2.trans_le (min_le_right _ _)) hδ0
  have h := hδ (t, x) ⟨htI, hx⟩ (0, x) ⟨h0τ, hx⟩ hd
  rw [dist_eq_norm] at h
  exact h.le

/-- The temperature converges to its initial value in `L²`. -/
private theorem x3Theta (T τ R : ℝ) (θ : ℝ → R2 → ℝ) (hτ : 0 < τ) (hτT : τ < T)
    (hsm : ContinuousOn (fun z : ℝ × R2 ↦ θ z.1 z.2) (Ico 0 T ×ˢ univ))
    (hR : ∀ t ∈ Ico 0 T, ∀ x : R2, R < ‖x‖ → θ t x = 0) :
    Tendsto (fun t : ℝ ↦ eLpNorm (θ t - θ 0) 2 (volume : Measure R2)) (𝓝[>] 0) (𝓝 0) :=
  x3OfSupport T τ R θ hτ hτT hsm hR

/-- The velocity converges to its initial value in `L²`. -/
private theorem x3Vel (T τ R : ℝ) (u : ℝ → R2 → R2) (hτ : 0 < τ) (hτT : τ < T)
    (hsm : ContinuousOn (fun z : ℝ × R2 ↦ u z.1 z.2) (Ico 0 T ×ˢ univ))
    (hR : ∀ t ∈ Ico 0 T, ∀ x : R2, R < ‖x‖ → u t x = 0) :
    Tendsto (fun t : ℝ ↦ eLpNorm (u t - u 0) 2 (volume : Measure R2)) (𝓝[>] 0) (𝓝 0) :=
  x3OfSupport T τ R u hτ hτT hsm hR

end ClassicalInXClassStatement

open Assembly.ClassicalInXClassStatement in
/-- `ClassicalInXClassStatement`: the classical solution is in `InXClass` and solves `SolvesX` with
its own data on every `[0, τ]` with `τ < T`. -/
theorem ClassicalInXClassStatement.proof : ClassicalInXClassStatement := by
  intro T θ p fθ u fu hCB hLip _hSθ _hSu hR _hBS hRu τ hτ hτT
  obtain ⟨R, hR⟩ := hR
  obtain ⟨Ru, hRu⟩ := hRu
  have hL : InLipschitzClass 1 τ θ u fθ fu := hLip τ hτT hτ
  have hX2 : InXClassX2With τ θ u fu (presOf τ p) :=
    x2With T τ θ p fθ u fu hCB hτT.le
  have hp : LocallyIntegrableOn (fun z : ℝ × R2 ↦ p z.1 z.2)
      (slabOpen τ : Set (ℝ × R2)) volume := by
    refine (hCB.smoothp.continuousOn.mono ?_).locallyIntegrableOn ?_
    · change (Ioo 0 τ ×ˢ (univ : Set R2)) ⊆ Ico 0 T ×ˢ univ
      exact prod_mono ((Ioo_subset_Ioo_right hτT.le).trans Ioo_subset_Ico_self) subset_rfl
    · change MeasurableSet (Ioo 0 τ ×ˢ (univ : Set R2))
      exact measurableSet_Ioo.prod MeasurableSet.univ
  refine ⟨AssembledFields.inXClass_of_inLipschitzClass hCB hL hτT,
    ⟨x1OfLipschitzClass τ θ fθ u fu hL, ⟨presOf τ p, hX2⟩,
      x3Theta T τ R θ hτ hτT hCB.smoothθ.continuousOn
        (fun t ht x hx ↦ (hR t ht x hx).1),
      x3Vel T τ Ru u hτ hτT hCB.smoothu.continuousOn hRu⟩,
    presOf τ p, hX2, fun g ↦ presOf_apply hp g⟩

end Assembly

end AffineCore
