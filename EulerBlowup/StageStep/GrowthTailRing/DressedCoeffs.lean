/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.NextStage.StageFamily

public import BoussinesqBlowup.ReducedSystem.FlatInterface
public import EulerBlowup.Evolution.StageLaws.Laws
import EulerBlowup.StageStep.NextStage.StateNext.Child
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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

/-!
# Dressed coefficients along a run

The dressed coefficients of the child layer are the identity along a run that agrees with the tower
up to the stage (`dressedCoeffs_ident_along_run`). We also prove lemmas on the landing of
the stage system, that the clock and the crossing persist and that agreement of runs is symmetric,
which the stage family uses.
-/

public section

noncomputable section
open Real Set

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

variable {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}

/-- A dressing in the realized small box is in the realized big box. -/
theorem growth_tail_ring_aux_box {d : ReducedSystem.Dressing} (h : d.InRealizedSmallBox) :
    d.InRealizedBigBox :=
  ⟨fun s ↦ (h.eps1 s).trans (by norm_num), fun s ↦ (h.eps2 s).trans (by norm_num), fun s ↦
    (h.eps3 s).trans (by norm_num),
    fun s ↦ (h.lam s).trans (by norm_num), fun s ↦ h.eta s⟩

/-- Along a run `T'` that agrees with `T` through stage `k`, the amplitude coefficients of the
recipe of layer `k + 1` are the dressed coefficients of the reduced equation: for every `C¹`
dressing that the slow-time run solves, `R.ac` and `R.bc` are the dressed `aOf` and `bOf` rescaled
by the level scale, the slow rate `ϖ_k`, `ψ₀` and the rate `σ` of the node background, wherever the
growth is positive and the drive does not vanish. -/
theorem dressedCoeffs_ident_along_run {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T T' : TowerData g κc Pr) (k : ℕ)
    (hA : T.AgreesUpTo T' k) (τ' : ℝ) (hτ : T.pl.t k < τ')
    (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) τ'))
    (hK : T'.IsKinOnRing (k + 1) τ' R)
    (hμ : ContinuousOn (T'.nbg (k + 1) τ').mu (Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ))
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hls : 0 < T'.pl.levelScale k)
    (hGms : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
    (htkms : T.pl.t k ≤ T'.pl.manStart (k + 1))
    (hσB : 0 < (T'.nbg (k + 1) τ').sigma κc)
    (hcont : ContinuousOn R.ac (Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ) ∧
      ContinuousOn R.bc (Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ)) :
    (ContinuousOn R.ac (Icc (T.pl.t k) τ') ∧ ContinuousOn R.bc (Icc (T.pl.t k) τ') ∧
      ContinuousOn (T'.pl.growth (k + 1)) (Icc (T.pl.t k) τ') ∧
      ContinuousOn (T'.pl.whatD (k + 1)) (Icc (T.pl.t k) τ')) ∧
    (∀ t, ReducedSystem.slowOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
      (T'.pl.manStart (k + 1)) t = T'.pl.slow k t) ∧
    (∀ s, ReducedSystem.timeOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
      (T'.pl.manStart (k + 1)) s = T'.pl.ofSlow k s) ∧
    (∀ t ∈ Icc (T'.pl.manStart (k + 1)) τ',
      R.growth t = T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) *
        ReducedSystem.growthOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
          (T'.pl.manStart (k + 1)) (T'.pl.zOf k) t ∧
      R.whatDc t = (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.levelScale k) *
        ReducedSystem.whatOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
          (T'.pl.manStart (k + 1)) (T'.pl.zOf k) t) ∧
    (∀ t ∈ Icc (T.pl.t k) τ', R.growth t = T'.pl.growth (k + 1) t ∧
      R.whatDc t = T'.pl.whatD (k + 1) t) ∧
    (∀ t ∈ Ioo (T.pl.t k) τ',
      HasDerivAt (T'.pl.growth (k + 1)) ((T'.nbg (k + 1) τ').sigma κc * R.ac t *
        T'.pl.whatD (k + 1) t) t ∧
      HasDerivAt (T'.pl.whatD (k + 1)) ((T'.nbg (k + 1) τ').sigma κc * R.bc t *
        T'.pl.growth (k + 1) t) t) ∧
    T'.pl.growth (k + 1) (T.pl.t k) = 1 ∧ T'.pl.whatD (k + 1) (T.pl.t k) = 0 ∧
    (∀ (d : ReducedSystem.Dressing) (pf : ℝ → ℝ) (s₁ s₂ : ℝ), 0 ≤ s₁ → s₂ ≤ T'.pl.slow k τ' →
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d pf (T'.pl.zOf k) s₁ s₂ →
      ∀ t ∈ Ioo (T'.pl.ofSlow k s₁) (T'.pl.ofSlow k s₂),
        R.ac t * T'.pl.whatD (k + 1) t =
          (T'.pl.levelScale k * T'.pl.varpiS k /
            (T'.pl.psi0 (k + 1) * (T'.nbg (k + 1) τ').sigma κc)) *
            ReducedSystem.aOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
              (T'.pl.manStart (k + 1)) d (T'.pl.zOf k) t *
            T'.pl.whatD (k + 1) t ∧
        R.bc t * T'.pl.growth (k + 1) t =
          (T'.pl.varpiS k / (T'.pl.psi0 (k + 1) * T'.pl.levelScale k *
            (T'.nbg (k + 1) τ').sigma κc)) *
            ReducedSystem.bOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
              (T'.pl.manStart (k + 1)) d pf (T'.pl.zOf k) t *
            T'.pl.growth (k + 1) t) ∧
    (∀ (d : ReducedSystem.Dressing) (pf : ℝ → ℝ) (s₁ s₂ : ℝ), 0 ≤ s₁ → s₁ < s₂ →
      s₂ ≤ T'.pl.slow k τ' →
      d.IsC1 → ContinuousOn pf (Icc s₁ s₂) →
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d pf (T'.pl.zOf k) s₁ s₂ →
      (∀ t ∈ Icc (T.pl.t k) τ', 0 < T'.pl.growth (k + 1) t) →
      (∀ t ∈ Ioo (T'.pl.ofSlow k s₁) (T'.pl.ofSlow k s₂), T'.pl.whatD (k + 1) t ≠ 0) →
      ∀ t ∈ Icc (T'.pl.ofSlow k s₁) (T'.pl.ofSlow k s₂),
        R.ac t =
          (T'.pl.levelScale k * T'.pl.varpiS k /
            (T'.pl.psi0 (k + 1) * (T'.nbg (k + 1) τ').sigma κc)) *
            ReducedSystem.aOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
              (T'.pl.manStart (k + 1)) d (T'.pl.zOf k) t ∧
        R.bc t =
          (T'.pl.varpiS k / (T'.pl.psi0 (k + 1) * T'.pl.levelScale k *
            (T'.nbg (k + 1) τ').sigma κc)) *
            ReducedSystem.bOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
              (T'.pl.manStart (k + 1)) d pf (T'.pl.zOf k) t) := by
  have hψne : T'.pl.psi0 (k + 1) ≠ 0 := hψ₀.ne'
  have hϖne : T'.pl.varpiS k ≠ 0 := hϖ.ne'
  have hslowOf : ∀ t, ReducedSystem.slowOf (T'.pl.psi0 (k + 1))
      ((T'.pl.varpiS k) / (T'.pl.psi0 (k + 1)))
      (T'.pl.manStart (k + 1)) t = T'.pl.slow k t := fun t ↦ by
    unfold ReducedSystem.slowOf; change T'.pl.psi0 (k + 1) * (T'.pl.varpiS k / T'.pl.psi0 (k + 1)) *
        (t - T'.pl.manStart (k + 1)) = T'.pl.varpiS k * (t - T'.pl.manStart (k + 1))
    field_simp
  have htimeOf : ∀ s, ReducedSystem.timeOf (T'.pl.psi0 (k + 1))
      ((T'.pl.varpiS k) / (T'.pl.psi0 (k + 1)))
      (T'.pl.manStart (k + 1)) s = T'.pl.ofSlow k s := fun s ↦ by
    unfold ReducedSystem.timeOf Tower.TowerData.ofSlow; congr 1; field_simp
  have hsof : ∀ t', T'.pl.ofSlow k (T'.pl.slow k t') = t' := fun t' ↦ by
    change T'.pl.manStart (k + 1) + T'.pl.varpiS k * (t' - T'.pl.manStart (k + 1)) /
        T'.pl.varpiS k =
        t'; field_simp; ring
  have hofs : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := fun s ↦ by
    change T'.pl.varpiS k * (T'.pl.manStart (k + 1) + s / T'.pl.varpiS k - T'.pl.manStart (k + 1)) =
        s; field_simp; ring
  have hof0 : T'.pl.ofSlow k 0 = T'.pl.manStart (k + 1) := by
    change T'.pl.manStart (k + 1) + 0 / T'.pl.varpiS k = _; simp
  have hofmono : StrictMono (T'.pl.ofSlow k) := fun a b' hab ↦ by
    change T'.pl.manStart (k + 1) + a / T'.pl.varpiS k < T'.pl.manStart (k + 1) +
        b' / T'.pl.varpiS k
    linarith [div_lt_div_of_pos_right hab hϖ]
  have hofd : ∀ s, HasDerivAt (T'.pl.ofSlow k) (1 / (T'.pl.varpiS k)) s := fun s ↦ by
    have : T'.pl.ofSlow k = fun s ↦ T'.pl.manStart (k + 1) + s / T'.pl.varpiS k := rfl
    rw [this]
    simpa [one_div, div_eq_mul_inv] using ((hasDerivAt_id s).div_const (T'.pl.varpiS k)).const_add
        (T'.pl.manStart (k + 1))
  have hzΘ : ∀ s, (T'.pl.zOf k s).Θ = T'.pl.growth (k + 1) (T'.pl.ofSlow k s) := fun s ↦ by
    simp [Tower.TowerData.zOf, St.Θ]
  have hzV : ∀ s, (T'.pl.zOf k s).V = T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.whatD (k + 1)
      (T'.pl.ofSlow k s) := fun s ↦ by
    rfl
  have hzC : ∀ s, (T'.pl.zOf k s).C = T'.pl.childC k (T'.pl.ofSlow k s) := fun s ↦ by
    simp [Tower.TowerData.zOf, St.C]
  have htk' : T'.pl.t k = T.pl.t k := (hA.pl.times k le_rfl).1
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
    unfold Tower.TowerData.tIn; rw [Nat.add_sub_cancel, htk']
  have hK0 : ∀ t ∈ Icc (T.pl.t k) τ', R.growth t = T'.pl.growth (k + 1) t ∧
      R.whatDc t = T'.pl.whatD (k + 1) t := by
    intro t ht
    have := K0h_growth_eq T' (k + 1) τ' R hK t (by rw [htIn]; exact ht)
    exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨hGc, hWc, hode, hG1, hW0⟩ := childR_window_kinematics T T' k hA τ' hτ R hK hμ τ' le_rfl
  have hIccB : Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ = Icc (T.pl.t k) τ' := by
    change Icc (T'.pl.tIn (k + 1)) τ' = _; rw [htIn]
  have hacC : ContinuousOn R.ac (Icc (T.pl.t k) τ') := by rw [← hIccB]; exact hcont.1
  have hbcC : ContinuousOn R.bc (Icc (T.pl.t k) τ') := by rw [← hIccB]; exact hcont.2
  have hii : ∀ t ∈ Icc (T'.pl.manStart (k + 1)) τ',
      R.growth t = T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) *
        ReducedSystem.growthOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
          (T'.pl.manStart (k + 1)) (T'.pl.zOf k) t ∧
      R.whatDc t = (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.levelScale k) *
        ReducedSystem.whatOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
          (T'.pl.manStart (k + 1)) (T'.pl.zOf k) t := by
    intro t ht
    obtain ⟨hg, hw⟩ := hK0 t ⟨htkms.trans ht.1, ht.2⟩
    have hz0 : (T'.pl.zOf k 0).Θ = T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) := by
      rw [hzΘ, hof0]
    constructor
    · rw [hg, ReducedSystem.growthOf, hslowOf, hzΘ, hsof, hz0]; field_simp
    · rw [hw, ReducedSystem.whatOf, hslowOf, hzV, hsof, hz0]; field_simp
  have hiv : ∀ (d : ReducedSystem.Dressing) (pf : ℝ → ℝ) (s₁ s₂ : ℝ), 0 ≤ s₁ →
      s₂ ≤ T'.pl.slow k τ' →
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d pf (T'.pl.zOf k) s₁ s₂ →
      ∀ t ∈ Ioo (T'.pl.ofSlow k s₁) (T'.pl.ofSlow k s₂),
        R.ac t * T'.pl.whatD (k + 1) t =
          (T'.pl.levelScale k * T'.pl.varpiS k /
            (T'.pl.psi0 (k + 1) * (T'.nbg (k + 1) τ').sigma κc)) *
            ReducedSystem.aOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
              (T'.pl.manStart (k + 1)) d (T'.pl.zOf k) t *
            T'.pl.whatD (k + 1) t ∧
        R.bc t * T'.pl.growth (k + 1) t =
          (T'.pl.varpiS k / (T'.pl.psi0 (k + 1) * T'.pl.levelScale k *
            (T'.nbg (k + 1) τ').sigma κc)) *
            ReducedSystem.bOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
              (T'.pl.manStart (k + 1)) d pf (T'.pl.zOf k) t *
            T'.pl.growth (k + 1) t := by
    intro d pf s₁ s₂ hs₁ hs₂ hsol t ht
    set σ := T'.pl.slow k t
    have htσ : T'.pl.ofSlow k σ = t := hsof t
    have hσmem : σ ∈ Ioo s₁ s₂ := by
      constructor
      · by_contra h; push Not at h
        have := hofmono.monotone h; rw [htσ] at this; exact absurd this (not_le.2 ht.1)
      · by_contra h; push Not at h
        have := hofmono.monotone h; rw [htσ] at this; exact absurd this (not_le.2 ht.2)
    have htera : t ∈ Ioo (T.pl.t k) τ' := by
      constructor
      · have h1 : T'.pl.ofSlow k 0 < T'.pl.ofSlow k σ := hofmono (lt_of_le_of_lt hs₁ hσmem.1)
        rw [hof0, htσ] at h1; exact lt_of_le_of_lt htkms h1
      · have h2 : T'.pl.ofSlow k σ <
            T'.pl.ofSlow k (T'.pl.slow k τ') := hofmono (lt_of_lt_of_le hσmem.2 hs₂)
        rw [htσ, hsof] at h2; exact h2
    obtain ⟨hGd, hWd⟩ := hode t htera
    have hz := hsol.2 σ hσmem
    have hΘrow : HasDerivAt (fun s ↦ (T'.pl.zOf k s).Θ)
        ((1 + d.ε₂ σ) * ((T'.pl.zOf k σ).V /
          feedDen (T'.pl.psi0 (k + 1)) (T'.pl.zOf k σ).C)) σ := by
      have := (hasDerivAt_pi.1 hz) 2
      simpa [ReducedSystem.dressedRsField, St.Θ, St.V, St.C] using this
    have hVrow : HasDerivAt (fun s ↦ (T'.pl.zOf k s).V)
        ((1 + d.ε₃ σ) * (BoussinesqBlowup.torque (T'.pl.psi0 (k + 1)) (pf σ)
          (T'.pl.zOf k σ).C * (T'.pl.zOf k σ).Θ)) σ := by
      have := (hasDerivAt_pi.1 hz) 3
      simpa [ReducedSystem.dressedRsField, St.Θ, St.V, St.C] using this
    have hΘrow' : HasDerivAt (fun s ↦ (T'.pl.zOf k s).Θ)
        ((((T'.nbg (k + 1) τ').sigma κc) * R.ac t * T'.pl.whatD (k + 1) t) *
          (1 / (T'.pl.varpiS k))) σ := by
      have hc := HasDerivAt.comp σ (by rw [htσ]; exact hGd) (hofd σ)
      have e : (fun s ↦ (T'.pl.zOf k s).Θ) = (T'.pl.growth (k + 1)) ∘ (T'.pl.ofSlow k) := by
        funext s; simp [hzΘ]
      rw [e]; exact hc
    have hVrow' : HasDerivAt (fun s ↦ (T'.pl.zOf k s).V)
        ((T'.pl.psi0 (k + 1)) * (T'.pl.levelScale k) *
          ((((T'.nbg (k + 1) τ').sigma κc) * R.bc t * T'.pl.growth (k + 1) t) *
            (1 / (T'.pl.varpiS k)))) σ := by
      have hc := HasDerivAt.comp σ (by rw [htσ]; exact hWd) (hofd σ)
      have e : (fun s ↦ (T'.pl.zOf k s).V) = fun s ↦
          (T'.pl.psi0 (k + 1)) * (T'.pl.levelScale k) * ((T'.pl.whatD (k + 1)) ∘ (T'.pl.ofSlow k))
          s := by funext s; simp [hzV]
      rw [e]; exact hc.const_mul _
    have e1 := hΘrow.unique hΘrow'
    have e2 := hVrow.unique hVrow'
    rw [hzV σ, hzC σ, htσ] at e1
    rw [hzC σ, hzΘ σ, htσ] at e2
    have hslowt : ReducedSystem.slowOf (T'.pl.psi0 (k + 1))
        ((T'.pl.varpiS k) / (T'.pl.psi0 (k + 1)))
        (T'.pl.manStart (k + 1)) t = σ := by rw [hslowOf]
    constructor
    · unfold ReducedSystem.aOf; rw [hslowt, hzC σ, htσ]
      have hfd : feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k t) ≠ 0 := by
        unfold feedDen; positivity
      field_simp
      field_simp at e1
      linarith [e1]
    · unfold ReducedSystem.bOf; rw [hslowt, hzC σ, htσ]
      field_simp
      field_simp at e2
      linarith [e2]
  refine ⟨⟨hacC, hbcC, hGc, hWc⟩, hslowOf, htimeOf, hii, hK0, hode, hG1, hW0, hiv, ?_⟩
  intro d pf s₁ s₂ hs₁ hs12 hs₂ hd hpf hsol hGpos hWne
  set a := T'.pl.ofSlow k s₁
  set b' := T'.pl.ofSlow k s₂
  have hab : a < b' := hofmono hs12
  have hsub : Icc a b' ⊆ Icc (T.pl.t k) τ' := by
    intro t ht
    constructor
    · have : T'.pl.ofSlow k 0 ≤ a := hofmono.monotone hs₁
      rw [hof0] at this; exact htkms.trans (this.trans ht.1)
    · have : b' ≤ T'.pl.ofSlow k (T'.pl.slow k τ') := hofmono.monotone hs₂
      rw [hsof] at this; exact ht.2.trans this
  have hslowc : Continuous (T'.pl.slow k) := by
    have : T'.pl.slow k = fun t ↦ T'.pl.varpiS k * (t - T'.pl.manStart (k + 1)) := rfl
    rw [this]; fun_prop
  have hmaps : MapsTo (T'.pl.slow k) (Icc a b') (Icc s₁ s₂) := by
    intro t ht
    constructor
    · have := (hofs s₁).symm.le.trans (by
        change T'.pl.slow k (T'.pl.ofSlow k s₁) ≤ T'.pl.slow k t
        exact mul_le_mul_of_nonneg_left (by linarith [ht.1]) hϖ.le)
      exact this
    · have : T'.pl.slow k t ≤ T'.pl.slow k (T'.pl.ofSlow k s₂) := mul_le_mul_of_nonneg_left
          (by linarith [ht.2]) hϖ.le
      rw [hofs] at this; exact this
  have hzc : ContinuousOn (fun t ↦ T'.pl.zOf k (T'.pl.slow k t)) (Icc a b') :=
    hsol.1.comp hslowc.continuousOn hmaps
  have hCc : ContinuousOn (fun t ↦ (T'.pl.zOf k (T'.pl.slow k t)).C) (Icc a b') :=
    (continuous_apply 0).comp_continuousOn hzc
  obtain ⟨-, hε₂c, hε₃c, -, -⟩ := hd
  have haOfc : ContinuousOn (fun t ↦
      ReducedSystem.aOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
      (T'.pl.manStart (k + 1)) d (T'.pl.zOf k) t) (Icc a b') := by
    have e :
        (fun t ↦ ReducedSystem.aOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
          (T'.pl.manStart (k + 1)) d (T'.pl.zOf k) t) =
        fun t ↦ (1 + d.ε₂ (T'.pl.slow k t)) *
          ((T'.pl.psi0 (k + 1)) ^ 2 / feedDen (T'.pl.psi0 (k + 1))
            (T'.pl.zOf k (T'.pl.slow k t)).C) := by
      funext t; unfold ReducedSystem.aOf; rw [hslowOf]
    rw [e]
    refine ContinuousOn.mul (continuousOn_const.add
        (hε₂c.continuous.comp_continuousOn hslowc.continuousOn)) (continuousOn_const.div ?_ ?_)
    · unfold feedDen; exact continuousOn_const.add (hCc.pow 2)
    · intro t _; unfold feedDen; positivity
  have hbOfc : ContinuousOn (fun t ↦
      ReducedSystem.bOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
        (T'.pl.manStart (k + 1))
      d pf (T'.pl.zOf k) t) (Icc a b') := by
    have e :
        (fun t ↦ ReducedSystem.bOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
          (T'.pl.manStart (k + 1)) d pf (T'.pl.zOf k) t) =
        fun t ↦ (1 + d.ε₃ (T'.pl.slow k t)) * BoussinesqBlowup.torque (T'.pl.psi0 (k + 1))
          (pf (T'.pl.slow k t)) (T'.pl.zOf k (T'.pl.slow k t)).C := by
      funext t; unfold ReducedSystem.bOf; rw [hslowOf]
    rw [e]
    have hpfc : ContinuousOn (fun t ↦ pf (T'.pl.slow k t)) (Icc a b') :=
      hpf.comp hslowc.continuousOn hmaps
    refine ContinuousOn.mul (continuousOn_const.add
        (hε₃c.continuous.comp_continuousOn hslowc.continuousOn)) ?_
    unfold BoussinesqBlowup.torque
    exact ((Real.continuous_cos.comp_continuousOn (continuousOn_const.mul hpfc)).sub
      ((hCc.mul (Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hpfc))).div_const _))
  have hcl : Icc a b' ⊆ closure (Ioo a b') := by rw [closure_Ioo hab.ne]
  have hopen := hiv d pf s₁ s₂ hs₁ hs₂ hsol
  have hEqA : EqOn R.ac (fun t ↦
      (T'.pl.levelScale k * T'.pl.varpiS k / (T'.pl.psi0 (k + 1) * (T'.nbg (k + 1) τ').sigma κc)) *
      ReducedSystem.aOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
        (T'.pl.manStart (k + 1)) d
        (T'.pl.zOf k) t) (Icc a b') := by
    refine Set.EqOn.of_subset_closure ?_ (hacC.mono hsub) (continuousOn_const.mul haOfc)
        Ioo_subset_Icc_self hcl
    intro t ht
    exact mul_right_cancel₀ (hWne t ht) (hopen t ht).1
  have hEqB : EqOn R.bc (fun t ↦
      (T'.pl.varpiS k / (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * (T'.nbg (k + 1) τ').sigma κc)) *
      ReducedSystem.bOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
        (T'.pl.manStart (k + 1)) d
        pf (T'.pl.zOf k) t) (Icc a b') := by
    refine Set.EqOn.of_subset_closure ?_ (hbcC.mono hsub) (continuousOn_const.mul hbOfc)
        Ioo_subset_Icc_self hcl
    intro t ht
    exact mul_right_cancel₀ (hGpos t (hsub (Ioo_subset_Icc_self ht))).ne' (hopen t ht).2
  intro t ht
  exact ⟨hEqA ht, hEqB ht⟩

section

open MeasureTheory Filter Topology Metric
open scoped ContDiff

/-- Projections of a partial run: the planar towers agree through `k`, the steering of layer `k + 1`
follows the schedule, `t_k ≤ t₁`, the manoeuvre starts after `t_k`, and the units are `a`. -/
theorem stageSystemR_window_aux_pr {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : PDEIface g κc Pr}
    {K' : KOp} {T T' : TowerData g κc Pr} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {β Λ a t₁ : ℝ}
    (h : T.IsPartialRun pde K' T' k c β Λ a t₁) :
    T.pl.AgreesUpTo T'.pl k ∧ (T'.pl.P (k + 1)).steer = T.pl.steerSched (k + 1) ∧ T.pl.t k ≤ t₁ ∧
      T.pl.t k < T'.pl.manStart (k + 1) ∧ (T'.pl.P (k + 1)).aPrev = a :=
  ⟨h.1.pl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- Two partial runs of the same stage with the same data have the same `ψ₀` for layer `k + 1`. -/
private theorem stageSystemR_landed_aux_psi0 {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {pde : PDEIface g κc Pr} {K' : KOp} {T T₁ T₂ : TowerData g κc Pr} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {β Λ a t₁ t₂ : ℝ}
    (h₁ : T.IsPartialRun pde K' T₁ k c β Λ a t₁)
    (h₂ : T.IsPartialRun pde K' T₂ k c β Λ a t₂) : T₂.pl.psi0 (k + 1) = T₁.pl.psi0 (k + 1) := by
  obtain ⟨-, hst₁, -, -, ha₁⟩ := stageSystemR_window_aux_pr h₁
  obtain ⟨-, hst₂, -, -, ha₂⟩ := stageSystemR_window_aux_pr h₂
  unfold Tower.TowerData.psi0 LayerParams.psi0
  rw [hst₁, hst₂, ha₁, ha₂]

/-- Two partial runs of stage `k + 1` that agree up to `τ`, with a manoeuvre started by `τ`, have
the same manoeuvre start, `ψ₀`, slow rate, slow-time reparametrisation and child slope up to `τ`. -/
theorem stageSystemR_landed_aux_persist_clock {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {pde : PDEIface g κc Pr} {K' : KOp} (T T₁ T₂ : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (β Λ a t₁ t₂ τ : ℝ)
    (hmono : T.pl.t (k - 1) ≤ T.pl.t k)
    (h₁ : T.IsPartialRun pde K' T₁ k c β Λ a t₁) (h₂ : T.IsPartialRun pde K' T₂ k c β Λ a t₂)
    (hag : Tower.RunsAgreeUpTo T₂.pl T₁.pl k τ)
    (hms : T₁.pl.manStart (k + 1) ≤ τ ∨ T₂.pl.manStart (k + 1) ≤ τ) :
    T₂.pl.manStart (k + 1) = T₁.pl.manStart (k + 1) ∧ T₂.pl.psi0 (k + 1) = T₁.pl.psi0 (k + 1) ∧
      T₂.pl.varpiS k = T₁.pl.varpiS k ∧ (∀ s, T₂.pl.ofSlow k s = T₁.pl.ofSlow k s) ∧
      ∀ u ∈ Icc (T.pl.t k) τ, T₂.pl.childC k u = T₁.pl.childC k u := by
  obtain ⟨hψ, -, hkin, hman⟩ := hag
  have hms_eq : T₂.pl.manStart (k + 1) = T₁.pl.manStart (k + 1) := hman hms.symm
  obtain ⟨hag₁, _, -, hlt₁, _⟩ := stageSystemR_window_aux_pr h₁
  obtain ⟨hag₂, _, -, _, _⟩ := stageSystemR_window_aux_pr h₂
  have hmsτ : T₁.pl.manStart (k + 1) ≤ τ := by rcases hms with h | h <;> linarith
  have hbase : T₂.pl.base = T₁.pl.base := hag₂.base.trans hag₁.base.symm
  have hP : ∀ m, m ≤ k → T₂.pl.P m = T₁.pl.P m :=
    fun m hm ↦ (hag₂.params m hm).1.trans (hag₁.params m hm).1.symm
  have ht : ∀ m, m ≤ k → T₂.pl.t m = T₁.pl.t m :=
    fun m hm ↦ (hag₂.times m hm).1.trans (hag₁.times m hm).1.symm
  have ht₂ : ∀ m, m ≤ k → T₂.pl.t m = T.pl.t m := fun m hm ↦ (hag₂.times m hm).1
  have hN : ∀ m, m ≤ k → T₂.pl.N m = T₁.pl.N m := by
    intro m hm; unfold Tower.TowerData.N; split_ifs with h0
    · rw [hbase]
    · rw [hP m hm]
  have htIn : ∀ m, m ≤ k + 1 → T₂.pl.tIn m = T₁.pl.tIn m := fun m hm ↦ ht (m - 1) (by omega)
  have htIn₂ : ∀ m, m ≤ k + 1 → T₂.pl.tIn m = T.pl.t (m - 1) := fun m hm ↦ ht₂ (m - 1) (by omega)
  have hX : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ u ∈ Icc (T₂.pl.tIn m) τ, T₂.pl.X m u = T₁.pl.X m u :=
    fun m hm1 hm u hu ↦ funext ((hkin m hm1 hm u hu).1)
  have hRhat : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ u ∈ Icc (T₂.pl.tIn m) τ, ∀ s ∈ Icc (T₂.pl.tIn m) τ,
      T₂.pl.Rhat m u s = T₁.pl.Rhat m u s := fun m hm1 hm u hu s hs ↦
        ((hkin m hm1 hm u hu).2 s hs).2
  have hk_era : T₂.pl.tIn k ≤ T₂.pl.manStart (k + 1) := by grind
  have hmsI : T₂.pl.manStart (k + 1) ∈ Icc (T₂.pl.tIn k) τ := ⟨hk_era, hms_eq ▸ hmsτ⟩
  have hxiN : ∀ m, m ≤ k + 1 → ∀ u ∈ Icc (T₂.pl.tIn m) τ, T₂.pl.xiN m u = T₁.pl.xiN m u := by
    intro m hm u hu
    unfold Tower.TowerData.xiN
    split_ifs with h0
    · rw [hψ u hu.2]
    · rw [hX m (by omega) hm u hu]
  have hgrowth : 1 ≤ k → ∀ u ∈ Icc (T₂.pl.tIn k) τ, T₂.pl.growth k u = T₁.pl.growth k u := by
    intro hk u hu
    unfold Tower.TowerData.growth
    rw [hRhat k hk (by omega) u hu (T₂.pl.tIn k) ⟨le_rfl, hu.1.trans hu.2⟩, htIn k (by omega)]
  have hTheta : ∀ u ∈ Icc (T₂.pl.tIn k) τ, T₂.pl.Theta k u = T₁.pl.Theta k u := by
    intro u hu
    unfold Tower.TowerData.Theta
    split_ifs with h0
    · rw [hbase]
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h0
      unfold Tower.TowerData.ramp
      rw [hgrowth hk u hu, hN (k - 1) (by omega), htIn k (by omega), hP k le_rfl]
  have hAgrad : ∀ u ∈ Icc (T₂.pl.tIn k) τ, T₂.pl.Agrad k u = T₁.pl.Agrad k u := by
    intro u hu
    unfold Tower.TowerData.Agrad Tower.TowerData.xi
    rw [hTheta u hu, hN k le_rfl, hxiN k (by omega) u hu]
  have hpsi : T₂.pl.psi0 (k + 1) = T₁.pl.psi0 (k + 1) := stageSystemR_landed_aux_psi0 h₁ h₂
  have hvarpi : T₂.pl.varpiS k = T₁.pl.varpiS k := by
    unfold Tower.TowerData.varpiS
    rw [hpsi, hAgrad _ hmsI, hms_eq]
  have hofSlow : ∀ s, T₂.pl.ofSlow k s = T₁.pl.ofSlow k s := by
    intro s; unfold Tower.TowerData.ofSlow; rw [hms_eq, hvarpi]
  refine ⟨hms_eq, hpsi, hvarpi, hofSlow, fun u hu ↦ ?_⟩
  have huk : u ∈ Icc (T₂.pl.tIn k) τ := ⟨by rw [htIn₂ k (by omega)]; exact hmono.trans hu.1, hu.2⟩
  have huk1 : u ∈ Icc (T₂.pl.tIn (k + 1)) τ := ⟨by rw [htIn₂ (k + 1) le_rfl]; exact hu.1, hu.2⟩
  unfold Tower.TowerData.childC
  rw [hpsi, hxiN k (by omega) u huk, hxiN (k + 1) le_rfl u huk1]

/-- A crossing of the first run at slow time `sv`, reached by time `τ`, is also a crossing of a
second run that agrees with it up to `τ`, at the same time. -/
private theorem stageSystemR_landed_aux_persist_crossed {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {pde : PDEIface g κc Pr} {K' : KOp} (T T₁ T₂ : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (β Λ a t₁ t₂ τ : ℝ)
    (hmono : T.pl.t (k - 1) ≤ T.pl.t k)
    (h₁ : T.IsPartialRun pde K' T₁ k c β Λ a t₁) (h₂ : T.IsPartialRun pde K' T₂ k c β Λ a t₂)
    (hag : Tower.RunsAgreeUpTo T₂.pl T₁.pl k τ) (hpos : 0 ≤ T₁.pl.varpiS k) :
    ∀ sv : ℝ, Evolution.Tower.Crossed T₁.pl k sv → T₁.pl.ofSlow k sv ≤ τ →
    Evolution.Tower.Crossed T₂.pl k sv ∧
      T₂.pl.ofSlow k sv = T₁.pl.ofSlow k sv ∧ ∀ s, T₂.pl.ofSlow k s = T₁.pl.ofSlow k s := by
  intro sv hcr hle
  obtain ⟨hsv, hbefore, hat⟩ := hcr
  have hlt₁ : T.pl.t k < T₁.pl.manStart (k + 1) := (stageSystemR_window_aux_pr h₁).2.2.2.1
  have hmon : ∀ s s', s ≤ s' → T₁.pl.ofSlow k s ≤ T₁.pl.ofSlow k s' := by
    intro s s' hss'
    unfold Tower.TowerData.ofSlow
    have := div_le_div_of_nonneg_right hss' hpos
    linarith
  have h0 : T₁.pl.ofSlow k 0 = T₁.pl.manStart (k + 1) := by unfold Tower.TowerData.ofSlow; simp
  have hms : T₁.pl.manStart (k + 1) ≤ τ := by grind
  obtain ⟨_, hpsi, _, hofSlow, hC⟩ :=
    stageSystemR_landed_aux_persist_clock T T₁ T₂ k c β Λ a t₁ t₂ τ hmono h₁ h₂ hag (Or.inl hms)
  have hrange : ∀ s ∈ Icc 0 sv, T₁.pl.ofSlow k s ∈ Icc (T.pl.t k) τ := by grind
  refine ⟨⟨hsv, fun s hs ↦ ?_, ?_⟩, hofSlow sv, hofSlow⟩
  · rw [hpsi, hofSlow, hC _ (hrange s ⟨hs.1, hs.2.le⟩)]
    exact hbefore s hs
  · rw [hpsi, hofSlow, hC _ (hrange sv ⟨hsv.le, le_rfl⟩)]
    exact hat

/-- Agreement of two partial runs of the same stage up to `τ` is symmetric. -/
private theorem stageSystemR_landed_aux_agree_symm {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {pde : PDEIface g κc Pr} {K' : KOp} (T T₁ T₂ : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (β Λ a t₁ t₂ τ : ℝ)
    (h₁ : T.IsPartialRun pde K' T₁ k c β Λ a t₁) (h₂ : T.IsPartialRun pde K' T₂ k c β Λ a t₂)
    (hag : Tower.RunsAgreeUpTo T₂.pl T₁.pl k τ) :
    Tower.RunsAgreeUpTo T₁.pl T₂.pl k τ :=
  Tower.RunsAgreeUpTo.symm_of_tIn (fun m hm ↦ by
    unfold Tower.TowerData.tIn
    rw [((stageSystemR_window_aux_pr h₁).1.times (m - 1) (by omega)).1,
      ((stageSystemR_window_aux_pr h₂).1.times (m - 1) (by omega)).1]) hag

/-- If the first of two agreeing partial runs has not landed before `τ`, then every crossing `sv` of
the second run has `slow(τ) ≤ sv + D`. -/
theorem stageSystemR_landed_aux_nl_transfer {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {pde : PDEIface g κc Pr} {K' : KOp} (T T₁ T₂ : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (β Λ a t₁ t₂ τ : ℝ)
    (hmono : T.pl.t (k - 1) ≤ T.pl.t k)
    (h₁ : T.IsPartialRun pde K' T₁ k c β Λ a t₁) (h₂ : T.IsPartialRun pde K' T₂ k c β Λ a t₂)
    (hag : Tower.RunsAgreeUpTo T₂.pl T₁.pl k τ) (hpos₂ : 0 ≤ T₂.pl.varpiS k)
    (hnl : Evolution.NotLandedBefore T₁ k c τ) : ∀ sv, Evolution.Tower.Crossed T₂.pl k sv →
    T₂.pl.slow k τ ≤ sv + c.D := by
  intro sv hcr
  have hsv : 0 < sv := hcr.1
  have hD : 0 < c.D := c.pos
  have hslow : ∀ u, T₂.pl.slow k u = T₂.pl.varpiS k * (u - T₂.pl.manStart (k + 1)) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  rcases hpos₂.eq_or_lt with hz | hpos
  · rw [hslow, ← hz, zero_mul]; linarith
  have hso : ∀ s, T₂.pl.slow k (T₂.pl.ofSlow k s) = s := by
    intro s; rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp; ring
  have hmon : ∀ a' b', a' ≤ b' → T₂.pl.slow k a' ≤ T₂.pl.slow k b' := by
    intro a' b' h; rw [hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
  by_cases hle : T₂.pl.ofSlow k sv ≤ τ
  · obtain ⟨hcr₁, _, hofall⟩ := stageSystemR_landed_aux_persist_crossed T T₂ T₁ k c β Λ a t₂
        t₁ τ hmono h₂ h₁
      (stageSystemR_landed_aux_agree_symm T T₁ T₂ k c β Λ a t₁ t₂ τ h₁ h₂ hag) hpos.le sv hcr hle
    have h := hnl sv hcr₁
    rw [hofall] at h
    have := hmon _ _ h
    rwa [hso] at this
  · push Not at hle
    have := hmon _ _ hle.le
    rw [hso] at this; linarith

/-- The count of events (manoeuvre started, crossing reached, landing reached) of a partial run does
not decrease when passing to a later agreeing run, and it increases strictly at a switch time. -/
theorem stageSystemR_landed_aux_evCount_step {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {pde : PDEIface g κc Pr} {K' : KOp} (T T₁ T₂ : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (β Λ a t₁ t₂ τ u : ℝ)
    (hmono : T.pl.t (k - 1) ≤ T.pl.t k)
    (h₁ : T.IsPartialRun pde K' T₁ k c β Λ a t₁) (h₂ : T.IsPartialRun pde K' T₂ k c β Λ a t₂)
    (hag : Tower.RunsAgreeUpTo T₂.pl T₁.pl k τ) (hpos : 0 ≤ T₁.pl.varpiS k) (hτu : τ ≤ u) :
    ((@ite ℕ (T₁.pl.manStart (k + 1) ≤ τ) (Classical.dec _) 1 0) +
      (@ite ℕ (∃ sv, Evolution.Tower.Crossed T₁.pl k sv ∧ T₁.pl.ofSlow k sv ≤ τ)
        (Classical.dec _) 1 0) +
      (@ite ℕ (∃ sv, Evolution.Tower.Crossed T₁.pl k sv ∧ T₁.pl.ofSlow k (sv + c.D) ≤ τ)
        (Classical.dec _) 1 0)) ≤
      ((@ite ℕ (T₂.pl.manStart (k + 1) ≤ u) (Classical.dec _) 1 0) +
        (@ite ℕ (∃ sv, Evolution.Tower.Crossed T₂.pl k sv ∧ T₂.pl.ofSlow k sv ≤ u)
          (Classical.dec _) 1 0) +
        (@ite ℕ (∃ sv, Evolution.Tower.Crossed T₂.pl k sv ∧ T₂.pl.ofSlow k (sv + c.D) ≤ u)
          (Classical.dec _) 1 0)) ∧
    (τ < u → Evolution.SwitchAt T₂ k c u →
      ((@ite ℕ (T₁.pl.manStart (k + 1) ≤ τ) (Classical.dec _) 1 0) +
        (@ite ℕ (∃ sv, Evolution.Tower.Crossed T₁.pl k sv ∧ T₁.pl.ofSlow k sv ≤ τ)
          (Classical.dec _) 1 0) +
        (@ite ℕ (∃ sv, Evolution.Tower.Crossed T₁.pl k sv ∧ T₁.pl.ofSlow k (sv + c.D) ≤ τ)
          (Classical.dec _) 1 0)) <
        ((@ite ℕ (T₂.pl.manStart (k + 1) ≤ u) (Classical.dec _) 1 0) +
          (@ite ℕ (∃ sv, Evolution.Tower.Crossed T₂.pl k sv ∧ T₂.pl.ofSlow k sv ≤ u)
            (Classical.dec _) 1 0) + (@ite ℕ (∃ sv, Evolution.Tower.Crossed T₂.pl k sv ∧
              T₂.pl.ofSlow k (sv + c.D) ≤ u) (Classical.dec _) 1 0))) := by
  have hD : 0 < c.D := c.pos
  have hmon₁ : ∀ s s', s ≤ s' → T₁.pl.ofSlow k s ≤ T₁.pl.ofSlow k s' := by
    intro s s' hss'
    unfold Tower.TowerData.ofSlow
    have := div_le_div_of_nonneg_right hss' hpos
    linarith
  have P := stageSystemR_landed_aux_persist_crossed T T₁ T₂ k c β Λ a t₁ t₂ τ hmono h₁ h₂ hag hpos
  have i1 : T₁.pl.manStart (k + 1) ≤ τ → T₂.pl.manStart (k + 1) ≤ u := fun h ↦ by
    have := hag.2.2.2 (Or.inr h); linarith
  have i2 : (∃ sv, Evolution.Tower.Crossed T₁.pl k sv ∧ T₁.pl.ofSlow k sv ≤ τ) →
      ∃ sv, Evolution.Tower.Crossed T₂.pl k sv ∧ T₂.pl.ofSlow k sv ≤ u :=
    fun ⟨sv, hc, hle⟩ ↦ ⟨sv, (P sv hc hle).1, by rw [(P sv hc hle).2.1]; linarith⟩
  have i3 : (∃ sv, Evolution.Tower.Crossed T₁.pl k sv ∧ T₁.pl.ofSlow k (sv + c.D) ≤ τ) →
      ∃ sv, Evolution.Tower.Crossed T₂.pl k sv ∧ T₂.pl.ofSlow k (sv + c.D) ≤ u :=
        fun ⟨sv, hc, hle⟩ ↦ by
    have hle' : T₁.pl.ofSlow k sv ≤ τ := (hmon₁ sv (sv + c.D) (by linarith)).trans hle
    exact ⟨sv, (P sv hc hle').1, by rw [(P sv hc hle').2.2]; linarith⟩
  constructor
  · exact Nat.add_le_add (Nat.add_le_add (Tower.stageSystem_extend_aux_ind_mono i1)
        (Tower.stageSystem_extend_aux_ind_mono i2))
      (Tower.stageSystem_extend_aux_ind_mono i3)
  · intro hlt hsw
    have n1 : u = T₂.pl.manStart (k + 1) → ¬ T₁.pl.manStart (k + 1) ≤ τ := fun hu h ↦ by
      have := hag.2.2.2 (Or.inr h); linarith
    have n2 : (∃ sv, Evolution.Tower.Crossed T₂.pl k sv ∧ u = T₂.pl.ofSlow k sv) →
        ¬ ∃ sv, Evolution.Tower.Crossed T₁.pl k sv ∧ T₁.pl.ofSlow k sv ≤ τ :=
      fun ⟨sv, hc, hu⟩ ⟨sv', hc', hle'⟩ ↦ by
        have hc'' := (P sv' hc' hle').1
        have := Evolution.Tower.crossed_unique T₂.pl k hc hc''
        subst this
        rw [(P sv hc' hle').2.1] at hu; linarith
    have n3 : (∃ sv, Evolution.Tower.Crossed T₂.pl k sv ∧ u = T₂.pl.ofSlow k (sv + c.D)) →
        ¬ ∃ sv, Evolution.Tower.Crossed T₁.pl k sv ∧ T₁.pl.ofSlow k (sv + c.D) ≤ τ :=
          fun ⟨sv, hc, hu⟩ ⟨sv', hc', hle'⟩ ↦ by
      have hle'' : T₁.pl.ofSlow k sv' ≤ τ := (hmon₁ sv' (sv' + c.D) (by linarith)).trans hle'
      have hc'' := (P sv' hc' hle'').1
      have := Evolution.Tower.crossed_unique T₂.pl k hc hc''
      subst this
      rw [(P sv hc' hle'').2.2] at hu; linarith
    have y1 : u = T₂.pl.manStart (k + 1) → T₂.pl.manStart (k + 1) ≤ u := fun h ↦ h ▸ le_rfl
    have y2 : (∃ sv, Evolution.Tower.Crossed T₂.pl k sv ∧ u = T₂.pl.ofSlow k sv) →
        ∃ sv, Evolution.Tower.Crossed T₂.pl k sv ∧ T₂.pl.ofSlow k sv ≤ u :=
      fun ⟨sv, hc, hu⟩ ↦ ⟨sv, hc, hu ▸ le_rfl⟩
    have y3 : (∃ sv, Evolution.Tower.Crossed T₂.pl k sv ∧ u = T₂.pl.ofSlow k (sv + c.D)) →
        ∃ sv, Evolution.Tower.Crossed T₂.pl k sv ∧ T₂.pl.ofSlow k (sv + c.D) ≤ u :=
          fun ⟨sv, hc, hu⟩ ↦ ⟨sv, hc, hu ▸ le_rfl⟩
    have m1 := @Tower.stageSystem_extend_aux_ind_mono _ _ (Classical.dec _) (Classical.dec _) i1
    have m2 := @Tower.stageSystem_extend_aux_ind_mono _ _ (Classical.dec _) (Classical.dec _) i2
    have m3 := @Tower.stageSystem_extend_aux_ind_mono _ _ (Classical.dec _) (Classical.dec _) i3
    have hsw' : u = T₂.pl.manStart (k + 1) ∨
        (∃ sv : ℝ, Evolution.Tower.Crossed T₂.pl k sv ∧ u = T₂.pl.ofSlow k sv) ∨
        (∃ sv : ℝ, Evolution.Tower.Crossed T₂.pl k sv ∧ u = T₂.pl.ofSlow k (sv + c.D)) := hsw
    rcases hsw' with h | h | h
    · have s := @Tower.stageSystem_extend_aux_ind_lt _ _ (Classical.dec _) (Classical.dec _)
          (n1 h) (y1 h); omega
    · have s := @Tower.stageSystem_extend_aux_ind_lt _ _ (Classical.dec _) (Classical.dec _)
          (n2 h) (y2 h); omega
    · have s := @Tower.stageSystem_extend_aux_ind_lt _ _ (Classical.dec _) (Classical.dec _)
          (n3 h) (y3 h); omega

/-- Once a partial run has crossed at slow time `sv` and reached `sv + D`, its steering angle after
the manoeuvre start is a reference solution of `ψ' = -StrueR` plus a flat excursion of length
`D`. -/
private theorem stageSystemR_extend_aux_manoeuvre {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {pde : PDEIface g κc Pr} {K' : KOp} (T T' : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (β Λ a t₁ : ℝ)
    (hrun : T.IsPartialRun pde K' T' k c β Λ a t₁) (hϖ : 0 < T'.pl.varpiS k)
    (sv : ℝ) (hsv : Evolution.Tower.Crossed T'.pl k sv) (htD : T'.pl.ofSlow k (sv + c.D) ≤ t₁) :
    ∃ ψref : ℝ → ℝ, ψref (T'.pl.manStart (k + 1)) = T'.pl.ψ (T'.pl.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) (T'.pl.ofSlow k (sv + c.D)),
        HasDerivWithinAt ψref (-(T'.StrueR k t'))
          (Icc (T'.pl.manStart (k + 1)) (T'.pl.ofSlow k (sv + c.D))) t') ∧
      Tower.flatScheme.IsExcursion (T'.pl.psi0 (k + 1)) c.D
        (fun s ↦ T'.pl.ψ (T'.pl.ofSlow k s) - ψref (T'.pl.ofSlow k s)) (fun s ↦
          T'.pl.childC k (T'.pl.ofSlow k s))
        (T'.pl.slow k (T'.pl.ofSlow k (sv + c.D))) := by
  obtain ⟨hsv0, hsvb, hsv1⟩ := hsv
  have hD : 0 < c.D := c.pos
  set ms := T'.pl.manStart (k + 1) with hms_def
  set ψ₀ := T'.pl.psi0 (k + 1)
  have hslow_eq : ∀ u, T'.pl.slow k u = T'.pl.varpiS k * (u - ms) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hso : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
    rw [show T'.pl.manStart (k + 1) + s / T'.pl.varpiS k - ms =
        s / T'.pl.varpiS k by rw [hms_def]; ring,
      mul_div_cancel₀ _ hϖ.ne']
  have hofSlow_ge : ∀ s, 0 ≤ s → ms ≤ T'.pl.ofSlow k s := by
    intro s hs; unfold Tower.TowerData.ofSlow; have := div_nonneg hs hϖ.le; rw [hms_def]; linarith
  have hofSlow_mono : ∀ s s', s ≤ s' → T'.pl.ofSlow k s ≤ T'.pl.ofSlow k s' := by
    intro s s' h; unfold Tower.TowerData.ofSlow; have :=
      div_le_div_of_nonneg_right h hϖ.le; linarith
  have hms : ms ≤ t₁ := (hofSlow_ge _ (by linarith)).trans htD
  obtain ⟨ψref, pe, C, SD, h0, hder, hexc, hC⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hms
  have hCC : ∀ s, 0 ≤ s → T'.pl.ofSlow k s ≤ t₁ → C s = T'.pl.childC k (T'.pl.ofSlow k s) := by
    grind
  have hsvt : T'.pl.ofSlow k sv ≤ t₁ := (hofSlow_mono sv (sv + c.D) (by linarith)).trans htD
  have hexc' : ∃ sv' σv : ℝ, 0 < sv' ∧ (∀ s ∈ Ico 0 sv', overTilt ψ₀ (flatControl s) (C s) < 1) ∧
      overTilt ψ₀ (flatControl sv') (C sv') = 1 ∧
      HasDerivWithinAt (fun s ↦ overTilt ψ₀ (flatControl s) (C s)) σv (Iic sv') sv' ∧
      (∀ s, 0 ≤ s → pe s = ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv c.D sv' C s) ∧
      SD = sv' + c.D := hexc
  obtain ⟨sv', σv, hsv'0, hb', h1', hd', hpe, _⟩ := hexc'
  have hsv_eq : sv' = sv := by
    rcases lt_trichotomy sv' sv with h | h | h
    · have a := hsvb sv' ⟨hsv'0.le, h⟩
      rw [← hCC sv' hsv'0.le ((hofSlow_mono _ _ h.le).trans hsvt)] at a
      linarith [h1']
    · exact h
    · have a := hb' sv ⟨hsv0.le, h⟩
      rw [hCC sv hsv0.le hsvt] at a
      linarith [hsv1]
  subst hsv_eq
  let C' : ℝ → ℝ := fun s ↦ T'.pl.childC k (T'.pl.ofSlow k s)
  let ψref' : ℝ → ℝ := fun t ↦
      if t ≤
      t₁ then
          ψref t else
           T'.pl.ψ t - ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv c.D sv' C' (T'.pl.slow k t)
  have hψref'_eq : ∀ t, t ≤ t₁ → ψref' t = ψref t := fun t ht ↦ by simp only [ψref', ite_eq_left ht]
  refine ⟨ψref', by rw [hψref'_eq ms hms]; exact h0, fun t' ht' ↦ ?_, ?_⟩
  · have h := (hder t' ⟨ht'.1, ht'.2.trans htD⟩).mono (Icc_subset_Icc_right htD)
    exact h.congr (fun u hu ↦ hψref'_eq u (hu.2.trans htD)) (hψref'_eq t' (ht'.2.trans htD))
  · refine ⟨sv', σv, hsv'0, hsvb, hsv1, ?_, fun s hs ↦ ?_, by rw [hso]⟩
    · refine hd'.congr_of_eventuallyEq ?_
          (by change overTilt ψ₀ _ (T'.pl.childC k (T'.pl.ofSlow k sv')) =
               _; rw [← hCC sv' hsv'0.le hsvt])
      have hmem : Ioc 0 sv' ∈ 𝓝[Iic sv'] sv' := Ioc_mem_nhdsLE hsv'0
      filter_upwards [hmem] with s hs
      change overTilt ψ₀ (flatControl s) (C' s) = overTilt ψ₀ (flatControl s) (C s)
      rw [hCC s hs.1.le ((hofSlow_mono _ _ hs.2).trans hsvt)]
    · change T'.pl.ψ (T'.pl.ofSlow k s) - ψref' (T'.pl.ofSlow k s) =
          ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv c.D sv' C' s
      by_cases hst : T'.pl.ofSlow k s ≤ t₁
      · rw [hψref'_eq _ hst]
        have := (hC (T'.pl.ofSlow k s) ⟨hofSlow_ge s hs, hst⟩).2
        rw [hso] at this
        rw [this, hpe s hs, stageSystem_extend_aux_fRC_congr ψ₀ σv c.D sv'
            (C' := C') (hCC s hs hst)]; ring
      · simp only [ψref', ite_eq_right hst, hso]; ring

/-- A tower `Tf` with the same base, layer parameters, manoeuvre starts, steering angle, phases and
propagators as `T'`, and the same stage times except possibly `t_{k+1}`, has the same insertion
times, `ψ₀`, gradients, units, slow clock and child slope in stage `k`, and the same crossings. -/
theorem stageSystemR_extend_aux_scalars {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Tf T' : TowerData g κc Pr) (k : ℕ) (hbase : Tf.pl.base = T'.pl.base) (hP : Tf.pl.P = T'.pl.P)
    (hms : Tf.pl.manStart = T'.pl.manStart) (hψ : Tf.pl.ψ = T'.pl.ψ) (hX : Tf.pl.X = T'.pl.X)
    (hRhat : Tf.pl.Rhat = T'.pl.Rhat)
    (ht : ∀ m, m ≠ k + 1 → Tf.pl.t m = T'.pl.t m) :
    (∀ m, m ≤ k + 1 → Tf.pl.tIn m = T'.pl.tIn m) ∧ Tf.pl.psi0 (k + 1) = T'.pl.psi0 (k + 1) ∧
      (∀ u, Tf.pl.Agrad k u = T'.pl.Agrad k u) ∧ Tf.pl.frakAman k = T'.pl.frakAman k ∧
      Tf.pl.varpiS k = T'.pl.varpiS k ∧
      (∀ u, Tf.pl.slow k u = T'.pl.slow k u) ∧ (∀ s, Tf.pl.ofSlow k s = T'.pl.ofSlow k s) ∧
      (∀ u, Tf.pl.childC k u = T'.pl.childC k u) ∧
      (∀ sv, Evolution.Tower.Crossed Tf.pl k sv ↔ Evolution.Tower.Crossed T'.pl k sv) := by
  have htIn : ∀ m, m ≤ k + 1 → Tf.pl.tIn m = T'.pl.tIn m := fun m hm ↦ ht (m - 1) (by omega)
  have hN : ∀ m, Tf.pl.N m = T'.pl.N m := by
    intro m; unfold Tower.TowerData.N; rw [hbase, hP]
  have hxiN : ∀ m u, Tf.pl.xiN m u = T'.pl.xiN m u := by
    intro m u; unfold Tower.TowerData.xiN; rw [hψ, hX]
  have hgrowth : ∀ m, m ≤ k + 1 → ∀ u, Tf.pl.growth m u = T'.pl.growth m u := by
    intro m hm u; unfold Tower.TowerData.growth; rw [hRhat, htIn m hm]
  have hTheta : ∀ u, Tf.pl.Theta k u = T'.pl.Theta k u := by
    intro u; unfold Tower.TowerData.Theta Tower.TowerData.ramp
    rw [hbase, hgrowth k (by omega), hN, htIn k (by omega), hP]
  have hAgrad : ∀ u, Tf.pl.Agrad k u = T'.pl.Agrad k u := by
    intro u; unfold Tower.TowerData.Agrad Tower.TowerData.xi; rw [hTheta, hN, hxiN]
  have hms1 : Tf.pl.manStart (k + 1) = T'.pl.manStart (k + 1) := by rw [hms]
  have hpsi : Tf.pl.psi0 (k + 1) = T'.pl.psi0 (k + 1) := by unfold Tower.TowerData.psi0; rw [hP]
  have hfrak : Tf.pl.frakAman k = T'.pl.frakAman k := by
    unfold Tower.TowerData.frakAman; rw [hAgrad, hms1]
  have hvarpi : Tf.pl.varpiS k = T'.pl.varpiS k := by
    unfold Tower.TowerData.varpiS; rw [hpsi, hAgrad, hms1]
  have hslow : ∀ u, Tf.pl.slow k u = T'.pl.slow k u := by
    intro u; unfold Tower.TowerData.slow; rw [hpsi, hAgrad, hms1]
  have hofSlow : ∀ s, Tf.pl.ofSlow k s = T'.pl.ofSlow k s := by
    intro s; unfold Tower.TowerData.ofSlow; rw [hms1, hvarpi]
  have hchildC : ∀ u, Tf.pl.childC k u = T'.pl.childC k u := by
    intro u; unfold Tower.TowerData.childC; rw [hpsi, hxiN, hxiN]
  refine ⟨htIn, hpsi, hAgrad, hfrak, hvarpi, hslow, hofSlow, hchildC, fun sv ↦ ?_⟩
  unfold Evolution.Tower.Crossed
  simp only [hpsi, hofSlow, hchildC]

/-- A partial run up to `t_{k+1}` whose landing time is `sv + D` in slow time, after a crossing at
`sv`, is a full stage run. -/
theorem stageSystemR_extend_aux_stageRun {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {pde : PDEIface g κc Pr} {K' : KOp} (T Tf : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (β Λ a : ℝ) (sv : ℝ)
    (hrun : T.IsPartialRun pde K' Tf k c β Λ a (Tf.pl.t (k + 1))) (hϖ : 0 < Tf.pl.varpiS k)
    (hsv : Evolution.Tower.Crossed Tf.pl k sv) (htD : Tf.pl.t (k + 1) = Tf.pl.ofSlow k (sv + c.D))
    (hdsel : Tf.pl.Dsel k = c.D)
    (haP : a = Tf.pl.frakAman k) :
    T.IsStageRun pde K' Tf k c β Λ a := by
  have hrun' := hrun
  obtain ⟨hag, hβ, hst, -, hlt, -, hΛ, haPrev, hpin, hfirst, hout, hwin, hsmooth, hends, hkincont,
      -, hsteer, hreal, hnode, hK⟩ := hrun'
  have hgt : Tf.pl.manStart (k + 1) < Tf.pl.ofSlow k (sv + c.D) := by
    unfold Tower.TowerData.ofSlow
    have := div_pos (show 0 < sv + c.D by linarith [hsv.1, c.pos]) hϖ
    linarith
  have hms : Tf.pl.manStart (k + 1) ≤ Tf.pl.t (k + 1) := by rw [htD]; exact hgt.le
  obtain ⟨ψref, h0, hder, hexc⟩ :=
    stageSystemR_extend_aux_manoeuvre T Tf k c β Λ a (Tf.pl.t (k + 1)) hrun hϖ sv hsv
    (by rw [← htD])
  rw [← htD] at hder hexc
  have hwin' : ∀ t' ∈ Icc (T.pl.t k) (Tf.pl.manStart (k + 1)),
      HasDerivWithinAt Tf.pl.ψ (-(Tf.StrueR k t'))
        (Icc (T.pl.t k) (Tf.pl.manStart (k + 1))) t' := by
    rw [min_eq_right hms] at hwin; exact hwin
  exact ⟨hag, ⟨hlt, by rw [htD]; exact hgt⟩, hβ, hdsel, ⟨hst, haPrev⟩, haP, hΛ, hwin', hpin,
    fun hk' t' ht' ↦ hfirst hk' t' ⟨ht'.1, ht'.2.le.trans hms⟩ ht'.2, hout hms,
      ⟨ψref, h0, hder, hexc⟩,
    hsmooth, hends, hkincont, hsteer, hreal, hnode, hK⟩

end
end EulerBlowup.Ring.Tower
