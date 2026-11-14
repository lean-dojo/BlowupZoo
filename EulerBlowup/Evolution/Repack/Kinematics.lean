/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.HistoryDict

public import EulerBlowup.Evolution.HistoryDict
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
import Mathlib.Topology.Sheaves.Init

/-!
# Kinematic lemmas for repacking a step

Lemmas for `local_step_repack_core`: the two-time flows glue into a cocycle across the old end time,
the conjugated amplitude generator unwinds (`local_step_repack_core_aux_unconj`), and the repacked
tower data satisfy the kinematic clauses of a partial run with a recipe witness for each layer.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer
open BoussinesqBlowup.Evolution.Tower
    (PhaseData PhaseBox pNorm dPu dPC dHold slowOf svOf PsiProf dPsiS dPsiC)

/-- Two-time flows built from an invertible Jacobian `Y` on both sides of `t₀` glue into a
continuous cocycle on `[tIn, τ]`. -/
private theorem local_step_repack_core_aux_cocyGlue (Y : ℝ → (R2 →L[ℝ] R2)) (tIn t₀ τ : ℝ)
    (htI : tIn ≤ t₀) (hτ : t₀ ≤ τ)
    (Phi PhiOld : ℝ → ℝ → (R2 →L[ℝ] R2))
    (hdef : ∀ t s, Phi t s = if t ≤ t₀ ∧ s ≤ t₀ then PhiOld t s
      else (Y (max t tIn)).comp (Ring.inverse (Y (max s tIn))))
    (hold : ∀ s ∈ Icc tIn t₀, ∀ t' ∈ Icc tIn t₀,
      IsUnit (PhiOld s tIn) ∧ PhiOld t' s = (PhiOld t' tIn).comp (Ring.inverse (PhiOld s tIn)))
    (hY : ∀ t ∈ Icc tIn t₀, Y t = PhiOld t tIn)
    (hU : ∀ t ∈ Icc tIn τ, IsUnit (Y t)) (hYc : ContinuousOn Y (Icc tIn τ)) :
    (∀ t ∈ Icc tIn τ, ∀ s ∈ Icc tIn τ, Phi t s = (Y t).comp (Ring.inverse (Y s))) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ Phi q.1 q.2) (Icc tIn τ ×ˢ Icc tIn τ) ∧
    (∀ s ∈ Icc tIn τ, ∀ t' ∈ Icc tIn τ,
      IsUnit (Phi s tIn) ∧ Phi t' s = (Phi t' tIn).comp (Ring.inverse (Phi s tIn))) := by
  have hYY : ∀ t ∈ Icc tIn τ, ∀ s ∈ Icc tIn τ, Phi t s = (Y t).comp (Ring.inverse (Y s)) := by
    intro t ht s hs
    rw [hdef]
    by_cases h : t ≤ t₀ ∧ s ≤ t₀
    · rw [ite_eq_left h, (hold s ⟨hs.1, h.2⟩ t ⟨ht.1, h.1⟩).2, hY t ⟨ht.1, h.1⟩, hY s ⟨hs.1, h.2⟩]
    · rw [ite_eq_right h, max_eq_left ht.1, max_eq_left hs.1]
  have htInI : tIn ∈ Icc tIn τ := ⟨le_rfl, htI.trans hτ⟩
  refine ⟨hYY, ?_, fun s hs t' ht' ↦ ?_⟩
  · exact (Evolution.Tower.oneTime_propagator_continuousOn Y tIn τ hYc hU).congr (fun q hq ↦
        hYY q.1 hq.1 q.2 hq.2)
  · rw [hYY s hs tIn htInI, hYY t' ht' s hs, hYY t' ht' tIn htInI]
    refine ⟨(Evolution.Tower.local_step_repack_core_aux_units _ _ (hU s hs) (hU tIn htInI)).1, ?_⟩
    rw [Evolution.Tower.local_step_repack_core_aux_cocy _ _ _ (hU tIn htInI) (hU s hs)]

/-- A nonvanishing solution of `y' = μ y` on `[a, b]` satisfies `y(t) / y(a) = exp ∫ₐᵗ μ`. -/
private theorem local_step_repack_core_aux_expId (y μ : ℝ → ℝ) (a b : ℝ)
    (hμ : ContinuousOn μ (Icc a b)) (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (μ t * y t) (Icc a b) t)
    (hya : y a ≠ 0) :
    ∀ t ∈ Icc a b, y t / y a = Real.exp (∫ s in a..t, μ s) := by
  have hI : ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ ∫ s in a..τ, μ s) (μ t) (Icc a b) t := by
    intro t ht
    have : Fact (t ∈ Icc a b) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right (a := a) (b := t)
      ((hμ.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
        (s := Icc a b) (t := Icc a b)
      (hμ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hμ.continuousWithinAt ht)
  have hg : ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ y τ * Real.exp (-∫ s in a..τ, μ s)) 0
      (Icc a b) t := by
    intro t ht
    have h := (hy t ht).mul ((hI t ht).neg.exp)
    refine h.congr_deriv ?_
    ring
  have hcont : ContinuousOn (fun τ ↦ y τ * Real.exp (-∫ s in a..τ, μ s)) (Icc a b) :=
    fun t ht ↦ (hg t ht).continuousWithinAt
  intro t ht
  have hc := constant_of_has_deriv_right_zero hcont (fun x hx ↦
    (hg x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl))) t ht
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hc
  rw [div_eq_iff hya, ← hc, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- `proj₁ ⊗ (c e₁)` is `c` times `proj₁ ⊗ e₁`. -/
private theorem local_step_repack_core_aux_diag_smul (c : ℝ) :
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (c • e 1) : R2 →L[ℝ] R2)
      = c • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1) := by
  ext v i
  fin_cases i <;> simp [e]; ring

/-- The derivative of the diagonal map `diag(1, c(u))` is `c'` times `proj₁ ⊗ e₁`. -/
private theorem local_step_repack_core_aux_diag_deriv (cf : ℝ → ℝ) (cf' : ℝ) (s : Set ℝ) (t : ℝ)
    (h : HasDerivWithinAt cf cf' s t) :
    HasDerivWithinAt (fun u ↦ ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (cf u • e 1) : R2 →L[ℝ] R2))
      (cf' • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1)) s t := by
  have h1 :=
    (h.smul_const ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1))).const_add
    ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0))
  have heq : (fun u ↦ ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (cf u • e 1) : R2 →L[ℝ] R2))
      = fun u ↦ (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        cf u • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1) := by
    funext u; rw [local_step_repack_core_aux_diag_smul]
  rw [heq]; exact h1

/-- `diag(1, c) ∘ diag(1, 1/c)` is the identity for `c ≠ 0`. -/
private theorem local_step_repack_core_aux_diag_cancel (c : ℝ) (hc : c ≠ 0) :
    ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (c • e 1) : R2 →L[ℝ] R2).comp
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (c⁻¹ • e 1))
      = ContinuousLinearMap.id ℝ R2 ∧
    ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (c⁻¹ • e 1) : R2 →L[ℝ] R2).comp
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (c • e 1))
      = ContinuousLinearMap.id ℝ R2 := by
  constructor <;> ext v i <;> fin_cases i <;> simp [e] <;> field_simp

/-- Unwinding the conjugation: a propagator of the conjugated ring amplitude generator, conjugated
back by the diagonal maps of the conjugation factor, is the propagator of the original generator. -/
private theorem local_step_repack_core_aux_unconj (σ : ℝ) (ad bd cf mu : ℝ → ℝ)
    (Y : ℝ → (R2 →L[ℝ] R2)) (a b : ℝ)
    (hcf : ∀ t ∈ Icc a b, HasDerivWithinAt cf (mu t * cf t) (Icc a b) t)
    (hcf0 : ∀ t ∈ Icc a b, cf t ≠ 0)
    (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y
      ((Layer.ampGenRing (σ * ad t * cf t) (σ * bd t * (cf t)⁻¹) 0).comp (Y t)) (Icc a b) t)
    (hU : ∀ t ∈ Icc a b, IsUnit (Y t)) :
    Layer.IsLinPropagator (fun t ↦ Layer.ampGenRing (σ * ad t) (σ * bd t) (mu t)) (Icc a b)
      (fun t s ↦ ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
          (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (cf t • e 1) : R2 →L[ℝ] R2).comp
        (((Y t).comp (Ring.inverse (Y s))).comp
          ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
            (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight ((cf s)⁻¹ • e 1)))) := by
  have hinv : ∀ s ∈ Icc a b, (Y s).comp (Ring.inverse (Y s)) = ContinuousLinearMap.id ℝ R2 := by
    intro s hs
    have := Ring.mul_inverse_cancel (Y s) (hU s hs)
    rwa [ContinuousLinearMap.mul_def] at this
  constructor
  · intro s hs
    rw [hinv s hs, ContinuousLinearMap.id_comp]
    exact (local_step_repack_core_aux_diag_cancel (cf s) (hcf0 s hs)).1
  · intro s hs t ht
    have hM := (hY t ht).clm_comp (hasDerivWithinAt_const t (Icc a b)
      ((Ring.inverse (Y s)).comp ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight ((cf s)⁻¹ • e 1))))
    have hD := local_step_repack_core_aux_diag_deriv cf (mu t * cf t) (Icc a b) t (hcf t ht)
    have h := hD.clm_comp hM
    have hshape : (fun u ↦ ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
          (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (cf u • e 1) : R2 →L[ℝ] R2).comp
        (((Y u).comp (Ring.inverse (Y s))).comp
          ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
            (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight ((cf s)⁻¹ • e 1))))
      = fun u ↦ ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
          (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (cf u • e 1) : R2 →L[ℝ] R2).comp
        ((Y u).comp ((Ring.inverse (Y s)).comp
          ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
            (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight ((cf s)⁻¹ • e 1)))) := by rfl
    rw [hshape]
    refine h.congr_deriv ?_
    have hc := hcf0 t ht
    ext1 v
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.add_comp,
      add_zero]
    generalize ((Ring.inverse (Y s)).comp
        ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
            (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight ((cf s)⁻¹ • e 1))) v = w
    generalize (Y t) w = z
    ext i
    fin_cases i <;>
      simp [Layer.ampGenRing, Layer.ampGen, e] <;> field_simp; ring

/-- The kinematic clauses of a partial run for the repacked tower: the flows are cocycles built from
the Jacobians of the solution, which stay invertible on the step. -/
theorem local_step_repack_core_aux_kinClauses {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T T' T'' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (Γ : StepConsts k)
    (t₀ δ' : ℝ) (hδ : 0 < δ') (f : ℝ → E (frameOf T b k pn Γ.box.Tera))
    (ht : ∀ m, m ≤ k → T''.pl.t m = T'.pl.t m) (htT : ∀ m, m ≤ k → T'.pl.t m = T.pl.t m)
    (hT0 : ∀ m, m ≤ k + 1 → 0 ≤ T.pl.tIn m) (hTle : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ t₀)
    (hist : ∀ s ∈ Icc 0 t₀, f s = historyOf T T' b k pn Γ.box.Tera s)
    (hcont : ContinuousOn f (Icc 0 (t₀ + δ')))
    (hmem : ∀ s ∈ Icc 0 (t₀ + δ'), f s ∈ Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀)
    (hkc : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₀, ∀ t' ∈ Icc (T'.pl.tIn m) t₀,
      IsUnit (T'.pl.Phi m s (T'.pl.tIn m)) ∧
      T'.pl.Phi m t' s = (T'.pl.Phi m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Phi m s (T'.pl.tIn m))) ∧
      IsUnit (T'.pl.Rhat m s (T'.pl.tIn m)) ∧
      T'.pl.Rhat m t' s = (T'.pl.Rhat m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Rhat m s (T'.pl.tIn m))))
    (hPhi_le : ∀ m t s, t ≤ t₀ → s ≤ t₀ → T''.pl.Phi m t s = T'.pl.Phi m t s ∧
      T''.pl.Rhat m t s = T'.pl.Rhat m t s)
    (hPhi_f : ∀ (i : Fin (k + 1)) (t s : ℝ), ¬ (t ≤ t₀ ∧ s ≤ t₀) →
      T''.pl.Phi (i.val + 1) t s =
        (YOf (frameOf T b k pn Γ.box.Tera) f i (max t (T.pl.tIn (i.val + 1)))).comp
          (Ring.inverse (YOf (frameOf T b k pn Γ.box.Tera) f i (max s (T.pl.tIn (i.val + 1))))) ∧
      T''.pl.Rhat (i.val + 1) t s =
        (YROf (frameOf T b k pn Γ.box.Tera) f i (max t (T.pl.tIn (i.val + 1)))).comp
          (Ring.inverse (YROf (frameOf T b k pn Γ.box.Tera) f i (max s (T.pl.tIn (i.val + 1)))))) :
    (∀ m, 1 ≤ m → m ≤ k + 1 →
      ContinuousOn (fun q : ℝ × ℝ ↦ T''.pl.Phi m q.1 q.2)
        (Icc (T''.pl.tIn m) (t₀ + δ') ×ˢ Icc (T''.pl.tIn m) (t₀ + δ')) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ T''.pl.Rhat m q.1 q.2)
        (Icc (T''.pl.tIn m) (t₀ + δ') ×ˢ Icc (T''.pl.tIn m) (t₀ + δ')) ∧
      (∀ s ∈ Icc (T''.pl.tIn m) (t₀ + δ'), ∀ t' ∈ Icc (T''.pl.tIn m) (t₀ + δ'),
        IsUnit (T''.pl.Phi m s (T''.pl.tIn m)) ∧
        T''.pl.Phi m t' s = (T''.pl.Phi m t' (T''.pl.tIn m)).comp
          (Ring.inverse (T''.pl.Phi m s (T''.pl.tIn m))) ∧
        IsUnit (T''.pl.Rhat m s (T''.pl.tIn m)) ∧
        T''.pl.Rhat m t' s = (T''.pl.Rhat m t' (T''.pl.tIn m)).comp
          (Ring.inverse (T''.pl.Rhat m s (T''.pl.tIn m))))) ∧
    (∀ (i : Fin (k + 1)), ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
      ∀ s ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
      T''.pl.Phi (i.val + 1) t s = (YOf (frameOf T b k pn Γ.box.Tera) f i t).comp
          (Ring.inverse (YOf (frameOf T b k pn Γ.box.Tera) f i s)) ∧
      T''.pl.Rhat (i.val + 1) t s = (YROf (frameOf T b k pn Γ.box.Tera) f i t).comp
          (Ring.inverse (YROf (frameOf T b k pn Γ.box.Tera) f i s))) ∧
    (∀ (i : Fin (k + 1)), ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
      IsUnit (YOf (frameOf T b k pn Γ.box.Tera) f i t) ∧
      IsUnit (YROf (frameOf T b k pn Γ.box.Tera) f i t)) := by
  have htIn'' : ∀ m, 1 ≤ m → m ≤ k + 1 → T''.pl.tIn m = T.pl.tIn m := by
    intro m hm1 hm
    change T''.pl.t (m - 1) = T.pl.t (m - 1)
    rw [ht (m - 1) (by omega)]; exact htT (m - 1) (by omega)
  have htIn' : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.pl.tIn m = T.pl.tIn m := by
    intro m hm1 hm
    change T'.pl.t (m - 1) = T.pl.t (m - 1)
    exact htT (m - 1) (by omega)
  have hU : ∀ (i : Fin (k + 1)), ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
      IsUnit (YOf (frameOf T b k pn Γ.box.Tera) f i t) ∧
      IsUnit (YROf (frameOf T b k pn Γ.box.Tera) f i t) := by
    intro i t hti
    have hm : i.val + 1 ≤ k + 1 := by omega
    obtain ⟨-, -, -, -, -, hR⟩ := hmem t ⟨(hT0 _ hm).trans hti.1, hti.2⟩
    obtain ⟨-, h1, -, -, h2, -⟩ := hR i
    exact ⟨h1, h2⟩
  have hYc : ∀ (i : Fin (k + 1)), ContinuousOn (fun t ↦ YOf (frameOf T b k pn Γ.box.Tera) f i t)
      (Icc (T.pl.tIn (i.val + 1)) (t₀ + δ')) ∧
      ContinuousOn (fun t ↦ YROf (frameOf T b k pn Γ.box.Tera) f i t)
        (Icc (T.pl.tIn (i.val + 1)) (t₀ + δ')) := by
    intro i
    have hsub : Icc (T.pl.tIn (i.val + 1)) (t₀ + δ') ⊆ Icc 0 (t₀ + δ') :=
      Icc_subset_Icc_left (hT0 _ (by omega))
    have hc5 : ContinuousOn (fun t ↦ ((f t).2.2.2.2.2 i)) (Icc (T.pl.tIn (i.val + 1)) (t₀ + δ')) :=
      ((continuous_apply i).comp_continuousOn
        (continuous_snd.comp_continuousOn
          (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn
          (continuous_snd.comp_continuousOn
            (continuous_snd.comp_continuousOn (hcont.mono hsub)))))))
    exact ⟨continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hc5),
      continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hc5)⟩
  have hY : ∀ (i : Fin (k + 1)), ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) t₀,
      YOf (frameOf T b k pn Γ.box.Tera) f i t = T'.pl.Phi (i.val + 1) t (T'.pl.tIn (i.val + 1)) ∧
      YROf (frameOf T b k pn Γ.box.Tera) f i t =
        T'.pl.Rhat (i.val + 1) t (T'.pl.tIn (i.val + 1)) := by
    intro i t hti
    have hm : i.val + 1 ≤ k + 1 := by omega
    have h := hist t ⟨(hT0 _ hm).trans hti.1, hti.2⟩
    rw [htIn' _ (by omega) hm]
    constructor
    · change ((f t).2.2.2.2.2 i).2.1 = _
      rw [h]; change T'.pl.Phi (i.val + 1) (max t (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) = _
      rw [max_eq_left hti.1]
    · change ((f t).2.2.2.2.2 i).2.2 = _
      rw [h]
      change T'.pl.Rhat (i.val + 1) (max t (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) = _
      rw [max_eq_left hti.1]
  have hglue : ∀ (i : Fin (k + 1)),
      ((∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'), ∀ s ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
          T''.pl.Phi (i.val + 1) t s = (YOf (frameOf T b k pn Γ.box.Tera) f i t).comp
            (Ring.inverse (YOf (frameOf T b k pn Γ.box.Tera) f i s))) ∧
        ContinuousOn (fun q : ℝ × ℝ ↦ T''.pl.Phi (i.val + 1) q.1 q.2)
          (Icc (T.pl.tIn (i.val + 1)) (t₀ + δ') ×ˢ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ')) ∧
        (∀ s ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'), ∀ t' ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
          IsUnit (T''.pl.Phi (i.val + 1) s (T.pl.tIn (i.val + 1))) ∧
          T''.pl.Phi (i.val + 1) t' s = (T''.pl.Phi (i.val + 1) t' (T.pl.tIn (i.val + 1))).comp
            (Ring.inverse (T''.pl.Phi (i.val + 1) s (T.pl.tIn (i.val + 1)))))) ∧
      ((∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'), ∀ s ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
          T''.pl.Rhat (i.val + 1) t s = (YROf (frameOf T b k pn Γ.box.Tera) f i t).comp
            (Ring.inverse (YROf (frameOf T b k pn Γ.box.Tera) f i s))) ∧
        ContinuousOn (fun q : ℝ × ℝ ↦ T''.pl.Rhat (i.val + 1) q.1 q.2)
          (Icc (T.pl.tIn (i.val + 1)) (t₀ + δ') ×ˢ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ')) ∧
        (∀ s ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'), ∀ t' ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
          IsUnit (T''.pl.Rhat (i.val + 1) s (T.pl.tIn (i.val + 1))) ∧
          T''.pl.Rhat (i.val + 1) t' s = (T''.pl.Rhat (i.val + 1) t' (T.pl.tIn (i.val + 1))).comp
            (Ring.inverse (T''.pl.Rhat (i.val + 1) s (T.pl.tIn (i.val + 1)))))) := by
    intro i
    have hm : i.val + 1 ≤ k + 1 := by omega
    have htI := hTle _ hm
    have hkc' := hkc (i.val + 1) (by omega) hm
    rw [htIn' _ (by omega) hm] at hkc'
    constructor
    · refine local_step_repack_core_aux_cocyGlue (fun t ↦ YOf (frameOf T b k pn Γ.box.Tera) f i t)
        (T.pl.tIn (i.val + 1)) t₀ (t₀ + δ') htI (by linarith) (T''.pl.Phi (i.val + 1))
          (T'.pl.Phi (i.val + 1))
        (fun t s ↦ ?_) (fun s hs t' ht' ↦ ⟨(hkc' s hs t' ht').1, (hkc' s hs t' ht').2.1⟩)
        (fun t hti ↦ by rw [(hY i t hti).1, htIn' _ (by omega) hm])
          (fun t hti ↦ (hU i t hti).1) (hYc i).1
      by_cases h : t ≤ t₀ ∧ s ≤ t₀
      · rw [ite_eq_left h]; exact (hPhi_le _ t s h.1 h.2).1
      · rw [ite_eq_right h]; exact (hPhi_f i t s h).1
    · refine local_step_repack_core_aux_cocyGlue (fun t ↦ YROf (frameOf T b k pn Γ.box.Tera) f i t)
        (T.pl.tIn (i.val + 1)) t₀ (t₀ + δ') htI (by linarith) (T''.pl.Rhat (i.val + 1))
          (T'.pl.Rhat (i.val + 1))
        (fun t s ↦ ?_) (fun s hs t' ht' ↦ ⟨(hkc' s hs t' ht').2.2.1, (hkc' s hs t' ht').2.2.2⟩)
        (fun t hti ↦ by rw [(hY i t hti).2, htIn' _ (by omega) hm])
          (fun t hti ↦ (hU i t hti).2) (hYc i).2
      by_cases h : t ≤ t₀ ∧ s ≤ t₀
      · rw [ite_eq_left h]; exact (hPhi_le _ t s h.1 h.2).2
      · rw [ite_eq_right h]; exact (hPhi_f i t s h).2
  refine ⟨fun m hm1 hm ↦ ?_, fun i t hti s hs ↦
      ⟨(hglue i).1.1 t hti s hs, (hglue i).2.1 t hti s hs⟩, hU⟩
  obtain ⟨⟨-, hc1, hk1⟩, ⟨-, hc2, hk2⟩⟩ := hglue ⟨m - 1, by omega⟩
  have hm' : m - 1 + 1 = m := by omega
  simp only [hm'] at hc1 hk1 hc2 hk2
  rw [htIn'' m hm1 hm]
  exact ⟨hc1, hc2, fun s hs t' ht' ↦
      ⟨(hk1 s hs t' ht').1, (hk1 s hs t' ht').2, (hk2 s hs t' ht').1, (hk2 s hs t' ht').2⟩⟩

/-- `σ ampGen a b` is the ring generator `ampGenRing (σ a) (σ b) 0` without drift. -/
private theorem local_step_repack_core_aux_gen0 (σ a b : ℝ) :
    σ • Layer.ampGen a b = Layer.ampGenRing (σ * a) (σ * b) 0 := by
  ext v i
  fin_cases i <;> simp [Layer.ampGen, Layer.ampGenRing, e] <;> ring

/-- The zero presentation realizes to zero swirl and vorticity. -/
theorem local_step_repack_core_aux_realTh_zero (X : ℝ → R2 → ℝ) (N t : ℝ) (x : R2) :
    Layer.Pres2.realTh X N Layer.Pres2.zero t x = 0 ∧
    Layer.Pres2.realOm X N Layer.Pres2.zero t x = 0 := by
  constructor <;> simp [Layer.Pres2.realTh, Layer.Pres2.realOm,
      Layer.Pres2.zero, Analysis.Pres.zero]

/-- A recipe witness for each layer of the repacked tower: the conjugated amplitude propagator
solves the ring amplitude equation with the dressing coefficients and the conjugation factor of the
solution. -/
theorem local_step_repack_core_aux_witness {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (hκ : 0 < κc)
    (T T' T₁ : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (Γ : StepConsts k)
    (t₀ δ' : ℝ) (hδ : 0 < δ') (f : ℝ → E (frameOf T b k pn Γ.box.Tera)) (υ : ℝ → ℝ)
    (i : Fin (k + 1))
    (htIn₁ : T₁.pl.tIn (i.val + 1) = T.pl.tIn (i.val + 1))
    (htIn' : T'.pl.tIn (i.val + 1) = T.pl.tIn (i.val + 1))
    (hT0 : 0 ≤ T.pl.tIn (i.val + 1)) (hTle : T.pl.tIn (i.val + 1) ≤ t₀)
    (hreal : T'.RealisedAtRing Kop χ₀ (i.val + 1) t₀)
    (hP : T'.pl.P (i.val + 1) = (frameOf T b k pn Γ.box.Tera).P (i.val + 1))
    (hist : ∀ s ∈ Icc 0 t₀, f s = historyOf T T' b k pn Γ.box.Tera s)
    (hX_le : ∀ t, t ≤ t₀ → T₁.pl.X (i.val + 1) t = T'.pl.X (i.val + 1) t)
    (hX_f : ∀ t ∈ Ioc t₀ (t₀ + δ'), ∀ x,
      T₁.pl.X (i.val + 1) t x = Analysis.Poly.eval (XtOf (frameOf T b k pn Γ.box.Tera) f i t) x)
    (hYY : ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'), ∀ s ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
      T₁.pl.Phi (i.val + 1) t s = (YOf (frameOf T b k pn Γ.box.Tera) f i t).comp
          (Ring.inverse (YOf (frameOf T b k pn Γ.box.Tera) f i s)) ∧
      T₁.pl.Rhat (i.val + 1) t s = (YROf (frameOf T b k pn Γ.box.Tera) f i t).comp
          (Ring.inverse (YROf (frameOf T b k pn Γ.box.Tera) f i s)))
    (hPhi_le : ∀ t s, t ≤ t₀ → s ≤ t₀ →
      T₁.pl.Phi (i.val + 1) t s = T'.pl.Phi (i.val + 1) t s ∧ T₁.pl.Rhat (i.val + 1) t s =
        T'.pl.Rhat (i.val + 1) t s)
    (hU : ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
      IsUnit (YOf (frameOf T b k pn Γ.box.Tera) f i t) ∧
      IsUnit (YROf (frameOf T b k pn Γ.box.Tera) f i t))
    (hXrow : ∀ t ∈ Icc t₀ (t₀ + δ'), HasDerivWithinAt (XtOf (frameOf T b k pn Γ.box.Tera) f i)
      (Analysis.truncField ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M
        ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f υ (i.val + 1)).U t
        (XtOf (frameOf T b k pn Γ.box.Tera) f i t)) (Icc t₀ (t₀ + δ')) t)
    (hYrow : ∀ t ∈ Icc t₀ (t₀ + δ'), HasDerivWithinAt (YOf (frameOf T b k pn Γ.box.Tera) f i)
      ((fderiv ℝ
        ((bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc
          (recipeOps g Pr κc χ₀ hχ) f υ (i.val + 1)).U t) 0).comp
        (YOf (frameOf T b k pn Γ.box.Tera) f i t)) (Icc t₀ (t₀ + δ')) t)
    (hYRrow : ∀ t ∈ Icc t₀ (t₀ + δ'), HasDerivWithinAt (YROf (frameOf T b k pn Γ.box.Tera) f i)
      ((Layer.ampGenRing
          ((bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc
            (recipeOps g Pr κc χ₀ hχ) f υ (i.val + 1)).toBackground.sigma κc *
            (recipeOps g Pr κc χ₀ hχ).ad ((frameOf T b k pn Γ.box.Tera).P (i.val + 1))
              (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f υ (i.val + 1))
              (kinOf (frameOf T b k pn Γ.box.Tera) f i) t * conjFactor (frameOf T b k pn Γ.box.Tera)
                f (i.val + 1) t)
          ((bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc
            (recipeOps g Pr κc χ₀ hχ) f υ (i.val + 1)).toBackground.sigma κc *
            (recipeOps g Pr κc χ₀ hχ).bd ((frameOf T b k pn Γ.box.Tera).P (i.val + 1))
              (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f υ (i.val + 1))
              (kinOf (frameOf T b k pn Γ.box.Tera) f i) t *
                (conjFactor (frameOf T b k pn Γ.box.Tera) f (i.val + 1) t)⁻¹)
          0).comp (YROf (frameOf T b k pn Γ.box.Tera) f i t)) (Icc t₀ (t₀ + δ')) t)
    (hBgf : ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
      Evolution.BgAgree (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) f υ (i.val + 1)).toBackground
        (T₁.nbg (i.val + 1) (t₀ + δ')).toBackground t ∧
      ∀ s ∈ Icc (T.pl.tIn (i.val + 1)) t,
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc
          (recipeOps g Pr κc χ₀ hχ) f υ (i.val + 1)).xc s =
          (T₁.nbg (i.val + 1) (t₀ + δ')).xc s ∧
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc
          (recipeOps g Pr κc χ₀ hχ) f υ (i.val + 1)).xcdot s =
          (BgR.ofNode (T₁.nbg (i.val + 1) (t₀ + δ'))).xcdot s)
    (hBgOldR : T.pl.tIn (i.val + 1) < t₀ →
      Layer.BgAgreeRing (T'.nbg (i.val + 1) t₀) (T₁.nbg (i.val + 1) (t₀ + δ')) t₀)
    (hfrX : (T'.nbg (i.val + 1) t₀).frame = (T₁.nbg (i.val + 1) (t₀ + δ')).frame ∧
      (T'.nbg (i.val + 1) t₀).Xin = (T₁.nbg (i.val + 1) (t₀ + δ')).Xin)
    (hThxc : ∀ s ∈ Icc (T.pl.tIn (i.val + 1)) t₀, (T'.nbg (i.val + 1) t₀).Th s =
      (T₁.nbg (i.val + 1) (t₀ + δ')).Th s ∧
      (T'.nbg (i.val + 1) t₀).xc s = (T₁.nbg (i.val + 1) (t₀ + δ')).xc s)
    (hvel : ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
      HasDerivWithinAt (fun s ↦ (T₁.nbg (i.val + 1) (t₀ + δ')).rc s)
        ((T₁.nbg (i.val + 1) (t₀ + δ')).mu t * (T₁.nbg (i.val + 1) (t₀ + δ')).rc t)
        (Icc (T.pl.tIn (i.val + 1)) (t₀ + δ')) t)
    (hμc : ContinuousOn (T₁.nbg (i.val + 1) (t₀ + δ')).mu (Icc (T.pl.tIn (i.val + 1)) (t₀ + δ')))
    (hrc : ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'), 0 < (T₁.nbg (i.val + 1) (t₀ + δ')).rc t)
    (hcf : ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
      conjFactor (frameOf T b k pn Γ.box.Tera) f (i.val + 1) t =
        (T₁.nbg (i.val + 1) (t₀ + δ')).rc t / (T₁.nbg (i.val + 1) (t₀ + δ')).rc
          (T.pl.tIn (i.val + 1))) :
    ∃ R : Layer.NodeRecipeKin κc ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M (T₁.nbg
      (i.val + 1) (t₀ + δ')),
      (∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'), ∀ x, R.X t x = T₁.pl.X (i.val + 1) t x) ∧
      (∀ s ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'), ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
        R.Phi t s = T₁.pl.Phi (i.val + 1) t s ∧ R.Rtil t s = T₁.pl.Rhat (i.val + 1) t s) ∧
      (∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
        R.a t = R.a0 t ∧ κc * R.b t = (T₁.nbg (i.val + 1) (t₀ + δ')).kappaC t * R.b0 t) ∧
      Evolution.KinAgree (T.pl.tIn (i.val + 1)) (kinOf (frameOf T b k pn Γ.box.Tera) f i)
        R.kd (t₀ + δ') ∧
      (∀ t ∈ Icc (T.pl.tIn (i.val + 1)) t₀, ∀ x,
        T'.pl.θL (i.val + 1) t (x + T'.nodeRel (i.val + 1) t) =
          Layer.gamLayer Pr ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)) R (T'.pl.N i) t x ∧
        T'.pl.omL (i.val + 1) t (x + T'.nodeRel (i.val + 1) t) =
          Layer.omegaLayerR Pr ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)) R (T'.pl.N i) χ₀ t x ∧
        T'.pl.uL (i.val + 1) t (x + T'.nodeRel (i.val + 1) t) =
          Layer.vLayer Kop Pr ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)) R (T'.pl.N i) χ₀ t x) ∧
      (∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'), ∀ Nprev : ℝ,
        Layer.gamLayer Pr ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)) R Nprev t =
          (recipeOps g Pr κc χ₀ hχ).Gam ((frameOf T b k pn Γ.box.Tera).P (i.val + 1))
            (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f υ (i.val + 1))
            (kinOf (frameOf T b k pn Γ.box.Tera) f i) Nprev t ∧
        Layer.omegaLayerR Pr ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)) R Nprev χ₀ t =
          (recipeOps g Pr κc χ₀ hχ).om ((frameOf T b k pn Γ.box.Tera).P (i.val + 1))
            (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f υ (i.val + 1))
            (kinOf (frameOf T b k pn Γ.box.Tera) f i) Nprev t ∧
        Layer.vLayer Kop Pr ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)) R Nprev χ₀ t =
          KN Kop ((T₁.nbg (i.val + 1) (t₀ + δ')).xc t)
            ((recipeOps g Pr κc χ₀ hχ).om ((frameOf T b k pn Γ.box.Tera).P (i.val + 1))
              (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f υ (i.val + 1))
              (kinOf (frameOf T b k pn Γ.box.Tera) f i) Nprev t)) := by
  set tIn : ℝ := T.pl.tIn (i.val + 1)
  set τ : ℝ := t₀ + δ' with hτdef
  set Bm : Layer.NodeBackground g := T₁.nbg (i.val + 1) (t₀ + δ')
  set B' : Layer.NodeBackground g := T'.nbg (i.val + 1) t₀
  set Bf : BgR g := bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      f υ (i.val + 1)
  have hτ : t₀ ≤ τ := by rw [hτdef]; linarith
  have hBmtIn : Bm.tIn = tIn := htIn₁
  have hB'tIn : B'.tIn = tIn := htIn'
  have hBftIn : Bf.tIn = tIn := by
    change T.pl.tIn (min (i.val + 1) (k + 1)) = tIn; rw [min_eq_left (by omega)]
  have hκ0 : κc ≠ 0 := hκ.ne'
  have hIm : Icc Bm.tIn Bm.τ = Icc tIn τ := by rw [hBmtIn]; rfl
  have hI' : Icc B'.tIn B'.τ = Icc tIn t₀ := by rw [hB'tIn]; rfl
  obtain ⟨R₁, ⟨hX', hPhi', hRtil', -, hex'⟩, hF'gam, hF'om, hF'v, -⟩ := hreal
  simp only [Nat.add_sub_cancel] at hF'gam hF'om hF'v
  generalize hq : T'.pl.P (i.val + 1) = q at R₁ hX' hPhi' hRtil' hex' hF'gam hF'om hF'v hP
  subst hP
  have hexact' : ∀ t ∈ Icc tIn t₀, R₁.ad t = R₁.a0 t ∧ κc * R₁.bd t = B'.kappaC t * R₁.b0 t :=
    fun t ht ↦ hex' t (hI'.symm ▸ ht)
  have hsub0 : tIn = t₀ → (Icc tIn t₀).Subsingleton := fun h ↦ by
    rw [h, Icc_self]; exact subsingleton_singleton
  have triv0 : ∀ {F : ℝ → (R2 →L[ℝ] R2)} {F' : R2 →L[ℝ] R2} {t : ℝ}, tIn = t₀ →
      HasDerivWithinAt F F' (Icc tIn t₀) t :=
    fun h ↦ hasDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivWithinAt.of_subsingleton (hsub0 h))
  have triv0' : ∀ {n : ℕ} {F : ℝ → Analysis.Poly n} {F' : Analysis.Poly n} {t : ℝ}, tIn = t₀ →
      HasDerivWithinAt F F' (Icc tIn t₀) t :=
    fun h ↦ hasDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivWithinAt.of_subsingleton (hsub0 h))
  have hAgOld : tIn < t₀ → ∀ t ∈ Icc tIn t₀, ∀ s ∈ Icc tIn t, B'.Th s = Bm.Th s ∧ B'.U s = Bm.U s ∧
      B'.Om s = Bm.Om s :=
    fun hlt t ht s hs ↦
      let h := (hBgOldR hlt).2.2.2 s
           (by show s ∈ Icc B'.tIn t₀; rw [hB'tIn]; exact ⟨hs.1, hs.2.trans ht.2⟩)
      ⟨h.1, h.2.1, h.2.2.1⟩
  have hAgf : ∀ t ∈ Icc tIn τ, ∀ s ∈ Icc tIn t, Bf.Th s = Bm.Th s ∧ Bf.U s = Bm.U s ∧
      Bf.Om s = Bm.Om s :=
    fun t ht s hs ↦ (hBgf t ht).1.2.2.2 s (by show s ∈ Icc Bf.tIn t; rw [hBftIn]; exact hs)
  have hUold : tIn < t₀ → ∀ t ∈ Icc tIn t₀, B'.U t = Bm.U t :=
    fun hlt t ht ↦ (hAgOld hlt t ht t ⟨ht.1, le_rfl⟩).2.1
  have hThold : ∀ t ∈ Icc tIn t₀, ∀ s ∈ Icc tIn t, B'.Th s = Bm.Th s :=
    fun t ht s hs ↦ (hThxc s ⟨hs.1, hs.2.trans ht.2⟩).1
  have hUf : ∀ t ∈ Icc tIn τ, Bf.U t = Bm.U t := fun t ht ↦ (hAgf t ht t ⟨ht.1, le_rfl⟩).2.1
  have hThf : ∀ t ∈ Icc tIn τ, ∀ s ∈ Icc tIn t, Bf.Th s = Bm.Th s :=
    fun t ht s hs ↦ (hAgf t ht s hs).1
  have hxcold : ∀ t ∈ Icc tIn t₀, B'.xc t = Bm.xc t := fun t ht ↦ (hThxc t ht).2
  have hμold : tIn < t₀ → ∀ t ∈ Icc tIn t₀, B'.mu t = Bm.mu t := fun hlt t ht ↦ by
    have h := (hBgOldR hlt).2.2.2 t (by show t ∈ Icc B'.tIn t₀; rw [hB'tIn]; exact ht)
    unfold Layer.NodeBackground.mu RingGeom.mu RingGeom.rc
    rw [h.2.2.2.1, h.2.2.2.2]
  have hxcf : ∀ t ∈ Icc tIn τ, Bf.xc t = Bm.xc t := fun t ht ↦ ((hBgf t ht).2 t ⟨ht.1, le_rfl⟩).1
  have hfrold : B'.toBackground.frame = Bm.toBackground.frame ∧ B'.toBackground.Xin =
      Bm.toBackground.Xin := hfrX
  have hGold : ∀ t ∈ Icc tIn t₀, B'.G t = Bm.G t := fun t ht ↦ by
    unfold Layer.Background.G; rw [hThold t ht t ⟨ht.1, le_rfl⟩]
  have hGf : ∀ t ∈ Icc tIn τ, Bf.G t = Bm.G t := fun t ht ↦ by
    unfold Layer.Background.G; rw [hThf t ht t ⟨ht.1, le_rfl⟩]
  have hAold : B'.Aflat = Bm.Aflat := by
    unfold Layer.Background.Aflat; rw [hB'tIn, hBmtIn, hGold tIn ⟨le_rfl, hTle⟩]
  have hAf : Bf.Aflat = Bm.Aflat := by
    unfold Layer.Background.Aflat; rw [hBftIn, hBmtIn, hGf tIn ⟨le_rfl, hTle.trans hτ⟩]
  have hσold : B'.sigma κc = Bm.sigma κc := by unfold Layer.Background.sigma; rw [hAold]
  have hσf : Bf.sigma κc = Bm.sigma κc := by unfold Layer.Background.sigma; rw [hAf]
  have hκCold : ∀ t ∈ Icc tIn t₀, B'.kappaC t = Bm.kappaC t := fun t ht ↦ by
    unfold Layer.NodeBackground.kappaC Layer.NodeBackground.GamC Layer.NodeBackground.rc RingGeom.rc
    rw [hThold t ht t ⟨ht.1, le_rfl⟩, hxcold t ht]
  have hκCf : ∀ t ∈ Icc tIn τ, Bf.kappaC t = Bm.kappaC t := fun t ht ↦ by
    unfold BgR.kappaC BgR.GamC BgR.rc Layer.NodeBackground.kappaC Layer.NodeBackground.GamC
        Layer.NodeBackground.rc RingGeom.rc
    rw [hThf t ht t ⟨ht.1, le_rfl⟩, hxcf t ht]
  set Xt'' : ℝ → Analysis.Poly ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M :=
    fun t ↦ if t ≤ t₀ then R₁.Xt t else XtOf (frameOf T b k pn Γ.box.Tera) f i t
  have hXold : ∀ t ∈ Icc tIn t₀, XtOf (frameOf T b k pn Γ.box.Tera) f i t = R₁.Xt t := by
    intro t ht
    have h := hist t ⟨hT0.trans ht.1, ht.2⟩
    change ((f t).2.2.2.2.2 i).1 = _
    rw [h]
    change Analysis.jet ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M
        (T'.pl.X (i.val + 1) (max t (T.pl.tIn (i.val + 1)))) = _
    rw [max_eq_left ht.1,
      show T'.pl.X (i.val + 1) t = Analysis.Poly.eval (R₁.Xt t) from funext fun x ↦
        (hX' t (hI'.symm ▸ ht) x).symm]
    exact Analysis.D3_1_jet_eval _ _
  have hXle : ∀ t, t ≤ t₀ → Xt'' t = R₁.Xt t := fun t h ↦ ite_eq_left h
  have hXge : ∀ t, t₀ ≤ t → tIn ≤ t → Xt'' t = XtOf (frameOf T b k pn Γ.box.Tera) f i t :=
    fun t h h' ↦ by
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [hXle _ le_rfl, hXold _ ⟨h', le_rfl⟩]
    · exact ite_eq_right (not_le.2 hlt)
  have hXkin : ∀ t ∈ Icc tIn τ, XtOf (frameOf T b k pn Γ.box.Tera) f i t = Xt'' t := fun t ht ↦ by
    by_cases h : t ≤ t₀
    · rw [hXle t h, hXold t ⟨ht.1, h⟩]
    · rw [hXge t (not_le.1 h).le ht.1]
  have hsolves : ∀ t ∈ Icc tIn τ,
      HasDerivWithinAt Xt'' (Analysis.truncField ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M
        ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M Bm.U t (Xt'' t)) (Icc tIn τ) t := by
    have hg : ∀ t ∈ Icc tIn t₀,
        HasDerivWithinAt R₁.Xt (Analysis.truncField ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M
          ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M Bm.U t (R₁.Xt t)) (Icc tIn t₀) t := by
      intro t ht
      rcases eq_or_lt_of_le hTle with hdeg | hlt
      · exact triv0' hdeg
      have h := R₁.phase.solves t (hI'.symm ▸ ht)
      rw [hI'] at h
      rwa [Evolution.Tower.local_step_repack_core_aux_truncField _ _ B'.U Bm.U
          t _ (hUold hlt t ht)] at h
    have hh : ∀ t ∈ Icc t₀ τ,
        HasDerivWithinAt (XtOf (frameOf T b k pn Γ.box.Tera) f i)
        (Analysis.truncField ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M
          ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M Bm.U t
          (XtOf (frameOf T b k pn Γ.box.Tera) f i t)) (Icc t₀ τ) t := by
      intro t ht
      have h := hXrow t ht
      rwa [Evolution.Tower.local_step_repack_core_aux_truncField _ _ Bf.U Bm.U t _
          (hUf t ⟨hTle.trans ht.1, ht.2⟩)] at h
    have hglue := Evolution.Tower.glue_hasDerivWithinAt_Icc R₁.Xt
        (XtOf (frameOf T b k pn Γ.box.Tera) f i) Xt''
      (fun t ↦ Analysis.truncField ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M
        ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M Bm.U t (R₁.Xt t)) (fun t ↦
        Analysis.truncField ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M
        ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M Bm.U t
        (XtOf (frameOf T b k pn Γ.box.Tera) f i t))
      hTle hτ hg hh (hXold t₀ ⟨hTle, le_rfl⟩).symm (by rw [hXold t₀ ⟨hTle, le_rfl⟩])
      (fun t ht ↦ hXle t ht) (fun t ht ↦ ite_eq_right (not_le.2 ht))
    intro t ht
    refine (hglue t ht).congr_deriv ?_
    by_cases h : t ≤ t₀
    · simp only [ite_eq_left h, hXle t h]
    · simp only [ite_eq_right h, hXge t (not_le.1 h).le ht.1]
  have hphase : Layer.IsTransportedPhase Bm.toBackground
      ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M Xt'' := by
    refine ⟨?_, ?_⟩
    · show Analysis.SolvesTrunc ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M
          ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M Bm.U (Icc Bm.tIn Bm.τ) Xt''
      rw [hIm]; exact hsolves
    · show Xt'' Bm.tIn = Layer.phaseDatum Bm.toBackground
          ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M
      rw [hBmtIn, hXle tIn hTle]
      have h := R₁.phase.datum
      rw [hB'tIn] at h
      rw [h]; unfold Layer.phaseDatum Layer.Background.seedDir Layer.Background.e1'
          Layer.Background.e2'
      rw [hfrold.1, hfrold.2]
  set Y : ℝ → (R2 →L[ℝ] R2) := fun t ↦ YOf (frameOf T b k pn Γ.box.Tera) f i (max t tIn) with hYdef
  have hYera : ∀ t ∈ Icc tIn τ, Y t = YOf (frameOf T b k pn Γ.box.Tera) f i t := fun t ht ↦ by
    simp only [hYdef, max_eq_left ht.1]
  have htInI' : tIn ∈ Icc B'.tIn B'.τ := by rw [hI']; exact ⟨le_rfl, hTle⟩
  have hYold : ∀ t ∈ Icc tIn t₀, YOf (frameOf T b k pn Γ.box.Tera) f i t = R₁.Phi t tIn := by
    intro t ht
    have h := hist t ⟨hT0.trans ht.1, ht.2⟩
    change ((f t).2.2.2.2.2 i).2.1 = _
    rw [h, hPhi' tIn htInI' t (hI'.symm ▸ ht)]
    change T'.pl.Phi (i.val + 1) (max t (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) = _
    rw [max_eq_left ht.1]
  have hUY : ∀ t ∈ Icc tIn τ, IsUnit (Y t) := fun t ht ↦ by rw [hYera t ht]; exact (hU t ht).1
  have hDold : tIn < t₀ → ∀ t ∈ Icc tIn t₀, B'.D t = Bm.D t := fun hlt t ht ↦ by
    unfold Layer.Background.D; rw [hUold hlt t ht]
  have hDf : ∀ t ∈ Icc tIn τ, fderiv ℝ (Bf.U t) 0 = Bm.D t := fun t ht ↦ by
    unfold Layer.Background.D; rw [hUf t ht]
  have hYode : ∀ t ∈ Icc tIn τ, HasDerivWithinAt Y ((Bm.D t).comp (Y t)) (Icc tIn τ) t := by
    have hg : ∀ t ∈ Icc tIn t₀, HasDerivWithinAt Y ((Bm.D t).comp (Y t)) (Icc tIn t₀) t := by
      intro t ht
      rcases eq_or_lt_of_le hTle with hdeg | hlt
      · exact triv0 hdeg
      have h := R₁.flow.eqn tIn htInI' t (hI'.symm ▸ ht)
      rw [hI', hDold hlt t ht] at h
      have hYt : Y t = R₁.Phi t tIn := by rw [hYera t ⟨ht.1, ht.2.trans hτ⟩, hYold t ht]
      rw [hYt]
      exact h.congr (fun s hs ↦ by rw [hYera s ⟨hs.1, hs.2.trans hτ⟩, hYold s hs]) hYt
    have hh : ∀ t ∈ Icc t₀ τ, HasDerivWithinAt Y ((Bm.D t).comp (Y t)) (Icc t₀ τ) t := by
      intro t ht
      have h := hYrow t ht
      have ht' : t ∈ Icc tIn τ := ⟨hTle.trans ht.1, ht.2⟩
      rw [hDf t ht'] at h
      rw [hYera t ht']
      exact h.congr (fun s hs ↦ hYera s ⟨hTle.trans hs.1, hs.2⟩) (hYera t ht')
    have hglue := Evolution.Tower.glue_hasDerivWithinAt_Icc Y Y Y (fun t ↦ (Bm.D t).comp (Y t))
      (fun t ↦ (Bm.D t).comp (Y t)) hTle hτ hg hh rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    intro t ht
    refine (hglue t ht).congr_deriv ?_
    split <;> rfl
  have hflowP := (Evolution.Tower.oneTime_propagator (fun t ↦ Bm.D t) Y tIn τ hYode hUY).1
  set ad'' : ℝ → ℝ := fun t ↦ Layer.aCoef Bm.toBackground Xt'' t
  set bd'' : ℝ → ℝ := fun t ↦ Bm.kappaC t / κc * Layer.bCoef Xt'' t with hbd''
  set cf : ℝ → ℝ := conjFactor (frameOf T b k pn Γ.box.Tera) f (i.val + 1)
  have hrc0 : Bm.rc tIn ≠ 0 := (hrc tIn ⟨le_rfl, hTle.trans hτ⟩).ne'
  have hcfpos : ∀ t ∈ Icc tIn τ, 0 < cf t := fun t ht ↦ by
    rw [hcf t ht]; exact div_pos (hrc t ht) (hrc tIn ⟨le_rfl, hTle.trans hτ⟩)
  have hcf' : ∀ t ∈ Icc tIn τ, HasDerivWithinAt cf (Bm.mu t * cf t) (Icc tIn τ) t := by
    intro t ht
    have h := (hvel t ht).div_const (Bm.rc tIn)
    rw [hcf t ht, ← mul_div_assoc]
    exact h.congr (fun s hs ↦ hcf s hs) (hcf t ht)
  have hexp : ∀ t ∈ Icc tIn τ, Real.exp (Bm.imu t) = cf t := by
    intro t ht
    have h := local_step_repack_core_aux_expId Bm.rc Bm.mu tIn τ hμc hvel hrc0 t ht
    rw [hcf t ht, h]
    unfold Layer.NodeBackground.imu; rw [hBmtIn]
  have himuold : ∀ t ∈ Icc tIn t₀, B'.imu t = Bm.imu t := by
    intro t ht
    change (∫ s in B'.tIn..t, B'.mu s) = ∫ s in Bm.tIn..t, Bm.mu s
    rw [hB'tIn, hBmtIn]
    rcases eq_or_lt_of_le hTle with hdeg | hlt
    · have : t = tIn := le_antisymm (hdeg ▸ ht.2) ht.1
      rw [this, intervalIntegral.integral_same, intervalIntegral.integral_same]
    refine intervalIntegral.integral_congr fun s hs ↦ hμold hlt s ?_
    rw [Set.uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hexpold : ∀ t ∈ Icc tIn t₀, Real.exp (B'.imu t) = cf t := fun t ht ↦ by
    rw [himuold t ht]; exact hexp t ⟨ht.1, ht.2.trans hτ⟩
  have hxi_old : ∀ t ∈ Icc tIn t₀, Layer.xiN R₁.Xt t = Layer.xiN Xt'' t := fun t ht ↦ by
    unfold Layer.xiN; rw [hXle t ht.2]
  have hxi_f : ∀ t ∈ Icc tIn τ, Layer.xiN (XtOf (frameOf T b k pn Γ.box.Tera) f i) t =
      Layer.xiN Xt'' t := fun t ht ↦ by
    unfold Layer.xiN; rw [hXkin t ht]
  have hadold : ∀ t ∈ Icc tIn t₀, R₁.ad t = ad'' t := by
    intro t ht
    rw [(hexact' t ht).1]
    change Layer.aCoef B'.toBackground R₁.Xt t = Layer.aCoef Bm.toBackground Xt'' t
    unfold Layer.aCoef; rw [hxi_old t ht, hGold t ht, hAold]
  have hbdold : ∀ t ∈ Icc tIn t₀, R₁.bd t = bd'' t := by
    intro t ht
    have h := (hexact' t ht).2
    have h' : R₁.bd t = B'.kappaC t * R₁.b0 t / κc := by
      rw [← h]; field_simp
    rw [h', hκCold t ht]
    change Bm.kappaC t * Layer.bCoef R₁.Xt t / κc = Bm.kappaC t / κc * Layer.bCoef Xt'' t
    unfold Layer.bCoef; rw [hxi_old t ht]; ring
  have hadf : ∀ t ∈ Icc tIn τ,
      (recipeOps g Pr κc χ₀ hχ).ad ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)) Bf
      (kinOf (frameOf T b k pn Γ.box.Tera) f i) t = ad'' t := by
    intro t ht
    change Layer.aCoef Bf.toBackground (XtOf (frameOf T b k pn Γ.box.Tera) f i) t =
        Layer.aCoef Bm.toBackground Xt'' t
    unfold Layer.aCoef; rw [hxi_f t ht, hGf t ht, hAf]
  have hbdf : ∀ t ∈ Icc tIn τ,
      (recipeOps g Pr κc χ₀ hχ).bd ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)) Bf
      (kinOf (frameOf T b k pn Γ.box.Tera) f i) t = bd'' t := by
    intro t ht
    change Layer.bCoef (XtOf (frameOf T b k pn Γ.box.Tera) f i) t * (Bf.kappaC t / κc) =
        Bm.kappaC t / κc * Layer.bCoef Xt'' t
    unfold Layer.bCoef; rw [hxi_f t ht, hκCf t ht]; ring
  set YR : ℝ → (R2 →L[ℝ] R2) :=
    fun t ↦ YROf (frameOf T b k pn Γ.box.Tera) f i (max t tIn) with hYRdef
  have hYRera : ∀ t ∈ Icc tIn τ, YR t = YROf (frameOf T b k pn Γ.box.Tera) f i t := fun t ht ↦ by
    simp only [hYRdef, max_eq_left ht.1]
  have hYRold : ∀ t ∈ Icc tIn t₀, YROf (frameOf T b k pn Γ.box.Tera) f i t = R₁.Rtil t tIn := by
    intro t ht
    have h := hist t ⟨hT0.trans ht.1, ht.2⟩
    change ((f t).2.2.2.2.2 i).2.2 = _
    rw [h, hRtil' tIn htInI' t (hI'.symm ▸ ht)]
    change T'.pl.Rhat (i.val + 1) (max t (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) = _
    rw [max_eq_left ht.1]
  have hUYR : ∀ t ∈ Icc tIn τ, IsUnit (YR t) := fun t ht ↦ by rw [hYRera t ht]; exact (hU t ht).2
  have hμcold : ContinuousOn B'.mu (Icc B'.tIn B'.τ) := by
    rw [hI']
    rcases eq_or_lt_of_le hTle with hdeg | hlt
    · rw [hdeg, Icc_self]; exact continuousOn_singleton _ _
    exact (hμc.mono (Icc_subset_Icc_right hτ)).congr fun t ht ↦ hμold hlt t ht
  have hgenold : ∀ t ∈ Icc tIn t₀, B'.sigma κc • Layer.ampGen (R₁.ac t) (R₁.bc t) =
      Layer.ampGenRing (Bm.sigma κc * ad'' t * cf t) (Bm.sigma κc * bd'' t * (cf t)⁻¹) 0 := by
    intro t ht
    rw [local_step_repack_core_aux_gen0, hσold]
    unfold Layer.NodeRecipeKin.ac Layer.NodeRecipeKin.bc
    rw [hadold t ht, hbdold t ht, Real.exp_neg, hexpold t ht]
    simp only [mul_assoc]
  have hgenf : ∀ t ∈ Icc tIn τ,
      Layer.ampGenRing (Bf.sigma κc * (recipeOps g Pr κc χ₀ hχ).ad
        ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)) Bf
          (kinOf (frameOf T b k pn Γ.box.Tera) f i) t * cf t)
        (Bf.sigma κc * (recipeOps g Pr κc χ₀ hχ).bd ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)) Bf
          (kinOf (frameOf T b k pn Γ.box.Tera) f i) t * (cf t)⁻¹) 0 =
      Layer.ampGenRing (Bm.sigma κc * ad'' t * cf t) (Bm.sigma κc * bd'' t * (cf t)⁻¹) 0 := by
    intro t ht; rw [hσf, hadf t ht, hbdf t ht]
  have hYRode : ∀ t ∈ Icc tIn τ, HasDerivWithinAt YR
      ((Layer.ampGenRing (Bm.sigma κc * ad'' t * cf t) (Bm.sigma κc * bd'' t * (cf t)⁻¹) 0).comp
        (YR t)) (Icc tIn τ) t := by
    have hg : ∀ t ∈ Icc tIn t₀, HasDerivWithinAt YR
        ((Layer.ampGenRing (Bm.sigma κc * ad'' t * cf t) (Bm.sigma κc * bd'' t * (cf t)⁻¹) 0).comp
          (YR t)) (Icc tIn t₀) t := by
      intro t ht
      have h := (Layer.Rtil_prop R₁ hμcold).eqn tIn htInI' t (hI'.symm ▸ ht)
      rw [hI'] at h
      simp only [] at h
      rw [hgenold t ht] at h
      have hYt : YR t = R₁.Rtil t tIn := by rw [hYRera t ⟨ht.1, ht.2.trans hτ⟩, hYRold t ht]
      rw [hYt]
      exact h.congr (fun s hs ↦ by rw [hYRera s ⟨hs.1, hs.2.trans hτ⟩, hYRold s hs]) hYt
    have hh : ∀ t ∈ Icc t₀ τ, HasDerivWithinAt YR
        ((Layer.ampGenRing (Bm.sigma κc * ad'' t * cf t) (Bm.sigma κc * bd'' t * (cf t)⁻¹) 0).comp
          (YR t)) (Icc t₀ τ) t := by
      intro t ht
      have ht' : t ∈ Icc tIn τ := ⟨hTle.trans ht.1, ht.2⟩
      have h := hYRrow t ht
      rw [hgenf t ht'] at h
      rw [hYRera t ht']
      exact h.congr (fun s hs ↦ hYRera s ⟨hTle.trans hs.1, hs.2⟩) (hYRera t ht')
    have hglue := Evolution.Tower.glue_hasDerivWithinAt_Icc YR YR YR
      (fun t ↦
        (Layer.ampGenRing (Bm.sigma κc * ad'' t * cf t)
          (Bm.sigma κc * bd'' t * (cf t)⁻¹) 0).comp (YR t))
      (fun t ↦
        (Layer.ampGenRing (Bm.sigma κc * ad'' t * cf t)
          (Bm.sigma κc * bd'' t * (cf t)⁻¹) 0).comp (YR t))
      hTle hτ hg hh rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    intro t ht
    refine (hglue t ht).congr_deriv ?_
    split <;> rfl
  have hpropP := local_step_repack_core_aux_unconj (Bm.sigma κc) ad'' bd'' cf Bm.mu YR tIn τ hcf'
    (fun t ht ↦ (hcfpos t ht).ne') hYRode hUYR
  let R : Layer.NodeRecipeKin κc ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M Bm :=
    { Xt := Xt'', Phi := fun t s ↦ (Y t).comp (Ring.inverse (Y s)), ad := ad'', bd := bd'',
      Rhat := fun t s ↦ ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
          (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (cf t • e 1) : R2 →L[ℝ] R2).comp
        (((YR t).comp (Ring.inverse (YR s))).comp
          ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
            (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight ((cf s)⁻¹ • e 1))),
      phase := hphase,
      flow := by show Layer.IsLinPropagator _ (Icc Bm.tIn Bm.τ) _; rw [hIm]; exact hflowP,
      prop := by show Layer.IsLinPropagator _ (Icc Bm.tIn Bm.τ) _; rw [hIm]; exact hpropP }
  have hKA : ∀ t ∈ Icc tIn τ,
      Evolution.KinAgree tIn (kinOf (frameOf T b k pn Γ.box.Tera) f i) R.kd t := by
    intro t ht
    refine ⟨fun s hs ↦ hXkin s ⟨hs.1, hs.2.trans ht.2⟩, fun s hs s' hs' ↦ ⟨?_, ?_⟩⟩
    · change (YOf (frameOf T b k pn Γ.box.Tera) f i s).comp
          (Ring.inverse (YOf (frameOf T b k pn Γ.box.Tera) f i s')) =
        (Y s).comp (Ring.inverse (Y s'))
      rw [hYera s ⟨hs.1, hs.2.trans ht.2⟩, hYera s' ⟨hs'.1, hs'.2.trans ht.2⟩]
    · change (conjDiag (frameOf T b k pn Γ.box.Tera) f (i.val + 1) s).comp
          (((YROf (frameOf T b k pn Γ.box.Tera) f i s).comp
            (Ring.inverse (YROf (frameOf T b k pn Γ.box.Tera) f i s'))).comp
            (conjDiagInv (frameOf T b k pn Γ.box.Tera) f (i.val + 1) s')) = R.Rhat s s'
      rw [← hYRera s ⟨hs.1, hs.2.trans ht.2⟩, ← hYRera s' ⟨hs'.1, hs'.2.trans ht.2⟩]
      rfl
  have hDA : ∀ t ∈ Icc tIn τ,
      DataAgreeR Bf (BgR.ofNode Bm) (kinOf (frameOf T b k pn Γ.box.Tera) f i) R.kd t := by
    intro t ht
    refine ⟨(hBgf t ht).1, ?_, fun s hs ↦ ?_⟩
    · show Evolution.KinAgree Bf.tIn _ _ t; rw [hBftIn]; exact hKA t ht
    · have hs' : s ∈ Icc tIn t := by rw [hBftIn] at hs; exact hs
      exact (hBgf t ht).2 s hs'
  have hKAR : Layer.KinAgreeRing R₁ R t₀ := by
    refine ⟨fun s hs ↦ ?_, fun s hs s' hs' ↦ ?_⟩
    · rw [hB'tIn] at hs
      exact ⟨(hXle s hs.2).symm, hadold s hs, hbdold s hs⟩
    · rw [hB'tIn] at hs hs'
      have hsE : s ∈ Icc tIn τ := ⟨hs.1, hs.2.trans hτ⟩
      have hs'E : s' ∈ Icc tIn τ := ⟨hs'.1, hs'.2.trans hτ⟩
      constructor
      · change R₁.Phi s s' = (Y s).comp (Ring.inverse (Y s'))
        rw [hPhi' s' (hI'.symm ▸ hs') s (hI'.symm ▸ hs), ← (hPhi_le s s' hs.2 hs'.2).1,
            (hYY s hsE s' hs'E).1,
          hYera s hsE, hYera s' hs'E]
      · have hRt : R₁.Rtil s s' = (YR s).comp (Ring.inverse (YR s')) := by
          rw [hRtil' s' (hI'.symm ▸ hs') s (hI'.symm ▸ hs), ← (hPhi_le s s' hs.2 hs'.2).2,
              (hYY s hsE s' hs'E).2,
            hYRera s hsE, hYRera s' hs'E]
        have hc1 := (local_step_repack_core_aux_diag_cancel (cf s) (hcfpos s hsE).ne').1
        have hc2 := (local_step_repack_core_aux_diag_cancel (cf s') (hcfpos s' hs'E).ne').1
        change R₁.Rhat s s' = ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
            (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (cf s • e 1) :
              R2 →L[ℝ] R2).comp
          (((YR s).comp (Ring.inverse (YR s'))).comp
            ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
              (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight ((cf s')⁻¹ • e 1)))
        rw [← hRt]
        have he1 : Real.exp ((T'.nbg (i.val + 1) t₀).imu s) = cf s := hexpold s hs
        have he2 : Real.exp ((T'.nbg (i.val + 1) t₀).imu s') = cf s' := hexpold s' hs'
        ext1 v
        simp only [Layer.NodeRecipeKin.Rtil, Real.exp_neg, he1, he2, ContinuousLinearMap.comp_apply]
        have h2 := DFunLike.congr_fun hc2 v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
        rw [h2]
        have h1 := DFunLike.congr_fun hc1 ((R₁.Rhat s s') v)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
        exact h1.symm
  refine ⟨R, fun t ht x ↦ ?_, fun s hs t ht ↦ ⟨?_, ?_⟩, fun t _ ↦
      ⟨rfl, ?_⟩, hKA τ ⟨hTle.trans hτ, le_rfl⟩,
    fun t ht x ↦ ?_, fun t ht Nprev ↦ ?_⟩
  · change Analysis.Poly.eval (Xt'' t) x = _
    by_cases h : t ≤ t₀
    · rw [hXle t h, hX_le t h, ← hX' t (by rw [htIn']; exact ⟨ht.1, h⟩) x]; rfl
    · rw [hXge t (not_le.1 h).le ht.1, hX_f t ⟨not_le.1 h, ht.2⟩ x]
  · change (Y t).comp (Ring.inverse (Y s)) = _
    rw [hYera t ht, hYera s hs, (hYY t ht s hs).1]
  · rw [(hYY t ht s hs).2, ← hYRera t ht, ← hYRera s hs]
    have hc1 := (local_step_repack_core_aux_diag_cancel (cf t) (hcfpos t ht).ne').2
    have hc2 := (local_step_repack_core_aux_diag_cancel (cf s) (hcfpos s hs).ne').2
    ext1 v
    simp only [Layer.NodeRecipeKin.Rtil, Real.exp_neg, hexp t ht, hexp s hs,
        ContinuousLinearMap.comp_apply]
    change ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
          (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight ((cf t)⁻¹ • e 1) : R2 →L[ℝ] R2)
        ((((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
          (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (cf t • e 1) : R2 →L[ℝ] R2).comp
          (((YR t).comp (Ring.inverse (YR s))).comp
            ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
              (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight ((cf s)⁻¹ • e 1))))
          (((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
            (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (cf s • e 1) :
              R2 →L[ℝ] R2) v)) =
      ((YR t).comp (Ring.inverse (YR s))) v
    have h1 := DFunLike.congr_fun hc2 v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    simp only [ContinuousLinearMap.comp_apply, h1]
    have h2 := DFunLike.congr_fun hc1 (((YR t).comp (Ring.inverse (YR s))) v)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
    exact h2
  · change κc * bd'' t = Bm.kappaC t * Layer.bCoef Xt'' t
    simp only [hbd'']; field_simp
  · have ht' : t ∈ Icc (T'.pl.tIn (i.val + 1)) t₀ := by rw [htIn']; exact ht
    rcases eq_or_lt_of_le hTle with hdeg | hlt
    · have htt : t = tIn := le_antisymm (hdeg ▸ ht.2) ht.1
      obtain ⟨g1, -, -, o1, v1⟩ :=
        Layer.layer_vanishes_at_insertion_ring Kop hK Pr
            ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)) R₁
        (T'.pl.N i) χ₀
      obtain ⟨g2, -, -, o2, v2⟩ :=
        Layer.layer_vanishes_at_insertion_ring Kop hK Pr
            ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)) R
        (T'.pl.N i) χ₀
      rw [hB'tIn] at g1 o1 v1
      rw [hBmtIn] at g2 o2 v2
      subst htt
      refine ⟨?_, ?_, ?_⟩
      · rw [hF'gam tIn ht' (x + T'.nodeRel (i.val + 1) tIn), g1, g2]; rfl
      · rw [hF'om tIn ht' (x + T'.nodeRel (i.val + 1) tIn), o1, o2]; rfl
      · rw [hF'v tIn ht' (x + T'.nodeRel (i.val + 1) tIn), v1, v2]; rfl
    obtain ⟨hg, -, -, ho, hv, -, -⟩ :=
      Layer.layer_causal_congr Kop Pr ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)) R₁ R
      (T'.pl.N i) χ₀ t₀ (hBgOldR hlt) hKAR (by rw [hB'tIn]; exact hTle) t (by rw [hB'tIn]; exact ht)
    refine ⟨?_, ?_, ?_⟩
    · rw [hF'gam t ht' (x + T'.nodeRel (i.val + 1) t), add_sub_cancel_right, hg]
    · rw [hF'om t ht' (x + T'.nodeRel (i.val + 1) t), add_sub_cancel_right, ho]
    · rw [hF'v t ht' (x + T'.nodeRel (i.val + 1) t), add_sub_cancel_right, hv]
  · obtain ⟨hG, hO, hV⟩ := runRealised_of_realisedAtRing_aux_kd Kop Pr
        ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)) χ₀ R Nprev t
    obtain ⟨hcG, hcO, -, -⟩ :=
      raw_causal g Pr κc χ₀ ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)) Bf (BgR.ofNode Bm)
      (kinOf (frameOf T b k pn Γ.box.Tera) f i) R.kd Nprev t (by rw [hBftIn]; exact hBmtIn.symm)
      (by rw [hBftIn]; exact ht.1) (hDA t ht)
    refine ⟨?_, ?_, ?_⟩
    · rw [hG]; exact hcG.symm
    · rw [hO]; exact hcO.symm
    · rw [hV, ← hcO]; rfl

end Evolution
end Ring
end EulerBlowup
