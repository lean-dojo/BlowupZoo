/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Weak.StatementsTime
public import PDE.Analysis.Calculus.ContDiff
public import PDE.Analysis.MeasureTheory.Integral
public import PDE.Analysis.Topology.Compactness

/-!
# A function whose weak derivative is known is its primitive up to a constant

A weak form in time says `∫ θ' a = ∫ θ b` for every test function `θ`, and comparing two times needs
the lemma of du Bois-Reymond. `Breakdown.WeakProfile.constOfWeakDeriv_holds` proves it: if `a`, `b`
are integrable on `(l, r)` and the identity holds for all smooth `θ` with compact support in
`(l, r)`, then `a t = c - ∫ τ in l..t, b τ` for a constant `c` and almost every `t` there. The
proposition `GoodTimes` has it as a hypothesis, and `NavierStokes.Unforced.Weak.Main` and
`NavierStokes.Unforced.CertCell.TraceHeight` use the theorem.

## Motivation

The weak form of an evolution equation says `∫ θ' a = ∫ θ b` for all test functions `θ` of time.
To pass to a statement between two times one needs the lemma of du Bois-Reymond: `a` equals a
constant minus the primitive of `b` almost everywhere. This module proves it. It serves the
step from a weak profile to an orbit, for the breakdown on `ℝ³` from a weak profile
(question `unforced`); the cell layer uses it as well.

## The idea

Let `B(t) = ∫ₗᵗ b`. For a test function `θ` supported in `(l, r)`, integration by parts gives
`∫ θ' B = -∫ θ b`, so `∫ θ' (a + B) = 0` for all such `θ`. A smooth function `k` with compact
support in `(l, r)` and zero mean is the derivative of a test function, its primitive. Hence
`a + B` is orthogonal to all test functions of zero mean, and a locally integrable function with
this property is constant almost everywhere.

## Main results

* **general lemma** `Breakdown.WeakProfile.constOfWeakDeriv_holds`: let `a`, `b` be integrable on
  `(l, r)`, `l < r`, with `∫ θ'(t) a(t) dt = ∫ θ(t) b(t) dt` for every smooth `θ` with compact
  support in `(l, r)`. Then there is a constant `c` with `a(t) = c - ∫ₗᵗ b` for almost every `t`
  in `(l, r)`. This is the proposition `ConstOfWeakDeriv`.

## Relations

Uses the proposition `Breakdown.WeakProfile.ConstOfWeakDeriv` of
`NavierStokes.Unforced.Weak.StatementsTime`. Used by `NavierStokes.Unforced.Weak.Main` (through
`Breakdown.WeakProfile.goodTimes_holds`), `NavierStokes.Unforced.CertCell.StripTraceParts`,
`NavierStokes.Unforced.CertCell.TraceHeight` and `NavierStokes.Unforced.CertTorus.TopStatements`.

The module uses the shared lemmas `PDE.Analysis.integral_deriv_mul_primitive` of
`PDE.Analysis.MeasureTheory.Integral`, `PDE.Analysis.contDiff_and_hasCompactSupport_primitive` of
`PDE.Analysis.Calculus.ContDiff`, `PDE.Analysis.exists_subset_Ioo_of_isCompact_subset_Ioo` of
`PDE.Analysis.Topology.Compactness`, and `PDE.Analysis.integral_Ici_deriv_of_hasCompactSupport` of
`PDE.Analysis.MeasureTheory.IntervalIntegral`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.WeakProfile

namespace Internal

end Internal

open Internal

/-- Let `a`, `b` be integrable on `(l, r)`, `l < r`, with `∫ θ'(t) a(t) dt = ∫ θ(t) b(t) dt` for
every smooth `θ` with compact support in `(l, r)`. Then there is a constant `c` with
`a(t) = c - ∫ₗᵗ b` for almost every `t` in `(l, r)`. This is the proposition `ConstOfWeakDeriv`. -/
theorem constOfWeakDeriv_holds : ConstOfWeakDeriv := by
  intro a b l r hlr ha hb hab
  set at' : ℝ → ℝ := Set.indicator (Ioo l r) a with hat
  set bt : ℝ → ℝ := Set.indicator (Ioo l r) b with hbt
  have hai : Integrable at' := ha.integrable_indicator measurableSet_Ioo
  have hbi : Integrable bt := hb.integrable_indicator measurableSet_Ioo
  have hbl : ∀ τ, τ ≤ l → bt τ = 0 := fun τ hτ =>
    Set.indicator_of_notMem (fun h => by linarith [h.1]) _
  set F : ℝ → ℝ := fun t => ∫ τ in l..t, bt τ with hF
  have hFc : Continuous F :=
    intervalIntegral.continuous_primitive (fun _ _ => hbi.intervalIntegrable) l
  have zero_out : ∀ θ : ℝ → ℝ, tsupport θ ⊆ Ioo l r → ∀ t, t ∉ Ioo l r → θ t = 0 :=
    fun θ h t ht => image_eq_zero_of_notMem_tsupport (fun h' => ht (h h'))
  have int_A : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      Integrable (fun t => φ t * (at' t + F t)) := by
    intro φ hφ hφc
    obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
    have h1 : Integrable (fun t => φ t * at' t) :=
      hai.bdd_mul hφ.aestronglyMeasurable (Eventually.of_forall hC)
    have h2 : Integrable (fun t => φ t * F t) :=
      (hφ.mul hFc).integrable_of_hasCompactSupport hφc.mul_right
    refine (h1.add h2).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, mul_add]
  have eq_ab : ∀ φ : ℝ → ℝ, tsupport φ ⊆ Ioo l r → ∀ t,
      φ t * at' t = φ t * a t ∧ φ t * bt t = φ t * b t := by
    intro φ hφ t
    by_cases ht : t ∈ Ioo l r
    · rw [hat, hbt, Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      exact ⟨rfl, rfl⟩
    · rw [zero_out φ hφ t ht]
      simp
  have key : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo l r →
      ∫ t, deriv θ t * (at' t + F t) = 0 := by
    intro θ hθ hθc hθs
    have hdc : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
    have hds : tsupport (deriv θ) ⊆ Ioo l r := tsupport_deriv_subset.trans hθs
    obtain ⟨C, hC⟩ := hdc.bounded_above_of_compact_support hθc.deriv
    have h1i : Integrable (fun t => deriv θ t * at' t) :=
      hai.bdd_mul hdc.aestronglyMeasurable (Eventually.of_forall hC)
    have h2i : Integrable (fun t => deriv θ t * F t) :=
      (hdc.mul hFc).integrable_of_hasCompactSupport hθc.deriv.mul_right
    simp_rw [mul_add]
    rw [integral_add h1i h2i]
    have h1 : ∫ t, deriv θ t * at' t = ∫ t, θ t * b t := by
      rw [← hab θ hθ hθc hθs]
      congr 1
      funext t
      exact (eq_ab _ hds t).1
    have h2 : ∫ t, deriv θ t * F t = -∫ t, θ t * b t := by
      refine (integral_deriv_mul_primitive hθ hθc hbi l hbl).trans ?_
      congr 2
      funext t
      exact (eq_ab θ hθs t).2
    rw [h1, h2]
    ring
  let B : ContDiffBump ((l + r) / 2 : ℝ) :=
    ContDiffBump.mk ((r - l) / 8) ((r - l) / 4) (by linarith) (by linarith)
  have hBr : B.rOut = (r - l) / 4 := rfl
  have h0c : ContDiff ℝ ∞ (B.normed volume) := B.contDiff_normed
  have h0k : HasCompactSupport (B.normed volume) := B.hasCompactSupport_normed
  have h0s : tsupport (B.normed volume) ⊆ Ioo l r := by
    rw [B.tsupport_normed_eq, Real.closedBall_eq_Icc, hBr]
    intro x hx
    constructor
    · linarith [hx.1]
    · linarith [hx.2]
  have h01 : ∫ t, B.normed volume t = 1 := B.integral_normed
  set θ₀ : ℝ → ℝ := B.normed volume with hθ₀
  set c : ℝ := ∫ t, θ₀ t * (at' t + F t) with hc
  refine ⟨c, ?_⟩
  have hloc : LocallyIntegrableOn (fun t => at' t + F t - c) (Ioo l r) volume := by
    have : LocallyIntegrable (fun t => at' t + F t - c) volume :=
      (hai.locallyIntegrable.add hFc.locallyIntegrable).sub
        (continuous_const (y := c)).locallyIntegrable
    exact this.locallyIntegrableOn _
  have hz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hz] with t ht hmem
    have h := ht hmem
    have ea : at' t = a t := Set.indicator_of_mem hmem _
    have eF : F t = ∫ τ in l..t, b τ := by
      simp only [hF]
      rw [intervalIntegral.integral_of_le hmem.1.le, intervalIntegral.integral_of_le hmem.1.le]
      exact setIntegral_congr_fun measurableSet_Ioc
        (fun x hx => Set.indicator_of_mem (show x ∈ Ioo l r from ⟨hx.1, hx.2.trans_lt hmem.2⟩) _)
    rw [← ea, ← eF]
    linarith
  intro ψ hψ hψc hψs
  obtain ⟨p, q, hlp, hqr, hpq⟩ := exists_subset_Ioo_of_isCompact_subset_Ioo hlr (hψc.isCompact.union h0k.isCompact)
    (union_subset hψs h0s)
  set I : ℝ := ∫ t, ψ t with hI
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
  have h0i : Integrable θ₀ := h0c.continuous.integrable_of_hasCompactSupport h0k
  have hks : ∀ x, x ∉ Ioo p q → ψ x - I * θ₀ x = 0 := by
    intro x hx
    have e1 : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hpq (Or.inl h)))
    have e2 : θ₀ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hpq (Or.inr h)))
    rw [e1, e2]
    ring
  have hk0 : ∫ x, (ψ x - I * θ₀ x) = 0 := by
    rw [integral_sub hψi (h0i.const_mul I), integral_const_mul, h01]
    ring
  obtain ⟨hθ, hθc, hθs, hder⟩ := contDiff_and_hasCompactSupport_primitive (hψ.sub (contDiff_const.mul h0c)) hlp hqr hks hk0
  have hkey := key _ hθ hθc hθs
  simp only [hder] at hkey
  have e3 : ∫ t, (ψ t - I * θ₀ t) * (at' t + F t) = (∫ t, ψ t * (at' t + F t)) - I * c := by
    simp_rw [sub_mul, mul_assoc]
    rw [integral_sub (int_A ψ hψ.continuous hψc)
      ((int_A θ₀ h0c.continuous h0k).const_mul I), integral_const_mul]
  simp_rw [smul_eq_mul, mul_sub]
  rw [integral_sub (int_A ψ hψ.continuous hψc) (hψi.mul_const c), integral_mul_const]
  rw [e3] at hkey
  rw [← hI]
  linarith

end Breakdown.WeakProfile
