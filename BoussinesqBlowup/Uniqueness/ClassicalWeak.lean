/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Hypotheses
import BoussinesqBlowup.Kit.MixedBounds
import PDE.FDeriv.PartialDeriv
import PDE.Analysis.Calculus.Rademacher.Local
import BoussinesqBlowup.Layer.Velocity.Expansion
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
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
import Mathlib.RingTheory.PiTensorProduct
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
# Lipschitz bounds and classical solutions as weak solutions

A locally Lipschitz map whose derivative is bounded almost everywhere is Lipschitz
(`lipschitzWith_of_ae_norm_fderiv_le`). A classical solution of the forced Boussinesq equations is a
weak solution (`uniq_classical_weak`), and the operator norm of a derivative is bounded by its
partial derivatives (`uniq_classical_opn1`, `norm_fderiv_le_four_mul`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace SolutionConstruction

/-- If a locally Lipschitz map has derivative at most `M` at almost every point of the segment from
`x` to `x + w`, then `‖f (x + w) - f x‖ ≤ M ‖w‖`. -/
private theorem uniq_lipschitzWith_of_fderiv_le_aux2 {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin n) → F) (hf : LocallyLipschitz f) (M : NNReal)
    (w x : EuclideanSpace ℝ (Fin n))
    (hx : ∀ᵐ s ∂(volume : Measure ℝ), DifferentiableAt ℝ f (x + s • w) ∧
      ‖fderiv ℝ f (x + s • w)‖ ≤ M) :
    ‖f (x + w) - f x‖ ≤ M * ‖w‖ := by
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x + s • w with hγ
  have hγd : ∀ s, HasDerivAt γ w s := by
    intro s
    simp only [hγ]
    have := ((hasDerivAt_id s).smul_const w).const_add x
    simpa using this
  have hγs : ContDiff ℝ 1 γ := (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hg : LocallyLipschitz (fun s ↦ f (γ s)) := hf.comp hγs.locallyLipschitz
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc (a := (0 : ℝ)) (b := 1)) hg.locallyLipschitzOn
  obtain ⟨ℓ, hℓ1, hℓ2⟩ := exists_dual_vector'' ℝ (f (x + w) - f x)
  set h : ℝ → ℝ := fun s ↦ ℓ (f (γ s)) with hh
  have hhL : LipschitzOnWith (‖ℓ‖₊ * K) h (uIcc (0 : ℝ) 1) :=
    ℓ.lipschitzWith.comp_lipschitzOnWith hK
  have hAC : AbsolutelyContinuousOnInterval h 0 1 := hhL.absolutelyContinuousOnInterval
  have hFTC := hAC.integral_deriv_eq_sub
  have hderiv : ∀ᵐ s ∂(volume : Measure ℝ), deriv h s ≤ M * ‖w‖ := by
    filter_upwards [hx] with s hs
    obtain ⟨hd, hb⟩ := hs
    have h1 : HasDerivAt (fun s ↦ f (γ s)) (fderiv ℝ f (γ s) w) s :=
      hd.hasFDerivAt.comp_hasDerivAt s (hγd s)
    have h2 : HasDerivAt h (ℓ (fderiv ℝ f (γ s) w)) s := ℓ.hasFDerivAt.comp_hasDerivAt s h1
    rw [h2.deriv]
    calc ℓ (fderiv ℝ f (γ s) w) ≤ ‖ℓ (fderiv ℝ f (γ s) w)‖ := Real.le_norm_self _
      _ ≤ ‖ℓ‖ * ‖fderiv ℝ f (γ s) w‖ := ℓ.le_opNorm _
      _ ≤ 1 * (‖fderiv ℝ f (γ s)‖ * ‖w‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (M * ‖w‖) := by gcongr
      _ = M * ‖w‖ := one_mul _
  have hint : (∫ s in (0 : ℝ)..1, deriv h s) ≤ ∫ _ in (0 : ℝ)..1, (M * ‖w‖ : ℝ) :=
    intervalIntegral.integral_mono_ae zero_le_one hAC.intervalIntegrable_deriv
      intervalIntegrable_const hderiv
  rw [intervalIntegral.integral_const, sub_zero, one_smul, hFTC] at hint
  have hval : h 1 - h 0 = ‖f (x + w) - f x‖ := by
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hℓ2
    simp only [hh, hγ, one_smul, zero_smul, add_zero]
    rw [← map_sub, hℓ2]
  linarith

/-- A locally Lipschitz map on `ℝⁿ` with `‖fderiv ℝ f‖ ≤ M` almost everywhere is `M`-Lipschitz. -/
theorem lipschitzWith_of_ae_norm_fderiv_le {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (f : EuclideanSpace ℝ (Fin n) → F) (M : NNReal)
    (hf : LocallyLipschitz f)
    (hM : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ f x‖ ≤ M) :
    LipschitzWith M f := by
  have hcont : Continuous f := hf.continuous
  set G : Set (EuclideanSpace ℝ (Fin n)) := {x | DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ M}
  have hGmeas : MeasurableSet G :=
    (measurableSet_of_differentiableAt ℝ f).inter
      (measurableSet_le (measurable_fderiv ℝ f).norm measurable_const)
  have hGae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ G := by
    have hd : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), DifferentiableAt ℝ f x := by
      simpa using hf.locallyLipschitzOn.ae_differentiableAt (μ := volume) isOpen_univ
    exact hd.and hM
  have key : ∀ w x : EuclideanSpace ℝ (Fin n), ‖f (x + w) - f x‖ ≤ M * ‖w‖ := by
    intro w
    have h1 : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        p.2 + p.1 • w ∈ G := by
      have hmeas : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin n) | p.2 + p.1 • w ∈ G} := by
        have hc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.2 + p.1 • w) := by fun_prop
        exact hGmeas.preimage hc.measurable
      rw [Measure.ae_prod_iff_ae_ae hmeas]
      refine Eventually.of_forall fun s ↦ ?_
      have hnull : volume ((fun y : EuclideanSpace ℝ (Fin n) ↦ y + s • w) ⁻¹' Gᶜ) = 0 := by
        rw [measure_preimage_add_right]; exact hGae
      rw [ae_iff]
      exact hnull
    have h2 : ∀ᵐ p ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ)),
        p.1 + p.2 • w ∈ G := by
      have hsw := Measure.measurePreserving_swap
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (ν := (volume : Measure ℝ))
      have := hsw.quasiMeasurePreserving.ae h1
      simpa using this
    have h3 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        ∀ᵐ s ∂(volume : Measure ℝ), x + s • w ∈ G :=
      Measure.ae_ae_of_ae_prod h2
    have h4 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ‖f (x + w) - f x‖ ≤ M * ‖w‖ := by
      filter_upwards [h3] with x hx
      exact uniq_lipschitzWith_of_fderiv_le_aux2 f hf M w x hx
    set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (‖f (x + w) - f x‖ - M * ‖w‖) 0 with hφdef
    have hφc : Continuous φ := by fun_prop
    have hφ0 : φ = fun _ ↦ (0 : ℝ) := by
      refine Measure.eq_of_ae_eq (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) ?_ hφc
        continuous_const
      filter_upwards [h4] with x hx
      change max (‖f (x + w) - f x‖ - M * ‖w‖) 0 = 0
      exact max_eq_right (by linarith)
    intro x
    have hx := congrFun hφ0 x
    simp only [hφdef] at hx
    have := le_max_left (‖f (x + w) - f x‖ - M * ‖w‖) 0
    rw [hx] at this
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have := key (x - y) y
  rwa [add_sub_cancel] at this

/-- A locally Lipschitz map on the plane whose derivative is at most `M` almost everywhere is
`M`-Lipschitz. -/
theorem uniq_lipschitzWith_of_fderiv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : R2 → F) (M : NNReal) (hf : LocallyLipschitz f)
    (hM : ∀ᵐ x ∂(volume : Measure R2), ‖fderiv ℝ f x‖ ≤ M) : LipschitzWith M f :=
  lipschitzWith_of_ae_norm_fderiv_le f M hf hM

/-- If every increment of `y` differs from the integral of `φ` by at most `C (s₂ - s₁)^2`, then
`y s - y 0 = ∫_0^s φ`, by splitting into many short steps. -/
theorem uniq_eq_integral_of_sq_increments (y φ : ℝ → ℝ) (T C : ℝ)
    (hφ : IntegrableOn φ (Icc 0 T) volume)
    (h : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ T →
      |y s₂ - y s₁ - ∫ t in s₁..s₂, φ t| ≤ C * (s₂ - s₁) ^ 2) :
    ∀ s ∈ Icc 0 T, y s - y 0 = ∫ t in (0 : ℝ)..s, φ t := by
  intro s hs
  set D := y s - y 0 - ∫ t in (0 : ℝ)..s, φ t
  have hbound : ∀ N : ℕ, 0 < N → |D| ≤ C * s ^ 2 / N := by
    intro N hN
    set a : ℕ → ℝ := fun k ↦ (k : ℝ) * s / N with ha
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have ha0 : a 0 = 0 := by simp [ha]
    have haN : a N = s := by simp [ha]; field_simp
    have hamono : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦ by
      simp only [ha]
      apply div_le_div_of_nonneg_right _ hNr.le
      have := hs.1
      push_cast
      nlinarith
    have hak0 : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
      simp only [ha]; exact div_nonneg (by have := hs.1; positivity) hNr.le
    have hakT : ∀ k : ℕ, k ≤ N → a k ≤ T := fun k hk ↦ by
      simp only [ha]
      have hks : (k : ℝ) * s / N ≤ s := by
        rw [div_le_iff₀ hNr]
        have : (k : ℝ) ≤ N := by exact_mod_cast hk
        nlinarith [hs.1]
      exact hks.trans hs.2
    have hdiff : ∀ k : ℕ, a (k + 1) - a k = s / N := fun k ↦ by simp only [ha]; push_cast; ring
    have hii : ∀ k < N, IntervalIntegrable φ volume (a k) (a (k + 1)) := by
      intro k hk
      refine (hφ.mono_set ?_).intervalIntegrable
      rw [Set.uIcc_of_le (hamono k)]
      exact Icc_subset_Icc (hak0 k) (hakT (k + 1) hk)
    have htel : D = ∑ k ∈ Finset.range N,
        (y (a (k + 1)) - y (a k) - ∫ t in a k..a (k + 1), φ t) := by
      rw [Finset.sum_sub_distrib, intervalIntegral.sum_integral_adjacent_intervals hii,
        Finset.sum_range_sub (fun k ↦ y (a k)), ha0, haN]
    rw [htel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range N, |y (a (k + 1)) - y (a k) - ∫ t in a k..a (k + 1), φ t| ≤
        C * (s / N) ^ 2 := by grind
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (N : ℝ) * (C * (s / N) ^ 2) = C * s ^ 2 / N := by field_simp
    rw [this]
  by_contra hne
  have hDpos : 0 < |D| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (C * s ^ 2 / |D|)
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      have h1 := hbound 1 one_pos
      simp only [CharP.cast_eq_zero, Nat.cast_one, div_one] at hN h1
      have : C * s ^ 2 < 0 := by
        calc C * s ^ 2 = (C * s ^ 2 / |D|) * |D| := by field_simp
          _ < 0 := by nlinarith
      linarith [abs_nonneg D]
    · exact h0
  have hb := hbound N hNpos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  rw [div_lt_iff₀ hDpos] at hN
  rw [le_div_iff₀ hNr] at hb
  linarith

/-- A function continuous on an open set times a continuous function supported inside it is
continuous. -/
theorem uniq_classical_cmul {U : Set (ℝ × R2)} (hU : IsOpen U) (f g : ℝ × R2 → ℝ)
    (hf : ContinuousOn f U) (hg : Continuous g) (hgs : tsupport g ⊆ U) :
    Continuous (fun z ↦ f z * g z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ U
  · exact ((hf z hz).continuousAt (hU.mem_nhds hz)).mul hg.continuousAt
  · have hz' : z ∉ tsupport g := fun h ↦ hz (hgs h)
    have h0 : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz'
    have h1 : (fun _ : ℝ × R2 ↦ (0 : ℝ)) =ᶠ[𝓝 z] fun w ↦ f w * g w := by
      filter_upwards [h0] with w hw
      simp [hw]
    exact continuousAt_const.congr h1

/-- Such a product with a compactly supported factor is integrable. -/
theorem uniq_classical_integrable {U : Set (ℝ × R2)} (hU : IsOpen U) (f g : ℝ × R2 → ℝ)
    (hf : ContinuousOn f U) (hg : Continuous g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ U) :
    Integrable (fun z ↦ f z * g z) := by
  refine (uniq_classical_cmul hU f g hf hg hgs).integrable_of_hasCompactSupport ?_
  exact (hgc.mul_left : HasCompactSupport (f * g))

/-- The time partial derivative of a jointly differentiable field is a directional derivative. -/
private theorem uniq_classical_pdt (g : ℝ → R2 → ℝ) (t : ℝ) (x : R2) (ht : 0 < t)
    (hg : DifferentiableAt ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (t, x)) :
    pdt g t x = fderiv ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (t, x) ((1 : ℝ), (0 : R2)) := by
  have hc : HasDerivAt (fun τ : ℝ ↦ ((τ, x) : ℝ × R2)) ((1 : ℝ), (0 : R2)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h := hg.hasFDerivAt.comp_hasDerivAt t hc
  have h' : HasDerivAt (fun τ ↦ g τ x)
      (fderiv ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (t, x) ((1 : ℝ), (0 : R2))) t := h
  unfold pdt
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht), h'.deriv]

/-- A space partial derivative of a jointly differentiable field is a directional derivative. -/
private theorem uniq_classical_pdx (g : ℝ → R2 → ℝ) (t : ℝ) (x : R2) (j : Fin 2)
    (hg : DifferentiableAt ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (t, x)) :
    pd j (g t) x = fderiv ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (t, x) ((0 : ℝ), e j) := by
  have hc : HasFDerivAt (fun y : R2 ↦ ((t, y) : ℝ × R2)) (ContinuousLinearMap.inr ℝ ℝ R2) x :=
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have h := hg.hasFDerivAt.comp x hc
  have h' : HasFDerivAt (g t) ((fderiv ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (t, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ R2)) x := h
  unfold pd
  rw [h'.fderiv]
  rfl

/-- The time and space partials of a smooth test function as directional derivatives. -/
theorem uniq_classical_test (φ : ℝ × R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (t : ℝ) (x : R2) (j : Fin 2) :
    deriv (fun τ ↦ φ (τ, x)) t = fderiv ℝ φ (t, x) ((1 : ℝ), (0 : R2)) ∧
    pd j (fun y ↦ φ (t, y)) x = fderiv ℝ φ (t, x) ((0 : ℝ), e j) := by
  have hd := (hφ.differentiable (by norm_cast)).differentiableAt.hasFDerivAt (x := (t, x))
  exact ⟨(hd.comp_hasDerivAt t (hasFDerivAt_prodMk_left t x).hasDerivAt).deriv,
    DFunLike.congr_fun (hd.comp x (hasFDerivAt_prodMk_right t x)).fderiv (e j)⟩

/-- A function that vanishes where `g` vanishes has support inside that of `g`, and inherits compact
support. -/
theorem uniq_classical_supp {E' F' : Type*} [Zero E'] [Zero F']
    (g : ℝ × R2 → E') (h : ℝ × R2 → F') (h0 : ∀ z, g z = 0 → h z = 0) :
    tsupport h ⊆ tsupport g ∧ (HasCompactSupport g → HasCompactSupport h) := by
  have hs : Function.support h ⊆ Function.support g := fun z hz hg ↦ hz (h0 z hg)
  exact ⟨closure_mono hs, fun hc ↦ hc.mono hs⟩

/-- The directional derivative of a smooth compactly supported function supported in `U` is
continuous, supported in `U` and compactly supported. -/
private theorem uniq_classical_test_fderiv {U : Set (ℝ × R2)} (ψ : ℝ × R2 → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ U) (w : ℝ × R2) :
    Continuous (fun z ↦ fderiv ℝ ψ z w) ∧ tsupport (fun z ↦ fderiv ℝ ψ z w) ⊆ U ∧
      HasCompactSupport (fun z ↦ fderiv ℝ ψ z w) := by
  have h := uniq_classical_supp (fderiv ℝ ψ) (fun z ↦ fderiv ℝ ψ z w) (fun z hz ↦ by simp [hz])
  exact ⟨(hψ.continuous_fderiv (by norm_cast)).clm_apply continuous_const,
    (tsupport_fderiv_apply_subset ℝ w).trans hψs, h.2 (hψc.fderiv ℝ)⟩

/-- Transport against a test function, integrated by parts: for a smooth divergence free field `u`
on an open set `U` and a smooth compactly supported `ψ` supported in `U`, the integral of
`(u · ∇) u_i ψ` is minus that of `u_i (u · ∇) ψ`. -/
private theorem uniq_classical_advect_ibp {U : Set (ℝ × R2)} (hUo : IsOpen U)
    (u : ℝ → R2 → R2) (ψ : ℝ × R2 → ℝ) (i : Fin 2)
    (hu : ∀ j : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ u z.1 z.2 j) U)
    (hdiv : ∀ z ∈ U, div2 (u z.1) z.2 = 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ U) :
    ∫ z, advect (u z.1) (fun y ↦ u z.1 y i) z.2 * ψ z =
      - ∫ z, ∑ j : Fin 2, u z.1 z.2 i * u z.1 z.2 j * fderiv ℝ ψ z ((0 : ℝ), e j) := by
  have hHaar : (volume : Measure (ℝ × R2)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set ui : Fin 2 → ℝ × R2 → ℝ := fun j z ↦ u z.1 z.2 j with huidef
  set vx : Fin 2 → ℝ × R2 := fun j ↦ ((0 : ℝ), e j)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_cast)
  have hui_d : ∀ j, DifferentiableOn ℝ (ui j) U := fun j ↦ (hu j).differentiableOn (by norm_cast)
  have hui_c : ∀ j, ContinuousOn (ui j) U := fun j ↦ (hu j).continuousOn
  have hDui_c : ∀ j (w : ℝ × R2), ContinuousOn (fun z ↦ fderiv ℝ (ui j) z w) U := fun j w ↦
    ((hu j).continuousOn_fderiv_of_isOpen hUo (by norm_cast)).clm_apply continuousOn_const
  have hDψ := uniq_classical_test_fderiv ψ hψ hψc hψs
  have hin : ∀ z, ψ z ≠ 0 → z ∈ U := fun z hz ↦ hψs (subset_tsupport _ hz)
  have hj : ∀ j : Fin 2, ∫ z, ui j z * pd j (fun y ↦ u z.1 y i) z.2 * ψ z =
      - ∫ z, ui i z * (fderiv ℝ (ui j) z (vx j) * ψ z +
        ui j z * fderiv ℝ (ψ) z (vx j)) := by
    intro j
    set g : ℝ × R2 → ℝ := fun z ↦ ui j z * ψ z with hgdef
    have hg := fun z w ↦ Kit.fderiv_mul_of_tsupport_subset hUo (ui j) (ψ) (hui_d j) hψd
        hψs z w
    have h1 : (fun z : ℝ × R2 ↦ ui j z * pd j (fun y ↦ u z.1 y i) z.2 * ψ z) =
        fun z ↦ fderiv ℝ (ui i) z (vx j) * g z := by
      funext z
      by_cases hz : ψ z = 0
      · simp [hgdef, hz]
      · have hzU := hin z hz
        have hd : DifferentiableAt ℝ (ui i) z := (hui_d i).differentiableAt (hUo.mem_nhds hzU)
        rw [uniq_classical_pdx (fun τ y ↦ u τ y i) z.1 z.2 j hd]
        simp only [hgdef]; ring
    have h2 :
        (fun z ↦ ui i z * (fderiv ℝ (ui j) z (vx j) * ψ z +
          ui j z * fderiv ℝ (ψ) z (vx j))) =
        fun z ↦ ui i z * fderiv ℝ g z (vx j) := by
      funext z; rw [(hg z (vx j)).2]
    rw [h1, h2]
    have hgs : tsupport g ⊆ U ∧ HasCompactSupport g := by
      have h := uniq_classical_supp (ψ) g (fun z hz ↦ by simp [hgdef, hz])
      exact ⟨h.1.trans hψs, h.2 hψc⟩
    have hI1 : Integrable (fun z ↦ fderiv ℝ (ui i) z (vx j) * g z) := by
      have : (fun z ↦ fderiv ℝ (ui i) z (vx j) * g z) = fun z ↦
          (fderiv ℝ (ui i) z (vx j) * ui j z) * ψ z := by
        funext z; simp only [hgdef]; ring
      rw [this]
      exact uniq_classical_integrable hUo _ _ ((hDui_c i (vx j)).mul (hui_c j))
          hψ.continuous
        hψc hψs
    have hI2 : Integrable (fun z ↦ ui i z * fderiv ℝ g z (vx j)) := by
      have : (fun z ↦ ui i z * fderiv ℝ g z (vx j)) =
          fun z ↦ (ui i z * fderiv ℝ (ui j) z (vx j)) * ψ z + (ui i z * ui j z) *
            fderiv ℝ (ψ) z (vx j) := by
        funext z; rw [(hg z (vx j)).2]; ring
      rw [this]
      exact (uniq_classical_integrable hUo _ _ ((hui_c i).mul (hDui_c j (vx j)))
          hψ.continuous
        hψc hψs).add
        (uniq_classical_integrable hUo _ _ ((hui_c i).mul (hui_c j)) (hDψ (vx j)).1
        (hDψ (vx j)).2.2 (hDψ (vx j)).2.1)
    have hI3 : Integrable (fun z ↦ ui i z * g z) := by
      have : (fun z ↦ ui i z * g z) = fun z ↦ (ui i z * ui j z) * ψ z := by
        funext z; simp only [hgdef]; ring
      rw [this]
      exact uniq_classical_integrable hUo _ _ ((hui_c i).mul (hui_c j)) hψ.continuous
        hψc hψs
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := vx j)
      (f := ui i) (g := g) hI1 hI2 hI3
      (fun z hz ↦ (hui_d i).differentiableAt (hUo.mem_nhds (hgs.1 hz)))
      (fun z _ ↦ (hg z (vx j)).1)
    linarith
  have hsplit : (fun z : ℝ × R2 ↦ advect (u z.1) (fun y ↦ u z.1 y i) z.2 * ψ z) =
      fun z ↦ ui 0 z * pd 0 (fun y ↦ u z.1 y i) z.2 * ψ z +
        ui 1 z * pd 1 (fun y ↦ u z.1 y i) z.2 * ψ z := by
    funext z; simp only [advect, huidef]; ring
  have hI : ∀ j : Fin 2, Integrable (fun z ↦ ui j z * pd j (fun y ↦ u z.1 y i) z.2 * ψ z) := by
    intro j
    have h1 : (fun z : ℝ × R2 ↦ ui j z * pd j (fun y ↦ u z.1 y i) z.2 * ψ z) =
        fun z ↦ (fderiv ℝ (ui i) z (vx j) * ui j z) * ψ z := by
      funext z
      by_cases hz : ψ z = 0
      · simp [hz]
      · have hzU := hin z hz
        have hd : DifferentiableAt ℝ (ui i) z := (hui_d i).differentiableAt (hUo.mem_nhds hzU)
        rw [uniq_classical_pdx (fun τ y ↦ u τ y i) z.1 z.2 j hd]; ring
    rw [h1]
    exact uniq_classical_integrable hUo _ _ ((hDui_c i (vx j)).mul (hui_c j))
        hψ.continuous
      hψc hψs
  rw [hsplit, integral_add (hI 0) (hI 1), hj 0, hj 1]
  have hdivz : ∀ z, ui i z * (fderiv ℝ (ui 0) z (vx 0) * ψ z) +
      ui i z * (fderiv ℝ (ui 1) z (vx 1) * ψ z) = 0 := by
    intro z
    by_cases hz : ψ z = 0
    · simp [hz]
    · have hzU := hin z hz
      have hd : ∀ j, DifferentiableAt ℝ (ui j) z :=
        fun j ↦ (hui_d j).differentiableAt (hUo.mem_nhds hzU)
      have h0 := hdiv z hzU
      simp only [div2] at h0
      rw [uniq_classical_pdx (fun τ y ↦ u τ y 0) z.1 z.2 0 (hd 0),
        uniq_classical_pdx (fun τ y ↦ u τ y 1) z.1 z.2 1 (hd 1)] at h0
      have : ui i z * (fderiv ℝ (ui 0) z (vx 0) * ψ z) +
          ui i z * (fderiv ℝ (ui 1) z (vx 1) * ψ z) =
          ui i z * ψ z * (fderiv ℝ (fun z : ℝ × R2 ↦ u z.1 z.2 0) z (vx 0) +
            fderiv ℝ (fun z : ℝ × R2 ↦ u z.1 z.2 1) z (vx 1)) := by linarith
      rw [this, h0, mul_zero]
  have hIuu : ∀ j : Fin 2, Integrable (fun z ↦ ui i z * (ui j z * fderiv ℝ (ψ) z (vx j))) := by
    intro j
    have : (fun z ↦ ui i z * (ui j z * fderiv ℝ (ψ) z (vx j))) = fun z ↦
        (ui i z * ui j z) * fderiv ℝ (ψ) z (vx j) := by
      funext z; ring
    rw [this]
    exact uniq_classical_integrable hUo _ _ ((hui_c i).mul (hui_c j)) (hDψ (vx j)).1
      (hDψ (vx j)).2.2 (hDψ (vx j)).2.1
  have hIdu : ∀ j : Fin 2, Integrable (fun z ↦ ui i z * (fderiv ℝ (ui j) z (vx j) * ψ z)) := by
    intro j
    have : (fun z ↦ ui i z * (fderiv ℝ (ui j) z (vx j) * ψ z)) = fun z ↦
        (ui i z * fderiv ℝ (ui j) z (vx j)) * ψ z := by
      funext z; ring
    rw [this]
    exact uniq_classical_integrable hUo _ _ ((hui_c i).mul (hDui_c j (vx j)))
        hψ.continuous
      hψc hψs
  have e1 : ∀ j : Fin 2, ∫ z,
      ui i z * (fderiv ℝ (ui j) z (vx j) * ψ z + ui j z * fderiv ℝ (ψ) z (vx j)) =
      (∫ z, ui i z * (fderiv ℝ (ui j) z (vx j) * ψ z)) + ∫ z,
        ui i z * (ui j z * fderiv ℝ (ψ) z (vx j)) := by
    intro j
    rw [← integral_add (hIdu j) (hIuu j)]
    congr 1; funext z; ring
  have e2 : (∫ z, ui i z * (fderiv ℝ (ui 0) z (vx 0) * ψ z)) + ∫ z,
      ui i z * (fderiv ℝ (ui 1) z (vx 1) * ψ z) = 0 := by
    rw [← integral_add (hIdu 0) (hIdu 1)]
    simp only [hdivz, integral_zero]
  have e3 : ∫ z, ∑ j : Fin 2, ui i z * ui j z * fderiv ℝ (ψ) z (vx j) =
      (∫ z, ui i z * (ui 0 z * fderiv ℝ (ψ) z (vx 0))) + ∫ z,
        ui i z * (ui 1 z * fderiv ℝ (ψ) z (vx 1)) := by
    rw [← integral_add (hIuu 0) (hIuu 1)]
    congr 1; funext z; simp only [Fin.sum_univ_two]; ring
  rw [e1 0, e1 1, e3]
  linarith

/-- The pressure term of the weak form vanishes against a smooth compactly supported divergence free
test field `φ` supported in an open set `U` on which the pressure `p` is smooth. -/
private theorem uniq_classical_pressure_ibp {U : Set (ℝ × R2)} (hUo : IsOpen U)
    (p : ℝ → R2 → ℝ) (φ : ℝ × R2 → R2)
    (hp : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ p z.1 z.2) U) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U)
    (hφdiv : ∀ z : ℝ × R2, div2 (fun y ↦ φ (z.1, y)) z.2 = 0) :
    (∫ z, pd 0 (p z.1) z.2 * φ z 0) + ∫ z, pd 1 (p z.1) z.2 * φ z 1 = 0 := by
  have hHaar : (volume : Measure (ℝ × R2)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set φi : Fin 2 → ℝ × R2 → ℝ := fun i z ↦ φ z i with hφidef
  set P : ℝ × R2 → ℝ := fun z ↦ p z.1 z.2
  set vx : Fin 2 → ℝ × R2 := fun j ↦ ((0 : ℝ), e j)
  have hφi_sm : ∀ i, ContDiff ℝ ∞ (φi i) := fun i ↦ contDiff_euclidean.1 hφ i
  have hφi_d : ∀ i, Differentiable ℝ (φi i) := fun i ↦ (hφi_sm i).differentiable (by norm_cast)
  have hP_d : DifferentiableOn ℝ P U := hp.differentiableOn (by norm_cast)
  have hDP_c : ∀ (w : ℝ × R2), ContinuousOn (fun z ↦ fderiv ℝ P z w) U := fun w ↦
    (hp.continuousOn_fderiv_of_isOpen hUo (by norm_cast)).clm_apply continuousOn_const
  have hφi_s : ∀ i, tsupport (φi i) ⊆ U ∧ HasCompactSupport (φi i) := fun i ↦ by
    have h := uniq_classical_supp φ (φi i) (fun z hz ↦ by simp [hφidef, hz])
    exact ⟨h.1.trans hφU, h.2 hφc⟩
  have hDφi : ∀ i (w : ℝ × R2), Continuous (fun z ↦ fderiv ℝ (φi i) z w) ∧
      tsupport (fun z ↦ fderiv ℝ (φi i) z w) ⊆ U ∧
      HasCompactSupport (fun z ↦ fderiv ℝ (φi i) z w) := fun i ↦
    uniq_classical_test_fderiv (φi i) (hφi_sm i) (hφi_s i).2 (hφi_s i).1
  have hin : ∀ i z, φi i z ≠ 0 → z ∈ U := fun i z hz ↦ (hφi_s i).1 (subset_tsupport _ hz)
  have hi : ∀ i : Fin 2, ∫ z, pd i (p z.1) z.2 * φi i z = - ∫ z,
      P z * fderiv ℝ (φi i) z (vx i) := by
    intro i
    have h1 : (fun z : ℝ × R2 ↦ pd i (p z.1) z.2 * φi i z) = fun z ↦
        fderiv ℝ P z (vx i) * φi i z := by
      funext z
      by_cases hz : φi i z = 0
      · simp [hz]
      · have hzU := hin i z hz
        have hd : DifferentiableAt ℝ P z := hP_d.differentiableAt (hUo.mem_nhds hzU)
        rw [uniq_classical_pdx p z.1 z.2 i hd]
    rw [h1]
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := vx i)
      (f := P) (g := φi i)
      (uniq_classical_integrable hUo _ _ (hDP_c (vx i)) (hφi_sm i).continuous
        (hφi_s i).2 (hφi_s i).1)
      (uniq_classical_integrable hUo _ _ hp.continuousOn (hDφi i (vx i)).1 (hDφi i (vx i)).2.2
        (hDφi i (vx i)).2.1)
      (uniq_classical_integrable hUo _ _ hp.continuousOn (hφi_sm i).continuous
        (hφi_s i).2 (hφi_s i).1)
      (fun z hz ↦ hP_d.differentiableAt (hUo.mem_nhds ((hφi_s i).1 hz)))
      (fun z _ ↦ hφi_d i z)
    linarith
  have hI : ∀ i : Fin 2, Integrable (fun z ↦ P z * fderiv ℝ (φi i) z (vx i)) := fun i ↦
    uniq_classical_integrable hUo _ _ hp.continuousOn (hDφi i (vx i)).1 (hDφi i (vx i)).2.2
      (hDφi i (vx i)).2.1
  have hdz : ∀ z, P z * fderiv ℝ (φi 0) z (vx 0) + P z * fderiv ℝ (φi 1) z (vx 1) = 0 := by
    intro z
    have h0 := hφdiv z
    simp only [div2] at h0
    rw [(uniq_classical_test (φi 0) (hφi_sm 0) z.1 z.2 0).2,
      (uniq_classical_test (φi 1) (hφi_sm 1) z.1 z.2 1).2] at h0
    rw [← mul_add, h0, mul_zero]
  rw [hi 0, hi 1, ← neg_add, ← integral_add (hI 0) (hI 1)]
  simp only [hdz, integral_zero, neg_zero]

/-- A classical solution of the forced Boussinesq equations on `[0, Tst)`, smooth with a smooth
pressure, satisfies the weak form of the velocity equation against every compactly supported smooth
test field on `(0, T') × ℝ^2`. -/
theorem uniq_classical_weak (κ Tst T' : ℝ) (hT' : T' ≤ Tst)
    (θ p : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2)
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ u z.1 z.2) (Ico 0 Tst ×ˢ univ))
    (hp : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ p z.1 z.2) (Ico 0 Tst ×ˢ univ))
    (hθ : ContinuousOn (fun z : ℝ × R2 ↦ θ z.1 z.2) (Ico 0 Tst ×ˢ univ))
    (hfu : ∀ i : Fin 2, ContinuousOn (fun z : ℝ × R2 ↦ fu z.1 z.2 i) (Ico 0 Tst ×ˢ univ))
    (hdiv : ∀ t ∈ Ico 0 Tst, ∀ x, div2 (u t) x = 0)
    (hequ : ∀ t ∈ Ico 0 Tst, ∀ x, ∀ i : Fin 2,
      pdt (fun τ y ↦ (u τ y) i) t x + advect (u t) (fun y ↦ (u t y) i) x + pd i (p t) x
        = κ * θ t x * (if i = 1 then 1 else 0) + (fu t x) i)
    (φ : ℝ × R2 → R2) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo 0 T' ×ˢ univ)
    (hφdiv : ∀ z : ℝ × R2, div2 (fun y ↦ φ (z.1, y)) z.2 = 0) :
    ∫ z : ℝ × R2, ∑ i : Fin 2,
      ( (u z.1 z.2) i * deriv (fun τ ↦ (φ (τ, z.2)) i) z.1
        + ∑ j : Fin 2, (u z.1 z.2) i * (u z.1 z.2) j * pd j (fun y ↦ (φ (z.1, y)) i) z.2
        + (κ * θ z.1 z.2 * (if i = 1 then 1 else 0) + (fu z.1 z.2) i) * (φ z) i ) = 0 := by
  have hHaar : (volume : Measure (ℝ × R2)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set U : Set (ℝ × R2) := Ioo 0 Tst ×ˢ univ
  have hUo : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hUS : U ⊆ Ico 0 Tst ×ˢ univ := prod_mono Ioo_subset_Ico_self subset_rfl
  set ui : Fin 2 → ℝ × R2 → ℝ := fun i z ↦ u z.1 z.2 i with huidef
  set φi : Fin 2 → ℝ × R2 → ℝ := fun i z ↦ φ z i with hφidef
  set P : ℝ × R2 → ℝ := fun z ↦ p z.1 z.2
  set v0 : ℝ × R2 := ((1 : ℝ), (0 : R2))
  set vx : Fin 2 → ℝ × R2 := fun j ↦ ((0 : ℝ), e j)
  have hφi_sm : ∀ i, ContDiff ℝ ∞ (φi i) := fun i ↦ contDiff_euclidean.1 hφ i
  have hφi_d : ∀ i, Differentiable ℝ (φi i) := fun i ↦ (hφi_sm i).differentiable (by norm_cast)
  have hui_sm : ∀ i, ContDiffOn ℝ ∞ (ui i) U := fun i ↦ (contDiffOn_euclidean.1 hu i).mono hUS
  have hui_d : ∀ i, DifferentiableOn ℝ (ui i) U :=
    fun i ↦ (hui_sm i).differentiableOn (by norm_cast)
  have hui_c : ∀ i, ContinuousOn (ui i) U := fun i ↦ (hui_sm i).continuousOn
  have hP_sm : ContDiffOn ℝ ∞ P U := hp.mono hUS
  have hP_d : DifferentiableOn ℝ P U := hP_sm.differentiableOn (by norm_cast)
  have hDui_c : ∀ i (w : ℝ × R2), ContinuousOn (fun z ↦ fderiv ℝ (ui i) z w) U := fun i w ↦
    ((hui_sm i).continuousOn_fderiv_of_isOpen hUo (by norm_cast)).clm_apply continuousOn_const
  have hDP_c : ∀ (w : ℝ × R2), ContinuousOn (fun z ↦ fderiv ℝ P z w) U := fun w ↦
    (hP_sm.continuousOn_fderiv_of_isOpen hUo (by norm_cast)).clm_apply continuousOn_const
  have hφU : tsupport φ ⊆ U := hφs.trans (prod_mono (Ioo_subset_Ioo le_rfl hT') subset_rfl)
  have hφi_s : ∀ i, tsupport (φi i) ⊆ U ∧ HasCompactSupport (φi i) := fun i ↦ by
    have h := uniq_classical_supp φ (φi i) (fun z hz ↦ by simp [hφidef, hz])
    exact ⟨h.1.trans hφU, h.2 hφc⟩
  have hDφi : ∀ i (w : ℝ × R2), Continuous (fun z ↦ fderiv ℝ (φi i) z w) ∧
      tsupport (fun z ↦ fderiv ℝ (φi i) z w) ⊆ U ∧
      HasCompactSupport (fun z ↦ fderiv ℝ (φi i) z w) := fun i ↦
    uniq_classical_test_fderiv (φi i) (hφi_sm i) (hφi_s i).2 (hφi_s i).1
  have hin : ∀ i z, φi i z ≠ 0 → z ∈ U := fun i z hz ↦ (hφi_s i).1 (subset_tsupport _ hz)
  have hA : ∀ i, ∫ z, pdt (fun τ y ↦ u τ y i) z.1 z.2 * φi i z = - ∫ z,
      ui i z * fderiv ℝ (φi i) z v0 := by
    intro i
    have h1 : (fun z : ℝ × R2 ↦ pdt (fun τ y ↦ u τ y i) z.1 z.2 * φi i z) =
        fun z ↦ fderiv ℝ (ui i) z v0 * φi i z := by
      funext z
      by_cases hz : φi i z = 0
      · simp [hz]
      · have hzU := hin i z hz
        have hzt : 0 < z.1 := hzU.1.1
        have hd : DifferentiableAt ℝ (ui i) z := (hui_d i).differentiableAt (hUo.mem_nhds hzU)
        rw [uniq_classical_pdt (fun τ y ↦ u τ y i) z.1 z.2 hzt hd]
    rw [h1]
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v0)
      (f := ui i) (g := φi i)
      (uniq_classical_integrable hUo _ _ (hDui_c i v0) (hφi_sm i).continuous
        (hφi_s i).2 (hφi_s i).1)
      (uniq_classical_integrable hUo _ _ (hui_c i) (hDφi i v0).1 (hDφi i v0).2.2 (hDφi i v0).2.1)
      (uniq_classical_integrable hUo _ _ (hui_c i) (hφi_sm i).continuous (hφi_s i).2 (hφi_s i).1)
      (fun z hz ↦ (hui_d i).differentiableAt (hUo.mem_nhds ((hφi_s i).1 hz)))
      (fun z _ ↦ hφi_d i z)
    linarith
  have hB : ∀ i, ∫ z, advect (u z.1) (fun y ↦ u z.1 y i) z.2 * φi i z =
      - ∫ z, ∑ j : Fin 2, ui i z * ui j z * fderiv ℝ (φi i) z (vx j) := fun i ↦
    uniq_classical_advect_ibp hUo u (φi i) i (fun j ↦ hui_sm j)
      (fun z hz ↦ hdiv z.1 (hUS hz).1 z.2) (hφi_sm i) (hφi_s i).2 (hφi_s i).1
  have hC : (∫ z, pd 0 (p z.1) z.2 * φi 0 z) + ∫ z, pd 1 (p z.1) z.2 * φi 1 z = 0 :=
    uniq_classical_pressure_ibp hUo p φ hP_sm hφ hφc hφU hφdiv
  set fi : Fin 2 → ℝ × R2 → ℝ :=
    fun i z ↦ κ * θ z.1 z.2 * (if i = 1 then 1 else 0) + fu z.1 z.2 i with hfidef
  have hfi_c : ∀ i, ContinuousOn (fi i) U := fun i ↦
    ((continuousOn_const.mul (hθ.mono hUS)).mul continuousOn_const).add ((hfu i).mono hUS)
  have hpdt_eq : ∀ i, (fun z : ℝ × R2 ↦ pdt (fun τ y ↦ u τ y i) z.1 z.2 * φi i z) =
      fun z ↦ fderiv ℝ (ui i) z v0 * φi i z := by
    intro i; funext z
    by_cases hz : φi i z = 0
    · simp [hz]
    · have hzU := hin i z hz
      have hd : DifferentiableAt ℝ (ui i) z := (hui_d i).differentiableAt (hUo.mem_nhds hzU)
      rw [uniq_classical_pdt (fun τ y ↦ u τ y i) z.1 z.2 hzU.1.1 hd]
  have hadv_eq : ∀ i, (fun z : ℝ × R2 ↦ advect (u z.1) (fun y ↦ u z.1 y i) z.2 * φi i z) =
      fun z ↦ (fderiv ℝ (ui i) z (vx 0) * ui 0 z + fderiv ℝ (ui i) z (vx 1) * ui 1 z) * φi i z := by
    intro i; funext z
    by_cases hz : φi i z = 0
    · simp [hz]
    · have hzU := hin i z hz
      have hd : DifferentiableAt ℝ (ui i) z := (hui_d i).differentiableAt (hUo.mem_nhds hzU)
      simp only [advect, huidef]
      rw [uniq_classical_pdx (fun τ y ↦ u τ y i) z.1 z.2 0 hd,
        uniq_classical_pdx (fun τ y ↦ u τ y i) z.1 z.2 1 hd]
      ring
  have hp_eq : ∀ i, (fun z : ℝ × R2 ↦ pd i (p z.1) z.2 * φi i z) = fun z ↦
      fderiv ℝ P z (vx i) * φi i z := by
    intro i; funext z
    by_cases hz : φi i z = 0
    · simp [hz]
    · have hzU := hin i z hz
      have hd : DifferentiableAt ℝ P z := hP_d.differentiableAt (hUo.mem_nhds hzU)
      rw [uniq_classical_pdx p z.1 z.2 i hd]
  have hIpdt : ∀ i, Integrable (fun z : ℝ × R2 ↦ pdt (fun τ y ↦ u τ y i) z.1 z.2 * φi i z) :=
    fun i ↦ by
    rw [hpdt_eq i]
    exact uniq_classical_integrable hUo _ _ (hDui_c i v0) (hφi_sm i).continuous
        (hφi_s i).2 (hφi_s i).1
  have hIadv : ∀ i, Integrable (fun z : ℝ × R2 ↦ advect (u z.1) (fun y ↦ u z.1 y i) z.2 * φi i z) :=
    fun i ↦ by
    rw [hadv_eq i]
    exact uniq_classical_integrable hUo _ _ (((hDui_c i (vx 0)).mul (hui_c 0)).add
      ((hDui_c i (vx 1)).mul (hui_c 1))) (hφi_sm i).continuous (hφi_s i).2 (hφi_s i).1
  have hIp : ∀ i, Integrable (fun z : ℝ × R2 ↦ pd i (p z.1) z.2 * φi i z) := fun i ↦ by
    rw [hp_eq i]
    exact uniq_classical_integrable hUo _ _ (hDP_c (vx i)) (hφi_sm i).continuous
        (hφi_s i).2 (hφi_s i).1
  have hIf : ∀ i, Integrable (fun z ↦ fi i z * φi i z) := fun i ↦
    uniq_classical_integrable hUo _ _ (hfi_c i) (hφi_sm i).continuous (hφi_s i).2 (hφi_s i).1
  have hIt : ∀ i, Integrable (fun z ↦ ui i z * fderiv ℝ (φi i) z v0) := fun i ↦
    uniq_classical_integrable hUo _ _ (hui_c i) (hDφi i v0).1 (hDφi i v0).2.2 (hDφi i v0).2.1
  have hIuu : ∀ i j, Integrable (fun z ↦ ui i z * ui j z * fderiv ℝ (φi i) z (vx j)) := fun i j ↦
    uniq_classical_integrable hUo _ _ ((hui_c i).mul (hui_c j)) (hDφi i (vx j)).1
      (hDφi i (vx j)).2.2
      (hDφi i (vx j)).2.1
  have hsumI : ∀ i, (∫ z, pdt (fun τ y ↦ u τ y i) z.1 z.2 * φi i z) +
      (∫ z, advect (u z.1) (fun y ↦ u z.1 y i) z.2 * φi i z) + (∫ z, pd i (p z.1) z.2 * φi i z) =
      ∫ z, fi i z * φi i z := by
    intro i
    have h12 : Integrable (fun z : ℝ × R2 ↦ pdt (fun τ y ↦ u τ y i) z.1 z.2 * φi i z +
        advect (u z.1) (fun y ↦ u z.1 y i) z.2 * φi i z) := (hIpdt i).add (hIadv i)
    have hpt : (fun z : ℝ × R2 ↦ pdt (fun τ y ↦ u τ y i) z.1 z.2 * φi i z +
        advect (u z.1) (fun y ↦ u z.1 y i) z.2 * φi i z + pd i (p z.1) z.2 * φi i z) = fun z ↦
          fi i z * φi i z := by
      funext z
      by_cases hz : φi i z = 0
      · simp [hz]
      · have hzU := hin i z hz
        have heq := hequ z.1 (hUS hzU).1 z.2 i
        simp only [hfidef]
        rw [← heq]; ring
    rw [← hpt, integral_add h12 (hIp i), integral_add (hIpdt i) (hIadv i)]
  have hF : ∀ i, ∫ z, (ui i z * fderiv ℝ (φi i) z v0 + ∑ j : Fin 2,
      ui i z * ui j z * fderiv ℝ (φi i) z (vx j) +
      fi i z * φi i z) = ∫ z, pd i (p z.1) z.2 * φi i z := by
    intro i
    have hIs : Integrable (fun z ↦ ∑ j : Fin 2, ui i z * ui j z * fderiv ℝ (φi i) z (vx j)) := by
      simp only [Fin.sum_univ_two]; exact (hIuu i 0).add (hIuu i 1)
    have h12 : Integrable (fun z ↦ ui i z * fderiv ℝ (φi i) z v0 +
        ∑ j : Fin 2, ui i z * ui j z * fderiv ℝ (φi i) z (vx j)) := (hIt i).add hIs
    rw [integral_add h12 (hIf i), integral_add (hIt i) hIs]
    linarith [hA i, hB i, hsumI i]
  have ht1 : ∀ i (z : ℝ × R2), deriv (fun τ ↦ (φ (τ, z.2)) i) z.1 = fderiv ℝ (φi i) z v0 :=
    fun i z ↦
    (uniq_classical_test (φi i) (hφi_sm i) z.1 z.2 0).1
  have ht2 : ∀ i j (z : ℝ × R2), pd j (fun y ↦ (φ (z.1, y)) i) z.2 = fderiv ℝ (φi i) z (vx j) :=
    fun i j z ↦
    (uniq_classical_test (φi i) (hφi_sm i) z.1 z.2 j).2
  have hint_eq : (fun z : ℝ × R2 ↦ ∑ i : Fin 2,
      ( (u z.1 z.2) i * deriv (fun τ ↦ (φ (τ, z.2)) i) z.1
        + ∑ j : Fin 2, (u z.1 z.2) i * (u z.1 z.2) j * pd j (fun y ↦ (φ (z.1, y)) i) z.2
        + (κ * θ z.1 z.2 * (if i = 1 then 1 else 0) + (fu z.1 z.2) i) * (φ z) i )) =
      fun z ↦ ∑ i : Fin 2, (ui i z * fderiv ℝ (φi i) z v0 +
        ∑ j : Fin 2, ui i z * ui j z * fderiv ℝ (φi i) z (vx j) + fi i z * φi i z) := by cas
  have hFint : ∀ i, Integrable (fun z ↦ ui i z * fderiv ℝ (φi i) z v0 +
      ∑ j : Fin 2, ui i z * ui j z * fderiv ℝ (φi i) z (vx j) + fi i z * φi i z) := by fun_prop
  rw [hint_eq, integral_finsetSum _ (fun i _ ↦ hFint i)]
  rw [Fin.sum_univ_two, hF 0, hF 1]
  exact hC

/-- The derivative of a scalar function has norm at most `2 M` when its partials are at most `M`. -/
theorem uniq_classical_opn1 (g : R2 → ℝ) (x : R2) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ j : Fin 2, |pd j g x| ≤ M) : ‖fderiv ℝ g x‖ ≤ 2 * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [Layer.linearForm_apply_eq_coord (fderiv ℝ g x) v, Real.norm_eq_abs]
  have hv : ∀ j : Fin 2, |v j| ≤ ‖v‖ := fun j ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases j with ⟨j, hj⟩
    interval_cases j
    · calc |v 0| = Real.sqrt (|v 0| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ Real.sqrt (|v 0| ^ 2 + |v 1| ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (v 1)])
    · calc |v 1| = Real.sqrt (|v 1| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ Real.sqrt (|v 0| ^ 2 + |v 1| ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (v 0)])
  have h0 := h 0; have h1 := h 1
  unfold pd at h0 h1
  calc |v 0 * fderiv ℝ g x (e 0) + v 1 * fderiv ℝ g x (e 1)|
      ≤ |v 0| * |fderiv ℝ g x (e 0)| + |v 1| * |fderiv ℝ g x (e 1)| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ ‖v‖ * M + ‖v‖ * M := by
        gcongr
        · exact hv 0
        · exact hv 1
    _ = 2 * M * ‖v‖ := by ring

end SolutionConstruction
end BoussinesqBlowup
