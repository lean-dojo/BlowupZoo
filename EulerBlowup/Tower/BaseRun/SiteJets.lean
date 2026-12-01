/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CosineBound
import BoussinesqBlowup.TowerEstimates.PDE.SiteJet
import EulerBlowup.Layer.TimeRates.Weights.Radial
import EulerBlowup.StageStep.NextStage.Burnin
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import EulerBlowup.Tower.BaseRun.RunFacts

/-!
# Velocity jets and readings at node one

The node background velocity vanishes at node one and its jets there are bounded by a constant times
`|ψ'| + |Ω₀|`, uniformly over partial runs (`base_velocity_siteJets_ring`). We also read the swirl
gradient, the stretching rate and the buoyancy coefficient at node one off the base fields.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring PDE

/-- Arithmetic: `|A c x| + |A s x| ≤ 2 |A| X` for `|c|, |s| ≤ 1` and `|x| ≤ X`. -/
private theorem base_velocity_siteJets_ring_s_asm_1_aux_coef2 (A c s x X : ℝ)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1)
    (hx : |x| ≤ X) :
    |(-(A * c * x))| + |(-(A * s) * x)| ≤ 2 * (|A| * X) := by
  rw [abs_neg, neg_mul, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul]
  have hA0 := abs_nonneg A
  have hx0 := abs_nonneg x
  nlinarith [mul_nonneg hA0 hx0, mul_le_mul_of_nonneg_left hx hA0, mul_nonneg hA0 (abs_nonneg c),
      mul_nonneg hA0 (abs_nonneg s)]

/-- Jets at 0 of `y ↦ 1/(c + ψ(y₁))` when `ψ` is the identity near 0: order `n` derivatives are at
most `(1 + n)^n c^(-(1+n))`. -/
private theorem base_velocity_siteJets_ring_s_asm_1_aux_inv_jet {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {a : ℝ}
    (hψid : ∀ y, |y| < a → ψ =ᶠ[𝓝 y] fun z ↦ z) (ha : 0 < a)
    (c : ℝ) (hden : ∀ s, 0 < c + ψ s) (hc : 0 < c) (w : List (Fin 2)) :
    |iteratedPartialDeriv w (fun y : R2 ↦ ((c + ψ (y 1)) ^ 1)⁻¹) 0| ≤
        ((1 : ℝ) + w.length) ^ w.length * (c⁻¹) ^ (1 + w.length) := by
  have hq := base_velocity_siteJets_ring_s_asm_1_aux_inv_smooth hψ c hden
  rw [Layer.timeRows_weights_ring_s_asm_1_aux_depx2 _ hq w]
  split_ifs with h0
  · simp only [abs_zero]; positivity
  · have h00 : |((0 : R2) 1)| < a := by simp [ha]
    change |iteratedDeriv w.length (fun z : ℝ ↦ ((c + ψ z) ^ 1)⁻¹) ((0 : R2) 1)| ≤ _
    rw [Layer.timeRows_weights_ring_s_asm_1_aux_clamp_deriv hψid c 1 w.length _ h00]
    simp only [PiLp.zero_apply, add_zero]
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · have := Layer.timeRows_weights_ring_s_asm_1_aux_prod_bound 1 w.length; simpa using this
    · rw [abs_inv, abs_pow, abs_of_pos hc, inv_pow]

/-- Jets at 0 of the coordinates of `x ↦ J(z₀ + x)` are at most `‖z₀‖ + 1`. -/
private theorem base_velocity_siteJets_ring_s_asm_1_aux_rotJ_jet (z₀ : R2) (q : Fin 2)
    (w : List (Fin 2)) :
    |iteratedPartialDeriv w (fun x : R2 ↦ (Frame.rotJ (z₀ + x)) q) 0| ≤ ‖z₀‖ + 1 := by
  have hform : ∃ (s : ℝ) (j : Fin 2) (p p' : ℕ), (s = 1 ∨ s = -1) ∧ p ≤ 1 ∧ p' ≤ 1 ∧
      (fun x : R2 ↦ (Frame.rotJ (z₀ + x)) q) = fun x ↦ s * (z₀ j) + s * Analysis.monom p p' x := by
    fin_cases q
    · refine ⟨-1, 1, 0, 1, Or.inr rfl,
          by omega, le_rfl, ?_⟩; funext x; simp [Frame.rotJ, Analysis.monom]; ring
    · refine ⟨1, 0, 1, 0, Or.inl rfl, le_rfl, by omega, ?_⟩; funext x;
          simp [Frame.rotJ, Analysis.monom]
  obtain ⟨s, j, p, p', hs, hp, hp', hf⟩ := hform
  have hs1 : |s| = 1 := by rcases hs with h | h <;> simp [h]
  rw [hf]
  have hmS : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ s * Analysis.monom p p' x) :=
    contDiff_const.mul (Analysis.monom_contDiff _ _)
  have hm : ContDiff ℝ (w.length : ℕ∞) (fun x : R2 ↦ s * Analysis.monom p p' x) :=
    hmS.of_le (by exact_mod_cast le_top)
  rw [Analysis.iterPartial_add (contDiff_const.of_le (by exact_mod_cast le_top)) hm w le_rfl]
  have hmono : |iteratedPartialDeriv w (fun x : R2 ↦ s * Analysis.monom p p' x) 0| ≤ 1 := by
    rw [Analysis.iterPartial_eq_mixedPartial (k := w.length)
        (hmS.of_le (by exact_mod_cast le_top)) w le_rfl,
      Analysis.mixedPartial_const_mul_monom_zero]
    split_ifs with h
    · obtain ⟨-, -⟩ := h
      interval_cases p <;> interval_cases p' <;> simp [hs1]
    · simp
  have hz : |z₀ j| ≤ ‖z₀‖ := by have := PiLp.norm_apply_le z₀ j; rwa [Real.norm_eq_abs] at this
  by_cases hw : w = []
  · subst hw
    change |s * z₀ j + s * Analysis.monom p p' 0| ≤ _
    have hmon : |Analysis.monom p p' (0 : R2)| ≤ 1 := by
      rw [Analysis.monom_zero]; split_ifs <;> simp
    calc |s * z₀ j + s * Analysis.monom p p' 0| ≤
          |s * z₀ j| + |s * Analysis.monom p p' 0| := abs_add_le _ _
      _ ≤ ‖z₀‖ + 1 := by rw [abs_mul, abs_mul, hs1, one_mul, one_mul]; exact add_le_add hz hmon
  · rw [Analysis.iterPartial_const _ w hw]
    change |0 + iteratedPartialDeriv w (fun x : R2 ↦ s * Analysis.monom p p' x) 0| ≤ _
    rw [zero_add]
    exact hmono.trans (le_add_of_nonneg_left (norm_nonneg _))

/-- Leibniz bound for jets at 0 of a product: at most `2^n M` when the products of the factor bounds
are at most `M`. -/
private theorem base_velocity_siteJets_ring_s_asm_1_aux_prod_jet0 (f₁ f₂ : R2 → ℝ)
    (hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁) (hf₂ : ContDiff ℝ (⊤ : ℕ∞) f₂)
    (M₁ M₂ : ℕ → ℝ) (hM₁0 : ∀ a, 0 ≤ M₁ a)
    (h₁ : ∀ u : List (Fin 2), |iteratedPartialDeriv u f₁ 0| ≤ M₁ u.length)
    (h₂ : ∀ v : List (Fin 2), |iteratedPartialDeriv v f₂ 0| ≤ M₂ v.length)
    (w : List (Fin 2)) (M : ℝ)
    (hM : ∀ a b' : ℕ, a + b' ≤ w.length → M₁ a * M₂ b' ≤ M) :
    |iteratedPartialDeriv w (fun x ↦ f₁ x * f₂ x) 0| ≤ 2 ^ w.length * M := by
  refine Analysis.abs_iteratedPartialDeriv_mul_le_of_prod {(0 : R2)} w f₁ f₂ M
      (hf₁.of_le (by exact_mod_cast le_top))
    (hf₂.of_le (by exact_mod_cast le_top)) (fun u v huv x hx ↦ ?_) 0 (Set.mem_singleton _)
  rw [Set.mem_singleton_iff] at hx; subst hx
  exact (mul_le_mul (h₁ u) (h₂ v) (abs_nonneg _) (hM₁0 _)).trans (hM u.length v.length huv)

/-- `a cos(⟪ξ, x⟫ + φ) = -a sin φ sin⟪ξ, x⟫ + a cos φ cos⟪ξ, x⟫`. -/
private theorem base_velocity_siteJets_ring_s_asm_1_aux_cos_phase (ξ : R2) (φ a : ℝ) :
    (fun x : R2 ↦ a * Real.cos (inner ℝ ξ x + φ)) =
    fun x ↦ (-(a * Real.sin φ)) * Real.sin (inner ℝ ξ x) +
      (a * Real.cos φ) * Real.cos (inner ℝ ξ x) := by
  funext x; rw [Real.cos_add]; ring

set_option maxHeartbeats 800000 in
-- 391819 heartbeats: 9 `simp`, 9 `positivity`, 1 `nlinarith`; 208-line proof, 5-line statement
/-- Jet bounds at node 1 for the base layer part of the node background velocity, uniformly over
partial base runs with node 1 within `ρ`. -/
private theorem base_velocity_siteJets_ring_s_pot_6_aux_jetsB {g : RingGeom} (Pr : Profiles)
  (Cg : ℝ → ℝ) (b : RingBaseParams g) (N₀ A₀ : ℝ) (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ K)
  (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Mmax : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    let N1 := max 1 N₀; N1 = max 1 N₀ → 1 ≤ N1 →
    let CH := (1 + ↑Mmax) ^ Mmax * (2 / g.r₀ + 1) ^ (1 + Mmax); CH =
    (1 + ↑Mmax) ^ Mmax * (2 / g.r₀ + 1) ^ (1 + Mmax) → 0 ≤ CH →
    let KS := (g.r₀ + ρ) * (2 ^ Mmax * (CH * (2 * ρ + 1))); KS =
    (g.r₀ + ρ) * (2 ^ Mmax * (CH * (2 * ρ + 1))) →
    let KB := 2 ^ Mmax * (CH * (2 * (g.r₀ / N₀) * N1 ^ Mmax)); KB =
    2 ^ Mmax * (CH * (2 * (g.r₀ / N₀) * N1 ^ Mmax)) → 0 ≤ KS → 0 ≤ KB →
    ∀ (T₀ T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (βnext τ : ℝ),
    T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c βnext (T₀.pl.P 1).Λ
    (T₀.pl.P 1).aPrev τ → T'.BaseOKRing Cg b → T'.pl.base.N0 = N₀ → T'.pl.base.A0 = A₀ →
    T'.pl.tIn 1 = 0 → ∀ (cOff : ℝ → ℝ), cOff 0 = 0 →
    (∀ u ∈ Icc 0 τ, HasDerivWithinAt cOff (inner ℝ (T'.pl.xiN 0 u) (T'.xcDot u)) (Icc 0 τ) u) →
    (∀ (t' : ℝ), 0 ≤ t' → ∀ (y : R2), T'.pl.θL 0 t' (y - T'.xc t') =
      T'.pl.base.Theta0 * sin (T'.pl.base.N0 *
        (inner ℝ (T'.pl.xiN 0 t') (y - T'.xc t') + cOff t')) * Pr.f (b.ell0⁻¹ • y)) →
    T₀.AgreesUpTo T' 0 → 0 ≤ τ → ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 τ) →
    (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).steering T' τ →
    (∀ (m : ℕ), 1 ≤ m → m ≤ 0 + 1 → (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).realised T' m τ) →
    T'.NodeKinematics 0 τ → ReducedSystem.SteerCutoff η →
    (∀ t ∈ Icc 0 τ, T'.vSt t = ReducedSystem.vSt g η T'.xc T'.pl.ψ t ∧
      T'.omSt t = vorPhi (ReducedSystem.vSt g η T'.xc T'.pl.ψ t) ∧ tsupport (T'.omSt t) ⊆
      closedBall (T'.xc t) g.R₀) → T'.pl.t 0 = T₀.pl.t 0 → T₀.pl.t 0 = 0 → 0 < g.r₀ → 0 < g.R₀ →
    g.R₀ ≤ g.r₀ / 4 → (∀ t ∈ Icc 0 τ, ∀ (x : R2), (T'.nbg 1 τ).U t x =
      T'.Vlt 1 t (T'.nodeRel 1 t + x) - derivWithin (T'.node 1) (Icc 0 τ) t) →
    (∀ t ∈ Icc 0 τ, (T'.nbg 1 τ).U t 0 = 0) → T'.pl.base.N0 = N₀ → 0 < N₀ →
    (∀ (u : ℝ), ‖frameE2 (T'.pl.ψ u)‖ = 1) → (∀ (u : ℝ), T'.pl.xiN 0 u = frameE2 (T'.pl.ψ u)) →
    let r₁ := max ρ (b.ell0 / 4); r₁ = max ρ (b.ell0 / 4) → 0 < r₁ →
    (∀ (n : R2), ‖n‖ ≤ ρ → ∀ (x : R2), ‖x‖ < r₁ → Pr.f (b.ell0⁻¹ • (n + x)) = 1) →
    (∀ (n : R2), ‖n‖ ≤ ρ → ∀ (x : R2), ‖x‖ < r₁ → b.η ‖n + x‖ = 1) →
    (∀ t ∈ Icc 0 τ, ‖T'.node 1 t‖ ≤ ρ → ∀ (x : R2), ‖x‖ < r₁ → (T'.nbg 1 τ).Th t x =
      b.Gbar0 + T'.pl.base.Theta0 * sin (inner ℝ (T'.pl.base.N0 • T'.pl.xiN 0 t) x +
        T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 t) (T'.nodeRel 1 t) + cOff t))) →
    (∀ t ∈ Icc 0 τ, ‖T'.node 1 t‖ ≤ ρ →
      (T'.nbg 1 τ).G t =
      (T'.pl.base.Theta0 * T'.pl.base.N0 *
        cos (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 t) (T'.nodeRel 1 t) + cOff t))) •
      T'.pl.xiN 0 t) → |T'.pl.base.Theta0| * T'.pl.base.N0 = A₀ → ∀ t ∈ Icc 0 τ, ‖T'.xc t‖ ≤ ρ →
    DifferentiableAt ℝ T'.pl.ψ t → ∀ (q : Fin 2) (a b' : ℕ), a + b' ≤ Mmax →
    let n := T'.node 1 t; ‖n‖ ≤ ρ → n = T'.node 1 t → let z₀ := T'.nodeRel 1 t; z₀ =
    T'.nodeRel 1 t → let dψ := deriv T'.pl.ψ t; dψ = deriv T'.pl.ψ t → let Ω := T'.pl.Om0 t; Ω =
    T'.pl.Om0 t → let rc := g.rc T'.xc t; rc = g.rc T'.xc t → let ξ0 := T'.pl.xiN 0 t; ξ0 =
    T'.pl.xiN 0 t → z₀ = n - T'.xc t → ‖z₀‖ ≤ 2 * ρ → ρ ≤ g.r₀ / 16 → ‖T'.xc t‖ ≤ g.r₀ / 2 →
    |n.ofLp 1| ≤ ρ → |(T'.xc t).ofLp 1| ≤ ρ → rc = g.r₀ + (T'.xc t).ofLp 1 → 0 < rc →
    rc ≤ g.r₀ + ρ → ‖ξ0‖ = 1 → T'.vSt t = ReducedSystem.vSt g η T'.xc T'.pl.ψ t →
    (∀ (x : R2), ‖x‖ ≤ g.R₀ / 2 → ReducedSystem.vSt g η T'.xc T'.pl.ψ t (T'.xc t + x) =
      (deriv T'.pl.ψ t * (g.rc T'.xc t / (g.rc T'.xc t + x.ofLp 1))) • Frame.rotJ x) →
    ContDiff ℝ ∞ (ReducedSystem.vSt g η T'.xc T'.pl.ψ t) → let c₀ := T'.basePhaseOff t; c₀ =
    T'.basePhaseOff t → let A := Ω / T'.pl.base.N0 ^ 2 * g.r₀; A = Ω / T'.pl.base.N0 ^ 2 * g.r₀ →
    let Φ := fun y ↦ A * cos (T'.pl.base.N0 * (inner ℝ ξ0 (y - T'.xc t) + c₀)); (Φ = fun y ↦
      A * cos (T'.pl.base.N0 * (inner ℝ ξ0 (y - T'.xc t) + c₀))) →
    let Ψ0 := fun y ↦ Φ y * Pr.f (b.ell0⁻¹ • y); (Ψ0 = fun y ↦ Φ y * Pr.f (b.ell0⁻¹ • y)) →
    (let F0 := fun y ↦ Pr.f (b.ell0⁻¹ • y);
      let X0 := fun y ↦ inner ℝ (T'.pl.xiN 0 t) (y - T'.xc t) + T'.basePhaseOff t;
      let Ψ0 := fun y ↦ T'.pl.Om0 t / T'.pl.base.N0 ^ 2 * g.r₀ * cos (T'.pl.base.N0 * X0 y) * F0 y;
      (∀ (y : R2), T'.pl.θL 0 t (y - T'.xc t) =
        T'.pl.base.Theta0 * sin (T'.pl.base.N0 * X0 y) * F0 y) ∧
      (∀ (y : R2), T'.pl.uL 0 t (y - T'.xc t) = vOfPsi g Ψ0 y) ∧
      ∀ (y : R2), T'.pl.omL 0 t (y - T'.xc t) = -(g.rad y)⁻¹ * opL g Ψ0 y) →
    (∀ (y : R2), T'.pl.uL 0 t (y - T'.xc t) = vOfPsi g Ψ0 y) → ContDiff ℝ ∞ Φ →
    ContDiff ℝ ∞ (vOfPsi g Ψ0) → let vq := (derivWithin (T'.node 1) (Icc 0 τ) t).ofLp q; vq =
    (derivWithin (T'.node 1) (Icc 0 τ) t).ofLp q →
    let fS := fun x ↦ (ReducedSystem.vSt g η T'.xc T'.pl.ψ t (n + x)).ofLp q; (fS = fun x ↦
      (ReducedSystem.vSt g η T'.xc T'.pl.ψ t (n + x)).ofLp q) →
    let fB := fun x ↦ (vOfPsi g Ψ0 (n + x)).ofLp q; (fB = fun x ↦ (vOfPsi g Ψ0 (n + x)).ofLp q) →
    ((fun x ↦ ((T'.nbg 1 τ).U t x).ofLp q) = fun x ↦ fS x + fB x + -vq) → ContDiff ℝ ∞ fS →
    ContDiff ℝ ∞ fB → (ContDiff ℝ ∞ fun x ↦ ((T'.nbg 1 τ).U t x).ofLp q) →
    let cden := g.r₀ + n.ofLp 1; g.r₀ / 2 ≤ cden → cden = g.r₀ + n.ofLp 1 → 0 < cden →
    cden⁻¹ ≤ 2 / g.r₀ → ∀ (ψS : ℝ → ℝ), ContDiff ℝ ∞ ψS → (∀ (y : ℝ), |y| ≤ g.r₀ / 4 → ψS y = y) →
    (∀ (y : ℝ), |ψS y| ≤ 2 * (g.r₀ / 4)) → (∀ (y : ℝ), |y| < g.r₀ / 4 → ψS =ᶠ[𝓝 y] fun z ↦ z) →
    (∀ (s : ℝ), 0 < cden + ψS s) →
    (∀ (u : List (Fin 2)), u.length ≤ Mmax →
      (1 + ↑u.length) ^ u.length * cden⁻¹ ^ (1 + u.length) ≤ CH) →
    let w := List.replicate a 0 ++ List.replicate b' 1; w = List.replicate a 0 ++
    List.replicate b' 1 → w.length = a + b' → w.length ≤ Mmax → 2 ^ w.length ≤ 2 ^ Mmax →
    let MS := fun x ↦ dψ * rc *
         (((cden + ψS (x.ofLp 1)) ^ 1)⁻¹ * (Frame.rotJ (z₀ + x)).ofLp q); (MS =
      fun x ↦ dψ * rc * (((cden + ψS (x.ofLp 1)) ^ 1)⁻¹ * (Frame.rotJ (z₀ + x)).ofLp q)) →
    ContDiff ℝ ∞ MS → let V := {x | ‖z₀ + x‖ < g.R₀ / 2 ∧ |x.ofLp 1| < g.r₀ / 4}; V =
    {x | ‖z₀ + x‖ < g.R₀ / 2 ∧ |x.ofLp 1| < g.r₀ / 4} → IsOpen V → EqOn fS MS V → 0 ∈ closure V →
    iteratedPartialDeriv w fS 0 = iteratedPartialDeriv w MS 0 → |iteratedPartialDeriv w MS 0| ≤
    |dψ| * KS → |Analysis.mixedPartial a b' (fun x ↦ ((T'.nbg 1 τ).U t x).ofLp q) 0| ≤
    (KS + KB) * (|dψ| + |Ω|) := by
  intro N1 _ hN1ge CH _ hCH0 KS _ KB hKB hKS0 hKB0 T₀ T' c βnext τ _ _ _ _ _ cOff _ _ _ _ _ _ _ _ _
      _ _ _ _ hr₀ _ _ _ hU0 hN0 hN0pos _ _ r₁ _ hr₁pos hF1 _ _ _ _ t ht _ _ q a b' hab n hnρ _ z₀ _
      dψ _ Ω _ rc _ ξ0 _ hz₀def _ _ _ _ _ _ _ _ hξ0n _ _ _ c₀ _ A hA Φ _ Ψ0 _ _ _ _ _ vq hvq fS hfS
      fB hfB hUfun hfSs hfBs hUs cden _ hcden hcpos _ ψS hψSs hψSeq _ hψSid hdenS hM₁ w hw hwlen _
      h2w MS hMS hMSs V _ _ hEqS _ hjetS hbS
  replace h2w : (2 : ℝ) ^ w.length ≤ 2 ^ Mmax := by exact_mod_cast h2w
  set r₂ : ℝ := min r₁ (g.r₀ / 4)
  have hr₂pos : 0 < r₂ := lt_min hr₁pos (by positivity)
  set ξ : R2 := T'.pl.base.N0 • ξ0 with hξ
  set φ : ℝ := T'.pl.base.N0 * (inner ℝ ξ0 z₀ + c₀) with hφ
  have hΦtr : (fun x ↦ Φ (n + x)) = fun x ↦ (-(A * Real.sin φ)) * Real.sin (inner ℝ ξ x) +
      (A * Real.cos φ) * Real.cos (inner ℝ ξ x) := by
    rw [← base_velocity_siteJets_ring_s_asm_1_aux_cos_phase]
    funext x
    change A * Real.cos (T'.pl.base.N0 * (inner ℝ ξ0 (n + x - T'.xc t) + c₀)) =
        A * Real.cos (inner ℝ ξ x + φ)
    congr 1
    have : n + x - T'.xc t = x + z₀ := by rw [hz₀def]; abel
    rw [this, inner_add_right, hξ, real_inner_smul_left, hφ]; ring_nf
  have hpdΦ : ∀ (i : Fin 2) (x : R2), pd i Φ (n + x) =
      (-(A * Real.cos φ * ξ i)) * Real.sin (inner ℝ ξ x) + (-(A * Real.sin φ) * ξ i) *
        Real.cos (inner ℝ ξ x) := by
    intro i x
    have h1 := Layer.iteratedPartialDeriv_comp_const_add Φ n [i] x
    simp only [iteratedPartialDeriv_word] at h1
    have h2 :=
      congrFun (TowerEstimates.backgroundRows_above_aux_pd_trig ξ
        (-(A * Real.sin φ)) (A * Real.cos φ) i) x
    rw [← hΦtr] at h2
    change ∂[i] Φ (n + x) = _
    rw [← h1, h2]
  set sq : ℝ := if q = 0 then 1 else -1 with hsq
  set jq : Fin 2 := if q = 0 then 1 else 0 with hjq
  set Tj : R2 → ℝ := fun x ↦ (-(A * Real.cos φ * ξ jq)) * Real.sin (inner ℝ ξ x) +
    (-(A * Real.sin φ) * ξ jq) * Real.cos (inner ℝ ξ x) with hTj
  set MB : R2 → ℝ := fun x ↦ sq * ((((cden + ψS (x 1)) ^ 1)⁻¹) * Tj x) with hMB
  have hEqB : EqOn fB MB (Metric.ball 0 r₂) := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    have hx1 : ‖x‖ < r₁ := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : |x 1| < g.r₀ / 4 :=
      lt_of_le_of_lt (by have := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at this)
      (lt_of_lt_of_le hx (min_le_right _ _))
    have hW : IsOpen {y : R2 | ‖y - n‖ < r₁} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have hloc : Ψ0 =ᶠ[𝓝 (n + x)] Φ := by
      refine Filter.eventuallyEq_of_mem
          (hW.mem_nhds (by change ‖n + x - n‖ < r₁; simpa using hx1)) fun y hy ↦ ?_
      have hy' : ‖y - n‖ < r₁ := hy
      change Φ y * Pr.f (b.ell0⁻¹ • y) = Φ y
      have := hF1 n hnρ (y - n) hy'; rw [add_sub_cancel] at this; rw [this, mul_one]
    have hpdeq : ∀ i, pd i Ψ0 (n + x) = pd i Φ (n + x) := fun i ↦ by
      change fderiv ℝ Ψ0 (n + x) (e i) = fderiv ℝ Φ (n + x) (e i); rw [hloc.fderiv_eq]
    change (vOfPsi g Ψ0 (n + x)) q = sq * ((((cden + ψS (x 1)) ^ 1)⁻¹) * Tj x)
    have er : Ring3D.rr g.r₀ (n + x) = cden + x 1 := by simp [Ring3D.rr, hcden]; ring
    change (-((Ring3D.rr g.r₀ (n + x))⁻¹) • perpGrad Ψ0 (n + x)) q = _
    rw [er, hψSeq (x 1) hx2.le, pow_one]
    simp only [perpGrad, hpdeq, hpdΦ, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hTj, hsq, hjq]
    fin_cases q <;> simp [e]; ring
  have hjetB : iteratedPartialDeriv w fB 0 = iteratedPartialDeriv w MB 0 :=
    iteratedPartialDeriv_congr_of_eqOn Metric.isOpen_ball hEqB w 0 (Metric.mem_ball_self hr₂pos)
  have hAN : |A| * ‖ξ‖ = |Ω| * (g.r₀ / N₀) := by
    rw [hA, hξ, norm_smul, hξ0n, mul_one, hN0, Real.norm_of_nonneg hN0pos.le, abs_mul,
        abs_div, abs_pow,
      abs_of_pos hN0pos, abs_of_pos g.r₀_pos]
    field_simp
  have hbB : |iteratedPartialDeriv w MB 0| ≤ |Ω| * KB := by
    rw [hMB, Analysis.iterPartial_const_mul, abs_mul, show |sq| =
        1 by rw [hsq]; split_ifs <;> simp, one_mul]
    have hTs : ContDiff ℝ (⊤ : ℕ∞) Tj := by
      rw [hTj]
      have hI : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ inner ℝ ξ x) := (innerSL ℝ ξ).contDiff
      exact (contDiff_const.mul (Real.contDiff_sin.comp hI)).add
          (contDiff_const.mul (Real.contDiff_cos.comp hI))
    have hcoef : |(-(A * Real.cos φ * ξ jq))| + |(-(A * Real.sin φ) * ξ jq)| ≤ 2 * (|A| * ‖ξ‖) := by
      have hξj : |ξ jq| ≤ ‖ξ‖ := by have := PiLp.norm_apply_le ξ jq; rwa [Real.norm_eq_abs] at this
      exact base_velocity_siteJets_ring_s_asm_1_aux_coef2 A _ _ _ _ (Real.abs_cos_le_one φ)
          (Real.abs_sin_le_one φ) hξj
    have hξN : ‖ξ‖ ≤ N1 := by
      rw [hξ, norm_smul, hξ0n, mul_one, hN0, Real.norm_of_nonneg hN0pos.le]; exact le_max_right _ _
    have htrig : ∀ v : List (Fin 2), |iteratedPartialDeriv v Tj 0| ≤
        2 * (|A| * ‖ξ‖) * N1 ^ v.length := fun v ↦
      (base_velocity_siteJets_ring_s_asm_1_aux_trig_jet ξ _ _ v 0).trans
        (mul_le_mul hcoef (pow_le_pow_left₀ (norm_nonneg _) hξN _) (by positivity) (by positivity))
    have hMM : ∀ a1 b1 : ℕ, a1 + b1 ≤ w.length →
        ((1 : ℝ) + a1) ^ a1 * (cden⁻¹) ^ (1 + a1) * (2 * (|A| * ‖ξ‖) * N1 ^ b1) ≤
          CH * (2 * (|A| * ‖ξ‖) * N1 ^ Mmax) := by
      intro a1 b1 hab1
      have hu : (List.replicate a1 (0 : Fin 2)).length ≤ Mmax := by simp; omega
      have h1 := hM₁ (List.replicate a1 (0 : Fin 2)) hu
      simp only [List.length_replicate] at h1
      refine mul_le_mul h1 ?_ (by positivity) hCH0
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1ge (by omega)) (by positivity)
    have hp := base_velocity_siteJets_ring_s_asm_1_aux_prod_jet0 (fun x : R2 ↦
        ((cden + ψS (x 1)) ^ 1)⁻¹) Tj
      (base_velocity_siteJets_ring_s_asm_1_aux_inv_smooth2 hψSs cden hdenS) hTs (fun a ↦
        ((1 : ℝ) + a) ^ a * (cden⁻¹) ^ (1 + a))
      (fun b1 ↦ 2 * (|A| * ‖ξ‖) * N1 ^ b1) (fun a ↦ by positivity)
      (fun u ↦ base_velocity_siteJets_ring_s_asm_1_aux_inv_jet hψSs hψSid
        (by positivity) cden hdenS hcpos u) htrig
      w (CH * (2 * (|A| * ‖ξ‖) * N1 ^ Mmax)) hMM
    refine hp.trans ?_
    rw [hAN, hKB]
    calc (2 : ℝ) ^ w.length * (CH * (2 * (|Ω| * (g.r₀ / N₀)) * N1 ^ Mmax))
        ≤ 2 ^ Mmax * (CH * (2 * (|Ω| * (g.r₀ / N₀)) * N1 ^ Mmax)) :=
          mul_le_mul_of_nonneg_right h2w (by have := g.r₀_pos; positivity)
      _ = |Ω| * (2 ^ Mmax * (CH * (2 * (g.r₀ / N₀) * N1 ^ Mmax))) := by ring
  unfold Analysis.mixedPartial
  rw [← hw, hUfun]
  by_cases hw0 : w = []
  · have h00 := hU0 t ht
    have : fS 0 + fB 0 + -vq = 0 := by
      have := congrFun hUfun 0; simp only [] at this; rw [← this, h00]; rfl
    rw [hw0]; change |fS 0 + fB 0 + -vq| ≤ _; rw [this, abs_zero]; positivity
  · have hwl : ContDiff ℝ (w.length : ℕ∞) fS := hfSs.of_le (by exact_mod_cast le_top)
    have hwl' : ContDiff ℝ (w.length : ℕ∞) fB := hfBs.of_le (by exact_mod_cast le_top)
    rw [Analysis.iterPartial_add (hwl.add hwl') contDiff_const w le_rfl]
    change |iteratedPartialDeriv w (fun x ↦ fS x + fB x) 0 +
        iteratedPartialDeriv w (fun _ ↦ -vq) 0| ≤ _
    rw [Analysis.iterPartial_add hwl hwl' w le_rfl, Analysis.iterPartial_const _ w hw0]
    change |iteratedPartialDeriv w fS 0 + iteratedPartialDeriv w fB 0 + 0| ≤ _
    rw [add_zero, hjetS, hjetB]
    calc |iteratedPartialDeriv w MS 0 + iteratedPartialDeriv w MB 0| ≤ |dψ| * KS + |Ω| * KB :=
          (abs_add_le _ _).trans (add_le_add hbS hbB)
      _ ≤ (KS + KB) * (|dψ| + |Ω|) := by
          have := abs_nonneg dψ; have := abs_nonneg Ω; nlinarith

set_option maxHeartbeats 800000 in
-- 385635 heartbeats: 12 `positivity`, 12 `linarith`, 7 `simp`; 204-line proof, 7-line statement
/-- Jet bounds at node 1 for the node background velocity of layer 1, steering and base layer
together, uniformly over partial base runs with node 1 within `ρ`. -/
private theorem base_velocity_siteJets_ring_s_pot_6_aux_jets {g : RingGeom}
    (Pr : Profiles) (Cg : ℝ → ℝ)
  (b : RingBaseParams g) (N₀ A₀ : ℝ) (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Mmax : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hρR : 4 * ρ ≤ g.R₀) :
    let N1 := max 1 N₀; N1 = max 1 N₀ → 1 ≤ N1 →
    let CH := (1 + ↑Mmax) ^ Mmax * (2 / g.r₀ + 1) ^ (1 + Mmax); CH =
    (1 + ↑Mmax) ^ Mmax * (2 / g.r₀ + 1) ^ (1 + Mmax) → 0 ≤ CH →
    let KS := (g.r₀ + ρ) * (2 ^ Mmax * (CH * (2 * ρ + 1))); KS =
    (g.r₀ + ρ) * (2 ^ Mmax * (CH * (2 * ρ + 1))) →
    let KB := 2 ^ Mmax * (CH * (2 * (g.r₀ / N₀) * N1 ^ Mmax)); KB =
    2 ^ Mmax * (CH * (2 * (g.r₀ / N₀) * N1 ^ Mmax)) → 0 ≤ KS → 0 ≤ KB →
    ∀ (T₀ T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (βnext τ : ℝ),
    T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c βnext (T₀.pl.P 1).Λ
    (T₀.pl.P 1).aPrev τ → T'.BaseOKRing Cg b → T'.pl.base.N0 = N₀ → T'.pl.base.A0 = A₀ →
    T'.pl.tIn 1 = 0 → ∀ (cOff : ℝ → ℝ), cOff 0 = 0 →
    (∀ u ∈ Icc 0 τ, HasDerivWithinAt cOff (inner ℝ (T'.pl.xiN 0 u) (T'.xcDot u)) (Icc 0 τ) u) →
    (∀ (t' : ℝ), 0 ≤ t' → ∀ (y : R2), T'.pl.θL 0 t' (y - T'.xc t') =
      T'.pl.base.Theta0 * sin (T'.pl.base.N0 *
        (inner ℝ (T'.pl.xiN 0 t') (y - T'.xc t') + cOff t')) * Pr.f (b.ell0⁻¹ • y)) →
    T₀.AgreesUpTo T' 0 → 0 ≤ τ → ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 τ) →
    (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).steering T' τ →
    (∀ (m : ℕ), 1 ≤ m → m ≤ 0 + 1 → (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).realised T' m τ) →
    T'.NodeKinematics 0 τ → ReducedSystem.SteerCutoff η →
    (∀ t ∈ Icc 0 τ, T'.vSt t = ReducedSystem.vSt g η T'.xc T'.pl.ψ t ∧
      T'.omSt t = vorPhi (ReducedSystem.vSt g η T'.xc T'.pl.ψ t) ∧ tsupport (T'.omSt t) ⊆
      closedBall (T'.xc t) g.R₀) → T'.pl.t 0 = T₀.pl.t 0 → T₀.pl.t 0 = 0 → 0 < g.r₀ → 0 < g.R₀ →
    g.R₀ ≤ g.r₀ / 4 → (∀ t ∈ Icc 0 τ, ∀ (x : R2), (T'.nbg 1 τ).U t x =
      T'.Vlt 1 t (T'.nodeRel 1 t + x) - derivWithin (T'.node 1) (Icc 0 τ) t) →
    (∀ t ∈ Icc 0 τ, (T'.nbg 1 τ).U t 0 = 0) → T'.pl.base.N0 = N₀ → 0 < N₀ →
    (∀ (u : ℝ), ‖frameE2 (T'.pl.ψ u)‖ = 1) → (∀ (u : ℝ), T'.pl.xiN 0 u = frameE2 (T'.pl.ψ u)) →
    let r₁ := max ρ (b.ell0 / 4); r₁ = max ρ (b.ell0 / 4) → 0 < r₁ →
    (∀ (n : R2), ‖n‖ ≤ ρ → ∀ (x : R2), ‖x‖ < r₁ → Pr.f (b.ell0⁻¹ • (n + x)) = 1) →
    (∀ (n : R2), ‖n‖ ≤ ρ → ∀ (x : R2), ‖x‖ < r₁ → b.η ‖n + x‖ = 1) →
    (∀ t ∈ Icc 0 τ, ‖T'.node 1 t‖ ≤ ρ → ∀ (x : R2), ‖x‖ < r₁ → (T'.nbg 1 τ).Th t x =
      b.Gbar0 + T'.pl.base.Theta0 * sin (inner ℝ (T'.pl.base.N0 • T'.pl.xiN 0 t) x +
        T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 t) (T'.nodeRel 1 t) + cOff t))) →
    (∀ t ∈ Icc 0 τ, ‖T'.node 1 t‖ ≤ ρ →
      (T'.nbg 1 τ).G t =
      (T'.pl.base.Theta0 * T'.pl.base.N0 *
        cos (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 t) (T'.nodeRel 1 t) + cOff t))) •
      T'.pl.xiN 0 t) → |T'.pl.base.Theta0| * T'.pl.base.N0 = A₀ → ∀ t ∈ Icc 0 τ, ‖T'.xc t‖ ≤ ρ →
    DifferentiableAt ℝ T'.pl.ψ t → ∀ (q : Fin 2) (a b' : ℕ), a + b' ≤ Mmax →
    let n := T'.node 1 t; ‖n‖ ≤ ρ → n = T'.node 1 t → let z₀ := T'.nodeRel 1 t; z₀ =
    T'.nodeRel 1 t → let dψ := deriv T'.pl.ψ t; dψ = deriv T'.pl.ψ t → let Ω := T'.pl.Om0 t; Ω =
    T'.pl.Om0 t → let rc := g.rc T'.xc t; rc = g.rc T'.xc t → let ξ0 := T'.pl.xiN 0 t; ξ0 =
    T'.pl.xiN 0 t → z₀ = n - T'.xc t → ‖z₀‖ ≤ 2 * ρ → ρ ≤ g.r₀ / 16 → ‖T'.xc t‖ ≤ g.r₀ / 2 →
    |n.ofLp 1| ≤ ρ → |(T'.xc t).ofLp 1| ≤ ρ → rc = g.r₀ + (T'.xc t).ofLp 1 → 0 < rc →
    rc ≤ g.r₀ + ρ → ‖ξ0‖ = 1 → T'.vSt t = ReducedSystem.vSt g η T'.xc T'.pl.ψ t →
    (∀ (x : R2), ‖x‖ ≤ g.R₀ / 2 → ReducedSystem.vSt g η T'.xc T'.pl.ψ t (T'.xc t + x) =
      (deriv T'.pl.ψ t * (g.rc T'.xc t / (g.rc T'.xc t + x.ofLp 1))) • Frame.rotJ x) →
    ContDiff ℝ ∞ (ReducedSystem.vSt g η T'.xc T'.pl.ψ t) → let c₀ := T'.basePhaseOff t; c₀ =
    T'.basePhaseOff t → let A := Ω / T'.pl.base.N0 ^ 2 * g.r₀; A = Ω / T'.pl.base.N0 ^ 2 * g.r₀ →
    let Φ := fun y ↦ A * cos (T'.pl.base.N0 * (inner ℝ ξ0 (y - T'.xc t) + c₀)); (Φ = fun y ↦
      A * cos (T'.pl.base.N0 * (inner ℝ ξ0 (y - T'.xc t) + c₀))) →
    let Ψ0 := fun y ↦ Φ y * Pr.f (b.ell0⁻¹ • y); (Ψ0 = fun y ↦ Φ y * Pr.f (b.ell0⁻¹ • y)) →
    (let F0 := fun y ↦ Pr.f (b.ell0⁻¹ • y);
      let X0 := fun y ↦ inner ℝ (T'.pl.xiN 0 t) (y - T'.xc t) + T'.basePhaseOff t;
      let Ψ0 := fun y ↦ T'.pl.Om0 t / T'.pl.base.N0 ^ 2 * g.r₀ * cos (T'.pl.base.N0 * X0 y) * F0 y;
      (∀ (y : R2), T'.pl.θL 0 t (y - T'.xc t) =
        T'.pl.base.Theta0 * sin (T'.pl.base.N0 * X0 y) * F0 y) ∧
      (∀ (y : R2), T'.pl.uL 0 t (y - T'.xc t) = vOfPsi g Ψ0 y) ∧
      ∀ (y : R2), T'.pl.omL 0 t (y - T'.xc t) = -(g.rad y)⁻¹ * opL g Ψ0 y) →
    (∀ (y : R2), T'.pl.uL 0 t (y - T'.xc t) = vOfPsi g Ψ0 y) → ContDiff ℝ ∞ Φ →
    ContDiff ℝ ∞ (vOfPsi g Ψ0) → let vq := (derivWithin (T'.node 1) (Icc 0 τ) t).ofLp q; vq =
    (derivWithin (T'.node 1) (Icc 0 τ) t).ofLp q →
    let fS := fun x ↦ (ReducedSystem.vSt g η T'.xc T'.pl.ψ t (n + x)).ofLp q; (fS = fun x ↦
      (ReducedSystem.vSt g η T'.xc T'.pl.ψ t (n + x)).ofLp q) →
    let fB := fun x ↦ (vOfPsi g Ψ0 (n + x)).ofLp q; (fB = fun x ↦ (vOfPsi g Ψ0 (n + x)).ofLp q) →
    ((fun x ↦ ((T'.nbg 1 τ).U t x).ofLp q) = fun x ↦ fS x + fB x + -vq) → ContDiff ℝ ∞ fS →
    ContDiff ℝ ∞ fB → (ContDiff ℝ ∞ fun x ↦ ((T'.nbg 1 τ).U t x).ofLp q) →
    |Analysis.mixedPartial a b' (fun x ↦ ((T'.nbg 1 τ).U t x).ofLp q) 0| ≤
    (KS + KB) * (|dψ| + |Ω|) := by
  intro N1 hN1 hN1ge CH hCH hCH0 KS hKS KB hKB hKS0 hKB0 T₀ T' c βnext τ hrun hB' hN0eq hA0eq htIn
      cOff hc0 hc hlayer0 hAgree hkt hsmooth hsteer hreal hNK hη hStEq ht0' ha hr₀ hR₀ hRr hUeq hU0
      hN0 hN0pos hfn hxi0 r₁ hr₁ hr₁pos hF1 hη1 hTheq hGeq hΘN t ht hxcρ hψd q a b' hab n hnρ hn z₀
      hz₀ dψ hdψ Ω hΩ rc hrc ξ0 hξ0 hz₀def hz₀n hρr hxcs hn1 hxc1 hrcdef hrcpos hrcle hξ0n hvSt
      hform hvsm c₀ hc₀ A hA Φ hΦ Ψ0 hΨ0 hL0 hu0 hΦs hv0s vq hvq fS hfS fB hfB hUfun hfSs hfBs hUs
  have hr₀2 : g.r₀ / 2 ≤ g.r₀ + n 1 := by
    have h1 := (abs_le.mp hn1).1; have h2 : ρ ≤ g.r₀ / 16 := hρr; linarith [g.r₀_pos]
  set cden : ℝ := g.r₀ + n 1 with hcden
  have hcpos : 0 < cden := by linarith
  have hcinv : cden⁻¹ ≤ 2 / g.r₀ := by
    rw [inv_le_comm₀ hcpos (by positivity), inv_div]; exact hr₀2
  obtain ⟨ψS, hψSs, hψSeq, hψSb, hψSid⟩ :=
    Layer.timeRows_weights_ring_s_asm_1_aux_clamp (g.r₀ / 4) (by positivity)
  have hdenS : ∀ s, 0 < cden + ψS s := fun s ↦ by
    have h2 : |ψS s| ≤ 2 * (g.r₀ / 4) := hψSb s; have h3 := neg_abs_le (ψS s)
    have h4 : ρ ≤ g.r₀ / 16 := hρr; have h5 := (abs_le.mp hn1).1; rw [hcden]; linarith [g.r₀_pos]
  have hM₁ : ∀ u : List (Fin 2), u.length ≤ Mmax →
      ((1 : ℝ) + u.length) ^ u.length * (cden⁻¹) ^ (1 + u.length) ≤ CH := by
    intro u hu
    rw [hCH]
    have h1 : ((1 : ℝ) + u.length) ^ u.length ≤ ((1 : ℝ) + Mmax) ^ Mmax := by
      have hul : (u.length : ℝ) ≤ Mmax := by exact_mod_cast hu
      calc ((1 : ℝ) + u.length) ^ u.length ≤ ((1 : ℝ) + Mmax) ^ u.length :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ ((1 : ℝ) + Mmax) ^ Mmax := pow_le_pow_right₀ (by linarith) hu
    have h20 : (0 : ℝ) ≤ 2 / g.r₀ := by have := g.r₀_pos; positivity
    have h21 : (1 : ℝ) ≤ 2 / g.r₀ + 1 := by linarith
    have h2 : (cden⁻¹) ^ (1 + u.length) ≤ (2 / g.r₀ + 1) ^ (1 + Mmax) := by
      calc (cden⁻¹) ^ (1 + u.length) ≤ (2 / g.r₀ + 1) ^ (1 + u.length) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ (2 / g.r₀ + 1) ^ (1 + Mmax) := pow_le_pow_right₀ h21 (by omega)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  set w : List (Fin 2) := List.replicate a (0 : Fin 2) ++ List.replicate b' (1 : Fin 2) with hw
  have hwlen : w.length = a + b' := by simp [hw]
  have hwM : w.length ≤ Mmax := by rw [hwlen]; exact hab
  have h2w : (2 : ℝ) ^ w.length ≤ 2 ^ Mmax := pow_le_pow_right₀ (by norm_num) hwM
  set MS : R2 → ℝ := fun x ↦
      (dψ * rc) * ((((cden + ψS (x 1)) ^ 1)⁻¹) * (Frame.rotJ (z₀ + x)) q) with hMS
  have hMSs : ContDiff ℝ ∞ MS := by
    rw [hMS]
    refine contDiff_const.mul
        ((base_velocity_siteJets_ring_s_asm_1_aux_inv_smooth2 hψSs cden hdenS).mul ?_)
    have : ContDiff ℝ ∞ (fun x : R2 ↦ Frame.rotJ (z₀ + x)) := by
      have hl : ContDiff ℝ ∞ (fun v : R2 ↦ Frame.rotJ v) := by
        have h1 : ContDiff ℝ ∞ (fun v : R2 ↦ v 1) :=
          (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
        rw [contDiff_euclidean]; intro i; fin_cases i <;>
            simp only [Fin.zero_eta, Fin.isValue, Frame.rotJ, Matrix.cons_val_zero, Fin.mk_one,
              Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> fun_prop
      exact hl.comp (contDiff_const.add contDiff_id)
    exact (contDiff_euclidean.1 this) q
  set V : Set R2 := {x | ‖z₀ + x‖ < g.R₀ / 2 ∧ |x 1| < g.r₀ / 4} with hV
  have hVo : IsOpen V := by
    have hc1 : Continuous fun x : R2 ↦ ‖z₀ + x‖ := (continuous_const.add continuous_id).norm
    have hc2 : Continuous fun x : R2 ↦ |x 1| :=
      continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
    rw [hV, Set.ofPred_and]
    exact (isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const)
  have hEqS : EqOn fS MS V := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have hf := hform (z₀ + x) hx1.le
    have e1 : T'.xc t + (z₀ + x) = n + x := by rw [hz₀def]; abel
    rw [e1] at hf
    change (ReducedSystem.vSt g η T'.xc T'.pl.ψ t (n + x)) q =
        (dψ * rc) * ((((cden + ψS (x 1)) ^ 1)⁻¹) * (Frame.rotJ (z₀ + x)) q)
    rw [hf, PiLp.smul_apply, smul_eq_mul, hψSeq (x 1) hx2.le, pow_one]
    have e2 : rc + (z₀ + x) 1 = cden + x 1 := by
      rw [hcden, hrcdef, hz₀def]; simp [PiLp.sub_apply, PiLp.add_apply, hn]; ring
    rw [← e2, ← hdψ, ← hrc]
    rw [div_eq_mul_inv]; ring
  have h0cl : (0 : R2) ∈ closure V := by
    apply mem_closure_of_tendsto (f := fun ε : ℝ ↦ -(ε • z₀)) (b := 𝓝[>] (0 : ℝ))
    · have : Continuous (fun ε : ℝ ↦ -(ε • z₀)) := (continuous_id.smul continuous_const).neg
      have h := this.tendsto 0
      simp only [zero_smul, neg_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
      refine ⟨?_, ?_⟩
      · have e : z₀ + -(ε • z₀) = (1 - ε) • z₀ := by rw [sub_smul, one_smul]; abel
        rw [e, norm_smul, Real.norm_of_nonneg (by linarith [hε.2])]
        have : (1 - ε) * ‖z₀‖ ≤ (1 - ε) * (g.R₀ / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith [hε.2])
        have : (1 - ε) * (g.R₀ / 2) < g.R₀ / 2 := by nlinarith [hε.1, g.R₀_pos]
        linarith
      · show |(-(ε • z₀)) 1| < g.r₀ / 4
        rw [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, abs_neg, abs_mul, abs_of_pos hε.1]
        have hz1 : |z₀ 1| ≤ 2 * ρ :=
          le_trans (by have := PiLp.norm_apply_le z₀ 1; rwa [Real.norm_eq_abs] at this) hz₀n
        nlinarith [hε.1, hε.2, hρr, g.r₀_pos]
  have hjetS : iteratedPartialDeriv w fS 0 = iteratedPartialDeriv w MS 0 := by
    have hc1 : Continuous (iteratedPartialDeriv w fS) :=
      (contDiff_top_iteratedPartialDeriv (indices := w) hfSs).continuous
    have hc2 : Continuous (iteratedPartialDeriv w MS) :=
      (contDiff_top_iteratedPartialDeriv (indices := w) hMSs).continuous
    have heq : EqOn (iteratedPartialDeriv w fS) (iteratedPartialDeriv w MS) V := fun x hx ↦
      iteratedPartialDeriv_congr_of_eqOn hVo hEqS w x hx
    exact heq.closure hc1 hc2 h0cl
  have hbS : |iteratedPartialDeriv w MS 0| ≤ |dψ| * KS := by
    rw [hMS, Analysis.iterPartial_const_mul, abs_mul]
    have hrs : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ (Frame.rotJ (z₀ + x)) q) := by
      have : ContDiff ℝ ∞ (fun x : R2 ↦ Frame.rotJ (z₀ + x)) := by
        rw [contDiff_euclidean]; intro i; fin_cases i <;>
            simp only [Fin.zero_eta, Fin.isValue, Frame.rotJ, PiLp.add_apply, neg_add_rev,
              Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
            fun_prop
      exact (contDiff_euclidean.1 this) q
    have hMM1 : ∀ a1 b1 : ℕ, a1 + b1 ≤ w.length →
        ((1 : ℝ) + a1) ^ a1 * (cden⁻¹) ^ (1 + a1) * (‖z₀‖ + 1) ≤ CH * (2 * ρ + 1) := by
      intro a1 b1 hab1
      have hu : (List.replicate a1 (0 : Fin 2)).length ≤ Mmax := by simp; omega
      have h1 := hM₁ (List.replicate a1 (0 : Fin 2)) hu
      simp only [List.length_replicate] at h1
      exact mul_le_mul h1 (by linarith) (by positivity) hCH0
    have hp := base_velocity_siteJets_ring_s_asm_1_aux_prod_jet0 (fun x : R2 ↦
        ((cden + ψS (x 1)) ^ 1)⁻¹) (fun x : R2 ↦ (Frame.rotJ (z₀ + x)) q)
      (base_velocity_siteJets_ring_s_asm_1_aux_inv_smooth2 hψSs cden hdenS) hrs (fun a ↦
        ((1 : ℝ) + a) ^ a * (cden⁻¹) ^ (1 + a))
      (fun _ ↦ ‖z₀‖ + 1) (fun a ↦ by positivity)
      (fun u ↦ base_velocity_siteJets_ring_s_asm_1_aux_inv_jet hψSs hψSid
        (by positivity) cden hdenS hcpos u)
      (fun v ↦ base_velocity_siteJets_ring_s_asm_1_aux_rotJ_jet z₀ q v) w (CH * (2 * ρ + 1)) hMM1
    calc |dψ * rc| * |iteratedPartialDeriv w (fun x ↦
          ((cden + ψS (x 1)) ^ 1)⁻¹ * (Frame.rotJ (z₀ + x)) q) 0|
        ≤ (|dψ| * (g.r₀ + ρ)) * (2 ^ Mmax * (CH * (2 * ρ + 1))) := by
          refine mul_le_mul ?_ (hp.trans ?_) (abs_nonneg _) (by positivity)
          · rw [abs_mul, abs_of_pos hrcpos]; exact mul_le_mul_of_nonneg_left hrcle (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_right h2w (by positivity)
      _ = |dψ| * KS := by rw [hKS]; ring
  exact base_velocity_siteJets_ring_s_pot_6_aux_jetsB Pr Cg b N₀ A₀ K hK χ₀ hχ η Mmax ρ hρ hN1 hN1ge
      hCH hCH0 hKS hKB hKS0 hKB0 T₀ T' c βnext τ hrun hB' hN0eq hA0eq htIn cOff hc0 hc hlayer0
      hAgree hkt hsmooth hsteer hreal hNK hη hStEq ht0' ha hr₀ hR₀ hRr hUeq hU0 hN0 hN0pos hfn hxi0
      hr₁ hr₁pos hF1 hη1 hTheq hGeq hΘN t ht hxcρ hψd q a b' hab hnρ hn hz₀ hdψ hΩ hrc hξ0 hz₀def
      hz₀n hρr hxcs hn1 hxc1 hrcdef hrcpos hrcle hξ0n hvSt hform hvsm hc₀ hA hΦ hΨ0 hL0 hu0 hΦs hv0s
      hvq hfS hfB hUfun hfSs hfBs hUs hr₀2 hcden hcpos hcinv ψS hψSs hψSeq hψSb hψSid hdenS hM₁ hw
      hwlen hwM (by exact_mod_cast h2w) hMS hMSs hV hVo hEqS h0cl hjetS hbS

/-- Velocity jets at node one: there is `K_J` such that on every partial base run, while node 1
stays within `ρ`, the node background velocity of layer 1 vanishes at the node and its mixed
partials up to order `M_max` are at most `K_J (|ψ'| + |Ω₀|)`, the swirl gradient there is at most
`A₀`, and `A_flat = A₀`. -/
theorem base_velocity_siteJets_ring {g : RingGeom} (Pr : Profiles) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (N₀ A₀ : ℝ)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Mmax : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρR : 4 * ρ ≤ g.R₀)
    (hcore : ∀ y : R2, ‖y‖ ≤ 2 * ρ → Pr.f (b.ell0⁻¹ • y) = 1) :
    ∃ KJ : ℝ, 0 ≤ KJ ∧
    ∀ (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (βnext τ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c βnext (T₀.pl.P 1).Λ
        (T₀.pl.P 1).aPrev τ →
      T'.BaseOKRing Cg b → T'.pl.base.N0 = N₀ → T'.pl.base.A0 = A₀ → T'.pl.tIn 1 = 0 →
      T'.RunRegular 0 τ →
      ∀ (cOff : ℝ → ℝ), cOff 0 = 0 →
        (∀ u ∈ Icc 0 τ, HasDerivWithinAt cOff (inner ℝ (T'.pl.xiN 0 u) (T'.xcDot u)) (Icc 0 τ) u) →
        (∀ t', 0 ≤ t' → ∀ y : R2, T'.pl.θL 0 t' (y - T'.xc t') =
          T'.pl.base.Theta0 * Real.sin
            (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 t') (y - T'.xc t') + cOff t')) *
            Pr.f (b.ell0⁻¹ • y)) →
      (∀ t ∈ Icc 0 τ, ‖T'.xc t‖ ≤ ρ → ‖T'.node 1 t‖ ≤ ρ → DifferentiableAt ℝ T'.pl.ψ t →
        (T'.nbg 1 τ).U t 0 = 0 ∧
        ∀ (q : Fin 2) (a b' : ℕ), a + b' ≤ Mmax →
          ContDiff ℝ ∞ (fun x ↦ (T'.nbg 1 τ).U t x q) ∧
          |Analysis.mixedPartial a b' (fun x ↦ (T'.nbg 1 τ).U t x q) 0| ≤
              KJ * (|deriv T'.pl.ψ t| + |T'.pl.Om0 t|)) ∧
      (∀ t ∈ Icc 0 τ, ‖T'.node 1 t‖ ≤ ρ → ‖(T'.nbg 1 τ).G t‖ ≤ A₀) ∧
      (T'.nbg 1 τ).Aflat = A₀ := by
  by_cases hN₀pos : 0 < N₀
  swap
  · refine ⟨0, le_rfl, ?_⟩
    intro T₀ T' c βnext τ _ _ hN0eq
    exact absurd (hN0eq ▸ T'.pl.base.N0_pos) hN₀pos
  classical
  set N1 : ℝ := max 1 N₀ with hN1
  have hN1ge : 1 ≤ N1 := le_max_left _ _
  set CH : ℝ := ((1 : ℝ) + Mmax) ^ Mmax * (2 / g.r₀ + 1) ^ (1 + Mmax) with hCH
  have hCH0 : 0 ≤ CH := by have := g.r₀_pos; positivity
  set KS : ℝ := (g.r₀ + ρ) * (2 ^ Mmax * (CH * (2 * ρ + 1))) with hKS
  set KB : ℝ := 2 ^ Mmax * (CH * (2 * (g.r₀ / N₀) * N1 ^ Mmax)) with hKB
  have hKS0 : 0 ≤ KS := by have := g.r₀_pos; positivity
  have hKB0 : 0 ≤ KB := by have := g.r₀_pos; have := hN₀pos; positivity
  refine ⟨KS + KB, by positivity, ?_⟩
  intro T₀ T' c βnext τ hrun hB' hN0eq hA0eq htIn _hreg cOff hc0 hc hlayer0
  have hA₀ge : 1 ≤ A₀ := hA0eq ▸ T'.pl.base.A0_ge
  obtain ⟨hA, -, -, hkt, -, -, -, -, -, -, -, -, hsmooth, -, -, -, hsteer, hreal, hNK, -⟩ := id hrun
  have hSt : T'.SteerAlongRun η τ := hsteer
  obtain ⟨hη, hStEq⟩ := hSt
  have ht0' : T'.pl.t 0 = T₀.pl.t 0 := (hA.pl.times 0 le_rfl).1
  have ha : T₀.pl.t 0 = 0 := by rw [← ht0']; exact hB'.t_zero
  rw [ha] at hkt
  have hr₀ := g.r₀_pos
  have hR₀ := g.R₀_pos
  have hRr := g.R₀_le
  have hUeq : ∀ t ∈ Icc (0 : ℝ) τ, ∀ x, (T'.nbg 1 τ).U t x =
      T'.Vlt 1 t (T'.nodeRel 1 t + x) - derivWithin (T'.node 1) (Icc 0 τ) t := by
    intro t ht x
    have h1 : min t τ = t := min_eq_left ht.2
    have h2 : max (min t τ) (T'.pl.tIn 1) = t := by rw [h1, htIn]; exact max_eq_left ht.1
    change T'.Vlt 1 (min t τ) (T'.nodeRel 1 (max (min t τ) (T'.pl.tIn 1)) + x) -
      derivWithin (T'.node 1) (Icc (T'.pl.tIn 1) τ) (max (min t τ) (T'.pl.tIn 1)) = _
    rw [h2, h1, htIn]
  have hU0 : ∀ t ∈ Icc (0 : ℝ) τ, (T'.nbg 1 τ).U t 0 = 0 := by
    intro t ht
    rw [hUeq t ht, add_zero]
    rcases eq_or_lt_of_le hkt with hτ0 | hτ0
    · have ht0 : t = 0 := le_antisymm (hτ0 ▸ ht.2) ht.1
      subst ht0
      have hsing : derivWithin (T'.node 1) (Icc (0 : ℝ) τ) 0 = 0 := by
        rw [← hτ0, Set.Icc_self]
        apply derivWithin_zero_of_not_accPt
        rw [accPt_principal_iff_nhdsWithin, sdiff_self]
        change ¬(𝓝[∅] (0 : ℝ)).NeBot
        rw [nhdsWithin_empty]; exact fun h ↦ h.ne rfl
      have hnode : T'.node 1 0 = T'.xc 0 := by
        have := hNK.insert 1 le_rfl le_rfl (by rw [htIn]; exact hkt); rwa [htIn] at this
      have hrel : T'.nodeRel 1 0 = 0 := by simp [TowerData.nodeRel, hnode]
      rw [hsing, sub_zero, hrel]
      change T'.vStS 0 0 + ∑ i ∈ Finset.range 1, T'.pl.uL i 0 0 = 0
      rw [Finset.sum_range_one]
      have hv : T'.vStS 0 0 = 0 := by
        change T'.vSt 0 (T'.xc 0 + 0) = 0
        rw [add_zero, (hStEq 0 ⟨le_rfl, hkt⟩).1]
        exact (ReducedSystem.vSt_eq_rotation_near_node g η hη T'.xc T'.pl.ψ 0
            (by rw [hB'.xc_zero, norm_zero]; positivity)).2.1
      have hu : T'.pl.uL 0 0 0 = 0 := hB'.v0_init 0
      rw [hv, hu, add_zero]
    · have hd := hNK.nodes 1 le_rfl t (by rw [htIn]; exact ht) ht.1
      rw [htIn] at hd
      rw [hd.derivWithin (uniqueDiffOn_Icc hτ0 t ht), sub_self]
  have hN0 : T'.pl.base.N0 = N₀ := hN0eq
  have hN0pos : 0 < N₀ := hN₀pos
  have hfn : ∀ u, ‖frameE2 (T'.pl.ψ u)‖ = 1 :=
    fun u ↦ BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hxi0 : ∀ u, T'.pl.xiN 0 u = frameE2 (T'.pl.ψ u) := fun u ↦ by simp [Tower.TowerData.xiN]
  set r₁ : ℝ := max ρ (b.ell0 / 4) with hr₁
  have hr₁pos : 0 < r₁ := lt_max_of_lt_right (by have := b.ell0_pos; positivity)
  have hF1 : ∀ n : R2, ‖n‖ ≤ ρ → ∀ x : R2, ‖x‖ < r₁ → Pr.f (b.ell0⁻¹ • (n + x)) = 1 := by
    intro n hn x hx
    rcases le_or_gt (b.ell0 / 4) ρ with hcase | hcase
    · have : r₁ = ρ := max_eq_left hcase
      apply hcore; calc ‖n + x‖ ≤ ‖n‖ + ‖x‖ := norm_add_le _ _
        _ ≤ 2 * ρ := by rw [this] at hx; linarith
    · have : r₁ = b.ell0 / 4 := max_eq_right hcase.le
      apply Pr.hf.eq_one
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos b.ell0_pos, inv_mul_le_iff₀ b.ell0_pos]
      calc ‖n + x‖ ≤ ‖n‖ + ‖x‖ := norm_add_le _ _
        _ ≤ b.ell0 * (1 / 2) := by rw [this] at hx; linarith
  have hη1 : ∀ n : R2, ‖n‖ ≤ ρ → ∀ x : R2, ‖x‖ < r₁ → b.η ‖n + x‖ = 1 := by
    intro n hn x hx
    apply b.η_one
    have : r₁ ≤ g.R₀ / 4 := max_le (by linarith) (by linarith [b.ell0_le])
    calc ‖n + x‖ ≤ ‖n‖ + ‖x‖ := norm_add_le _ _
      _ ≤ g.R₀ / 2 := by linarith
  have hTheq : ∀ t ∈ Icc (0 : ℝ) τ, ‖T'.node 1 t‖ ≤ ρ → ∀ x : R2, ‖x‖ < r₁ → (T'.nbg 1 τ).Th t x =
      b.Gbar0 + T'.pl.base.Theta0 * Real.sin (inner ℝ (T'.pl.base.N0 • T'.pl.xiN 0 t) x +
        T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 t) (T'.nodeRel 1 t) + cOff t)) := by
    intro t ht hn x hx
    have h1 : min t τ = t := min_eq_left ht.2
    have h2 : max (min t τ) (T'.pl.tIn 1) = t := by rw [h1, htIn]; exact max_eq_left ht.1
    have e0 : (T'.nbg 1 τ).Th t x = T'.GamFlat 1 t (T'.nodeRel 1 t + x) := by
      change T'.GamFlat 1 (min t τ) (T'.nodeRel 1 (max (min t τ) (T'.pl.tIn 1)) + x) = _
      rw [h2, h1]
    rw [e0]
    change T'.GamBarS t (T'.nodeRel 1 t + x) + ∑ i ∈ Finset.range 1,
        T'.pl.θL i t (T'.nodeRel 1 t + x) = _
    rw [Finset.sum_range_one]
    have e1 : T'.GamBarS t (T'.nodeRel 1 t + x) = b.Gbar0 := by
      change T'.GamBar (T'.xc t + (T'.nodeRel 1 t + x)) = _
      rw [hB'.GamBar_eq]
      change b.Gbar0 * b.η ‖T'.xc t + (T'.nodeRel 1 t + x)‖ = b.Gbar0
      have : T'.xc t + (T'.nodeRel 1 t + x) = T'.node 1 t + x := by simp [TowerData.nodeRel]; abel
      rw [this, hη1 _ hn x hx, mul_one]
    have e2 : T'.pl.θL 0 t (T'.nodeRel 1 t + x) = T'.pl.base.Theta0 *
        Real.sin (T'.pl.base.N0 *
          (inner ℝ (T'.pl.xiN 0 t) (T'.node 1 t + x - T'.xc t) + cOff t)) := by
      have : T'.nodeRel 1 t + x = (T'.node 1 t + x) - T'.xc t := by simp [TowerData.nodeRel]; abel
      rw [this, hlayer0 t ht.1 (T'.node 1 t + x), hF1 _ hn x hx, mul_one]
    rw [e1, e2]
    congr 2
    have : T'.node 1 t + x - T'.xc t = x + T'.nodeRel 1 t := by simp [TowerData.nodeRel]; abel
    rw [this, inner_add_right, real_inner_smul_left]; ring_nf
  have hGeq : ∀ t ∈ Icc (0 : ℝ) τ, ‖T'.node 1 t‖ ≤ ρ → (T'.nbg 1 τ).G t =
      (T'.pl.base.Theta0 * T'.pl.base.N0 *
        Real.cos (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 t) (T'.nodeRel 1 t) + cOff t))) •
          T'.pl.xiN 0 t := by
    intro t ht hn
    set φ : ℝ := T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 t) (T'.nodeRel 1 t) + cOff t)
    set ξ : R2 := T'.pl.base.N0 • T'.pl.xiN 0 t with hξ
    have hball : IsOpen (Metric.ball (0 : R2) r₁) := Metric.isOpen_ball
    have h0 : (0 : R2) ∈ Metric.ball (0 : R2) r₁ := Metric.mem_ball_self hr₁pos
    have hEq : EqOn ((T'.nbg 1 τ).Th t) (fun x ↦
        b.Gbar0 + ((T'.pl.base.Theta0 * Real.cos φ) * Real.sin (inner ℝ ξ x) +
        (T'.pl.base.Theta0 * Real.sin φ) * Real.cos (inner ℝ ξ x))) (Metric.ball 0 r₁) := by
      intro x hx
      rw [hTheq t ht hn x (mem_ball_zero_iff.mp hx), Real.sin_add]
      change _ = b.Gbar0 + _; ring
    have hpd : ∀ i : Fin 2, pd i ((T'.nbg 1 τ).Th t) 0 = T'.pl.base.Theta0 * Real.cos φ * ξ i := by
      intro i
      have hloc := hEq.eventuallyEq_of_mem (hball.mem_nhds h0)
      change fderiv ℝ ((T'.nbg 1 τ).Th t) 0 (e i) = _
      rw [hloc.fderiv_eq]
      have hd :=
        congrFun (TowerEstimates.backgroundRows_above_aux_pd_trig ξ (T'.pl.base.Theta0 * Real.cos φ)
            (T'.pl.base.Theta0 * Real.sin φ) i) 0
      have e3 : (fun x : R2 ↦ b.Gbar0 + ((T'.pl.base.Theta0 * Real.cos φ) * Real.sin (inner ℝ ξ x) +
          (T'.pl.base.Theta0 * Real.sin φ) * Real.cos (inner ℝ ξ x))) = fun x ↦ b.Gbar0 +
          (fun x ↦ (T'.pl.base.Theta0 * Real.cos φ) * Real.sin (inner ℝ ξ x) +
            (T'.pl.base.Theta0 * Real.sin φ) * Real.cos (inner ℝ ξ x)) x := rfl
      rw [e3, fderiv_const_add]
      have hd' : fderiv ℝ (fun x : R2 ↦ (T'.pl.base.Theta0 * Real.cos φ) * Real.sin (inner ℝ ξ x) +
          (T'.pl.base.Theta0 * Real.sin φ) * Real.cos (inner ℝ ξ x)) 0 (e i) =
          (-(T'.pl.base.Theta0 * Real.sin φ * ξ i)) * Real.sin (inner ℝ ξ 0) +
            (T'.pl.base.Theta0 * Real.cos φ * ξ i) * Real.cos (inner ℝ ξ 0) := hd
      rw [hd', inner_zero_right, Real.sin_zero, Real.cos_zero]; ring
    unfold Layer.Background.G
    rw [hpd 0, hpd 1]
    ext i
    fin_cases i <;> simp [hξ, e] <;> ring
  have hΘN : |T'.pl.base.Theta0| * T'.pl.base.N0 = A₀ := by
    rw [Tower.BaseParams.Theta0, hN0eq, hA0eq, abs_neg, abs_div, abs_of_pos hN₀pos,
        abs_of_pos (by linarith [hA₀ge])]
    field_simp
  refine ⟨fun t ht hxcρ hnρ hψd ↦ ?_, fun t ht hnρ ↦ ?_, ?_⟩
  · refine ⟨hU0 t ht, fun q a b' hab ↦ ?_⟩
    set n : R2 := T'.node 1 t with hn
    set z₀ : R2 := T'.nodeRel 1 t with hz₀
    set dψ : ℝ := deriv T'.pl.ψ t with hdψ
    set Ω : ℝ := T'.pl.Om0 t with hΩ
    set rc : ℝ := g.rc T'.xc t with hrc
    set ξ0 : R2 := T'.pl.xiN 0 t with hξ0
    have hz₀def : z₀ = n - T'.xc t := rfl
    have hz₀n : ‖z₀‖ ≤ 2 * ρ := by
      rw [hz₀def]; calc ‖n - T'.xc t‖ ≤ ‖n‖ + ‖T'.xc t‖ := norm_sub_le _ _
        _ ≤ 2 * ρ := by linarith
    have hρr : ρ ≤ g.r₀ / 16 := by linarith
    have hxcs : ‖T'.xc t‖ ≤ g.r₀ / 2 := by linarith
    have hn1 : |n 1| ≤ ρ :=
      le_trans (by have := PiLp.norm_apply_le n 1; rwa [Real.norm_eq_abs] at this) hnρ
    have hxc1 : |T'.xc t 1| ≤ ρ :=
      le_trans (by have := PiLp.norm_apply_le (T'.xc t) 1; rwa [Real.norm_eq_abs] at this) hxcρ
    have hrcdef : rc = g.r₀ + T'.xc t 1 := rfl
    have hrcpos : 0 < rc := by rw [hrcdef]; have := (abs_le.mp hxc1).1; linarith
    have hrcle : rc ≤ g.r₀ + ρ := by rw [hrcdef]; have := (abs_le.mp hxc1).2; linarith
    have hξ0n : ‖ξ0‖ = 1 := by rw [hξ0, hxi0]; exact hfn t
    have hvSt : T'.vSt t = ReducedSystem.vSt g η T'.xc T'.pl.ψ t := (hStEq t ht).1
    obtain ⟨hform, -, -, -⟩ := ReducedSystem.vSt_eq_rotation_near_node g η hη T'.xc T'.pl.ψ t hxcs
    have hvsm : ContDiff ℝ ∞ (ReducedSystem.vSt g η T'.xc T'.pl.ψ t) :=
      (ReducedSystem.vSt_localized_divFree g η hη T'.xc T'.pl.ψ t hxcs).1.1
    set c₀ : ℝ := T'.basePhaseOff t with hc₀
    set A : ℝ := Ω / T'.pl.base.N0 ^ 2 * g.r₀ with hA
    set Φ : R2 → ℝ := fun y ↦ A * Real.cos (T'.pl.base.N0 * (inner ℝ ξ0 (y - T'.xc t) + c₀)) with hΦ
    set Ψ0 : R2 → ℝ := fun y ↦ Φ y * Pr.f (b.ell0⁻¹ • y) with hΨ0
    have hL0 := hB'.layer0 t ht.1
    have hu0 : ∀ y, T'.pl.uL 0 t (y - T'.xc t) = vOfPsi g Ψ0 y := by grind
    have hΦs : ContDiff ℝ ∞ Φ := by
      rw [hΦ]
      refine contDiff_const.mul (Real.contDiff_cos.comp ?_)
      exact contDiff_const.mul
          (((innerSL ℝ ξ0).contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const)
    have hv0s : ContDiff ℝ ∞ (vOfPsi g Ψ0) :=
      base_velocity_siteJets_ring_s_asm_1_aux_v0_smooth g b Pr Φ hΦs
    set vq : ℝ := (derivWithin (T'.node 1) (Icc 0 τ) t) q with hvq
    set fS : R2 → ℝ := fun x ↦ (ReducedSystem.vSt g η T'.xc T'.pl.ψ t (n + x)) q with hfS
    set fB : R2 → ℝ := fun x ↦ (vOfPsi g Ψ0 (n + x)) q with hfB
    have hUfun : (fun x ↦ (T'.nbg 1 τ).U t x q) = fun x ↦ fS x + fB x + (-vq) := by
      funext x
      rw [hUeq t ht x, PiLp.sub_apply]
      have hV : T'.Vlt 1 t (z₀ + x) = T'.vSt t (T'.xc t + (z₀ + x)) + T'.pl.uL 0 t (z₀ + x) := by
        change T'.vStS t (z₀ + x) + ∑ i ∈ Finset.range 1, T'.pl.uL i t (z₀ + x) = _
        rw [Finset.sum_range_one]; rfl
      have e1 : T'.xc t + (z₀ + x) = n + x := by rw [hz₀def]; abel
      have e2 : z₀ + x = (n + x) - T'.xc t := by rw [hz₀def]; abel
      rw [hV, e1, hvSt, e2, hu0, PiLp.add_apply]
      simp only [hfS, hfB, hvq]; ring
    have hfSs : ContDiff ℝ ∞ fS := by
      have h := hvsm.comp (contDiff_const.add contDiff_id : ContDiff ℝ ∞ fun x : R2 ↦ n + x)
      exact (contDiff_euclidean.1 h) q
    have hfBs : ContDiff ℝ ∞ fB := by
      have h := hv0s.comp (contDiff_const.add contDiff_id : ContDiff ℝ ∞ fun x : R2 ↦ n + x)
      exact (contDiff_euclidean.1 h) q
    have hUs : ContDiff ℝ ∞ (fun x ↦ (T'.nbg 1 τ).U t x q) := by
      rw [hUfun]; exact (hfSs.add hfBs).add contDiff_const
    refine ⟨hUs, ?_⟩
    exact base_velocity_siteJets_ring_s_pot_6_aux_jets Pr Cg b N₀ A₀ K hK χ₀ hχ η Mmax ρ hρ hρR hN1
        hN1ge hCH hCH0 hKS hKB hKS0 hKB0 T₀ T' c βnext τ hrun hB' hN0eq hA0eq htIn cOff hc0 hc
        hlayer0 ‹_› hkt hsmooth hsteer hreal hNK hη hStEq ht0' ha hr₀ hR₀ hRr hUeq hU0 hN0 hN0pos
        hfn hxi0 hr₁ hr₁pos hF1 hη1 hTheq hGeq hΘN t ht hxcρ hψd q a b' hab hnρ hn hz₀ hdψ hΩ hrc
        hξ0 hz₀def hz₀n hρr hxcs hn1 hxc1 hrcdef hrcpos hrcle hξ0n hvSt hform hvsm hc₀ hA hΦ hΨ0 hL0
        hu0 hΦs hv0s hvq hfS hfB hUfun hfSs hfBs hUs
  · rw [hGeq t ht hnρ, norm_smul, hxi0, hfn, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
        hN0, abs_of_pos hN0pos]
    calc |T'.pl.base.Theta0| * N₀ * |Real.cos _| ≤ |T'.pl.base.Theta0| * N₀ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = A₀ := by rw [mul_one, ← hN0, hΘN]
  · have h0τ : (0 : ℝ) ∈ Icc (0 : ℝ) τ := ⟨le_rfl, hkt⟩
    have hnode0 : T'.node 1 0 = 0 := by
      have := hNK.insert 1 le_rfl le_rfl (by rw [htIn]; exact hkt)
      rw [htIn] at this
      rw [this, hB'.xc_zero]
    have hrel0 : T'.nodeRel 1 0 = 0 := by simp [TowerData.nodeRel, hnode0, hB'.xc_zero]
    change ‖(T'.nbg 1 τ).G (T'.nbg 1 τ).tIn‖ = A₀
    have : (T'.nbg 1 τ).tIn = 0 := htIn
    rw [this, hGeq 0 h0τ (by rw [hnode0, norm_zero]; exact hρ), hrel0, inner_zero_right, hc0,
        zero_add, mul_zero,
      Real.cos_zero, mul_one, norm_smul, hxi0, hfn, mul_one, Real.norm_eq_abs, abs_mul, hN0,
        abs_of_pos hN0pos, ← hN0, hΘN]

/-- The base phase offset starts at 0 and has derivative `⟪ξ₀, ẋ_c⟫`. -/
theorem base_stepFacts_ring_s_pot_4_aux_basePhaseOff {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hψ : ContinuousOn T'.pl.ψ (Icc 0 t₁)) (hxc : ContinuousOn T'.xcDot (Icc 0 t₁)) :
    T'.basePhaseOff 0 = 0 ∧
    ∀ u ∈ Icc 0 t₁, HasDerivWithinAt T'.basePhaseOff (inner ℝ (T'.pl.xiN 0 u) (T'.xcDot u))
      (Icc 0 t₁) u := by
  have hxi : (fun s ↦ T'.pl.xiN 0 s) = fun s ↦ frameE2 (T'.pl.ψ s) := by rfl
  have hfr : Continuous (fun a : ℝ ↦ frameE2 a) := by
    unfold frameE2; fun_prop
  have hf : ContinuousOn (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) (Icc 0 t₁) := by
    rw [show (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) = fun s ↦
        inner ℝ (frameE2 (T'.pl.ψ s)) (T'.xcDot s) by
      funext s; rw [show T'.pl.xiN 0 s = frameE2 (T'.pl.ψ s) from congrFun hxi s]]
    exact ContinuousOn.inner (hfr.comp_continuousOn hψ) hxc
  refine ⟨by simp [TowerData.basePhaseOff], fun u hu ↦ ?_⟩
  have : Fact (u ∈ Icc (0 : ℝ) t₁) := ⟨hu⟩
  change HasDerivWithinAt (fun τ ↦
      ∫ s in (0 : ℝ)..τ, inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) _ (Icc 0 t₁) u
  exact intervalIntegral.integral_hasDerivWithinAt_right (a := (0 : ℝ)) (b := u)
    ((hf.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1) (s := Icc 0 t₁)
      (t := Icc 0 t₁)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u) (hf.continuousWithinAt hu)

/-- Derivative of the base wave `A sin(N₀(⟪ξ, z - p⟫ + c))` at `y`. -/
private theorem base_alongRun_ring_s_ba_2_aux_sin_front (ξ p y : R2) (A N0 c : ℝ) :
    HasFDerivAt (fun z : R2 ↦ A * Real.sin (N0 * (inner ℝ ξ (z - p) + c)))
      ((A * (N0 * Real.cos (N0 * (inner ℝ ξ (y - p) + c)))) • innerSL ℝ ξ) y := by
  have h1 : HasFDerivAt (fun z : R2 ↦ inner ℝ ξ (z - p) + c) (innerSL ℝ ξ) y := by
    have := ((innerSL ℝ ξ).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const p))
    simpa using this.add_const c
  have h2 := ((h1.const_mul N0).sin).const_mul A
  refine h2.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

/-- With node 1 within `ρ` and its base phase at most `κδ`, the swirl gradient of the node
background of layer 1 is `c_G Θ₀ N₀ ξ₀` with `|c_G - 1| ≤ κδ²/2`. -/
theorem base_extend_ring_s_root_1_aux_node1G {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b) (ρ κδ t₁ : ℝ)
    (hρℓ : ρ ≤ b.ell0 / 4) (hρR : ρ ≤ g.R₀ / 2) (s : ℝ) (hs : s ∈ Icc 0 t₁)
    (hn1 : ‖T'.node 1 s‖ ≤ ρ)
    (hph : |T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s)
      (T'.node 1 s - T'.xc s) + T'.basePhaseOff s)| ≤ κδ) :
    ∃ cG : ℝ, |cG - 1| ≤ κδ ^ 2 / 2 ∧
      (T'.nbg 1 t₁).G s = (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s := by
  have hs0 : 0 ≤ s := hs.1
  set x1 := T'.node 1 s with hx1
  set X1 : ℝ := inner ℝ (T'.pl.xiN 0 s) (x1 - T'.xc s) + T'.basePhaseOff s with hX1
  refine ⟨Real.cos (T'.pl.base.N0 * X1), ?_, ?_⟩
  · have h1 := Analysis.abs_cos_sub_one_le_sq_div_two (T'.pl.base.N0 * X1)
    have h2 : (T'.pl.base.N0 * X1) ^ 2 ≤ κδ ^ 2 := by
      nlinarith [abs_nonneg (T'.pl.base.N0 * X1), sq_abs (T'.pl.base.N0 * X1)]
    linarith
  · have htIn : T'.pl.tIn 1 = 0 := hB'.t_zero
    have hmin : min s t₁ = s := min_eq_left hs.2
    have hcl : max s (T'.pl.tIn 1) = s := by rw [htIn]; exact max_eq_left hs0
    have hTh : (T'.nbg 1 t₁).Th s = fun x ↦ T'.GamFlat 1 s (T'.nodeRel 1 s + x) := by
      funext x; simp only [TowerData.nbg, hmin, hcl]
    have hGF : ∀ x, T'.GamFlat 1 s (T'.nodeRel 1 s + x) = T'.GamBar (x1 + x) +
        T'.pl.θL 0 s ((x1 + x) - T'.xc s) := by
      intro x
      unfold TowerData.GamFlat TowerData.GamBarS
      simp only [Finset.range_one, Finset.sum_singleton]
      have e1 : T'.xc s + (T'.nodeRel 1 s + x) = x1 + x := by
        rw [hx1]; unfold TowerData.nodeRel; abel
      have e2 : T'.nodeRel 1 s + x = (x1 + x) - T'.xc s := by
        rw [hx1]; unfold TowerData.nodeRel; abel
      rw [e1, ← e2]
    obtain ⟨hθ, -, -⟩ := hB'.layer0 s hs0
    have hθ1 : ∀ᶠ x in 𝓝 (0 : R2), T'.pl.θL 0 s ((x1 + x) - T'.xc s) =
        T'.pl.base.Theta0 * Real.sin
        (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s) ((x1 + x) - T'.xc s) + T'.basePhaseOff s)) := by
      have hρpos : 0 < b.ell0 / 4 := by linarith [b.ell0_pos]
      filter_upwards [Metric.ball_mem_nhds (0 : R2) hρpos] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [hθ (x1 + x)]
      have hF : Pr.f (b.ell0⁻¹ • (x1 + x)) = 1 := by
        apply Pr.hf.eq_one
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr b.ell0_pos)]
        rw [inv_mul_le_iff₀ b.ell0_pos]
        have : ‖x1 + x‖ ≤ ‖x1‖ + ‖x‖ := norm_add_le _ _
        linarith [hn1]
      simp only [hF, mul_one]
    have hflat : HasFDerivAt (fun x : R2 ↦ T'.GamBar (x1 + x)) (0 : R2 →L[ℝ] ℝ) 0 := by
      have h0 : HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (x1 + 0) := by
        rw [add_zero]; exact chainR_burnin_aux_flat b T' hB'.GamBar_eq x1 (hn1.trans hρR)
      have := h0.comp (0 : R2) ((hasFDerivAt_id (0 : R2)).const_add x1)
      rw [ContinuousLinearMap.zero_comp] at this
      exact this
    have hsin : HasFDerivAt (fun x : R2 ↦
        T'.pl.base.Theta0 * Real.sin
        (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s) ((x1 + x) - T'.xc s) + T'.basePhaseOff s)))
        ((T'.pl.base.Theta0 * (T'.pl.base.N0 * Real.cos (T'.pl.base.N0 * X1))) •
          innerSL ℝ (T'.pl.xiN 0 s)) 0 := by
      have h := base_alongRun_ring_s_ba_2_aux_sin_front (T'.pl.xiN 0 s) (T'.xc s - x1)
          (0 : R2) T'.pl.base.Theta0 T'.pl.base.N0 (T'.basePhaseOff s)
      have e : ∀ z : R2, z - (T'.xc s - x1) = (x1 + z) - T'.xc s := fun z ↦ by abel
      simp only [e] at h
      simpa [hX1] using h
    have hθd : HasFDerivAt (fun x : R2 ↦ T'.pl.θL 0 s ((x1 + x) - T'.xc s))
        ((T'.pl.base.Theta0 * (T'.pl.base.N0 * Real.cos (T'.pl.base.N0 * X1))) •
          innerSL ℝ (T'.pl.xiN 0 s)) 0 :=
      hsin.congr_of_eventuallyEq hθ1
    have hsum : HasFDerivAt (fun x : R2 ↦ T'.GamBar (x1 + x) + T'.pl.θL 0 s ((x1 + x) - T'.xc s))
        ((0 : R2 →L[ℝ] ℝ) + (T'.pl.base.Theta0 * (T'.pl.base.N0 * Real.cos (T'.pl.base.N0 * X1))) •
          innerSL ℝ (T'.pl.xiN 0 s)) 0 := hflat.add hθd
    rw [zero_add] at hsum
    have hTh' : (T'.nbg 1 t₁).Th s = fun x ↦
        T'.GamBar (x1 + x) + T'.pl.θL 0 s ((x1 + x) - T'.xc s) := by
      grind
    unfold Layer.Background.G
    have hpd : ∀ i : Fin 2, pd i ((T'.nbg 1 t₁).Th s) 0 =
        (T'.pl.base.Theta0 * (T'.pl.base.N0 * Real.cos (T'.pl.base.N0 * X1))) *
        (T'.pl.xiN 0 s) i := by
      intro i
      change fderiv ℝ ((T'.nbg 1 t₁).Th s) 0 (e i) = _
      rw [hTh', hsum.fderiv]
      simp [innerSL_apply_apply, e, EuclideanSpace.inner_single_right]
    rw [hpd 0, hpd 1]
    have hvec : ∀ v : R2, (v 0) • e 0 + (v 1) • e 1 = v := fun v ↦ by
      ext i; fin_cases i <;> simp [e]
    calc (T'.pl.base.Theta0 * (T'.pl.base.N0 * Real.cos (T'.pl.base.N0 * X1)) * (T'.pl.xiN 0 s) 0) •
          e 0 + (T'.pl.base.Theta0 *
            (T'.pl.base.N0 * Real.cos (T'.pl.base.N0 * X1)) * (T'.pl.xiN 0 s) 1) • e 1
        = (T'.pl.base.Theta0 * (T'.pl.base.N0 * Real.cos (T'.pl.base.N0 * X1))) •
          (((T'.pl.xiN 0 s) 0) • e 0 + ((T'.pl.xiN 0 s) 1) • e 1) := by
          rw [smul_add, smul_smul, smul_smul]
      _ = (Real.cos (T'.pl.base.N0 * X1) * (T'.pl.base.Theta0 * T'.pl.base.N0)) •
          (T'.pl.xiN 0 s) := by rw [hvec]; ring_nf

/-- `⟪(-cos θ, -sin θ), w⟫ = -⟪e₂(θ), J w⟫`. -/
private theorem base_alongRun_ring_s_tr_5_aux_frame_alg (θ : ℝ) (w : R2) :
    inner ℝ ((-(Real.cos θ)) • (e 0 : R2) + (-(Real.sin θ)) • e 1) w =
      -inner ℝ (Layer.frameE2 θ) (Frame.rotJ w) := by
  unfold Layer.frameE2 Frame.rotJ
  simp [e, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]

/-- Near the centre the ring steering velocity is at most `4/3 |ψ'| ‖x‖` and differs from the
rotation `ψ' J x` by at most `4/r₀ |ψ'| ‖x‖²`. -/
theorem base_alongRun_ring_s_tr_5_aux_vst_core (g : RingGeom) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η)
    (xc : ℝ → R2) (ψ : ℝ → ℝ)
    (t : ℝ) (hxc : ‖xc t‖ ≤ g.r₀ / 2) (x : R2) (hx : ‖x‖ ≤ g.R₀ / 2) :
    ‖ReducedSystem.vSt g η xc ψ t (xc t + x)‖ ≤ 4 / 3 * |deriv ψ t| * ‖x‖ ∧
      ‖ReducedSystem.vSt g η xc ψ t (xc t + x) - (deriv ψ t) • Frame.rotJ x‖ ≤
        4 / g.r₀ * |deriv ψ t| * ‖x‖ ^ 2 := by
  obtain ⟨hcoreF, -, -, -⟩ := ReducedSystem.vSt_eq_rotation_near_node g η hη xc ψ t hxc
  have hr := g.r₀_pos
  have hR := g.R₀_le
  have hform := hcoreF x hx
  have hx1 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; simpa using this
  have hrc : g.r₀ / 2 ≤ g.rc xc t := by
    have h1 : |(xc t) 1| ≤ ‖xc t‖ := by have := PiLp.norm_apply_le (xc t) 1; simpa using this
    change g.r₀ / 2 ≤ g.r₀ + (xc t) 1
    have := (abs_le.mp h1).1; linarith
  have hden : g.r₀ / 4 ≤ g.rc xc t + x 1 := by have := (abs_le.mp hx1).1; nlinarith
  have hdenpos : 0 < g.rc xc t + x 1 := by linarith
  have hrcpos : 0 < g.rc xc t := by linarith
  have hratio : g.rc xc t / (g.rc xc t + x 1) ≤ 4 / 3 := by
    rw [div_le_div_iff₀ hdenpos (by norm_num)]
    have := (abs_le.mp hx1).1; nlinarith
  have hratio0 : 0 ≤ g.rc xc t / (g.rc xc t + x 1) := by positivity
  have hJ : ‖Frame.rotJ x‖ = ‖x‖ := ReducedSystem.norm_rotJ x
  refine ⟨?_, ?_⟩
  · rw [hform, norm_smul, hJ, Real.norm_eq_abs, abs_mul, abs_of_nonneg hratio0]
    calc |deriv ψ t| * (g.rc xc t / (g.rc xc t + x 1)) * ‖x‖ ≤
          |deriv ψ t| * (4 / 3) * ‖x‖ := by gcongr
      _ = 4 / 3 * |deriv ψ t| * ‖x‖ := by ring
  · rw [hform, ← sub_smul, norm_smul, hJ, Real.norm_eq_abs]
    have hdiff : deriv ψ t * (g.rc xc t / (g.rc xc t + x 1)) - deriv ψ t =
        deriv ψ t * (-(x 1) / (g.rc xc t + x 1)) := by grind
    rw [hdiff, abs_mul, abs_div, abs_neg]
    have h2 : |x 1| / |g.rc xc t + x 1| ≤ 4 / g.r₀ * ‖x‖ := by
      rw [abs_of_pos hdenpos, div_le_iff₀ hdenpos]
      calc |x 1| ≤ ‖x‖ := hx1
        _ = 4 / g.r₀ * ‖x‖ * (g.r₀ / 4) := by field_simp
        _ ≤ 4 / g.r₀ * ‖x‖ * (g.rc xc t + x 1) := by gcongr
    calc |deriv ψ t| * (|x 1| / |g.rc xc t + x 1|) * ‖x‖ ≤
          |deriv ψ t| * (4 / g.r₀ * ‖x‖) * ‖x‖ := by gcongr
      _ = 4 / g.r₀ * |deriv ψ t| * ‖x‖ ^ 2 := by ring

/-- Rate of the phase of a point `z` against the frame `e₂(ψ)`: its derivative is the frame
component of the steering velocity minus the rotation, which is at most `4/r₀ |ψ'| ‖z - x_c‖²`. -/
theorem base_alongRun_ring_s_tr_5_aux_phase_rate (g : RingGeom) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η)
    (ψ c : ℝ → ℝ) (xc z : ℝ → R2) (S : Set ℝ) (s : ℝ) (xc' v : R2)
    (hψ : HasDerivWithinAt ψ (deriv ψ s) S s) (hxc : HasDerivWithinAt xc xc' S s)
    (hz : HasDerivWithinAt z (ReducedSystem.vSt g η xc ψ s (z s) + v) S s)
    (hc : HasDerivWithinAt c (inner ℝ (Layer.frameE2 (ψ s)) xc') S s)
    (hv : inner ℝ (Layer.frameE2 (ψ s)) v = 0)
    (hxcs : ‖xc s‖ ≤ g.r₀ / 2) (hzs : ‖z s - xc s‖ ≤ g.R₀ / 2) :
    HasDerivWithinAt (fun u ↦ inner ℝ (Layer.frameE2 (ψ u)) (z u - xc u) + c u)
        (inner ℝ (Layer.frameE2 (ψ s)) (ReducedSystem.vSt g η xc ψ s (z s) -
          (deriv ψ s) • Frame.rotJ (z s - xc s))) S s ∧
      |inner ℝ (Layer.frameE2 (ψ s)) (ReducedSystem.vSt g η xc ψ s (z s) -
          (deriv ψ s) • Frame.rotJ (z s - xc s))| ≤
        4 / g.r₀ * |deriv ψ s| * ‖z s - xc s‖ ^ 2 := by
  have hξ : HasDerivWithinAt (fun u ↦ Layer.frameE2 (ψ u))
      ((deriv ψ s) • ((-(Real.cos (ψ s))) • e 0 + (-(Real.sin (ψ s))) • e 1)) S s := by
    have h1 : HasDerivAt (fun φ ↦ Layer.frameE2 φ) ((-(Real.cos (ψ s))) • e 0 +
        (-(Real.sin (ψ s))) • e 1) (ψ s) := by
      unfold Layer.frameE2
      exact ((Real.hasDerivAt_sin (ψ s)).neg.smul_const (e 0)).add
          ((Real.hasDerivAt_cos (ψ s)).smul_const (e 1))
    exact h1.scomp_hasDerivWithinAt s hψ
  have hw : HasDerivWithinAt (fun u ↦ z u - xc u)
      (ReducedSystem.vSt g η xc ψ s (z s) + v - xc') S s :=
    hz.sub hxc
  have hraw := (hξ.inner ℝ hw).add hc
  have halg := base_alongRun_ring_s_tr_5_aux_frame_alg (ψ s) (z s - xc s)
  have key : inner ℝ ((-(Real.cos (ψ s))) • (e 0 : R2) + (-(Real.sin (ψ s))) • e 1) (z s) -
      inner ℝ ((-(Real.cos (ψ s))) • (e 0 : R2) + (-(Real.sin (ψ s))) • e 1) (xc s) =
      -inner ℝ (Layer.frameE2 (ψ s)) (Frame.rotJ (z s - xc s)) := by
        rw [← inner_sub_right]; exact halg
  refine ⟨hraw.congr_deriv ?_, ?_⟩
  · simp only [inner_smul_left, inner_sub_right, inner_add_right, RCLike.conj_to_real,
        inner_smul_right, hv]
    linear_combination (deriv ψ s) * key
  · have hcore := (base_alongRun_ring_s_tr_5_aux_vst_core g η hη xc ψ s hxcs (z s - xc s) hzs).2
    rw [add_sub_cancel] at hcore
    calc |inner ℝ (Layer.frameE2 (ψ s)) (ReducedSystem.vSt g η xc ψ s (z s) -
          (deriv ψ s) • Frame.rotJ (z s - xc s))|
        ≤ ‖Layer.frameE2 (ψ s)‖ * ‖ReducedSystem.vSt g η xc ψ s (z s) -
          (deriv ψ s) • Frame.rotJ (z s - xc s)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ 1 * (4 / g.r₀ * |deriv ψ s| * ‖z s - xc s‖ ^ 2) := by
          rw [BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2]
          exact mul_le_mul_of_nonneg_left hcore (by norm_num)
      _ = 4 / g.r₀ * |deriv ψ s| * ‖z s - xc s‖ ^ 2 := one_mul _

/-- A function starting at 0 with derivative at most `B` in size stays below `B s`. -/
theorem base_alongRun_ring_s_tr_5_aux_lin_bound (X X' : ℝ → ℝ) (τ B : ℝ)
    (hX : ∀ u ∈ Icc (0 : ℝ) τ, HasDerivWithinAt X (X' u) (Icc 0 τ) u)
    (hB : ∀ u ∈ Icc (0 : ℝ) τ, |X' u| ≤ B)
    (h0 : X 0 = 0) : ∀ s ∈ Icc (0 : ℝ) τ, |X s| ≤ B * s := by
  intro s hs
  have h := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le hX
    (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hB u hu) (left_mem_Icc.2 (hs.1.trans hs.2)) hs
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1] at h
  exact h

/-- Buoyancy ratio near radius `r₀`: `|(r₀/r)³ - 1| ≤ 5.1 d/r₀`, and the relative error of
`2(Γ₀ + θ)/r³` against `2Γ₀/r₀³` is at most `|θ|/Γ₀ (1 + 5.1 d/r₀) + 5.1 d/r₀`, for
`|r - r₀| ≤ d ≤ r₀/8`. -/
private theorem base_alongRun_ring_s_tr_5_aux_kappa_ratio (Γ₀ θ r₀ r d : ℝ)
    (hΓ₀ : 0 < Γ₀) (hr₀ : 0 < r₀)
    (hd : |r - r₀| ≤ d) (hd' : d ≤ r₀ / 8) :
    |(r₀ / r) ^ 3 - 1| ≤ 5.1 * (d / r₀) ∧
      |(2 * (Γ₀ + θ) / r ^ 3) / (2 * Γ₀ / r₀ ^ 3) - 1| ≤ |θ| / Γ₀ * (1 + 5.1 * (d / r₀)) +
          5.1 * (d / r₀) := by
  obtain ⟨hlo, _⟩ := abs_le.1 hd
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  have hr : 7 * r₀ / 8 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hcube : |(r₀ / r) ^ 3 - 1| ≤ 5.1 * (d / r₀) := by
    have e1 : (r₀ / r) ^ 3 - 1 = (r₀ - r) * ((r₀ ^ 2 + r₀ * r + r ^ 2) / r ^ 3) := by grind
    rw [e1, abs_mul]
    have hnum : (r₀ ^ 2 + r₀ * r + r ^ 2) / r ^ 3 ≤ 5.1 / r₀ := by
      rw [div_le_div_iff₀ (pow_pos hrpos 3) hr₀]
      nlinarith [mul_pos hr₀ hrpos, pow_pos hrpos 2, pow_pos hr₀ 2,
          mul_le_mul_of_nonneg_left hr (le_of_lt (pow_pos hrpos 2)),
        mul_le_mul_of_nonneg_left hr hr₀.le]
    have hnum0 : 0 ≤ (r₀ ^ 2 + r₀ * r + r ^ 2) / r ^ 3 := by positivity
    calc |r₀ - r| * |(r₀ ^ 2 + r₀ * r + r ^ 2) / r ^ 3| ≤ d * (5.1 / r₀) := by
          rw [abs_of_nonneg hnum0, abs_sub_comm]; exact mul_le_mul hd hnum hnum0 hd0
      _ = 5.1 * (d / r₀) := by ring
  refine ⟨hcube, ?_⟩
  have e2 : (2 * (Γ₀ + θ) / r ^ 3) / (2 * Γ₀ / r₀ ^ 3) - 1 = (θ / Γ₀) * (r₀ / r) ^ 3 +
      ((r₀ / r) ^ 3 - 1) := by
    grind
  rw [e2]
  have h3 : |(r₀ / r) ^ 3| ≤ 1 + 5.1 * (d / r₀) := by
    have := abs_sub_abs_le_abs_sub ((r₀ / r) ^ 3) 1; rw [abs_one] at this; linarith
  calc |θ / Γ₀ * (r₀ / r) ^ 3 + ((r₀ / r) ^ 3 - 1)| ≤ |θ / Γ₀ * (r₀ / r) ^ 3| + |(r₀ / r) ^ 3 -
        1| := abs_add_le _ _
    _ ≤ |θ| / Γ₀ * (1 + 5.1 * (d / r₀)) + 5.1 * (d / r₀) := by
        rw [abs_mul, abs_div, abs_of_pos hΓ₀]
        exact add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) hcube

/-- `|v₁/r| ≤ 2‖v‖/r₀` for `r ≥ r₀/2`. -/
private theorem base_alongRun_ring_s_tr_5_aux_mu_node (r₀ r : ℝ) (v : R2) (hr₀ : 0 < r₀)
    (hr : r₀ / 2 ≤ r) :
    |v 1 / r| ≤ 2 * ‖v‖ / r₀ := by
  have hrpos : 0 < r := by linarith
  have hv1 : |v 1| ≤ ‖v‖ := by have := PiLp.norm_apply_le v 1; simpa using this
  rw [abs_div, abs_of_pos hrpos, div_le_div_iff₀ hrpos hr₀]
  nlinarith [norm_nonneg v]

/-- Under the node kinematics the centre has derivative `ẋ_c` on `[0, τ]`. -/
theorem base_alongRun_ring_s_tr_5_aux_xcDot {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : TowerData g κc Pr) (k : ℕ) (τ : ℝ)
    (hkin : T.NodeKinematics k τ) :
      ∀ s ∈ Icc 0 τ, HasDerivWithinAt T.xc (T.xcDot s) (Icc 0 τ) s := by
  intro s hs
  have hc := hkin.centre s hs
  set V := ∑ m ∈ Finset.range (k + 2), if T.pl.tIn m ≤ s then T.cwt m s • T.pl.uL m s 0 else 0
  suffices hD : T.xcDot s = V by rw [hD]; exact hc
  unfold TowerData.xcDot nodeVel
  rcases lt_or_eq_of_le hs.2 with hlt | heq
  · have hmem : Icc 0 τ ∈ 𝓝[Ici 0] s :=
      mem_nhdsWithin.2 ⟨Iio τ, isOpen_Iio, hlt, fun y hy ↦ ⟨hy.2, le_of_lt hy.1⟩⟩
    have h2 : HasDerivWithinAt T.xc V (Ici 0) s := hc.mono_of_mem_nhdsWithin hmem
    exact h2.derivWithin (uniqueDiffOn_Ici 0 s hs.1)
  · subst heq
    exact hkin.centre_at.derivWithin (uniqueDiffOn_Ici 0 s hs.1)

/-- Stretching at node 1 on the base stage: `μ` is the radial velocity of the node over its radius,
the radius stays at least `r₀/2`, `|μ| ≤ 2W/r₀`, `|∫μ| ≤ 2W/r₀ u`, and `μ` is continuous. -/
theorem base_alongRun_ring_s_tr_5_aux_node1_mu {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : TowerData g κc Pr)
    (τ ρ W : ℝ) (hkin : T.NodeKinematics 0 τ) (ht0 : T.pl.t 0 = 0) (hτ : 0 < τ)
    (hF : ∀ u ∈ Icc 0 τ, ‖T.node 1 u‖ ≤ ρ) (hρ : ρ ≤ g.R₀ / 2)
    (hW : ∀ u ∈ Icc 0 τ, ‖T.Vlt 1 u (T.nodeRel 1 u)‖ ≤ W) :
    (∀ u ∈ Icc 0 τ, (T.nbg 1 τ).mu u = (T.Vlt 1 u (T.nodeRel 1 u)) 1 / (T.nbg 1 τ).rc u ∧
      (T.nbg 1 τ).rc u = g.r₀ + (T.node 1 u) 1 ∧ g.r₀ / 2 ≤ (T.nbg 1 τ).rc u ∧
      |(T.nbg 1 τ).mu u| ≤ 2 * W / g.r₀ ∧ |(T.nbg 1 τ).imu u| ≤ 2 * W / g.r₀ * u) ∧
    ContinuousOn (T.nbg 1 τ).mu (Icc 0 τ) := by
  have hR := g.R₀_le
  have hr := g.r₀_pos
  have htIn1 : T.pl.tIn 1 = 0 := by
    change T.pl.t (1 - 1) = 0; rw [show (1 : ℕ) - 1 = 0 from rfl, ht0]
  have hcl : ∀ u ∈ Icc 0 τ, max (min u τ) (T.pl.tIn 1) = u := fun u hu ↦ by grind
  have hnode : ∀ u ∈ Icc (T.pl.tIn 1) τ,
      HasDerivWithinAt (T.node 1) (T.Vlt 1 u (T.nodeRel 1 u)) (Icc (T.pl.tIn 1) τ) u :=
    fun u hu ↦ hkin.nodes 1 (by omega) u hu (by rw [htIn1] at hu; exact hu.1)
  have hτ' : T.pl.tIn 1 < τ := by rw [htIn1]; exact hτ
  have hpt : ∀ u ∈ Icc 0 τ, (T.nbg 1 τ).mu u = (T.Vlt 1 u (T.nodeRel 1 u)) 1 / (T.nbg 1 τ).rc u ∧
      (T.nbg 1 τ).rc u = g.r₀ + (T.node 1 u) 1 := by
    intro u hu
    have hu' : u ∈ Icc (T.pl.tIn 1) τ := by rw [htIn1]; exact hu
    have hd := TowerData.nbg_mu_eq_aux_clampExt (T.node 1) (fun u ↦ T.Vlt 1 u (T.nodeRel 1 u))
        (T.pl.tIn 1) τ hτ'
      hnode u hu'
    have hvel : nodeVel (T.nbg 1 τ).xc u = T.Vlt 1 u (T.nodeRel 1 u) := by
      change derivWithin (fun s ↦ T.node 1 (max (min s τ) (T.pl.tIn 1)) +
          (s - max (min s τ) (T.pl.tIn 1)) •
        derivWithin (T.node 1) (Icc (T.pl.tIn 1) τ) (max (min s τ) (T.pl.tIn 1))) (Ici 0) u = _
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 u (Set.mem_Ici.2 hu.1))
    have hrc : (T.nbg 1 τ).rc u = g.r₀ + (T.node 1 u) 1 := by
      change g.rad (T.node 1 (max (min u τ) (T.pl.tIn 1)) + (u - max (min u τ) (T.pl.tIn 1)) •
        derivWithin (T.node 1) (Icc (T.pl.tIn 1) τ) (max (min u τ) (T.pl.tIn 1))) = _
      rw [hcl u hu, sub_self, zero_smul, add_zero]
      simp [RingGeom.rad, Ring3D.rr]
    refine ⟨?_, hrc⟩
    change (nodeVel (T.nbg 1 τ).xc u) 1 / g.rc (T.nbg 1 τ).xc u = _
    rw [hvel]
    rfl
  have hrclo : ∀ u ∈ Icc 0 τ, g.r₀ / 2 ≤ (T.nbg 1 τ).rc u := fun u hu ↦ by
    rw [(hpt u hu).2]
    have h1 : |(T.node 1 u) 1| ≤ ‖T.node 1 u‖ := by
      have := PiLp.norm_apply_le (T.node 1 u) 1; simpa using this
    have := (abs_le.1 (h1.trans (hF u hu))).1
    linarith
  have hmu : ∀ u ∈ Icc 0 τ, |(T.nbg 1 τ).mu u| ≤ 2 * W / g.r₀ := fun u hu ↦ by
    rw [(hpt u hu).1]
    exact (base_alongRun_ring_s_tr_5_aux_mu_node g.r₀ _ _ hr (hrclo u hu)).trans
      (div_le_div_of_nonneg_right (by nlinarith [hW u hu]) hr.le)
  have hcont : ContinuousOn (T.nbg 1 τ).mu (Icc 0 τ) := by
    have hV : ContinuousOn (fun u ↦ (T.Vlt 1 u (T.nodeRel 1 u)) 1) (Icc 0 τ) := by
      have h := hkin.nodes_cont 1 (by omega)
      rw [htIn1] at h
      exact (PiLp.continuous_apply 2 _ 1).comp_continuousOn h
    have hN : ContinuousOn (fun u ↦ g.r₀ + (T.node 1 u) 1) (Icc 0 τ) := by
      have h := (hkin.nodes_C1 1 (by omega)).continuousOn
      rw [htIn1] at h
      exact continuousOn_const.add ((PiLp.continuous_apply 2 _ 1).comp_continuousOn h)
    have hq : ContinuousOn (fun u ↦
        (T.Vlt 1 u (T.nodeRel 1 u)) 1 / (g.r₀ + (T.node 1 u) 1)) (Icc 0 τ) :=
      hV.div hN fun u hu ↦ by have := hrclo u hu; rw [(hpt u hu).2] at this; linarith
    exact hq.congr fun u hu ↦ by rw [(hpt u hu).1, (hpt u hu).2]
  refine ⟨fun u hu ↦ ⟨(hpt u hu).1, (hpt u hu).2, hrclo u hu, hmu u hu, ?_⟩, hcont⟩
  have himu : (T.nbg 1 τ).imu u = ∫ s in (0 : ℝ)..u, (T.nbg 1 τ).mu s := by
    change (∫ s in (T.pl.tIn 1)..u, (T.nbg 1 τ).mu s) = _; rw [htIn1]
  rw [himu]
  have hb : ∀ s ∈ Set.uIoc (0 : ℝ) u, ‖(T.nbg 1 τ).mu s‖ ≤ 2 * W / g.r₀ := fun s hs ↦ by
    rw [Real.norm_eq_abs]
    rw [Set.uIoc_of_le hu.1] at hs
    exact hmu s ⟨hs.1.le, hs.2.trans hu.2⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at h
  exact h

/-- Buoyancy at node 1 on the base stage: `κ_C = 2(Γ₀ + θ)/r³` with relative error against `κ_c`
bounded as in `base_alongRun_ring_s_tr_5_aux_kappa_ratio`, and `κ_C` is `C¹`. -/
theorem base_alongRun_ring_s_tr_5_aux_node1_kappa {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : TowerData g κc Pr)
    (τ ρ Γ₀ Θb : ℝ) (θ : ℝ → ℝ) (hkin : T.NodeKinematics 0 τ) (ht0 : T.pl.t 0 = 0)
    (hF : ∀ u ∈ Icc 0 τ, ‖T.node 1 u‖ ≤ ρ) (hρ : ρ ≤ g.R₀ / 2)
    (hΓ₀ : 0 < Γ₀) (hκ : κc = 2 * Γ₀ / g.r₀ ^ 3)
    (hGam : ∀ u ∈ Icc 0 τ, T.GamFlat 1 u (T.nodeRel 1 u) = Γ₀ + θ u)
    (hθ : ∀ u ∈ Icc 0 τ, |θ u| ≤ Θb)
    (hGamC1 : ContDiffOn ℝ 1 (fun u ↦ T.GamFlat 1 u (T.nodeRel 1 u)) (Icc 0 τ)) :
    (∀ u ∈ Icc 0 τ, (T.nbg 1 τ).kappaC u = 2 * (Γ₀ + θ u) / (g.r₀ + (T.node 1 u) 1) ^ 3 ∧
      |(T.nbg 1 τ).kappaC u / κc - 1| ≤ Θb / Γ₀ * (1 + 5.1 * (ρ / g.r₀)) + 5.1 * (ρ / g.r₀)) ∧
    ContDiffOn ℝ 1 (fun u ↦ (T.nbg 1 τ).kappaC u) (Icc 0 τ) := by
  have hR := g.R₀_le
  have hr := g.r₀_pos
  have htIn1 : T.pl.tIn 1 = 0 := by
    change T.pl.t (1 - 1) = 0; rw [show (1 : ℕ) - 1 = 0 from rfl, ht0]
  have hcl : ∀ u ∈ Icc 0 τ, max (min u τ) (T.pl.tIn 1) = u := fun u hu ↦ by grind
  have hform : ∀ u ∈ Icc 0 τ, (T.nbg 1 τ).kappaC u =
      2 * T.GamFlat 1 u (T.nodeRel 1 u) / (g.r₀ + (T.node 1 u) 1) ^ 3 := by
    intro u hu
    change 2 * (T.GamFlat 1 (min u τ) (T.nodeRel 1 (max (min u τ) (T.pl.tIn 1)) + 0)) /
      g.rad (T.node 1 (max (min u τ) (T.pl.tIn 1)) + (u - max (min u τ) (T.pl.tIn 1)) •
        derivWithin (T.node 1) (Icc (T.pl.tIn 1) τ) (max (min u τ) (T.pl.tIn 1))) ^ 3 = _
    rw [hcl u hu, min_eq_left hu.2, add_zero, sub_self, zero_smul, add_zero]
    simp [RingGeom.rad, Ring3D.rr]
  have hn1 : ∀ u ∈ Icc 0 τ, |(T.node 1 u) 1| ≤ ρ := fun u hu ↦ by
    have := PiLp.norm_apply_le (T.node 1 u) 1; simp at this; exact this.trans (hF u hu)
  refine ⟨fun u hu ↦ ⟨by rw [hform u hu, hGam u hu], ?_⟩, ?_⟩
  · have hd : |g.r₀ + (T.node 1 u) 1 - g.r₀| ≤ ρ := by rw [add_sub_cancel_left]; exact hn1 u hu
    have h :=
      (base_alongRun_ring_s_tr_5_aux_kappa_ratio Γ₀ (θ u) g.r₀ (g.r₀ + (T.node 1 u) 1) ρ
          hΓ₀ hr hd (by linarith)).2
    rw [hform u hu, hGam u hu]
    have h51 : 0 ≤ 1 + 5.1 * (ρ / g.r₀) := by
      have : 0 ≤ ρ := (abs_nonneg _).trans (hn1 u hu); positivity
    have h' :=
      h.trans
          (add_le_add (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (hθ u hu) hΓ₀.le) h51) le_rfl)
    have key : ∀ K : ℝ, K = 2 * Γ₀ / g.r₀ ^ 3 →
        |2 * (Γ₀ + θ u) / (g.r₀ + (T.node 1 u) 1) ^ 3 / K - 1| ≤ Θb / Γ₀ * (1 + 5.1 * (ρ / g.r₀)) +
            5.1 * (ρ / g.r₀) := by
      grind
    exact key κc hκ
  · have hN : ContDiffOn ℝ 1 (fun u ↦ g.r₀ + (T.node 1 u) 1) (Icc 0 τ) := by
      have h := hkin.nodes_C1 1 (by omega)
      rw [htIn1] at h
      exact contDiffOn_const.add
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp_contDiffOn h)
    have hq : ContDiffOn ℝ 1 (fun u ↦
        2 * T.GamFlat 1 u (T.nodeRel 1 u) / (g.r₀ + (T.node 1 u) 1) ^ 3) (Icc 0 τ) := by
      refine (contDiffOn_const.mul hGamC1).div (hN.pow 3) fun u hu ↦ ?_
      have := (abs_le.1 (hn1 u hu)).1
      have : 0 < g.r₀ + (T.node 1 u) 1 := by linarith
      positivity
    exact hq.congr fun u hu ↦ hform u hu

/-- Where the stream function is `A cos(N₀(⟪ξ, z - p⟫ + c))`, its velocity is orthogonal to `ξ` with
length `|A N₀ sin(...)| ‖ξ‖ / r`. -/
private theorem base_alongRun_ring_s_unq_3_aux_v0_front (g : RingGeom) (A N₀ c : ℝ)
    (ξ p y : R2) (Ψ : R2 → ℝ)
    (hΨ : Ψ =ᶠ[𝓝 y] fun z ↦ A * Real.cos (N₀ * (inner ℝ ξ (z - p) + c))) :
    inner ℝ ξ (vOfPsi g Ψ y) = 0 ∧
      ‖vOfPsi g Ψ y‖ = |(Ring3D.rr g.r₀ y)⁻¹| * |A * N₀ *
        Real.sin (N₀ * (inner ℝ ξ (y - p) + c))| * ‖ξ‖ := by
  set S := Real.sin (N₀ * (inner ℝ ξ (y - p) + c)) with hS
  have hX : HasFDerivAt (fun z : R2 ↦ inner ℝ ξ (z - p) + c) (innerSL ℝ ξ) y := by
    have h2 : HasFDerivAt (fun z : R2 ↦ inner ℝ ξ (z - p)) (innerSL ℝ ξ) y := by
      have := (innerSL ℝ ξ).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const p)
      rw [ContinuousLinearMap.comp_id] at this
      exact this
    exact h2.add_const c
  have hF : HasFDerivAt (fun z : R2 ↦ A * Real.cos (N₀ * (inner ℝ ξ (z - p) + c)))
      (A • (-(Real.sin (N₀ * (inner ℝ ξ (y - p) + c))) • (N₀ • innerSL ℝ ξ))) y :=
    ((hX.const_mul N₀).cos).const_mul A
  have hpd : ∀ i : Fin 2, pd i Ψ y = -(A * N₀ * S) * ξ i := by
    intro i
    unfold pd
    rw [hΨ.fderiv_eq, hF.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, hS]
    have : inner ℝ ξ (e i) = ξ i := by simp [e, EuclideanSpace.inner_single_right]
    rw [this]; ring
  have hv : vOfPsi g Ψ y = ((Ring3D.rr g.r₀ y)⁻¹ * (A * N₀ * S)) •
      (-(ξ 1) • e 0 + (ξ 0) • e 1) := by
    change -((Ring3D.rr g.r₀ y)⁻¹) • perpGrad Ψ y = _
    unfold perpGrad
    rw [hpd 0, hpd 1]
    ext i; fin_cases i <;> simp [e] <;> ring
  refine ⟨?_, ?_⟩
  · rw [hv, inner_smul_right]
    have : inner ℝ ξ (-(ξ 1) • (e 0 : R2) + (ξ 0) • e 1) = 0 := by
      have hξ : ξ = (ξ 0) • e 0 + (ξ 1) • e 1 := by ext i; fin_cases i <;> simp [e]
      conv_lhs => rw [hξ]
      simp [e, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          EuclideanSpace.inner_single_right]
      ring
    rw [this, mul_zero]
  · rw [hv, norm_smul, Real.norm_eq_abs, abs_mul]
    have hn : ‖-(ξ 1) • (e 0 : R2) + (ξ 0) • e 1‖ = ‖ξ‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      congr 1
      simp [e]
      ring
    rw [hn]

/-- Near the centre the base layer velocity is orthogonal to `ξ₀` and at most
`8/7 |Ω₀| |⟪ξ₀, y - x_c⟫ + basePhaseOff|`. -/
theorem base_alongRun_ring_s_unq_3_aux_layer0_at {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : TowerData g κc Pr) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (hB : T.BaseOKRing Cg b) (s : ℝ) (hs : 0 ≤ s) (y : R2)
    (hy : ‖y‖ ≤ b.ell0 / 4) (hyr : ‖y‖ ≤ g.r₀ / 8) :
    inner ℝ (T.pl.xiN 0 s) (T.pl.uL 0 s (y - T.xc s)) = 0 ∧
      ‖T.pl.uL 0 s (y - T.xc s)‖ ≤ 8 / 7 * |T.pl.Om0 s| * |inner ℝ (T.pl.xiN 0 s) (y - T.xc s) +
        T.basePhaseOff s| := by
  obtain ⟨-, hu, -⟩ := hB.layer0 s hs
  have hr := g.r₀_pos
  have hℓ := b.ell0_pos
  have hN0 := T.pl.base.N0_pos
  set X : ℝ := inner ℝ (T.pl.xiN 0 s) (y - T.xc s) + T.basePhaseOff s
  set A : ℝ := T.pl.Om0 s / T.pl.base.N0 ^ 2 * g.r₀ with hA
  have hnear : (fun z : R2 ↦ T.pl.Om0 s / T.pl.base.N0 ^ 2 * g.r₀ *
        Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 s) (z - T.xc s) + T.basePhaseOff s)) *
          Pr.f (b.ell0⁻¹ • z))
      =ᶠ[𝓝 y] fun z ↦
        A * Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 s) (z - T.xc s) + T.basePhaseOff s)) := by
    have hopen : IsOpen (Metric.ball (0 : R2) (b.ell0 / 2)) := Metric.isOpen_ball
    have hyb : y ∈ Metric.ball (0 : R2) (b.ell0 / 2) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    filter_upwards [hopen.mem_nhds hyb] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hf : Pr.f (b.ell0⁻¹ • z) = 1 := by
      apply Pr.hf.eq_one
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hℓ), inv_mul_le_iff₀ hℓ]; linarith
    rw [hf, mul_one]
  have key := base_alongRun_ring_s_unq_3_aux_v0_front g A T.pl.base.N0 (T.basePhaseOff s)
      (T.pl.xiN 0 s) (T.xc s) y _ hnear
  rw [hu y]
  refine ⟨key.1, ?_⟩
  rw [key.2]
  have hy1 : |y 1| ≤ ‖y‖ := by have := PiLp.norm_apply_le y 1; simpa using this
  have hrr : 7 * g.r₀ / 8 ≤ Ring3D.rr g.r₀ y := by
    change 7 * g.r₀ / 8 ≤ g.r₀ + y 1
    have := (abs_le.mp hy1).1; linarith
  have hrrpos : 0 < Ring3D.rr g.r₀ y := by linarith
  have hxi : ‖T.pl.xiN 0 s‖ = 1 := by
    change ‖Layer.frameE2 (T.pl.ψ s)‖ = 1
    unfold Layer.frameE2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [e, Real.sin_sq_add_cos_sq]
  have hinv : |(Ring3D.rr g.r₀ y)⁻¹| ≤ 8 / (7 * g.r₀) := by
    rw [abs_of_pos (inv_pos.mpr hrrpos), inv_le_comm₀ hrrpos (by positivity)]
    rw [show (8 / (7 * g.r₀))⁻¹ = 7 * g.r₀ / 8 by rw [inv_div]]; exact hrr
  have hsin : |A * T.pl.base.N0 * Real.sin (T.pl.base.N0 * X)| ≤ |T.pl.Om0 s| * g.r₀ * |X| := by
    rw [abs_mul, abs_mul]
    have h1 : |Real.sin (T.pl.base.N0 * X)| ≤ |T.pl.base.N0 * X| := Real.abs_sin_le_abs
    have h2 : |A| * |T.pl.base.N0| = |T.pl.Om0 s| * g.r₀ / T.pl.base.N0 := by
      rw [hA, abs_of_pos hN0, abs_mul, abs_div, abs_of_pos hr,
          abs_of_pos (by positivity : (0 : ℝ) < T.pl.base.N0 ^ 2)]
      field_simp
    calc |A| * |T.pl.base.N0| * |Real.sin (T.pl.base.N0 * X)| ≤
          |A| * |T.pl.base.N0| * |T.pl.base.N0 * X| := by
          gcongr
      _ = |T.pl.Om0 s| * g.r₀ * |X| := by rw [h2, abs_mul, abs_of_pos hN0]; field_simp
  rw [hxi, mul_one]
  calc |(Ring3D.rr g.r₀ y)⁻¹| * |A * T.pl.base.N0 * Real.sin (T.pl.base.N0 * X)|
      ≤ 8 / (7 * g.r₀) * (|T.pl.Om0 s| * g.r₀ * |X|) := by gcongr
    _ = 8 / 7 * |T.pl.Om0 s| * |X| := by field_simp

/-- Agreement of runs up to `τ` implies agreement up to any `τ' ≤ τ`. -/
theorem base_nodes_ring_aux_agree_mono {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T₀ T : TowerData g κc Pr) (k : ℕ) {τ τ' : ℝ}
    (h : Evolution.RunsAgreeUpTo T₀ T k τ) (hτ : τ' ≤ τ) : Evolution.RunsAgreeUpTo T₀ T k τ' := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hG, h5⟩ := h
  refine ⟨⟨fun t ht ↦ h1 t (ht.trans hτ), fun m hm t ht x ↦ h2 m hm t ⟨ht.1, ht.2.trans hτ⟩ x,
    fun m hm hmk t ht ↦ ⟨fun x ↦ (h3 m hm hmk t ⟨ht.1, ht.2.trans hτ⟩).1 x,
      fun s hs ↦ (h3 m hm hmk t ⟨ht.1, ht.2.trans hτ⟩).2 s ⟨hs.1, hs.2.trans hτ⟩⟩,
    fun hor ↦ h4 (hor.imp (fun h ↦ h.trans hτ) (fun h ↦ h.trans hτ))⟩, hG, fun t ht ↦
      h5 t (ht.trans hτ)⟩

end EulerBlowup.Ring.Tower
