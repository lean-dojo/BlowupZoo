/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.Recipe.RowsG1G4.TransportTaylorFrozen
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows

public import EulerBlowup.Layer.TimeRates.RowsO1O14.Transport

/-!
# Time row O14

The time version of row O14 of the source table, the quadratic torque source (`trow_O14`): given
time-dependent envelope bounds on the pieces up to `j`, its time derivatives are bounded by the
vorticity time row right side. The pointwise time rows pass from envelopes to coefficients and
gradients of presentations, and a convolution bound closes the arithmetic. Row O1 and the pointwise
time rows of products are in `EulerBlowup.Layer.TimeRates.RowsO1O14.Transport`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {g : RingGeom}

/-- Pointwise time rows of the gradient of a presentation. -/
private theorem trow_O14_s_cyl_1_aux_T_presGrad {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ)
    (N : ℝ) (i : Fin 2)
    (P : Analysis.Pres)
    {ρ lam KX Θ : ℝ} {GP : ℕ → ℝ → ℝ} {jm imax : ℕ} (hρ : 0 < ρ) (hlam : 1 ≤ lam) (hKX : 0 ≤ KX)
    (hΘ : 0 ≤ Θ) (hN : 0 ≤ N)
    (hXs : Layer.EnvSmooth (Icc a b) X)
    (hXb : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ v : List (Fin 2), v.length ≤ imax + 1 →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ρ),
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ X s x) (Icc a b) t) y| ≤
          KX * Θ ^ n)
    (hGP : ∀ n ≤ jm, ∀ t ∈ Icc a b, 0 ≤ GP n t)
    (hPs : ∀ (l : ℕ) (c : Fin 2), Layer.EnvSmooth (Icc a b) (P.g l c))
    (hPz : ∀ (l : ℕ) (c : Fin 2), ∀ s ∈ Icc a b, ∀ x, x ∉
          Metric.closedBall (0 : R2) ρ → P.g l c s x = 0)
    (hP : ∀ (l : ℕ) (c : Fin 2), ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤
          imax + 1 → ∀ y,
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s ↦ P.g l c s x) (Icc a b) t) y| ≤
          GP n t * lam ^ u.length) :
    ∀ (l : ℕ) (s : Fin 2),
      Layer.EnvSmooth (Icc a b) ((Layer.presGrad X N i P).g l s) ∧
      (∀ s' ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
          (Layer.presGrad X N i P).g l s s' x = 0) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
        |iteratedPartialDeriv u (fun x ↦
            iteratedDerivWithin n (fun s' ↦ (Layer.presGrad X N i P).g l s s' x) (Icc a b) t) y| ≤
          (GP n t * lam + 2 ^ imax * 2 ^ n * ∑ i' ∈ Finset.range (n + 1),
            GP i' t * ((N * l * KX) * Θ ^ (n - i'))) *
            lam ^ u.length := by
  intro l s
  set w : ℝ → R2 → ℝ := fun t x ↦ N * l * pd i (X t) x with hw
  have hpdX : Layer.EnvSmooth (Icc a b) (fun t x ↦ pd i (X t) x) :=
    Layer.timeRows_parA_aux_pdw X hXs [i]
  have hws : Layer.EnvSmooth (Icc a b) w := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ N * l * pd i (X z.1) z.2) (Icc a b ×ˢ univ)
    exact contDiffOn_const.mul hpdX
  have hwb : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ v : List (Fin 2), v.length ≤ imax →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ρ),
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s' ↦ w s' x) (Icc a b) t) y| ≤
          (N * l * KX) * Θ ^ n * lam ^ v.length := by
    intro n hn t ht v hv y hy
    have e1 : (fun x ↦ iteratedDerivWithin n (fun s' ↦ w s' x) (Icc a b) t) =
        fun x ↦ (N * l) * iteratedDerivWithin n (fun s' ↦ pd i (X s') x) (Icc a b) t := by cas
    have e2 : (fun x ↦ iteratedDerivWithin n (fun s' ↦ pd i (X s') x) (Icc a b) t) =
        fun x ↦ iteratedPartialDeriv [i] (fun y ↦
          iteratedDerivWithin n (fun s' ↦ X s' y) (Icc a b) t) x :=
      Layer.timeRows_parA_aux_commw hab n t ht [i] X hXs
    rw [e1, Analysis.iterPartial_const_mul, e2, ← Analysis.iterPartial_append, abs_mul]
    have h := hXb n hn t ht (v ++ [i]) (by simp; omega) y hy
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have h1 : |N * (l : ℝ)| = N * l := abs_of_nonneg (mul_nonneg hN hl)
    rw [h1]
    calc N * l * |iteratedPartialDeriv (v ++ [i]) (fun x ↦
          iteratedDerivWithin n (fun s ↦ X s x) (Icc a b) t) y|
        ≤ N * l * (KX * Θ ^ n) := mul_le_mul_of_nonneg_left h (mul_nonneg hN hl)
      _ = (N * l * KX) * Θ ^ n * 1 := by ring
      _ ≤ (N * l * KX) * Θ ^ n * lam ^ v.length :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hlam) (by positivity)
  have hP' : ∀ (l : ℕ) (c : Fin 2), ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2),
      u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s ↦ P.g l c s x) (Icc a b) t) y| ≤
          GP n t * lam ^ u.length :=
    fun l c n hn t ht u hu y ↦ hP l c n hn t ht u (Nat.le_succ_of_le hu) y
  have hpd := fun c ↦ trow_O14_s_cyl_1_aux_T_pd hab (hPs l c) i (hP l c)
  have hpdz := fun c ↦ trow_O14_s_cyl_1_aux_T_pd_zero i (hPz l c)
  have hprod := fun c ↦ trow_O14_s_cyl_1_aux_T_prod hab (hPs l c) hws (hPz l c) hlam hGP
    (fun n _ t _ ↦ by positivity) (hP' l c) hwb hρ
  obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  · have hfun : (Layer.presGrad X N i P).g l 0 = fun t x ↦
        pd i (P.g l 0 t) x + (-1) * (P.g l 1 t x * w t x) := by
      funext t x; simp only [Layer.presGrad, Fin.isValue, ↓reduceIte, hw]; ring
    rw [hfun]
    obtain ⟨s1, b1⟩ := hpd 0
    obtain ⟨s2, z2, b2⟩ := hprod 1
    have s2' : Layer.EnvSmooth (Icc a b) (fun t x ↦ (-1) * (P.g l 1 t x * w t x)) := by
      change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (-1) * (P.g l 1 z.1 z.2 * w z.1 z.2))
          (Icc a b ×ˢ univ)
      exact contDiffOn_const.mul s2
    have b2' := trow_O14_s_cyl_1_aux_T_cmul (-1) b2
    refine ⟨s1.add s2', fun s' hs' x hx ↦ by
      beta_reduce; rw [hpdz 0 s' hs' x hx, z2 s' hs' x hx]; ring, fun n hn t ht u hu y ↦ ?_⟩
    have h := trow_O14_s_cyl_1_aux_T_add hab s1 s2' b1 b2' n hn t ht u hu y
    refine h.trans (le_of_eq ?_)
    simp only [abs_neg, abs_one, one_mul]
  · have hfun : (Layer.presGrad X N i P).g l 1 = fun t x ↦
        pd i (P.g l 1 t) x + (1 : ℝ) * (P.g l 0 t x * w t x) := by
      funext t x; simp only [Layer.presGrad, Fin.isValue, show ((1 : Fin 2) = 0) ↔
          False by decide, ↓reduceIte, hw]; ring
    rw [hfun]
    obtain ⟨s1, b1⟩ := hpd 1
    obtain ⟨s2, z2, b2⟩ := hprod 0
    have s2' : Layer.EnvSmooth (Icc a b) (fun t x ↦ (1 : ℝ) * (P.g l 0 t x * w t x)) := by grind
    have b2' := trow_O14_s_cyl_1_aux_T_cmul (1 : ℝ) b2
    refine ⟨s1.add s2', fun s' hs' x hx ↦ by
      beta_reduce; rw [hpdz 1 s' hs' x hx, z2 s' hs' x hx]; ring, fun n hn t ht u hu y ↦ ?_⟩
    have h := trow_O14_s_cyl_1_aux_T_add hab s1 s2' b1 b2' n hn t ht u hu y
    refine h.trans (le_of_eq ?_)
    simp only [abs_one, one_mul]

/-- Pointwise time rows pass from the envelopes to the coefficients. -/
theorem trow_O14_s_cyl_1_aux_T_coef {a b : ℝ} (P : Analysis.Pres) (l : ℕ) (c : Fin 2) {ρ lam : ℝ}
    {G : ℕ → ℝ → ℝ}
    {jm imax : ℕ} (hG : ∀ n ≤ jm, ∀ t ∈ Icc a b, 0 ≤ G n t) (hlam : 0 ≤ lam)
    (hs : Layer.EnvSmooth (Icc a b) (P.g l c))
    (hz : ∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → P.g l c s x = 0)
    (hb : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s ↦ P.g l c s x) (Icc a b) t) y| ≤
          G n t * lam ^ u.length) :
    Layer.EnvSmooth (Icc a b) (P.coef l c) ∧
    (∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → P.coef l c s x = 0) ∧
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s ↦ P.coef l c s x) (Icc a b) t)
          y| ≤ G n t * lam ^ u.length := by
  by_cases hl : l ≤ P.L
  · have e : P.coef l c = P.g l c := by funext s x; simp [Analysis.Pres.coef, hl]
    rw [e]; exact ⟨hs, hz, hb⟩
  · have e : P.coef l c = fun _ _ ↦ (0 : ℝ) := by funext s x; simp [Analysis.Pres.coef, hl]
    rw [e]
    refine ⟨contDiffOn_const, fun _ _ _ _ ↦ rfl, fun n hn t ht u _ y ↦ ?_⟩
    have hz0 : (fun _ : R2 ↦ iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) t) =
        fun _ ↦ (0 : ℝ) := by
      norm_num
    rw [hz0, Analysis.iterPartial_zero u]
    simp only [abs_zero]
    exact mul_nonneg (hG n hn t ht) (pow_nonneg hlam _)

/-- Pointwise time rows of the swirl envelopes of a sum of presentation pairs. -/
theorem trow_O14_s_cyl_1_aux_T_sumTh {a b : ℝ} (hab : a < b) (F : ℕ → Layer.Pres2) {ρ lam : ℝ}
    {G : ℕ → ℝ → ℝ}
    {jm imax : ℕ} (hG : ∀ n ≤ jm, ∀ t ∈ Icc a b, 0 ≤ G n t) (hlam : 0 ≤ lam) : ∀ N : ℕ,
    (∀ i < N, ∀ (l : ℕ) (c : Fin 2), Layer.EnvSmooth (Icc a b) ((F i).th.g l c) ∧
      (∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → (F i).th.g l c s x = 0) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
        |iteratedPartialDeriv u (fun x ↦
            iteratedDerivWithin n (fun s ↦ (F i).th.g l c s x) (Icc a b) t) y| ≤
            G n t * lam ^ u.length) →
    ∀ (l : ℕ) (c : Fin 2), Layer.EnvSmooth (Icc a b) ((Layer.Pres2.sum F N).th.g l c) ∧
      (∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
            (Layer.Pres2.sum F N).th.g l c s x = 0) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
        |iteratedPartialDeriv u (fun x ↦
            iteratedDerivWithin n (fun s ↦ (Layer.Pres2.sum F N).th.g l c s x) (Icc a b) t) y| ≤
          ((N : ℝ) * G n t) * lam ^ u.length := by
  intro N
  induction N with
  | zero =>
      intro _ l c
      have e : (Layer.Pres2.sum F 0).th.g l c = fun _ _ ↦ (0 : ℝ) := rfl
      rw [e]
      refine ⟨contDiffOn_const, fun _ _ _ _ ↦ rfl, fun n _ t _ u _ y ↦ ?_⟩
      have hz0 : (fun _ : R2 ↦ iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) t) =
          fun _ ↦ (0 : ℝ) := by
        norm_num
      rw [hz0, Analysis.iterPartial_zero u]; simp
  | succ N ih =>
      intro hF l c
      have hprev := ih (fun i hi ↦ hF i (Nat.lt_succ_of_lt hi)) l c
      have hlast := hF N (Nat.lt_succ_self N) l c
      have e : (Layer.Pres2.sum F (N + 1)).th.g l c = fun s x ↦
          (Layer.Pres2.sum F N).th.coef l c s x + (F N).th.coef l c s x := rfl
      rw [e]
      obtain ⟨s1, z1, b1⟩ := trow_O14_s_cyl_1_aux_T_coef (Layer.Pres2.sum F N).th l c
        (fun n hn t ht ↦ mul_nonneg (Nat.cast_nonneg N) (hG n hn t ht)) hlam hprev.1
          hprev.2.1 hprev.2.2
      obtain ⟨s2, z2, b2⟩ := trow_O14_s_cyl_1_aux_T_coef (F N).th l c hG hlam hlast.1
          hlast.2.1 hlast.2.2
      refine ⟨s1.add s2, fun s hs x hx ↦ by beta_reduce; rw [z1 s hs x hx, z2 s hs x hx, add_zero],
          fun n hn t ht u hu y ↦ ?_⟩
      refine (trow_O14_s_cyl_1_aux_T_add hab s1 s2 b1 b2 n hn t ht u hu y).trans (le_of_eq ?_)
      push_cast; ring

/-- A pointwise time row bound `G` can be raised to any larger `G'`. -/
theorem trow_O14_s_cyl_1_aux_T_weak {a b : ℝ} {f : ℝ → R2 → ℝ} {lam : ℝ} {G G' : ℕ → ℝ → ℝ}
    {jm imax : ℕ} (hlam : 0 ≤ lam)
    (hf : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) y| ≤
          G n t * lam ^ u.length)
    (hGG : ∀ n ≤ jm, ∀ t ∈ Icc a b, G n t ≤ G' n t) :
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) y| ≤
          G' n t * lam ^ u.length :=
  fun n hn t ht u hu y ↦ (hf n hn t ht u hu y).trans
          (mul_le_mul_of_nonneg_right (hGG n hn t ht) (pow_nonneg hlam _))

/-- `∑ A ζ ^ i B ζ' ^ (n - i) ≤ (n + 1) A B Z ^ n` for `ζ, ζ' ≤ Z`. -/
theorem trow_O14_s_cyl_1_aux_conv (n : ℕ) (A B ζ ζ' Z : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hζ : 0 ≤ ζ) (hζ' : 0 ≤ ζ')
    (h1 : ζ ≤ Z) (h2 : ζ' ≤ Z) :
    ∑ i ∈ Finset.range (n + 1), A * ζ ^ i * (B * ζ' ^ (n - i)) ≤ ((n : ℝ) + 1) * A * B * Z ^ n := by
  have hZ : 0 ≤ Z := hζ.trans h1
  have hterm : ∀ i ∈ Finset.range (n + 1), A * ζ ^ i * (B * ζ' ^ (n - i)) ≤ A * B * Z ^ n := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h3 : ζ ^ i * ζ' ^ (n - i) ≤ Z ^ i * Z ^ (n - i) :=
      mul_le_mul (pow_le_pow_left₀ hζ h1 _) (pow_le_pow_left₀ hζ' h2 _) (pow_nonneg hζ' _)
        (pow_nonneg hZ _)
    rw [← pow_add, Nat.add_sub_cancel' hi'] at h3
    calc A * ζ ^ i * (B * ζ' ^ (n - i)) = A * B * (ζ ^ i * ζ' ^ (n - i)) := by ring
      _ ≤ A * B * Z ^ n := mul_le_mul_of_nonneg_left h3 (mul_nonneg hA hB)
  calc ∑ i ∈ Finset.range (n + 1), A * ζ ^ i * (B * ζ' ^ (n - i)) ≤ ∑ _ ∈ Finset.range (n + 1),
        A * B * Z ^ n :=
        Finset.sum_le_sum hterm
    _ = ((n : ℝ) + 1) * A * B * Z ^ n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Under the amplitude bound `envScale 1 ≤ 64 N ^ (-1 + β)`. -/
private theorem trow_O14_s_cyl_1_aux_env1 (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B)
    (hA : AmpBound p R) : ∀ t ∈ Icc B.tIn B.τ, envScale p R 1 t ≤ 64 * p.N ^ (-1 + p.β) := by
  intro t ht
  have hθ : p.thetaPark = p.N ^ (-1 + p.β) := rfl
  have hN0 : 0 ≤ p.N := by unfold Layer.LayerParams.N; exact (Real.exp_pos _).le
  have hθ0 : 0 ≤ p.thetaPark := by rw [hθ]; exact Real.rpow_nonneg hN0 _
  have h16 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by
    linarith [(hA t ht).2, hθ0]
  unfold envScale
  have e : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by simp
  rw [e, mul_one]
  exact h16

/-- Under the gauge hypotheses `N ≤ ν gauge`. -/
theorem trow_O14_s_cyl_1_aux_nuGauge (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
    {K : Layer.S4Const} {Nprev Cg : ℝ}
    (hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg) : p.N ≤ B.nu κ p.N * p.gauge Cg := by
  obtain ⟨hk0, hk1, hk2⟩ := hG.kappa
  obtain ⟨hA1, hAg⟩ := hG.Aflat
  have hNpos : 0 < p.N := p.N_pos
  have hg0 : 0 < p.gauge Cg := by linarith
  have hA0 : 0 < B.Aflat := by linarith
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  rw [hν]
  have hsq : 1 ≤ Real.sqrt (κ / B.Aflat) * p.gauge Cg := by
    have h1 : (p.gauge Cg)⁻¹ * (p.gauge Cg)⁻¹ ≤ κ / B.Aflat := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hk2 (inv_anti₀ hA0 hAg) (inv_nonneg.2 hg0.le) hk0.le
    have h2 : Real.sqrt ((p.gauge Cg)⁻¹ * (p.gauge Cg)⁻¹) ≤ Real.sqrt (κ / B.Aflat) :=
      Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul_self (inv_nonneg.2 hg0.le)] at h2
    calc (1 : ℝ) = (p.gauge Cg)⁻¹ * p.gauge Cg := (inv_mul_cancel₀ hg0.ne').symm
      _ ≤ Real.sqrt (κ / B.Aflat) * p.gauge Cg := mul_le_mul_of_nonneg_right h2 hg0.le
  calc p.N = p.N * 1 := (mul_one _).symm
    _ ≤ p.N * (Real.sqrt (κ / B.Aflat) * p.gauge Cg) := mul_le_mul_of_nonneg_left hsq hNpos.le
    _ = p.N * Real.sqrt (κ / B.Aflat) * p.gauge Cg := by ring

/-- `N ^ (2β) ≤ N`. -/
private theorem trow_O14_s_cyl_1_aux_lamLeN (p : Layer.LayerParams) (hN1 : 1 ≤ p.N) :
    p.N ^ (2 * p.β) ≤ p.N := by
  have hβ := p.β_le
  have h := Real.rpow_le_rpow_of_exponent_le hN1 (show 2 * p.β ≤ 1 by linarith)
  rwa [Real.rpow_one] at h

/-- Arithmetic of row O14 into the vorticity time row right side. -/
private theorem trow_O14_s_cyl_1_aux_arith (m n : ℕ)
    (A₀ E Cg Cw KM0 c₁ rg g P Lg ν N l σ eJ e1 Lr lam KX Nβ : ℝ)
    (hLg : 1 ≤ Lg) (hg : g = Lg ^ Cg) (hg1 : 1 ≤ g) (hP0 : 0 ≤ P) (hP : P ≤ g) (hCw : 0 ≤ Cw)
    (hKM0 : 0 ≤ KM0)
    (hc₁ : 0 ≤ c₁) (hrg : 0 ≤ rg) (hν : 0 ≤ ν) (hN : 0 ≤ N) (hl : 0 ≤ l) (hσ : 0 ≤ σ) (heJ : 0 ≤ eJ)
    (hLr : 0 ≤ Lr) (hlam : 1 ≤ lam) (hNβ : 0 ≤ Nβ)
    (hKX : KX = rg * P ^ m * g ^ 2) (he1b : e1 ≤ 64 * Nβ) (hNl : N ≤ ν * g)
    (hσ1 : 1 ≤ σ * Lg ^ (Cg / 2))
    (hA₀ : A₀ = 2 ^ m * 2 ^ n * ((n : ℝ) + 1) * Cw * KM0 * c₁ ^ 2 *
      (1 + 2 ^ m * 4 ^ n * rg) * 64 * 2 ^ n)
    (hE : E = 2 * c₁ + |Cg| * ((m : ℝ) + 3)) :
    |(-1 : ℝ)| * (2 ^ m * 2 ^ n * (((n : ℝ) + 1) *
        (KM0 * (c₁ * Lg ^ c₁) ^ 2 * eJ * e1 * (N * l) * (1 + 2 ^ m * 4 ^ n * KX)) * Cw *
          (2 * (Lr * lam)) ^ n)) * lam ^ m ≤
      ν * l * ((A₀ + E + |Cg|) * Lg ^ (A₀ + E + |Cg|) * σ * Lr ^ n * eJ *
        (lam ^ m * lam ^ n) * Nβ) := by
  have hLg0 : 0 < Lg := by linarith
  have hrp : ∀ x : ℝ, 0 ≤ Lg ^ x := fun x ↦ Real.rpow_nonneg hLg0.le x
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hA0 : 0 ≤ A₀ := by rw [hA₀]; positivity
  have hKX0 : 0 ≤ KX := by rw [hKX]; positivity
  rw [abs_neg, abs_one, one_mul]
  have hKXb : 1 + 2 ^ m * 4 ^ n * KX ≤ (1 + 2 ^ m * 4 ^ n * rg) * g ^ (m + 2) := by
    have hgm : (1 : ℝ) ≤ g ^ (m + 2) := one_le_pow₀ hg1
    have hKX' : KX ≤ rg * g ^ (m + 2) := by
      rw [hKX, pow_add]
      have : P ^ m ≤ g ^ m := pow_le_pow_left₀ hP0 hP m
      calc rg * P ^ m * g ^ 2 ≤ rg * g ^ m * g ^ 2 := by gcongr
        _ = rg * (g ^ m * g ^ 2) := by ring
    have h24 : (0 : ℝ) ≤ 2 ^ m * 4 ^ n := by positivity
    have h1 := mul_le_mul_of_nonneg_left hKX' h24
    have h2 : 0 ≤ 2 ^ m * 4 ^ n * rg := by positivity
    nlinarith [h1, hgm, h2, mul_nonneg h2 (by linarith : (0 : ℝ) ≤ g ^ (m + 2) - 1)]
  have hsq : (c₁ * Lg ^ c₁) ^ 2 = c₁ ^ 2 * Lg ^ (c₁ + c₁) := by rw [Real.rpow_add hLg0]; ring
  have hgpow : g ^ (m + 3) ≤ Lg ^ (|Cg| * ((m : ℝ) + 3)) := by
    rw [hg, ← Real.rpow_natCast, ← Real.rpow_mul hLg0.le]
    apply Real.rpow_le_rpow_of_exponent_le hLg
    push_cast
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hLgE : Lg ^ (c₁ + c₁) * Lg ^ (|Cg| * ((m : ℝ) + 3)) ≤ Lg ^ E := by
    rw [← Real.rpow_add hLg0]
    apply Real.rpow_le_rpow_of_exponent_le hLg
    rw [hE]; linarith
  have hT : KM0 * (c₁ * Lg ^ c₁) ^ 2 * eJ * e1 * (N * l) * (1 + 2 ^ m * 4 ^ n * KX) ≤
      KM0 * (c₁ ^ 2 * Lg ^ (c₁ + c₁)) * eJ * (64 * Nβ) * (ν * g * l) *
        ((1 + 2 ^ m * 4 ^ n * rg) * g ^ (m + 2)) := by
    rw [hsq]
    have hNl' : N * l ≤ ν * g * l := mul_le_mul_of_nonneg_right hNl hl
    have h0a : 0 ≤ KM0 * (c₁ ^ 2 * Lg ^ (c₁ + c₁)) * eJ := by have := hrp (c₁ + c₁); positivity
    have h0b : 0 ≤ 1 + 2 ^ m * 4 ^ n * KX := by positivity
    calc KM0 * (c₁ ^ 2 * Lg ^ (c₁ + c₁)) * eJ * e1 * (N * l) * (1 + 2 ^ m * 4 ^ n * KX)
        = (KM0 * (c₁ ^ 2 * Lg ^ (c₁ + c₁)) * eJ) *
          (e1 * (N * l) * (1 + 2 ^ m * 4 ^ n * KX)) := by ring
      _ ≤ (KM0 * (c₁ ^ 2 * Lg ^ (c₁ + c₁)) * eJ) *
          ((64 * Nβ) * (ν * g * l) * ((1 + 2 ^ m * 4 ^ n * rg) * g ^ (m + 2))) := by
          apply mul_le_mul_of_nonneg_left _ h0a
          exact mul_le_mul (mul_le_mul he1b hNl' (by positivity) (by positivity)) hKXb h0b
              (by positivity)
      _ = _ := by ring
  have hconst : A₀ * Lg ^ E ≤ (A₀ + E + |Cg|) * Lg ^ (A₀ + E + |Cg|) * σ := by
    have h1 : Lg ^ E * Lg ^ (Cg / 2) ≤ Lg ^ (A₀ + E + |Cg|) := by
      rw [← Real.rpow_add hLg0]
      exact Real.rpow_le_rpow_of_exponent_le hLg (by linarith [le_abs_self Cg, abs_nonneg Cg])
    have h2 : A₀ ≤ A₀ + E + |Cg| := by linarith [abs_nonneg Cg]
    calc A₀ * Lg ^ E = A₀ * Lg ^ E * 1 := (mul_one _).symm
      _ ≤ A₀ * Lg ^ E * (σ * Lg ^ (Cg / 2)) :=
        mul_le_mul_of_nonneg_left hσ1 (mul_nonneg hA0 (hrp E))
      _ = A₀ * (Lg ^ E * Lg ^ (Cg / 2)) * σ := by ring
      _ ≤ (A₀ + E + |Cg|) * Lg ^ (A₀ + E + |Cg|) * σ := by
          apply mul_le_mul_of_nonneg_right _ hσ
          exact mul_le_mul h2 h1 (mul_nonneg (hrp E) (hrp _)) (by linarith)
  have hrest : 0 ≤ eJ * Lr ^ n * lam ^ m * lam ^ n * Nβ := by positivity
  have hLgg : Lg ^ (c₁ + c₁) * g ^ (m + 3) ≤ Lg ^ E :=
    (mul_le_mul_of_nonneg_left hgpow (hrp _)).trans hLgE
  calc 2 ^ m * 2 ^ n * (((n : ℝ) + 1) *
        (KM0 * (c₁ * Lg ^ c₁) ^ 2 * eJ * e1 * (N * l) * (1 + 2 ^ m * 4 ^ n * KX)) * Cw *
          (2 * (Lr * lam)) ^ n) * lam ^ m
      = (2 ^ m * 2 ^ n * ((n : ℝ) + 1) * Cw * 2 ^ n * Lr ^ n * lam ^ n * lam ^ m) *
          (KM0 * (c₁ * Lg ^ c₁) ^ 2 * eJ * e1 * (N * l) * (1 + 2 ^ m * 4 ^ n * KX)) := by
            rw [mul_pow, mul_pow]; ring
    _ ≤ (2 ^ m * 2 ^ n * ((n : ℝ) + 1) * Cw * 2 ^ n * Lr ^ n * lam ^ n * lam ^ m) *
          (KM0 * (c₁ ^ 2 * Lg ^ (c₁ + c₁)) * eJ * (64 * Nβ) * (ν * g * l) *
            ((1 + 2 ^ m * 4 ^ n * rg) * g ^ (m + 2))) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = ν * l * (A₀ * (Lg ^ (c₁ + c₁) * g ^ (m + 3)) * (eJ * Lr ^ n * lam ^ m * lam ^ n * Nβ)) := by
      rw [hA₀]; ring
    _ ≤ ν * l * (A₀ * Lg ^ E * (eJ * Lr ^ n * lam ^ m * lam ^ n * Nβ)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hν hl)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLgg hA0) hrest
    _ ≤ ν * l * (((A₀ + E + |Cg|) * Lg ^ (A₀ + E + |Cg|) * σ) *
        (eJ * Lr ^ n * lam ^ m * lam ^ n * Nβ)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hν hl)
        exact mul_le_mul_of_nonneg_right hconst hrest
    _ = ν * l * ((A₀ + E + |Cg|) * Lg ^ (A₀ + E + |Cg|) * σ * Lr ^ n * eJ *
        (lam ^ m * lam ^ n) * Nβ) := by ring

/-- Time row O14: given time-dependent envelope bounds on the pieces up to `j` at order
`m + 2 M + 3`, the `n`-th time derivative of the quadratic torque source of piece `j` satisfies the
vorticity time row with exponent `-1 + β`. -/
theorem trow_O14 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L → n ≤ jt →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      j ≤ p.M →
      EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) j n
        (m + 2 * p.M + 3) →
      TimeRowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m .O14 (-1 + p.β) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun m n j _ C₀ ↦ ⟨0, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨cX, hcX1, NX, hNX⟩ := timeRows_X_node_ring g β Cg
  obtain ⟨N7, _⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by positivity)
  obtain ⟨N8, hN8⟩ := Layer.polylog_absorb 2 Cg (2 * β) (by positivity)
  refine ⟨max NX (max N7 N8), fun m n j hj C₀ ↦ ?_⟩
  obtain ⟨Cw, hCw0, hPMW⟩ := timeRows_PMweights_ring g n m Mβ
  set c₁ : ℝ := max C₀ 1 with hc₁
  set rg : ℝ := Layer.rowG cX n with hrg
  set Lb : ℝ := (2 : ℝ) ^ Mβ with hLb
  set KM0 : ℝ := (Lb + 1) * (Lb + 1) * (2 * (2 ^ (m + 1) * 4 ^ n * (2 * ((Mβ : ℝ) + 1)))) with hKM0
  set A₀ : ℝ := 2 ^ m * 2 ^ n * ((n : ℝ) + 1) * Cw * KM0 * c₁ ^ 2 * (1 + 2 ^ m * 4 ^ n * rg) *
      64 * 2 ^ n with hA₀
  set E : ℝ := 2 * c₁ + |Cg| * ((m : ℝ) + 3) with hEdef
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  have hc₁0 : 0 ≤ c₁ := zero_le_one.trans hc₁1
  have hrg1 : 1 ≤ rg := by rw [hrg]; unfold Layer.rowG; exact one_le_pow₀ hcX1
  have hrg0 : 0 ≤ rg := zero_le_one.trans hrg1
  have hLb1 : 1 ≤ Lb := by rw [hLb]; exact one_le_pow₀ (by norm_num)
  have hKM00 : 0 ≤ KM0 := by rw [hKM0]; positivity
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; positivity
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  clear_value c₁ rg KM0 A₀ E
  refine ⟨A₀ + E + |Cg|, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA jt L hBT _ hnj bbar hbbar _ hjM hE' l s
  have hpNX : NX ≤ p.N := le_trans (le_max_left _ _) hpN
  have hpN8 : N8 ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hpN
  have hpM : p.M = Mβ := by simp only [Layer.LayerParams.M, hpβ, hMβ]
  have hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg := hH.gauge
  have hwf := hH.wf
  have hτ := hwf.tIn_lt
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1' : 1 ≤ p.N := by linarith only [Real.add_one_le_exp (1 : ℝ), hNe]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith only [hlog1]
  have hg1 : 1 ≤ p.gauge Cg := hG.Aflat.1.trans hG.Aflat.2
  have hP1 := K.P_one
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hPg : K.P ≤ p.gauge Cg := hG.P
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hL0 : 0 ≤ L := by linarith only [hL1]
  obtain ⟨hσ, hσ1⟩ := row_G1_aux_sigma p hG hlog1
  have hLL' : L ≤ L + bbar * B.sigma κ := le_add_of_nonneg_right (mul_nonneg hbbar hσ)
  have hL'1 : 1 ≤ L + bbar * B.sigma κ := hL1.trans hLL'
  have hL'0 : 0 ≤ L + bbar * B.sigma κ := by linarith only [hL'1]
  have hP : ∀ t ∈ Icc B.tIn B.τ,
      PhaseRegimeRing g (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) := hH.phase
  have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hτ.le⟩
  have hγ1 : 1 ≤ p.gammaStar := (hP B.tIn htIn).one_le_γ
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hell0 : 0 < p.ell := p.ell_pos
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  set Lr : ℝ := L + bbar * B.sigma κ
  set Lg : ℝ := Real.log p.N with hLgdef
  have hlam1 : (1 : ℝ) ≤ lam := Real.one_le_rpow hN1' (by have := p.β_pos; positivity)
  have hlam0 : (0 : ℝ) ≤ lam := by linarith only [hlam1]
  have hlamN : lam ≤ p.N := trow_O14_s_cyl_1_aux_lamLeN p hN1'
  have hℓinv : p.ell⁻¹ = lam := by
    rw [hlam]; unfold Layer.LayerParams.ell; rw [Real.rpow_neg hNpos.le, inv_inv]
  have hℓ2le : 2 * (p.gammaStar * p.ell) ≤ 1 := by
    have h := hN8 p.N hpN8
    rw [← hpβ] at h
    have hγg' : p.gammaStar ≤ Real.log p.N ^ Cg := hγg
    have h2 : 2 * p.gammaStar ≤ lam := le_trans (by linarith only [hγg']) h
    calc 2 * (p.gammaStar * p.ell) = (2 * p.gammaStar) * p.ell := by ring
      _ ≤ lam * p.ell := mul_le_mul_of_nonneg_right h2 hell0.le
      _ = 1 := by rw [← hℓinv, inv_mul_cancel₀ hell0.ne']
  have hlamPow : ∀ k : ℕ, Layer.lamPow p k = lam ^ k := fun k ↦ by
    rw [hlam, Layer.lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  set ζ : ℝ := Lr * lam with hζ
  have hζ0 : 0 ≤ ζ := mul_nonneg hL'0 hlam0
  have hLrζ : Lr ≤ ζ := by rw [hζ]; exact le_mul_of_one_le_right hL'0 hlam1
  have hLζ : L ≤ ζ := hLL'.trans hLrζ
  set Θr : ℝ := L + K.P ^ 2 with hΘr
  have hΘ0 : 0 ≤ Θr := by rw [hΘr]; positivity
  have hΘζ : Θr ≤ 2 * ζ := by
    rw [hΘr]; have := hBT.planar.P2_le; linarith only [this, hLζ]
  have hζ2 : ζ ≤ 2 * ζ := by linarith only [hζ0]
  obtain ⟨ρ', hρ', hseed⟩ := seedSupp_closedBall_ring Pr p R K Nprev Cg hH
  set ρ : ℝ := max ρ' (p.gammaStar * p.ell / 2)
  have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hρlt : ρ < p.gammaStar * p.ell :=
    max_lt hρ' (by have := mul_pos (lt_of_lt_of_le one_pos hγ1) hell0; linarith only [this])
  have h2ρ : 2 * ρ ≤ 2 := by linarith only [hρlt, hℓ2le]
  set Z := pieceFam Pr p R Nprev j
  have hZi : ∀ i, i ≤ j → Z i = piece Pr p R Nprev i :=
    fun i hi ↦ (pjw_s_pot_6_auxdStable Pr p R Nprev j i).1 hi
  set Kp : ℝ := c₁ * Lg ^ c₁ with hKp
  have hKp0 : 0 ≤ Kp := by rw [hKp]; exact mul_nonneg hc₁0 (Real.rpow_nonneg hlog0 _)
  have henv0 : ∀ i, ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i t' := fun i t' ht' ↦ by
    unfold envScale
    have := (hA t' ht').1
    have : 0 < p.thetaSeed := p.thetaSeed_pos
    positivity
  have henvle : ∀ i, 1 ≤ i → ∀ t' ∈ Icc B.tIn B.τ, envScale p R i t' ≤ envScale p R 1 t' := by
    intro i hi t' ht'
    unfold envScale
    have h0 : 0 ≤ R.growth t' * p.thetaSeed := by
      have := (hA t' ht').1
      have : 0 < p.thetaSeed := p.thetaSeed_pos
      positivity
    refine mul_le_mul_of_nonneg_left ?_ h0
    have e1 : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by simp
    rw [e1]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1' (by
      have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
      have : 0 ≤ p.β * ((i : ℝ) - 1) := mul_nonneg p.β_pos.le (by linarith only [hi'])
      linarith only [this])
  have hrow : ∀ i, 1 ≤ i → i ≤ j → ∀ (l' : ℕ) (c : Fin 2),
      Layer.EnvSmooth (Icc B.tIn B.τ) ((piece Pr p R Nprev i).th.g l' c) ∧
      (∀ s' ∈ Icc B.tIn B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
        (piece Pr p R Nprev i).th.g l' c s' x = 0) ∧
      ∀ n' ≤ n, ∀ t' ∈ Icc B.tIn B.τ, ∀ u : List (Fin 2), u.length ≤ m + 2 → ∀ y,
        |iteratedPartialDeriv u (fun x ↦
            iteratedDerivWithin n' (fun s' ↦ (piece Pr p R Nprev i).th.g l' c s' x)
          (Icc B.tIn B.τ) t') y| ≤ (Kp * envScale p R i t' * ζ ^ n') * lam ^ u.length := by
    intro i hi1 hij l' c
    refine ⟨(piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hH i hi1 l' c).1, fun s' hs' x hx ↦ ?_,
      fun n' hn' t' ht' u hu y ↦ ?_⟩
    · obtain ⟨h1, -⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH s' hs'
      have hx' : x ∉ tsupport ((piece Pr p R Nprev i).th.g l' c s') := fun h ↦
        hx ((Metric.closedBall_subset_closedBall (le_max_left _ _))
          (hseed s' hs' ((h1 i hi1 l' c).1 h)))
      exact image_eq_zero_of_notMem_tsupport hx'
    · have h1 := (hE' i hi1 hij n' hn' u.length (by rw [hpM]; omega) t' ht' l' c).1
      have h2 : Analysis.cnorm u.length (fun x ↦
          iteratedDerivWithin n' (fun s' ↦ (pieces Pr p R Nprev i).th.g l' c s' x)
          (Icc B.tIn B.τ) t') ≤ ENNReal.ofReal ((Kp * envScale p R i t' * ζ ^ n') * lam ^
            u.length) := by
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        have hc := trow_G3_s_cyl_1_aux_cmax C₀ Lg hlog1
        rw [← hc₁] at hc
        have hrest : 0 ≤ Lr ^ n' * envScale p R i t' * Layer.lamPow p (u.length + n') := by
          have := henv0 i t' ht'; have : 0 ≤ Layer.lamPow p (u.length + n') := by
            rw [hlamPow]; positivity
          positivity
        calc C₀ * Real.log p.N ^ C₀ * Lr ^ n' * envScale p R i t' * Layer.lamPow p (u.length + n')
            = C₀ * Lg ^ C₀ * (Lr ^ n' * envScale p R i t' * Layer.lamPow p (u.length + n')) := by
              rw [hLgdef]; ring
          _ ≤ c₁ * Lg ^ c₁ * (Lr ^ n' * envScale p R i t' * Layer.lamPow p (u.length + n')) :=
              mul_le_mul_of_nonneg_right hc hrest
          _ = (Kp * envScale p R i t' * ζ ^ n') * lam ^ u.length := by cas
      exact Analysis.abs_iterPartial_le_of_cnorm_le
          (by have := henv0 i t' ht'; positivity) h2 u le_rfl y
  set P : Analysis.Pres := (Z j).th with hPdef
  set Q : Analysis.Pres := Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th
  have hPeq : P = (piece Pr p R Nprev j).th := by rw [hPdef, hZi j le_rfl]
  set GP : ℕ → ℝ → ℝ := fun n' t' ↦ Kp * envScale p R j t' * ζ ^ n' with hGP
  set G1 : ℕ → ℝ → ℝ := fun n' t' ↦ Kp * envScale p R 1 t' * ζ ^ n' with hG1
  have hGP0 : ∀ n' ≤ n, ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ GP n' t' := fun n' _ t' ht' ↦ by
    have := henv0 j t' ht'; positivity
  have hG10 : ∀ n' ≤ n, ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ G1 n' t' := fun n' _ t' ht' ↦ by
    have := henv0 1 t' ht'; positivity
  have hProws := fun l' c ↦ hrow j hj le_rfl l' c
  have hZrows : ∀ i < j, ∀ (l' : ℕ) (c : Fin 2),
      Layer.EnvSmooth (Icc B.tIn B.τ) ((Z (i + 1)).th.g l' c) ∧
      (∀ s' ∈ Icc B.tIn B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
        (Z (i + 1)).th.g l' c s' x = 0) ∧
      ∀ n' ≤ n, ∀ t' ∈ Icc B.tIn B.τ, ∀ u : List (Fin 2), u.length ≤ m + 2 → ∀ y,
        |iteratedPartialDeriv u (fun x ↦
            iteratedDerivWithin n' (fun s' ↦ (Z (i + 1)).th.g l' c s' x) (Icc B.tIn B.τ) t') y| ≤
          G1 n' t' * lam ^ u.length := by
    intro i hi l' c
    rw [hZi (i + 1) (by omega)]
    obtain ⟨s1, z1, b1⟩ := hrow (i + 1) (by omega) (by omega) l' c
    exact ⟨s1, z1, trow_O14_s_cyl_1_aux_T_weak hlam0 b1 (fun n' _ t' ht' ↦ by
      rw [hG1]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (henvle (i + 1) (by omega) t' ht') hKp0)
        (pow_nonneg hζ0 _))⟩
  have hS1 := trow_O14_s_cyl_1_aux_T_sumTh hτ (fun i ↦ Z (i + 1)) hG10 hlam0 (j - 1)
      (fun i hi ↦ hZrows i (by omega))
  have hS2 := trow_O14_s_cyl_1_aux_T_sumTh hτ (fun i ↦ Z (i + 1)) hG10 hlam0 j
      (fun i hi ↦ hZrows i hi)
  have hMβ1 : ((j - 1 : ℕ) : ℝ) ≤ (Mβ : ℝ) + 1 := by
    have : j - 1 ≤ Mβ + 1 := by rw [← hpM]; omega
    exact_mod_cast this
  have hMβ2 : ((j : ℕ) : ℝ) ≤ (Mβ : ℝ) + 1 := by
    have : j ≤ Mβ + 1 := by rw [← hpM]; omega
    exact_mod_cast this
  set GQ : ℕ → ℝ → ℝ := fun n' t' ↦ (2 * ((Mβ : ℝ) + 1)) * G1 n' t' with hGQ
  have hGQ0 : ∀ n' ≤ n, ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ GQ n' t' := fun n' hn' t' ht' ↦ by
    rw [hGQ]; exact mul_nonneg (by positivity) (hG10 n' hn' t' ht')
  have hQrows : ∀ (l' : ℕ) (c : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) (Q.g l' c) ∧
      (∀ s' ∈ Icc B.tIn B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → Q.g l' c s' x = 0) ∧
      ∀ n' ≤ n, ∀ t' ∈ Icc B.tIn B.τ, ∀ u : List (Fin 2), u.length ≤ m + 2 → ∀ y,
        |iteratedPartialDeriv u (fun x ↦
            iteratedDerivWithin n' (fun s' ↦ Q.g l' c s' x) (Icc B.tIn B.τ) t') y| ≤
          GQ n' t' * lam ^ u.length := by
    intro l' c
    have e : Q.g l' c = fun s' x ↦ (sumTo Z (j - 1)).th.coef l' c s' x +
        (sumTo Z j).th.coef l' c s' x := rfl
    rw [e]
    obtain ⟨s1, z1, b1⟩ := trow_O14_s_cyl_1_aux_T_coef (sumTo Z (j - 1)).th l' c
      (fun n' hn' t' ht' ↦ mul_nonneg (Nat.cast_nonneg _) (hG10 n' hn' t' ht')) hlam0
      (hS1 l' c).1 (hS1 l' c).2.1 (hS1 l' c).2.2
    obtain ⟨s2, z2, b2⟩ := trow_O14_s_cyl_1_aux_T_coef (sumTo Z j).th l' c
      (fun n' hn' t' ht' ↦ mul_nonneg (Nat.cast_nonneg _) (hG10 n' hn' t' ht')) hlam0
      (hS2 l' c).1 (hS2 l' c).2.1 (hS2 l' c).2.2
    refine ⟨s1.add s2, fun s' hs' x hx ↦ by
      beta_reduce; rw [z1 s' hs' x hx, z2 s' hs' x hx, add_zero],
      trow_O14_s_cyl_1_aux_T_weak hlam0 (trow_O14_s_cyl_1_aux_T_add hτ s1 s2 b1 b2)
        fun n' hn' t' ht' ↦ ?_⟩
    rw [hGQ]
    have h0 := hG10 n' hn' t' ht'
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hMβ1, hMβ2]) h0
  have hMrows := trow_O14_s_cyl_1_aux_T_mul hτ P Q (imax := m + 1) hρpos hlam1 hGP0 hGQ0
    (fun l' c ↦ by rw [hPeq]; exact (hProws l' c).1) (fun l' c ↦ (hQrows l' c).1)
    (fun l' c ↦ by rw [hPeq]; exact (hProws l' c).2.1)
    (fun l' c n' hn' t' ht' u hu y ↦ by
      rw [hPeq]; exact (hProws l' c).2.2 n' hn' t' ht' u (by omega) y)
    (fun l' c n' hn' t' ht' u hu y ↦ (hQrows l' c).2.2 n' hn' t' ht' u (by omega) y)
  have hbandsF : ∀ i, (Z (i + 1)).th.L ≤ 2 ^ (i + 1) ∧ (Z (i + 1)).om.L ≤ 2 ^ (i + 1) := by
    intro i
    by_cases hi : i + 1 ≤ j
    · rw [hZi (i + 1) hi]
      obtain ⟨h1, h2, -⟩ := piece_bands_ring Pr p R Nprev (i + 1) (by omega)
      exact ⟨h1, h2⟩
    · rw [show Z (i + 1) =
          Layer.Pres2.zero from (pjw_s_pot_6_auxdStable Pr p R Nprev j (i + 1)).2 (by omega)]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hPL : (P.L : ℝ) + 1 ≤ Lb + 1 := by
    rw [hPeq, hLb]
    have h := (piece_bands_ring Pr p R Nprev j hj).1
    have h2 : (2 : ℕ) ^ j ≤ 2 ^ Mβ := Nat.pow_le_pow_right (by norm_num) (by rw [← hpM]; exact hjM)
    have : ((piece Pr p R Nprev j).th.L : ℝ) ≤ (2 : ℝ) ^ Mβ := by exact_mod_cast h.trans h2
    linarith only [this]
  have hQL : (Q.L : ℝ) + 1 ≤ Lb + 1 := by
    have e : Q.L = max (sumTo Z (j - 1)).th.L (sumTo Z j).th.L := rfl
    have h1 := (Layer.piece_bands_auxLsum hbandsF (j - 1)).1
    have h2 := (Layer.piece_bands_auxLsum hbandsF j).1
    have h3 : (2 : ℕ) ^ (j - 1) ≤ 2 ^ Mβ :=
      Nat.pow_le_pow_right (by norm_num) (by rw [← hpM]; omega)
    have h4 : (2 : ℕ) ^ j ≤ 2 ^ Mβ := Nat.pow_le_pow_right (by norm_num) (by rw [← hpM]; exact hjM)
    have hQ' : Q.L ≤ 2 ^ Mβ := by
      rw [e]; exact max_le ((show (sumTo Z (j - 1)).th.L ≤ 2 ^ (j - 1) from h1).trans h3)
        ((show (sumTo Z j).th.L ≤ 2 ^ j from h2).trans h4)
    have : (Q.L : ℝ) ≤ (2 : ℝ) ^ Mβ := by exact_mod_cast hQ'
    rw [hLb]; linarith only [this]
  set GM : ℕ → ℝ → ℝ := fun n' t' ↦
      KM0 * Kp ^ 2 * envScale p R j t' * envScale p R 1 t' * (2 * ζ) ^ n' with hGM
  have hGM0 : ∀ n' ≤ n, ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ GM n' t' := fun n' _ t' ht' ↦ by
    have := henv0 j t' ht'; have := henv0 1 t' ht'; positivity
  have hMrows' : ∀ (l' : ℕ) (c : Fin 2),
      Layer.EnvSmooth (Icc B.tIn B.τ) ((Analysis.Pres.mul P Q).g l' c) ∧
      (∀ s' ∈ Icc B.tIn B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
        (Analysis.Pres.mul P Q).g l' c s' x = 0) ∧
      ∀ n' ≤ n, ∀ t' ∈ Icc B.tIn B.τ, ∀ u : List (Fin 2), u.length ≤ m + 1 → ∀ y,
        |iteratedPartialDeriv u (fun x ↦
            iteratedDerivWithin n' (fun s' ↦
              (Analysis.Pres.mul P Q).g l' c s' x) (Icc B.tIn B.τ) t') y| ≤
          GM n' t' * lam ^ u.length := by
    intro l' c
    obtain ⟨s1, z1, b1⟩ := hMrows l' c
    refine ⟨s1, z1, trow_O14_s_cyl_1_aux_T_weak hlam0 b1 fun n' hn' t' ht' ↦ ?_⟩
    have hconv := trow_O14_s_cyl_1_aux_conv n' (Kp * envScale p R j t')
        ((2 * ((Mβ : ℝ) + 1)) * (Kp * envScale p R 1 t'))
      ζ ζ (2 * ζ) (by have := henv0 j t' ht'; positivity)
        (by have := henv0 1 t' ht'; positivity) hζ0 hζ0 hζ2 hζ2
    have hsum : ∑ i ∈ Finset.range (n' + 1), GP i t' * GQ (n' - i) t' =
        ∑ i ∈ Finset.range (n' + 1),
          Kp * envScale p R j t' * ζ ^ i *
          ((2 * ((Mβ : ℝ) + 1)) * (Kp * envScale p R 1 t') * ζ ^ (n' - i)) := by
      cas
    have hn1 : ((n' : ℝ) + 1) * 2 ^ n' ≤ 4 ^ n := by
      have h1 : ((n' : ℝ) + 1) ≤ 2 ^ n' := by
        have h := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n'))
        exact_mod_cast h
      calc ((n' : ℝ) + 1) * 2 ^ n' ≤
            2 ^ n' * 2 ^ n' := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 4 ^ n' := by rw [← mul_pow]; norm_num
        _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn'
    have hej := henv0 j t' ht'; have he1 := henv0 1 t' ht'
    calc ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (2 *
        (2 ^ (m + 1) * 2 ^ n' * ∑ i ∈ Finset.range (n' + 1), GP i t' * GQ (n' - i) t'))
        ≤ (Lb + 1) * (Lb + 1) * (2 * (2 ^ (m + 1) * 2 ^ n' *
            (((n' : ℝ) + 1) * (Kp * envScale p R j t') *
              ((2 * ((Mβ : ℝ) + 1)) * (Kp * envScale p R 1 t')) * (2 * ζ) ^ n'))) := by
          rw [hsum]
          have hQL0 : (0 : ℝ) ≤ (Q.L : ℝ) + 1 := by positivity
          exact mul_le_mul (mul_le_mul hPL hQL hQL0 (by positivity))
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hconv (by positivity)) (by norm_num))
            (by positivity) (by positivity)
      _ = (Lb + 1) * (Lb + 1) *
          (2 * (2 ^ (m + 1) * (((n' : ℝ) + 1) * 2 ^ n') * (2 * ((Mβ : ℝ) + 1)))) *
            Kp ^ 2 * envScale p R j t' * envScale p R 1 t' * (2 * ζ) ^ n' := by ring
      _ ≤ (Lb + 1) * (Lb + 1) * (2 * (2 ^ (m + 1) * 4 ^ n * (2 * ((Mβ : ℝ) + 1)))) *
            Kp ^ 2 * envScale p R j t' * envScale p R 1 t' * (2 * ζ) ^ n' := by gcongr
      _ = GM n' t' := by rw [hGM, hKM0]
  have hMX := Xt_le_gauge_ring g Cg p R K Nprev hH
  have hXn := hNX p hpβ hpNX R K Nprev hH hA jt L hBT (p.gauge Cg ^ 2) hMX
  have hCTR := hXn.1
  set KX : ℝ := rg * K.P ^ m * p.gauge Cg ^ 2 with hKX
  have hKX0 : 0 ≤ KX := by rw [hKX]; positivity
  have hXb : ∀ n' ≤ n, ∀ t' ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ m + 1 →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ρ),
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin n' (fun s' ↦ R.X s' x) (Icc B.tIn B.τ) t') y| ≤ KX * Θr ^ n' := by
    intro n' hn' t' ht' v hv y hy
    have hy' : y ∈ Metric.ball (0 : R2) (2 * p.gammaStar * p.ell) :=
      Metric.ball_subset_ball (by rw [mul_assoc]; linarith) hy
    have hb := hCTR.2 n' (by omega) v.length t' ht'
    have hnn : 0 ≤ Layer.rowG cX n' * (L + K.P ^ 2) ^ n' * K.P ^ (v.length - 1) *
        p.gauge Cg ^ 2 := by
      have : 0 ≤ Layer.rowG cX n' := by unfold Layer.rowG; positivity
      positivity
    refine (Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hnn hb v le_rfl y hy').trans ?_
    have hra : Layer.rowG cX n' ≤ rg := by
      rw [hrg]; exact Layer.timeRows_ampGen_aux_rowG_le hcX1 hn'
    have hPv : K.P ^ (v.length - 1) ≤ K.P ^ m := pow_le_pow_right₀ hP1 (by omega)
    calc Layer.rowG cX n' * (L + K.P ^ 2) ^ n' * K.P ^ (v.length - 1) * p.gauge Cg ^ 2
        ≤ rg * (L + K.P ^ 2) ^ n' * K.P ^ m * p.gauge Cg ^ 2 := by gcongr
      _ = KX * Θr ^ n' := by rw [hKX, hΘr]; ring
  have hRrows := trow_O14_s_cyl_1_aux_T_presGrad hτ R.X p.N 0 (Analysis.Pres.mul P Q)
      (imax := m) hρpos hlam1 hKX0 hΘ0 hNpos.le
    hCTR.1 hXb hGM0 (fun l' c ↦ (hMrows' l' c).1) (fun l' c ↦ (hMrows' l' c).2.1)
      (fun l' c ↦ (hMrows' l' c).2.2)
  set GR : ℕ → ℝ → ℝ := fun n' t' ↦
      KM0 * Kp ^ 2 * envScale p R j t' * envScale p R 1 t' * (p.N * l) *
    (1 + 2 ^ m * 4 ^ n * KX) * (2 * ζ) ^ n' with hGR
  have hGR0 : ∀ n' ≤ n, ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ GR n' t' := fun n' _ t' ht' ↦ by
    have := henv0 j t' ht'; have := henv0 1 t' ht'; positivity
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hRrows' : ∀ (c : Fin 2), 1 ≤ l →
      Layer.EnvSmooth (Icc B.tIn B.τ) ((Layer.presGrad R.X p.N 0 (Analysis.Pres.mul P Q)).g l c) ∧
      (∀ s' ∈ Icc B.tIn B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
        (Layer.presGrad R.X p.N 0 (Analysis.Pres.mul P Q)).g l c s' x = 0) ∧
      ∀ n' ≤ n, ∀ t' ∈ Icc B.tIn B.τ, ∀ u : List (Fin 2), u.length ≤ m → ∀ y,
        |iteratedPartialDeriv u (fun x ↦
            iteratedDerivWithin n' (fun s' ↦
              (Layer.presGrad R.X p.N 0 (Analysis.Pres.mul P Q)).g l c s' x)
          (Icc B.tIn B.τ) t') y| ≤ GR n' t' * lam ^ u.length := by
    intro c hl1
    obtain ⟨s1, z1, b1⟩ := hRrows l c
    refine ⟨s1, z1, trow_O14_s_cyl_1_aux_T_weak hlam0 b1 fun n' hn' t' ht' ↦ ?_⟩
    have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have hej := henv0 j t' ht'; have he1 := henv0 1 t' ht'
    set Ej : ℝ := KM0 * Kp ^ 2 * envScale p R j t' * envScale p R 1 t' with hEj
    have hEj0 : 0 ≤ Ej := by rw [hEj]; positivity
    have hconv := trow_O14_s_cyl_1_aux_conv n' Ej (p.N * l * KX) (2 * ζ) Θr (2 * ζ) hEj0
        (by positivity)
      (by linarith only [hζ0]) hΘ0 le_rfl hΘζ
    have hsum : ∑ i' ∈ Finset.range (n' + 1), GM i' t' * ((p.N * l * KX) * Θr ^ (n' - i')) =
        ∑ i' ∈ Finset.range (n' + 1), Ej * (2 * ζ) ^ i' * ((p.N * l * KX) * Θr ^ (n' - i')) := by
      rfl
    have hn1 : ((n' : ℝ) + 1) * 2 ^ n' ≤ 4 ^ n := by
      have h1 : ((n' : ℝ) + 1) ≤ 2 ^ n' := by
        have h := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n'))
        exact_mod_cast h
      calc ((n' : ℝ) + 1) * 2 ^ n' ≤
            2 ^ n' * 2 ^ n' := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 4 ^ n' := by rw [← mul_pow]; norm_num
        _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn'
    have hlamNl : lam ≤ p.N * l := hlamN.trans (le_mul_of_one_le_right hNpos.le hl1')
    calc GM n' t' * lam + 2 ^ m * 2 ^ n' * ∑ i' ∈ Finset.range (n' + 1),
          GM i' t' * ((p.N * l * KX) * Θr ^ (n' - i'))
        ≤ Ej * (2 * ζ) ^ n' * (p.N * l) +
          2 ^ m * 2 ^ n' * (((n' : ℝ) + 1) * Ej * (p.N * l * KX) * (2 * ζ) ^ n') := by
          rw [hsum]
          have h1 : GM n' t' * lam ≤ Ej * (2 * ζ) ^ n' * (p.N * l) := by
            rw [hGM, hEj]; exact mul_le_mul_of_nonneg_left hlamNl (by positivity)
          have h2 := mul_le_mul_of_nonneg_left hconv (show (0 : ℝ) ≤ 2 ^ m * 2 ^ n' by positivity)
          linarith only [h1, h2]
      _ = Ej * (p.N * l) * (1 + 2 ^ m * (((n' : ℝ) + 1) * 2 ^ n') * KX) * (2 * ζ) ^ n' := by ring
      _ ≤ Ej * (p.N * l) * (1 + 2 ^ m * 4 ^ n * KX) * (2 * ζ) ^ n' := by gcongr
      _ = GR n' t' := by rw [hGR, hEj]
  have hBTn : BgTimeDataRing κ p B K n L := bgTimeDataRing_mono hBT hnj
  obtain ⟨⟨-, hWs, -⟩, -, hWb⟩ := hPMW p K L hwf hBTn hL1 hBT.planar.P_le
  have hWs' : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s' x ↦ B.PMinvR3 p.M s' x) := by
    rw [hpM]; exact hWs
  have hWb' : ∀ a' ≤ n, ∀ t' ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ m →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ρ),
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin a' (fun s' ↦ B.PMinvR3 p.M s' x) (Icc B.tIn B.τ) t') y| ≤
        (Cw * L ^ a') * lam ^ v.length := by
    intro a' ha t' ht' v hv y hy
    rw [hpM]
    have hy' : y ∈ Metric.ball (0 : R2) 2 := Metric.ball_subset_ball h2ρ hy
    refine ((hWb a' ha t' ht' v hv y hy').2.1).trans ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlam1)
  have hEq : (Def46r.srcOmega B R p.N Z j .O14).g l s = fun t x ↦
      if l =
        0 then
        0 else -B.PMinvR3 p.M t x *
                (Layer.presGrad R.X p.N 0 (Analysis.Pres.mul P Q)).g l s t x := by
    rfl
  change Layer.EnvSmooth (Icc B.tIn B.τ) ((Def46r.srcOmega B R p.N Z j .O14).g l s) ∧
    ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ (Def46r.srcOmega B R p.N Z j .O14).g l s s' x) (Icc B.tIn B.τ) t) ≤
      trowRhsOm p κ B R (A₀ + E + |Cg|) (L + bbar * B.sigma κ) j n m t l (-1 + p.β)
  rw [hEq]
  rcases Nat.eq_zero_or_pos l with hl0' | hl1
  · simp only [hl0', ↓reduceIte]
    refine ⟨contDiffOn_const, fun t _ ↦ ?_⟩
    have hz0 : (fun _ : R2 ↦ iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t) =
        fun _ ↦ (0 : ℝ) := by
      norm_num
    rw [hz0]
    refine Analysis.cnorm_zero_le m _ ?_
    simp
  have hlne : l ≠ 0 := by omega
  simp only [hlne, ↓reduceIte]
  obtain ⟨sR, zR, bR⟩ := hRrows' s hl1
  obtain ⟨sE, _, bE⟩ := trow_O14_s_cyl_1_aux_T_prod hτ sR hWs' zR hlam1 hGR0
      (fun a' _ t' _ ↦ by positivity) bR hWb' hρpos
  have bE' := trow_O14_s_cyl_1_aux_T_cmul (-1) bE
  have efun :
      (fun t x ↦ -B.PMinvR3 p.M t x *
        (Layer.presGrad R.X p.N 0 (Analysis.Pres.mul P Q)).g l s t x) =
      fun t x ↦
        (-1) * ((Layer.presGrad R.X p.N 0 (Analysis.Pres.mul P Q)).g l s t
          x * B.PMinvR3 p.M t x) := by
    funext t x; ring
  rw [efun]
  refine ⟨?_, fun t ht ↦ ?_⟩
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      (-1) * ((Layer.presGrad R.X p.N 0 (Analysis.Pres.mul P Q)).g l s z.1 z.2 *
        B.PMinvR3 p.M z.1 z.2))
        (Icc B.tIn B.τ ×ˢ univ)
    exact contDiffOn_const.mul sE
  have hbound := bE' n le_rfl t ht
  set GE : ℝ := |(-1 : ℝ)| * (2 ^ m * 2 ^ n * ∑ i ∈ Finset.range (n + 1),
      GR i t * (Cw * L ^ (n - i))) with hGE
  have hGE0 : 0 ≤ GE := by
    rw [hGE]
    refine mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi ↦ ?_))
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact mul_nonneg (hGR0 i hi' t ht) (by positivity)
  have hcn : Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
      (fun s' ↦
        (-1) * ((Layer.presGrad R.X p.N 0 (Analysis.Pres.mul P Q)).g l s s' x * B.PMinvR3 p.M s' x))
        (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (GE * lam ^ m) :=
    Analysis.cnorm_le_of_forall_le fun w hw x ↦
      (hbound w hw x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam1 hw) hGE0)
  have e2 : (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ -B.PMinvR3 p.M s' x * (Layer.presGrad R.X p.N 0 (Analysis.Pres.mul P Q)).g l s s' x)
        (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin n
      (fun s' ↦
        (-1) * ((Layer.presGrad R.X p.N 0 (Analysis.Pres.mul P Q)).g l s s' x * B.PMinvR3 p.M s' x))
        (Icc B.tIn B.τ) t := by
    funext x; congr 1; funext s'; ring
  unfold trowRhsOm
  rw [e2]
  refine hcn.trans (ENNReal.ofReal_le_ofReal ?_)
  have hej := henv0 j t ht; have he1 := henv0 1 t ht
  set Ej' : ℝ := KM0 * Kp ^ 2 * envScale p R j t * envScale p R 1 t * (p.N * l) *
      (1 + 2 ^ m * 4 ^ n * KX) with hEj'
  have hEj'0 : 0 ≤ Ej' := by rw [hEj']; positivity
  have hconv := trow_O14_s_cyl_1_aux_conv n Ej' Cw (2 * ζ) L (2 * ζ) hEj'0 hCw0
      (by linarith only [hζ0]) hL0 le_rfl (hLζ.trans hζ2)
  have hsum : ∑ i ∈ Finset.range (n + 1), GR i t * (Cw * L ^ (n - i)) =
      ∑ i ∈ Finset.range (n + 1), Ej' * (2 * ζ) ^ i * (Cw * L ^ (n - i)) := by rfl
  have hGEle : GE * lam ^ m ≤
      |(-1 : ℝ)| * (2 ^ m * 2 ^ n * (((n : ℝ) + 1) * Ej' * Cw * (2 * ζ) ^ n)) * lam ^ m := by
    rw [hGE, hsum]
    exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hconv (by positivity))
      (abs_nonneg _)) (pow_nonneg hlam0 _)
  refine hGEle.trans ?_
  rw [hEj', hKp, hζ]
  have harith := trow_O14_s_cyl_1_aux_arith m n A₀ E Cg Cw KM0 c₁ rg (p.gauge Cg) K.P Lg
      (B.nu κ p.N) p.N l (B.sigma κ)
    (envScale p R j t) (envScale p R 1 t) Lr lam KX (p.N ^ (-1 + p.β)) hlog1 rfl hg1 hP0 hPg hCw0
      hKM00 hc₁0 hrg0
    (by unfold Layer.Background.nu; positivity) hNpos.le hl0 hσ hej hL'0 hlam1
      (Real.rpow_nonneg hNpos.le _) hKX
    (trow_O14_s_cyl_1_aux_env1 p R hA t ht) (trow_O14_s_cyl_1_aux_nuGauge p hG) hσ1 hA₀ hEdef
  refine harith.trans (le_of_eq ?_)
  rw [← pow_add, ← hlamPow (m + n), hLgdef]

end Layer
end Ring
end EulerBlowup
