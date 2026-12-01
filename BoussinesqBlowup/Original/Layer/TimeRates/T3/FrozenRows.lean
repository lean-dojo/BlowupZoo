/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import PDE.FDeriv.PartialDeriv.Energy

public import BoussinesqBlowup.Original.Layer.TimeRates.T3.VelocityRows

/-!
# Time rows of the frozen wave terms

Bounds the time derivatives of the terms of a packet's velocity beyond the plane wave frozen at its
wave vector (`timeRows_frozen`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Background time data at order `j` give background time data at every lower order `j' ≤ j`, with
the same constants. -/
theorem bgTimeData_mono {κ : ℝ} {p : LayerParams} {B : Background} {K : S4Const} {j j' : ℕ} {L : ℝ}
    (h : BgTimeData κ p B K j L) (hj : j' ≤ j) : BgTimeData κ p B K j' L :=
  ⟨h.P_le, h.P2_le, fun i hi ↦ h.dtU i (hi.trans hj), fun i hi ↦ h.dtTh i (hi.trans hj),
    fun i hi ↦ h.dtU' i (hi.trans hj), fun i hi ↦ h.dtTh' i (hi.trans hj),
    fun i hi ↦ h.dtUG i (hi.trans hj), fun i hi ↦ h.dtThG i (hi.trans hj),
    h.smoothD, fun i hi ↦ h.dtD i (hi.trans hj), fun i hi ↦ h.dtD' i (hi.trans hj),
    h.smoothG, fun i hi ↦ h.dtG i (hi.trans hj), fun i hi ↦ h.dtG' i (hi.trans hj)⟩

/-- A function that is differentiable at the origin and even on a ball around it has both partial
derivatives zero at the origin. -/
private theorem timeRows_frozen_aux_even0 {h : R2 → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableAt ℝ h 0)
    (he : ∀ y ∈ Metric.ball (0 : R2) r, h (-y) = h y) (k : Fin 2) : ∂[k] h 0 = 0 := by
  have hev : (fun y ↦ h (-y)) =ᶠ[𝓝 (0 : R2)] h := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with y hy using he y hy
  have h1 : fderiv ℝ (fun y ↦ h (-y)) 0 = fderiv ℝ h 0 := hev.fderiv_eq
  have hd' : DifferentiableAt ℝ h (-0) := by rw [neg_zero]; exact hd
  have h2 : HasFDerivAt (fun y ↦ h (-y))
      ((fderiv ℝ h (-0)).comp (-(ContinuousLinearMap.id ℝ R2))) 0 :=
    hd'.hasFDerivAt.comp (0 : R2) (hasFDerivAt_id (0 : R2)).neg
  have h3 : fderiv ℝ h 0 (EuclideanSpace.single k (1 : ℝ)) =
      ((fderiv ℝ h (-0)).comp (-(ContinuousLinearMap.id ℝ R2)))
      (EuclideanSpace.single k (1 : ℝ)) := by
    rw [← h2.fderiv, h1]
  simp only [neg_zero, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at h3
  unfold PDE.partialDeriv
  linarith

/-- Mean value bound on a ball: if both partial derivatives of a differentiable `h` are at most `B`
on the ball of radius `r`, then `|h y - h 0| ≤ 2 B r` there. -/
theorem timeRows_frozen_aux_mvt {h : R2 → ℝ} (hd : Differentiable ℝ h) {r B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z ∈ Metric.ball (0 : R2) r, ∀ k : Fin 2, |∂[k] h z| ≤ B) :
    ∀ y ∈ Metric.ball (0 : R2) r, |h y - h 0| ≤ 2 * B * r := by
  intro y hy
  have hr : 0 < r := by
    have := Metric.mem_ball.1 hy; have h0 := dist_nonneg (x := y) (y := (0 : R2)); linarith
  have hbound : ∀ z ∈ Metric.ball (0 : R2) r, ‖fderiv ℝ h z‖ ≤ 2 * B := by
    intro z hz
    have hn : ‖fderiv ℝ h z‖ ≤ |∂[0] h z| + |∂[1] h z| :=
      (fderiv ℝ h z).norm_le_sum_norm_apply_single.trans_eq (Fin.sum_univ_two _)
    linarith [hb z hz 0, hb z hz 1]
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hd z) hbound
      (convex_ball (0 : R2) r)
    (Metric.mem_ball_self hr) hy
  rw [sub_zero, Real.norm_eq_abs] at hmv
  have hyr : ‖y‖ ≤ r := by have := Metric.mem_ball.1 hy; rw [dist_zero_right] at this; exact this.le
  calc |h y - h 0| ≤ 2 * B * ‖y‖ := hmv
    _ ≤ 2 * B * r := by gcongr

/-- Every time derivative of `q ∂ᵢX` is even on the ball of radius `3ℓ'/2`, where `q = 1 / |∇X|²`
there. This evenness is what makes the frozen difference quadratically small at the origin. -/
private theorem timeRows_frozen_aux_Feven {a b : ℝ} (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (hX : ∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') (q : ℝ → R2 → ℝ)
    (hqV : ∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), q t y = (gradSq (X t) y)⁻¹)
    (i : Fin 2) (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      (fun x ↦ iteratedDerivWithin n (fun s ↦ q s x * pd i (X s) x) (Icc a b) t) (-y) =
        (fun x ↦ iteratedDerivWithin n (fun s ↦ q s x * pd i (X s) x) (Icc a b) t) y := by
  intro y hy
  have hy' : -y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ') := by
    simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hy
  have hEq : Set.EqOn (fun s ↦ q s (-y) * pd i (X s) (-y)) (fun s ↦ q s y * pd i (X s) y)
      (Icc a b) := by
    intro s hs
    have hev : ∀ (i : Fin 2) (y : R2), pd i (X s) (-y) = pd i (X s) y :=
      Analysis.partialDeriv_isEven_of_isOdd
      ((abs_iteratedPartialDeriv_phase_le (X s) M γ CX ℓ' (hX s hs)).1.differentiable (by simp))
        (hX s hs).hx.odd
    have hgs : gradSq (X s) (-y) = gradSq (X s) y := by unfold gradSq; rw [hev 0 y, hev 1 y]
    change q s (-y) * pd i (X s) (-y) = q s y * pd i (X s) y
    rw [hqV s hs (-y) hy', hqV s hs y hy, hgs, hev i y]
  exact iteratedDerivWithin_congr hEq ht

/-- The gain of freezing at the origin. If `h` is smooth, even on the ball of radius `3ℓ'/2` and has
derivatives up to order `kx ≥ 2` at most `KF ν ^ |w|` there, with `1 ≤ ν ≤ λ` and `λ ℓ' ≥ 1`, then
`s (h - h 0)` with `|s| = 1` has derivatives up to order `kx` at most `9 KF ℓ'² ν² λ ^ |v|` on that
ball. Evenness kills the gradient at the origin, so the difference is of second order in `ℓ'`. -/
private theorem timeRows_frozen_aux_Trows {h : R2 → ℝ} (hsm : ContDiff ℝ ∞ h) {ℓ' KF ν lam : ℝ}
    (hℓ : 0 < ℓ') (hKF : 0 ≤ KF)
    (hν : 1 ≤ ν) (hνlam : ν ≤ lam) (hlamℓ : 1 ≤ lam * ℓ') (kx : ℕ) (hkx : 2 ≤ kx)
    (he : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), h (-y) = h y)
    (hF : ∀ w : List (Fin 2), w.length ≤ kx → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv w h y| ≤ KF * ν ^ w.length)
    (s : ℝ) (hs1 : |s| = 1) :
    ∀ v : List (Fin 2), v.length ≤ kx → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv v (fun y ↦ s * (h y - h 0)) y| ≤
          9 * KF * ℓ' ^ 2 * ν ^ 2 * lam ^ v.length := by
  have hlam1 : 1 ≤ lam := hν.trans hνlam
  have hν0 : 0 ≤ ν := by linarith
  have hr : 0 < 3 / 2 * ℓ' := by linarith
  have hd : Differentiable ℝ h := hsm.differentiable (by simp)
  have hdk : ∀ k : Fin 2, Differentiable ℝ (∂[k] h) := fun k ↦
    (contDiff_top_iteratedPartialDeriv hsm [k]).differentiable (by simp)
  have h2b : ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), ∀ k k' : Fin 2,
      |∂[k'] (∂[k] h) z| ≤ KF * ν ^ 2 := by
    intro z hz k k'
    have := hF [k', k] (le_trans (by simp) hkx) z hz
    calc |∂[k'] (∂[k] h) z| = |iteratedPartialDeriv [k', k] h z| := rfl
      _ ≤ KF * ν ^ ([k', k] : List (Fin 2)).length := this
      _ = KF * ν ^ 2 := by simp
  have h0k : ∀ k : Fin 2, ∂[k] h 0 = 0 := fun k ↦ timeRows_frozen_aux_even0 hr (hd 0) he k
  have h1b : ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), ∀ k : Fin 2, |∂[k] h z| ≤
      3 * ℓ' * KF * ν ^ 2 := by
    intro z hz k
    have hm := timeRows_frozen_aux_mvt (hdk k) (r := 3 / 2 * ℓ') (B := KF * ν ^ 2) (by positivity)
      (fun z' hz' k' ↦ h2b z' hz' k k') z hz
    rw [h0k k, sub_zero] at hm
    calc _ ≤ 2 * (KF * ν ^ 2) * (3 / 2 * ℓ') := hm
      _ = 3 * ℓ' * KF * ν ^ 2 := by ring
  have h0b : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), |h y - h 0| ≤ 9 * ℓ' ^ 2 * KF * ν ^ 2 := by
    intro y hy
    have hm := timeRows_frozen_aux_mvt hd (r := 3 / 2 * ℓ')
        (B := 3 * ℓ' * KF * ν ^ 2) (by positivity)
      (fun z hz k ↦ h1b z hz k) y hy
    calc _ ≤ 2 * (3 * ℓ' * KF * ν ^ 2) * (3 / 2 * ℓ') := hm
      _ = 9 * ℓ' ^ 2 * KF * ν ^ 2 := by ring
  intro v hv y hy
  have hKν : 0 ≤ KF * ν ^ 2 := by positivity
  rcases v with _ | ⟨k, v'⟩
  · change |s * (h y - h 0)| ≤ _
    rw [abs_mul, hs1, one_mul]
    simp only [List.length_nil, pow_zero, mul_one]
    calc |h y - h 0| ≤ 9 * ℓ' ^ 2 * KF * ν ^ 2 := h0b y hy
      _ = 9 * KF * ℓ' ^ 2 * ν ^ 2 := by ring
  · have hsplit : (fun y ↦ s * (h y - h 0)) = fun y ↦ s * h y + (-(s * h 0)) := by funext y; ring
    have hsn : ContDiff ℝ (k :: v').length (fun y ↦ s * h y) :=
      (contDiff_const.mul hsm).of_le (by exact_mod_cast le_top)
    have hcn : ContDiff ℝ (k :: v').length (fun _ : R2 ↦ -(s * h 0)) := contDiff_const
    rw [hsplit, Analysis.iterPartial_add hsn hcn (k :: v') le_rfl,
      Analysis.iterPartial_const _ (k :: v') (List.cons_ne_nil _ _), Analysis.iterPartial_const_mul]
    simp only [add_zero]
    rw [abs_mul, hs1, one_mul]
    rcases v' with _ | ⟨k', v''⟩
    · change |∂[k] h y| ≤ _
      simp only [List.length_cons, List.length_nil, zero_add, pow_one]
      calc |∂[k] h y| ≤ 3 * ℓ' * KF * ν ^ 2 := h1b y hy k
        _ = (3 * ℓ') * (KF * ν ^ 2) := by ring
        _ ≤ (9 * ℓ' ^ 2 * lam) * (KF * ν ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ hKν
            nlinarith
        _ = 9 * KF * ℓ' ^ 2 * ν ^ 2 * lam := by ring
    · have hb := hF (k :: k' :: v'') hv y hy
      refine hb.trans ?_
      set L := (k :: k' :: v'').length with hL
      have hL2 : 2 ≤ L := by simp [hL]
      have hνL : ν ^ L ≤ ν ^ 2 * lam ^ (L - 2) := by
        have : ν ^ L = ν ^ 2 * ν ^ (L - 2) := by rw [← pow_add]; congr 1; omega
        rw [this]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hν0 hνlam _) (by positivity)
      have hlamL : lam ^ (L - 2) ≤ ℓ' ^ 2 * lam ^ L := by
        have h1 : (1 : ℝ) ≤ (lam * ℓ') ^ 2 := one_le_pow₀ hlamℓ
        have : ℓ' ^ 2 * lam ^ L = (lam * ℓ') ^ 2 * lam ^ (L - 2) := by cas
        rw [this]
        have h0 : 0 ≤ lam ^ (L - 2) := by positivity
        nlinarith
      have h9 : (1 : ℝ) ≤ 9 := by norm_num
      calc KF * ν ^ L ≤ KF * (ν ^ 2 * lam ^ (L - 2)) := mul_le_mul_of_nonneg_left hνL hKF
        _ ≤ KF * (ν ^ 2 * (ℓ' ^ 2 * lam ^ L)) := by gcongr
        _ = 1 * KF * ℓ' ^ 2 * ν ^ 2 * lam ^ L := by ring
        _ ≤ 9 * KF * ℓ' ^ 2 * ν ^ 2 * lam ^ L := by gcongr

/-- The weighted sum `phaseConv G R n t` grows with the rate `R` when the rows `G i t` are
nonnegative. -/
theorem timeRows_frozen_aux_pcmono (G : ℕ → ℝ → ℝ) (R R' : ℝ) (n : ℕ) (t : ℝ)
    (hG : ∀ i ≤ n, 0 ≤ G i t)
    (hR : 0 ≤ R) (hRR' : R ≤ R') : phaseConv G R n t ≤ phaseConv G R' n t := by
  unfold phaseConv
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hRR' _) (hG i hi')

/-- The Leibniz sum `∑_c n.choose c · G c t R ^ (n - c)` is at most `2 ^ n phaseConv G R n t` for
nonnegative rows and rate. -/
theorem timeRows_frozen_aux_pcsum (G : ℕ → ℝ → ℝ) (R : ℝ) (n : ℕ) (t : ℝ)
    (hG : ∀ i ≤ n, 0 ≤ G i t) (hR : 0 ≤ R) :
    ∑ c ∈ Finset.range (n + 1), (n.choose c : ℝ) * G c t * R ^ (n - c) ≤
      2 ^ n * phaseConv G R n t := by
  unfold phaseConv
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  have hc' : c ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
  have hch : (n.choose c : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n c
  have h0 : 0 ≤ G c t * R ^ (n - c) := mul_nonneg (hG c hc') (pow_nonneg hR _)
  calc (n.choose c : ℝ) * G c t * R ^ (n - c) = (n.choose c : ℝ) * (G c t * R ^ (n - c)) := by ring
    _ ≤ 2 ^ n * (G c t * R ^ (n - c)) := mul_le_mul_of_nonneg_right hch h0

/-- The `n`-th time derivative within `[a, b]` of a finite sum of jointly smooth families is the sum
of their `n`-th time derivatives. -/
private theorem timeRows_frozen_aux_dsum {a b : ℝ} (hab : a < b) {ι : Type*} (I : Finset ι)
    (f : ι → ℝ → R2 → ℝ)
    (hf : ∀ k ∈ I, EnvSmooth (Icc a b) (f k)) (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : R2) :
    iteratedDerivWithin n (fun s ↦ ∑ k ∈ I, f k s x) (Icc a b) t =
      ∑ k ∈ I, iteratedDerivWithin n (fun s ↦ f k s x) (Icc a b) t := by
  classical
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  induction I using Finset.induction_on with
  | empty => simp
  | insert k I hk ih =>
    have hfk : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ f k s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab _ (hf k (Finset.mem_insert_self k I)) x) t ht).of_le
        (by exact_mod_cast le_top)
    have hrest : ∀ k' ∈ I, EnvSmooth (Icc a b) (f k') :=
      fun k' hk' ↦ hf k' (Finset.mem_insert_of_mem hk')
    have hsumS : EnvSmooth (Icc a b) (fun s y ↦ ∑ k' ∈ I, f k' s y) := by
      unfold EnvSmooth
      have := ContDiffOn.sum (s := I) (t := Icc a b ×ˢ (univ : Set R2))
        (f := fun k' (z : ℝ × R2) ↦ f k' z.1 z.2) (fun k' hk' ↦ hrest k' hk')
      simpa using this
    have hfs : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ ∑ k' ∈ I, f k' s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab _ hsumS x) t ht).of_le (by exact_mod_cast le_top)
    simp only [Finset.sum_insert hk]
    rw [← ih hrest]
    exact iteratedDerivWithin_fun_add ht hU hfk hfs

/-- Time rows of the leading frozen difference `g / Nl · s (q ∂ᵢX - q(0) ∂ᵢX(0))`, the term of `wS`
that compares the leading amplitude with the plane wave at the origin. For envelope time rows `G`
and `μ ≤ λ`, a space derivative of order `|w| ≤ imax` of its `n`-th time derivative is at most
`KM (2γ + CX + Ξ₀) ^ eM phaseConv G (μ² Θ) n t / Nl · ℓ'² λ ^ |w|` at every point, with `KM` and
`eM` depending only on `jm` and `imax`. -/
private theorem timeRows_frozen_aux_Mrows (jm imax : ℕ) : ∃ KM : ℝ, 0 ≤ KM ∧ ∃ eM : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      ∀ (q : ℝ → R2 → ℝ), EnvSmooth (Icc a b) q →
      (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), q t y = (gradSq (X t) y)⁻¹) →
      ∀ (Nl : ℝ), 0 < Nl → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      EnvTimeRows (Icc a b) g ℓ' G lam Nl jm imax → μ ≤ lam →
      ∀ (sg : ℝ), |sg| = 1 → ∀ (i : Fin 2), ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤
        imax → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ g s x / Nl * (sg * (q s x * pd i (X s) x - q s 0 * pd i (X s) 0)))
              (Icc a b) t) y| ≤
          KM * (2 * γ + CX + Ξ₀) ^ eM *
            (phaseConv G (μ ^ 2 * Θ) n t / Nl * ℓ' ^ 2 * lam ^ w.length) := by
  obtain ⟨KF0, hKF0, eF0, hFr0⟩ := PhaseRows0.frozen_Frows 0 (imax + 2)
  obtain ⟨KF1, hKF1, eF1, hFr1⟩ := PhaseRows0.frozen_Frows jm (imax + 2)
  refine ⟨9 * (KF0 + KF1) * 2 ^ imax * 2 ^ jm, by positivity, eF0 + eF1, ?_⟩
  intro a b hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr q hq hqV Nl hNl g G lam hg hμlam sg hsg i n hn t ht w hw y
  have hXs := hXr.1
  have hΞ := hXr.2.1
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hγ := (hX a ha).one_le_γ
  have hCX := (hX a ha).CX_pos
  have hℓ := (hX a ha).ℓ'_pos
  set Bc : ℝ := 2 * γ + CX + Ξ₀ with hBc
  have hBc1 : 1 ≤ Bc := by rw [hBc]; linarith
  have hVS : Metric.ball (0 : R2) (3 / 2 * ℓ') ⊆ Metric.ball 0 (2 * ℓ') :=
    Metric.ball_subset_ball (by linarith)
  have hgs9 : ∀ s ∈ Icc a b, ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), 1 / 9 ≤ gradSq (X s) z :=
    fun s hs z hz ↦ (timeRows_parA_aux_phase0 X M γ CX ℓ' hX s hs).2.2 z (hVS hz)
  have hprod : ∀ s ∈ Icc a b, ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      q s z * gradSq (X s) z = 1 := by
    grind
  have hq9 : ∀ s ∈ Icc a b, ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), |q s z| ≤ 9 := by
    intro s hs z hz
    have hG := hgs9 s hs z hz
    have hGpos : 0 < gradSq (X s) z := by linarith
    rw [hqV s hs z hz, abs_of_pos (inv_pos.2 hGpos), inv_le_comm₀ hGpos (by norm_num)]
    linarith
  obtain ⟨hgS, hgE⟩ := hg
  have hEt : ∀ n' ≤ jm, EnvHyp (fun x ↦ iteratedDerivWithin n' (fun s ↦ g s x) (Icc a b) t) ℓ'
      (G n' t) lam Nl imax :=
    fun n' hn' ↦ hgE n' hn' t ht
  have hlam1 : 1 ≤ lam := (hEt 0 (Nat.zero_le _)).one_le_lam
  have hlamℓ : 1 ≤ lam * ℓ' := (hEt 0 (Nat.zero_le _)).lam_ell
  have hlam0 : 0 ≤ lam := by linarith
  have hG0 : ∀ n' ≤ n, 0 ≤ G n' t := fun n' hn' ↦ (hEt n' (hn'.trans hn)).G0_nonneg
  have hXr0 : PhaseTimeRows (Icc a b) X (2 * ℓ') 0 Ξ₀ 1 1 :=
    ⟨hXs, hΞ, le_rfl, le_rfl, fun n h1 h0 ↦ absurd h0 (by omega)⟩
  have hX0 := PhaseRows0.of_phaseHyp hab.le hX
  have rows0 := hFr0 hab X γ CX ℓ' Ξ₀ 1 1 hX0 hXr0 q hq hprod hq9 i
  have rows1 := hFr1 hab X γ CX ℓ' Ξ₀ μ Θ hX0 hXr q hq hprod hq9 i
  have hPi : EnvSmooth (Icc a b) (fun s x ↦ pd i (X s) x) := timeRows_recip_aux_pd X hXs i
  have hFi : EnvSmooth (Icc a b) (fun s x ↦ q s x * pd i (X s) x) := hq.mul hPi
  have hFi0 : EnvSmooth (Icc a b) (fun s (_ : R2) ↦ q s 0 * pd i (X s) 0) := by
    have hmap : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, (0 : R2)) : ℝ × R2)) (Icc a b ×ˢ univ) :=
      (contDiffOn_fst.prodMk contDiffOn_const)
    have hmaps : MapsTo (fun z : ℝ × R2 ↦ ((z.1, (0 : R2)) : ℝ × R2)) (Icc a b ×ˢ univ)
        (Icc a b ×ˢ univ) :=
      fun z hz ↦ ⟨hz.1, mem_univ _⟩
    exact hFi.comp hmap hmaps
  have hu : EnvSmooth (Icc a b) (fun s x ↦ g s x / Nl) := hgS.div_const Nl
  have hv : EnvSmooth (Icc a b) (fun s x ↦ sg * (q s x * pd i (X s) x - q s 0 * pd i (X s) 0)) :=
    contDiffOn_const.mul (hFi.sub hFi0)
  have hub : ∀ n' ≤ n, ∀ w' : List (Fin 2), w'.length ≤ imax →
      ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv w' (fun x ↦
          iteratedDerivWithin n' (fun s ↦ g s x / Nl) (Icc a b) t) z| ≤
        G n' t / Nl * lam ^ w'.length := by
    intro n' hn' w' hw' z _
    have hfun : (fun x ↦ iteratedDerivWithin n' (fun s ↦ g s x / Nl) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin n' (fun s ↦ Nl⁻¹ * g s x) (Icc a b) t := by cas
    rw [hfun, timeRows_parA_aux_cmul, abs_mul, abs_of_pos (inv_pos.2 hNl)]
    have hb := Analysis.abs_iterPartial_le_of_cnorm_le (by have := hG0 n' hn'; positivity)
      ((hEt n' (hn'.trans hn)).bound w'.length hw') w' le_rfl z
    calc Nl⁻¹ * |iteratedPartialDeriv w' (fun x ↦
          iteratedDerivWithin n' (fun s ↦ g s x) (Icc a b) t) z|
        ≤ Nl⁻¹ * (G n' t * lam ^ w'.length) := mul_le_mul_of_nonneg_left hb (inv_pos.2 hNl).le
      _ = G n' t / Nl * lam ^ w'.length := by ring
  set W : ℕ → ℝ := fun c ↦ 9 * (KF0 + KF1) * Bc ^ (eF0 + eF1) * ℓ' ^ 2 * (μ ^ 2 * Θ) ^ c with hW
  have hW0 : ∀ c ≤ n, 0 ≤ W c := fun c _ ↦ by rw [hW]; positivity
  have hvb : ∀ c ≤ n, ∀ v' : List (Fin 2), v'.length ≤ imax →
      ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv v' (fun x ↦ iteratedDerivWithin c
          (fun s ↦ sg * (q s x * pd i (X s) x - q s 0 * pd i (X s) 0)) (Icc a b) t) z| ≤
            W c * lam ^ v'.length := by
    intro c hc v' hv' z hz
    have hfun :
        (fun x ↦ iteratedDerivWithin c (fun s ↦
          sg * (q s x * pd i (X s) x - q s 0 * pd i (X s) 0)) (Icc a b) t) =
        fun x ↦
          sg * ((fun x' ↦ iteratedDerivWithin c (fun s ↦ q s x' * pd i (X s) x') (Icc a b) t) x -
          (fun x' ↦ iteratedDerivWithin c (fun s ↦ q s x' * pd i (X s) x') (Icc a b) t) 0) := by
      funext x
      rw [iteratedDerivWithin_const_mul_field]
      congr 1
      have h1 : ContDiffWithinAt ℝ (c : ℕ) (fun s ↦ q s x * pd i (X s) x) (Icc a b) t :=
        ((timeRows_mul_fun_aux_tslice hab _ hFi x) t ht).of_le (by exact_mod_cast le_top)
      have h2 : ContDiffWithinAt ℝ (c : ℕ) (fun s ↦ q s 0 * pd i (X s) 0) (Icc a b) t :=
        ((timeRows_mul_fun_aux_tslice hab _ hFi0 x) t ht).of_le (by exact_mod_cast le_top)
      have := iteratedDerivWithin_sub ht hU h1 h2
      exact this
    rw [hfun]
    have hsm := timeRows_mul_fun_aux_xsmooth hab _ hFi c t ht
    have hev := timeRows_frozen_aux_Feven X M γ CX ℓ' hX q hqV i c t ht
    rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · subst hc0
      have hrows : ∀ w₁ : List (Fin 2), w₁.length ≤ imax + 2 →
          ∀ y₁ ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
          |iteratedPartialDeriv w₁ (fun x ↦
              iteratedDerivWithin 0 (fun s ↦ q s x * pd i (X s) x) (Icc a b) t) y₁| ≤
            (KF0 * Bc ^ eF0) * (1 : ℝ) ^ w₁.length := by
        intro w₁ hw₁ y₁ hy₁
        have := rows0 0 le_rfl t ht w₁ hw₁ y₁ hy₁
        simpa [hBc] using this
      have key := timeRows_frozen_aux_Trows hsm hℓ (by positivity) le_rfl hlam1 hlamℓ (imax + 2)
          (by omega) hev hrows sg hsg
        v' (by omega) z hz
      refine key.trans ?_
      rw [hW]
      simp only [pow_zero, mul_one, one_pow]
      have h1 : KF0 * Bc ^ eF0 ≤ (KF0 + KF1) * Bc ^ (eF0 + eF1) :=
        mul_le_mul (by linarith) (pow_le_pow_right₀ hBc1 (by omega)) (by positivity) (by positivity)
      have h2 : 0 ≤ ℓ' ^ 2 * lam ^ v'.length := by positivity
      nlinarith
    · have hrows : ∀ w₁ : List (Fin 2), w₁.length ≤ imax + 2 →
          ∀ y₁ ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
          |iteratedPartialDeriv w₁ (fun x ↦
              iteratedDerivWithin c (fun s ↦ q s x * pd i (X s) x) (Icc a b) t) y₁| ≤
            (KF1 * Bc ^ eF1 * Θ ^ c) * μ ^ w₁.length := by
        intro w₁ hw₁ y₁ hy₁
        have h := rows1 c (hc.trans hn) t ht w₁ hw₁ y₁ hy₁
        calc _ ≤ KF1 * (2 * γ + CX + Ξ₀) ^ eF1 * μ ^ w₁.length * Θ ^ c := h
          _ = (KF1 * Bc ^ eF1 * Θ ^ c) * μ ^ w₁.length := by rw [hBc]; ring
      have key := timeRows_frozen_aux_Trows hsm hℓ (by positivity) hμ hμlam hlamℓ (imax + 2)
          (by omega) hev hrows sg hsg
        v' (by omega) z hz
      refine key.trans ?_
      rw [hW]
      have h1 : KF1 * Bc ^ eF1 ≤ (KF0 + KF1) * Bc ^ (eF0 + eF1) :=
        mul_le_mul (by linarith) (pow_le_pow_right₀ hBc1 (by omega)) (by positivity) (by positivity)
      have h3 : Θ ^ c * μ ^ 2 ≤ (μ ^ 2 * Θ) ^ c := by
        rw [mul_pow, mul_comm]
        have : μ ^ 2 ≤ (μ ^ 2) ^ c := le_self_pow₀ (one_le_pow₀ hμ) (by omega)
        exact mul_le_mul_of_nonneg_right this (by positivity)
      calc 9 * (KF1 * Bc ^ eF1 * Θ ^ c) * ℓ' ^ 2 * μ ^ 2 * lam ^ v'.length
          = 9 * (KF1 * Bc ^ eF1) * (Θ ^ c * μ ^ 2) * (ℓ' ^ 2 * lam ^ v'.length) := by ring
        _ ≤ 9 * ((KF0 + KF1) * Bc ^ (eF0 + eF1)) * (μ ^ 2 * Θ) ^ c *
            (ℓ' ^ 2 * lam ^ v'.length) := by
            gcongr
        _ = 9 * (KF0 + KF1) * Bc ^ (eF0 + eF1) * ℓ' ^ 2 * (μ ^ 2 * Θ) ^ c * lam ^
            v'.length := by ring
  by_cases hy : y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ')
  · have key := timeRows_quad_pres_aux_leib2 hab Metric.isOpen_ball (fun s x ↦ g s x / Nl)
      (fun s x ↦ sg * (q s x * pd i (X s) x - q s 0 * pd i (X s) 0)) hu hv n imax
      (fun c ↦ G c t / Nl) W lam t ht hub hvb w hw y hy
    refine key.trans ?_
    have hsum : ∑ c ∈ Finset.range (n + 1), (n.choose c : ℝ) * (G c t / Nl) * W (n - c) ≤
        9 * (KF0 + KF1) * Bc ^ (eF0 + eF1) * ℓ' ^ 2 / Nl *
          (2 ^ n * phaseConv G (μ ^ 2 * Θ) n t) := by
      have hps := timeRows_frozen_aux_pcsum G (μ ^ 2 * Θ) n t hG0 (by positivity)
      have heq : ∑ c ∈ Finset.range (n + 1), (n.choose c : ℝ) * (G c t / Nl) * W (n - c) =
          9 * (KF0 + KF1) * Bc ^ (eF0 + eF1) * ℓ' ^ 2 / Nl *
            ∑ c ∈ Finset.range (n + 1), (n.choose c : ℝ) * G c t * (μ ^ 2 * Θ) ^ (n - c) := by
        simp only [hW, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hps (by positivity)
    have h2w : (2 : ℝ) ^ w.length ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hw
    have h2n : (2 : ℝ) ^ n ≤ 2 ^ jm := pow_le_pow_right₀ (by norm_num) hn
    have hpc0 : 0 ≤ phaseConv G (μ ^ 2 * Θ) n t :=
      Finset.sum_nonneg fun c hc ↦
        mul_nonneg (hG0 c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))) (by positivity)
    have hS0 : 0 ≤ ∑ c ∈ Finset.range (n + 1), (n.choose c : ℝ) * (G c t / Nl) * W (n - c) :=
      Finset.sum_nonneg fun c hc ↦ by
        have := hG0 c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))
        have := hW0 (n - c) (Nat.sub_le n c)
        positivity
    have hmid : ∑ c ∈ Finset.range (n + 1), (n.choose c : ℝ) * (G c t / Nl) * W (n - c) ≤
        9 * (KF0 + KF1) * Bc ^ (eF0 + eF1) * ℓ' ^ 2 / Nl * (2 ^ jm * phaseConv G (μ ^ 2 * Θ) n t) :=
      hsum.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2n hpc0) (by positivity))
    calc 2 ^ w.length * (∑ c ∈ Finset.range (n + 1), (n.choose c : ℝ) * (G c t / Nl) * W (n - c)) *
          lam ^ w.length
        ≤ 2 ^ imax * (9 * (KF0 + KF1) * Bc ^ (eF0 + eF1) * ℓ' ^ 2 / Nl *
          (2 ^ jm * phaseConv G (μ ^ 2 * Θ) n t)) *
            lam ^ w.length :=
          mul_le_mul (mul_le_mul h2w hmid hS0 (by positivity)) le_rfl (by positivity)
            (by positivity)
      _ = 9 * (KF0 + KF1) * 2 ^ imax * 2 ^ jm * Bc ^ (eF0 + eF1) *
            (phaseConv G (μ ^ 2 * Θ) n t / Nl * ℓ' ^ 2 * lam ^ w.length) := by ring
  · have hz : ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' →
        g s x / Nl * (sg * (q s x * pd i (X s) x - q s 0 * pd i (X s) 0)) = 0 := by
      intro s hs x hx
      have hsupp := ((hgE 0 (Nat.zero_le _) s hs).supp)
      have hx' : x ∉ tsupport (fun x ↦ iteratedDerivWithin 0 (fun s' ↦ g s' x) (Icc a b) s) :=
        fun h ↦ hx (hsupp h)
      have h0 := image_eq_zero_of_notMem_tsupport hx'
      simp only [iteratedDerivWithin_zero] at h0
      rw [h0]; ring
    rw [timeRows_parA_aux_offV _ ℓ' hℓ hz n t ht w y hy, abs_zero]
    have hpc0 : 0 ≤ phaseConv G (μ ^ 2 * Θ) n t :=
      Finset.sum_nonneg fun c hc ↦
        mul_nonneg (hG0 c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))) (by positivity)
    positivity

/-- Time rows of the remainder term of the frozen corrector. -/
theorem PhaseRows0.frozen_Rrows {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ)
    (γ CX ℓ' Ξ₀ μ Θ : ℝ) (jm : ℕ)
    (hX : PhaseRows0 X a b γ CX ℓ') (hXr : PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ)
    (A : ℕ → ℝ → R2 → ℝ) (hAS : ∀ k, EnvSmooth (Icc a b) (A k))
    (hAz : ∀ k, ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' → A k s x = 0)
    (G : ℕ → ℝ → ℝ) (Nl lam Cst ρ : ℝ) (hNl : 0 < Nl) (hCst : 0 ≤ Cst) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hlam : 1 ≤ lam) (hμlam : μ ≤ lam) (jx K n : ℕ) (hn : n ≤ jm) (t : ℝ) (ht : t ∈ Icc a b)
    (hG : ∀ c ≤ n, 0 ≤ G c t)
    (hAk : ∀ k, 1 ≤ k → k ≤ K → ∀ c ≤ n, ∀ j' ≤ jx,
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j' (fun x ↦
        iteratedDerivWithin c (fun s ↦ A k s x) (Icc a b) t) ≤
        ENNReal.ofReal (Cst * phaseConv G (μ * Θ) c t * ρ ^ k * lam ^ j'))
    (sg : ℝ) (hsg : |sg| = 1) (i : Fin 2) :
    ∀ w : List (Fin 2), w.length ≤ jx → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
          (fun s ↦ (-(Nl * ∑ k ∈ Finset.Ico 1 (K + 1), A k s x)) * (sg * pd i (X s) x))
            (Icc a b) t) y| ≤
        2 ^ jx * (((n : ℝ) + 1) * 2 ^ n) * (Nl * (K * (Cst * ρ))) * (2 * γ + CX + Ξ₀) *
          phaseConv G (μ * Θ) n t * lam ^ w.length := by
  have hXs := hXr.1
  have hΞ := hXr.2.1
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  have hγ := hX.one_le_γ
  have hCX := hX.CX_pos
  have hℓ := hX.ℓ'_pos
  have hBc0 : 0 ≤ 2 * γ + CX + Ξ₀ := by linarith
  have hlam0 : 0 ≤ lam := by linarith
  have hμ0 : 0 ≤ μ := by linarith
  have hVS : Metric.ball (0 : R2) (3 / 2 * ℓ') ⊆ Metric.ball 0 (2 * ℓ') :=
    Metric.ball_subset_ball (by linarith)
  have hpc0 : ∀ c ≤ n, 0 ≤ phaseConv G (μ * Θ) c t := fun c hc ↦
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hG j ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hc)) (by positivity)
  have hSumS : EnvSmooth (Icc a b) (fun s x ↦ ∑ k ∈ Finset.Ico 1 (K + 1), A k s x) := by
    unfold EnvSmooth
    have := ContDiffOn.sum (s := Finset.Ico 1 (K + 1)) (t := Icc a b ×ˢ (univ : Set R2))
      (f := fun k (z : ℝ × R2) ↦ A k z.1 z.2) (fun k _ ↦ hAS k)
    simpa using this
  have hu : EnvSmooth (Icc a b) (fun s x ↦ -(Nl * ∑ k ∈ Finset.Ico 1 (K + 1), A k s x)) :=
    (contDiffOn_const.mul hSumS).neg
  have hPi : EnvSmooth (Icc a b) (fun s x ↦ pd i (X s) x) := timeRows_recip_aux_pd X hXs i
  have hv : EnvSmooth (Icc a b) (fun s x ↦ sg * pd i (X s) x) := contDiffOn_const.mul hPi
  have hrowA : ∀ c ≤ n, ∀ w' : List (Fin 2), w'.length ≤ jx →
      ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv w' (fun x ↦
          iteratedDerivWithin c (fun s ↦ ∑ k ∈ Finset.Ico 1 (K + 1), A k s x) (Icc a b) t) z| ≤
        K * (Cst * ρ) * phaseConv G (μ * Θ) c t * lam ^ w'.length := by
    intro c hc w' hw' z hz
    have hfun :
        (fun x ↦ iteratedDerivWithin c (fun s ↦ ∑ k ∈ Finset.Ico 1 (K + 1), A k s x) (Icc a b) t) =
        fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1),
          (1 : ℝ) * iteratedDerivWithin c (fun s ↦ A k s x) (Icc a b) t := by
      funext x
      rw [timeRows_frozen_aux_dsum hab (Finset.Ico 1 (K + 1)) A (fun k _ ↦ hAS k) c t ht x]
      simp
    rw [hfun, timeRows_recip_aux_sum (Finset.Ico 1 (K + 1)) (fun _ ↦ (1 : ℝ)) _
      (fun k _ ↦ timeRows_mul_fun_aux_xsmooth hab _ (hAS k) c t ht) w' z]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ Finset.Ico 1 (K + 1), |(1 : ℝ) * iteratedPartialDeriv w'
        (fun x ↦ iteratedDerivWithin c (fun s ↦ A k s x) (Icc a b) t) z| ≤
          Cst * ρ * phaseConv G (μ * Θ) c t * lam ^ w'.length := by
      intro k hk
      obtain ⟨hk1, hkK⟩ := Finset.mem_Ico.1 hk
      rw [one_mul]
      have hnn : 0 ≤ Cst * phaseConv G (μ * Θ) c t * ρ ^ k * lam ^ w'.length := by
        have := hpc0 c hc; positivity
      have hb := Evolution.abs_iterPartial_le_of_cnormOn hnn
          (hAk k hk1 (by omega) c hc w'.length hw') w'
          le_rfl z (hVS hz)
      refine hb.trans ?_
      have hρk : ρ ^ k ≤ ρ := by
        calc ρ ^ k = ρ * ρ ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
          _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0 hρ1) hρ0
          _ = ρ := mul_one ρ
      have h0 : 0 ≤ Cst * phaseConv G (μ * Θ) c t * lam ^ w'.length := by
        have := hpc0 c hc; positivity
      calc Cst * phaseConv G (μ * Θ) c t * ρ ^ k * lam ^ w'.length
          = ρ ^ k * (Cst * phaseConv G (μ * Θ) c t * lam ^ w'.length) := by ring
        _ ≤ ρ * (Cst * phaseConv G (μ * Θ) c t * lam ^ w'.length) :=
          mul_le_mul_of_nonneg_right hρk h0
        _ = Cst * ρ * phaseConv G (μ * Θ) c t * lam ^ w'.length := by ring
    calc ∑ k ∈ Finset.Ico 1 (K + 1), |(1 : ℝ) * iteratedPartialDeriv w'
          (fun x ↦ iteratedDerivWithin c (fun s ↦ A k s x) (Icc a b) t) z|
        ≤ ∑ _ ∈ Finset.Ico 1 (K + 1), Cst * ρ * phaseConv G (μ * Θ) c t * lam ^ w'.length :=
          Finset.sum_le_sum hterm
      _ = K * (Cst * ρ) * phaseConv G (μ * Θ) c t * lam ^ w'.length := by cas
  have hub : ∀ c ≤ n, ∀ w' : List (Fin 2), w'.length ≤ jx → ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv w' (fun x ↦ iteratedDerivWithin c
          (fun s ↦ -(Nl * ∑ k ∈ Finset.Ico 1 (K + 1), A k s x)) (Icc a b) t) z| ≤
        (Nl * (K * (Cst * ρ)) * phaseConv G (μ * Θ) c t) * lam ^ w'.length := by
    intro c hc w' hw' z hz
    have hfun :
        (fun x ↦ iteratedDerivWithin c (fun s ↦
          -(Nl * ∑ k ∈ Finset.Ico 1 (K + 1), A k s x)) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin c (fun s ↦ (-Nl) * ∑ k ∈ Finset.Ico 1 (K + 1), A k s x)
          (Icc a b) t := by
      norm_num
    rw [hfun, timeRows_parA_aux_cmul, abs_mul, abs_neg, abs_of_pos hNl]
    calc Nl * |iteratedPartialDeriv w' (fun x ↦
          iteratedDerivWithin c (fun s ↦ ∑ k ∈ Finset.Ico 1 (K + 1), A k s x) (Icc a b) t) z|
        ≤ Nl * (K * (Cst * ρ) * phaseConv G (μ * Θ) c t * lam ^ w'.length) :=
          mul_le_mul_of_nonneg_left (hrowA c hc w' hw' z hz) hNl.le
      _ = _ := by ring
  have hProws := PhaseRows0.frozen_rowsP hab X γ CX ℓ' Ξ₀ μ Θ jm hX hXr i
  have hvb : ∀ c ≤ n, ∀ w' : List (Fin 2), w'.length ≤ jx → ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv w' (fun x ↦
          iteratedDerivWithin c (fun s ↦ sg * pd i (X s) x) (Icc a b) t) z| ≤
        ((2 * γ + CX + Ξ₀) * (μ * Θ) ^ c) * lam ^ w'.length := by
    intro c hc w' _ z hz
    rw [timeRows_parA_aux_cmul, abs_mul, hsg, one_mul]
    have hb := hProws c (hc.trans hn) t ht w' z (hVS hz)
    refine hb.trans ?_
    have h1 : μ ^ w'.length ≤ lam ^ w'.length := pow_le_pow_left₀ hμ0 hμlam _
    have h2 : Θ ^ c ≤ (μ * Θ) ^ c := pow_le_pow_left₀ (by linarith) (by nlinarith) _
    calc (2 * γ + CX + Ξ₀) * μ ^ w'.length * Θ ^ c ≤
          (2 * γ + CX + Ξ₀) * lam ^ w'.length * (μ * Θ) ^ c := by gcongr
      _ = _ := by ring
  intro w hw y
  by_cases hy : y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ')
  · have key := timeRows_quad_pres_aux_leib2 hab Metric.isOpen_ball
      (fun s x ↦ -(Nl * ∑ k ∈ Finset.Ico 1 (K + 1), A k s x))
        (fun s x ↦ sg * pd i (X s) x) hu hv n jx
      (fun c ↦ Nl * (K * (Cst * ρ)) * phaseConv G (μ * Θ) c t) (fun c ↦
        (2 * γ + CX + Ξ₀) * (μ * Θ) ^ c) lam
      t ht hub hvb w hw y hy
    refine key.trans ?_
    have hconv := timeRows_parA_aux_convGeo n (fun c ↦
        Nl * (K * (Cst * ρ)) * phaseConv G (μ * Θ) c t)
      (fun c ↦ (2 * γ + CX + Ξ₀) * (μ * Θ) ^ c) G (Nl * (K * (Cst * ρ)))
        (2 * γ + CX + Ξ₀) (μ * Θ) t hG
      (by positivity) hBc0 (by positivity) (fun c _ ↦ le_rfl) (fun c _ ↦ le_rfl)
      (fun c hc ↦ by have := hpc0 c hc; positivity) (fun c _ ↦ by positivity)
    have h2w : (2 : ℝ) ^ w.length ≤ 2 ^ jx := pow_le_pow_right₀ (by norm_num) hw
    have hS0 : 0 ≤ ∑ c ∈ Finset.range (n + 1),
        (n.choose c : ℝ) * (Nl * (K * (Cst * ρ)) * phaseConv G (μ * Θ) c t) *
        ((2 * γ + CX + Ξ₀) * (μ * Θ) ^ (n - c)) :=
      Finset.sum_nonneg fun c hc ↦ by
        have := hpc0 c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)); positivity
    calc 2 ^ w.length * (∑ c ∈ Finset.range (n + 1),
        (n.choose c : ℝ) * (Nl * (K * (Cst * ρ)) * phaseConv G (μ * Θ) c t) *
          ((2 * γ + CX + Ξ₀) * (μ * Θ) ^ (n - c))) * lam ^ w.length
        ≤ 2 ^ jx * (((n : ℝ) + 1) * 2 ^ n * (Nl * (K * (Cst * ρ))) * (2 * γ + CX + Ξ₀) *
          phaseConv G (μ * Θ) n t) *
          lam ^ w.length := by gcongr
      _ = _ := by ring
  · have hz : ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' →
        (-(Nl * ∑ k ∈ Finset.Ico 1 (K + 1), A k s x)) * (sg * pd i (X s) x) = 0 := by
      intro s hs x hx
      rw [Finset.sum_eq_zero (fun k _ ↦ hAz k s hs x hx)]; ring
    rw [timeRows_parA_aux_offV _ ℓ' hℓ hz n t ht w y hy, abs_zero]
    have := hpc0 n le_rfl
    positivity

/-- Splits the components of `wS` and `vC` at one time. Each component of `wS` is the frozen
difference `g/(N l) · ±(q ∂X - q(0) ∂X(0))` of the leading amplitude, plus the higher amplitudes
`-N l ∑_(1 ≤ k ≤ K) Re parA k` times `±∂X`, plus the component of `vPerpS`. The components of `vC`
have no frozen difference, only the imaginary parts of the higher amplitudes times `±∂X` and
`vPerpC`. -/
theorem timeRows_frozen_aux_ident (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (qt : R2 → ℝ)
    (hqV : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (gradSq X y)⁻¹) :
    (∀ y, wS N l X g K y 0 = g y / (N * l) * ((-1) * (qt y * pd 1 X y - qt 0 * pd 1 X 0)) +
      ((-(N * l * ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l X) g k y).re)) * ((-1) * pd 1 X y) +
        vPerpS N l X g K y 0)) ∧
    (∀ y, wS N l X g K y 1 = g y / (N * l) * (1 * (qt y * pd 0 X y - qt 0 * pd 0 X 0)) +
      ((-(N * l * ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l X) g k y).re)) * (1 * pd 0 X y) +
        vPerpS N l X g K y 1)) ∧
    (∀ y, vC N l X g K y 0 =
      (-(N * l * ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l X) g k y).im)) * ((-1) * pd 1 X y) +
        vPerpC N l X g K y 0) ∧
    (∀ y, vC N l X g K y 1 =
      (-(N * l * ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l X) g k y).im)) * (1 * pd 0 X y) +
        vPerpC N l X g K y 1) := by
  have hℓ := h.ℓ'_pos
  obtain ⟨hI1, hI0, hF0, hF1⟩ :=
    parA_zero_uFr_identities X M γ CX ℓ' h N hN l hl g hsupp qt hqV
  obtain ⟨-, -, -, -, hAKre_sum, hAKim_sum⟩ :=
    contDiff_parAK_re_im X M γ CX ℓ' h N hN l hl g hg hsupp K
  have hsplit_re : ∀ y, (parAK N (phiL l X) g K y).re =
      (parA N (phiL l X) g 0 y).re + ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l X) g k y).re := by
    intro y
    have := congrFun hAKre_sum y
    rw [this, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos K)]
  have hsplit_im : ∀ y, (parAK N (phiL l X) g K y).im =
      ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l X) g k y).im := by
    intro y
    have := congrFun hAKim_sum y
    rw [this, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos K), hI0 y, zero_add]
  have h0V : (0 : R2) ∈ Metric.ball (0 : R2) (3 / 2 * ℓ') := Metric.mem_ball_self (by linarith)
  have hq0 : (gradSq X 0)⁻¹ = qt 0 := (hqV 0 h0V).symm
  have hpd : ∀ (i : Fin 2) (f : R2 → ℝ) (x : R2), pd i f x = iteratedPartialDeriv [i] f x :=
    fun _ _ _ ↦ rfl
  have hpg0 : ∀ y, (perpGrad X y) 0 = (-1) * iteratedPartialDeriv [1] X y := by
    intro y; unfold perpGrad; simp [e, hpd]
  have hpg1 : ∀ y, (perpGrad X y) 1 = 1 * iteratedPartialDeriv [0] X y := by
    intro y; unfold perpGrad; simp [e, hpd]
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · unfold wS vS vParS
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpg0, hsplit_re y, hF0 y, hq0]
    simp only [hpd]
    linear_combination hI1 y ((-1) * iteratedPartialDeriv [1] X y)
  · unfold wS vS vParS
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpg1, hsplit_re y, hF1 y, hq0]
    simp only [hpd]
    linear_combination hI1 y (1 * iteratedPartialDeriv [0] X y)
  · unfold vC vParC
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpg0, hsplit_im y]
    simp only [hpd]
  · unfold vC vParC
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpg1, hsplit_im y]
    simp only [hpd]

/-- Bounds a family `W = R + Q` of two jointly smooth families: `W` is smooth in time at every
point, and if every space derivative of order at most `j` of the `n`-th time derivative of `R` is at
most `aR` and that of `Q` has `C^j` norm at most `aQ`, the `n`-th time derivative of `W` has `C^j`
norm at most `aR + aQ`. -/
theorem timeRows_frozen_aux_comp2 {a b : ℝ} (hab : a < b) (Wf Rf Qf : ℝ → R2 → ℝ)
    (hR : EnvSmooth (Icc a b) Rf) (hQ : EnvSmooth (Icc a b) Qf)
    (hid : ∀ s ∈ Icc a b, ∀ y : R2, Wf s y = Rf s y + Qf s y) (n j : ℕ) (t : ℝ) (ht : t ∈ Icc a b)
    {aR aQ : ℝ} (haR : 0 ≤ aR) (haQ : 0 ≤ aQ)
    (hRb : ∀ w : List (Fin 2), w.length ≤ j → ∀ y,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ Rf s x) (Icc a b) t) y| ≤ aR)
    (hQb : Analysis.cnorm j (fun x ↦ iteratedDerivWithin n (fun s ↦ Qf s x) (Icc a b) t) ≤
          ENNReal.ofReal aQ) :
    (∀ y : R2, ContDiffOn ℝ ∞ (fun s ↦ Wf s y) (Icc a b)) ∧
    Analysis.cnorm j (fun x ↦ iteratedDerivWithin n (fun s ↦ Wf s x) (Icc a b) t) ≤
          ENNReal.ofReal (aR + aQ) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hsumS : EnvSmooth (Icc a b) (fun s y ↦ Rf s y + Qf s y) := hR.add hQ
  have hslice : ∀ y : R2, ContDiffOn ℝ ∞ (fun s ↦ Wf s y) (Icc a b) := fun y ↦
    (timeRows_mul_fun_aux_tslice hab _ hsumS y).congr fun s hs ↦ hid s hs y
  refine ⟨hslice, ?_⟩
  have hfun : (fun x ↦ iteratedDerivWithin n (fun s ↦ Wf s x) (Icc a b) t) = fun x ↦
      iteratedDerivWithin n (fun s ↦ Rf s x) (Icc a b) t +
        iteratedDerivWithin n (fun s ↦ Qf s x) (Icc a b) t := by
    funext x
    have h2 : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ Rf s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab _ hR x) t ht).of_le (by exact_mod_cast le_top)
    have h3 : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ Qf s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab _ hQ x) t ht).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_congr (f := fun s ↦ Wf s x)
        (g := fun s ↦ Rf s x + Qf s x) (fun s hs ↦ hid s hs x) ht]
    rw [iteratedDerivWithin_fun_add ht hU h2 h3]
  rw [hfun]
  exact cnorm_add_le_ofReal (timeRows_mul_fun_aux_xsmooth hab _ hR n t ht)
    (timeRows_mul_fun_aux_xsmooth hab _ hQ n t ht) haR haQ (Analysis.cnorm_le_of_forall_le hRb) hQb

/-- The three term version of `timeRows_frozen_aux_comp2`, for `W = M + (R + Q)` with pointwise
bounds `aM`, `aR` on the derivatives of `M` and `R` and a `C^j` bound `aQ` on `Q`. -/
theorem timeRows_frozen_aux_comp3 {a b : ℝ} (hab : a < b) (Wf Mf Rf Qf : ℝ → R2 → ℝ)
    (hM : EnvSmooth (Icc a b) Mf) (hR : EnvSmooth (Icc a b) Rf) (hQ : EnvSmooth (Icc a b) Qf)
    (hid : ∀ s ∈ Icc a b, ∀ y : R2, Wf s y = Mf s y + (Rf s y + Qf s y)) (n j : ℕ) (t : ℝ)
    (ht : t ∈ Icc a b)
    {aM aR aQ : ℝ} (haR : 0 ≤ aR) (haQ : 0 ≤ aQ)
    (hMb : ∀ w : List (Fin 2), w.length ≤ j → ∀ y,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ Mf s x) (Icc a b) t) y| ≤ aM)
    (hRb : ∀ w : List (Fin 2), w.length ≤ j → ∀ y,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ Rf s x) (Icc a b) t) y| ≤ aR)
    (hQb : Analysis.cnorm j (fun x ↦ iteratedDerivWithin n (fun s ↦ Qf s x) (Icc a b) t) ≤
          ENNReal.ofReal aQ) :
    (∀ y : R2, ContDiffOn ℝ ∞ (fun s ↦ Wf s y) (Icc a b)) ∧
    Analysis.cnorm j (fun x ↦ iteratedDerivWithin n (fun s ↦ Wf s x) (Icc a b) t) ≤
          ENNReal.ofReal (aM + aR + aQ) := by
  have haM : 0 ≤ aM := (abs_nonneg _).trans (hMb [] (Nat.zero_le _) 0)
  have hRQ := timeRows_frozen_aux_comp2 hab (fun s y ↦ Rf s y + Qf s y) Rf Qf hR hQ
      (fun _ _ _ ↦ rfl)
    n j t ht haR haQ hRb hQb
  have h := timeRows_frozen_aux_comp2 hab Wf Mf (fun s y ↦ Rf s y + Qf s y) hM
      (hR.add hQ) hid n j t ht
    haM (add_nonneg haR haQ) hMb hRQ.2
  exact ⟨h.1, h.2.trans_eq (by rw [add_assoc])⟩

/-- For a phase family with `PhaseHyp` and a jointly smooth envelope family supported in the ball of
radius `ℓ'`, the components of `vPerpS` and `vPerpC` and the real and imaginary parts of every
amplitude `parA k` are jointly smooth in time and space, and every `parA k` vanishes outside that
ball. -/
theorem timeRows_frozen_aux_Qfam {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (hX : ∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') (hXs : EnvSmooth (Icc a b) X)
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : ℝ → R2 → ℝ) (hgS : EnvSmooth (Icc a b) g)
    (hgsupp : ∀ t ∈ Icc a b, tsupport (g t) ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) :
    (∀ c : Fin 2, EnvSmooth (Icc a b) (fun s y ↦ vPerpS N l (X s) (g s) K y c)) ∧
    (∀ c : Fin 2, EnvSmooth (Icc a b) (fun s y ↦ vPerpC N l (X s) (g s) K y c)) ∧
    (∀ k, EnvSmooth (Icc a b) (fun s y ↦ (parA N (phiL l (X s)) (g s) k y).re)) ∧
    (∀ k, EnvSmooth (Icc a b) (fun s y ↦ (parA N (phiL l (X s)) (g s) k y).im)) ∧
    (∀ k, ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' →
      (parA N (phiL l (X s)) (g s) k x).re = 0 ∧ (parA N (phiL l (X s)) (g s) k x).im = 0) := by
  have hβ := fun k ↦ timeRows_parA_smooth hab X M γ CX ℓ' hX hXs N hN l hl g hgS hgsupp k
  have hgsl : ∀ s ∈ Icc a b, ContDiff ℝ ∞ (g s) :=
    fun s hs ↦ timeRows_recip_aux_slice hab g hgS s hs
  have hRe : EnvSmooth (Icc a b) (fun s y ↦ ∑ k ∈ Finset.range (K + 1),
      (parA N (phiL l (X s)) (g s) k y).re) := by
    unfold EnvSmooth
    have := ContDiffOn.sum (s := Finset.range (K + 1)) (t := Icc a b ×ˢ (univ : Set R2))
      (f := fun k (z : ℝ × R2) ↦ (parA N (phiL l (X z.1)) (g z.1) k z.2).re) (fun k _ ↦ (hβ k).1)
    simpa using this
  have hIm : EnvSmooth (Icc a b) (fun s y ↦ ∑ k ∈ Finset.range (K + 1),
      (parA N (phiL l (X s)) (g s) k y).im) := by
    unfold EnvSmooth
    have := ContDiffOn.sum (s := Finset.range (K + 1)) (t := Icc a b ×ˢ (univ : Set R2))
      (f := fun k (z : ℝ × R2) ↦ (parA N (phiL l (X z.1)) (g z.1) k z.2).im) (fun k _ ↦ (hβ k).2.1)
    simpa using this
  have hpd : ∀ (i : Fin 2) (f : R2 → ℝ) (x : R2), pd i f x = iteratedPartialDeriv [i] f x :=
    fun _ _ _ ↦ rfl
  have hsum : ∀ s ∈ Icc a b,
      ((fun y ↦ (parAK N (phiL l (X s)) (g s) K y).re) =
        fun y ↦ ∑ k ∈ Finset.range (K + 1), (parA N (phiL l (X s)) (g s) k y).re) ∧
      ((fun y ↦ (parAK N (phiL l (X s)) (g s) K y).im) =
        fun y ↦ ∑ k ∈ Finset.range (K + 1), (parA N (phiL l (X s)) (g s) k y).im) := by
    intro s hs
    obtain ⟨-, -, -, -, h1, h2⟩ :=
      contDiff_parAK_re_im (X s) M γ CX ℓ' (hX s hs) N hN l hl (g s) (hgsl s hs)
        (hgsupp s hs) K
    exact ⟨h1, h2⟩
  have eQS0 : ∀ s x, vPerpS N l (X s) (g s) K x 0 =
      (1 : ℝ) * iteratedPartialDeriv [1] (fun y ↦ (parAK N (phiL l (X s)) (g s) K y).im) x := by
    intro s x; unfold vPerpS perpGrad; simp [e, hpd]
  have eQS1 : ∀ s x, vPerpS N l (X s) (g s) K x 1 =
      (-1 : ℝ) * iteratedPartialDeriv [0] (fun y ↦ (parAK N (phiL l (X s)) (g s) K y).im) x := by
    intro s x; unfold vPerpS perpGrad; simp [e, hpd]
  have eQC0 : ∀ s x, vPerpC N l (X s) (g s) K x 0 =
      (-1 : ℝ) * iteratedPartialDeriv [1] (fun y ↦ (parAK N (phiL l (X s)) (g s) K y).re) x := by
    intro s x; unfold vPerpC perpGrad; simp [e, hpd]
  have eQC1 : ∀ s x, vPerpC N l (X s) (g s) K x 1 =
      (1 : ℝ) * iteratedPartialDeriv [0] (fun y ↦ (parAK N (phiL l (X s)) (g s) K y).re) x := by
    intro s x; unfold vPerpC perpGrad; simp [e, hpd]
  have hmk : ∀ (cst : ℝ) (d : Fin 2) (H : ℝ → R2 → ℝ), EnvSmooth (Icc a b) H →
      EnvSmooth (Icc a b) (fun s x ↦ cst * iteratedPartialDeriv [d] (H s) x) := fun cst d H hH ↦
    contDiffOn_const.mul (timeRows_recip_aux_pd H hH d)
  refine ⟨fun c ↦ ?_, fun c ↦ ?_, fun k ↦ (hβ k).1, fun k ↦ (hβ k).2.1, fun k s hs x hx ↦ ?_⟩
  · fin_cases c
    · refine (hmk 1 1 _ hIm).congr ?_
      rintro ⟨s, x⟩ ⟨hs, -⟩
      change vPerpS N l (X s) (g s) K x 0 = _
      rw [eQS0, (hsum s hs).2]
    · refine (hmk (-1) 0 _ hIm).congr ?_
      rintro ⟨s, x⟩ ⟨hs, -⟩
      change vPerpS N l (X s) (g s) K x 1 = _
      rw [eQS1, (hsum s hs).2]
  · fin_cases c
    · refine (hmk (-1) 1 _ hRe).congr ?_
      rintro ⟨s, x⟩ ⟨hs, -⟩
      change vPerpC N l (X s) (g s) K x 0 = _
      rw [eQC0, (hsum s hs).1]
    · refine (hmk 1 0 _ hRe).congr ?_
      rintro ⟨s, x⟩ ⟨hs, -⟩
      change vPerpC N l (X s) (g s) K x 1 = _
      rw [eQC1, (hsum s hs).1]
  · have h3 := ((hβ k).2.2 s hs).1
    have h4 := ((hβ k).2.2 s hs).2
    have hx' : x ∉ tsupport (g s) := fun h ↦ hx (hgsupp s hs h)
    exact ⟨image_eq_zero_of_notMem_tsupport (f := fun x ↦ (parA N (phiL l (X s)) (g s) k x).re)
        (fun h ↦ hx' (h3 h)),
      image_eq_zero_of_notMem_tsupport (f := fun x ↦ (parA N (phiL l (X s)) (g s) k x).im)
        (fun h ↦ hx' (h4 h))⟩

/-- The leading frozen difference `g / Nl · s (q ∂ᵢX - q(0) ∂ᵢX(0))` is jointly smooth when `X`, `q`
and `g` are. -/
theorem timeRows_frozen_aux_Mfam {a b : ℝ} (X : ℝ → R2 → ℝ) (hXs : EnvSmooth (Icc a b) X)
    (q : ℝ → R2 → ℝ)
    (hq : EnvSmooth (Icc a b) q) (g : ℝ → R2 → ℝ) (hgS : EnvSmooth (Icc a b) g)
    (Nl sg : ℝ) (i : Fin 2) :
    EnvSmooth (Icc a b) (fun s x ↦
      g s x / Nl * (sg * (q s x * pd i (X s) x - q s 0 * pd i (X s) 0))) := by
  have hPi : EnvSmooth (Icc a b) (fun s x ↦ pd i (X s) x) := timeRows_recip_aux_pd X hXs i
  have hFi : EnvSmooth (Icc a b) (fun s x ↦ q s x * pd i (X s) x) := hq.mul hPi
  have hFi0 : EnvSmooth (Icc a b) (fun s (_ : R2) ↦ q s 0 * pd i (X s) 0) := by
    have hmap : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, (0 : R2)) : ℝ × R2)) (Icc a b ×ˢ univ) :=
      (contDiffOn_fst.prodMk contDiffOn_const)
    have hmaps : MapsTo (fun z : ℝ × R2 ↦ ((z.1, (0 : R2)) : ℝ × R2)) (Icc a b ×ˢ univ)
        (Icc a b ×ˢ univ) :=
      fun z hz ↦ ⟨hz.1, mem_univ _⟩
    exact hFi.comp hmap hmaps
  exact (hgS.div_const Nl).mul (contDiffOn_const.mul (hFi.sub hFi0))

/-- The higher amplitude term `-(Nl ∑_(1 ≤ k ≤ K) A k) · s ∂ᵢX` is jointly smooth when `X` and every
`A k` are. -/
theorem timeRows_frozen_aux_Rfam {a b : ℝ} (X : ℝ → R2 → ℝ) (hXs : EnvSmooth (Icc a b) X)
    (A : ℕ → ℝ → R2 → ℝ)
    (hAS : ∀ k, EnvSmooth (Icc a b) (A k)) (Nl sg : ℝ) (i : Fin 2) (K : ℕ) :
    EnvSmooth (Icc a b) (fun s x ↦
      (-(Nl * ∑ k ∈ Finset.Ico 1 (K + 1), A k s x)) * (sg * pd i (X s) x)) := by
  have hSumS : EnvSmooth (Icc a b) (fun s x ↦ ∑ k ∈ Finset.Ico 1 (K + 1), A k s x) := by
    unfold EnvSmooth
    have := ContDiffOn.sum (s := Finset.Ico 1 (K + 1)) (t := Icc a b ×ˢ (univ : Set R2))
      (f := fun k (z : ℝ × R2) ↦ A k z.1 z.2) (fun k _ ↦ hAS k)
    simpa using this
  exact (contDiffOn_const.mul hSumS).neg.mul (contDiffOn_const.mul (timeRows_recip_aux_pd X hXs i))

/-- Time rows of the frozen velocity comparison, the time version of `exists_cnormV_wS_vC_le`. For a
phase family `X` with `PhaseHyp` and phase time rows `Ξ₀, μ, Θ` on `[a, b]`, and an envelope family
`g` with time rows `G` and `μ ≤ λ`, the `n`-th time derivatives of `wS` and `vC` have `C^j` norm at
most `C (γ + CX + Ξ₀) ^ e phaseConv G (μ² Θ) n t / (N l) · (ℓ'² + λ / (N l)) λ ^ j`, for `n ≤ jm`
and `j + 2K + 2 ≤ imax`.

The constants `C` and `e` depend only on `jm` and `imax`. The proof splits `wS` and `vC` with
`timeRows_frozen_aux_ident` and bounds the three parts by `timeRows_frozen_aux_Mrows`,
`PhaseRows0.frozen_Rrows` and `timeRows_structure`. -/
theorem timeRows_frozen : ∀ jm imax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam →
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ j K : ℕ, j + 2 * K + 2 ≤ imax →
        cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ wS N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀) ^ e *
            (phaseConv G (μ ^ 2 * Θ) n t / (N * l) * (ℓ' ^ 2 + lam / (N * l)) * lam ^ j)) ∧
        cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ vC N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀) ^ e *
            (phaseConv G (μ ^ 2 * Θ) n t / (N * l) * (ℓ' ^ 2 + lam / (N * l)) * lam ^ j)) := by
  intro jm imax
  obtain ⟨KM, hKM, eM, hMr⟩ := timeRows_frozen_aux_Mrows jm imax
  obtain ⟨C₁, hC₁, e₁, hak⟩ := timeRows_parA jm imax
  obtain ⟨C₂, hC₂, e₂, hsb⟩ := timeRows_structure jm imax
  refine ⟨KM * 2 ^ eM + 2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁ +
      C₂, by positivity,
    eM + (e₁ + 1) + e₂, ?_⟩
  intro a b hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam n hn t ht j K hjK
  have hXs := hXr.1
  have hΞ := hXr.2.1
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hγ := (hX t ht).one_le_γ
  have hCX := (hX t ht).CX_pos
  have hℓ := (hX t ht).ℓ'_pos
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : 0 < N * l := by nlinarith
  set Bx : ℝ := γ + CX + Ξ₀ with hBx
  have hBx1 : 1 ≤ Bx := by rw [hBx]; linarith
  have hBc : 2 * γ + CX + Ξ₀ ≤ 2 * Bx := by rw [hBx]; linarith
  have hBc0 : 0 ≤ 2 * γ + CX + Ξ₀ := by linarith
  have hgS := hg.1
  have hg0 : ∀ s ∈ Icc a b, (fun x ↦ iteratedDerivWithin 0 (fun s' ↦ g s' x) (Icc a b) s) = g s :=
    fun s _ ↦ by funext x; simp [iteratedDerivWithin_zero]
  have hgsupp : ∀ s ∈ Icc a b, tsupport (g s) ⊆ Metric.ball (0 : R2) ℓ' := fun s hs ↦ by
    have := (hg.2 0 (Nat.zero_le _) s hs).supp; rwa [hg0 s hs] at this
  have hgsl : ∀ s ∈ Icc a b, ContDiff ℝ ∞ (g s) :=
    fun s hs ↦ timeRows_recip_aux_slice hab g hgS s hs
  have hE0 := hg.2 0 (Nat.zero_le _) t ht
  have hlam1 := hE0.one_le_lam
  have hlamNl := hE0.lam_le
  have hlam0 : 0 ≤ lam := by linarith
  have hρ0 : 0 ≤ lam / (N * l) := div_nonneg hlam0 hNl.le
  have hρ1 : lam / (N * l) ≤ 1 := (div_le_one hNl).2 hlamNl
  have hG0 : ∀ i ≤ n, 0 ≤ G i t := fun i hi ↦ (hg.2 i (hi.trans hn) t ht).G0_nonneg
  have hK : (K : ℝ) ≤ (imax : ℝ) + 1 := by exact_mod_cast (by omega : K ≤ imax + 1)
  have hn1 : (n : ℝ) + 1 ≤ (jm : ℝ) + 1 := by exact_mod_cast (by omega : n + 1 ≤ jm + 1)
  have h2n : (2 : ℝ) ^ n ≤ 2 ^ jm := pow_le_pow_right₀ (by norm_num) hn
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨q, hq, hqV, -, -⟩ := PhaseRows0.qfam X γ CX ℓ' (PhaseRows0.of_phaseHyp hab.le hX) hXs
  obtain ⟨hQS, hQC, hAre, hAim, hAz⟩ :=
    timeRows_frozen_aux_Qfam hab X M γ CX ℓ' hX hXs N hN l hl g hgS hgsupp K
  have hpc1 : 0 ≤ phaseConv G (μ * Θ) n t :=
    Finset.sum_nonneg fun c hc ↦
      mul_nonneg (hG0 c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))) (by positivity)
  have hpc2 : 0 ≤ phaseConv G (μ ^ 2 * Θ) n t :=
    Finset.sum_nonneg fun c hc ↦
      mul_nonneg (hG0 c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))) (by positivity)
  have hpcm : phaseConv G (μ * Θ) n t ≤ phaseConv G (μ ^ 2 * Θ) n t :=
    timeRows_frozen_aux_pcmono G _ _ n t hG0 (by positivity)
      (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith))
  set Z : ℝ := phaseConv G (μ ^ 2 * Θ) n t / (N * l) * lam ^ j with hZ
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hMb : ∀ (sg : ℝ), |sg| = 1 → ∀ (i : Fin 2), ∀ w : List (Fin 2), w.length ≤ j → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
          (fun s ↦ g s x / (N * l) * (sg * (q s x * pd i (X s) x - q s 0 * pd i (X s) 0)))
            (Icc a b) t) y| ≤
        (KM * 2 ^ eM) * Bx ^ eM * Z * ℓ' ^ 2 := by
    intro sg hsg i w hw y
    have h := hMr hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr q hq hqV (N * l) hNl g G lam hg hμlam sg hsg i n hn
        t ht w (by omega) y
    refine h.trans ?_
    have h1 : (2 * γ + CX + Ξ₀) ^ eM ≤ 2 ^ eM * Bx ^ eM := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hBc0 hBc _
    have h2 : lam ^ w.length ≤ lam ^ j := pow_le_pow_right₀ hlam1 hw
    have h3 : phaseConv G (μ ^ 2 * Θ) n t / (N * l) * ℓ' ^ 2 * lam ^ w.length ≤
        phaseConv G (μ ^ 2 * Θ) n t / (N * l) * ℓ' ^ 2 * lam ^ j :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
    calc KM * (2 * γ + CX + Ξ₀) ^ eM * (phaseConv G (μ ^ 2 * Θ) n t / (N * l) *
        ℓ' ^ 2 * lam ^ w.length)
        ≤ KM * (2 ^ eM * Bx ^ eM) * (phaseConv G (μ ^ 2 * Θ) n t / (N * l) * ℓ' ^ 2 * lam ^ j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hKM) h3 (by positivity) (by positivity)
      _ = (KM * 2 ^ eM) * Bx ^ eM * Z * ℓ' ^ 2 := by rw [hZ]; ring
  have hRb : ∀ (A : ℕ → ℝ → R2 → ℝ), (∀ k, EnvSmooth (Icc a b) (A k)) →
      (∀ k, ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' → A k s x = 0) →
      (∀ k, 1 ≤ k → k ≤ K → ∀ c ≤ n, ∀ j' ≤ j,
        Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j' (fun x ↦
          iteratedDerivWithin c (fun s ↦ A k s x) (Icc a b) t) ≤
          ENNReal.ofReal (C₁ * Bx ^ e₁ / (N * l) ^ 2 * phaseConv G (μ * Θ) c t *
            (lam / (N * l)) ^ k * lam ^ j')) →
      ∀ (sg : ℝ), |sg| = 1 → ∀ (i : Fin 2), ∀ w : List (Fin 2), w.length ≤ j → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
          (fun s ↦ (-(N * l * ∑ k ∈ Finset.Ico 1 (K + 1), A k s x)) * (sg * pd i (X s) x))
            (Icc a b) t) y| ≤
        (2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁) * Bx ^ (e₁ + 1) * Z *
          (lam / (N * l)) := by
    intro A hAS hAz' hAk sg hsg i w hw y
    have h := PhaseRows0.frozen_Rrows hab X γ CX ℓ' Ξ₀ μ Θ jm (PhaseRows0.of_phaseHyp hab.le hX) hXr
        A hAS hAz' G (N * l) lam
      (C₁ * Bx ^ e₁ / (N * l) ^ 2) (lam / (N * l)) hNl (by positivity) hρ0 hρ1 hlam1 hμlam j K n hn
        t ht hG0 hAk sg hsg i w hw y
    refine h.trans ?_
    have h2 : lam ^ w.length ≤ lam ^ j := pow_le_pow_right₀ hlam1 hw
    have hBxe : Bx ^ e₁ * (2 * γ + CX + Ξ₀) ≤ 2 * Bx ^ (e₁ + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (zero_le_one.trans hBx1) e₁]
    have e1 : 2 ^ j * (((n : ℝ) + 1) * 2 ^ n) *
        (N * l * (K * (C₁ * Bx ^ e₁ / (N * l) ^ 2 * (lam / (N * l))))) *
        (2 * γ + CX + Ξ₀) * phaseConv G (μ * Θ) n t * lam ^ w.length =
        (2 ^ j * ((n : ℝ) + 1) * 2 ^ n * K * C₁) * (Bx ^ e₁ * (2 * γ + CX + Ξ₀)) *
          (phaseConv G (μ * Θ) n t / (N * l) * lam ^ w.length) * (lam / (N * l)) := by
      field_simp
    rw [e1]
    have hA : 2 ^ j * ((n : ℝ) + 1) * 2 ^ n * K * C₁ ≤
        2 ^ imax * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁ := by
      gcongr
    have hB : phaseConv G (μ * Θ) n t / (N * l) * lam ^ w.length ≤
        phaseConv G (μ ^ 2 * Θ) n t / (N * l) * lam ^ j :=
      mul_le_mul (div_le_div_of_nonneg_right hpcm hNl.le) h2 (by positivity) (by positivity)
    calc (2 ^ j * ((n : ℝ) + 1) * 2 ^ n * K * C₁) * (Bx ^ e₁ * (2 * γ + CX + Ξ₀)) *
          (phaseConv G (μ * Θ) n t / (N * l) * lam ^ w.length) * (lam / (N * l))
        ≤ (2 ^ imax * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁) * (2 * Bx ^ (e₁ + 1)) *
          (phaseConv G (μ ^ 2 * Θ) n t / (N * l) * lam ^ j) * (lam / (N * l)) := by
          gcongr
      _ = (2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁) * Bx ^ (e₁ + 1) * Z *
          (lam / (N * l)) := by
          ring
  have hAk : ∀ k, 1 ≤ k → k ≤ K → ∀ c ≤ n, ∀ j' ≤ j,
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j'
          (fun x ↦ iteratedDerivWithin c (fun s ↦
            (parA N (phiL l (X s)) (g s) k x).re) (Icc a b) t) ≤
        ENNReal.ofReal (C₁ * Bx ^ e₁ / (N * l) ^ 2 * phaseConv G (μ * Θ) c t *
          (lam / (N * l)) ^ k * lam ^ j') ∧
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j'
          (fun x ↦ iteratedDerivWithin c (fun s ↦
            (parA N (phiL l (X s)) (g s) k x).im) (Icc a b) t) ≤
        ENNReal.ofReal (C₁ * Bx ^ e₁ / (N * l) ^ 2 * phaseConv G (μ * Θ) c t *
          (lam / (N * l)) ^ k * lam ^ j') := by
    intro k _ hkK c hc j' hj'
    have h := hak hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam c (hc.trans hn) t ht
        j' k (by omega)
    have heq : C₁ * (γ + CX + Ξ₀) ^ e₁ *
        (phaseConv G (μ * Θ) c t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j') =
        C₁ * Bx ^ e₁ / (N * l) ^ 2 * phaseConv G (μ * Θ) c t * (lam / (N * l)) ^ k * lam ^ j' := by
          rw [hBx]; ring
    rw [heq] at h
    exact h
  have hRre := hRb (fun k s y ↦ (parA N (phiL l (X s)) (g s) k y).re) hAre
      (fun k s hs x hx ↦ (hAz k s hs x hx).1)
    (fun k hk1 hkK c hc j' hj' ↦ (hAk k hk1 hkK c hc j' hj').1)
  have hRim := hRb (fun k s y ↦ (parA N (phiL l (X s)) (g s) k y).im) hAim
      (fun k s hs x hx ↦ (hAz k s hs x hx).2)
    (fun k hk1 hkK c hc j' hj' ↦ (hAk k hk1 hkK c hc j' hj').2)
  obtain ⟨-, -, hQSb, hQCb⟩ :=
    hsb hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam n hn t ht j K hjK
  have hvecS : ∀ x, ContDiffWithinAt ℝ n (fun s ↦ vPerpS N l (X s) (g s) K x) (Icc a b) t := fun x ↦
    contDiffWithinAt_euclidean.2 fun c ↦
      ((timeRows_mul_fun_aux_tslice hab _ (hQS c) x) t ht).of_le (by exact_mod_cast le_top)
  have hvecC : ∀ x, ContDiffWithinAt ℝ n (fun s ↦ vPerpC N l (X s) (g s) K x) (Icc a b) t := fun x ↦
    contDiffWithinAt_euclidean.2 fun c ↦
      ((timeRows_mul_fun_aux_tslice hab _ (hQC c) x) t ht).of_le (by exact_mod_cast le_top)
  have hprojS : ∀ c : Fin 2,
      (fun x ↦ iteratedDerivWithin n (fun s ↦ vPerpS N l (X s) (g s) K x c) (Icc a b) t) =
      fun x ↦ (iteratedDerivWithin n (fun s ↦ vPerpS N l (X s) (g s) K x) (Icc a b) t) c :=
        fun c ↦ by
    funext x; exact timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c)
        (hvecS x) hU ht
  have hprojC : ∀ c : Fin 2,
      (fun x ↦ iteratedDerivWithin n (fun s ↦ vPerpC N l (X s) (g s) K x c) (Icc a b) t) =
      fun x ↦ (iteratedDerivWithin n (fun s ↦ vPerpC N l (X s) (g s) K x) (Icc a b) t) c :=
        fun c ↦ by
    funext x; exact timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c)
        (hvecC x) hU ht
  have hQle :
      ENNReal.ofReal (C₂ * (γ + CX + Ξ₀) ^ e₂ *
        (phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)) ≤
      ENNReal.ofReal (C₂ * Bx ^ e₂ * Z * (lam / (N * l))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hZ, hBx]
    have h1 : phaseConv G (μ * Θ) n t / (N * l) ≤ phaseConv G (μ ^ 2 * Θ) n t / (N * l) :=
      div_le_div_of_nonneg_right hpcm hNl.le
    have h0 : 0 ≤ C₂ * (γ + CX + Ξ₀) ^ e₂ * (lam / (N * l)) * lam ^ j := by positivity
    calc C₂ * (γ + CX + Ξ₀) ^ e₂ * (phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)
        = (C₂ * (γ + CX + Ξ₀) ^ e₂ * (lam / (N * l)) * lam ^ j) *
          (phaseConv G (μ * Θ) n t / (N * l)) := by ring
      _ ≤ (C₂ * (γ + CX + Ξ₀) ^ e₂ * (lam / (N * l)) * lam ^ j) *
          (phaseConv G (μ ^ 2 * Θ) n t / (N * l)) :=
          mul_le_mul_of_nonneg_left h1 h0
      _ = C₂ * (γ + CX + Ξ₀) ^ e₂ * (phaseConv G (μ ^ 2 * Θ) n t / (N * l) * lam ^ j) *
          (lam / (N * l)) := by ring
  have hQSn : ∀ c : Fin 2, Analysis.cnorm j (fun x ↦
      iteratedDerivWithin n (fun s ↦ vPerpS N l (X s) (g s) K x c) (Icc a b) t) ≤
      ENNReal.ofReal (C₂ * Bx ^ e₂ * Z * (lam / (N * l))) := by
    intro c; rw [hprojS c]; unfold cnormV at hQSb
    fin_cases c
    · exact (le_trans (le_max_left _ _) hQSb).trans hQle
    · exact (le_trans (le_max_right _ _) hQSb).trans hQle
  have hQCn : ∀ c : Fin 2, Analysis.cnorm j (fun x ↦
      iteratedDerivWithin n (fun s ↦ vPerpC N l (X s) (g s) K x c) (Icc a b) t) ≤
      ENNReal.ofReal (C₂ * Bx ^ e₂ * Z * (lam / (N * l))) := by
    intro c; rw [hprojC c]; unfold cnormV at hQCb
    fin_cases c
    · exact (le_trans (le_max_left _ _) hQCb).trans hQle
    · exact (le_trans (le_max_right _ _) hQCb).trans hQle
  have hid := fun s (hs : s ∈ Icc a b) ↦
    timeRows_frozen_aux_ident (X s) M γ CX ℓ' (hX s hs) N hN l hl (g s) (hgsl s hs) (hgsupp s hs) K
      (q s) (hqV s hs)
  have hs1 : |(1 : ℝ)| = 1 := abs_one
  have hsm1 : |(-1 : ℝ)| = 1 := by norm_num
  have haM0 : 0 ≤ (KM * 2 ^ eM) * Bx ^ eM * Z * ℓ' ^ 2 := by positivity
  have haR0 : 0 ≤ (2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁) * Bx ^
      (e₁ + 1) * Z * (lam / (N * l)) := by
    positivity
  have haQ0 : 0 ≤ C₂ * Bx ^ e₂ * Z * (lam / (N * l)) := by positivity
  have hS0 := timeRows_frozen_aux_comp3 hab (fun s y ↦ wS N l (X s) (g s) K y 0)
    (fun s x ↦ g s x / (N * l) * ((-1) * (q s x * pd 1 (X s) x - q s 0 * pd 1 (X s) 0)))
    (fun s x ↦ (-(N * l * ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l (X s)) (g s) k x).re)) *
      ((-1) * pd 1 (X s) x))
    (fun s y ↦ vPerpS N l (X s) (g s) K y 0)
    (timeRows_frozen_aux_Mfam X hXs q hq g hgS (N * l) (-1) 1)
    (timeRows_frozen_aux_Rfam X hXs (fun k s y ↦ (parA N (phiL l (X s)) (g s) k y).re)
      hAre (N * l) (-1) 1 K)
    (hQS 0) (fun s hs y ↦ (hid s hs).1 y) n j t ht haR0 haQ0 (hMb (-1) hsm1 1)
      (hRre (-1) hsm1 1) (hQSn 0)
  have hS1 := timeRows_frozen_aux_comp3 hab (fun s y ↦ wS N l (X s) (g s) K y 1)
    (fun s x ↦ g s x / (N * l) * (1 * (q s x * pd 0 (X s) x - q s 0 * pd 0 (X s) 0)))
    (fun s x ↦ (-(N * l * ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l (X s)) (g s) k x).re)) *
      (1 * pd 0 (X s) x))
    (fun s y ↦ vPerpS N l (X s) (g s) K y 1)
    (timeRows_frozen_aux_Mfam X hXs q hq g hgS (N * l) 1 0)
    (timeRows_frozen_aux_Rfam X hXs (fun k s y ↦
      (parA N (phiL l (X s)) (g s) k y).re) hAre (N * l) 1 0 K)
    (hQS 1) (fun s hs y ↦ (hid s hs).2.1 y) n j t ht haR0 haQ0 (hMb 1 hs1 0) (hRre 1 hs1 0) (hQSn 1)
  have hC0 := timeRows_frozen_aux_comp2 hab (fun s y ↦ vC N l (X s) (g s) K y 0)
    (fun s x ↦ (-(N * l * ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l (X s)) (g s) k x).im)) *
      ((-1) * pd 1 (X s) x))
    (fun s y ↦ vPerpC N l (X s) (g s) K y 0)
    (timeRows_frozen_aux_Rfam X hXs (fun k s y ↦ (parA N (phiL l (X s)) (g s) k y).im)
      hAim (N * l) (-1) 1 K)
    (hQC 0) (fun s hs y ↦ (hid s hs).2.2.1 y) n j t ht haR0 haQ0 (hRim (-1) hsm1 1) (hQCn 0)
  have hC1 := timeRows_frozen_aux_comp2 hab (fun s y ↦ vC N l (X s) (g s) K y 1)
    (fun s x ↦ (-(N * l * ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l (X s)) (g s) k x).im)) *
      (1 * pd 0 (X s) x))
    (fun s y ↦ vPerpC N l (X s) (g s) K y 1)
    (timeRows_frozen_aux_Rfam X hXs (fun k s y ↦
      (parA N (phiL l (X s)) (g s) k y).im) hAim (N * l) 1 0 K)
    (hQC 1) (fun s hs y ↦ (hid s hs).2.2.2 y) n j t ht haR0 haQ0 (hRim 1 hs1 0) (hQCn 1)
  have hvecW : ∀ x, ContDiffWithinAt ℝ n (fun s ↦ wS N l (X s) (g s) K x) (Icc a b) t := fun x ↦
    contDiffWithinAt_euclidean.2 (Fin.forall_fin_two.2
      ⟨((hS0.1 x) t ht).of_le (by exact_mod_cast le_top),
        ((hS1.1 x) t ht).of_le (by exact_mod_cast le_top)⟩)
  have hvecVC : ∀ x, ContDiffWithinAt ℝ n (fun s ↦ vC N l (X s) (g s) K x) (Icc a b) t := fun x ↦
    contDiffWithinAt_euclidean.2 (Fin.forall_fin_two.2
      ⟨((hC0.1 x) t ht).of_le (by exact_mod_cast le_top),
        ((hC1.1 x) t ht).of_le (by exact_mod_cast le_top)⟩)
  have hprojW : ∀ c : Fin 2,
      (fun x ↦ (iteratedDerivWithin n (fun s ↦ wS N l (X s) (g s) K x) (Icc a b) t) c) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ wS N l (X s) (g s) K x c) (Icc a b) t := fun c ↦ by
    funext x; exact (timeRows_Xt_aux_clm
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c) (hvecW x) hU ht).symm
  have hprojWC : ∀ c : Fin 2,
      (fun x ↦ (iteratedDerivWithin n (fun s ↦ vC N l (X s) (g s) K x) (Icc a b) t) c) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ vC N l (X s) (g s) K x c) (Icc a b) t := fun c ↦ by
    funext x; exact (timeRows_Xt_aux_clm
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c) (hvecVC x) hU ht).symm
  have hPM : Bx ^ eM ≤ Bx ^ (eM + (e₁ + 1) + e₂) := pow_le_pow_right₀ hBx1 (by omega)
  have hPR : Bx ^ (e₁ + 1) ≤ Bx ^ (eM + (e₁ + 1) + e₂) := pow_le_pow_right₀ hBx1 (by omega)
  have hP2 : Bx ^ e₂ ≤ Bx ^ (eM + (e₁ + 1) + e₂) := pow_le_pow_right₀ hBx1 (by omega)
  have hfinS := three_bounds_add_le (by positivity : (0 : ℝ) ≤ KM * 2 ^ eM)
    (by positivity : (0 : ℝ) ≤ 2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm *
         ((imax : ℝ) + 1) * C₁) hC₂ hZ0
    (pow_nonneg hℓ.le 2) hρ0 hPM hPR hP2 (by positivity)
    (le_refl ((KM * 2 ^ eM) * Bx ^ eM * Z * ℓ' ^ 2))
    (le_refl ((2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁) * Bx ^
      (e₁ + 1) * Z * (lam / (N * l))))
    (le_refl (C₂ * Bx ^ e₂ * Z * (lam / (N * l))))
  have hfinC := three_bounds_add_le (by positivity : (0 : ℝ) ≤ KM * 2 ^ eM)
    (by positivity : (0 : ℝ) ≤ 2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm *
         ((imax : ℝ) + 1) * C₁) hC₂ hZ0
    (pow_nonneg hℓ.le 2) hρ0 hPM hPR hP2 (by positivity)
    haM0
    (le_refl ((2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁) * Bx ^
      (e₁ + 1) * Z * (lam / (N * l))))
    (le_refl (C₂ * Bx ^ e₂ * Z * (lam / (N * l))))
  rw [zero_add] at hfinC
  have hEq : (KM * 2 ^ eM + 2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁ + C₂) *
      Bx ^ (eM + (e₁ + 1) + e₂) * (Z * (ℓ' ^ 2 + lam / (N * l))) =
      (KM * 2 ^ eM + 2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁ + C₂) *
        Bx ^ (eM + (e₁ + 1) + e₂) *
          (phaseConv G (μ ^ 2 * Θ) n t / (N * l) * (ℓ' ^ 2 + lam / (N * l)) * lam ^ j) := by
    ring
  have hcS : ∀ c : Fin 2, Analysis.cnorm j (fun x ↦
      (iteratedDerivWithin n (fun s ↦ wS N l (X s) (g s) K x) (Icc a b) t) c) ≤
      ENNReal.ofReal ((KM * 2 ^ eM + 2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm *
        ((imax : ℝ) + 1) * C₁ + C₂) *
        Bx ^ (eM + (e₁ + 1) + e₂) *
          (phaseConv G (μ ^ 2 * Θ) n t / (N * l) * (ℓ' ^ 2 + lam / (N * l)) * lam ^ j)) := by
    intro c; rw [hprojW c, ← hEq]
    fin_cases c
    · exact hS0.2.trans (ENNReal.ofReal_le_ofReal hfinS)
    · exact hS1.2.trans (ENNReal.ofReal_le_ofReal hfinS)
  have hcC : ∀ c : Fin 2, Analysis.cnorm j (fun x ↦
      (iteratedDerivWithin n (fun s ↦ vC N l (X s) (g s) K x) (Icc a b) t) c) ≤
      ENNReal.ofReal ((KM * 2 ^ eM + 2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm *
        ((imax : ℝ) + 1) * C₁ + C₂) *
        Bx ^ (eM + (e₁ + 1) + e₂) *
          (phaseConv G (μ ^ 2 * Θ) n t / (N * l) * (ℓ' ^ 2 + lam / (N * l)) * lam ^ j)) := by
    intro c; rw [hprojWC c, ← hEq]
    fin_cases c
    · exact hC0.2.trans (ENNReal.ofReal_le_ofReal (by linarith [hfinC]))
    · exact hC1.2.trans (ENNReal.ofReal_le_ofReal (by linarith [hfinC]))
  unfold cnormV
  exact ⟨max_le (hcS 0) (hcS 1), max_le (hcC 0) (hcC 1)⟩

end Layer
end BoussinesqBlowup
