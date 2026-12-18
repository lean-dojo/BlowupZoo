/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.PresentationCalculus
import BoussinesqBlowup.Kit.SmoothODE
import PDE.FDeriv.PartialDeriv.WithinExtension

public import BoussinesqBlowup.Layer.TimeRates.Pieces.FrozenQuadRows
import CAS.CEGA

/-!
# Time rows of the Taylor and torque rows

Bounds the time derivatives of the remaining vorticity rows of the error passed on by a piece, the
Taylor row and the two torque rows (`timeRows_rowOm_taylor`, `timeRows_rowOm_torqueCurv`,
`timeRows_rowOm_torqueEnv`). These are the time versions of `cnorm_ftOm_taylor_le`,
`exists_cnorm_ftOm_torqueCurv_le` and `exists_cnorm_ftOm_torqueEnv_le`. `SrcTimeBoundAt` is the time
version of the source bound `SrcBoundAt` for the error `Ftilde i` passed on by piece `i`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The time version of the source bound `SrcBoundAt` for the error `Ftilde i` passed on by piece
`i`, at time `t`, order `j'` in time and `k` in space: the `j'`-th time derivative of each
temperature coefficient is at most
`Cp (j' + k) (log N)^Cp(j' + k) L^j' envScale_i(t) N^(2β(k + j')) N^(-3β)` in `C^k`, and each
vorticity coefficient of harmonic `l` at most `ν l` times that. Each time derivative costs
`L N^(2β)`. -/
@[expose] def SrcTimeBoundAt (Pr : Profiles) (p : LayerParams) {κ : ℝ} {B : Background}
    (R : RecipeKin κ p.M B) (Nprev : ℝ)
    (Cp : ℕ → ℝ) (L : ℝ) (i j' k : ℕ) (t : ℝ) : Prop :=
  ∀ (l : ℕ) (q : Fin 2),
    Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
      (Ftilde Pr p R Nprev i).th.g l q s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (Cp (j' + k) * Real.log p.N ^ Cp (j' + k) * L ^ j' * envScale p R i t *
        lamPow p (k + j') *
        p.N ^ (-(3 * p.β))) ∧
    Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
      (Ftilde Pr p R Nprev i).om.g l q s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (B.nu κ p.N * l * (Cp (j' + k) * Real.log p.N ^ Cp (j' + k) * L ^ j' *
        envScale p R i t * lamPow p (k + j') * p.N ^ (-(3 * p.β))))

/-- If a field vanishes off the seed support at every time of the stage, its time derivatives are
supported in the ball of radius `γ* ℓ`. -/
private theorem timeRows_rowOm_taylor_aux_suppT (Pr : Profiles) (p : LayerParams) {κ : ℝ}
    {B : Background}
    (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ) (hS : S4Hyp R p K) (g : ℝ → R2 → ℝ)
    (hg : ∀ s ∈ Icc B.tIn B.τ, ∀ x, x ∉ seedSupp Pr p R s → g s x = 0) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ) :
    tsupport (fun x ↦ iteratedDerivWithin n (fun s ↦ g s x) (Icc B.tIn B.τ) t) ⊆
      Metric.ball 0 (p.gammaStar * p.ell) := by
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hab.le
  have hDc := (continuousOn_D_hasFDerivAt_U B hwf).1
  have hball := (layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht).2
  have hclosed : IsClosed (seedSupp Pr p R t) :=
    (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous
  refine (closure_minimal (fun x hx ↦ ?_) hclosed).trans hball
  by_contra hx'
  apply hx
  change iteratedDerivWithin n (fun s ↦ g s x) (Icc B.tIn B.τ) t = 0
  have hcont : ContinuousWithinAt (fun s ↦ R.Phi B.tIn s x) (Icc B.tIn B.τ) t :=
    (ContinuousLinearMap.apply ℝ R2 x).continuous.continuousAt.comp_continuousWithinAt
      (linPropagator_deriv_snd (fun t ↦ B.D t) B.tIn B.τ hDc R.Phi
        R.flow B.tIn htIn t ht).continuousWithinAt
  have hxK : R.Phi B.tIn t x ∈ (tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)))ᶜ := hx'
  have h1 : ∀ᶠ s in nhdsWithin t (Icc B.tIn B.τ), R.Phi B.tIn s x ∈
      (tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)))ᶜ :=
    hcont.preimage_mem_nhdsWithin ((isClosed_tsupport _).isOpen_compl.mem_nhds hxK)
  have hev : (fun s ↦ g s x) =ᶠ[nhdsWithin t (Icc B.tIn B.τ)] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [h1, self_mem_nhdsWithin] with s hs1 hs2
    exact hg s hs2 x (fun h ↦ hs1 h)
  have h0 : g t x = 0 := hg t ht x hx'
  rw [hev.iteratedDerivWithin_eq (by simpa using h0), iteratedDerivWithin_const]
  split_ifs <;> rfl

/-- Time rows of the gradient of the degree `M` Taylor polynomial of the background vorticity: it is
jointly smooth, and on the disc `|x| ≤ 2` the space derivatives of its `a`-th time derivative,
`a ≤ j`, are at most an explicit constant in `M` times `K.P^(M + 2) L^a`, from the background time
data. -/
private theorem timeRows_rowOm_taylor_aux_gradOm {κ : ℝ} (p : LayerParams)
    {B : Background} {K : S4Const}
    {j : ℕ} {L : ℝ}
    (hwf : B.WellFormed) (hbg : BgTimeData κ p B K j L) (i : Fin 2) :
    EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ pd i (B.PMOm p.M s) x) ∧
    ∀ a ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 →
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin a (fun s ↦ pd i (B.PMOm p.M s) x) (Icc B.tIn B.τ) t) x| ≤
        ((p.M : ℝ) + 1) ^ 2 * ((2 * K.P ^ (p.M + 2) * L ^ a) * ((p.M : ℝ) + 1) ^ (p.M + 2) *
          ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) := by
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hP1 := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hbg.P_le
  have hU : ∀ c : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ B.U s y c) :=
    fun c ↦ (piece_jointSmooth_auxBg hwf).2.1 c
  have hOmS : EnvSmooth (Icc B.tIn B.τ) B.Om := (piece_jointSmooth_auxBg hwf).2.2.1
  obtain ⟨hsM, hcM⟩ := timeRows_rowTh_taylor_aux_tayComm hab B.Om hOmS p.M
  have hpdS : EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ pd i (B.PMOm p.M s) x) :=
    timeRows_parA_aux_pdw _ hsM [i]
  refine ⟨hpdS, ?_⟩
  intro a ha t ht v x hx
  set g : R2 → ℝ := fun y ↦ iteratedDerivWithin a (fun s ↦ B.Om s y) (Icc B.tIn B.τ) t
  have hid : (fun x ↦ iteratedDerivWithin a (fun s ↦ pd i (B.PMOm p.M s) x) (Icc B.tIn B.τ) t) =
      fun x ↦ pd i (Analysis.taylorTrunc p.M g) x := by
    funext x'
    rw [show (fun s ↦ pd i (B.PMOm p.M s) x') = fun s ↦
        pd i (fun y ↦ Analysis.taylorTrunc p.M (B.Om s) y) x' from rfl,
      ← timeRows_recip_aux_comm hab i a _ hsM t ht x']
    congr 1
    funext y; exact hcM a t ht y
  rw [hid]
  have hpoly : Analysis.taylorTrunc p.M g = Analysis.Poly.eval (Analysis.jet p.M g) := by
    rw [Analysis.D3_1_eval_jet]
  rw [hpoly, iteratedPartialDeriv_pd i _ v]
  refine abs_deriv_poly_le (Analysis.jet p.M g) (2 * K.P ^ (p.M + 2) * L ^ a) (by positivity)
    (fun ij ↦ ?_) (v ++ [i]) x hx
  have habM : (ij.val.1 : ℕ) + ij.val.2 ≤ p.M := ij.property
  change |Analysis.mixedPartial ij.val.1 ij.val.2 g 0| ≤ 2 * K.P ^ (p.M + 2) * L ^ a
  unfold Analysis.mixedPartial
  set w := List.replicate (ij.val.1 : ℕ) (0 : Fin 2) ++ List.replicate (ij.val.2 : ℕ) 1 with hw
  have hwl : w.length = (ij.val.1 : ℕ) + ij.val.2 := by simp [hw]
  have e1 : iteratedPartialDeriv w g 0 =
      iteratedDerivWithin a (fun s ↦ iteratedPartialDeriv w (B.Om s) 0) (Icc B.tIn B.τ) t :=
    (congrFun (timeRows_parA_aux_commw hab a t ht w B.Om hOmS) 0).symm
  have e2 : ∀ s ∈ Icc B.tIn B.τ, iteratedPartialDeriv w (B.Om s) 0 =
      iteratedPartialDeriv (w ++ [0]) (fun y ↦ B.U s y 1) 0 +
        (-1) * iteratedPartialDeriv (w ++ [1]) (fun y ↦ B.U s y 0) 0 := by
    intro s hs
    have hUs : ∀ c : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ B.U s y c) := fun c ↦
      contDiff_infty.mpr fun n ↦ contDiff_U_component B hwf s hs c n
    have hOmf : B.Om s = fun y ↦
        pd 0 (fun y ↦ B.U s y 1) y + (-1 : ℝ) * pd 1 (fun y ↦ B.U s y 0) y := by
      funext y; rw [hwf.Om_eq s hs y]; simp [curl2]; ring
    have hp0 : ContDiff ℝ (⊤ : ℕ∞) (pd 0 (fun y ↦ B.U s y 1)) :=
      contDiff_top_iteratedPartialDeriv (hUs 1) [0]
    have hp1 : ContDiff ℝ (⊤ : ℕ∞) (pd 1 (fun y ↦ B.U s y 0)) :=
      contDiff_top_iteratedPartialDeriv (hUs 0) [1]
    rw [hOmf, Analysis.iterPartial_add (hp0.of_le (by exact_mod_cast le_top))
      ((contDiff_const.mul hp1).of_le (by exact_mod_cast le_top)) w le_rfl]
    simp only [Analysis.iterPartial_const_mul]
    rw [iteratedPartialDeriv_pd 0 _ w, iteratedPartialDeriv_pd 1 _ w]
  have hjs : ∀ (c : Fin 2) (w' : List (Fin 2)),
      ContDiffWithinAt ℝ a (fun s ↦ iteratedPartialDeriv w' (fun y ↦ B.U s y c) 0)
        (Icc B.tIn B.τ) t :=
    fun c w' ↦
      ((timeRows_mul_fun_aux_tslice hab _ (timeRows_parA_aux_pdw _ (hU c) w') 0) t ht).of_le (hle a)
  have e3 : iteratedPartialDeriv w g 0 =
      iteratedDerivWithin a (fun s ↦ iteratedPartialDeriv (w ++ [0]) (fun y ↦ B.U s y 1) 0)
        (Icc B.tIn B.τ) t +
        (-1) * iteratedDerivWithin a (fun s ↦ iteratedPartialDeriv (w ++ [1]) (fun y ↦ B.U s y 0) 0)
          (Icc B.tIn B.τ) t := by
    rw [e1, iteratedDerivWithin_congr e2 ht,
      iteratedDerivWithin_fun_add ht hUq (hjs 1 _) (contDiffWithinAt_const.mul (hjs 0 _)),
      iteratedDerivWithin_const_mul_field]
  have hb : ∀ (c c' : Fin 2), |iteratedDerivWithin a
      (fun s ↦ iteratedPartialDeriv (w ++ [c']) (fun y ↦ B.U s y c) 0) (Icc B.tIn B.τ) t| ≤
        K.P ^ (p.M + 2) * L ^ a := by
    intro c c'
    rw [congrFun (timeRows_parA_aux_commw hab a t ht (w ++ [c']) (fun s y ↦ B.U s y c) (hU c)) 0]
    have h1 :=
      hbg.dtU' a ha t ht c (w.length + 1)
          (by rw [hwl]; nlinarith [Nat.zero_le p.m0, Nat.zero_le p.M])
    have h2 := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (by positivity) h1
        (w ++ [c']) (by simp) 0
      (Metric.mem_ball_self (by norm_num))
    refine h2.trans ?_
    rw [hwl]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by omega)) (by positivity)
  rw [e3]
  calc |iteratedDerivWithin a (fun s ↦ iteratedPartialDeriv (w ++ [0]) (fun y ↦ B.U s y 1) 0)
        (Icc B.tIn B.τ) t +
        (-1) * iteratedDerivWithin a (fun s ↦ iteratedPartialDeriv (w ++ [1]) (fun y ↦ B.U s y 0) 0)
          (Icc B.tIn B.τ) t|
      ≤ |iteratedDerivWithin a (fun s ↦ iteratedPartialDeriv (w ++ [0]) (fun y ↦ B.U s y 1) 0)
        (Icc B.tIn B.τ) t| +
        |(-1 : ℝ) * iteratedDerivWithin a (fun s ↦
            iteratedPartialDeriv (w ++ [1]) (fun y ↦ B.U s y 0) 0) (Icc B.tIn B.τ) t| :=
        abs_add_le _ _
    _ ≤ K.P ^ (p.M + 2) * L ^ a + K.P ^ (p.M + 2) * L ^ a := by
        rw [abs_mul, abs_neg, abs_one, one_mul]; exact add_le_add (hb 1 0) (hb 0 1)
    _ = 2 * K.P ^ (p.M + 2) * L ^ a := by ring

/-- Bound on the phase convolution `phaseConv G R m t` when `G a t ≤ A Φ^a` and `R ≤ σ Φ` with
`Φ, σ ≥ 1`: it is at most `(m + 1) A (σ Φ)^m`. -/
private theorem timeRows_rowOm_taylor_aux_pcgeo (G : ℕ → ℝ → ℝ) (R A Φ σ : ℝ) (m : ℕ) (t : ℝ)
    (hA : 0 ≤ A) (hΦ : 1 ≤ Φ) (hσ : 1 ≤ σ) (hR0 : 0 ≤ R) (hR : R ≤ σ * Φ)
    (h : ∀ a ≤ m, G a t ≤ A * Φ ^ a) :
    phaseConv G R m t ≤ ((m : ℝ) + 1) * (A * (σ * Φ) ^ m) :=
  (timeRows_rowTh_taylor_aux_phaseConv G A Φ σ R m t hA hΦ hσ hR0 hR h).trans_eq
    (by rw [mul_pow]; ring)

/-- Arithmetic of the Taylor row: the Leibniz sum over time and space orders of the product of the
background Taylor gradient (bound `Kc L^(n - m')`) and the model velocity of the piece (bound
`u m' i'`) is at most `2^n 2^k Kc (k + 1) Cu Bx (n + 1) Aω σ₁^n Lr^n lam1^(n + k) / Nl`. -/
private theorem timeRows_rowOm_taylor_aux_book (n k : ℕ) (u : ℕ → ℕ → ℝ)
    (Kc L Lr Cu Bx Aω σ₁ Φ lam1 Nl : ℝ)
    (hKc : 0 ≤ Kc) (hL0 : 0 ≤ L) (hLLr : L ≤ Lr) (hCu : 0 ≤ Cu) (hBx : 0 ≤ Bx)
    (hAω : 0 ≤ Aω) (hσ₁ : 1 ≤ σ₁)
    (hlam1 : 1 ≤ lam1) (hΦ : Φ = Lr * lam1) (hNl : 0 < Nl) (hu0 : ∀ m' i', 0 ≤ u m' i')
    (hu : ∀ m' ≤ n, ∀ i' ≤ k, u m' i' ≤
      Cu * Bx * (((m' : ℝ) + 1) * (Aω * (σ₁ * Φ) ^ m') / Nl * lam1 ^ i')) :
    ∑ m' ∈ Finset.range (n + 1), (n.choose m' : ℝ) * (2 ^ k * (Kc * L ^ (n - m')) *
        ∑ i' ∈ Finset.range (k + 1), u m' i' * (1 : ℝ) ^ (k - i')) ≤
      2 ^ n * (2 ^ k * Kc) * (((k : ℝ) + 1) * (Cu * Bx * (((n : ℝ) + 1) * Aω * σ₁ ^ n))) *
        (Lr ^ n * lam1 ^ n * lam1 ^ k) / Nl := by
  have hLr0 : 0 ≤ Lr := hL0.trans hLLr
  have hΦ0 : 0 ≤ Φ := by rw [hΦ]; positivity
  set V : ℝ := Cu * Bx * (((n : ℝ) + 1) * (Aω * σ₁ ^ n)) / Nl *
      (Lr ^ n * lam1 ^ n * lam1 ^ k) with hV
  have hin : ∀ m' ∈ Finset.range (n + 1), ∀ i' ∈ Finset.range (k + 1),
      Lr ^ (n - m') * (u m' i' * (1 : ℝ) ^ (k - i')) ≤ V := by
    intro m' hm' i' hi'
    have hm'n : m' ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm')
    have hi'k : i' ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
    rw [one_pow, mul_one]
    have h2 : ((m' : ℝ) + 1) * (Aω * (σ₁ * Φ) ^ m') / Nl * lam1 ^ i' ≤
        ((n : ℝ) + 1) * (Aω * (σ₁ ^ n * Φ ^ m')) / Nl * lam1 ^ k := by
      have hm'r : (m' : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm'n
      have hsp : (σ₁ * Φ) ^ m' ≤ σ₁ ^ n * Φ ^ m' := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hσ₁ hm'n)
            (pow_nonneg hΦ0 _)
      have hlp : lam1 ^ i' ≤ lam1 ^ k := pow_le_pow_right₀ hlam1 hi'k
      have h3 : ((m' : ℝ) + 1) * (Aω * (σ₁ * Φ) ^ m') ≤ ((n : ℝ) + 1) * (Aω * (σ₁ ^ n * Φ ^ m')) :=
        mul_le_mul hm'r (mul_le_mul_of_nonneg_left hsp hAω) (by positivity) (by positivity)
      exact mul_le_mul (div_le_div_of_nonneg_right h3 hNl.le) hlp (by positivity) (by positivity)
    have h3 : u m' i' ≤ Cu * Bx * (((n : ℝ) + 1) * (Aω * (σ₁ ^ n * Φ ^ m')) / Nl * lam1 ^ k) :=
      (hu m' hm'n i' hi'k).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h4 : Lr ^ (n - m') * Φ ^ m' = Lr ^ n * lam1 ^ m' := by
      rw [hΦ, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm'n]
    have h5 : Lr ^ n * lam1 ^ m' ≤ Lr ^ n * lam1 ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam1 hm'n) (by positivity)
    calc Lr ^ (n - m') * u m' i'
        ≤ Lr ^ (n - m') * (Cu * Bx * (((n : ℝ) + 1) * (Aω * (σ₁ ^ n * Φ ^ m')) / Nl * lam1 ^ k)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = Cu * Bx * (((n : ℝ) + 1) * (Aω * σ₁ ^ n)) / Nl *
          ((Lr ^ (n - m') * Φ ^ m') * lam1 ^ k) := by ring
      _ ≤ Cu * Bx * (((n : ℝ) + 1) * (Aω * σ₁ ^ n)) / Nl * ((Lr ^ n * lam1 ^ n) * lam1 ^ k) := by
          rw [h4]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (by positivity))
              (by positivity)
      _ = V := by rw [hV]
  have hterm : ∀ m' ∈ Finset.range (n + 1),
      (n.choose m' : ℝ) * (2 ^ k * (Kc * L ^ (n - m')) * ∑ i' ∈ Finset.range (k + 1),
        u m' i' * (1 : ℝ) ^ (k - i')) ≤
        (n.choose m' : ℝ) * (2 ^ k * Kc * (((k : ℝ) + 1) * V)) := by
    intro m' hm'
    have hLp : L ^ (n - m') ≤ Lr ^ (n - m') := pow_le_pow_left₀ hL0 hLLr _
    have hS0 : 0 ≤ ∑ i' ∈ Finset.range (k + 1), u m' i' * (1 : ℝ) ^ (k - i') :=
      Finset.sum_nonneg fun i' _ ↦ by rw [one_pow, mul_one]; exact hu0 _ _
    have hS : L ^ (n - m') * ∑ i' ∈ Finset.range (k + 1), u m' i' * (1 : ℝ) ^ (k - i') ≤
        ((k : ℝ) + 1) * V := by
      calc L ^ (n - m') * ∑ i' ∈ Finset.range (k + 1), u m' i' * (1 : ℝ) ^ (k - i')
          ≤ Lr ^ (n - m') * ∑ i' ∈ Finset.range (k + 1), u m' i' * (1 : ℝ) ^ (k - i') :=
            mul_le_mul_of_nonneg_right hLp hS0
        _ = ∑ i' ∈ Finset.range (k + 1), Lr ^ (n - m') * (u m' i' * (1 : ℝ) ^ (k - i')) := by
          rw [Finset.mul_sum]
        _ ≤ ∑ _ ∈ Finset.range (k + 1), V := Finset.sum_le_sum fun i' hi' ↦ hin m' hm' i' hi'
        _ = ((k : ℝ) + 1) * V := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    calc (n.choose m' : ℝ) * (2 ^ k * (Kc * L ^ (n - m')) * ∑ i' ∈ Finset.range (k + 1),
        u m' i' * (1 : ℝ) ^ (k - i'))
        = (n.choose m' : ℝ) * (2 ^ k * Kc * (L ^ (n - m') * ∑ i' ∈ Finset.range (k + 1),
          u m' i' * (1 : ℝ) ^ (k - i'))) := by
          linarith
      _ ≤ (n.choose m' : ℝ) * (2 ^ k * Kc * (((k : ℝ) + 1) * V)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (by positivity)) (by positivity)
  have hch : (∑ m' ∈ Finset.range (n + 1), (n.choose m' : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  calc ∑ m' ∈ Finset.range (n + 1), (n.choose m' : ℝ) * (2 ^ k * (Kc * L ^ (n - m')) *
        ∑ i' ∈ Finset.range (k + 1), u m' i' * (1 : ℝ) ^ (k - i'))
      ≤ ∑ m' ∈ Finset.range (n + 1), (n.choose m' : ℝ) * (2 ^ k * Kc * (((k : ℝ) + 1) * V)) :=
        Finset.sum_le_sum hterm
    _ = (∑ m' ∈ Finset.range (n + 1), (n.choose m' : ℝ)) * (2 ^ k * Kc * (((k : ℝ) + 1) * V)) := by
      rw [Finset.sum_mul]
    _ = 2 ^ n * (2 ^ k * Kc * (((k : ℝ) + 1) * V)) := by rw [hch]
    _ = _ := by rw [hV]; ring

/-- The arithmetic that puts the Taylor row bound in the final shape
`ν l C (log N)^C Lr^n E lamPow N^(-1)`, with `C = max A₀ a₀`, once all factors are bounded by powers
of the gauge `g` and those by powers of `log N`. -/
private theorem timeRows_rowOm_taylor_aux_fin (n k Mβ eu : ℕ)
    (KT Cu c CF Cg A₀ a₀ P g γ CX Lg ν l N E Lr lamnk : ℝ)
    (hKT : 0 ≤ KT) (hCu : 0 ≤ Cu) (hc : 1 ≤ c) (hCF : 0 ≤ CF) (hP0 : 0 ≤ P)
    (hPg : P ≤ g) (hg1 : 1 ≤ g)
    (hγ0 : 0 ≤ γ) (hγg : γ ≤ g) (hCX0 : 0 ≤ CX) (hCXg : CX ≤ g) (hLg : 1 ≤ Lg)
    (hgpow : ∀ e : ℝ, 0 ≤ e → g ^ e ≤ Lg ^ (|Cg| * e))
    (hν : 0 ≤ ν) (hl : 1 ≤ l) (hN : 0 < N) (hE : 0 ≤ E) (hLr : 0 ≤ Lr) (hlamnk : 0 ≤ lamnk)
    (hA₀ : A₀ = 2 * (2 ^ n * (2 ^ k * KT) * (((k : ℝ) + 1) * (Cu * (2 + 2 * c) ^ eu *
      (((n : ℝ) + 1) * CF * (2 * rowG c (n + 1)) ^ n)))))
    (ha₀ : a₀ = |Cg| * (((Mβ + 2 + 2 * eu + n : ℕ) : ℝ)) + CF) :
    2 * (2 ^ n * (2 ^ k * (KT * P ^ (Mβ + 2))) *
      (((k : ℝ) + 1) * (Cu * (γ + CX + c * (1 + |g ^ 2|)) ^ eu *
        (((n : ℝ) + 1) * (ν * l * (CF * Lg ^ CF * E)) * (2 * rowG c (n + 1) * g) ^ n))) * (Lr ^ n *
          lamnk) / (N * l)) ≤
      ν * l * ((max A₀ a₀) * Lg ^ (max A₀ a₀) * Lr ^ n * E * lamnk * N ^ (-(1 : ℝ))) := by
  have hg0 : 0 ≤ g := by linarith
  have hLg0 : 0 ≤ Lg := by linarith
  have hρ0 : 0 ≤ rowG c (n + 1) := by unfold rowG; positivity
  have hA00 : 0 ≤ A₀ := by rw [hA₀]; positivity
  have hbase0 : 0 ≤ γ + CX + c * (1 + |g ^ 2|) := by positivity
  have hbase : γ + CX + c * (1 + |g ^ 2|) ≤ (2 + 2 * c) * g ^ 2 := by
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ g ^ 2)]
    have h1 : g ≤ g ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hg0 hg1
    nlinarith
  have hBx : (γ + CX + c * (1 + |g ^ 2|)) ^ eu ≤ (2 + 2 * c) ^ eu * (g ^ 2) ^ eu := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hbase0 hbase _
  have hPp : P ^ (Mβ + 2) ≤ g ^ (Mβ + 2) := pow_le_pow_left₀ hP0 hPg _
  obtain ⟨GG, hGG⟩ : ∃ GG : ℝ, GG = g ^ (Mβ + 2) * (g ^ 2) ^ eu * g ^ n := ⟨_, rfl⟩
  have hGGpow : GG = g ^ (((Mβ + 2 + 2 * eu + n : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast, hGG, ← pow_mul, ← pow_add, ← pow_add]
  have hGGle : GG * Lg ^ CF ≤ Lg ^ a₀ := by
    have h1 : GG ≤ Lg ^ (|Cg| * (((Mβ + 2 + 2 * eu + n : ℕ) : ℝ))) := by grind
    calc GG * Lg ^ CF ≤ Lg ^ (|Cg| * (((Mβ + 2 + 2 * eu + n : ℕ) : ℝ))) * Lg ^ CF :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLg0 _)
      _ = Lg ^ a₀ := by rw [← Real.rpow_add (by linarith), ha₀]
  have hmid : P ^ (Mβ + 2) * (γ + CX + c * (1 + |g ^ 2|)) ^ eu * g ^ n ≤ (2 + 2 * c) ^ eu * GG := by
    calc P ^ (Mβ + 2) * (γ + CX + c * (1 + |g ^ 2|)) ^ eu * g ^ n
        ≤ g ^ (Mβ + 2) * ((2 + 2 * c) ^ eu * (g ^ 2) ^ eu) * g ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul hPp hBx (by positivity) (by positivity))
            (by positivity)
      _ = (2 + 2 * c) ^ eu * GG := by rw [hGG]; ring
  have hrest0 : 0 ≤ Lg ^ CF * (ν * (Lr ^ n * E * lamnk)) * N ^ (-(1 : ℝ)) := by positivity
  have e1 :
      2 * (2 ^ n * (2 ^ k * (KT * P ^ (Mβ + 2))) *
        (((k : ℝ) + 1) * (Cu * (γ + CX + c * (1 + |g ^ 2|)) ^ eu *
        (((n : ℝ) + 1) * (ν * l * (CF * Lg ^ CF * E)) * (2 * rowG c (n + 1) * g) ^ n))) * (Lr ^ n *
          lamnk) / (N * l)) =
      (2 * (2 ^ n * (2 ^ k * KT) *
        (((k : ℝ) + 1) * (Cu * (((n : ℝ) + 1) * CF * (2 * rowG c (n + 1)) ^ n))))) *
        (P ^ (Mβ + 2) * (γ + CX + c * (1 + |g ^ 2|)) ^ eu * g ^ n) *
        (Lg ^ CF * (ν * (Lr ^ n * E * lamnk)) * N ^ (-(1 : ℝ))) := by
    have hcl : ∀ X Y : ℝ, X * (ν * l * Y) / (N * l) = X * (ν * Y) * N⁻¹ := by grind
    rw [Real.rpow_neg_one, mul_pow (2 * rowG c (n + 1)) g n]
    calc 2 * (2 ^ n * (2 ^ k * (KT * P ^ (Mβ + 2))) *
        (((k : ℝ) + 1) * (Cu * (γ + CX + c * (1 + |g ^ 2|)) ^ eu *
          (((n : ℝ) + 1) * (ν * l * (CF * Lg ^ CF * E)) * ((2 * rowG c (n + 1)) ^ n * g ^ n)))) *
            (Lr ^ n * lamnk) / (N * l))
        = (2 * (2 ^ n * (2 ^ k * (KT * P ^ (Mβ + 2))) *
          (((k : ℝ) + 1) * (Cu * (γ + CX + c * (1 + |g ^ 2|)) ^ eu *
          (((n : ℝ) + 1) * ((2 * rowG c (n + 1)) ^ n * g ^ n)))) * (Lr ^ n * lamnk))) * (ν * l *
            (CF * Lg ^ CF * E)) / (N * l) := by
          ring
      _ = (2 * (2 ^ n * (2 ^ k * (KT * P ^ (Mβ + 2))) *
          (((k : ℝ) + 1) * (Cu * (γ + CX + c * (1 + |g ^ 2|)) ^ eu *
          (((n : ℝ) + 1) * ((2 * rowG c (n + 1)) ^ n * g ^ n)))) * (Lr ^ n * lamnk))) * (ν * (CF *
            Lg ^ CF * E)) * N⁻¹ :=
          hcl _ _
      _ = _ := by ring
  rw [e1]
  have hK0 :
      0 ≤
      2 * (2 ^ n * (2 ^ k * KT) *
        (((k : ℝ) + 1) * (Cu * (((n : ℝ) + 1) * CF * (2 * rowG c (n + 1)) ^ n)))) := by
    positivity
  calc (2 * (2 ^ n * (2 ^ k * KT) *
        (((k : ℝ) + 1) * (Cu * (((n : ℝ) + 1) * CF * (2 * rowG c (n + 1)) ^ n))))) *
        (P ^ (Mβ + 2) * (γ + CX + c * (1 + |g ^ 2|)) ^ eu * g ^ n) *
        (Lg ^ CF * (ν * (Lr ^ n * E * lamnk)) * N ^ (-(1 : ℝ)))
      ≤ (2 * (2 ^ n * (2 ^ k * KT) *
        (((k : ℝ) + 1) * (Cu * (((n : ℝ) + 1) * CF * (2 * rowG c (n + 1)) ^ n))))) *
        ((2 + 2 * c) ^ eu * GG) * (Lg ^ CF * (ν * (Lr ^ n * E * lamnk)) * N ^ (-(1 : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid hK0) hrest0
    _ = A₀ * (GG * Lg ^ CF) * ((ν * (Lr ^ n * E * lamnk)) * N ^ (-(1 : ℝ))) := by rw [hA₀]; ring
    _ ≤ (max A₀ a₀) * Lg ^ (max A₀ a₀) * ((ν * (Lr ^ n * E * lamnk)) * N ^ (-(1 : ℝ))) := by
        have h0 : 0 ≤ (ν * (Lr ^ n * E * lamnk)) * N ^ (-(1 : ℝ)) := by positivity
        refine mul_le_mul_of_nonneg_right ?_ h0
        exact mul_le_mul (le_max_left _ _)
            (hGGle.trans (Real.rpow_le_rpow_of_exponent_le hLg (le_max_right _ _)))
          (by rw [hGG]; have := Real.rpow_nonneg hLg0 CF; positivity) (hA00.trans (le_max_left _ _))
    _ ≤ (max A₀ a₀) * Lg ^ (max A₀ a₀) * ((ν * (Lr ^ n * E * lamnk)) * N ^ (-(1 : ℝ))) * l :=
        le_mul_of_one_le_right (by positivity) hl
    _ = ν * l * ((max A₀ a₀) * Lg ^ (max A₀ a₀) * Lr ^ n * E * lamnk * N ^ (-(1 : ℝ))) := by ring

/-- Time rows of the Taylor row of the vorticity error, the time version of `cnorm_ftOm_taylor_le`.
Under the time envelope bounds `EnvTimeBoundAt` of pieces `1` to `i` with rate `L + bbar σ`, every
coefficient of `FtOm_taylor` of piece `i` on harmonic `l` is jointly smooth, and its `n`-th time
derivative is at most `ν l C (log N)^C (L + bbar σ)^n envScale_i(t) N^(2β(k + n)) N^(-1)` in
`C^k`. -/
theorem timeRows_rowOm_taylor (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (i n k : ℕ), 1 ≤ i → ∀ (C₀ : ℝ), ∃ C : ℝ, ∀ (p : LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → n ≤ j →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      i ≤ p.M →
      (∀ (i' : ℕ), 1 ≤ i' → i' ≤ i → ∀ n' ≤ n, ∀ k' ≤ k + 2 * p.M + 3, ∀ t ∈ Icc B.tIn B.τ,
        EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C₀) (L + bbar * B.sigma κ) i' n' k' t) →
      ∀ (l : ℕ) (s : Fin 2),
        EnvSmooth (Icc B.tIn B.τ) ((Def46.FtOm_taylor R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
        ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
              (fun s' ↦ (Def46.FtOm_taylor R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
                (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (B.nu κ p.N * l *
              (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
              lamPow p (k + n) * p.N ^ (-(1 : ℝ)))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun i n k _ C₀ ↦ ⟨0, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N1, hN1⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N2, hN2⟩ := envTimeRows_of_envTimeBound Pr β Cg
  obtain ⟨c, hc1, N3, hN3⟩ := timeRows_phaseFactors β Cg
  obtain ⟨N4, hN4⟩ := polylog_absorb 1 Cg (2 * β) (by linarith)
  obtain ⟨N5, hN5⟩ := piece_smooth_auxMain Pr β Cg
  obtain ⟨N6, hN6⟩ := piece_jointSmooth Pr β Cg
  refine ⟨max (max N1 N2) (max (max N3 N4) (max N5 N6)), fun i n k hi C₀ ↦ ?_⟩
  obtain ⟨Cu, hCu, eu, hU⟩ := timeRows_uM_coef n (k + 2 * Mβ + 2)
  set C₁ : ℝ := max C₀ 1
  have hC₁0 : 0 ≤ C₁ := le_trans zero_le_one (le_max_right _ _)
  set CF : ℝ := ((k + 2 * Mβ + 2 + 1 : ℕ) : ℝ) * C₁ with hCF
  have hCF0 : 0 ≤ CF := by rw [hCF]; positivity
  have hρ1 : 1 ≤ rowG c (n + 1) := by unfold rowG; exact one_le_pow₀ hc1
  set KT : ℝ := ((Mβ : ℝ) + 1) ^ 2 *
      (2 * ((Mβ : ℝ) + 1) ^ (Mβ + 2) * ((Mβ : ℝ) + 1) ^ (Mβ + 2) * 2 ^ Mβ) with hKT
  set A₀ : ℝ := 2 * (2 ^ n * (2 ^ k * KT) * (((k : ℝ) + 1) * (Cu * (2 + 2 * c) ^ eu *
    (((n : ℝ) + 1) * CF * (2 * rowG c (n + 1)) ^ n)))) with hA₀
  set a₀ : ℝ := |Cg| * (((Mβ + 2 + 2 * eu + n : ℕ) : ℝ)) + CF with ha₀
  clear_value KT A₀ a₀
  have hKT0 : 0 ≤ KT := by rw [hKT]; positivity
  have hA00 : 0 ≤ A₀ := by rw [hA₀]; positivity
  refine ⟨max A₀ a₀, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hA j L hBg _ hnj bbar hbbar _ _ hEnv l s
  have hpN1 : N1 ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hpN
  have hpN2 : N2 ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hpN
  have hpN3 : N3 ≤ p.N :=
    le_trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hpN
  have hpN4 : N4 ≤ p.N :=
    le_trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hpN
  have hpN5 : N5 ≤ p.N :=
    le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hpN
  have hpN6 : N6 ≤ p.N :=
    le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hpN
  have hpM : p.M = Mβ := by simp only [LayerParams.M, hpβ, hMβ]
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hab.le
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN0 : p.N ≠ 0 := hNpos.ne'
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := by linarith
  have hg1 : 1 ≤ p.gauge Cg := hP1.trans hG.P
  have hg0 : 0 ≤ p.gauge Cg := by linarith
  have hgpow : ∀ e : ℝ, 0 ≤ e → p.gauge Cg ^ e ≤ Real.log p.N ^ (|Cg| * e) := by
    intro e he
    unfold LayerParams.gauge
    rw [← Real.rpow_mul hlog0]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by nlinarith [le_abs_self Cg])
  have hP : ∀ t ∈ Icc B.tIn B.τ, PhaseHyp (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    fun t ht ↦ hN1 p hpβ hpN1 R K Nprev hG hS t ht
  have hγ1 : 1 ≤ p.gammaStar := (hP B.tIn htIn).one_le_γ
  have hCX0 : 0 < K.CX := (hP B.tIn htIn).CX_pos
  have hℓ1 : p.gammaStar * p.ell ≤ 1 := (hP B.tIn htIn).ℓ'_le.trans (min_le_left _ _)
  have hZi : pieceFam Pr p R Nprev i i = piece Pr p R Nprev i :=
    (pieceFam_stable Pr p R Nprev i i).1 le_rfl
  have hL1 : 1 ≤ L := hP1.trans hBg.P_le
  have hL0 : 0 ≤ L := by linarith
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  set Lr : ℝ := L + bbar * B.sigma κ with hLr
  have hLLr : L ≤ Lr := by rw [hLr]; linarith [mul_nonneg hbbar hσ0]
  have hLr1 : 1 ≤ Lr := hL1.trans hLLr
  have hLr0 : 0 ≤ Lr := by linarith
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; positivity
  have henv0 : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i t := fun t ht ↦
    (envScale_le_envScale_one p R t (hA t ht).1 hN1' i hi).1
  have hlp0 : ∀ a : ℕ, 0 ≤ lamPow p a := fun a ↦ Real.rpow_nonneg hNpos.le _
  have hlam1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1' (by linarith [p.β_pos])
  have hlam0 : 0 ≤ p.N ^ (2 * p.β) := by linarith
  have hlpow : ∀ a : ℕ, (p.N ^ (2 * p.β)) ^ a = lamPow p a := by
    intro a; rw [lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hMX := Xt_le_gauge p R K hS hG
  have hXr0 := hN3 p hpβ hpN3 R K Nprev hG hS hA n L (bgTimeData_mono hBg hnj)
      (p.gauge Cg ^ 2) hMX hL1
  have hXr : PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * (p.gammaStar * p.ell)) n
      (c * (1 + |p.gauge Cg ^ 2|)) K.P
      (rowG c (n + 1) * (L + K.P ^ 2)) := timeRows_rowTh_quad_aux_ptrMono hXr0 (Nat.le_succ n)
  have hmulam : K.P ≤ p.N ^ (2 * p.β) := by
    have h1 := hN4 p.N hpN4
    rw [one_mul] at h1
    have h2 : K.P ≤ p.gauge Cg := hG.P
    unfold LayerParams.gauge at h2
    rw [hpβ]; exact h2.trans h1
  obtain ⟨hr, hpos, -, hFs, -⟩ := hN5 p hpβ hpN5 R K Nprev hG hS
  have hJ := hN6 p hpβ hpN6 R K Nprev hG hS i hi
  have hOmJ : ∀ (l' : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((pieceFam Pr p R Nprev i i).om.g l' sl))
        (Icc B.tIn B.τ ×ˢ univ) := by
    intro l' sl; rw [hZi]; exact (hJ l' sl).2.1
  have hUMj : ∀ m : Fin 2, ∀ (l' : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞
      (Function.uncurry ((uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om m).g l' sl))
        (Icc B.tIn B.τ ×ˢ univ) :=
    fun m ↦ piece_jointSmooth_auxUMp R hwf p.N hN0 hr hpos p.M hOmJ (hFs i i).2 m
  have hTm := fun m : Fin 2 ↦ timeRows_rowOm_taylor_aux_gradOm p hwf hBg m
  have ha4 : ∀ m : Fin 2, ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ pd m (B.PMOm p.M t) x))
      (Icc B.tIn B.τ ×ˢ univ) := fun m ↦ (hTm m).1
  refine ⟨(piece_jointSmooth_auxJ_P_add (piece_jointSmooth_auxJ_P_smulFun (ha4 0) (hUMj 0))
    (piece_jointSmooth_auxJ_P_smulFun (ha4 1) (hUMj 1))) l s, fun t ht ↦ ?_⟩
  have henv := henv0 t ht
  have hrhs0 : 0 ≤ B.nu κ p.N * l *
      ((max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) * Lr ^ n * envScale p R i t *
      lamPow p (k + n) * p.N ^ (-(1 : ℝ))) := by
    have := hlp0 (k + n); have : 0 ≤ Real.log p.N ^ (max A₀ a₀) := Real.rpow_nonneg hlog0 _
    positivity
  have hzero : ∀ F : ℝ → R2 → ℝ, (∀ s', F s' = fun _ ↦ 0) →
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ F s' x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (B.nu κ p.N * l *
          ((max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) * Lr ^ n * envScale p R i t *
          lamPow p (k + n) * p.N ^ (-(1 : ℝ)))) := by
    intro F hF
    have h0 : (fun x ↦ iteratedDerivWithin n (fun s' ↦ F s' x) (Icc B.tIn B.τ) t) = fun _ ↦ 0 := by
      cas
    rw [h0]; exact Analysis.cnorm_zero_le k _ hrhs0
  have hU0 : ∀ (m : Fin 2) (s' : ℝ), (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om m).g 0 s
      s' = fun _ ↦ 0 :=
    fun m s' ↦ piece_smooth_auxUM0 p.M R.X p.N _ m s s'
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · refine hzero _ (fun s' ↦ ?_)
    funext x
    change (if 0 ≤ (pieceFam Pr p R Nprev i i).om.L then
        (pd 0 (B.PMOm p.M s') x) * (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om 0).g 0
            s s' x else 0) +
      (if 0 ≤ (pieceFam Pr p R Nprev i i).om.L then
        (pd 1 (B.PMOm p.M s') x) * (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om 1).g 0 s
            s' x else 0) = 0
    rw [hU0 0, hU0 1]; simp
  have hl1r : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  by_cases hlL : l ≤ (pieceFam Pr p R Nprev i i).om.L
  swap
  · refine hzero _ (fun s' ↦ ?_)
    funext x
    change (if l ≤ (pieceFam Pr p R Nprev i i).om.L then
        (pd 0 (B.PMOm p.M s') x) * (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om 0).g l
            s s' x else 0) +
      (if l ≤ (pieceFam Pr p R Nprev i i).om.L then
        (pd 1 (B.PMOm p.M s') x) * (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om 1).g l s
            s' x else 0) = 0
    rw [ite_eq_right hlL, ite_eq_right hlL, add_zero]
  set U : Fin 2 → ℝ → R2 → ℝ :=
    fun m s' x ↦ (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om m).g l s s' x with hUdef
  set T : Fin 2 → ℝ → R2 → ℝ := fun m s' x ↦ pd m (B.PMOm p.M s') x with hTdef
  have e : ∀ s', (Def46.FtOm_taylor R p.N (pieceFam Pr p R Nprev i) i).g l s s' =
      fun x ↦ U 0 s' x * T 0 s' x + U 1 s' x * T 1 s' x := by
    intro s'; funext x
    change (if l ≤ (pieceFam Pr p R Nprev i i).om.L then
        (pd 0 (B.PMOm p.M s') x) * (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om 0).g l
            s s' x else 0) +
      (if l ≤ (pieceFam Pr p R Nprev i i).om.L then
        (pd 1 (B.PMOm p.M s') x) * (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om 1).g l s
            s' x else 0) = _
    rw [ite_eq_left hlL, ite_eq_left hlL]
    simp only [hUdef, hTdef]
    ring
  have hUS : ∀ m, EnvSmooth (Icc B.tIn B.τ) (U m) := fun m ↦ hUMj m l s
  have hTS : ∀ m, EnvSmooth (Icc B.tIn B.τ) (T m) := fun m ↦ (hTm m).1
  have hcUT : ∀ m x, ContDiffWithinAt ℝ n (fun s' ↦ U m s' x * T m s' x) (Icc B.tIn B.τ) t :=
    fun m x ↦
    ((timeRows_mul_fun_aux_tslice hab (fun s' x ↦ U m s' x * T m s' x) ((hUS m).mul (hTS m)) x) t
      ht).of_le (hle n)
  have hxUT : ∀ m, ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin n (fun s' ↦ U m s' x * T m s' x) (Icc B.tIn B.τ) t) :=
    fun m ↦ timeRows_mul_fun_aux_xsmooth hab (fun s' x ↦ U m s' x * T m s' x)
      ((hUS m).mul (hTS m)) n t ht
  have hfun : (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ (Def46.FtOm_taylor R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
        (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin n (fun s' ↦ U 0 s' x * T 0 s' x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin n (fun s' ↦ U 1 s' x * T 1 s' x) (Icc B.tIn B.τ) t := by
    funext x
    simp only [e]
    exact iteratedDerivWithin_fun_add ht hUq (hcUT 0 x) (hcUT 1 x)
  rw [hfun]
  have hVan : ∀ m, ∀ s' ∈ Icc B.tIn B.τ, ∀ x, x ∉ seedSupp Pr p R s' → U m s' x = 0 := by
    intro m s' hs' x hx
    have hK : IsClosed (seedSupp Pr p R s') :=
      (isClosed_tsupport _).preimage (R.Phi B.tIn s').continuous
    have hv : ∀ (l' : ℕ) (sl : Fin 2), ∀ y ∉ seedSupp Pr p R s',
        (pieceFam Pr p R Nprev i i).om.g l' sl s' y = 0 := by
      intro l' sl y hy
      rw [hZi]
      exact image_eq_zero_of_notMem_tsupport fun hm ↦
        hy (((layer_tsupport_subset_seedSupp Pr p R K Nprev hS s' hs').1 i hi l' sl).2.1 hm)
    exact uMpres_eq_zero_off (X := R.X) (N := p.N) hK p.M hv m l s x hx
  have hUsupp : ∀ m, ∀ m' ≤ n,
      tsupport (fun x ↦ iteratedDerivWithin m' (fun s' ↦ U m s' x) (Icc B.tIn B.τ) t) ⊆
      Metric.ball 0 (p.gammaStar * p.ell) :=
    fun m m' _ ↦ timeRows_rowOm_taylor_aux_suppT Pr p R K Nprev hS (U m) (hVan m) m' t ht
  set Kc : ℝ := KT * K.P ^ (Mβ + 2) with hKc
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hTb : ∀ m, ∀ m' ≤ n, ∀ (v : List (Fin 2)), v.length ≤ k →
      ∀ y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin m' (fun s' ↦ T m s' x) (Icc B.tIn B.τ) t) y| ≤
        (Kc * L ^ m') * (1 : ℝ) ^ v.length := by
    intro m m' hm' v _ y hy
    rw [one_pow, mul_one]
    have hy2 : ‖y‖ ≤ 2 := by
      rw [Metric.mem_ball, dist_zero_right] at hy; linarith
    refine ((hTm m).2 m' (hm'.trans hnj) t ht v y hy2).trans (le_of_eq ?_)
    rw [hKc, hKT, hpM]; ring
  have hprod : ∀ m, Analysis.cnorm k (fun x ↦
      iteratedDerivWithin n (fun s' ↦ U m s' x * T m s' x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (∑ m' ∈ Finset.range (n + 1),
        (n.choose m' : ℝ) * (2 ^ k * (Kc * L ^ (n - m')) *
        ∑ i' ∈ Finset.range (k + 1),
          Analysis.cn i' (fun x ↦ iteratedDerivWithin m' (fun s' ↦ U m s' x) (Icc B.tIn B.τ) t) *
            (1 : ℝ) ^ (k - i'))) :=
    fun m ↦ timeRows_rowTh_taylor_aux_prodT hab (U m) (T m) (hUS m) (hTS m)
      (p.gammaStar * p.ell) 1 le_rfl
      (fun m' ↦ Kc * L ^ m') (fun m' ↦ by positivity) n k t ht (hUsupp m) (hTb m)
  have hEi : ∀ n' ≤ n, ∀ k' ≤ k + 2 * Mβ + 2, ∀ t' ∈ Icc B.tIn B.τ,
      EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C₁) Lr i n' k' t' := by
    intro n' hn' k' hk' t' ht'
    exact timeRows_rowTh_quad_aux_etbMono Pr p R Nprev hlog1 hC₁0 (le_max_left _ _) hLr0
        (henv0 t' ht') hν0
      (hEnv i hi le_rfl n' hn' k' (by rw [hpM]; omega) t' ht')
  set Aω : ℝ → ℝ := fun t' ↦
      B.nu κ p.N * l * (CF * Real.log p.N ^ CF * envScale p R i t') with hAωdef
  set Φ : ℝ := Lr * p.N ^ (2 * p.β) with hΦ
  set Gω : ℕ → ℝ → ℝ := fun n' t' ↦ Aω t' * Φ ^ n' with hGω
  have hAω0 : 0 ≤ Aω t := by rw [hAωdef]; positivity
  have hEω : ∀ q : Fin 2, EnvTimeRows (Icc B.tIn B.τ) ((pieceFam Pr p R Nprev i i).om.g l q)
      (p.gammaStar * p.ell) Gω
      (p.N ^ (2 * p.β)) (p.N * l) n (k + 2 * Mβ + 2) := by
    intro q
    rw [hZi]
    have h :=
      (hN2 p hpβ hpN2 R K Nprev hG hS hA (fun _ ↦ C₁) Lr i n (k + 2 * Mβ + 2) hi (fun _ ↦ hC₁0)
      hLr0 hEi l hl1 q).2
    have hsum : (∑ _k' ∈ Finset.range (k + 2 * Mβ + 2 + 1), C₁) = CF := by cas
    refine timeRows_rowTh_quad_aux_etrMono h (fun n' _ t' _ ↦ le_of_eq ?_)
    simp only [hGω, hAωdef, hΦ, hsum, mul_pow, hlpow]
    ring
  have hΦ1 : 1 ≤ Φ := by rw [hΦ]; exact one_le_mul_of_one_le_of_one_le hLr1 hlam1
  have hΦ0 : 0 ≤ Φ := by linarith
  set σ₁ : ℝ := 2 * rowG c (n + 1) * p.gauge Cg with hσ₁
  have hσ₁1 : 1 ≤ σ₁ := by
    have := one_le_mul_of_one_le_of_one_le hρ1 hg1
    rw [hσ₁, mul_assoc]; linarith
  have hσ₁0 : 0 ≤ σ₁ := by linarith
  have hRate0 : 0 ≤ K.P * (rowG c (n + 1) * (L + K.P ^ 2)) := by positivity
  have hRate : K.P * (rowG c (n + 1) * (L + K.P ^ 2)) ≤ σ₁ * Φ := by
    have h1 : L + K.P ^ 2 ≤ 2 * Lr := by linarith [hBg.P2_le]
    have h2 : Lr ≤ Φ := by rw [hΦ]; exact le_mul_of_one_le_right hLr0 hlam1
    have h3 : K.P ≤ p.gauge Cg := hG.P
    calc K.P * (rowG c (n + 1) * (L + K.P ^ 2)) ≤ p.gauge Cg * (rowG c (n + 1) * (2 * Φ)) :=
          mul_le_mul h3 (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by positivity) hg0
      _ = σ₁ * Φ := by rw [hσ₁]; ring
  set Bx : ℝ := (p.gammaStar + K.CX + c * (1 + |p.gauge Cg ^ 2|)) ^ eu with hBx
  have hBx0 : 0 ≤ Bx := by rw [hBx]; positivity
  have hNl : 0 < p.N * l := by positivity
  have hCB : 0 ≤ Cu * Bx := mul_nonneg hCu hBx0
  have hUcn : ∀ (m : Fin 2), ∀ m' ≤ n, ∀ i' ≤ k,
      Analysis.cn i' (fun x ↦ iteratedDerivWithin m' (fun s' ↦ U m s' x) (Icc B.tIn B.τ) t) ≤
        Cu * Bx * ((((m' : ℝ) + 1) * (Aω t * (σ₁ * Φ) ^ m')) / (p.N * l) *
          (p.N ^ (2 * p.β)) ^ i') := by
    intro m m' hm' i' hi'
    have hpc : phaseConv Gω (K.P * (rowG c (n + 1) * (L + K.P ^ 2))) m' t ≤
        ((m' : ℝ) + 1) * (Aω t * (σ₁ * Φ) ^ m') :=
      timeRows_rowOm_taylor_aux_pcgeo Gω _ (Aω t) Φ σ₁ m' t hAω0 hΦ1 hσ₁1 hRate0 hRate
        (fun a _ ↦ le_rfl)
    have h := hU hab R.X p.M p.gammaStar K.CX (p.gammaStar * p.ell) (c * (1 + |p.gauge Cg ^ 2|)) K.P
      (rowG c (n + 1) * (L + K.P ^ 2)) hP hXr p.N hN1' l hl1 (pieceFam Pr p R Nprev i i).om Gω
        (p.N ^ (2 * p.β))
      hEω hmulam m' hm' t ht i' (by rw [hpM]; omega) m s
    have hq0 : 0 ≤ (((m' : ℝ) + 1) * (Aω t * (σ₁ * Φ) ^ m')) / (p.N * l) * (p.N ^ (2 * p.β)) ^ i' :=
      mul_nonneg
        (div_nonneg (mul_nonneg (by positivity)
          (mul_nonneg hAω0 (pow_nonneg (mul_nonneg hσ₁0 hΦ0) _)))
        hNl.le) (pow_nonneg hlam0 _)
    have hb : Cu * (p.gammaStar + K.CX + c * (1 + |p.gauge Cg ^ 2|)) ^ eu *
        (phaseConv Gω (K.P * (rowG c (n + 1) * (L + K.P ^ 2))) m' t / (p.N * l) *
          (p.N ^ (2 * p.β)) ^ i') ≤
        Cu * Bx * ((((m' : ℝ) + 1) * (Aω t * (σ₁ * Φ) ^ m')) / (p.N * l) *
          (p.N ^ (2 * p.β)) ^ i') := by
      rw [hBx]
      refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpc hNl.le)
        (pow_nonneg hlam0 _)) ?_
      rw [← hBx]; exact hCB
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCB hq0)
        (h.trans (ENNReal.ofReal_le_ofReal hb))
  have hbook : ∀ m : Fin 2,
      (∑ m' ∈ Finset.range (n + 1), (n.choose m' : ℝ) * (2 ^ k * (Kc * L ^ (n - m')) *
      ∑ i' ∈ Finset.range (k + 1),
        Analysis.cn i' (fun x ↦ iteratedDerivWithin m' (fun s' ↦ U m s' x) (Icc B.tIn B.τ) t) *
          (1 : ℝ) ^ (k - i'))) ≤
      2 ^ n * (2 ^ k * Kc) * (((k : ℝ) + 1) * (Cu * Bx * (((n : ℝ) + 1) * Aω t * σ₁ ^ n))) *
        (Lr ^ n * (p.N ^ (2 * p.β)) ^ n * (p.N ^ (2 * p.β)) ^ k) / (p.N * l) :=
    fun m ↦ timeRows_rowOm_taylor_aux_book n k
      (fun m' i' ↦ Analysis.cn i' (fun x ↦
        iteratedDerivWithin m' (fun s' ↦ U m s' x) (Icc B.tIn B.τ) t))
      Kc L Lr Cu Bx (Aω t) σ₁ Φ (p.N ^ (2 * p.β)) (p.N * l) hKc0 hL0 hLLr hCu hBx0 hAω0
        hσ₁1 hlam1 hΦ hNl
      (fun _ _ ↦ Analysis.cn_nonneg _ _) (hUcn m)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W =
      2 ^ n * (2 ^ k * Kc) * (((k : ℝ) + 1) * (Cu * Bx * (((n : ℝ) + 1) * Aω t * σ₁ ^ n))) *
      (Lr ^ n * (p.N ^ (2 * p.β)) ^ n * (p.N ^ (2 * p.β)) ^ k) / (p.N * l) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    rw [hW]
    refine div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _)
      (mul_nonneg (pow_nonneg zero_le_two _) hKc0)) (mul_nonneg (by positivity) (mul_nonneg hCB
      (mul_nonneg (mul_nonneg (by positivity) hAω0) (pow_nonneg hσ₁0 _))))) ?_) hNl.le
    exact mul_nonneg (mul_nonneg (pow_nonneg hLr0 _) (pow_nonneg hlam0 _)) (pow_nonneg hlam0 _)
  have hPm : ∀ m, Analysis.cnorm k (fun x ↦
      iteratedDerivWithin n (fun s' ↦ U m s' x * T m s' x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal W := fun m ↦ by
        rw [hW]; exact (hprod m).trans (ENNReal.ofReal_le_ofReal (hbook m))
  refine (cnorm_add_le_ofReal (hxUT 0) (hxUT 1) hW0 hW0 (hPm 0) (hPm 1)).trans
      (ENNReal.ofReal_le_ofReal ?_)
  have hlamnk : (p.N ^ (2 * p.β)) ^ n * (p.N ^ (2 * p.β)) ^ k = lamPow p (k + n) := by
    rw [← pow_add, hlpow, Nat.add_comm]
  have hfin := timeRows_rowOm_taylor_aux_fin n k Mβ eu KT Cu c CF Cg A₀ a₀ K.P (p.gauge Cg)
      p.gammaStar K.CX
    (Real.log p.N) (B.nu κ p.N) l p.N (envScale p R i t) Lr (lamPow p (k + n)) hKT0 hCu hc1
      hCF0 hP0 hG.P hg1
    (by linarith) hG.gammaStar hCX0.le hG.CX hlog1 hgpow hν0 hl1r hNpos henv hLr0 (hlp0 _) hA₀ ha₀
  have eW : W + W = 2 * (2 ^ n * (2 ^ k * (KT * K.P ^ (Mβ + 2))) * (((k : ℝ) + 1) *
      (Cu * (p.gammaStar + K.CX + c * (1 + |p.gauge Cg ^ 2|)) ^ eu *
        (((n : ℝ) + 1) * (B.nu κ p.N * l * (CF * Real.log p.N ^ CF * envScale p R i t)) *
          (2 * rowG c (n + 1) * p.gauge Cg) ^ n))) * (Lr ^ n * lamPow p (k + n)) / (p.N * l)) := by
    rw [hW, ← hlamnk]
    simp only [hKc, hBx, hσ₁, hAωdef]
    ring
  rw [eW]
  exact hfin

/-- The phase polynomial minus its linear part is small near the origin. For a polynomial `G` of
degree `M` with no terms of even degree and coefficients of positive degree at most `A`, each space
derivative `w` of `G - T₁G` is at most a constant in `M` times `A ℓ'^max(3 - |w|, 0)` on the disc
`|x| ≤ 2ℓ'`, for `0 < ℓ' ≤ 1`. -/
private theorem timeRows_rowOm_torqueCurv_auxBall {M : ℕ} (G : Analysis.Poly M) (A ℓ' : ℝ)
    (hA : 0 ≤ A) (hℓ : 0 < ℓ')
    (hℓ1 : ℓ' ≤ 1) (hG : ∀ ij : Analysis.Idx M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 → |G ij| ≤ A)
    (hGe : ∀ ij : Analysis.Idx M, Even ((ij.val.1 : ℕ) + ij.val.2) → G ij = 0)
    (w : List (Fin 2)) (e : ℕ) (he : max (3 - w.length) 0 = e)
    (x : R2) (hx : ‖x‖ ≤ 2 * ℓ') :
    |iteratedPartialDeriv w (fun y ↦
        Analysis.Poly.eval G y - Analysis.taylorTrunc 1 (Analysis.Poly.eval G) y) x| ≤
      ((M : ℝ) + 1) ^ 2 * (((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) *
        A * ℓ' ^ e := by
  have hRf : (fun y ↦ Analysis.Poly.eval G y - Analysis.taylorTrunc 1 (Analysis.Poly.eval G) y) =
      fun y ↦ ∑ ij : Analysis.Idx M, (if (ij.val.1 : ℕ) + ij.val.2 ≤ 1 then 0 else
        G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            Analysis.monom ij.val.1 ij.val.2 y := by
    funext y; exact poly_eval_sub_taylorTrunc_one G y
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦
      ∑ ij : Analysis.Idx M, (if (ij.val.1 : ℕ) + ij.val.2 ≤ 1 then 0 else
        G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            Analysis.monom ij.val.1 ij.val.2 y) :=
    ContDiff.sum fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  rw [hRf, Analysis.iterPartial_eq_mixedPartial (hsmooth.of_le (by exact_mod_cast le_top)) w le_rfl]
  have hcnt := PDE.count_zero_add_count_one w
  have h := abs_mixedPartial_nonlin_part_le G A ℓ' hA hℓ hℓ1 hG hGe (w.count 0) (w.count 1) x hx
  rw [hcnt, he] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- The gauge arithmetic of the curvature torque row: with `κ`, `A_flat`, `P` and `γ` below the
gauge `(log N)^Cg`, the bound `κ N l 2^n 2^k Mb` is at most `ν l C (log N)^C Lrn Es lam Npow` with
`ν = N √(κ / A_flat)` and the explicit `C`. -/
private theorem timeRows_rowOm_torqueCurv_auxGauge
    {κ Af Lg Cg C₀ K0 AX A0 γ Q₁ P rG C Mb Es Lrn lam Npow Nr Γ : ℝ}
    {n k M₀ : ℕ} (l : ℕ) (hΓ : Γ = Lg ^ Cg)
    (hk0 : 0 < κ) (hk1 : κ ≤ Γ) (hA1 : 1 ≤ Af) (hA2 : Af ≤ Γ) (hlog : 1 ≤ Lg)
    (hP0 : 0 ≤ P) (hPg : P ≤ Γ) (hγ0 : 0 ≤ γ) (hγg : γ ≤ Γ)
    (hK0 : 0 ≤ K0) (hrG : 0 ≤ rG) (hAX : AX = rG * P ^ M₀ * Γ ^ 2)
    (hQ₁ : Q₁ = 2 ^ (2 * n + k) * |C₀| * K0 * rG) (hC : C = Q₁ + |C₀| + ((M₀ : ℝ) + 5) * |Cg| + 1)
    (hA0 : A0 = |C₀| * Lg ^ C₀ * Es)
    (hMb : Mb = A0 * K0 * AX * (γ ^ 2 * (lam * Npow) * (2 ^ n * Lrn)))
    (hEs : 0 ≤ Es) (hLrn : 0 ≤ Lrn) (hlam : 0 ≤ lam) (hNpow : 0 ≤ Npow) (hNr : 0 ≤ Nr) :
    κ * (Nr * l) * (2 ^ n * (2 ^ k * Mb)) ≤
      Nr * Real.sqrt (κ / Af) * l * (C * Lg ^ C * Lrn * Es * lam * Npow) := by
  have hLgpos : 0 < Lg := lt_of_lt_of_le one_pos hlog
  have hΓpos : 0 < Γ := lt_of_lt_of_le hk0 hk1
  have hApos : 0 < Af := lt_of_lt_of_le one_pos hA1
  have hsA : 0 < Real.sqrt Af := Real.sqrt_pos.mpr hApos
  have hQ₁0 : 0 ≤ Q₁ := by rw [hQ₁]; positivity
  have hM5 : 0 ≤ ((M₀ : ℝ) + 5) * |Cg| := by positivity
  have hC1 : 1 ≤ C := by rw [hC]; have := abs_nonneg C₀; linarith
  have hQC : Q₁ ≤ C := by rw [hC]; have := abs_nonneg C₀; linarith
  have hsqrt : Real.sqrt κ * Real.sqrt Af ≤ Γ := by
    rw [← Real.sqrt_mul hk0.le]
    calc Real.sqrt (κ * Af) ≤
          Real.sqrt (Γ * Γ) := Real.sqrt_le_sqrt (mul_le_mul hk1 hA2 hApos.le hΓpos.le)
      _ = Γ := Real.sqrt_mul_self hΓpos.le
  have hΓpow : Γ ^ (M₀ + 5) = Lg ^ (Cg * ((M₀ + 5 : ℕ) : ℝ)) := by
    rw [hΓ, ← Real.rpow_natCast (Lg ^ Cg) (M₀ + 5), ← Real.rpow_mul hLgpos.le]
  have hexp : C₀ + Cg * ((M₀ + 5 : ℕ) : ℝ) ≤ C := by
    have := le_abs_self C₀; have := le_abs_self Cg
    have h5 : Cg * ((M₀ + 5 : ℕ) : ℝ) ≤ ((M₀ : ℝ) + 5) * |Cg| := by
      push_cast
      have : 0 ≤ (M₀ : ℝ) + 5 := by positivity
      nlinarith
    rw [hC]; linarith
  have hpow : Lg ^ C₀ * Γ ^ (M₀ + 5) ≤ Lg ^ C := by
    rw [hΓpow, ← Real.rpow_add hLgpos]
    exact Real.rpow_le_rpow_of_exponent_le hlog hexp
  have hAXle : AX ≤ rG * Γ ^ M₀ * Γ ^ 2 := by
    rw [hAX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0 hPg M₀) hrG)
        (by positivity)
  have hAX0 : 0 ≤ AX := by rw [hAX]; positivity
  have hγ2 : γ ^ 2 ≤ Γ ^ 2 := pow_le_pow_left₀ hγ0 hγg 2
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 ^ (2 * n + k) * |C₀| * Lg ^ C₀ * K0 * AX * γ ^ 2 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hkeyQ : Real.sqrt κ * Real.sqrt Af * X ≤ C * Lg ^ C := by
    have h12 : X ≤ 2 ^ (2 * n + k) * |C₀| * Lg ^ C₀ * K0 * (rG * Γ ^ M₀ * Γ ^ 2) * Γ ^ 2 := by
      rw [hX]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hAXle (by positivity)) hγ2 (by positivity)
          (by positivity)
    calc Real.sqrt κ * Real.sqrt Af * X
        ≤ Γ * (2 ^ (2 * n + k) * |C₀| * Lg ^ C₀ * K0 * (rG * Γ ^ M₀ * Γ ^ 2) * Γ ^ 2) :=
          mul_le_mul hsqrt h12 hX0 hΓpos.le
      _ = Q₁ * (Lg ^ C₀ * Γ ^ (M₀ + 5)) := by rw [hQ₁]; ring
      _ ≤ C * Lg ^ C := mul_le_mul hQC hpow (by positivity) (zero_le_one.trans hC1)
  have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hk0.le
  have hfin : κ * X ≤ Real.sqrt (κ / Af) * (C * Lg ^ C) := by
    rw [Real.sqrt_div hk0.le]
    have e1 : κ * X = (Real.sqrt κ * Real.sqrt Af * X) * (Real.sqrt κ / Real.sqrt Af) := by grind
    rw [e1, show Real.sqrt κ / Real.sqrt Af * (C * Lg ^ C) =
        (C * Lg ^ C) * (Real.sqrt κ / Real.sqrt Af) by ring]
    exact mul_le_mul_of_nonneg_right hkeyQ (by positivity)
  have hrest : 0 ≤ Es * (Lrn * (lam * Npow)) := by positivity
  have h2pow : (2 : ℝ) ^ n * 2 ^ k * 2 ^ n = 2 ^ (2 * n + k) := by ring
  calc κ * (Nr * l) * (2 ^ n * (2 ^ k * Mb))
      = (Nr * l) * ((κ * ((2 ^ n * 2 ^ k * 2 ^ n) * |C₀| * Lg ^ C₀ * K0 * AX * γ ^ 2)) *
          (Es * (Lrn * (lam * Npow)))) := by rw [hMb, hA0]; ring
    _ = (Nr * l) * ((κ * X) * (Es * (Lrn * (lam * Npow)))) := by rw [h2pow, hX]
    _ ≤ (Nr * l) * ((Real.sqrt (κ / Af) * (C * Lg ^ C)) * (Es * (Lrn * (lam * Npow)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfin hrest) (by positivity)
    _ = Nr * Real.sqrt (κ / Af) * l * (C * Lg ^ C * Lrn * Es * lam * Npow) := by ring

set_option maxHeartbeats 400000 in
-- 245196 heartbeats: 20 `positivity`, 12 `omega`, 9 `simp`; 362-line proof, 22-line statement
/-- Time rows of the curvature torque row of the vorticity error, the time version of
`exists_cnorm_ftOm_torqueCurv_le`. Under the time envelope bounds of pieces `1` to `i` with rate
`L + bbar σ`, every coefficient of `FtOm_torqueCurv` of piece `i` on harmonic `l` is jointly smooth,
and its `n`-th time derivative is at most
`ν l C (log N)^C (L + bbar σ)^n envScale_i(t) N^(2β(k + n)) N^(-4β)` in `C^k`. -/
theorem timeRows_rowOm_torqueCurv (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (i n k : ℕ), 1 ≤ i → ∀ (C₀ : ℝ), ∃ C : ℝ, ∀ (p : LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → n ≤ j →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      i ≤ p.M →
      (∀ (i' : ℕ), 1 ≤ i' → i' ≤ i → ∀ n' ≤ n, ∀ k' ≤ k + 2 * p.M + 3, ∀ t ∈ Icc B.tIn B.τ,
        EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C₀) (L + bbar * B.sigma κ) i' n' k' t) →
      ∀ (l : ℕ) (s : Fin 2),
        EnvSmooth (Icc B.tIn B.τ)
          ((Def46.FtOm_torqueCurv R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
        ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
              (fun s' ↦ (Def46.FtOm_torqueCurv R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
                (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (B.nu κ p.N * l *
              (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
              lamPow p (k + n) * p.N ^ (-(4 * p.β)))) := by
  obtain ⟨c₁, _, N₁, hXn⟩ := timeRows_X_node β Cg
  obtain ⟨c₂, hc₂, N₂, hXs⟩ := timeRows_Xt_split β Cg
  obtain ⟨N₃, hJ⟩ := piece_jointSmooth Pr β Cg
  obtain ⟨c₃, -, N₅, hXt⟩ := timeRows_Xt β Cg
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨N₄, hN₄⟩ : ∃ N₄ : ℝ, ∀ N : ℝ, N₄ ≤ N → 0 < β → 1 * Real.log N ^ Cg ≤ N ^ (2 * β) := by
    by_cases hβ : 0 < β
    · obtain ⟨N₀, hN₀⟩ := polylog_absorb 1 Cg (2 * β) (by linarith)
      exact ⟨N₀, fun N hN _ ↦ hN₀ N hN⟩
    · exact ⟨0, fun N _ h ↦ absurd h hβ⟩
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 =
      ((M₀ : ℝ) + 1) ^ 2 * (((M₀ : ℝ) + 1) ^ (M₀ + 2) * ((M₀ : ℝ) + 1) ^ (M₀ + 2) * 2 ^ M₀) :=
    ⟨_, rfl⟩
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  refine ⟨max (max N₁ N₂) (max (max N₃ N₄) N₅), fun i n k hi C₀ ↦ ?_⟩
  have hrowG0 : 0 ≤ rowG c₂ n := by unfold rowG; positivity
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : ℝ, Q₁ = 2 ^ (2 * n + k) * |C₀| * K0 * rowG c₂ n := ⟨_, rfl⟩
  refine ⟨Q₁ + |C₀| + ((M₀ : ℝ) + 5) * |Cg| + 1, ?_⟩
  intro p hβ hN κ B R K Nprev hG hS hA j L hBT _ hnj bbar hbbar _ hiM hE l s
  have hpN1 : N₁ ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hpN2 : N₂ ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hpN3 : N₃ ≤ p.N :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
  have hpN4 : N₄ ≤ p.N :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
  have hpN5 : N₅ ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨hNpos, hlog, hgpos, _⟩ := gauge_basic_bounds p hG
  set C : ℝ := Q₁ + |C₀| + ((M₀ : ℝ) + 5) * |Cg| + 1 with hCdef
  set Lg := Real.log p.N with hLg
  have hMp : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hβ]
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 < K.P := lt_of_lt_of_le one_pos hP1
  have hL1 : 1 ≤ L := hP1.trans hBT.P_le
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = L + bbar * B.sigma κ := ⟨_, rfl⟩
  rw [← hLr] at hE ⊢
  have hLLr : L ≤ Lr := by rw [hLr]; exact le_add_of_nonneg_right (mul_nonneg hbbar hσ0)
  have hLr0 : 0 ≤ Lr := zero_le_one.trans (hL1.trans hLLr)
  have hgauge : p.gauge Cg = Lg ^ Cg := rfl
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 := Xt_le_gauge p R K hS hG
  obtain ⟨hXcoef, hXnode⟩ := hXn p hβ hpN1 R K Nprev hG hS hA j L hBT _ hMX
  have hXj : EnvSmooth (Icc B.tIn B.τ) R.X := hXcoef.1
  have hXsp := hXs p hβ hpN2 R K Nprev hG hS hA j L hBT _ hMX
  have hXtC : ContDiffOn ℝ ∞ R.Xt (Icc B.tIn B.τ) :=
    (hXt p hβ hpN5 R K Nprev hG hS hA j L hBT _ hMX).1
  have hZ : pieceFam Pr p R Nprev i i = piece Pr p R Nprev i :=
    (pieceFam_stable Pr p R Nprev i i).1 le_rfl
  obtain ⟨hfun, hhfun⟩ : ∃ hfun : ℝ → R2 → ℝ, hfun = fun s x ↦
      pd 0 (R.X s) x - pd 0 (R.X s) 0 := ⟨_, rfl⟩
  have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  obtain ⟨s', c, hcoef, hcabs⟩ : ∃ (s' : Fin 2) (c : ℝ),
      ((Def46.FtOm_torqueCurv R p.N (pieceFam Pr p R Nprev i) i).g l s =
        fun t x ↦ c * ((piece Pr p R Nprev i).th.g l s' t x * hfun t x)) ∧ |c| = κ * (p.N * l) := by
    obtain ⟨hk0, -, -⟩ := hG.kappa
    rcases hs01 with rfl | rfl
    · refine ⟨1, κ * (p.N * l), ?_, by rw [abs_of_nonneg (by positivity)]⟩
      funext t x
      rw [hhfun]
      simp [Def46.FtOm_torqueCurv, hZ, requad, Fin.sum_univ_two]
      ring
    · refine ⟨0, -(κ * (p.N * l)), ?_, by rw [abs_neg, abs_of_nonneg (by positivity)]⟩
      funext t x
      rw [hhfun]
      simp [Def46.FtOm_torqueCurv, hZ, requad, Fin.sum_univ_two]
      ring
  rw [hcoef]
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → R2 → ℝ, g = (piece Pr p R Nprev i).th.g l s' := ⟨_, rfl⟩
  rw [← hgdef]
  have hgJ : EnvSmooth (Icc B.tIn B.τ) g := hgdef ▸ (hJ p hβ hpN3 R K Nprev hG hS i hi l s').1
  have hpd : ∀ (f : R2 → ℝ) (x : R2), pd 0 f x = iteratedPartialDeriv [0] f x := fun f x ↦ rfl
  obtain ⟨hX1, hX2⟩ := Kit.iterPartial_slice_contDiffOn R.X B.tIn B.τ hXj [0]
  have hX0 : ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv [0] (R.X s) 0) (Icc B.tIn B.τ) := hX2 1 0
  have hhJ : EnvSmooth (Icc B.tIn B.τ) hfun := by
    rw [hhfun]
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd 0 (R.X z.1) z.2 - pd 0 (R.X z.1) 0)
        (Icc B.tIn B.τ ×ˢ univ)
    simp only [hpd]
    exact hX1.sub (hX0.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1)
  have hFJ : EnvSmooth (Icc B.tIn B.τ) (fun t x ↦ c * (g t x * hfun t x)) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ c * (g z.1 z.2 * hfun z.1 z.2)) (Icc B.tIn B.τ ×ˢ univ)
    exact contDiffOn_const.mul (hgJ.mul hhJ)
  refine ⟨hFJ, fun t ht ↦ ?_⟩
  set ℓ' := p.gammaStar * p.ell with hℓ'
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold LayerParams.gammaStar
    have h1 := hG.psi0_pos; have h2 := hG.psi0_le
    rw [le_div_iff₀ h1]; linarith
  have hγpos : 0 < p.gammaStar := by linarith
  have hℓpos : 0 < p.ell := p.ell_pos
  have hℓ'pos : 0 < ℓ' := by positivity
  have hγg : p.gammaStar ≤ Lg ^ Cg := hgauge ▸ hG.gammaStar
  have hℓ'1 : ℓ' ≤ 1 := by
    have h1 := hN₄ p.N hpN4 (hβ ▸ p.β_pos)
    rw [one_mul, ← hβ] at h1
    have h2 : p.ell = p.N ^ (-(2 * p.β)) := rfl
    have h3 : p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) = 1 := by cas
    calc ℓ' = p.gammaStar * p.N ^ (-(2 * p.β)) := by rw [hℓ', h2]
      _ ≤ p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) :=
          mul_le_mul_of_nonneg_right (hγg.trans h1) (Real.rpow_nonneg hNpos.le _)
      _ = 1 := h3
  obtain ⟨Ga, hGa⟩ : ∃ Ga : ℕ → R2 → ℝ, Ga = fun a y ↦
      iteratedDerivWithin a (fun s₁ ↦ g s₁ y) (Icc B.tIn B.τ) t :=
    ⟨_, rfl⟩
  obtain ⟨Hb, hHb⟩ : ∃ Hb : ℕ → R2 → ℝ, Hb = fun b y ↦
      iteratedDerivWithin b (fun s₁ ↦ hfun s₁ y) (Icc B.tIn B.τ) t :=
    ⟨_, rfl⟩
  have hGas : ∀ a, ContDiff ℝ ∞ (Ga a) := fun a ↦ by
    rw [hGa]; exact timeRows_mul_fun_aux_xsmooth hab g hgJ a t ht
  have hHbs : ∀ b, ContDiff ℝ ∞ (Hb b) := fun b ↦ by
    rw [hHb]; exact timeRows_mul_fun_aux_xsmooth hab hfun hhJ b t ht
  have hGev : ∀ b ≤ n, ∀ y : R2, iteratedDerivWithin b (fun s' ↦ R.X s' y) (Icc B.tIn B.τ) t =
      Analysis.Poly.eval (iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t) y :=
    fun b hb ↦ (hXnode b (by omega) t ht).1
  obtain ⟨AX, hAX⟩ : ∃ AX : ℝ, AX = rowG c₂ n * K.P ^ M₀ * p.gauge Cg ^ 2 := ⟨_, rfl⟩
  have hAX0 : 0 ≤ AX := by rw [hAX]; positivity
  have hGcoef : ∀ b ≤ n, ∀ ij : Analysis.Idx p.M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 →
      |iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t ij| ≤ AX * (2 * Lr) ^ b := by
    intro b hb ij hij
    refine (hXsp b (by omega) t ht ij).trans ?_
    have h1 : rowG c₂ b ≤ rowG c₂ n := timeRows_ampGen_aux_rowG_le hc₂ hb
    have h2 : (L + K.P ^ 2) ^ b ≤ (2 * Lr) ^ b := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [hBT.P2_le]
    have h3 : K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) ≤ K.P ^ M₀ :=
      pow_le_pow_right₀ hP1 (by have := ij.property; omega)
    calc rowG c₂ b * (L + K.P ^ 2) ^ b * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) -
        1) * p.gauge Cg ^ 2
        ≤ rowG c₂ n * (2 * Lr) ^ b * K.P ^ M₀ * p.gauge Cg ^ 2 := by gcongr
      _ = AX * (2 * Lr) ^ b := by rw [hAX]; ring
  have hGeven : ∀ b ≤ n, ∀ ij : Analysis.Idx p.M, Even ((ij.val.1 : ℕ) + ij.val.2) →
      iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t ij = 0 := by
    intro b _ ij hev
    have hproj : iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t ij =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Analysis.Idx p.M ↦ ℝ) ij)
          (iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t) := rfl
    rw [hproj, ← timeRows_Xt_aux_clm _ ((hXtC t ht).of_le (by exact_mod_cast le_top)) hU ht]
    have hzero : EqOn (fun s₁ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Analysis.Idx p.M ↦ ℝ) ij) (R.Xt s₁))
        (fun _ ↦ (0 : ℝ)) (Icc B.tIn B.τ) := by
      intro s₁ hs₁
      have := congrFun (Xt_homog_even_eq_zero R hS.wf s₁ hs₁ _ hev) ij
      simpa [Analysis.Poly.homog] using this
    rw [iteratedDerivWithin_congr hzero ht, iteratedDerivWithin_const]
    split_ifs <;> simp
  have hdt : ∀ b ≤ n, Hb b =
      iteratedPartialDeriv [0] (fun x ↦
        Analysis.Poly.eval (iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t) x -
        Analysis.taylorTrunc 1 (Analysis.Poly.eval (iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t))
          x) := by
    intro b hb
    obtain ⟨Gb, hGb⟩ : ∃ Gb : Analysis.Poly p.M, Gb =
        iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t :=
      ⟨_, rfl⟩
    rw [← hGb]
    have hev : (fun y ↦ iteratedDerivWithin b (fun s' ↦ R.X s' y) (Icc B.tIn B.τ) t) =
        Analysis.Poly.eval Gb := by
      cas
    have hD : Differentiable ℝ (Analysis.Poly.eval Gb) := Analysis.R10_propagator_aux1 _
    have hDT : Differentiable ℝ (Analysis.taylorTrunc 1 (Analysis.Poly.eval Gb)) := by
      rw [Analysis.taylorTrunc_eq_sum_monom]
      exact Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦
        (Analysis.monom_differentiable _ _).const_mul _
    rw [hHb]
    funext x
    have hcx : ContDiffWithinAt ℝ (b : ℕ) (fun s₁ ↦ iteratedPartialDeriv [0] (R.X s₁) x)
        (Icc B.tIn B.τ) t :=
      ((timeRows_mul_fun_aux_tslice hab (fun s₁ y ↦
        iteratedPartialDeriv [0] (R.X s₁) y) hX1 x) t ht).of_le
        (by exact_mod_cast le_top)
    have hc0 : ContDiffWithinAt ℝ (b : ℕ) (fun s₁ ↦ iteratedPartialDeriv [0] (R.X s₁) 0)
        (Icc B.tIn B.τ) t :=
      (hX0 t ht).of_le (by exact_mod_cast le_top)
    have hsplit : (fun s₁ ↦ hfun s₁ x) =
        (fun s₁ ↦ iteratedPartialDeriv [0] (R.X s₁) x) -
          (fun s₁ ↦ iteratedPartialDeriv [0] (R.X s₁) 0) := by
      funext s₁; rw [hhfun]; rfl
    change iteratedDerivWithin b (fun s₁ ↦ hfun s₁ x) (Icc B.tIn B.τ) t = _
    rw [hsplit, iteratedDerivWithin_sub ht hU hcx hc0,
      timeRows_Xt_aux_comm hab [0] R.X hXj b t ht x,
        timeRows_Xt_aux_comm hab [0] R.X hXj b t ht 0, hev]
    change ∂[0] (Analysis.Poly.eval Gb) x - ∂[0] (Analysis.Poly.eval Gb) 0 =
      ∂[0] (fun x ↦ Analysis.Poly.eval Gb x - Analysis.taylorTrunc 1 (Analysis.Poly.eval Gb) x) x
    have : (fun x ↦ Analysis.Poly.eval Gb x - Analysis.taylorTrunc 1 (Analysis.Poly.eval Gb) x) =
        fun x ↦ Analysis.Poly.eval Gb x +
          (-1) * Analysis.taylorTrunc 1 (Analysis.Poly.eval Gb) x := by
      funext y; ring
    rw [this, Analysis.partialDeriv_add hD (hDT.const_mul _), Analysis.partialDeriv_const_mul]
    beta_reduce
    rw [Analysis.partialDeriv_taylorTrunc_one]
    ring
  have hB : ∀ b ≤ n, ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (Hb b) y| ≤
          K0 * (AX * (2 * Lr) ^ b) * ℓ' ^ (max (2 - v.length) 0) := by
    intro b hb v _ y hy
    have hΘb : 0 ≤ AX * (2 * Lr) ^ b := by positivity
    rw [hdt b hb, ← Analysis.iterPartial_append]
    rcases Nat.lt_or_ge (p.M + 2) (v.length + 1) with hbig | hsmall
    · obtain ⟨-, hRvan⟩ := poly_sub_linear_high_deriv_eq_zero
          (iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t)
      rw [hRvan (v ++ [0]) (by simp; omega) y, abs_zero]; positivity
    · have hyn : ‖y‖ ≤ 2 * ℓ' := by
        have : dist y 0 < 2 * ℓ' := hy
        rw [dist_zero_right] at this
        exact this.le
      have h := timeRows_rowOm_torqueCurv_auxBall (iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t)
        (AX * (2 * Lr) ^ b) ℓ' hΘb hℓ'pos hℓ'1 (hGcoef b hb) (hGeven b hb) (v ++ [0])
        (max (2 - v.length) 0) (by rw [List.length_append, List.length_singleton]; omega) y hyn
      refine h.trans (le_of_eq ?_)
      have hcast : ((p.M : ℕ) : ℝ) = (M₀ : ℝ) := by rw [hMp]
      rw [hK0, hcast, hMp]
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R i t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : ∀ a : ℕ, 0 < lamPow p a := fun a ↦ by
    unfold lamPow; exact Real.rpow_pos_of_pos hNpos _
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = |C₀| * Lg ^ C₀ * envScale p R i t := ⟨_, rfl⟩
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  have hAg : ∀ a ≤ n, ∀ u : List (Fin 2), u.length ≤ k → ∀ y,
      |iteratedPartialDeriv u (Ga a) y| ≤ A0 * Lr ^ a * lamPow p (u.length + a) := by
    intro a ha u hu y
    have h1 := (hE i hi le_rfl a ha u.length (by omega) t ht l s').1
    rw [← hgdef] at h1
    simp only at h1
    have h2 : Analysis.cnorm u.length (Ga a) ≤
        ENNReal.ofReal (A0 * Lr ^ a * lamPow p (u.length + a)) := by
      rw [hGa]
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hA0]
      have : 0 ≤ Lg ^ C₀ * Lr ^ a * envScale p R i t * lamPow p (u.length + a) := by
        have := hlam (u.length + a); positivity
      calc C₀ * Real.log p.N ^ C₀ * Lr ^ a * envScale p R i t * lamPow p (u.length + a)
          = C₀ * (Lg ^ C₀ * Lr ^ a * envScale p R i t * lamPow p (u.length + a)) := by
            rw [hLg]; ring
        _ ≤ |C₀| * (Lg ^ C₀ * Lr ^ a * envScale p R i t * lamPow p (u.length + a)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) this
        _ = _ := by ring
    exact Analysis.abs_iterPartial_le_of_cnorm_le
        (by have := hlam (u.length + a); positivity) h2 u le_rfl y
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hscale : ∀ a k' : ℕ, k' ≤ 2 → a + 2 ≤ k + n + k' →
      lamPow p a * ℓ' ^ k' ≤ p.gammaStar ^ 2 * (lamPow p (k + n) * p.N ^ (-(4 * p.β))) := by
    intro a k' hk2 hak
    have hkab : (a : ℝ) + 2 ≤ ((k + n : ℕ) : ℝ) + k' := by exact_mod_cast hak
    have hℓk : ℓ' ^ k' = p.gammaStar ^ k' * p.N ^ (-(2 * p.β) * k') := by
      rw [hℓ', mul_pow]; unfold LayerParams.ell
      rw [← Real.rpow_natCast (p.N ^ (-(2 * p.β))) k', ← Real.rpow_mul hNpos.le]
    rw [hℓk]
    unfold lamPow
    have hβ0 : 0 < p.β := p.β_pos
    calc p.N ^ (2 * p.β * a) * (p.gammaStar ^ k' * p.N ^ (-(2 * p.β) * k'))
        = p.gammaStar ^ k' * p.N ^ (2 * p.β * a + -(2 * p.β) * k') := by
          rw [Real.rpow_add hNpos]; ring
      _ ≤ p.gammaStar ^ 2 * p.N ^ (2 * p.β * ((k + n : ℕ) : ℝ) + -(4 * p.β)) := by
          apply mul_le_mul (pow_le_pow_right₀ hγ1 hk2) _ (Real.rpow_nonneg hNpos.le _)
              (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le hN1
          nlinarith
      _ = p.gammaStar ^ 2 * (p.N ^ (2 * p.β * ((k + n : ℕ) : ℝ)) * p.N ^ (-(4 * p.β))) := by cas
  have hscale2 : ∀ a b : ℕ, a + b = n → Lr ^ a * (2 * Lr) ^ b ≤ 2 ^ n * Lr ^ n := by
    intro a b habn
    rw [← habn, mul_pow, pow_add, pow_add]
    have hb2 : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    have h0 : 0 ≤ 2 ^ b * (Lr ^ a * Lr ^ b) := by positivity
    calc Lr ^ a * (2 ^ b * Lr ^ b) = 1 * (2 ^ b * (Lr ^ a * Lr ^ b)) := by ring
      _ ≤ 2 ^ a * (2 ^ b * (Lr ^ a * Lr ^ b)) := mul_le_mul_of_nonneg_right hb2 h0
      _ = 2 ^ a * 2 ^ b * (Lr ^ a * Lr ^ b) := by ring
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ,
      Mb =
        A0 * K0 * AX * (p.gammaStar ^ 2 *
          (lamPow p (k + n) * p.N ^ (-(4 * p.β))) * (2 ^ n * Lr ^ n)) := ⟨_, rfl⟩
  have hN4β : 0 < p.N ^ (-(4 * p.β)) := Real.rpow_pos_of_pos hNpos _
  have hMb0 : 0 ≤ Mb := by rw [hMb]; have := hlam (k + n); positivity
  have hsuppg : ∀ s₁ ∈ Icc B.tIn B.τ, tsupport (g s₁) ⊆ Metric.ball (0 : R2) ℓ' := by
    intro s₁ hs₁
    obtain ⟨hsupp1, hsupp2⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS s₁ hs₁
    rw [hgdef]; exact (hsupp1 i hi l s').1.trans hsupp2
  have hclos : closure (Metric.ball (0 : R2) ℓ') ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  have hLeib :
      (fun x ↦ iteratedDerivWithin n (fun s₁ ↦ c * (g s₁ x * hfun s₁ x)) (Icc B.tIn B.τ) t) =
      fun x ↦ c * ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * (Ga a x * Hb (n - a) x) := by
    funext x
    have hgx : ContDiffWithinAt ℝ (n : ℕ) (fun s₁ ↦ g s₁ x) (Icc B.tIn B.τ) t :=
      ((timeRows_mul_fun_aux_tslice hab g hgJ x) t ht).of_le (by exact_mod_cast le_top)
    have hhx : ContDiffWithinAt ℝ (n : ℕ) (fun s₁ ↦ hfun s₁ x) (Icc B.tIn B.τ) t :=
      ((timeRows_mul_fun_aux_tslice hab hfun hhJ x) t ht).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_const_mul ht hU c (hgx.mul hhx)]
    have hfg : (fun s₁ ↦ g s₁ x * hfun s₁ x) = (fun s₁ ↦ g s₁ x) * (fun s₁ ↦ hfun s₁ x) := rfl
    rw [hfg, iteratedDerivWithin_mul ht hU hgx hhx]
    simp only [hGa, hHb]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  change Analysis.cnorm k (fun x ↦
      iteratedDerivWithin n (fun s₁ ↦ c * (g s₁ x * hfun s₁ x)) (Icc B.tIn B.τ) t) ≤ _
  rw [hLeib]
  have hsum : Analysis.cnorm k (fun x ↦ ∑ a ∈ Finset.range (n + 1),
      (n.choose a : ℝ) * (Ga a x * Hb (n - a) x)) ≤
      ENNReal.ofReal (2 ^ n * (2 ^ k * Mb)) := by
    refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
    have hterm_s : ∀ a ∈ Finset.range (n + 1),
        ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (n.choose a : ℝ) * (Ga a y * Hb (n - a) y)) :=
      fun a _ ↦ contDiff_const.mul ((hGas a).mul (hHbs (n - a)))
    rw [Analysis.iterPartial_finset_sum _ _ hterm_s w]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ a ∈ Finset.range (n + 1),
        |iteratedPartialDeriv w (fun y ↦ (n.choose a : ℝ) * (Ga a y * Hb (n - a) y)) x| ≤
            (n.choose a : ℝ) * (2 ^ k * Mb) := by
      intro a ha
      have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      rw [Analysis.iterPartial_const_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      by_cases hx : x ∈ Metric.ball (0 : R2) (2 * ℓ')
      · have hL := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod
            (Metric.ball (0 : R2) (2 * ℓ')) w (Ga a)
            (Hb (n - a)) Mb
          ((hGas a).of_le (by exact_mod_cast le_top))
            ((hHbs (n - a)).of_le (by exact_mod_cast le_top)) ?_ x hx
        · exact hL.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) hMb0)
        intro u v huv y hy
        have h1 := hAg a ha' u (by omega) y
        have h2 := hB (n - a) (by omega) v (by omega) y hy
        refine (mul_le_mul h1 h2 (abs_nonneg _)
            (by have := hlam (u.length + a); positivity)).trans ?_
        have hs1 := hscale (u.length + a) (max (2 - v.length) 0) (by omega) (by omega)
        have hs2 := hscale2 a (n - a) (by omega)
        have hs12 := mul_le_mul hs1 hs2 (by positivity) (by have := hlam (k + n); positivity)
        calc A0 * Lr ^ a * lamPow p (u.length + a) * (K0 * (AX * (2 * Lr) ^ (n - a)) * ℓ' ^
            (max (2 - v.length) 0))
            = A0 * K0 * AX * ((lamPow p (u.length + a) * ℓ' ^ (max (2 - v.length) 0)) *
              (Lr ^ a * (2 * Lr) ^ (n - a))) := by
              linarith
          _ ≤ A0 * K0 * AX *
              ((p.gammaStar ^ 2 * (lamPow p (k + n) * p.N ^ (-(4 * p.β)))) * (2 ^ n * Lr ^ n)) :=
              mul_le_mul_of_nonneg_left hs12 (by positivity)
          _ = Mb := by rw [hMb]
      · have hx' : x ∉ closure (Metric.ball (0 : R2) ℓ') := fun h ↦ hx (hclos h)
        have hcomm : (fun y ↦ Ga a y * Hb (n - a) y) =
            fun y ↦ Hb (n - a) y * iteratedDerivWithin a (fun s₁ ↦ g s₁ y) (Icc B.tIn B.τ) t := by
          funext y; rw [hGa]; ring
        rw [hcomm, timeRows_smulFun_aux_vanish g hsuppg (Hb (n - a)) a ht w hx', abs_zero]
        positivity
    calc ∑ a ∈ Finset.range (n + 1),
          |iteratedPartialDeriv w (fun y ↦ (n.choose a : ℝ) * (Ga a y * Hb (n - a) y)) x|
        ≤ ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * (2 ^ k * Mb) := Finset.sum_le_sum hterm
      _ = (∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ)) * (2 ^ k * Mb) := by rw [Finset.sum_mul]
      _ = 2 ^ n * (2 ^ k * Mb) := by
          congr 1
          rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  have h2kM : (0 : ℝ) ≤ 2 ^ n * (2 ^ k * Mb) :=
    mul_nonneg (pow_nonneg (by norm_num) n) (mul_nonneg (pow_nonneg (by norm_num) k) hMb0)
  refine (cnorm_const_mul_le_of_le h2kM hsum c).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hcabs]
  obtain ⟨hk0, hk1, -⟩ := hG.kappa
  obtain ⟨hA1, hA2⟩ := hG.Aflat
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  rw [hν]
  exact timeRows_rowOm_torqueCurv_auxGauge l hgauge hk0 hk1 hA1 hA2 hlog hP0.le hG.P
      hγpos.le hG.gammaStar
    hK00 hrowG0 hAX hQ₁ hCdef hA0 hMb henv (pow_nonneg hLr0 n) (hlam (k + n)).le hN4β.le hNpos.le

/-- Time rows of the envelope torque row of the vorticity error, the time version of
`exists_cnorm_ftOm_torqueEnv_le`. Under the time envelope bounds of pieces `1` to `i` with rate
`L + bbar σ`, every coefficient of `FtOm_torqueEnv` of piece `i` on harmonic `l` is jointly smooth,
and its `n`-th time derivative is at most
`ν l C (log N)^C (L + bbar σ)^n envScale_i(t) N^(2β(k + n)) N^(-1 + 2β)` in `C^k`. -/
theorem timeRows_rowOm_torqueEnv (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (i n k : ℕ), 1 ≤ i → ∀ (C₀ : ℝ), ∃ C : ℝ, ∀ (p : LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → n ≤ j →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      i ≤ p.M →
      (∀ (i' : ℕ), 1 ≤ i' → i' ≤ i → ∀ n' ≤ n, ∀ k' ≤ k + 2 * p.M + 3, ∀ t ∈ Icc B.tIn B.τ,
        EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C₀) (L + bbar * B.sigma κ) i' n' k' t) →
      ∀ (l : ℕ) (s : Fin 2),
        EnvSmooth (Icc B.tIn B.τ) ((Def46.FtOm_torqueEnv R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
        ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
              (fun s' ↦ (Def46.FtOm_torqueEnv R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
                (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (B.nu κ p.N * l *
              (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
              lamPow p (k + n) * p.N ^ (-1 + 2 * p.β))) := by
  obtain ⟨N₁, hJ⟩ := piece_jointSmooth Pr β Cg
  refine ⟨N₁, fun i n k hi C₀ ↦ ⟨|C₀| + |Cg| + 1, ?_⟩⟩
  intro p hβ hN κ B R K Nprev hG hS hA j L hBg _ _ bbar hbbar _ hiM hE l s
  obtain ⟨hNpos, hlog, hgpos, _⟩ := gauge_basic_bounds p hG
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  set C : ℝ := |C₀| + |Cg| + 1
  have hC1 : 1 ≤ C := by have := abs_nonneg C₀; have := abs_nonneg Cg; linarith
  have hZ : pieceFam Pr p R Nprev i i = piece Pr p R Nprev i :=
    (pieceFam_stable Pr p R Nprev i i).1 le_rfl
  have hJth : ∀ (l' : ℕ) (q : Fin 2), ContDiffOn ℝ ∞
      (Function.uncurry ((pieceFam Pr p R Nprev i i).th.g l' q)) (Icc B.tIn B.τ ×ˢ univ) := by
    intro l' q; rw [hZ]; exact (hJ p hβ hN R K Nprev hG hS i hi l' q).1
  have hsmF := piece_jointSmooth_auxTqE R hwf p.N hJth l s
  refine ⟨hsmF, fun t ht ↦ ?_⟩
  have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (piece Pr p R Nprev i).th.g l s z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) :=
    (hJ p hβ hN R K Nprev hG hS i hi l s).1
  have hcoef : ∀ s', (Def46.FtOm_torqueEnv R p.N (pieceFam Pr p R Nprev i) i).g l s s' =
      fun x ↦ (-κ) * ∂[0] ((piece Pr p R Nprev i).th.g l s s') x := by
    intro s'; funext x
    simp only [Def46.FtOm_torqueEnv, hZ, Fin.sum_univ_two, requad, Fin.isValue, ite_true,
      show ((1 : Fin 2) = 0) = False by decide, ite_false]
    fin_cases s <;> simp [pd, PDE.partialDeriv, e]
  have hfun : (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ (Def46.FtOm_torqueEnv R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
        (Icc B.tIn B.τ) t) =
      fun x ↦ (-κ) * PDE.partialDeriv 0
        (fun y ↦ iteratedDerivWithin n (fun s' ↦
          (piece Pr p R Nprev i).th.g l s s' y) (Icc B.tIn B.τ) t) x := by
    funext x
    simp only [hcoef]
    rw [iteratedDerivWithin_const_mul_field]
    congr 1
    exact timeRows_Xt_aux_comm hab [0] _ hsm n t ht x
  rw [hfun]
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R i t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : 0 < lamPow p (k + n) := by unfold lamPow; exact Real.rpow_pos_of_pos hNpos _
  have hlam1 : lamPow p (k + 1 + n) = lamPow p (k + n) * p.N ^ (2 * p.β) := by
    unfold lamPow
    rw [← Real.rpow_add hNpos]; congr 1; push_cast; ring
  have hLr : 0 ≤ L + bbar * B.sigma κ :=
    add_nonneg ((sq_nonneg K.P).trans hBg.P2_le) (mul_nonneg hbbar (Real.sqrt_nonneg _))
  obtain ⟨hk0, hk1, _⟩ := hG.kappa
  obtain ⟨hA1, hA2⟩ := hG.Aflat
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have hg0 : ∀ s', (piece Pr p R Nprev i).th.g 0 s s' = fun _ ↦ 0 :=
      fun s' ↦ (piece_bands Pr p R Nprev i hi).2.2.2.2.1 s s'
    have hz : (fun x ↦ (-κ) * PDE.partialDeriv 0
        (fun y ↦ iteratedDerivWithin n (fun s' ↦
          (piece Pr p R Nprev i).th.g 0 s s' y) (Icc B.tIn B.τ) t) x) =
        fun _ ↦ (0 : ℝ) := by cas
    rw [hz]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    exact Analysis.cnorm_zero_le k _ le_rfl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
  set X : ℝ := Real.log p.N ^ C₀ * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
      lamPow p (k + 1 + n) with hX
  have hX0 : 0 ≤ X := by
    have : 0 < Real.log p.N ^ C₀ := Real.rpow_pos_of_pos (by linarith) _
    have : 0 < lamPow p (k + 1 + n) := by unfold lamPow; exact Real.rpow_pos_of_pos hNpos _
    positivity
  have hEnv := (hE i hi le_rfl n le_rfl (k + 1) (by omega) t ht l s).1
  have hEnv' : Analysis.cnorm (k + 1)
      (fun y ↦ iteratedDerivWithin n (fun s' ↦
        (piece Pr p R Nprev i).th.g l s s' y) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (max (C₀ * X) 0) := by
    refine hEnv.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hX]; refine le_trans (le_of_eq ?_) (le_max_left _ _); ring
  refine (cnorm_const_mul_partial_le (le_max_right _ _) hEnv' (-κ) 0).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_neg, abs_of_pos hk0]
  have hmax : max (C₀ * X) 0 ≤ |C₀| * X := by
    refine max_le ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hX0
  have hL := hlog
  set Lg := Real.log p.N
  have hLpos : 0 < Lg := by linarith
  have hpow1 : Lg ^ C₀ * Lg ^ Cg ≤ Lg ^ C := by
    rw [← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL (by grind)
  have hgauge : p.gauge Cg = Lg ^ Cg := rfl
  have hsqrt : Real.sqrt κ * Real.sqrt B.Aflat ≤ p.gauge Cg := by
    rw [← Real.sqrt_mul hk0.le]
    calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) :=
          Real.sqrt_le_sqrt (mul_le_mul hk1 hA2 (by linarith) hgpos.le)
      _ = p.gauge Cg := Real.sqrt_mul_self hgpos.le
  have hApos : 0 < B.Aflat := by linarith
  have hsA : 0 < Real.sqrt B.Aflat := Real.sqrt_pos.mpr hApos
  have hNrw : p.N * p.N ^ (-1 + 2 * p.β) = p.N ^ (2 * p.β) := by
    rw [show (-1 + 2 * p.β) = (2 * p.β) + (-1 : ℝ) by ring, Real.rpow_add hNpos, Real.rpow_neg_one]
    field_simp
  have hkey : κ * (|C₀| * (Lg ^ C₀)) ≤ Real.sqrt (κ / B.Aflat) * l * (C * Lg ^ C) := by
    rw [Real.sqrt_div hk0.le]
    have h1 : Real.sqrt κ * Real.sqrt B.Aflat * (|C₀| * Lg ^ C₀) ≤ 1 * (C * Lg ^ C) := by
      calc Real.sqrt κ * Real.sqrt B.Aflat * (|C₀| * Lg ^ C₀)
          ≤ Lg ^ Cg * (C * Lg ^ C₀) := by
            apply mul_le_mul (hgauge ▸ hsqrt) ?_ (by positivity) (Real.rpow_nonneg hLpos.le _)
            exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Cg])
                (Real.rpow_nonneg hLpos.le _)
        _ = C * (Lg ^ C₀ * Lg ^ Cg) := by ring
        _ ≤ C * Lg ^ C := mul_le_mul_of_nonneg_left hpow1 (by linarith)
        _ = 1 * (C * Lg ^ C) := by ring
    have h2 : 1 * (C * Lg ^ C) ≤ l * (C * Lg ^ C) := by
      apply mul_le_mul_of_nonneg_right hl1
      exact mul_nonneg (by linarith) (Real.rpow_nonneg hLpos.le _)
    have h3 := h1.trans h2
    have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hk0.le
    have eq1 : κ * (|C₀| * Lg ^ C₀) =
        (Real.sqrt κ * Real.sqrt B.Aflat * (|C₀| * Lg ^ C₀)) *
          (Real.sqrt κ / Real.sqrt B.Aflat) := by
      grind
    have eq2 : Real.sqrt κ / Real.sqrt B.Aflat * l * (C * Lg ^ C) =
        (l * (C * Lg ^ C)) * (Real.sqrt κ / Real.sqrt B.Aflat) := by ring
    rw [eq1, eq2]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  calc κ * max (C₀ * X) 0 ≤ κ * (|C₀| * X) := mul_le_mul_of_nonneg_left hmax hk0.le
    _ = κ * (|C₀| * Lg ^ C₀) *
        (((L + bbar * B.sigma κ) ^ n * envScale p R i t) * lamPow p (k + n) * p.N ^ (2 * p.β)) := by
        grind
    _ ≤ (Real.sqrt (κ / B.Aflat) * l * (C * Lg ^ C)) *
        (((L + bbar * B.sigma κ) ^ n * envScale p R i t) * lamPow p (k + n) * p.N ^ (2 * p.β)) :=
        mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = B.nu κ p.N * l * (C * Lg ^ C * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
        lamPow p (k + n) *
        p.N ^ (-1 + 2 * p.β)) := by grind

end Layer
end BoussinesqBlowup
