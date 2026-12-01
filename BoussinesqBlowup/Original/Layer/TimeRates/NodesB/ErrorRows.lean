/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Layer.TimeRates.NodesB.ErrorRows.Products

/-!
# Node rows of the error a piece passes on

Bounds the time derivatives at the node of every row of the error `Ftilde` that a piece passes on
(`nodeRowsFt_all`). The temperature error `FtTh` is the sum of its quadratic, Taylor, frozen and
transport rows (`nodeRowsFt_all_aux_th`), the vorticity error `trigToOm FtOmTrig` adds the two
torque rows (`nodeRowsFt_all_aux_om`), and the arithmetic lemmas `nodeRowsFt_all_aux_poly*` absorb
the polynomial constants into one power of the gauge. The node rows of products of presentations,
the frozen wave rows and the quadratic rows are in
`BoussinesqBlowup.Layer.TimeRates.NodesB.ErrorRows.Products`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

/-- The arithmetic of the whole temperature error at the node: the bound of `nodeRowsFt_all_aux_th`
is at most `2000 c'^12 (LB + 1)³ tn nr Cc A³ G⁵` times `E = En N^(-2β)`. -/
private theorem nodeRowsFt_all_aux_absTh
    {N β A Cc lam ΛP Λs En E ν aZt aZωt aSθ aSω ξ KP G c' LB nr tn : ℝ}
    (hN1 : 1 ≤ N) (hβ : 0 < β) (hβ1 : β ≤ 1 / 80) (hA1 : 1 ≤ A) (hCc1 : 1 ≤ Cc) (hc'1 : 1 ≤ c')
    (hlam : lam = N ^ (2 * β)) (hΛP : ΛP = A * lam) (hΛN : ΛP ≤ N) (hΛs : Λs = Cc * ΛP)
    (hEn0 : 0 ≤ En) (hE : E = En * N ^ (-(2 * β)))
    (haZ : aZt = A * En) (haZω : aZωt = ν * tn * aZt) (htn : 1 ≤ tn) (hν0 : 0 ≤ ν) (hνG : ν ≤ N * G)
    (haSθ : aSθ = nr * (A * (2 * N ^ (-1 + β)))) (hnr : 1 ≤ nr) (haSω : aSω = ν * (2 * tn) * aSθ)
    (hξ0 : 0 ≤ ξ) (hξG : ξ ≤ G) (hKP1 : 1 ≤ KP) (hKPG : KP ≤ G) (hG1 : 1 ≤ G) (hLB : 1 ≤ LB) :
    (4 * (LB + 1) * (LB + 1) * (3 * c' ^ 6 *
        ((Cc * N⁻¹ * aZωt) * (aSθ * ΛP) + (Cc * N⁻¹ * (ΛP * N⁻¹) * aZωt) *
          (aSθ * (ΛP + 3 * c' ^ 6 * N * LB * ξ)) +
          ((Cc * N⁻¹ * aSω) * (aZt * ΛP) + (Cc * N⁻¹ * (ΛP * N⁻¹) * aSω) *
            (aZt * (ΛP + 3 * c' ^ 6 * N * LB * ξ))))))
      + 2 * (3 * c' ^ 6 * ((2 * KP ^ 2 * (KP / Λs) ^ 1) * (Cc * N⁻¹ * aZωt)))
      + 2 *
        (3 * c' ^ 6 * (KP ^ 2 * (3 * c' ^ 6 * (((Cc * N⁻¹) * (Cc / Λs) ^ 2) * aZωt) +
          Cc * N⁻¹ * (ΛP * N⁻¹) * aZωt)))
      + 2 * (3 * c' ^ 6 * ((2 * KP * (KP / Λs) ^ 2) * (aZt * ΛP)))
    ≤ (2000 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3 * G ^ 5) * E := by
  have hN0 : 0 < N := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hlam1 : 1 ≤ lam := by rw [hlam]; exact Real.one_le_rpow hN1 (by positivity)
  have hlam0 : 0 < lam := by linarith
  have hΛP1 : 1 ≤ ΛP := by rw [hΛP]; exact one_le_mul_of_one_le_of_one_le hA1 hlam1
  have hΛP0 : 0 < ΛP := by linarith
  have hΛs0 : 0 < Λs := by rw [hΛs]; positivity
  have hEn : En = E * lam := by
    rw [hE, hlam, mul_assoc, ← Real.rpow_add hN0, show -(2 * β) + 2 * β = 0 by ring,
        Real.rpow_zero, mul_one]
  have hE0 : 0 ≤ E := by rw [hE]; exact mul_nonneg hEn0 (Real.rpow_nonneg hN0.le _)
  have hνN : ν * N⁻¹ ≤ G := by rw [mul_inv_le_iff₀ hN0]; linarith
  have hl4 : lam * lam * N⁻¹ ≤ 1 := by
    rw [hlam, ← Real.rpow_add hN0, ← Real.rpow_neg_one, ← Real.rpow_add hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hCcΛs : Cc / Λs = ΛP⁻¹ := by rw [hΛs]; field_simp
  have hΛsinv : Λs⁻¹ ≤ lam⁻¹ := by
    rw [hΛs, hΛP]; exact inv_anti₀ hlam0
        (by nlinarith [mul_nonneg (by linarith : 0 ≤ Cc - 1) hA0, hlam0.le])
  have hΛPinv : ΛP⁻¹ ≤ lam⁻¹ := by
    rw [hΛP]; exact inv_anti₀ hlam0 (le_mul_of_one_le_left hlam0.le hA1)
  have hlaminv : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam1
  have hquad := nodeRowsFt_all_aux_absThQ hN1 hβ hβ1 hA1 hCc1 hc'1 hlam hΛP hΛN hEn0 hE haZ haZω htn
      hνG haSθ hnr haSω
    hξ0 hξG hKP1 hKPG hLB
  subst haZω haSω
  subst haZ haSθ
  have hS5 : 2 * (3 * c' ^ 6 * ((2 * KP ^ 2 * (KP / Λs) ^ 1) * (Cc * N⁻¹ * (ν * tn * (A * En))))) ≤
      (12 * c' ^ 6 * G ^ 4 * Cc * tn * A) * E := by
    rw [pow_one, hEn, div_eq_mul_inv]
    have h1 : KP * Λs⁻¹ * lam ≤ G * 1 := by
      calc KP * Λs⁻¹ * lam ≤ G * lam⁻¹ * lam := by gcongr
        _ = G * 1 := by rw [mul_assoc, inv_mul_cancel₀ hlam0.ne']
    calc 2 * (3 * c' ^ 6 * (2 * KP ^ 2 * (KP * Λs⁻¹) * (Cc * N⁻¹ * (ν * tn * (A * (E * lam))))))
        = (12 * c' ^ 6 * Cc * tn * A) * (KP ^ 2 * ((ν * N⁻¹) * ((KP * Λs⁻¹ * lam) * E))) := by ring
      _ ≤ (12 * c' ^ 6 * Cc * tn * A) * (G ^ 2 * (G * ((G * 1) * E))) := by
          have : 0 ≤ KP * Λs⁻¹ * lam := by positivity
          gcongr
      _ = _ := by ring
  have hS6 :
      2 *
      (3 * c' ^ 6 *
        (KP ^ 2 * (3 * c' ^ 6 * (((Cc * N⁻¹) * (Cc / Λs) ^ 2) * (ν * tn * (A * En)))))) ≤
      (18 * c' ^ 12 * G ^ 3 * Cc * tn * A) * E := by
    rw [hCcΛs, hEn]
    have h1 : ΛP⁻¹ ^ 2 * lam ≤ 1 := by
      calc ΛP⁻¹ ^ 2 * lam ≤ lam⁻¹ ^ 2 * lam := by gcongr
        _ = lam⁻¹ := by field_simp
        _ ≤ 1 := hlaminv
    calc 2 * (3 * c' ^ 6 * (KP ^ 2 *
        (3 * c' ^ 6 * (Cc * N⁻¹ * ΛP⁻¹ ^ 2 * (ν * tn * (A * (E * lam)))))))
        = (18 * c' ^ 12 * Cc * tn * A) * (KP ^ 2 * ((ν * N⁻¹) * ((ΛP⁻¹ ^ 2 * lam) * E))) := by ring
      _ ≤ (18 * c' ^ 12 * Cc * tn * A) * (G ^ 2 * (G * (1 * E))) := by
          have : 0 ≤ ΛP⁻¹ ^ 2 * lam := by positivity
          gcongr
      _ = _ := by ring
  have hS7 : 2 * (3 * c' ^ 6 * (KP ^ 2 * (Cc * N⁻¹ * (ΛP * N⁻¹) * (ν * tn * (A * En))))) ≤
      (6 * c' ^ 6 * G ^ 3 * Cc * tn * A ^ 2) * E := by
    rw [hEn, hΛP]
    calc 2 * (3 * c' ^ 6 * (KP ^ 2 * (Cc * N⁻¹ * (A * lam * N⁻¹) * (ν * tn * (A * (E * lam))))))
        = (6 * c' ^ 6 * Cc * tn * A ^ 2) *
          (KP ^ 2 * ((ν * N⁻¹) * ((lam * lam * N⁻¹) * E))) := by ring
      _ ≤ (6 * c' ^ 6 * Cc * tn * A ^ 2) * (G ^ 2 * (G * (1 * E))) := by
          have : 0 ≤ lam * lam * N⁻¹ := by positivity
          gcongr
      _ = _ := by ring
  have hS8 : 2 * (3 * c' ^ 6 * ((2 * KP * (KP / Λs) ^ 2) * ((A * En) * ΛP))) ≤
      (12 * c' ^ 6 * G ^ 3 * A) * E := by
    rw [div_eq_mul_inv, hEn]
    have hΛsΛ : ΛP * Λs⁻¹ ≤ 1 := by
      rw [hΛs, mul_inv, ← mul_assoc, mul_comm ΛP, mul_assoc, mul_inv_cancel₀ hΛP0.ne', mul_one]
      exact inv_le_one_of_one_le₀ hCc1
    have h1 : Λs⁻¹ * lam ≤ 1 := by
      calc Λs⁻¹ * lam ≤ lam⁻¹ * lam := by gcongr
        _ = 1 := inv_mul_cancel₀ hlam0.ne'
    calc 2 * (3 * c' ^ 6 * (2 * KP * (KP * Λs⁻¹) ^ 2 * (A * (E * lam) * ΛP)))
        = (12 * c' ^ 6 * A) * (KP ^ 3 * ((ΛP * Λs⁻¹) * ((Λs⁻¹ * lam) * E))) := by ring
      _ ≤ (12 * c' ^ 6 * A) * (G ^ 3 * (1 * (1 * E))) := by
          have : 0 ≤ ΛP * Λs⁻¹ := by positivity
          have : 0 ≤ Λs⁻¹ * lam := by positivity
          gcongr
      _ = _ := by ring
  have hB2 : (1 : ℝ) ≤ (LB + 1) ^ 3 := one_le_pow₀ (by linarith)
  have hS67 :
      2 *
      (3 * c' ^ 6 * (KP ^ 2 * (3 * c' ^ 6 * (((Cc * N⁻¹) * (Cc / Λs) ^ 2) * (ν * tn * (A * En))) +
      Cc * N⁻¹ * (ΛP * N⁻¹) * (ν * tn * (A * En))))) ≤ (18 * c' ^ 12 * G ^ 3 * Cc * tn * A +
        6 * c' ^ 6 * G ^ 3 * Cc * tn * A ^ 2) * E := by
    linarith
  have htot := add_le_add (add_le_add (add_le_add hquad hS5) hS67) hS8
  refine htot.trans ?_
  have hc612 : c' ^ 6 ≤ c' ^ 12 := pow_le_pow_right₀ hc'1 (by norm_num)
  have hA3 : A ≤ A ^ 3 := le_self_pow₀ hA1 (by norm_num)
  have hA23 : A ^ 2 ≤ A ^ 3 := pow_le_pow_right₀ hA1 (by norm_num)
  have hG25 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ hG1 (by norm_num)
  have hG35 : G ^ 3 ≤ G ^ 5 := pow_le_pow_right₀ hG1 (by norm_num)
  have hG45 : G ^ 4 ≤ G ^ 5 := pow_le_pow_right₀ hG1 (by norm_num)
  have h1 : 360 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3 * G ^ 2 ≤
      360 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3 * G ^ 5 := by
    gcongr
  have h2 : 12 * c' ^ 6 * G ^ 4 * Cc * tn * A ≤ 12 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^
      3 * G ^ 5 := by
    calc 12 * c' ^ 6 * G ^ 4 * Cc * tn * A = 12 * c' ^ 6 * 1 * tn * 1 * Cc * A * G ^ 4 := by ring
      _ ≤ 12 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3 * G ^ 5 := by gcongr
  have h3 : 18 * c' ^ 12 * G ^ 3 * Cc * tn * A ≤ 18 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^
      3 * G ^ 5 := by
    calc 18 * c' ^ 12 * G ^ 3 * Cc * tn * A = 18 * c' ^ 12 * 1 * tn * 1 * Cc * A * G ^ 3 := by ring
      _ ≤ 18 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3 * G ^ 5 := by gcongr
  have h4 : 6 * c' ^ 6 * G ^ 3 * Cc * tn * A ^ 2 ≤ 6 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^
      3 * G ^ 5 := by
    calc 6 * c' ^ 6 * G ^ 3 * Cc * tn * A ^ 2 =
          6 * c' ^ 6 * 1 * tn * 1 * Cc * A ^ 2 * G ^ 3 := by ring
      _ ≤ 6 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3 * G ^ 5 := by gcongr
  have h5 : 12 * c' ^ 6 * G ^ 3 * A ≤ 12 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^
      3 * G ^ 5 := by
    calc 12 * c' ^ 6 * G ^ 3 * A = 12 * c' ^ 6 * 1 * 1 * 1 * 1 * A * G ^ 3 := by ring
      _ ≤ 12 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3 * G ^ 5 := by gcongr
  have hX0 : 0 ≤ c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3 * G ^ 5 := by positivity
  have h1E := mul_le_mul_of_nonneg_right h1 hE0
  have h2E := mul_le_mul_of_nonneg_right h2 hE0
  have h3E := mul_le_mul_of_nonneg_right h3 hE0
  have h4E := mul_le_mul_of_nonneg_right h4 hE0
  have h5E := mul_le_mul_of_nonneg_right h5 hE0
  have hXE := mul_nonneg hX0 hE0
  have e34 : (18 * c' ^ 12 * G ^ 3 * Cc * tn * A + 6 * c' ^ 6 * G ^ 3 * Cc * tn * A ^ 2) * E =
      18 * c' ^ 12 * G ^ 3 * Cc * tn * A * E + 6 * c' ^ 6 * G ^ 3 * Cc * tn * A ^ 2 * E := by ring
  rw [e34]
  linarith

/-- Puts node rows `P(t) Λ4^m rowG c' j Rr^j` in the target shape
`W(t) (cT LT E(t)) (cT LT λ)^m rowG cT j (cT Θ)^j`, when `P ≤ W cT LT E`, `Λ4 ≤ cT LT λ`,
`Rr ≤ cT Θ` and `c' ≤ cT`. -/
theorem nodeRowsFt_all_aux_shape {a b : ℝ} {g : ℝ → R2 → ℝ} {jm mt : ℕ} {P W E : ℝ → ℝ}
    {Λ4 c' cT LT lam Rr Θ : ℝ}
    (hc'1 : 1 ≤ c') (hcT : c' ≤ cT) (hW : ∀ t ∈ Icc a b, 0 ≤ W t)
    (hE : ∀ t ∈ Icc a b, 0 ≤ E t) (hLT : 0 ≤ LT)
    (hlam : 0 ≤ lam) (hΘ : 0 ≤ Θ) (hΛ4 : 0 ≤ Λ4) (hΛ : Λ4 ≤ cT * LT * lam) (hR0 : 0 ≤ Rr)
    (hRr : Rr ≤ cT * Θ)
    (hP : ∀ t ∈ Icc a b, P t ≤ W t * (cT * LT * E t))
    (h : NodeTimeRows (Icc a b) g jm mt (fun j m t ↦ P t * Λ4 ^ m * (rowG c' j * Rr ^ j))) :
    NodeTimeRows (Icc a b) g jm mt (fun j m t ↦
      W t * ((cT * LT * E t) * (cT * LT * lam) ^ m * (rowG cT j * (cT * Θ) ^ j))) := by
  refine nodeRows_mono h le_rfl le_rfl fun j _ m _ t ht ↦ ?_
  have hc'0 : 0 ≤ c' := by linarith
  have hcT1 : 1 ≤ cT := hc'1.trans hcT
  have hr : rowG c' j ≤ rowG cT j := pow_le_pow_left₀ hc'0 hcT _
  have hr0 : 0 ≤ rowG c' j := by unfold rowG; positivity
  have hrT0 : 0 ≤ rowG cT j := hr0.trans hr
  have hWt := hW t ht
  have hEt := hE t ht
  have hRHS0 : 0 ≤ W t * ((cT * LT * E t) * (cT * LT * lam) ^ m * (rowG cT j * (cT * Θ) ^ j)) := by
    positivity
  by_cases hPt : 0 ≤ P t
  · calc P t * Λ4 ^ m * (rowG c' j * Rr ^ j)
          ≤ (W t * (cT * LT * E t)) * (cT * LT * lam) ^ m * (rowG cT j * (cT * Θ) ^ j) :=
          mul_le_mul (mul_le_mul (hP t ht) (pow_le_pow_left₀ hΛ4 hΛ m)
            (by positivity) (by positivity))
            (mul_le_mul hr (pow_le_pow_left₀ hR0 hRr j) (by positivity) hrT0) (by positivity)
              (by positivity)
      _ = _ := by ring
  · push Not at hPt
    have h1 : 0 ≤ Λ4 ^ m * (rowG c' j * Rr ^ j) := by positivity
    have : P t * Λ4 ^ m * (rowG c' j * Rr ^ j) ≤ 0 := by nlinarith
    exact this.trans hRHS0

/-- `envScale_(n + 1)(t) = envScale_n(t) N^(-2β)`: each piece is `N^(-2β)` smaller than the one
before. -/
theorem nodeRowsFt_all_aux_envSucc {κ : ℝ} {M : ℕ} {B : Background} (p : LayerParams)
    (R : RecipeKin κ M B) (t : ℝ)
    (hN : 0 < p.N) (n : ℕ) : envScale p R (n + 1) t = envScale p R n t * p.N ^ (-(2 * p.β)) := by
  unfold envScale
  rw [show (-(2 * p.β * (((n + 1 : ℕ) : ℝ) - 1))) = -(2 * p.β * ((n : ℝ) - 1)) +
      (-(2 * p.β)) by push_cast; ring,
    Real.rpow_add hN]
  ring

/-- Node rows of the temperature error `FtTh` of piece `n`, the sum of its quadratic, Taylor, frozen
and transport rows, after the ramp. The hypotheses are node rows of the piece, of the partial sums,
of the leading part, remainder and whole of the model velocities, of the frozen velocity difference
and of the phase gradient, all with rate `Rr ≥ L`. The bound is the explicit sum of the four row
bounds times `(4Λs)^m rowG c' j Rr^j`. -/
private theorem nodeRowsFt_all_aux_th {κ : ℝ} {B : Background} (p : LayerParams)
    (R : RecipeKin κ p.M B) (K : S4Const)
    (hH : S4Hyp R p K) {i : ℕ} {L : ℝ} (hBT : BgTimeData κ p B K i L) {t₁ : ℝ} (ht₁ : B.tIn ≤ t₁)
    (ht₁τ : t₁ < B.τ)
    {c' : ℝ} (hc' : 2 ≤ c') (hN : 0 ≤ p.N) (Z : ℕ → Pres2) (n mt LB : ℕ)
    (hL1 : (Z n).om.L ≤ LB) (hL2 : (Def46.sumTo Z n).th.L ≤ LB)
    (hL3 : (Def46.sumTo Z (n - 1)).om.L ≤ LB) (hL4 : (Z n).th.L ≤ LB)
    {aZ aZω : ℝ → ℝ} {aSθ aSω Cc ΛP Λs Rr GX : ℝ} (haZ : ∀ t, 0 ≤ aZ t) (haZω : ∀ t, 0 ≤ aZω t)
    (haSθ : 0 ≤ aSθ)
    (haSω : 0 ≤ aSω) (hCc : 0 ≤ Cc) (hΛP : 0 ≤ ΛP) (hΛPs : ΛP ≤ Λs) (hCcs : Cc ≤ Λs)
    (hCΛ : Cc * ΛP ≤ Λs) (hPs : K.P ≤ Λs)
    (hGX : 0 ≤ GX) (hGXs : GX ≤ Λs) (hΛs : 0 < Λs) (hLR : L ≤ Rr) (hR : 0 ≤ Rr)
    (hZθ : ∀ (l : ℕ) (q : Fin 2), NodeTimeRows (Icc t₁ B.τ) ((Z n).th.g l q) i (mt + 1)
      (fun j m t ↦ aZ t * ΛP ^ m * (rowG c' j * Rr ^ j)))
    (hZωu : ∀ (l : ℕ) (q : Fin 2), l ≤ (Z n).om.L → NodeTimeRows (Icc t₁ B.τ) ((Z n).om.g l q) i mt
      (fun j m t ↦ aZω t * ΛP ^ m * (rowG c' j * Rr ^ j)))
    (hSθ : ∀ (l : ℕ) (q : Fin 2), NodeTimeRows (Icc t₁ B.τ) ((Def46.sumTo Z n).th.g l q) i (mt + 1)
      (fun j m _ ↦ aSθ * ΛP ^ m * (rowG c' j * Rr ^ j)))
    (hLead1 : ∀ (d : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z n).om.L →
      NodeTimeRows (Icc t₁ B.τ) ((uMpresLead R.X p.N (Z n).om d).g l s) i mt
      (fun j m t ↦ (Cc * p.N⁻¹ * aZω t) * (Cc * ΛP) ^ m * (rowG c' j * Rr ^ j)))
    (hSub1 : ∀ (d : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z n).om.L →
      NodeTimeRows (Icc t₁ B.τ) ((uMpresSub p.M R.X p.N (Z n).om d).g l s) i mt
      (fun j m t ↦ (Cc * p.N⁻¹ * (ΛP * p.N⁻¹) * aZω t) * (Cc * ΛP) ^ m * (rowG c' j * Rr ^ j)))
    (hTot1 : ∀ (d : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z n).om.L →
      NodeTimeRows (Icc t₁ B.τ) ((uMpres p.M R.X p.N (Z n).om d).g l s) i mt
      (fun j m t ↦ (Cc * p.N⁻¹ * aZω t) * (Cc * ΛP) ^ m * (rowG c' j * Rr ^ j)))
    (hLead2 : ∀ (d : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Def46.sumTo Z (n - 1)).om.L →
      NodeTimeRows (Icc t₁ B.τ) ((uMpresLead R.X p.N (Def46.sumTo Z (n - 1)).om d).g l s) i mt
      (fun j m _ ↦ (Cc * p.N⁻¹ * aSω) * (Cc * ΛP) ^ m * (rowG c' j * Rr ^ j)))
    (hSub2 : ∀ (d : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Def46.sumTo Z (n - 1)).om.L →
      NodeTimeRows (Icc t₁ B.τ) ((uMpresSub p.M R.X p.N (Def46.sumTo Z (n - 1)).om d).g l s) i mt
      (fun j m _ ↦ (Cc * p.N⁻¹ * (ΛP * p.N⁻¹) * aSω) * (Cc * ΛP) ^ m * (rowG c' j * Rr ^ j)))
    (hcf : ∀ (d : Fin 2) (l : ℕ), NodeTimeRows (Icc t₁ B.τ)
      (fun t x ↦ uMleadCoef p.N (fun y ↦ (l : ℝ) * R.X t y) d x - perp ((l : ℝ) • R.xi p.N t) d /
        ‖(l : ℝ) • R.xi p.N t‖ ^ 2) i mt
      (fun j m _ ↦ if 2 ≤ m then (Cc * p.N⁻¹) * Cc ^ m * (rowG c' j * Rr ^ j) else 0))
    (hX : ∀ d : Fin 2, NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x) i mt
      (fun j m t ↦ ‖R.xiN t‖ * GX ^ m * (rowG c' j * Rr ^ j)))
    (l : ℕ) (s : Fin 2) :
    NodeTimeRows (Icc t₁ B.τ) ((Def46.FtTh R p.N Z n).g l s) i mt
      (fun j m t ↦
        ((4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c' ^ 6 *
            ((Cc * p.N⁻¹ * aZω t) * (aSθ * ΛP) + (Cc * p.N⁻¹ * (ΛP * p.N⁻¹) * aZω t) *
              (aSθ * (ΛP + 3 * c' ^ 6 * p.N * LB * ‖R.xiN t‖)) +
              ((Cc * p.N⁻¹ * aSω) * (aZ t * ΛP) + (Cc * p.N⁻¹ * (ΛP * p.N⁻¹) * aSω) *
                (aZ t * (ΛP + 3 * c' ^ 6 * p.N * LB * ‖R.xiN t‖))))))
          + 2 * (3 * c' ^ 6 * ((2 * K.P ^ 2 * (K.P / Λs) ^ 1) * (Cc * p.N⁻¹ * aZω t)))
          + 2 *
            (3 * c' ^ 6 * (K.P ^ 2 * (3 * c' ^ 6 * (((Cc * p.N⁻¹) * (Cc / Λs) ^ 2) * aZω t) +
              Cc * p.N⁻¹ * (ΛP * p.N⁻¹) * aZω t)))
          + 2 * (3 * c' ^ 6 * ((2 * K.P * (K.P / Λs) ^ 2) * (aZ t * ΛP))))
        * (4 * Λs) ^ m * (rowG c' j * Rr ^ j)) := by
  have hc'1 : 1 ≤ c' := by linarith
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hL0 : 0 ≤ L := hP0.trans hBT.P_le
  have hrow : ∀ j, 0 ≤ rowG c' j := fun j ↦ by unfold rowG; positivity
  have h24 : ∀ m : ℕ, (2 * Λs) ^ m ≤ (4 * Λs) ^ m :=
    fun m ↦ pow_le_pow_left₀ (by positivity) (by linarith) m
  have hq := nodeRowsFt_quadTh ht₁τ hc' R hN Z n (jm := i) (mt := mt) (LB := LB) hL1 hL2 hL3 hL4
    (aL1 := fun t ↦ Cc * p.N⁻¹ * aZω t) (aS1 := fun t ↦ Cc * p.N⁻¹ * (ΛP * p.N⁻¹) * aZω t)
    (aL2 := fun _ ↦ Cc * p.N⁻¹ * aSω) (aS2 := fun _ ↦ Cc * p.N⁻¹ * (ΛP * p.N⁻¹) * aSω)
    (aQ1 := fun _ ↦ aSθ) (aQ2 := aZ) (aX := fun t ↦ ‖R.xiN t‖)
    (fun t ↦ by have := haZω t; positivity) (fun t ↦ by
      have := haZω t; positivity) (fun _ ↦ by positivity)
    (fun _ ↦ by positivity) (fun _ ↦ haSθ) haZ (fun t ↦ norm_nonneg _)
    (Λa := Cc * ΛP) (Λb := Cc * ΛP) (Λq := ΛP) (Λx := GX) (Λ := Λs) (Rr := Rr)
    (by positivity) hCΛ (by positivity) hCΛ hΛP hΛPs hGX hGXs hR
    hLead1 hSub1 hLead2 hSub2 (fun l' s' _ ↦ hSθ l' s') (fun l' s' _ ↦ hZθ l' s') hX l s
  have ht' : NodeTimeRows (Icc t₁ B.τ) ((Def46.FtTh_taylor R p.N Z n).g l s) i mt
      (fun j m t ↦ (2 * (3 * c' ^ 6 * ((2 * K.P ^ 2 * (K.P / Λs) ^ 1) * (Cc * p.N⁻¹ * aZω t)))) *
        (4 * Λs) ^ m *
        (rowG c' j * Rr ^ j)) := by
    by_cases hlL : l ≤ (Z n).om.L
    · have ht := nodeRowsFt_taylorTh p R K hH hBT ht₁ ht₁τ hc' p.N Z n l s (jm := i)
          (mt := mt) le_rfl
        (aU := fun t ↦ Cc * p.N⁻¹ * aZω t) (fun t ↦ by have := haZω t; positivity) (Λ₂ := Cc * ΛP)
          (Λ := Λs) (Θ₂ := Rr)
        (Θ := Rr) hPs (by positivity) hCΛ hLR hR le_rfl (fun d ↦ hTot1 d l s hlL)
      refine nodeRows_mono ht le_rfl le_rfl fun j _ m _ t _ ↦ ?_
      have := haZω t; have := hrow j
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h24 m) (by positivity))
          (by positivity)
    · have e : ∀ t, (Def46.FtTh_taylor R p.N Z n).g l s t = fun _ ↦ 0 := fun t ↦ by
        funext x
        change (if l ≤ (Z n).om.L then
            (pd 0 (B.PMTh p.M t) x - pd 0 (B.PMTh 1 t) x) *
             (uMpres p.M R.X p.N (Z n).om 0).g l s t x else 0) +
          (if l ≤
            (Z n).om.L then
            (pd 1 (B.PMTh p.M t) x - pd 1 (B.PMTh 1 t) x) *
             (uMpres p.M R.X p.N (Z n).om 1).g l s t x else 0) = 0
        rw [ite_eq_right hlL, ite_eq_right hlL, add_zero]
      have hz := nodeRows_zero_le (Icc t₁ B.τ) (jm := i) (mt := mt)
        (A := fun j m t ↦
          (2 * (3 * c' ^ 6 * ((2 * K.P ^ 2 * (K.P / Λs) ^ 1) * (Cc * p.N⁻¹ * aZω t)))) *
          (4 * Λs) ^ m *
          (rowG c' j * Rr ^ j)) (fun j _ m _ t _ ↦ by have := haZω t; have := hrow j; positivity)
      exact nodeRows_congr hz one_pos (g := (Def46.FtTh_taylor R p.N Z n).g l s) fun t _ x _ ↦ by
        rw [e t]
  have hG := fun d ↦ (nodeRows_bgSplit p R K hH hBT ht₁ ht₁τ hc'1 mt d).2.2.2
  have hf := nodeRowsFt_frozen ht₁τ hc' R p.N Z n (jm := i) (mt := mt)
      (aG := fun _ ↦ K.P ^ 2) (aZ := aZω)
    (acf := fun _ ↦ Cc * p.N⁻¹)
      (aS := fun t ↦ Cc * p.N⁻¹ * (ΛP * p.N⁻¹) * aZω t) (fun _ ↦ by positivity) haZω
    (fun _ ↦ by positivity) (fun t ↦ by have := haZω t; positivity)
    (Pg := Cc) (Λ₂ := ΛP) (Λ₃ := Cc * ΛP) (Λ := Λs) (R₁ := Rr) (R₂ := Rr) (R₃ := Rr)
      (R₄ := L) (Rr := Rr)
    hCc hCcs hΛP hΛPs (by positivity) (by linarith) hΛs hR le_rfl hR le_rfl hR le_rfl hL0 hLR
    hG hZωu (fun d l' _ ↦ hcf d l') hSub1 l s
  have htr := nodeRowsFt_transportTh p R K hH hBT ht₁ ht₁τ hc' p.N Z n l s (jm := i)
      (mt := mt) le_rfl
    (aZ := aZ) haZ (Λ₂ := ΛP) (Λ := Λs) (Θ₂ := Rr) (Θ := Rr) hPs hΛP hΛPs hLR hR le_rfl (hZθ l s)
  have htr' := nodeRows_mono htr le_rfl le_rfl fun j _ m _ t _ ↦
    show (2 * (3 * c' ^ 6 * ((2 * K.P * (K.P / Λs) ^ 2) * (aZ t * ΛP)))) * (2 * Λs) ^ m *
      (rowG c' j * Rr ^ j) ≤
      (2 * (3 * c' ^ 6 * ((2 * K.P * (K.P / Λs) ^ 2) * (aZ t * ΛP)))) * (4 * Λs) ^ m *
        (rowG c' j * Rr ^ j) from by
      have := haZ t; have := hrow j
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h24 m) (by positivity))
          (by positivity)
  have h1 := nodeRows_presAdd ht₁τ _ _ l s hq ht'
  have h2 := nodeRows_presAdd ht₁τ _ _ l s h1 hf
  have h3 := nodeRows_presAdd ht₁τ _ _ l s h2 htr'
  exact nodeRows_mono h3 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)

/-- The arithmetic of the quadratic part of the vorticity error at the node: the bound of
`nodeRowsFt_quadOm` with the sizes of the pieces inserted is at most `N` times
`768 c'^12 (LB + 1)³ tn² nr Cc A³ G³ E`. -/
private theorem nodeRowsFt_all_aux_absOm_quad {N β A Cc lam ΛP En E ν ξ G c' LB nr tn : ℝ}
    (hN1 : 1 ≤ N) (hβ : 0 < β) (hβ1 : β ≤ 1 / 80) (hA1 : 1 ≤ A) (hCc1 : 1 ≤ Cc) (hc'1 : 1 ≤ c')
    (hlam : lam = N ^ (2 * β)) (hΛP : ΛP = A * lam) (hΛN : ΛP ≤ N)
    (hEn0 : 0 ≤ En) (hE : E = En * N ^ (-(2 * β))) (htn : 1 ≤ tn) (hν0 : 0 ≤ ν) (hνG : ν ≤ N * G)
    (hnr : 1 ≤ nr) (hξ0 : 0 ≤ ξ) (hξG : ξ ≤ G) (hG1 : 1 ≤ G) (hLB : 1 ≤ LB) :
    4 * (LB + 1) * (LB + 1) * (3 * c' ^ 6 *
      ((Cc * N⁻¹ * (ν * tn * (A * En))) * (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))) * ΛP) +
        (Cc * N⁻¹ * (ΛP * N⁻¹) * (ν * tn * (A * En))) *
          (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))) *
          (ΛP + 3 * c' ^ 6 * N * LB * ξ)) +
        ((Cc * N⁻¹ * (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))))) *
          ((ν * tn * (A * En)) * ΛP) +
          (Cc * N⁻¹ * (ΛP * N⁻¹) * (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))))) *
            ((ν * tn * (A * En)) * (ΛP + 3 * c' ^ 6 * N * LB * ξ))))) ≤
      N * ((768 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^ 3 * G ^ 3) * E) := by
  have hN0 : 0 < N := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hlam1 : 1 ≤ lam := by rw [hlam]; exact Real.one_le_rpow hN1 (by positivity)
  have hΛP1 : 1 ≤ ΛP := by rw [hΛP]; exact one_le_mul_of_one_le_of_one_le hA1 hlam1
  have hΛP0 : 0 < ΛP := by linarith
  have hEn : En = E * lam := by
    rw [hE, hlam, mul_assoc, ← Real.rpow_add hN0, show -(2 * β) + 2 * β = 0 by ring,
        Real.rpow_zero, mul_one]
  have hE0 : 0 ≤ E := by rw [hE]; exact mul_nonneg hEn0 (Real.rpow_nonneg hN0.le _)
  have hνN : ν * N⁻¹ ≤ G := by rw [mul_inv_le_iff₀ hN0]; linarith
  have hl5 : lam * lam * N ^ (-1 + β) ≤ 1 := by
    rw [hlam, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hΛPN : ΛP * N⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hN0]; linarith
  have hNβ0 : 0 ≤ N ^ (-1 + β) := Real.rpow_nonneg hN0.le _
  have hνNG : ν ≤ N * G := hνG
  have hfac : (ΛP * N⁻¹) * (ΛP + 3 * c' ^ 6 * N * LB * ξ) ≤ ΛP * (1 + 3 * c' ^ 6 * LB * G) := by
    have h1 : (ΛP * N⁻¹) * ΛP ≤ 1 * ΛP := mul_le_mul_of_nonneg_right hΛPN hΛP0.le
    have h2 : (ΛP * N⁻¹) * (3 * c' ^ 6 * N * LB * ξ) = ΛP * (3 * c' ^ 6 * LB * ξ) := by field_simp
    have h3 : ΛP * (3 * c' ^ 6 * LB * ξ) ≤ ΛP * (3 * c' ^ 6 * LB * G) := by gcongr
    nlinarith
  have h14 : 1 + 3 * c' ^ 6 * LB * G ≤ 4 * c' ^ 6 * LB * G := by
    have h :=
      one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc'1 : (1 : ℝ) ≤ c' ^ 6) hLB) hG1
    linarith
  set Qd : ℝ := 16 * c' ^ 6 * LB * G ^ 3 * Cc * tn ^ 2 * nr * A ^ 3 with hQd
  have hQd0 : 0 ≤ Qd := by positivity
  have h4Q : 4 * Cc * tn ^ 2 * nr * A ^ 3 * G ^ 2 ≤ Qd := by
    rw [hQd]
    have hX : 0 ≤ Cc * tn ^ 2 * nr * A ^ 3 * G ^ 2 := by positivity
    nlinarith
  have hS1 : (Cc * N⁻¹ * (ν * tn * (A * En))) *
      (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))) * ΛP) ≤ N * (Qd * E) := by
    rw [hΛP, hEn]
    calc Cc * N⁻¹ * (ν * tn * (A * (E * lam))) * (ν * (2 * tn) *
        (nr * (A * (2 * N ^ (-1 + β)))) * (A * lam))
        = (4 * Cc * tn ^ 2 * nr * A ^ 3) *
          ((ν * N⁻¹) * (ν * ((lam * lam * N ^ (-1 + β)) * E))) := by ring
      _ ≤ (4 * Cc * tn ^ 2 * nr * A ^ 3) * (G * ((N * G) * (1 * E))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hνN (mul_le_mul hνNG (mul_le_mul_of_nonneg_right hl5 hE0)
              (by positivity) (by positivity))
            (by positivity) hG0
      _ = N * ((4 * Cc * tn ^ 2 * nr * A ^ 3 * G ^ 2) * E) := by ring
      _ ≤ N * (Qd * E) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4Q hE0) hN0.le
  have hS3 : (Cc * N⁻¹ * (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))))) *
      ((ν * tn * (A * En)) * ΛP) ≤ N * (Qd * E) := by
    linarith
  have hpart : (Cc * N⁻¹ * (ν * tn * (A * En))) * (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β))))) ≤
      (4 * Cc * tn ^ 2 * nr * A ^ 2) * G * (N * G) * (E * lam) * N ^ (-1 + β) := by
    rw [hEn]
    have e : Cc * N⁻¹ * (ν * tn * (A * (E * lam))) *
        (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β))))) =
        (4 * Cc * tn ^ 2 * nr * A ^ 2) * (ν * N⁻¹) * ν * (E * lam) * N ^ (-1 + β) := by ring
    rw [e]
    have hEl : 0 ≤ E * lam := by positivity
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hEl) hNβ0
    exact mul_le_mul (mul_le_mul_of_nonneg_left hνN (by positivity)) hνNG hν0 (by positivity)
  have hK0 : 0 ≤ 4 * Cc * tn ^ 2 * nr * A ^ 3 * G ^ 2 := by positivity
  have hS2 : (Cc * N⁻¹ * (ΛP * N⁻¹) * (ν * tn * (A * En))) *
      (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))) *
      (ΛP + 3 * c' ^ 6 * N * LB * ξ)) ≤ N * (Qd * E) := by
    have e1 : (Cc * N⁻¹ * (ΛP * N⁻¹) * (ν * tn * (A * En))) *
        (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))) *
          (ΛP + 3 * c' ^ 6 * N * LB * ξ)) =
        ((Cc * N⁻¹ * (ν * tn * (A * En))) * (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))))) *
          ((ΛP * N⁻¹) * (ΛP + 3 * c' ^ 6 * N * LB * ξ)) := by ring
    rw [e1]
    refine (mul_le_mul hpart hfac (by positivity) (by positivity)).trans ?_
    have e2 : ((4 * Cc * tn ^ 2 * nr * A ^ 2) * G * (N * G) * (E * lam) * N ^ (-1 + β)) *
        (ΛP * (1 + 3 * c' ^ 6 * LB * G)) =
        N * (((4 * Cc * tn ^ 2 * nr * A ^ 3 * G ^ 2) * (1 + 3 * c' ^ 6 * LB * G)) *
          ((lam * lam * N ^ (-1 + β)) * E)) := by
      grind
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ hN0.le
    have h5 : (4 * Cc * tn ^ 2 * nr * A ^ 3 * G ^ 2) * (1 + 3 * c' ^ 6 * LB * G) ≤ Qd := by
      refine (mul_le_mul_of_nonneg_left h14 hK0).trans (le_of_eq ?_)
      rw [hQd]; ring
    have h6 : (lam * lam * N ^ (-1 + β)) * E ≤ E :=
      (mul_le_mul_of_nonneg_right hl5 hE0).trans_eq (one_mul E)
    exact mul_le_mul h5 h6 (by positivity) hQd0
  have hS4 : (Cc * N⁻¹ * (ΛP * N⁻¹) * (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))))) *
      ((ν * tn * (A * En)) * (ΛP + 3 * c' ^ 6 * N * LB * ξ)) ≤ N * (Qd * E) := by linarith
  have hsum := add_le_add (add_le_add hS1 hS2) (add_le_add hS3 hS4)
  have hc6 : 0 ≤ 3 * c' ^ 6 := by positivity
  have hLL : 0 ≤ 4 * (LB + 1) * (LB + 1) := by positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hc6) hLL).trans ?_
  have e3 : 4 * (LB + 1) * (LB + 1) *
      (3 * c' ^ 6 * (N * (Qd * E) + N * (Qd * E) + (N * (Qd * E) + N * (Qd * E)))) =
      N * ((768 * (c' ^ 6 * c' ^ 6) * ((LB + 1) ^ 2 * LB) * tn ^ 2 * nr * Cc * A ^ 3 * G ^ 3) *
        E) := by rw [hQd]; ring
  rw [e3]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hE0) hN0.le
  have hLB2 : (LB + 1) ^ 2 * LB ≤ (LB + 1) ^ 3 := by nlinarith
  rw [← pow_add]
  gcongr

/-- The arithmetic of the whole vorticity error at the node: the bound of `nodeRowsFt_all_aux_om` is
at most `(|ν l| + N)` times `4000 c'^12 (LB + 1)³ tn² nr Cc A³ G⁷ E`. -/
private theorem nodeRowsFt_all_aux_absOm
    {N β A Cc lam ΛP Λs En E ν aZt aZωt aSω ξ KP G c' LB nr tn κ GX2 l νl : ℝ}
    (hN1 : 1 ≤ N) (hβ : 0 < β) (hβ1 : β ≤ 1 / 80) (hA1 : 1 ≤ A) (hCc1 : 1 ≤ Cc) (hc'1 : 1 ≤ c')
    (hlam : lam = N ^ (2 * β)) (hΛP : ΛP = A * lam) (hΛN : ΛP ≤ N) (hΛs : Λs = Cc * ΛP)
    (hEn0 : 0 ≤ En) (hE : E = En * N ^ (-(2 * β)))
    (haZ : aZt = A * En) (haZω : aZωt = ν * tn * aZt) (htn : 1 ≤ tn) (hν0 : 0 ≤ ν) (hνG : ν ≤ N * G)
    (hnr : 1 ≤ nr) (haSω : aSω = ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))))
    (hξ0 : 0 ≤ ξ) (hξG : ξ ≤ G) (hKP1 : 1 ≤ KP) (hKPG : KP ≤ G) (hG1 : 1 ≤ G) (hLB : 1 ≤ LB)
    (hκ0 : 0 ≤ κ) (hκG : κ ≤ G) (hGX2 : GX2 = G ^ 2) (hl0 : 0 ≤ l) (hNl : N * l ≤ G * |νl|) :
    (4 * (LB + 1) * (LB + 1) * (3 * c' ^ 6 *
        ((Cc * N⁻¹ * aZωt) * (aSω * ΛP) + (Cc * N⁻¹ * (ΛP * N⁻¹) * aZωt) *
          (aSω * (ΛP + 3 * c' ^ 6 * N * LB * ξ)) +
          ((Cc * N⁻¹ * aSω) * (aZωt * ΛP) + (Cc * N⁻¹ * (ΛP * N⁻¹) * aSω) *
            (aZωt * (ΛP + 3 * c' ^ 6 * N * LB * ξ)))))
      + 2 * (3 * c' ^ 6 * ((2 * KP ^ 3 * (KP / Λs) ^ 1) * (Cc * N⁻¹ * aZωt)))
      + 2 * (3 * c' ^ 6 * ((2 * KP * (KP / Λs) ^ 2) * ((|νl| * aZt) * ΛP)))
      + 2 * (|-(κ * (N * l))| * (3 * c' ^ 6 * ((GX2 * (KP / Λs) ^ 2) * aZt)))
      + 2 * (|-κ| * (aZt * ΛP)))
    ≤ (|νl| + N) * ((4000 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^ 3 * G ^ 7) * E) := by
  have hN0 : 0 < N := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hlam1 : 1 ≤ lam := by rw [hlam]; exact Real.one_le_rpow hN1 (by positivity)
  have hlam0 : 0 < lam := by linarith
  have hΛP1 : 1 ≤ ΛP := by rw [hΛP]; exact one_le_mul_of_one_le_of_one_le hA1 hlam1
  have hΛP0 : 0 < ΛP := by linarith
  have hEn : En = E * lam := by
    rw [hE, hlam, mul_assoc, ← Real.rpow_add hN0, show -(2 * β) + 2 * β = 0 by ring,
        Real.rpow_zero, mul_one]
  have hE0 : 0 ≤ E := by rw [hE]; exact mul_nonneg hEn0 (Real.rpow_nonneg hN0.le _)
  have hνN : ν * N⁻¹ ≤ G := by rw [mul_inv_le_iff₀ hN0]; linarith
  have hKP0 : 0 ≤ KP := by linarith
  have hl4 : lam * lam * N⁻¹ ≤ 1 := by
    rw [hlam, ← Real.rpow_add hN0, ← Real.rpow_neg_one, ← Real.rpow_add hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hl4' : lam * lam ≤ N := by
    have := mul_le_mul_of_nonneg_right hl4 hN0.le
    rwa [mul_assoc, inv_mul_cancel₀ hN0.ne', mul_one, one_mul] at this
  have hΛs0 : 0 < Λs := by rw [hΛs]; positivity
  have hΛsinv : Λs⁻¹ ≤ lam⁻¹ := by
    rw [hΛs, hΛP]; exact inv_anti₀ hlam0
        (by nlinarith [mul_nonneg (by linarith : 0 ≤ Cc - 1) hA0, hlam0.le])
  have hlaminv : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam1
  subst haZω haSω
  subst haZ
  have hquad := nodeRowsFt_all_aux_absOm_quad (Cc := Cc) (c' := c') (ξ := ξ) (LB := LB)
      (nr := nr) (tn := tn)
    hN1 hβ hβ1 hA1 hCc1 hc'1 hlam hΛP hΛN hEn0 hE htn hν0 hνG hnr hξ0 hξG hG1 hLB
  have hS5 : 2 * (3 * c' ^ 6 * ((2 * KP ^ 3 * (KP / Λs) ^ 1) * (Cc * N⁻¹ * (ν * tn * (A * En))))) ≤
      N * ((12 * c' ^ 6 * G ^ 5 * Cc * tn * A) * E) := by
    rw [pow_one, hEn, div_eq_mul_inv]
    have h1 : KP * Λs⁻¹ * lam ≤ G * 1 := by
      calc KP * Λs⁻¹ * lam ≤ G * lam⁻¹ * lam := by gcongr
        _ = G * 1 := by rw [mul_assoc, inv_mul_cancel₀ hlam0.ne']
    calc 2 * (3 * c' ^ 6 * (2 * KP ^ 3 * (KP * Λs⁻¹) * (Cc * N⁻¹ * (ν * tn * (A * (E * lam))))))
        = (12 * c' ^ 6 * Cc * tn * A) * (KP ^ 3 * ((ν * N⁻¹) * ((KP * Λs⁻¹ * lam) * E))) := by ring
      _ ≤ (12 * c' ^ 6 * Cc * tn * A) * (G ^ 3 * (G * ((G * 1) * E))) := by
          have : 0 ≤ KP * Λs⁻¹ * lam := by positivity
          gcongr
      _ = 1 * ((12 * c' ^ 6 * G ^ 5 * Cc * tn * A) * E) := by ring
      _ ≤ N * ((12 * c' ^ 6 * G ^ 5 * Cc * tn * A) * E) :=
        mul_le_mul_of_nonneg_right hN1 (by positivity)
  have hS8 : 2 * (3 * c' ^ 6 * ((2 * KP * (KP / Λs) ^ 2) * ((|νl| * (A * En)) * ΛP))) ≤
      |νl| * ((12 * c' ^ 6 * G ^ 3 * A) * E) := by
    rw [div_eq_mul_inv, hEn]
    have hΛsΛ : ΛP * Λs⁻¹ ≤ 1 := by
      rw [hΛs, mul_inv, ← mul_assoc, mul_comm ΛP, mul_assoc, mul_inv_cancel₀ hΛP0.ne', mul_one]
      exact inv_le_one_of_one_le₀ hCc1
    have h1 : Λs⁻¹ * lam ≤ 1 := by
      calc Λs⁻¹ * lam ≤ lam⁻¹ * lam := by gcongr
        _ = 1 := inv_mul_cancel₀ hlam0.ne'
    calc 2 * (3 * c' ^ 6 * (2 * KP * (KP * Λs⁻¹) ^ 2 * ((|νl| * (A * (E * lam))) * ΛP)))
        = |νl| * ((12 * c' ^ 6 * A) * (KP ^ 3 * ((ΛP * Λs⁻¹) * ((Λs⁻¹ * lam) * E)))) := by ring
      _ ≤ |νl| * ((12 * c' ^ 6 * A) * (G ^ 3 * (1 * (1 * E)))) := by
          have : 0 ≤ ΛP * Λs⁻¹ := by positivity
          have : 0 ≤ Λs⁻¹ * lam := by positivity
          gcongr
      _ = |νl| * ((12 * c' ^ 6 * G ^ 3 * A) * E) := by ring
  have hS9 : 2 * (|-(κ * (N * l))| * (3 * c' ^ 6 * ((GX2 * (KP / Λs) ^ 2) * (A * En)))) ≤
      |νl| * ((6 * c' ^ 6 * G ^ 6 * A) * E) := by
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ κ * (N * l)), hGX2, div_eq_mul_inv, hEn]
    have hκNl : κ * (N * l) ≤ G * (G * |νl|) := mul_le_mul hκG hNl (by positivity) hG0
    have h1 : Λs⁻¹ * lam ≤ 1 := by
      calc Λs⁻¹ * lam ≤ lam⁻¹ * lam := by gcongr
        _ = 1 := inv_mul_cancel₀ hlam0.ne'
    have h2 : Λs⁻¹ ≤ 1 := hΛsinv.trans hlaminv
    have e : 2 * (κ * (N * l) * (3 * c' ^ 6 * (G ^ 2 * (KP * Λs⁻¹) ^ 2 * (A * (E * lam))))) =
        (6 * c' ^ 6 * A) * ((κ * (N * l)) * (G ^ 2 * (KP ^ 2 * (Λs⁻¹ * ((Λs⁻¹ * lam) * E))))) := by
          ring
    rw [e]
    have h3 : KP ^ 2 * (Λs⁻¹ * ((Λs⁻¹ * lam) * E)) ≤ G ^ 2 * (1 * (1 * E)) :=
      mul_le_mul (pow_le_pow_left₀ hKP0 hKPG 2) (mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 hE0)
        (by positivity) zero_le_one) (by positivity) (by positivity)
    have h4 : (κ * (N * l)) * (G ^ 2 * (KP ^ 2 * (Λs⁻¹ * ((Λs⁻¹ * lam) * E)))) ≤
        (G * (G * |νl|)) * (G ^ 2 * (G ^ 2 * (1 * (1 * E)))) :=
      mul_le_mul hκNl (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
    ring
  have hS10 : 2 * (|-κ| * ((A * En) * ΛP)) ≤ N * ((2 * G * A ^ 2) * E) := by
    rw [abs_neg, abs_of_nonneg hκ0, hEn, hΛP]
    have e : 2 * (κ * (A * (E * lam) * (A * lam))) =
        (2 * A ^ 2) * (κ * ((lam * lam) * E)) := by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left
        (mul_le_mul hκG (mul_le_mul_of_nonneg_right hl4' hE0) (by positivity) hG0)
      (by positivity)).trans (le_of_eq ?_)
    ring
  have hc12 : (1 : ℝ) ≤ c' ^ 12 := one_le_pow₀ hc'1
  have hc612 : c' ^ 6 ≤ c' ^ 12 := pow_le_pow_right₀ hc'1 (by norm_num)
  have hLB1 : (1 : ℝ) ≤ (LB + 1) ^ 3 := one_le_pow₀ (by linarith)
  have htn1 : (1 : ℝ) ≤ tn ^ 2 := one_le_pow₀ htn
  have htn2 : tn ≤ tn ^ 2 := le_self_pow₀ htn (by norm_num)
  have hA3 : A ≤ A ^ 3 := le_self_pow₀ hA1 (by norm_num)
  have hA23 : A ^ 2 ≤ A ^ 3 := pow_le_pow_right₀ hA1 (by norm_num)
  have hG37 : G ^ 3 ≤ G ^ 7 := pow_le_pow_right₀ hG1 (by norm_num)
  have hG57 : G ^ 5 ≤ G ^ 7 := pow_le_pow_right₀ hG1 (by norm_num)
  have hG67 : G ^ 6 ≤ G ^ 7 := pow_le_pow_right₀ hG1 (by norm_num)
  have hG17 : G ≤ G ^ 7 := le_self_pow₀ hG1 (by norm_num)
  have hN1' : 768 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^ 3 * G ^ 3 ≤
      768 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^ 3 * G ^ 7 := by
    gcongr
  have hN2' : 12 * c' ^ 6 * G ^ 5 * Cc * tn * A ≤ 12 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc *
      A ^ 3 * G ^ 7 := by
    calc 12 * c' ^ 6 * G ^ 5 * Cc * tn * A = 12 * c' ^ 6 * 1 * tn * 1 * Cc * A * G ^ 5 := by ring
      _ ≤ 12 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^ 3 * G ^ 7 := by gcongr
  have hN3' : 2 * G * A ^ 2 ≤ 2 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^ 3 * G ^ 7 := by
    calc 2 * G * A ^ 2 = 2 * 1 * 1 * 1 * 1 * 1 * A ^ 2 * G := by ring
      _ ≤ 2 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^ 3 * G ^ 7 := by gcongr
  have hV1' : 12 * c' ^ 6 * G ^ 3 * A ≤ 12 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^
      3 * G ^ 7 := by
    calc 12 * c' ^ 6 * G ^ 3 * A = 12 * c' ^ 6 * 1 * 1 * 1 * 1 * A * G ^ 3 := by ring
      _ ≤ 12 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^ 3 * G ^ 7 := by gcongr
  have hV2' : 6 * c' ^ 6 * G ^ 6 * A ≤ 6 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^
      3 * G ^ 7 := by
    calc 6 * c' ^ 6 * G ^ 6 * A = 6 * c' ^ 6 * 1 * 1 * 1 * 1 * A * G ^ 6 := by ring
      _ ≤ 6 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^ 3 * G ^ 7 := by gcongr
  have hX0 : 0 ≤ c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^ 3 * G ^ 7 := by positivity
  have hNpart : 768 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^ 3 * G ^ 3 +
      12 * c' ^ 6 * G ^ 5 * Cc * tn * A + 2 * G * A ^ 2 ≤
      4000 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^ 3 * G ^ 7 := by linarith
  have hVpart : 12 * c' ^ 6 * G ^ 3 * A + 6 * c' ^ 6 * G ^ 6 * A ≤
      4000 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^ 3 * G ^ 7 := by
    linarith
  have htot := add_le_add (add_le_add (add_le_add (add_le_add hquad hS5) hS8) hS9) hS10
  refine htot.trans ?_
  have hNE : 0 ≤ N * E := by positivity
  have hVE : 0 ≤ |νl| * E := by positivity
  have e : N * ((768 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^ 3 * G ^ 3) * E) +
      N * ((12 * c' ^ 6 * G ^ 5 * Cc * tn * A) * E) +
        |νl| * ((12 * c' ^ 6 * G ^ 3 * A) * E) + |νl| * ((6 * c' ^ 6 * G ^ 6 * A) * E) +
            N * ((2 * G * A ^ 2) * E) =
      (N * E) * (768 * c' ^ 12 * (LB + 1) ^ 3 * tn ^ 2 * nr * Cc * A ^ 3 * G ^ 3 +
            12 * c' ^ 6 * G ^ 5 * Cc * tn * A + 2 * G * A ^ 2) +
        (|νl| * E) * (12 * c' ^ 6 * G ^ 3 * A + 6 * c' ^ 6 * G ^ 6 * A) := by ring
  rw [e]
  refine (add_le_add (mul_le_mul_of_nonneg_left hNpart hNE)
      (mul_le_mul_of_nonneg_left hVpart hVE)).trans (le_of_eq ?_)
  ring

/-- A polynomial in the constants is absorbed by a larger constant: with `k₀ = 20k + 6M₀ + 60` and
`c ≥ 3|Cg| + 16`, the product of `A ≤ 2^12`, `(c^k)^12`, `(2^(n + 1) + 1)³`, `(2^n)^e`, `n`,
`c^k LN^(c^k)`, `(c LN^c)³` and `(LN^Cg)^r` (for `n ≤ M₀`, `e ≤ 2`, `r ≤ 7`) is at most
`c^k₀ LN^(c^k₀)`. -/
private theorem nodeRowsFt_all_aux_polyCore {c LN Cg A : ℝ} {k n M₀ k₀ e r : ℕ}
    (hc2 : 2 ≤ c) (hLN : 1 ≤ LN)
    (hCg : 3 * |Cg| + 16 ≤ c)
    (hk : 1 ≤ k) (hn : n ≤ M₀) (hk₀ : k₀ = 20 * k + 6 * M₀ + 60) (hA : A ≤ 2 ^ 12)
    (he : e ≤ 2) (hr : r ≤ 7) :
    A * (c ^ k) ^ 12 * ((((2 ^ (n + 1) : ℕ) : ℝ)) + 1) ^ 3 * ((2 : ℝ) ^ n) ^ e * (n : ℝ) *
      (c ^ k * LN ^ (c ^ k)) *
        (c * LN ^ c) ^ 3 * (LN ^ Cg) ^ r ≤ c ^ k₀ * LN ^ (c ^ k₀) := by
  have hc1 : 1 ≤ c := by linarith
  have hLN0 : 0 < LN := by linarith
  have hLN0' : 0 ≤ LN := hLN0.le
  have hA' : A ≤ c ^ 12 := hA.trans (pow_le_pow_left₀ (by norm_num) hc2 12)
  have hB : ((((2 ^ (n + 1) : ℕ) : ℝ)) + 1) ^ 3 ≤ c ^ (3 * n + 6) := by
    have h1 : (((2 ^ (n + 1) : ℕ) : ℝ)) + 1 ≤ (2 : ℝ) ^ (n + 2) := by
      push_cast
      have : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ (n + 1) + 1 ≤ 2 ^ (n + 1) + 2 ^ (n + 1) := by linarith
        _ = 2 ^ (n + 2) := by ring
    have h2 : (2 : ℝ) ^ (n + 2) ≤ c ^ (n + 2) := pow_le_pow_left₀ (by norm_num) hc2 _
    calc ((((2 ^ (n + 1) : ℕ) : ℝ)) + 1) ^ 3 ≤
          (c ^ (n + 2)) ^ 3 := pow_le_pow_left₀ (by positivity) (h1.trans h2) 3
      _ = c ^ (3 * n + 6) := by ring
  have hC : ((2 : ℝ) ^ n) ^ e ≤ c ^ (2 * n) := by
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    calc ((2 : ℝ) ^ n) ^ e ≤ ((2 : ℝ) ^ n) ^ 2 := pow_le_pow_right₀ h1 he
      _ ≤ (c ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hc2 n) 2
      _ = c ^ (2 * n) := by ring
  have hD : (n : ℝ) ≤ c ^ n := by
    have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    exact h1.trans (pow_le_pow_left₀ (by norm_num) hc2 n)
  have hE : (c * LN ^ c) ^ 3 = c ^ 3 * LN ^ (3 * c) := by
    rw [mul_pow]; congr 1
    rw [← Real.rpow_natCast (LN ^ c) 3, ← Real.rpow_mul hLN0']; congr 1; push_cast; ring
  have hF : (LN ^ Cg) ^ r = LN ^ (Cg * r) := by
    rw [← Real.rpow_natCast (LN ^ Cg) r, ← Real.rpow_mul hLN0']
  have hP : A * (c ^ k) ^ 12 * ((((2 ^ (n + 1) : ℕ) : ℝ)) + 1) ^ 3 * ((2 : ℝ) ^ n) ^ e * (n : ℝ) ≤
      c ^ 12 * (c ^ k) ^ 12 * c ^ (3 * n + 6) * c ^ (2 * n) * c ^ n := by
    have h0 : 0 ≤ (c ^ k) ^ 12 := by positivity
    exact mul_le_mul (mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right hA' h0) hB (by positivity) (by positivity)) hC
      (by positivity) (by positivity)) hD (by positivity) (by positivity)
  have hPeq : c ^ 12 * (c ^ k) ^ 12 * c ^ (3 * n + 6) * c ^ (2 * n) * c ^ n =
      c ^ (12 * k + 6 * n + 18) := by ring
  have hcexp : 12 * k + 6 * n + 18 + k + 3 ≤ k₀ := by rw [hk₀]; omega
  have hLexp : c ^ k + 3 * c + Cg * r ≤ c ^ k₀ := by
    have hr' : (r : ℝ) ≤ 7 := by exact_mod_cast hr
    have h1 : Cg * r ≤ |Cg| * 7 := by
      calc Cg * r ≤ |Cg| * r := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |Cg| * 7 := mul_le_mul_of_nonneg_left hr' (abs_nonneg _)
    have hck : c ≤ c ^ k := le_self_pow₀ hc1 (by omega)
    have hck0 : 0 ≤ c ^ k := by positivity
    have h8 : (8 : ℝ) ≤ c ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hc2 3)
    calc c ^ k + 3 * c + Cg * r ≤ c ^ k + 3 * c ^ k + 3 * c ^ k := by linarith
      _ ≤ 8 * c ^ k := by linarith
      _ ≤ c ^ 3 * c ^ k := mul_le_mul_of_nonneg_right h8 hck0
      _ = c ^ (k + 3) := by ring
      _ ≤ c ^ k₀ := pow_le_pow_right₀ hc1 (by omega)
  calc A * (c ^ k) ^ 12 * ((((2 ^ (n + 1) : ℕ) : ℝ)) + 1) ^ 3 * ((2 : ℝ) ^ n) ^ e * (n : ℝ) *
        (c ^ k * LN ^ (c ^ k)) *
        (c * LN ^ c) ^ 3 * (LN ^ Cg) ^ r
      ≤ c ^ (12 * k + 6 * n + 18) * (c ^ k * LN ^ (c ^ k)) * (c ^ 3 * LN ^ (3 * c)) *
        LN ^ (Cg * r) := by
        rw [hE, hF, ← hPeq]
        have h0 : 0 ≤ c ^ k * LN ^ (c ^ k) := by positivity
        exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP h0) (by positivity))
          (by positivity)
    _ = c ^ (12 * k + 6 * n + 18 + k + 3) * LN ^ (c ^ k + 3 * c + Cg * r) := by
        rw [Real.rpow_add hLN0, Real.rpow_add hLN0]; ring
    _ ≤ c ^ k₀ * LN ^ (c ^ k₀) :=
        mul_le_mul (pow_le_pow_right₀ hc1 hcexp) (Real.rpow_le_rpow_of_exponent_le hLN hLexp)
          (by positivity) (by positivity)

/-- `nodeRowsFt_all_aux_polyCore` for the constant `2000` of the temperature error. -/
theorem nodeRowsFt_all_aux_polyTh {c LN Cg : ℝ} {k n M₀ k₀ : ℕ} (hc2 : 2 ≤ c) (hLN : 1 ≤ LN)
    (hCg : 3 * |Cg| + 16 ≤ c)
    (hk : 1 ≤ k) (hn : n ≤ M₀) (hk₀ : k₀ = 20 * k + 6 * M₀ + 60) :
    2000 * (c ^ k) ^ 12 * ((((2 ^ (n + 1) : ℕ) : ℝ)) + 1) ^ 3 * (2 : ℝ) ^ n * (n : ℝ) *
      (c ^ k * LN ^ (c ^ k)) *
        (c * LN ^ c) ^ 3 * (LN ^ Cg) ^ 5 ≤ c ^ k₀ * LN ^ (c ^ k₀) := by
  have h := nodeRowsFt_all_aux_polyCore (A := 2000) (e := 1)
      (r := 5) hc2 hLN hCg hk hn hk₀ (by norm_num) (by norm_num)
    (by norm_num)
  rw [pow_one] at h
  exact h

/-- `nodeRowsFt_all_aux_polyCore` for the constant `4000` of the vorticity error. -/
private theorem nodeRowsFt_all_aux_polyOm {c LN Cg : ℝ} {k n M₀ k₀ : ℕ} (hc2 : 2 ≤ c) (hLN : 1 ≤ LN)
    (hCg : 3 * |Cg| + 16 ≤ c)
    (hk : 1 ≤ k) (hn : n ≤ M₀) (hk₀ : k₀ = 20 * k + 6 * M₀ + 60) :
    4000 * (c ^ k) ^ 12 * ((((2 ^ (n + 1) : ℕ) : ℝ)) + 1) ^ 3 * ((2 : ℝ) ^ n) ^ 2 * (n : ℝ) *
      (c ^ k * LN ^ (c ^ k)) *
        (c * LN ^ c) ^ 3 * (LN ^ Cg) ^ 7 ≤ c ^ k₀ * LN ^ (c ^ k₀) :=
  nodeRowsFt_all_aux_polyCore (A := 4000) (e := 2)
    (r := 7) hc2 hLN hCg hk hn hk₀ (by norm_num) (by norm_num) (by norm_num)

/-- `4 c^k LN^(c^k) c LN^c λ ≤ c^k₀ LN^(c^k₀) λ` for `k + 3 ≤ k₀`: the inverse length of the node
rows of the error is absorbed in the same way. -/
theorem nodeRowsFt_all_aux_polyΛ {c LN lam : ℝ} {k k₀ : ℕ} (hc2 : 2 ≤ c) (hLN : 1 ≤ LN)
    (hlam : 0 ≤ lam) (hk : 1 ≤ k)
    (hk₀ : k + 3 ≤ k₀) :
    4 * (c ^ k * LN ^ (c ^ k)) * (c * LN ^ c * lam) ≤ c ^ k₀ * LN ^ (c ^ k₀) * lam := by
  have hc1 : 1 ≤ c := by linarith
  have hLN0 : 0 < LN := by linarith
  have heq : 4 * (c ^ k * LN ^ (c ^ k)) * (c * LN ^ c * lam) =
      (4 * c ^ (k + 1)) * LN ^ (c ^ k + c) * lam := by
    rw [Real.rpow_add hLN0]; ring
  rw [heq]
  have hck : c ≤ c ^ k := le_self_pow₀ hc1 (by omega)
  have h1 : 4 * c ^ (k + 1) ≤ c ^ k₀ := by
    have h4 : (4 : ℝ) ≤ c ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hc2 2)
    calc 4 * c ^ (k + 1) ≤ c ^ 2 * c ^ (k + 1) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = c ^ (k + 3) := by ring
      _ ≤ c ^ k₀ := pow_le_pow_right₀ hc1 hk₀
  have h2 : c ^ k + c ≤ c ^ k₀ := by
    calc c ^ k + c ≤ c ^ k + c ^ k := by linarith
      _ = 2 * c ^ k := by ring
      _ ≤ c * c ^ k := mul_le_mul_of_nonneg_right hc2 (by positivity)
      _ = c ^ (k + 1) := by ring
      _ ≤ c ^ k₀ := pow_le_pow_right₀ hc1 (by omega)
  exact mul_le_mul_of_nonneg_right
      (mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hLN h2) (by positivity) (by positivity)) hlam

/-- Node rows of the vorticity error `trigToOm FtOmTrig` of piece `n`, the sum of its quadratic,
Taylor, transport and two torque rows, after the ramp, under hypotheses like those of
`nodeRowsFt_all_aux_th` together with node rows of the curvature `∂₀X(x) - ∂₀X(0)` of the phase,
which vanishes to second order. The bound is the explicit sum of the five row bounds times
`(4Λs)^m rowG c' j Rr^j`. -/
private theorem nodeRowsFt_all_aux_om {κ : ℝ} {B : Background} (p : LayerParams)
    (R : RecipeKin κ p.M B) (K : S4Const)
    (hH : S4Hyp R p K) {i : ℕ} {L : ℝ} (hBT : BgTimeData κ p B K i L) {t₁ : ℝ} (ht₁ : B.tIn ≤ t₁)
    (ht₁τ : t₁ < B.τ)
    {c' : ℝ} (hc' : 2 ≤ c') (hN : 0 ≤ p.N) (Z : ℕ → Pres2) (n mt LB : ℕ)
    (hL1 : (Z n).om.L ≤ LB) (hL2 : (Def46.sumTo Z n).om.L ≤ LB)
    (hL3 : (Def46.sumTo Z (n - 1)).om.L ≤ LB)
    {aZ aZω : ℝ → ℝ} {aSω Cc ΛP Λs Rr GX GX2 : ℝ} (haZ : ∀ t, 0 ≤ aZ t) (haZω : ∀ t, 0 ≤ aZω t)
    (haSω : 0 ≤ aSω) (hCc : 0 ≤ Cc) (hΛP : 0 ≤ ΛP) (hΛPs : ΛP ≤ Λs) (hCΛ : Cc * ΛP ≤ Λs)
    (hPs : K.P ≤ Λs)
    (hGX : 0 ≤ GX) (hGXs : GX ≤ Λs) (hGX2 : 0 ≤ GX2) (hΛs : 0 < Λs) (hLR : L ≤ Rr) (hR : 0 ≤ Rr)
    (hZθ : ∀ (l : ℕ) (q : Fin 2), NodeTimeRows (Icc t₁ B.τ) ((Z n).th.g l q) i (mt + 1)
      (fun j m t ↦ aZ t * ΛP ^ m * (rowG c' j * Rr ^ j)))
    (hZω : ∀ (l : ℕ) (q : Fin 2), NodeTimeRows (Icc t₁ B.τ) ((Z n).om.g l q) i (mt + 1)
      (fun j m t ↦ (|B.nu κ p.N * l| * aZ t) * ΛP ^ m * (rowG c' j * Rr ^ j)))
    (hZωu : ∀ (l : ℕ) (q : Fin 2), l ≤ (Z n).om.L →
      NodeTimeRows (Icc t₁ B.τ) ((Z n).om.g l q) i (mt + 1)
      (fun j m t ↦ aZω t * ΛP ^ m * (rowG c' j * Rr ^ j)))
    (hSωu : ∀ (l : ℕ) (q : Fin 2), l ≤ (Def46.sumTo Z n).om.L →
      NodeTimeRows (Icc t₁ B.τ) ((Def46.sumTo Z n).om.g l q) i (mt + 1)
      (fun j m _ ↦ aSω * ΛP ^ m * (rowG c' j * Rr ^ j)))
    (hLead1 : ∀ (d : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z n).om.L →
      NodeTimeRows (Icc t₁ B.τ) ((uMpresLead R.X p.N (Z n).om d).g l s) i mt
      (fun j m t ↦ (Cc * p.N⁻¹ * aZω t) * (Cc * ΛP) ^ m * (rowG c' j * Rr ^ j)))
    (hSub1 : ∀ (d : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z n).om.L →
      NodeTimeRows (Icc t₁ B.τ) ((uMpresSub p.M R.X p.N (Z n).om d).g l s) i mt
      (fun j m t ↦ (Cc * p.N⁻¹ * (ΛP * p.N⁻¹) * aZω t) * (Cc * ΛP) ^ m * (rowG c' j * Rr ^ j)))
    (hTot1 : ∀ (d : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z n).om.L →
      NodeTimeRows (Icc t₁ B.τ) ((uMpres p.M R.X p.N (Z n).om d).g l s) i mt
      (fun j m t ↦ (Cc * p.N⁻¹ * aZω t) * (Cc * ΛP) ^ m * (rowG c' j * Rr ^ j)))
    (hLead2 : ∀ (d : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Def46.sumTo Z (n - 1)).om.L →
      NodeTimeRows (Icc t₁ B.τ) ((uMpresLead R.X p.N (Def46.sumTo Z (n - 1)).om d).g l s) i mt
      (fun j m _ ↦ (Cc * p.N⁻¹ * aSω) * (Cc * ΛP) ^ m * (rowG c' j * Rr ^ j)))
    (hSub2 : ∀ (d : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Def46.sumTo Z (n - 1)).om.L →
      NodeTimeRows (Icc t₁ B.τ) ((uMpresSub p.M R.X p.N (Def46.sumTo Z (n - 1)).om d).g l s) i mt
      (fun j m _ ↦ (Cc * p.N⁻¹ * (ΛP * p.N⁻¹) * aSω) * (Cc * ΛP) ^ m * (rowG c' j * Rr ^ j)))
    (hX : ∀ d : Fin 2, NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x) i mt
      (fun j m t ↦ ‖R.xiN t‖ * GX ^ m * (rowG c' j * Rr ^ j)))
    (hXn : NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd 0 (R.X t) x - pd 0 (R.X t) 0) i mt
      (fun j m _ ↦ if 2 ≤ m then GX2 * K.P ^ m * (rowG c' j * Rr ^ j) else 0))
    (l : ℕ) (s : Fin 2) :
    NodeTimeRows (Icc t₁ B.τ) ((trigToOm (Def46.FtOmTrig R p.N Z n)).g l s) i mt
      (fun j m t ↦
        ((4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c' ^ 6 *
            ((Cc * p.N⁻¹ * aZω t) * (aSω * ΛP) + (Cc * p.N⁻¹ * (ΛP * p.N⁻¹) * aZω t) *
              (aSω * (ΛP + 3 * c' ^ 6 * p.N * LB * ‖R.xiN t‖)) +
              ((Cc * p.N⁻¹ * aSω) * (aZω t * ΛP) + (Cc * p.N⁻¹ * (ΛP * p.N⁻¹) * aSω) *
                (aZω t * (ΛP + 3 * c' ^ 6 * p.N * LB * ‖R.xiN t‖))))))
          + 2 * (3 * c' ^ 6 * ((2 * K.P ^ 3 * (K.P / Λs) ^ 1) * (Cc * p.N⁻¹ * aZω t)))
          + 2 * (3 * c' ^ 6 * ((2 * K.P * (K.P / Λs) ^ 2) * ((|B.nu κ p.N * l| * aZ t) * ΛP)))
          + 2 * (|-(κ * (p.N * l))| * (3 * c' ^ 6 * ((GX2 * (K.P / Λs) ^ 2) * aZ t)))
          + 2 * (|-κ| * (aZ t * ΛP)))
        * (4 * Λs) ^ m * (rowG c' j * Rr ^ j)) := by
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hrow : ∀ j, 0 ≤ rowG c' j := fun j ↦ by unfold rowG; positivity
  have h24 : ∀ m : ℕ, (2 * Λs) ^ m ≤ (4 * Λs) ^ m :=
    fun m ↦ pow_le_pow_left₀ (by positivity) (by linarith) m
  have h14 : ∀ m : ℕ, ΛP ^ m ≤ (4 * Λs) ^ m := fun m ↦ pow_le_pow_left₀ hΛP (by linarith) m
  have hq := fun (s' : Fin 2) ↦ nodeRowsFt_quadOm ht₁τ hc' R hN Z n (jm := i) (mt := mt)
      (LB := LB) hL2 hL3 hL1
    (aL1 := fun t ↦ Cc * p.N⁻¹ * aZω t) (aS1 := fun t ↦ Cc * p.N⁻¹ * (ΛP * p.N⁻¹) * aZω t)
    (aL2 := fun _ ↦ Cc * p.N⁻¹ * aSω) (aS2 := fun _ ↦ Cc * p.N⁻¹ * (ΛP * p.N⁻¹) * aSω)
    (aQ1 := fun _ ↦ aSω) (aQ2 := aZω) (aX := fun t ↦ ‖R.xiN t‖)
    (fun t ↦ by have := haZω t; positivity) (fun t ↦ by
      have := haZω t; positivity) (fun _ ↦ by positivity)
    (fun _ ↦ by positivity) (fun _ ↦ haSω) haZω (fun t ↦ norm_nonneg _)
    (Λa := Cc * ΛP) (Λb := Cc * ΛP) (Λq := ΛP) (Λx := GX) (Λ := Λs) (Rr := Rr)
    (by positivity) hCΛ (by positivity) hCΛ hΛP hΛPs hGX hGXs hR
    hLead1 hSub1 hLead2 hSub2 hSωu hZωu hX l s'
  have ht' : ∀ s' : Fin 2, NodeTimeRows (Icc t₁ B.τ) ((Def46.FtOm_taylor R p.N Z n).g l s') i mt
      (fun j m t ↦ (2 * (3 * c' ^ 6 * ((2 * K.P ^ 3 * (K.P / Λs) ^ 1) * (Cc * p.N⁻¹ * aZω t)))) *
        (4 * Λs) ^ m *
        (rowG c' j * Rr ^ j)) := by
    intro s'
    by_cases hlL : l ≤ (Z n).om.L
    · have ht := nodeRowsFt_taylorOm p R K hH hBT ht₁ ht₁τ hc' p.N Z n l s' (jm := i)
          (mt := mt) le_rfl
        (aU := fun t ↦ Cc * p.N⁻¹ * aZω t) (fun t ↦ by have := haZω t; positivity) (Λ₂ := Cc * ΛP)
          (Λ := Λs) (Θ₂ := Rr)
        (Θ := Rr) hPs (by positivity) hCΛ hLR hR le_rfl (fun d ↦ hTot1 d l s' hlL)
      refine nodeRows_mono ht le_rfl le_rfl fun j _ m _ t _ ↦ ?_
      have := haZω t; have := hrow j
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h24 m) (by positivity))
          (by positivity)
    · have e : ∀ t, (Def46.FtOm_taylor R p.N Z n).g l s' t = fun _ ↦ 0 := fun t ↦ by
        funext x
        change (if l ≤ (Z n).om.L then
            pd 0 (B.PMOm p.M t) x * (uMpres p.M R.X p.N (Z n).om 0).g l s' t x else 0) +
          (if l ≤
            (Z n).om.L then
            pd 1 (B.PMOm p.M t) x * (uMpres p.M R.X p.N (Z n).om 1).g l s' t x else 0) = 0
        rw [ite_eq_right hlL, ite_eq_right hlL, add_zero]
      have hz := nodeRows_zero_le (Icc t₁ B.τ) (jm := i) (mt := mt)
        (A := fun j m t ↦
          (2 * (3 * c' ^ 6 * ((2 * K.P ^ 3 * (K.P / Λs) ^ 1) * (Cc * p.N⁻¹ * aZω t)))) *
          (4 * Λs) ^ m *
          (rowG c' j * Rr ^ j)) (fun j _ m _ t _ ↦ by have := haZω t; have := hrow j; positivity)
      exact nodeRows_congr hz one_pos (g := (Def46.FtOm_taylor R p.N Z n).g l s') fun t _ x _ ↦ by
        rw [e t]
  have htr := fun (s' : Fin 2) ↦
      nodeRowsFt_transportOm p R K hH hBT ht₁ ht₁τ hc' p.N Z n l s' (jm := i) (mt := mt) le_rfl
    (aZ := fun t ↦ |B.nu κ p.N * l| * aZ t) (fun t ↦ by have := haZ t; positivity) (Λ₂ := ΛP)
      (Λ := Λs) (Θ₂ := Rr) (Θ := Rr)
    hPs hΛP hΛPs hLR hR le_rfl (fun q ↦ hZω l q)
  have htr' := fun (s' : Fin 2) ↦ nodeRows_mono (htr s') le_rfl le_rfl fun j _ m _ t _ ↦
    show (2 * (3 * c' ^ 6 * ((2 * K.P * (K.P / Λs) ^ 2) * ((|B.nu κ p.N * l| * aZ t) * ΛP)))) *
      (2 * Λs) ^ m * (rowG c' j * Rr ^ j) ≤
      (2 * (3 * c' ^ 6 * ((2 * K.P * (K.P / Λs) ^ 2) * ((|B.nu κ p.N * l| * aZ t) * ΛP)))) *
        (4 * Λs) ^ m * (rowG c' j * Rr ^ j) from by
      have := haZ t; have := hrow j
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h24 m) (by positivity))
          (by positivity)
  have hZθ' := fun (l' : ℕ) (q : Fin 2) ↦
      nodeRows_mono (hZθ l' q) le_rfl (Nat.le_succ mt) fun _ _ _ _ _ _ ↦ le_rfl
  have hcu := fun (s' : Fin 2) ↦ nodeRowsFt_torqueCurv ht₁τ R hc' p.N Z n l s' (jm := i)
      (mt := mt) (aZ := aZ) haZ
    (aX := GX2) (PX := K.P) (Λ₂ := ΛP) (Λ := Λs) (Θ₁ := Rr) (Θ₂ := Rr) (Θ := Rr)
    hGX2 hP0 hPs hΛP hΛPs hΛs hR le_rfl hR le_rfl hXn (fun q ↦ hZθ' l q)
  have hcu' := fun (s' : Fin 2) ↦ nodeRows_mono (hcu s') le_rfl le_rfl fun j _ m _ t _ ↦
    show (2 * (|-(κ * (p.N * l))| * (3 * c' ^ 6 * ((GX2 * (K.P / Λs) ^ 2) * aZ t)))) * (2 * Λs) ^
      m * (rowG c' j * Rr ^ j) ≤
      (2 * (|-(κ * (p.N * l))| * (3 * c' ^ 6 * ((GX2 * (K.P / Λs) ^ 2) * aZ t)))) * (4 * Λs) ^ m *
        (rowG c' j * Rr ^ j) from by
      have := haZ t; have := hrow j
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h24 m) (by positivity))
          (by positivity)
  have hen := fun (s' : Fin 2) ↦ nodeRowsFt_torqueEnv ht₁τ R hc' p.N Z n l s' (jm := i)
      (mt := mt) (aZ := aZ) haZ
    (Λ₂ := ΛP) (Θ₂ := Rr) hΛP hR (fun q ↦ hZθ l q)
  have hen' := fun (s' : Fin 2) ↦ nodeRows_mono (hen s') le_rfl le_rfl fun j _ m _ t _ ↦
    show (2 * (|-κ| * (aZ t * ΛP))) * ΛP ^ m * (rowG c' j * Rr ^ j) ≤
      (2 * (|-κ| * (aZ t * ΛP))) * (4 * Λs) ^ m * (rowG c' j * Rr ^ j) from by
      have := haZ t; have := hrow j
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h14 m) (by positivity))
          (by positivity)
  have hsum := fun (s' : Fin 2) ↦
    nodeRows_presAdd ht₁τ _ _ l s'
      (nodeRows_presAdd ht₁τ _ _ l s'
        (nodeRows_presAdd ht₁τ _ _ l s' (nodeRows_presAdd ht₁τ _ _ l s' (hq s') (ht' s')) (htr' s'))
        (hcu' s')) (hen' s')
  have hT := nodeRows_trigToOm ht₁τ (Def46.FtOmTrig R p.N Z n) l s (hsum 0) (hsum 1)
  exact nodeRows_mono hT le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)

/-- Node rows of the error a piece passes on. Above a threshold there are `k₀ ≥ 1` and `c₀ ≥ 2` such
that, after the ramp, on `[t₁, τ]` with `t₁ ≥ t_in + 1/Nprev`, for every `c ≥ c₀` with
`c (log N)^c N^(2β) ≤ N`, every `1 ≤ n < M` and every number `mt ≤ 2M + 3 + M(2M + 2)` of space
derivatives the following holds. If pieces `1` to `n` have node rows of order `i` in time and
`mt + 2M + 2` in space with size `c (log N)^c envScale`, inverse length `c (log N)^c N^(2β)` and
rate `c (L + bbar σ)`, then the error `Ftilde n` has node rows of orders `i` and `mt` with `c^k₀` in
place of `c` and the envelope `envScale_(n + 1)` of the next piece, and with the factor `|ν l| + N`
for the vorticity. -/
theorem nodeRowsFt_all (Pr : Profiles) (β Cg : ℝ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (c : ℝ), c₀ ≤ c → c * Real.log p.N ^ c * lamPow p 1 ≤ p.N → ∀ (n : ℕ), 1 ≤ n → n < p.M →
      ∀ (mt : ℕ), mt ≤ 2 * p.M + 3 + p.M * (2 * p.M + 2) →
      (∀ n', 1 ≤ n' → n' ≤ n → ∀ (l : ℕ) (q : Fin 2),
        NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').th.g l q) i (mt + 2 * p.M + 2)
            (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n' t) *
              (c * Real.log p.N ^ c * lamPow p 1) ^ m *
              (rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
          NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').om.g l q) i (mt + 2 * p.M + 2)
            (fun j m t ↦ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R n' t) *
              (c * Real.log p.N ^ c * lamPow p 1) ^ m *
                (rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)))) →
      ∀ (l : ℕ) (q : Fin 2),
        NodeTimeRows (Icc t₁ B.τ) ((Ftilde Pr p R Nprev n).th.g l q) i mt
            (fun j m t ↦ (c ^ k₀ * Real.log p.N ^ (c ^ k₀) * envScale p R (n + 1) t) *
              (c ^ k₀ * Real.log p.N ^ (c ^ k₀) * lamPow p 1) ^ m *
                (rowG (c ^ k₀) j * (c ^ k₀ * (L + bbar * B.sigma κ)) ^ j)) ∧
          NodeTimeRows (Icc t₁ B.τ) ((Ftilde Pr p R Nprev n).om.g l q) i mt
            (fun j m t ↦ (|B.nu κ p.N * l| + p.N) *
              ((c ^ k₀ * Real.log p.N ^ (c ^ k₀) * envScale p R (n + 1) t) *
              (c ^ k₀ * Real.log p.N ^ (c ^ k₀) * lamPow p 1) ^ m *
                (rowG (c ^ k₀) j * (c ^ k₀ * (L + bbar * B.sigma κ)) ^ j))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 2, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨k, hk1, cu, hcu2, Nu, hU⟩ := nodeRows_uM_recipe Pr β Cg
  obtain ⟨cX, hcX2, NX, hDX⟩ := nodeRows_dX_recipe_split Pr β Cg
  obtain ⟨cD, hcD2, ND, hDN⟩ := nodeRows_dX_node_split Pr β Cg
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ = 20 * k + 6 * M₀ + 60 := ⟨_, rfl⟩
  have hk₀1 : 1 ≤ k₀ := by omega
  refine ⟨k₀, hk₀1, max (max cu (max cX cD)) (3 * |Cg| + 16), ?_, max (max Nu NX) ND, ?_⟩
  · have : (16 : ℝ) ≤ 3 * |Cg| + 16 := by linarith [abs_nonneg Cg]
    exact le_trans (by norm_num) ((this).trans (le_max_right _ _))
  intro p hpβ hpN κ B R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB c hc hΛN n hn
      hnM mt hmt hIH l q
  have hcu : cu ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hcX : cX ≤ c :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hcD : cD ≤ c :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hcCg : 3 * |Cg| + 16 ≤ c := (le_max_right _ _).trans hc
  have hNu : Nu ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hNX : NX ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hND : ND ≤ p.N := (le_max_right _ _).trans hpN
  have hc2 : 2 ≤ c := by linarith [abs_nonneg Cg]
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ), hG.N_ge]
  have hlog : 1 ≤ Real.log p.N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hG.N_ge
  have hlog0 : 0 < Real.log p.N := by linarith
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hL0 : 0 ≤ L := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hG1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hG0 : 0 ≤ p.gauge Cg := by linarith
  have hGdef : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hMX := Xt_le_gauge p R K hH hG
  have hMX1 : 1 ≤ p.gauge Cg ^ 2 := one_le_pow₀ hG1
  have hlam1 : 1 ≤ lamPow p 1 := by
    unfold lamPow; exact Real.one_le_rpow hN1 (by have := p.β_pos; positivity)
  have hlam0 : 0 ≤ lamPow p 1 := by linarith
  have henv0 : ∀ k' t, t ∈ Icc t₁ B.τ → 0 ≤ envScale p R k' t :=
    fun k' t ht ↦ (env_basic_pos p R hG hA k' t (hera ht)).2.2.2
  have hν0 : 0 ≤ B.nu κ p.N := (env_basic_pos p R hG hA 1 t₁ (hera ⟨le_rfl, ht₁τ.le⟩)).2.2.1
  have hM : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  obtain ⟨A, hA'⟩ : ∃ A : ℝ, A = c * Real.log p.N ^ c := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [hA']; exact one_le_mul_of_one_le_of_one_le hc1 (Real.one_le_rpow hlog hc0)
  obtain ⟨ΛP, hΛP⟩ : ∃ ΛP : ℝ, ΛP = c * Real.log p.N ^ c * lamPow p 1 := ⟨_, rfl⟩
  have hΛP1 : lamPow p 1 ≤ ΛP := by
    rw [hΛP]; exact le_mul_of_one_le_left hlam0 (by rw [← hA']; exact hA1)
  have hΛP0 : 0 ≤ ΛP := hlam0.trans hΛP1
  obtain ⟨_, _⟩ : ∃ Θ : ℝ, Θ = L + bbar * B.sigma κ := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = c ^ k := ⟨_, rfl⟩
  have hcc' : c ≤ c' := by rw [hc']; exact le_self_pow₀ hc1 (by omega)
  have hc'2 : 2 ≤ c' := hc2.trans hcc'
  have hc'1 : 1 ≤ c' := by linarith
  have hc'0 : 0 ≤ c' := by linarith
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = c ^ k * Real.log p.N ^ (c ^ k) := ⟨_, rfl⟩
  have hCc1 : 1 ≤ Cc := by
    rw [hCc, ← hc']; exact one_le_mul_of_one_le_of_one_le hc'1 (Real.one_le_rpow hlog hc'0)
  have hCc0 : 0 ≤ Cc := by linarith
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℝ, Rr = c ^ k * (c * (L + bbar * B.sigma κ)) := ⟨_, rfl⟩
  have hRP : L + K.P ^ 2 ≤ c * (L + bbar * B.sigma κ) := by
    calc L + K.P ^ 2 ≤ L + L := by linarith [hBT.P2_le]
      _ = 2 * L := by ring
      _ ≤ c * L := mul_le_mul_of_nonneg_right hc2 hL0
      _ ≤ c * (L + bbar * B.sigma κ) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hbbar hσ)) hc0
  have hRr0 : 0 ≤ Rr := by rw [hRr]; positivity
  have hLRr : L ≤ Rr := by
    rw [hRr, ← hc']
    have h1 : L ≤ c * (L + bbar * B.sigma κ) :=
      le_trans (by nlinarith [hBT.P2_le, sq_nonneg K.P]) hRP
    exact h1.trans (le_mul_of_one_le_left (by positivity) hc'1)
  have hRPRr : c * (L + bbar * B.sigma κ) ≤ Rr := by
    rw [hRr, ← hc']; exact le_mul_of_one_le_left (by positivity) hc'1
  have hXRr : L + K.P ^ 2 ≤ Rr := hRP.trans hRPRr
  obtain ⟨Λs, hΛs⟩ : ∃ Λs : ℝ, Λs = Cc * ΛP := ⟨_, rfl⟩
  have hΛs1 : 1 ≤ Λs := by rw [hΛs]; exact one_le_mul_of_one_le_of_one_le hCc1 (hlam1.trans hΛP1)
  have hΛs0 : 0 < Λs := by linarith
  have hΛPΛs : ΛP ≤ Λs := by rw [hΛs]; exact le_mul_of_one_le_left hΛP0 hCc1
  have hCcΛs : Cc ≤ Λs := by rw [hΛs]; exact le_mul_of_one_le_right hCc0 (hlam1.trans hΛP1)
  have hG3Cc : 2 * p.gauge Cg ^ 3 ≤ Cc := by
    rw [hCc, hGdef, ← Real.rpow_natCast, ← Real.rpow_mul hlog0.le]
    have hexp : Cg * ((3 : ℕ) : ℝ) ≤ c ^ k := by
      have : Cg ≤ |Cg| := le_abs_self Cg
      have : c ≤ c ^ k := by rw [← hc']; exact hcc'
      push_cast; linarith
    have h1 : Real.log p.N ^ (Cg * ((3 : ℕ) : ℝ)) ≤ Real.log p.N ^ (c ^ k) :=
      Real.rpow_le_rpow_of_exponent_le hlog hexp
    have h2 : (2 : ℝ) ≤ c ^ k := by rw [← hc']; exact hc'2
    have h0 : 0 ≤ Real.log p.N ^ (Cg * ((3 : ℕ) : ℝ)) := Real.rpow_nonneg hlog0.le _
    exact mul_le_mul h2 h1 h0 (by positivity)
  have hG3 : p.gauge Cg ≤ p.gauge Cg ^ 3 := le_self_pow₀ hG1 (by norm_num)
  have hPΛs : K.P ≤ Λs := by
    have : K.P ≤ 2 * p.gauge Cg ^ 3 := by linarith [hG.P, pow_nonneg hG0 3]
    exact this.trans (hG3Cc.trans hCcΛs)
  have hXΛs : 2 * p.gauge Cg ^ 2 * K.P ≤ Λs := by
    have : 2 * p.gauge Cg ^ 2 * K.P ≤ 2 * p.gauge Cg ^ 3 := by
      have h := mul_le_mul_of_nonneg_left hG.P (by positivity : (0 : ℝ) ≤ 2 * p.gauge Cg ^ 2)
      calc 2 * p.gauge Cg ^ 2 * K.P ≤ 2 * p.gauge Cg ^ 2 * p.gauge Cg := h
        _ = 2 * p.gauge Cg ^ 3 := by ring
    exact this.trans (hG3Cc.trans hCcΛs)
  obtain ⟨hEc, hLp, hSc⟩ := nodeRowsFt_all_aux_env Pr R K hG hA hBT ht₁ ht₁τ hbbar hc2 (c' := c)
    (R' := c * (L + bbar * B.sigma κ)) le_rfl le_rfl (mt + 2 * p.M + 2) hIH
  obtain ⟨hE', -, hS'⟩ := nodeRowsFt_all_aux_env Pr R K hG hA hBT ht₁ ht₁τ hbbar hc2 (c' := c')
      (R' := Rr)
    hcc' hRPRr (mt + 2 * p.M + 2) hIH
  have hmt1 : mt + 1 ≤ mt + 2 * p.M + 2 := by omega
  have hmtU : mt + 1 + 2 * p.M ≤ mt + 2 * p.M + 2 := by omega
  have hLBn : (pieceFam Pr p R Nprev n n).th.L ≤ 2 ^ (n + 1) ∧
      (pieceFam Pr p R Nprev n n).om.L ≤ 2 ^ (n + 1) :=
    ⟨(hLp n hn le_rfl).1.trans (Nat.pow_le_pow_right (by norm_num) (by omega)),
     (hLp n hn le_rfl).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
  have hLBs : (Def46.sumTo (pieceFam Pr p R Nprev n) n).th.L ≤ 2 ^ (n + 1) ∧
      (Def46.sumTo (pieceFam Pr p R Nprev n) n).om.L ≤ 2 ^ (n + 1) ∧
      (Def46.sumTo (pieceFam Pr p R Nprev n) (n - 1)).om.L ≤ 2 ^ (n + 1) :=
    ⟨(hSc n le_rfl).1.trans (Nat.pow_le_pow_right (by norm_num) (by omega)),
     (hSc n le_rfl).2.1.trans (Nat.pow_le_pow_right (by norm_num) (by omega)),
     (hSc (n - 1) (by omega)).2.1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
  obtain ⟨aZ, haZ⟩ : ∃ aZ : ℝ → ℝ, aZ = fun t ↦ A * max (envScale p R n t) 0 := ⟨_, rfl⟩
  have haZ0 : ∀ t, 0 ≤ aZ t := fun t ↦ by rw [haZ]; positivity
  have haZeq : ∀ t ∈ Icc t₁ B.τ, aZ t = c * Real.log p.N ^ c * envScale p R n t := fun t ht ↦ by
    cas
  obtain ⟨aZω, haZω⟩ : ∃ aZω : ℝ → ℝ, aZω = fun t ↦ |B.nu κ p.N| * 2 ^ n * aZ t := ⟨_, rfl⟩
  have haZω0 : ∀ t, 0 ≤ aZω t := fun t ↦ by rw [haZω]; have := haZ0 t; positivity
  obtain ⟨aSθ, haSθ⟩ : ∃ aSθ : ℝ, aSθ = (n : ℝ) * (c * Real.log p.N ^ c * (2 * p.thetaPark)) :=
    ⟨_, rfl⟩
  have hTpark : 0 ≤ p.thetaPark := by
    unfold LayerParams.thetaPark; exact Real.rpow_nonneg hNpos.le _
  have haSθ0 : 0 ≤ aSθ := by rw [haSθ]; positivity
  obtain ⟨aSω, haSω⟩ : ∃ aSω : ℝ, aSω = |B.nu κ p.N| * 2 ^ (n + 1) * aSθ := ⟨_, rfl⟩
  have haSω0 : 0 ≤ aSω := by rw [haSω]; positivity
  have hrow' : ∀ j, 0 ≤ rowG c' j := fun j ↦ by unfold rowG; positivity
  have hrowc : ∀ j, 0 ≤ rowG c j := fun j ↦ by unfold rowG; positivity
  have hZθ : ∀ (l' : ℕ) (q' : Fin 2),
      NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev n n).th.g l' q') i (mt + 1)
      (fun j m t ↦ aZ t * ΛP ^ m * (rowG c' j * Rr ^ j)) := fun l' q' ↦
    nodeRows_mono (hE' n hn le_rfl l' q').1 le_rfl hmt1 fun j _ m _ t ht ↦
      le_of_eq (by rw [haZeq t ht, hΛP])
  have hZω : ∀ (l' : ℕ) (q' : Fin 2),
      NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev n n).om.g l' q') i (mt + 1)
      (fun j m t ↦ (|B.nu κ p.N * l'| * aZ t) * ΛP ^ m * (rowG c' j * Rr ^ j)) := fun l' q' ↦
    nodeRows_mono (hE' n hn le_rfl l' q').2.1 le_rfl hmt1 fun j _ m _ t ht ↦
      le_of_eq (by rw [haZeq t ht, hΛP])
  have hZωu1 : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (pieceFam Pr p R Nprev n n).om.L →
      NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev n n).om.g l' q') i (mt + 1)
      (fun j m t ↦ aZω t * ΛP ^ m * (rowG c' j * Rr ^ j)) := fun l' q' hl' ↦
    nodeRows_mono ((hE' n hn le_rfl l' q').2.2 hl') le_rfl hmt1 fun j _ m _ t ht ↦
      le_of_eq (by rw [haZω]; simp only; rw [haZeq t ht, hΛP])
  have hZωu : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (pieceFam Pr p R Nprev n n).om.L →
      NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev n n).om.g l' q') i mt
      (fun j m t ↦ aZω t * ΛP ^ m * (rowG c' j * Rr ^ j)) := fun l' q' hl' ↦
    nodeRows_mono (hZωu1 l' q' hl') le_rfl (Nat.le_succ mt) fun _ _ _ _ _ _ ↦ le_rfl
  have hSθ : ∀ (l' : ℕ) (q' : Fin 2),
      NodeTimeRows (Icc t₁ B.τ) ((Def46.sumTo (pieceFam Pr p R Nprev n) n).th.g l' q') i
      (mt + 1) (fun j m _ ↦ aSθ * ΛP ^ m * (rowG c' j * Rr ^ j)) := fun l' q' ↦
    nodeRows_mono ((hS' n le_rfl).2.2 l' q').1 le_rfl hmt1 fun j _ m _ t _ ↦
      le_of_eq (by rw [haSθ, hΛP])
  have hSωle : ∀ (n'' : ℕ), n'' ≤ n → ∀ (X : ℝ), 0 ≤ X →
      |B.nu κ p.N| * 2 ^ n'' * ((n'' : ℝ) * (c * Real.log p.N ^ c * (2 * p.thetaPark))) *
          X ≤ aSω * X := by
    intro n'' hn'' X hX
    refine mul_le_mul_of_nonneg_right ?_ hX
    rw [haSω, haSθ]
    have h2 : (2 : ℝ) ^ n'' ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hn1 : (n'' : ℝ) ≤ n := by exact_mod_cast hn''
    calc |B.nu κ p.N| * 2 ^ n'' * ((n'' : ℝ) * (c * Real.log p.N ^ c * (2 * p.thetaPark)))
        = (2 ^ n'' * (n'' : ℝ)) *
          (|B.nu κ p.N| * (c * Real.log p.N ^ c * (2 * p.thetaPark))) := by ring
      _ ≤ (2 ^ (n + 1) * (n : ℝ)) * (|B.nu κ p.N| * (c * Real.log p.N ^ c * (2 * p.thetaPark))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h2 hn1 (Nat.cast_nonneg _) (by positivity))
            (by positivity)
      _ = _ := by ring
  have hSωu : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (Def46.sumTo (pieceFam Pr p R Nprev n) n).om.L →
      NodeTimeRows (Icc t₁ B.τ) ((Def46.sumTo (pieceFam Pr p R Nprev n) n).om.g l' q') i (mt + 1)
      (fun j m _ ↦ aSω * ΛP ^ m * (rowG c' j * Rr ^ j)) := fun l' q' hl' ↦
    nodeRows_mono (((hS' n le_rfl).2.2 l' q').2.2 hl') le_rfl hmt1 fun j _ m _ t _ ↦ by
      rw [hΛP, mul_assoc, mul_assoc aSω]; exact hSωle n le_rfl _ (by have := hrow' j; positivity)
  have hU1 :=
    fun (l' : ℕ) (hl' : l' ≤ (pieceFam Pr p R Nprev n n).om.L) (d s' : Fin 2) ↦
      hU p hpβ hNu R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB c hcu
      (pieceFam Pr p R Nprev n n).om i
      (Nat.le_succ i) mt hmt l' aZω haZω0 ΛP (c * (L + bbar * B.sigma κ)) hΛP1
        (by rw [hΛP]; exact hΛN) hRP
      (fun q' ↦ nodeRows_mono ((hEc n hn le_rfl l' q').2.2 hl') le_rfl hmtU fun j _ m _ t ht ↦
        le_of_eq (by rw [haZω]; simp only; rw [haZeq t ht, hΛP])) d s'
  have hU2 :=
    fun (l' : ℕ) (hl' : l' ≤ (Def46.sumTo (pieceFam Pr p R Nprev n) (n - 1)).om.L) (d s' : Fin 2) ↦
      hU p hpβ hNu R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB c hcu
      (Def46.sumTo (pieceFam Pr p R Nprev n) (n - 1)).om i (Nat.le_succ i) mt hmt l' (fun _ ↦ aSω)
        (fun _ ↦ haSω0) ΛP
      (c * (L + bbar * B.sigma κ)) hΛP1 (by rw [hΛP]; exact hΛN) hRP
      (fun q' ↦ nodeRows_mono (((hSc (n - 1) (by omega)).2.2 l' q').2.2 hl') le_rfl hmtU
        fun j _ m _ t _ ↦ by
        rw [hΛP, mul_assoc, mul_assoc aSω]; exact hSωle (n - 1) (by omega) _
            (by have := hrowc j; positivity)) d s'
  have hUcf : ∀ (l' : ℕ) (d : Fin 2), NodeTimeRows (Icc t₁ B.τ)
      (fun t x ↦ uMleadCoef p.N (fun y ↦ (l' : ℝ) * R.X t y) d x - perp ((l' : ℝ) • R.xi p.N t) d /
        ‖(l' : ℝ) • R.xi p.N t‖ ^ 2) i mt
      (fun j m _ ↦ if 2 ≤ m then (Cc * p.N⁻¹) * Cc ^ m * (rowG c' j * Rr ^ j) else 0) := by
    intro l' d
    have h :=
      (hU p hpβ hNu R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB c hcu
          (pieceFam Pr p R Nprev n n).om i
      (Nat.le_succ i) mt hmt l' (fun t ↦ |B.nu κ p.N * l'| * aZ t) (fun t ↦ by
        have := haZ0 t; positivity) ΛP
      (c * (L + bbar * B.sigma κ)) hΛP1 (by rw [hΛP]; exact hΛN) hRP
      (fun q' ↦ nodeRows_mono ((hEc n hn le_rfl l' q').2.1) le_rfl hmtU fun j _ m _ t ht ↦
        le_of_eq (by rw [haZeq t ht, hΛP])) d 0).2.1
    exact nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ by rw [hCc, hRr, hc']
  obtain ⟨-, -, -, -, hdX⟩ :=
    hDX p hpβ hNX R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB (p.gauge Cg ^ 2) hMX hMX1
  have hX : ∀ d : Fin 2, NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x) i mt
      (fun j m t ↦ ‖R.xiN t‖ * (2 * p.gauge Cg ^ 2 * K.P) ^ m * (rowG c' j * Rr ^ j)) := by
    intro d
    refine nodeRows_mono (hdX mt d) (Nat.le_succ i) le_rfl fun j _ m _ t _ ↦ ?_
    have hr : rowG cX j ≤ rowG c' j := pow_le_pow_left₀ (by linarith) (hcX.trans hcc') _
    have hr0 : 0 ≤ rowG cX j := by unfold rowG; exact pow_nonneg (by linarith) _
    exact mul_le_mul_of_nonneg_left
        (mul_le_mul hr (pow_le_pow_left₀ (by positivity) hXRr j) (by positivity) (hr0.trans hr))
      (by positivity)
  obtain ⟨-, hdXn⟩ := hDN p hpβ hND R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB (p.gauge Cg ^ 2)
      hMX hMX1 mt (0 : Fin 2)
  have hfacts := nodeFacts_X p R K hH
  have hXn : NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd 0 (R.X t) x - pd 0 (R.X t) 0) i mt
      (fun j m _ ↦ if 2 ≤ m then p.gauge Cg ^ 2 * K.P ^ m * (rowG c' j * Rr ^ j) else 0) := by
    have h := nodeRows_congr hdXn one_pos (g := fun t x ↦ pd 0 (R.X t) x - pd 0 (R.X t) 0)
        fun t ht x _ ↦ by
      show pd 0 (R.X t) x - R.xiN t 0 = pd 0 (R.X t) x - pd 0 (R.X t) 0
      rw [(hfacts t (hera ht)).1 0]
    refine nodeRows_mono h (Nat.le_succ i) le_rfl fun j _ m _ t _ ↦ ?_
    split_ifs with hm
    · have hr : rowG cD j ≤ rowG c' j := pow_le_pow_left₀ (by linarith) (hcD.trans hcc') _
      have hr0 : 0 ≤ rowG cD j := by unfold rowG; exact pow_nonneg (by linarith) _
      exact mul_le_mul_of_nonneg_left
          (mul_le_mul hr (pow_le_pow_left₀ (by positivity) hXRr j) (by positivity) (hr0.trans hr))
        (by positivity)
    · exact le_rfl
  have hΘraw := nodeRowsFt_all_aux_th p R K hH hBT ht₁' ht₁τ hc'2 hNpos.le (pieceFam Pr p R Nprev n)
      n mt (2 ^ (n + 1))
    hLBn.2 hLBs.1 hLBs.2.2 hLBn.1 haZ0 haZω0 haSθ0 haSω0 hCc0 hΛP0 hΛPΛs hCcΛs
      (le_of_eq hΛs.symm) hPΛs
    (by positivity) hXΛs hΛs0 hLRr hRr0 hZθ hZωu hSθ
    (fun d l' s' hl' ↦ nodeRows_mono (hU1 l' hl' d s').2.2.1 le_rfl le_rfl fun j _ m _ t _ ↦
      le_of_eq (by rw [hCc, hRr, hc']))
    (fun d l' s' hl' ↦ nodeRows_mono (hU1 l' hl' d s').2.2.2.1 le_rfl le_rfl fun j _ m _ t _ ↦
      le_of_eq (by rw [hCc, hRr, hc']))
    (fun d l' s' hl' ↦ nodeRows_mono (hU1 l' hl' d s').2.2.2.2 le_rfl le_rfl fun j _ m _ t _ ↦
      le_of_eq (by rw [hCc, hRr, hc']))
    (fun d l' s' hl' ↦ nodeRows_mono (hU2 l' hl' d s').2.2.1 le_rfl le_rfl fun j _ m _ t _ ↦
      le_of_eq (by rw [hCc, hRr, hc']))
    (fun d l' s' hl' ↦ nodeRows_mono (hU2 l' hl' d s').2.2.2.1 le_rfl le_rfl fun j _ m _ t _ ↦
      le_of_eq (by rw [hCc, hRr, hc']))
    (fun d l' ↦ hUcf l' d) hX l q
  have hΩraw := fun (s' : Fin 2) ↦
      nodeRowsFt_all_aux_om p R K hH hBT ht₁' ht₁τ hc'2 hNpos.le (pieceFam Pr p R Nprev n) n
      mt (2 ^ (n + 1))
    hLBn.2 hLBs.2.1 hLBs.2.2 haZ0 haZω0 haSω0 hCc0 hΛP0 hΛPΛs (le_of_eq hΛs.symm) hPΛs
      (by positivity) hXΛs
    (by positivity : (0 : ℝ) ≤ p.gauge Cg ^ 2) hΛs0 hLRr hRr0 hZθ hZω hZωu1 hSωu
    (fun d l' s' hl' ↦ nodeRows_mono (hU1 l' hl' d s').2.2.1 le_rfl le_rfl fun j _ m _ t _ ↦
      le_of_eq (by rw [hCc, hRr, hc']))
    (fun d l' s' hl' ↦ nodeRows_mono (hU1 l' hl' d s').2.2.2.1 le_rfl le_rfl fun j _ m _ t _ ↦
      le_of_eq (by rw [hCc, hRr, hc']))
    (fun d l' s' hl' ↦ nodeRows_mono (hU1 l' hl' d s').2.2.2.2 le_rfl le_rfl fun j _ m _ t _ ↦
      le_of_eq (by rw [hCc, hRr, hc']))
    (fun d l' s' hl' ↦ nodeRows_mono (hU2 l' hl' d s').2.2.1 le_rfl le_rfl fun j _ m _ t _ ↦
      le_of_eq (by rw [hCc, hRr, hc']))
    (fun d l' s' hl' ↦ nodeRows_mono (hU2 l' hl' d s').2.2.2.1 le_rfl le_rfl fun j _ m _ t _ ↦
      le_of_eq (by rw [hCc, hRr, hc']))
    hX hXn l s'
  obtain ⟨cT, hcTdef⟩ : ∃ cT : ℝ, cT = c ^ k₀ := ⟨_, rfl⟩
  obtain ⟨LT, hLTdef⟩ : ∃ LT : ℝ, LT = Real.log p.N ^ (c ^ k₀) := ⟨_, rfl⟩
  have hLT0 : 0 ≤ LT := by rw [hLTdef]; exact Real.rpow_nonneg hlog0.le _
  have hkk₀ : k ≤ k₀ := by omega
  have hc'T : c' ≤ cT := by rw [hc', hcTdef]; exact pow_le_pow_right₀ hc1 hkk₀
  have hRrT : Rr ≤ cT * (L + bbar * B.sigma κ) := by
    rw [hRr, hcTdef, ← mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 (by omega)) hΘ0
  have hnM : n ≤ M₀ := by rw [← hM]; omega
  have hΛ4 : 4 * Λs ≤ cT * LT * lamPow p 1 := by
    rw [hΛs, hCc, hΛP, hcTdef, hLTdef]
    have h := nodeRowsFt_all_aux_polyΛ (k₀ := k₀) hc2 hlog hlam0 hk1 (by omega)
    simpa only [mul_assoc] using h
  have hBθ := nodeRowsFt_all_aux_polyTh (LN := Real.log p.N) (Cg := Cg)
      (n := n) hc2 hlog hcCg hk1 hnM hk₀
  have hBω := nodeRowsFt_all_aux_polyOm (LN := Real.log p.N) (Cg := Cg)
      (n := n) hc2 hlog hcCg hk1 hnM hk₀
  have hξG : ∀ t ∈ Icc t₁ B.τ, ‖R.xiN t‖ ≤ p.gauge Cg := fun t ht ↦ by
    have h1 := (hH.stretch t (hera ht)).2
    have h2 : (6.5 : ℝ) / p.psi0 ≤ 10 / p.psi0 :=
      div_le_div_of_nonneg_right (by norm_num) hG.psi0_pos.le
    exact h1.trans (h2.trans hG.gammaStar)
  have hsqrtG : Real.sqrt (p.gauge Cg) ≤ p.gauge Cg := by
    calc Real.sqrt (p.gauge Cg) ≤
          Real.sqrt (p.gauge Cg ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hG1 (by norm_num))
      _ = p.gauge Cg := Real.sqrt_sq hG0
  have hνNG : |B.nu κ p.N| ≤ p.N * p.gauge Cg := by
    rw [abs_of_nonneg hν0]
    change p.N * Real.sqrt (κ / B.Aflat) ≤ p.N * p.gauge Cg
    refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    have h1 : κ / B.Aflat ≤ p.gauge Cg := (div_le_self hG.kappa.1.le hG.Aflat.1).trans hG.kappa.2.1
    exact (Real.sqrt_le_sqrt h1).trans hsqrtG
  have hc'12 : c' ^ 12 = (c ^ k) ^ 12 := by rw [hc']
  have hlam1' : lamPow p 1 = p.N ^ (2 * p.β) := by unfold lamPow; simp
  have haSθ' : aSθ = (n : ℝ) * (A * (2 * p.N ^ (-1 + p.β))) := by
    rw [haSθ, hA']; unfold LayerParams.thetaPark; ring
  have haSω' : aSω = |B.nu κ p.N| * (2 * (2 : ℝ) ^ n) * aSθ := by rw [haSω, pow_succ]; ring
  have haZω' : ∀ t, aZω t = |B.nu κ p.N| * (2 : ℝ) ^ n * aZ t := fun t ↦ by rw [haZω]
  have htn : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hLB1 : (1 : ℝ) ≤ (((2 ^ (n + 1) : ℕ) : ℝ)) := by exact_mod_cast Nat.one_le_two_pow
  have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hΘP := fun t (ht : t ∈ Icc t₁ B.τ) ↦
    nodeRowsFt_all_aux_absTh (N := p.N) (β := p.β) (A := A) (Cc := Cc) (lam := lamPow p 1)
      (ΛP := ΛP) (Λs := Λs)
      (En := envScale p R n t) (E := envScale p R (n + 1) t) (ν := |B.nu κ p.N|) (aZt := aZ t)
      (aZωt := aZω t) (aSθ := aSθ)
      (aSω := aSω) (ξ := ‖R.xiN t‖) (KP := K.P) (G := p.gauge Cg) (c' := c')
      (LB := (((2 ^ (n + 1) : ℕ) : ℝ))) (nr := (n : ℝ))
      (tn := (2 : ℝ) ^ n) hN1 p.β_pos p.β_le hA1 hCc1 hc'1 hlam1' (by rw [hΛP, hA'])
        (by rw [hΛP]; exact hΛN) hΛs (henv0 n t ht)
      (nodeRowsFt_all_aux_envSucc p R t hNpos n) ((haZeq t ht).trans (by rw [hA'])) (haZω' t) htn
        (abs_nonneg _) hνNG
      haSθ' hnr haSω' (norm_nonneg _) (hξG t ht) K.P_one hG.P hG1 hLB1
  have hΘfin := nodeRowsFt_all_aux_shape (W := fun _ ↦ (1 : ℝ))
      (E := fun t ↦ envScale p R (n + 1) t) (cT := cT) (LT := LT)
    (lam := lamPow p 1) (Θ := L + bbar * B.sigma κ) hc'1 hc'T (fun _ _ ↦ zero_le_one)
      (fun t ht ↦ henv0 (n + 1) t ht) hLT0 hlam0
    hΘ0 (by positivity) hΛ4 hRr0 hRrT (fun t ht ↦ by
      refine (hΘP t ht).trans ?_
      rw [one_mul, hc'12]
      refine mul_le_mul_of_nonneg_right ?_ (henv0 (n + 1) t ht)
      rw [hCc, hA', hGdef, hcTdef, hLTdef]; exact hBθ) hΘraw
  have hνl : ∀ l' : ℕ, p.N * (l' : ℝ) ≤ p.gauge Cg * |B.nu κ p.N * l'| := by
    intro l'
    have hl0 : (0 : ℝ) ≤ l' := Nat.cast_nonneg _
    rw [abs_of_nonneg (mul_nonneg hν0 hl0)]
    have hA1' := hG.Aflat.1
    have hsq : (p.gauge Cg)⁻¹ ≤ Real.sqrt (κ / B.Aflat) := by
      have h1 : ((p.gauge Cg) ^ 2)⁻¹ ≤ κ / B.Aflat := by
        rw [le_div_iff₀ (by linarith)]
        calc (p.gauge Cg ^ 2)⁻¹ * B.Aflat ≤ (p.gauge Cg ^ 2)⁻¹ * p.gauge Cg :=
            mul_le_mul_of_nonneg_left hG.Aflat.2 (by positivity)
          _ = (p.gauge Cg)⁻¹ := by field_simp
          _ ≤ κ := hG.kappa.2.2
      calc (p.gauge Cg)⁻¹ = Real.sqrt (((p.gauge Cg) ^ 2)⁻¹) := by rw [Real.sqrt_inv,
          Real.sqrt_sq hG0]
        _ ≤ Real.sqrt (κ / B.Aflat) := Real.sqrt_le_sqrt h1
    have hν : p.N * (p.gauge Cg)⁻¹ ≤ B.nu κ p.N := by
      change p.N * (p.gauge Cg)⁻¹ ≤ p.N * Real.sqrt (κ / B.Aflat)
      exact mul_le_mul_of_nonneg_left hsq hNpos.le
    calc p.N * (l' : ℝ) = (p.N * (p.gauge Cg)⁻¹) * p.gauge Cg * l' := by field_simp
      _ ≤ B.nu κ p.N * p.gauge Cg * l' := by gcongr
      _ = p.gauge Cg * (B.nu κ p.N * l') := by ring
  have hΩP := fun t (ht : t ∈ Icc t₁ B.τ) ↦
    nodeRowsFt_all_aux_absOm (N := p.N) (β := p.β) (A := A) (Cc := Cc) (lam := lamPow p 1)
      (ΛP := ΛP) (Λs := Λs)
      (En := envScale p R n t) (E := envScale p R (n + 1) t) (ν := |B.nu κ p.N|) (aZt := aZ t)
      (aZωt := aZω t)
      (aSω := aSω) (ξ := ‖R.xiN t‖) (KP := K.P) (G := p.gauge Cg) (c' := c')
      (LB := (((2 ^ (n + 1) : ℕ) : ℝ))) (nr := (n : ℝ))
      (tn := (2 : ℝ) ^ n) (κ := κ) (GX2 := p.gauge Cg ^ 2) (l := (l : ℝ)) (νl := B.nu κ p.N * l)
      hN1 p.β_pos p.β_le hA1 hCc1 hc'1 hlam1' (by rw [hΛP, hA']) (by rw [hΛP]; exact hΛN)
        hΛs (henv0 n t ht)
      (nodeRowsFt_all_aux_envSucc p R t hNpos n) ((haZeq t ht).trans (by rw [hA'])) (haZω' t) htn
        (abs_nonneg _) hνNG
      hnr (by rw [haSω', haSθ']) (norm_nonneg _) (hξG t ht) K.P_one hG.P hG1 hLB1 hG.kappa.1.le
        hG.kappa.2.1 rfl (Nat.cast_nonneg l)
      (hνl l)
  have hΩfin := fun (s' : Fin 2) ↦ nodeRowsFt_all_aux_shape (W := fun _ ↦ |B.nu κ p.N * l| + p.N)
    (E := fun t ↦ envScale p R (n + 1) t) (cT := cT) (LT := LT) (lam := lamPow p 1)
      (Θ := L + bbar * B.sigma κ) hc'1 hc'T
    (fun _ _ ↦ by positivity) (fun t ht ↦ henv0 (n + 1) t ht) hLT0 hlam0 hΘ0 (by positivity) hΛ4
      hRr0 hRrT (fun t ht ↦ by
      refine (hΩP t ht).trans ?_
      rw [hc'12]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (henv0 (n + 1) t ht))
          (by positivity)
      rw [hCc, hA', hGdef, hcTdef, hLTdef]; exact hBω) (hΩraw s')
  refine ⟨nodeRows_mono hΘfin le_rfl le_rfl fun j _ m _ t _ ↦
      le_of_eq (by rw [hcTdef, hLTdef]; ring), ?_⟩
  have hom : (Ftilde Pr p R Nprev n).om =
      trigToOm (Def46.FtOmTrig R p.N (pieceFam Pr p R Nprev n) n) := rfl
  rw [hom]
  exact nodeRows_mono (hΩfin q) le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by rw [hcTdef, hLTdef])

end Layer
end BoussinesqBlowup
