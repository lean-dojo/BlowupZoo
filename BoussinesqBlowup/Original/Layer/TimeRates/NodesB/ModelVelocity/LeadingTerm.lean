/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Layer.TimeRates.NodesA
import BoussinesqBlowup.Original.Layer.TimeRates.T3.VelocityRows
import CAS.CEGA

/-!
# The leading term of the model velocity and its node rows

Splits the model velocity `uMpres` of a packet into its leading part `uMpresLead`, built from the
plane-wave coefficient `uMleadCoef`, and a remainder `uMpresSub` (`uMpres_split`), and splits
`presGrad` into the gradient of the coefficients and `presGradPhase` (`presGrad_split`). The
leading velocity does not transport the phase (`dot_uMlead_phase`) and equals the frozen plane-wave
coefficient at the node (`uMleadCoef_node`). Node rows of `uMleadCoef`, `uMpresLead` and
`uMpresSub` follow from those of the coefficients and the phase (`nodeRows_uMleadCoef`,
`nodeRows_uMpresSub`, `nodeRows_uMparts_of_rows`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

/-- The leading coefficient of the model velocity of a packet, `∇^⊥φ/(N |∇φ|²)` in component `m`:
the velocity of a plane wave along the local wave vector. -/
@[expose] def uMleadCoef (N : ℝ) (φl : R2 → ℝ) (m : Fin 2) (x : R2) : ℝ :=
  (if m = 0 then -(pd 1 φl x) else pd 0 φl x) / (N * gradSq φl x)

/-- The complex velocity envelope `uMenvC` without its leading term: the gradient of `A_K` plus
`i N ∇φ (A_K - A₀)`. -/
@[expose] def uMenvCSub (M : ℕ) (N : ℝ) (φl : R2 → ℝ) (g : R2 → ℝ) (i : Fin 2) (x : R2) : ℂ :=
  pdC i (parAK N φl g M) x + Complex.I * N * (pd i φl x : ℂ) * (parAK N φl g M x - parA N φl g 0 x)

/-- The model velocity packet built from `uMenvCSub`, the part of `uMpacket` beyond the leading
term. -/
@[expose] def uMpacketSub (M : ℕ) (N : ℝ) (φl : R2 → ℝ) (g : R2 → ℝ) (m : Fin 2) (x : R2) : ℝ × ℝ :=
  if m = 0 then ((uMenvCSub M N φl g 1 x).im, -(uMenvCSub M N φl g 1 x).re)
  else (-(uMenvCSub M N φl g 0 x).im, (uMenvCSub M N φl g 0 x).re)

/-- The leading part of the model velocity of a presentation: each coefficient times `uMleadCoef` of
its harmonic, placed in the matching slot. -/
@[expose] def uMpresLead (X : ℝ → R2 → ℝ) (N : ℝ) (P : Analysis.Pres) (m : Fin 2) : Analysis.Pres :=
  ⟨P.L, fun l s t x ↦ ∑ q : Fin 2,
    requad q (P.g l q t x * uMleadCoef N (fun y ↦ l * X t y) m x) 0 s⟩

/-- The rest of the model velocity of a presentation, built from `uMpacketSub` on every harmonic. -/
@[expose]
def uMpresSub (M : ℕ) (X : ℝ → R2 → ℝ) (N : ℝ) (P : Analysis.Pres) (m : Fin 2) : Analysis.Pres :=
  ⟨P.L, fun l s t x ↦ ∑ q : Fin 2,
    requad q (uMpacketSub M N (fun y ↦ l * X t y) (P.g l q t) m x).1
      (uMpacketSub M N (fun y ↦ l * X t y) (P.g l q t) m x).2 s⟩

/-- The part of `presGrad` where the derivative falls on the phase: `N l ∂ᵢX` times the
coefficients, with the two slots exchanged. -/
def presGradPhase (X : ℝ → R2 → ℝ) (N : ℝ) (i : Fin 2) (P : Analysis.Pres) : Analysis.Pres :=
  ⟨P.L, fun l s t x ↦
    if s = 0 then -(P.g l 1 t x * (N * l * pd i (X t) x)) else P.g l 0 t x * (N * l * pd i (X t) x)⟩

/-- `uMenvC = uMenvCSub + i N ∂ᵢφ A₀`. -/
private theorem uMpres_split_aux_envC (M : ℕ) (N : ℝ) (φl g : R2 → ℝ) (i : Fin 2) (x : R2) :
    uMenvC M N φl g i x = uMenvCSub M N φl g i x + Complex.I * N * (pd i φl x : ℂ) *
      parA N φl g 0 x := by
  unfold uMenvC uMenvCSub; ring

/-- The leading amplitude `A₀ = -g/(N² |∇φ|²)` is real. -/
private theorem uMpres_split_aux_a0 (N : ℝ) (φl g : R2 → ℝ) (x : R2) :
    (parA N φl g 0 x).re = -(g x / (N ^ 2 * gradSq φl x)) ∧ (parA N φl g 0 x).im = 0 := by
  simp only [parA]
  constructor
  · rw [Complex.neg_re, Complex.div_ofReal_re, Complex.ofReal_re]
  · rw [Complex.neg_im, Complex.div_ofReal_im, Complex.ofReal_im, zero_div, neg_zero]

/-- The algebra `N ∂ⱼφ (-g/(N²|∇φ|²)) = -g ∂ⱼφ/(N |∇φ|²)`. -/
private theorem uMpres_split_aux_scal (N : ℝ) (φl g : R2 → ℝ) (j : Fin 2) (x : R2) :
    N * pd j φl x * -(g x / (N ^ 2 * gradSq φl x)) = -(g x * (pd j φl x / (N * gradSq φl x))) := by
  cas

/-- The model velocity packet is `g uMleadCoef` in its sine entry plus the remainder packet
`uMpacketSub`. -/
private theorem uMpres_split_aux_packet (M : ℕ) (N : ℝ) (φl g : R2 → ℝ) (m : Fin 2) (x : R2) :
    (uMpacket M N φl g m x).1 = g x * uMleadCoef N φl m x + (uMpacketSub M N φl g m x).1 ∧
    (uMpacket M N φl g m x).2 = (uMpacketSub M N φl g m x).2 := by
  obtain ⟨hre, him⟩ := uMpres_split_aux_a0 N φl g x
  have hW : ∀ i, (uMenvC M N φl g i x).re = (uMenvCSub M N φl g i x).re ∧
      (uMenvC M N φl g i x).im = (uMenvCSub M N φl g i x).im +
        N * pd i φl x * (parA N φl g 0 x).re := by
    intro i
    rw [uMpres_split_aux_envC]
    constructor
    · simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, him]
    · simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, him]
  by_cases hm : m = 0
  · subst hm
    simp only [uMpacket, uMpacketSub, uMleadCoef, ite_true]
    refine ⟨?_, by rw [(hW 1).1]⟩
    rw [(hW 1).2, hre, uMpres_split_aux_scal]; ring
  · simp only [uMpacket, uMpacketSub, uMleadCoef, hm, ite_false]
    refine ⟨?_, by rw [(hW 0).1]⟩
    rw [(hW 0).2, hre, uMpres_split_aux_scal]; ring

/-- The model velocity of a presentation splits into its leading part `uMpresLead` and the rest
`uMpresSub`, coefficient by coefficient. -/
theorem uMpres_split (M : ℕ) (X : ℝ → R2 → ℝ) (N : ℝ) (P : Analysis.Pres) (m : Fin 2) (l : ℕ)
    (s : Fin 2) (t : ℝ) (x : R2) :
    (uMpres M X N P m).g l s t x = (uMpresLead X N P m).g l s t x +
      (uMpresSub M X N P m).g l s t x := by
  simp only [uMpres, uMpresLead, uMpresSub, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨h1, h2⟩ := uMpres_split_aux_packet M N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) m x
  rw [h1, h2]
  unfold requad
  split_ifs <;> ring

/-- `presGrad` splits into the gradient of the coefficients `presGradCoeff` and the derivative of
the phase `presGradPhase`. -/
private theorem presGrad_split (X : ℝ → R2 → ℝ) (N : ℝ) (i : Fin 2) (P : Analysis.Pres) (l : ℕ)
    (s : Fin 2) (t : ℝ) (x : R2) :
    (presGrad X N i P).g l s t x = (presGradCoeff i P).g l s t x +
      (presGradPhase X N i P).g l s t x := by
  by_cases h : s = 0
  · subst h; simp only [presGrad, presGradCoeff, presGradPhase, ite_true]; ring
  · simp only [presGrad, presGradCoeff, presGradPhase, h, ite_false]
    have hs : s = 1 := by omega
    subst hs; rfl

/-- `uMleadCoef · ∇X = 0`: the leading velocity is orthogonal to the phase gradient. Checked by
`cas`. -/
private theorem dot_uMlead_phase_aux_key (N : ℝ) (X : R2 → ℝ) (x : R2) :
    uMleadCoef N X 0 x * pd 0 X x + uMleadCoef N X 1 x * pd 1 X x = 0 := by cas

/-- `uMleadCoef` of `c X` is `c⁻¹` times that of `X`. -/
private theorem dot_uMlead_phase_aux_scale (N : ℝ) (X : R2 → ℝ) (c : ℝ) (m : Fin 2) (x : R2) :
    uMleadCoef N (fun y ↦ c * X y) m x = c⁻¹ * uMleadCoef N X m x := by
  have hg : gradSq (fun y ↦ c * X y) x = c ^ 2 * gradSq X x := by
    unfold gradSq; rw [pd_const_mul, pd_const_mul]; ring
  unfold uMleadCoef
  rw [hg, pd_const_mul, pd_const_mul]
  rcases eq_or_ne c 0 with hc | hc
  · subst hc; simp
  · have hcc : c * (c ^ 2)⁻¹ =
        c⁻¹ := by rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    split_ifs
    · rw [show -(c * pd 1 X x) / (N * (c ^ 2 * gradSq X x)) =
          (c * (c ^ 2)⁻¹) * (-(pd 1 X x) / (N * gradSq X x)) by ring, hcc]
    · rw [show c * pd 0 X x / (N * (c ^ 2 * gradSq X x)) =
          (c * (c ^ 2)⁻¹) * (pd 0 X x / (N * gradSq X x)) by ring, hcc]

/-- Scalar factors pull out of a product of presentations evaluated at a point. -/
private theorem dot_uMlead_phase_aux_mul (P' Q' : Analysis.Pres) (κ μ : ℝ)
    (A B : ℕ → Fin 2 → ℝ) (l : ℕ)
    (s : Fin 2) (t : ℝ) (x : R2)
    (hP : ∀ l₁ s₁, P'.g l₁ s₁ t x = κ * A l₁ s₁) (hQ : ∀ l₂ s₂, Q'.g l₂ s₂ t x = μ * B l₂ s₂) :
    (Analysis.Pres.mul P' Q').g l s t x =
      (κ * μ) * (Analysis.Pres.mul ⟨P'.L, fun l₁ s₁ _ _ ↦ A l₁ s₁⟩ ⟨Q'.L,
        fun l₂ s₂ _ _ ↦ B l₂ s₂⟩).g l
        s t x := by
  simp only [Analysis.Pres.mul, hP, hQ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
  split_ifs <;> ring

/-- The coefficients of `uMpresLead` at a point: `uMleadCoef` of `X t` times `l⁻¹` times the
requadded coefficients. -/
private theorem dot_uMlead_phase_aux_U (X : ℝ → R2 → ℝ) (N : ℝ) (P : Analysis.Pres)
    (m : Fin 2) (l₁ : ℕ)
    (s₁ : Fin 2) (t : ℝ) (x : R2) :
    (uMpresLead X N P m).g l₁ s₁ t x =
      uMleadCoef N (X t) m x * ((l₁ : ℝ)⁻¹ * ∑ q : Fin 2, requad q (P.g l₁ q t x) 0 s₁) := by
  simp only [uMpresLead, dot_uMlead_phase_aux_scale, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  unfold requad
  split_ifs <;> ring

/-- The coefficients of `presGradPhase` at a point: `∂_m X` times the slot exchanged coefficients
times `N l`. -/
private theorem dot_uMlead_phase_aux_V (X : ℝ → R2 → ℝ) (N : ℝ) (Q : Analysis.Pres)
    (m : Fin 2) (l₂ : ℕ)
    (s₂ : Fin 2) (t : ℝ) (x : R2) :
    (presGradPhase X N m Q).g l₂ s₂ t x =
      pd m (X t) x * (if s₂ = 0 then -(Q.g l₂ 1 t x * (N * l₂)) else Q.g l₂ 0 t x * (N * l₂)) := by
  simp only [presGradPhase]
  split_ifs <;> ring

/-- The leading velocity does not transport the phase: the dot product of `uMpresLead P` with
`presGradPhase Q` vanishes identically. -/
private theorem dot_uMlead_phase (X : ℝ → R2 → ℝ) (N : ℝ) (P Q : Analysis.Pres) (l : ℕ) (s : Fin 2)
    (t : ℝ) (x : R2) :
    (Analysis.Pres.dot (fun m ↦ uMpresLead X N P m) (fun m ↦ presGradPhase X N m Q)).g l
      s t x = 0 := by
  have hmul : ∀ m : Fin 2, (Analysis.Pres.mul (uMpresLead X N P m) (presGradPhase X N m Q)).g
      l s t x =
      (uMleadCoef N (X t) m x * pd m (X t) x) *
        (Analysis.Pres.mul ⟨P.L, fun l₁ s₁ _ _ ↦ (l₁ : ℝ)⁻¹ * ∑ q : Fin 2,
          requad q (P.g l₁ q t x) 0 s₁⟩
          ⟨Q.L, fun l₂ s₂ _ _ ↦ if s₂ =
            0 then -(Q.g l₂ 1 t x * (N * l₂)) else Q.g l₂ 0 t x * (N * l₂)⟩).g l s t x :=
    fun m ↦ dot_uMlead_phase_aux_mul _ _ _ _ _ _ l s t x (dot_uMlead_phase_aux_U X N P m · · t x)
      (dot_uMlead_phase_aux_V X N Q m · · t x)
  have hsum : (Analysis.Pres.mul (uMpresLead X N P 0) (presGradPhase X N 0 Q)).g l s t x +
      (Analysis.Pres.mul (uMpresLead X N P 1) (presGradPhase X N 1 Q)).g l s t x = 0 := by
    rw [hmul 0, hmul 1, ← add_mul, dot_uMlead_phase_aux_key, zero_mul]
  change (Analysis.Pres.mul (uMpresLead X N P 0) (presGradPhase X N 0 Q)).coef l s t x +
      (Analysis.Pres.mul (uMpresLead X N P 1) (presGradPhase X N 1 Q)).coef l s t x = 0
  have hL : ∀ m : Fin 2, (Analysis.Pres.mul (uMpresLead X N P m) (presGradPhase X N m Q)).L =
      P.L + Q.L := fun m ↦ rfl
  unfold Analysis.Pres.coef
  rw [hL 0, hL 1]
  by_cases hl : l ≤ P.L + Q.L
  · rw [ite_eq_left hl, ite_eq_left hl]; exact hsum
  · rw [ite_eq_right hl, ite_eq_right hl, add_zero]

/-- `uMleadCoef` written as `N` times the rotated gradient times `(N² |∇φ|²)⁻¹`. -/
private theorem nodeRows_uMleadCoef_aux_eq (N : ℝ) (φl : R2 → ℝ) (m : Fin 2) (x : R2) :
    uMleadCoef N φl m x = N *
      ((if m = 0 then -(pd 1 φl x) else pd 0 φl x) * (N ^ 2 * gradSq φl x)⁻¹) := by
  cas

/-- Node rows of `uMleadCoef`: from node rows of `∂ᵢφ` and of `(N² |∇φ|²)⁻¹`, the leading
coefficient has node rows `N 3c⁶ aφ ρr (2Λ) ^ m rowG c j R ^ j`. -/
theorem nodeRows_uMleadCoef {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) (φ : ℝ → R2 → ℝ) {N : ℝ}
    (hN : 0 ≤ N) (m : Fin 2)
    {jm mt : ℕ} {aφ ρr : ℝ → ℝ} (haφ : ∀ t, 0 ≤ aφ t) (hρr : ∀ t, 0 ≤ ρr t)
    {Λ₁ Λ₂ Λ R₁ R₂ R : ℝ} (hΛ1 : 0 ≤ Λ₁)
    (hΛ1' : Λ₁ ≤ Λ) (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ) (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R) (hR2 : 0 ≤ R₂)
    (hR2' : R₂ ≤ R)
    (hφ : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (φ t) x) jm mt (fun j m t ↦
      aφ t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hr : NodeTimeRows (Icc a b) (fun t x ↦ (N ^ 2 * gradSq (φ t) x)⁻¹) jm mt (fun j m t ↦
      ρr t * Λ₂ ^ m * (rowG c j * R₂ ^ j))) :
    NodeTimeRows (Icc a b) (fun t x ↦ uMleadCoef N (φ t) m x) jm mt
      (fun j m t ↦ (N * (3 * c ^ 6 * (aφ t * ρr t))) * (2 * Λ) ^ m * (rowG c j * R ^ j)) := by
  have hnum : NodeTimeRows (Icc a b) (fun t x ↦
      if m = 0 then -(pd 1 (φ t) x) else pd 0 (φ t) x) jm mt
      (fun j m t ↦ aφ t * Λ₁ ^ m * (rowG c j * R₁ ^ j)) := by
    by_cases hm : m = 0
    · simp only [hm, ite_true]; exact nodeRows_sum_aux_neg hab (hφ 1)
    · simp only [hm, ite_false]; exact hφ 0
  have h1 := nodeRows_shp_mul hab hc haφ hρr hΛ1 hΛ1' hΛ2 hΛ2' hR1 hR1' hR2 hR2' hnum hr
  have h2 := nodeRows_const_mul hab h1 N
  have hfun :
      (fun t x ↦
        N * ((if m = 0 then -(pd 1 (φ t) x) else pd 0 (φ t) x) * (N ^ 2 * gradSq (φ t) x)⁻¹)) =
      fun t x ↦ uMleadCoef N (φ t) m x := by
    funext t x; rw [nodeRows_uMleadCoef_aux_eq]
  rw [hfun] at h2
  refine nodeRows_mono h2 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
  rw [abs_of_nonneg hN]; ring

/-- The coefficients of `uMpresLead` are `P.g l s` times `uMleadCoef` of the harmonic. -/
theorem nodeRows_uMpresLead_aux_g (X : ℝ → R2 → ℝ) (N : ℝ) (P : Analysis.Pres) (m : Fin 2)
    (l : ℕ) (s : Fin 2) :
    (uMpresLead X N P m).g l s = fun t x ↦
      P.g l s t x * uMleadCoef N (fun y ↦ (l : ℝ) * X t y) m x := by
  funext t x
  simp only [uMpresLead, Fin.sum_univ_two, requad]
  by_cases hs : s = 0
  · subst hs; simp
  · have hs1 : s = 1 := by omega
    subst hs1; simp

/-- Node rows of `uMpresLead` from node rows of the coefficients and of `uMleadCoef`, by the Leibniz
rule at the node. -/
theorem nodeRows_uMpresLead {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) (X : ℝ → R2 → ℝ) (N : ℝ)
    (P : Analysis.Pres)
    (m : Fin 2) (l : ℕ) (s : Fin 2) {jm mt : ℕ} {aP ac : ℝ → ℝ} (haP : ∀ t, 0 ≤ aP t)
    (hac : ∀ t, 0 ≤ ac t)
    {Λ₁ Λ₂ Λ R₁ R₂ R : ℝ} (hΛ1 : 0 ≤ Λ₁) (hΛ1' : Λ₁ ≤ Λ) (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ)
    (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R)
    (hR2 : 0 ≤ R₂) (hR2' : R₂ ≤ R)
    (hP : NodeTimeRows (Icc a b) (P.g l s) jm mt (fun j m t ↦ aP t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hcm : NodeTimeRows (Icc a b) (fun t x ↦ uMleadCoef N (fun y ↦ (l : ℝ) * X t y) m x) jm mt
      (fun j m t ↦ ac t * Λ₂ ^ m * (rowG c j * R₂ ^ j))) :
    NodeTimeRows (Icc a b) ((uMpresLead X N P m).g l s) jm mt
      (fun j m t ↦ (3 * c ^ 6 * (aP t * ac t)) * (2 * Λ) ^ m * (rowG c j * R ^ j)) := by
  rw [nodeRows_uMpresLead_aux_g]
  exact nodeRows_shp_mul hab hc haP hac hΛ1 hΛ1' hΛ2 hΛ2' hR1 hR1' hR2 hR2' hP hcm

/-- The model velocity minus the frozen velocity, coefficient by coefficient: the coefficient times
`uMleadCoef - (lξ)^⊥/|lξ|²` plus the rest `uMpresSub`, and zero above the length. -/
theorem frozenDiff_envelope (M : ℕ) (X : ℝ → R2 → ℝ) (N : ℝ) (ξ : ℝ → R2) (P : Analysis.Pres)
    (m : Fin 2) (l : ℕ) (s : Fin 2)
    (t : ℝ) (x : R2) :
    (Analysis.Pres.add (uMpres M X N P m) (Analysis.Pres.neg (uFrPres ξ P m))).g l s t x =
      if l ≤ P.L then
        P.g l s t x * (uMleadCoef N (fun y ↦ (l : ℝ) * X t y) m x -
            perp ((l : ℝ) • ξ t) m / ‖(l : ℝ) • ξ t‖ ^ 2) +
          (uMpresSub M X N P m).g l s t x
      else 0 := by
  have hfr : (uFrPres ξ P m).g l s t x =
      P.g l s t x * (perp ((l : ℝ) • ξ t) m / ‖(l : ℝ) • ξ t‖ ^ 2) := by
    simp only [uFrPres, Fin.sum_univ_two, requad]
    by_cases hs : s = 0
    · subst hs; simp [mul_div_assoc]
    · have hs1 : s = 1 := by omega
      subst hs1; simp [mul_div_assoc]
  have hld : (uMpresLead X N P m).g l s t x =
      P.g l s t x * uMleadCoef N (fun y ↦ (l : ℝ) * X t y) m x := by
    rw [nodeRows_uMpresLead_aux_g]
  change (uMpres M X N P m).coef l s t x + (Analysis.Pres.neg (uFrPres ξ P m)).coef l s t x = _
  unfold Analysis.Pres.coef
  have hL1 : (uMpres M X N P m).L = P.L := rfl
  have hL2 : (Analysis.Pres.neg (uFrPres ξ P m)).L = P.L := rfl
  rw [hL1, hL2]
  by_cases hl : l ≤ P.L
  · rw [ite_eq_left hl, ite_eq_left hl, ite_eq_left hl]
    change (uMpres M X N P m).g l s t x + -((uFrPres ξ P m).g l s t x) = _
    rw [uMpres_split, hld, hfr]; ring
  · rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right hl, add_zero]

/-- Node rows of `parAK - parA 0`, the amplitudes beyond the leading one, from node rows of each
`parA k`. -/
private theorem nodeRows_parAK_sub {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {jm mt K : ℕ}
    {Λ R N : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 ≤ R)
    (hN : 0 ≤ N) {g φ : ℝ → R2 → ℝ} {ag aφ ρr : ℝ → ℝ} (hag : ∀ t, 0 ≤ ag t) (haφ : ∀ t, 0 ≤ aφ t)
    (hρr : ∀ t, 0 ≤ ρr t)
    (hk : ∀ k ≤ K,
      NodeTimeRows (Icc a b) (fun t x ↦ (parA N (φ t) (g t) k x).re) jm mt
        (fun j m t ↦ parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ k * Λ) ^ m * (rowG c j * R ^ j)) ∧
      NodeTimeRows (Icc a b) (fun t x ↦ (parA N (φ t) (g t) k x).im) jm mt
        (fun j m t ↦ parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ k * Λ) ^ m * (rowG c j * R ^ j))) :
    NodeTimeRows (Icc a b) (fun t x ↦ (parAK N (φ t) (g t) K x - parA N (φ t) (g t) 0 x).re) jm mt
      (fun j m t ↦ (∑ k ∈ Finset.range K, parANodeSize c N Λ ag aφ ρr (k + 1) t) * (2 * 4 ^ K * Λ) ^
        m * (rowG c j * R ^ j)) ∧
    NodeTimeRows (Icc a b) (fun t x ↦ (parAK N (φ t) (g t) K x - parA N (φ t) (g t) 0 x).im) jm mt
      (fun j m t ↦ (∑ k ∈ Finset.range K, parANodeSize c N Λ ag aφ ρr (k + 1) t) * (2 * 4 ^ K * Λ) ^
        m * (rowG c j * R ^ j)) := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hsz := nodeRows_parA_aux_size_nonneg c hN hΛ0 hag haφ hρr
  have hmem : ∀ k ∈ Finset.range K, k + 1 ≤ K := fun k hk ↦ Finset.mem_range.mp hk
  have hterm : ∀ k ∈ Finset.range K, ∀ j m t,
      parANodeSize c N Λ ag aφ ρr (k + 1) t * (2 * 4 ^ (k + 1) * Λ) ^ m * (rowG c j * R ^ j) ≤
        parANodeSize c N Λ ag aφ ρr (k + 1) t * (2 * 4 ^ K * Λ) ^ m * (rowG c j * R ^ j) := by
    intro k hk j m t
    have h4 : (2 * 4 ^ (k + 1) * Λ) ^ m ≤ (2 * 4 ^ K * Λ) ^ m :=
      pow_le_pow_left₀ (by positivity) (by gcongr; exacts [by norm_num, hmem k hk]) m
    have hrow : 0 ≤ rowG c j * R ^ j := by unfold rowG; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (hsz (k + 1) t)) hrow
  have hdiff : ∀ t x, parAK N (φ t) (g t) K x - parA N (φ t) (g t) 0 x = ∑ k ∈ Finset.range K,
      parA N (φ t) (g t) (k + 1) x := by
    intro t x; unfold parAK; rw [Finset.sum_range_succ']; ring
  constructor
  · have hs := nodeRows_sum hab (Finset.range K) (fun k hk' ↦ (hk (k + 1) (hmem k hk')).1)
    refine nodeRows_mono (nodeRows_sum_aux_congr hs fun t x ↦ ?_) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    · show (∑ k ∈ Finset.range K, (parA N (φ t) (g t) (k + 1) x).re) =
          (parAK N (φ t) (g t) K x - parA N (φ t) (g t) 0 x).re
      rw [hdiff, Complex.re_sum]
    · rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk' ↦ hterm k hk' j m t
  · have hs := nodeRows_sum hab (Finset.range K) (fun k hk' ↦ (hk (k + 1) (hmem k hk')).2)
    refine nodeRows_mono (nodeRows_sum_aux_congr hs fun t x ↦ ?_) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    · show (∑ k ∈ Finset.range K, (parA N (φ t) (g t) (k + 1) x).im) =
          (parAK N (φ t) (g t) K x - parA N (φ t) (g t) 0 x).im
      rw [hdiff, Complex.im_sum]
    · rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk' ↦ hterm k hk' j m t

/-- Node rows of the remainder envelope `uMenvCSub` from node rows of the real and imaginary parts
of `parAK`, of `parAK - parA 0` and of the phase derivatives. -/
private theorem nodeRows_uMenvCSub {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) (M : ℕ) {N : ℝ}
    (hN : 0 ≤ N) {φ g : ℝ → R2 → ℝ}
    {jm mt : ℕ} {aA aD aφ : ℝ → ℝ} (haA : ∀ t, 0 ≤ aA t) (haD : ∀ t, 0 ≤ aD t) (haφ : ∀ t, 0 ≤ aφ t)
    {Λ₁ Λ₂ Λ R₁ R₂ R : ℝ}
    (hΛ1 : 0 ≤ Λ₁) (hΛ1' : Λ₁ ≤ Λ) (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ) (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R)
    (hR2 : 0 ≤ R₂) (hR2' : R₂ ≤ R)
    {ρ : ℝ} (hρ : 0 < ρ) (hAs : ∀ t ∈ Icc a b,
      ContDiffOn ℝ ∞ (parAK N (φ t) (g t) M) (Metric.ball 0 ρ))
    (hAre : NodeTimeRows (Icc a b) (fun t x ↦ (parAK N (φ t) (g t) M x).re) jm (mt + 1)
      (fun j m t ↦ aA t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hAim : NodeTimeRows (Icc a b) (fun t x ↦ (parAK N (φ t) (g t) M x).im) jm (mt + 1)
      (fun j m t ↦ aA t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hDre : NodeTimeRows (Icc a b) (fun t x ↦
      (parAK N (φ t) (g t) M x - parA N (φ t) (g t) 0 x).re) jm mt
      (fun j m t ↦ aD t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hDim : NodeTimeRows (Icc a b) (fun t x ↦
      (parAK N (φ t) (g t) M x - parA N (φ t) (g t) 0 x).im) jm mt
      (fun j m t ↦ aD t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hφ : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (φ t) x) jm mt (fun j m t ↦
      aφ t * Λ₂ ^ m * (rowG c j * R₂ ^ j)))
    (i : Fin 2) :
    NodeTimeRows (Icc a b) (fun t x ↦ (uMenvCSub M N (φ t) (g t) i x).re) jm mt
      (fun j m t ↦ (aA t * Λ₁ + 3 * c ^ 6 * N * (aφ t * aD t)) * (2 * Λ) ^ m * (rowG c j * R ^ j)) ∧
    NodeTimeRows (Icc a b) (fun t x ↦ (uMenvCSub M N (φ t) (g t) i x).im) jm mt
      (fun j m t ↦ (aA t * Λ₁ + 3 * c ^ 6 * N * (aφ t * aD t)) * (2 * Λ) ^
        m * (rowG c j * R ^ j)) := by
  have h2Λ : Λ ≤ 2 * Λ := by linarith [hΛ1.trans hΛ1']
  have hpd : ∀ {h : ℝ → R2 → ℝ}, NodeTimeRows (Icc a b) h jm (mt + 1) (fun j m t ↦
      aA t * Λ₁ ^ m * (rowG c j * R₁ ^ j)) →
      NodeTimeRows (Icc a b) (fun t x ↦ pd i (h t) x) jm mt (fun j m t ↦
        (aA t * Λ₁) * (2 * Λ) ^ m * (rowG c j * R ^ j)) := by
    intro h hh
    have h1 : NodeTimeRows (Icc a b) (fun t x ↦ pd i (h t) x) jm mt (fun j m t ↦
        (aA t * Λ₁) * Λ₁ ^ m * (rowG c j * R₁ ^ j)) :=
      nodeRows_mono (nodeRows_pd hab hh i) le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)
    exact nodeRows_shp_regrade hc (fun t ↦ mul_nonneg (haA t) hΛ1) (fun t _ ↦ le_rfl) hΛ1
        (hΛ1'.trans h2Λ) hR1 hR1' h1
  have hpr : ∀ {h : ℝ → R2 → ℝ}, NodeTimeRows (Icc a b) h jm mt (fun j m t ↦
      aD t * Λ₁ ^ m * (rowG c j * R₁ ^ j)) →
      NodeTimeRows (Icc a b) (fun t x ↦ N * pd i (φ t) x * h t x) jm mt
        (fun j m t ↦ (3 * c ^ 6 * N * (aφ t * aD t)) * (2 * Λ) ^ m * (rowG c j * R ^ j)) := by
    intro h hh
    have h1 := nodeRows_shp_mul hab hc haφ haD hΛ2 hΛ2' hΛ1 hΛ1' hR2 hR2' hR1 hR1' (hφ i) hh
    have h2 := nodeRows_const_mul hab h1 N
    refine nodeRows_mono (nodeRows_sum_aux_congr h2 fun t x ↦ by ring) le_rfl le_rfl
        fun j _ m _ t _ ↦ le_of_eq ?_
    rw [abs_of_nonneg hN]; ring
  have hid : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ,
      (uMenvCSub M N (φ t) (g t) i x).re = pd i (fun y ↦ (parAK N (φ t) (g t) M y).re) x
        - N * pd i (φ t) x * (parAK N (φ t) (g t) M x - parA N (φ t) (g t) 0 x).im ∧
      (uMenvCSub M N (φ t) (g t) i x).im = pd i (fun y ↦ (parAK N (φ t) (g t) M y).im) x
        + N * pd i (φ t) x * (parAK N (φ t) (g t) M x - parA N (φ t) (g t) 0 x).re := by
    intro t ht x hx
    have hd : DifferentiableAt ℝ (parAK N (φ t) (g t) M) x :=
      ((hAs t ht).differentiableOn (by simp) x hx).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
    obtain ⟨hre, him⟩ := piece_smooth_auxReIm hd i
    unfold uMenvCSub
    constructor
    · rw [Complex.add_re, hre]
      simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
      ring
    · rw [Complex.add_im, him]
      simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
  constructor
  · have h := nodeRows_sum_aux_sub hab (hpd hAre) (hpr hDim)
    have h' : NodeTimeRows (Icc a b)
        (fun t x ↦ pd i (fun y ↦ (parAK N (φ t) (g t) M y).re) x
          - N * pd i (φ t) x * (parAK N (φ t) (g t) M x - parA N (φ t) (g t) 0 x).im) jm mt
        (fun j m t ↦ (aA t * Λ₁ + 3 * c ^ 6 * N * (aφ t * aD t)) * (2 * Λ) ^
          m * (rowG c j * R ^ j)) :=
      nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)
    exact nodeRows_congr h' hρ fun t ht x hx ↦ ((hid t ht x hx).1).symm
  · have h := nodeRows_add hab (hpd hAim) (hpr hDre)
    have h' : NodeTimeRows (Icc a b)
        (fun t x ↦ pd i (fun y ↦ (parAK N (φ t) (g t) M y).im) x
          + N * pd i (φ t) x * (parAK N (φ t) (g t) M x - parA N (φ t) (g t) 0 x).re) jm mt
        (fun j m t ↦ (aA t * Λ₁ + 3 * c ^ 6 * N * (aφ t * aD t)) * (2 * Λ) ^
          m * (rowG c j * R ^ j)) :=
      nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)
    exact nodeRows_congr h' hρ fun t ht x hx ↦ ((hid t ht x hx).2).symm

/-- Node rows of the remainder packet `uMpacketSub`, from those of `uMenvCSub`. -/
private theorem nodeRows_uMpacketSub {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) (M : ℕ) {N : ℝ}
    (hN : 0 ≤ N) {φ g : ℝ → R2 → ℝ}
    {jm mt : ℕ} {aA aD aφ : ℝ → ℝ} (haA : ∀ t, 0 ≤ aA t) (haD : ∀ t, 0 ≤ aD t) (haφ : ∀ t, 0 ≤ aφ t)
    {Λ₁ Λ₂ Λ R₁ R₂ R : ℝ} (hΛ1 : 0 ≤ Λ₁)
    (hΛ1' : Λ₁ ≤ Λ) (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ) (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R) (hR2 : 0 ≤ R₂)
    (hR2' : R₂ ≤ R)
    {ρ : ℝ} (hρ : 0 < ρ) (hAs : ∀ t ∈ Icc a b,
      ContDiffOn ℝ ∞ (parAK N (φ t) (g t) M) (Metric.ball 0 ρ))
    (hAre : NodeTimeRows (Icc a b) (fun t x ↦ (parAK N (φ t) (g t) M x).re) jm (mt + 1)
      (fun j m t ↦ aA t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hAim : NodeTimeRows (Icc a b) (fun t x ↦ (parAK N (φ t) (g t) M x).im) jm (mt + 1)
      (fun j m t ↦ aA t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hDre : NodeTimeRows (Icc a b) (fun t x ↦
      (parAK N (φ t) (g t) M x - parA N (φ t) (g t) 0 x).re) jm mt
      (fun j m t ↦ aD t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hDim : NodeTimeRows (Icc a b) (fun t x ↦
      (parAK N (φ t) (g t) M x - parA N (φ t) (g t) 0 x).im) jm mt
      (fun j m t ↦ aD t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hφ : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (φ t) x) jm mt (fun j m t ↦
      aφ t * Λ₂ ^ m * (rowG c j * R₂ ^ j)))
    (m : Fin 2) :
    NodeTimeRows (Icc a b) (fun t x ↦ (uMpacketSub M N (φ t) (g t) m x).1) jm mt
      (fun j m t ↦ (aA t * Λ₁ + 3 * c ^ 6 * N * (aφ t * aD t)) * (2 * Λ) ^ m * (rowG c j * R ^ j)) ∧
    NodeTimeRows (Icc a b) (fun t x ↦ (uMpacketSub M N (φ t) (g t) m x).2) jm mt
      (fun j m t ↦ (aA t * Λ₁ + 3 * c ^ 6 * N * (aφ t * aD t)) * (2 * Λ) ^
        m * (rowG c j * R ^ j)) := by
  have hW := fun i ↦ nodeRows_uMenvCSub hab hc M hN haA haD haφ hΛ1 hΛ1' hΛ2 hΛ2' hR1 hR1' hR2 hR2'
      hρ hAs hAre hAim hDre hDim hφ i
  by_cases hm : m = 0
  · constructor
    · have : (fun t x ↦ (uMpacketSub M N (φ t) (g t) m x).1) = fun t x ↦
          (uMenvCSub M N (φ t) (g t) 1 x).im := by
        funext t x; simp [uMpacketSub, hm]
      rw [this]; exact (hW 1).2
    · have : (fun t x ↦ (uMpacketSub M N (φ t) (g t) m x).2) = fun t x ↦
          -(uMenvCSub M N (φ t) (g t) 1 x).re := by
        funext t x; simp [uMpacketSub, hm]
      rw [this]; exact nodeRows_sum_aux_neg hab (hW 1).1
  · constructor
    · have : (fun t x ↦ (uMpacketSub M N (φ t) (g t) m x).1) = fun t x ↦
          -(uMenvCSub M N (φ t) (g t) 0 x).im := by
        funext t x; simp [uMpacketSub, hm]
      rw [this]; exact nodeRows_sum_aux_neg hab (hW 0).2
    · have : (fun t x ↦ (uMpacketSub M N (φ t) (g t) m x).2) = fun t x ↦
          (uMenvCSub M N (φ t) (g t) 0 x).re := by
        funext t x; simp [uMpacketSub, hm]
      rw [this]; exact (hW 0).1

/-- Node rows of the coefficients of `uMpresSub`, from those of the amplitudes and of the phase
derivatives. -/
private theorem nodeRows_uMpresSub {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) (M : ℕ)
    (X : ℝ → R2 → ℝ) {N : ℝ} (hN : 0 ≤ N)
    (P : Analysis.Pres) (m : Fin 2) (l : ℕ) (s : Fin 2) {jm mt : ℕ} {aA aD aφ : ℝ → ℝ}
    (haA : ∀ t, 0 ≤ aA t) (haD : ∀ t, 0 ≤ aD t) (haφ : ∀ t, 0 ≤ aφ t)
    {Λ₁ Λ₂ Λ R₁ R₂ R : ℝ} (hΛ1 : 0 ≤ Λ₁) (hΛ1' : Λ₁ ≤ Λ) (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ)
    (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R)
    (hR2 : 0 ≤ R₂) (hR2' : R₂ ≤ R) {ρ : ℝ} (hρ : 0 < ρ)
    (hAs : ∀ q : Fin 2, ∀ t ∈ Icc a b,
      ContDiffOn ℝ ∞ (parAK N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) M) (Metric.ball 0 ρ))
    (hAre : ∀ q : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦
      (parAK N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) M x).re) jm (mt + 1)
      (fun j m t ↦ aA t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hAim : ∀ q : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦
      (parAK N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) M x).im) jm (mt + 1)
      (fun j m t ↦ aA t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hDre : ∀ q : Fin 2, NodeTimeRows (Icc a b)
      (fun t x ↦ (parAK N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) M x -
        parA N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) 0 x).re) jm mt
      (fun j m t ↦ aD t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hDim : ∀ q : Fin 2, NodeTimeRows (Icc a b)
      (fun t x ↦ (parAK N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) M x -
        parA N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) 0 x).im) jm mt
      (fun j m t ↦ aD t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hφ : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (fun y ↦ (l : ℝ) * X t y) x) jm mt
      (fun j m t ↦ aφ t * Λ₂ ^ m * (rowG c j * R₂ ^ j))) :
    NodeTimeRows (Icc a b) ((uMpresSub M X N P m).g l s) jm mt
      (fun j m t ↦ (2 * (aA t * Λ₁ + 3 * c ^ 6 * N * (aφ t * aD t))) * (2 * Λ) ^
        m * (rowG c j * R ^ j)) := by
  have hq : ∀ q : Fin 2, NodeTimeRows (Icc a b)
      (fun t x ↦ requad q (uMpacketSub M N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) m x).1
        (uMpacketSub M N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) m x).2 s) jm mt
      (fun j m t ↦ (aA t * Λ₁ + 3 * c ^ 6 * N * (aφ t * aD t)) * (2 * Λ) ^
        m * (rowG c j * R ^ j)) := by
    intro q
    obtain ⟨h1, h2⟩ := nodeRows_uMpacketSub hab hc M hN (φ := fun t y ↦ (l : ℝ) * X t y)
        (g := P.g l q) haA haD haφ hΛ1 hΛ1'
      hΛ2 hΛ2' hR1 hR1' hR2 hR2' hρ (hAs q) (hAre q) (hAim q) (hDre q) (hDim q) hφ m
    exact nodeRows_requad hab q s h1 h2
  have hsum := nodeRows_sum_const hab (Finset.univ : Finset (Fin 2)) fun q _ ↦ hq q
  have hfun : (uMpresSub M X N P m).g l s = fun t x ↦ ∑ q : Fin 2,
      requad q (uMpacketSub M N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) m x).1
        (uMpacketSub M N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) m x).2 s := rfl
  rw [hfun]
  refine nodeRows_mono hsum le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]; ring

/-- At the node, `uMleadCoef` of harmonic `l` equals the frozen plane wave coefficient
`(l N ξ_N)^⊥/|l N ξ_N|²`, when `∇X(0) = ξ_N`. -/
theorem uMleadCoef_node (N : ℝ) {X : R2 → ℝ} {ξN : R2} (hpd : ∀ d : Fin 2, pd d X 0 = ξN d)
    (hG : gradSq X 0 = ‖ξN‖ ^ 2)
    (l : ℕ) (m : Fin 2) :
    uMleadCoef N (fun y ↦ (l : ℝ) * X y) m 0 = perp ((l : ℝ) • (N • ξN)) m / ‖(l : ℝ) •
      (N • ξN)‖ ^ 2 := by
  rw [dot_uMlead_phase_aux_scale, timeRows_uFrPres_aux_homog]
  congr 1
  have hperp : perp (N • ξN) m = N * (if m = 0 then -(ξN 1) else ξN 0) := by
    fin_cases m <;> simp [perp, e, smul_eq_mul]
  have hnum : (if m = 0 then -(pd 1 X 0) else pd 0 X 0) = (if m = 0 then -(ξN 1) else ξN 0) := by
    rw [hpd, hpd]
  unfold uMleadCoef
  rw [hnum, hG, hperp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rcases eq_or_ne N 0 with hN | hN
  · subst hN; simp
  · by_cases hξ : ‖ξN‖ = 0
    · rw [hξ]; simp
    · field_simp

/-- The partial derivatives of an odd differentiable function are even. -/
private theorem uMleadCoef_even_aux_pd {f : R2 → ℝ} (hodd : ∀ y, f (-y) = -f y)
    (hd : ∀ y, DifferentiableAt ℝ f y) (j : Fin 2) (y : R2) :
    pd j f (-y) = pd j f y := by
  have hg : HasFDerivAt (fun z ↦ f (-z))
      ((fderiv ℝ f (-y)).comp (-(ContinuousLinearMap.id ℝ R2))) y :=
    (hd (-y)).hasFDerivAt.comp y (hasFDerivAt_id y).neg
  have hf : HasFDerivAt f (-((fderiv ℝ f (-y)).comp (-(ContinuousLinearMap.id ℝ R2)))) y :=
    hg.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by simp [hodd z])
  change fderiv ℝ f (-y) (e j) = fderiv ℝ f y (e j)
  rw [hf.fderiv]
  simp

/-- For an odd phase, `uMleadCoef` is even in `x`. -/
theorem uMleadCoef_even (N : ℝ) {X : R2 → ℝ} (hodd : ∀ y, X (-y) = -X y)
    (hd : ∀ y, DifferentiableAt ℝ X y) (l : ℕ)
    (m : Fin 2) (y : R2) :
    uMleadCoef N (fun z ↦ (l : ℝ) * X z) m (-y) = uMleadCoef N (fun z ↦ (l : ℝ) * X z) m y := by
  rw [dot_uMlead_phase_aux_scale, dot_uMlead_phase_aux_scale]
  congr 1
  unfold uMleadCoef gradSq
  rw [uMleadCoef_even_aux_pd hodd hd 0, uMleadCoef_even_aux_pd hodd hd 1]

/-- `uMleadCoef` minus its value at the node has node rows that vanish in orders `m ≤ 1`: the
difference is zero at the node and even, so its first derivatives vanish there too. -/
theorem nodeRows_uMleadCoef_frozen {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) (X : ℝ → R2 → ℝ)
    (N : ℝ) (ξ : ℝ → R2) (l : ℕ) (m : Fin 2)
    {jm mt : ℕ} {ac : ℝ → ℝ} (hac : ∀ t, 0 ≤ ac t) {Pg R₁ : ℝ} (hPg : 0 ≤ Pg) (hR1 : 0 ≤ R₁)
    (hcm : NodeTimeRows (Icc a b) (fun t x ↦ uMleadCoef N (fun y ↦ (l : ℝ) * X t y) m x) jm mt
      (fun j m t ↦ ac t * Pg ^ m * (rowG c j * R₁ ^ j)))
    (hnode : ∀ t ∈ Icc a b, uMleadCoef N (fun y ↦ (l : ℝ) * X t y) m 0 =
      perp ((l : ℝ) • ξ t) m / ‖(l : ℝ) • ξ t‖ ^ 2)
    (heven : ∀ t ∈ Icc a b, ∀ y, uMleadCoef N (fun z ↦ (l : ℝ) * X t z) m (-y) =
      uMleadCoef N (fun z ↦ (l : ℝ) * X t z) m y) :
    NodeTimeRows (Icc a b)
      (fun t x ↦ uMleadCoef N (fun y ↦ (l : ℝ) * X t y) m x -
        perp ((l : ℝ) • ξ t) m / ‖(l : ℝ) • ξ t‖ ^ 2) jm mt
      (fun j m t ↦ if 2 ≤ m then (2 * ac t) * Pg ^ m * (rowG c j * R₁ ^ j) else 0) := by
  have h0 := nodeRows_nodeValue hab hcm mt
  have h1 := nodeRows_sum_aux_sub hab hcm h0
  have h2 : NodeTimeRows (Icc a b)
      (fun t x ↦ uMleadCoef N (fun y ↦ (l : ℝ) * X t y) m x -
        perp ((l : ℝ) • ξ t) m / ‖(l : ℝ) • ξ t‖ ^ 2) jm mt
      (fun j m t ↦ ac t * Pg ^ m * (rowG c j * R₁ ^ j) +
        (if m = 0 then ac t * Pg ^ 0 * (rowG c j * R₁ ^ j) else 0)) :=
    nodeRows_congr h1 one_pos fun t ht x _ ↦ by simp only; rw [hnode t ht]
  have h3 := nodeRows_vanish_parity h2 (ε := 1) fun t ht y ↦ by grind
  classical
  have h4 := nodeRows_vanish h3 (fun m ↦ m = 0) fun t ht w _ hw ↦ by
    have hw' : w = [] := List.length_eq_zero_iff.mp hw
    subst hw'
    simp [iteratedPartialDeriv_word, hnode t ht]
  refine nodeRows_mono h4 le_rfl le_rfl fun j _ m _ t _ ↦ ?_
  have hac' := hac t
  have hrow : 0 ≤ rowG c j * R₁ ^ j := by unfold rowG; positivity
  have hA0 : 0 ≤ ac t * Pg ^ m * (rowG c j * R₁ ^ j) := by positivity
  by_cases hm0 : m = 0
  · subst hm0; simp
  · by_cases hm1 : m = 1
    · subst hm1; norm_num
    · have hm2 : 2 ≤ m := by omega
      simp only [hm0, hm2, ite_true, ite_false, add_zero]
      split_ifs
      · positivity
      · linarith

/-- A product of presentations is additive in each factor, coefficient by coefficient at a point. -/
private theorem presMul_envelope_add (P P₁ P₂ Q Q₁ Q₂ : Analysis.Pres) (hP₁ : P₁.L = P.L)
    (hP₂ : P₂.L = P.L) (hQ₁ : Q₁.L = Q.L) (hQ₂ : Q₂.L = Q.L)
    (l : ℕ) (s : Fin 2) (t : ℝ) (x : R2) :
    ((∀ l' s', P.g l' s' t x = P₁.g l' s' t x + P₂.g l' s' t x) →
      (Analysis.Pres.mul P Q).g l s t x = (Analysis.Pres.mul P₁ Q).g l s t x +
        (Analysis.Pres.mul P₂ Q).g l s t x) ∧
    ((∀ l' s', Q.g l' s' t x = Q₁.g l' s' t x + Q₂.g l' s' t x) →
      (Analysis.Pres.mul P Q).g l s t x = (Analysis.Pres.mul P Q₁).g l s t x +
        (Analysis.Pres.mul P Q₂).g l s t x) := by
  constructor
  · intro hg
    simp only [Analysis.Pres.mul, hP₁, hP₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rw [hg l₁ 0, hg l₁ 1]
    split_ifs <;> ring
  · intro hg
    simp only [Analysis.Pres.mul, hQ₁, hQ₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rw [hg l₂ 0, hg l₂ 1]
    split_ifs <;> ring

/-- The dot product of a velocity pair `V = uMpresLead + Vs` with the pressure gradient of `Q`
splits into the leading coefficient term and the `Vs` term. -/
theorem quadDot_split_of (X : ℝ → R2 → ℝ) (N : ℝ) (P Q : Analysis.Pres)
    (V Vs : Fin 2 → Analysis.Pres)
    (hVL : ∀ m, (V m).L = P.L) (hVsL : ∀ m, (Vs m).L = P.L)
    (hsplit : ∀ m l' s' t x, (V m).g l' s' t x =
      (uMpresLead X N P m).g l' s' t x + (Vs m).g l' s' t x)
    (l : ℕ) (s : Fin 2) (t : ℝ) (x : R2) :
    (Analysis.Pres.dot V (fun m ↦ presGrad X N m Q)).g l s t x =
      (Analysis.Pres.dot (fun m ↦ uMpresLead X N P m) (fun m ↦ presGradCoeff m Q)).g l s t x +
        (Analysis.Pres.dot Vs (fun m ↦ presGrad X N m Q)).g l s t x := by
  have hm : ∀ m : Fin 2, (Analysis.Pres.mul (V m) (presGrad X N m Q)).g l s t x =
      (Analysis.Pres.mul (uMpresLead X N P m) (presGradCoeff m Q)).g l s t x +
        (Analysis.Pres.mul (uMpresLead X N P m) (presGradPhase X N m Q)).g l s t x +
        (Analysis.Pres.mul (Vs m) (presGrad X N m Q)).g l s t x := by
    intro m
    have h1 := (presMul_envelope_add (V m) (uMpresLead X N P m) (Vs m) (presGrad X N m Q)
      (presGrad X N m Q) (presGrad X N m Q) (by rw [hVL]; rfl) (by rw [hVsL, hVL])
        rfl rfl l s t x).1
      fun l' s' ↦ hsplit m l' s' t x
    have h2 := (presMul_envelope_add (uMpresLead X N P m) (uMpresLead X N P m) (uMpresLead X N P m)
      (presGrad X N m Q) (presGradCoeff m Q) (presGradPhase X N m Q) rfl rfl rfl rfl l s t x).2
      fun l' s' ↦ presGrad_split X N m Q l' s' t x
    rw [h1, h2]
  have hz := dot_uMlead_phase X N P Q l s t x
  simp only [Analysis.Pres.dot, Analysis.Pres.add, Analysis.Pres.coef] at hz ⊢
  have hL : ∀ (U W : Analysis.Pres), (Analysis.Pres.mul U W).L = U.L + W.L := fun U W ↦ rfl
  simp only [hL] at hz ⊢
  have e3 : (uMpresLead X N P 0).L = P.L := rfl
  have e4 : (uMpresLead X N P 1).L = P.L := rfl
  have f1 : ∀ m, (presGrad X N m Q).L = Q.L := fun m ↦ rfl
  have f2 : ∀ m, (presGradCoeff m Q).L = Q.L := fun m ↦ rfl
  have f3 : ∀ m, (presGradPhase X N m Q).L = Q.L := fun m ↦ rfl
  simp only [hVL, hVsL, e3, e4, f1, f2, f3] at hz ⊢
  by_cases hl : l ≤ P.L + Q.L
  · simp only [hl, ite_true] at hz ⊢
    rw [hm 0, hm 1]
    linarith
  · simp only [hl, ite_false, add_zero]

/-- Node rows of the real and imaginary parts of `parAK` and of `parAK - parA 0`, from node rows of
the envelope and of the phase derivatives. -/
theorem nodeRows_parAK_of_rows {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {jm mt K : ℕ}
    {Λ R N : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 ≤ R)
    (hN : 0 ≤ N) {g φ : ℝ → R2 → ℝ} {ag aφ ρr : ℝ → ℝ} (hag : ∀ t, 0 ≤ ag t) (haφ : ∀ t, 0 ≤ aφ t)
    (hρr : ∀ t, 0 ≤ ρr t)
    {ρ : ℝ} (hρ : 0 < ρ) (hφs : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (φ t) (Metric.ball 0 ρ))
    (hgs : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (g t) (Metric.ball 0 ρ))
    (hne : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ, N ^ 2 * gradSq (φ t) x ≠ 0)
    (hg : NodeTimeRows (Icc a b) g jm (mt + 1 + 2 * K) (fun j m t ↦
      ag t * Λ ^ m * (rowG c j * R ^ j)))
    (hφ0 : NodeTimeRows (Icc a b) (fun t x ↦ pd 0 (φ t) x) jm (mt + 1 + 2 * K) (fun j m t ↦
      aφ t * Λ ^ m * (rowG c j * R ^ j)))
    (hφ1 : NodeTimeRows (Icc a b) (fun t x ↦ pd 1 (φ t) x) jm (mt + 1 + 2 * K) (fun j m t ↦
      aφ t * Λ ^ m * (rowG c j * R ^ j)))
    (hr : NodeTimeRows (Icc a b) (fun t x ↦ (N ^ 2 * gradSq (φ t) x)⁻¹) jm (mt + 1 + 2 * K)
      (fun j m t ↦ ρr t * Λ ^ m * (rowG c j * R ^ j))) :
    (∀ k ≤ K,
      NodeTimeRows (Icc a b) (fun t x ↦ (parA N (φ t) (g t) k x).re) jm (mt + 1)
        (fun j m t ↦ parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ K * Λ) ^ m * (rowG c j * R ^ j)) ∧
      NodeTimeRows (Icc a b) (fun t x ↦ (parA N (φ t) (g t) k x).im) jm (mt + 1)
        (fun j m t ↦ parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ K * Λ) ^ m * (rowG c j * R ^ j))) ∧
    (NodeTimeRows (Icc a b) (fun t x ↦ (parAK N (φ t) (g t) K x).re) jm (mt + 1)
        (fun j m t ↦ (∑ k ∈ Finset.range (K + 1), parANodeSize c N Λ ag aφ ρr k t) *
          (2 * 4 ^ K * Λ) ^ m * (rowG c j * R ^ j)) ∧
      NodeTimeRows (Icc a b) (fun t x ↦ (parAK N (φ t) (g t) K x).im) jm (mt + 1)
        (fun j m t ↦ (∑ k ∈ Finset.range (K + 1), parANodeSize c N Λ ag aφ ρr k t) *
          (2 * 4 ^ K * Λ) ^ m * (rowG c j * R ^ j))) ∧
    (NodeTimeRows (Icc a b) (fun t x ↦
      (parAK N (φ t) (g t) K x - parA N (φ t) (g t) 0 x).re) jm (mt + 1)
        (fun j m t ↦ (∑ k ∈ Finset.range K, parANodeSize c N Λ ag aφ ρr (k + 1) t) *
          (2 * 4 ^ K * Λ) ^ m * (rowG c j * R ^ j)) ∧
      NodeTimeRows (Icc a b) (fun t x ↦
        (parAK N (φ t) (g t) K x - parA N (φ t) (g t) 0 x).im) jm (mt + 1)
        (fun j m t ↦ (∑ k ∈ Finset.range K, parANodeSize c N Λ ag aφ ρr (k + 1) t) *
          (2 * 4 ^ K * Λ) ^ m * (rowG c j * R ^ j))) ∧
    (∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (parAK N (φ t) (g t) K) (Metric.ball 0 ρ)) := by
  have hc0 : 0 ≤ c := by linarith
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hsz := nodeRows_parA_aux_size_nonneg c hN hΛ0 hag haφ hρr
  have hord : mt + 1 + 2 * K = (mt + 1) + 2 * K := by ring
  rw [hord] at hg hφ0 hφ1 hr
  have hpar := nodeRows_parA hab hc hΛ hR hN hag haφ hρr hρ hφs hgs hne K (mt + 1) hg hφ0 hφ1 hr
  have hk : ∀ k ≤ K,
      NodeTimeRows (Icc a b) (fun t x ↦ (parA N (φ t) (g t) k x).re) jm (mt + 1)
        (fun j m t ↦ parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ K * Λ) ^ m * (rowG c j * R ^ j)) ∧
      NodeTimeRows (Icc a b) (fun t x ↦ (parA N (φ t) (g t) k x).im) jm (mt + 1)
        (fun j m t ↦ parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ K * Λ) ^
          m * (rowG c j * R ^ j)) := by
    intro k hkK
    obtain ⟨h1, h2⟩ := hpar k hkK
    have hle : ∀ j (m : ℕ) t, parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ k * Λ) ^ m *
        (rowG c j * R ^ j) ≤
        parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ K * Λ) ^ m * (rowG c j * R ^ j) := by
      intro j m t
      have h4 : (2 * 4 ^ k * Λ) ^ m ≤ (2 * 4 ^ K * Λ) ^ m :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hkK) (by norm_num)) hΛ0) m
      have hrow : 0 ≤ rowG c j * R ^ j := by unfold rowG; positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (hsz k t)) hrow
    exact ⟨nodeRows_mono h1 le_rfl (by omega) fun j _ m _ t _ ↦ hle j m t,
      nodeRows_mono h2 le_rfl (by omega) fun j _ m _ t _ ↦ hle j m t⟩
  have hk' : ∀ k ≤ K,
      NodeTimeRows (Icc a b) (fun t x ↦ (parA N (φ t) (g t) k x).re) jm (mt + 1)
        (fun j m t ↦ parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ k * Λ) ^ m * (rowG c j * R ^ j)) ∧
      NodeTimeRows (Icc a b) (fun t x ↦ (parA N (φ t) (g t) k x).im) jm (mt + 1)
        (fun j m t ↦ parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ k * Λ) ^
          m * (rowG c j * R ^ j)) := by
    intro k hkK
    obtain ⟨h1, h2⟩ := hpar k hkK
    exact ⟨nodeRows_mono h1 le_rfl (by omega) fun _ _ _ _ _ _ ↦
        le_rfl, nodeRows_mono h2 le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl⟩
  refine ⟨hk, nodeRows_parAK hab hc hΛ hR hN hag haφ hρr hk',
      nodeRows_parAK_sub hab hc hΛ hR hN hag haφ hρr hk', ?_⟩
  intro t ht
  have hks := parA_node_recursion_aux_smooth Metric.isOpen_ball N (hφs t ht) (hgs t ht) (hne t ht)
  unfold parAK
  exact ContDiffOn.sum fun k _ ↦ hks k

/-- Node rows of `uMleadCoef`, of `uMpresLead` and of `uMpresSub` for harmonic `l`, from node rows
of the coefficients and of the phase, when `N² |∇(l X)|²` does not vanish near the node. -/
theorem nodeRows_uMparts_of_rows {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) (M : ℕ)
    (X : ℝ → R2 → ℝ) {N : ℝ} (hN : 0 ≤ N)
    (P : Analysis.Pres) (l : ℕ) {jm mt : ℕ} {Λ R : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 ≤ R) {aP aφ ρr : ℝ → ℝ}
    (haP : ∀ t, 0 ≤ aP t)
    (haφ : ∀ t, 0 ≤ aφ t) (hρr : ∀ t, 0 ≤ ρr t) {ρ : ℝ} (hρ : 0 < ρ)
    (hXs : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (fun y ↦ (l : ℝ) * X t y) (Metric.ball 0 ρ))
    (hPs : ∀ q : Fin 2, ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (P.g l q t) (Metric.ball 0 ρ))
    (hne : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ,
      N ^ 2 * gradSq (fun y ↦ (l : ℝ) * X t y) x ≠ 0)
    (hP : ∀ q : Fin 2, NodeTimeRows (Icc a b) (P.g l q) jm (mt + 1 + 2 * M) (fun j m t ↦
      aP t * Λ ^ m * (rowG c j * R ^ j)))
    (hφ : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (fun y ↦ (l : ℝ) * X t y) x) jm
      (mt + 1 + 2 * M)
      (fun j m t ↦ aφ t * Λ ^ m * (rowG c j * R ^ j)))
    (hr : NodeTimeRows (Icc a b) (fun t x ↦ (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * X t y) x)⁻¹) jm
      (mt + 1 + 2 * M)
      (fun j m t ↦ ρr t * Λ ^ m * (rowG c j * R ^ j))) (m : Fin 2) (s : Fin 2) :
    NodeTimeRows (Icc a b) (fun t x ↦ uMleadCoef N (fun y ↦ (l : ℝ) * X t y) m x) jm mt
        (fun j m t ↦ (N * (3 * c ^ 6 * (aφ t * ρr t))) * (2 * Λ) ^ m * (rowG c j * R ^ j)) ∧
    NodeTimeRows (Icc a b) ((uMpresLead X N P m).g l s) jm mt
        (fun j m t ↦ (3 * c ^ 6 * (aP t * (N * (3 * c ^ 6 * (aφ t * ρr t))))) * (4 * Λ) ^
          m * (rowG c j * R ^ j)) ∧
    NodeTimeRows (Icc a b) ((uMpresSub M X N P m).g l s) jm mt
        (fun j m t ↦
          (2 * ((∑ k ∈ Finset.range (M + 1), parANodeSize c N Λ aP aφ ρr k t) * (2 * 4 ^ M * Λ) +
          3 * c ^ 6 * N * (aφ t * ∑ k ∈ Finset.range M, parANodeSize c N Λ aP aφ ρr (k + 1) t))) *
          (4 * 4 ^ M * Λ) ^ m * (rowG c j * R ^ j)) ∧
    NodeTimeRows (Icc a b) ((uMpres M X N P m).g l s) jm mt
        (fun j m t ↦ (3 * c ^ 6 * (aP t * (N * (3 * c ^ 6 * (aφ t * ρr t)))) +
          2 * ((∑ k ∈ Finset.range (M + 1), parANodeSize c N Λ aP aφ ρr k t) * (2 * 4 ^ M * Λ) +
            3 * c ^ 6 * N * (aφ t * ∑ k ∈ Finset.range M, parANodeSize c N Λ aP aφ ρr (k + 1) t))) *
          (4 * 4 ^ M * Λ) ^ m * (rowG c j * R ^ j)) := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hsz := nodeRows_parA_aux_size_nonneg c hN hΛ0 haP haφ hρr
  have h4M : (1 : ℝ) ≤ 4 ^ M := one_le_pow₀ (by norm_num)
  have hΛ1 : Λ ≤ 2 * 4 ^ M * Λ := by nlinarith
  have hΛ4 : 4 * Λ ≤ 4 * 4 ^ M * Λ := by nlinarith
  have hP' : ∀ q : Fin 2, NodeTimeRows (Icc a b) (P.g l q) jm mt (fun j m t ↦
      aP t * Λ ^ m * (rowG c j * R ^ j)) :=
    fun q ↦ nodeRows_mono (hP q) le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl
  have hφ' : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (fun y ↦ (l : ℝ) * X t y) x) jm mt
      (fun j m t ↦ aφ t * Λ ^ m * (rowG c j * R ^ j)) :=
    fun i ↦ nodeRows_mono (hφ i) le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl
  have hr' : NodeTimeRows (Icc a b) (fun t x ↦ (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * X t y) x)⁻¹) jm mt
      (fun j m t ↦ ρr t * Λ ^ m * (rowG c j * R ^ j)) :=
    nodeRows_mono hr le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl
  have hcm := nodeRows_uMleadCoef hab hc (fun t ↦ fun y ↦ (l : ℝ) * X t y) hN m (fun t ↦ haφ t) hρr
      hΛ0 le_rfl hΛ0 le_rfl hR le_rfl
    hR le_rfl hφ' hr'
  have hac : ∀ t, 0 ≤ N * (3 * c ^ 6 * (aφ t * ρr t)) := fun t ↦ by
    have := haφ t; have := hρr t; positivity
  have hlead := nodeRows_uMpresLead hab hc X N P m l s haP hac hΛ0 (by linarith) (by positivity)
      le_rfl hR le_rfl hR le_rfl (hP' s) hcm
  have hchain := fun q : Fin 2 ↦
      nodeRows_parAK_of_rows hab hc hΛ hR hN haP haφ hρr hρ hXs (hPs q) hne (hP q) (hφ 0) (hφ 1) hr
  have hSA : ∀ t, 0 ≤ ∑ k ∈ Finset.range (M + 1), parANodeSize c N Λ aP aφ ρr k t :=
    fun t ↦ Finset.sum_nonneg fun k _ ↦ hsz k t
  have hSD : ∀ t, 0 ≤ ∑ k ∈ Finset.range M, parANodeSize c N Λ aP aφ ρr (k + 1) t :=
    fun t ↦ Finset.sum_nonneg fun k _ ↦ hsz (k + 1) t
  have hsub := nodeRows_uMpresSub hab hc M X hN P m l s (aA := fun t ↦ ∑ k ∈ Finset.range (M + 1),
      parANodeSize c N Λ aP aφ ρr k t)
    (aD := fun t ↦ ∑ k ∈ Finset.range M, parANodeSize c N Λ aP aφ ρr (k + 1) t) hSA hSD haφ
      (Λ₁ := 2 * 4 ^ M * Λ)
    (Λ := 2 * 4 ^ M * Λ) (by positivity) le_rfl hΛ0 hΛ1 hR le_rfl hR le_rfl hρ
      (fun q ↦ (hchain q).2.2.2) (fun q ↦ (hchain q).2.1.1)
    (fun q ↦ (hchain q).2.1.2) (fun q ↦
      nodeRows_mono (hchain q).2.2.1.1 le_rfl (Nat.le_succ _) fun _ _ _ _ _ _ ↦ le_rfl)
    (fun q ↦ nodeRows_mono (hchain q).2.2.1.2 le_rfl (Nat.le_succ _) fun _ _ _ _ _ _ ↦ le_rfl) hφ'
  have hsub' : NodeTimeRows (Icc a b) ((uMpresSub M X N P m).g l s) jm mt
      (fun j m t ↦
        (2 * ((∑ k ∈ Finset.range (M + 1), parANodeSize c N Λ aP aφ ρr k t) * (2 * 4 ^ M * Λ) +
        3 * c ^ 6 * N * (aφ t * ∑ k ∈ Finset.range M, parANodeSize c N Λ aP aφ ρr (k + 1) t))) *
        (4 * 4 ^ M * Λ) ^ m * (rowG c j * R ^ j)) :=
    nodeRows_mono hsub le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)
  have hlead' : NodeTimeRows (Icc a b) ((uMpresLead X N P m).g l s) jm mt
      (fun j m t ↦ (3 * c ^ 6 * (aP t * (N * (3 * c ^ 6 * (aφ t * ρr t))))) * (4 * Λ) ^
        m * (rowG c j * R ^ j)) :=
    nodeRows_mono hlead le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)
  refine ⟨hcm, hlead', hsub', ?_⟩
  have hlead'' : NodeTimeRows (Icc a b) ((uMpresLead X N P m).g l s) jm mt
      (fun j m t ↦ (3 * c ^ 6 * (aP t * (N * (3 * c ^ 6 * (aφ t * ρr t))))) * (4 * 4 ^ M * Λ) ^
        m * (rowG c j * R ^ j)) :=
    nodeRows_shp_regrade hc (fun t ↦ by have := haP t; have := hac t; positivity) (fun t _ ↦ le_rfl)
      (by positivity) hΛ4 hR le_rfl hlead'
  have hsum := nodeRows_add hab hlead'' hsub'
  have hfun : (fun t x ↦ (uMpresLead X N P m).g l s t x + (uMpresSub M X N P m).g l s t x) =
      (uMpres M X N P m).g l s := by
    funext t x; rw [uMpres_split]
  rw [hfun] at hsum
  exact nodeRows_mono hsum le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)

end Layer
end BoussinesqBlowup
