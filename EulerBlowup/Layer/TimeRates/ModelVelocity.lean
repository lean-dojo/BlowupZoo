/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Layer.TimeRates.ModelVelocity.Split

/-!
# Node rows of the model velocity

The radius `r` has node time rows at a moving node, and the node row constants of the model
velocity collect into `Bc ^ (6 M + 6) aP N⁻¹ (ΛP N⁻¹)`. Together these give the node rows of the
model velocity of the recipe after `t₁`: the model velocity minus its leading part, the
beyond-frozen part and the frozen part (`nodeRows_vM_recipe_ring`). The time rows of the phase
factors and the real packets are in `EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows`, and
the split of the model velocity is in `EulerBlowup.Layer.TimeRates.ModelVelocity.Split`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer
variable {g : RingGeom}

/-- Node time rows of the radius `r` at a moving node with `r(0) ≤ Rup`. -/
private theorem nodeRows_vM_recipe_ring_aux_rad_rows {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c)
    (rg : RingGeom)
    {xc : ℝ → R2} {jm mt : ℕ} {aw Λ R Rup : ℝ} (haw : 0 ≤ aw) (hΛ : 1 ≤ Λ) (hR : 0 ≤ R)
    (hRup : 0 < Rup)
    (hw : Layer.NodeTimeRows (Icc a b) (fun t x ↦ (rg.radN (xc t) x)⁻¹) jm mt
      (fun j m _ ↦ aw * Λ ^ m * (Layer.rowG c j * R ^ j)))
    {ρ : ℝ} (hρ : 0 < ρ) (hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (rg.radN (xc z.1) z.2)⁻¹)
      (Icc a b ×ˢ Metric.ball 0 ρ))
    (hpos : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ, 0 < rg.radN (xc t) x)
    (hup : ∀ t ∈ Icc a b, rg.radN (xc t) 0 ≤ Rup) :
    Layer.NodeTimeRows (Icc a b) (fun t x ↦ rg.radN (xc t) x) jm mt
      (fun j m _ ↦ Rup * (36 * c ^ 12 * (max 1 (Rup * aw)) * 4 ^ mt * Λ) ^ m *
        (Layer.rowG c j * (3 * c ^ 6 * (max 1 (Rup * aw)) * R) ^ j)) := by
  have hκ : 1 ≤ max 1 (Rup * aw) := le_max_left _ _
  have h := Layer.nodeRows_inv_shp hab hc (d := fun _ ↦ aw) (δ := fun _ ↦ Rup⁻¹) hΛ hR hκ hw hρ hsm
    (fun t ht x hx ↦ (inv_pos.2 (hpos t ht x hx)).ne')
    (fun t ht ↦ ⟨inv_pos.2 hRup, by
      rw [abs_of_pos (inv_pos.2 (hpos t ht 0 (Metric.mem_ball_self hρ)))]
      exact inv_anti₀ (hpos t ht 0 (Metric.mem_ball_self hρ)) (hup t ht)⟩)
    (fun t _ ↦ by
      rw [← div_eq_mul_inv, le_div_iff₀ hRup, mul_comm]; exact le_max_right _ _)
    (fun _ ↦ haw) (fun _ ↦ (inv_pos.2 hRup).le)
  refine Layer.nodeRows_congr (Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_) hρ
      fun t _ x _ ↦ ?_
  · rw [inv_inv]
  · rw [inv_inv]

/-- Larger constants, rates and bases and lower orders keep node time rows. -/
private theorem nodeRows_vM_recipe_ring_aux_rebase {a b : ℝ} {f : ℝ → R2 → ℝ} {jm mt jm' mt' : ℕ}
    {af af' : ℝ → ℝ}
    {c₁ c₂ Λ₁ Λ R₁ R : ℝ} (hc1 : 1 ≤ c₁) (hc12 : c₁ ≤ c₂) (haf : ∀ t, 0 ≤ af t)
    (haf' : ∀ t ∈ Icc a b, af t ≤ af' t)
    (hΛ1 : 0 ≤ Λ₁) (hΛ1' : Λ₁ ≤ Λ) (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R) (hjm : jm' ≤ jm) (hmt : mt' ≤ mt)
    (hf : Layer.NodeTimeRows (Icc a b) f jm mt (fun j m t ↦
      af t * Λ₁ ^ m * (Layer.rowG c₁ j * R₁ ^ j))) :
    Layer.NodeTimeRows (Icc a b) f jm' mt' (fun j m t ↦
      af' t * Λ ^ m * (Layer.rowG c₂ j * R ^ j)) := by
  have hc20 : (0 : ℝ) ≤ c₂ := by linarith
  refine Layer.nodeRows_mono hf hjm hmt fun j _ m _ t ht ↦ ?_
  have h1 : Λ₁ ^ m ≤ Λ ^ m := pow_le_pow_left₀ hΛ1 hΛ1' m
  have h2 : Layer.rowG c₁ j * R₁ ^ j ≤ Layer.rowG c₂ j * R ^ j :=
    mul_le_mul (Layer.timeRows_solOp_aux_rowG_mono hc1 hc12 j) (pow_le_pow_left₀ hR1 hR1' j)
      (by positivity)
      (by unfold Layer.rowG; positivity)
  have h0 : 0 ≤ Layer.rowG c₁ j * R₁ ^ j := by unfold Layer.rowG; positivity
  exact mul_le_mul (mul_le_mul (haf' t ht) h1 (pow_nonneg hΛ1 m) ((haf t).trans (haf' t ht))) h2 h0
    (mul_nonneg ((haf t).trans (haf' t ht)) (pow_nonneg (hΛ1.trans hΛ1') m))

/-- In mode zero all the model velocity presentations vanish. -/
private theorem nodeRows_vM_recipe_ring_aux_band0 (rg : RingGeom) (xc : ℝ → R2) (M : ℕ)
    (X : ℝ → R2 → ℝ) (N : ℝ)
    (ξ : ℝ → R2) (P : Analysis.Pres) (d s : Fin 2) (t : ℝ) (x : R2) :
    (vMpres rg xc M X N P d).g 0 s t x = 0 ∧ (wMpres rg xc M X N ξ P d).g 0 s t x = 0 ∧
      (Layer.uFrPres ξ P d).g 0 s t x = 0 ∧ (Layer.uMpresLead X N P d).g 0 s t x = 0 ∧
      (vMpresSub rg xc M X N P d).g 0 s t x = 0 := by
  have hφ : Layer.phiL 0 (X t) = fun _ ↦ (0 : ℝ) := by funext y; simp [Layer.phiL]
  have hgs0 : ∀ y, Layer.gradSq (fun _ : R2 ↦ (0 : ℝ)) y = 0 := by
    intro y; unfold Layer.gradSq pd; simp
  have hA0 : ∀ (g' : R2 → ℝ) (k' : ℕ) (y : R2),
      aRing rg (xc t) N (fun _ : R2 ↦ (0 : ℝ)) g' k' y = 0 := by
    intro g' k'
    induction k' with
    | zero => intro y; simp only [aRing]; rw [hgs0]; simp
    | succ k' _ => intro y; simp only [aRing]; rw [hgs0]; simp
  have hAK0 : ∀ g' : R2 → ℝ, ARing rg (xc t) N (fun _ : R2 ↦ (0 : ℝ)) g' M = fun _ ↦ 0 := by
    intro g'; funext y; unfold ARing; exact Finset.sum_eq_zero fun k' _ ↦ hA0 g' k' y
  have hpG0v : perpGrad (fun _ : R2 ↦ (0 : ℝ)) x = 0 := by unfold perpGrad pd; simp
  have hpG0 : ∀ e : Fin 2, perpGrad (fun _ : R2 ↦ (0 : ℝ)) x e = 0 := fun e ↦ by cas
  have hvS : ∀ g' : R2 → ℝ, vSRing rg (xc t) N 0 (X t) g' M x d = 0 := by
    intro g'
    rw [(nodeRows_vM_recipe_ring_aux_vSC_apply rg (xc t) N 0 (X t) g' M x d).1, hφ, hAK0]
    simp only [Complex.zero_im, hpG0, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  have hvC : ∀ g' : R2 → ℝ, vCRing rg (xc t) N 0 (X t) g' M x d = 0 := by
    intro g'
    rw [(nodeRows_vM_recipe_ring_aux_vSC_apply rg (xc t) N 0 (X t) g' M x d).2, hφ, hAK0]
    simp only [Complex.zero_re, hpG0, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
  have hreq : ∀ q : Fin 2, Layer.requad q 0 0 s = 0 := fun q ↦ by
    unfold Layer.requad; split_ifs <;> simp
  have hv : (vMpres rg xc M X N P d).g 0 s t x = 0 := by
    change (∑ q : Fin 2, Layer.requad q (vSRing rg (xc t) N 0 (X t) (P.g 0 q t) M x d)
      (vCRing rg (xc t) N 0 (X t) (P.g 0 q t) M x d) s) = 0
    exact Finset.sum_eq_zero fun q _ ↦ by rw [hvS, hvC, hreq]
  have hfr : (Layer.uFrPres ξ P d).g 0 s t x = 0 := by
    rw [Layer.timeRows_uFrPres_aux_env]
    simp [Layer.perp]
  have hld : (Layer.uMpresLead X N P d).g 0 s t x = 0 := by
    rw [Layer.nodeRows_uMpresLead_aux_g]
    change P.g 0 s t x * Layer.uMleadCoef N (fun y ↦ ((0 : ℕ) : ℝ) * X t y) d x = 0
    have h0 : (fun y ↦ ((0 : ℕ) : ℝ) * X t y) = fun _ : R2 ↦ (0 : ℝ) := by funext y; simp
    rw [h0]; unfold Layer.uMleadCoef; rw [hgs0]; simp
  refine ⟨hv, ?_, hfr, hld, ?_⟩
  · rw [nodeRows_vM_recipe_ring_aux_w_apply, hv, hfr]; simp
  · change (vMpres rg xc M X N P d).g 0 s t x - (Layer.uMpresLead X N P d).g 0 s t x = 0
    rw [hv, hld]; simp

/-- Arithmetic absorbing the node row constants of the model velocity into
`Bc ^ (6 M + 6) aP N⁻¹ (ΛP N⁻¹)`. -/
private theorem nodeRows_vM_recipe_ring_aux_absorb {cw Bc aP N l ξ ΛP ΛS Rup : ℝ}
    {M : ℕ} (hcw : 2 ≤ cw)
    (hBcw : 864 * cw ^ 18 ≤ Bc) (h8M : 4 * 8 ^ M ≤ Bc) (hM1 : (M : ℝ) + 1 ≤ Bc) (hξB : ξ ≤ Bc)
    (hξ : 1 / 2 ≤ ξ) (haP : 0 ≤ aP) (hN : 1 ≤ N) (hl : 1 ≤ l) (hΛP1 : 1 ≤ ΛP) (hΛPN : ΛP ≤ N)
    (hΛS : ΛS = Bc * ΛP) (hRup0 : 0 ≤ Rup) (hRup : Rup ≤ cw) :
    3 * cw ^ 6 * (aP * (N * (3 * cw ^ 6 * ((l * ξ) * (N ^ 2 * l ^ 2 * ξ ^ 2)⁻¹)))) ≤ Bc * aP * N⁻¹ ∧
    3 * cw ^ 6 * (aP * (N * (3 * cw ^ 6 * ((l * ξ) * (N ^ 2 * l ^ 2 * ξ ^ 2)⁻¹)))) +
      2 * (9 * cw ^ 12 * (cw * (N * l *
        (∑ k ∈ Finset.range M, 9 * cw ^ 12 * Rup * aP * (N ^ 2 * l ^ 2 * ξ ^ 2)⁻¹ *
          ((N ^ 2 * l ^ 2 * ξ ^ 2)⁻¹ *
            (6 * cw ^ 6 * (8 ^ M * (4 * ΛS)) * (8 ^ M * (4 * ΛS) + 9 * cw ^ 6 * N * (l * ξ)) +
            9 * cw ^ 12 * cw * (8 ^ M * (4 * ΛS) + 3 * cw ^ 6 * N * (l * ξ)))) ^ (k + 1)) * ξ +
        (∑ k ∈ Finset.range (M + 1), 9 * cw ^ 12 * Rup * aP * (N ^ 2 * l ^ 2 * ξ ^ 2)⁻¹ *
          ((N ^ 2 * l ^ 2 * ξ ^ 2)⁻¹ *
            (6 * cw ^ 6 * (8 ^ M * (4 * ΛS)) * (8 ^ M * (4 * ΛS) + 9 * cw ^ 6 * N * (l * ξ)) +
            9 * cw ^ 12 * cw * (8 ^ M * (4 * ΛS) + 3 * cw ^ 6 * N * (l * ξ)))) ^ k) * (8 ^
              M * (4 * ΛS)))))
      ≤ Bc ^ (6 * M + 7) * aP * N⁻¹ ∧
    2 * (9 * cw ^ 12 * (cw * (N * l *
        (∑ k ∈ Finset.range M, 9 * cw ^ 12 * Rup * aP * (N ^ 2 * l ^ 2 * ξ ^ 2)⁻¹ *
          ((N ^ 2 * l ^ 2 * ξ ^ 2)⁻¹ *
            (6 * cw ^ 6 * (8 ^ M * (4 * ΛS)) * (8 ^ M * (4 * ΛS) + 9 * cw ^ 6 * N * (l * ξ)) +
            9 * cw ^ 12 * cw * (8 ^ M * (4 * ΛS) + 3 * cw ^ 6 * N * (l * ξ)))) ^ (k + 1)) * ξ +
        (∑ k ∈ Finset.range (M + 1), 9 * cw ^ 12 * Rup * aP * (N ^ 2 * l ^ 2 * ξ ^ 2)⁻¹ *
          ((N ^ 2 * l ^ 2 * ξ ^ 2)⁻¹ *
            (6 * cw ^ 6 * (8 ^ M * (4 * ΛS)) * (8 ^ M * (4 * ΛS) + 9 * cw ^ 6 * N * (l * ξ)) +
            9 * cw ^ 12 * cw * (8 ^ M * (4 * ΛS) + 3 * cw ^ 6 * N * (l * ξ)))) ^ k) * (8 ^
              M * (4 * ΛS)))))
      ≤ Bc ^ (6 * M + 6) * aP * N⁻¹ * (ΛP * N⁻¹) ∧
    N * (3 * cw ^ 6 * ((l * ξ) * (N ^ 2 * l ^ 2 * ξ ^ 2)⁻¹)) ≤ 6 * cw ^ 6 * N⁻¹ := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (N ^ 2 * l ^ 2 * ξ ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨ΛK, hΛK⟩ : ∃ ΛK : ℝ, ΛK = 8 ^ M * (4 * ΛS) := ⟨_, rfl⟩
  obtain ⟨ST, hST⟩ : ∃ ST : ℝ, ST = ρ * (6 * cw ^ 6 * ΛK * (ΛK + 9 * cw ^ 6 * N * (l * ξ)) +
      9 * cw ^ 12 * cw * (ΛK + 3 * cw ^ 6 * N * (l * ξ))) := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ = 9 * cw ^ 12 * Rup * aP * ρ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ΛP * (N * l)⁻¹ := ⟨_, rfl⟩
  rw [← hρ, ← hΛK, ← hST]
  have esum1 : ∀ k, 9 * cw ^ 12 * Rup * aP * ρ * ST ^ (k + 1) = α₀ * ST ^ (k + 1) :=
    fun k ↦ by rw [hα₀]
  have esum0 : ∀ k, 9 * cw ^ 12 * Rup * aP * ρ * ST ^ k = α₀ * ST ^ k := fun k ↦ by rw [hα₀]
  simp only [esum1, esum0]
  have hcw1 : 1 ≤ cw := by linarith
  have hcw0 : 0 ≤ cw := by linarith
  have hN0 : 0 < N := by linarith
  have hξ0 : 0 < ξ := by linarith
  have hNl1 : 1 ≤ N * l := one_le_mul_of_one_le_of_one_le hN hl
  have hNl0 : 0 < N * l := by positivity
  have hB864 : (864 : ℝ) ≤ Bc :=
    le_trans
        (by simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 18) hcw1)
             (by norm_num : (0 : ℝ) ≤ 864)) hBcw
  have hB1 : 1 ≤ Bc := by linarith
  have hB0 : 0 ≤ Bc := by linarith
  have hΛS0 : 0 ≤ ΛS := by rw [hΛS]; positivity
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hΛK0 : 0 ≤ ΛK := by rw [hΛK]; positivity
  have hST0 : 0 ≤ ST := by rw [hST]; positivity
  have hα₀0 : 0 ≤ α₀ := by rw [hα₀]; positivity
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by
    rw [hu, mul_inv_le_iff₀ hNl0, one_mul]; exact hΛPN.trans (le_mul_of_one_le_right hN0.le hl)
  have hNlinv_u : (N * l)⁻¹ ≤ u := by rw [hu]; exact le_mul_of_one_le_left (by positivity) hΛP1
  have hξinv : ξ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hξ0 (by norm_num)]; linarith
  have hξinv0 : 0 ≤ ξ⁻¹ := by positivity
  have hρeq : ρ = ((N * l)⁻¹) ^ 2 * (ξ⁻¹) ^ 2 := by rw [hρ]; field_simp
  have hξ2 : (ξ⁻¹) ^ 2 ≤ 4 := by
    calc (ξ⁻¹) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hξinv0 hξinv 2
      _ = 4 := by norm_num
  have hAB : (N * l)⁻¹ * (N * l) * (ξ⁻¹ * ξ) = 1 := by cas
  have hρle : ρ ≤ 4 * ((N * l)⁻¹) ^ 2 := by
    rw [hρeq]
    calc ((N * l)⁻¹) ^ 2 * (ξ⁻¹) ^ 2 ≤
          ((N * l)⁻¹) ^ 2 * 4 := mul_le_mul_of_nonneg_left hξ2 (sq_nonneg _)
      _ = 4 * ((N * l)⁻¹) ^ 2 := by ring
  have hΛKeq : ΛK = (4 * 8 ^ M * Bc) * ΛP := by rw [hΛK, hΛS]; ring
  have hκK : 4 * 8 ^ M * Bc ≤ Bc ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h8M hB0
  have hκK0 : 0 ≤ 4 * 8 ^ M * Bc := by positivity
  have hcwp : ∀ n ≤ 18, cw ^ n ≤ cw ^ 18 := fun n hn ↦ pow_le_pow_right₀ hcw1 hn
  have hcB : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → a ≤ 864 → n ≤ 18 → a * cw ^ n ≤ Bc := fun a n _ ha' hn ↦
    le_trans (mul_le_mul ha' (hcwp n hn) (pow_nonneg hcw0 n) (by norm_num)) hBcw
  have hc6B : 24 * cw ^ 6 ≤ Bc := hcB 24 6 (by norm_num) (by norm_num) (by norm_num)
  have hc12B : 108 * cw ^ 12 ≤ Bc := hcB 108 12 (by norm_num) (by norm_num) (by norm_num)
  have hc13B : 36 * cw ^ 13 ≤ Bc := hcB 36 13 (by norm_num) (by norm_num) (by norm_num)
  have hc19B : 54 * cw ^ 19 ≤ Bc ^ 2 := by
    have h1 : 54 * cw ^ 19 = (54 * cw ^ 1) * (1 * cw ^ 18) := by ring
    rw [h1, sq]
    exact mul_le_mul (hcB 54 1 (by norm_num) (by norm_num) (by norm_num))
        (hcB 1 18 (by norm_num) (by norm_num) le_rfl)
      (by positivity) hB0
  have hS1 : ST ≤ Bc ^ 6 * u := by
    have hT1 : ρ * (6 * cw ^ 6 * ΛK * ΛK) ≤ Bc ^ 5 * u := by
      have e : ρ * (6 * cw ^ 6 * ΛK * ΛK) = 6 * cw ^ 6 * (4 * 8 ^ M * Bc) ^ 2 * (ξ⁻¹) ^
          2 * u ^ 2 := by
        grind
      rw [e]
      have h1 : (4 * 8 ^ M * Bc) ^ 2 ≤ (Bc ^ 2) ^ 2 := pow_le_pow_left₀ hκK0 hκK 2
      have h2 : (ξ⁻¹) ^ 2 ≤ 4 := hξ2
      have h3 : u ^ 2 ≤ u := by cega
      calc 6 * cw ^ 6 * (4 * 8 ^ M * Bc) ^ 2 * (ξ⁻¹) ^ 2 * u ^ 2
          ≤ 6 * cw ^ 6 * (Bc ^ 2) ^ 2 * 4 * u := by
            have :=
              mul_le_mul
                  (mul_le_mul (mul_le_mul_of_nonneg_left h1
                    (by positivity : (0 : ℝ) ≤ 6 * cw ^ 6)) h2
              (by positivity) (by positivity)) h3 (by positivity) (by positivity)
            linarith [this]
        _ = (24 * cw ^ 6) * Bc ^ 4 * u := by ring
        _ ≤ Bc * Bc ^ 4 * u := by gcongr
        _ = Bc ^ 5 * u := by ring
    have hT2 : ρ * (6 * cw ^ 6 * ΛK * (9 * cw ^ 6 * N * (l * ξ))) ≤ Bc ^ 5 * u := by
      have e : ρ * (6 * cw ^ 6 * ΛK * (9 * cw ^ 6 * N * (l * ξ))) =
          54 * cw ^ 12 * (4 * 8 ^ M * Bc) * ξ⁻¹ * u := by
        grind
      rw [e]
      calc 54 * cw ^ 12 * (4 * 8 ^ M * Bc) * ξ⁻¹ * u ≤ 54 * cw ^ 12 * Bc ^ 2 * 2 * u := by gcongr
        _ = (108 * cw ^ 12) * Bc ^ 2 * u := by ring
        _ ≤ Bc * Bc ^ 2 * u := by gcongr
        _ = Bc ^ 3 * u := by ring
        _ ≤ Bc ^ 5 * u := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by norm_num)) hu0
    have hT3 : ρ * (9 * cw ^ 12 * cw * ΛK) ≤ Bc ^ 5 * u := by
      have e : ρ * (9 * cw ^ 12 * cw * ΛK) = 9 * cw ^ 13 * (4 * 8 ^ M * Bc) * (ξ⁻¹) ^ 2 *
          (N * l)⁻¹ * u := by
        grind
      rw [e]
      have h2 : (ξ⁻¹) ^ 2 ≤ 4 := hξ2
      have h4 : (N * l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNl1
      calc 9 * cw ^ 13 * (4 * 8 ^ M * Bc) * (ξ⁻¹) ^ 2 * (N * l)⁻¹ * u ≤
            9 * cw ^ 13 * Bc ^ 2 * 4 * 1 * u := by gcongr
        _ = (36 * cw ^ 13) * Bc ^ 2 * u := by ring
        _ ≤ Bc * Bc ^ 2 * u := by gcongr
        _ = Bc ^ 3 * u := by ring
        _ ≤ Bc ^ 5 * u := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by norm_num)) hu0
    have hT4 : ρ * (9 * cw ^ 12 * cw * (3 * cw ^ 6 * N * (l * ξ))) ≤ Bc ^ 5 * u := by
      have e : ρ * (9 * cw ^ 12 * cw * (3 * cw ^ 6 * N * (l * ξ))) =
          27 * cw ^ 19 * ξ⁻¹ * (N * l)⁻¹ := by
        cas
      rw [e]
      calc 27 * cw ^ 19 * ξ⁻¹ * (N * l)⁻¹ ≤ 27 * cw ^ 19 * 2 * u := by gcongr
        _ = (54 * cw ^ 19) * u := by ring
        _ ≤ Bc ^ 2 * u := by gcongr
        _ ≤ Bc ^ 5 * u := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by norm_num)) hu0
    have e : ST = ρ * (6 * cw ^ 6 * ΛK * ΛK) + ρ * (6 * cw ^ 6 * ΛK * (9 * cw ^ 6 * N * (l * ξ))) +
        ρ * (9 * cw ^ 12 * cw * ΛK) + ρ * (9 * cw ^ 12 * cw * (3 * cw ^ 6 * N * (l * ξ))) := by
          rw [hST]; ring
    rw [e]
    have h4B : 4 * Bc ^ 5 * u ≤ Bc ^ 6 * u := by
      have : 4 * Bc ^ 5 ≤ Bc ^ 6 := by
        calc 4 * Bc ^ 5 ≤ Bc * Bc ^ 5 := by gcongr; linarith
          _ = Bc ^ 6 := by ring
      exact mul_le_mul_of_nonneg_right this hu0
    linarith
  have hS1' : ST ≤ Bc ^ 6 := hS1.trans (by
    calc Bc ^ 6 * u ≤ Bc ^ 6 * 1 := by gcongr
      _ = Bc ^ 6 := mul_one _)
  have hα₀le : α₀ ≤ Bc * aP * ((N * l)⁻¹) ^ 2 := by
    rw [hα₀]
    calc 9 * cw ^ 12 * Rup * aP * ρ ≤ 9 * cw ^ 12 * cw * aP * (4 * ((N * l)⁻¹) ^ 2) := by gcongr
      _ = (36 * cw ^ 13) * aP * ((N * l)⁻¹) ^ 2 := by ring
      _ ≤ Bc * aP * ((N * l)⁻¹) ^ 2 := by gcongr
  have hpowST : ∀ k ≤ M, ST ^ k ≤ Bc ^ (6 * M) := fun k hk ↦
    calc ST ^ k ≤ (Bc ^ 6) ^ k := pow_le_pow_left₀ hST0 hS1' k
      _ = Bc ^ (6 * k) := by rw [← pow_mul]
      _ ≤ Bc ^ (6 * M) := pow_le_pow_right₀ hB1 (by omega)
  have hsumA : ∑ k ∈ Finset.range (M + 1), α₀ * ST ^ k ≤ α₀ * Bc ^ (6 * M + 1) := by
    calc ∑ k ∈ Finset.range (M + 1), α₀ * ST ^ k ≤ ∑ _ ∈ Finset.range (M + 1), α₀ * Bc ^ (6 * M) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (hpowST k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hα₀0
      _ = ((M : ℝ) + 1) * (α₀ * Bc ^ (6 * M)) := by norm_num
      _ ≤ Bc * (α₀ * Bc ^ (6 * M)) := mul_le_mul_of_nonneg_right hM1 (by positivity)
      _ = α₀ * Bc ^ (6 * M + 1) := by rw [pow_succ]; ring
  have hsumD : ∑ k ∈ Finset.range M, α₀ * ST ^ (k + 1) ≤ α₀ * Bc ^ (6 * M + 1) * u := by
    have hterm : ∀ k ∈ Finset.range M, α₀ * ST ^ (k + 1) ≤ α₀ * (Bc ^ (6 * M) * u) := by
      intro k hk
      have hk' : k + 1 ≤ M := Finset.mem_range.mp hk
      refine mul_le_mul_of_nonneg_left ?_ hα₀0
      rw [pow_succ]
      calc ST ^ k * ST ≤ (Bc ^ 6) ^ k * (Bc ^ 6 * u) :=
            mul_le_mul (pow_le_pow_left₀ hST0 hS1' k) hS1 hST0 (by positivity)
        _ = Bc ^ (6 * (k + 1)) * u := by
          rw [← pow_mul, show 6 * (k + 1) = 6 * k + 6 by ring, pow_add]; ring
        _ ≤ Bc ^ (6 * M) * u := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by omega)) hu0
    calc ∑ k ∈ Finset.range M, α₀ * ST ^ (k + 1) ≤ ∑ _ ∈ Finset.range M, α₀ * (Bc ^ (6 * M) * u) :=
          Finset.sum_le_sum hterm
      _ = (M : ℝ) * (α₀ * (Bc ^ (6 * M) * u)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ Bc * (α₀ * (Bc ^ (6 * M) * u)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = α₀ * Bc ^ (6 * M + 1) * u := by rw [pow_succ]; ring
  have hNlinvN : (N * l)⁻¹ ≤ N⁻¹ := inv_anti₀ hN0 (le_mul_of_one_le_right hN0.le hl)
  have hSUB : 2 * (9 * cw ^ 12 * (cw * (N * l * (∑ k ∈ Finset.range M, α₀ * ST ^ (k + 1)) * ξ +
      (∑ k ∈ Finset.range (M + 1), α₀ * ST ^ k) * ΛK))) ≤
        Bc ^ (6 * M + 6) * aP * N⁻¹ * (ΛP * N⁻¹) := by
    have hD1 : N * l * (∑ k ∈ Finset.range M, α₀ * ST ^ (k + 1)) * ξ ≤
        Bc ^ (6 * M + 3) * aP * ΛP * ((N * l)⁻¹) ^ 2 := by
      calc N * l * (∑ k ∈ Finset.range M, α₀ * ST ^ (k + 1)) * ξ ≤
            N * l * (α₀ * Bc ^ (6 * M + 1) * u) * Bc := by gcongr
        _ ≤ N * l * ((Bc * aP * ((N * l)⁻¹) ^ 2) * Bc ^ (6 * M + 1) * u) * Bc := by gcongr
        _ = Bc ^ (6 * M + 3) * aP * ΛP * ((N * l)⁻¹) ^ 2 * ((N * l) * (N * l)⁻¹) := by rw [hu]; ring
        _ = Bc ^ (6 * M + 3) * aP * ΛP * ((N * l)⁻¹) ^ 2 := by
          rw [mul_inv_cancel₀ hNl0.ne', mul_one]
    have hD2 : (∑ k ∈ Finset.range (M + 1), α₀ * ST ^ k) * ΛK ≤
        Bc ^ (6 * M + 4) * aP * ΛP * ((N * l)⁻¹) ^ 2 := by
      rw [hΛKeq]
      calc (∑ k ∈ Finset.range (M + 1), α₀ * ST ^ k) * ((4 * 8 ^ M * Bc) * ΛP)
          ≤ (α₀ * Bc ^ (6 * M + 1)) * (Bc ^ 2 * ΛP) := by gcongr
        _ ≤ ((Bc * aP * ((N * l)⁻¹) ^ 2) * Bc ^ (6 * M + 1)) * (Bc ^ 2 * ΛP) := by gcongr
        _ = Bc ^ (6 * M + 4) * aP * ΛP * ((N * l)⁻¹) ^ 2 := by ring
    have h34 : Bc ^ (6 * M + 3) ≤ Bc ^ (6 * M + 4) := pow_le_pow_right₀ hB1 (by omega)
    have hX0 : 0 ≤ aP * ΛP * ((N * l)⁻¹) ^ 2 := by positivity
    have hsum : N * l * (∑ k ∈ Finset.range M, α₀ * ST ^ (k + 1)) * ξ +
        (∑ k ∈ Finset.range (M + 1), α₀ * ST ^ k) * ΛK ≤
        2 * (Bc ^ (6 * M + 4) * aP * ΛP * ((N * l)⁻¹) ^ 2) := by
      have := mul_le_mul_of_nonneg_right h34 hX0
      linarith
    have hc13 : 2 * (9 * cw ^ 12 * cw) * 2 ≤ Bc := by linarith
    have hinv2 : ((N * l)⁻¹) ^ 2 ≤ N⁻¹ * N⁻¹ := by
      rw [sq]; exact mul_le_mul hNlinvN hNlinvN (by positivity) (by positivity)
    calc 2 * (9 * cw ^ 12 * (cw * (N * l * (∑ k ∈ Finset.range M, α₀ * ST ^ (k + 1)) * ξ +
          (∑ k ∈ Finset.range (M + 1), α₀ * ST ^ k) * ΛK)))
        = (2 * (9 * cw ^ 12 * cw)) * (N * l * (∑ k ∈ Finset.range M, α₀ * ST ^ (k + 1)) * ξ +
          (∑ k ∈ Finset.range (M + 1), α₀ * ST ^ k) * ΛK) := by ring
      _ ≤ (2 * (9 * cw ^ 12 * cw)) * (2 * (Bc ^ (6 * M + 4) * aP * ΛP * ((N * l)⁻¹) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 * (9 * cw ^ 12 * cw) * 2) * Bc ^ (6 * M + 4) * (aP * ΛP * ((N * l)⁻¹) ^ 2) := by ring
      _ ≤ Bc * Bc ^ (6 * M + 4) * (aP * ΛP * (N⁻¹ * N⁻¹)) := by gcongr
      _ = Bc ^ (6 * M + 5) * aP * N⁻¹ * (ΛP * N⁻¹) := by rw [pow_succ]; ring
      _ ≤ Bc ^ (6 * M + 6) * aP * N⁻¹ * (ΛP * N⁻¹) := by
          have : Bc ^ (6 * M + 5) ≤ Bc ^ (6 * M + 6) := pow_le_pow_right₀ hB1 (by omega)
          gcongr
  have hcore : N * (3 * cw ^ 6 * ((l * ξ) * ρ)) ≤ 6 * cw ^ 6 * N⁻¹ := by
    have e : N * (3 * cw ^ 6 * ((l * ξ) * ρ)) = 3 * cw ^ 6 * ((N * l)⁻¹ * ξ⁻¹) := by grind
    rw [e]
    calc 3 * cw ^ 6 * ((N * l)⁻¹ * ξ⁻¹) ≤ 3 * cw ^ 6 * (N⁻¹ * 2) := by gcongr
      _ = 6 * cw ^ 6 * N⁻¹ := by ring
  have hLEAD : 3 * cw ^ 6 * (aP * (N * (3 * cw ^ 6 * ((l * ξ) * ρ)))) ≤ Bc * aP * N⁻¹ := by
    calc 3 * cw ^ 6 * (aP * (N * (3 * cw ^ 6 * ((l * ξ) * ρ)))) ≤
          3 * cw ^ 6 * (aP * (6 * cw ^ 6 * N⁻¹)) := by gcongr
      _ = (18 * cw ^ 12) * aP * N⁻¹ := by ring
      _ ≤ Bc * aP * N⁻¹ := by
          have h18 : 18 * cw ^ 12 ≤ Bc := hcB 18 12 (by norm_num) (by norm_num) (by norm_num)
          gcongr
  refine ⟨hLEAD, ?_, hSUB, hcore⟩
  have hΛPN' : ΛP * N⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hN0, one_mul]; exact hΛPN
  have hapN : 0 ≤ aP * N⁻¹ := by positivity
  have h1 : Bc * aP * N⁻¹ ≤ Bc ^ (6 * M + 6) * aP * N⁻¹ := by
    have : Bc ≤ Bc ^ (6 * M + 6) := by
      calc Bc = Bc ^ 1 := (pow_one Bc).symm
        _ ≤ Bc ^ (6 * M + 6) := pow_le_pow_right₀ hB1 (by omega)
    calc Bc * aP * N⁻¹ = Bc * (aP * N⁻¹) := by ring
      _ ≤ Bc ^ (6 * M + 6) * (aP * N⁻¹) := mul_le_mul_of_nonneg_right this hapN
      _ = _ := by ring
  have h2 : Bc ^ (6 * M + 6) * aP * N⁻¹ * (ΛP * N⁻¹) ≤ Bc ^ (6 * M + 6) * aP * N⁻¹ := by
    calc Bc ^ (6 * M + 6) * aP * N⁻¹ * (ΛP * N⁻¹) ≤ Bc ^ (6 * M + 6) * aP * N⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hΛPN' (by positivity)
      _ = _ := mul_one _
  calc _ ≤ Bc * aP * N⁻¹ + Bc ^ (6 * M + 6) * aP * N⁻¹ * (ΛP * N⁻¹) := add_le_add hLEAD hSUB
    _ ≤ Bc ^ (6 * M + 6) * aP * N⁻¹ + Bc ^ (6 * M + 6) * aP * N⁻¹ := add_le_add h1 h2
    _ = 2 * (Bc ^ (6 * M + 6) * (aP * N⁻¹)) := by ring
    _ ≤ Bc * (Bc ^ (6 * M + 6) * (aP * N⁻¹)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Bc ^ (6 * M + 7) * aP * N⁻¹ := by rw [pow_succ]; ring

set_option maxHeartbeats 800000 in
-- 331420 heartbeats: 65 `positivity`, 41 `norm_num`; 688-line proof, 38-line statement
/-- Node rows of the model velocity of the recipe after `t₁`: the model velocity minus its leading
part, the beyond-frozen part and the frozen part of a presentation have node time rows with
constants `c ^ k (log N) ^ (c ^ k)` times `N⁻¹ aP` and an extra `N⁻¹` gain where the leading part is
removed. -/
theorem nodeRows_vM_recipe_ring (g : RingGeom) (β Cg : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (c : ℝ), c₀ ≤ c → ∀ (P : Analysis.Pres) (jm : ℕ), jm ≤ i + 1 →
      ∀ (mt : ℕ), mt ≤ 2 * p.M + 3 + p.M * (2 * p.M + 2) →
      ∀ (l : ℕ) (aP : ℝ → ℝ), (∀ t, 0 ≤ aP t) → ∀ (ΛP RP : ℝ), Layer.lamPow p 1 ≤ ΛP → ΛP ≤ p.N →
      L + K.P ^ 2 ≤ RP →
      (∀ q : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (P.g l q) jm (mt + 1 + 2 * p.M)
        (fun j m t ↦ aP t * ΛP ^ m * (Layer.rowG c j * RP ^ j))) →
      ∀ (d : Fin 2) (s : Fin 2),
        Layer.NodeTimeRows (Icc t₁ B.τ) ((vMpres g B.xc p.M R.X p.N P d).g l s) jm mt
          (fun j m t ↦ (c ^ k * Real.log p.N ^ (c ^ k) * p.N⁻¹ * aP t) *
            (c ^ k * Real.log p.N ^ (c ^ k) * ΛP) ^ m *
            (Layer.rowG (c ^ k) j * (c ^ k * RP) ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) ((Layer.uMpresLead R.X p.N P d).g l s) jm mt
          (fun j m t ↦ (c ^ k * Real.log p.N ^ (c ^ k) * p.N⁻¹ * aP t) *
            (c ^ k * Real.log p.N ^ (c ^ k) * ΛP) ^ m *
            (Layer.rowG (c ^ k) j * (c ^ k * RP) ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) ((vMpresSub g B.xc p.M R.X p.N P d).g l s) jm mt
          (fun j m t ↦ (c ^ k * Real.log p.N ^ (c ^ k) * p.N⁻¹ * (ΛP * p.N⁻¹) * aP t) *
            (c ^ k * Real.log p.N ^ (c ^ k) * ΛP) ^ m *
            (Layer.rowG (c ^ k) j * (c ^ k * RP) ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) ((wMpres g B.xc p.M R.X p.N (R.xi p.N) P d).g l s) jm mt
          (fun j m t ↦
            (c ^ k * Real.log p.N ^ (c ^ k) * p.N⁻¹ * aP t *
              ((if 1 ≤ m then ΛP⁻¹ else 0) + ΛP * p.N⁻¹)) *
            (c ^ k * Real.log p.N ^ (c ^ k) * ΛP) ^ m * (Layer.rowG (c ^ k) j * (c ^ k * RP) ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) ((Layer.uFrPres (R.xi p.N) P d).g l s) jm mt
          (fun j m t ↦ (c ^ k * Real.log p.N ^ (c ^ k) * p.N⁻¹ * aP t) *
            (c ^ k * Real.log p.N ^ (c ^ k) * ΛP) ^ m *
            (Layer.rowG (c ^ k) j * (c ^ k * RP) ^ j)) := by
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = (2 * M₀ + 3 + M₀ * (2 * M₀ + 2)) + 1 + 2 * M₀ := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E' : ℕ, E' = E + 3 * M₀ + 10 := ⟨_, rfl⟩
  obtain ⟨eS, heS⟩ : ∃ eS : ℕ, eS = 6 * M₀ + 8 := ⟨_, rfl⟩
  obtain ⟨kC, hkC⟩ : ∃ kC : ℕ, kC = Nat.ceil |Cg| + 1 := ⟨_, rfl⟩
  obtain ⟨kw, hkw1, c₀w, _, Nw, hTw⟩ := nodeRows_weights_ring g β Cg
  obtain ⟨c₁, hc₁, N₁, hT₁⟩ := nodeRows_dX_recipe_split_ring g β Cg
  obtain ⟨c₂, hc₂, N₂, hT₂⟩ := nodeRows_gradSqInv_recipe_split_ring g β Cg
  obtain ⟨c₃, _, N₃, hT₃⟩ := nodeRows_dX_node_split_ring g β Cg
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = 3 * (28 + 2 * E') * eS * kC := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = kw * k' := ⟨_, rfl⟩
  have hkC1 : 1 ≤ kC := by rw [hkC]; omega
  have heS1 : 1 ≤ eS := by rw [heS]; omega
  have hk'27 : 27 ≤ k' := by
    rw [hk']
    calc 27 ≤ 3 * (28 + 2 * E') * 1 * 1 := by omega
      _ ≤ 3 * (28 + 2 * E') * eS * kC := Nat.mul_le_mul (Nat.mul_le_mul_left _ heS1) hkC1
  have hk1 : 1 ≤ k := by rw [hk]; exact le_trans hkw1 (Nat.le_mul_of_pos_right _ (by omega))
  have hr0 := g.r₀_pos
  refine ⟨k, hk1, max (max (max c₁ c₂) (max c₃ c₀w)) (2 * g.r₀ + 2), ?_,
      max (max N₁ N₂) (max N₃ Nw), ?_⟩
  · exact le_trans (by linarith) (le_max_right _ _)
  intro p hpβ hpN κ B R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp c hc P jm hjm mt hmt l aP
      haP ΛP RP hΛP hΛN hRP
    hP d s
  have hG := hRH.gauge
  have hMp : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  have hcr : 2 * g.r₀ + 2 ≤ c := (le_max_right _ _).trans hc
  have hc2 : 2 ≤ c := by linarith
  have hcc₁ : c₁ ≤ c :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hc
  have hcc₂ : c₂ ≤ c :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hc
  have hcc₀w : c₀w ≤ c :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hc
  have hc1 : 1 ≤ c := by linarith
  have hc₁1 : 1 ≤ c₁ := by linarith
  have hc₂1 : 1 ≤ c₂ := by linarith
  have hN₁ : N₁ ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hN₂ : N₂ ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hN₃ : N₃ ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hpN
  have hNw : Nw ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hpN
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN0 : 0 ≤ p.N := hNpos.le
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hg0 : 0 ≤ p.gauge Cg := by linarith
  have hKP : K.P ≤ p.gauge Cg := hG.P
  have hKP1 : 1 ≤ K.P := K.P_one
  have hwf := hRH.wf
  have hNprev : 0 < Nprev := lt_of_lt_of_le one_pos hG.Nprev.1
  have ht₁in : B.tIn ≤ t₁ := le_trans (le_add_of_nonneg_right (inv_pos.2 hNprev).le) ht₁
  have hera : ∀ {t}, t ∈ Icc t₁ B.τ → t ∈ Icc B.tIn B.τ := fun ht ↦ ⟨ht₁in.trans ht.1, ht.2⟩
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hΛP1 : 1 ≤ ΛP := by
    refine le_trans ?_ hΛP
    unfold Layer.lamPow
    exact Real.one_le_rpow (by linarith) (by have := p.β_pos; positivity)
  have hΛP0 : 0 ≤ ΛP := by linarith
  have hL1 : 1 ≤ L := hKP1.trans hPL
  have hLRP : L + K.P ^ 2 ≤ RP := hRP
  have hLRP' : L ≤ RP := le_trans (le_add_of_nonneg_right (sq_nonneg K.P)) hRP
  have hRP1 : 1 ≤ RP := hL1.trans hLRP'
  have hRP0 : 0 ≤ RP := by linarith
  have hab : t₁ < B.τ := ht₁τ
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 := Xt_le_gauge_ring g Cg p R K Nprev hRH
  have hMX1 : (1 : ℝ) ≤ p.gauge Cg ^ 2 := one_le_pow₀ hg1
  have hξ : ∀ t ∈ Icc t₁ B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ ∧ ‖R.xiN t‖ ≤ p.gauge Cg := by
    intro t ht
    obtain ⟨h1, h2⟩ := hRH.stretch t (hera ht)
    refine ⟨h1, h2.trans ?_⟩
    have hγ : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
    unfold Layer.LayerParams.gammaStar at hγ
    have hψ := hG.psi0_pos
    rw [div_le_iff₀ hψ] at hγ ⊢
    linarith
  have hhalf : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
  obtain ⟨cw, hcw⟩ : ∃ cw : ℝ, cw = c ^ kw := ⟨_, rfl⟩
  have hccw : c ≤ cw := by rw [hcw]; exact le_self_pow₀ hc1 (by omega)
  have hcw2 : 2 ≤ cw := hc2.trans hccw
  have hcw1 : 1 ≤ cw := by linarith
  have hcw0 : 0 ≤ cw := by linarith
  have hr0cw : 2 * g.r₀ ≤ cw := by linarith
  have hck : c ^ k = cw ^ k' := by rw [hk, hcw, pow_mul]
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = 864 * cw ^ 18 * 4 ^ E' * p.gauge Cg ^ 3 := ⟨_, rfl⟩
  have hcw18 : (1 : ℝ) ≤ cw ^ 18 := one_le_pow₀ hcw1
  have h4E : (1 : ℝ) ≤ 4 ^ E' := one_le_pow₀ (by norm_num)
  have hg3 : (1 : ℝ) ≤ p.gauge Cg ^ 3 := one_le_pow₀ hg1
  have h864cw : (1 : ℝ) ≤ 864 * cw ^ 18 := one_le_mul_of_one_le_of_one_le (by norm_num) hcw18
  have h864cw0 : (0 : ℝ) ≤ 864 * cw ^ 18 := zero_le_one.trans h864cw
  have h864cwE : (1 : ℝ) ≤ 864 * cw ^ 18 * 4 ^ E' := one_le_mul_of_one_le_of_one_le h864cw h4E
  have h864cwE0 : (0 : ℝ) ≤ 864 * cw ^ 18 * 4 ^ E' := zero_le_one.trans h864cwE
  have h864E : (864 : ℝ) ≤ 864 * cw ^ 18 * 4 ^ E' := by
    have h := one_le_mul_of_one_le_of_one_le hcw18 h4E
    have e : 864 * cw ^ 18 * 4 ^ E' = 864 * (cw ^ 18 * 4 ^ E') := by ring
    rw [e]; exact le_mul_of_one_le_right (by norm_num) h
  have hB864 : 864 * cw ^ 18 * 4 ^ E' ≤ Bc := by
    rw [hBc]; exact le_mul_of_one_le_right h864cwE0 hg3
  have hB4 : (4 : ℝ) ^ E' ≤ Bc :=
    le_trans (le_mul_of_one_le_left (pow_nonneg (by norm_num) E') h864cw) hB864
  have hBcw : 864 * cw ^ 18 ≤ Bc := le_trans (le_mul_of_one_le_right h864cw0 h4E) hB864
  have hB1 : 1 ≤ Bc := h4E.trans hB4
  have hB0 : 0 ≤ Bc := by linarith
  have hgB : p.gauge Cg ^ 3 ≤ Bc := by
    rw [hBc]; exact le_mul_of_one_le_left (pow_nonneg hg0 3) h864cwE
  have hgB1 : p.gauge Cg ≤ Bc := (le_self_pow₀ hg1 (by norm_num)).trans hgB
  have hCgk : |Cg| ≤ kC := by rw [hkC]; push_cast; linarith [Nat.le_ceil |Cg|]
  have hBpow : ∀ e ≤ eS, Bc ^ e ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') := by
    intro e he
    have h := Layer.nodeRows_uM_recipe_aux_Bpow (Lg := Real.log p.N) hcw2 hlog1 hkC1 hCgk hk' e he
    rw [hBc]; unfold Layer.LayerParams.gauge; exact h
  have hCc1 : 1 ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hcw1) (Real.one_le_rpow hlog1 (by positivity))
  have hCc0 : 0 ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') := by linarith
  have hBCc : Bc ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') := by
    have := hBpow 1 heS1; rwa [pow_one] at this
  have hB2Cc : Bc ^ 2 ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') := hBpow 2 (by rw [heS]; omega)
  obtain ⟨Rtop, hRtop⟩ : ∃ Rtop : ℝ, Rtop = 54 * cw ^ 21 * RP := ⟨_, rfl⟩
  have hRtop0 : 0 ≤ Rtop := by rw [hRtop]; positivity
  have hRPRtop : RP ≤ Rtop := by
    rw [hRtop]; exact le_mul_of_one_le_left hRP0
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hcw1))
  have hRtopk : Rtop ≤ cw ^ k' * RP := by
    rw [hRtop]
    refine mul_le_mul_of_nonneg_right ?_ hRP0
    calc (54 : ℝ) * cw ^ 21 ≤ cw ^ 6 * cw ^ 21 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (54 : ℝ) ≤ 2 ^ 6 := by norm_num
            _ ≤ cw ^ 6 := pow_le_pow_left₀ (by norm_num) hcw2 6
      _ = cw ^ 27 := by rw [← pow_add]
      _ ≤ cw ^ k' := pow_le_pow_right₀ hcw1 hk'27
  have hcwk : cw ≤ cw ^ k' := le_self_pow₀ hcw1 (by omega)
  have hrowk : ∀ j, Layer.rowG cw j ≤ Layer.rowG (c ^ k) j := fun j ↦ by
    rw [hck]; exact Layer.timeRows_solOp_aux_rowG_mono hcw1 hcwk j
  obtain ⟨-, -, -, -, hdX⟩ :=
    hT₁ p hpβ hN₁ R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp (p.gauge Cg ^ 2) hMX hMX1
  obtain ⟨hgsq0, hneX, hrl⟩ :=
    hT₂ p hpβ hN₂ R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp (p.gauge Cg ^ 2) hMX hMX1
  have hnd := hT₃ p hpβ hN₃ R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp
      (p.gauge Cg ^ 2) hMX hMX1
  obtain ⟨-, -, -, hwrow⟩ :=
    hTw p hpβ hNw R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp c hcc₀w jm hjm
    (mt + 1 + 2 * p.M) (by linarith)
  rw [← hcw] at hwrow
  have hpdX0 : ∀ t ∈ Icc t₁ B.τ, ∀ d' : Fin 2, pd d' (R.X t) 0 = R.xiN t d' := by
    intro t ht d'
    have h := ((hnd 0 d').2).2 [] (by simp) 0 (by omega) t ht
    simp only [iteratedDerivWithin_zero, iteratedPartialDeriv_word, List.length_nil] at h
    have h' : |pd d' (R.X t) 0 - R.xiN t d'| ≤ 0 := by simpa using h
    linarith [abs_nonneg (pd d' (R.X t) 0 - R.xiN t d'),
        abs_eq_zero.mp (le_antisymm h' (abs_nonneg _))]
  have hE1 : mt + 1 + 2 * p.M ≤ E := by rw [hE, ← hMp]; omega
  have hEE' : E ≤ E' := by rw [hE']; omega
  by_cases hl1 : 1 ≤ l
  swap
  · have hl0 : l = 0 := by omega
    subst hl0
    have hz := fun t x ↦ nodeRows_vM_recipe_ring_aux_band0 g B.xc p.M R.X p.N (R.xi p.N) P d s t x
    have hrow0 : ∀ j, 0 ≤ Layer.rowG (c ^ k) j * (c ^ k * RP) ^ j := fun j ↦ by
      unfold Layer.rowG; positivity
    have hCcN0 : ∀ t, 0 ≤ c ^ k * Real.log p.N ^ (c ^ k) * p.N⁻¹ * aP t := fun t ↦ by
      have := haP t; rw [hck]; positivity
    have hCcΛ0 : 0 ≤ c ^ k * Real.log p.N ^ (c ^ k) * ΛP := by rw [hck]; positivity
    have hCc0' : 0 ≤ c ^ k * Real.log p.N ^ (c ^ k) * p.N⁻¹ := by rw [hck]; positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine Layer.nodeRows_sum_aux_congr (Layer.nodeRows_zero_le _ fun j _ m _ t _ ↦ ?_) fun t x ↦
          ((hz t x).1).symm
      exact mul_nonneg (mul_nonneg (hCcN0 t) (pow_nonneg hCcΛ0 m)) (hrow0 j)
    · refine Layer.nodeRows_sum_aux_congr (Layer.nodeRows_zero_le _ fun j _ m _ t _ ↦ ?_) fun t x ↦
          ((hz t x).2.2.2.1).symm
      exact mul_nonneg (mul_nonneg (hCcN0 t) (pow_nonneg hCcΛ0 m)) (hrow0 j)
    · refine Layer.nodeRows_sum_aux_congr (Layer.nodeRows_zero_le _ fun j _ m _ t _ ↦ ?_) fun t x ↦
          ((hz t x).2.2.2.2).symm
      have := haP t
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCc0' (by positivity)) this)
          (pow_nonneg hCcΛ0 m)) (hrow0 j)
    · refine Layer.nodeRows_sum_aux_congr (Layer.nodeRows_zero_le _ fun j _ m _ t _ ↦ ?_) fun t x ↦
          ((hz t x).2.1).symm
      refine mul_nonneg (mul_nonneg (mul_nonneg (hCcN0 t) ?_) (pow_nonneg hCcΛ0 m)) (hrow0 j)
      refine add_nonneg ?_ (by positivity)
      split_ifs
      · positivity
      · exact le_rfl
    · refine Layer.nodeRows_sum_aux_congr (Layer.nodeRows_zero_le _ fun j _ m _ t _ ↦ ?_) fun t x ↦
          ((hz t x).2.2.1).symm
      exact mul_nonneg (mul_nonneg (hCcN0 t) (pow_nonneg hCcΛ0 m)) (hrow0 j)
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast hl1
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  obtain ⟨ΛS, hΛS⟩ : ∃ ΛS : ℝ, ΛS = Bc * ΛP := ⟨_, rfl⟩
  have hΛS1 : 1 ≤ ΛS := by rw [hΛS]; exact one_le_mul_of_one_le_of_one_le hB1 hΛP1
  have hΛS0 : 0 ≤ ΛS := by linarith
  have hBΛS : Bc ≤ ΛS := by rw [hΛS]; exact le_mul_of_one_le_right hB0 hΛP1
  have hΛPΛS : ΛP ≤ ΛS := by rw [hΛS]; exact le_mul_of_one_le_left hΛP0 hB1
  have hGX : 2 * p.gauge Cg ^ 2 * K.P ≤ Bc := by
    calc 2 * p.gauge Cg ^ 2 * K.P ≤ 2 * p.gauge Cg ^ 2 * p.gauge Cg := mul_le_mul_of_nonneg_left hKP
          (by positivity)
      _ = 2 * p.gauge Cg ^ 3 := by ring
      _ ≤ Bc := by
          rw [hBc]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hg0 3)
          linarith [h864E]
  have hGρ : 432 * c₂ ^ 18 * 4 ^ (mt + 1 + 2 * p.M) * (2 * p.gauge Cg ^ 2 * K.P) ≤ Bc := by
    have h1 : c₂ ^ 18 ≤ cw ^ 18 := pow_le_pow_left₀ (by linarith) (hcc₂.trans hccw) 18
    have h2 : (4 : ℝ) ^ (mt + 1 + 2 * p.M) ≤ 4 ^ E' :=
      pow_le_pow_right₀ (by norm_num) (hE1.trans hEE')
    have h3 : 2 * p.gauge Cg ^ 2 * K.P ≤ 2 * p.gauge Cg ^ 2 * p.gauge Cg :=
      mul_le_mul_of_nonneg_left hKP (by positivity)
    calc 432 * c₂ ^ 18 * 4 ^ (mt + 1 + 2 * p.M) * (2 * p.gauge Cg ^ 2 * K.P)
        ≤ 432 * cw ^ 18 * 4 ^ E' * (2 * p.gauge Cg ^ 2 * p.gauge Cg) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
            (by positivity) (by positivity)) h3
            (by positivity) (by positivity)
      _ = Bc := by rw [hBc]; ring
  have hRρ : 18 * c₂ ^ 12 * (L + K.P ^ 2) ≤ Rtop := by
    have h1 : c₂ ^ 12 ≤ cw ^ 12 := pow_le_pow_left₀ (by linarith) (hcc₂.trans hccw) 12
    have h2 : cw ^ 12 ≤ cw ^ 21 := pow_le_pow_right₀ hcw1 (by norm_num)
    rw [hRtop]
    calc 18 * c₂ ^ 12 * (L + K.P ^ 2) ≤ 18 * cw ^ 21 * RP :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)) hLRP (by positivity)
            (by positivity)
      _ ≤ 54 * cw ^ 21 * RP :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hcw0 21)) hRP0
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = 18 * cw ^ 13 * RP := ⟨_, rfl⟩
  have hR₀0 : 0 ≤ R₀ := by rw [hR₀]; positivity
  have hcwLR₀ : cw * L ≤ R₀ := by
    rw [hR₀]
    calc cw * L ≤ cw * RP := mul_le_mul_of_nonneg_left hLRP' hcw0
      _ ≤ 18 * cw ^ 13 * RP := by
          refine mul_le_mul_of_nonneg_right ?_ hRP0
          calc cw = 1 * cw ^ 1 := by ring
            _ ≤ 18 * cw ^ 13 := mul_le_mul (by norm_num) (pow_le_pow_right₀ hcw1 (by norm_num))
                (by positivity) (by norm_num)
  obtain ⟨Rup, hRup⟩ : ∃ Rup : ℝ, Rup = 2 * g.r₀ := ⟨_, rfl⟩
  have hRup0 : 0 < Rup := by rw [hRup]; positivity
  have hRupcw : Rup ≤ cw := by rw [hRup]; exact hr0cw
  have hκcw : max 1 (Rup * cw) ≤ cw ^ 2 := by
    refine max_le (one_le_pow₀ hcw1) ?_
    calc Rup * cw ≤ cw * cw := mul_le_mul_of_nonneg_right hRupcw hcw0
      _ = cw ^ 2 := by ring
  have hκ1 : 1 ≤ max 1 (Rup * cw) := le_max_left _ _
  have hκ0 : 0 ≤ max 1 (Rup * cw) := zero_le_one.trans hκ1
  have hRrad : 3 * cw ^ 6 * max 1 (Rup * cw) * R₀ ≤ Rtop := by
    rw [hR₀, hRtop]
    calc 3 * cw ^ 6 * max 1 (Rup * cw) * (18 * cw ^ 13 * RP) ≤
          3 * cw ^ 6 * cw ^ 2 * (18 * cw ^ 13 * RP) := by
          gcongr
      _ = 54 * cw ^ 21 * RP := by ring
  have hR₀Rtop : R₀ ≤ Rtop := by
    refine le_trans ?_ hRrad
    calc R₀ = 1 * 1 * R₀ := by ring
      _ ≤ 3 * cw ^ 6 * max 1 (Rup * cw) * R₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul
            ((one_le_pow₀ (n := 6) hcw1).trans
              (le_mul_of_one_le_left (pow_nonneg hcw0 6) (by norm_num))) hκ1 zero_le_one
            (by positivity)) hR₀0
  have hLRtop : L + K.P ^ 2 ≤ Rtop := hLRP.trans hRPRtop
  obtain ⟨aφ, haφdef⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ (l : ℝ) * ‖R.xiN t‖ := ⟨_, rfl⟩
  obtain ⟨aX, haXdef⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ ‖R.xiN t‖ := ⟨_, rfl⟩
  obtain ⟨ρr, hρrdef⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ :=
    ⟨_, rfl⟩
  have haφ0 : ∀ t, 0 ≤ aφ t := fun t ↦ by rw [haφdef]; positivity
  have haX0 : ∀ t, 0 ≤ aX t := fun t ↦ by rw [haXdef]; positivity
  have hρr0 : ∀ t, 0 ≤ ρr t := fun t ↦ by rw [hρrdef]; positivity
  have hφfun : ∀ i' : Fin 2, (fun t x ↦ pd i' (fun y ↦ (l : ℝ) * R.X t y) x) = fun t x ↦
      (l : ℝ) * pd i' (R.X t) x := by
    intro i'; funext t x; exact pd_const_mul _ _ _ _
  have hXG : ∀ (G : ℝ) (mt' : ℕ), Bc ≤ G → ∀ i' : Fin 2,
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd i' (R.X t) x) jm mt' (fun j m t ↦
        aX t * G ^ m * (Layer.rowG cw j * Rtop ^ j)) := by
    intro G mt' hG' i'
    rw [haXdef]
    exact nodeRows_vM_recipe_ring_aux_rebase hc₁1 (hcc₁.trans hccw) (fun t ↦ norm_nonneg _)
        (fun t _ ↦ le_rfl)
      (by positivity) (hGX.trans hG') (by positivity) hLRtop hjm le_rfl (hdX mt' i')
  have hφG : ∀ (G : ℝ) (mt' : ℕ), Bc ≤ G → ∀ i' : Fin 2,
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd i' (fun y ↦ (l : ℝ) * R.X t y) x) jm mt'
        (fun j m t ↦ aφ t * G ^ m * (Layer.rowG cw j * Rtop ^ j)) := by
    intro G mt' hG' i'
    rw [hφfun i']
    refine Layer.nodeRows_mono
        (Layer.nodeRows_const_mul hab (hXG G mt' hG' i') (l : ℝ)) le_rfl le_rfl
        fun j _ m _ t _ ↦ ?_
    rw [abs_of_pos hl0]; exact le_of_eq (by simp only [haφdef, haXdef]; ring)
  have hrG : ∀ (G : ℝ), Bc ≤ G →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
        (p.N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * R.X t y) x)⁻¹)
        jm (mt + 1 + 2 * p.M)
        (fun j m t ↦ ρr t * G ^ m * (Layer.rowG cw j * Rtop ^ j)) := by
    intro G hG'
    rw [hρrdef]
    exact nodeRows_vM_recipe_ring_aux_rebase hc₂1 (hcc₂.trans hccw) (fun t ↦ by positivity)
        (fun t _ ↦ le_rfl)
      (by positivity) (hGρ.trans hG') (by positivity) hRρ hjm le_rfl (hrl l hl1 (mt + 1 + 2 * p.M))
  have hw0 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (g.radN (B.xc t) x)⁻¹) jm (mt + 1 + 2 * p.M)
      (fun j m _ ↦ cw * cw ^ m * (Layer.rowG cw j * R₀ ^ j)) :=
    nodeRows_vM_recipe_ring_aux_rebase (c₁ := cw) hcw1 le_rfl (fun _ ↦ hcw0)
      (fun _ _ ↦ le_rfl) hcw0 le_rfl
      (by positivity) hcwLR₀ le_rfl le_rfl hwrow
  obtain ⟨ρw, hρw, hwsm⟩ := hw0.1
  obtain ⟨ρW, hρWdef⟩ : ∃ ρW : ℝ, ρW = min ρw g.R₀ := ⟨_, rfl⟩
  have hρW : 0 < ρW := by rw [hρWdef]; exact lt_min hρw g.R₀_pos
  have hρWw : ρW ≤ ρw := by rw [hρWdef]; exact min_le_left _ _
  have hρWR : ρW ≤ g.R₀ := by rw [hρWdef]; exact min_le_right _ _
  have hradpos : ∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) ρW, 0 < g.radN (B.xc t) x := by
    intro t ht x hx
    have h := five_mul_r0_div_eight_le_radN g (B.xc t) (hwf.node_ok t (hera ht)) x
      (Metric.ball_subset_ball hρWR hx)
    linarith [g.r₀_pos]
  have hradup : ∀ t ∈ Icc t₁ B.τ, g.radN (B.xc t) 0 ≤ Rup := by
    intro t ht
    have hr : g.radN (B.xc t) 0 = g.r₀ + B.xc t 1 := by
      change g.r₀ + (B.xc t + 0) 1 = _; rw [add_zero]
    have hN' : ‖B.xc t‖ ≤ g.R₀ / 2 := hwf.node_ok t (hera ht)
    have hxc1 : |B.xc t 1| ≤ g.R₀ / 2 := by
      have := PiLp.norm_apply_le (B.xc t) 1
      rw [Real.norm_eq_abs] at this
      exact this.trans hN'
    rw [hr, hRup]
    have h1 := (abs_le.mp hxc1).2
    have h2 := g.R₀_le
    linarith only [h1, h2, hr0]
  have hwsm' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (g.radN (B.xc z.1) z.2)⁻¹)
      (Icc t₁ B.τ ×ˢ Metric.ball 0 ρW) :=
    hwsm.mono (Set.prod_mono (le_refl _) (Metric.ball_subset_ball hρWw))
  have hrad0 := nodeRows_vM_recipe_ring_aux_rad_rows (xc := B.xc) (jm := jm)
      (mt := mt + 1 + 2 * p.M)
    (aw := cw) (Λ := cw) (R := R₀)
      (Rup := Rup) hab hcw2 g hcw0 hcw1 hR₀0 hRup0 hw0 hρW hwsm' hradpos hradup
  obtain ⟨κw, hκw⟩ : ∃ κw : ℝ, κw = max 1 (Rup * cw) := ⟨_, rfl⟩
  rw [← hκw] at hrad0
  rw [← hκw] at hκcw hκ1 hκ0 hRrad
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℕ, E₀ = mt + 1 + 2 * p.M := ⟨_, rfl⟩
  rw [← hE₀] at hrad0
  have hE₀E : E₀ ≤ E' := by rw [hE₀]; exact hE1.trans hEE'
  have hGrad : 36 * cw ^ 12 * κw * 4 ^ E₀ * cw ≤ Bc := by
    have h2 : (4 : ℝ) ^ E₀ ≤ 4 ^ E' := pow_le_pow_right₀ (by norm_num) hE₀E
    have h36 : (0 : ℝ) ≤ 36 * cw ^ 12 := by positivity
    have hin1 : 36 * cw ^ 12 * κw ≤ 36 * cw ^ 12 * cw ^ 2 := mul_le_mul_of_nonneg_left hκcw h36
    have hin2 : 36 * cw ^ 12 * κw * 4 ^ E₀ ≤ 36 * cw ^ 12 * cw ^ 2 * 4 ^ E' :=
      mul_le_mul hin1 h2 (pow_nonneg (by norm_num) E₀) (by positivity)
    calc 36 * cw ^ 12 * κw * 4 ^ E₀ * cw ≤
          36 * cw ^ 12 * cw ^ 2 * 4 ^ E' * cw := mul_le_mul_of_nonneg_right hin2 hcw0
      _ = 36 * cw ^ 15 * 4 ^ E' := by ring
      _ ≤ 864 * cw ^ 18 * 4 ^ E' :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by norm_num) (pow_le_pow_right₀ hcw1 (by norm_num)) (pow_nonneg hcw0 15)
            (by norm_num)) (pow_nonneg (by norm_num) E')
      _ ≤ Bc := hB864
  have hradS : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ g.radN (B.xc t) x) jm (mt + 1 + 2 * p.M)
      (fun j m _ ↦ Rup * ΛS ^ m * (Layer.rowG cw j * Rtop ^ j)) :=
    nodeRows_vM_recipe_ring_aux_rebase (c₁ := cw) hcw1 le_rfl (fun _ ↦ hRup0.le) (fun _ _ ↦ le_rfl)
      (by positivity)
      (hGrad.trans hBΛS) (by positivity) hRrad le_rfl (le_of_eq hE₀.symm) hrad0
  have hwS : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (g.radN (B.xc t) x)⁻¹) jm (mt + 1 + 2 * p.M)
      (fun j m _ ↦ cw * ΛS ^ m * (Layer.rowG cw j * Rtop ^ j)) :=
    nodeRows_vM_recipe_ring_aux_rebase (c₁ := cw) hcw1 le_rfl (fun _ ↦ hcw0) (fun _ _ ↦ le_rfl) hcw0
      ((le_trans ((le_self_pow₀ hcw1 (by norm_num : (18 : ℕ) ≠ 0)).trans
        (le_mul_of_one_le_left (pow_nonneg hcw0 18)
        (by norm_num))) hBcw).trans hBΛS)
      hR₀0 hR₀Rtop le_rfl le_rfl hw0
  have hPq : ∀ q : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (P.g l q) jm (mt + 1 + 2 * p.M)
      (fun j m t ↦ aP t * ΛS ^ m * (Layer.rowG cw j * Rtop ^ j)) :=
    fun q ↦ nodeRows_vM_recipe_ring_aux_rebase hc1 hccw haP (fun t _ ↦ le_rfl) hΛP0 hΛPΛS hRP0
      hRPRtop le_rfl le_rfl (hP q)
  obtain ⟨ρ0, hρ0, hs0⟩ := Layer.nodeRows_uM_recipe_aux_slice (hP 0)
  obtain ⟨ρ1, hρ1, hs1⟩ := Layer.nodeRows_uM_recipe_aux_slice (hP 1)
  have hγℓ : 0 < 2 * (p.gammaStar * p.ell) := by
    have h1 : 0 < p.ell := p.ell_pos
    have h2 : 0 < p.gammaStar := by
      unfold Layer.LayerParams.gammaStar; have := hG.psi0_pos; positivity
    positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (min ρ0 ρ1) (min (2 * (p.gammaStar * p.ell)) ρW) := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; exact lt_min (lt_min hρ0 hρ1) (lt_min hγℓ hρW)
  have hρρ0 : ρ ≤ ρ0 := by rw [hρ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hρρ1 : ρ ≤ ρ1 := by rw [hρ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hργ : ρ ≤ 2 * (p.gammaStar * p.ell) := by
    rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρρW : ρ ≤ ρW := by rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hXs : ∀ t ∈ Icc t₁ B.τ, ContDiffOn ℝ ∞ (R.X t) (Metric.ball 0 ρ) := fun t _ ↦
    (Layer.poly_eval_high_deriv_eq_zero (R.Xt t)).1.contDiffOn
  have hPs : ∀ q : Fin 2, ∀ t ∈ Icc t₁ B.τ, ContDiffOn ℝ ∞ (P.g l q t) (Metric.ball 0 ρ) := by
    intro q t ht
    fin_cases q
    · exact (hs0 t ht).mono (Metric.ball_subset_ball hρρ0)
    · exact (hs1 t ht).mono (Metric.ball_subset_ball hρρ1)
  have hne : ∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) ρ,
      p.N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * R.X t y) x ≠ 0 := by
    intro t ht x hx
    have hgs : Layer.gradSq (fun y ↦ (l : ℝ) * R.X t y) x =
        (l : ℝ) ^ 2 * Layer.gradSq (R.X t) x := by
      unfold Layer.gradSq; rw [pd_const_mul, pd_const_mul]; ring
    rw [hgs]
    exact mul_ne_zero (by positivity)
        (mul_ne_zero (by positivity) (hneX t ht x (Metric.ball_subset_ball hργ hx)))
  have hrne : ∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) ρ, g.radN (B.xc t) x ≠ 0 :=
    fun t ht x hx ↦
    (hradpos t ht x (Metric.ball_subset_ball hρρW hx)).ne'
  obtain ⟨_, _⟩ : ∃ ΛK : ℝ, ΛK = 8 ^ p.M * (4 * ΛS) := ⟨_, rfl⟩
  obtain ⟨ST, hSTdef⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ ρr t * (6 * cw ^ 6 * (8 ^ p.M * (4 * ΛS)) *
      (8 ^ p.M * (4 * ΛS) + 9 * cw ^ 6 * p.N * aφ t) +
        9 * cw ^ 12 * cw * (8 ^ p.M * (4 * ΛS) + 3 * cw ^ 6 * p.N * aφ t)) :=
    ⟨_, rfl⟩
  have hST0 : ∀ t, 0 ≤ ST t := fun t ↦ by have := hρr0 t; have := haφ0 t; rw [hSTdef]; positivity
  have hparts := nodeRows_vM_recipe_ring_aux_parts hab hcw2 g p.M (xc := B.xc) R.X hNpos
      P l hΛS1 hRtop0
    (aP := aP) (aφ := aφ) (aX := aX) (ρr := ρr) (arad := fun _ ↦ Rup) (aw := fun _ ↦ cw) (ST := ST)
    haP haφ0 haX0 hρr0 (fun _ ↦ hRup0.le) (fun _ ↦ hcw0) hST0 hρpos hXs hPs hne hrne (fun t ↦
      le_of_eq (by rw [hSTdef]))
    hPq (hφG ΛS (mt + 1 + 2 * p.M) hBΛS) (hXG ΛS (mt + 1 + 2 * p.M) hBΛS)
      (hrG ΛS hBΛS) hradS hwS d s
  obtain ⟨hlead, hsub, hvM⟩ := hparts
  have hcm := Layer.nodeRows_uMleadCoef hab hcw2 (fun t ↦ fun y ↦ (l : ℝ) * R.X t y) hN0 d haφ0 hρr0
      hB0 le_rfl hB0 le_rfl
    hRtop0 le_rfl hRtop0 le_rfl (fun i' ↦ hφG Bc mt le_rfl i')
    (Layer.nodeRows_mono (hrG Bc le_rfl) le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl)
  have hnode : ∀ t ∈ Icc t₁ B.τ, Layer.uMleadCoef p.N (fun y ↦ (l : ℝ) * R.X t y) d 0 =
      Layer.perp ((l : ℝ) • R.xi p.N t) d / ‖(l : ℝ) • R.xi p.N t‖ ^ 2 := by
    intro t ht
    exact Layer.uMleadCoef_node p.N (hpdX0 t ht) (hgsq0 t ht).1 l d
  have hac0 : ∀ t, 0 ≤ p.N * (3 * cw ^ 6 * (aφ t * ρr t)) := fun t ↦ by
    have := haφ0 t; have := hρr0 t; positivity
  have h2B1 : 1 ≤ 2 * Bc := by linarith
  obtain ⟨ΛT, hΛT⟩ : ∃ ΛT : ℝ, ΛT = 4 * (8 ^ p.M * (4 * ΛS)) := ⟨_, rfl⟩
  have h8M : (1 : ℝ) ≤ 8 ^ p.M := one_le_pow₀ (by norm_num)
  have h16ΛT : 16 * ΛS ≤ ΛT := by
    rw [hΛT]
    calc 16 * ΛS = 4 * (1 * (4 * ΛS)) := by ring
      _ ≤ 4 * (8 ^ p.M * (4 * ΛS)) := by
          refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h8M (by positivity)) (by norm_num)
  have hΛSΛT : ΛS ≤ ΛT := by linarith
  have h2BΛT : 2 * Bc ≤ ΛT := by linarith
  have hfrz := nodeRows_vM_recipe_ring_aux_frozen hab hcw2 R.X p.N (R.xi p.N) P l d s haP hac0 h2B1
      h2BΛT hΛS0 hΛSΛT
    hRtop0 (Layer.nodeRows_mono (hPq s) le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl) hcm hnode
  obtain ⟨hfrd, hufr⟩ := hfrz
  rw [hΛT] at hfrd hufr
  have hrec0' : ∀ q : Fin 2, ∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) ρ,
      (aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) (P.g l q t) 0 x).re =
        g.radN (B.xc t) x * P.g l q t x * (p.N ^ 2 * Layer.gradSq (Layer.phiL l (R.X t)) x)⁻¹ ∧
      (aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) (P.g l q t) 0 x).im = 0 := by
    intro q t ht x hx
    have h := nodeRows_vM_recipe_ring_aux_recursionR Metric.isOpen_ball g (B.xc t) p.N
      (contDiffOn_const.mul (hXs t ht)) (hPs q t ht) (hne t ht) (hrne t ht) hx 0
    exact ⟨h.1, h.2.1⟩
  have hsplit : ∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) ρ,
      (vMpres g B.xc p.M R.X p.N P d).g l s t x = (Layer.uMpresLead R.X p.N P d).g l s t x +
        ∑ q : Fin 2, Layer.requad q
          ((g.radN (B.xc t) x)⁻¹ * (p.N * l *
            (ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) (P.g l q t) p.M x -
              aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) (P.g l q t) 0 x).re) *
                perpGrad (R.X t) x d +
            (g.radN (B.xc t) x)⁻¹ * perpGrad (fun y ↦
              (ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) (P.g l q t) p.M y).im) x d)
          ((g.radN (B.xc t) x)⁻¹ * (p.N * l *
            (ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) (P.g l q t) p.M x -
              aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) (P.g l q t) 0 x).im) *
                perpGrad (R.X t) x d -
            (g.radN (B.xc t) x)⁻¹ * perpGrad (fun y ↦
              (ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) (P.g l q t) p.M y).re) x d) s := by
    intro t ht x hx
    rw [Layer.nodeRows_uMpresLead_aux_g]
    exact nodeRows_vM_recipe_ring_aux_split g (B.xc t) p.M (R.X t) hNpos.ne' P l t (hrne t ht x hx)
      (fun q ↦ hrec0' q t ht x hx) d s
  have hM1B : ((p.M : ℝ) + 1) ≤ Bc := by
    have hn : p.M + 1 ≤ 2 ^ (p.M + 1) := (Nat.lt_two_pow_self (n := p.M + 1)).le
    have h1 : ((p.M : ℝ) + 1) ≤ 2 ^ (p.M + 1) := by exact_mod_cast hn
    have h2 : (2 : ℝ) ^ (p.M + 1) ≤ 4 ^ (p.M + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h3 : (4 : ℝ) ^ (p.M + 1) ≤ 4 ^ E' :=
      pow_le_pow_right₀ (by norm_num) (by rw [hE', hE, hMp]; omega)
    exact h1.trans (h2.trans (h3.trans hB4))
  have h2pow : ∀ n : ℕ, n + 5 ≤ 2 * E' → (2 : ℝ) ^ n * 32 ≤ Bc := by
    intro n hn
    calc (2 : ℝ) ^ n * 32 = 2 ^ (n + 5) := by rw [pow_add]; norm_num
      _ ≤ 2 ^ (2 * E') := pow_le_pow_right₀ one_le_two hn
      _ = 4 ^ E' := by rw [pow_mul]; norm_num
      _ ≤ Bc := hB4
  have h8MB : 4 * 8 ^ p.M ≤ Bc := by
    have h : (8 : ℝ) ^ p.M = 2 ^ (3 * p.M) := by rw [pow_mul]; norm_num
    have := h2pow (3 * p.M) (by rw [hE', hE, hMp]; omega)
    rw [h]; linarith [pow_nonneg (zero_le_two (α := ℝ)) (3 * p.M)]
  have h64MB : 64 * 8 ^ p.M ≤ Bc := by
    have h : (64 : ℝ) * 8 ^ p.M = 2 ^ (3 * p.M + 1) * 32 := by rw [pow_add, pow_mul]; norm_num; ring
    rw [h]; exact h2pow _ (by rw [hE', hE, hMp]; omega)
  have habs : ∀ t ∈ Icc t₁ B.τ, _ := fun t ht ↦
    nodeRows_vM_recipe_ring_aux_absorb (aP := aP t) (ξ := ‖R.xiN t‖) (M := p.M) hcw2 hBcw h8MB hM1B
      (((hξ t ht).2).trans hgB1) (hhalf.trans (hξ t ht).1) (haP t) hN1 hl1' hΛP1 hΛN hΛS
        hRup0.le hRupcw
  have h4ΛT : 4 * (4 * (8 ^ p.M * (4 * ΛS))) ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') * ΛP := by
    have h : 4 * (4 * (8 ^ p.M * (4 * ΛS))) = (64 * 8 ^ p.M) * Bc * ΛP := by rw [hΛS]; ring
    rw [h]
    refine mul_le_mul_of_nonneg_right ?_ hΛP0
    calc (64 * 8 ^ p.M) * Bc ≤ Bc * Bc := mul_le_mul_of_nonneg_right h64MB hB0
      _ = Bc ^ 2 := (sq Bc).symm
      _ ≤ _ := hB2Cc
  have hΛT4 : 4 * (8 ^ p.M * (4 * ΛS)) ≤ 4 * (4 * (8 ^ p.M * (4 * ΛS))) := by
    nlinarith only [hΛS0, h8M]
  have hΛT2 : 2 * (4 * (8 ^ p.M * (4 * ΛS))) ≤ 4 * (4 * (8 ^ p.M * (4 * ΛS))) := by
    nlinarith only [hΛS0, h8M]
  have hΛTCc : 4 * (8 ^ p.M * (4 * ΛS)) ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') * ΛP := hΛT4.trans h4ΛT
  have h2ΛTCc : 2 * (4 * (8 ^ p.M * (4 * ΛS))) ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') * ΛP :=
    hΛT2.trans h4ΛT
  have h22Cc : 2 * (2 * ΛS) ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') * ΛP :=
    le_trans (by nlinarith only [hΛS0, h8M]) hΛTCc
  have hΛT0' : 0 ≤ 4 * (8 ^ p.M * (4 * ΛS)) := by positivity
  have heA : 6 * p.M + 7 ≤ eS := by rw [heS, hMp]; omega
  have hBA : Bc ^ (6 * p.M + 7) ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') := hBpow _ heA
  have hBB : Bc ^ (6 * p.M + 6) ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') := hBpow _ (by omega)
  rw [hck]
  have hrowk' : ∀ j, Layer.rowG cw j ≤ Layer.rowG (cw ^ k') j := fun j ↦ by
    rw [← hck]; exact hrowk j
  have hratek' : Rtop ≤ cw ^ k' * RP := hRtopk
  have hNinv0 : 0 ≤ p.N⁻¹ := inv_nonneg.2 hN0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine nodeRows_vM_recipe_ring_aux_rebase hcw1 hcwk (fun t ↦ ?_) (fun t ht ↦ ?_) hΛT0'
        hΛTCc hRtop0 hratek'
      le_rfl le_rfl hvM
    · have := haP t; have := hac0 t; have := hST0 t; have := hρr0 t; have := haX0 t; positivity
    · have h := (habs t ht).2.1
      have hapt := haP t
      simp only [haφdef, haXdef, hρrdef, hSTdef] at h ⊢
      calc _ ≤ Bc ^ (6 * p.M + 7) * aP t * p.N⁻¹ := h
        _ ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') * aP t * p.N⁻¹ := by gcongr
        _ = _ := by ring
  · refine nodeRows_vM_recipe_ring_aux_rebase hcw1 hcwk (fun t ↦ ?_) (fun t ht ↦ ?_) (by positivity)
        h22Cc hRtop0 hratek'
      le_rfl le_rfl hlead
    · have := haP t; have := hac0 t; positivity
    · have h := (habs t ht).1
      have hapt := haP t
      simp only [haφdef, hρrdef] at h ⊢
      calc _ ≤ Bc * aP t * p.N⁻¹ := h
        _ ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') * aP t * p.N⁻¹ := by gcongr
        _ = _ := by ring
  · have hsubS : Layer.NodeTimeRows (Icc t₁ B.τ)
        ((vMpresSub g B.xc p.M R.X p.N P d).g l s) jm mt _ :=
      Layer.nodeRows_congr hsub hρpos fun t ht x hx ↦ by
        change _ = (vMpres g B.xc p.M R.X p.N P d).g l s t x -
            (Layer.uMpresLead R.X p.N P d).g l s t x
        rw [hsplit t ht x hx, add_sub_cancel_left]
    refine nodeRows_vM_recipe_ring_aux_rebase hcw1 hcwk (fun t ↦ ?_) (fun t ht ↦ ?_) hΛT0'
        hΛTCc hRtop0 hratek'
      le_rfl le_rfl hsubS
    · have := haP t; have := hST0 t; have := hρr0 t; have := haX0 t; positivity
    · have h := (habs t ht).2.2.1
      have hapt := haP t
      simp only [haφdef, haXdef, hρrdef, hSTdef] at h ⊢
      calc _ ≤ Bc ^ (6 * p.M + 6) * aP t * p.N⁻¹ * (ΛP * p.N⁻¹) := h
        _ ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') * aP t * p.N⁻¹ * (ΛP * p.N⁻¹) := by gcongr
        _ = _ := by ring
  · by_cases hlL : l ≤ P.L
    swap
    · refine Layer.nodeRows_sum_aux_congr
          (Layer.nodeRows_zero_le _ fun j _ m _ t _ ↦ ?_) fun t x ↦ ?_
      · have := haP t
        have hCc0' : 0 ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') * p.N⁻¹ * aP t := by positivity
        refine mul_nonneg (mul_nonneg (mul_nonneg hCc0' (add_nonneg ?_ (by positivity)))
            (pow_nonneg (by positivity) m))
          (by unfold Layer.rowG; positivity)
        split_ifs
        · positivity
        · exact le_rfl
      · rw [nodeRows_vM_recipe_ring_aux_w_apply, ite_eq_right hlL]
    have hsum := Layer.nodeRows_add hab hfrd hsub
    have hW : Layer.NodeTimeRows (Icc t₁ B.τ)
        ((wMpres g B.xc p.M R.X p.N (R.xi p.N) P d).g l s) jm mt _ :=
      Layer.nodeRows_congr hsum hρpos fun t ht x hx ↦ by
        show _ = (wMpres g B.xc p.M R.X p.N (R.xi p.N) P d).g l s t x
        rw [nodeRows_vM_recipe_ring_aux_w_apply, ite_eq_left hlL, hsplit t ht x hx,
            Layer.timeRows_uFrPres_aux_env,
          Layer.nodeRows_uMpresLead_aux_g]
        ring
    refine Layer.nodeRows_mono hW le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    have hr0 : 0 ≤ Layer.rowG cw j * Rtop ^ j := by unfold Layer.rowG; positivity
    have hrr : Layer.rowG cw j * Rtop ^ j ≤ Layer.rowG (cw ^ k') j * (cw ^ k' * RP) ^ j :=
      mul_le_mul (hrowk' j) (pow_le_pow_left₀ hRtop0 hratek' j) (by positivity)
        (by unfold Layer.rowG; positivity)
    have hsubpt : _ := (habs t ht).2.2.1
    have hacpt : _ := (habs t ht).2.2.2
    simp only [haφdef, haXdef, hρrdef, hSTdef] at hsubpt hacpt ⊢
    have hapt := haP t
    have hS : _ ≤ (cw ^ k' * Real.log p.N ^ (cw ^ k') * p.N⁻¹ * aP t * (ΛP * p.N⁻¹)) *
        (cw ^ k' * Real.log p.N ^ (cw ^ k') * ΛP) ^ m *
          (Layer.rowG (cw ^ k') j * (cw ^ k' * RP) ^ j) :=
      mul_le_mul (mul_le_mul (hsubpt.trans (by
          calc Bc ^ (6 * p.M + 6) * aP t * p.N⁻¹ * (ΛP * p.N⁻¹)
              ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') * aP t * p.N⁻¹ * (ΛP * p.N⁻¹) := by gcongr
            _ = _ := by ring))
        (pow_le_pow_left₀ hΛT0' hΛTCc m) (pow_nonneg hΛT0' m) (by positivity)) hrr hr0
                (by positivity)
    rcases m with _ | m'
    · simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, mul_one] at hS ⊢
      refine hS.trans (le_of_eq ?_)
      simp
    · rw [ite_eq_left (Nat.succ_le_succ (Nat.zero_le m'))]
      have hm2 : ((m' + 1 : ℕ) : ℝ) * 2 ^ (m' + 1) ≤ 2 * 4 ^ m' := by
        have hn : m' + 1 ≤ 2 ^ m' := Nat.lt_two_pow_self
        have h1 : ((m' + 1 : ℕ) : ℝ) ≤ 2 ^ m' := by exact_mod_cast hn
        calc ((m' + 1 : ℕ) : ℝ) * 2 ^ (m' + 1) ≤
              2 ^ m' * 2 ^ (m' + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 * 4 ^ m' := by
            rw [pow_succ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, ← pow_add]; ring
      have hF : ((m' + 1 : ℕ) : ℝ) * (3 * cw ^ 6 * 2 ^ (m' + 1) *
          (2 * (p.N * (3 * cw ^ 6 * (↑l * ‖R.xiN t‖ * (p.N ^ 2 * ↑l ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹))) *
            aP t) * (2 * Bc) *
          (4 * (8 ^ p.M * (4 * ΛS))) ^ (m' + 1 - 1) * (Layer.rowG cw j * Rtop ^ j)) ≤
          (cw ^ k' * Real.log p.N ^ (cw ^ k') * p.N⁻¹ * aP t * ΛP⁻¹) *
            (cw ^ k' * Real.log p.N ^ (cw ^ k') * ΛP) ^ (m' + 1) *
              (Layer.rowG (cw ^ k') j * (cw ^ k' * RP) ^ j) := by
        rw [Nat.add_sub_cancel]
        have hX1 : ((m' + 1 : ℕ) : ℝ) * (3 * cw ^ 6 * 2 ^ (m' + 1) *
            (2 * (p.N * (3 * cw ^ 6 * (↑l * ‖R.xiN t‖ * (p.N ^ 2 * ↑l ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹))) *
              aP t) * (2 * Bc) *
            (4 * (8 ^ p.M * (4 * ΛS))) ^ m' * (Layer.rowG cw j * Rtop ^ j)) ≤
            (2 * 4 ^ m') * (3 * cw ^ 6 * (2 * (6 * cw ^ 6 * p.N⁻¹) * aP t) * (2 * Bc) *
              (4 * (8 ^ p.M * (4 * ΛS))) ^ m' * (Layer.rowG cw j * Rtop ^ j)) := by
          have hY : 0 ≤ 3 * cw ^ 6 * (2 * (6 * cw ^ 6 * p.N⁻¹) * aP t) * (2 * Bc) *
              (4 * (8 ^ p.M * (4 * ΛS))) ^ m' * (Layer.rowG cw j * Rtop ^ j) := by positivity
          calc _ = (((m' + 1 : ℕ) : ℝ) * 2 ^ (m' + 1)) * (3 * cw ^ 6 *
                (2 *
                  (p.N * (3 * cw ^ 6 * (↑l * ‖R.xiN t‖ * (p.N ^ 2 * ↑l ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹))) *
                  aP t) * (2 * Bc) *
                (4 * (8 ^ p.M * (4 * ΛS))) ^ m' * (Layer.rowG cw j * Rtop ^ j)) := by ring
            _ ≤ (((m' + 1 : ℕ) : ℝ) * 2 ^ (m' + 1)) *
                (3 * cw ^ 6 * (2 * (6 * cw ^ 6 * p.N⁻¹) * aP t) * (2 * Bc) *
                (4 * (8 ^ p.M * (4 * ΛS))) ^ m' * (Layer.rowG cw j * Rtop ^ j)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                gcongr
            _ ≤ _ := mul_le_mul_of_nonneg_right hm2 hY
        refine hX1.trans ?_
        have h144 : 144 * cw ^ 12 * Bc ≤
            (cw ^ k' * Real.log p.N ^ (cw ^ k')) * (cw ^ k' * Real.log p.N ^ (cw ^ k')) := by
          have h1 : 144 * cw ^ 12 ≤ Bc :=
            le_trans (mul_le_mul (by norm_num) (pow_le_pow_right₀ hcw1 (by norm_num))
            (pow_nonneg hcw0 12) (by norm_num)) hBcw
          exact mul_le_mul (h1.trans hBCc) hBCc hB0 hCc0
        have hpow : (4 : ℝ) ^ m' * (4 * (8 ^ p.M * (4 * ΛS))) ^ m' ≤
            (cw ^ k' * Real.log p.N ^ (cw ^ k') * ΛP) ^ m' := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h4ΛT m'
        have hΛPinv : ΛP⁻¹ * ΛP = 1 := inv_mul_cancel₀ (by positivity)
        calc (2 * 4 ^ m') * (3 * cw ^ 6 * (2 * (6 * cw ^ 6 * p.N⁻¹) * aP t) * (2 * Bc) *
              (4 * (8 ^ p.M * (4 * ΛS))) ^ m' * (Layer.rowG cw j * Rtop ^ j))
            = (144 * cw ^ 12 * Bc) * (p.N⁻¹ * aP t) *
              ((4 : ℝ) ^ m' * (4 * (8 ^ p.M * (4 * ΛS))) ^ m') *
                (Layer.rowG cw j * Rtop ^ j) := by ring
          _ ≤ ((cw ^ k' * Real.log p.N ^ (cw ^ k')) * (cw ^ k' * Real.log p.N ^ (cw ^ k'))) *
              (p.N⁻¹ * aP t) *
                (cw ^ k' * Real.log p.N ^ (cw ^ k') * ΛP) ^ m' *
                  (Layer.rowG (cw ^ k') j * (cw ^ k' * RP) ^ j) := by
              gcongr
          _ = _ := by
              rw [pow_succ]
              linear_combination (-((cw ^ k' * Real.log p.N ^ (cw ^ k')) *
                  (cw ^ k' * Real.log p.N ^ (cw ^ k')) *
                (p.N⁻¹ * aP t) * (cw ^ k' * Real.log p.N ^ (cw ^ k') * ΛP) ^ m' *
                (Layer.rowG (cw ^ k') j * (cw ^ k' * RP) ^ j))) * hΛPinv
      have hsplit2 : (cw ^ k' * Real.log p.N ^ (cw ^ k') * p.N⁻¹ * aP t * (ΛP⁻¹ + ΛP * p.N⁻¹)) *
          (cw ^ k' * Real.log p.N ^ (cw ^ k') * ΛP) ^ (m' + 1) *
            (Layer.rowG (cw ^ k') j * (cw ^ k' * RP) ^ j) =
          (cw ^ k' * Real.log p.N ^ (cw ^ k') * p.N⁻¹ * aP t * ΛP⁻¹) *
            (cw ^ k' * Real.log p.N ^ (cw ^ k') * ΛP) ^ (m' + 1) *
              (Layer.rowG (cw ^ k') j * (cw ^ k' * RP) ^ j) +
          (cw ^ k' * Real.log p.N ^ (cw ^ k') * p.N⁻¹ * aP t * (ΛP * p.N⁻¹)) *
            (cw ^ k' * Real.log p.N ^ (cw ^ k') * ΛP) ^ (m' + 1) *
              (Layer.rowG (cw ^ k') j * (cw ^ k' * RP) ^ j) := by ring
      rw [hsplit2]
      exact add_le_add hF hS
  · refine nodeRows_vM_recipe_ring_aux_rebase hcw1 hcwk (fun t ↦ ?_) (fun t ht ↦ ?_) (by positivity)
        h2ΛTCc hRtop0 hratek'
      le_rfl le_rfl hufr
    · have := haP t; have := hac0 t; positivity
    · have h := (habs t ht).2.2.2
      simp only [haφdef, hρrdef] at h ⊢
      have hapt := haP t
      calc 3 * cw ^ 6 * (aP t *
          (p.N * (3 * cw ^ 6 * (↑l * ‖R.xiN t‖ * (p.N ^ 2 * ↑l ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹))))
          ≤ 3 * cw ^ 6 * (aP t * (6 * cw ^ 6 * p.N⁻¹)) := by gcongr
        _ = (18 * cw ^ 12) * aP t * p.N⁻¹ := by ring
        _ ≤ cw ^ k' * Real.log p.N ^ (cw ^ k') * aP t * p.N⁻¹ := by
            have h1 : 18 * cw ^ 12 ≤ Bc :=
              le_trans (mul_le_mul (by norm_num) (pow_le_pow_right₀ hcw1 (by norm_num))
              (pow_nonneg hcw0 12) (by norm_num)) hBcw
            exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (h1.trans hBCc) hapt) hNinv0
        _ = _ := by ring

end Layer
end Ring
end EulerBlowup
