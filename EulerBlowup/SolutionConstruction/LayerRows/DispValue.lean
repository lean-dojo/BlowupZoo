/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.TimeRates.Shear.NodeShear.CrossTerm
import EulerBlowup.SolutionConstruction.LayerRows.JunkRatio.SegmentRows

public import EulerBlowup.SolutionConstruction.LayerRows.DispValue.LeadingPart

/-!
# Time rows of the layer velocity at the displaced site

Each component of the layer velocity `vLayer`, read at the displaced site, has time rows made of a
seed term, a term in the node rotation `Omega` and a small remainder
(`timeRows_vLayer_dispValue_ring`). The remainder `v(d) - v(0) - Dv(0) d` gets its rows from crude
`C^k` rows of the layer velocity on the disc of radius `8ρ`
(`timeRows_vLayer_dispValue_ring_s_tr_5_aux_dispRemClock`), and the closing arithmetic absorbs them
into `δ N^(-1+5β)`. The rows of the leading part and of the Taylor remainder along a path are in
`EulerBlowup.SolutionConstruction.LayerRows.DispValue.LeadingPart`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring.Tower
open PDE
variable {g : RingGeom} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- Crude `C^k` rows of the layer velocity on the disc of radius `8ρ`. -/
private theorem timeRows_vLayer_dispValue_ring_s_tr_5_aux_crudeBv (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (Q : ℕ) :
    ∃ CB : ℝ, 0 ≤ CB ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → Nprev ≤ L → 1 ≤ L →
      ∀ (t₁ : ℝ), B.tIn ≤ t₁ → t₁ < B.τ → ∀ (ρ : ℝ), 0 < ρ → 8 * ρ ≤ 3 * g.r₀ / 4 → ∀ (c : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Layer.vLayer Kop Pr p R Nprev χ₀ z.1 z.2 c)
        (Icc t₁ B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) ∧
      ∀ p' ≤ i + 1, ∀ k : ℕ, p' + k ≤ Q → ∀ t ∈ Icc t₁ B.τ,
        Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) k
            (fun x ↦ iteratedDerivWithin p' (fun s ↦
              Layer.vLayer Kop Pr p R Nprev χ₀ s x c) (Icc t₁ B.τ) t) ≤
          ENNReal.ofReal (CB * Real.log p.N ^ CB * L ^ p' * (B.nu κ p.N * p.thetaPark) *
            p.N ^ ((p' + k : ℕ) : ℝ)) := by
  obtain ⟨Nv, Cv, hCv0, hV⟩ := Layer.time_rates_vel_ring g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨Ns, hS⟩ := Layer.layer_jointSmooth_ring g Kop hK Pr β Cg χ₀ hχ
  set CB : ℝ := ∑ n ∈ Finset.range (Q + 1), Cv n
  have hCB0 : 0 ≤ CB := Finset.sum_nonneg fun n _ ↦ hCv0 n
  have hCvle : ∀ n ≤ Q, Cv n ≤ CB :=
    fun n hn ↦ Finset.single_le_sum (f := Cv) (fun m _ ↦ hCv0 m) (Finset.mem_range.2 (by omega))
  refine ⟨CB, hCB0, max (max Nv Ns) (Real.exp 1), ?_⟩
  intro p hpβ hpN κ B R K₄ Nprev hH hA i L hBg hNL hL1 t₁ ht₁ ht₁τ ρ _ hρr c
  have hNv : Nv ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hpN
  have hNs : Ns ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hpN
  have hNe : Real.exp 1 ≤ p.N := le_trans (le_max_right _ _) hpN
  have hNpos : 0 < p.N := p.N_pos
  have hlg1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hsm := (hS p hpβ hNs R K₄ Nprev hH hA).2.2.1 c
  have hsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁
  have hball : Metric.ball (0 : R2) (8 * ρ) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro x hx
    change -(3 * g.r₀ / 4) < x 1
    have h1 : ‖x‖ < 8 * ρ := by simpa using hx
    have h2 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; simpa using this
    have := (abs_lt.1 (lt_of_le_of_lt h2 h1)).1; linarith
  refine ⟨hsm.mono (prod_mono hsub le_rfl), fun p' hp' k hk t ht ↦ ?_⟩
  have hrow := hV p hpβ hNv R K₄ Nprev hH hA i L hBg hNL p' hp' k t (hsub ht) c
  set V := Layer.vLayer Kop Pr p R Nprev χ₀ with hVdef
  clear_value V
  have heq : ∀ x ∈ Metric.ball (0 : R2) (8 * ρ),
      iteratedDerivWithin p' (fun s ↦ V s x c) (Icc t₁ B.τ) t =
      iteratedDerivWithin p' (fun s ↦ V s x c) (Icc B.tIn B.τ) t := by
    intro x hx
    have hmaps : MapsTo (fun s : ℝ ↦ ((s, x) : ℝ × R2)) (Icc B.tIn B.τ)
        (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
      fun s hs ↦ Set.mk_mem_prod hs (hball hx)
    have hsl0 := ContDiffOn.comp (g := fun z : ℝ × R2 ↦ V z.1 z.2 c)
        (f := fun s : ℝ ↦ ((s, x) : ℝ × R2)) hsm
      (contDiffOn_id.prodMk contDiffOn_const) hmaps
    have hsl : ContDiffOn ℝ ∞ (fun s ↦ V s x c) (Icc B.tIn B.τ) := hsl0.congr (fun s _ ↦ rfl)
    exact iteratedDerivWithin_Icc_subset (f := fun s ↦ V s x c) (i := p')
        (x := t) ht₁τ ht₁ (le_refl B.τ) hsl ht
  suffices hfin : Cv (p' + k) * Real.log p.N ^ Cv (p' + k) * L ^ p' * B.nu κ p.N * p.thetaPark *
      p.N ^ ((p' + k : ℕ) : ℝ) ≤
      CB * Real.log p.N ^ CB * L ^ p' * (B.nu κ p.N * p.thetaPark) * p.N ^ ((p' + k : ℕ) : ℝ) by
    refine timeReg_layer_ampRows_ring_s_asm_2_aux_cnormOn_congr Metric.isOpen_ball heq ?_
      ((Analysis.cnormOn_mono_set hball k _).trans (hrow.trans (ENNReal.ofReal_le_ofReal hfin)))
    have h1 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
    have h2 : 0 < p.thetaPark := p.thetaPark_pos
    have : 0 ≤ Real.log p.N := by linarith
    positivity
  have hX : 0 ≤ B.nu κ p.N * p.thetaPark := by
    have h1 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
    have h2 : 0 < p.thetaPark := p.thetaPark_pos
    exact mul_nonneg h1 h2.le
  have hC : Cv (p' + k) ≤ CB := hCvle _ hk
  have hlg : Real.log p.N ^ Cv (p' + k) ≤ Real.log p.N ^ CB :=
    Real.rpow_le_rpow_of_exponent_le hlg1 hC
  calc Cv (p' + k) * Real.log p.N ^ Cv (p' + k) * L ^ p' * B.nu κ p.N * p.thetaPark * p.N ^
        ((p' + k : ℕ) : ℝ)
      = (Cv (p' + k) * Real.log p.N ^ Cv (p' + k)) *
        (L ^ p' * (B.nu κ p.N * p.thetaPark) * p.N ^ ((p' + k : ℕ) : ℝ)) := by ring
    _ ≤ (CB * Real.log p.N ^ CB) *
        (L ^ p' * (B.nu κ p.N * p.thetaPark) * p.N ^ ((p' + k : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hC hlg (Real.rpow_nonneg (by linarith) _) hCB0)
          (by positivity)
    _ = _ := by ring

/-- Arithmetic absorbing the remainder rows into `δ N^(-1+5β)`. -/
private theorem timeRows_vLayer_dispValue_ring_s_tr_5_aux_dispArith3 (β : ℝ) (hβ : 0 < β)
    (hβ1 : β ≤ 1 / 80) (i : ℕ)
    (Ca Cb Cc Ce Cg ρ : ℝ) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCc : 1 ≤ Cc) (hCe : 0 ≤ Ce)
    (hCg : 0 ≤ Cg) (hρ : 0 < ρ) :
    ∃ Nthr Cd : ℝ, 0 ≤ Cd ∧ ∀ (N : ℝ), Nthr ≤ N → ∀ (i0 : ℕ), i0 ≤ i + 1 →
      ∀ (δ Cδ Kw Cθ L X Wi M : ℝ), 0 ≤ δ → 0 ≤ Cδ →
      δ ≤ Cδ * N ^ (-(2 : ℝ) + 4 * β) * Real.log N ^ Cg →
      1 ≤ Kw → 1 ≤ Cθ → 1 ≤ L → 0 ≤ X → 0 ≤ Wi → L ^ i0 ≤ Cθ * Wi → 0 ≤ M →
      ((((4 * i + 16 : ℕ) : ℝ) + 1) * ∑ m ∈ Finset.Icc 2 (4 * i + 16),
          (2 ^ i0 * Kw) ^ (m + 2) *
            (Ca * Real.log N ^ Ca * Cθ * X * (Cc * N) ^ (m - 1)) * δ ^ m) * Wi +
        Ce * (1 + M) ^ i0 * (Cb * Real.log N ^ Cb * L ^ i0 * X * N ^
          (((i0 + (4 * i + 16) + 2 : ℕ)) : ℝ)) *
          ρ⁻¹ ^ (4 * i + 16 + 1) * δ ^ (4 * i + 16 + 1 - i0) ≤
      Cd * (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
        (δ * N ^ (-(1 : ℝ) + 5 * β)) * X * Wi := by
  set K : ℕ := 4 * i + 16 with hK
  obtain ⟨N1, hN1⟩ := Layer.polylog_absorb (Ca + 1) (Ca + Cg) β hβ
  obtain ⟨N2, hN2⟩ := Layer.polylog_absorb 1 Cg (1 - 4 * β) (by linarith)
  obtain ⟨N3, hN3⟩ := Layer.polylog_absorb 1 (Cb + Cg * K) 9 (by norm_num)
  set C1 : ℝ := ((K : ℝ) + 1) * K * (2 : ℝ) ^ ((i + 1) * (K + 2)) * Cc ^ K with hC1
  set C2 : ℝ := Ce * Cb * ρ⁻¹ ^ (K + 1) with hC2
  refine ⟨max (max N1 N2) (max N3 (Real.exp 1)), C1 + C2, by positivity, ?_⟩
  intro N hN i0 hi0 δ Cδ Kw Cθ L X Wi M hδ hCδ hδN hKw hCθ hL hX hWi hLW hM
  have hM1 : 1 ≤ 1 + M := by linarith
  have hN1' : N1 ≤ N := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hN
  have hN2' : N2 ≤ N := le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hN
  have hN3' : N3 ≤ N := le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hN
  have hNe : Real.exp 1 ≤ N := le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hN
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1le : 1 ≤ N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  have hlg1 : 1 ≤ Real.log N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hlg0 : 0 ≤ Real.log N := by linarith
  set lg := Real.log N
  have hε1 : N ^ (-(1 : ℝ) + 4 * β) * lg ^ Cg ≤ 1 := by
    have h := hN2 N hN2'
    rw [one_mul] at h
    have : N ^ (-(1 : ℝ) + 4 * β) * N ^ (1 - 4 * β) = 1 := by cas
    calc N ^ (-(1 : ℝ) + 4 * β) * lg ^ Cg ≤ N ^ (-(1 : ℝ) + 4 * β) * N ^ (1 - 4 * β) :=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hNpos.le _)
      _ = 1 := this
  have hNδ : N * δ ≤ Cδ * (N ^ (-(1 : ℝ) + 4 * β) * lg ^ Cg) := by
    have h1 : N * (Cδ * N ^ (-(2 : ℝ) + 4 * β) * lg ^ Cg) =
        Cδ * (N ^ (-(1 : ℝ) + 4 * β) * lg ^ Cg) := by
      have : N * N ^ (-(2 : ℝ) + 4 * β) = N ^ (-(1 : ℝ) + 4 * β) := by
        have h := Real.rpow_add hNpos 1 (-(2 : ℝ) + 4 * β)
        rw [Real.rpow_one] at h
        rw [← h]; congr 1; ring
      calc N * (Cδ * N ^ (-(2 : ℝ) + 4 * β) * lg ^ Cg) =
            Cδ * (N * N ^ (-(2 : ℝ) + 4 * β)) * lg ^ Cg := by ring
        _ = _ := by rw [this]; ring
    calc N * δ ≤ N * (Cδ * N ^ (-(2 : ℝ) + 4 * β) * lg ^ Cg) := mul_le_mul_of_nonneg_left hδN
          hNpos.le
      _ = _ := h1
  have hNδ' : N * δ ≤ 1 + Cδ := by
    calc N * δ ≤ Cδ * (N ^ (-(1 : ℝ) + 4 * β) * lg ^ Cg) := hNδ
      _ ≤ Cδ * 1 := mul_le_mul_of_nonneg_left hε1 hCδ
      _ ≤ 1 + Cδ := by linarith
  have hCδ1 : 1 ≤ 1 + Cδ := by linarith
  set ε : ℝ := N ^ (-(1 : ℝ) + 4 * β) * lg ^ Cg with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hNδε : N * δ ≤ (1 + Cδ) * ε := hNδ.trans (mul_le_mul_of_nonneg_right (by linarith) hε0)
  have hpow_m : ∀ m : ℕ, 2 ≤ m → m ≤ K → (Cc * N) ^ (m - 1) * δ ^ m ≤
      Cc ^ K * (1 + Cδ) ^ K * (δ * ε) := by
    intro m hm hmK
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    have hCcK : Cc ^ (m' + 1) ≤ Cc ^ K := pow_le_pow_right₀ hCc (by omega)
    have h1 : (N * δ) ^ (m' + 1) ≤ (1 + Cδ) ^ m' * ((1 + Cδ) * ε) := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hNδ' m') hNδε (by positivity)
          (by positivity)
    have h2 : (1 + Cδ) ^ m' * ((1 + Cδ) * ε) = (1 + Cδ) ^ (m' + 1) * ε := by ring
    have h3 : (1 + Cδ) ^ (m' + 1) ≤ (1 + Cδ) ^ K := pow_le_pow_right₀ hCδ1 (by omega)
    have e : (Cc * N) ^ (m' + 2 - 1) * δ ^ (m' + 2) = Cc ^ (m' + 1) * (N * δ) ^ (m' + 1) * δ := by
      cas
    rw [e]
    calc Cc ^ (m' + 1) * (N * δ) ^ (m' + 1) * δ ≤ Cc ^ K * ((1 + Cδ) ^ K * ε) * δ := by
          refine mul_le_mul_of_nonneg_right
              (mul_le_mul hCcK ((h1.trans (le_of_eq h2)).trans (mul_le_mul_of_nonneg_right h3 hε0))
                (by positivity) (by positivity)) hδ
      _ = _ := by ring
  have hKw2 : ∀ m : ℕ, m ≤ K → (2 ^ i0 * Kw) ^ (m + 2) ≤
      (2 : ℝ) ^ ((i + 1) * (K + 2)) * Kw ^ (K + 2) := by
    intro m hmK
    have h2i : (2 : ℝ) ^ i0 ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) hi0
    have h21 : (1 : ℝ) ≤ 2 ^ (i + 1) * Kw :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hKw
    calc (2 ^ i0 * Kw) ^ (m + 2) ≤ (2 ^ (i + 1) * Kw) ^ (m + 2) :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h2i (by linarith)) _
      _ ≤ (2 ^ (i + 1) * Kw) ^ (K + 2) := pow_le_pow_right₀ h21 (by omega)
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hsum : ∑ m ∈ Finset.Icc 2 K,
      (2 ^ i0 * Kw) ^ (m + 2) * (Ca * lg ^ Ca * Cθ * X * (Cc * N) ^ (m - 1)) * δ ^ m ≤
      (K : ℝ) * ((2 : ℝ) ^ ((i + 1) * (K + 2)) * Kw ^ (K + 2) * (Ca * lg ^ Ca * Cθ * X) *
        (Cc ^ K * (1 + Cδ) ^ K * (δ * ε))) := by
    have hterm : ∀ m ∈ Finset.Icc 2 K,
        (2 ^ i0 * Kw) ^ (m + 2) * (Ca * lg ^ Ca * Cθ * X * (Cc * N) ^ (m - 1)) * δ ^ m ≤
        (2 : ℝ) ^ ((i + 1) * (K + 2)) * Kw ^ (K + 2) * (Ca * lg ^ Ca * Cθ * X) *
          (Cc ^ K * (1 + Cδ) ^ K * (δ * ε)) := by
      intro m hm
      obtain ⟨hm1, hmK⟩ := Finset.mem_Icc.mp hm
      have hA0 : 0 ≤ Ca * lg ^ Ca * Cθ * X := by positivity
      calc (2 ^ i0 * Kw) ^ (m + 2) * (Ca * lg ^ Ca * Cθ * X * (Cc * N) ^ (m - 1)) * δ ^ m
          = (2 ^ i0 * Kw) ^ (m + 2) * (Ca * lg ^ Ca * Cθ * X) *
            ((Cc * N) ^ (m - 1) * δ ^ m) := by ring
        _ ≤ (2 : ℝ) ^ ((i + 1) * (K + 2)) * Kw ^ (K + 2) * (Ca * lg ^ Ca * Cθ * X) *
            (Cc ^ K * (1 + Cδ) ^ K * (δ * ε)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (hKw2 m hmK) hA0) (hpow_m m hm1 hmK)
                (by positivity) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hK1 : ((K + 1 - 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : K + 1 - 2 ≤ K)
    exact mul_le_mul_of_nonneg_right hK1 (by positivity)
  have hlgβ : Ca * lg ^ Ca * lg ^ Cg ≤ N ^ β := by
    have h := hN1 N hN1'
    rw [Real.rpow_add (by linarith : 0 < lg)] at h
    have : Ca * lg ^ Ca * lg ^ Cg ≤ (Ca + 1) * (lg ^ Ca * lg ^ Cg) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact this.trans h
  have hmain : (((K : ℝ)) + 1) * (∑ m ∈ Finset.Icc 2 K,
      (2 ^ i0 * Kw) ^ (m + 2) * (Ca * lg ^ Ca * Cθ * X * (Cc * N) ^ (m - 1)) * δ ^ m) * Wi
      ≤ C1 * (1 + Cδ) ^ (K + 1) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (K + 2) *
        (δ * N ^ (-(1 : ℝ) + 5 * β)) * X * Wi := by
    refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (by positivity)) hWi).trans ?_
    have hNβ : N ^ (-(1 : ℝ) + 4 * β) * N ^ β = N ^ (-(1 : ℝ) + 5 * β) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hCδK : (1 + Cδ) ^ K ≤ (1 + Cδ) ^ (K + 1) := pow_le_pow_right₀ hCδ1 (by omega)
    have hM1p : (1 : ℝ) ≤ (1 + M) ^ (i + 1) := one_le_pow₀ hM1
    have e1 : ((K : ℝ) + 1) *
        ((K : ℝ) * ((2 : ℝ) ^ ((i + 1) * (K + 2)) * Kw ^ (K + 2) * (Ca * lg ^ Ca * Cθ * X) *
        (Cc ^ K * (1 + Cδ) ^ K * (δ * ε)))) * Wi =
        C1 * (1 + Cδ) ^ K * 1 * Cθ * Kw ^ (K + 2) *
          (δ * (N ^ (-(1 : ℝ) + 4 * β) * (Ca * lg ^ Ca * lg ^ Cg))) * X * Wi := by
      ring
    rw [e1]
    have h2 : δ * (N ^ (-(1 : ℝ) + 4 * β) * (Ca * lg ^ Ca * lg ^ Cg)) ≤
        δ * N ^ (-(1 : ℝ) + 5 * β) := by
      rw [← hNβ]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlgβ (Real.rpow_nonneg hNpos.le _)) hδ
    calc C1 * (1 + Cδ) ^ K * 1 * Cθ * Kw ^ (K + 2) *
          (δ * (N ^ (-(1 : ℝ) + 4 * β) * (Ca * lg ^ Ca * lg ^ Cg))) * X * Wi
        ≤ C1 * (1 + Cδ) ^ K * 1 * Cθ * Kw ^ (K + 2) * (δ * N ^ (-(1 : ℝ) + 5 * β)) * X * Wi := by
          gcongr
      _ ≤ C1 * (1 + Cδ) ^ (K + 1) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (K + 2) *
          (δ * N ^ (-(1 : ℝ) + 5 * β)) * X * Wi := by
          gcongr
  have hrem : Ce * (1 + M) ^ i0 * (Cb * lg ^ Cb * L ^ i0 * X * N ^ (((i0 + K + 2 : ℕ)) : ℝ)) * ρ⁻¹ ^
      (K + 1) * δ ^ (K + 1 - i0) ≤
      C2 * (1 + Cδ) ^ (K + 1) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (K + 2) *
        (δ * N ^ (-(1 : ℝ) + 5 * β)) * X * Wi := by
    have hMi : (1 + M) ^ i0 ≤ (1 + M) ^ (i + 1) := pow_le_pow_right₀ hM1 hi0
    have hKi : K + 1 - i0 = (K - i0) + 1 := by omega
    rw [hKi, pow_succ]
    have hδK : δ ^ (K - i0) ≤
        (1 + Cδ) ^ K * lg ^ (Cg * K) * N ^ ((-(2 : ℝ) + 4 * β) * ((K - i0 : ℕ) : ℝ)) := by
      have h1 : δ ^ (K - i0) ≤ (Cδ * N ^ (-(2 : ℝ) + 4 * β) * lg ^ Cg) ^ (K - i0) :=
        pow_le_pow_left₀ hδ hδN _
      refine h1.trans ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (N ^ (-(2 : ℝ) + 4 * β)), ← Real.rpow_mul hNpos.le,
        ← Real.rpow_natCast (lg ^ Cg), ← Real.rpow_mul hlg0]
      have hA : Cδ ^ (K - i0) ≤ (1 + Cδ) ^ K :=
        (pow_le_pow_left₀ hCδ (by linarith) _).trans (pow_le_pow_right₀ hCδ1 (by omega))
      have hB : lg ^ (Cg * ((K - i0 : ℕ) : ℝ)) ≤ lg ^ (Cg * K) := by
        refine Real.rpow_le_rpow_of_exponent_le hlg1 (mul_le_mul_of_nonneg_left ?_ hCg)
        exact_mod_cast Nat.sub_le K i0
      calc Cδ ^ (K - i0) * N ^ ((-(2 : ℝ) + 4 * β) * ((K - i0 : ℕ) : ℝ)) * lg ^
            (Cg * ((K - i0 : ℕ) : ℝ))
          ≤ (1 + Cδ) ^ K * N ^ ((-(2 : ℝ) + 4 * β) * ((K - i0 : ℕ) : ℝ)) * lg ^ (Cg * K) := by
            gcongr
        _ = _ := by ring
    have hexp : N ^ (((i0 + K + 2 : ℕ)) : ℝ) * N ^ ((-(2 : ℝ) + 4 * β) * ((K - i0 : ℕ) : ℝ)) ≤
        N ^ (-(10 : ℝ)) := by
      rw [← Real.rpow_add hNpos]
      refine Real.rpow_le_rpow_of_exponent_le hN1le ?_
      have hKi0 : ((K - i0 : ℕ) : ℝ) = (K : ℝ) - i0 := by
        rw [Nat.cast_sub (by omega)]
      have hKr : (K : ℝ) = 4 * i + 16 := by rw [hK]; push_cast; ring
      have hi0r : (i0 : ℝ) ≤ i + 1 := by exact_mod_cast hi0
      have hKi0nn : (0 : ℝ) ≤ (K : ℝ) - i0 := by rw [hKr]; linarith
      have hb : (-(2 : ℝ) + 4 * β) * ((K : ℝ) - i0) ≤ (-(2 : ℝ) + 1 / 20) * ((K : ℝ) - i0) :=
        mul_le_mul_of_nonneg_right (by linarith) hKi0nn
      push_cast
      rw [hKi0]
      rw [hKr] at hb ⊢
      linarith
    have hlg9 : lg ^ (Cb + Cg * K) ≤ N ^ (9 : ℝ) := by have h := hN3 N hN3'; rwa [one_mul] at h
    calc Ce * (1 + M) ^ i0 * (Cb * lg ^ Cb * L ^ i0 * X * N ^ (((i0 + K + 2 : ℕ)) : ℝ)) * ρ⁻¹ ^
          (K + 1) * (δ ^ (K - i0) * δ)
        = (Ce * Cb * ρ⁻¹ ^ (K + 1) * X) * (1 + M) ^ i0 * (L ^ i0) *
          (lg ^ Cb * (N ^ (((i0 + K + 2 : ℕ)) : ℝ) * δ ^ (K - i0))) * δ := by ring
      _ ≤ (Ce * Cb * ρ⁻¹ ^ (K + 1) * X) * (1 + M) ^ (i + 1) * (Cθ * Wi) *
            (lg ^ Cb * (N ^ (((i0 + K + 2 : ℕ)) : ℝ) *
              ((1 + Cδ) ^ K * lg ^ (Cg * K) * N ^ ((-(2 : ℝ) + 4 * β) * ((K - i0 : ℕ) : ℝ))))) *
              δ := by
          gcongr
      _ = (Ce * Cb * ρ⁻¹ ^ (K + 1) * X) * (1 + M) ^ (i + 1) * (Cθ * Wi) *
          ((1 + Cδ) ^ K * (lg ^ Cb * lg ^ (Cg * K)) *
            (N ^ (((i0 + K + 2 : ℕ)) : ℝ) * N ^ ((-(2 : ℝ) + 4 * β) * ((K - i0 : ℕ) : ℝ)))) *
              δ := by ring
      _ ≤ (Ce * Cb * ρ⁻¹ ^ (K + 1) * X) * (1 + M) ^ (i + 1) * (Cθ * Wi) *
          ((1 + Cδ) ^ K * N ^ (9 : ℝ) * N ^ (-(10 : ℝ))) * δ := by
          rw [← Real.rpow_add (by linarith : 0 < lg)]
          gcongr
      _ = C2 * (1 + Cδ) ^ K * (1 + M) ^ (i + 1) * Cθ * 1 * (δ * (N ^ (9 : ℝ) * N ^ (-(10 : ℝ)))) *
          X * Wi := by rw [hC2]; ring
      _ ≤ C2 * (1 + Cδ) ^ (K + 1) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (K + 2) *
          (δ * N ^ (-(1 : ℝ) + 5 * β)) * X * Wi := by
          have hN9 : N ^ (9 : ℝ) * N ^ (-(10 : ℝ)) ≤ N ^ (-(1 : ℝ) + 5 * β) := by
            rw [← Real.rpow_add hNpos]; exact Real.rpow_le_rpow_of_exponent_le hN1le
                (by norm_num; linarith)
          have hKw1 : (1 : ℝ) ≤ Kw ^ (K + 2) := one_le_pow₀ hKw
          have hCδK : (1 + Cδ) ^ K ≤ (1 + Cδ) ^ (K + 1) := pow_le_pow_right₀ hCδ1 (by omega)
          gcongr
  have hK2 : K + 2 = 4 * i + 18 := by omega
  have hK1 : K + 1 = 4 * i + 17 := by omega
  rw [hK2, hK1] at hmain hrem
  calc _ ≤ C1 * (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
        (δ * N ^ (-(1 : ℝ) + 5 * β)) * X * Wi +
        C2 * (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
          (δ * N ^ (-(1 : ℝ) + 5 * β)) * X * Wi := add_le_add hmain hrem
    _ = (C1 + C2) * (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
        (δ * N ^ (-(1 : ℝ) + 5 * β)) * X * Wi := by ring

/-- Iterated derivatives within an interval only depend on values there. -/
private theorem timeRows_vLayer_dispValue_ring_s_tr_5_aux_idwCongr {n : ℕ} {f g : ℝ → ℝ} {a b x : ℝ}
    (hfg : ∀ s ∈ Icc a b, f s = g s) (hx : x ∈ Icc a b) : iteratedDerivWithin n g (Icc a b) x =
      iteratedDerivWithin n f (Icc a b) x :=
  iteratedDerivWithin_congr (fun s hs ↦ (hfg s hs).symm) hx

set_option maxHeartbeats 800000 in
-- 571138 heartbeats: 21 `positivity`, 16 `omega`, 16 `linarith`; 265-line proof, 28-line statement

/-- Rows of the remainder `v(d) - v(0) - Dv(0) d` of the layer velocity at the displaced site. -/
private theorem timeRows_vLayer_dispValue_ring_s_tr_5_aux_dispRemClock (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg Cg' : ℝ) (hCg : 0 ≤ Cg) (hCg' : 0 ≤ Cg') (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 80) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      4 * p.m0 + 3 * (4 * p.m0 + 16) + 21 ≤ 2 * p.M + 3 →
      (((4 * p.m0 + 16 : ℕ) : ℝ) + 1) * (2 * p.β) ≤ 1 - 2 * p.β →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ → 0 ≤ bbar →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (Lg : ℝ), 1 ≤ Lg → L + bbar * B.sigma κ ≤ Lg →
      ∀ (d : ℝ → R2) (δ δ₁ : ℝ), ContDiffOn ℝ ∞ d (Icc t₁ B.τ) →
      0 ≤ δ → δ ≤ min (1 / 8) (g.R₀ / 16) → (∀ s ∈ Icc t₁ B.τ, ‖d s‖ ≤ δ) →
      0 ≤ δ₁ → δ ≤ δ₁ → ∀ (Cδ : ℝ), 1 ≤ Cδ → δ₁ ≤ Cδ →
      δ₁ ≤ Cδ * (p.N ^ (-(2 : ℝ) + 4 * p.β) * p.gauge Cg') →
      (∀ a ≤ i + 1, ∀ s ∈ Icc t₁ B.τ, ‖iteratedDerivWithin a d (Icc t₁ B.τ) s‖ ≤ δ₁ * Lg ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ, ∀ k : Fin 2,
        |iteratedDerivWithin j' (fun s ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s (d s) k -
            Layer.vLayer Kop Pr p R Nprev χ₀ s 0 k -
            ((fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0) (d s)) k) (Icc t₁ B.τ) t| ≤
          Lg ^ j' * (C * (1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1) *
            (δ₁ * p.N ^ (-(1 : ℝ) + 5 * p.β)) * (B.nu κ p.N * p.thetaPark)) := by
  set m0 : ℕ := Tower.m0β β with hm0
  set Kx : ℕ := 4 * m0 + 16 with hKx
  set ρ : ℝ := min (1 / 8) (g.R₀ / 16) with hρ
  have hR0 := g.R₀_pos
  have hρpos : 0 < ρ := by rw [hρ]; exact lt_min (by norm_num) (by positivity)
  have hρ8 : ρ ≤ 1 / 8 := min_le_left _ _
  have hρR : ρ ≤ g.R₀ / 16 := min_le_right _ _
  obtain ⟨Cu, hCu1, Nu, hJ⟩ :=
    timeRows_vLayer_dispValue_ring_s_lit3_6_aux_jets2 g Kop hK Pr β Cg hCg χ₀ hχ Kx
  obtain ⟨CB, hCB0, NB, hBv⟩ :=
    timeRows_vLayer_dispValue_ring_s_tr_5_aux_crudeBv g Kop hK Pr β Cg hCg χ₀ hχ (5 * m0 + 18)
  choose Crem hCrem0 hSR using fun ij : ℕ × ℕ ↦
    timeRows_vLayer_dispValue_ring_s_tr_5_aux_siteRead2_clock (4 * ij.1 + 16) (min ij.2 (ij.1 + 1))
      (by have := min_le_right ij.2 (ij.1 + 1); omega) (by omega)
  set CeM : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.range (i + 2), Crem (i, j)
  have hCeM0 : ∀ i, 0 ≤ CeM i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hCrem0 _
  have hCeM : ∀ i j, j ≤ i + 1 → Crem (i, j) ≤ CeM i := fun i j hj ↦
    Finset.single_le_sum (f := fun j ↦ Crem (i, j)) (fun k _ ↦ hCrem0 _)
      (Finset.mem_range.2 (by omega))
  have hCu0 : 0 ≤ Cu := by linarith
  choose Nd Cd0 hCd0 hDA using fun i : ℕ ↦
      timeRows_vLayer_dispValue_ring_s_tr_5_aux_dispArith3 β hβ0 hβ1 i
    ((Cu + 1) ^ (i + 2)) (((m0 : ℝ) + 2) * CB) Cu (CeM i) Cg' ρ (by positivity) (by positivity) hCu1
      (hCeM0 i) hCg' hρpos
  set CdS : ℝ := ∑ i ∈ Finset.range (m0 + 1), Cd0 i
  have hCdS : ∀ i ≤ m0, Cd0 i ≤ CdS :=
    fun i hi ↦ Finset.single_le_sum (f := Cd0) (fun k _ ↦ hCd0 k) (Finset.mem_range.2 (by omega))
  have hCdS0 : 0 ≤ CdS := Finset.sum_nonneg fun k _ ↦ hCd0 k
  set NdS : ℝ := ∑ i ∈ Finset.range (m0 + 1), |Nd i|
  have hNdS : ∀ i ≤ m0, Nd i ≤ NdS := fun i hi ↦
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |Nd i|) (fun k _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (by omega)))
  refine ⟨1 + CdS, by linarith, max (max Nu NB) (max NdS (Real.exp 1)), ?_⟩
  intro p hpβ hpN κ Bg R K₄ Nprev hH hA i L hBg hi hNL hside1 hside2 t₁ bbar ht₁ ht₁τ hbbar hamp Lg
      hLg hLgdom d δ δ₁ hd _ hδρ hdsup
    hδ₁0 hδδ₁ Cδ hCδ1 hδ₁1 hδN hdrows j' hj' t ht k
  have hNu : Nu ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hpN
  have hNB : NB ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hpN
  have hNdS' : NdS ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hpN
  have hNe : Real.exp 1 ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hpN
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  have hlg1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hlg0 : 0 ≤ Real.log p.N := by linarith
  have hm0p : p.m0 = m0 := by simp [Layer.LayerParams.m0, Tower.m0β, hm0, hpβ]
  have him : i ≤ m0 := hm0p ▸ hi
  have hab : t₁ < Bg.τ := ht₁τ
  have hG := hH.gauge
  have hNprev0 : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : Bg.tIn ≤ t₁ := le_trans (le_add_of_nonneg_right (inv_pos.2 hNprev0).le) ht₁
  have hPL : K₄.P ≤ L := hBg.planar.P_le
  have hL1 : 1 ≤ L := K₄.P_one.trans hPL
  have hLg0 : 0 < Lg := by linarith
  set X : ℝ := Bg.nu κ p.N * p.thetaPark with hX
  have hX0 : 0 ≤ X := by
    have h1 : 0 ≤ Bg.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / Bg.Aflat); positivity
    have h2 : 0 < p.thetaPark := p.thetaPark_pos
    exact mul_nonneg h1 h2.le
  set K : ℕ := 4 * i + 16 with hKdef
  have hKKx : K ≤ Kx := by rw [hKdef, hKx]; omega
  have hρr : 8 * ρ ≤ 3 * g.r₀ / 4 := by have := g.R₀_le; have := g.four_le_r₀; linarith
  obtain ⟨hFsm, hBrows⟩ := hBv p hpβ hNB R K₄ Nprev hH hA i L hBg hNL hL1 t₁ ht₁' hab ρ hρpos hρr k
  have hFall : ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Layer.vLayer Kop Pr p R Nprev χ₀ z.1 z.2 c)
      (Icc t₁ Bg.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
    fun c ↦ (hBv p hpβ hNB R K₄ Nprev hH hA i L hBg hNL hL1 t₁ ht₁' hab ρ hρpos hρr c).1
  have hJ' := hJ p hpβ hNu R K₄ Nprev hH hA i L hBg hPL (by rw [hm0p]; exact him) hNL
    (by simpa [hKx, ← hm0p] using hside1) (by simpa [hKx, ← hm0p, hpβ] using hside2) t₁
      bbar ht₁ hab hamp k
  set V := Layer.vLayer Kop Pr p R Nprev χ₀ with hVdef
  clear_value V
  have hU : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    have hc : Continuous fun x : R2 ↦ x 1 := by fun_prop
    exact isOpen_lt continuous_const hc
  have hballU : Metric.closedBall (0 : R2) (9 * ρ) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans (RingGeom.closedBall_two_R₀_subset g)
  obtain ⟨Ft, hFt, hagree, hjetEq, hrowT⟩ :=
    timeReg_layer_ampRows_ring_s_asm_2_aux_globalise _ hU ρ hρpos hballU
    (fun s x ↦ V s x k) hFsm
  have hball17 : ∀ s ∈ Icc t₁ Bg.τ, d s ∈ Metric.ball (0 : R2) (17 * ρ / 2) := fun s hs ↦ by
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt
        ((hdsup s hs).trans hδρ) (by linarith)
  have hfun : ∀ s ∈ Icc t₁ Bg.τ, Ft s (d s) - Analysis.taylorTrunc 1 (Ft s) (d s) =
      V s (d s) k - V s 0 k - ((fderiv ℝ (V s) 0) (d s)) k := by
    intro s hs
    rw [timeRows_vLayer_dispValue_ring_s_tr_5_aux_taylorTrunc_one, hagree s _ (hball17 s hs),
      hagree s _ (Metric.mem_ball_self (by positivity))]
    have hloc : (Ft s) =ᶠ[𝓝 0] (fun x ↦ V s x k) :=
      Filter.eventuallyEq_of_mem
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : (0 : ℝ) < 17 * ρ / 2)))
        (fun x hx ↦ hagree s x hx)
    rw [hloc.fderiv_eq]
    have hVs : DifferentiableAt ℝ (V s) 0 := by
      have h0U : (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) :=
        hballU (Metric.mem_closedBall_self (by positivity))
      have hslice : ∀ c, ContDiffOn ℝ ∞ (fun x ↦ V s x c)
          (Ring3D.halfPlane (3 * g.r₀ / 4)) := fun c ↦
        (hFall c).comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx ↦ ⟨hs, hx⟩)
      rw [show V s = fun x ↦ V s x from rfl, differentiableAt_euclidean]
      exact fun c ↦ ((hslice c).differentiableOn (by simp)).differentiableAt (hU.mem_nhds h0U)
    have h1 : fderiv ℝ (fun x ↦ V s x k) 0 = (EuclideanSpace.proj k).comp (fderiv ℝ (V s) 0) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (0 : R2) hVs.hasFDerivAt).fderiv
    rw [h1]; rfl
  rw [timeRows_vLayer_dispValue_ring_s_tr_5_aux_idwCongr hfun ht]
  have hCδ0 : 0 ≤ Cδ := by linarith
  have hRHS0 : 0 ≤ Lg ^ j' * ((1 + CdS) * (1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1) *
      (δ₁ * p.N ^ (-(1 : ℝ) + 5 * p.β)) * X) := by positivity
  rcases eq_or_lt_of_le hδ₁0 with hz | hδ₁pos
  · have hd0 : ∀ s ∈ Icc t₁ Bg.τ, d s = 0 := fun s hs ↦ by
      have := hdsup s hs; rw [← hz] at hδδ₁; exact norm_le_zero_iff.1 (this.trans hδδ₁)
    have e : iteratedDerivWithin j' (fun s ↦ Ft s (d s) - Analysis.taylorTrunc 1 (Ft s) (d s))
        (Icc t₁ Bg.τ) t =
        iteratedDerivWithin j' (fun _ ↦ (0 : ℝ)) (Icc t₁ Bg.τ) t := by
      refine iteratedDerivWithin_congr (fun s hs ↦ ?_) ht
      rw [hfun s hs]; simp only [hd0 s hs, map_zero, PiLp.zero_apply, sub_self]
    rw [e, iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_fun_zero]
    simpa using hRHS0
  set δu : ℝ := min ρ δ₁ with hδu
  have hδupos : 0 < δu := lt_min hρpos hδ₁pos
  have hδuρ : δu ≤ ρ := min_le_left _ _
  have hδuδ₁ : δu ≤ δ₁ := min_le_right _ _
  have hdsupu : ∀ s ∈ Icc t₁ Bg.τ, ‖d s‖ ≤ δu :=
    fun s hs ↦ le_min ((hdsup s hs).trans hδρ) ((hdsup s hs).trans hδδ₁)
  set Ca : ℝ := (Cu + 1) ^ (i + 2) with hCa
  set A : ℕ → ℝ := fun m ↦ Ca * Real.log p.N ^ Ca * 1 * X * (Cu * p.N) ^ (m - 1) with hAdef
  have hA0 : ∀ m, 0 ≤ A m := fun m ↦ by rw [hAdef]; positivity
  have hPf1 : 1 ≤ Cu * Real.log p.N ^ Cu :=
    one_le_mul_of_one_le_of_one_le hCu1 (Real.one_le_rpow hlg1 hCu0)
  have hjet : ∀ p' q : ℕ, 2 ≤ p' + q → p' + q ≤ K → ∀ l ≤ j', ∀ s ∈ Icc t₁ Bg.τ,
      |iteratedDerivWithin l (fun s ↦ Analysis.mixedPartial p' q (Ft s) 0) (Icc t₁ Bg.τ) s| ≤
          A (p' + q) * Lg ^ l := by
    intro p' q h2 hK' l hl s hs
    set w : List (Fin 2) := List.replicate p' 0 ++ List.replicate q 1 with hw
    have hlen : w.length = p' + q := by simp [hw]
    have e : ∀ s' ∈ Icc t₁ Bg.τ, iteratedPartialDeriv w (fun x ↦ V s' x k) 0 =
        Analysis.mixedPartial p' q (Ft s') 0 := fun s' hs' ↦ by
      unfold Analysis.mixedPartial; exact (hjetEq s' hs' _).symm
    rw [timeRows_vLayer_dispValue_ring_s_tr_5_aux_idwCongr e hs]
    have h := (hJ' w (by omega) (by omega)).2 l (by omega) s hs
    rw [hlen] at h
    refine h.trans ?_
    have hrate : ((Cu * Real.log p.N ^ Cu) * (L + bbar * Bg.sigma κ)) ^ l ≤
        (Cu * Real.log p.N ^ Cu) ^ (i + 1) * Lg ^ l := by
      rw [mul_pow]
      have hσ : 0 ≤ Bg.sigma κ := Real.sqrt_nonneg _
      have h0 : 0 ≤ L + bbar * Bg.sigma κ := by positivity
      exact mul_le_mul (pow_le_pow_right₀ hPf1 (by omega)) (pow_le_pow_left₀ h0 hLgdom l)
          (pow_nonneg h0 _) (by positivity)
    have hCa1 : Cu * (Cu * Real.log p.N ^ Cu) ^ (i + 1) * Real.log p.N ^ Cu ≤
        Ca * Real.log p.N ^ Ca := by
      have e1 : Cu * (Cu * Real.log p.N ^ Cu) ^ (i + 1) * Real.log p.N ^ Cu =
          Cu ^ (i + 2) * Real.log p.N ^ (Cu * ((i : ℝ) + 2)) := by
        rw [mul_pow, ← Real.rpow_natCast (Real.log p.N ^ Cu), ← Real.rpow_mul hlg0]
        rw [show Cu ^ (i + 2) = Cu * Cu ^ (i + 1) by ring, show Cu * ((i : ℝ) + 2) =
            Cu * ((i + 1 : ℕ) : ℝ) + Cu by push_cast; ring,
          Real.rpow_add (by linarith)]
        ring
      rw [e1, hCa]
      have h1 : Cu ^ (i + 2) ≤ (Cu + 1) ^ (i + 2) := pow_le_pow_left₀ hCu0 (by linarith) _
      have h2 : Cu * ((i : ℝ) + 2) ≤ (Cu + 1) ^ (i + 2) := by
        have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ Cu by linarith) (i + 2)
        have : (1 : ℝ) + ((i + 2 : ℕ) : ℝ) * Cu ≤ (1 + Cu) ^ (i + 2) := hb
        push_cast at this
        rw [add_comm Cu 1]; nlinarith
      exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlg1 h2) (by positivity) (by positivity)
    calc Cu * Real.log p.N ^ Cu * ((Cu * Real.log p.N ^ Cu) * (L + bbar * Bg.sigma κ)) ^ l *
          (Cu * p.N) ^ (p' + q - 1) * X
        ≤ Cu * Real.log p.N ^ Cu * ((Cu * Real.log p.N ^ Cu) ^ (i + 1) * Lg ^ l) * (Cu * p.N) ^
          (p' + q - 1) * X := by gcongr
      _ = (Cu * (Cu * Real.log p.N ^ Cu) ^ (i + 1) * Real.log p.N ^ Cu) * X * (Cu * p.N) ^
          (p' + q - 1) * Lg ^ l := by ring
      _ ≤ (Ca * Real.log p.N ^ Ca) * X * (Cu * p.N) ^ (p' + q - 1) * Lg ^ l := by gcongr
      _ = A (p' + q) * Lg ^ l := by rw [hAdef]; ring
  set Bc : ℕ → ℝ := fun p' ↦ CB * Real.log p.N ^ CB * X * p.N ^ ((p' + (K + 1) : ℕ) : ℝ) with hBc
  have hBc0 : ∀ p', 0 ≤ Bc p' := fun p' ↦ by rw [hBc]; positivity
  have hBrowT : ∀ p' ≤ j', ∀ k' ≤ K + 1, ∀ t' ∈ Icc t₁ Bg.τ,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) k' (fun x ↦
        iteratedDerivWithin p' (fun s ↦ Ft s x) (Icc t₁ Bg.τ) t') ≤
        ENNReal.ofReal (Bc p' * Lg ^ p') := by
    intro p' hp' k' hk' t' ht'
    refine hrowT p' k' t' (Bc p' * Lg ^ p') (by have := hBc0 p'; positivity) ht'
      ((hBrows p' (by omega) k' (by omega) t' ht').trans (ENNReal.ofReal_le_ofReal ?_))
    rw [hBc]
    have hpow : p.N ^ ((p' + k' : ℕ) : ℝ) ≤ p.N ^ ((p' + (K + 1) : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast (by omega : p' + k' ≤ p' + (K + 1)))
    have hLp : L ^ p' ≤ Lg ^ p' :=
      pow_le_pow_left₀ (by linarith)
          (by have hσ : 0 ≤ Bg.sigma κ := Real.sqrt_nonneg _; nlinarith) _
    calc CB * Real.log p.N ^ CB * L ^ p' * (Bg.nu κ p.N * p.thetaPark) * p.N ^ ((p' + k' : ℕ) : ℝ)
        ≤ CB * Real.log p.N ^ CB * Lg ^ p' * (Bg.nu κ p.N * p.thetaPark) * p.N ^
          ((p' + (K + 1) : ℕ) : ℝ) := by gcongr
      _ = CB * Real.log p.N ^ CB * X * p.N ^ ((p' + (K + 1) : ℕ) : ℝ) * Lg ^ p' := by rw [hX]; ring
  have hE := hSR (i, j') hab Ft hFt Lg hLg ρ hρpos (by linarith) d hd δu hδupos hδuρ hdsupu δ₁ Cδ
      hδuδ₁ hCδ1 hδ₁1
    (fun l _ hl s hs ↦ hdrows l (by have := min_le_right j' (i + 1); omega) s hs) A hA0
    (by simpa only [min_eq_left hj'] using hjet) Bc hBc0
      (by simpa only [min_eq_left hj'] using hBrowT) j' (by simp [min_eq_left hj']) t ht
  simp only [min_eq_left hj'] at hE
  refine hE.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hLg0.le _))
  have hNd : Nd i ≤ p.N := (hNdS i him).trans hNdS'
  set RB : ℝ := ((m0 : ℝ) + 2) * CB * Real.log p.N ^ (((m0 : ℝ) + 2) * CB) * X * p.N ^
      (((j' + K + 2 : ℕ)) : ℝ) with hRB
  have hsumB : ∑ p' ∈ Finset.range (j' + 1), Bc p' ≤ RB := by
    have hterm : ∀ p' ∈ Finset.range (j' + 1), Bc p' ≤ CB * Real.log p.N ^ (((m0 : ℝ) + 2) * CB) *
        X * p.N ^ (((j' + K + 2 : ℕ)) : ℝ) := by
      intro p' hp'
      have hp'' := Finset.mem_range.1 hp'
      rw [hBc]
      have h1 : Real.log p.N ^ CB ≤ Real.log p.N ^ (((m0 : ℝ) + 2) * CB) :=
        Real.rpow_le_rpow_of_exponent_le hlg1 (by nlinarith)
      have h2 : p.N ^ ((p' + (K + 1) : ℕ) : ℝ) ≤ p.N ^ (((j' + K + 2 : ℕ)) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1
          (by exact_mod_cast (by omega : p' + (K + 1) ≤ j' + K + 2))
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCB0) hX0) h2
          (by positivity) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hRB]
    have hj1 : ((j' + 1 : ℕ) : ℝ) ≤ (m0 : ℝ) + 2 := by
      exact_mod_cast (show j' + 1 ≤ m0 + 2 by omega)
    have h0 : 0 ≤ CB * Real.log p.N ^ (((m0 : ℝ) + 2) * CB) * X * p.N ^
        (((j' + K + 2 : ℕ)) : ℝ) := by positivity
    calc ((j' + 1 : ℕ) : ℝ) * (CB * Real.log p.N ^ (((m0 : ℝ) + 2) * CB) * X * p.N ^
        (((j' + K + 2 : ℕ)) : ℝ))
        ≤ ((m0 : ℝ) + 2) * (CB * Real.log p.N ^ (((m0 : ℝ) + 2) * CB) * X * p.N ^
          (((j' + K + 2 : ℕ)) : ℝ)) :=
          mul_le_mul_of_nonneg_right hj1 h0
      _ = _ := by ring
  have hgauge : p.gauge Cg' = Real.log p.N ^ Cg' := rfl
  have hδN' : δ₁ ≤ Cδ * p.N ^ (-(2 : ℝ) + 4 * β) * Real.log p.N ^ Cg' := by
    rw [hgauge, ← mul_assoc, hpβ] at hδN; exact hδN
  have hD := hDA i p.N hNd j' hj' δ₁ Cδ 1 1 1 X 1 Cδ hδ₁0 (by linarith) hδN' le_rfl le_rfl le_rfl
      hX0 zero_le_one (by rw [one_pow, one_mul]) hCδ0
  rw [← hKdef] at hD
  simp only [mul_one, one_pow] at hD
  have hpolyEq : ((K : ℝ) + 1) * ∑ m ∈ Finset.Icc 2 K, (2 ^ j') ^ (m + 2) * A m * δ₁ ^ m =
      ((K : ℝ) + 1) * ∑ m ∈ Finset.Icc 2 K,
        (2 ^ j') ^ (m + 2) * (Ca * Real.log p.N ^ Ca * X * (Cu * p.N) ^ (m - 1)) * δ₁ ^ m := by
    cas
  have hremLe : Crem (i, j') * (1 + Cδ) ^ j' * (∑ p' ∈ Finset.range (j' + 1), Bc p') * ρ⁻¹ ^
      (K + 1) * δ₁ ^ (K + 1 - j') ≤
      CeM i * (1 + Cδ) ^ j' * RB * ρ⁻¹ ^ (K + 1) * δ₁ ^ (K + 1 - j') := by
    have hρi : 0 ≤ ρ⁻¹ ^ (K + 1) := pow_nonneg (inv_nonneg.2 hρpos.le) _
    have hB' : 0 ≤ ∑ p' ∈ Finset.range (j' + 1), Bc p' := Finset.sum_nonneg fun p' _ ↦ hBc0 p'
    have h1 : Crem (i, j') * (1 + Cδ) ^ j' * (∑ p' ∈ Finset.range (j' + 1), Bc p') ≤
        CeM i * (1 + Cδ) ^ j' * RB :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hCeM i j' hj') (by positivity)) hsumB hB'
        (by have := hCeM0 i; positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hρi) (pow_nonneg hδ₁0 _)
  have hfin := (add_le_add (le_of_eq hpolyEq) hremLe).trans (by
    have h := hD
    simp only [hRB] at h ⊢
    push_cast at h ⊢
    exact h)
  refine hfin.trans ?_
  have hCd : Cd0 i ≤ 1 + CdS := (hCdS i him).trans (by linarith)
  rw [hpβ]
  have hrest : 0 ≤ (1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1) * (δ₁ * p.N ^ (-(1 : ℝ) + 5 * β)) *
      X := by positivity
  calc Cd0 i * (1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1) * (δ₁ * p.N ^ (-(1 : ℝ) + 5 * β)) * X
      = Cd0 i * ((1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1) *
        (δ₁ * p.N ^ (-(1 : ℝ) + 5 * β)) * X) := by ring
    _ ≤ (1 + CdS) * ((1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1) *
        (δ₁ * p.N ^ (-(1 : ℝ) + 5 * β)) * X) := mul_le_mul_of_nonneg_right hCd hrest
    _ = _ := by ring

/-- The derivative at 0 of the layer velocity is smooth in time. -/
private theorem timeRows_vLayer_dispValue_ring_s_tr_5_aux_fderiv0_smooth (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (t₁ : ℝ), B.tIn ≤ t₁ → t₁ < B.τ →
        ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0) (Icc t₁ B.τ) := by
  obtain ⟨Ns, hS⟩ := Layer.layer_jointSmooth_ring g Kop hK Pr β Cg χ₀ hχ
  refine ⟨Ns, fun p hpβ hpN κ B R K₄ Nprev hH hA t₁ ht₁ _ ↦ ?_⟩
  have hsm := (hS p hpβ hpN R K₄ Nprev hH hA).2.2.1
  set U : Set R2 := Ring3D.halfPlane (3 * g.r₀ / 4)
  set V := Layer.vLayer Kop Pr p R Nprev χ₀ with hVdef
  clear_value V
  have hU : IsOpen U := by
    have hc : Continuous fun x : R2 ↦ x 1 := by fun_prop
    exact isOpen_lt continuous_const hc
  have h0U : (0 : R2) ∈ U := by
    change -(3 * g.r₀ / 4) < (0 : R2) 1
    have := g.r₀_pos; simp; linarith
  have hsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁
  have hJ : ContDiffOn ℝ ∞ (Function.uncurry V) (Icc t₁ B.τ ×ˢ U) := by
    have h : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ V z.1 z.2) (Icc t₁ B.τ ×ˢ U) :=
      contDiffOn_euclidean.2 fun i ↦ (hsm i).mono (prod_mono hsub le_rfl)
    exact h
  have hcongr : ∀ s ∈ Icc t₁ B.τ, fderivWithin ℝ (V s) U 0 = fderiv ℝ (V s) 0 :=
    fun s _ ↦ fderivWithin_of_mem_nhds (hU.mem_nhds h0U)
  refine ContDiffOn.congr (f := fun s ↦ fderivWithin ℝ (V s) U 0) ?_ (fun s hs ↦ (hcongr s hs).symm)
  intro s₀ hs₀
  have hins : insert s₀ (Icc t₁ B.τ) = Icc t₁ B.τ := insert_eq_of_mem hs₀
  have hf : ContDiffWithinAt ℝ ∞ (Function.uncurry V) (insert s₀ (Icc t₁ B.τ) ×ˢ U) (s₀,
      (fun _ : ℝ ↦ (0 : R2)) s₀) := by
    rw [hins]; exact hJ (s₀, 0) ⟨hs₀, h0U⟩
  have hg : ContDiffWithinAt ℝ ∞ (fun _ : ℝ ↦ (0 : R2)) (Icc t₁ B.τ) s₀ := contDiffWithinAt_const
  have ht : ∀ᶠ s in 𝓝[insert s₀ (Icc t₁ B.τ)] s₀,
      UniqueDiffWithinAt ℝ U ((fun _ : ℝ ↦ (0 : R2)) s) :=
    Filter.Eventually.of_forall fun _ ↦ hU.uniqueDiffWithinAt h0U
  have hgt : U ∈ 𝓝[(fun _ : ℝ ↦ (0 : R2)) '' (Icc t₁ B.τ)] ((fun _ : ℝ ↦ (0 : R2)) s₀) :=
    mem_nhdsWithin_of_mem_nhds (hU.mem_nhds h0U)
  exact hf.fderivWithin'' hg ht (by simp) hgt

/-- The layer velocity components at the displaced site and at 0 are smooth in time. -/
private theorem timeRows_vLayer_dispValue_ring_s_tr_5_aux_dispRead_smooth (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (t₁ : ℝ), B.tIn ≤ t₁ → t₁ < B.τ →
      ∀ (d : ℝ → R2), ContDiffOn ℝ ∞ d (Icc t₁ B.τ) → (∀ s ∈ Icc t₁ B.τ, ‖d s‖ ≤ g.R₀ / 8) →
      ∀ k : Fin 2,
        ContDiffOn ℝ ∞ (fun s ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s (d s) k) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s 0 k) (Icc t₁ B.τ) := by
  obtain ⟨Ns, hS⟩ := Layer.layer_jointSmooth_ring g Kop hK Pr β Cg χ₀ hχ
  refine ⟨Ns, fun p hpβ hpN κ B R K₄ Nprev hH hA t₁ ht₁ _ d hd hdsup k ↦ ?_⟩
  have hsm := (hS p hpβ hpN R K₄ Nprev hH hA).2.2.1 k
  set V := Layer.vLayer Kop Pr p R Nprev χ₀ with hVdef
  clear_value V
  have hsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁
  have hmem : ∀ x : R2, ‖x‖ ≤ g.R₀ / 8 → x ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro x hx
    change -(3 * g.r₀ / 4) < x 1
    have h2 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; simpa using this
    have := (abs_le.1 (h2.trans hx)).1; have := g.R₀_le; have := g.R₀_pos; linarith
  refine ⟨hsm.comp (contDiffOn_id.prodMk hd) (fun s hs ↦ ⟨hsub hs, hmem _ (hdsup s hs)⟩),
    hsm.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦
      ⟨hsub hs, hmem _ (by have := g.R₀_pos; simp only [norm_zero, ge_iff_le]; positivity)⟩)⟩

/-- `m0 · 8β ≤ 1 - 80β`. -/
private theorem timeRows_vLayer_dispValue_ring_s_unq_4_aux_m0_bound (p : Layer.LayerParams) :
    (p.m0 : ℝ) * (8 * p.β) ≤ 1 - 80 * p.β := by
  have hβ := p.β_pos
  have hβle := p.β_le
  have h8 : 0 < 8 * p.β := by positivity
  unfold Layer.LayerParams.m0
  by_cases h10 : 10 ≤ Nat.floor (1 / (8 * p.β))
  · rw [Nat.cast_sub h10]
    have hfl : (Nat.floor (1 / (8 * p.β)) : ℝ) ≤ 1 / (8 * p.β) := Nat.floor_le (by positivity)
    have h1 : ((Nat.floor (1 / (8 * p.β)) : ℝ) - (10 : ℕ)) * (8 * p.β) ≤
        (1 / (8 * p.β) - 10) * (8 * p.β) :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) h8.le
    have h2 : (1 / (8 * p.β) - 10) * (8 * p.β) = 1 - 80 * p.β := by field_simp; ring
    linarith
  · push Not at h10
    rw [Nat.sub_eq_zero_of_le h10.le]; push_cast; linarith

/-- `4 m0 + 3 (4 m0 + 16) + 21 ≤ 2M + 3`. -/
private theorem timeRows_vLayer_dispValue_ring_s_unq_4_aux_sideKx1 :
    ∀ (β : ℝ) (p : Layer.LayerParams), p.β =
    β → 0 < β → β ≤ 1 / 80 →
    4 * p.m0 + 3 * (4 * p.m0 + 16) + 21 ≤ 2 * p.M + 3 := by
  intro β p hpβ hβ hβle
  have hm := timeRows_vLayer_dispValue_ring_s_unq_4_aux_m0_bound p
  rw [hpβ] at hm
  have hm0 : (p.m0 : ℝ) ≤ 1 / (8 * β) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hM : 1 / β ^ 2 ≤ (p.M : ℝ) := by
    unfold Layer.LayerParams.M; rw [hpβ]; exact Nat.le_ceil _
  have hinv : 80 ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith
  have hM' : 80 * (1 / β) ≤ (p.M : ℝ) := by
    have : 1 / β ^ 2 = (1 / β) * (1 / β) := by rw [sq, one_div_mul_one_div]
    rw [this] at hM; nlinarith
  have hkey : (16 * p.m0 + 69 : ℝ) ≤ 2 * p.M + 3 := by
    have : (16 : ℝ) * p.m0 ≤ 2 * (1 / β) := by
      have := hm0; have h8 : 1 / (8 * β) = (1 / β) / 8 := by rw [div_div, mul_comm]
      rw [h8] at hm0; linarith
    linarith
  have : ((4 * p.m0 + 3 * (4 * p.m0 + 16) + 21 : ℕ) : ℝ) ≤ ((2 * p.M + 3 : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

/-- `(4 m0 + 17) 2β ≤ 1 - 2β`. -/
private theorem timeRows_vLayer_dispValue_ring_s_unq_4_aux_sideKx2 :
    ∀ (β : ℝ) (p : Layer.LayerParams), p.β =
    β → 0 < β → β ≤ 1 / 80 →
    (((4 * p.m0 + 16 : ℕ) : ℝ) + 1) * (2 * β) ≤ 1 - 2 * β := by
  intro β p hpβ hβ _
  have hm := timeRows_vLayer_dispValue_ring_s_unq_4_aux_m0_bound p
  rw [hpβ] at hm
  push_cast
  nlinarith

/-- `N N^(-13β/8) = N^(1-13β/8)` and `N N^(-1+5β) ≤ N^(1-13β/8)`. -/
private theorem timeRows_vLayer_dispValue_ring_s_for_2_aux_Npair (N β : ℝ) (hN : 1 ≤ N) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 80) :
    N * N ^ (-(13 / 8 * β)) = N ^ (1 - 13 / 8 * β) ∧ N * N ^ (-1 + 5 * β) ≤
      N ^ (1 - 13 / 8 * β) := by
  have hN0 : 0 < N := by linarith
  constructor
  · rw [← Real.rpow_one_add' hN0.le (ne_of_gt (by linarith))]; ring_nf
  · rw [← Real.rpow_one_add' hN0.le (ne_of_gt (by linarith))]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

/-- Closing arithmetic of the value rows, first form. -/
private theorem timeRows_vLayer_dispValue_ring_s_for_2_aux_closeA_v43
    (N β lgC D : ℝ) (hN : 1 ≤ N) (hlgC : 0 ≤ lgC) (hD : 2 ≤ D) (i j' : ℕ)
    (Lg X νθP δ₁ δN Ωabs Ωbar ξinv : ℝ)
    (hLg : 1 ≤ Lg) (hX0 : 0 ≤ X) (hνθP : 0 ≤ νθP) (hδ₁ : 0 ≤ δ₁) (hδN : 0 ≤ δN) (hΩabs : 0 ≤ Ωabs)
    (hΩbar : 0 ≤ Ωbar)
    (hξinv : 0 ≤ ξinv) (hX : X ≤ 32 * νθP)
    (K2 Ks1 Ks2 KE K1 : ℝ) (hKE0 : 0 ≤ KE)
    (hK2 : K2 ≤ lgC) (hKs1 : Ks1 ≤ lgC) (hKs2 : Ks2 ≤ lgC)
    (hKE : KE * 32 ≤ lgC * D ^ (5 * i + 20))
    (hK1 : K1 * N ^ (-1 + 5 * β) ≤ lgC * D ^ (5 * i + 20) * N ^ (-(13 / 8 * β)))
    (V2 V0 V1 : ℝ)
    (hV2 : V2 ≤ K2 * Lg ^ j' * X * N ^ (-2 + β))
    (hV0 : V0 ≤ Ks1 * Ωabs * ξinv * δN * Lg ^ j' + Ks2 * Ωbar * ξinv * δN *
      (if 1 ≤ j' then Lg ^ j' else 0) +
        KE * X * N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j')
    (hV1 : V1 ≤ K1 * (δ₁ * N ^ (-1 + 5 * β)) * νθP * Lg ^ j') :
    V2 + V0 + V1 ≤ Lg ^ j' * (lgC * X * N ^ (-2 + β) +
      lgC * (Ωabs + (if 1 ≤ j' then Ωbar else 0)) * ξinv * δN +
      lgC * D ^ (5 * i + 21) * (δ₁ * N ^ (-(13 / 8 * β))) * νθP) := by
  have hT1 : K2 * Lg ^ j' * X * N ^ (-2 + β) ≤ Lg ^ j' * (lgC * X * N ^ (-2 + β)) := by
    have h0 : 0 ≤ Lg ^ j' * X * N ^ (-2 + β) := by positivity
    calc K2 * Lg ^ j' * X * N ^ (-2 + β) = K2 * (Lg ^ j' * X * N ^ (-2 + β)) := by ring
      _ ≤ lgC * (Lg ^ j' * X * N ^ (-2 + β)) := mul_le_mul_of_nonneg_right hK2 h0
      _ = _ := by ring
  have hT2 : Ks1 * Ωabs * ξinv * δN * Lg ^ j' ≤ Lg ^ j' * (lgC * Ωabs * ξinv * δN) := by
    have h0 : 0 ≤ Ωabs * ξinv * δN * Lg ^ j' := by positivity
    calc Ks1 * Ωabs * ξinv * δN * Lg ^ j' = Ks1 * (Ωabs * ξinv * δN * Lg ^ j') := by ring
      _ ≤ lgC * (Ωabs * ξinv * δN * Lg ^ j') := mul_le_mul_of_nonneg_right hKs1 h0
      _ = _ := by ring
  have hT3 : Ks2 * Ωbar * ξinv * δN * (if 1 ≤ j' then Lg ^ j' else 0) ≤
      Lg ^ j' * (lgC * (if 1 ≤ j' then Ωbar else 0) * ξinv * δN) := by
    split_ifs with hj
    · have h0 : 0 ≤ Ωbar * ξinv * δN * Lg ^ j' := by positivity
      calc Ks2 * Ωbar * ξinv * δN * Lg ^ j' = Ks2 * (Ωbar * ξinv * δN * Lg ^ j') := by ring
        _ ≤ lgC * (Ωbar * ξinv * δN * Lg ^ j') := mul_le_mul_of_nonneg_right hKs2 h0
        _ = _ := by ring
    · simp
  have hEd : KE * X * N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j' ≤
      Lg ^ j' * (lgC * D ^ (5 * i + 20) * (δ₁ * N ^ (-(13 / 8 * β))) * νθP) := by
    have h0 : 0 ≤ N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j' := by positivity
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hKE0) h0
    calc KE * X * N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j' =
          KE * X * (N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j') := by ring
      _ ≤ KE * (32 * νθP) * (N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j') := h1
      _ = (KE * 32) * (νθP * (N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j')) := by ring
      _ ≤ (lgC * D ^ (5 * i + 20)) * (νθP * (N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j')) :=
        mul_le_mul_of_nonneg_right hKE (by positivity)
      _ = Lg ^ j' * (lgC * D ^ (5 * i + 20) * (δ₁ * N ^ (-(13 / 8 * β))) * νθP) := by ring
  have hV1' : K1 * (δ₁ * N ^ (-1 + 5 * β)) * νθP * Lg ^ j' ≤
      Lg ^ j' * (lgC * D ^ (5 * i + 20) * (δ₁ * N ^ (-(13 / 8 * β))) * νθP) := by
    calc K1 * (δ₁ * N ^ (-1 + 5 * β)) * νθP * Lg ^ j' =
          (K1 * N ^ (-1 + 5 * β)) * (δ₁ * νθP * Lg ^ j') := by ring
      _ ≤ (lgC * D ^ (5 * i + 20) * N ^ (-(13 / 8 * β))) * (δ₁ * νθP * Lg ^ j') :=
        mul_le_mul_of_nonneg_right hK1 (by positivity)
      _ = Lg ^ j' * (lgC * D ^ (5 * i + 20) * (δ₁ * N ^ (-(13 / 8 * β))) * νθP) := by ring
  have h2pow : D ^ (5 * i + 20) + D ^ (5 * i + 20) ≤ D ^ (5 * i + 21) := by
    have hD0 : 0 ≤ D := by linarith
    have hp : 0 ≤ D ^ (5 * i + 20) := pow_nonneg hD0 _
    calc D ^ (5 * i + 20) + D ^ (5 * i + 20) = 2 * D ^ (5 * i + 20) := by ring
      _ ≤ D * D ^ (5 * i + 20) := mul_le_mul_of_nonneg_right hD hp
      _ = D ^ (5 * i + 21) := by ring
  have hsum : Lg ^ j' * (lgC * D ^ (5 * i + 20) * (δ₁ * N ^ (-(13 / 8 * β))) * νθP) +
      Lg ^ j' * (lgC * D ^ (5 * i + 20) * (δ₁ * N ^ (-(13 / 8 * β))) * νθP) ≤
      Lg ^ j' * (lgC * D ^ (5 * i + 21) * (δ₁ * N ^ (-(13 / 8 * β))) * νθP) := by
    have h0 : 0 ≤ Lg ^ j' * (lgC * ((δ₁ * N ^ (-(13 / 8 * β))) * νθP)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left h2pow h0
    have e1 : Lg ^ j' * (lgC * D ^ (5 * i + 20) * (δ₁ * N ^ (-(13 / 8 * β))) * νθP) +
        Lg ^ j' * (lgC * D ^ (5 * i + 20) * (δ₁ * N ^ (-(13 / 8 * β))) * νθP) =
        Lg ^ j' * (lgC * ((δ₁ * N ^ (-(13 / 8 * β))) * νθP)) *
          (D ^ (5 * i + 20) + D ^ (5 * i + 20)) := by ring
    have e2 : Lg ^ j' * (lgC * D ^ (5 * i + 21) * (δ₁ * N ^ (-(13 / 8 * β))) * νθP) =
        Lg ^ j' * (lgC * ((δ₁ * N ^ (-(13 / 8 * β))) * νθP)) * D ^ (5 * i + 21) := by ring
    rw [e1, e2]; exact h1
  have htot : Lg ^ j' * (lgC * X * N ^ (-2 + β)) +
      (Lg ^ j' * (lgC * Ωabs * ξinv * δN) +
        Lg ^ j' * (lgC * (if 1 ≤ j' then Ωbar else 0) * ξinv * δN)) +
      Lg ^ j' * (lgC * D ^ (5 * i + 21) * (δ₁ * N ^ (-(13 / 8 * β))) * νθP) =
      Lg ^ j' * (lgC * X * N ^ (-2 + β) + lgC * (Ωabs + (if 1 ≤ j' then Ωbar else 0)) * ξinv * δN +
        lgC * D ^ (5 * i + 21) * (δ₁ * N ^ (-(13 / 8 * β))) * νθP) := by ring
  linarith [hV2, hV0, hV1, hT1, hT2, hT3, hEd, hV1', hsum, htot]

/-- Closing arithmetic of the value rows, second form. -/
private theorem timeRows_vLayer_dispValue_ring_s_for_2_aux_closeB_v43
    (N β lgC G D : ℝ) (hN : 1 ≤ N) (hβ : 0 < β) (hβ' : β ≤ 1 / 80) (hlgC : 0 ≤ lgC) (hG : 0 ≤ G)
    (hD : 2 ≤ D) (i j' : ℕ)
    (Lg X νθP δ₁ ξn : ℝ) (hLg : 1 ≤ Lg) (hX0 : 0 ≤ X) (hνθP : 0 ≤ νθP) (hδ₁ : 0 ≤ δ₁)
    (hX : X ≤ 32 * νθP) (hξ : ξn ≤ 0.65 * N * G)
    (K0b K1p : ℝ) (hK0b0 : 0 ≤ K0b) (hK1p0 : 0 ≤ K1p)
    (hK0b : 21 * K0b * G ≤ lgC * D ^ (5 * i + 20)) (hK1p : K1p * G ≤ lgC * D ^ (5 * i + 20))
    (V0 V1 : ℝ)
    (hV0 : V0 ≤ K0b * ξn * X * N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j')
    (hV1 : V1 ≤ K1p * ξn * (δ₁ * N ^ (-1 + 5 * β)) * νθP * Lg ^ j') :
    V0 + V1 ≤ Lg ^ j' * (lgC * D ^ (5 * i + 21) * (δ₁ * N ^ (1 - 13 / 8 * β)) * νθP) := by
  have hN0 : 0 < N := by linarith
  obtain ⟨hN13, hN5⟩ := timeRows_vLayer_dispValue_ring_s_for_2_aux_Npair N β hN hβ hβ'
  have hNd : 0 ≤ N ^ (-1 + 5 * β) := Real.rpow_nonneg hN0.le _
  have hNe : 0 ≤ N ^ (1 - 13 / 8 * β) := Real.rpow_nonneg hN0.le _
  set T : ℝ := Lg ^ j' * (lgC * D ^ (5 * i + 20) * (δ₁ * N ^ (1 - 13 / 8 * β)) * νθP) with hT
  have hV0' : K0b * ξn * X * N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j' ≤ T := by
    have hξX : ξn * X ≤ (0.65 * N * G) * (32 * νθP) := mul_le_mul hξ hX hX0 (by positivity)
    have h1 : K0b * ξn * X * N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j' ≤
        K0b * ((0.65 * N * G) * (32 * νθP)) * N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j' := by
      have h0 : 0 ≤ N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j' := by positivity
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξX hK0b0) h0
      calc K0b * ξn * X * N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j' =
            K0b * (ξn * X) * (N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j') := by ring
        _ ≤ K0b * ((0.65 * N * G) * (32 * νθP)) * (N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j') := h1
        _ = _ := by ring
    refine h1.trans ?_
    have h2 : K0b * ((0.65 * N * G) * (32 * νθP)) * N ^ (-(13 / 8 * β)) * δ₁ * Lg ^ j' =
        (20.8 * K0b * G) * ((N * N ^ (-(13 / 8 * β))) * νθP * δ₁ * Lg ^ j') := by ring
    rw [h2, hN13, hT]
    have h3 : 20.8 * K0b * G ≤ lgC * D ^ (5 * i + 20) := by
      have : 20.8 * K0b * G ≤ 21 * K0b * G := by
        have := mul_nonneg hK0b0 hG; nlinarith only [this]
      exact this.trans hK0b
    have h0 : 0 ≤ N ^ (1 - 13 / 8 * β) * νθP * δ₁ * Lg ^ j' := by positivity
    calc (20.8 * K0b * G) * (N ^ (1 - 13 / 8 * β) * νθP * δ₁ * Lg ^ j') ≤
          (lgC * D ^ (5 * i + 20)) * (N ^ (1 - 13 / 8 * β) * νθP * δ₁ * Lg ^ j') :=
          mul_le_mul_of_nonneg_right h3 h0
      _ = Lg ^ j' * (lgC * D ^ (5 * i + 20) * (δ₁ * N ^ (1 - 13 / 8 * β)) * νθP) := by ring
  have hV1' : K1p * ξn * (δ₁ * N ^ (-1 + 5 * β)) * νθP * Lg ^ j' ≤ T := by
    have hξN : ξn * N ^ (-1 + 5 * β) ≤ G * N ^ (1 - 13 / 8 * β) := by
      calc ξn * N ^ (-1 + 5 * β) ≤
            (0.65 * N * G) * N ^ (-1 + 5 * β) := mul_le_mul_of_nonneg_right hξ hNd
        _ = (0.65 * G) * (N * N ^ (-1 + 5 * β)) := by ring
        _ ≤ (0.65 * G) * N ^ (1 - 13 / 8 * β) := mul_le_mul_of_nonneg_left hN5 (by positivity)
        _ ≤ G * N ^ (1 - 13 / 8 * β) := by
            have := mul_nonneg hG hNe; nlinarith only [this]
    have h1 : K1p * ξn * (δ₁ * N ^ (-1 + 5 * β)) * νθP * Lg ^ j' =
        K1p * (ξn * N ^ (-1 + 5 * β)) * (δ₁ * νθP * Lg ^ j') := by ring
    rw [h1, hT]
    have h0 : 0 ≤ δ₁ * νθP * Lg ^ j' := by positivity
    calc K1p * (ξn * N ^ (-1 + 5 * β)) * (δ₁ * νθP * Lg ^ j') ≤
          K1p * (G * N ^ (1 - 13 / 8 * β)) * (δ₁ * νθP * Lg ^ j') :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξN hK1p0) h0
      _ = (K1p * G) * (N ^ (1 - 13 / 8 * β) * δ₁ * νθP * Lg ^ j') := by ring
      _ ≤ (lgC * D ^ (5 * i + 20)) * (N ^ (1 - 13 / 8 * β) * δ₁ * νθP * Lg ^ j') :=
        mul_le_mul_of_nonneg_right hK1p (by positivity)
      _ = Lg ^ j' * (lgC * D ^ (5 * i + 20) * (δ₁ * N ^ (1 - 13 / 8 * β)) * νθP) := by ring
  have h2pow : D ^ (5 * i + 20) + D ^ (5 * i + 20) ≤ D ^ (5 * i + 21) := by
    have hD0 : 0 ≤ D := by linarith
    have hp : 0 ≤ D ^ (5 * i + 20) := pow_nonneg hD0 _
    calc D ^ (5 * i + 20) + D ^ (5 * i + 20) = 2 * D ^ (5 * i + 20) := by ring
      _ ≤ D * D ^ (5 * i + 20) := mul_le_mul_of_nonneg_right hD hp
      _ = D ^ (5 * i + 21) := by ring
  have hTT : T + T ≤ Lg ^ j' * (lgC * D ^ (5 * i + 21) * (δ₁ * N ^ (1 - 13 / 8 * β)) * νθP) := by
    rw [hT]
    have h0 : 0 ≤ Lg ^ j' * (lgC * ((δ₁ * N ^ (1 - 13 / 8 * β)) * νθP)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left h2pow h0
    have e1 : Lg ^ j' * (lgC * D ^ (5 * i + 20) * (δ₁ * N ^ (1 - 13 / 8 * β)) * νθP) +
        Lg ^ j' * (lgC * D ^ (5 * i + 20) * (δ₁ * N ^ (1 - 13 / 8 * β)) * νθP) =
        Lg ^ j' * (lgC * ((δ₁ * N ^ (1 - 13 / 8 * β)) * νθP)) *
          (D ^ (5 * i + 20) + D ^ (5 * i + 20)) := by ring
    have e2 : Lg ^ j' * (lgC * D ^ (5 * i + 21) * (δ₁ * N ^ (1 - 13 / 8 * β)) * νθP) =
        Lg ^ j' * (lgC * ((δ₁ * N ^ (1 - 13 / 8 * β)) * νθP)) * D ^ (5 * i + 21) := by ring
    rw [e1, e2]; exact h1
  linarith [hV0, hV1, hV0', hV1', hTT]

/-- Constant bookkeeping for the value rows. -/
private theorem timeRows_vLayer_dispValue_ring_s_asm_4_aux_Kfacts
    (N β lg C S CV C1 C2 Cg c Cδ r1 r2 : ℝ)
    (i j' m0β : ℕ)
    (hN1le : 1 ≤ N) (hNpos : 0 < N) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 80) (hlg1 : 1 ≤ lg) (hCV1 : 1 ≤ CV)
    (hC11 : 1 ≤ C1) (hC21 : 1 ≤ C2)
    (hCg : 0 ≤ Cg) (hc1 : 1 ≤ c) (hCδ : 1 ≤ Cδ) (hr1 : 0 ≤ r1) (hr12 : r1 ≤ r2) (hr2 : 1 ≤ r2)
    (hj'm : j' ≤ m0β + 2)
    (hSdef : S = CV + C1 * 2 ^ (m0β + 2) + C2 + Cg + c + 4)
    (hCdef : C = 64 * 2 ^ (2 * m0β + 5) * r2 * S ^ 2)
    (habs : C * lg ^ C ≤ N ^ (β / 16)) :
    C2 * lg ^ C2 ≤ C * lg ^ C ∧ CV * lg ^ CV ≤ C * lg ^ C ∧
    CV * 32 ≤ C * lg ^ C * (2 * Cδ) ^ (5 * i + 20) ∧
    C1 * (1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1) * N ^ (-1 + 5 * β) ≤
      C * lg ^ C * (2 * Cδ) ^ (5 * i + 20) * N ^ (-(13 / 8 * β)) ∧
    21 * (CV * lg ^ CV) * lg ^ Cg ≤ C * lg ^ C * (2 * Cδ) ^ (5 * i + 20) ∧
    (2 ^ (j' + 1) * r1 * lg ^ c * (C1 * (1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1))) * lg ^ Cg ≤
      C * lg ^ C * (2 * Cδ) ^ (5 * i + 20) := by
  have hC12 : (0 : ℝ) ≤ C1 * 2 ^ (m0β + 2) := by positivity
  have hS4 : 4 ≤ S := by rw [hSdef]; linarith
  have hS1 : 1 ≤ S := by linarith
  have hSS : S ≤ S ^ 2 := by nlinarith
  have hC_S : 64 * S ≤ C := by
    rw [hCdef]
    have h1 : (1 : ℝ) ≤ 2 ^ (2 * m0β + 5) := one_le_pow₀ (by norm_num)
    calc 64 * S = 64 * 1 * 1 * S := by ring
      _ ≤ 64 * 2 ^ (2 * m0β + 5) * r2 * S ^ 2 := by gcongr
  have hlgpow_le : ∀ {a b : ℝ}, a ≤ b → lg ^ a ≤ lg ^ b :=
    fun hab ↦ Real.rpow_le_rpow_of_exponent_le hlg1 hab
  have hlgC1 : 1 ≤ lg ^ C := Real.one_le_rpow hlg1 (by linarith)
  have hCV_S : CV ≤ S := by rw [hSdef]; linarith
  have hC2_S : C2 ≤ S := by rw [hSdef]; linarith
  have hCg_S : Cg ≤ S := by rw [hSdef]; linarith
  have hc_S : c ≤ S := by rw [hSdef]; linarith
  have hC12_S : C1 * 2 ^ (m0β + 2) ≤ S := by rw [hSdef]; linarith
  have hS_C : S ≤ C := by linarith only [hC_S, hS1]
  have hC1S' : C1 ≤ S :=
    (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hC12_S
  have hC0 : 0 ≤ C := by linarith only [hC_S, hS1]
  have hK2 : C2 * lg ^ C2 ≤ C * lg ^ C :=
    mul_le_mul (hC2_S.trans hS_C) (hlgpow_le (hC2_S.trans hS_C)) (by positivity) (by positivity)
  have hKs : CV * lg ^ CV ≤ C * lg ^ C :=
    mul_le_mul (hCV_S.trans hS_C) (hlgpow_le (hCV_S.trans hS_C)) (by positivity) (by positivity)
  have hD1 : (1 : ℝ) ≤ 2 * Cδ := by linarith only [hCδ]
  have hNβ4 : C ≤ N ^ (β / 16) := le_trans (le_mul_of_one_le_right (by positivity) hlgC1) habs
  have hlgCC1 : 1 ≤ C * lg ^ C :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hC_S, hS1]) hlgC1
  have hDpow1 : (1 : ℝ) ≤ (2 * Cδ) ^ (5 * i + 20) := one_le_pow₀ hD1
  have hKE : CV * 32 ≤ C * lg ^ C * (2 * Cδ) ^ (5 * i + 20) := by
    have h1 : CV * 32 ≤ C := by linarith only [hCV_S, hC_S, hCV1]
    calc CV * 32 ≤ C := h1
      _ = C * 1 * 1 := by ring
      _ ≤ C * lg ^ C * (2 * Cδ) ^ (5 * i + 20) := by gcongr
  have hpowC : (1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1) ≤ (2 * Cδ) ^ (5 * i + 20) := by
    rw [← pow_add]
    calc (1 + Cδ) ^ (4 * i + 17 + (i + 1)) ≤ (2 * Cδ) ^ (4 * i + 17 + (i + 1)) :=
          pow_le_pow_left₀ (by linarith only [hCδ]) (by linarith only [hCδ]) _
      _ ≤ (2 * Cδ) ^ (5 * i + 20) := pow_le_pow_right₀ hD1 (by omega)
  have hK1 : C1 * (1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1) * N ^ (-1 + 5 * β) ≤
      C * lg ^ C * (2 * Cδ) ^ (5 * i + 20) * N ^ (-(13 / 8 * β)) := by
    have h1 : C1 ≤ N ^ (β / 16) := (hC1S'.trans hS_C).trans hNβ4
    have h3 : N ^ (β / 16) * N ^ (-1 + 5 * β) ≤ N ^ (-(13 / 8 * β)) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1le (by nlinarith [hβ1, hβ0])
    calc C1 * (1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1) * N ^ (-1 + 5 * β)
        = ((1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1)) * (C1 * N ^ (-1 + 5 * β)) := by ring
      _ ≤ (2 * Cδ) ^ (5 * i + 20) * (N ^ (β / 16) * N ^ (-1 + 5 * β)) :=
          mul_le_mul hpowC (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _))
            (by positivity) (by positivity)
      _ ≤ (2 * Cδ) ^ (5 * i + 20) * N ^ (-(13 / 8 * β)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 1 * (2 * Cδ) ^ (5 * i + 20) * N ^ (-(13 / 8 * β)) := by ring
      _ ≤ C * lg ^ C * (2 * Cδ) ^ (5 * i + 20) * N ^ (-(13 / 8 * β)) := by gcongr
  set K1' : ℝ := C1 * (1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1) with hK1'
  have hK0b : 21 * (CV * lg ^ CV) * lg ^ Cg ≤ C * lg ^ C * (2 * Cδ) ^ (5 * i + 20) := by
    have h1 : lg ^ CV * lg ^ Cg ≤ lg ^ C := by
      rw [← Real.rpow_add (by linarith)]
      exact hlgpow_le (by linarith only [hCV_S, hCg_S, hC_S, hS1])
    have h2 : 21 * CV ≤ C := by linarith only [hCV_S, hC_S, hCV1]
    calc 21 * (CV * lg ^ CV) * lg ^ Cg = (21 * CV) * (lg ^ CV * lg ^ Cg) := by ring
      _ ≤ C * lg ^ C := mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = C * lg ^ C * 1 := (mul_one _).symm
      _ ≤ C * lg ^ C * (2 * Cδ) ^ (5 * i + 20) :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hD1) (by positivity)
  have hK1p : (2 ^ (j' + 1) * r1 * lg ^ c * K1') * lg ^ Cg ≤
      C * lg ^ C * (2 * Cδ) ^ (5 * i + 20) := by
    have h1 : lg ^ c * lg ^ Cg ≤ lg ^ C := by
      rw [← Real.rpow_add (by linarith)]
      exact hlgpow_le (by linarith only [hc_S, hCg_S, hC_S, hS1])
    have h2 : (2 : ℝ) ^ (j' + 1) ≤ 2 ^ (2 * m0β + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmain : 2 ^ (j' + 1) * r1 * C1 ≤ C := by
      have hA0 : 0 ≤ (2 : ℝ) ^ (2 * m0β + 5) * r2 * S := by positivity
      calc (2 : ℝ) ^ (j' + 1) * r1 * C1 ≤ 2 ^ (2 * m0β + 5) * r2 * S :=
            mul_le_mul (mul_le_mul h2 hr12 hr1 (by positivity)) hC1S' (by linarith) (by positivity)
        _ ≤ 2 ^ (2 * m0β + 5) * r2 * S * (64 * S) := le_mul_of_one_le_right hA0 (by linarith)
        _ = C := by rw [hCdef]; ring
    calc (2 ^ (j' + 1) * r1 * lg ^ c * K1') * lg ^ Cg
        = (2 ^ (j' + 1) * r1 * C1) * (lg ^ c * lg ^ Cg) *
          ((1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1)) := by rw [hK1']; ring
      _ ≤ C * lg ^ C * (2 * Cδ) ^ (5 * i + 20) :=
          mul_le_mul (mul_le_mul hmain h1 (by positivity) (by positivity)) hpowC (by positivity)
            (by positivity)
  exact ⟨hK2, hKs, hKE, hK1, hK0b, hK1p⟩

set_option maxHeartbeats 800000 in
-- 536086 heartbeats: 23 `positivity`, 15 `linarith`, 9 `simp`; 327-line proof, 42-line statement
/-- Each component of the layer velocity at a displaced site `d(s)` has time rows: a seed term, a
term in the node rotation `Omega` and a remainder of size `δ N^(1-13β/8) ν θ_park`. -/
theorem timeRows_vLayer_dispValue_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg Cg' : ℝ) (hCg : 0 ≤ Cg) (hCg' : 0 ≤ Cg') (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (h : Layer.StructuredShearTimeRowsRing g Kop Pr χ₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      C * Real.log p.N ^ C ≤ p.N ^ (p.β / 16) ∧
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ → 0 ≤ bbar →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (Lg : ℝ), 1 ≤ Lg → L + bbar * B.sigma κ ≤ Lg →
      ∀ (d : ℝ → R2) (δ δ₁ δN Ωbar : ℝ), ContDiffOn ℝ ∞ d (Icc t₁ B.τ) →
      0 ≤ δ → δ ≤ min (1 / 8) (g.R₀ / 16) → (∀ s ∈ Icc t₁ B.τ, ‖d s‖ ≤ δ) →
      0 ≤ δ₁ → δ ≤ δ₁ → ∀ (Cδ : ℝ), 1 ≤ Cδ → δ₁ ≤ Cδ * (p.N ^ (-(2 : ℝ) + 4 * p.β) * p.gauge Cg') →
      (∀ a ≤ i + 1, ∀ s ∈ Icc t₁ B.τ, ‖iteratedDerivWithin a d (Icc t₁ B.τ) s‖ ≤ δ₁ * Lg ^ a) →
      0 ≤ δN → (∀ a ≤ i + 1, ∀ s ∈ Icc t₁ B.τ,
        |iteratedDerivWithin a (fun s ↦ inner ℝ (R.xi p.N s) (d s)) (Icc t₁ B.τ) s| ≤ δN * Lg ^ a) →
      0 ≤ Ωbar → (∀ a ≤ i + 1, ∀ s ∈ Icc t₁ B.τ,
        |iteratedDerivWithin a (fun s ↦ R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed s)
            (Icc t₁ B.τ) s| ≤ Ωbar * Lg ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦ inner ℝ (R.xi p.N s)
            (Layer.vLayer Kop Pr p R Nprev χ₀ s (d s) - Layer.vLayer Kop Pr p R Nprev χ₀ s 0))
              (Icc t₁ B.τ) t| ≤
          Lg ^ j' * ((C * Real.log p.N ^ C) * (2 * Cδ) ^ (5 * i + 21) *
            (δ₁ * p.N ^ (1 - 13 / 8 * p.β)) * (B.nu κ p.N * p.thetaPark)) ∧
        ∀ k : Fin 2,
        |iteratedDerivWithin j' (fun s ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s (d s) k)
            (Icc t₁ B.τ) t| ≤
          Lg ^ j' *
            (
              C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) +
              C * Real.log p.N ^ C * (|R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| +
                (if 1 ≤ j' then Ωbar else 0)) *
                ‖R.xi p.N t‖⁻¹ * δN +
              (C * Real.log p.N ^ C) * (2 * Cδ) ^ (5 * i + 21) * (δ₁ * p.N ^ (-(13 / 8 * p.β))) *
                (B.nu κ p.N * p.thetaPark) ) := by
  classical
  rcases le_or_gt β 0 with hβ0 | hβpos
  · exact ⟨1, le_rfl, 0, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) (not_lt.2 hβ0)⟩
  rcases lt_or_ge (1 / 80 : ℝ) β with hβbig | hβ1
  · exact ⟨1, le_rfl, 0, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_le) (not_le.2 hβbig)⟩
  obtain ⟨CV, hCV1, NV, hV0⟩ :=
    timeRows_vLayer_dispValue_ring_s_asm_4_aux_V0 g Kop hK Pr β Cg Cg' hCg hCg' χ₀ hχ h
  obtain ⟨C1, hC11, N1, hV1⟩ :=
    timeRows_vLayer_dispValue_ring_s_tr_5_aux_dispRemClock g Kop hK Pr β Cg Cg' hCg hCg'
        χ₀ hχ hβpos hβ1
  obtain ⟨NF, hF0⟩ := timeRows_vLayer_dispValue_ring_s_tr_5_aux_fderiv0_smooth g Kop
      hK Pr β Cg χ₀ hχ
  obtain ⟨NS, hSm⟩ := timeRows_vLayer_dispValue_ring_s_tr_5_aux_dispRead_smooth g Kop
      hK Pr β Cg χ₀ hχ
  obtain ⟨C2, hC21, N2, hV2⟩ :=
    timeRows_vLayer_nodeValue_ring_s_lit3_6_aux_main g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨c, hc1, NA, hA⟩ := Layer.nodeRows_piece_ring_s_pot_0_aux_siteAmps g Pr β Cg
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10
  have hrow0 : ∀ n, 0 ≤ Layer.rowG c n := fun n ↦ by unfold Layer.rowG; positivity
  have hrow1 : ∀ n, 1 ≤ Layer.rowG c n := fun n ↦ by unfold Layer.rowG; exact one_le_pow₀ hc1
  have hrowm : ∀ a n, a ≤ n → Layer.rowG c a ≤ Layer.rowG c n := fun a n hle ↦ by
    unfold Layer.rowG; exact pow_le_pow_right₀ hc1 (by nlinarith)
  set S : ℝ := CV + C1 * 2 ^ (m0β + 2) + C2 + Cg + c + 4
  have hC12 : (0 : ℝ) ≤ C1 * 2 ^ (m0β + 2) := by positivity
  set C : ℝ := 64 * 2 ^ (2 * m0β + 5) * Layer.rowG c (m0β + 2) * S ^ 2 with hCdef
  have hS1 : 1 ≤ S := by linarith
  have hSS : S ≤ S ^ 2 := by nlinarith
  have hC_S : 64 * S ≤ C := by
    rw [hCdef]
    have h1 : (1 : ℝ) ≤ 2 ^ (2 * m0β + 5) := one_le_pow₀ (by norm_num)
    have h2 := hrow1 (m0β + 2)
    calc 64 * S = 64 * 1 * 1 * S := by ring
      _ ≤ 64 * 2 ^ (2 * m0β + 5) * Layer.rowG c (m0β + 2) * S ^ 2 := by gcongr
  have hC1 : 1 ≤ C := by linarith only [hC_S, hS1]
  obtain ⟨Nlg, hNlg⟩ := Layer.polylog_absorb C C (β / 16) (by positivity)
  obtain ⟨Ng, hNg⟩ := Layer.polylog_absorb 1 Cg' 1 (by norm_num)
  refine ⟨C, hC1,
      max NV (max N1 (max NF (max NS (max N2 (max NA (max Nlg (max Ng (Real.exp 1)))))))),
      fun p hpβ hpN ↦ ?_⟩
  have hNV' : NV ≤ p.N := le_trans (le_max_left _ _) hpN
  have hN1' : N1 ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hpN
  have hNF' : NF ≤ p.N :=
    le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hpN
  have hNS' : NS ≤ p.N :=
    le_trans
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)) hpN
  have hN2' : N2 ≤ p.N :=
    le_trans
        (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)) hpN
  have hNA' : NA ≤ p.N :=
    le_trans
        ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hpN
  have hNlg' : Nlg ≤ p.N :=
    le_trans
        (((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)) hpN
  have hNg' : Ng ≤ p.N :=
    le_trans
        ((((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)) hpN
  have hNe : Real.exp 1 ≤ p.N :=
    le_trans
        ((((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)) hpN
  have hNpos : 0 < p.N := p.N_pos
  have hN1le : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hlg1 : 1 ≤ Real.log p.N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hlg0 : 0 ≤ Real.log p.N := by linarith
  have habs : C * Real.log p.N ^ C ≤ p.N ^ (p.β / 16) := by rw [hpβ]; exact hNlg p.N hNlg'
  refine ⟨habs, ?_⟩
  intro κ B R K Nprev hH hAmp i L hBg hi hNL t₁ bbar ht₁ ht₁τ hbbar hamp Lg hLg hLLg d δ δ₁ δN Ωbar
      hds hδ0 hδm hdsup hδ₁0 hδδ₁
    Cδ hCδ hδ₁C hdrows hδN0 hnd hΩ0 hΩrows j' hj' t ht
  have hJ : t₁ < B.τ := ht₁τ
  have hU := uniqueDiffOn_Icc hJ
  have hm0 : p.m0 = m0β := by unfold Layer.LayerParams.m0; rw [hpβ]
  have hi1m : i + 1 ≤ m0β + 2 := by rw [← hm0]; omega
  have hj'm : j' ≤ m0β + 2 := by omega
  have hNprev1 : 1 ≤ Nprev := hH.gauge.Nprev.1
  have htIn : B.tIn ≤ t₁ := le_trans (le_add_of_nonneg_right (by positivity)) ht₁
  have htI : t ∈ Icc B.tIn B.τ := ⟨htIn.trans ht.1, ht.2⟩
  have hPL : K.P ≤ L := hBg.planar.P_le
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hLg0 : 0 < Lg := by linarith
  have hσ0 : 0 ≤ B.sigma κ := by simp only [Layer.Background.sigma]; exact Real.sqrt_nonneg _
  have hLL : L ≤ Lg := le_trans (le_add_of_nonneg_right (mul_nonneg hbbar hσ0)) hLLg
  have hδR8 : δ ≤ g.R₀ / 8 := le_trans hδm (le_trans (min_le_right _ _) (by linarith [g.R₀_pos]))
  have hd8 : ∀ s ∈ Icc t₁ B.τ, ‖d s‖ ≤ g.R₀ / 8 := fun s hs ↦ (hdsup s hs).trans hδR8
  have hν0 : 0 ≤ B.nu κ p.N := by simp only [Layer.Background.nu]; positivity
  have hθP0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hθ0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hg0 : 0 ≤ R.growth t := (hH.growth_pos t htI).le
  set X : ℝ := B.nu κ p.N * (R.growth t * p.thetaSeed) with hX
  set νθP : ℝ := B.nu κ p.N * p.thetaPark with hνθP
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hνθP0 : 0 ≤ νθP := by rw [hνθP]; positivity
  have hX32 : X ≤ 32 * νθP := by
    rw [hX, hνθP]
    have := (hAmp t htI).2
    nlinarith [hν0]
  set W : ℕ → ℝ := fun a ↦ Lg ^ a with hWdef
  have hW : Kit.Weight.SubMult 1 W :=
    ⟨fun n ↦ pow_pos hLg0 n, fun m n ↦ by simp only [hWdef, one_mul, pow_add]; exact le_rfl⟩
  have hW0 : ∀ a, 0 ≤ W a := fun a ↦ (pow_pos hLg0 a).le
  have hW1 : 1 ≤ W 0 := by simp [hWdef]
  have hΘW : ∀ a ≤ i + 1, (L + bbar * B.sigma κ) ^ a ≤ 1 * W a := fun a _ ↦ by
    rw [one_mul]; exact pow_le_pow_left₀ (by positivity) hLLg a
  have hδ₁C' : δ₁ ≤ Cδ * p.N ^ (-(2 : ℝ) + 4 * p.β) * p.gauge Cg' := by rw [mul_assoc]; exact hδ₁C
  have hδ₁1 : δ₁ ≤ Cδ := by
    have hg : p.N ^ (-(2 : ℝ) + 4 * p.β) * p.gauge Cg' ≤ 1 := by
      unfold Layer.LayerParams.gauge
      have h1 : Real.log p.N ^ Cg' ≤ p.N ^ (1 : ℝ) := by have := hNg p.N hNg'; linarith
      have h2 : p.N ^ (-(2 : ℝ) + 4 * p.β) * p.N ^ (1 : ℝ) ≤ 1 := by
        rw [← Real.rpow_add hNpos]
        exact Real.rpow_le_one_of_one_le_of_nonpos hN1le (by have := p.β_le; linarith)
      exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hNpos.le _)).trans h2
    calc δ₁ ≤ Cδ * (p.N ^ (-(2 : ℝ) + 4 * p.β) * p.gauge Cg') := hδ₁C
      _ ≤ Cδ * 1 := mul_le_mul_of_nonneg_left hg (by linarith)
      _ = Cδ := mul_one _
  have hMW : ∀ a ≤ i + 1, δ₁ * W a ≤ Cδ * Lg ^ (i + 1) := fun a ha ↦
    mul_le_mul hδ₁1 (pow_le_pow_right₀ hLg ha) (hW0 a) (by linarith)
  have hM1 : 1 ≤ Cδ * Lg ^ (i + 1) := one_le_mul_of_one_le_of_one_le hCδ (one_le_pow₀ hLg)
  have hF0s := hF0 p hpβ hNF' R K Nprev hH hAmp t₁ htIn ht₁τ
  have hV0i := (hV0 p hpβ hNV').2 R K Nprev hH hAmp i L hBg hi hNL t₁ bbar ht₁ ht₁τ hamp d δ 1 W hds
      hδ0 hδR8 hδm hdsup δ₁ hδ₁0 hδδ₁
    (fun a ha s hs ↦ hdrows a ha s hs) δN hδN0 (fun a ha s hs ↦ hnd a ha s hs) Ωbar hΩ0
      (fun a ha s hs ↦ hΩrows a ha s hs)
    hW le_rfl hW0 hW1 Cδ (by linarith) hδ₁C' (Cδ * Lg ^ (i + 1)) hM1 hMW 1 le_rfl hΘW
      hF0s j' hj' t ht
  have hKx1 := timeRows_vLayer_dispValue_ring_s_unq_4_aux_sideKx1 β p hpβ hβpos hβ1
  have hKx2 := timeRows_vLayer_dispValue_ring_s_unq_4_aux_sideKx2 β p hpβ hβpos hβ1
  have hV1i := hV1 p hpβ hN1' R K Nprev hH hAmp i L hBg hi hNL hKx1 (by rw [hpβ]; exact hKx2) t₁
      bbar ht₁ ht₁τ hbbar hamp Lg hLg hLLg
    d δ δ₁ hds hδ0 hδm hdsup hδ₁0 hδδ₁ Cδ hCδ hδ₁1 hδ₁C hdrows
  have hV2i := (hV2 p hpβ hN2').2 R K Nprev hH hAmp i L hBg hi hNL t₁ bbar ht₁ ht₁τ hamp j' hj' t ht
  have hSm' := hSm p hpβ hNS' R K Nprev hH hAmp t₁ htIn ht₁τ d hds hd8
  have hlin_s : ∀ k : Fin 2,
      ContDiffOn ℝ ∞ (fun s ↦ ((fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0) (d s)) k)
      (Icc t₁ B.τ) :=
    fun k ↦
      (Layer.xiShear_timeRows_aux_comp hJ (fun s ↦
        (fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0) (d s)) (hF0s.clm_apply hds) k 0 t ht).1
  set f1 : Fin 2 → ℝ → ℝ :=
    fun k s ↦ ((fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0) (d s)) k with hf1
  set Vr : ℝ → R2 := fun s ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s (d s) -
      Layer.vLayer Kop Pr p R Nprev χ₀ s 0 -
      (fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0) (d s) with hVr
  have hVrk : ∀ k : Fin 2, (fun s ↦ Vr s k) = fun s ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s (d s) k -
      Layer.vLayer Kop Pr p R Nprev χ₀ s 0 k -
      ((fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0) (d s)) k := fun k ↦ by
        funext s; simp only [hVr, PiLp.sub_apply]
  have hVr_s : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ Vr s k) (Icc t₁ B.τ) := fun k ↦ by
    rw [hVrk k]; exact ((hSm' k).1.sub (hSm' k).2).sub (hlin_s k)
  have hVr_rows : ∀ k : Fin 2, ∀ m ≤ i + 1,
      |iteratedDerivWithin m (fun s ↦ Vr s k) (Icc t₁ B.τ) t| ≤
      (C1 * (1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1)) * Lg ^ m *
        (δ₁ * p.N ^ (-(1 : ℝ) + 5 * p.β) * νθP) := by
    intro k m hm
    rw [hVrk k]
    refine (hV1i m hm t ht k).trans (le_of_eq ?_)
    rw [hνθP]; ring
  have hD1 : (1 : ℝ) ≤ 2 * Cδ := by linarith only [hCδ]
  obtain ⟨hK2, hKs, hKE, hK1, hK0b, hK1p⟩ :=
    timeRows_vLayer_dispValue_ring_s_asm_4_aux_Kfacts p.N p.β (Real.log p.N) C S CV C1 C2 Cg c Cδ
    (Layer.rowG c j') (Layer.rowG c (m0β + 2)) i j' m0β hN1le hNpos p.β_pos p.β_le hlg1
      hCV1 hC11 hC21 hCg
      hc1 hCδ (hrow0 _) (hrowm _ _ hj'm)
    (hrow1 _) hj'm rfl rfl (by rw [hpβ] at habs ⊢; exact habs)
  have hAk : ∀ k : Fin 2, |iteratedDerivWithin j' (fun s ↦
      Layer.vLayer Kop Pr p R Nprev χ₀ s (d s) k)
      (Icc t₁ B.τ) t| ≤
      Lg ^ j' * (C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) *
        p.N ^ (-2 + p.β) +
        C * Real.log p.N ^ C * (|R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| +
          (if 1 ≤ j' then Ωbar else 0)) *
          ‖R.xi p.N t‖⁻¹ * δN + (C * Real.log p.N ^ C) * (2 * Cδ) ^ (5 * i + 21) *
            (δ₁ * p.N ^ (-(13 / 8 * p.β))) * (B.nu κ p.N * p.thetaPark)) := by
    intro k
    have hsplit : (fun s ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s (d s) k) =
        fun s ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s 0 k + f1 k s + Vr s k := by cas
    rw [hsplit]
    have h0s := (hSm' k).2
    have h1s := hlin_s k
    have h2s := hVr_s k
    rw [iteratedDerivWithin_fun_add ht hU
        (((h0s.add h1s).of_le (WithTop.coe_le_coe.mpr (le_top (a := ((j' : ℕ) : ℕ∞))))) t ht)
      ((h2s.of_le (WithTop.coe_le_coe.mpr (le_top (a := ((j' : ℕ) : ℕ∞))))) t ht),
      iteratedDerivWithin_fun_add ht hU
        ((h0s.of_le (WithTop.coe_le_coe.mpr (le_top (a := ((j' : ℕ) : ℕ∞))))) t ht)
      ((h1s.of_le (WithTop.coe_le_coe.mpr (le_top (a := ((j' : ℕ) : ℕ∞))))) t ht)]
    have hV2k := hV2i k
    have hV0k := hV0i.1 k
    have hV1k := hVr_rows k j' hj'
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    have hcl := timeRows_vLayer_dispValue_ring_s_for_2_aux_closeA_v43 p.N p.β (C * Real.log p.N ^ C)
        (2 * Cδ) hN1le (by positivity)
      (by linarith) i j' Lg X νθP δ₁ δN |R.Omega p.N (Layer.ramp Pr B Nprev)
        p.thetaSeed t| Ωbar ‖R.xi
        p.N t‖⁻¹ hLg hX0 hνθP0 hδ₁0 hδN0
      (abs_nonneg _) hΩ0 (inv_nonneg.2 (norm_nonneg _)) hX32
      (C2 * Real.log p.N ^ C2) (CV * Real.log p.N ^ CV) (CV * Real.log p.N ^ CV) CV
        (C1 * (1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1))
      (by positivity) ?_ ?_ ?_ ?_ ?_
      _ _ _ (hV2k.trans ?_) (hV0k.trans (le_of_eq ?_)) (hV1k.trans (le_of_eq ?_))
    · rw [hX, hνθP] at hcl; exact hcl
    · exact hK2
    · exact hKs
    · exact hKs
    · exact hKE
    · exact hK1
    · have hr : (L + bbar * B.sigma κ) ^ j' ≤ Lg ^ j' := pow_le_pow_left₀ (by positivity) hLLg j'
      have h0 : 0 ≤ C2 * Real.log p.N ^ C2 := by positivity
      rw [hX]
      calc C2 * Real.log p.N ^ C2 * (L + bbar * B.sigma κ) ^ j' *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β)
          = (C2 * Real.log p.N ^ C2) *
            ((B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β)) *
            (L + bbar * B.sigma κ) ^ j' := by ring
        _ ≤ (C2 * Real.log p.N ^ C2) *
            ((B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β)) * Lg ^ j' :=
            mul_le_mul_of_nonneg_left hr (by positivity)
        _ = _ := by ring
    · simp only [hWdef, one_pow, mul_one, hX]; split_ifs <;> ring
    · ring
  refine ⟨?_, hAk⟩
  obtain ⟨⟨hξs, -⟩, hArows⟩ := hA p hpβ hNA' R K Nprev hH hAmp i L hBg hPL t₁ bbar ht₁ ht₁τ hamp
  set K1' : ℝ := C1 * (1 + Cδ) ^ (4 * i + 17) * (1 + Cδ) ^ (i + 1) with hK1'
  have hK1'0 : 0 ≤ K1' := by rw [hK1']; positivity
  set XV : ℝ := δ₁ * p.N ^ (-(1 : ℝ) + 5 * p.β) * νθP with hXV
  have hXV0 : 0 ≤ XV := by rw [hXV]; positivity
  have hpair := timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_pair hJ (fun s ↦ R.xi p.N s) Vr
      j' ht hξs hVr_s
    (cξ := fun k ↦ Layer.rowG c k * Real.log p.N ^ c) (cV := fun _ ↦ K1') (Rξ := L) (RV := Lg)
      (R := Lg) (Xξ := ‖R.xi p.N t‖) (XV := XV)
    (fun k ↦ by have := hrow0 k; positivity) (fun _ ↦ hK1'0) (norm_nonneg _) hXV0 hL0
      hLg0.le hLL le_rfl
    (fun k hk ↦ by
      have h := (hArows k (by omega) t ht).1
      calc ‖iteratedDerivWithin k (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) t‖ ≤
            Layer.rowG c k * Real.log p.N ^ c * L ^ k * ‖R.xi p.N t‖ := h
        _ = Layer.rowG c k * Real.log p.N ^ c * L ^ k * ‖R.xi p.N t‖ := rfl)
    (fun jc k hk ↦ by
      have h := hVr_rows jc k (by omega)
      calc |iteratedDerivWithin k (fun s ↦ Vr s jc) (Icc t₁ B.τ) t| ≤
            K1' * Lg ^ k * XV := by rw [hK1', hXV]; exact h
        _ = K1' * Lg ^ k * XV := rfl)
  have hbfun :
      (fun s ↦ inner ℝ (R.xi p.N s) (Layer.vLayer Kop Pr p R Nprev χ₀ s (d s) -
        Layer.vLayer Kop Pr p R Nprev χ₀ s 0)) =
      fun s ↦ inner ℝ (R.xi p.N s) ((fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0) (d s)) +
        inner ℝ (R.xi p.N s) (Vr s) := by
    funext s; rw [← inner_add_right]; congr 1; simp only [hVr]; abel
  rw [hbfun]
  have hlinb_s : ContDiffOn ℝ ∞ (fun s ↦
      inner ℝ (R.xi p.N s) ((fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0) (d s)))
        (Icc t₁ B.τ) :=
    hξs.inner ℝ (hF0s.clm_apply hds)
  rw [iteratedDerivWithin_fun_add ht hU
      ((hlinb_s.of_le (WithTop.coe_le_coe.mpr (le_top (a := ((j' : ℕ) : ℕ∞))))) t ht)
    ((hpair.1.of_le (WithTop.coe_le_coe.mpr (le_top (a := ((j' : ℕ) : ℕ∞))))) t ht)]
  refine (abs_add_le _ _).trans ?_
  have hV0b := hV0i.2
  have hPB := hpair.2
  have hsum : (∑ k ∈ Finset.range (j' + 1),
      (j'.choose k : ℝ) * (Layer.rowG c k * Real.log p.N ^ c) * (2 * K1')) ≤
      2 ^ j' * (Layer.rowG c j' * Real.log p.N ^ c) * (2 * K1') := by
    have hterm : ∀ k ∈ Finset.range (j' + 1),
        (j'.choose k : ℝ) * (Layer.rowG c k * Real.log p.N ^ c) * (2 * K1') ≤
        (j'.choose k : ℝ) * ((Layer.rowG c j' * Real.log p.N ^ c) * (2 * K1')) := by
      intro k hk
      have hkj : k ≤ j' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hrowm k j' hkj) (by positivity))
          (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hch : ∑ k ∈ Finset.range (j' + 1), (j'.choose k : ℝ) = 2 ^ j' := by
      rw [← Nat.cast_sum, Nat.sum_range_choose]; norm_num
    rw [hch]; exact le_of_eq (by ring)
  have hPB' : |iteratedDerivWithin j' (fun s ↦ inner ℝ (R.xi p.N s) (Vr s)) (Icc t₁ B.τ) t| ≤
      (2 ^ (j' + 1) * Layer.rowG c j' * Real.log p.N ^ c * K1') * ‖R.xi p.N t‖ *
        (δ₁ * p.N ^ (-(1 : ℝ) + 5 * p.β)) * νθP * Lg ^ j' := by
    refine hPB.trans ?_
    have h0 : 0 ≤ Lg ^ j' * (‖R.xi p.N t‖ * XV) := by positivity
    calc (∑ k ∈ Finset.range (j' + 1),
          (j'.choose k : ℝ) * (Layer.rowG c k * Real.log p.N ^ c) * (2 * K1')) * Lg ^ j' *
          (‖R.xi p.N t‖ * XV)
        ≤ (2 ^ j' * (Layer.rowG c j' * Real.log p.N ^ c) * (2 * K1')) * Lg ^ j' *
          (‖R.xi p.N t‖ * XV) := by
          rw [mul_assoc, mul_assoc (2 ^ j' * _ * _)]; exact mul_le_mul_of_nonneg_right hsum h0
      _ = _ := by simp only [hXV]; ring
  have hξn : ‖R.xi p.N t‖ ≤ 0.65 * p.N * p.gauge Cg := by
    have hst := (hH.stretch t htI).2
    have hγ := hH.gauge.gammaStar
    have hψ := hH.gauge.psi0_pos
    have hxi : ‖R.xi p.N t‖ = p.N * ‖R.xiN t‖ := by
      change ‖p.N • R.xiN t‖ = _; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
    rw [hxi]
    have h1 : 6.5 / p.psi0 ≤ 0.65 * p.gauge Cg := by
      unfold Layer.LayerParams.gammaStar at hγ
      have : 6.5 / p.psi0 = 0.65 * (10 / p.psi0) := by field_simp; ring
      rw [this]; exact mul_le_mul_of_nonneg_left hγ (by norm_num)
    calc p.N * ‖R.xiN t‖ ≤ p.N * (0.65 * p.gauge Cg) := mul_le_mul_of_nonneg_left
          (hst.trans h1) hNpos.le
      _ = _ := by ring
  have hξn' : ‖R.xi p.N t‖ ≤ 0.65 * p.N * Real.log p.N ^ Cg := by
    unfold Layer.LayerParams.gauge at hξn; exact hξn
  have hcl := timeRows_vLayer_dispValue_ring_s_for_2_aux_closeB_v43 p.N p.β (C * Real.log p.N ^ C)
      (Real.log p.N ^ Cg) (2 * Cδ) hN1le p.β_pos p.β_le
    (by positivity) (Real.rpow_nonneg hlg0 _) (by linarith only [hCδ]) i j' Lg X νθP δ₁ ‖R.xi p.N t‖
      hLg hX0 hνθP0 hδ₁0 hX32 hξn'
    (CV * Real.log p.N ^ CV) (2 ^ (j' + 1) * Layer.rowG c j' * Real.log p.N ^ c * K1')
      (by positivity)
      (by have := hrow0 j'; positivity)
    hK0b hK1p _ _ (hV0b.trans (le_of_eq (by simp only [hWdef, one_pow, mul_one, hX]; ring))) hPB'
  rw [hνθP] at hcl
  exact hcl

end SolutionConstruction
end Ring
end EulerBlowup
