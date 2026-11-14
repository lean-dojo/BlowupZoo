/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Layer.TimeRates.T3.VelocityRows

public import EulerBlowup.Layer.TimeRates.PresRows.VelocityParts
public import BoussinesqBlowup.Layer.TimeRates.T3.VelocityRows.LocalVelocity

/-!
# Time rows of the packet velocity and the presentations

Time rows of the parts of the packet velocity (`timeRows_vring`) and of the quadratic and
stretching presentations `vM(P) · ∇Q` and `vM_r(P) Q` (`timeRows_quad_pres_ring`,
`timeRows_stretch_pres_ring`), each built from the rows of one pair of slots. The time rows of the
parallel and perpendicular velocity terms are in
`EulerBlowup.Layer.TimeRates.PresRows.VelocityParts`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {g : RingGeom}

/-- Time rows of the parts of the ring packet velocity: the parallel parts have `C^j` time rows
`C (γ + CX + Ξ₀ + Ξc) ^ e phaseConv G (μ Θ) n / (N l) λ ^ j`, and the perpendicular parts that times
`λ / (N l)`. -/
theorem timeRows_vring : ∀ (rg : RingGeom) (jm imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      (∀ (K : ℕ) (k : Fin 2), Layer.EnvSmooth (Icc a b) (fun s x ↦
        vParSRing rg (xc s) N l (X s) (g s) K x k) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ vParCRing rg (xc s) N l (X s) (g s) K x k) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ vPerpSRing rg (xc s) N l (X s) (g s) K x k) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ vPerpCRing rg (xc s) N l (X s) (g s) K x k) ∧
        ∀ t ∈ Icc a b, tsupport (fun x ↦ vSRing rg (xc t) N l (X t) (g t) K x k) ⊆ tsupport (g t) ∧
          tsupport (fun x ↦ vCRing rg (xc t) N l (X t) (g t) K x k) ⊆ tsupport (g t)) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ j K : ℕ, j + 2 * K + 2 ≤ imax →
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vParSRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) ∧
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vParCRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) ∧
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vPerpSRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)) ∧
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vPerpCRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)) := by
  intro rg jm imax
  obtain ⟨C1, hC1, e1, hpar⟩ := timeRows_vring_s_asm_3_aux_parParts rg jm imax
  obtain ⟨C2, hC2, e2, hperp⟩ := timeRows_vring_s_pot_6_aux_perpPartsW rg jm imax
  refine ⟨C1 + C2, add_nonneg hC1 hC2, e1 + e2, ?_⟩
  intro a b hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXt hΞc hxcr N hN l hl g G lam hE hμl hr0
  obtain ⟨hp1, hp2⟩ := hpar hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXt hΞc hxcr N hN l hl g
      G lam hE hμl hr0
  obtain ⟨hq1, hq2⟩ := hperp hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXt hΞc hxcr N hN l hl g
      G lam hE hμl hr0
  have hγ := (hX a (left_mem_Icc.2 hab.le)).one_le_γ
  have hCX := (hX a (left_mem_Icc.2 hab.le)).CX_pos
  have hB1 : 1 ≤ γ + CX + Ξ₀ + Ξc := by linarith [hXt.2.1]
  have hsum : ∀ (u v : R2 → ℝ) (S : Set R2), IsClosed S → tsupport u ⊆ S → tsupport v ⊆ S →
      tsupport (fun x ↦ u x + v x) ⊆ S := by
    intro u v S hS hu hv
    refine closure_minimal (fun x hx ↦ ?_) hS
    by_contra hx'
    apply hx
    have h1 : u x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx' (hu h))
    have h2 : v x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx' (hv h))
    simp [h1, h2]
  refine ⟨fun K k ↦ ?_, fun n hn t ht j K hjK ↦ ?_⟩
  · obtain ⟨hS1, hS2, hsp⟩ := hp1 K k
    obtain ⟨hS3, hS4, hsq⟩ := hq1 K k
    refine ⟨hS1, hS2, hS3, hS4, fun t ht ↦ ⟨?_, ?_⟩⟩
    · have e : (fun x ↦ vSRing rg (xc t) N l (X t) (g t) K x k) =
          fun x ↦ vParSRing rg (xc t) N l (X t) (g t) K x k +
            vPerpSRing rg (xc t) N l (X t) (g t) K x k := by
        rfl
      rw [e]; exact hsum _ _ _ (isClosed_tsupport _) (hsp t ht).1 (hsq t ht).1
    · have e : (fun x ↦ vCRing rg (xc t) N l (X t) (g t) K x k) =
          fun x ↦ vParCRing rg (xc t) N l (X t) (g t) K x k +
            vPerpCRing rg (xc t) N l (X t) (g t) K x k := by
        rfl
      rw [e]; exact hsum _ _ _ (isClosed_tsupport _) (hsp t ht).2 (hsq t ht).2
  · obtain ⟨r1, r2⟩ := hp2 n hn t ht j K hjK
    obtain ⟨r3, r4⟩ := hq2 n hn t ht j K hjK
    have hmono : ∀ (C C' : ℝ) (e e' : ℕ) (Y : ℝ), 0 ≤ C → C ≤ C' → e ≤ e' → 0 ≤ Y →
        C * (γ + CX + Ξ₀ + Ξc) ^ e * Y ≤ C' * (γ + CX + Ξ₀ + Ξc) ^ e' * Y := by
      intro C C' e e' Y hC hCC' hee' hY
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul hCC' (pow_le_pow_right₀ hB1 hee') (pow_nonneg (by linarith) _)
        (hC.trans hCC')) hY
    have hμ := hXt.2.2.1
    have hΘ := hXt.2.2.2.1
    have hG0 : ∀ m ≤ jm, 0 ≤ G m t := fun m hm ↦ (hE.2 m hm t ht).G0_nonneg
    have hP0 : 0 ≤ Layer.phaseConv G (μ * Θ) n t := by
      unfold Layer.phaseConv
      exact Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hG0 i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn))
          (pow_nonneg (mul_nonneg (by linarith) (by linarith)) _)
    have hlam0 : 0 ≤ lam := by linarith [(hE.2 0 (Nat.zero_le _) t ht).one_le_lam]
    have hY1 : 0 ≤ Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ j := by positivity
    have hY2 : 0 ≤ Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j := by
      positivity
    exact ⟨r1.trans (ENNReal.ofReal_le_ofReal
        (hmono C1 (C1 + C2) e1 (e1 + e2) _ hC1 (by linarith) (by omega) hY1)),
      r2.trans (ENNReal.ofReal_le_ofReal
        (hmono C1 (C1 + C2) e1 (e1 + e2) _ hC1 (by linarith) (by omega) hY1)),
      r3.trans (ENNReal.ofReal_le_ofReal
        (hmono C2 (C1 + C2) e2 (e1 + e2) _ hC2 (by linarith) (by omega) hY2)),
      r4.trans (ENNReal.ofReal_le_ofReal
        (hmono C2 (C1 + C2) e2 (e1 + e2) _ hC2 (by linarith) (by omega) hY2))⟩

/-- Time rows of a combination of perpendicular velocity parts of two envelopes, with bound
`2 Cs (...) ^ es phaseConv G1 (μ Θ) n / N (λ / (N l)) λ ^ |v|`. -/
private theorem timeRows_quad_pres_ring_s_rc_2_aux_W {jm imax : ℕ} {Cs : ℝ} {es : ℕ} (hCs : 0 ≤ Cs)
    (rg : RingGeom)
    (hst : ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
      ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      (∀ (K : ℕ) (k : Fin 2), Layer.EnvSmooth (Icc a b) (fun s x ↦
        vParSRing rg (xc s) N l (X s) (g s) K x k) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ vParCRing rg (xc s) N l (X s) (g s) K x k) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ vPerpSRing rg (xc s) N l (X s) (g s) K x k) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ vPerpCRing rg (xc s) N l (X s) (g s) K x k) ∧
        ∀ t ∈ Icc a b, tsupport (fun x ↦ vSRing rg (xc t) N l (X t) (g t) K x k) ⊆ tsupport (g t) ∧
          tsupport (fun x ↦ vCRing rg (xc t) N l (X t) (g t) K x k) ⊆ tsupport (g t)) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ j K : ℕ, j + 2 * K + 2 ≤ imax →
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vParSRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) ∧
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vParCRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) ∧
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vPerpSRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)) ∧
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vPerpCRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)))
    {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ) (Mt : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ)
    (hX : ∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) Mt γ CX ℓ')
    (hXr : Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ)
    (xc : ℝ → R2) (hok : ∀ t ∈ Icc a b, rg.NodeOK (xc t)) (hxc : ContDiffOn ℝ ∞ xc (Icc a b))
    (Ξc : ℝ) (hΞc : 1 ≤ Ξc)
    (hxcr : ∀ n, 1 ≤ n → n ≤ jm →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n)
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g g' : ℝ → R2 → ℝ) (G1 : ℕ → ℝ → ℝ) (lam : ℝ)
    (hG1 : ∀ i t, 0 ≤ G1 i t) (hμ : μ ≤ lam) (hr0 : rg.r₀⁻¹ ≤ lam)
    (hg : Layer.EnvTimeRows (Icc a b) g ℓ' (fun i t ↦ G1 i t * l) lam (N * l) jm imax)
    (hg' : Layer.EnvTimeRows (Icc a b) g' ℓ' (fun i t ↦ G1 i t * l) lam (N * l) jm imax)
    (ε : ℝ) (hε : |ε| ≤ 1) (m : ℕ) (hm : m + 2 * Mt + 2 ≤ imax) :
    (∀ k, Layer.EnvSmooth (Icc a b) (fun s x ↦
      1 * (1 * vParSRing rg (xc s) N l (X s) (g s) Mt x k +
        1 * vPerpSRing rg (xc s) N l (X s) (g s) Mt x k) +
      ε * (1 * vParCRing rg (xc s) N l (X s) (g' s) Mt x k +
        1 * vPerpCRing rg (xc s) N l (X s) (g' s) Mt x k))) ∧
    (∀ k, Layer.EnvSmooth (Icc a b) (fun s x ↦ 1 * vPerpSRing rg (xc s) N l (X s) (g s) Mt x k +
      ε * vPerpCRing rg (xc s) N l (X s) (g' s) Mt x k)) ∧
    (∀ s ∈ Icc a b, ∀ (x : R2) (k : Fin 2),
      vSRing rg (xc s) N l (X s) (g s) Mt x k + ε * vCRing rg (xc s) N l (X s) (g' s) Mt x k =
        1 * (1 * vParSRing rg (xc s) N l (X s) (g s) Mt x k +
          1 * vPerpSRing rg (xc s) N l (X s) (g s) Mt x k) +
          ε * (1 * vParCRing rg (xc s) N l (X s) (g' s) Mt x k +
            1 * vPerpCRing rg (xc s) N l (X s) (g' s) Mt x k)) ∧
    (∀ s ∈ Icc a b, ∀ x : R2,
      (1 * (1 * vParSRing rg (xc s) N l (X s) (g s) Mt x 0 +
        1 * vPerpSRing rg (xc s) N l (X s) (g s) Mt x 0) +
          ε * (1 * vParCRing rg (xc s) N l (X s) (g' s) Mt x 0 +
            1 * vPerpCRing rg (xc s) N l (X s) (g' s) Mt x 0)) * pd 0 (X s) x +
        (1 * (1 * vParSRing rg (xc s) N l (X s) (g s) Mt x 1 +
          1 * vPerpSRing rg (xc s) N l (X s) (g s) Mt x 1) +
          ε * (1 * vParCRing rg (xc s) N l (X s) (g' s) Mt x 1 +
            1 * vPerpCRing rg (xc s) N l (X s) (g' s) Mt x 1)) * pd 1 (X s) x =
      (1 * vPerpSRing rg (xc s) N l (X s) (g s) Mt x 0 +
        ε * vPerpCRing rg (xc s) N l (X s) (g' s) Mt x 0) * pd 0 (X s) x +
        (1 * vPerpSRing rg (xc s) N l (X s) (g s) Mt x 1 +
          ε * vPerpCRing rg (xc s) N l (X s) (g' s) Mt x 1) * pd 1 (X s) x) ∧
    (∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (k : Fin 2) (v : List (Fin 2)), v.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦
          1 * (1 * vParSRing rg (xc s) N l (X s) (g s) Mt x k +
            1 * vPerpSRing rg (xc s) N l (X s) (g s) Mt x k) +
            ε * (1 * vParCRing rg (xc s) N l (X s) (g' s) Mt x k +
              1 * vPerpCRing rg (xc s) N l (X s) (g' s) Mt x k)) (Icc a b) t) y| ≤
        (4 * (Cs * (γ + CX + Ξ₀ + Ξc) ^ es) * (Layer.phaseConv G1 (μ * Θ) n t / N)) *
          lam ^ v.length) ∧
    (∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (k : Fin 2) (v : List (Fin 2)), v.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦
          1 * vPerpSRing rg (xc s) N l (X s) (g s) Mt x k +
            ε * vPerpCRing rg (xc s) N l (X s) (g' s) Mt x k) (Icc a b) t) y| ≤
        (2 * (Cs * (γ + CX + Ξ₀ + Ξc) ^ es) *
          (Layer.phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)))) *
          lam ^ v.length) := by
  set PS : Fin 2 → ℝ → R2 → ℝ := fun k s x ↦ vParSRing rg (xc s) N l (X s) (g s) Mt x k
  set QS : Fin 2 → ℝ → R2 → ℝ := fun k s x ↦ vPerpSRing rg (xc s) N l (X s) (g s) Mt x k
  set PC : Fin 2 → ℝ → R2 → ℝ := fun k s x ↦ vParCRing rg (xc s) N l (X s) (g' s) Mt x k
  set QC : Fin 2 → ℝ → R2 → ℝ := fun k s x ↦ vPerpCRing rg (xc s) N l (X s) (g' s) Mt x k
  set W : Fin 2 → ℝ → R2 → ℝ :=
    fun k s x ↦ 1 * (1 * PS k s x + 1 * QS k s x) + ε * (1 * PC k s x + 1 * QC k s x)
  set Wp : Fin 2 → ℝ → R2 → ℝ := fun k s x ↦ 1 * QS k s x + ε * QC k s x
  have hXr' := hXr
  obtain ⟨_, hΞ₀, hμ1, hΘ1, -⟩ := hXr'
  have hN0 : 0 < N := by linarith
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨_, hlam1, hlamNl, -, -, -, -⟩ := Layer.timeRows_parA_aux_grows hab hg
  obtain ⟨_, -, -, -, -, -, -⟩ := Layer.timeRows_parA_aux_grows hab hg'
  have hlam0 : 0 ≤ lam := by linarith
  have hratio : lam / (N * l) ≤ 1 := (div_le_one (by positivity)).mpr hlamNl
  have hratio0 : 0 ≤ lam / (N * l) := by positivity
  obtain ⟨hsm, hrowg⟩ := hst hab xc hok hxc X Mt γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hxcr N hN l hl g
      _ lam hg hμ hr0
  obtain ⟨hsm', hrowg'⟩ := hst hab xc hok hxc X Mt γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hxcr N hN l hl g'
      _ lam hg' hμ hr0
  have hPSs : ∀ k, Layer.EnvSmooth (Icc a b) (PS k) := fun k ↦ (hsm Mt k).1
  have hQSs : ∀ k, Layer.EnvSmooth (Icc a b) (QS k) := fun k ↦ (hsm Mt k).2.2.1
  have hPCs : ∀ k, Layer.EnvSmooth (Icc a b) (PC k) := fun k ↦ (hsm' Mt k).2.1
  have hQCs : ∀ k, Layer.EnvSmooth (Icc a b) (QC k) := fun k ↦ (hsm' Mt k).2.2.2.1
  set Cγ : ℝ := Cs * (γ + CX + Ξ₀ + Ξc) ^ es with hCγ
  have hb0 : 0 ≤ γ + CX + Ξ₀ + Ξc := by
    have := (hX a (left_mem_Icc.2 hab.le)).one_le_γ; have :=
      (hX a (left_mem_Icc.2 hab.le)).CX_pos; linarith
  have hCγ0 : 0 ≤ Cγ := by positivity
  have hpc0 : ∀ n t, 0 ≤ Layer.phaseConv G1 (μ * Θ) n t := fun n t ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hG1 i t) (pow_nonneg (by nlinarith) _)
  have hscale : ∀ n t, Layer.phaseConv (fun i t ↦ G1 i t * l) (μ * Θ) n t / (N * l) =
      Layer.phaseConv G1 (μ * Θ) n t / N := by
    intro n t; rw [Layer.timeRows_quad_pres_aux_pcScale]; exact mul_div_mul_right _ _ (ne_of_gt hl0)
  have hrows : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (k : Fin 2) (v : List (Fin 2)), v.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ PS k s x) (Icc a b) t) y| ≤
          (Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N)) * lam ^ v.length ∧
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ QS k s x) (Icc a b) t) y| ≤
          (Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)))) * lam ^ v.length ∧
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ PC k s x) (Icc a b) t) y| ≤
          (Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N)) * lam ^ v.length ∧
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ QC k s x) (Icc a b) t) y| ≤
          (Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)))) * lam ^ v.length := by
    intro n hn t ht k v hv y
    obtain ⟨h1, -, h3, -⟩ := hrowg n hn t ht v.length Mt (by omega)
    obtain ⟨-, h2, -, h4⟩ := hrowg' n hn t ht v.length Mt (by omega)
    rw [hscale] at h1 h2 h3 h4
    have hA0 : 0 ≤ Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N * lam ^ v.length) := by
      have := hpc0 n t; positivity
    have hB0 :
        0 ≤ Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)) * lam ^ v.length) := by
      have := hpc0 n t; positivity
    have r1 := Layer.timeRows_quad_pres_aux_vrow hab (fun s x ↦
        vParSRing rg (xc s) N l (X s) (g s) Mt x) (fun k ↦ hPSs k) n t ht
      v.length hA0 h1 k v le_rfl y
    have r2 := Layer.timeRows_quad_pres_aux_vrow hab (fun s x ↦
        vParCRing rg (xc s) N l (X s) (g' s) Mt x) (fun k ↦ hPCs k) n t ht
      v.length hA0 h2 k v le_rfl y
    have r3 := Layer.timeRows_quad_pres_aux_vrow hab (fun s x ↦
        vPerpSRing rg (xc s) N l (X s) (g s) Mt x) (fun k ↦ hQSs k) n t ht
      v.length hB0 h3 k v le_rfl y
    have r4 := Layer.timeRows_quad_pres_aux_vrow hab (fun s x ↦
        vPerpCRing rg (xc s) N l (X s) (g' s) Mt x) (fun k ↦ hQCs k) n t ht
      v.length hB0 h4 k v le_rfl y
    refine ⟨r1.trans (le_of_eq (by ring)), r3.trans (le_of_eq (by ring)),
        r2.trans (le_of_eq (by ring)),
      r4.trans (le_of_eq (by ring))⟩
  have hWfacts : ∀ k, Layer.EnvSmooth (Icc a b) (W k) ∧ ∀ n ≤ jm, ∀ t ∈ Icc a b,
      ∀ (v : List (Fin 2)),
      v.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ W k s x) (Icc a b) t) y| ≤
        (4 * Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N)) * lam ^ v.length := by
    intro k
    have hSs := fun n t (ht : t ∈ Icc a b) ↦
        (Layer.timeRows_quad_pres_aux_lin2 hab (S := univ) (PS k) (QS k) (hPSs k) (hQSs k)
      1 1 n m (Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N))
        (Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)))) lam t ht)
    have hCc := fun n t (ht : t ∈ Icc a b) ↦
        (Layer.timeRows_quad_pres_aux_lin2 hab (S := univ) (PC k) (QC k) (hPCs k) (hQCs k)
      1 1 n m (Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N))
        (Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)))) lam t ht)
    have hSs1 :=
      (hSs 0 a (left_mem_Icc.2 hab.le) (fun v hv y _ ↦
          ((hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).1))
      (fun v hv y _ ↦ ((hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).2.1))).1
    have hCc1 :=
      (hCc 0 a (left_mem_Icc.2 hab.le) (fun v hv y _ ↦
          ((hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).2.2.1))
      (fun v hv y _ ↦ ((hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).2.2.2))).1
    have hWk := fun n t (ht : t ∈ Icc a b) ↦
        Layer.timeRows_quad_pres_aux_lin2 hab (S := univ) _ _ hSs1 hCc1 1 ε n m
      (|1| * (Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N)) +
        |1| * (Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)))))
      (|1| * (Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N)) +
        |1| * (Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N * (lam / (N * l))))) lam t ht
    refine ⟨(hWk 0 a (left_mem_Icc.2 hab.le) (fun v hv y hy ↦ ?_) (fun v hv y hy ↦ ?_)).1, ?_⟩
    · exact (hSs 0 a (left_mem_Icc.2 hab.le) (fun v hv y _ ↦
          ((hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).1))
        (fun v hv y _ ↦ ((hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).2.1))).2
          v hv y hy
    · exact (hCc 0 a (left_mem_Icc.2 hab.le) (fun v hv y _ ↦
          ((hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).2.2.1))
        (fun v hv y _ ↦ ((hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).2.2.2))).2
          v hv y hy
    intro n hn t ht v hv y
    have h := (hWk n t ht
      (fun v hv y hy ↦ (hSs n t ht (fun v hv y _ ↦ ((hrows n hn t ht k v hv y).1))
        (fun v hv y _ ↦ ((hrows n hn t ht k v hv y).2.1))).2 v hv y hy)
      (fun v hv y hy ↦ (hCc n t ht (fun v hv y _ ↦ ((hrows n hn t ht k v hv y).2.2.1))
        (fun v hv y _ ↦ ((hrows n hn t ht k v hv y).2.2.2))).2 v hv y hy)).2 v hv y (mem_univ _)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam0 _))
    rw [abs_one]
    have hP := hpc0 n t
    have hε0 := abs_nonneg ε
    have : Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N * (lam / (N * l))) ≤
        Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N) := by
      have :=
        mul_le_of_le_one_right
          (by positivity : 0 ≤ Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N)) hratio
      linarith [this]
    nlinarith [mul_nonneg hCγ0 (div_nonneg hP hN0.le)]
  have hWpfacts : ∀ k, Layer.EnvSmooth (Icc a b) (Wp k) ∧ ∀ n ≤ jm, ∀ t ∈ Icc a b,
      ∀ (v : List (Fin 2)), v.length ≤ m →
      ∀ y : R2, |iteratedPartialDeriv v (fun x ↦
        iteratedDerivWithin n (fun s ↦ Wp k s x) (Icc a b) t) y| ≤
        (2 * Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)))) * lam ^ v.length := by
    intro k
    have hL := fun n t (ht : t ∈ Icc a b) ↦
        Layer.timeRows_quad_pres_aux_lin2 hab (S := univ) (QS k) (QC k) (hQSs k) (hQCs k)
      1 ε n m (Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N * (lam / (N * l))))
      (Cγ * (Layer.phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)))) lam t ht
    refine ⟨(hL 0 a (left_mem_Icc.2 hab.le) (fun v hv y _ ↦
        (hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).2.1)
      (fun v hv y _ ↦ (hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).2.2.2)).1, ?_⟩
    intro n hn t ht v hv y
    have h := (hL n t ht (fun v hv y _ ↦ (hrows n hn t ht k v hv y).2.1)
      (fun v hv y _ ↦ (hrows n hn t ht k v hv y).2.2.2)).2 v hv y (mem_univ _)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam0 _))
    rw [abs_one]
    have hP := hpc0 n t
    nlinarith [mul_nonneg hCγ0 (mul_nonneg (div_nonneg hP hN0.le) hratio0)]
  refine ⟨fun k ↦ (hWfacts k).1, fun k ↦ (hWpfacts k).1, ?_, ?_, fun n hn t ht k v hv y ↦ ?_,
    fun n hn t ht k v hv y ↦ ?_⟩
  · intro s _ x k
    change (vParSRing rg (xc s) N l (X s) (g s) Mt x +
        vPerpSRing rg (xc s) N l (X s) (g s) Mt x) k +
        ε * (vParCRing rg (xc s) N l (X s) (g' s) Mt x +
          vPerpCRing rg (xc s) N l (X s) (g' s) Mt x) k = _
    rw [PiLp.add_apply, PiLp.add_apply]
    show _ = 1 * (1 * vParSRing rg (xc s) N l (X s) (g s) Mt x k +
        1 * vPerpSRing rg (xc s) N l (X s) (g s) Mt x k) +
      ε * (1 * vParCRing rg (xc s) N l (X s) (g' s) Mt x k +
        1 * vPerpCRing rg (xc s) N l (X s) (g' s) Mt x k)
    ring
  · intro s _ x
    have hc := Layer.perpGrad_dot_grad_eq_zero (X s) x
    have hPS : PS 0 s x * pd 0 (X s) x + PS 1 s x * pd 1 (X s) x = 0 := by
      change vParSRing rg (xc s) N l (X s) (g s) Mt x 0 * pd 0 (X s) x +
          vParSRing rg (xc s) N l (X s) (g s) Mt x 1 * pd 1 (X s) x = 0
      unfold vParSRing
      rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      linear_combination ((rg.radN (xc s) x)⁻¹ *
          (N * l * (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) Mt x).re)) * hc
    have hPC : PC 0 s x * pd 0 (X s) x + PC 1 s x * pd 1 (X s) x = 0 := by
      change vParCRing rg (xc s) N l (X s) (g' s) Mt x 0 * pd 0 (X s) x +
          vParCRing rg (xc s) N l (X s) (g' s) Mt x 1 * pd 1 (X s) x = 0
      unfold vParCRing
      rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      linear_combination ((rg.radN (xc s) x)⁻¹ *
          (N * l * (ARing rg (xc s) N (Layer.phiL l (X s)) (g' s) Mt x).im)) * hc
    change (1 * (1 * PS 0 s x + 1 * QS 0 s x) + ε * (1 * PC 0 s x + 1 * QC 0 s x)) * pd 0 (X s) x +
        (1 * (1 * PS 1 s x + 1 * QS 1 s x) + ε * (1 * PC 1 s x + 1 * QC 1 s x)) * pd 1 (X s) x =
      (1 * QS 0 s x + ε * QC 0 s x) * pd 0 (X s) x + (1 * QS 1 s x + ε * QC 1 s x) * pd 1 (X s) x
    linear_combination hPS + ε * hPC
  · exact ((hWfacts k).2 n hn t ht v hv y).trans (le_of_eq (by rw [hCγ]))
  · exact ((hWpfacts k).2 n hn t ht v hv y).trans (le_of_eq (by rw [hCγ]))

/-- Time rows of one pair of slots of the quadratic presentation, with the two-family convolution
`phaseConv2 G1 G2`. -/
private theorem timeRows_quad_pres_ring_s_rc_2_aux_pair {jm m Mt : ℕ} {Cs : ℝ}
    {es : ℕ} (hCs : 0 ≤ Cs)
    (rg : RingGeom)
    (hst : ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
      ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm (m + 2 * Mt + 2) → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      (∀ (K : ℕ) (k : Fin 2), Layer.EnvSmooth (Icc a b) (fun s x ↦
        vParSRing rg (xc s) N l (X s) (g s) K x k) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ vParCRing rg (xc s) N l (X s) (g s) K x k) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ vPerpSRing rg (xc s) N l (X s) (g s) K x k) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ vPerpCRing rg (xc s) N l (X s) (g s) K x k) ∧
        ∀ t ∈ Icc a b, tsupport (fun x ↦ vSRing rg (xc t) N l (X t) (g t) K x k) ⊆ tsupport (g t) ∧
          tsupport (fun x ↦ vCRing rg (xc t) N l (X t) (g t) K x k) ⊆ tsupport (g t)) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ j K : ℕ, j + 2 * K + 2 ≤ m + 2 * Mt + 2 →
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vParSRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) ∧
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vParCRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) ∧
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vPerpSRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)) ∧
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vPerpCRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)))
    {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ : ℝ)
    (hX : ∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) Mt γ CX ℓ')
    (hXr : Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ)
    (xc : ℝ → R2) (hok : ∀ t ∈ Icc a b, rg.NodeOK (xc t)) (hxc : ContDiffOn ℝ ∞ xc (Icc a b))
    (Ξc : ℝ) (hΞc : 1 ≤ Ξc)
    (hxcr : ∀ n, 1 ≤ n → n ≤ jm →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n)
    (N : ℝ) (hN : 1 ≤ N) (L l₁ l₂ : ℕ) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₂L : l₂ ≤ L)
    (g g' h h' : ℝ → R2 → ℝ) (G1 G2 : ℕ → ℝ → ℝ) (lam : ℝ)
    (hG1 : ∀ i t, 0 ≤ G1 i t) (hG2 : ∀ i t, 0 ≤ G2 i t) (hμ : μ ≤ lam) (hr0 : rg.r₀⁻¹ ≤ lam)
    (hg : Layer.EnvTimeRows (Icc a b) g ℓ' (fun i t ↦ G1 i t * l₁) lam (N * l₁) jm (m + 2 * Mt + 2))
    (hg' : Layer.EnvTimeRows (Icc a b) g' ℓ' (fun i t ↦ G1 i t * l₁) lam
      (N * l₁) jm (m + 2 * Mt + 2))
    (hh : Layer.EnvTimeRows (Icc a b) h ℓ' G2 lam (N * l₂) jm (m + 2 * Mt + 2))
    (hh' : Layer.EnvTimeRows (Icc a b) h' ℓ' G2 lam (N * l₂) jm (m + 2 * Mt + 2))
    (ε σ : ℝ) (hε : |ε| ≤ 1) (hσ : |σ| ≤ 1) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦
      (vSRing rg (xc s) N l₁ (X s) (g s) Mt x 0 + ε * vCRing rg (xc s) N l₁ (X s) (g' s) Mt x 0) *
        (pd 0 (h s) x + σ * (h' s x * (N * l₂ * pd 0 (X s) x))) +
      (vSRing rg (xc s) N l₁ (X s) (g s) Mt x 1 + ε * vCRing rg (xc s) N l₁ (X s) (g' s) Mt x 1) *
        (pd 1 (h s) x + σ * (h' s x * (N * l₂ * pd 1 (X s) x)))) ∧
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦
        (vSRing rg (xc s) N l₁ (X s) (g s) Mt x 0 +
          ε * vCRing rg (xc s) N l₁ (X s) (g' s) Mt x 0) *
          (pd 0 (h s) x + σ * (h' s x * (N * l₂ * pd 0 (X s) x))) +
        (vSRing rg (xc s) N l₁ (X s) (g s) Mt x 1 +
          ε * vCRing rg (xc s) N l₁ (X s) (g' s) Mt x 1) *
          (pd 1 (h s) x + σ * (h' s x * (N * l₂ * pd 1 (X s) x))))
        (Icc a b) t) y| ≤
      ((8 * 4 ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3) * (Cs * (γ + CX + Ξ₀ + Ξc) ^ (es + 1)) *
        (Layer.phaseConv2 G1 G2 (μ * Θ) n t * ((L : ℝ) + 1) / N * lam)) * lam ^ w.length := by
  have hX0 := phaseRows0_of_phaseRegimeRing rg hab.le hX
  have hγ := hX0.one_le_γ
  have hCX := hX0.CX_pos
  have hΞ₀ := hXr.2.1
  obtain ⟨hWs, hWps, hid, hpar, hWb, hWpb⟩ :=
    timeRows_quad_pres_ring_s_rc_2_aux_W hCs rg hst hab X Mt γ CX ℓ' Ξ₀ μ Θ hX hXr xc hok
        hxc Ξc hΞc hxcr
    N hN l₁ hl₁ g g' G1 lam hG1 hμ hr0 hg hg' ε hε m le_rfl
  set W : Fin 2 → ℝ → R2 → ℝ :=
    fun k s x ↦ 1 * (1 * vParSRing rg (xc s) N l₁ (X s) (g s) Mt x k +
        1 * vPerpSRing rg (xc s) N l₁ (X s) (g s) Mt x k) +
    ε * (1 * vParCRing rg (xc s) N l₁ (X s) (g' s) Mt x k +
      1 * vPerpCRing rg (xc s) N l₁ (X s) (g' s) Mt x k)
  set Wp : Fin 2 → ℝ → R2 → ℝ := fun k s x ↦ 1 * vPerpSRing rg (xc s) N l₁ (X s) (g s) Mt x k +
      ε * vPerpCRing rg (xc s) N l₁ (X s) (g' s) Mt x k
  exact Layer.timeRows_quad_pres_aux_pairOf hCs hab X hX0 hXr (by linarith)
      (by linarith) N hN L l₁ l₂
      hl₁ hl₂ hl₂L h h' G1 G2
    lam hG1 hG2 hμ hh hh' σ hσ
    (fun k s x ↦ vSRing rg (xc s) N l₁ (X s) (g s) Mt x k +
      ε * vCRing rg (xc s) N l₁ (X s) (g' s) Mt x k) W Wp hWs hWps hid hpar hWb hWpb

/-- Time rows of the quadratic presentation `vM(P) · ∇Q`:
`C (γ + CX + Ξ₀ + Ξc) ^ e phaseConv2 G1 G2 (μ Θ) n (L + 1)³ / N λ ^ (m + 1)`. -/
theorem timeRows_quad_pres_ring : ∀ (rg : RingGeom) (jm m Mt L : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (Xt : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (Xt t) Mt γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) Xt (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (P Q : Analysis.Pres) (G1 G2 : ℕ → ℝ → ℝ) (lam : ℝ),
      (∀ i t, 0 ≤ G1 i t) → (∀ i t, 0 ≤ G2 i t) → μ ≤ lam → rg.r₀⁻¹ ≤ lam → P.L ≤ L → Q.L ≤ L →
      (∀ (s : Fin 2) (t : ℝ), P.g 0 s t = fun _ ↦ 0) →
      (∀ (s : Fin 2) (t : ℝ), Q.g 0 s t = fun _ ↦ 0) →
      (∀ l : ℕ, 1 ≤ l → l ≤ P.L → ∀ s : Fin 2,
          Layer.EnvTimeRows (Icc a b) (P.g l s) ℓ' (fun i t ↦ G1 i t * l) lam (N * l) jm
            (m + 2 * Mt + 2)) →
      (∀ l : ℕ, 1 ≤ l → l ≤ Q.L → ∀ s : Fin 2,
          Layer.EnvTimeRows (Icc a b) (Q.g l s) ℓ' G2 lam (N * l) jm (m + 2 * Mt + 2)) →
      ∀ (l : ℕ) (s : Fin 2),
        Layer.EnvSmooth (Icc a b) ((Analysis.Pres.dot (fun q ↦ vMpres rg xc Mt Xt N P q) (fun q ↦
          Layer.presGrad Xt N q Q)).g l s) ∧
        ∀ n ≤ jm, ∀ t ∈ Icc a b,
          Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s' ↦
            (Analysis.Pres.dot (fun q ↦ vMpres rg xc Mt Xt N P q) (fun q ↦
              Layer.presGrad Xt N q Q)).g l s s' x) (Icc a b) t) ≤
            ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
              (Layer.phaseConv2 G1 G2 (μ * Θ) n t * ((L : ℝ) + 1) ^ 3 / N * lam ^ (m + 1))) := by
  intro rg jm m Mt L
  obtain ⟨Cs, hCs, es, hst⟩ := timeRows_vring rg jm (m + 2 * Mt + 2)
  set κ : ℝ := (8 * 4 ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3) * Cs with hκ
  refine ⟨2 * κ, by positivity, es + 1, ?_⟩
  intro a b hab xc hok hxc Xt γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hxcr N hN P Q G1 G2 lam hG1 hG2 hμ hr0
      hPL hQL _ hQ0 hEP hEQ l s
  have hXr' := hXr
  obtain ⟨_, hΞ₀, hμ1, hΘ1, -⟩ := hXr'
  have hγ := (hX a (left_mem_Icc.2 hab.le)).one_le_γ
  have hCX := (hX a (left_mem_Icc.2 hab.le)).CX_pos
  have hR0 : 0 ≤ μ * Θ := by nlinarith
  have hlam1 : 1 ≤ lam := hμ1.trans hμ
  have hlam0 : 0 ≤ lam := by linarith
  set D := Analysis.Pres.dot (fun q ↦ vMpres rg xc Mt Xt N P q) (fun q ↦
      Layer.presGrad Xt N q Q) with hDdef
  have hVg0 : ∀ (q : Fin 2) (l₂ : ℕ) (s' : ℝ) (x : R2), (Layer.presGrad Xt N q Q).g l₂ 0 s' x =
      pd q (Q.g l₂ 0 s') x - Q.g l₂ 1 s' x * (N * l₂ * pd q (Xt s') x) := fun _ _ _ _ ↦ rfl
  have hVg1 : ∀ (q : Fin 2) (l₂ : ℕ) (s' : ℝ) (x : R2), (Layer.presGrad Xt N q Q).g l₂ 1 s' x =
      pd q (Q.g l₂ 1 s') x + Q.g l₂ 0 s' x * (N * l₂ * pd q (Xt s') x) := fun _ _ _ _ ↦ rfl
  have hU0 : ∀ (q a' : Fin 2) (s' : ℝ) (x : R2), (vMpres rg xc Mt Xt N P q).g 0 a' s' x = 0 :=
    fun q a' s' x ↦ by
    rw [piece_bands_ring_s_cyl_8_aux_vM0]
  have hV0 : ∀ (q b' : Fin 2) (s' : ℝ) (x : R2), (Layer.presGrad Xt N q Q).g 0 b' s' x = 0 := by
    intro q b' s' x
    have hpd : ∀ b'', pd q (Q.g 0 b'' s') x = 0 := fun b'' ↦ by rw [hQ0 b'' s']; simp [pd]
    have hb : b' = 0 ∨ b' = 1 := by fin_cases b' <;> simp
    rcases hb with rfl | rfl
    · rw [hVg0, hpd, hQ0 1 s']; simp
    · rw [hVg1, hpd, hQ0 0 s']; simp
  set PiF : Fin 2 → Fin 2 → ℕ → ℕ → ℝ → R2 → ℝ := fun a' b' l₁ l₂ s' x ↦
    (vMpres rg xc Mt Xt N P 0).g l₁ a' s' x * (Layer.presGrad Xt N 0 Q).g l₂ b' s' x +
      (vMpres rg xc Mt Xt N P 1).g l₁ a' s' x * (Layer.presGrad Xt N 1 Q).g l₂ b' s' x with hPiF
  set cb : ℕ → ℝ → ℝ := fun n t ↦ κ * (γ + CX + Ξ₀ + Ξc) ^ (es + 1) *
    (Layer.phaseConv2 G1 G2 (μ * Θ) n t * ((L : ℝ) + 1) / N * lam) with hcb
  have hcb0 : ∀ n t, 0 ≤ cb n t := by
    intro n t
    have hP2 :=
      (Layer.timeRows_quad_pres_aux_pcTwo G1 G2 (μ * Θ) n t (fun i ↦ hG1 i t)
        (fun i ↦ hG2 i t) hR0).1
    simp only [hcb]; positivity
  have hzero : ∀ F : ℝ → R2 → ℝ, (∀ s' x, F s' x = 0) → Layer.EnvSmooth (Icc a b) F ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s' ↦ F s' x) (Icc a b) t) y| ≤
            cb n t * lam ^ w.length := by
    intro F hF
    obtain rfl : F = fun _ _ ↦ (0 : ℝ) := funext fun s' ↦ funext fun x ↦ hF s' x
    refine ⟨contDiffOn_const, fun n _ t _ w _ y ↦ ?_⟩
    have h0 : (fun _ : R2 ↦ iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) t) =
        fun _ ↦ 0 := by
      norm_num
    rw [h0, Analysis.iterPartial_zero w, abs_zero]
    exact mul_nonneg (hcb0 n t) (pow_nonneg hlam0 _)
  have hPi : ∀ l₁ ≤ P.L, ∀ l₂ ≤ Q.L, ∀ a' b' : Fin 2, Layer.EnvSmooth (Icc a b) (PiF a' b' l₁ l₂) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s' ↦ PiF a' b' l₁ l₂ s' x) (Icc a b) t) y| ≤
          cb n t * lam ^ w.length := by
    intro l₁ hl₁ l₂ hl₂ a' b'
    rcases Nat.eq_zero_or_pos l₁ with h10 | h1p
    · subst h10
      exact hzero _ (fun s' x ↦ by simp only [hPiF, hU0]; ring)
    rcases Nat.eq_zero_or_pos l₂ with h20 | h2p
    · subst h20
      exact hzero _ (fun s' x ↦ by simp only [hPiF, hV0]; ring)
    have hl₂L : l₂ ≤ L := hl₂.trans hQL
    have hUW : ∀ s' ∈ Icc a b, ∀ (k : Fin 2) (x : R2),
        (vMpres rg xc Mt Xt N P k).g l₁ 0 s' x =
          vSRing rg (xc s') N l₁ (Xt s') (P.g l₁ 0 s') Mt x k +
            (-1) * vCRing rg (xc s') N l₁ (Xt s') (P.g l₁ 1 s') Mt x k ∧
        (vMpres rg xc Mt Xt N P k).g l₁ 1 s' x =
          vSRing rg (xc s') N l₁ (Xt s') (P.g l₁ 1 s') Mt x k +
            1 * vCRing rg (xc s') N l₁ (Xt s') (P.g l₁ 0 s') Mt x k := by
      intro s' _ k x
      constructor
      · change (∑ q : Fin 2, Layer.requad q ((vSRing rg (xc s') N l₁ (Xt s') (P.g l₁ q s') Mt x) k)
            ((vCRing rg (xc s') N l₁ (Xt s') (P.g l₁ q s') Mt x) k) 0) = _
        rw [Fin.sum_univ_two]
        simp only [Layer.requad, Fin.isValue, ite_true, one_ne_zero, ite_false]
        ring
      · change (∑ q : Fin 2, Layer.requad q ((vSRing rg (xc s') N l₁ (Xt s') (P.g l₁ q s') Mt x) k)
            ((vCRing rg (xc s') N l₁ (Xt s') (P.g l₁ q s') Mt x) k) 1) = _
        rw [Fin.sum_univ_two]
        simp only [Layer.requad, Fin.isValue, ite_true, one_ne_zero, ite_false]
        ring
    have ha : a' = 0 ∨ a' = 1 := by fin_cases a' <;> simp
    have hb : b' = 0 ∨ b' = 1 := by fin_cases b' <;> simp
    have key : ∀ (ga gb : Fin 2) (ε : ℝ), |ε| ≤ 1 →
        (∀ s' ∈ Icc a b, ∀ (k : Fin 2) (x : R2), (vMpres rg xc Mt Xt N P k).g l₁ a' s' x =
          vSRing rg (xc s') N l₁ (Xt s') (P.g l₁ ga s') Mt x k +
            ε * vCRing rg (xc s') N l₁ (Xt s') (P.g l₁ gb s') Mt x k) →
        ∀ (ha hb : Fin 2) (σ : ℝ), |σ| ≤ 1 →
        (∀ (s' : ℝ) (k : Fin 2) (x : R2), (Layer.presGrad Xt N k Q).g l₂ b' s' x =
          pd k (Q.g l₂ ha s') x + σ * (Q.g l₂ hb s' x * (N * l₂ * pd k (Xt s') x))) →
        Layer.EnvSmooth (Icc a b) (PiF a' b' l₁ l₂) ∧
        ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
          |iteratedPartialDeriv w (fun x ↦
              iteratedDerivWithin n (fun s' ↦ PiF a' b' l₁ l₂ s' x) (Icc a b) t) y| ≤
            cb n t * lam ^ w.length := by
      intro ga gb ε hε hU ha hb σ hσ hV
      obtain ⟨hsm, hrow⟩ := timeRows_quad_pres_ring_s_rc_2_aux_pair hCs rg hst hab Xt γ CX ℓ' Ξ₀ μ Θ
          hX hXr xc hok hxc Ξc hΞc hxcr N hN L l₁ l₂ h1p h2p hl₂L
        (P.g l₁ ga) (P.g l₁ gb) (Q.g l₂ ha) (Q.g l₂ hb) G1 G2 lam hG1 hG2 hμ hr0
        (hEP l₁ h1p hl₁ ga) (hEP l₁ h1p hl₁ gb) (hEQ l₂ h2p hl₂ ha) (hEQ l₂ h2p hl₂ hb) ε σ hε hσ
      have hEq : ∀ s' ∈ Icc a b, ∀ x : R2, PiF a' b' l₁ l₂ s' x =
          (vSRing rg (xc s') N l₁ (Xt s') (P.g l₁ ga s') Mt x 0 +
            ε * vCRing rg (xc s') N l₁ (Xt s') (P.g l₁ gb s') Mt x 0) *
              (pd 0 (Q.g l₂ ha s') x + σ * (Q.g l₂ hb s' x * (N * l₂ * pd 0 (Xt s') x))) +
            (vSRing rg (xc s') N l₁ (Xt s') (P.g l₁ ga s') Mt x 1 +
              ε * vCRing rg (xc s') N l₁ (Xt s') (P.g l₁ gb s') Mt x 1) *
              (pd 1 (Q.g l₂ ha s') x + σ * (Q.g l₂ hb s' x * (N * l₂ * pd 1 (Xt s') x))) := by
        intro s' hs' x
        simp only [hPiF]
        rw [hU s' hs' 0 x, hU s' hs' 1 x, hV s' 0 x, hV s' 1 x]
      refine ⟨hsm.congr (fun z hz ↦ hEq z.1 hz.1 z.2), fun n hn t ht w hw y ↦ ?_⟩
      have hfun : (fun x ↦ iteratedDerivWithin n (fun s' ↦ PiF a' b' l₁ l₂ s' x) (Icc a b) t) =
          fun x ↦ iteratedDerivWithin n (fun s' ↦
            (vSRing rg (xc s') N l₁ (Xt s') (P.g l₁ ga s') Mt x 0 +
              ε * vCRing rg (xc s') N l₁ (Xt s') (P.g l₁ gb s') Mt x 0) *
                (pd 0 (Q.g l₂ ha s') x + σ * (Q.g l₂ hb s' x * (N * l₂ * pd 0 (Xt s') x))) +
              (vSRing rg (xc s') N l₁ (Xt s') (P.g l₁ ga s') Mt x 1 +
                ε * vCRing rg (xc s') N l₁ (Xt s') (P.g l₁ gb s') Mt x 1) *
                (pd 1 (Q.g l₂ ha s') x + σ * (Q.g l₂ hb s' x * (N * l₂ * pd 1 (Xt s') x))))
                  (Icc a b) t := by
        funext x; exact iteratedDerivWithin_congr (fun s' hs' ↦ hEq s' hs' x) ht
      rw [hfun]
      exact (hrow n hn t ht w hw y).trans (le_of_eq (by simp only [hcb, hκ]; ring))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact key 0 1 (-1) (by norm_num) (fun s' hs' k x ↦ (hUW s' hs' k x).1) 0 1 (-1) (by norm_num)
        (fun s' k x ↦ by rw [hVg0]; ring)
    · exact key 0 1 (-1) (by norm_num) (fun s' hs' k x ↦ (hUW s' hs' k x).1) 1 0 1 (by norm_num)
        (fun s' k x ↦ by rw [hVg1]; ring)
    · exact key 1 0 1 (by norm_num) (fun s' hs' k x ↦ (hUW s' hs' k x).2) 0 1 (-1) (by norm_num)
        (fun s' k x ↦ by rw [hVg0]; ring)
    · exact key 1 0 1 (by norm_num) (fun s' hs' k x ↦ (hUW s' hs' k x).2) 1 0 1 (by norm_num)
        (fun s' k x ↦ by rw [hVg1]; ring)
  set α1 : ℕ → ℕ → ℝ := fun l₁ l₂ ↦ (if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) +
    (if ((l₁ : ℤ) - l₂).natAbs = l then (((l₁ : ℤ) - l₂).sign : ℝ) / 2 else 0) with hα1
  set α2 : ℕ → ℕ → ℝ := fun l₁ l₂ ↦ (if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) -
    (if ((l₁ : ℤ) - l₂).natAbs = l then (((l₁ : ℤ) - l₂).sign : ℝ) / 2 else 0) with hα2
  set β1 : ℕ → ℕ → ℝ := fun l₁ l₂ ↦ (if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) +
    (if ((l₁ : ℤ) - l₂).natAbs = l then (1 : ℝ) / 2 else 0) with hβ1
  set β2 : ℕ → ℕ → ℝ := fun l₁ l₂ ↦ -((if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) -
    (if ((l₁ : ℤ) - l₂).natAbs = l then (1 : ℝ) / 2 else 0)) with hβ2
  set E : ℕ → ℕ → ℝ → R2 → ℝ := fun l₁ l₂ s' x ↦
    if s = 0 then α1 l₁ l₂ * PiF 0 1 l₁ l₂ s' x + α2 l₁ l₂ * PiF 1 0 l₁ l₂ s' x
    else β1 l₁ l₂ * PiF 1 1 l₁ l₂ s' x + β2 l₁ l₂ * PiF 0 0 l₁ l₂ s' x with hEdef
  have hwt : ∀ l₁ l₂, |α1 l₁ l₂| ≤ 1 ∧ |α2 l₁ l₂| ≤ 1 ∧ |β1 l₁ l₂| ≤ 1 ∧ |β2 l₁ l₂| ≤ 1 := by
    intro l₁ l₂
    have hσ := Layer.abs_int_sign_le_one ((l₁ : ℤ) - l₂)
    obtain ⟨w1, w2⟩ := Layer.abs_product_to_sum_weights_le (l₁ + l₂ = l)
        (((l₁ : ℤ) - l₂).natAbs = l) _ hσ
    obtain ⟨w3, w4⟩ := Layer.abs_product_to_sum_weights_le (l₁ + l₂ = l)
        (((l₁ : ℤ) - l₂).natAbs = l) 1 (by norm_num)
    refine ⟨w1, w2, w3, ?_⟩
    simp only [hβ2]; rw [abs_neg]; exact w4
  have hexp : ∀ s' x, D.g l s s' x = if l ≤ P.L + Q.L then
      ∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1), E l₁ l₂ s' x else 0 := by
    intro s' x
    have hUL : (vMpres rg xc Mt Xt N P 0).L = P.L := rfl
    have hVL : (Layer.presGrad Xt N 0 Q).L = Q.L := rfl
    rw [hDdef, Layer.pres_dot_coef_eq _ _ rfl rfl s' l s x, hUL, hVL]
    by_cases hl : l ≤ P.L + Q.L
    · rw [ite_eq_left hl, ite_eq_left hl]
      refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
      by_cases hs : s = 0
      · simp only [hEdef, hα1, hα2, hPiF, ite_eq_left hs]; split_ifs <;> ring
      · simp only [hEdef, hβ1, hβ2, hPiF, ite_eq_right hs]; split_ifs <;> ring
    · rw [ite_eq_right hl, ite_eq_right hl]
  by_cases hl : l ≤ P.L + Q.L
  swap
  · have hz : D.g l s = fun _ _ ↦ 0 := by funext s' x; rw [hexp s' x, ite_eq_right hl]
    rw [hz]
    refine ⟨contDiffOn_const, fun n _ t _ ↦ ?_⟩
    have h0 : (fun _ : R2 ↦ iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) t) =
        fun _ ↦ 0 := by
      norm_num
    rw [h0, Analysis.cnorm_zero]
    exact bot_le
  have hfunD : D.g l s = fun s' x ↦ ∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1),
      E l₁ l₂ s' x := by
    funext s' x; rw [hexp s' x, ite_eq_left hl]
  rw [hfunD]
  obtain ⟨hsm, hcn⟩ := Layer.timeRows_slotSum_of_products hab PiF hPL hQL cb hcb0 hlam1 hPi s α1 α2
      β1 β2 hwt E hEdef
  refine ⟨hsm, fun n hn t ht ↦ (hcn n hn t ht).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))⟩
  simp only [hcb]; ring

/-- Time rows of one pair of slots of the stretching presentation. -/
private theorem timeRows_stretch_pres_ring_s_rc_2_aux_pair {jm m Mt : ℕ} {Cs : ℝ}
    {es : ℕ} (hCs : 0 ≤ Cs)
    (rg : RingGeom)
    (hst : ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
      ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm (m + 2 * Mt + 2) → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      (∀ (K : ℕ) (k : Fin 2), Layer.EnvSmooth (Icc a b) (fun s x ↦
        vParSRing rg (xc s) N l (X s) (g s) K x k) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ vParCRing rg (xc s) N l (X s) (g s) K x k) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ vPerpSRing rg (xc s) N l (X s) (g s) K x k) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ vPerpCRing rg (xc s) N l (X s) (g s) K x k) ∧
        ∀ t ∈ Icc a b, tsupport (fun x ↦ vSRing rg (xc t) N l (X t) (g t) K x k) ⊆ tsupport (g t) ∧
          tsupport (fun x ↦ vCRing rg (xc t) N l (X t) (g t) K x k) ⊆ tsupport (g t)) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ j K : ℕ, j + 2 * K + 2 ≤ m + 2 * Mt + 2 →
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vParSRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) ∧
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vParCRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) ∧
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vPerpSRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)) ∧
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vPerpCRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)))
    {a b : ℝ} (hab : a < b) (xc : ℝ → R2) (hok : ∀ t ∈ Icc a b, rg.NodeOK (xc t))
    (hxc : ContDiffOn ℝ ∞ xc (Icc a b))
    (X : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ)
    (hX : ∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) Mt γ CX ℓ')
    (hXr : Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ)
    (hΞc : 1 ≤ Ξc) (hxcr : ∀ n, 1 ≤ n → n ≤ jm →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n)
    (N : ℝ) (hN : 1 ≤ N) (l₁ l₂ : ℕ) (hl₁ : 1 ≤ l₁)
    (g g' h : ℝ → R2 → ℝ) (G1 G2 : ℕ → ℝ → ℝ) (lam : ℝ)
    (hG1 : ∀ i t, 0 ≤ G1 i t) (hG2 : ∀ i t, 0 ≤ G2 i t) (hμ : μ ≤ lam) (hr0 : rg.r₀⁻¹ ≤ lam)
    (hg : Layer.EnvTimeRows (Icc a b) g ℓ' (fun i t ↦ G1 i t * l₁) lam (N * l₁) jm (m + 2 * Mt + 2))
    (hg' : Layer.EnvTimeRows (Icc a b) g' ℓ' (fun i t ↦ G1 i t * l₁) lam
      (N * l₁) jm (m + 2 * Mt + 2))
    (hh : Layer.EnvTimeRows (Icc a b) h ℓ' G2 lam (N * l₂) jm (m + 2 * Mt + 2))
    (ε : ℝ) (hε : |ε| ≤ 1) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦
      (vSRing rg (xc s) N l₁ (X s) (g s) Mt x 1 + ε * vCRing rg (xc s) N l₁ (X s) (g' s) Mt x 1) *
        h s x) ∧
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦
        (vSRing rg (xc s) N l₁ (X s) (g s) Mt x 1 +
          ε * vCRing rg (xc s) N l₁ (X s) (g' s) Mt x 1) * h s x)
        (Icc a b) t) y| ≤
      ((4 * 2 ^ m * 2 ^ jm * ((jm : ℝ) + 1) ^ 2) * (Cs * (γ + CX + Ξ₀ + Ξc) ^ es) *
        (Layer.phaseConv2 G1 G2 (μ * Θ) n t / N)) * lam ^ w.length := by
  have hXr' := hXr
  obtain ⟨_, hΞ₀, hμ1, hΘ1, -⟩ := hXr'
  have hN0 : 0 < N := by linarith
  have ha0 : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hγ := (hX a ha0).one_le_γ
  have hCX := (hX a ha0).CX_pos
  have hR0 : 0 ≤ μ * Θ := by nlinarith
  have hlam1 : 1 ≤ lam := hμ1.trans hμ
  have hlam0 : 0 ≤ lam := by linarith
  have hl1r : (0 : ℝ) < l₁ := by exact_mod_cast (by omega : 0 < l₁)
  have hpc0 : ∀ n t, 0 ≤ Layer.phaseConv G1 (μ * Θ) n t := fun n t ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hG1 i t) (pow_nonneg hR0 _)
  obtain ⟨hsmg, hrowg⟩ := hst hab xc hok hxc X Mt γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hxcr N hN l₁ hl₁ g
      _ lam hg hμ hr0
  obtain ⟨hsmg', hrowg'⟩ :=
    hst hab xc hok hxc X Mt γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hxcr N hN l₁ hl₁ g' _ lam hg' hμ hr0
  set uS : ℝ → R2 → ℝ := fun s x ↦
    1 * vParSRing rg (xc s) N l₁ (X s) (g s) Mt x 1 + 1 * vPerpSRing rg (xc s) N l₁ (X s) (g s)
      Mt x 1 with huS
  set uC : ℝ → R2 → ℝ := fun s x ↦
    1 * vParCRing rg (xc s) N l₁ (X s) (g' s) Mt x 1 + 1 * vPerpCRing rg (xc s) N l₁ (X s) (g' s)
      Mt x 1 with huC
  have hPSs : Layer.EnvSmooth (Icc a b) (fun s x ↦ vParSRing rg (xc s) N l₁ (X s) (g s) Mt x 1) :=
    (hsmg Mt 1).1
  have hQSs : Layer.EnvSmooth (Icc a b) (fun s x ↦ vPerpSRing rg (xc s) N l₁ (X s) (g s) Mt x 1) :=
    (hsmg Mt 1).2.2.1
  have hPCs : Layer.EnvSmooth (Icc a b) (fun s x ↦ vParCRing rg (xc s) N l₁ (X s) (g' s) Mt x 1) :=
    (hsmg' Mt 1).2.1
  have hQCs : Layer.EnvSmooth (Icc a b) (fun s x ↦
      vPerpCRing rg (xc s) N l₁ (X s) (g' s) Mt x 1) :=
    (hsmg' Mt 1).2.2.2.1
  obtain ⟨-, -, hlamNl, -, -, -, -⟩ := Layer.timeRows_parA_aux_grows hab hg
  have hNl : (0 : ℝ) < N * l₁ := mul_pos hN0 hl1r
  have hq1 : lam / (N * l₁) ≤ 1 := (div_le_one hNl).2 hlamNl
  set Ur : ℕ → ℝ → ℝ := fun n' t ↦
      Cs * (γ + CX + Ξ₀ + Ξc) ^ es * (Layer.phaseConv G1 (μ * Θ) n' t / N) with hUr
  have hUr0 : ∀ n' t, 0 ≤ Ur n' t := fun n' t ↦ by simp only [hUr]; have := hpc0 n' t; positivity
  have hscale : ∀ n' t, Layer.phaseConv (fun i t ↦ G1 i t * (l₁ : ℝ)) (μ * Θ) n' t / (N * l₁) =
      Layer.phaseConv G1 (μ * Θ) n' t / N := by
    intro n' t
    rw [Layer.timeRows_quad_pres_aux_pcScale]
    exact mul_div_mul_right _ _ (ne_of_gt hl1r)
  have hparts : ∀ n' ≤ jm, ∀ t ∈ Icc a b, ∀ (v : List (Fin 2)), v.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin n' (fun s ↦
            vParSRing rg (xc s) N l₁ (X s) (g s) Mt x 1) (Icc a b) t) y|
          ≤ Ur n' t * lam ^ v.length ∧
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin n' (fun s ↦
            vPerpSRing rg (xc s) N l₁ (X s) (g s) Mt x 1) (Icc a b) t) y|
          ≤ Ur n' t * lam ^ v.length ∧
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin n' (fun s ↦
            vParCRing rg (xc s) N l₁ (X s) (g' s) Mt x 1) (Icc a b) t) y|
          ≤ Ur n' t * lam ^ v.length ∧
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin n' (fun s ↦
            vPerpCRing rg (xc s) N l₁ (X s) (g' s) Mt x 1) (Icc a b) t) y|
          ≤ Ur n' t * lam ^ v.length := by
    intro n' hn' t ht v hv y
    obtain ⟨h1, -, h3, -⟩ := hrowg n' hn' t ht v.length Mt (by omega)
    obtain ⟨-, h2, -, h4⟩ := hrowg' n' hn' t ht v.length Mt (by omega)
    rw [hscale] at h1 h2 h3 h4
    have hpc := hpc0 n' t
    have hr1 : 0 ≤ Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
        (Layer.phaseConv G1 (μ * Θ) n' t / N * lam ^ v.length) := by positivity
    have hr2 : 0 ≤ Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
        (Layer.phaseConv G1 (μ * Θ) n' t / N * (lam / (N * l₁)) * lam ^ v.length) := by
      positivity
    have e1 : Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
        (Layer.phaseConv G1 (μ * Θ) n' t / N * lam ^ v.length) =
        Ur n' t * lam ^ v.length := by
      linarith
    have e2 : Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
        (Layer.phaseConv G1 (μ * Θ) n' t / N * (lam / (N * l₁)) * lam ^ v.length) ≤
        Ur n' t * lam ^ v.length := by
      calc Cs * (γ + CX + Ξ₀ + Ξc) ^ es * (Layer.phaseConv G1 (μ * Θ) n' t / N *
          (lam / (N * l₁)) * lam ^ v.length)
          ≤ Cs * (γ + CX + Ξ₀ + Ξc) ^ es *
            (Layer.phaseConv G1 (μ * Θ) n' t / N * 1 * lam ^ v.length) := by gcongr
        _ = Ur n' t * lam ^ v.length := by simp only [hUr]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (Layer.timeRows_quad_pres_aux_vrow hab (fun s x ↦
          vParSRing rg (xc s) N l₁ (X s) (g s) Mt x)
        (fun k ↦ (hsmg Mt k).1) n' t ht v.length hr1 h1 1 v le_rfl y).trans (le_of_eq e1)
    · exact (Layer.timeRows_quad_pres_aux_vrow hab (fun s x ↦
          vPerpSRing rg (xc s) N l₁ (X s) (g s) Mt x)
        (fun k ↦ (hsmg Mt k).2.2.1) n' t ht v.length hr2 h3 1 v le_rfl y).trans e2
    · exact (Layer.timeRows_quad_pres_aux_vrow hab (fun s x ↦
          vParCRing rg (xc s) N l₁ (X s) (g' s) Mt x)
        (fun k ↦ (hsmg' Mt k).2.1) n' t ht v.length hr1 h2 1 v le_rfl y).trans (le_of_eq e1)
    · exact (Layer.timeRows_quad_pres_aux_vrow hab (fun s x ↦
          vPerpCRing rg (xc s) N l₁ (X s) (g' s) Mt x)
        (fun k ↦ (hsmg' Mt k).2.2.2.1) n' t ht v.length hr2 h4 1 v le_rfl y).trans e2
  have hUS := fun n' (hn' : n' ≤ jm) t (ht : t ∈ Icc a b) ↦
    Layer.timeRows_quad_pres_aux_lin2 hab (S := univ) _ _ hPSs hQSs 1 1 n' m (Ur n' t)
      (Ur n' t) lam t ht
      (fun w hw y _ ↦ (hparts n' hn' t ht w hw y).1) (fun w hw y _ ↦
        (hparts n' hn' t ht w hw y).2.1)
  have hUC := fun n' (hn' : n' ≤ jm) t (ht : t ∈ Icc a b) ↦
    Layer.timeRows_quad_pres_aux_lin2 hab (S := univ) _ _ hPCs hQCs 1 1 n' m (Ur n' t)
      (Ur n' t) lam t ht
      (fun w hw y _ ↦ (hparts n' hn' t ht w hw y).2.2.1) (fun w hw y _ ↦
        (hparts n' hn' t ht w hw y).2.2.2)
  have huSs : Layer.EnvSmooth (Icc a b) uS := (hUS 0 (Nat.zero_le _) a ha0).1
  have huCs : Layer.EnvSmooth (Icc a b) uC := (hUC 0 (Nat.zero_le _) a ha0).1
  have hUSb : ∀ n' ≤ jm, ∀ t ∈ Icc a b, ∀ (v : List (Fin 2)), v.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ uS s x) (Icc a b) t) y| ≤
          (2 * Ur n' t) * lam ^ v.length := by
    intro n' hn' t ht v hv y
    have h := (hUS n' hn' t ht).2 v hv y (mem_univ _)
    refine h.trans (le_of_eq ?_)
    rw [abs_one]; ring
  have hUCb : ∀ n' ≤ jm, ∀ t ∈ Icc a b, ∀ (v : List (Fin 2)), v.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ uC s x) (Icc a b) t) y| ≤
          (2 * Ur n' t) * lam ^ v.length := by
    intro n' hn' t ht v hv y
    have h := (hUC n' hn' t ht).2 v hv y (mem_univ _)
    refine h.trans (le_of_eq ?_)
    rw [abs_one]; ring
  have hu : Layer.EnvSmooth (Icc a b) (fun s x ↦ 1 * uS s x + ε * uC s x) ∧
      ∀ n' ≤ jm, ∀ t ∈ Icc a b,
      ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n' (fun s ↦ 1 * uS s x + ε * uC s x) (Icc a b) t) y| ≤
          (4 * Ur n' t) * lam ^ w.length := by
    refine ⟨(Layer.timeRows_quad_pres_aux_lin2 hab (S := univ) uS uC huSs huCs 1 ε 0 m (2 * Ur 0 a)
        (2 * Ur 0 a) lam a ha0
      (fun w hw y _ ↦ hUSb 0 (Nat.zero_le _) a ha0 w hw y) (fun w hw y _ ↦
        hUCb 0 (Nat.zero_le _) a ha0 w hw y)).1, ?_⟩
    intro n' hn' t ht w hw y
    have h2 :=
      (Layer.timeRows_quad_pres_aux_lin2 hab (S := univ) uS uC huSs huCs 1 ε n' m (2 * Ur n' t)
          (2 * Ur n' t) lam t ht
      (fun w hw y _ ↦ hUSb n' hn' t ht w hw y) (fun w hw y _ ↦ hUCb n' hn' t ht w hw y)).2 w
        hw y (mem_univ _)
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam0 _))
    have := hUr0 n' t
    rw [abs_one]
    nlinarith [abs_nonneg ε]
  obtain ⟨hhs, -, -, -, -, -, hhrow⟩ := Layer.timeRows_parA_aux_grows hab hh
  have hprod : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ (univ : Set R2),
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ (1 * uS s x + ε * uC s x) * h s x) (Icc a b) t) y| ≤
        2 ^ w.length * (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (4 * Ur i t) * G2 (n - i) t) * lam ^ w.length :=
    fun n hn t ht ↦ Layer.timeRows_quad_pres_aux_leib2 hab isOpen_univ (fun s x ↦
          1 * uS s x + ε * uC s x) h hu.1 hhs n m
      (fun n' ↦ 4 * Ur n' t) (fun n' ↦ G2 n' t) lam t ht
      (fun n' hn' w hw y _ ↦ hu.2 n' (hn'.trans hn) t ht w hw y)
      (fun n' hn' w hw y _ ↦ hhrow n' (hn'.trans hn) t ht w (by omega) y)
  have hEq : ∀ (s : ℝ) (x : R2),
      (vSRing rg (xc s) N l₁ (X s) (g s) Mt x 1 +
        ε * vCRing rg (xc s) N l₁ (X s) (g' s) Mt x 1) * h s x =
        (1 * uS s x + ε * uC s x) * h s x := by
    intro s x; simp only [huS, huC, one_mul, vSRing, vCRing, PiLp.add_apply]
  refine ⟨(hu.1.mul hhs).congr (fun z _ ↦ hEq z.1 z.2), fun n hn t ht w hw y ↦ ?_⟩
  have hfun : (fun x ↦ iteratedDerivWithin n (fun s ↦
        (vSRing rg (xc s) N l₁ (X s) (g s) Mt x 1 +
          ε * vCRing rg (xc s) N l₁ (X s) (g' s) Mt x 1) * h s x) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ (1 * uS s x + ε * uC s x) * h s x) (Icc a b) t := by
    cas
  rw [hfun]
  refine (hprod n hn t ht w hw y (mem_univ _)).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam0 _))
  obtain ⟨hP2, hpcTwo⟩ := Layer.timeRows_quad_pres_aux_pcTwo G1 G2 (μ * Θ) n t (fun i ↦ hG1 i t)
      (fun i ↦ hG2 i t) hR0
  have hST := Layer.timeRows_quad_pres_aux_chooseSum n (fun i ↦ 4 * Ur i t) (fun i ↦ G2 (n - i) t)
    ((4 * (Cs * (γ + CX + Ξ₀ + Ξc) ^ es) / N) *
      (((n : ℝ) + 1) * Layer.phaseConv2 G1 G2 (μ * Θ) n t))
      (fun i hi ↦ by
      refine ⟨by have := hUr0 i t; have := hG2 (n - i) t; positivity, ?_⟩
      have h1 := hpcTwo i hi
      have h0 : 0 ≤ 4 * (Cs * (γ + CX + Ξ₀ + Ξc) ^ es) / N := by positivity
      calc 4 * Ur i t * G2 (n - i) t
          = (4 * (Cs * (γ + CX + Ξ₀ + Ξc) ^ es) / N) *
            (Layer.phaseConv G1 (μ * Θ) i t * G2 (n - i) t) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 h0)
  have h2w : (2 : ℝ) ^ w.length ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hw
  have h2n : (2 : ℝ) ^ n ≤ 2 ^ jm := pow_le_pow_right₀ (by norm_num) hn
  have hn1 : (n : ℝ) + 1 ≤ (jm : ℝ) + 1 := by cas
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (4 * Ur i t) * G2 (n - i) t :=
    Finset.sum_nonneg fun i _ ↦ by have := hUr0 i t; have := hG2 (n - i) t; positivity
  have hpcN : 0 ≤ Layer.phaseConv2 G1 G2 (μ * Θ) n t / N := div_nonneg hP2 hN0.le
  calc 2 ^ w.length * (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (4 * Ur i t) * G2 (n - i) t)
      ≤ 2 ^ m * (2 ^ n * ((n : ℝ) + 1) *
          ((4 * (Cs * (γ + CX + Ξ₀ + Ξc) ^ es) / N) *
            (((n : ℝ) + 1) * Layer.phaseConv2 G1 G2 (μ * Θ) n t))) :=
        mul_le_mul h2w hST hS0 (by positivity)
    _ = (2 ^ m * 2 ^ n * ((n : ℝ) + 1) ^ 2) * (4 * (Cs * (γ + CX + Ξ₀ + Ξc) ^ es)) *
          (Layer.phaseConv2 G1 G2 (μ * Θ) n t / N) := by ring
    _ ≤ (2 ^ m * 2 ^ jm * ((jm : ℝ) + 1) ^ 2) * (4 * (Cs * (γ + CX + Ξ₀ + Ξc) ^ es)) *
          (Layer.phaseConv2 G1 G2 (μ * Θ) n t / N) := by
        have h22 : 2 ^ m * 2 ^ n * ((n : ℝ) + 1) ^ 2 ≤ 2 ^ m * 2 ^ jm * ((jm : ℝ) + 1) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2n (by positivity))
            (pow_le_pow_left₀ (by positivity) hn1 2)
            (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h22 (by positivity)) hpcN
    _ = (4 * 2 ^ m * 2 ^ jm * ((jm : ℝ) + 1) ^ 2) * (Cs * (γ + CX + Ξ₀ + Ξc) ^ es) *
          (Layer.phaseConv2 G1 G2 (μ * Θ) n t / N) := by ring

/-- Time rows of the stretching presentation `vM_r(P) Q`:
`C (γ + CX + Ξ₀ + Ξc) ^ e phaseConv2 G1 G2 (μ Θ) n (L + 1)³ / N λ ^ m`. -/
theorem timeRows_stretch_pres_ring : ∀ (rg : RingGeom) (jm m Mt L : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (Xt : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (Xt t) Mt γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) Xt (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (P Q : Analysis.Pres) (G1 G2 : ℕ → ℝ → ℝ) (lam : ℝ),
      (∀ i t, 0 ≤ G1 i t) → (∀ i t, 0 ≤ G2 i t) → μ ≤ lam → rg.r₀⁻¹ ≤ lam → P.L ≤ L → Q.L ≤ L →
      (∀ (s : Fin 2) (t : ℝ), P.g 0 s t = fun _ ↦ 0) →
      (∀ (s : Fin 2) (t : ℝ), Q.g 0 s t = fun _ ↦ 0) →
      (∀ l : ℕ, 1 ≤ l → l ≤ P.L → ∀ s : Fin 2,
          Layer.EnvTimeRows (Icc a b) (P.g l s) ℓ' (fun i t ↦ G1 i t * l) lam (N * l) jm
            (m + 2 * Mt + 2)) →
      (∀ l : ℕ, 1 ≤ l → l ≤ Q.L → ∀ s : Fin 2,
          Layer.EnvTimeRows (Icc a b) (Q.g l s) ℓ' G2 lam (N * l) jm (m + 2 * Mt + 2)) →
      ∀ (l : ℕ) (s : Fin 2),
        Layer.EnvSmooth (Icc a b) ((Analysis.Pres.mul (vMpres rg xc Mt Xt N P 1) Q).g l s) ∧
        ∀ n ≤ jm, ∀ t ∈ Icc a b,
          Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s' ↦
            (Analysis.Pres.mul (vMpres rg xc Mt Xt N P 1) Q).g l s s' x) (Icc a b) t) ≤
            ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
              (Layer.phaseConv2 G1 G2 (μ * Θ) n t * ((L : ℝ) + 1) ^ 3 / N * lam ^ m)) := by
  intro rg jm m Mt L
  obtain ⟨Cs, hCs, es, hst⟩ := timeRows_vring rg jm (m + 2 * Mt + 2)
  set κ : ℝ := (4 * 2 ^ m * 2 ^ jm * ((jm : ℝ) + 1) ^ 2) * Cs with hκ
  refine ⟨2 * κ, by positivity, es, ?_⟩
  intro a b hab xc hok hxc Xt γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hxcr N hN P Q G1 G2 lam hG1 hG2 hμ hr0
      hPL hQL _ hQ0 hEP hEQ l s
  have hXr' := hXr
  obtain ⟨_, hΞ₀, hμ1, hΘ1, -⟩ := hXr'
  have ha0 : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hγ := (hX a ha0).one_le_γ
  have hCX := (hX a ha0).CX_pos
  have hR0 : 0 ≤ μ * Θ := by nlinarith
  have hlam1 : 1 ≤ lam := hμ1.trans hμ
  have hlam0 : 0 ≤ lam := by linarith
  have hU0 : ∀ (a' : Fin 2) (s' : ℝ) (x : R2), (vMpres rg xc Mt Xt N P 1).g 0 a' s' x = 0 :=
    fun a' s' x ↦ by
    rw [piece_bands_ring_s_cyl_8_aux_vM0]
  have hV0 : ∀ (b' : Fin 2) (s' : ℝ) (x : R2), Q.g 0 b' s' x = 0 := fun b' s' x ↦ by rw [hQ0 b' s']
  set PiF : Fin 2 → Fin 2 → ℕ → ℕ → ℝ → R2 → ℝ := fun a' b' l₁ l₂ s' x ↦
    (vMpres rg xc Mt Xt N P 1).g l₁ a' s' x * Q.g l₂ b' s' x with hPiF
  set cb : ℕ → ℝ → ℝ := fun n t ↦
      κ * (γ + CX + Ξ₀ + Ξc) ^ es * (Layer.phaseConv2 G1 G2 (μ * Θ) n t / N) with hcb
  have hcb0 : ∀ n t, 0 ≤ cb n t := by
    intro n t
    have hP2 :=
      (Layer.timeRows_quad_pres_aux_pcTwo G1 G2 (μ * Θ) n t (fun i ↦ hG1 i t)
        (fun i ↦ hG2 i t) hR0).1
    simp only [hcb]; positivity
  have hzero : ∀ F : ℝ → R2 → ℝ, (∀ s' x, F s' x = 0) → Layer.EnvSmooth (Icc a b) F ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s' ↦ F s' x) (Icc a b) t) y| ≤
            cb n t * lam ^ w.length := by
    intro F hF
    obtain rfl : F = fun _ _ ↦ (0 : ℝ) := funext fun s' ↦ funext fun x ↦ hF s' x
    refine ⟨contDiffOn_const, fun n _ t _ w _ y ↦ ?_⟩
    have h0 : (fun _ : R2 ↦ iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) t) =
        fun _ ↦ 0 := by
      norm_num
    rw [h0, Analysis.iterPartial_zero w, abs_zero]
    exact mul_nonneg (hcb0 n t) (pow_nonneg hlam0 _)
  have hPi : ∀ l₁ ≤ P.L, ∀ l₂ ≤ Q.L, ∀ a' b' : Fin 2, Layer.EnvSmooth (Icc a b) (PiF a' b' l₁ l₂) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s' ↦ PiF a' b' l₁ l₂ s' x) (Icc a b) t) y| ≤
          cb n t * lam ^ w.length := by
    intro l₁ hl₁ l₂ hl₂ a' b'
    rcases Nat.eq_zero_or_pos l₁ with h10 | h1p
    · subst h10
      exact hzero _ (fun s' x ↦ by simp only [hPiF, hU0]; ring)
    rcases Nat.eq_zero_or_pos l₂ with h20 | h2p
    · subst h20
      exact hzero _ (fun s' x ↦ by simp only [hPiF, hV0]; ring)
    have hUW : ∀ (s' : ℝ) (x : R2),
        (vMpres rg xc Mt Xt N P 1).g l₁ 0 s' x =
          vSRing rg (xc s') N l₁ (Xt s') (P.g l₁ 0 s') Mt x 1 +
            (-1) * vCRing rg (xc s') N l₁ (Xt s') (P.g l₁ 1 s') Mt x 1 ∧
        (vMpres rg xc Mt Xt N P 1).g l₁ 1 s' x =
          vSRing rg (xc s') N l₁ (Xt s') (P.g l₁ 1 s') Mt x 1 +
            1 * vCRing rg (xc s') N l₁ (Xt s') (P.g l₁ 0 s') Mt x 1 := by
      intro s' x
      constructor
      · change (∑ q : Fin 2, Layer.requad q ((vSRing rg (xc s') N l₁ (Xt s') (P.g l₁ q s') Mt x) 1)
            ((vCRing rg (xc s') N l₁ (Xt s') (P.g l₁ q s') Mt x) 1) 0) = _
        rw [Fin.sum_univ_two]
        simp only [Layer.requad, Fin.isValue, ite_true, one_ne_zero, ite_false]
        ring
      · change (∑ q : Fin 2, Layer.requad q ((vSRing rg (xc s') N l₁ (Xt s') (P.g l₁ q s') Mt x) 1)
            ((vCRing rg (xc s') N l₁ (Xt s') (P.g l₁ q s') Mt x) 1) 1) = _
        rw [Fin.sum_univ_two]
        simp only [Layer.requad, Fin.isValue, ite_true, one_ne_zero, ite_false]
        ring
    have key : ∀ (ga gb : Fin 2) (ε : ℝ), |ε| ≤ 1 →
        (∀ (s' : ℝ) (x : R2), (vMpres rg xc Mt Xt N P 1).g l₁ a' s' x =
          vSRing rg (xc s') N l₁ (Xt s') (P.g l₁ ga s') Mt x 1 +
            ε * vCRing rg (xc s') N l₁ (Xt s') (P.g l₁ gb s') Mt x 1) →
        Layer.EnvSmooth (Icc a b) (PiF a' b' l₁ l₂) ∧
        ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
          |iteratedPartialDeriv w (fun x ↦
              iteratedDerivWithin n (fun s' ↦ PiF a' b' l₁ l₂ s' x) (Icc a b) t) y| ≤
            cb n t * lam ^ w.length := by
      intro ga gb ε hε hU
      obtain ⟨hsm, hrow⟩ := timeRows_stretch_pres_ring_s_rc_2_aux_pair hCs rg hst hab xc hok hxc Xt
          γ CX ℓ' Ξ₀ μ Θ Ξc
        hX hXr hΞc hxcr N hN l₁ l₂ h1p (P.g l₁ ga) (P.g l₁ gb) (Q.g l₂ b') G1 G2 lam hG1 hG2 hμ hr0
        (hEP l₁ h1p hl₁ ga) (hEP l₁ h1p hl₁ gb) (hEQ l₂ h2p hl₂ b') ε hε
      have hEq : ∀ (s' : ℝ) (x : R2), PiF a' b' l₁ l₂ s' x =
          (vSRing rg (xc s') N l₁ (Xt s') (P.g l₁ ga s') Mt x 1 +
            ε * vCRing rg (xc s') N l₁ (Xt s') (P.g l₁ gb s') Mt x 1) *
            Q.g l₂ b' s' x := by
        intro s' x; simp only [hPiF]; rw [hU s' x]
      refine ⟨hsm.congr (fun z _ ↦ hEq z.1 z.2), fun n hn t ht w hw y ↦ ?_⟩
      have hfun : (fun x ↦ iteratedDerivWithin n (fun s' ↦ PiF a' b' l₁ l₂ s' x) (Icc a b) t) =
          fun x ↦ iteratedDerivWithin n (fun s' ↦
            (vSRing rg (xc s') N l₁ (Xt s') (P.g l₁ ga s') Mt x 1 +
              ε * vCRing rg (xc s') N l₁ (Xt s') (P.g l₁ gb s') Mt x 1) *
              Q.g l₂ b' s' x) (Icc a b) t := by cas
      rw [hfun]
      exact (hrow n hn t ht w hw y).trans (le_of_eq (by simp only [hcb, hκ]; ring))
    have ha : a' = 0 ∨ a' = 1 := by fin_cases a' <;> simp
    rcases ha with rfl | rfl
    · exact key 0 1 (-1) (by norm_num) (fun s' x ↦ (hUW s' x).1)
    · exact key 1 0 1 (by norm_num) (fun s' x ↦ (hUW s' x).2)
  set α1 : ℕ → ℕ → ℝ := fun l₁ l₂ ↦ (if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) +
    (if ((l₁ : ℤ) - l₂).natAbs = l then (((l₁ : ℤ) - l₂).sign : ℝ) / 2 else 0) with hα1
  set α2 : ℕ → ℕ → ℝ := fun l₁ l₂ ↦ (if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) -
    (if ((l₁ : ℤ) - l₂).natAbs = l then (((l₁ : ℤ) - l₂).sign : ℝ) / 2 else 0) with hα2
  set β1 : ℕ → ℕ → ℝ := fun l₁ l₂ ↦ (if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) +
    (if ((l₁ : ℤ) - l₂).natAbs = l then (1 : ℝ) / 2 else 0) with hβ1
  set β2 : ℕ → ℕ → ℝ := fun l₁ l₂ ↦ -((if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) -
    (if ((l₁ : ℤ) - l₂).natAbs = l then (1 : ℝ) / 2 else 0)) with hβ2
  set E : ℕ → ℕ → ℝ → R2 → ℝ := fun l₁ l₂ s' x ↦
    if s = 0 then α1 l₁ l₂ * PiF 0 1 l₁ l₂ s' x + α2 l₁ l₂ * PiF 1 0 l₁ l₂ s' x
    else β1 l₁ l₂ * PiF 1 1 l₁ l₂ s' x + β2 l₁ l₂ * PiF 0 0 l₁ l₂ s' x with hEdef
  have hwt : ∀ l₁ l₂, |α1 l₁ l₂| ≤ 1 ∧ |α2 l₁ l₂| ≤ 1 ∧ |β1 l₁ l₂| ≤ 1 ∧ |β2 l₁ l₂| ≤ 1 := by
    intro l₁ l₂
    have hσ := Layer.abs_int_sign_le_one ((l₁ : ℤ) - l₂)
    obtain ⟨w1, w2⟩ := Layer.abs_product_to_sum_weights_le (l₁ + l₂ = l)
        (((l₁ : ℤ) - l₂).natAbs = l) _ hσ
    obtain ⟨w3, w4⟩ := Layer.abs_product_to_sum_weights_le (l₁ + l₂ = l)
        (((l₁ : ℤ) - l₂).natAbs = l) 1 (by norm_num)
    refine ⟨w1, w2, w3, ?_⟩
    simp only [hβ2]; rw [abs_neg]; exact w4
  have hfunD : (Analysis.Pres.mul (vMpres rg xc Mt Xt N P 1) Q).g l s =
      fun s' x ↦ ∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1), E l₁ l₂ s' x := by
    funext s' x
    change (∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1),
      (if s = 0 then
        ((if l₁ + l₂ = l then ((vMpres rg xc Mt Xt N P 1).g l₁ 0 s' x * Q.g l₂ 1 s' x +
            (vMpres rg xc Mt Xt N P 1).g l₁ 1 s' x * Q.g l₂ 0 s' x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) * ((vMpres rg xc Mt Xt N P 1).g l₁ 0 s' x * Q.g l₂ 1 s' x -
              (vMpres rg xc Mt Xt N P 1).g l₁ 1 s' x * Q.g l₂ 0 s' x) / 2
          else 0))
      else
        ((if l₁ + l₂ = l then ((vMpres rg xc Mt Xt N P 1).g l₁ 1 s' x * Q.g l₂ 1 s' x -
            (vMpres rg xc Mt Xt N P 1).g l₁ 0 s' x * Q.g l₂ 0 s' x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            ((vMpres rg xc Mt Xt N P 1).g l₁ 1 s' x * Q.g l₂ 1 s' x +
              (vMpres rg xc Mt Xt N P 1).g l₁ 0 s' x * Q.g l₂ 0 s' x) / 2 else 0)))) = _
    refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
    by_cases hs : s = 0
    · simp only [hEdef, hα1, hα2, hPiF, ite_eq_left hs]; split_ifs <;> ring
    · simp only [hEdef, hβ1, hβ2, hPiF, ite_eq_right hs]; split_ifs <;> ring
  rw [hfunD]
  obtain ⟨hsm, hcn⟩ := Layer.timeRows_slotSum_of_products hab PiF hPL hQL cb hcb0 hlam1 hPi s α1 α2
      β1 β2 hwt E hEdef
  refine ⟨hsm, fun n hn t ht ↦ (hcn n hn t ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by have := (Nat.cast_nonneg L : (0 : ℝ) ≤ L); linarith
  have hL23 : ((L : ℝ) + 1) ^ 2 ≤ ((L : ℝ) + 1) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have := hcb0 n t
  calc ((L : ℝ) + 1) ^ 2 * (2 * cb n t) * lam ^ m ≤ ((L : ℝ) + 1) ^ 3 * (2 * cb n t) * lam ^ m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL23 (by positivity))
          (pow_nonneg hlam0 _)
    _ = 2 * κ * (γ + CX + Ξ₀ + Ξc) ^ es *
        (Layer.phaseConv2 G1 G2 (μ * Θ) n t * ((L : ℝ) + 1) ^ 3 / N * lam ^ m) := by
        ring

end Layer
end Ring
end EulerBlowup
