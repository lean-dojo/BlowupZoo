/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.ReducedAnalysis
import AffineCore.Skeleton.Framework.StageAux.RecoverS

/-!
# Lemma 4.15 (C8)

We prove `ReducedRampGainStatement` from parts (C5), (C6) and (C7): for `v̄ > 3/2` every steer
system with small model error that reaches clock `1` gains between `(1 - K δ) I₀` and `(1 + K δ) v̄`
in `log P` over the first unit of clock. The floor integrates
`ksteer v ≥ (1 - K δ)/((1 + τ^2/2)^2 (1 + τ))`, whose integral over `[0, 1]` is `I₀`.
-/

public section

open Set

namespace AffineCore.StageAnalysis

namespace ReducedRampGainStatement

open Skeleton.StageAux.RecoverS

/-- The primitive of the gain floor at `1` is `I₀`. -/
private theorem gainFloorPrim_one : gainFloorPrim 1 = I0 := by
  change (∫ s in (0 : ℝ)..1, gainFloorFun s) =
    ∫ τ in (0 : ℝ)..1, ((1 + τ ^ 2 / 2) ^ 2)⁻¹ * (1 + τ)⁻¹
  apply intervalIntegral.integral_congr
  intro τ hτ
  rw [uIcc_of_le zero_le_one] at hτ
  rw [gainFloorFun, abs_of_nonneg hτ.1]
  have h2 : 1 + τ ≠ 0 := by linarith [hτ.1]
  field_simp

/-- The integral `I₀` is positive. -/
private theorem I0_pos : 0 < I0 := by
  rw [← gainFloorPrim_one]; exact gainFloorPrim_pos one_pos

/-- Given the bounds of (C5) on `ksteer` with constant `K₅`, the floor of (C6) on `v` with constant
`K₆` and `v ≤ v̄`, the gain `log P(1) - log P(0)` lies between `(1 - K₅ δ)(1 - K₆ δ) I₀` and
`(1 + K₅ δ) v̄`. -/
private theorem gain {pr : SteerProfiles} {cLam δ K₅ K₆ vBar : ℝ} {M : SteerSystem}
    (hM : M.ModelHyp pr cLam δ) (h1 : 1 ≤ M.tauEnd) (hK₅ : 0 ≤ 1 - K₅ * δ)
    (hK₆ : 0 ≤ 1 - K₆ * δ)
    (hk : ∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 →
      M.ksteer τ ≤ 1 + K₅ * δ ∧ (1 - K₅ * δ) / (1 + τ ^ 2 / 2) ^ 2 ≤ M.ksteer τ)
    (hv : ∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 → 0 < M.v τ ∧ (1 - K₆ * δ) / (1 + τ) ≤ M.v τ)
    (hvBar : ∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 → M.v τ ≤ vBar) :
    (1 - K₅ * δ) * (1 - K₆ * δ) * I0 ≤ M.logP 1 - M.logP 0 ∧
      M.logP 1 - M.logP 0 ≤ (1 + K₅ * δ) * vBar := by
  obtain ⟨hEq, _, _, _, _⟩ := hM
  have hsub : Icc 0 1 ⊆ Icc 0 M.tauEnd := Icc_subset_Icc le_rfl h1
  have hsubo : Ioo 0 1 ⊆ Ioo 0 M.tauEnd := Ioo_subset_Ioo le_rfl h1
  have hI : ∀ s ∈ Ioo (0 : ℝ) 1, s ∈ Icc 0 M.tauEnd := fun s hs ↦ hsub (Ioo_subset_Icc_self hs)
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · have h := gain_lower_floor (b := 1) (p := M.logP) (p' := fun s ↦ M.ksteer s * M.v s)
      (k := M.ksteer) (v := M.v) (cK := 1 - K₅ * δ) (cV := 1 - K₆ * δ)
      (hEq.logP_cont.mono hsub) (fun s hs ↦ hEq.eqM4 s (hsubo hs)) (fun _ _ ↦ rfl) hK₅ hK₆
      (fun s hs ↦ (hk s (hI s hs) hs.2.le).2) (fun s hs ↦ (hv s (hI s hs) hs.2.le).2) 1 hone
    rwa [gainFloorPrim_one] at h
  · have h := gain_upper (a := 0) (b := 1) (p := M.logP) (p' := fun s ↦ M.ksteer s * M.v s)
      (k := M.ksteer) (v := M.v) (khi := 1 + K₅ * δ) (β := vBar)
      (hEq.logP_cont.mono hsub) (fun s hs ↦ hEq.eqM4 s (hsubo hs)) (fun _ _ ↦ rfl)
      (fun s hs ↦ by
        obtain ⟨hu, hl⟩ := hk s (hI s hs) hs.2.le
        exact ⟨le_trans (div_nonneg hK₅ (by positivity)) hl, hu⟩)
      (fun s hs ↦ ⟨(hv s (hI s hs) hs.2.le).1.le, hvBar s (hI s hs) hs.2.le⟩) 1 hone
    simpa using h

end ReducedRampGainStatement

open StageAnalysis.ReducedRampGainStatement in
/-- Lemma 4.15 (C8): the gain of `log P` over the first unit of clock. Derived from (C5), (C6),
(C7). -/
theorem ReducedRampGainStatement.proof (h5 : ReducedSteerCoeffBoundsStatement)
    (h6 : ReducedRampSlopeLowerStatement) (h7 : ReducedRampSlopeUpperStatement) :
    ReducedRampGainStatement := by
  intro pr cLam vBar hP hvBar
  obtain ⟨K₅, hK₅, δ₅, hδ₅, h5'⟩ := h5 pr cLam hP
  obtain ⟨K₆, hK₆, δ₆, hδ₆, h6'⟩ := h6 pr cLam hP
  obtain ⟨δ₇, hδ₇, h7'⟩ := h7 pr cLam vBar hP hvBar
  refine ⟨K₅ + K₆, by positivity, min (min δ₅ δ₆) (min δ₇ (1 / (K₅ + K₆ + 1))),
    by positivity, ?_⟩
  intro δ hδ0 hδ M hM h1
  have hδ₅' : δ ≤ δ₅ := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₆' : δ ≤ δ₆ := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ₇' : δ ≤ δ₇ := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδK : δ ≤ 1 / (K₅ + K₆ + 1) := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hKδ : (K₅ + K₆) * δ ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hδK
    nlinarith
  have hK₅δ : 0 ≤ 1 - K₅ * δ := by nlinarith
  have hK₆δ : 0 ≤ 1 - K₆ * δ := by nlinarith
  obtain ⟨hk, _⟩ := h5' δ hδ0 hδ₅' M hM
  obtain ⟨hv, _⟩ := h6' δ hδ0 hδ₆' M hM
  obtain ⟨_, hvb⟩ := h7' δ hδ0 hδ₇' M hM
  obtain ⟨hlo, hhi⟩ := gain hM h1 hK₅δ hK₆δ hk hv hvb
  have hI := I0_pos
  have hKK : 0 ≤ K₅ * K₆ * (δ * δ) := by positivity
  have hprod : 1 - (K₅ + K₆) * δ ≤ (1 - K₅ * δ) * (1 - K₆ * δ) := by nlinarith
  have hvpos : 0 ≤ vBar := by linarith
  have hup : (1 + K₅ * δ) * vBar ≤ (1 + (K₅ + K₆) * δ) * vBar :=
    mul_le_mul_of_nonneg_right (by nlinarith) hvpos
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hprod hI.le) hlo, hhi.trans hup⟩

end AffineCore.StageAnalysis
