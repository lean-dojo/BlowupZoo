/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Euler.Amplification.Growth.PositiveReference
public import Euler.Amplification.Growth.Companion

/-! Elementary conversions for the maximum norm relative to a positive
Liouville reference. These lemmas keep all polynomial arithmetic separate
from the ODE comparison. -/

@[expose] public section

noncomputable section

namespace Euler.PacketGrowth

open Set Real PDE.Analysis.ODE.Sturm

/-- A zero-slope growing solution supplies a positive reference with
comparable components and at most twice the original amplitude. -/
theorem exists_balanced_reference
    {ρ κ w p θ : ℝ → ℝ}
    (hρc : Continuous ρ)
    (hρ : ∀ t, 0 ≤ t → 0 < ρ t)
    (hκ : ∀ t, 0 ≤ t → (1 : ℝ) ^ 2 < κ t ∧ κ t < (3 / 2 : ℝ) ^ 2)
    (hw : ∀ t, 0 ≤ t → HasDerivAt w (ρ t * p t) t)
    (hp : ∀ t, 0 ≤ t → HasDerivAt p (ρ t * κ t * w t) t)
    (hθ : ∀ t, 0 ≤ t → HasDerivAt θ (ρ t) t)
    (hwpos : ∀ t, 0 ≤ t → 0 < w t) (hw0 : w 0 = 1) (hp0 : p 0 = 0) :
    ∃ W P : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt W (ρ t * P t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt P (ρ t * κ t * W t) t) ∧
      ∀ t, 0 ≤ t →
        0 < W t ∧ W t ≤ P t ∧ P t ≤ (3 / 2) * W t ∧
          w t ≤ W t ∧ W t ≤ 2 * w t := by
  obtain ⟨v, q, hv, hq, hv0, hq0⟩ :=
    exists_unit_slope_companion hρc hw hp hwpos hw0
  let W := fun t ↦ w t + v t
  let P := fun t ↦ p t + q t
  have hW : ∀ t, 0 ≤ t → HasDerivAt W (ρ t * P t) t := by
    intro t ht
    exact ((hw t ht).add (hv t ht)).congr_deriv (by dsimp [P]; ring)
  have hP : ∀ t, 0 ≤ t → HasDerivAt P (ρ t * κ t * W t) t := by
    intro t ht
    exact ((hp t ht).add (hq t ht)).congr_deriv (by dsimp [W]; ring)
  have hW0 : W 0 = 1 := by simp [W, hw0, hv0]
  have hP0 : P 0 = 1 := by simp [P, hp0, hq0]
  refine ⟨W, P, hW, hP, ?_⟩
  intro t ht
  have hbase : Solves ρ κ w p 0 t :=
    ⟨fun s hs ↦ hw s hs.1, fun s hs ↦ hp s hs.1⟩
  have hcomp : Solves ρ κ v q 0 t :=
    ⟨fun s hs ↦ hv s hs.1, fun s hs ↦ hq s hs.1⟩
  have href : Solves ρ κ W P 0 t :=
    ⟨fun s hs ↦ hW s hs.1, fun s hs ↦ hP s hs.1⟩
  have hnn : ∀ s ∈ Icc 0 t, 0 ≤ κ s := fun s hs ↦ by
    have hks := (hκ s hs.1).1
    linarith [sq_nonneg (1 : ℝ)]
  have hpos := href.pos (fun s hs ↦ (hρ s hs.1).le) hnn
    (by rw [hW0]; norm_num) (by rw [hP0]; norm_num)
  have hdir := href.momentum_div_mem (fun s hs ↦ hρ s hs.1)
    (fun s hs ↦ (hpos s hs).1) (fun s hs ↦ hκ s hs.1)
    (by rw [hP0, hW0]; norm_num) t ⟨ht, le_rfl⟩
  have hc := hbase.unit_slope_companion_le hcomp (fun s hs ↦ hθ s hs.1)
    (fun s hs ↦ (hρ s hs.1).le)
    (fun s hs ↦ ⟨(hκ s hs.1).1.le, (hκ s hs.1).2.le⟩)
    hw0 hp0 hv0 hq0 t ⟨ht, le_rfl⟩
  have hWt := (hpos t ⟨ht, le_rfl⟩).1
  refine ⟨hWt, ?_, (div_le_iff₀ hWt).mp hdir.2, ?_, ?_⟩
  · exact (one_le_div hWt).mp hdir.1
  · dsimp [W]
    linarith [hc.1]
  · dsimp [W]
    linarith [hc.2]

/-- Initial components are bounded by `m³ (|Y|+|Y₁|)`. -/
theorem normalForm_components_le_state
    {m d Y Y₁ : ℝ} (hm : 1 ≤ m) (hd : 0 ≤ d) (hdm : d ≤ m ^ 4) :
    |m * Y| ≤ m ^ 3 * (|Y| + |Y₁|) ∧
      |(m ^ 4 * Y₁ + d * Y) / m| ≤ m ^ 3 * (|Y| + |Y₁|) := by
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hm3 : m ≤ m ^ 3 := by nlinarith [sq_nonneg (m - 1)]
  constructor
  · rw [abs_mul, abs_of_pos hm0]
    calc m * |Y| ≤ m ^ 3 * |Y| := mul_le_mul_of_nonneg_right hm3 (abs_nonneg _)
      _ ≤ m ^ 3 * (|Y| + |Y₁|) := by gcongr; exact le_add_of_nonneg_right (abs_nonneg _)
  · rw [abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
    calc |m ^ 4 * Y₁ + d * Y|
        ≤ |m ^ 4 * Y₁| + |d * Y| := abs_add_le _ _
      _ = m ^ 4 * |Y₁| + d * |Y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hd]
      _ ≤ m ^ 4 * |Y₁| + m ^ 4 * |Y| := by gcongr
      _ = m ^ 3 * (|Y| + |Y₁|) * m := by ring

/-- Recovering the scalar state from the normalized component bounds costs
only `11/4`; the terms are `1 + 3/2 + 1/4`. -/
theorem state_le_normalForm_components
    {m d Y Y₁ H : ℝ} (hm : 1 ≤ m) (hd : 0 ≤ d)
    (hdm : 4 * d ≤ m ^ 4) (hH : 0 ≤ H)
    (hY : |m * Y| ≤ m * H)
    (hY₁ : |(m ^ 4 * Y₁ + d * Y) / m| ≤ (3 / 2) * m * H) :
    |Y| + |Y₁| ≤ (11 / 4) * H := by
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hm4 : 0 < m ^ 4 := pow_pos hm0 _
  have hm24 : m ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hm (by norm_num)
  have hy : |Y| ≤ H := by
    rw [abs_mul, abs_of_pos hm0] at hY
    exact le_of_mul_le_mul_left hY hm0
  have hnum : |m ^ 4 * Y₁ + d * Y| ≤ (3 / 2) * m ^ 2 * H := by
    rw [abs_div, abs_of_pos hm0, div_le_iff₀ hm0] at hY₁
    nlinarith [hY₁]
  have hb : m ^ 4 * |Y₁| ≤ (3 / 2) * m ^ 2 * H + d * H := by
    have hh := abs_sub (m ^ 4 * Y₁ + d * Y) (d * Y)
    rw [add_sub_cancel_right, abs_mul, abs_mul, abs_of_pos hm4, abs_of_nonneg hd] at hh
    exact hh.trans (add_le_add hnum (mul_le_mul_of_nonneg_left hy hd))
  have hb' : m ^ 4 * |Y₁| ≤ m ^ 4 * ((7 / 4) * H) := by
    nlinarith [mul_le_mul_of_nonneg_right hm24 hH,
      mul_le_mul_of_nonneg_right hdm hH]
  have hy₁ : |Y₁| ≤ (7 / 4) * H := le_of_mul_le_mul_left hb' hm4
  linarith

/-- The two-component maximum norm after the Liouville transformation and
division by a positive reference. -/
def normalizedSize (m d Y Y₁ W P : ℝ) : ℝ :=
  max (|m * Y| / W) (|(m ^ 4 * Y₁ + d * Y) / m| / P)

theorem normalizedSize_nonneg {m d Y Y₁ W P : ℝ} (hW : 0 < W) :
    0 ≤ normalizedSize m d Y Y₁ W P :=
  (div_nonneg (abs_nonneg _) hW.le).trans (le_max_left _ _)

/-- Forward conversion into the positive-reference norm. -/
theorem normalizedSize_le_state
    {m d Y Y₁ W P : ℝ} (hm : 1 ≤ m) (hd : 0 ≤ d) (hdm : 4 * d ≤ m ^ 4)
    (hW : 0 < W) (hWP : W ≤ P) :
    normalizedSize m d Y Y₁ W P ≤ m ^ 3 * (|Y| + |Y₁|) / W := by
  have hp : 0 < P := hW.trans_le hWP
  have hc := normalForm_components_le_state (Y := Y) (Y₁ := Y₁) hm hd (by linarith)
  apply max_le
  · exact div_le_div_of_nonneg_right hc.1 hW.le
  · exact (div_le_div_of_nonneg_left (abs_nonneg _) hW hWP).trans
      (div_le_div_of_nonneg_right hc.2 hW.le)

/-- Inverse conversion out of the positive-reference norm. -/
theorem state_le_normalizedSize
    {m d Y Y₁ W P : ℝ} (hm : 1 ≤ m) (hd : 0 ≤ d) (hdm : 4 * d ≤ m ^ 4)
    (hW : 0 < W) (hWP : W ≤ P) (hPW : P ≤ (3 / 2) * W) :
    |Y| + |Y₁| ≤ (11 / 4) * (W / m) * normalizedSize m d Y Y₁ W P := by
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hp : 0 < P := hW.trans_le hWP
  let N := normalizedSize m d Y Y₁ W P
  let H := (W / m) * N
  have hN : 0 ≤ N := normalizedSize_nonneg hW
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hmH : m * H = N * W := by dsimp [H]; field_simp
  have hfirst : |m * Y| ≤ m * H := by
    rw [hmH]
    exact (div_le_iff₀ hW).mp (le_max_left _ _)
  have hsecond : |(m ^ 4 * Y₁ + d * Y) / m| ≤ (3 / 2) * m * H := by
    have hc : |(m ^ 4 * Y₁ + d * Y) / m| ≤ N * P :=
      (div_le_iff₀ hp).mp (le_max_right _ _)
    have hb := hc.trans (mul_le_mul_of_nonneg_left hPW hN)
    nlinarith [hmH]
  have hh := state_le_normalForm_components hm hd hdm hH hfirst hsecond
  convert hh using 1
  dsimp [H, N]
  ring

/-- The forcing coefficient is `11/4 δ m²`; cooperative coefficients do
not enter it. The displayed absolute quotients match the forced ODE API. -/
theorem normalizedForcing_le
    {m d Y Y₁ W P f g δ : ℝ}
    (hm : 1 ≤ m) (hd : 0 ≤ d) (hdm : 4 * d ≤ m ^ 4)
    (hW : 0 < W) (hWP : W ≤ P) (hPW : P ≤ (3 / 2) * W)
    (hδ : 0 ≤ δ) (hf : |f| + |g| ≤ δ * (|Y| + |Y₁|)) :
    max |m * f / W| |(d / m * f + m ^ 3 * g) / P| ≤
      (11 / 4) * δ * m ^ 2 * normalizedSize m d Y Y₁ W P := by
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hp : 0 < P := hW.trans_le hWP
  have heq : d / m * f + m ^ 3 * g = (m ^ 4 * g + d * f) / m := by
    field_simp
    ring
  have hstate := state_le_normalizedSize (Y := Y) (Y₁ := Y₁) hm hd hdm hW hWP hPW
  calc max |m * f / W| |(d / m * f + m ^ 3 * g) / P|
      = normalizedSize m d f g W P := by
        rw [heq, abs_div, abs_div, abs_of_pos hW, abs_of_pos hp]
        rfl
    _ ≤ m ^ 3 * (|f| + |g|) / W := normalizedSize_le_state hm hd hdm hW hWP
    _ ≤ m ^ 3 * (δ * (|Y| + |Y₁|)) / W := by gcongr
    _ ≤ m ^ 3 * (δ * ((11 / 4) * (W / m) * normalizedSize m d Y Y₁ W P)) / W := by
        gcongr
    _ = _ := by field_simp

/-- Forward conversion relative to the original zero-slope scalar solution. -/
theorem normalizedSize_le_relative_state
    {m d Y Y₁ W P U : ℝ}
    (hm : 1 ≤ m) (hd : 0 ≤ d) (hdm : 4 * d ≤ m ^ 4)
    (hW : 0 < W) (hWP : W ≤ P) (hU : 0 < U) (hUW : m * U ≤ W) :
    normalizedSize m d Y Y₁ W P ≤ m ^ 2 * (|Y| + |Y₁|) / U := by
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  calc normalizedSize m d Y Y₁ W P ≤ m ^ 3 * (|Y| + |Y₁|) / W :=
      normalizedSize_le_state hm hd hdm hW hWP
    _ ≤ m ^ 3 * (|Y| + |Y₁|) / (m * U) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hm0 hU) hUW
    _ = _ := by field_simp

/-- Inverse conversion relative to the original zero-slope scalar solution. -/
theorem state_le_relative_normalizedSize
    {m d Y Y₁ W P U : ℝ}
    (hm : 1 ≤ m) (hd : 0 ≤ d) (hdm : 4 * d ≤ m ^ 4)
    (hW : 0 < W) (hWP : W ≤ P) (hPW : P ≤ (3 / 2) * W)
    (hWU : W ≤ 2 * m * U) :
    |Y| + |Y₁| ≤ (11 / 2) * U * normalizedSize m d Y Y₁ W P := by
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hratio : W / m ≤ 2 * U := (div_le_iff₀ hm0).mpr (by nlinarith [hWU])
  have hN := normalizedSize_nonneg (m := m) (d := d) (Y := Y) (Y₁ := Y₁) (P := P) hW
  calc |Y| + |Y₁| ≤ (11 / 4) * (W / m) * normalizedSize m d Y Y₁ W P :=
      state_le_normalizedSize hm hd hdm hW hWP hPW
    _ ≤ (11 / 4) * (2 * U) * normalizedSize m d Y Y₁ W P := by gcongr
    _ = _ := by ring

end Euler.PacketGrowth
