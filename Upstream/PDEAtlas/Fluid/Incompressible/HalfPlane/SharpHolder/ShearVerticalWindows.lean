/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearVerticalNearOne

/-!
# The constant `C₄(τ)` on windows of `m`

## Motivation

The constant `C₄(τ)` of Part I, Lemma 3.5 of Chen and Hou (the estimate of `u_y` in `y`) is the
supremum over `m > 1` of `(C_out(m) + τ (C_in + C_{mid,1}(m)))/√2` (`shearVerticalConstant`).
`C_out(m)` decreases in `m`, but `C_{mid,1}(m)` is not monotone row by row: past the threshold
`h_c^+(q)` the transported part of a row grows with `m` while the right end `T_y(m, q)` of its
remainder falls. On a window `m₀ ≤ m ≤ m₁` the transported part is at most that of `m₁` and the
remainder ends below `shearMidEdgeBound m₀ m₁ q`, since `m ↦ shearMidEdge m q` rises to `h_c^+(q)`
and then falls. So a bound of `C₄(τ)` follows from one bound a window, each a sum of integrals
that no longer depend on `m`; the last window `m ≥ M` takes the whole transported part. The first
window `1 < m ≤ 1 + δ` is the bound near `m = 1` (`shearVerticalTerm_le_of_near_one`).

## Main definitions

* `shearMidEdgeBound m₀ m₁ q`: a bound of the right end of the remainder of the row `q` for
  `m₀ ≤ m ≤ m₁`.
* `shearMidWindowRowCost m₀ m₁ q`, `shearMidTailRowCost m₀ q`: the row costs of a window and of the
  last window.
* `shearVerticalWindowCost m₀ m₁`, `shearVerticalTailCost m₀`: their integrals over the rows.

## Main results

* `shearMidEdge_le_bound`: `shearMidEdge m q ≤ shearMidEdgeBound m₀ m₁ q` for `m₀ ≤ m ≤ m₁`.
* `shearVerticalMidCost_le_window`: `C_{mid,1}(m) ≤ shearVerticalWindowCost m₀ m₁` there.
* `shearVerticalWindowCost_le_tail`: the cost of a window `[m₀, m₁]` is at most that of the last
  window from `m₀`.
* `shearVerticalOuterCost_anti`: `C_out` decreases.
* `shearVerticalTerm_le_of_window_near_one`: a window `m₀ ≤ m ≤ 1 + δ` near `m = 1` from bounds of
  `C_out(m₀)` and `C_in` and the bound `shearMidNearOneBound δ` of `C_{mid,1}`.
* `shearVerticalConstant_le_of_windows`: `C₄(τ) ≤ c` from the bounds of the windows of a mesh.
* `shearVerticalConstant_div_pi_le_of_windows`: `C₄(τ)/π ≤ B` from the bound near `m = 1` and the
  bounds of the windows of a mesh from `1 + δ`.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace IncompressibleFlow.SharpHolder

/-- A bound of the right end `shearMidEdge m q` of the remainder of the row `q` for `m₀ ≤ m ≤ m₁`:
`T_y(m₀, q)` when `h_c^+(q) < m₀`, else `min (h_c^+(q)) m₁`. -/
noncomputable def shearMidEdgeBound (m₀ m₁ q : ℝ) : ℝ :=
  if upperShearThreshold q < m₀ then horizontalShearMap m₀ q else min (upperShearThreshold q) m₁

/-- The right end of the remainder of a row is at most `shearMidEdgeBound m₀ m₁ q` for
`m₀ ≤ m ≤ m₁`. -/
theorem shearMidEdge_le_bound {m₀ m₁ m q : ℝ} (hq : 0 < q) (h₀ : m₀ ≤ m) (h₁ : m ≤ m₁) :
    shearMidEdge m q ≤ shearMidEdgeBound m₀ m₁ q := by
  unfold shearMidEdge shearMidEdgeBound
  split_ifs with hm h0 h0
  · exact antitoneOn_horizontalShearMap_left_upper ⟨hq, h0⟩ ⟨hq, hm⟩ h₀
  · exact le_min (horizontalShearMap_lt_upperShearThreshold ⟨hq, hm⟩).le
      ((horizontalShearMap_lt_upperShearThreshold ⟨hq, hm⟩).trans (hm.trans_le h₁)).le
  · exact absurd (h0.trans_le h₀) (not_lt.2 (not_lt.1 hm))
  · exact le_min (not_lt.1 hm) h₁

/-- The cost of the row `q` on the window `m₀ ≤ m ≤ m₁`:
`2 ∫_{h_c^+(q)}^{m₁} |Δ| |p - T_y(p, q)|^{1/2} dp + ∫_1^{e} |Δ| (2p)^{1/2} dp` with
`e = shearMidEdgeBound m₀ m₁ q`. -/
noncomputable def shearMidWindowRowCost (m₀ m₁ q : ℝ) : ℝ≥0∞ :=
  2 * (∫⁻ p in Ioo (upperShearThreshold q) m₁,
      ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ))) +
    ∫⁻ p in Ioo 1 (shearMidEdgeBound m₀ m₁ q),
      ‖shearDifference p q‖ₑ * ENNReal.ofReal ((2 * p) ^ (1 / 2 : ℝ))

/-- The cost of the row `q` on the last window `m ≥ m₀`:
`2 ∫_{h_c^+(q)}^∞ |Δ| |p - T_y(p, q)|^{1/2} dp + ∫_1^{e(q)} |Δ| (2p)^{1/2} dp`, with
`e(q) = T_y(m₀, q)` when `h_c^+(q) < m₀` and `e(q) = h_c^+(q)` else. -/
noncomputable def shearMidTailRowCost (m₀ q : ℝ) : ℝ≥0∞ :=
  2 * (∫⁻ p in Ioi (upperShearThreshold q),
      ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ))) +
    ∫⁻ p in Ioo 1 (if upperShearThreshold q < m₀ then horizontalShearMap m₀ q
      else upperShearThreshold q),
      ‖shearDifference p q‖ₑ * ENNReal.ofReal ((2 * p) ^ (1 / 2 : ℝ))

/-- The row cost of `C_{mid,1}(m)` is at most the row cost of a window `m₀ ≤ m ≤ m₁`. -/
theorem shearMidRowCost_le_window {m₀ m₁ m q : ℝ} (hq : 0 < q) (h₀ : m₀ ≤ m) (h₁ : m ≤ m₁) :
    shearMidRowCost m q ≤ shearMidWindowRowCost m₀ m₁ q :=
  add_le_add (mul_le_mul_right (lintegral_mono_set (Ioo_subset_Ioo_right h₁)) _)
    (lintegral_mono_set (Ioo_subset_Ioo_right (shearMidEdge_le_bound hq h₀ h₁)))

/-- The row cost of a window `[m₀, m₁]` is at most the row cost of the last window from `m₀`. -/
theorem shearMidWindowRowCost_le_tail (m₀ m₁ q : ℝ) :
    shearMidWindowRowCost m₀ m₁ q ≤ shearMidTailRowCost m₀ q := by
  refine add_le_add (mul_le_mul_right (lintegral_mono_set Ioo_subset_Ioi_self) _)
    (lintegral_mono_set (Ioo_subset_Ioo_right ?_))
  unfold shearMidEdgeBound
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- The constant of a window `m₀ ≤ m ≤ m₁`: `2 ∫_0^∞ shearMidWindowRowCost m₀ m₁ q dq`. -/
noncomputable def shearVerticalWindowCost (m₀ m₁ : ℝ) : ℝ≥0∞ :=
  2 * ∫⁻ q in Ioi 0, shearMidWindowRowCost m₀ m₁ q

/-- The constant of the last window `m ≥ m₀`: `2 ∫_0^∞ shearMidTailRowCost m₀ q dq`. -/
noncomputable def shearVerticalTailCost (m₀ : ℝ) : ℝ≥0∞ :=
  2 * ∫⁻ q in Ioi 0, shearMidTailRowCost m₀ q

/-- `C_{mid,1}(m) ≤ shearVerticalWindowCost m₀ m₁` for `m₀ ≤ m ≤ m₁`. -/
theorem shearVerticalMidCost_le_window {m₀ m₁ m : ℝ} (h₀ : m₀ ≤ m) (h₁ : m ≤ m₁) :
    shearVerticalMidCost m ≤ shearVerticalWindowCost m₀ m₁ :=
  mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun _ hq ↦
    shearMidRowCost_le_window hq h₀ h₁) _

/-- The cost of a window `[m₀, m₁]` is at most the cost of the last window from `m₀`. -/
theorem shearVerticalWindowCost_le_tail (m₀ m₁ : ℝ) :
    shearVerticalWindowCost m₀ m₁ ≤ shearVerticalTailCost m₀ :=
  mul_le_mul_right (lintegral_mono fun q ↦ shearMidWindowRowCost_le_tail m₀ m₁ q) _

/-- `C_out` decreases: `C_out(m) ≤ C_out(m₀)` for `m₀ ≤ m`. -/
theorem shearVerticalOuterCost_anti {m₀ m : ℝ} (h : m₀ ≤ m) :
    shearVerticalOuterCost m ≤ shearVerticalOuterCost m₀ :=
  mul_le_mul_right (lintegral_mono_set (Ioi_subset_Ioi h)) _

/-- The check in rationals of a window `m₀ ≤ m ≤ 1 + δ` near `m = 1`: with `t ≥ τ`,
`pl ≤ π ≤ ph`, `r ≥ √δ`, `c ≥ √(2(1 + δ))`, `w ≤ √2`, `O ≥ C_out(m₀)` and `Ci ≥ C_in`,
`O + t (Ci + 2r + r⁵/5 + c (ph/2 + ph δ/4 + 1/(1 - δ)² - 1)) ≤ B w pl`. -/
def shearWindowCheck (δ t O Ci B pl ph r c w : ℚ) : Bool :=
  decide (0 < δ ∧ δ ≤ 1 / 2 ∧ 0 ≤ r ∧ δ ≤ r ^ 2 ∧ 0 ≤ c ∧ 2 * (1 + δ) ≤ c ^ 2 ∧ 0 ≤ w ∧
    w ^ 2 ≤ 2 ∧ 0 ≤ pl ∧ 0 ≤ t ∧ 0 ≤ O ∧ 0 ≤ Ci ∧ 0 ≤ B ∧
    O + t * (Ci + (2 * r + r ^ 5 / 5 + c * (ph / 2 + ph * δ / 4 + (1 / (1 - δ) ^ 2 - 1)))) ≤
      B * w * pl)

/-- What `shearWindowCheck` gives in reals: `0 < δ ≤ 1/2`, `0 ≤ O`, `0 ≤ Ci` and
`O + τ (Ci + shearMidNearOneBound δ) ≤ B √2 π`. -/
theorem shearWindowCheck_spec {τ : ℝ} {δ t O Ci B pl ph r c w : ℚ}
    (h : shearWindowCheck δ t O Ci B pl ph r c w = true) (hτ0 : 0 ≤ τ) (hτ : τ ≤ t)
    (hpl : (pl : ℝ) ≤ Real.pi) (hph : Real.pi ≤ ph) :
    0 < (δ : ℝ) ∧ (δ : ℝ) ≤ 1 / 2 ∧ 0 ≤ (O : ℝ) ∧ 0 ≤ (Ci : ℝ) ∧
      (O : ℝ) + τ * (Ci + shearMidNearOneBound δ) ≤ B * Real.sqrt 2 * Real.pi := by
  simp only [shearWindowCheck, decide_eq_true_eq] at h
  obtain ⟨hδ, hδ2, hr, hδr, hc, hcc, hw, hww, hpl0, ht, hO, hCi, hB, hmain⟩ := h
  have hδ' : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hδ2' : (δ : ℝ) ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).2 hδ2
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  have hO' : (0 : ℝ) ≤ O := by exact_mod_cast hO
  have hCi' : (0 : ℝ) ≤ Ci := by exact_mod_cast hCi
  refine ⟨hδ', hδ2', hO', hCi', ?_⟩
  have hr' : Real.sqrt δ ≤ r := Real.sqrt_le_iff.2 ⟨by exact_mod_cast hr, by exact_mod_cast hδr⟩
  have hc' : Real.sqrt (2 * (1 + δ)) ≤ c :=
    Real.sqrt_le_iff.2 ⟨by exact_mod_cast hc, by exact_mod_cast hcc⟩
  have hw' : (w : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by exact_mod_cast hww)
  have hmain' : (O : ℝ) + t * (Ci + (2 * r + r ^ 5 / 5 +
      c * (ph / 2 + ph * δ / 4 + (1 / (1 - δ) ^ 2 - 1)))) ≤ B * w * pl := by
    have h := (Rat.cast_le (K := ℝ)).2 hmain
    simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_pow,
      Rat.cast_one, Rat.cast_ofNat] using h
  have hpl0' : (0 : ℝ) ≤ pl := by exact_mod_cast hpl0
  have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have ht' : (0 : ℝ) ≤ t := hτ0.trans hτ
  have hL : 0 ≤ 1 / (1 - (δ : ℝ)) ^ 2 - 1 := by
    have : 1 ≤ 1 / (1 - (δ : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (pow_pos (by linarith) 2)]
      nlinarith
    linarith
  have hπ := Real.pi_pos
  have hbr : Real.pi / 2 + Real.pi * δ / 4 + (1 / (1 - (δ : ℝ)) ^ 2 - 1) ≤
      ph / 2 + ph * δ / 4 + (1 / (1 - (δ : ℝ)) ^ 2 - 1) := by
    have : Real.pi * δ ≤ ph * δ := mul_le_mul_of_nonneg_right hph hδ'.le
    linarith
  have hM : shearMidNearOneBound δ ≤ 2 * r + r ^ 5 / 5 +
      c * (ph / 2 + ph * δ / 4 + (1 / (1 - δ) ^ 2 - 1)) := by
    unfold shearMidNearOneBound
    have h5 : Real.sqrt δ ^ 5 ≤ (r : ℝ) ^ 5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr' 5
    have hcb := mul_le_mul hc' hbr (by positivity) (by exact_mod_cast hc)
    linarith
  have hMb0 : 0 ≤ shearMidNearOneBound δ := le_trans (by positivity)
    (pi_div_two_mul_sqrt_two_le_shearMidNearOneBound hδ'.le (by linarith))
  calc (O : ℝ) + τ * (Ci + shearMidNearOneBound δ)
      ≤ O + t * (Ci + (2 * r + r ^ 5 / 5 +
          c * (ph / 2 + ph * δ / 4 + (1 / (1 - δ) ^ 2 - 1)))) :=
        add_le_add_right (mul_le_mul hτ (by linarith) (by positivity) ht') _
    _ ≤ B * w * pl := hmain'
    _ ≤ B * Real.sqrt 2 * Real.pi :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw' hB') hpl hpl0' (by positivity)

/-- **A window of `C₄(τ)` near `m = 1`**: for `m₀ ≤ m ≤ 1 + δ`, `1 < m`, the term of `C₄(τ)`
divided by `π` is at most `B` when `C_out(m₀) ≤ O`, `C_in ≤ Ci` and
`shearWindowCheck δ t O Ci B pl ph r c w` holds, with `τ ≤ t` and `pl ≤ π ≤ ph`:
`C_out(m) ≤ C_out(m₀)` and `C_{mid,1}(m) ≤ shearMidNearOneBound δ`. -/
theorem shearVerticalTerm_le_of_window_near_one {τ : ℝ} {δ t O Ci B pl ph r c w : ℚ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ t) (hpl : (pl : ℝ) ≤ Real.pi) (hph : Real.pi ≤ ph) {m₀ m : ℝ}
    (hO : shearVerticalOuterCost m₀ ≤ ENNReal.ofReal O)
    (hin : shearVerticalInnerCost ≤ ENNReal.ofReal Ci)
    (hcheck : shearWindowCheck δ t O Ci B pl ph r c w = true) (hm₀ : m₀ ≤ m) (hm : 1 < m)
    (hmδ : m ≤ 1 + δ) :
    (shearVerticalOuterCost m + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalMidCost m)) / ENNReal.ofReal (Real.sqrt 2) /
        ENNReal.ofReal Real.pi ≤ ENNReal.ofReal B := by
  obtain ⟨hδ, hδ2, hO0, hC0, hnum⟩ := shearWindowCheck_spec hcheck hτ0 hτ hpl hph
  have hMb0 : 0 ≤ shearMidNearOneBound δ := le_trans (by positivity)
    (pi_div_two_mul_sqrt_two_le_shearMidNearOneBound hδ.le (by linarith))
  have hs : 0 < Real.sqrt 2 := by positivity
  calc (shearVerticalOuterCost m + ENNReal.ofReal τ *
        (shearVerticalInnerCost + shearVerticalMidCost m)) / ENNReal.ofReal (Real.sqrt 2) /
          ENNReal.ofReal Real.pi
      ≤ ENNReal.ofReal ((O : ℝ) + τ * (Ci + shearMidNearOneBound δ)) /
          ENNReal.ofReal (Real.sqrt 2) / ENNReal.ofReal Real.pi := by
        rw [ENNReal.ofReal_add hO0 (by positivity), ENNReal.ofReal_mul hτ0,
          ENNReal.ofReal_add hC0 hMb0]
        gcongr
        · exact (shearVerticalOuterCost_anti hm₀).trans hO
        · exact shearVerticalMidCost_le_nearOneBound hm hmδ hδ2
    _ = ENNReal.ofReal (((O : ℝ) + τ * (Ci + shearMidNearOneBound δ)) / Real.sqrt 2 /
          Real.pi) := by
        rw [ENNReal.ofReal_div_of_pos Real.pi_pos, ENNReal.ofReal_div_of_pos hs]
    _ ≤ ENNReal.ofReal B := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_div, div_le_iff₀ (by positivity), ← mul_assoc]
        exact hnum

/-- The term of `C₄(τ)` at `m` is at most the bound of a window `m₀ ≤ m ≤ m₁`. -/
theorem shearVerticalTerm_le_window (τ : ℝ) {m₀ m₁ m : ℝ} (h₀ : m₀ ≤ m) (h₁ : m ≤ m₁) :
    (shearVerticalOuterCost m + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalMidCost m)) / ENNReal.ofReal (Real.sqrt 2) ≤
    (shearVerticalOuterCost m₀ + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalWindowCost m₀ m₁)) / ENNReal.ofReal (Real.sqrt 2) :=
  ENNReal.div_le_div_right (add_le_add (shearVerticalOuterCost_anti h₀)
    (mul_le_mul_right (add_le_add_right (shearVerticalMidCost_le_window h₀ h₁) _) _)) _

/-- **`C₄(τ)` from windows.** If the terms of `C₄(τ)` for `1 < m ≤ w 0`, the windows
`[w i, w (i + 1)]`, `i < n`, of a mesh `w` and the last window `m ≥ w n` all have bounds at most
`c`, then `C₄(τ) ≤ c`. -/
theorem shearVerticalConstant_le_of_windows (τ : ℝ) {c : ℝ≥0∞} {w : ℕ → ℝ} {n : ℕ}
    (hnear : ∀ m, 1 < m → m ≤ w 0 → (shearVerticalOuterCost m + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalMidCost m)) / ENNReal.ofReal (Real.sqrt 2) ≤ c)
    (hwin : ∀ i < n, (shearVerticalOuterCost (w i) + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalWindowCost (w i) (w (i + 1)))) /
        ENNReal.ofReal (Real.sqrt 2) ≤ c)
    (htail : (shearVerticalOuterCost (w n) + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalTailCost (w n))) / ENNReal.ofReal (Real.sqrt 2) ≤ c) :
    shearVerticalConstant τ ≤ c := by
  classical
  refine iSup₂_le fun m hm ↦ ?_
  by_cases hn : w n ≤ m
  · refine (shearVerticalTerm_le_window τ hn le_rfl).trans (le_trans ?_ htail)
    exact ENNReal.div_le_div_right (add_le_add_right (mul_le_mul_right
      (add_le_add_right (shearVerticalWindowCost_le_tail _ _) _) _) _) _
  -- the window `[w i, w (i + 1)]` of the first node `w (i + 1)` above `m`
  by_cases h0 : m ≤ w 0
  · exact hnear m hm h0
  have hex : ∃ k, m < w k := ⟨n, not_le.1 hn⟩
  have hs := Nat.find_spec hex
  have hle : Nat.find hex ≤ n := Nat.find_min' hex (not_le.1 hn)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) fun h ↦ by
    rw [h] at hs
    exact h0 hs.le
  have hl : w i ≤ m := not_lt.1 (Nat.find_min hex (by omega))
  rw [hi] at hs
  exact (shearVerticalTerm_le_window τ hl hs.le).trans (hwin i (by omega))

/-- **`C₄(τ)/π ≤ B` from the bound near `m = 1` and windows.** With `C₃(τ) ≤ A π`, the check
`shearNearOneCheck δ t A B pl r c w'` (`τ ≤ t`, `pl ≤ π`), a mesh `w` from `w 0 = 1 + δ` whose
windows `[w i, w (i + 1)]`, `i < n`, and last window `m ≥ w n` have bounds at most `B π`,
`C₄(τ) ≤ B π`. -/
theorem shearVerticalConstant_div_pi_le_of_windows {τ : ℝ} {δ t A B pl r c w' : ℚ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ t) (hpl : (pl : ℝ) ≤ Real.pi)
    (hC₃ : shearVerticalResidualConstant τ / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal A)
    (hcheck : shearNearOneCheck δ t A B pl r c w' = true) {w : ℕ → ℝ} {n : ℕ}
    (h0 : w 0 = 1 + δ)
    (hwin : ∀ i < n, (shearVerticalOuterCost (w i) + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalWindowCost (w i) (w (i + 1)))) /
        ENNReal.ofReal (Real.sqrt 2) / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal B)
    (htail : (shearVerticalOuterCost (w n) + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalTailCost (w n))) / ENNReal.ofReal (Real.sqrt 2) /
        ENNReal.ofReal Real.pi ≤ ENNReal.ofReal B) :
    shearVerticalConstant τ / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal B := by
  have hπ0 : ENNReal.ofReal Real.pi ≠ 0 := by simpa using Real.pi_pos
  have hπ : ENNReal.ofReal Real.pi ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.div_le_iff hπ0 hπ]
  refine shearVerticalConstant_le_of_windows τ (fun m hm hm0 ↦ ?_)
    (fun i hi ↦ (ENNReal.div_le_iff hπ0 hπ).1 (hwin i hi)) ((ENNReal.div_le_iff hπ0 hπ).1 htail)
  exact (ENNReal.div_le_iff hπ0 hπ).1
    (shearVerticalTerm_le_of_near_one hτ0 hτ hpl hC₃ hcheck hm (h0 ▸ hm0))

end IncompressibleFlow.SharpHolder
