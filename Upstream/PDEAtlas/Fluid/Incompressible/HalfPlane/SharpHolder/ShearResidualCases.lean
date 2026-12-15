/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearResidualChains

/-!
# The constant `C₁(τ)` of `v_x` from four chains of slabs

## Motivation

PDEAtlas bounds the residual of the constant `C₁(τ)` of Part I, Lemma 3.4 of Chen and Hou (the
estimate of `v_x` in `x`) at `B ≥ 4`, `h > 0` by the envelope `shearResidualEnvelope τ κ E W` at
`A = min(h, B)`, for `κ ≤ min(9, B - 1)`, an edge bound `E ≥ E(B)` and a mass `W(A)` above the mass
of `|Δ|` over `(A, B]` (`shearResidual_le_envelope`). Four ranges of `B` cover every `B ≥ 4`:
`B ≤ 6` with `κ = 3`, `E = 0.6695 ≥ E(4)`; `6 < B ≤ 8` with `κ = 5`, `E = 0.5138 ≥ E(6)`;
`8 < B ≤ 10` with `κ = 7`, `E = 0.4331 ≥ E(8)`, each with the mass of `|Δ|` over `(A, t_e]` up to
the end `t_e ≥ B` of its chain; and `B > 10` with `κ = 9`, `E = 0 = E(B)` and the whole outer mass.
Each range has a chain of slabs (`shearResidualEnvelope_le_of_chain`) from a height `a = sa²`. Below
`a` the envelope without its line defect is bounded by the bounds of `u_y` near the axis and
`S_low(10, A) ≤ 6 π √A`; above the end `R = sR²` of the last chain by the bounds of `u_y` at large
heights and the lower cost of a top slab `[ℓ, ∞)`.

## Main definitions

* `shearResidualBottomOk τ₀ c E a sa U M`: the check of the envelope below `a = sa²`.
* `shearResidualTopOk τ₀ c E R sR U ℓ N`: the check of the envelope above `R = sR²`.
* `shearResidualTailsOk τ₀ c sa sR ℓ N s₁ e₁ s₂ e₂ s₃ e₃ s₄ e₄`: the heads and the ends of the four
  chains and the checks of the tails.

## Main results

* `shearResidualEnvelope_mono`: the envelope increases with `τ`.
* `shearOuterMassBelow_mono`: the mass of `|Δ|` over `(h, B]` increases with `B`.
* `shearResidualEnvelope_le_bottom`, `shearResidualEnvelope_le_top`: the envelope below `a` and
  above `R`.
* `shearResidualEnvelope_le_of_range`: the envelope of one range of `B` on `(0, t_e]`, from its
  chain and the check below `a`.
* `shearResidual_le_of_envelope`: the residual at `(h, B)` from a bound of the envelope.
* `shearResidualConstant_le_of_chains`: `C₁(τ)/π ≤ c` for every `τ ≤ τ₀`, from four chains and the
  checks of the tails.
-/

@[expose] public section

open MeasureTheory Set PDE.Analysis
open scoped ENNReal

namespace IncompressibleFlow.SharpHolder

/-- The envelope of `v_x` increases with `τ`. -/
theorem shearResidualEnvelope_mono {τ τ' κ E : ℝ} {W : ℝ → ℝ≥0∞} (h : τ ≤ τ') (A : ℝ) :
    shearResidualEnvelope τ κ E W A ≤ shearResidualEnvelope τ' κ E W A := by
  unfold shearResidualEnvelope
  gcongr

/-- The mass of `|Δ|` over `(h, B]` increases with the upper height `B`. -/
theorem shearOuterMassBelow_mono (h : ℝ) {B B' : ℝ} (hB : B ≤ B') :
    shearOuterMassBelow h B ≤ shearOuterMassBelow h B' :=
  lintegral_mono_set (Ioc_subset_Ioc_right hB)

/-- The check of the envelope of `v_x` below `a = sa²` with the weight `τ₀`, the bound `c √2 π`,
the edge bound `E`, the bound `U` of `U(a)` and the bound `M` of the outer mass `W(a)`, with
`3141592/10^6 < π < 3141593/10^6`: the bound `√2 π + (√2 π + τ₀ (U + 2 √2 √a (3π/2 + M))) +
τ₀ (6 π √a + E)` from above is at most `c √2 π` from below. -/
def shearResidualBottomOk (τ₀ c E a sa U M : ℚ) : Bool :=
  decide (0 ≤ τ₀ ∧ 0 ≤ c ∧ 0 ≤ E ∧ 0 < sa ∧ a = sa * sa ∧ 0 ≤ U ∧ 0 ≤ M ∧
    sqrtHigh 2 * (3141593 / 10 ^ 6) + (sqrtHigh 2 * (3141593 / 10 ^ 6) + τ₀ * (U +
      2 * sqrtHigh 2 * sa * (3 * (3141593 / 10 ^ 6) / 2 + M))) +
      τ₀ * (6 * (3141593 / 10 ^ 6) * sa + E) ≤ c * sqrtLow 2 * (3141592 / 10 ^ 6))

/-- **The envelope of `v_x` near the axis.** If the check below `a` passes, `U(a) ≤ U`, the outer
mass `W(a)` is at most `M` and `W'(A)` is at most the outer mass `W(A)`, then the envelope with the
mass `W'` is at most `c √2 π` at `A ∈ (0, a]`. -/
theorem shearResidualEnvelope_le_bottom {τ₀ c E a sa U M : ℚ}
    (h : shearResidualBottomOk τ₀ c E a sa U M = true) {κ : ℝ} {W : ℝ → ℝ≥0∞}
    (hU : shearUpperEnvelope a ≤ ENNReal.ofReal U) (hM : shearOuterMass a ≤ ENNReal.ofReal M)
    {A : ℝ} (hA : 0 < A) (hAa : A ≤ a) (hW : W A ≤ shearOuterMass A) :
    shearResidualEnvelope τ₀ κ E W A ≤ ENNReal.ofReal (c * Real.sqrt 2 * Real.pi) := by
  simp only [shearResidualBottomOk, decide_eq_true_eq] at h
  obtain ⟨hτ₀, hc, hE, hsa, ha, hU0, hM0, hle⟩ := h
  have hτ' : (0 : ℝ) ≤ τ₀ := by exact_mod_cast hτ₀
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hE' : (0 : ℝ) ≤ E := by exact_mod_cast hE
  have hsa' : (0 : ℝ) < sa := by exact_mod_cast hsa
  have hU0' : (0 : ℝ) ≤ U := by exact_mod_cast hU0
  have hM0' : (0 : ℝ) ≤ M := by exact_mod_cast hM0
  have hsq : Real.sqrt a = sa := by
    rw [ha]
    push_cast
    exact Real.sqrt_mul_self hsa'.le
  have hH := shearHolderEnvelope_le_bottom hτ' hA hAa hU0' hM0' hU hM
  have hL : shearLowerCost 10 A ≤ ENNReal.ofReal (6 * Real.pi * Real.sqrt a) :=
    (shearLowerCost_le_bottom hA).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have h2 := sqrt_le_sqrtHigh (q := 2) (by norm_num)
  have h2h : (0 : ℝ) ≤ sqrtHigh 2 := by exact_mod_cast (sqrtHigh_pos (q := 2) (by norm_num)).le
  push_cast at h2
  have hπ : Real.pi ≤ 3141593 / 10 ^ 6 := by
    have := Real.pi_lt_d6
    norm_num at this ⊢
    linarith
  have hb : Real.sqrt 2 * Real.pi + (Real.sqrt 2 * Real.pi + τ₀ * (U + 2 * Real.sqrt 2 *
      Real.sqrt a * (3 * Real.pi / 2 + M))) + τ₀ * (6 * Real.pi * Real.sqrt a + E) ≤
      c * Real.sqrt 2 * Real.pi := by
    have hle' := (Rat.cast_le (K := ℝ)).2 hle
    push_cast at hle'
    rw [hsq]
    refine le_trans ?_ (hle'.trans ?_)
    · gcongr
    · rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left sqrtLow_two_mul_pi_le hc'
  refine (shearResidualEnvelope_le hW).trans ?_
  calc ENNReal.ofReal (Real.sqrt 2 * Real.pi) + shearHolderEnvelope τ₀ A +
        ENNReal.ofReal τ₀ * (shearLowerCost 10 A + ENNReal.ofReal E)
      ≤ ENNReal.ofReal (Real.sqrt 2 * Real.pi) + ENNReal.ofReal (Real.sqrt 2 * Real.pi +
          τ₀ * (U + 2 * Real.sqrt 2 * Real.sqrt a * (3 * Real.pi / 2 + M))) +
          ENNReal.ofReal τ₀ * (ENNReal.ofReal (6 * Real.pi * Real.sqrt a) + ENNReal.ofReal E) := by
        gcongr
    _ = ENNReal.ofReal (Real.sqrt 2 * Real.pi + (Real.sqrt 2 * Real.pi + τ₀ * (U +
          2 * Real.sqrt 2 * Real.sqrt a * (3 * Real.pi / 2 + M))) +
          τ₀ * (6 * Real.pi * Real.sqrt a + E)) := by
        rw [← ENNReal.ofReal_add (by positivity) hE', ← ENNReal.ofReal_mul hτ',
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb

/-- The check of the envelope of `v_x` above `R = sR²` with the weight `τ₀`, the bound `c √2 π`,
the edge bound `E`, the bound `U` of `U(R)` and the lower cost `N`, in units of `2^-64`, of the top
slab `[ℓ, ∞)` with `ℓ ≤ R`, with `3141592/10^6 < π < 3141593/10^6`: the bound
`√2 π + (√2 π/√R + τ₀ (U + 4 · 232/√R + 234 √2/√R)) + τ₀ (N/2^64 + E)` from above is at most
`c √2 π` from below. -/
def shearResidualTopOk (τ₀ c E R sR U ℓ : ℚ) (N : ℤ) : Bool :=
  decide (0 ≤ τ₀ ∧ 0 ≤ c ∧ 0 ≤ E ∧ 0 < sR ∧ R = sR * sR ∧ 3 ≤ R ∧ ℓ ≤ R ∧ 0 ≤ U ∧ 0 ≤ N ∧
    sqrtHigh 2 * (3141593 / 10 ^ 6) + (sqrtHigh 2 * (3141593 / 10 ^ 6) / sR + τ₀ * (U +
      4 * (232 / sR) + 234 * sqrtHigh 2 / sR)) + τ₀ * ((N : ℚ) / 2 ^ 64 + E) ≤
      c * sqrtLow 2 * (3141592 / 10 ^ 6))

/-- **The envelope of `v_x` at large heights.** If the check above `R` passes with the top slab
`shearLowerSlab ℓ 8 = some N`, `U(R) ≤ U` and `W(A)` is at most the outer mass, then the envelope
with the mass `W` is at most `c √2 π` at `A ≥ R`. -/
theorem shearResidualEnvelope_le_top {τ₀ c E R sR U ℓ : ℚ} {N : ℤ}
    (h : shearResidualTopOk τ₀ c E R sR U ℓ N = true) (hN : shearLowerSlab ℓ 8 = some N)
    {κ : ℝ} {W : ℝ → ℝ≥0∞} (hU : shearUpperEnvelope R ≤ ENNReal.ofReal U) {A : ℝ}
    (hRA : R ≤ A) (hW : W A ≤ shearOuterMass A) :
    shearResidualEnvelope τ₀ κ E W A ≤ ENNReal.ofReal (c * Real.sqrt 2 * Real.pi) := by
  simp only [shearResidualTopOk, decide_eq_true_eq] at h
  obtain ⟨hτ₀, hc, hE, hsR, hR, hR3, hℓR, hU0, hN0, hle⟩ := h
  have hτ' : (0 : ℝ) ≤ τ₀ := by exact_mod_cast hτ₀
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hE' : (0 : ℝ) ≤ E := by exact_mod_cast hE
  have hsR' : (0 : ℝ) < sR := by exact_mod_cast hsR
  have hU0' : (0 : ℝ) ≤ U := by exact_mod_cast hU0
  have hN0' : (0 : ℝ) ≤ N := by exact_mod_cast hN0
  have hR' : (3 : ℝ) ≤ R := by exact_mod_cast hR3
  have hsq : Real.sqrt R = sR := by
    rw [hR]
    push_cast
    exact Real.sqrt_mul_self hsR'.le
  have hH := shearHolderEnvelope_le_top hτ' hR' hRA hU0' hU
  have hL := shearLowerCost_le_shearLowerSlab_top le_rfl hN
    ((by exact_mod_cast hℓR : (ℓ : ℝ) ≤ R).trans hRA)
  have h2 := sqrt_le_sqrtHigh (q := 2) (by norm_num)
  have h2h : (0 : ℝ) ≤ sqrtHigh 2 := by exact_mod_cast (sqrtHigh_pos (q := 2) (by norm_num)).le
  push_cast at h2
  have hπ : Real.pi ≤ 3141593 / 10 ^ 6 := by
    have := Real.pi_lt_d6
    norm_num at this ⊢
    linarith
  have hb : Real.sqrt 2 * Real.pi + (Real.sqrt 2 * Real.pi / Real.sqrt R + τ₀ * (U +
      4 * (232 / Real.sqrt R) + 234 * Real.sqrt 2 / Real.sqrt R)) + τ₀ * (N / 2 ^ 64 + E) ≤
      c * Real.sqrt 2 * Real.pi := by
    have hle' := (Rat.cast_le (K := ℝ)).2 hle
    push_cast at hle'
    rw [hsq]
    refine le_trans ?_ (hle'.trans ?_)
    · gcongr
    · rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left sqrtLow_two_mul_pi_le hc'
  refine (shearResidualEnvelope_le hW).trans ?_
  calc ENNReal.ofReal (Real.sqrt 2 * Real.pi) + shearHolderEnvelope τ₀ A +
        ENNReal.ofReal τ₀ * (shearLowerCost 10 A + ENNReal.ofReal E)
      ≤ ENNReal.ofReal (Real.sqrt 2 * Real.pi) + ENNReal.ofReal (Real.sqrt 2 * Real.pi /
          Real.sqrt R + τ₀ * (U + 4 * (232 / Real.sqrt R) + 234 * Real.sqrt 2 / Real.sqrt R)) +
          ENNReal.ofReal τ₀ * (ENNReal.ofReal (N / 2 ^ 64) + ENNReal.ofReal E) := by
        gcongr
    _ = ENNReal.ofReal (Real.sqrt 2 * Real.pi + (Real.sqrt 2 * Real.pi / Real.sqrt R + τ₀ * (U +
          4 * (232 / Real.sqrt R) + 234 * Real.sqrt 2 / Real.sqrt R)) +
          τ₀ * (N / 2 ^ 64 + E)) := by
        rw [← ENNReal.ofReal_add (by positivity) hE', ← ENNReal.ofReal_mul hτ',
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb

/-- **One range of `B`.** Let `W` be a mass at most the outer mass that decreases with the height
and splits at every height as the outer mass does. If the suffixes of the chain `s :: rows` with
the last row `e` pass `shearResidualStepOk ρ τ₀ c κ E tab`, `κ ≤ 9`, the table bounds the lower
cost, `U(t_s) ≤ U_s`, `W(t_e) ≤ M_e`, the outer mass at `t_s` is at most `M` and the check below
`t_s` passes from `U_s` and `M`, then `U(t_e) ≤ U_e` and the envelope with the mass `W` is at most
`c √2 π` on `(0, t_e]`. -/
theorem shearResidualEnvelope_le_of_range {ρ τ₀ c κ E : ℚ} {tab : List (ℚ × ℚ × ℚ)}
    {W : ℝ → ℝ≥0∞} (hWa : ∀ a b : ℝ, a ≤ b → W b ≤ W a)
    (hWs : ∀ a b : ℝ, a ≤ b →
      W a ≤ (∫⁻ t in Ioc a b, ∫⁻ p in Ioi (0 : ℝ), ‖shearDifference p t‖ₑ) + W b)
    (hWo : ∀ A, W A ≤ shearOuterMass A) (hκ : κ ≤ 9) (htab : IsShearLowerTable tab)
    {s e : ℚ × ℚ × ℚ × ℤ} {rows : List (ℚ × ℚ × ℚ × ℤ)}
    (h : ∀ k < rows.length, shearResidualStepOk ρ τ₀ c κ E tab ((s :: rows).drop k) = true)
    (hl : (s :: rows).getLast? = some e)
    (hU : shearUpperEnvelope s.1 ≤ ENNReal.ofReal s.2.1) (hW : W e.1 ≤ ENNReal.ofReal e.2.2.1)
    {sa M : ℚ} (hb : shearResidualBottomOk τ₀ c E s.1 sa s.2.1 M = true)
    (hM : shearOuterMass s.1 ≤ ENNReal.ofReal M) :
    shearUpperEnvelope e.1 ≤ ENNReal.ofReal e.2.1 ∧ ∀ A : ℝ, 0 < A → A ≤ e.1 →
      shearResidualEnvelope τ₀ κ E W A ≤ ENNReal.ofReal (c * Real.sqrt 2 * Real.pi) := by
  have hb' := hb
  simp only [shearResidualBottomOk, decide_eq_true_eq] at hb'
  obtain ⟨hτ₀, hc, -⟩ := hb'
  obtain ⟨hUe, -, hmid⟩ := shearResidualEnvelope_le_of_chain hWa hWs hτ₀ hc hκ htab h hl hU hW
  refine ⟨hUe, fun A hA hAe ↦ ?_⟩
  rcases le_or_gt A s.1 with has | has
  · exact shearResidualEnvelope_le_bottom hb hU hM hA has (hWo A)
  · exact hmid A ⟨has, hAe⟩

/-- The residual of `C₁(τ)` at `B ≥ 4`, `h > 0` is at most a bound of the envelope with a weight
`τ₀ ≥ τ`, `κ ≤ min(9, B - 1)`, `E ≥ E(B)` and a mass `W` above the mass of `|Δ|` over
`(min(h, B), B]`. -/
theorem shearResidual_le_of_envelope {τ τ₀ κ E B h : ℝ} {W : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    (hτ : τ ≤ τ₀) (hB : 4 ≤ B) (hh : 0 < h) (hκ : κ ≤ 9) (hκB : κ ≤ B - 1)
    (hE : shearEdgeCost B ≤ E) (hW : shearOuterMassBelow (min h B) B ≤ W (min h B))
    (hC : shearResidualEnvelope τ₀ κ E W (min h B) ≤ C) :
    shearInnerMassCost B (min h B) + shearLineCost B (min h B) + ENNReal.ofReal τ *
      (shearUpperCost B (min h B) + shearLowerCost B (min h B) + shearOuterCost B h) ≤ C :=
  (shearResidual_le_envelope hB hh hκ hκB hE hW).trans ((shearResidualEnvelope_mono hτ _).trans hC)

/-- The heads and the ends of the four chains `s_i :: rows_i` with the last rows `e_i` and the
checks of the tails, with `π < 3141593/10^6`: the chains start at the same height `t_{s₄}` with
`6 π sa ≤ U_{s_i}`; they end at `6 ≤ t_{e₁}`, `8 ≤ t_{e₂}`, `10 ≤ t_{e₃}` and `R = t_{e₄}` with
`117/R ≤ M_{e₄}`; the envelope of each range passes the check below `t_{s₄} = sa²` with the edge
bound of its range, the bound `U_{s_i}` and the bound `M_{s₄}` of the outer mass; and the envelope
of the last range passes the check above `R = sR²` with the top slab `(ℓ, N)`. -/
def shearResidualTailsOk (τ₀ c sa sR ℓ : ℚ) (N : ℤ) (s₁ e₁ s₂ e₂ s₃ e₃ s₄ e₄ : ℚ × ℚ × ℚ × ℤ) :
    Bool :=
  decide (s₁.1 = s₄.1 ∧ s₂.1 = s₄.1 ∧ s₃.1 = s₄.1 ∧ 6 ≤ e₁.1 ∧ 8 ≤ e₂.1 ∧ 10 ≤ e₃.1 ∧
    6 * (3141593 / 10 ^ 6) * sa ≤ s₁.2.1 ∧ 6 * (3141593 / 10 ^ 6) * sa ≤ s₂.2.1 ∧
    6 * (3141593 / 10 ^ 6) * sa ≤ s₃.2.1 ∧ 6 * (3141593 / 10 ^ 6) * sa ≤ s₄.2.1 ∧
    117 / e₄.1 ≤ e₄.2.2.1 ∧
    shearResidualBottomOk τ₀ c (6695 / 10 ^ 4) s₁.1 sa s₁.2.1 s₄.2.2.1 = true ∧
    shearResidualBottomOk τ₀ c (5138 / 10 ^ 4) s₂.1 sa s₂.2.1 s₄.2.2.1 = true ∧
    shearResidualBottomOk τ₀ c (4331 / 10 ^ 4) s₃.1 sa s₃.2.1 s₄.2.2.1 = true ∧
    shearResidualBottomOk τ₀ c 0 s₄.1 sa s₄.2.1 s₄.2.2.1 = true ∧
    shearResidualTopOk τ₀ c 0 e₄.1 sR e₄.2.1 ℓ N = true)

/-- **The bound of `C₁(τ)` from four chains.** If the steps of the four chains `s_i :: rows_i`
with the last rows `e_i` pass `shearResidualStepOk` with `(κ, E)` equal to `(3, 0.6695)`,
`(5, 0.5138)`, `(7, 0.4331)` and `(9, 0)`, the table bounds the lower cost, the top slab has
`shearLowerSlab ℓ 8 = some N` and the tails pass `shearResidualTailsOk`, then `C₁(τ)/π ≤ c` for
every `τ ≤ τ₀`. The ranges `B ≤ 6`, `6 < B ≤ 8`, `8 < B ≤ 10`, `B > 10` and the edge bounds `E`
are those at which PDEAtlas bounds the edge cost (`shearEdgeCost_four_le`, `shearEdgeCost_six_le`,
`shearEdgeCost_eight_le`, `shearEdgeCost_eq_zero`); a list of ranges as a parameter needs a bound
of the edge cost at a general `B`, which PDEAtlas does not state. -/
theorem shearResidualConstant_le_of_chains {ρ τ₀ c : ℚ} {tab : List (ℚ × ℚ × ℚ)} {τ : ℝ}
    (hτ : τ ≤ τ₀) (htab : IsShearLowerTable tab)
    {s₁ e₁ s₂ e₂ s₃ e₃ s₄ e₄ : ℚ × ℚ × ℚ × ℤ} {r₁ r₂ r₃ r₄ : List (ℚ × ℚ × ℚ × ℤ)}
    (h₁ : ∀ k < r₁.length,
      shearResidualStepOk ρ τ₀ c 3 (6695 / 10 ^ 4) tab ((s₁ :: r₁).drop k) = true)
    (h₂ : ∀ k < r₂.length,
      shearResidualStepOk ρ τ₀ c 5 (5138 / 10 ^ 4) tab ((s₂ :: r₂).drop k) = true)
    (h₃ : ∀ k < r₃.length,
      shearResidualStepOk ρ τ₀ c 7 (4331 / 10 ^ 4) tab ((s₃ :: r₃).drop k) = true)
    (h₄ : ∀ k < r₄.length, shearResidualStepOk ρ τ₀ c 9 0 tab ((s₄ :: r₄).drop k) = true)
    (hl₁ : (s₁ :: r₁).getLast? = some e₁) (hl₂ : (s₂ :: r₂).getLast? = some e₂)
    (hl₃ : (s₃ :: r₃).getLast? = some e₃) (hl₄ : (s₄ :: r₄).getLast? = some e₄)
    {sa sR ℓ : ℚ} {N : ℤ} (hN : shearLowerSlab ℓ 8 = some N)
    (ht : shearResidualTailsOk τ₀ c sa sR ℓ N s₁ e₁ s₂ e₂ s₃ e₃ s₄ e₄ = true) :
    shearResidualConstant τ / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal c := by
  simp only [shearResidualTailsOk, decide_eq_true_eq] at ht
  obtain ⟨hs₁, hs₂, hs₃, he₁, he₂, he₃, hU₁, hU₂, hU₃, hU₄, hM₄, hb₁, hb₂, hb₃, hb₄, htop⟩ := ht
  have hb := hb₄
  simp only [shearResidualBottomOk, decide_eq_true_eq] at hb
  obtain ⟨hτ₀, hc, -, hsa, ha, -⟩ := hb
  have ht := htop
  simp only [shearResidualTopOk, decide_eq_true_eq] at ht
  obtain ⟨-, -, -, -, -, hR3, -⟩ := ht
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hsa' : (0 : ℝ) < sa := by exact_mod_cast hsa
  have hπ : Real.pi ≤ 3141593 / 10 ^ 6 := by
    have := Real.pi_lt_d6
    norm_num at this ⊢
    linarith
  -- the bounds at the ends of the chains
  have hUa : ∀ U : ℚ, 6 * (3141593 / 10 ^ 6) * sa ≤ U →
      shearUpperEnvelope s₄.1 ≤ ENNReal.ofReal U := by
    intro U hU
    have ha' : ((s₄.1 : ℚ) : ℝ) = sa * sa := by rw [ha]; push_cast; ring
    refine (shearUpperEnvelope_le_bottom (by rw [ha']; exact mul_pos hsa' hsa')).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [ha', Real.sqrt_mul_self hsa'.le]
    have := (Rat.cast_le (K := ℝ)).2 hU
    push_cast at this
    have := mul_le_mul_of_nonneg_right hπ hsa'.le
    linarith
  have hMR : shearOuterMass e₄.1 ≤ ENNReal.ofReal e₄.2.2.1 :=
    (shearOuterMass_le_top (by exact_mod_cast hR3)).trans
      (ENNReal.ofReal_le_ofReal (by exact_mod_cast hM₄))
  obtain ⟨-, hMa, -⟩ := shearResidualEnvelope_le_of_chain (W := shearOuterMass)
    (fun _ _ h ↦ shearOuterMass_anti h) (fun _ _ _ ↦ shearOuterMass_le_add) hτ₀ hc
    (by norm_num) htab h₄ hl₄ (hUa _ hU₄) hMR
  -- the four ranges
  have hr₁ := shearResidualEnvelope_le_of_range (W := fun A ↦ shearOuterMassBelow A e₁.1)
    (fun _ _ h ↦ shearOuterMassBelow_anti _ h) (fun _ _ h ↦ shearOuterMassBelow_le_add _ h)
    (fun A ↦ shearOuterMassBelow_le A _) (by norm_num) htab h₁ hl₁
    (by rw [hs₁]; exact hUa _ hU₁) (by simp [shearOuterMassBelow_self]) hb₁
    (by rw [hs₁]; exact hMa)
  have hr₂ := shearResidualEnvelope_le_of_range (W := fun A ↦ shearOuterMassBelow A e₂.1)
    (fun _ _ h ↦ shearOuterMassBelow_anti _ h) (fun _ _ h ↦ shearOuterMassBelow_le_add _ h)
    (fun A ↦ shearOuterMassBelow_le A _) (by norm_num) htab h₂ hl₂
    (by rw [hs₂]; exact hUa _ hU₂) (by simp [shearOuterMassBelow_self]) hb₂
    (by rw [hs₂]; exact hMa)
  have hr₃ := shearResidualEnvelope_le_of_range (W := fun A ↦ shearOuterMassBelow A e₃.1)
    (fun _ _ h ↦ shearOuterMassBelow_anti _ h) (fun _ _ h ↦ shearOuterMassBelow_le_add _ h)
    (fun A ↦ shearOuterMassBelow_le A _) (by norm_num) htab h₃ hl₃
    (by rw [hs₃]; exact hUa _ hU₃) (by simp [shearOuterMassBelow_self]) hb₃
    (by rw [hs₃]; exact hMa)
  have hr₄ := shearResidualEnvelope_le_of_range (W := shearOuterMass)
    (fun _ _ h ↦ shearOuterMass_anti h) (fun _ _ _ ↦ shearOuterMass_le_add)
    (fun _ ↦ le_rfl) (by norm_num) htab h₄ hl₄ (hUa _ hU₄) hMR hb₄ hMa
  -- the constant
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_mul hc', shearResidualConstant]
  refine iSup₂_le fun h hh ↦ iSup₂_le fun B hB ↦ ?_
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hc' Real.pi_pos.le)]
  refine le_of_le_of_eq ?_ (by congr 1; ring : ENNReal.ofReal (c * Real.sqrt 2 * Real.pi) = _)
  have hA : 0 < min h B := lt_min hh (by linarith)
  have hAB : min h B ≤ B := min_le_right _ _
  rcases le_or_gt B 6 with hB₁ | hB₁
  · have hBe : B ≤ e₁.1 := hB₁.trans (by exact_mod_cast he₁)
    exact shearResidual_le_of_envelope (κ := ((3 : ℚ) : ℝ)) (E := ((6695 / 10 ^ 4 : ℚ) : ℝ))
      (W := fun A ↦ shearOuterMassBelow A e₁.1) hτ hB hh (by norm_num) (by push_cast; linarith)
      ((shearEdgeCost_anti le_rfl hB).trans (by push_cast; exact shearEdgeCost_four_le))
      (shearOuterMassBelow_mono _ hBe) (hr₁.2 _ hA (hAB.trans hBe))
  rcases le_or_gt B 8 with hB₂ | hB₂
  · have hBe : B ≤ e₂.1 := hB₂.trans (by exact_mod_cast he₂)
    exact shearResidual_le_of_envelope (κ := ((5 : ℚ) : ℝ)) (E := ((5138 / 10 ^ 4 : ℚ) : ℝ))
      (W := fun A ↦ shearOuterMassBelow A e₂.1) hτ hB hh (by norm_num) (by push_cast; linarith)
      ((shearEdgeCost_anti (by norm_num) hB₁.le).trans (by push_cast; exact shearEdgeCost_six_le))
      (shearOuterMassBelow_mono _ hBe) (hr₂.2 _ hA (hAB.trans hBe))
  rcases le_or_gt B 10 with hB₃ | hB₃
  · have hBe : B ≤ e₃.1 := hB₃.trans (by exact_mod_cast he₃)
    exact shearResidual_le_of_envelope (κ := ((7 : ℚ) : ℝ)) (E := ((4331 / 10 ^ 4 : ℚ) : ℝ))
      (W := fun A ↦ shearOuterMassBelow A e₃.1) hτ hB hh (by norm_num) (by push_cast; linarith)
      ((shearEdgeCost_anti (by norm_num) hB₂.le).trans
        (by push_cast; exact shearEdgeCost_eight_le))
      (shearOuterMassBelow_mono _ hBe) (hr₃.2 _ hA (hAB.trans hBe))
  refine shearResidual_le_of_envelope (κ := ((9 : ℚ) : ℝ)) (E := ((0 : ℚ) : ℝ))
    (W := shearOuterMass) hτ hB hh
    (by norm_num) (by push_cast; linarith) (by rw [shearEdgeCost_eq_zero hB₃.le]; simp)
    (shearOuterMassBelow_le _ _) ?_
  rcases le_or_gt (min h B) e₄.1 with hAe | hAe
  · exact hr₄.2 _ hA hAe
  · exact shearResidualEnvelope_le_top htop hN hr₄.1 hAe.le le_rfl

end IncompressibleFlow.SharpHolder
