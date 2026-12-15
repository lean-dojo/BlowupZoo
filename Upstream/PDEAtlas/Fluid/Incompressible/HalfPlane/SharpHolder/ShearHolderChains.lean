/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.ShearHolderWalk
public import Upstream.PDEAtlas.Analysis.Integration.BoundChains

/-!
# The constant `C₂(τ)` of `u_y` from a chain of segments

## Motivation

By `shearConstant_le_iSup_envelope`, the constant `C₂(τ)` of Part I, Lemma 3.4 of Chen and Hou
(the estimate of `u_y` in `x`) is at most `sup_{A > 0} E_τ(A)/√2` for the envelope
`E_τ(A) = X(A) + τ (U(A) + 2 (2A)^{1/2} W(A))`. PDEAtlas checks `E_{τ₀} ≤ c √2 π` on the slabs of
a range `(t, e]` of heights by the walk `shearHolderWalk` with the slab check
`shearHolderSlabCheck τ₀ c`, from a bound of `U(t)` and a bound of `W(e)`, and it bounds the
envelope near `A = 0` and at large `A` (`shearHolderEnvelope_le_bottom`,
`shearHolderEnvelope_le_top`). A chain of rows `(t, U, M)` stores the ends of the segments of the
walk with the bounds `U` of `U(t)` and `M` of `W(t)`, so that the kernel checks one segment at a
time: the bound of `U` passes upwards along the chain, the bound of `W` downwards.

## Main definitions

* `shearHolderStepOk ρ next fuel τ₀ c rows`: the first segment of the chain `rows` passes the walk
  with the slab costs `shearSlabCost ρ`, the heights `next` and the slab check
  `shearHolderSlabCheck τ₀ c`.
* `shearHolderTailsOk τ₀ c sa U₀ M₀ sR U₁ M₁`: the checks of the envelope below `a = sa²` and above
  `R = sR²` from the bounds `U₀` of `U(a)`, `M₀` of `W(a)`, `U₁` of `U(R)` and `M₁` of `W(R)`.

## Main results

* `shearHolderEnvelope_mono`: the envelope increases with `τ`.
* `shearHolderEnvelope_le_of_chain`: along a chain whose segments pass, the bound of `U` at the
  first row gives the bound at the last, the bound of `W` at the last row gives the bound at the
  first, and `E_{τ₀} ≤ c √2 π` between the first and the last row.
* `shearConstant_le_of_chain`: `C₂(τ)/π ≤ c` for every `τ ≤ τ₀`, from a chain from `sa²` to `sR²`
  and the checks of the tails.
-/

@[expose] public section

open MeasureTheory Set PDE.Analysis
open scoped ENNReal

namespace IncompressibleFlow.SharpHolder

/-- The check of the first segment of a chain `(t₀, U₀, M₀), (t₁, U₁, M₁), …`: `0 ≤ t₀`,
`0 ≤ U₀`, `0 ≤ M₁` and the walk from `t₀` to `t₁` with the slab costs `shearSlabCost ρ`, the next
height `next`, at most `fuel` slabs and the slab check `shearHolderSlabCheck τ₀ c` passes, from
`U₀`, `M₀` to `U₁`, `M₁`. A chain of fewer than two rows passes. -/
def shearHolderStepOk (ρ : ℚ) (next : ℚ → ℚ) (fuel : ℕ) (τ₀ c : ℚ) :
    List (ℚ × ℚ × ℚ) → Bool
  | (t₀, U₀, M₀) :: (t₁, U₁, M₁) :: _ =>
    decide (0 ≤ t₀ ∧ 0 ≤ U₀ ∧ 0 ≤ M₁) &&
      shearHolderWalk (shearSlabCost ρ) shearSlabMass next (shearHolderSlabCheck τ₀ c) U₁ M₁ fuel
        t₀ t₁ U₀ M₀
  | _ => true

/-- The checks of the tails of the envelope of `u_y` with the weight `τ₀` and the bound `c √2 π`
below `a = sa²` and above `R = sR²`, with `3141592/10^6 < π < 3141593/10^6`: `0 ≤ τ₀`, `0 ≤ c`,
`6 π √a ≤ U₀` bounds `U(a)` (`shearUpperEnvelope_le_bottom`), `117/R ≤ M₁` bounds `W(R)`
(`shearOuterMass_le_top`), and the bounds of `shearHolderEnvelope_le_bottom` from `U₀` and `M₀` and
of `shearHolderEnvelope_le_top` from `U₁` are at most `c √2 π`. -/
def shearHolderTailsOk (τ₀ c sa U₀ M₀ sR U₁ M₁ : ℚ) : Bool :=
  decide (0 ≤ τ₀ ∧ 0 ≤ c ∧ 0 < sa ∧ 6 * (3141593 / 10 ^ 6) * sa ≤ U₀ ∧ 0 ≤ M₀ ∧
    sqrtHigh 2 * (3141593 / 10 ^ 6) + τ₀ * (U₀ + 2 * sqrtHigh 2 * sa *
      (3 * (3141593 / 10 ^ 6) / 2 + M₀)) ≤ c * sqrtLow 2 * (3141592 / 10 ^ 6) ∧
    0 < sR ∧ 3 ≤ sR * sR ∧ 117 / (sR * sR) ≤ M₁ ∧ 0 ≤ U₁ ∧
    sqrtHigh 2 * (3141593 / 10 ^ 6) / sR + τ₀ * (U₁ + 4 * (232 / sR) +
      234 * sqrtHigh 2 / sR) ≤ c * sqrtLow 2 * (3141592 / 10 ^ 6))

/-- The envelope `X(A) + τ (U(A) + 2 (2A)^{1/2} W(A))` increases with `τ`. -/
theorem shearHolderEnvelope_mono {τ τ' : ℝ} (h : τ ≤ τ') (A : ℝ) :
    shearHolderEnvelope τ A ≤ shearHolderEnvelope τ' A := by
  unfold shearHolderEnvelope
  gcongr

/-- **Soundness of a chain of segments.** If `0 ≤ τ₀`, `0 ≤ c`, the suffixes `rows.drop k` of the
chain `s :: rows` with the last row `e` pass `shearHolderStepOk`, `U(t_s) ≤ U_s` and
`W(t_e) ≤ M_e`, then `U(t_e) ≤ U_e`, `W(t_s) ≤ M_s` and `E_{τ₀} ≤ c √2 π` on `(t_s, t_e]`. -/
theorem shearHolderEnvelope_le_of_chain {ρ τ₀ c : ℚ} {next : ℚ → ℚ} {fuel : ℕ} (hτ₀ : 0 ≤ τ₀)
    (hc : 0 ≤ c) {s e : ℚ × ℚ × ℚ} {rows : List (ℚ × ℚ × ℚ)}
    (h : ∀ k < rows.length, shearHolderStepOk ρ next fuel τ₀ c ((s :: rows).drop k) = true)
    (hl : (s :: rows).getLast? = some e)
    (hU : shearUpperEnvelope s.1 ≤ ENNReal.ofReal s.2.1)
    (hW : shearOuterMass e.1 ≤ ENNReal.ofReal e.2.2) :
    shearUpperEnvelope e.1 ≤ ENNReal.ofReal e.2.1 ∧ shearOuterMass s.1 ≤ ENNReal.ofReal s.2.2 ∧
      ∀ A ∈ Ioc (s.1 : ℝ) e.1, shearHolderEnvelope τ₀ A ≤
        ENNReal.ofReal (c * Real.sqrt 2 * Real.pi) := by
  -- the arguments by position: `refine bounds_of_chain (t := …)` times out in `isDefEq`
  have H := @bounds_of_chain (ℚ × ℚ × ℚ) (fun r ↦ r.1) (fun r ↦ r.2.1) (fun r ↦ r.2.2)
    (shearHolderStepOk ρ next fuel τ₀ c) shearUpperEnvelope shearOuterMass
    (fun A ↦ shearHolderEnvelope τ₀ A ≤ ENNReal.ofReal (c * Real.sqrt 2 * Real.pi))
  refine H ?_ h hl hU hW
  intro r₀ r₁ rest h0
  obtain ⟨t₀, U₀, M₀⟩ := r₀
  obtain ⟨t₁, U₁, M₁⟩ := r₁
  simp only [shearHolderStepOk, Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨ht, hU0, hM0⟩, hseg⟩ := h0
  obtain ⟨-, hUp, hWd, hE⟩ := shearHolderWalk_spec
    (P := fun A ↦ shearHolderEnvelope τ₀ A ≤ ENNReal.ofReal (c * Real.sqrt 2 * Real.pi))
    (fun _ _ h ↦ shearOuterMass_anti h) (fun _ _ _ ↦ shearOuterMass_le_add)
    (fun _ _ _ h ↦ lintegral_le_shearSlabCost h) (fun _ _ _ h ↦ lintegral_le_shearSlabMass h)
    (fun _ _ _ _ ht₀ _ hok hU hW _ hA ↦ shearHolderSlabCheck_spec hτ₀ hc ht₀ hok hU hW hA)
    hM0 fuel ht hU0 hseg
  exact ⟨hUp, hWd, hE⟩

/-- **The bound of `C₂(τ)` from a chain.** If the steps of the chain `s :: rows` from `t_s = sa²`
to its last row `e` with `t_e = sR²` pass `shearHolderStepOk` and the tails pass
`shearHolderTailsOk`, then `C₂(τ)/π ≤ c` for every `τ ≤ τ₀`. -/
theorem shearConstant_le_of_chain {ρ τ₀ c : ℚ} {next : ℚ → ℚ} {fuel : ℕ} {τ : ℝ} (hτ : τ ≤ τ₀)
    {s e : ℚ × ℚ × ℚ} {rows : List (ℚ × ℚ × ℚ)} {sa sR : ℚ}
    (h : ∀ k < rows.length, shearHolderStepOk ρ next fuel τ₀ c ((s :: rows).drop k) = true)
    (hl : (s :: rows).getLast? = some e) (hs : s.1 = sa * sa) (he : e.1 = sR * sR)
    (ht : shearHolderTailsOk τ₀ c sa s.2.1 s.2.2 sR e.2.1 e.2.2 = true) :
    shearConstant τ / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal c := by
  simp only [shearHolderTailsOk, decide_eq_true_eq] at ht
  obtain ⟨hτ₀, hc, hsa, hU₀, hM₀, hbot, hsR, hR, hM₁, hU₁, htop⟩ := ht
  have hτ₀' : (0 : ℝ) ≤ τ₀ := by exact_mod_cast hτ₀
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hsa' : (0 : ℝ) < sa := by exact_mod_cast hsa
  have hsR' : (0 : ℝ) < sR := by exact_mod_cast hsR
  have ha : ((s.1 : ℚ) : ℝ) = sa * sa := by rw [hs]; push_cast; ring
  have hRe : ((e.1 : ℚ) : ℝ) = sR * sR := by rw [he]; push_cast; ring
  have hsqa : Real.sqrt (s.1 : ℝ) = sa := by rw [ha, Real.sqrt_mul_self hsa'.le]
  have hsqR : Real.sqrt (e.1 : ℝ) = sR := by rw [hRe, Real.sqrt_mul_self hsR'.le]
  have hU0q : (0 : ℚ) ≤ s.2.1 := hU₀.trans' (mul_nonneg (by norm_num) hsa.le)
  have hU0 : (0 : ℝ) ≤ s.2.1 := by exact_mod_cast hU0q
  have hM0 : (0 : ℝ) ≤ s.2.2 := by exact_mod_cast hM₀
  have hU1 : (0 : ℝ) ≤ e.2.1 := by exact_mod_cast hU₁
  have hR' : (3 : ℝ) ≤ e.1 := by rw [hRe]; exact_mod_cast hR
  -- the rational bounds of `√2` and `π`
  have h2 := sqrt_le_sqrtHigh (q := 2) (by norm_num)
  have h2' := sqrtLow_le_sqrt (q := 2) (by norm_num)
  have h2p : (0 : ℝ) < sqrtLow 2 := by exact_mod_cast sqrtLow_pos (q := 2) (by norm_num)
  have h2h : (0 : ℝ) ≤ sqrtHigh 2 := by exact_mod_cast (sqrtHigh_pos (q := 2) (by norm_num)).le
  have h2a : (0 : ℝ) ≤ 2 * sqrtHigh 2 * sa := mul_nonneg (mul_nonneg zero_le_two h2h) hsa'.le
  push_cast at h2 h2'
  have hπ : Real.pi ≤ 3141593 / 10 ^ 6 := by
    have := Real.pi_lt_d6
    norm_num at this ⊢
    linarith
  have hπ' : 3141592 / 10 ^ 6 ≤ Real.pi := by
    have := Real.pi_gt_d6
    norm_num at this ⊢
    linarith
  have hcap : (c : ℝ) * sqrtLow 2 * (3141592 / 10 ^ 6) ≤ c * Real.sqrt 2 * Real.pi := by
    gcongr
  -- the bounds at the ends of the chain
  have hUa : shearUpperEnvelope s.1 ≤ ENNReal.ofReal s.2.1 := by
    refine (shearUpperEnvelope_le_bottom (by rw [ha]; positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hsqa]
    have := (Rat.cast_le (K := ℝ)).2 hU₀
    push_cast at this
    have := mul_le_mul_of_nonneg_right hπ hsa'.le
    linarith
  have hWR : shearOuterMass e.1 ≤ ENNReal.ofReal e.2.2 := by
    refine (shearOuterMass_le_top hR').trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hRe]
    exact_mod_cast hM₁
  obtain ⟨hUR, hWa, hmid⟩ := shearHolderEnvelope_le_of_chain hτ₀ hc h hl hUa hWR
  -- the envelope at every height
  have hE : ∀ A : ℝ, 0 < A → shearHolderEnvelope τ₀ A ≤
      ENNReal.ofReal (c * Real.sqrt 2 * Real.pi) := by
    intro A hA
    rcases le_or_gt A s.1 with has | has
    · refine (shearHolderEnvelope_le_bottom hτ₀' hA has hU0 hM0 hUa hWa).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hb : (sqrtHigh 2 : ℝ) * (3141593 / 10 ^ 6) + τ₀ * (s.2.1 + 2 * sqrtHigh 2 *
          sa * (3 * (3141593 / 10 ^ 6) / 2 + s.2.2)) ≤ c * sqrtLow 2 * (3141592 / 10 ^ 6) := by
        have := (Rat.cast_le (K := ℝ)).2 hbot
        push_cast at this
        linarith
      rw [hsqa]
      refine le_trans ?_ (hb.trans hcap)
      gcongr
    rcases le_or_gt A e.1 with hAe | hAe
    · exact hmid A ⟨has, hAe⟩
    · refine (shearHolderEnvelope_le_top hτ₀' hR' hAe.le hU1 hUR).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hb : (sqrtHigh 2 : ℝ) * (3141593 / 10 ^ 6) / sR + τ₀ * (e.2.1 +
          4 * (232 / sR) + 234 * sqrtHigh 2 / sR) ≤ c * sqrtLow 2 * (3141592 / 10 ^ 6) := by
        have := (Rat.cast_le (K := ℝ)).2 htop
        push_cast at this
        linarith
      rw [hsqR]
      refine le_trans ?_ (hb.trans hcap)
      gcongr
  -- the constant
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_mul hc']
  refine shearConstant_le_iSup_envelope.trans (iSup₂_le fun A hA ↦ ?_)
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hc' Real.pi_pos.le)]
  refine ((shearHolderEnvelope_mono hτ A).trans (hE A hA)).trans_eq ?_
  congr 1
  ring

end IncompressibleFlow.SharpHolder
