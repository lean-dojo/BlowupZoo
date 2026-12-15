/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.ShearResidualWalk
public import Upstream.PDEAtlas.Analysis.Integration.CellWalkChains
public import Upstream.PDEAtlas.Analysis.Integration.BoundChains

/-!
# The envelope of `v_x` from a chain of slabs with stored defects

## Motivation

PDEAtlas reduces the residual of the constant `C₁(τ)` of Part I, Lemma 3.4 of Chen and Hou (the
estimate of `v_x` in `x`) to the envelope
`(√2 π + X(A)) - D_κ(A) + τ (U(A) + L(A) + E + 2 (2A)^{1/2} W(A))` (`shearResidual_le_envelope`)
and checks it on the slabs of a walk of heights (`shearResidualSlabCheck`). Its slab check
computes the lower bound of the line defect `D_κ(t₀)` by a walk and compares the rational quotient
of the result, which the kernel evaluates more than once. Here a chain of rows `(t, U, M, D)`
stores, for the slab `(t, t']` from its row to the next, the walk `D` of the line defect at `t`
(`0` where the check needs no defect), compared once by equality with its computation, so that
the kernel checks one slab a theorem. The lower cost of a slab of heights (`shearLowerSlab`), a
pair of walks over about 120 columns, follows from the stored nodes of the walks
(`cellWalk_eq_of_walkStepOk`), so that the kernel checks one column a theorem.

## Main definitions

* `shearLowerLeftOk ℓ u`, `shearLowerRightOk ℓ u`: the checks of a step of the stored walks of
  `shearLowerSlab ℓ u` to the left and to the right of `p = 1`.
* `IsShearLowerTable tab`: the table `tab` bounds the lower cost `S_low(10, A)` on its entries.
* `shearLowerTableOfSlabs bot mid top`: the table of lower costs from bounds near the axis and from
  slab values.
* `shearResidualCheck τ c E δ tab`: PDEAtlas's slab check with a lower bound `δ` of the line defect.
* `shearResidualOk τ c κ E tab D`: the slab check with the stored defect `D/2^64`.
* `shearResidualStepOk ρ τ₀ c κ E tab rows`: the first slab of the chain `rows` passes PDEAtlas's
  walk `shearHolderWalk` with the stored defect of its row.

## Main results

* `shearLowerSlab_eq_of_walks`: the lower cost of a slab from the stored nodes of its two walks.
* `isShearLowerTable_of_slabs`: a table of lower costs from the bound near the axis and from slab
  values.
* `shearResidualCheck_spec`: a slab that passes the check has envelope at most `c √2 π` for every
  `A ∈ (t₀, t₁]`.
* `shearResidualOk_spec`: the same for the check with the stored defect.
* `shearResidualEnvelope_le_of_chain`: along a chain whose slabs pass, the bound of `U` at the
  first row gives the bound at the last, the bound of `W` at the last row gives the bound at the
  first, and the envelope is at most `c √2 π` between the first and the last row.
-/

@[expose] public section

open MeasureTheory Set PDE.Analysis
open scoped ENNReal

namespace IncompressibleFlow.SharpHolder

/-- The check of a step of a stored walk of the columns `shearLowerColumn ℓ u` to the left of
`p = 1`, the walk of `shearLowerSlab ℓ u` from `0` to `1 - 2^-12`. -/
def shearLowerLeftOk (ℓ u : ℚ) : List (ℚ × ℤ) → Bool :=
  walkStepOk shearLowerNextLeft (shearLowerColumn ℓ u) (1 - 1 / 2 ^ 12)

/-- The check of a step of a stored walk of the columns `shearLowerColumn ℓ u` to the right of
`p = 1`, the walk of `shearLowerSlab ℓ u` from `1 + 2^-12` to `9`. -/
def shearLowerRightOk (ℓ u : ℚ) : List (ℚ × ℤ) → Bool :=
  walkStepOk shearLowerNextRight (shearLowerColumn ℓ u) 9

/-- **The lower cost of a slab from its stored walks.** If the stored walks `L` from `(0, 0)` to
`(1 - 2^-12, a)` and `R` from `(1 + 2^-12, 0)` to `(9, b)` pass `shearLowerLeftOk ℓ u` and
`shearLowerRightOk ℓ u` at every step and have at most `100` and `1000` rows, then
`shearLowerSlab ℓ u` is `4 (a + b + ⌈2^64 N(ℓ)⌉)` with the bound `N(ℓ)` of the column around
`p = 1`. -/
theorem shearLowerSlab_eq_of_walks {ℓ u : ℚ} {L R : List (ℚ × ℤ)} {a b : ℤ} (hℓ : 0 < ℓ)
    (hL : ∀ k < L.length, shearLowerLeftOk ℓ u (L.drop k) = true)
    (hL₀ : L.head? = some (0, 0)) (hLe : L.getLast? = some (1 - 1 / 2 ^ 12, a))
    (hLn : L.length ≤ 100)
    (hR : ∀ k < R.length, shearLowerRightOk ℓ u (R.drop k) = true)
    (hR₀ : R.head? = some (1 + 1 / 2 ^ 12, 0)) (hRe : R.getLast? = some (9, b))
    (hRn : R.length ≤ 1000) :
    shearLowerSlab ℓ u = some (4 * (a + b + ceilScaled 64 (shearLowerNear ℓ))) := by
  simp only [shearLowerSlab, hℓ, ↓reduceIte, cellWalk_eq_of_walkStepOk hL hL₀ hLe hLn,
    cellWalk_eq_of_walkStepOk hR hR₀ hRe hRn]

/-- The table `tab` bounds the lower cost: `S_low(10, A) ≤ v` for every entry `(ℓ, u, v)` and
every `A ∈ [ℓ, u]`. -/
def IsShearLowerTable (tab : List (ℚ × ℚ × ℚ)) : Prop :=
  ∀ x ∈ tab, ∀ A : ℝ, (x.1 : ℝ) ≤ A → A ≤ x.2.1 → shearLowerCost 10 A ≤ ENNReal.ofReal x.2.2

/-- The table of lower costs with the entries `bot` near the axis, then the entries
`(ℓ, u, N/2^64)` of the slab values `(ℓ, u, N)` of `mid ++ top`. -/
def shearLowerTableOfSlabs (bot : List (ℚ × ℚ × ℚ)) (mid top : List (ℚ × ℚ × ℤ)) :
    List (ℚ × ℚ × ℚ) :=
  bot ++ (mid ++ top).map fun x ↦ (x.1, x.2.1, (x.2.2 : ℚ) / 2 ^ 64)

/-- **A table of lower costs from slab values.** The entries `bot` near the axis that pass
`shearLowerTableBottomOk`, the entries `(ℓ, u, N/2^64)` of `mid` with `shearLowerSlab ℓ u = some N`
and the entries `(ℓ, u, N/2^64)` of `top` with `shearLowerSlab ℓ 8 = some N`, which hold for every
`A ≥ ℓ`, bound the lower cost `S_low(10, A)` for `ℓ ≤ A ≤ u`. -/
theorem isShearLowerTable_of_slabs {bot : List (ℚ × ℚ × ℚ)} {mid top : List (ℚ × ℚ × ℤ)}
    (hb : shearLowerTableBottomOk bot = true)
    (hm : ∀ x ∈ mid, shearLowerSlab x.1 x.2.1 = some x.2.2)
    (ht : ∀ x ∈ top, shearLowerSlab x.1 8 = some x.2.2) :
    IsShearLowerTable (shearLowerTableOfSlabs bot mid top) := by
  intro x hx A h₁ h₂
  simp only [shearLowerTableOfSlabs, List.mem_append, List.mem_map] at hx
  rcases hx with hx | ⟨y, hy | hy, rfl⟩
  · exact shearLowerTableBottomOk_spec hb hx h₁ h₂
  · push_cast
    exact shearLowerCost_le_shearLowerSlab (hm y hy) h₁ h₂
  · push_cast
    exact shearLowerCost_le_shearLowerSlab_top le_rfl (ht y hy) h₁

/-- The check of the slab `[t₀, t₁]` with the weight `τ`, the bound `c √2 π`, the edge bound `E`,
a lower bound `δ` of the line defect `D_κ(t₀)` and the table `tab`, from the bounds `U` of `U(t₁)`
and `M` of `W(t₀)`. PDEAtlas's `shearResidualSlabCheck` is the case `δ = shearDefectLow κ t₀`, the
defect computed inside the check; with `shearResidualCheck_spec` it can be stated as a corollary
when this file moves to PDEAtlas. -/
def shearResidualCheck (τ c E δ : ℚ) (tab : List (ℚ × ℚ × ℚ)) (t₀ t₁ U M : ℚ) : Bool :=
  match shearLowerLookup tab t₀ t₁ with
  | some v =>
    let S := sqrtHigh 2 * (3141593 / 10 ^ 6) + shearMassEnvelopeHigh t₀
    let d := (t₀ / t₁) ^ 3 * max 0 δ
    decide (0 < t₀ ∧ 0 ≤ U ∧ 0 ≤ M ∧ 0 ≤ v ∧ 0 ≤ E ∧ d ≤ S ∧
      S - d + τ * (U + v + E + 2 * sqrtHigh (2 * t₁) * M) ≤ c * sqrtLow 2 * (3141592 / 10 ^ 6))
  | none => false

/-- **Soundness of the slab check.** -/
theorem shearResidualCheck_spec {τ c κ E δ t₀ t₁ U M : ℚ} {tab : List (ℚ × ℚ × ℚ)}
    {W : ℝ → ℝ≥0∞} (hWa : ∀ a b : ℝ, a ≤ b → W b ≤ W a) (hτ : 0 ≤ τ) (hc : 0 ≤ c) (hκ : κ ≤ 9)
    (htab : IsShearLowerTable tab)
    (hδ : ENNReal.ofReal δ ≤ shearLineDefect κ t₀)
    (h : shearResidualCheck τ c E δ tab t₀ t₁ U M = true)
    (hU : shearUpperEnvelope t₁ ≤ ENNReal.ofReal U) (hWM : W t₀ ≤ ENNReal.ofReal M)
    {A : ℝ} (hA : A ∈ Ioc (t₀ : ℝ) t₁) :
    shearResidualEnvelope τ κ E W A ≤ ENNReal.ofReal (c * Real.sqrt 2 * Real.pi) := by
  unfold shearResidualCheck at h
  split at h
  · rename_i v hv
    simp only [decide_eq_true_eq] at h
    obtain ⟨ht₀, hU0, hM0, hv0, hE0, hdS, hle⟩ := h
    obtain ⟨x, hx, hx₁, hx₂, hxv⟩ := shearLowerLookup_spec hv
    have ht₀' : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
    have hA0 : 0 < A := ht₀'.trans hA.1
    have ht₁ : (0 : ℚ) < t₁ := by exact_mod_cast hA0.trans_le hA.2
    -- the pieces
    have hX := shearMassEnvelope_le_high ht₀.le hA.1.le hA0
    have hL : shearLowerCost 10 A ≤ ENNReal.ofReal v := hxv ▸ htab x hx A
      ((by exact_mod_cast hx₁ : (x.1 : ℝ) ≤ t₀).trans hA.1.le) (hA.2.trans (by exact_mod_cast hx₂))
    have hUA := (shearUpperEnvelope_mono hA.2).trans hU
    have hWA := (hWa _ _ hA.1.le).trans hWM
    have hs : 2 * (2 * A) ^ (1 / 2 : ℝ) ≤ 2 * (sqrtHigh (2 * t₁) : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have h₁ := sqrt_le_sqrtHigh (q := 2 * t₁) (by linarith)
      push_cast at h₁
      have h₂ : Real.sqrt (2 * A) ≤ Real.sqrt (2 * t₁) := Real.sqrt_le_sqrt (by linarith [hA.2])
      linarith
    -- the line defect
    set d := (t₀ / t₁) ^ 3 * max 0 δ
    have hd0 : (0 : ℚ) ≤ d := by positivity
    have hD : ENNReal.ofReal (d : ℝ) ≤ shearLineDefect κ A := by
      have h₂ := shearLineDefect_le (c := (κ : ℝ)) (by exact_mod_cast hκ) ht₀' hA.1.le
      refine le_trans ?_ h₂
      have hr : ((t₀ : ℝ) / t₁) ^ 3 ≤ ((t₀ : ℝ) / A) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left ht₀'.le hA0 hA.2) 3
      rcases le_total 0 δ with hl | hl
      · simp only [d, max_eq_right hl]
        push_cast
        rw [ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hr) hδ
      · simp only [d, max_eq_left hl, mul_zero, Rat.cast_zero, ENNReal.ofReal_zero]
        exact zero_le
    -- the bound
    set S := sqrtHigh 2 * (3141593 / 10 ^ 6) + shearMassEnvelopeHigh t₀
    have hS : ENNReal.ofReal (Real.sqrt 2 * Real.pi) + shearMassEnvelope A ≤ ENNReal.ofReal S := by
      have h₁ := sqrtHigh_pos (q := 2) (by norm_num)
      have h₂ : (0 : ℝ) ≤ shearMassEnvelopeHigh t₀ := by
        exact_mod_cast (shearMassEnvelopeHigh_pos ht₀.le).le
      simp only [S]
      push_cast
      rw [ENNReal.ofReal_add (by positivity) h₂]
      exact add_le_add (ENNReal.ofReal_le_ofReal sqrt_two_mul_pi_le_high) hX
    have hSq : (0 : ℝ) ≤ sqrtHigh (2 * t₁) := by exact_mod_cast (sqrtHigh_pos (by linarith)).le
    have hU0' : (0 : ℝ) ≤ U := by exact_mod_cast hU0
    have hM0' : (0 : ℝ) ≤ M := by exact_mod_cast hM0
    have hv0' : (0 : ℝ) ≤ v := by exact_mod_cast hv0
    have hE0' : (0 : ℝ) ≤ E := by exact_mod_cast hE0
    have hτ' : (0 : ℝ) ≤ τ := by exact_mod_cast hτ
    have hdS' : (d : ℝ) ≤ S := by exact_mod_cast hdS
    unfold shearResidualEnvelope
    calc (ENNReal.ofReal (Real.sqrt 2 * Real.pi) + shearMassEnvelope A) - shearLineDefect κ A +
          ENNReal.ofReal τ * (shearUpperEnvelope A + shearLowerCost 10 A + ENNReal.ofReal E +
            ENNReal.ofReal (2 * (2 * A) ^ (1 / 2 : ℝ)) * W A)
        ≤ (ENNReal.ofReal S - ENNReal.ofReal d) + ENNReal.ofReal τ * (ENNReal.ofReal U +
            ENNReal.ofReal v + ENNReal.ofReal E +
              ENNReal.ofReal (2 * (sqrtHigh (2 * t₁) : ℝ)) * ENNReal.ofReal M) := by
          gcongr
      _ = ENNReal.ofReal (S - d + τ * (U + v + E + 2 * sqrtHigh (2 * t₁) * M)) := by
          rw [← ENNReal.ofReal_sub _ (by exact_mod_cast hd0), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add hU0' hv0', ← ENNReal.ofReal_add (by positivity) hE0',
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hτ',
            ← ENNReal.ofReal_add (by linarith) (by positivity)]
      _ ≤ ENNReal.ofReal (c * Real.sqrt 2 * Real.pi) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hle' : ((S - d + τ * (U + v + E + 2 * sqrtHigh (2 * t₁) * M) : ℚ) : ℝ) ≤
              ((c * sqrtLow 2 * (3141592 / 10 ^ 6) : ℚ) : ℝ) := by exact_mod_cast hle
          push_cast at hle'
          refine hle'.trans ?_
          have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left sqrtLow_two_mul_pi_le hc'
  · simp at h

/-- The slab check with the stored line defect `D/2^64`: `D = 0`, or PDEAtlas's walk of the lower
bound of `D_κ(t₀)` returns `D`. -/
def shearResidualOk (τ c κ E : ℚ) (tab : List (ℚ × ℚ × ℚ)) (D : ℤ) (t₀ t₁ U M : ℚ) : Bool :=
  (D == 0 || shearDefectWalk t₀ shearDefectNext 1000 (1 / 9) κ (shearLineWeightLow (1 / 9)) 0 ==
    some D) && shearResidualCheck τ c E (D / 2 ^ 64) tab t₀ t₁ U M

/-- **Soundness of the slab check with the stored defect.** -/
theorem shearResidualOk_spec {τ c κ E t₀ t₁ U M : ℚ} {tab : List (ℚ × ℚ × ℚ)} {D : ℤ}
    {W : ℝ → ℝ≥0∞} (hWa : ∀ a b : ℝ, a ≤ b → W b ≤ W a) (hτ : 0 ≤ τ) (hc : 0 ≤ c) (hκ : κ ≤ 9)
    (htab : IsShearLowerTable tab)
    (h : shearResidualOk τ c κ E tab D t₀ t₁ U M = true)
    (hU : shearUpperEnvelope t₁ ≤ ENNReal.ofReal U) (hWM : W t₀ ≤ ENNReal.ofReal M)
    {A : ℝ} (hA : A ∈ Ioc (t₀ : ℝ) t₁) :
    shearResidualEnvelope τ κ E W A ≤ ENNReal.ofReal (c * Real.sqrt 2 * Real.pi) := by
  simp only [shearResidualOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨hD, hok⟩ := h
  refine shearResidualCheck_spec hWa hτ hc hκ htab ?_ hok hU hWM hA
  rcases hD with rfl | hw
  · simp
  · have ht₀ : (0 : ℚ) < t₀ := by
      unfold shearResidualCheck at hok
      split at hok
      · simp only [decide_eq_true_eq] at hok
        exact hok.1
      · simp at hok
    have := ofReal_shearDefectLow_le (c := κ) ht₀
    simp only [shearDefectLow, hw] at this
    exact_mod_cast this

/-- The check of the first slab of a chain `(t₀, U₀, M₀, D), (t₁, U₁, M₁, _), …`: `0 ≤ t₀`,
`0 ≤ U₀`, `0 ≤ M₁` and PDEAtlas's walk of the one slab `(t₀, t₁]` with the slab costs
`shearSlabCost ρ` and the slab check `shearResidualOk` with the stored defect `D` passes, from
`U₀`, `M₀` to `U₁`, `M₁`. A chain of fewer than two rows passes. -/
def shearResidualStepOk (ρ τ₀ c κ E : ℚ) (tab : List (ℚ × ℚ × ℚ)) :
    List (ℚ × ℚ × ℚ × ℤ) → Bool
  | (t₀, U₀, M₀, D) :: (t₁, U₁, M₁, _) :: _ =>
    decide (0 ≤ t₀ ∧ 0 ≤ U₀ ∧ 0 ≤ M₁) &&
      shearHolderWalk (shearSlabCost ρ) shearSlabMass (fun _ ↦ t₁)
        (shearResidualOk τ₀ c κ E tab D) U₁ M₁ 2 t₀ t₁ U₀ M₀
  | _ => true

/-- **Soundness of a chain of slabs.** If `0 ≤ τ₀`, `0 ≤ c`, `κ ≤ 9`, the table bounds the lower
cost, the suffixes `rows.drop k` of the chain `s :: rows` with the last row `e` pass
`shearResidualStepOk`, `U(t_s) ≤ U_s` and `W(t_e) ≤ M_e`, then `U(t_e) ≤ U_e`, `W(t_s) ≤ M_s` and
the envelope is at most `c √2 π` on `(t_s, t_e]`. -/
theorem shearResidualEnvelope_le_of_chain {ρ τ₀ c κ E : ℚ} {tab : List (ℚ × ℚ × ℚ)}
    {W : ℝ → ℝ≥0∞} (hWa : ∀ a b : ℝ, a ≤ b → W b ≤ W a)
    (hWs : ∀ a b : ℝ, a ≤ b →
      W a ≤ (∫⁻ t in Ioc a b, ∫⁻ p in Ioi (0 : ℝ), ‖shearDifference p t‖ₑ) + W b)
    (hτ₀ : 0 ≤ τ₀) (hc : 0 ≤ c) (hκ : κ ≤ 9)
    (htab : IsShearLowerTable tab)
    {s e : ℚ × ℚ × ℚ × ℤ} {rows : List (ℚ × ℚ × ℚ × ℤ)}
    (h : ∀ k < rows.length, shearResidualStepOk ρ τ₀ c κ E tab ((s :: rows).drop k) = true)
    (hl : (s :: rows).getLast? = some e)
    (hU : shearUpperEnvelope s.1 ≤ ENNReal.ofReal s.2.1)
    (hW : W e.1 ≤ ENNReal.ofReal e.2.2.1) :
    shearUpperEnvelope e.1 ≤ ENNReal.ofReal e.2.1 ∧ W s.1 ≤ ENNReal.ofReal s.2.2.1 ∧
      ∀ A ∈ Ioc (s.1 : ℝ) e.1, shearResidualEnvelope τ₀ κ E W A ≤
        ENNReal.ofReal (c * Real.sqrt 2 * Real.pi) := by
  -- the arguments by position: `refine bounds_of_chain (t := …)` times out in `isDefEq`
  have H := @bounds_of_chain (ℚ × ℚ × ℚ × ℤ) (fun r ↦ r.1) (fun r ↦ r.2.1) (fun r ↦ r.2.2.1)
    (shearResidualStepOk ρ τ₀ c κ E tab) shearUpperEnvelope W
    (fun A ↦ shearResidualEnvelope τ₀ κ E W A ≤ ENNReal.ofReal (c * Real.sqrt 2 * Real.pi))
  refine H ?_ h hl hU hW
  intro r₀ r₁ rest h0
  obtain ⟨t₀, U₀, M₀, D⟩ := r₀
  obtain ⟨t₁, U₁, M₁, r'⟩ := r₁
  simp only [shearResidualStepOk, Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨ht, hU0, hM0⟩, hseg⟩ := h0
  obtain ⟨-, hUp, hWd, hE⟩ := shearHolderWalk_spec
    (cost := shearSlabCost ρ) (mass := shearSlabMass)
    (next := fun _ ↦ t₁) (ok := shearResidualOk τ₀ c κ E tab D)
    (P := fun A ↦ shearResidualEnvelope τ₀ κ E W A ≤
      ENNReal.ofReal (c * Real.sqrt 2 * Real.pi)) hWa hWs
    (fun _ _ _ h ↦ lintegral_le_shearSlabCost h)
    (fun _ _ _ h ↦ lintegral_le_shearSlabMass h)
    (fun _ _ _ _ _ _ hok hU hW _ hA ↦ shearResidualOk_spec hWa hτ₀ hc hκ htab hok hU hW hA)
    hM0 2 ht hU0 hseg
  exact ⟨hUp, hWd, hE⟩

end IncompressibleFlow.SharpHolder
