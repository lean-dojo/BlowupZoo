/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.OperatorNodes

/-!
# Velocity-type tables of cosines in `β`

`intermediateTable c` has the components `∑_{m ≤ K} ∑_{l < L} c k m l · cos (2mβ) · Θ_{k,l}(θ)`
with the angular modes `Θ_{0,l} = cos (2lθ)`, `Θ_{1,l} = sin (2lθ)` and `Θ_{2,l} = sin ((2l+1)θ)`
(`eval_intermediateTable`). Read at any larger degrees it has the parities of the velocity tables
of the operator (`velocityParity_intermediateTable`), so `tableField s` of it is a square
integrable field and the operator energy less it is a node sum.

The integral of `∑ₖ (table)² sin θ` over `[a, b] × [0, π/2]` is the quadratic form of the
coefficients with the products of the `β` moments `∫_a^b cos (2mβ) cos (2m'β)` and the `θ`
moments `∫_0^{π/2} Θ_{k,l} Θ_{k,l'} sin θ` (`integral_integral_sum_sq_intermediateTable`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset

/-- The angular mode kind of the component `k`: cosines for the radial component, sines for the
polar and swirl components. -/
def thetaKind (k : Fin 3) : Fin 2 := if k = 0 then 0 else 1

/-- The angular frequency of the mode `l` of the component `k`: `2l + 1` for the swirl, `2l`
otherwise. -/
def thetaFreq (k : Fin 3) (l : ℕ) : ℕ := if k = 2 then 2 * l + 1 else 2 * l

/-- The first `L` angular mode indices have frequencies below `2L + 1` in every component. -/
theorem thetaFreq_lt (k : Fin 3) {L l : ℕ} (hl : l < L) : thetaFreq k l < 2 * L + 1 := by
  unfold thetaFreq
  split_ifs <;> omega

/-- The angular mode `Θ_{k,l}(θ)`. -/
def thetaMode (k : Fin 3) (l : ℕ) (θ : ℝ) : ℝ := trigMode (thetaKind k) (thetaFreq k l * θ)

/-- Every intermediate angular mode is continuous. -/
theorem continuous_thetaMode (k : Fin 3) (l : ℕ) : Continuous (thetaMode k l) :=
  (continuous_trigMode _).comp (continuous_const.mul continuous_id)

/-- `Θ_{k,l}(-θ) = ±Θ_{k,l}(θ)`: even for the radial component, odd otherwise. -/
theorem thetaMode_neg (k : Fin 3) (l : ℕ) (x : ℝ) :
    thetaMode k l (-x) = (if k = 0 then 1 else -1) * thetaMode k l x := by
  unfold thetaMode
  rw [trigMode_mul_neg]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  all_goals simp [thetaKind]

/-- `Θ_{k,l}(π - θ) = ±Θ_{k,l}(θ)`: odd for the polar component, even otherwise. -/
theorem thetaMode_pi_sub (k : Fin 3) (l : ℕ) (x : ℝ) :
    thetaMode k l (Real.pi - x) = (if k = 1 then -1 else 1) * thetaMode k l x := by
  unfold thetaMode
  rw [trigMode_mul_pi_sub]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · simp [thetaKind, thetaFreq, pow_mul]
  · simp [thetaKind, thetaFreq, pow_add, pow_mul]
  · simp [thetaKind, thetaFreq, show 1 + (2 * l + 1) = 2 * (l + 1) by ring, pow_mul]

variable {K L : ℕ}

/-- The table with the coefficients `c k m l` on `cos (2mβ) Θ_{k,l}(θ)`. -/
def intermediateTable (c : Fin 3 → Fin (K + 1) → Fin L → ℝ) (k : Fin 3) :
    TrigPoly2 (2 * K) (2 * L) ℝ :=
  ∑ m : Fin (K + 1), ∑ l : Fin L, monomial 0 (thetaKind k) ⟨2 * m, by omega⟩
    ⟨thetaFreq k l, thetaFreq_lt k l.isLt⟩ (c k m l)

/-- An intermediate table evaluates to the double sum of its coefficients times even β cosine modes
and the component-specific θ modes. -/
theorem eval_intermediateTable (c : Fin 3 → Fin (K + 1) → Fin L → ℝ) (k : Fin 3) (β θ : ℝ) :
    (intermediateTable c k).eval β θ =
      ∑ m : Fin (K + 1), ∑ l : Fin L, c k m l * Real.cos (2 * m * β) * thetaMode k l θ := by
  simp only [intermediateTable, eval_sum, eval_monomial, trigMode_zero, thetaMode,
    Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  push_cast
  ring_nf

/-- Read at larger degrees, the table has the parities of the velocity tables. -/
theorem velocityParity_intermediateTable (c : Fin 3 → Fin (K + 1) → Fin L → ℝ) {Dβ Dθ : ℕ}
    (h₁ : 2 * K ≤ Dβ) (h₂ : 2 * L ≤ Dθ) :
    VelocityParity fun k ↦ ((intermediateTable c k).resize : TrigPoly2 Dβ Dθ ℝ) := by
  have hβ : ∀ (k : Fin 3) (a : ℝ), (a = 0 ∨ a = Real.pi / 2) →
      ((intermediateTable c k).resize : TrigPoly2 Dβ Dθ ℝ).ParityAtβ a true := by
    intro k a ha θ x
    rw [eval_resize h₁ h₂, eval_resize h₁ h₂, eval_intermediateTable, eval_intermediateTable]
    simp only [Bool.cond_true, one_mul]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    congr 2
    rcases ha with rfl | rfl
    · rw [show 2 * (m : ℝ) * (2 * 0 - x) = -(2 * m * x) by ring, Real.cos_neg]
    · rw [show 2 * (m : ℝ) * (2 * (Real.pi / 2) - x) = (m : ℕ) * (2 * Real.pi) - 2 * m * x by
        ring, Real.cos_nat_mul_two_pi_sub]
  have hθ : ∀ (k : Fin 3) (a : ℝ) (e : Bool),
      (∀ (l : ℕ) x, thetaMode k l (2 * a - x) = cond e 1 (-1) * thetaMode k l x) →
      ((intermediateTable c k).resize : TrigPoly2 Dβ Dθ ℝ).ParityAtθ a e := by
    intro k a e h β x
    rw [eval_resize h₁ h₂, eval_resize h₁ h₂, eval_intermediateTable, eval_intermediateTable,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [h]
    ring
  have h0 : ∀ (k : Fin 3) l x, thetaMode k l (2 * 0 - x) =
      (if k = 0 then 1 else -1) * thetaMode k l x := fun k l x ↦ by
    rw [show 2 * (0 : ℝ) - x = -x by ring, thetaMode_neg]
  have hπ : ∀ (k : Fin 3) l x, thetaMode k l (2 * (Real.pi / 2) - x) =
      (if k = 1 then -1 else 1) * thetaMode k l x := fun k l x ↦ by
    rw [show 2 * (Real.pi / 2) - x = Real.pi - x by ring, thetaMode_pi_sub]
  refine ⟨fun k ↦ hβ k 0 (Or.inl rfl), fun k ↦ hβ k _ (Or.inr rfl), ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact hθ 0 0 true fun l x ↦ by rw [h0]; simp
  · exact hθ 1 0 false fun l x ↦ by rw [h0]; simp
  · exact hθ 2 0 false fun l x ↦ by rw [h0]; simp
  · exact hθ 0 _ true fun l x ↦ by rw [hπ]; simp
  · exact hθ 1 _ false fun l x ↦ by rw [hπ]; simp
  · exact hθ 2 _ true fun l x ↦ by rw [hπ]; simp

/-- An iterated interval integral of a finite sum of separated products is the sum of the
products of the one-dimensional integrals. -/
theorem integral_integral_sum_mul {ι : Type*} (s : Finset ι) (u v : ι → ℝ → ℝ)
    (hu : ∀ i, Continuous (u i)) (hv : ∀ i, Continuous (v i)) (a b a' b' : ℝ) :
    ∫ β in a..b, ∫ θ in a'..b', ∑ i ∈ s, u i β * v i θ =
      ∑ i ∈ s, (∫ β in a..b, u i β) * ∫ θ in a'..b', v i θ := by
  have h1 : ∀ β, ∫ θ in a'..b', ∑ i ∈ s, u i β * v i θ =
      ∑ i ∈ s, u i β * ∫ θ in a'..b', v i θ := fun β ↦ by
    rw [intervalIntegral.integral_finsetSum (f := fun i θ ↦ u i β * v i θ) fun i _ ↦
      ((continuous_const.mul (hv i)).intervalIntegrable _ _)]
    exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
  simp only [h1]
  rw [intervalIntegral.integral_finsetSum
    (f := fun i β ↦ u i β * ∫ θ in a'..b', v i θ) fun i _ ↦
    (((hu i).mul continuous_const).intervalIntegrable _ _)]
  exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_mul_const _ _

/-- **The quadratic form of the coefficients.** The integral of `∑ₖ (table)² sin θ` over
`[a, b] × [0, π/2]` with the `β` moments `∫_a^b cos (2mβ) cos (2m'β)` and the `θ` moments
`∫_0^{π/2} Θ_{k,l} Θ_{k,l'} sin θ`. -/
theorem integral_integral_sum_sq_intermediateTable (c : Fin 3 → Fin (K + 1) → Fin L → ℝ)
    (a b : ℝ) :
    ∫ β in a..b, ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (∑ k, (intermediateTable c k).eval β θ ^ 2) * Real.sin θ =
      ∑ k, ∑ m, ∑ l, ∑ m', ∑ l', c k m l * c k m' l' *
        ((∫ β in a..b, Real.cos (2 * m * β) * Real.cos (2 * m' * β)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), thetaMode k l θ * thetaMode k l' θ * Real.sin θ) := by
  set ι := Fin 3 × Fin (K + 1) × Fin L × Fin (K + 1) × Fin L
  set u : ι → ℝ → ℝ := fun i β ↦
    c i.1 i.2.1 i.2.2.1 * c i.1 i.2.2.2.1 i.2.2.2.2 *
      (Real.cos (2 * i.2.1 * β) * Real.cos (2 * i.2.2.2.1 * β))
  set v : ι → ℝ → ℝ := fun i θ ↦
    thetaMode i.1 i.2.2.1 θ * thetaMode i.1 i.2.2.2.2 θ * Real.sin θ
  have hpt : ∀ β θ, (∑ k, (intermediateTable c k).eval β θ ^ 2) * Real.sin θ =
      ∑ i : ι, u i β * v i θ := by
    intro β θ
    simp only [ι, u, v, Fintype.sum_prod_type, eval_intermediateTable, sq, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m' _ ↦
        Finset.sum_congr rfl fun l' _ ↦ ?_
    ring
  simp only [hpt]
  have hv : ∀ i, Continuous (v i) := fun i ↦
    ((continuous_thetaMode i.1 i.2.2.1).mul (continuous_thetaMode i.1 i.2.2.2.2)).mul
      Real.continuous_sin
  rw [integral_integral_sum_mul _ u v (fun i ↦ by fun_prop) hv]
  simp only [ι, u, v, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m' _ ↦
      Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  ring

end NavierStokes.Nonuniqueness.FiniteRank
