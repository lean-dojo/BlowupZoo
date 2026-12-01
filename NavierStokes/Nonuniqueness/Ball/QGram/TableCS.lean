/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.TableFieldError

/-!
# Cauchy-Schwarz bounds for the pairings against `sin θ`

`sinForm u v = ∫₀^π ∑_i u_i v_i sin θ` for continuous `u, v : Fin 3 → ℝ → ℝ`. It is a positive
semidefinite form (`sinForm_self_nonneg`) with the Cauchy-Schwarz inequality `abs_sinForm_le`, and
`abs_sinForm_sub_le_of_abs_le` bounds `sinForm W_a W_b - sinForm X_a X_b` by the sizes
`√(sinForm W W)` of the first pair and pointwise bounds `ρ` of `W - X` on `[0, π]`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset intervalIntegral

/-- The pairing `∫₀^π ∑_i u_i v_i sin θ`. -/
noncomputable def sinForm (u v : Fin 3 → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, (∑ i, u i θ * v i θ) * sin θ

/-- The angular self-pairing against `sin θ` is nonnegative because the density and every squared
component are nonnegative on `[0,π]`. This statement does not require continuity. -/
theorem sinForm_self_nonneg (u : Fin 3 → ℝ → ℝ) : 0 ≤ sinForm u u :=
  integral_nonneg pi_pos.le fun _ hθ ↦ mul_nonneg
    (sum_nonneg fun _ _ ↦ mul_self_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)

/-- Continuous vector components give a continuous sine-weighted pairing integrand, so its interval
integral admits the usual linearity rules. -/
theorem continuous_sinForm_integrand {u v : Fin 3 → ℝ → ℝ} (hu : ∀ i, Continuous (u i))
    (hv : ∀ i, Continuous (v i)) : Continuous fun θ ↦ (∑ i, u i θ * v i θ) * sin θ :=
  (continuous_finsetSum _ fun i _ ↦ (hu i).mul (hv i)).mul continuous_sin

/-- The expansion of the form at `u + t v`. -/
theorem sinForm_add_smul {u v : Fin 3 → ℝ → ℝ} (hu : ∀ i, Continuous (u i))
    (hv : ∀ i, Continuous (v i)) (t : ℝ) :
    sinForm (fun i θ ↦ u i θ + t * v i θ) (fun i θ ↦ u i θ + t * v i θ) =
      sinForm u u + 2 * t * sinForm u v + t ^ 2 * sinForm v v := by
  have huu := (continuous_sinForm_integrand hu hu).intervalIntegrable (μ := MeasureTheory.volume)
    0 π
  have huv := (continuous_sinForm_integrand hu hv).intervalIntegrable (μ := MeasureTheory.volume)
    0 π
  have hvv := (continuous_sinForm_integrand hv hv).intervalIntegrable (μ := MeasureTheory.volume)
    0 π
  unfold sinForm
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add huu (huv.const_mul _),
    ← integral_add (huu.add (huv.const_mul _)) (hvv.const_mul _)]
  congr 1
  funext θ
  simp only [Fin.sum_univ_three]
  ring

/-- **Cauchy-Schwarz for `sinForm`.** -/
theorem sq_sinForm_le {u v : Fin 3 → ℝ → ℝ} (hu : ∀ i, Continuous (u i))
    (hv : ∀ i, Continuous (v i)) : sinForm u v ^ 2 ≤ sinForm u u * sinForm v v := by
  have h : ∀ t : ℝ, 0 ≤ sinForm v v * (t * t) + 2 * sinForm u v * t + sinForm u u := by
    intro t
    have := sinForm_self_nonneg fun i θ ↦ u i θ + t * v i θ
    rw [sinForm_add_smul hu hv t] at this
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith

/-- The sine-weighted pairing of continuous three-component fields satisfies Cauchy-Schwarz,
including fields with zero self-pairing. -/
theorem abs_sinForm_le {u v : Fin 3 → ℝ → ℝ} (hu : ∀ i, Continuous (u i))
    (hv : ∀ i, Continuous (v i)) : |sinForm u v| ≤ √(sinForm u u) * √(sinForm v v) := by
  rw [← Real.sqrt_mul (sinForm_self_nonneg u), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_sinForm_le hu hv)

/-- A pointwise bound `ρ` of the components on `[0, π]` bounds the form by `6 ρ ^ 2`. -/
theorem sinForm_self_le {d : Fin 3 → ℝ → ℝ} (hd : ∀ i, Continuous (d i)) {ρ : ℝ}
    (hρ : ∀ i, ∀ θ ∈ Set.Icc 0 π, |d i θ| ≤ ρ) : sinForm d d ≤ 6 * ρ ^ 2 := by
  have hc := continuous_sinForm_integrand hd hd
  have hpt : ∀ θ ∈ Set.Icc 0 π, (∑ i, d i θ * d i θ) * sin θ ≤ 3 * ρ ^ 2 * sin θ := by
    intro θ hθ
    refine mul_le_mul_of_nonneg_right ?_ (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    have hsq : ∀ i, d i θ * d i θ ≤ ρ ^ 2 := fun i ↦ by
      rw [← abs_mul_abs_self, sq]
      exact mul_self_le_mul_self (abs_nonneg _) (hρ i θ hθ)
    simp only [Fin.sum_univ_three]
    linarith [hsq 0, hsq 1, hsq 2]
  have hc' : Continuous fun θ ↦ 3 * ρ ^ 2 * sin θ := continuous_const.mul continuous_sin
  have hle := integral_mono_on pi_pos.le (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 π)
    (hc'.intervalIntegrable (μ := MeasureTheory.volume) 0 π) hpt
  rw [integral_const_mul, integral_sin, cos_zero, cos_pi] at hle
  unfold sinForm
  linarith

/-- **The form against approximations.** For `|W_a - X_a| ≤ ρa` and `|W_b - X_b| ≤ ρb`
componentwise on `[0, π]`, `sinForm W_a W_b` is within
`√6 (ρb √(sinForm W_a W_a) + ρa √(sinForm W_b W_b)) + 6 ρa ρb` of `sinForm X_a X_b`. -/
theorem abs_sinForm_sub_le_of_abs_le {Wa Wb Xa Xb : Fin 3 → ℝ → ℝ}
    (hWa : ∀ i, Continuous (Wa i)) (hWb : ∀ i, Continuous (Wb i))
    (hXa : ∀ i, Continuous (Xa i)) (hXb : ∀ i, Continuous (Xb i)) {ρa ρb : ℝ}
    (ha : ∀ i, ∀ θ ∈ Set.Icc 0 π, |Wa i θ - Xa i θ| ≤ ρa)
    (hb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |Wb i θ - Xb i θ| ≤ ρb) :
    |sinForm Wa Wb - sinForm Xa Xb| ≤
      √6 * (ρb * √(sinForm Wa Wa) + ρa * √(sinForm Wb Wb)) + 6 * ρa * ρb := by
  set Da : Fin 3 → ℝ → ℝ := fun i θ ↦ Wa i θ - Xa i θ
  set Db : Fin 3 → ℝ → ℝ := fun i θ ↦ Wb i θ - Xb i θ
  have hDa : ∀ i, Continuous (Da i) := fun i ↦ (hWa i).sub (hXa i)
  have hDb : ∀ i, Continuous (Db i) := fun i ↦ (hWb i).sub (hXb i)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have hρa : 0 ≤ ρa := (abs_nonneg _).trans (ha 0 0 h0)
  have hρb : 0 ≤ ρb := (abs_nonneg _).trans (hb 0 0 h0)
  have iWb := (continuous_sinForm_integrand hWa hWb).intervalIntegrable
    (μ := MeasureTheory.volume) 0 π
  have iWD := (continuous_sinForm_integrand hWa hDb).intervalIntegrable
    (μ := MeasureTheory.volume) 0 π
  have iDW := (continuous_sinForm_integrand hDa hWb).intervalIntegrable
    (μ := MeasureTheory.volume) 0 π
  have iDD := (continuous_sinForm_integrand hDa hDb).intervalIntegrable
    (μ := MeasureTheory.volume) 0 π
  have e : sinForm Wa Wb - sinForm Xa Xb = sinForm Wa Db + sinForm Da Wb - sinForm Da Db := by
    unfold sinForm
    rw [← integral_sub iWb, ← integral_add iWD iDW, ← integral_sub (iWD.add iDW) iDD]
    · congr 1
      funext θ
      simp only [Da, Db, Fin.sum_univ_three]
      ring
    · exact (continuous_sinForm_integrand hXa hXb).intervalIntegrable 0 π
  have sDa : √(sinForm Da Da) ≤ √6 * ρa := by
    rw [show √6 * ρa = √(6 * ρa ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hρa]]
    exact Real.sqrt_le_sqrt (sinForm_self_le hDa ha)
  have sDb : √(sinForm Db Db) ≤ √6 * ρb := by
    rw [show √6 * ρb = √(6 * ρb ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hρb]]
    exact Real.sqrt_le_sqrt (sinForm_self_le hDb hb)
  have c1 := abs_sinForm_le hWa hDb
  have c2 := abs_sinForm_le hDa hWb
  have c3 := abs_sinForm_le hDa hDb
  have sWa := Real.sqrt_nonneg (sinForm Wa Wa)
  have sWb := Real.sqrt_nonneg (sinForm Wb Wb)
  have s6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  have p1 : √(sinForm Wa Wa) * √(sinForm Db Db) ≤ √(sinForm Wa Wa) * (√6 * ρb) :=
    mul_le_mul_of_nonneg_left sDb sWa
  have p2 : √(sinForm Da Da) * √(sinForm Wb Wb) ≤ √6 * ρa * √(sinForm Wb Wb) :=
    mul_le_mul_of_nonneg_right sDa sWb
  have p3 : √(sinForm Da Da) * √(sinForm Db Db) ≤ √6 * ρa * (√6 * ρb) :=
    mul_le_mul sDa sDb (Real.sqrt_nonneg _) (by positivity)
  rw [e]
  calc _ ≤ |sinForm Wa Db| + |sinForm Da Wb| + |sinForm Da Db| := by
        refine (abs_sub (sinForm Wa Db + sinForm Da Wb) (sinForm Da Db)).trans ?_
        have := abs_add_le (sinForm Wa Db) (sinForm Da Wb)
        linarith
    _ ≤ _ := by
        have e6 : √6 * ρa * (√6 * ρb) = (√6 * √6) * ρa * ρb := by ring
        rw [s6] at e6
        nlinarith

end NavierStokes.Nonuniqueness.Ball
