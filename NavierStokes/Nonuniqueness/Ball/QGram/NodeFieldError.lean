/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.NodeIntegral
public import NavierStokes.Nonuniqueness.Ball.QGram.GramIntegrand

/-!
# The pairing at a node against the exact entries and fields

At a node the pairing of two field rows is `∫₀^π ∑_i u_a(i) u_b(i) sin θ dθ`, where
`u(i) = ∑_I P_iI ψ_I` is row `i` of the doubled entry rows `P` applied to the frame components `ψ_I`
of the field (`nodeRow`, `nodePairing_eq_integral`).

Let the doubled entry rows be within `εQ` of twice the exact entries `E`, and let the field
rows be within `εψ` of `cψ` times the exact fields `f`. If `α` bounds `∑_I |ψ_I|` and `γ`
bounds `|P|`, then `2 |E| ≤ γ + εQ`, and row `i` of the field is within
`s = εQ α + 3 (γ + εQ) εψ` of `v(i) = 2 cψ ∑_I E_iI f_I` (`abs_sum_mul_sub_sum_le`). Writing
`u_a u_b - v_a v_b = (u_a - v_a) u_b + v_a (u_b - v_b)` with `|v_a| ≤ |u_a| + s_a`, and
bounding `∫₀^π (∑_i |u(i)|) sin θ dθ` by `√6` times the square root of the pairing of the field
with itself (the Cauchy-Schwarz inequality against the constant `1`, with `∫₀^π sin θ dθ = 2`
and `(∑_i |x_i|)² ≤ 3 ∑_i x_i²`, `integral_sum_abs_mul_sin_le`), the pairing is within
`√6 (s_a √N_b + s_b √N_a) + 6 s_a s_b` of
`4 cψ² ∫₀^π ∑_i (∑_j E_ij f_a,j) (∑_k E_ik f_b,k) sin θ dθ`, where `N_a`, `N_b` are the
pairings of the two fields with themselves (`abs_nodePairing_sub_le`).

The discrete Cauchy-Schwarz inequality `∑_k c_k √x_k ≤ (∑_k c_k)^(1/2) (∑_k c_k x_k)^(1/2)`
for nonnegative `c` and `x` is `sum_mul_sqrt_le`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Real Finset

/-! ### Discrete inequalities -/

/-- The Cauchy-Schwarz inequality `∑_k c_k √x_k ≤ (∑_k c_k)^(1/2) (∑_k c_k x_k)^(1/2)` for
nonnegative weights `c` and values `x`. -/
theorem sum_mul_sqrt_le {ι : Type*} (S : Finset ι) (c x : ι → ℝ) (hc : ∀ k ∈ S, 0 ≤ c k)
    (hx : ∀ k ∈ S, 0 ≤ x k) :
    ∑ k ∈ S, c k * √(x k) ≤ √(∑ k ∈ S, c k) * √(∑ k ∈ S, c k * x k) := by
  have h : ∑ k ∈ S, √(c k) * √(c k * x k) ≤
      √(∑ k ∈ S, √(c k) ^ 2) * √(∑ k ∈ S, √(c k * x k) ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt S _ _
  have e1 : ∑ k ∈ S, √(c k) * √(c k * x k) = ∑ k ∈ S, c k * √(x k) := by
    refine sum_congr rfl fun k hk ↦ ?_
    rw [Real.sqrt_mul (hc k hk), ← mul_assoc, Real.mul_self_sqrt (hc k hk)]
  have e2 : ∑ k ∈ S, √(c k) ^ 2 = ∑ k ∈ S, c k :=
    sum_congr rfl fun k hk ↦ Real.sq_sqrt (hc k hk)
  have e3 : ∑ k ∈ S, √(c k * x k) ^ 2 = ∑ k ∈ S, c k * x k :=
    sum_congr rfl fun k hk ↦ Real.sq_sqrt (mul_nonneg (hc k hk) (hx k hk))
  rwa [e1, e2, e3] at h

/-- `(|x₀| + |x₁| + |x₂|)² ≤ 3 (x₀² + x₁² + x₂²)`. -/
theorem sq_sum_abs_le_three_mul (x : Fin 3 → ℝ) : (∑ i, |x i|) ^ 2 ≤ 3 * ∑ i, x i * x i := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, ← abs_mul_abs_self (x 0),
    ← abs_mul_abs_self (x 1), ← abs_mul_abs_self (x 2)]
  nlinarith [sq_nonneg (|x 0| - |x 1|), sq_nonneg (|x 1| - |x 2|), sq_nonneg (|x 0| - |x 2|)]

/-- A product of two approximated numbers, with the error bounded by the approximations. -/
theorem abs_mul_sub_mul_le_abs {a b c d sa sb : ℝ} (ha : |a - c| ≤ sa) (hb : |b - d| ≤ sb) :
    |a * b - c * d| ≤ sa * |b| + sb * |a| + sa * sb := by
  have hsa : 0 ≤ sa := (abs_nonneg _).trans ha
  have hc : |c| ≤ |a| + sa := by
    have h1 := abs_sub_abs_le_abs_sub c a
    rw [abs_sub_comm] at h1
    linarith
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  calc |(a - c) * b + c * (b - d)| ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ = |a - c| * |b| + |c| * |b - d| := by rw [abs_mul, abs_mul]
    _ ≤ sa * |b| + (|a| + sa) * sb :=
        add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
          (mul_le_mul hc hb (abs_nonneg _) (by linarith [abs_nonneg a]))
    _ = sa * |b| + sb * |a| + sa * sb := by ring

/-- **The rows against the exact rows.** If `|P_I - 2 E_I| ≤ εQ`, `|X_I - cψ f_I| ≤ εψ`,
`∑_I |X_I| ≤ α` and `|P_I| ≤ γ`, then `∑_I P_I X_I` is within `εQ α + 3 (γ + εQ) εψ` of
`∑_I 2 E_I cψ f_I`. -/
theorem abs_sum_mul_sub_sum_le {P E X f : Fin 3 → ℝ} {cψ εQ εψ α γ : ℝ}
    (hE : ∀ I, |P I - 2 * E I| ≤ εQ) (hf : ∀ I, |X I - cψ * f I| ≤ εψ)
    (hα : ∑ I, |X I| ≤ α) (hγ : ∀ I, |P I| ≤ γ) :
    |∑ I, P I * X I - ∑ I, 2 * E I * (cψ * f I)| ≤ εQ * α + 3 * (γ + εQ) * εψ := by
  have hεQ : 0 ≤ εQ := (abs_nonneg _).trans (hE 0)
  have hterm : ∀ I, |P I * X I - 2 * E I * (cψ * f I)| ≤ εQ * |X I| + (γ + εQ) * εψ := by
    intro I
    have h2E : |2 * E I| ≤ γ + εQ := by
      have h1 := abs_sub_abs_le_abs_sub (2 * E I) (P I)
      rw [abs_sub_comm] at h1
      linarith [hγ I, hE I]
    rw [show P I * X I - 2 * E I * (cψ * f I) =
      (P I - 2 * E I) * X I + 2 * E I * (X I - cψ * f I) by ring]
    calc |(P I - 2 * E I) * X I + 2 * E I * (X I - cψ * f I)| ≤
          |(P I - 2 * E I) * X I| + |2 * E I * (X I - cψ * f I)| := abs_add_le _ _
      _ = |P I - 2 * E I| * |X I| + |2 * E I| * |X I - cψ * f I| := by rw [abs_mul, abs_mul]
      _ ≤ εQ * |X I| + (γ + εQ) * εψ :=
          add_le_add (mul_le_mul_of_nonneg_right (hE I) (abs_nonneg _))
            (mul_le_mul h2E (hf I) (abs_nonneg _) (by linarith [abs_nonneg (P I), hγ I]))
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun I _ ↦ hterm I).trans ?_)
  have h := mul_le_mul_of_nonneg_left hα hεQ
  simp only [Fin.sum_univ_three] at h ⊢
  linarith

/-! ### Integrals against `sin θ` -/

/-- `∫₀^π (∑_i |u_i|) sin θ dθ ≤ √6 (∫₀^π ∑_i u_i² sin θ dθ)^(1/2)`: the Cauchy-Schwarz
inequality against the constant `1`, with `∫₀^π sin θ dθ = 2` and
`(∑_i |u_i|)² ≤ 3 ∑_i u_i²`. -/
theorem integral_sum_abs_mul_sin_le {u : Fin 3 → ℝ → ℝ} (hu : ∀ i, Continuous (u i)) :
    ∫ θ in (0 : ℝ)..π, (∑ i, |u i θ|) * sin θ ≤
      √6 * √(∫ θ in (0 : ℝ)..π, (∑ i, u i θ * u i θ) * sin θ) := by
  have hg : Continuous fun θ ↦ ∑ i, |u i θ| := continuous_finsetSum _ fun i _ ↦ (hu i).abs
  have hcs : |∫ θ in (0 : ℝ)..π, 1 * (∑ i, |u i θ|) * sin θ| ≤
      √(∫ θ in (0 : ℝ)..π, 1 ^ 2 * sin θ) *
        √(∫ θ in (0 : ℝ)..π, (∑ i, |u i θ|) ^ 2 * sin θ) :=
    abs_integral_mul_mul_sin_le (f := fun _ ↦ 1) (g := fun θ ↦ ∑ i, |u i θ|)
      continuous_const hg
  have h1 : ∫ θ in (0 : ℝ)..π, (1 : ℝ) ^ 2 * sin θ = 2 := by
    simp only [one_pow, one_mul, integral_sin, cos_zero, cos_pi]
    norm_num
  have h2 : ∫ θ in (0 : ℝ)..π, (∑ i, |u i θ|) ^ 2 * sin θ ≤
      3 * ∫ θ in (0 : ℝ)..π, (∑ i, u i θ * u i θ) * sin θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on pi_pos.le
      (((hg.pow 2).mul continuous_sin).intervalIntegrable _ _)
      ((((continuous_finsetSum _ fun i _ ↦ (hu i).mul (hu i)).mul continuous_sin).const_mul
        3).intervalIntegrable _ _) fun θ hθ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sq_sum_abs_le_three_mul fun i ↦ u i θ)
      (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have h3 : ∫ θ in (0 : ℝ)..π, (∑ i, |u i θ|) * sin θ ≤
      |∫ θ in (0 : ℝ)..π, 1 * (∑ i, |u i θ|) * sin θ| := by
    simp only [one_mul]
    exact le_abs_self _
  have h6 : √6 = √2 * √3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc ∫ θ in (0 : ℝ)..π, (∑ i, |u i θ|) * sin θ
      ≤ √(∫ θ in (0 : ℝ)..π, 1 ^ 2 * sin θ) *
          √(∫ θ in (0 : ℝ)..π, (∑ i, |u i θ|) ^ 2 * sin θ) := h3.trans hcs
    _ ≤ √2 * √(3 * ∫ θ in (0 : ℝ)..π, (∑ i, u i θ * u i θ) * sin θ) := by
        rw [h1]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
    _ = √6 * √(∫ θ in (0 : ℝ)..π, (∑ i, u i θ * u i θ) * sin θ) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), h6, mul_assoc]

/-- **Pairings of approximated rows.** If the continuous rows `u_a`, `u_b` are within `s_a`,
`s_b` of the continuous rows `v_a`, `v_b`, then `∫₀^π ∑_i u_a(i) u_b(i) sin θ dθ` is within
`√6 (s_a √N_b + s_b √N_a) + 6 s_a s_b` of `∫₀^π ∑_i v_a(i) v_b(i) sin θ dθ`, with
`N = ∫₀^π ∑_i u(i)² sin θ dθ`. -/
theorem abs_integral_sum_mul_sub_le {ua ub va vb : Fin 3 → ℝ → ℝ} {sa sb : ℝ}
    (hua : ∀ i, Continuous (ua i)) (hub : ∀ i, Continuous (ub i))
    (hva : ∀ i, Continuous (va i)) (hvb : ∀ i, Continuous (vb i))
    (ha : ∀ i θ, |ua i θ - va i θ| ≤ sa) (hb : ∀ i θ, |ub i θ - vb i θ| ≤ sb) :
    |(∫ θ in (0 : ℝ)..π, (∑ i, ua i θ * ub i θ) * sin θ) -
        ∫ θ in (0 : ℝ)..π, (∑ i, va i θ * vb i θ) * sin θ| ≤
      √6 * (sa * √(∫ θ in (0 : ℝ)..π, (∑ i, ub i θ * ub i θ) * sin θ) +
        sb * √(∫ θ in (0 : ℝ)..π, (∑ i, ua i θ * ua i θ) * sin θ)) + 6 * sa * sb := by
  have hsa : 0 ≤ sa := (abs_nonneg _).trans (ha 0 0)
  have hsb : 0 ≤ sb := (abs_nonneg _).trans (hb 0 0)
  have cA : Continuous fun θ ↦ (∑ i, |ua i θ|) * sin θ :=
    (continuous_finsetSum _ fun i _ ↦ (hua i).abs).mul continuous_sin
  have cB : Continuous fun θ ↦ (∑ i, |ub i θ|) * sin θ :=
    (continuous_finsetSum _ fun i _ ↦ (hub i).abs).mul continuous_sin
  have c1 : Continuous fun θ ↦ (∑ i, ua i θ * ub i θ) * sin θ :=
    (continuous_finsetSum _ fun i _ ↦ (hua i).mul (hub i)).mul continuous_sin
  have c2 : Continuous fun θ ↦ (∑ i, va i θ * vb i θ) * sin θ :=
    (continuous_finsetSum _ fun i _ ↦ (hva i).mul (hvb i)).mul continuous_sin
  have hpt : ∀ θ ∈ Set.Icc 0 π,
      |(∑ i, ua i θ * ub i θ) * sin θ - (∑ i, va i θ * vb i θ) * sin θ| ≤
        sa * ((∑ i, |ub i θ|) * sin θ) + sb * ((∑ i, |ua i θ|) * sin θ) +
          3 * sa * sb * sin θ := by
    intro θ hθ
    have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have key : |∑ i, (ua i θ * ub i θ - va i θ * vb i θ)| ≤
        sa * ∑ i, |ub i θ| + sb * ∑ i, |ua i θ| + 3 * sa * sb := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦
        abs_mul_sub_mul_le_abs (ha i θ) (hb i θ)).trans (le_of_eq ?_))
      simp only [Fin.sum_univ_three]
      ring
    rw [← sub_mul, abs_mul, abs_of_nonneg hs, ← sum_sub_distrib]
    calc |∑ i, (ua i θ * ub i θ - va i θ * vb i θ)| * sin θ ≤
          (sa * ∑ i, |ub i θ| + sb * ∑ i, |ua i θ| + 3 * sa * sb) * sin θ :=
        mul_le_mul_of_nonneg_right key hs
      _ = _ := by ring
  have cB' : Continuous fun θ ↦ sa * ((∑ i, |ub i θ|) * sin θ) := cB.const_mul sa
  have cA' : Continuous fun θ ↦ sb * ((∑ i, |ua i θ|) * sin θ) := cA.const_mul sb
  have cL : Continuous fun θ ↦ sa * ((∑ i, |ub i θ|) * sin θ) +
      sb * ((∑ i, |ua i θ|) * sin θ) := cB'.add cA'
  have cS : Continuous fun θ ↦ 3 * sa * sb * sin θ := continuous_sin.const_mul _
  have cR : Continuous fun θ ↦ sa * ((∑ i, |ub i θ|) * sin θ) +
      sb * ((∑ i, |ua i θ|) * sin θ) + 3 * sa * sb * sin θ := cL.add cS
  have cD : Continuous fun θ ↦
      |(∑ i, ua i θ * ub i θ) * sin θ - (∑ i, va i θ * vb i θ) * sin θ| := (c1.sub c2).abs
  have hint : ∫ θ in (0 : ℝ)..π, (sa * ((∑ i, |ub i θ|) * sin θ) +
      sb * ((∑ i, |ua i θ|) * sin θ) + 3 * sa * sb * sin θ) =
        sa * (∫ θ in (0 : ℝ)..π, (∑ i, |ub i θ|) * sin θ) +
          sb * (∫ θ in (0 : ℝ)..π, (∑ i, |ua i θ|) * sin θ) + 6 * sa * sb := by
    rw [intervalIntegral.integral_add (cL.intervalIntegrable _ _) (cS.intervalIntegrable _ _),
      intervalIntegral.integral_add (cB'.intervalIntegrable _ _) (cA'.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
    ring
  have hA := integral_sum_abs_mul_sin_le hua
  have hB := integral_sum_abs_mul_sin_le hub
  rw [← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs pi_pos.le).trans
    ((intervalIntegral.integral_mono_on pi_pos.le (cD.intervalIntegrable _ _)
      (cR.intervalIntegrable _ _) hpt).trans ?_)
  rw [hint]
  calc sa * (∫ θ in (0 : ℝ)..π, (∑ i, |ub i θ|) * sin θ) +
        sb * (∫ θ in (0 : ℝ)..π, (∑ i, |ua i θ|) * sin θ) + 6 * sa * sb ≤
      sa * (√6 * √(∫ θ in (0 : ℝ)..π, (∑ i, ub i θ * ub i θ) * sin θ)) +
        sb * (√6 * √(∫ θ in (0 : ℝ)..π, (∑ i, ua i θ * ua i θ) * sin θ)) + 6 * sa * sb :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hB hsa)
        (mul_le_mul_of_nonneg_left hA hsb)) le_rfl
    _ = _ := by ring

/-! ### The node -/

/-- Row `i` of the doubled entry rows applied to the frame components of a field at a node:
`∑_I P_iI ψ_I`. -/
def nodeRow (Qc : Fin 6 → ℕ → ℤ) (p : Fin 3 → ℕ → ℤ) (i : Fin 3) (θ : ℝ) : ℝ :=
  ∑ I : Fin 3, entryTrig Qc (compensationSlot i I) θ * fieldTrig p I θ

/-- Every synthesized doubled compensation entry is continuous, independently of coefficient
symmetry or magnitude bounds. -/
theorem continuous_entryTrig (Qc : Fin 6 → ℕ → ℤ) (s : Fin 6) : Continuous (entryTrig Qc s) :=
  continuous_trigSum _ _ _

/-- Applying the synthesized compensation matrix to a synthesized field gives continuous angular
rows, supplying integrability of their pairings. -/
theorem continuous_nodeRow (Qc : Fin 6 → ℕ → ℤ) (p : Fin 3 → ℕ → ℤ) (i : Fin 3) :
    Continuous (nodeRow Qc p i) :=
  continuous_finsetSum _ fun I _ ↦ (continuous_entryTrig Qc _).mul (continuous_fieldTrig p I)

/-- **The pairing as an integral of rows.** -/
theorem nodePairing_eq_integral (Qc : Fin 6 → ℕ → ℤ) (pa pb : Fin 3 → ℕ → ℤ) :
    nodePairing Qc pa pb =
      ∫ θ in (0 : ℝ)..π, (∑ i, nodeRow Qc pa i θ * nodeRow Qc pb i θ) * sin θ := by
  have hc : ∀ I J : Fin 3, Continuous fun θ ↦ fieldTrig pa I θ *
      (∑ i : Fin 3, entryTrig Qc (compensationSlot i I) θ *
        entryTrig Qc (compensationSlot i J) θ) * fieldTrig pb J θ * sin θ := fun I J ↦
    (((continuous_fieldTrig pa I).mul (continuous_finsetSum _ fun i _ ↦
      (continuous_entryTrig Qc _).mul (continuous_entryTrig Qc _))).mul
        (continuous_fieldTrig pb J)).mul continuous_sin
  have hpt : ∀ θ, (∑ i, nodeRow Qc pa i θ * nodeRow Qc pb i θ) * sin θ =
      ∑ I : Fin 3, ∑ J : Fin 3, fieldTrig pa I θ *
        (∑ i : Fin 3, entryTrig Qc (compensationSlot i I) θ *
          entryTrig Qc (compensationSlot i J) θ) * fieldTrig pb J θ * sin θ := fun θ ↦ by
    simp only [nodeRow, Fin.sum_univ_three]
    ring
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ,
    intervalIntegral.integral_finsetSum fun I _ ↦
      (continuous_finsetSum _ fun J _ ↦ hc I J).intervalIntegrable _ _]
  unfold nodePairing
  refine sum_congr rfl fun I _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun J _ ↦ (hc I J).intervalIntegrable _ _]

/-- **The pairing against the exact entries and fields.** If the doubled entry rows are within
`εQ` of `2 E`, the field rows within `εψ` of `cψ f`, `α`, `β` bound `∑_I |ψ_I|` for the two
fields and `γ` bounds the entry rows, then the pairing is within
`√6 (s_a √N_b + s_b √N_a) + 6 s_a s_b` of `4 cψ² ∫₀^π ∑_i (∑_j E_ij f_a,j) (∑_k E_ik f_b,k)
sin θ dθ`, with `s_a = εQ α + 3 (γ + εQ) εψ`, `s_b = εQ β + 3 (γ + εQ) εψ` and `N` the pairings
of the fields with themselves. -/
theorem abs_nodePairing_sub_le {Qc : Fin 6 → ℕ → ℤ} {pa pb : Fin 3 → ℕ → ℤ}
    {E : Fin 6 → ℝ → ℝ} {fa fb : ℝ → Fin 3 → ℝ} {cψ εQ εψ α β γ : ℝ}
    (hEc : ∀ s, Continuous (E s)) (hfac : ∀ I, Continuous fun θ ↦ fa θ I)
    (hfbc : ∀ I, Continuous fun θ ↦ fb θ I)
    (hE : ∀ s θ, |entryTrig Qc s θ - 2 * E s θ| ≤ εQ)
    (hfa : ∀ I θ, |fieldTrig pa I θ - cψ * fa θ I| ≤ εψ)
    (hfb : ∀ I θ, |fieldTrig pb I θ - cψ * fb θ I| ≤ εψ)
    (hα : ∀ θ, ∑ I, |fieldTrig pa I θ| ≤ α) (hβ : ∀ θ, ∑ I, |fieldTrig pb I θ| ≤ β)
    (hγ : ∀ s θ, |entryTrig Qc s θ| ≤ γ) :
    |nodePairing Qc pa pb - 4 * cψ ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∑ i, (∑ j, E (compensationSlot i j) θ * fa θ j) *
          (∑ k, E (compensationSlot i k) θ * fb θ k)) * sin θ| ≤
      √6 * ((εQ * α + 3 * (γ + εQ) * εψ) * √(nodePairing Qc pb pb) +
        (εQ * β + 3 * (γ + εQ) * εψ) * √(nodePairing Qc pa pa)) +
      6 * (εQ * α + 3 * (γ + εQ) * εψ) * (εQ * β + 3 * (γ + εQ) * εψ) := by
  have hva : ∀ i, Continuous fun θ ↦ ∑ I, 2 * E (compensationSlot i I) θ * (cψ * fa θ I) :=
    fun i ↦ continuous_finsetSum _ fun I _ ↦
      ((hEc _).const_mul 2).mul ((hfac I).const_mul cψ)
  have hvb : ∀ i, Continuous fun θ ↦ ∑ I, 2 * E (compensationSlot i I) θ * (cψ * fb θ I) :=
    fun i ↦ continuous_finsetSum _ fun I _ ↦
      ((hEc _).const_mul 2).mul ((hfbc I).const_mul cψ)
  have hda : ∀ i θ, |nodeRow Qc pa i θ -
      ∑ I, 2 * E (compensationSlot i I) θ * (cψ * fa θ I)| ≤ εQ * α + 3 * (γ + εQ) * εψ :=
    fun i θ ↦ abs_sum_mul_sub_sum_le (fun I ↦ hE _ θ) (fun I ↦ hfa I θ) (hα θ)
      (fun I ↦ hγ _ θ)
  have hdb : ∀ i θ, |nodeRow Qc pb i θ -
      ∑ I, 2 * E (compensationSlot i I) θ * (cψ * fb θ I)| ≤ εQ * β + 3 * (γ + εQ) * εψ :=
    fun i θ ↦ abs_sum_mul_sub_sum_le (fun I ↦ hE _ θ) (fun I ↦ hfb I θ) (hβ θ)
      (fun I ↦ hγ _ θ)
  have htarget : 4 * cψ ^ 2 * ∫ θ in (0 : ℝ)..π,
      (∑ i, (∑ j, E (compensationSlot i j) θ * fa θ j) *
        (∑ k, E (compensationSlot i k) θ * fb θ k)) * sin θ =
      ∫ θ in (0 : ℝ)..π, (∑ i, (∑ I, 2 * E (compensationSlot i I) θ * (cψ * fa θ I)) *
        (∑ I, 2 * E (compensationSlot i I) θ * (cψ * fb θ I))) * sin θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [Fin.sum_univ_three]
    ring
  have h := abs_integral_sum_mul_sub_le (continuous_nodeRow Qc pa) (continuous_nodeRow Qc pb)
    hva hvb hda hdb
  rw [← nodePairing_eq_integral Qc pa pb, ← nodePairing_eq_integral Qc pb pb,
    ← nodePairing_eq_integral Qc pa pa] at h
  rw [htarget]
  exact h

end NavierStokes.Nonuniqueness.Ball
