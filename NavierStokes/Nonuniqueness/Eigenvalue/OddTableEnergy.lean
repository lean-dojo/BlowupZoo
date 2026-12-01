/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualPTable
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The energy of an odd-sine table field from its coefficients

The modes `sin ((2m+1)β)` are orthogonal on `[0, π/2]` with squared integral `π/4`, and so are,
for each component `k`, the angular modes `oddThetaMode k l` (`cos ((2l+1)θ)`, `sin ((2l+1)θ)`
and `sin ((2l+2)θ)`): products of two of them are half sums of cosines of even frequencies,
whose integrals over a quarter period vanish unless the frequency is zero
(`integral_trigMode_mul_trigMode`). A finite combination of orthogonal modes has the squared
integral `π/4 ∑ c²` (`integral_sum_mul_sq`), so the quadrant integral of the squared table
`oddPTable c k` is `(π/4)² ∑ c²` (`integral_integral_eval_oddPTable_sq`).

The compactified energy identity `lintegral_sq_compactifiedFrameField` bounds the energy of every
field whose weighted frame components are such tables by the quadrant integral without the weight
`sin θ ≤ 1`: `∫ ‖F‖² ≤ π³ s³ / 4 · ∑ c²` (`integral_norm_sq_le_of_frame`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open MeasureTheory Set Real Finset PDE.Analysis PDE.Analysis.TrigPoly2
  PDE.CoordinateSystems.Spherical NavierStokes.Nonuniqueness.FiniteRank
open scoped RealInnerProductSpace

set_option linter.missingDocs true

/-! ### Orthogonality on a quarter period -/

/-- The integral of `cos (n x)` over `[0, π/2]` for an even natural frequency `n`: `π/2` at
`n = 0` and `0` otherwise. -/
theorem integral_cos_nat_mul_of_even {n : ℕ} (hn : Even n) :
    ∫ x in (0 : ℝ)..(π / 2), cos (n * x) = if n = 0 then π / 2 else 0 := by
  obtain ⟨k, rfl⟩ := hn
  by_cases hk : k = 0
  · subst hk
    simp
  · have hc : ((k + k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show k + k ≠ 0 by omega)
    rw [ite_eq_right (by omega), intervalIntegral.integral_comp_mul_left (fun x ↦ cos x) hc,
      integral_cos, mul_zero, sin_zero, sub_zero,
      show ((k + k : ℕ) : ℝ) * (π / 2) = (k : ℕ) * π by push_cast; ring, sin_nat_mul_pi,
      smul_zero]

/-- **Orthogonality of the modes on a quarter period.** For positive natural frequencies `p`,
`q` of one parity, `∫₀^{π/2} m_i (p x) m_i (q x) dx` is `π/4` if `p = q` and `0` otherwise. -/
theorem integral_trigMode_mul_trigMode (i : Fin 2) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Even (p + q)) :
    ∫ x in (0 : ℝ)..(π / 2), trigMode i (p * x) * trigMode i (q * x) =
      if p = q then π / 4 else 0 := by
  have hii : i + i = 0 := by fin_cases i <;> rfl
  have hdiff : (trigDiffSign i i p q : ℝ) = 1 := by
    unfold trigDiffSign
    fin_cases i <;> simp
  have hsum : (trigSumSign i i : ℝ) = 1 ∨ (trigSumSign i i : ℝ) = -1 := by
    unfold trigSumSign
    split_ifs <;> simp
  have hdist : Even (Nat.dist p q) := by
    rcases le_total p q with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      exact (Nat.even_sub h).mpr (by rw [← Nat.even_add]; rwa [add_comm])
    · rw [Nat.dist_eq_sub_of_le_right h]
      exact (Nat.even_sub h).mpr (by rw [← Nat.even_add]; exact hpq)
  have hint : ∀ n : ℕ, IntervalIntegrable (fun x : ℝ ↦ cos (n * x)) volume 0 (π / 2) :=
    fun n ↦ (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  simp_rw [trigMode_mul_trigMode, hii, trigMode_zero, hdiff, one_mul]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((hint _).const_mul _) (hint _), intervalIntegral.integral_const_mul,
    integral_cos_nat_mul_of_even (by exact_mod_cast hpq), ite_eq_right (by omega),
    integral_cos_nat_mul_of_even hdist, mul_zero, zero_add]
  by_cases h : p = q
  · rw [ite_eq_left (by rw [h, Nat.dist_self]), ite_eq_left h]
    ring
  · rw [ite_eq_right (by unfold Nat.dist; omega), ite_eq_right h, zero_div]

/-- **A finite combination of orthogonal modes.** If continuous functions `e i`, `i ∈ s`, are
orthogonal on `[0, π/2]` with squared integral `π/4`, then
`∫₀^{π/2} (∑ c_i e_i)² = π/4 ∑ c_i²`. -/
theorem integral_sum_mul_sq {ι : Type*} [DecidableEq ι] (s : Finset ι) (e : ι → ℝ → ℝ)
    (he : ∀ i, Continuous (e i))
    (horth : ∀ i ∈ s, ∀ j ∈ s,
      ∫ x in (0 : ℝ)..(π / 2), e i x * e j x = if i = j then π / 4 else 0) (c : ι → ℝ) :
    ∫ x in (0 : ℝ)..(π / 2), (∑ i ∈ s, c i * e i x) ^ 2 = π / 4 * ∑ i ∈ s, c i ^ 2 := by
  have hpt : ∀ x, (∑ i ∈ s, c i * e i x) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, c i * c j * (e i x * e j x) := fun x ↦ by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ i j, IntervalIntegrable (fun x ↦ c i * c j * (e i x * e j x)) volume 0
      (π / 2) := fun i j ↦ (continuous_const.mul ((he i).mul (he j))).intervalIntegrable _ _
  have hint' : ∀ i, IntervalIntegrable (fun x ↦ ∑ j ∈ s, c i * c j * (e i x * e j x)) volume 0
      (π / 2) := fun i ↦ (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((he i).mul (he j))).intervalIntegrable _ _
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum
    (f := fun i x ↦ ∑ j ∈ s, c i * c j * (e i x * e j x)) fun i _ ↦ hint' i, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [intervalIntegral.integral_finsetSum (f := fun j x ↦ c i * c j * (e i x * e j x))
    fun j _ ↦ hint i j]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [sum_congr rfl fun j hj ↦ by rw [horth i hi j hj]]
  simp only [mul_ite, mul_zero, sum_ite_eq, ite_eq_left hi]
  ring

/-- The `β` modes `sin ((2m+1)β)` are orthogonal on `[0, π/2]`. -/
theorem integral_sin_odd_mul_sin_odd (m m' : ℕ) :
    ∫ x in (0 : ℝ)..(π / 2), sin ((2 * (m : ℝ) + 1) * x) * sin ((2 * (m' : ℝ) + 1) * x) =
      if m = m' then π / 4 else 0 := by
  have h := integral_trigMode_mul_trigMode 1 (p := 2 * m + 1) (q := 2 * m' + 1) (by omega)
    (by omega) ⟨m + m' + 1, by ring⟩
  push_cast at h
  simp only [trigMode_one] at h
  rw [h]
  exact if_congr (by omega) rfl rfl

/-- The angular modes of one component are orthogonal on `[0, π/2]`. -/
theorem integral_oddThetaMode_mul_oddThetaMode (k : Fin 3) (l l' : ℕ) :
    ∫ x in (0 : ℝ)..(π / 2), oddThetaMode k l x * oddThetaMode k l' x =
      if l = l' then π / 4 else 0 := by
  have hpar : Even (oddThetaFreq k l + oddThetaFreq k l') := by
    unfold oddThetaFreq
    split_ifs
    · exact ⟨l + l' + 2, by ring⟩
    · exact ⟨l + l' + 1, by ring⟩
  have h := integral_trigMode_mul_trigMode (thetaKind k) (p := oddThetaFreq k l)
    (q := oddThetaFreq k l') (by unfold oddThetaFreq; split_ifs <;> omega)
    (by unfold oddThetaFreq; split_ifs <;> omega) hpar
  have hinj : oddThetaFreq k l = oddThetaFreq k l' ↔ l = l' := by
    unfold oddThetaFreq
    split_ifs <;> omega
  simp only [oddThetaMode]
  rw [h]
  exact if_congr hinj rfl rfl

/-! ### The quadrant integral of a table -/

variable {K L : ℕ}

/-- The quadrant integral of the squared table `oddPTable c k` without weight:
`∫₀^{π/2} ∫₀^{π/2} (oddPTable c k)² dθ dβ = (π/4)² ∑ c²`. -/
theorem integral_integral_eval_oddPTable_sq (c : Fin 3 → Fin (K + 1) → Fin L → ℝ) (k : Fin 3) :
    ∫ β in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2), (oddPTable c k).eval β θ ^ 2 =
      (π / 4) ^ 2 * ∑ m, ∑ l, c k m l ^ 2 := by
  have hθ : ∀ β, ∫ θ in (0 : ℝ)..(π / 2), (oddPTable c k).eval β θ ^ 2 =
      π / 4 * ∑ l, (∑ m, c k m l * sin ((2 * (m : ℝ) + 1) * β)) ^ 2 := fun β ↦ by
    have hpt : ∀ θ, (oddPTable c k).eval β θ =
        ∑ l : Fin L, (∑ m, c k m l * sin ((2 * (m : ℝ) + 1) * β)) * oddThetaMode k l θ :=
      fun θ ↦ by
        rw [eval_oddPTable, sum_comm]
        exact sum_congr rfl fun l _ ↦ by rw [sum_mul]
    simp_rw [hpt]
    exact integral_sum_mul_sq univ (fun (l : Fin L) θ ↦ oddThetaMode k l θ)
      (fun l ↦ continuous_oddThetaMode k l)
      (fun l _ l' _ ↦ by
        rw [integral_oddThetaMode_mul_oddThetaMode]
        exact if_congr Fin.val_inj rfl rfl) _
  simp_rw [hθ]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (f := fun (l : Fin L) β ↦ (∑ m, c k m l * sin ((2 * ((m : ℕ) : ℝ) + 1) * β)) ^ 2)
    fun l _ ↦ ((continuous_finsetSum _ fun m _ ↦ continuous_const.mul
      (continuous_sin.comp (continuous_const.mul continuous_id))).pow 2).intervalIntegrable _ _]
  have hβ : ∀ l : Fin L, ∫ β in (0 : ℝ)..(π / 2),
      (∑ m, c k m l * sin ((2 * (m : ℝ) + 1) * β)) ^ 2 = π / 4 * ∑ m, c k m l ^ 2 := fun l ↦
    integral_sum_mul_sq univ (fun m β ↦ sin ((2 * ((m : Fin (K + 1)) : ℝ) + 1) * β))
      (fun m ↦ continuous_sin.comp (continuous_const.mul continuous_id))
      (fun m _ m' _ ↦ by
        rw [integral_sin_odd_mul_sin_odd]
        exact if_congr Fin.val_inj rfl rfl) _
  simp_rw [hβ, ← mul_sum]
  rw [sum_comm]
  ring

/-- **The weighted quadrant integral of the summed squared tables** is at most
`(π/4)² ∑ c²`, since `0 ≤ sin θ ≤ 1`. -/
theorem integral_integral_sum_eval_oddPTable_sq_mul_sin_le
    (c : Fin 3 → Fin (K + 1) → Fin L → ℝ) :
    ∫ β in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
        (∑ k, (oddPTable c k).eval β θ ^ 2) * sin θ ≤
      (π / 4) ^ 2 * ∑ k, ∑ m, ∑ l, c k m l ^ 2 := by
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hF : Continuous fun p : ℝ × ℝ ↦ ∑ k, (oddPTable c k).eval p.1 p.2 ^ 2 :=
    continuous_finsetSum _ fun k _ ↦ ((oddPTable c k).continuous_eval).pow 2
  have hinner : ∀ β, ∫ θ in (0 : ℝ)..(π / 2), (∑ k, (oddPTable c k).eval β θ ^ 2) * sin θ ≤
      ∫ θ in (0 : ℝ)..(π / 2), ∑ k, (oddPTable c k).eval β θ ^ 2 := fun β ↦ by
    refine intervalIntegral.integral_mono_on hpi
      ((((hF.comp (Continuous.prodMk_right β)).mul continuous_sin)).intervalIntegrable _ _)
      ((hF.comp (Continuous.prodMk_right β)).intervalIntegrable _ _) fun θ hθ ↦ ?_
    have h0 : 0 ≤ ∑ k, (oddPTable c k).eval β θ ^ 2 := sum_nonneg fun k _ ↦ sq_nonneg _
    exact mul_le_of_le_one_right h0 (sin_le_one θ)
  have hG : ∀ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) →
      Continuous fun β ↦ ∫ θ in (0 : ℝ)..(π / 2), f β θ := fun f hf ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _
  calc _ ≤ ∫ β in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
        ∑ k, (oddPTable c k).eval β θ ^ 2 :=
        intervalIntegral.integral_mono_on hpi
          ((hG (fun β θ ↦ (∑ k, (oddPTable c k).eval β θ ^ 2) * sin θ)
            (hF.mul (continuous_sin.comp continuous_snd))).intervalIntegrable _ _)
          ((hG (fun β θ ↦ ∑ k, (oddPTable c k).eval β θ ^ 2) hF).intervalIntegrable _ _)
          fun β _ ↦ hinner β
    _ = ∑ k, (π / 4) ^ 2 * ∑ m, ∑ l, c k m l ^ 2 := by
        have hk : ∀ k, Continuous (Function.uncurry fun β θ ↦ (oddPTable c k).eval β θ ^ 2) :=
          fun k ↦ ((oddPTable c k).continuous_eval).pow 2
        have hin : ∀ β, ∫ θ in (0 : ℝ)..(π / 2), ∑ k, (oddPTable c k).eval β θ ^ 2 =
            ∑ k, ∫ θ in (0 : ℝ)..(π / 2), (oddPTable c k).eval β θ ^ 2 := fun β ↦
          intervalIntegral.integral_finsetSum
            (f := fun k θ ↦ (oddPTable c k).eval β θ ^ 2) fun k _ ↦
              ((hk k).comp (Continuous.prodMk_right β)).intervalIntegrable _ _
        simp_rw [hin]
        rw [intervalIntegral.integral_finsetSum
          (f := fun k β ↦ ∫ θ in (0 : ℝ)..(π / 2), (oddPTable c k).eval β θ ^ 2)
          fun k _ ↦ ((hG _ (hk k))).intervalIntegrable _ _]
        exact sum_congr rfl fun k _ ↦ integral_integral_eval_oddPTable_sq c k
    _ = _ := by rw [mul_sum]

/-! ### The energy of the field -/

/-- **The energy of a field with odd-sine frame tables.** Let `f` be square integrable and
continuous off the origin, with weighted frame components `sin β / cos² β ⟪e_k, f⟫` equal to the
tables `oddPTable c k` at the radius `s tan β`. Then `∫ ‖f‖² ≤ π³ s³ / 4 · ∑ c²`. -/
theorem integral_norm_sq_le_of_frame {s : ℝ} (hs : 0 < s) {f : ℝ^3 → ℝ^3}
    (hf : MemLp f 2 volume) (hc : ∀ x, x ≠ 0 → ContinuousAt f x)
    (c : Fin 3 → Fin (K + 1) → Fin L → ℝ)
    (hframe : ∀ β ∈ Ioo 0 (π / 2), ∀ θ ∈ Ioo 0 π, ∀ φ k,
      sin β / cos β ^ 2 * ⟪frame θ φ k, f (point (s * tan β) θ φ)⟫ =
        (oddPTable c k).eval β θ) :
    ∫ x, ‖f x‖ ^ 2 ≤ π ^ 3 * s ^ 3 / 4 * ∑ k, ∑ m, ∑ l, c k m l ^ 2 := by
  have hpar := oddVelocityParity_oddPTable c (Dβ := 2 * K + 1) (Dθ := 2 * L) le_rfl le_rfl
  have hres : ∀ k β θ, (((oddPTable c k).resize : TrigPoly2 (2 * K + 1) (2 * L) ℝ)).eval β θ =
      (oddPTable c k).eval β θ := fun k β θ ↦ eval_resize le_rfl le_rfl _ β θ
  have hsym : ∀ β θ, ∑ k, (oddPTable c k).eval β (π - θ) ^ 2 =
      ∑ k, (oddPTable c k).eval β θ ^ 2 := fun β θ ↦ by
    have h := hpar.sum_sq_pi_sub β θ
    simpa only [hres] using h
  have hE := lintegral_sq_norm_eq_quadrant hs hf.aestronglyMeasurable hc
    (fun k β θ ↦ (oddPTable c k).eval β θ) (fun k ↦ (oddPTable c k).continuous_eval) hframe
    hsym
  have hint := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)
    hint.aestronglyMeasurable, hE, ENNReal.toReal_ofReal']
  have hb := integral_integral_sum_eval_oddPTable_sq_mul_sin_le c
  have hS : 0 ≤ ∑ k, ∑ m, ∑ l, c k m l ^ 2 :=
    sum_nonneg fun k _ ↦ sum_nonneg fun m _ ↦ sum_nonneg fun l _ ↦ sq_nonneg _
  refine max_le ?_ (by positivity)
  calc s ^ 3 * (4 * π * ∫ β in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
          (∑ k, (oddPTable c k).eval β θ ^ 2) * sin θ) ≤
        s ^ 3 * (4 * π * ((π / 4) ^ 2 * ∑ k, ∑ m, ∑ l, c k m l ^ 2)) := by
        gcongr
    _ = _ := by ring

end NavierStokes.Nonuniqueness.Determinant
