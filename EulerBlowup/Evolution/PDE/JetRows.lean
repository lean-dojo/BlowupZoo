/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Evolution.PDE.ParkedRows
import EulerBlowup.TowerData.CentreWeight
import PDE.FDeriv.PartialDeriv.WithinExtension

public import EulerBlowup.Evolution.PDE.JetRows.BaseNode

/-!
# Row 12 and the node rows

We prove row 12, the jet bounds of the layers (`row12_Ljets_ring`): above a threshold, layer `m + 1`
satisfies `Ljets` from its insertion, by the literature jet estimates
(`row12_Ljets_ring_s_ar_1_aux_LjetsLit`) and the excursion bound of the centre
(`row12_Ljets_ring_s_ar_1_aux_excursionV7`). The threshold `nodeRowsThr` collects the floors of
rows 11, 12 and 13, and `nodeRows11_spec`, `nodeRows12_spec` and `nodeRows0_spec` give the rows
above it. The speed and excursion of the base node are in
`EulerBlowup.Evolution.PDE.JetRows.BaseNode`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open PDE

/-- An indexed coefficient of a jet polynomial is its `coeff`. -/
private theorem row12_Ljets_ring_aux_coeff_eq {M : ℕ} (G : Analysis.Poly M) (ij : Analysis.Idx M) :
    G ij = Analysis.Poly.coeff G ij.val.1 ij.val.2 := by
  obtain ⟨⟨i, j⟩, h⟩ := ij
  unfold Analysis.Poly.coeff
  rw [dite_eq_left h]

/-- The quadratic part of a jet polynomial evaluates to `c₂₀ x₀²/2 + c₁₁ x₀ x₁ + c₀₂ x₁²/2`. -/
private theorem row12_Ljets_ring_aux_evalH2 {M : ℕ} (G : Analysis.Poly M) (hM : 2 ≤ M) (x : R2) :
    Analysis.Poly.eval (G.homog 2) x =
      Analysis.Poly.coeff G 2 0 * (x 0) ^ 2 / 2 + Analysis.Poly.coeff G 1 1 * (x 0 * x 1) +
        Analysis.Poly.coeff G 0 2 * (x 1) ^ 2 / 2 := by
  set F : ℕ → ℕ → ℝ := fun i j ↦
      (if i + j = 2 then Analysis.Poly.coeff G i j else 0) * (x 0) ^ i * (x 1) ^ j /
        ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ)) with hF
  have h1 : Analysis.Poly.eval (G.homog 2) x = ∑ ij : Analysis.Idx M, F ij.val.1 ij.val.2 := by
    unfold Analysis.Poly.eval
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp only [hF, Analysis.Poly.homog]
    rw [← row12_Ljets_ring_aux_coeff_eq G ij]
  rw [h1, Analysis.sum_Idx_eq_sum_range M F]
  rw [Finset.sum_eq_single 2]
  · simp only [hF, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
    ring
  · intro n _ hn
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have : i + (n - i) ≠ 2 := by grind
    simp [hF, this]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- The quadratic coefficients are bounded by the norm of the quadratic part: `|c₂₀|, |c₀₂| ≤ 2 h`
and `|c₁₁| ≤ 6 h`. -/
private theorem row12_Ljets_ring_aux_coeff_le {M : ℕ} (G : Analysis.Poly M) (hM : 2 ≤ M) :
    |Analysis.Poly.coeff G 2 0| ≤ 2 * Layer.hnorm (G.homog 2) ∧ |Analysis.Poly.coeff G 0 2| ≤
        2 * Layer.hnorm (G.homog 2) ∧
      |Analysis.Poly.coeff G 1 1| ≤ 6 * Layer.hnorm (G.homog 2) := by
  set h := Layer.hnorm (G.homog 2)
  have hev := fun (y : R2) (hy : ‖y‖ ≤ 1) ↦ Layer.abs_poly_eval_le_hnorm (G.homog 2) y hy
  have n0 : ‖(e 0 : R2)‖ ≤ 1 := by simp [e]
  have n1 : ‖(e 1 : R2)‖ ≤ 1 := by simp [e]
  have nm : ‖((1 / 2 : ℝ) • (e 0 + e 1) : R2)‖ ≤ 1 := by
    rw [norm_smul]
    have : ‖(e 0 + e 1 : R2)‖ ≤ 2 := (norm_add_le _ _).trans (by simp [e]; norm_num)
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    linarith
  have v0 := hev (e 0) n0
  have v1 := hev (e 1) n1
  have vm := hev _ nm
  rw [row12_Ljets_ring_aux_evalH2 G hM] at v0 v1 vm
  simp only [Fin.isValue, e, PiLp.single_eq_same, one_pow, mul_one, ne_eq, one_ne_zero,
      not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, add_zero, OfNat.ofNat_ne_zero, zero_pow,
      zero_div, zero_ne_one, zero_add, one_div, smul_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, inv_pow] at v0 v1 vm
  refine ⟨?_, ?_, ?_⟩
  · have : |Analysis.Poly.coeff G 2 0| = 2 * |Analysis.Poly.coeff G 2 0 / 2| := by grind
    rw [this]; linarith
  · have : |Analysis.Poly.coeff G 0 2| = 2 * |Analysis.Poly.coeff G 0 2 / 2| := by grind
    rw [this]; linarith
  · have e1 : Analysis.Poly.coeff G 1 1 = 4 * (Analysis.Poly.coeff G 2 0 * (2⁻¹) ^ 2 / 2 +
        Analysis.Poly.coeff G 1 1 * (2⁻¹ * 2⁻¹) + Analysis.Poly.coeff G 0 2 * (2⁻¹) ^ 2 / 2) -
        Analysis.Poly.coeff G 2 0 / 2 - Analysis.Poly.coeff G 0 2 / 2 := by ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have : |Analysis.Poly.coeff G 2 0 / 2| ≤ h := v0
    have : |Analysis.Poly.coeff G 0 2 / 2| ≤ h := v1
    linarith

/-- The Hessian at 0 of a jet polynomial is at most `24` times the norm of its quadratic part. -/
private theorem row12_Ljets_ring_aux_D2_le {M : ℕ} (G : Analysis.Poly M) (hM : 2 ≤ M) :
    ‖iteratedFDeriv ℝ 2 (Analysis.Poly.eval G) 0‖ ≤ 24 * Layer.hnorm (G.homog 2) := by
  have he : Analysis.Poly.eval G = fun y ↦ ∑ ij : Analysis.Idx M,
      (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        Analysis.monom ij.val.1 ij.val.2 y := by
    funext y; unfold Analysis.Poly.eval Analysis.monom
    exact Finset.sum_congr rfl fun ij _ ↦ by ring
  have hsm : ContDiff ℝ ∞ (Analysis.Poly.eval G) := by
    rw [he]; exact ContDiff.sum fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  have hsm2 : ContDiff ℝ 2 (Analysis.Poly.eval G) := by
    rw [he]; exact ContDiff.sum fun ij _ ↦ contDiff_const.mul (Analysis.monom_contDiff _ _)
  have hh0 : 0 ≤ Layer.hnorm (G.homog 2) := Layer.hnorm_nonneg _
  obtain ⟨c20, c02, c11⟩ := row12_Ljets_ring_aux_coeff_le G hM
  have hjet : ∀ w : List (Fin 2), w.length = 2 →
      |iteratedPartialDeriv w (Analysis.Poly.eval G) 0| ≤ 6 * Layer.hnorm (G.homog 2) := by
    intro w hw
    rw [Analysis.iterPartial_eq_mixedPartial hsm2 w hw.le]
    have hc := PDE.count_zero_add_count_one w
    have hlt0 : w.count 0 < M + 1 := by omega
    have hlt1 : w.count 1 < M + 1 := by omega
    have hle : w.count 0 + w.count 1 ≤ M := by omega
    have hj : Analysis.mixedPartial (w.count 0) (w.count 1) (Analysis.Poly.eval G) 0 =
        Analysis.Poly.coeff G (w.count 0) (w.count 1) := by
      have := congrFun (Analysis.D3_1_jet_eval M G) ⟨(⟨w.count 0, hlt0⟩, ⟨w.count 1, hlt1⟩), hle⟩
      simp only [Analysis.jet] at this
      rw [this, row12_Ljets_ring_aux_coeff_eq G]
    rw [hj]
    rcases Nat.lt_or_ge (w.count 0) 1 with h0 | h0
    · have : w.count 0 = 0 := by omega
      have : w.count 1 = 2 := by omega
      simp only [*]; linarith
    rcases Nat.lt_or_ge (w.count 0) 2 with h0' | h0'
    · have : w.count 0 = 1 := by omega
      have : w.count 1 = 1 := by omega
      simp only [*]
    · have : w.count 0 = 2 := by omega
      have : w.count 1 = 0 := by omega
      simp only [*]; linarith
  have hkey := (BoussinesqBlowup.iteratedFDeriv_iterPartial (Analysis.Poly.eval G) hsm 0).2 2
  have : Nonempty {w : List (Fin 2) // w.length = 2} := ⟨⟨[0, 0], rfl⟩⟩
  have hsup : (⨆ w : {w : List (Fin 2) // w.length = 2},
      |iteratedPartialDeriv w.val (Analysis.Poly.eval G) 0|) ≤
      6 * Layer.hnorm (G.homog 2) := ciSup_le fun w ↦ hjet w.val w.property
  calc ‖iteratedFDeriv ℝ 2 (Analysis.Poly.eval G) 0‖
      ≤ 2 ^ 2 * ⨆ w : {w : List (Fin 2) // w.length = 2},
        |iteratedPartialDeriv w.val (Analysis.Poly.eval G) 0| := hkey
    _ ≤ 2 ^ 2 * (6 * Layer.hnorm (G.homog 2)) := mul_le_mul_of_nonneg_left hsup (by norm_num)
    _ = 24 * Layer.hnorm (G.homog 2) := by ring

/-- With `N_j² ≤ N_{j+1}`, `N_1^(2(j-1)) ≤ N_j`. -/
private theorem row12_Ljets_ring_aux_growth (N : ℕ → ℝ) (m : ℕ)
    (hN : ∀ j, 1 ≤ j → j ≤ m + 1 → 1 ≤ N j)
    (hgrow : ∀ j, 1 ≤ j → j ≤ m → N j ^ 2 ≤ N (j + 1)) :
    ∀ j, 2 ≤ j → j ≤ m + 1 → N 1 ^ (2 * ((j : ℝ) - 1)) ≤ N j := by
  intro j hj hjm
  induction j with
  | zero => omega
  | succ i ih =>
    rcases Nat.lt_or_ge i 2 with hi | hi
    · have hi1 : i = 1 := by omega
      subst hi1
      have := hgrow 1 le_rfl (by omega)
      have e : (2 * (((1 + 1 : ℕ) : ℝ) - 1)) = ((2 : ℕ) : ℝ) := by push_cast; ring
      rw [e, Real.rpow_natCast]; exact this
    · have him : i ≤ m := by omega
      have ih' := ih hi (by omega)
      have hN1 : 1 ≤ N 1 := hN 1 le_rfl (by omega)
      have hg := hgrow i (by omega) him
      have h2 : N 1 ^ (2 * (((i + 1 : ℕ) : ℝ) - 1)) ≤ (N 1 ^ (2 * ((i : ℝ) - 1))) ^ 2 := by
        rw [← Real.rpow_natCast (N 1 ^ (2 * ((i : ℝ) - 1))) 2, ← Real.rpow_mul (by linarith)]
        apply Real.rpow_le_rpow_of_exponent_le hN1
        have : (2 : ℝ) ≤ i := by exact_mod_cast hi
        push_cast; nlinarith
      calc N 1 ^ (2 * (((i + 1 : ℕ) : ℝ) - 1)) ≤ (N 1 ^ (2 * ((i : ℝ) - 1))) ^ 2 := h2
        _ ≤ N i ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) ih' 2
        _ ≤ N (i + 1) := hg

/-- `c L^D + L^(E₀) ≤ L^E` for `max(E₀, D) + log₂(c + 1) ≤ E` and `L ≥ 2`. -/
private theorem row12_Ljets_ring_aux_absorb (L c D E₀ E : ℝ) (hL : 2 ≤ L) (hc : 0 ≤ c)
    (hE : max E₀ D + Real.logb 2 (c + 1) ≤ E) : c * L ^ D + L ^ E₀ ≤ L ^ E := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  set mx := max E₀ D
  have h1 : c * L ^ D + L ^ E₀ ≤ (c + 1) * L ^ mx := by
    have hD : L ^ D ≤ L ^ mx := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
    have hE0 : L ^ E₀ ≤ L ^ mx := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    nlinarith [Real.rpow_nonneg hL0.le mx]
  have hlg0 : 0 ≤ Real.logb 2 (c + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have h2 : c + 1 ≤ L ^ Real.logb 2 (c + 1) := by
    calc c + 1 = (2 : ℝ) ^ Real.logb 2 (c + 1) := by rw [Real.rpow_logb (by norm_num)
        (by norm_num) (by linarith)]
      _ ≤ L ^ Real.logb 2 (c + 1) := Real.rpow_le_rpow (by norm_num) hL hlg0
  calc c * L ^ D + L ^ E₀ ≤ (c + 1) * L ^ mx := h1
    _ ≤ L ^ Real.logb 2 (c + 1) * L ^ mx :=
      mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hL0.le _)
    _ = L ^ (mx + Real.logb 2 (c + 1)) := by rw [← Real.rpow_add hL0]; ring_nf
    _ ≤ L ^ E := Real.rpow_le_rpow_of_exponent_le hL1 hE

/-- A layer with `0 < β ≤ 1/80` has jet order `M ≥ 2`. -/
theorem row12_Ljets_ring_aux_M2 (p : Layer.LayerParams) (hb : 0 < p.β)
    (hb1 : p.β ≤ 1 / 80) : 2 ≤ p.M := by
  unfold Layer.LayerParams.M
  have h : (2 : ℝ) ≤ 1 / p.β ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have := Nat.le_ceil (1 / p.β ^ 2)
  exact_mod_cast h.trans this

/-- Each term `N_j^(-2+4β_j) P_j` with `j ≥ 2` is at most `N₁⁻³ 2^(-(j-1))`. -/
private theorem row12_Ljets_ring_s_cyl_6_aux_EX1_term (N β P : ℕ → ℝ) (k : ℕ)
    (hN : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ N j) (hN4 : 4 ≤ N 1)
    (hβ : ∀ j, 1 ≤ j → j ≤ k + 1 → 0 < β j ∧ β j ≤ 1 / 80)
    (hP : ∀ j, 2 ≤ j → j ≤ k + 1 → P j ≤ N j ^ (β j / 4))
    (hgrow : ∀ j, 1 ≤ j → j ≤ k → N j ^ 2 ≤ N (j + 1)) :
    ∀ j, 2 ≤ j → j ≤ k + 1 → N j ^ (-2 + 4 * β j) * P j ≤ N 1 ^ (-(3 : ℝ)) * (1 / 2) ^ (j - 1) := by
  intro j hj hjm
  have hj1 : 1 ≤ j := by omega
  have hNj : 1 ≤ N j := hN j hj1 hjm
  have hNj0 : 0 < N j := by linarith
  have hN10 : 0 < N 1 := by linarith
  obtain ⟨hb0, hb1⟩ := hβ j hj1 hjm
  have hPj := hP j hj hjm
  have hprod : N j ^ (-2 + 4 * β j) * P j ≤ N j ^ (-(19 / 10 : ℝ)) := by
    calc N j ^ (-2 + 4 * β j) * P j ≤ N j ^ (-2 + 4 * β j) * N j ^ (β j / 4) :=
          mul_le_mul_of_nonneg_left hPj (Real.rpow_nonneg hNj0.le _)
      _ = N j ^ (-2 + 4 * β j + β j / 4) := by rw [← Real.rpow_add hNj0]
      _ ≤ N j ^ (-(19 / 10 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hNj (by linarith)
  refine hprod.trans ?_
  have hg := row12_Ljets_ring_aux_growth N k hN hgrow j hj hjm
  have h1 : N j ^ (-(19 / 10 : ℝ)) ≤ (N 1 ^ (2 * ((j : ℝ) - 1))) ^ (-(19 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN10 _) hg (by norm_num)
  rw [← Real.rpow_mul hN10.le] at h1
  refine h1.trans ?_
  have hsplit : N 1 ^ (2 * ((j : ℝ) - 1) * -(19 / 10 : ℝ)) =
      N 1 ^ (-(3 : ℝ)) * N 1 ^ (3 - 19 / 5 * ((j : ℝ) - 1)) := by
    rw [← Real.rpow_add hN10]; congr 1; ring
  rw [hsplit]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hN10.le _)
  have hjn : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by cas
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hexp : 3 - 19 / 5 * ((j : ℝ) - 1) ≤ (4 / 5 : ℝ) * (-((j : ℝ) - 1)) := by nlinarith
  have hb : (2 : ℝ) ≤ N 1 ^ (4 / 5 : ℝ) := by
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
      _ ≤ (4 : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ N 1 ^ (4 / 5 : ℝ) := Real.rpow_le_rpow (by norm_num) hN4 (by norm_num)
  have hb0 : 0 < N 1 ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hN10 _
  calc N 1 ^ (3 - 19 / 5 * ((j : ℝ) - 1)) ≤ N 1 ^ ((4 / 5 : ℝ) * (-((j : ℝ) - 1))) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    _ = ((N 1 ^ (4 / 5 : ℝ)) ^ ((j : ℝ) - 1))⁻¹ := by
        rw [Real.rpow_mul hN10.le, Real.rpow_neg hb0.le]
    _ ≤ ((2 : ℝ) ^ ((j : ℝ) - 1))⁻¹ := by
        apply inv_anti₀ (Real.rpow_pos_of_pos two_pos _)
        exact Real.rpow_le_rpow (by norm_num) hb (by linarith)
    _ = (1 / 2) ^ (j - 1) := by
        rw [← hjn, Real.rpow_natCast, one_div, inv_pow]

/-- The tail `∑_{j≥2} N_j^(-2+4β_j) P_j` is at most `2 N₁⁻³`. -/
private theorem row12_Ljets_ring_s_cyl_6_aux_EX1_tail (N β P : ℕ → ℝ) (k : ℕ)
    (hN : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ N j) (hN4 : 4 ≤ N 1)
    (hβ : ∀ j, 1 ≤ j → j ≤ k + 1 → 0 < β j ∧ β j ≤ 1 / 80)
    (hP : ∀ j, 2 ≤ j → j ≤ k + 1 → P j ≤ N j ^ (β j / 4))
    (hgrow : ∀ j, 1 ≤ j → j ≤ k → N j ^ 2 ≤ N (j + 1)) :
    ∑ j ∈ Finset.Icc 2 (k + 1), N j ^ (-2 + 4 * β j) * P j ≤ 2 * N 1 ^ (-(3 : ℝ)) := by
  have hterm := row12_Ljets_ring_s_cyl_6_aux_EX1_term N β P k hN hN4 hβ hP hgrow
  have hN10 : 0 < N 1 := by linarith
  have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.Icc 2 (n + 1), (1 / 2 : ℝ) ^ (j - 1) ≤ 1 - (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.Icc_eq_empty_of_lt (by norm_num)]; simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (show 2 ≤ n + 1 + 1 by omega), show n + 1 + 1 - 1 =
          n + 1 by omega, pow_succ]
      linarith
  calc ∑ j ∈ Finset.Icc 2 (k + 1), N j ^ (-2 + 4 * β j) * P j
      ≤ ∑ j ∈ Finset.Icc 2 (k + 1), N 1 ^ (-(3 : ℝ)) * (1 / 2 : ℝ) ^ (j - 1) :=
        Finset.sum_le_sum fun j hj ↦ by have h := Finset.mem_Icc.1 hj; exact hterm j h.1 h.2
    _ = N 1 ^ (-(3 : ℝ)) * ∑ j ∈ Finset.Icc 2 (k + 1), (1 / 2 : ℝ) ^ (j - 1) := by
      rw [Finset.mul_sum]
    _ ≤ N 1 ^ (-(3 : ℝ)) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hN10.le _)
        have h1 := hgeom k
        have h2 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
        linarith
    _ = 2 * N 1 ^ (-(3 : ℝ)) := mul_comm _ _

/-- Arithmetic of the centre excursion:
`(12 N₁^(β₁/2) L^c N₁^(-2+3β₁/2) + S) s ≤ 26 L^(c+1) N₁^(-2+2β₁)`. -/
private theorem row12_Ljets_ring_s_cyl_6_aux_EX1_core (N1 L c b1 S s : ℝ) (hN4 : 4 ≤ N1)
    (hL4 : 4 ≤ L) (hc : 0 ≤ c)
    (hb1 : 0 < b1) (hb1' : b1 ≤ 1 / 80) (hS : S ≤ 2 * N1 ^ (-(3 : ℝ))) (hs0 : 0 ≤ s)
    (hs : s ≤ 2 * L) :
    (12 * (N1 ^ (b1 / 2) * L ^ c) * N1 ^ (-2 + 3 / 2 * b1) + S) * s ≤
      26 * L ^ (c + 1) * N1 ^ (-2 + 2 * b1) := by
  have hN0 : 0 < N1 := by linarith
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLc0 : 0 ≤ L ^ c := Real.rpow_nonneg hL0.le _
  have hLc1 : 1 ≤ L ^ c := Real.one_le_rpow hL1 hc
  have hE0 : 0 ≤ N1 ^ (-2 + 2 * b1) := Real.rpow_nonneg hN0.le _
  have hLc1' : L ^ (c + 1) = L ^ c * L := by rw [Real.rpow_add hL0, Real.rpow_one]
  have h1 : 12 * (N1 ^ (b1 / 2) * L ^ c) * N1 ^ (-2 + 3 / 2 * b1) =
      12 * L ^ c * N1 ^ (-2 + 2 * b1) := by
    have e : N1 ^ (b1 / 2) * N1 ^ (-2 + 3 / 2 * b1) = N1 ^ (-2 + 2 * b1) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    calc 12 * (N1 ^ (b1 / 2) * L ^ c) * N1 ^ (-2 + 3 / 2 * b1) =
          12 * L ^ c * (N1 ^ (b1 / 2) * N1 ^ (-2 + 3 / 2 * b1)) := by ring
      _ = 12 * L ^ c * N1 ^ (-2 + 2 * b1) := by rw [e]
  have hN3 : N1 ^ (-(3 : ℝ)) * 4 ≤ N1 ^ (-2 + 2 * b1) := by
    have e : N1 ^ (-2 + 2 * b1) = N1 ^ (-(3 : ℝ)) * N1 ^ (1 + 2 * b1) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hN0.le _)
    calc (4 : ℝ) ≤ N1 := hN4
      _ = N1 ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ N1 ^ (1 + 2 * b1) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : S * s ≤ L ^ c * L * N1 ^ (-2 + 2 * b1) := by
    calc S * s ≤ 2 * N1 ^ (-(3 : ℝ)) * (2 * L) := by
          refine (mul_le_mul_of_nonneg_right hS hs0).trans ?_
          exact mul_le_mul_of_nonneg_left hs (by positivity)
      _ = L * (N1 ^ (-(3 : ℝ)) * 4) := by ring
      _ ≤ L * N1 ^ (-2 + 2 * b1) := mul_le_mul_of_nonneg_left hN3 hL0.le
      _ = 1 * L * N1 ^ (-2 + 2 * b1) := by ring
      _ ≤ L ^ c * L * N1 ^ (-2 + 2 * b1) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLc1 hL0.le) hE0
  rw [add_mul, h1, hLc1']
  have h3 : 12 * L ^ c * N1 ^ (-2 + 2 * b1) * s ≤ 12 * L ^ c * N1 ^ (-2 + 2 * b1) * (2 * L) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  nlinarith [h2, h3, mul_nonneg (mul_nonneg hLc0 hL0.le) hE0]

/-- Arithmetic: `26 L^(c+1) X (1 + K_b 3.3 σ s) ≤ X L^(c+9)`. -/
private theorem row12_Ljets_ring_s_cyl_6_aux_EX1_final (X L c Kb σ s : ℝ) (hX : 0 ≤ X) (hL4 : 4 ≤ L)
    (hKb : Kb ≤ L ^ 2) (hσ0 : 0 ≤ σ) (hσ : σ ≤ L) (hs0 : 0 ≤ s) (hs : s ≤ 2 * L) :
    26 * L ^ (c + 1) * X * (1 + Kb * (3.3 * σ) * s) ≤ X * L ^ (c + 9) := by
  have hL0 : 0 < L := by linarith
  have hf1 : Kb * (3.3 * σ) ≤ L ^ 2 * (3.3 * L) :=
    mul_le_mul hKb (by linarith) (by positivity) (by positivity)
  have hf2 : Kb * (3.3 * σ) * s ≤ L ^ 2 * (3.3 * L) * (2 * L) :=
    mul_le_mul hf1 hs hs0 (by positivity)
  have hf : 1 + Kb * (3.3 * σ) * s ≤ 1 + 6.6 * L ^ 4 := by nlinarith
  have hL4p : (256 : ℝ) ≤ L ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hL4 4; norm_num at this; exact this
  have h8 : 26 * (1 + 6.6 * L ^ 4) ≤ L ^ 8 := by nlinarith
  have e9 : L ^ (c + 9) = L ^ (c + 1) * L ^ 8 := by
    rw [show c + 9 = (c + 1) + ((8 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add hL0, Real.rpow_natCast]
  rw [e9]
  calc 26 * L ^ (c + 1) * X * (1 + Kb * (3.3 * σ) * s) ≤ 26 * L ^ (c + 1) * X * (1 + 6.6 * L ^ 4) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ = X * L ^ (c + 1) * (26 * (1 + 6.6 * L ^ 4)) := by ring
    _ ≤ X * L ^ (c + 1) * L ^ 8 := mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = X * (L ^ (c + 1) * L ^ 8) := by ring

/-- Bootstrap of the base phase offset and the distance travelled from a time `a`: both grow by at
most `∫ D`, the distance with the extra feedback term `K_b Ω (u - a)(c₀ + ∫ D)`. -/
private theorem row12_Ljets_ring_s_tr_5_aux_baseBootFrom {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (k : ℕ)
    (a s : ℝ) (ha0 : 0 ≤ a) (has : a ≤ s)
    (hkin : T.NodeKinematics k s) (Kb : ℝ) (hKb : 0 ≤ Kb)
    (hbase : ∀ u ∈ Icc a s, ‖T.pl.uL 0 u 0‖ ≤ Kb * |T.pl.Om0 u| * |T.basePhaseOff u| ∧
      inner ℝ (T.pl.xiN 0 u) (T.pl.uL 0 u 0) = 0)
    (hxiN : ∀ u ∈ Icc a s, ‖T.pl.xiN 0 u‖ = 1)
    (Ω : ℝ) (hΩ : ∀ u ∈ Icc a s, |T.pl.Om0 u| ≤ Ω)
    (hcwt : ∀ j u, 0 ≤ T.cwt j u ∧ T.cwt j u ≤ 1)
    (D : ℝ → ℝ)
    (hD : ∀ u ∈ Icc a s, ∑ j ∈ Finset.Icc 1 (k + 1),
      (if T.pl.tIn j ≤ u then ‖T.pl.uL j u 0‖ else 0) ≤ D u)
    (hDint : IntervalIntegrable D MeasureTheory.volume a s) (hDnn : ∀ u ∈ Icc a s, 0 ≤ D u)
    (c₀ d₀ : ℝ) (hc₀ : |T.basePhaseOff a| ≤ c₀) (hd₀ : T.dTot 0 a ≤ d₀) :
    ∀ u ∈ Icc a s, |T.basePhaseOff u| ≤ c₀ + ∫ t in a..u, D t ∧
      T.dTot 0 u ≤ d₀ + (∫ t in a..u, D t) + Kb * Ω * (u - a) * (c₀ + ∫ t in a..u, D t) := by
  set f : ℕ → ℝ → R2 := fun m t ↦ if T.pl.tIn m ≤ t then T.cwt m t • T.pl.uL m t 0 else 0 with hfdef
  have hid : ∀ t ∈ Ioo a s, T.xcDot t = f 0 t + ∑ m ∈ Finset.range (k + 1), f (m + 1) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt ha0 ht.1
    have h1 : HasDerivAt T.xc (∑ m ∈ Finset.range (k + 2), f m t) t :=
      (hkin.centre t ⟨ht0.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht0 ht.2)
    have h2 : T.xcDot t = ∑ m ∈ Finset.range (k + 2), f m t := by
      unfold Tower.TowerData.xcDot nodeVel
      exact h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht0.le)
    rw [h2, Finset.sum_range_succ', add_comm]
  have hf0 : ∀ t ∈ Icc a s, inner ℝ (T.pl.xiN 0 t) (f 0 t) = 0 ∧
      ‖f 0 t‖ ≤ Kb * Ω * |T.basePhaseOff t| := by
    intro t ht
    obtain ⟨hb1, hb2⟩ := hbase t ht
    have hc0 : 0 ≤ |T.basePhaseOff t| := abs_nonneg _
    have hKΩ : Kb * |T.pl.Om0 t| * |T.basePhaseOff t| ≤ Kb * Ω * |T.basePhaseOff t| := by
      have := hΩ t ht; gcongr
    simp only [hfdef]
    split_ifs with h
    · refine ⟨by rw [inner_smul_right, hb2, mul_zero], ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hcwt 0 t).1]
      calc T.cwt 0 t * ‖T.pl.uL 0 t 0‖ ≤ 1 * ‖T.pl.uL 0 t 0‖ :=
            mul_le_mul_of_nonneg_right (hcwt 0 t).2 (norm_nonneg _)
        _ ≤ Kb * Ω * |T.basePhaseOff t| := by rw [one_mul]; exact hb1.trans hKΩ
    · refine ⟨by rw [inner_zero_right], ?_⟩
      rw [norm_zero]; exact mul_nonneg (mul_nonneg hKb ((abs_nonneg _).trans (hΩ t ht))) hc0
  have hrest : ∀ t ∈ Icc a s, ‖∑ m ∈ Finset.range (k + 1), f (m + 1) t‖ ≤ D t := by
    intro t ht
    have hterm : ∀ m, ‖f (m + 1) t‖ ≤
        (if T.pl.tIn (m + 1) ≤ t then ‖T.pl.uL (m + 1) t 0‖ else 0) := by
      intro m
      simp only [hfdef]
      split_ifs with h
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hcwt (m + 1) t).1]
        calc T.cwt (m + 1) t * ‖T.pl.uL (m + 1) t 0‖ ≤ 1 * ‖T.pl.uL (m + 1) t 0‖ :=
              mul_le_mul_of_nonneg_right (hcwt (m + 1) t).2 (norm_nonneg _)
          _ = ‖T.pl.uL (m + 1) t 0‖ := one_mul _
      · rw [norm_zero]
    have hreix : ∑ m ∈ Finset.range (k + 1),
        (if T.pl.tIn (m + 1) ≤ t then ‖T.pl.uL (m + 1) t 0‖ else 0) =
        ∑ j ∈ Finset.Icc 1 (k + 1), (if T.pl.tIn j ≤ t then ‖T.pl.uL j t 0‖ else 0) := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j ↦
          if T.pl.tIn j ≤ t then ‖T.pl.uL j t 0‖ else 0), zero_add,
        Finset.Ico_add_one_right_eq_Icc]
    calc ‖∑ m ∈ Finset.range (k + 1), f (m + 1) t‖ ≤ ∑ m ∈ Finset.range (k + 1),
          ‖f (m + 1) t‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range (k + 1), (if T.pl.tIn (m + 1) ≤ t then ‖T.pl.uL (m + 1) t 0‖ else 0) :=
          Finset.sum_le_sum fun m _ ↦ hterm m
      _ ≤ D t := by rw [hreix]; exact hD t ht
  have hptI : ∀ t ∈ Ioo a s, |inner ℝ (T.pl.xiN 0 t) (T.xcDot t)| ≤ D t := by
    intro t ht
    have ht' : t ∈ Icc a s := ⟨ht.1.le, ht.2.le⟩
    rw [hid t ht, inner_add_right, (hf0 t ht').1, zero_add]
    calc |inner ℝ (T.pl.xiN 0 t) (∑ m ∈ Finset.range (k + 1), f (m + 1) t)|
        ≤ ‖T.pl.xiN 0 t‖ * ‖∑ m ∈ Finset.range (k + 1), f (m + 1) t‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * D t := by rw [hxiN t ht']; exact mul_le_mul_of_nonneg_left (hrest t ht') zero_le_one
      _ = D t := one_mul _
  have hptN : ∀ t ∈ Ioo a s, ‖T.xcDot t‖ ≤ Kb * Ω * |T.basePhaseOff t| + D t := by
    intro t ht
    have ht' : t ∈ Icc a s := ⟨ht.1.le, ht.2.le⟩
    rw [hid t ht]
    exact (norm_add_le _ _).trans (add_le_add (hf0 t ht').2 (hrest t ht'))
  have hvc : ContinuousOn T.xcDot (Icc 0 s) := hkin.centre_cont
  have hsub : ∀ b c : ℝ, 0 ≤ b → b ≤ c → c ≤ s → Set.uIcc b c ⊆ Icc 0 s := fun b c hb hbc hcs ↦ by
    rw [Set.uIcc_of_le hbc]; exact Icc_subset_Icc hb hcs
  have hsnull : ({s}ᶜ : Set ℝ) ∈
      MeasureTheory.ae (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
    rw [MeasureTheory.compl_mem_ae_iff]; exact MeasureTheory.measure_singleton s
  have hDu : ∀ u ∈ Icc a s, IntervalIntegrable D MeasureTheory.volume a u := fun u hu ↦
    hDint.mono_set
      (by rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le has]; exact Icc_subset_Icc_right hu.2)
  have hInn : ∀ u ∈ Icc a s, 0 ≤ ∫ t in a..u, D t := fun u hu ↦
    intervalIntegral.integral_nonneg hu.1 fun t ht ↦ hDnn t ⟨ht.1, ht.2.trans hu.2⟩
  have hc : ∀ u ∈ Icc a s, |T.basePhaseOff u| ≤ c₀ + ∫ t in a..u, D t := by
    intro u hu
    have hus : u ≤ s := hu.2
    have hc₀0 : 0 ≤ c₀ := (abs_nonneg _).trans hc₀
    by_cases hint : IntervalIntegrable (fun t ↦ inner ℝ (T.pl.xiN 0 t) (T.xcDot t))
        MeasureTheory.volume 0 u
    · have h0a : IntervalIntegrable (fun t ↦ inner ℝ (T.pl.xiN 0 t) (T.xcDot t))
          MeasureTheory.volume 0 a :=
        hint.mono_set
          (by rw [Set.uIcc_of_le ha0, Set.uIcc_of_le (ha0.trans hu.1)];
               exact Icc_subset_Icc_right hu.1)
      have hau : IntervalIntegrable (fun t ↦ inner ℝ (T.pl.xiN 0 t) (T.xcDot t))
          MeasureTheory.volume a u :=
        hint.mono_set
          (by rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le (ha0.trans hu.1)];
               exact Icc_subset_Icc_left ha0)
      have hsplit : T.basePhaseOff u = T.basePhaseOff a + ∫ t in a..u,
          inner ℝ (T.pl.xiN 0 t) (T.xcDot t) := by
        unfold Tower.TowerData.basePhaseOff
        rw [← intervalIntegral.integral_add_adjacent_intervals h0a hau]
      have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioc a u →
          ‖inner ℝ (T.pl.xiN 0 t) (T.xcDot t)‖ ≤ D t := by
        filter_upwards [hsnull] with t hts htI
        have hlt : t < s := lt_of_le_of_ne (htI.2.trans hus) hts
        rw [Real.norm_eq_abs]
        exact hptI t ⟨htI.1, hlt⟩
      have h := intervalIntegral.norm_integral_le_of_norm_le hu.1 hae (hDu u hu)
      rw [Real.norm_eq_abs] at h
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add hc₀ h)
    · have h0 : T.basePhaseOff u = 0 := by
        unfold Tower.TowerData.basePhaseOff
        exact intervalIntegral.integral_undef hint
      rw [h0, abs_zero]
      exact add_nonneg hc₀0 (hInn u hu)
  intro u hu
  refine ⟨hc u hu, ?_⟩
  have hus : u ≤ s := hu.2
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∫ t in a..u, D t := ⟨_, rfl⟩
  have hmono : ∀ t ∈ Icc a u, ∫ τ in a..t, D τ ≤ I := by
    intro t ht
    rw [hIdef]
    refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_ (hDu u hu)
    exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        hDnn x ⟨hx.1.le, hx.2.trans hus⟩
  have hKΩ0 : 0 ≤ Kb * Ω := mul_nonneg hKb ((abs_nonneg _).trans (hΩ a ⟨le_rfl, has⟩))
  have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioc a u → ‖(fun t ↦ ‖T.xcDot t‖) t‖ ≤
      Kb * Ω * (c₀ + I) + D t := by
    filter_upwards [hsnull] with t hts htI
    have hlt : t < s := lt_of_le_of_ne (htI.2.trans hus) hts
    have ht' : t ∈ Icc a s := ⟨htI.1.le, hlt.le⟩
    rw [Real.norm_eq_abs, abs_norm]
    calc ‖T.xcDot t‖ ≤ Kb * Ω * |T.basePhaseOff t| + D t := hptN t ⟨htI.1, hlt⟩
      _ ≤ Kb * Ω * (c₀ + I) + D t := by
          have : |T.basePhaseOff t| ≤ c₀ + I := by linarith [hc t ht', hmono t ⟨htI.1.le, htI.2⟩]
          linarith [mul_le_mul_of_nonneg_left this hKΩ0]
  have hgi : IntervalIntegrable (fun t ↦ Kb * Ω * (c₀ + I) + D t) MeasureTheory.volume a u :=
    intervalIntegrable_const.add (hDu u hu)
  have h := intervalIntegral.norm_integral_le_of_norm_le hu.1 hae hgi
  rw [intervalIntegral.integral_add intervalIntegrable_const (hDu u hu),
      intervalIntegral.integral_const, smul_eq_mul,
    ← hIdef] at h
  have hsplit : T.dTot 0 u = T.dTot 0 a + ∫ t in a..u, ‖T.xcDot t‖ := by
    unfold Tower.TowerData.dTot
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hvc.norm.mono (hsub 0 a le_rfl ha0 has)).intervalIntegrable)
        ((hvc.norm.mono (hsub a u ha0 hu.1 hus)).intervalIntegrable)]
  have hn : ∫ t in a..u, ‖T.xcDot t‖ ≤ ‖∫ t in a..u, ‖T.xcDot t‖‖ := by
    rw [Real.norm_eq_abs]; exact le_abs_self _
  have hfin : ∫ t in a..u, ‖T.xcDot t‖ ≤ Kb * Ω * (u - a) * (c₀ + I) + I := by linarith
  rw [hsplit, ← hIdef]
  linarith [hd₀, hfin]

/-- Arithmetic: `2^n (L^C)^(n+1) + L² ≤ L^((⌈1/β²⌉ + 2) C + ⌈1/β²⌉ + 2)` for `n ≤ ⌈1/β²⌉`. -/
private theorem row12_Ljets_ring_s_cyl_6_aux_J4 (L β C : ℝ) (n : ℕ) (hL : 2 ≤ L) (hβ : 0 < β)
    (hβ1 : β ≤ 1 / 80)
    (hn : n ≤ ⌈1 / β ^ 2⌉₊) (hC : 8 / β + 4 ≤ C) :
    (2 : ℝ) ^ n * (L ^ C) ^ (n + 1) + L ^ 2 ≤
      L ^ ((⌈1 / β ^ 2⌉₊ + 2 : ℝ) * C + ⌈1 / β ^ 2⌉₊ + 2) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have h8 : 0 < 8 / β := by positivity
  have hC0 : 0 ≤ C := by linarith
  have hM : (n : ℝ) ≤ ⌈1 / β ^ 2⌉₊ := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2n : (2 : ℝ) ^ n ≤ L ^ (n : ℝ) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by norm_num) hL n
  have hLc : (L ^ C) ^ (n + 1) = L ^ (C * ((n + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
  obtain ⟨E0, hE0⟩ : ∃ x : ℝ, x = (n : ℝ) + C * (n + 1) := ⟨_, rfl⟩
  have ht1 : (2 : ℝ) ^ n * (L ^ C) ^ (n + 1) ≤ L ^ E0 := by
    rw [hLc, hE0, Real.rpow_add hL0]
    push_cast
    exact mul_le_mul_of_nonneg_right h2n (Real.rpow_nonneg hL0.le _)
  have ht2 : L ^ 2 ≤ L ^ E0 := by
    rw [← Real.rpow_two]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    rw [hE0]; nlinarith [mul_nonneg hC0 hn0]
  calc (2 : ℝ) ^ n * (L ^ C) ^ (n + 1) + L ^ 2 ≤ L ^ E0 + L ^ E0 := add_le_add ht1 ht2
    _ = 2 * L ^ E0 := by ring
    _ ≤ L * L ^ E0 := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)
    _ = L ^ (E0 + 1) := by rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]
    _ ≤ L ^ ((⌈1 / β ^ 2⌉₊ + 2 : ℝ) * C + ⌈1 / β ^ 2⌉₊ + 2) :=
        Real.rpow_le_rpow_of_exponent_le hL1
          (by rw [hE0]; nlinarith [mul_nonneg hC0 (sub_nonneg.2 hM)])

/-- Jet bounds of layer `m + 1` from the literature jet estimates, with the gauge exponent `Cgj`
large enough. -/
private theorem row12_Ljets_ring_s_ar_1_aux_LjetsLit {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (Cr E₀ Cgj : ℝ → ℝ) (m : ℕ) (s : ℝ)
    (hL2 : 2 ≤ Real.log (T.pl.N (m + 1))) (hβ : 0 < (T.pl.P (m + 1)).β)
    (hβ1 : (T.pl.P (m + 1)).β ≤ 1 / 80)
    (hX : 1 ≤ m + 1 → ∀ u ∈ Icc (T.pl.tIn (m + 1)) s,
      ∃ R : Layer.NodeRecipeKin κc (T.pl.P (m + 1)).M (T.nbg (m + 1) u),
      T.IsKinOnRing (m + 1) u R ∧ ∃ γ P Te C₂ : ℝ,
        (∀ t ∈ Icc (T.pl.tIn (m + 1)) u, Layer.hnorm ((R.Xt t).homog 2) ≤
          C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2) ∧
        C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2 ≤ T.gaugeL E₀ (m + 1))
    (hJ : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ∀ n ≤ (T.pl.P (m + 1)).M,
      ‖iteratedFDeriv ℝ n (T.GamFlat (m + 1) u) 0‖ ≤ 2 ^ n * T.gaugeL Cr (m + 1) ^ (n + 1) ∧
      ‖iteratedFDeriv ℝ n (T.Wlt (m + 1) u) 0‖ ≤ 2 ^ n * T.gaugeL Cr (m + 1) ^ (n + 1) ∧
      (1 ≤ n → ∀ i : Fin 2, ‖iteratedFDeriv ℝ n (fun x ↦ T.Vtil (m + 1) u x i) 0‖ ≤
        2 ^ n * T.gaugeL Cr (m + 1) ^ (n + 1)) ∧
      (∀ i : Fin 2, |T.Vtil (m + 1) u 0 i| ≤ T.gaugeL Cr (m + 1) +
        2 * Real.log (T.pl.N (m + 1)) ^ 2))
    (hCgj : max (E₀ (T.pl.P (m + 1)).β + Real.logb 2 24)
        ((⌈1 / (T.pl.P (m + 1)).β ^ 2⌉₊ + 2 : ℝ) * max (Cr (T.pl.P (m + 1)).β)
          (8 / (T.pl.P (m + 1)).β + 4) +
          ⌈1 / (T.pl.P (m + 1)).β ^ 2⌉₊ + 2 + 1) ≤
      Cgj (T.pl.P (m + 1)).β) :
    T.Ljets Cgj (m + 1) (T.pl.tIn (m + 1)) s := by
  set p := T.pl.P (m + 1)
  set β := p.β
  set L := Real.log (T.pl.N (m + 1))
  set M := p.M with hMdef
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hgauge : ∀ E : ℝ → ℝ, T.gaugeL E (m + 1) = L ^ E β := fun E ↦ rfl
  have hMeq : M = ⌈1 / β ^ 2⌉₊ := by rw [hMdef]; unfold Layer.LayerParams.M; rfl
  set C' : ℝ := max (Cr β) (8 / β + 4)
  set EJ : ℝ := (⌈1 / β ^ 2⌉₊ + 2 : ℝ) * C' + ⌈1 / β ^ 2⌉₊ + 2
  have hEJle : EJ + 1 ≤ Cgj β := le_trans (le_max_right _ _) hCgj
  have hCrC' : T.gaugeL Cr (m + 1) ≤ L ^ C' := by
    rw [hgauge]; exact Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hGCr0 : 0 ≤ T.gaugeL Cr (m + 1) := by rw [hgauge]; exact Real.rpow_nonneg hL0.le _
  have habs : ∀ n ≤ M, (2 : ℝ) ^ n * T.gaugeL Cr (m + 1) ^ (n + 1) + L ^ 2 ≤ L ^ EJ := by
    intro n hn
    have hJ4 := row12_Ljets_ring_s_cyl_6_aux_J4 L β C' n hL2 hβ hβ1 (by rw [← hMeq]; exact hn)
        (le_max_right _ _)
    have hmono : (2 : ℝ) ^ n * T.gaugeL Cr (m + 1) ^ (n + 1) ≤ (2 : ℝ) ^ n * (L ^ C') ^ (n + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hGCr0 hCrC' _) (by positivity)
    linarith
  have hpowmono : ∀ a b : ℝ, a ≤ b → L ^ a ≤ L ^ b :=
    fun a b hab ↦ Real.rpow_le_rpow_of_exponent_le hL1 hab
  have hEJ_le : L ^ EJ ≤ T.gaugeL Cgj (m + 1) := by rw [hgauge]; exact hpowmono _ _ (by linarith)
  have hL2sq : 0 ≤ L ^ 2 := by positivity
  have hjet : ∀ n ≤ M, ∀ X : ℝ, X ≤ (2 : ℝ) ^ n * T.gaugeL Cr (m + 1) ^ (n + 1) →
      X ≤ T.gaugeL Cgj (m + 1) := by
    grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu j hj; exact hjet j hj _ (hJ u hu j hj).2.1
  · intro u hu j hj; exact hjet j hj _ (hJ u hu j hj).1
  · intro u hu j hj i
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have h0 := (hJ u hu 0 (Nat.zero_le _)).2.2.2 i
      have hM0 : 0 ≤ M := Nat.zero_le _
      have ha := habs 0 hM0
      simp only [pow_zero, one_mul, zero_add, pow_one] at ha
      have h2 : 2 * L ^ EJ ≤ L ^ (EJ + 1) := by
        rw [Real.rpow_add_one hL0.ne' EJ]; nlinarith [Real.rpow_nonneg hL0.le EJ, hL2]
      have h3 : L ^ (EJ + 1) ≤ T.gaugeL Cgj (m + 1) := by rw [hgauge]; exact hpowmono _ _ hEJle
      linarith
    · exact hjet j hj _ ((hJ u hu j hj).2.2.1 hj1 i)
  · intro u hu
    obtain ⟨R, hKin, γ, P, Te, C₂, hc, hE⟩ := hX (by omega) u hu
    have hXeq : T.pl.X (m + 1) u = Analysis.Poly.eval (R.Xt u) := by
      funext x; exact (hKin.X_eq u ⟨hu.1, le_rfl⟩ x).symm
    rw [hXeq]
    have hM2 : 2 ≤ M := row12_Ljets_ring_aux_M2 p hβ hβ1
    have h1 := row12_Ljets_ring_aux_D2_le (R.Xt u) hM2
    have h2 := hc u ⟨hu.1, le_rfl⟩
    have h3 : ‖iteratedFDeriv ℝ 2 (Analysis.Poly.eval (R.Xt u)) 0‖ ≤ 23 * L ^ E₀ β + L ^ E₀ β := by
      grind
    rw [hgauge]
    refine h3.trans (row12_Ljets_ring_aux_absorb L 23 (E₀ β) (E₀ β) (Cgj β) hL2 (by norm_num) ?_)
    rw [max_self]
    have : (23 : ℝ) + 1 = 24 := by norm_num
    rw [this]
    linarith [le_trans (le_max_left _ _) hCgj]

/-- Under the node kinematics the phase offset of the base layer is at most the distance travelled
by the centre. -/
private theorem row12_Ljets_ring_s_ar_1_aux_phase_le_dTot {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (k : ℕ) (s : ℝ)
    (hkin : T.NodeKinematics k s) (u : ℝ) (hu : u ∈ Icc 0 s) : |T.basePhaseOff u| ≤ T.dTot 0 u := by
  have hcont : ContinuousOn (fun t ↦ ‖T.xcDot t‖) (Icc 0 u) :=
    (hkin.centre_cont.mono (Icc_subset_Icc_right hu.2)).norm
  have hint : IntervalIntegrable (fun t ↦ ‖T.xcDot t‖) MeasureTheory.volume 0 u :=
    (hcont.mono (Set.uIcc_of_le hu.1).subset).intervalIntegrable
  unfold Tower.TowerData.basePhaseOff Tower.TowerData.dTot
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
      (a := 0) (b := u)
    (f := fun t ↦ inner ℝ (T.pl.xiN 0 t) (T.xcDot t)) (g := fun t ↦ ‖T.xcDot t‖) hu.1 ?_ hint
  · simpa [Real.norm_eq_abs] using h
  · refine Filter.Eventually.of_forall fun t _ ↦ ?_
    have h1 := abs_real_inner_le_norm (T.pl.xiN 0 t) (T.xcDot t)
    have h2 : ‖T.pl.xiN 0 t‖ = 1 := by
      have : T.pl.xiN 0 t = Layer.frameE2 (T.pl.ψ t) := by simp [Tower.TowerData.xiN]
      rw [this]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
    rw [h2, one_mul] at h1
    simpa [Real.norm_eq_abs] using h1

/-- A centre speed bound `V` gives `dTot 0 u ≤ V u`. -/
theorem row12_Ljets_ring_s_ar_1_aux_dTot_le_of_speed {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (b V : ℝ) (hV : ∀ t ∈ Icc 0 b, ‖T.xcDot t‖ ≤ V) (u : ℝ) (hu : u ∈ Icc 0 b) :
      T.dTot 0 u ≤ V * u := by
  unfold Tower.TowerData.dTot
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
      (f := fun t ↦ ‖T.xcDot t‖) (C := V) ?_
  · rw [sub_zero, abs_of_nonneg hu.1] at h
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h)
  · intro t ht
    rw [Set.uIoc_of_le hu.1] at ht
    rw [Real.norm_eq_abs, abs_norm]
    exact hV t ⟨ht.1.le, ht.2.trans hu.2⟩

set_option maxHeartbeats 800000 in
-- 212811 heartbeats: 17 `linarith`, 9 `omega`, 6 `simp`; 174-line proof, 24-line statement
/-- Excursion of the centre: with the layer velocities at the centre bounded and the base velocity
controlled by the phase offset, the distance travelled stays below `N₁^(-2+2β₁) P₁` with gauge
exponent `Cge`. -/
private theorem row12_Ljets_ring_s_ar_1_aux_excursionV7 {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (Cg Csv Cge : ℝ → ℝ) (k : ℕ) (s : ℝ) (hk : 1 ≤ k) (ht0 : 0 ≤ T.pl.t k) (hts : T.pl.t k ≤ s)
    (hkin : T.NodeKinematics k s)
    (hpre : ∀ u ∈ Icc 0 (T.pl.t k), ‖T.xcDot u‖ ≤
      12 * (T.pl.N 1 ^ (T.betaL 1 / 2) * T.gaugeL Csv 1) * T.pl.N 1 ^ (-2 + 3 / 2 * T.betaL 1))
    (hv1 : ∀ u ∈ Icc (T.pl.t k) s,
      ‖T.pl.uL 1 u 0‖ ≤ 6 * (T.pl.N 1 ^ (T.betaL 1 / 2) * T.gaugeL Csv 1) * T.pl.N 1 ^
        (-2 + 3 / 2 * T.betaL 1))
    (hvj : ∀ j, 2 ≤ j → j ≤ k + 1 → ∀ u ∈ Icc (T.pl.t k) s, ‖T.pl.uL j u 0‖ ≤
      T.pl.N j ^ (-2 + 4 * T.betaL j) * T.gaugeL Cg j)
    (hSL : ∀ j, 1 ≤ j → j ≤ k + 1 → T.gaugeL Cg j ≤ T.pl.N j ^ ((T.pl.P j).β / 4))
    (hbase : ∃ Kb : ℝ, 0 ≤ Kb ∧ Kb ≤ Real.log (T.pl.N 1) ^ 2 ∧ ∀ u ∈ Icc 0 s,
      ‖T.pl.uL 0 u 0‖ ≤ Kb * |T.pl.Om0 u| * |T.basePhaseOff u| ∧
      inner ℝ (T.pl.xiN 0 u) (T.pl.uL 0 u 0) = 0)
    (hOm : ∀ u ∈ Icc 0 s, |T.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T.pl.base.A0))
    (hnorm : κc * T.pl.base.A0 = 1e5)
    (hgrow : ∀ j, 1 ≤ j → j ≤ k → T.pl.N j ^ 2 ≤ T.pl.N (j + 1))
    (hβ : ∀ j, 1 ≤ j → j ≤ k + 1 → 0 < (T.pl.P j).β ∧ (T.pl.P j).β ≤ 1 / 80)
    (hN1 : Real.exp 317 ≤ T.pl.N 1) (hNge : ∀ j, 1 ≤ j → j ≤ k + 1 → Real.exp 2 ≤ T.pl.N j)
    (hs : s ≤ 2 * Real.log (T.pl.N 1)) (hCsv0 : 0 ≤ Csv (T.pl.P 1).β)
    (hCge : Csv (T.pl.P 1).β + 16 ≤ Cge (T.pl.P 1).β) :
    ∀ u ∈ Icc 0 s, T.dTot 0 u ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cge 1 := by
  have hN1eq : T.pl.N 1 = (T.pl.P 1).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  set L := Real.log (T.pl.N 1) with hL
  set b1 := T.betaL 1
  have hb1 : b1 = (T.pl.P 1).β := rfl
  obtain ⟨hb10, hb11⟩ := hβ 1 le_rfl (by omega)
  rw [← hb1] at hb10 hb11
  have he317 : (317 : ℝ) ≤ Real.exp 317 := by linarith [Real.add_one_le_exp (317 : ℝ)]
  have hN10 : 0 < T.pl.N 1 := lt_of_lt_of_le (Real.exp_pos _) hN1
  have hN4 : 4 ≤ T.pl.N 1 := le_trans (by linarith) (he317.trans hN1)
  have hL317 : 317 ≤ L := by rw [hL, Real.le_log_iff_exp_le hN10]; exact hN1
  have hL4 : 4 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hgauge : ∀ E : ℝ → ℝ, T.gaugeL E 1 = L ^ E (T.pl.P 1).β := by
    intro E; unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge; rw [hL, hN1eq]
  set G := T.gaugeL Csv 1
  have hGeq : G = L ^ Csv (T.pl.P 1).β := hgauge Csv
  have hG0 : 0 ≤ G := by rw [hGeq]; exact Real.rpow_nonneg hL0.le _
  set X := T.pl.N 1 ^ (-2 + 2 * b1) with hX
  have hX0 : 0 ≤ X := Real.rpow_nonneg hN10.le _
  set Q := T.pl.N 1 ^ (b1 / 2) * G with hQ
  set Vpre := 12 * Q * T.pl.N 1 ^ (-2 + 3 / 2 * b1) with hVpre
  have hVpre0 : 0 ≤ Vpre := by positivity
  set S := ∑ j ∈ Finset.Icc 2 (k + 1), T.pl.N j ^ (-2 + 4 * T.betaL j) * T.gaugeL Cg j with hS
  have hNge1 : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ T.pl.N j := fun j hj hjk ↦
    le_trans (by have := Real.add_one_le_exp (2 : ℝ); linarith) (hNge j hj hjk)
  have hStail : S ≤ 2 * T.pl.N 1 ^ (-(3 : ℝ)) := by
    rw [hS]
    exact row12_Ljets_ring_s_cyl_6_aux_EX1_tail T.pl.N (fun j ↦ T.betaL j)
        (fun j ↦ T.gaugeL Cg j) k hNge1 hN4
      (fun j hj hjk ↦ hβ j hj hjk) (fun j hj hjk ↦ by exact hSL j (by omega) hjk) hgrow
  have hSterm0 : ∀ j ∈ Finset.Icc 2 (k + 1), 0 ≤
      T.pl.N j ^ (-2 + 4 * T.betaL j) * T.gaugeL Cg j := by
    intro j hj
    obtain ⟨hj2, hjk⟩ := Finset.mem_Icc.1 hj
    have hNj : T.pl.N j = (T.pl.P j).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have h1 : 1 ≤ (T.pl.P j).N := by rw [← hNj]; exact hNge1 j (by omega) hjk
    refine mul_nonneg (Real.rpow_nonneg (by linarith [hNge1 j (by omega) hjk]) _) ?_
    unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge
    exact Real.rpow_nonneg (Real.log_nonneg h1) _
  have hS0 : 0 ≤ S := Finset.sum_nonneg hSterm0
  have hprefix : ∀ u ∈ Icc 0 (T.pl.t k), T.dTot 0 u ≤ Vpre * u :=
    row12_Ljets_ring_s_ar_1_aux_dTot_le_of_speed T (T.pl.t k) Vpre hpre
  obtain ⟨Kb, hKb0, hKbL, hbase'⟩ := hbase
  set D : ℝ := 6 * Q * T.pl.N 1 ^ (-2 + 3 / 2 * b1) + S with hD
  have hD0 : 0 ≤ D := by positivity
  have hD' : ∀ u ∈ Icc (T.pl.t k) s,
      ∑ j ∈ Finset.Icc 1 (k + 1), (if T.pl.tIn j ≤ u then ‖T.pl.uL j u 0‖ else 0) ≤ D := by
    intro u hu
    have hle : ∀ j ∈ Finset.Icc 1 (k + 1), (if T.pl.tIn j ≤ u then ‖T.pl.uL j u 0‖ else 0) ≤
        (if j =
          1 then
          6 * Q * T.pl.N 1 ^ (-2 + 3 / 2 * b1) else
           T.pl.N j ^ (-2 + 4 * T.betaL j) * T.gaugeL Cg j) := by
      intro j hj
      obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.1 hj
      have hrhs0 :
          0 ≤
          (if j =
            1 then
            6 * Q * T.pl.N 1 ^ (-2 + 3 / 2 * b1) else
             T.pl.N j ^ (-2 + 4 * T.betaL j) * T.gaugeL Cg j) := by
        grind
      split_ifs with hin h1 h1
      · subst h1; exact hv1 u hu
      · exact hvj j (by omega) hjk u hu
      · simpa [h1] using hrhs0
      · simpa [h1] using hrhs0
    refine (Finset.sum_le_sum hle).trans ?_
    have hIcc : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ite_eq_left rfl]
    have : ∑ x ∈ Finset.Icc 2 (k + 1),
        (if x =
          1 then
          6 * Q * T.pl.N 1 ^ (-2 + 3 / 2 * b1) else
           T.pl.N x ^ (-2 + 4 * T.betaL x) * T.gaugeL Cg x) = S := by
      rw [hS]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      obtain ⟨hx2, -⟩ := Finset.mem_Icc.1 hx
      rw [ite_eq_right (by omega)]
    rw [this, hD]
  have hxiN : ∀ u ∈ Icc (T.pl.t k) s, ‖T.pl.xiN 0 u‖ = 1 := by
    intro u _
    have : T.pl.xiN 0 u = Layer.frameE2 (T.pl.ψ u) := by simp [Tower.TowerData.xiN]
    rw [this]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  set Ω : ℝ := 3.3 * Real.sqrt 1e5 with hΩ
  have hΩ' : ∀ u ∈ Icc (T.pl.t k) s, |T.pl.Om0 u| ≤ Ω := fun u hu ↦ by grind
  have hboot := row12_Ljets_ring_s_tr_5_aux_baseBootFrom T k (T.pl.t k) s ht0 hts hkin Kb hKb0
    (fun u hu ↦ hbase' u ⟨ht0.trans hu.1, hu.2⟩) hxiN Ω hΩ' (fun j u ↦
      TowerData.cwt_mem_Icc T j u) (fun _ ↦ D)
    (fun u hu ↦ hD' u hu) (by exact intervalIntegrable_const) (fun _ _ ↦ hD0) (Vpre * T.pl.t k)
      (Vpre * T.pl.t k)
    ((row12_Ljets_ring_s_ar_1_aux_phase_le_dTot T k s hkin (T.pl.t k) ⟨ht0, hts⟩).trans
      (hprefix _ ⟨ht0, le_rfl⟩))
    (hprefix _ ⟨ht0, le_rfl⟩)
  have hs0 : 0 ≤ s := ht0.trans hts
  have hΩ0 : 0 ≤ Ω := by rw [hΩ]; positivity
  have hcore := row12_Ljets_ring_s_cyl_6_aux_EX1_core (T.pl.N 1) L (Csv (T.pl.P 1).β) b1 S s hN4 hL4
      hCsv0 hb10 hb11 hStail
    hs0 hs
  have hsq : Real.sqrt 1e5 ≤ L := by
    have : Real.sqrt 1e5 ≤ 317 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hfinal := row12_Ljets_ring_s_cyl_6_aux_EX1_final X L (Csv (T.pl.P 1).β) Kb
      (Real.sqrt 1e5) s hX0 hL4 hKbL
    (Real.sqrt_nonneg _) hsq hs0 hs
  have hGL : G = L ^ Csv (T.pl.P 1).β := hGeq
  rw [← hX, ← hGL, ← hQ, ← hVpre] at hcore
  rw [← hΩ] at hfinal
  set W : ℝ := 26 * L ^ (Csv (T.pl.P 1).β + 1) * X with hW
  have hW0 : 0 ≤ W := by
    rw [hW]; exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hL0.le _)) hX0
  set F : ℝ := 1 + Kb * Ω * s with hF
  have hF1 : 1 ≤ F := by
    have : 0 ≤ Kb * Ω * s := mul_nonneg (mul_nonneg hKb0 hΩ0) hs0
    rw [hF]; linarith
  have hF0 : 0 ≤ F := zero_le_one.trans hF1
  have hXL0 : 0 ≤ X * L ^ (Csv (T.pl.P 1).β + 9) := mul_nonneg hX0 (Real.rpow_nonneg hL0.le _)
  have htarget : 2 * (X * L ^ (Csv (T.pl.P 1).β + 9)) ≤ X * T.gaugeL Cge 1 := by
    rw [hgauge Cge]
    have h1 : 2 * L ^ (Csv (T.pl.P 1).β + 9) ≤ L ^ (Csv (T.pl.P 1).β + 10) := by
      rw [show Csv (T.pl.P 1).β + 10 = (Csv (T.pl.P 1).β + 9) + 1 by ring,
          Real.rpow_add_one hL0.ne' (Csv (T.pl.P 1).β + 9)]
      nlinarith [Real.rpow_nonneg hL0.le (Csv (T.pl.P 1).β + 9), hL4]
    have h2 : L ^ (Csv (T.pl.P 1).β + 10) ≤ L ^ Cge (T.pl.P 1).β :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc 2 * (X * L ^ (Csv (T.pl.P 1).β + 9)) = X * (2 * L ^ (Csv (T.pl.P 1).β + 9)) := by ring
      _ ≤ X * L ^ Cge (T.pl.P 1).β := mul_le_mul_of_nonneg_left (h1.trans h2) hX0
  intro u hu
  show T.dTot 0 u ≤ X * T.gaugeL Cge 1
  rcases le_or_gt u (T.pl.t k) with huk | huk
  · have h1 := hprefix u ⟨hu.1, huk⟩
    have h2 : Vpre * u ≤ (Vpre + S) * s := by
      have a1 : Vpre * u ≤ Vpre * s := mul_le_mul_of_nonneg_left hu.2 hVpre0
      have a2 : 0 ≤ S * s := mul_nonneg hS0 hs0
      nlinarith [a1, a2]
    have h3 : W ≤ W * F := le_mul_of_one_le_right hW0 hF1
    linarith [h1, h2, hcore, h3, hfinal, htarget, hXL0]
  · obtain ⟨-, hd⟩ := hboot u ⟨huk.le, hu.2⟩
    have hua : u - T.pl.t k ≤ s := by linarith [hu.2]
    have hua0 : 0 ≤ u - T.pl.t k := by linarith
    have hI : ∫ t in T.pl.t k..u, (fun _ ↦ D) t = (u - T.pl.t k) * D := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [hI] at hd
    have hA : Vpre * T.pl.t k + (u - T.pl.t k) * D ≤ (Vpre + D) * s := by
      have a1 : Vpre * T.pl.t k ≤ Vpre * s := mul_le_mul_of_nonneg_left hts hVpre0
      have a2 : (u - T.pl.t k) * D ≤ s * D := mul_le_mul_of_nonneg_right hua hD0
      linarith
    have hin0 : 0 ≤ Vpre * T.pl.t k + (u - T.pl.t k) * D :=
      add_nonneg (mul_nonneg hVpre0 ht0) (mul_nonneg hua0 hD0)
    have hKΩ0 : 0 ≤ Kb * Ω := mul_nonneg hKb0 hΩ0
    have hB' : (u - T.pl.t k) * (Vpre * T.pl.t k + (u - T.pl.t k) * D) ≤ s * ((Vpre + D) * s) :=
      mul_le_mul hua hA hin0 hs0
    have hB : Kb * Ω * (u - T.pl.t k) * (Vpre * T.pl.t k + (u - T.pl.t k) * D) ≤
        Kb * Ω * s * ((Vpre + D) * s) :=
      calc Kb * Ω * (u - T.pl.t k) * (Vpre * T.pl.t k + (u - T.pl.t k) * D)
          = Kb * Ω * ((u - T.pl.t k) * (Vpre * T.pl.t k + (u - T.pl.t k) * D)) := by ring
        _ ≤ Kb * Ω * (s * ((Vpre + D) * s)) := mul_le_mul_of_nonneg_left hB' hKΩ0
        _ = Kb * Ω * s * ((Vpre + D) * s) := by ring
    have hd2 : T.dTot 0 u ≤ F * ((Vpre + D) * s) :=
      calc T.dTot 0 u ≤ Vpre * T.pl.t k + (u - T.pl.t k) * D + Kb * Ω * (u - T.pl.t k) *
            (Vpre * T.pl.t k + (u - T.pl.t k) * D) := hd
        _ ≤ (Vpre + D) * s + Kb * Ω * s * ((Vpre + D) * s) := add_le_add hA hB
        _ = F * ((Vpre + D) * s) := by rw [hF]; ring
    have hVD : (Vpre + D) * s ≤ 3 / 2 * W := by
      have h1 : Vpre + D ≤ 3 / 2 * (Vpre + S) := by rw [hVpre, hD]; linarith [hS0]
      calc (Vpre + D) * s ≤ (3 / 2 * (Vpre + S)) * s := mul_le_mul_of_nonneg_right h1 hs0
        _ = 3 / 2 * ((Vpre + S) * s) := by ring
        _ ≤ 3 / 2 * W := by linarith [hcore]
    have h6 : F * ((Vpre + D) * s) ≤ 3 / 2 * (W * F) := by
      have := mul_le_mul_of_nonneg_left hVD hF0
      calc F * ((Vpre + D) * s) ≤ F * (3 / 2 * W) := this
        _ = 3 / 2 * (W * F) := by ring
    linarith [hd2, h6, hfinal, htarget, hXL0]

/-- Row 12, the jet bounds of the layers: above a threshold, under the row hypotheses, layer `m + 1`
satisfies `Ljets` from its insertion to `s`, and for the current layer the centre travels at most
`N₁^(-2+2β₁) P₁`. -/
theorem row12_Ljets_ring (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g) :
    ∀ (Cr E₀ Nrow : ℝ → ℝ), BackgroundGaugeRowsRing g κc Pr K hK χ₀ hχ
      (fun T τ ↦ T.SteerAlongRun η τ) b Cr Nrow →
    ∃ E₁ thr : ℝ → ℝ, ∀ (T : Tower.TowerData g κc Pr) (Cg Cgj Cge Csv : ℝ → ℝ) (k m : ℕ),
    (∀ β, 0 < β → β ≤ 1 / 80 → E₁ β ≤ Cgj β) →
    (∀ β, 0 < β → β ≤ 1 / 80 → 0 ≤ Csv β ∧ Csv β + 16 ≤ Cge β) →
    m + 1 ≤ k + 1 → ∀ (s : ℝ), T.pl.tIn (m + 1) ≤ s →
    T.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cr Cg Nrow b k (m + 1) s →
    (∀ j, 1 ≤ j → j ≤ k + 1 → T.gaugeL Cg j ≤ T.pl.N j ^ ((T.pl.P j).β / 4)) →
    (∀ j, 1 ≤ j → j ≤ m + 1 → thr (T.pl.P j).β ≤ T.pl.N j) →
    (∀ j, 1 ≤ j → j ≤ m → ∀ u ∈ Icc (T.pl.tIn j) s,
      ∃ R : Layer.NodeRecipeKin κc (T.pl.P j).M (T.nbg j u), T.IsKinOnRing j u R) →
    (∀ j, 1 ≤ j → j ≤ m → ∀ u ∈ Icc (T.pl.t j) s, T.StageSizesAtRing K hK χ₀ hχ Cr j u) →
    (∀ j, 1 ≤ j → j ≤ m → T.Lnode Cg j (T.pl.tIn j) s) → T.Lnode0 Cg 0 s →
    (1 ≤ m + 1 → ∀ u ∈ Icc (T.pl.tIn (m + 1)) s,
      ∃ R : Layer.NodeRecipeKin κc (T.pl.P (m + 1)).M (T.nbg (m + 1) u),
      T.IsKinOnRing (m + 1) u R ∧ ∃ γ P Te C₂ : ℝ,
        (∀ t ∈ Icc (T.pl.tIn (m + 1)) u, Layer.hnorm ((R.Xt t).homog 2) ≤
          C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2) ∧
        C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2 ≤ T.gaugeL E₀ (m + 1)) →
    (∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ∀ n ≤ (T.pl.P (m + 1)).M,
      ‖iteratedFDeriv ℝ n (T.GamFlat (m + 1) u) 0‖ ≤ 2 ^ n * T.gaugeL Cr (m + 1) ^ (n + 1) ∧
      ‖iteratedFDeriv ℝ n (T.Wlt (m + 1) u) 0‖ ≤ 2 ^ n * T.gaugeL Cr (m + 1) ^ (n + 1) ∧
      (1 ≤ n → ∀ i : Fin 2, ‖iteratedFDeriv ℝ n (fun x ↦ T.Vtil (m + 1) u x i) 0‖ ≤
        2 ^ n * T.gaugeL Cr (m + 1) ^ (n + 1)) ∧
      (∀ i : Fin 2, |T.Vtil (m + 1) u 0 i| ≤ T.gaugeL Cr (m + 1) +
        2 * Real.log (T.pl.N (m + 1)) ^ 2)) →
    (∀ j, 1 ≤ j → j ≤ k + 1 → 0 < (T.pl.P j).β ∧ (T.pl.P j).β ≤ 1 / 80) → T.NodeKinematics k s →
    (m = k → 1 ≤ k → T.pl.t k < s →
      (∀ u ∈ Icc 0 (T.pl.t k), ‖T.xcDot u‖ ≤ 12 * (T.pl.N 1 ^ (T.betaL 1 / 2) * T.gaugeL Csv 1) *
        T.pl.N 1 ^ (-2 + 3 / 2 * T.betaL 1)) ∧
      (∀ u ∈ Icc (T.pl.t k) s,
        ‖T.pl.uL 1 u 0‖ ≤ 6 * (T.pl.N 1 ^ (T.betaL 1 / 2) * T.gaugeL Csv 1) * T.pl.N 1 ^
          (-2 + 3 / 2 * T.betaL 1)) ∧
      (∀ j, 2 ≤ j → j ≤ k + 1 → ∀ u ∈ Icc (T.pl.t k) s,
        ‖T.pl.uL j u 0‖ ≤ T.pl.N j ^ (-2 + 4 * T.betaL j) * T.gaugeL Cg j) ∧
      (∃ Kb : ℝ, 0 ≤ Kb ∧ Kb ≤ Real.log (T.pl.N 1) ^ 2 ∧ ∀ u ∈ Icc 0 s,
        ‖T.pl.uL 0 u 0‖ ≤ Kb * |T.pl.Om0 u| * |T.basePhaseOff u| ∧
        inner ℝ (T.pl.xiN 0 u) (T.pl.uL 0 u 0) = 0) ∧
      (∀ u ∈ Icc 0 s, |T.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T.pl.base.A0)) ∧
      (∀ j, 1 ≤ j → j ≤ k → T.pl.N j ^ 2 ≤ T.pl.N (j + 1)) ∧
      s ≤ 2 * Real.log (T.pl.N 1)) →
    T.Ljets Cgj (m + 1) (T.pl.tIn (m + 1)) s ∧
      (m = k → 1 ≤ k → T.pl.t k < s → ∀ u ∈ Icc 0 s, T.dTot 0 u ≤
        T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cge 1) := by
  intro Cr E₀ Nrow _
  refine ⟨fun β ↦ max (E₀ β + Real.logb 2 24)
      ((⌈1 / β ^ 2⌉₊ + 2 : ℝ) * max (Cr β) (8 / β + 4) + ⌈1 / β ^ 2⌉₊ + 2 + 1),
    fun _ ↦ Real.exp 317, ?_⟩
  intro T Cg Cgj Cge Csv k m hCgj hCge _ s hs hante hSL hthr _ _ _ _ hX hJ hβall hkin hexc
  obtain ⟨h1m, hBOK, _, hβ0, hβ1, htIn0, _, ⟨hL2, _, _, _, _, _, _, _⟩, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _⟩ := hante
  refine ⟨?_, fun hmk2 hk hlt ↦ ?_⟩
  · exact row12_Ljets_ring_s_ar_1_aux_LjetsLit T Cr E₀ Cgj m s hL2 hβ0 hβ1 hX hJ (hCgj _ hβ0 hβ1)
  · obtain ⟨hpre, hv1, hvj, hbase, hOm, hgrow, hs2⟩ := hexc hmk2 hk hlt
    have htk : T.pl.tIn (m + 1) = T.pl.t k := by rw [hmk2]; simp [Tower.TowerData.tIn]
    have ht0 : 0 ≤ T.pl.t k := htk ▸ htIn0
    have hts : T.pl.t k ≤ s := htk ▸ hs
    have he : Real.exp 2 ≤ Real.exp 317 := Real.exp_le_exp.2 (by norm_num)
    have hN1 : Real.exp 317 ≤ T.pl.N 1 := hthr 1 le_rfl (by omega)
    have hNge : ∀ j, 1 ≤ j → j ≤ k + 1 → Real.exp 2 ≤ T.pl.N j :=
      fun j hj hjk ↦ he.trans (hthr j hj (by omega))
    obtain ⟨hb0, hb1'⟩ := hβall 1 le_rfl (by omega)
    obtain ⟨hCsv0, hCge'⟩ := hCge _ hb0 hb1'
    exact row12_Ljets_ring_s_ar_1_aux_excursionV7 T Cg Csv Cge k s hk ht0 hts hkin hpre hv1
        hvj hSL hbase hOm
      hBOK.normalisation hgrow hβall hN1 hNge hs2 hCsv0 hCge'

section NodeRowsIface
variable (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
  (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (b : RingBaseParams g)
  (ρ : ℝ) (hρ : 0 < ρ) (hf1 : ∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1) (Cr Cd E₀ Nrow : ℝ → ℝ)
  (hrows : BackgroundGaugeRowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr Nrow)
  (hκ : 0 < κc) (hCr : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cr β)

/-- The gauge floor of row 12, chosen from `row12_Ljets_ring`. -/
def row12Floor : ℝ → ℝ :=
  Classical.choose (row12_Ljets_ring g κc Pr K hK χ₀ hχ η b Cr E₀ Nrow hrows)

/-- The largest of the gauge floors of rows 11, 12 and 13. -/
def nodeRowsFloor : ℝ → ℝ := fun β ↦
  max (max (row11Floor g κc Pr K hK χ₀ hχ Cr Cd β) (row13Floor g κc Pr K hK χ₀ hχ Cr β))
    (max (row11Floor0 g Pr K hK χ₀ hχ Cr Cd β)
      (row12Floor g κc Pr K hK χ₀ hχ η b Cr E₀ Nrow hrows β))

open Classical in
/-- Frequency threshold of the node rows: the largest of the thresholds of rows 11, 12, 13, the base
node rows and the `C²` bridge, for a gauge `En` above `nodeRowsFloor`. -/
@[expose] def nodeRowsThr (En : ℝ → ℝ) : ℝ → ℝ := fun β ↦
  if h : ∀ β', 0 < β' → β' ≤ 1 / 80 →
    nodeRowsFloor g κc Pr K hK χ₀ hχ η b Cr Cd E₀ Nrow hrows β' ≤ En β' then
    max
        (max
          (max
            (Classical.choose (Classical.choose_spec (row11_Lnode_ring g κc Pr K hK χ₀ hχ Cr Cd) En
            (by exact fun β' h1 h2 ↦
              ((le_max_left _ _).trans (le_max_left _ _)).trans (h β' h1 h2))) β)
          (max (Classical.choose (row11_Lnode_parked_ring g κc Pr K hK χ₀ hχ Cr Cd En
            (by exact fun β' h1 h2 ↦
              ((le_max_left _ _).trans (le_max_right _ _)).trans (h β' h1 h2))) β)
            (Classical.choose (row11_C2_bridge_ring g κc Pr K hK χ₀ hχ Cr) β)))
        (Classical.choose (Classical.choose_spec (row13_growing_ring g κc Pr K hK χ₀ hχ Cr) En
            (by exact fun β' h1 h2 ↦
              ((le_max_right _ _).trans (le_max_left _ _)).trans (h β' h1 h2))) β))
      (max (Classical.choose (row11_Lnode0_exc_ring g κc Pr b η hη ρ hρ hf1 (excLetter En)))
        (max
          (Classical.choose (Classical.choose_spec
            (row12_Ljets_ring g κc Pr K hK χ₀ hχ η b Cr E₀ Nrow hrows)) β)
          (Classical.choose (olderBackground_C2_near_site g κc Pr K hK χ₀ hχ η b Cr) β)))
  else 0

/-- The threshold of the `C²` bridge is below `nodeRowsThr`. -/
private theorem nodeRowsThr_C2_bridge_le (En : ℝ → ℝ)
    (hEn : ∀ β', 0 < β' → β' ≤ 1 / 80 →
      nodeRowsFloor g κc Pr K hK χ₀ hχ η b Cr Cd E₀ Nrow hrows β' ≤ En β') (β : ℝ) :
    Classical.choose (row11_C2_bridge_ring g κc Pr K hK χ₀ hχ Cr) β ≤
      nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd E₀ Nrow hrows En β := by
  unfold nodeRowsThr
  rw [dite_eq_left hEn]
  exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
      (le_max_left _ _)

/-- The `C²` bridge above `nodeRowsThr`. -/
theorem nodeRows11_C2_spec (En : ℝ → ℝ)
    (hEn : ∀ β', 0 < β' → β' ≤ 1 / 80 →
      nodeRowsFloor g κc Pr K hK χ₀ hχ η b Cr Cd E₀ Nrow hrows β' ≤ En β') :
    ∀ (T : Tower.TowerData g κc Pr) (Cε : ℝ → ℝ) (k : ℕ) (s : ℝ), 1 ≤ k → T.pl.tIn k ≤ T.pl.t k →
    T.pl.tIn (k + 1) = T.pl.t k →
    T.pl.t k ≤ s →
    0 ≤ T.pl.t k → s - T.pl.t k ≤ 2 →
    (0 < (T.pl.P k).β ∧ (T.pl.P k).β ≤ 1 / 80) →
    (0 < (T.pl.P (k + 1)).β ∧ (T.pl.P (k + 1)).β ≤ 1 / 80) →
    nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd E₀ Nrow hrows En (T.pl.P k).β ≤ T.pl.N k →
    nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd E₀ Nrow hrows En (T.pl.P (k + 1)).β ≤
    T.pl.N (k + 1) →
    T.gaugeL Cr k ≤ T.pl.N k ^ ((T.pl.P k).β / 4) → T.gaugeL Cr (k + 1) ≤
      T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 4) →
    (T.pl.P k).psi0 ≤ 1 → T.pl.psi0 (k + 1) ≤ 1 →
    (∀ (R : Layer.NodeRecipeKin κc (T.pl.P k).M (T.nbg k s)), T.IsKinOnRing k s R →
      (∃ Kc : Layer.S4Const, Layer.RecipeHyp (T.pl.P k) R Kc (T.pl.N (k - 1)) (Cr (T.pl.P k).β)) →
      (∃ ε : ℝ, ε ≤ 1e-5 ∧ Layer.DressHyp R ε) →
      Tower.IsDualTransported (fun u ↦ (T.nbg k u).D u) (Icc (T.pl.tIn k) s) (T.pl.xi k) →
      T.StageSizesAtRing K hK χ₀ hχ Cr k s → (∀ u ∈ Icc (T.pl.tIn k) s, T.pl.H2m k u) →
      (∀ u ∈ Icc (T.pl.t k) s, T.conjFactor k u = Real.exp ((T.nbg k s).imu u)) →
      (∀ u ∈ Icc (T.pl.tIn k) s,
        ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N k ^ (-2 + 9 / 4 * (T.pl.P k).β)),
        DifferentiableAt ℝ (T.Vlt k u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt k u)) x ∧
        ‖fderiv ℝ (T.Vlt k u) x‖ ≤ 4 * T.gaugeL Cr k ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt k u)) x‖ ≤
          8 * T.gaugeL Cr k ^ 3) →
      (∀ u ∈ Icc (T.pl.t k) s, ‖T.nodeRel k u‖ ≤ T.pl.N k ^ (-2 + 9 / 4 * (T.pl.P k).β)) →
      T.NodeKinematics k s →
      (Real.exp 1 ≤ T.pl.N k ∧ 1 ≤ T.gaugeL Cr k ∧ 0 < T.pl.sigmaFlat k ∧
        1 ≤ T.pl.sigmaFlat k * T.pl.N k ∧
        0 < T.pl.psi0 k ∧ 0 < T.pl.psi0 (k + 1) ∧
        T.pl.sigmaFlat k ≤ 6 * T.pl.N k ^ ((T.pl.P k).β / 2) * T.gaugeL Cr k ^ 2 ∧
        (T.pl.psi0 k)⁻¹ ≤ T.gaugeL Cr k ∧
        (T.pl.psi0 (k + 1))⁻¹ ≤ T.pl.N k ^ ((T.pl.P k).β / 2) * T.gaugeL Cr k) →
      ∀ εT εN LO LI : ℝ, 0 ≤ εT → 0 ≤ εN → 0 ≤ LO → 0 ≤ LI →
        (∃ Dk : ℝ → (R2 →L[ℝ] R2), ∃ Ek : ℝ → (R2 →L[ℝ] R2), ∃ trk : ℝ → ℝ,
          (∀ u ∈ Icc (T.pl.t k) s, HasDerivWithinAt (T.pl.xi k)
            (-(ContinuousLinearMap.adjoint (Dk u)) (T.pl.xi k u)) (Icc (T.pl.t k) s) u) ∧
          (∀ u ∈ Icc (T.pl.t k) s, Dk u = (deriv T.pl.ψ u) • Tower.Jop +
            (trk u) • ContinuousLinearMap.id ℝ R2 +
            (∑ j ∈ Finset.range k, (T.conjFactor j u * T.pl.Omega j u) •
              ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T.pl.xi j u)))
                (Layer.perp (Tower.unitVec (T.pl.xi j u)))) + Ek u) ∧
          (∀ u ∈ Icc (T.pl.t k) s, ‖Ek u‖ * (s - T.pl.t k) ≤ 1 / 2) ∧
          (∀ u ∈ Icc (T.pl.t k) s, ‖fderiv ℝ (T.Vlt (k + 1) u) 0 - Dk u -
            (T.conjFactor k u * T.pl.Omega k u) • ContinuousLinearMap.smulRight
              (innerSL ℝ (Tower.unitVec (T.pl.xi k u)))
                (Layer.perp (Tower.unitVec (T.pl.xi k u)))‖ ≤ εT) ∧
          (∀ u ∈ Icc (T.pl.t k) s, |inner ℝ (Tower.unitVec (T.pl.xi k u))
            ((fderiv ℝ (T.Vlt (k + 1) u) 0 - Dk u -
            (T.conjFactor k u * T.pl.Omega k u) • ContinuousLinearMap.smulRight
              (innerSL ℝ (Tower.unitVec (T.pl.xi k u))) (Layer.perp (Tower.unitVec (T.pl.xi k u))))
            (Layer.perp (Tower.unitVec (T.pl.xi k u))))| ≤ εN) ∧
          (∀ u ∈ Icc (T.pl.t k) s, trk u = 0)) →
        εT * (s - T.pl.t k) * (T.pl.P k).gammaStar ≤ 1 / 2 →
        (∀ u ∈ Icc (T.pl.t k) s, (∑ j ∈ Finset.range k,
          |T.conjFactor j u * T.pl.Omega j u|) * (s - T.pl.t k) ≤ LO) →
        (∃ Λk : ℝ → ℝ, Λk (T.pl.t k) = 0 ∧ MonotoneOn Λk (Icc (T.pl.t k) s) ∧
          (∀ u ∈ Icc (T.pl.t k) s, HasDerivWithinAt Λk |T.conjFactor k u *
            T.pl.Omega k u| (Icc (T.pl.t k) s) u) ∧ Λk s ≤ LI) →
        LO ≤ 4 → LI ≤ 13 / (T.pl.P (k + 1)).psi0 →
        εN * (s - T.pl.t k) * (1 + LO + LI) * (T.pl.P k).gammaStar ≤ 1 / 16 →
        (∀ u ∈ Icc (T.pl.t k) s, (∑ j ∈ Finset.range k, |T.conjFactor j u * T.pl.Omega j u| *
          |inner ℝ (Tower.unitVec (T.pl.xi j u)) (Layer.perp (Tower.unitVec (T.pl.xi k u)))|) * (s -
              T.pl.t k) ≤ 1 / 4) →
        (∀ u ∈ Icc (T.pl.t k) s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.pl.xiN k u‖ ∧
              ‖T.pl.xiN k u‖ ≤ 6.5 / (T.pl.P k).psi0) →
      (∑ j ∈ Finset.range (k + 1), T.epsJRing Cε j * T.pl.sigmaFlat j) ≤ 5e-7 →
      (T.pl.tIn (k + 1) ≤ s →
        IntervalIntegrable (fun u ↦ |T.pl.Omega k u|) MeasureTheory.volume (T.pl.tIn (k + 1)) s ∧
        IntervalIntegrable (fun u ↦
          inner ℝ ((T.nbg k u).D u (T.xiHatPerp k u)) (T.xiHat k u) +
              inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHat k u)))
          MeasureTheory.volume (T.pl.tIn (k + 1)) s ∧
        (∫ u in (T.pl.tIn (k + 1))..s, (|T.pl.Omega k u| +
          |inner ℝ ((T.nbg k u).D u (T.xiHatPerp k u)) (T.xiHat k u) +
              inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHat k u))|))
            ≤ 20 / T.pl.psi0 (k + 1) ∧
        IntervalIntegrable (fun u ↦ inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHatPerp k u)))
          MeasureTheory.volume (T.pl.tIn (k + 1)) s ∧
        ContinuousOn (fun u ↦ inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHatPerp k u)))
              (Icc (T.pl.tIn (k + 1)) s) ∧
        (∫ u in (T.pl.tIn (k + 1))..s,
              |inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHatPerp k u))|) ≤ 0.9 ∧
        (∫ _ in (T.pl.tIn (k + 1))..s, ∑ j ∈ Finset.range (k + 1),
              T.epsJRing Cε j * T.pl.sigmaFlat j) ≤ 1e-6)) := by
  intro T Cε k s hk htk htin hts h0 hlen hβk hβk1 hN hN1
  exact Classical.choose_spec (row11_C2_bridge_ring g κc Pr K hK χ₀ hχ Cr) T Cε k s hk htk htin hts
      h0 hlen hβk hβk1
    ((nodeRowsThr_C2_bridge_le g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd
      E₀ Nrow hrows En hEn _).trans hN)
      ((nodeRowsThr_C2_bridge_le g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd
        E₀ Nrow hrows En hEn _).trans hN1)

/-- Row 11 above `nodeRowsThr`: a landed layer satisfies `Lnode` with gauge `En` under the row
hypotheses. -/
theorem nodeRows11_spec (En : ℝ → ℝ)
    (hEn : ∀ β', 0 < β' → β' ≤ 1 / 80 →
      nodeRowsFloor g κc Pr K hK χ₀ hχ η b Cr Cd E₀ Nrow hrows β' ≤ En β') :
    ∀ (T : Tower.TowerData g κc Pr) (Cg Cε : ℝ → ℝ) (k m : ℕ), 1 ≤ m → m + 1 ≤ k + 1 →
    ∀ (s : ℝ), T.pl.tIn m ≤ s →
    T.pl.tIn m ≤ T.pl.tIn (m + 1) → 0 ≤ T.pl.tIn (m + 1) →
    (0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80) →
    nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd E₀ Nrow hrows En (T.pl.P m).β ≤ T.pl.N m →
    nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd E₀ Nrow hrows En (T.pl.P (m + 1)).β ≤
    T.pl.N (m + 1) →
    (∀ β, Cr β ≤ Cg β) → T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4) →
    T.gaugeL Cg 1 ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 4) →
    (∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s)), T.IsKinOnRing m s R →
      (∃ Kc : Layer.S4Const, Layer.RecipeHyp (T.pl.P m) R Kc (T.pl.N (m - 1)) (Cr (T.pl.P m).β)) →
      (∃ ε : ℝ, ε ≤ 1e-5 ∧ Layer.DressHyp R ε) →
      Tower.IsDualTransported (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn m) s) (T.pl.xi m) →
      T.StageSizesAtRing K hK χ₀ hχ Cr m s → (∀ u ∈ Icc (T.pl.tIn m) s, T.pl.H2m m u) →
      ContinuousOn (fun u ↦ Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ u 0)
        (Icc (T.pl.tIn m) s) →
      (∀ u ∈ Icc (T.pl.tIn m) s,
        ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt m u)) x ∧
        ‖fderiv ℝ (T.Vlt m u) x‖ ≤ 4 * T.gaugeL Cr m ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m u)) x‖ ≤
          8 * T.gaugeL Cr m ^ 3) →
      (∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)) →
      T.NodeKinematics k s → (∀ u ∈ Icc (T.pl.tIn m) s, T.muBar u ≤ 7e-9) →
      (∀ u ∈ Icc 0 s, T.dTot 0 u ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1) →
      (T.pl.tIn (m + 1) ≤ s →
        ‖T.sepVec m (T.pl.tIn (m + 1))‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cd m ∧
        |inner ℝ (T.pl.xi m (T.pl.tIn (m + 1))) (T.sepVec m (T.pl.tIn (m + 1)))| ≤
            T.pl.N m ^ (-1 + (T.pl.P m).β) * T.gaugeL Cd m) →
      T.pl.t m ≤ T.pl.tIn (m + 1) → s - T.pl.tIn (m + 1) ≤ 2 →
      (Real.exp 1 ≤ T.pl.N m ∧ 1 ≤ T.gaugeL Cr m ∧ 0 < T.pl.sigmaFlat m ∧
            1 ≤ T.pl.sigmaFlat m * T.pl.N m ∧
        0 < T.pl.psi0 m ∧ 0 < T.pl.psi0 (m + 1) ∧
        T.pl.sigmaFlat m ≤ 6 * T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cr m ^ 2 ∧
            (T.pl.psi0 m)⁻¹ ≤ T.gaugeL Cr m ∧
        (T.pl.psi0 (m + 1))⁻¹ ≤ T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cr m) →
      (T.pl.tIn (m + 1) ≤ s →
        IntervalIntegrable (fun u ↦ |T.pl.Omega m u|) MeasureTheory.volume (T.pl.tIn (m + 1)) s ∧
        IntervalIntegrable (fun u ↦
          inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
            inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHat m u)))
          MeasureTheory.volume (T.pl.tIn (m + 1)) s ∧
        (∫ u in (T.pl.tIn (m + 1))..s, (|T.pl.Omega m u| +
          |inner ℝ ((T.nbg m u).D u (T.xiHatPerp m u)) (T.xiHat m u) +
              inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHat m u))|))
            ≤ 20 / T.pl.psi0 (m + 1) ∧
        IntervalIntegrable (fun u ↦ inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHatPerp m u)))
          MeasureTheory.volume (T.pl.tIn (m + 1)) s ∧
        ContinuousOn (fun u ↦ inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHatPerp m u)))
              (Icc (T.pl.tIn (m + 1)) s) ∧
        (∫ u in (T.pl.tIn (m + 1))..s,
              |inner ℝ (T.xiHatPerp m u) ((T.nbg m u).D u (T.xiHatPerp m u))|) ≤ 0.9 ∧
        (∫ _ in (T.pl.tIn (m + 1))..s, ∑ j ∈ Finset.range (m + 1),
              T.epsJRing Cε j * T.pl.sigmaFlat j) ≤ 1e-6) →
      (∀ u ∈ Icc (T.pl.tIn m) (T.pl.tIn (m + 1)), ‖T.nodeRel m u‖ ≤
              T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cd m) →
      (∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ‖T.nodeRel (m + 1) u‖ ≤ T.pl.N m ^ (-2 + 2 * T.betaL m)) →
      T.Lnode En m (T.pl.tIn m) s) := by
  intro T Cg Cε k m hm hmk s hs htt h0t hβ hN hN1
  have H1 : ∀ β', 0 < β' → β' ≤ 1 / 80 →
      Classical.choose (row11_Lnode_ring g κc Pr K hK χ₀ hχ Cr Cd) β' ≤ En β' :=
    fun β' h1 h2 ↦ ((le_max_left _ _).trans (le_max_left _ _)).trans (hEn β' h1 h2)
  have hthr : ∀ β, Classical.choose
      (Classical.choose_spec (row11_Lnode_ring g κc Pr K hK χ₀ hχ Cr Cd) En H1) β ≤
      nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd E₀ Nrow hrows En β := by
    intro β
    unfold nodeRowsThr
    rw [dite_eq_left hEn]
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  exact Classical.choose_spec
      (Classical.choose_spec (row11_Lnode_ring g κc Pr K hK χ₀ hχ Cr Cd) En H1) T Cg Cε k m hm hmk
      s hs htt h0t hβ
    ((hthr _).trans hN) ((hthr _).trans hN1)

/-- Row 11 for parked layers above `nodeRowsThr`. -/
theorem nodeRows11_parked_spec (En : ℝ → ℝ)
    (hEn : ∀ β', 0 < β' → β' ≤ 1 / 80 →
      nodeRowsFloor g κc Pr K hK χ₀ hχ η b Cr Cd E₀ Nrow hrows β' ≤ En β') :
    ∀ (T : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ) (k m : ℕ), 1 ≤ m → m + 1 ≤ k →
    ∀ (s : ℝ), T.pl.tIn m ≤ s →
    T.pl.tIn m ≤ T.pl.tIn (m + 1) → 0 ≤ T.pl.tIn (m + 1) →
    (0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80) →
    nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd E₀ Nrow hrows En (T.pl.P m).β ≤ T.pl.N m →
    nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd E₀ Nrow hrows En (T.pl.P (m + 1)).β ≤
    T.pl.N (m + 1) →
    (∀ β, Cr β ≤ Cg β) → T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4) →
    T.gaugeL Cg 1 ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 4) →
    (∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s)), T.IsKinOnRing m s R →
      (∃ Kc : Layer.S4Const, Layer.RecipeHyp (T.pl.P m) R Kc (T.pl.N (m - 1)) (Cr (T.pl.P m).β)) →
      (∃ ε : ℝ, ε ≤ 1e-5 ∧ Layer.DressHyp R ε) →
      Tower.IsDualTransported (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn m) s) (T.pl.xi m) →
      T.StageSizesAtRing K hK χ₀ hχ Cr m s → (∀ u ∈ Icc (T.pl.tIn m) s, T.pl.H2m m u) →
      ContinuousOn (fun u ↦ Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ u 0)
        (Icc (T.pl.tIn m) s) →
      (∀ u ∈ Icc (T.pl.tIn m) s,
        ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt m u)) x ∧
        ‖fderiv ℝ (T.Vlt m u) x‖ ≤ 4 * T.gaugeL Cr m ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m u)) x‖ ≤
          8 * T.gaugeL Cr m ^ 3) →
      (∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)) →
      T.NodeKinematics k s → (∀ u ∈ Icc (T.pl.tIn m) s, T.muBar u ≤ 7e-9) →
      (∀ u ∈ Icc 0 s, T.dTot 0 u ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1) →
      (T.pl.tIn (m + 1) ≤ s →
        ‖T.sepVec m (T.pl.tIn (m + 1))‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cd m ∧
        |inner ℝ (T.pl.xi m (T.pl.tIn (m + 1))) (T.sepVec m (T.pl.tIn (m + 1)))| ≤
            T.pl.N m ^ (-1 + (T.pl.P m).β) * T.gaugeL Cd m) →
      T.pl.t m ≤ T.pl.tIn (m + 1) → T.pl.t (m + 1) ≤ s → s - T.pl.tIn m ≤ 2 * Real.log (T.pl.N m) →
      (Real.exp 1 ≤ T.pl.N m ∧ 1 ≤ T.gaugeL Cr m ∧ 0 < T.pl.sigmaFlat m ∧
            1 ≤ T.pl.sigmaFlat m * T.pl.N m ∧ 0 < T.pl.psi0 m ∧
        T.pl.sigmaFlat m ≤ 6 * T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cr m ∧
            (T.pl.psi0 m)⁻¹ ≤ T.gaugeL Cr m) →
      (∀ r ∈ Icc (T.pl.tIn m) s, ∀ t' ∈ Icc (T.pl.tIn m) s,
        IsUnit (T.pl.Phi m r (T.pl.tIn m)) ∧
        T.pl.Phi m t' r = (T.pl.Phi m t' (T.pl.tIn m)).comp
            (Ring.inverse (T.pl.Phi m r (T.pl.tIn m)))) →
      (∀ u ∈ Icc (T.pl.tIn (m + 1)) s, |T.pl.Omega m u| ≤ 3.3 * T.pl.sigmaFlat m) →
      (∀ u ∈ Icc (T.pl.tIn m) (T.pl.tIn (m + 1)), ‖T.nodeRel m u‖ ≤
            T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL En m) →
      (∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ‖T.nodeRel (m + 1) u‖ ≤ T.pl.N m ^ (-2 + 2 * T.betaL m)) →
      T.Lnode En m (T.pl.tIn m) s) := by
  intro T Cg k m hm hmk s hs htt h0t hβ hN hN1
  have H1 : ∀ β', 0 < β' → β' ≤ 1 / 80 →
      |Cd β'| + 2 * |Cr β'| + |CshRingOf g K hK Pr β' (Cr β') χ₀ hχ| + 6 ≤ En β' :=
    fun β' h1 h2 ↦ ((le_max_left _ _).trans (le_max_right _ _)).trans (hEn β' h1 h2)
  have hthr : ∀ β, Classical.choose (row11_Lnode_parked_ring g κc Pr K hK χ₀ hχ Cr Cd En H1) β ≤
      nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd E₀ Nrow hrows En β := by
    intro β
    unfold nodeRowsThr
    rw [dite_eq_left hEn]
    exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
        (le_max_left _ _)
  exact Classical.choose_spec (row11_Lnode_parked_ring g κc Pr K hK χ₀ hχ Cr Cd En H1) T Cg k m hm
      hmk s hs htt h0t hβ
    ((hthr _).trans hN) ((hthr _).trans hN1)

/-- The base node rows above `nodeRowsThr`: the base node satisfies `Lnode0` with gauge
`excLetter En`. -/
theorem nodeRows0_spec (En : ℝ → ℝ)
    (hEn : ∀ β', 0 < β' → β' ≤ 1 / 80 →
      nodeRowsFloor g κc Pr K hK χ₀ hχ η b Cr Cd E₀ Nrow hrows β' ≤ En β') :
    ∀ (T : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ) (k : ℕ) (s : ℝ), 0 ≤ s →
    nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd E₀ Nrow hrows En (T.betaL 1) ≤ T.pl.N 1 →
    s ≤ 2 * Real.log (T.pl.N 1) →
    (∀ β, excLetter En β ≤ Cg β) → T.gaugeL Cg 1 ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 4) →
    T.BaseOKRing Cg b →
    T.SteerAlongRun η s → T.NodeKinematics k s →
    (∀ u ∈ Icc 0 s, HasDerivWithinAt T.pl.ψ (deriv T.pl.ψ u) (Icc 0 s) u ∧ |deriv T.pl.ψ u| ≤ 1) →
    (∀ u ∈ Icc 0 s, |T.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T.pl.base.A0)) →
    IntervalIntegrable (fun u ↦ ‖T.xcDot u‖) MeasureTheory.volume 0 s →
    T.pl.base.N0 ^ 2 ≤ T.pl.N 1 →
    (∀ u ∈ Icc 0 s, T.dTot 0 u ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (excLetter En) 1) →
    T.gaugeL En 1 ≤ T.gaugeL (excLetter En) 1 → Real.log (T.pl.N 1) ^ 2 ≤
      T.gaugeL (excLetter En) 1 →
    ((∀ u ∈ Icc (T.pl.tIn 1) s, ‖T.nodeRel 1 u‖ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL En 1) →
      T.Lnode0 (excLetter En) 0 s) := by
  intro T Cg k s hs hthr hsL
  have hspec := Classical.choose_spec (row11_Lnode0_exc_ring g κc Pr b η hη ρ hρ hf1 (excLetter En))
  have hthr0 : Classical.choose (row11_Lnode0_exc_ring g κc Pr b η hη ρ hρ hf1 (excLetter En)) ≤
      T.pl.N 1 := by
    refine le_trans ?_ hthr
    unfold nodeRowsThr
    rw [dite_eq_left hEn]
    exact (le_max_left _ _).trans (le_max_right _ _)
  exact hspec T Cg En k s hs hthr0 hsL

/-- Row 12 above `nodeRowsThr`: jet bounds of the layers and the excursion bound of the centre. -/
theorem nodeRows12_spec (En : ℝ → ℝ)
    (hEn : ∀ β', 0 < β' → β' ≤ 1 / 80 →
      nodeRowsFloor g κc Pr K hK χ₀ hχ η b Cr Cd E₀ Nrow hrows β' ≤ En β')
    (Cge Csv : ℝ → ℝ) (hEe : ∀ β', 0 < β' → β' ≤ 1 / 80 → 0 ≤ Csv β' ∧ Csv β' + 16 ≤ Cge β') :
    ∀ (T : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ) (k m : ℕ), m + 1 ≤ k + 1 →
    ∀ (s : ℝ), T.pl.tIn (m + 1) ≤ s →
    T.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cr Cg Nrow b k (m + 1) s →
    (∀ j, 1 ≤ j → j ≤ k + 1 → T.gaugeL Cg j ≤ T.pl.N j ^ ((T.pl.P j).β / 4)) →
    (∀ j, 1 ≤ j → j ≤ m + 1 →
      nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd E₀ Nrow hrows En
      (T.pl.P j).β ≤ T.pl.N j) →
    (∀ j, 1 ≤ j → j ≤ m → ∀ u ∈ Icc (T.pl.tIn j) s,
      ∃ R : Layer.NodeRecipeKin κc (T.pl.P j).M (T.nbg j u), T.IsKinOnRing j u R) →
    (∀ j, 1 ≤ j → j ≤ m → ∀ u ∈ Icc (T.pl.t j) s, T.StageSizesAtRing K hK χ₀ hχ Cr j u) →
    (∀ j, 1 ≤ j → j ≤ m → T.Lnode Cg j (T.pl.tIn j) s) → T.Lnode0 Cg 0 s →
    (1 ≤ m + 1 → ∀ u ∈ Icc (T.pl.tIn (m + 1)) s,
      ∃ R : Layer.NodeRecipeKin κc (T.pl.P (m + 1)).M (T.nbg (m + 1) u),
      T.IsKinOnRing (m + 1) u R ∧ ∃ γ P Te C₂ : ℝ,
        (∀ t ∈ Icc (T.pl.tIn (m + 1)) u, Layer.hnorm ((R.Xt t).homog 2) ≤
          C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2) ∧
        C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2 ≤ T.gaugeL E₀ (m + 1)) →
    (∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ∀ n ≤ (T.pl.P (m + 1)).M,
      ‖iteratedFDeriv ℝ n (T.GamFlat (m + 1) u) 0‖ ≤ 2 ^ n * T.gaugeL Cr (m + 1) ^ (n + 1) ∧
      ‖iteratedFDeriv ℝ n (T.Wlt (m + 1) u) 0‖ ≤ 2 ^ n * T.gaugeL Cr (m + 1) ^ (n + 1) ∧
      (1 ≤ n → ∀ i : Fin 2, ‖iteratedFDeriv ℝ n (fun x ↦ T.Vtil (m + 1) u x i) 0‖ ≤
        2 ^ n * T.gaugeL Cr (m + 1) ^ (n + 1)) ∧
      (∀ i : Fin 2, |T.Vtil (m + 1) u 0 i| ≤ T.gaugeL Cr (m + 1) +
        2 * Real.log (T.pl.N (m + 1)) ^ 2)) →
    (∀ j, 1 ≤ j → j ≤ k + 1 → 0 < (T.pl.P j).β ∧ (T.pl.P j).β ≤ 1 / 80) → T.NodeKinematics k s →
    (m = k → 1 ≤ k → T.pl.t k < s →
      (∀ u ∈ Icc 0 (T.pl.t k), ‖T.xcDot u‖ ≤ 12 * (T.pl.N 1 ^ (T.betaL 1 / 2) * T.gaugeL Csv 1) *
        T.pl.N 1 ^ (-2 + 3 / 2 * T.betaL 1)) ∧
      (∀ u ∈ Icc (T.pl.t k) s,
        ‖T.pl.uL 1 u 0‖ ≤ 6 * (T.pl.N 1 ^ (T.betaL 1 / 2) * T.gaugeL Csv 1) * T.pl.N 1 ^
          (-2 + 3 / 2 * T.betaL 1)) ∧
      (∀ j, 2 ≤ j → j ≤ k + 1 → ∀ u ∈ Icc (T.pl.t k) s,
        ‖T.pl.uL j u 0‖ ≤ T.pl.N j ^ (-2 + 4 * T.betaL j) * T.gaugeL Cg j) ∧
      (∃ Kb : ℝ, 0 ≤ Kb ∧ Kb ≤ Real.log (T.pl.N 1) ^ 2 ∧ ∀ u ∈ Icc 0 s,
        ‖T.pl.uL 0 u 0‖ ≤ Kb * |T.pl.Om0 u| * |T.basePhaseOff u| ∧
        inner ℝ (T.pl.xiN 0 u) (T.pl.uL 0 u 0) = 0) ∧
      (∀ u ∈ Icc 0 s, |T.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T.pl.base.A0)) ∧
      (∀ j, 1 ≤ j → j ≤ k → T.pl.N j ^ 2 ≤ T.pl.N (j + 1)) ∧
      s ≤ 2 * Real.log (T.pl.N 1)) →
    T.Ljets En (m + 1) (T.pl.tIn (m + 1)) s ∧
      (m = k → 1 ≤ k → T.pl.t k < s → ∀ u ∈ Icc 0 s, T.dTot 0 u ≤
        T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cge 1) := by
  intro T Cg k m hmk s hs hRA hSL hthr
  have hE :=
    Classical.choose_spec (Classical.choose_spec
        (row12_Ljets_ring g κc Pr K hK χ₀ hχ η b Cr E₀ Nrow hrows))
  have hthr' : ∀ j, 1 ≤ j → j ≤ m + 1 →
      Classical.choose (Classical.choose_spec
        (row12_Ljets_ring g κc Pr K hK χ₀ hχ η b Cr E₀ Nrow hrows))
        (T.pl.P j).β ≤ T.pl.N j := by
    intro j hj1 hj
    have h := hthr j hj1 hj
    unfold nodeRowsThr at h
    rw [dite_eq_left hEn] at h
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) h
  exact hE T Cg En Cge Csv k m (fun β' h1 h2 ↦
      ((le_max_right _ _).trans (le_max_right _ _)).trans (hEn β' h1 h2)) hEe hmk s hs hRA hSL hthr'

end NodeRowsIface
end Tower
end EulerBlowup.Ring
