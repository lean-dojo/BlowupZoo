/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.Strain
import PDE.FDeriv.PartialDeriv.WithinExtension

public import EulerBlowup.Layer.Phase.NodeKinematics

/-!
# The nonlinear part and the transport remainder of the ring phase

We finish the proof of Lemma 4.3 on the ring: the nonlinear part of the phase is small near the node
(`phase_nonlinear_part_small`), so the phase satisfies the ring phase hypotheses
(`phaseHypRing_phase`), and its transport remainder `RX` is a polynomial of high order
(`RX_poly`) with small `C^i` norms near the node (`exists_cnormOn_RX_le`). The proofs compare the
sup norm `Layer.hnorm` of a polynomial on the unit ball with its coefficients, and `amp_check`
matches the planar coefficients of the packet with the recipe. The node backgrounds, the
kinematics `NodeRecipeKin` and the first parts of Lemma 4.3 are in
`EulerBlowup.Layer.Phase.NodeKinematics`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

/-- On the unit ball a polynomial of degree `M` is at most `(M + 1) ^ 2` times its coefficient norm.
-/
private theorem abs_poly_eval_le_mul_norm {M : ℕ} (G : Analysis.Poly M) (x : R2) (hx : ‖x‖ ≤ 1) :
    |Analysis.Poly.eval G x| ≤ ((M : ℝ) + 1) ^ 2 * ‖G‖ := by
  have hx0 : |x 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans hx
  have hx1 : |x 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 1).trans hx
  unfold Analysis.Poly.eval
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ ij : Analysis.Idx M, |G ij * (x 0) ^ (ij.val.1 : ℕ) * (x 1) ^ (ij.val.2 : ℕ) /
      ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))| ≤ ‖G‖ := by
    intro ij
    have hf : (1 : ℝ) ≤ (Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ) := by
      have h1 : (1 : ℝ) ≤ Nat.factorial ij.val.1 := by exact_mod_cast Nat.factorial_pos _
      have h2 : (1 : ℝ) ≤ Nat.factorial ij.val.2 := by exact_mod_cast Nat.factorial_pos _
      nlinarith
    have hfpos : (0 : ℝ) < (Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 :
        ℝ) := by linarith
    rw [abs_div, abs_of_pos hfpos, div_le_iff₀ hfpos, abs_mul, abs_mul, abs_pow, abs_pow]
    have ha : |x 0| ^ (ij.val.1 : ℕ) ≤ 1 := pow_le_one₀ (abs_nonneg _) hx0
    have hb : |x 1| ^ (ij.val.2 : ℕ) ≤ 1 := pow_le_one₀ (abs_nonneg _) hx1
    have hG : |G ij| ≤ ‖G‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm G ij
    calc |G ij| * |x 0| ^ (ij.val.1 : ℕ) * |x 1| ^ (ij.val.2 : ℕ) ≤ ‖G‖ * 1 * 1 := by
          gcongr
      _ ≤ ‖G‖ * ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ)) := by
          nlinarith [norm_nonneg G]
  have hcard : (Fintype.card (Analysis.Idx M) : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by
    have h1 : Fintype.card (Analysis.Idx M) ≤ (M + 1) ^ 2 := by
      calc Fintype.card (Analysis.Idx M) ≤ Fintype.card (Fin (M + 1) × Fin (M + 1)) :=
            Fintype.card_subtype_le _
        _ = (M + 1) ^ 2 := by simp [pow_two]
    exact_mod_cast h1
  calc ∑ ij : Analysis.Idx M, |G ij * (x 0) ^ (ij.val.1 : ℕ) * (x 1) ^ (ij.val.2 : ℕ) /
        ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))|
      ≤ ∑ _ij : Analysis.Idx M, ‖G‖ := Finset.sum_le_sum fun ij _ ↦ hterm ij
    _ = Fintype.card (Analysis.Idx M) * ‖G‖ := by simp
    _ ≤ ((M : ℝ) + 1) ^ 2 * ‖G‖ := by gcongr

/-- A polynomial is bounded on the closed unit ball. -/
private theorem bddAbove_abs_poly_eval {M : ℕ} (G : Analysis.Poly M) :
    BddAbove ((fun x ↦ |Analysis.Poly.eval G x|) '' Metric.closedBall (0 : R2) 1) := by
  refine ⟨((M : ℝ) + 1) ^ 2 * ‖G‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact abs_poly_eval_le_mul_norm G x (by simpa using hx)

/-- On the unit ball a polynomial is at most its sup norm `Layer.hnorm`. -/
theorem abs_poly_eval_le_hnorm {M : ℕ} (G : Analysis.Poly M) (x : R2) (hx : ‖x‖ ≤ 1) :
    |Analysis.Poly.eval G x| ≤ Layer.hnorm G :=
  le_csSup (bddAbove_abs_poly_eval G) ⟨x, by simpa using hx, rfl⟩

/-- The sup norm `Layer.hnorm` of a polynomial is nonnegative. -/
theorem hnorm_nonneg {M : ℕ} (G : Analysis.Poly M) : 0 ≤ Layer.hnorm G :=
  Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _)

/-- Evaluation of polynomials is linear. -/
private theorem poly_eval_sub_and_smul {M : ℕ} (G G' : Analysis.Poly M) (c : ℝ) (x : R2) :
    Analysis.Poly.eval (G - G') x = Analysis.Poly.eval G x - Analysis.Poly.eval G' x ∧
      Analysis.Poly.eval (c • G) x = c * Analysis.Poly.eval G x := by
  unfold Analysis.Poly.eval
  constructor
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [Pi.sub_apply]; ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul]; ring

/-- The sup norm is Lipschitz in the coefficients with constant `(M + 1) ^ 2`. -/
private theorem hnorm_le_hnorm_add_dist {M : ℕ} (G G' : Analysis.Poly M) :
    Layer.hnorm G ≤ Layer.hnorm G' + ((M : ℝ) + 1) ^ 2 * dist G G' := by
  unfold Layer.hnorm
  refine Real.sSup_le ?_ (by have := hnorm_nonneg G'; unfold Layer.hnorm at this; positivity)
  rintro _ ⟨x, hx, rfl⟩
  change |Analysis.Poly.eval G x| ≤ _
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  have h1 := abs_poly_eval_le_hnorm G' x hx'
  have h2 := abs_poly_eval_le_mul_norm (G - G') x hx'
  have h3 : Analysis.Poly.eval G x = Analysis.Poly.eval G' x + Analysis.Poly.eval (G - G') x := by
    rw [(poly_eval_sub_and_smul G G' 0 x).1]; ring
  rw [h3, dist_eq_norm]
  unfold Layer.hnorm at h1
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The sup norm is continuous on the space of polynomials of degree `M`. -/
private theorem continuous_hnorm (M : ℕ) :
    Continuous (fun G : Analysis.Poly M ↦ Layer.hnorm G) :=
  (LipschitzWith.of_le_add_mul' (((M : ℝ) + 1) ^ 2) (hnorm_le_hnorm_add_dist (M := M))).continuous

/-- The sup norm is absolutely homogeneous, up to inequality. -/
private theorem hnorm_smul_le {M : ℕ} (G : Analysis.Poly M) (c : ℝ) :
    Layer.hnorm (c • G) ≤ |c| * Layer.hnorm G := by
  unfold Layer.hnorm
  refine Real.sSup_le ?_ (by have := hnorm_nonneg G; unfold Layer.hnorm at this; positivity)
  rintro _ ⟨x, hx, rfl⟩
  change |Analysis.Poly.eval (c • G) x| ≤ _
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  rw [(poly_eval_sub_and_smul G G c x).2, abs_mul]
  have := abs_poly_eval_le_hnorm G x hx'
  unfold Layer.hnorm at this
  gcongr

/-- A polynomial with sup norm zero on the unit ball is zero. -/
private theorem eq_zero_of_hnorm_eq_zero {M : ℕ} (G : Analysis.Poly M)
    (h : Layer.hnorm G = 0) : G = 0 := by
  have hz : ∀ x ∈ Metric.ball (0 : R2) 1, Analysis.Poly.eval G x = 0 := by
    intro x hx
    have hx' : ‖x‖ ≤ 1 := by rw [mem_ball_zero_iff] at hx; exact hx.le
    have := abs_poly_eval_le_hnorm G x hx'
    rw [h] at this
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have hev : Analysis.Poly.eval G =ᶠ[𝓝 (0 : R2)] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)) hz
  have hjet : Analysis.jet M (Analysis.Poly.eval G) = 0 := by
    funext ij
    simp only [Analysis.jet, Pi.zero_apply]
    unfold Analysis.mixedPartial
    have h1 : ∀ w : List (Fin 2), iteratedPartialDeriv w (Analysis.Poly.eval G) 0 =
        iteratedPartialDeriv w (fun _ : R2 ↦ (0 : ℝ)) 0 := fun w ↦
      (Filter.EventuallyEq.iteratedPartialDeriv hev w).eq_of_nhds
    rw [h1]
    have hc : ∀ w : List (Fin 2), iteratedPartialDeriv w (fun _ : R2 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      intro w
      induction w with
      | nil => rfl
      | cons i w ih =>
          change (fun y ↦ fderiv ℝ (iteratedPartialDeriv w fun _ ↦ (0 : ℝ)) y (e i)) = _
          rw [ih]; funext y; simp
    rw [hc]
  rw [← Analysis.D3_1_jet_eval M G, hjet]

/-- On homogeneous polynomials of a fixed degree the coefficient norm is at most a constant times
the sup norm. -/
private theorem exists_norm_le_mul_hnorm_of_homogeneous (M n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ G :
    Analysis.Poly M,
    (∀ ij : Analysis.Idx M, (ij.val.1 : ℕ) + ij.val.2 ≠ n → G ij =
        0) → ‖G‖ ≤ C * Layer.hnorm G := by
  set W : Set (Analysis.Poly M) :=
    {G | ∀ ij : Analysis.Idx M, (ij.val.1 : ℕ) + ij.val.2 ≠ n → G ij = 0} with hW
  have hWc : IsClosed W := by
    have : W = ⋂ ij : Analysis.Idx M,
        {G : Analysis.Poly M | (ij.val.1 : ℕ) + ij.val.2 ≠ n → G ij = 0} := by
      ext G; simp [hW]
    rw [this]
    refine isClosed_iInter fun ij ↦ ?_
    by_cases hij : (ij.val.1 : ℕ) + ij.val.2 = n
    · have : {G : Analysis.Poly M | (ij.val.1 : ℕ) + ij.val.2 ≠ n → G ij = 0} = Set.univ := by grind
      rw [this]; exact isClosed_univ
    · have : {G : Analysis.Poly M | (ij.val.1 : ℕ) + ij.val.2 ≠ n → G ij = 0} =
          {G | G ij = 0} := by grind
      rw [this]
      exact isClosed_eq (continuous_apply ij) continuous_const
  set S : Set (Analysis.Poly M) := W ∩ Metric.sphere 0 1 with hS
  have hSc : IsCompact S := (isCompact_sphere (0 : Analysis.Poly M) 1).inter_left hWc
  have hsm : ∀ G ∈ W, ∀ c : ℝ, c • G ∈ W := by
    intro G hG c ij hij
    rw [Pi.smul_apply, hG ij hij, smul_zero]
  by_cases hne : S.Nonempty
  · obtain ⟨G₀, hG₀S, hmin⟩ := hSc.exists_isMinOn hne (continuous_hnorm M).continuousOn
    have hG₀1 : ‖G₀‖ = 1 := by simpa [hS] using hG₀S.2
    have hm0 : 0 < Layer.hnorm G₀ := by
      rcases (hnorm_nonneg G₀).lt_or_eq with h | h
      · exact h
      · exfalso
        have := eq_zero_of_hnorm_eq_zero G₀ h.symm
        rw [this, norm_zero] at hG₀1
        exact zero_ne_one hG₀1
    refine ⟨(Layer.hnorm G₀)⁻¹, by positivity, fun G hG ↦ ?_⟩
    by_cases hG0 : G = 0
    · rw [hG0, norm_zero]
      exact mul_nonneg (by positivity) (hnorm_nonneg _)
    have hn0 : 0 < ‖G‖ := norm_pos_iff.mpr hG0
    have hu : ‖G‖⁻¹ • G ∈ S := ⟨hsm G hG _, by simp [norm_smul, inv_mul_cancel₀ hn0.ne']⟩
    have h1 : Layer.hnorm G₀ ≤ Layer.hnorm (‖G‖⁻¹ • G) := hmin hu
    have h2 := hnorm_smul_le G ‖G‖⁻¹
    rw [abs_of_pos (inv_pos.mpr hn0)] at h2
    rw [← div_eq_inv_mul, le_div_iff₀ hm0]
    calc ‖G‖ * Layer.hnorm G₀ ≤ ‖G‖ * (‖G‖⁻¹ * Layer.hnorm G) := by gcongr; exact h1.trans h2
      _ = Layer.hnorm G := by field_simp
  · refine ⟨0, le_rfl, fun G hG ↦ ?_⟩
    by_cases hG0 : G = 0
    · rw [hG0, norm_zero, zero_mul]
    · exfalso
      have hn0 : 0 < ‖G‖ := norm_pos_iff.mpr hG0
      exact hne ⟨‖G‖⁻¹ • G, hsm G hG _, by simp [norm_smul, inv_mul_cancel₀ hn0.ne']⟩

/-- Each coefficient of a polynomial is at most a constant times the sup norm of its homogeneous
part of that degree. -/
private theorem exists_abs_coeff_le_mul_hnorm_homog (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Analysis.Poly M) (ij : Analysis.Idx M),
    |G ij| ≤ C * Layer.hnorm (G.homog ((ij.val.1 : ℕ) + ij.val.2)) := by
  choose C hC using fun n ↦ exists_norm_le_mul_hnorm_of_homogeneous M n
  refine ⟨∑ n ∈ Finset.range (M + 1), C n, Finset.sum_nonneg fun n _ ↦ (hC n).1, fun G ij ↦ ?_⟩
  set n : ℕ := (ij.val.1 : ℕ) + ij.val.2 with hn
  have hH : ∀ ab : Analysis.Idx M, (ab.val.1 : ℕ) + ab.val.2 ≠ n → G.homog n ab = 0 := by
    intro ab hab; simp [Analysis.Poly.homog, hab]
  have h1 := (hC n).2 (G.homog n) hH
  have h2 : |G ij| = |G.homog n ij| := by simp [Analysis.Poly.homog, hn]
  have h3 : |G.homog n ij| ≤ ‖G.homog n‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (G.homog n) ij
  have h4 : C n ≤ ∑ m ∈ Finset.range (M + 1), C m :=
    Finset.single_le_sum (f := C) (fun m _ ↦ (hC m).1) (Finset.mem_range.mpr (by omega))
  rw [h2]
  calc |G.homog n ij| ≤ ‖G.homog n‖ := h3
    _ ≤ C n * Layer.hnorm (G.homog n) := h1
    _ ≤ (∑ m ∈ Finset.range (M + 1), C m) * Layer.hnorm (G.homog n) :=
        mul_le_mul_of_nonneg_right h4 (hnorm_nonneg _)

/-- Derivatives on the ball of radius `2 ℓ'` of the part of a polynomial beyond degree 1 are at most
an explicit constant in `M` times `A ℓ' ^ max (2 - (p + q)) 0`, when the coefficients of degree at
least 1 are at most `A`. -/
theorem abs_mixedPartial_beyond_linear_le {M : ℕ} (G : Analysis.Poly M) (A ℓ' : ℝ) (hA : 0 ≤ A)
    (hℓ : 0 < ℓ') (hℓ1 : ℓ' ≤ 1)
    (hG : ∀ ij : Analysis.Idx M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 → |G ij| ≤ A)
    (p q : ℕ) (x : R2) (hx : ‖x‖ ≤ 2 * ℓ') :
    |Analysis.mixedPartial p q (fun y ↦ ∑ ij : Analysis.Idx M,
        (if (ij.val.1 : ℕ) + ij.val.2 ≤ 1 then 0 else
        G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            Analysis.monom ij.val.1 ij.val.2 y) x| ≤
      ((M : ℝ) + 1) ^ 2 * (A * ((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) *
        ℓ' ^ (max (2 - (p + q)) 0) := by
  have hfun : (fun y ↦ ∑ ij : Analysis.Idx M, (if (ij.val.1 : ℕ) + ij.val.2 ≤ 1 then 0 else
      G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
          Analysis.monom ij.val.1 ij.val.2 y) =
      fun y ↦ ∑ ij : Analysis.Idx M, (if (ij.val.1 : ℕ) + ij.val.2 < 2 then 0 else
        G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            Analysis.monom ij.val.1 ij.val.2 y := by
    norm_num
  rw [hfun]
  exact Layer.abs_mixedPartial_high_part_le G A ℓ' hA hℓ hℓ1 2
      (fun ij h ↦ hG ij (by omega)) p q x hx

/-- Lemma 4.3 on the ring, the nonlinear part: on the ball of radius `2 ℓ'` the phase minus its
linear Taylor polynomial has `C^j` norm at most `C (γ (1 + T) P) ^ e ℓ' ^ max (2 - j) 0`, and its
gradient moves by at most `C (γ (1 + T) P) ^ e ℓ'`. -/
private theorem phase_nonlinear_part_small : ∀ M : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∃ e : ℕ,
    ∀ (κ : ℝ) (g : RingGeom) (B : NodeBackground g) (R : NodeRecipeKin κ M B) (γ P T : ℝ),
      KinBoundsHypRing R γ P T →
    ∀ t ∈ Icc B.tIn B.τ, ∀ ℓ' : ℝ, 0 < ℓ' → ℓ' ≤ 1 →
      (∀ j ≤ M + 2, Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j
          (fun x ↦ R.X t x - Analysis.taylorTrunc 1 (R.X t) x) ≤
            ENNReal.ofReal (C * (γ * (1 + T) * P) ^ e * ℓ' ^ (max (2 - j) 0))) ∧
      (∀ x ∈ Metric.ball (0 : R2) (2 * ℓ'),
          ‖fderiv ℝ (R.X t) x - fderiv ℝ (R.X t) 0‖ ≤ C * (γ * (1 + T) * P) ^ e * ℓ') := by
  intro M
  obtain ⟨C0, hC0pos, hC0⟩ := exists_hnorm_Xt_homog_le M
  obtain ⟨CN, hCN0, hCN⟩ := exists_abs_coeff_le_mul_hnorm_homog M
  set Cmax : ℝ := (∑ n ∈ Finset.range (M + 1), C0 n) + 1
  have hCsum0 : 0 ≤ ∑ n ∈ Finset.range (M + 1), C0 n := Finset.sum_nonneg fun n _ ↦ hC0pos n
  have hCmax1 : 1 ≤ Cmax := by linarith
  set K0 : ℝ := ((M : ℝ) + 1) ^ 2 * (((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M)
    with hK0
  have hK01 : 1 ≤ K0 := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    have h2 : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := one_le_pow₀ h1
    have h3 : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ (M + 2) := one_le_pow₀ h1
    have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    rw [hK0]
    exact one_le_mul_of_one_le_of_one_le h2
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h3) h4)
  have hCN1 : 1 ≤ CN + 1 := by linarith
  refine ⟨2 * K0 * (CN + 1) * Cmax, ?_, M ^ 2, ?_⟩
  · have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK01 hCN1) hCmax1
    nlinarith
  intro κ g B R γ P T hL t ht ℓ' hℓ hℓ1
  have hB := hL.wf
  have hγ1 := hL.one_le_γ
  have hP1 := hL.one_le_P
  have hT0 : 0 ≤ T := by linarith [hL.era, hB.tIn_lt]
  set G := R.Xt t
  set A : ℝ := (CN + 1) * Cmax * (γ * (1 + T) * P) ^ (M ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hcoef : ∀ ij : Analysis.Idx M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 → |G ij| ≤ A := by
    intro ij h1
    refine (hCN G ij).trans ?_
    set n : ℕ := (ij.val.1 : ℕ) + ij.val.2
    have hnM : n ≤ M := ij.property
    have hh := hC0 κ g B R γ P T hL t ht n hnM
    have hc1 : C0 n ≤ Cmax := by
      have hsingle : C0 n ≤ ∑ m ∈ Finset.range (M + 1), C0 m :=
        Finset.single_le_sum (f := C0) (fun m _ ↦ hC0pos m) (Finset.mem_range.mpr (by omega))
      linarith
    have hnM2 : n ≤ M ^ 2 := by nlinarith
    have hn2 : n ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hnM 2
    have h2 : γ ^ (n ^ 2) ≤ γ ^ (M ^ 2) := pow_le_pow_right₀ hγ1 hn2
    have h3 : (1 + T) ^ n ≤ (1 + T) ^ (M ^ 2) := pow_le_pow_right₀ (by linarith) hnM2
    have h4 : P ^ n ≤ P ^ (M ^ 2) := pow_le_pow_right₀ hP1 hnM2
    have hh0 : 0 ≤ Layer.hnorm (G.homog n) := hnorm_nonneg _
    calc CN * Layer.hnorm (G.homog n) ≤ (CN + 1) * Layer.hnorm (G.homog n) := by nlinarith
      _ ≤ (CN + 1) * (C0 n * γ ^ (n ^ 2) * (1 + T) ^ n * P ^ n) := by gcongr
      _ ≤ (CN + 1) * (Cmax * γ ^ (M ^ 2) * (1 + T) ^ (M ^ 2) * P ^ (M ^ 2)) := by gcongr
      _ = A := by rw [hA, mul_pow, mul_pow]; ring
  set c : Analysis.Idx M → ℝ := fun ij ↦ if (ij.val.1 : ℕ) + ij.val.2 ≤ 1 then 0 else
      G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))
  have hRf : (fun x ↦ R.X t x - Analysis.taylorTrunc 1 (R.X t) x) =
      fun x ↦ ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 x := by
    funext x
    exact Layer.poly_eval_sub_taylorTrunc_one G x
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
      ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 x) :=
    ContDiff.sum fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  have hpt : ∀ (p q : ℕ), p + q ≤ M + 2 → ∀ x : R2, ‖x‖ ≤ 2 * ℓ' →
      |Analysis.mixedPartial p q (fun y ↦ ∑ ij : Analysis.Idx M,
          c ij * Analysis.monom ij.val.1 ij.val.2 y) x| ≤
        K0 * A * ℓ' ^ (max (2 - (p + q)) 0) := by
    intro p q hpq x hx
    have := abs_mixedPartial_beyond_linear_le G A ℓ' hA0 hℓ hℓ1 hcoef p q x hx
    rw [hK0]
    calc _ ≤ _ := this
      _ = _ := by ring
  constructor
  · intro j hj
    rw [hRf]
    apply Analysis.cnormOn_le_of_forall
    intro w hw x hx
    have hxn : ‖x‖ ≤ 2 * ℓ' := by
      have : dist x 0 < 2 * ℓ' := hx
      rw [dist_zero_right] at this
      exact this.le
    have hk : ContDiff ℝ (w.length : ℕ) (fun y ↦
        ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 y) :=
      hsmooth.of_le (by exact_mod_cast le_top)
    rw [Analysis.iterPartial_eq_mixedPartial hk w le_rfl]
    have hcnt := PDE.count_zero_add_count_one w
    refine (hpt (w.count 0) (w.count 1) (by omega) x hxn).trans ?_
    have hexp : ℓ' ^ (max (2 - (w.count 0 + w.count 1)) 0) ≤ ℓ' ^ (max (2 - j) 0) :=
      pow_le_pow_of_le_one hℓ.le hℓ1 (by omega)
    calc K0 * A * ℓ' ^ (max (2 - (w.count 0 + w.count 1)) 0)
        ≤ K0 * A * ℓ' ^ (max (2 - j) 0) := by gcongr
      _ ≤ 2 * K0 * (CN + 1) * Cmax * (γ * (1 + T) * P) ^ (M ^ 2) * ℓ' ^ (max (2 - j) 0) := by
          rw [hA]
          have : 0 ≤ K0 * ((CN + 1) * Cmax * (γ * (1 + T) * P) ^ (M ^ 2)) * ℓ' ^
              (max (2 - j) 0) := by
            positivity
          nlinarith
  · intro x hx
    have hxn : ‖x‖ ≤ 2 * ℓ' := by
      have : dist x 0 < 2 * ℓ' := hx
      rw [dist_zero_right] at this
      exact this.le
    change ‖fderiv ℝ (Analysis.Poly.eval G) x - fderiv ℝ (Analysis.Poly.eval G) 0‖ ≤ _
    have hD : Differentiable ℝ (Analysis.Poly.eval G) := Analysis.R10_propagator_aux1 G
    have hDT : Differentiable ℝ (Analysis.taylorTrunc 1 (Analysis.Poly.eval G)) := by
      rw [Analysis.taylorTrunc_eq_sum_monom]
      exact Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦
        (Analysis.monom_differentiable _ _).const_mul _
    have hRf' : (fun y ↦ Analysis.Poly.eval G y - Analysis.taylorTrunc 1 (Analysis.Poly.eval G) y) =
        fun y ↦ ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 y := by cas
    have hsub : fderiv ℝ (Analysis.Poly.eval G) x - fderiv ℝ (Analysis.Poly.eval G) 0 =
        fderiv ℝ (fun y ↦ ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 y) x := by
      rw [← hRf', fderiv_fun_sub (hD x) (hDT x), Layer.fderiv_taylorTrunc_one_poly G x]
    rw [hsub]
    refine (BoussinesqBlowup.norm_le_abs_apply_e_add _).trans ?_
    have h0 := hpt 1 0 (by omega) x hxn
    have h1 := hpt 0 1 (by omega) x hxn
    have e0 : fderiv ℝ (fun y ↦ ∑ ij : Analysis.Idx M,
        c ij * Analysis.monom ij.val.1 ij.val.2 y) x (e 0) =
        Analysis.mixedPartial 1 0 (fun y ↦
          ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 y) x := rfl
    have e1 : fderiv ℝ (fun y ↦ ∑ ij : Analysis.Idx M,
        c ij * Analysis.monom ij.val.1 ij.val.2 y) x (e 1) =
        Analysis.mixedPartial 0 1 (fun y ↦
          ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 y) x := rfl
    rw [e0, e1]
    have hmax : max (2 - (1 + 0)) 0 = 1 := by norm_num
    have hmax' : max (2 - (0 + 1)) 0 = 1 := by norm_num
    rw [hmax, pow_one] at h0
    rw [hmax', pow_one] at h1
    calc _ ≤ K0 * A * ℓ' + K0 * A * ℓ' := add_le_add h0 h1
      _ = 2 * K0 * (CN + 1) * Cmax * (γ * (1 + T) * P) ^ (M ^ 2) * ℓ' := by rw [hA]; ring

/-- The gradient size of the phase at the node is the norm of the normalised wave vector. -/
theorem gradSize_X_zero {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (t : ℝ) : gradSize (R.X t) 0 = ‖R.xiN t‖ := by
  unfold gradSize
  have h : R.X t = Analysis.Poly.eval (R.Xt t) := rfl
  rw [h, Layer.fderiv_poly_eval_zero, LinearIsometryEquiv.norm_map]
  rfl

/-- The phase satisfies the ring phase hypotheses `PhaseHypRing` with constant `C (γ (1 + T) P) ^ e`
on every ball of radius `ℓ' ≤ 1`, when the normalised wave vector stays between `2 ^ (-1/2)` and
`γ'`. -/
theorem phaseHypRing_phase : ∀ M : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∃ e : ℕ,
    ∀ (κ : ℝ) (g : RingGeom) (B : NodeBackground g) (R : NodeRecipeKin κ M B) (γ P T : ℝ),
      KinBoundsHypRing R γ P T →
    ∀ γ' : ℝ, (∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ ∧ ‖R.xiN t‖ ≤ γ') →
    ∀ t ∈ Icc B.tIn B.τ, ∀ ℓ' : ℝ, 0 < ℓ' → ℓ' ≤ 1 →
      PhaseHypRing (R.X t) M γ' (C * (γ * (1 + T) * P) ^ e) ℓ' := by
  intro M
  obtain ⟨C, hC1, e', hmain⟩ := phase_nonlinear_part_small M
  refine ⟨C, hC1, e', ?_⟩
  intro κ g B R γ P T hL γ' hst t ht ℓ' hℓ hℓ1
  obtain ⟨hnl, hgd⟩ := hmain κ g B R γ P T hL t ht ℓ' hℓ hℓ1
  refine ⟨X_apply_zero R hL.wf t ht, ⟨R.Xt t, fun x ↦ rfl⟩, ?_, ?_, hnl, hgd⟩
  · rw [gradSize_X_zero]; exact (hst t ht).1
  · rw [gradSize_X_zero]; exact (hst t ht).2

/-- Index bookkeeping for a nonzero term of the transport remainder: the velocity jet indices are
ordered and the phase index has the degree needed for the derivative to be nonzero. -/
private theorem advect_term_indices (M : ℕ) (V : R2 → R2) (G : Analysis.Poly M)
    (k : Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M)
    (hk : ((if ((k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ)) then
      Analysis.vjet V k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) / ((Nat.factorial (k.2.1.2 : ℕ) : ℝ) *
        (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ)) else 0) *
    (G k.2.2 / ((Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) * (Nat.factorial (k.2.2.val.2 : ℕ) : ℝ))) *
    (if k.1 = 0 then ((k.2.2.val.1 : ℕ) : ℝ) else ((k.2.2.val.2 : ℕ) : ℝ))) ≠ 0) :
    (k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ) ∧ (k.1 = 0 → 1 ≤ (k.2.2.val.1 : ℕ)) ∧
    (k.1 ≠ 0 → 1 ≤ (k.2.2.val.2 : ℕ)) := by
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hk)
  have h3 := right_ne_zero_of_mul hk
  refine ⟨?_, ?_, ?_⟩
  · by_contra hji
    exact h1 (by rw [ite_eq_right hji])
  · intro hm
    by_contra ha
    apply h3
    rw [ite_eq_left hm]
    have : (k.2.2.val.1 : ℕ) = 0 := by omega
    simp [this]
  · intro hm
    by_contra hb
    apply h3
    rw [ite_eq_right hm]
    have : (k.2.2.val.2 : ℕ) = 0 := by omega
    simp [this]

/-- Degree bookkeeping for a term of the transport remainder: the degree of the product monomial is
the sum of the two degrees minus one. -/
theorem advect_term_degree (M : ℕ) (V : R2 → R2) (G : Analysis.Poly M)
    (k : Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M)
    (hk : ((if ((k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ)) then
      Analysis.vjet V k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) / ((Nat.factorial (k.2.1.2 : ℕ) : ℝ) *
        (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ)) else 0) *
    (G k.2.2 / ((Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) * (Nat.factorial (k.2.2.val.2 : ℕ) : ℝ))) *
    (if k.1 = 0 then ((k.2.2.val.1 : ℕ) : ℝ) else ((k.2.2.val.2 : ℕ) : ℝ))) ≠ 0) :
    (if k.1 = 0 then (k.2.1.2 : ℕ) + ((k.2.2.val.1 : ℕ) - 1) else (k.2.1.2 : ℕ) + (k.2.2.val.1 :
        ℕ)) +
      (if k.1 =
        0 then
        ((k.2.1.1 : ℕ) - k.2.1.2) +
         (k.2.2.val.2 : ℕ) else ((k.2.1.1 : ℕ) - k.2.1.2) + ((k.2.2.val.2 : ℕ) - 1)) ≤ 2 * M - 1 ∧
      (if k.1 = 0 then (k.2.1.2 : ℕ) + ((k.2.2.val.1 : ℕ) - 1) else (k.2.1.2 : ℕ) + (k.2.2.val.1 :
          ℕ)) +
        (if k.1 =
          0 then
          ((k.2.1.1 : ℕ) - k.2.1.2) +
           (k.2.2.val.2 : ℕ) else ((k.2.1.1 : ℕ) - k.2.1.2) + ((k.2.2.val.2 : ℕ) - 1)) + 1 =
        (k.2.1.1 : ℕ) + ((k.2.2.val.1 : ℕ) + k.2.2.val.2) := by
  obtain ⟨hji, ha, hb⟩ := advect_term_indices M V G k hk
  have habM : (k.2.2.val.1 : ℕ) + k.2.2.val.2 ≤ M := k.2.2.property
  by_cases hm : k.1 = 0
  · have ha1 := ha hm
    simp only [hm, ite_true]
    exact ⟨by omega, by omega⟩
  · have hb1 := hb hm
    simp only [hm, ite_false]
    exact ⟨by omega, by omega⟩

/-- The transport remainder `RX` of the phase is a polynomial of degree at most `2 M - 1` with no
terms of degree at most `M`. -/
theorem RX_poly {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) :
    ∀ t ∈ Icc B.tIn B.τ,
      ∃ G : Analysis.Poly (2 * M - 1), (∀ n ≤ M, G.homog n = 0) ∧
      ∀ x, R.RX t x = Analysis.Poly.eval G x := by
  intro t _
  set V := B.U t
  set G := R.Xt t
  set C : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℝ :=
    fun k ↦
        ((if ((k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ)) then
          Analysis.vjet V k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) /
              ((Nat.factorial (k.2.1.2 : ℕ) : ℝ) *
            (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ)) else 0) *
        (G k.2.2 / ((Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) * (Nat.factorial (k.2.2.val.2 : ℕ) :
            ℝ))) *
        (if k.1 = 0 then ((k.2.2.val.1 : ℕ) : ℝ) else ((k.2.2.val.2 : ℕ) : ℝ)))
  set Pf : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℕ :=
    fun k ↦
        (if k.1 = 0 then (k.2.1.2 : ℕ) + ((k.2.2.val.1 : ℕ) - 1) else (k.2.1.2 : ℕ) + (k.2.2.val.1
            : ℕ))
  set Qf : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℕ :=
    fun k ↦
        (if k.1 =
          0 then
          ((k.2.1.1 : ℕ) - k.2.1.2) +
           (k.2.2.val.2 : ℕ) else ((k.2.1.1 : ℕ) - k.2.1.2) + ((k.2.2.val.2 : ℕ) - 1))
  have hfacts : ∀ k, C k ≠ 0 → Pf k + Qf k ≤ 2 * M - 1 := fun k hk ↦
    (advect_term_degree M V G k hk).1
  have hF : advect (Analysis.taylorTruncVec M V) (Analysis.Poly.eval G) =
      fun x ↦ ∑ k, C k * Analysis.monom (Pf k) (Qf k) x := by
    funext x
    exact Layer.advect_taylorTruncVec_eq_sum M V G x
  set C' : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℝ :=
    fun k ↦ if Pf k + Qf k ≤ M then 0 else C k with hC'
  have hRX : ∀ x, R.RX t x = ∑ k, C' k * Analysis.monom (Pf k) (Qf k) x := by
    intro x
    change advect (Analysis.taylorTruncVec M V) (Analysis.Poly.eval G) x -
      Analysis.taylorTrunc M (advect (Analysis.taylorTruncVec M V) (Analysis.Poly.eval G)) x = _
    rw [hF, Analysis.LA8_aux1 M _ _ (fun _ _ ↦ Analysis.const_mul_monom_contDiff _ _ _)]
    simp only [Analysis.LA8_aux2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hC']
    split_ifs <;> ring
  have hC'z : ∀ k, C' k ≠ 0 → C k ≠ 0 ∧ M < Pf k + Qf k := by grind
  refine ⟨Analysis.jet (2 * M - 1) (R.RX t), ?_, ?_⟩
  · intro n hn
    funext idx
    simp only [Analysis.Poly.homog, Pi.zero_apply]
    split_ifs with hidx
    swap
    · rfl
    simp only [Analysis.jet]
    have hfun : R.RX t = fun x ↦ ∑ k, C' k * Analysis.monom (Pf k) (Qf k) x := funext hRX
    rw [hfun, Analysis.mixedPartial_finset_sum _ _ (fun _ _ ↦
        Analysis.const_mul_monom_contDiff _ _ _)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Analysis.mixedPartial_const_mul_monom_zero]
    split_ifs with heq
    · have : C' k = 0 := by
        by_contra hne
        have := (hC'z k hne).2
        omega
      rw [this]; ring
    · rfl
  · intro x
    rw [Analysis.D3_1_eval_jet]
    have hfun : R.RX t = fun x ↦ ∑ k, C' k * Analysis.monom (Pf k) (Qf k) x := funext hRX
    rw [hfun, Analysis.taylorTrunc_sum_monom (2 * M - 1) _ _ _ _ (fun k _ ↦ ?_)]
    by_cases hk : C' k = 0
    · exact Or.inr hk
    · exact Or.inl (hfacts k (hC'z k hk).1)

/-- Lemma 4.3 on the ring, the remainder: on the ball of radius `2 ℓ'` the `C^i` norm of `RX` is at
most `C (γ (1 + T) P) ^ e ℓ' ^ (M + 1 - i)`. -/
theorem exists_cnormOn_RX_le : ∀ M : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∃ e : ℕ,
    ∀ (κ : ℝ) (g : RingGeom) (B : NodeBackground g) (R : NodeRecipeKin κ M B) (γ P T : ℝ),
      KinBoundsHypRing R γ P T →
    ∀ t ∈ Icc B.tIn B.τ, ∀ ℓ' : ℝ, 0 < ℓ' → ℓ' ≤ 1 → ∀ i : ℕ,
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) i (R.RX t) ≤
        ENNReal.ofReal (C * (γ * (1 + T) * P) ^ e * ℓ' ^ ((M : ℤ) + 1 - i)) := by
  intro M
  obtain ⟨C0, hC0pos, hC0⟩ := exists_hnorm_Xt_homog_le M
  obtain ⟨CN, hCN0, hCN⟩ := exists_abs_coeff_le_mul_hnorm_homog M
  set Cmax : ℝ := (∑ n ∈ Finset.range (M + 1), C0 n) + 1
  have hCsum0 : 0 ≤ ∑ n ∈ Finset.range (M + 1), C0 n := Finset.sum_nonneg fun n _ ↦ hC0pos n
  have hCmax1 : 1 ≤ Cmax := by linarith
  have hCN1 : 1 ≤ CN + 1 := by linarith
  set Nι : ℝ := (Fintype.card (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) : ℝ) with hNι
  set K1 : ℝ := ((M : ℝ) + 1) * ((2 * (M : ℝ)) + 1) ^ (2 * M) * ((2 * (M : ℝ)) + 1) ^
      (2 * M) * 2 ^ (2 * M)
    with hK1
  have hK1_1 : 1 ≤ K1 := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    have h2 : (1 : ℝ) ≤ ((2 * (M : ℝ)) + 1) ^ (2 * M) :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
    have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * M) := one_le_pow₀ (by norm_num)
    rw [hK1]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h1 h2) h2) h4
  have : Nonempty (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) :=
    ⟨(0, (0, 0), ⟨(0, 0), by simp⟩)⟩
  have hNι1 : 1 ≤ Nι := by
    rw [hNι]
    have : 0 < Fintype.card (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) :=
      Fintype.card_pos
    exact_mod_cast this
  refine ⟨Nι * K1 * ((CN + 1) * Cmax), ?_, M ^ 2 + 1, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hNι1 hK1_1)
      (one_le_mul_of_one_le_of_one_le hCN1 hCmax1)
  intro κ g B R γ P T hL t ht ℓ' hℓ hℓ1 i
  have hB := hL.wf
  have hγ1 := hL.one_le_γ
  have hP1 := hL.one_le_P
  have hT0 : 0 ≤ T := by linarith [hL.era, hB.tIn_lt]
  set V := B.U t
  set G := R.Xt t
  set A : ℝ := (CN + 1) * Cmax * (γ * (1 + T) * P) ^ (M ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hcoef : ∀ ij : Analysis.Idx M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 → |G ij| ≤ A := by
    intro ij h1
    refine (hCN G ij).trans ?_
    set n : ℕ := (ij.val.1 : ℕ) + ij.val.2
    have hnM : n ≤ M := ij.property
    have hh := hC0 κ g B R γ P T hL t ht n hnM
    have hc1 : C0 n ≤ Cmax := by
      have hsingle : C0 n ≤ ∑ m ∈ Finset.range (M + 1), C0 m :=
        Finset.single_le_sum (f := C0) (fun m _ ↦ hC0pos m) (Finset.mem_range.mpr (by omega))
      linarith
    have hnM2 : n ≤ M ^ 2 := by nlinarith
    have hn2 : n ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hnM 2
    have h2 : γ ^ (n ^ 2) ≤ γ ^ (M ^ 2) := pow_le_pow_right₀ hγ1 hn2
    have h3 : (1 + T) ^ n ≤ (1 + T) ^ (M ^ 2) := pow_le_pow_right₀ (by linarith) hnM2
    have h4 : P ^ n ≤ P ^ (M ^ 2) := pow_le_pow_right₀ hP1 hnM2
    have hh0 : 0 ≤ Layer.hnorm (G.homog n) := hnorm_nonneg _
    calc CN * Layer.hnorm (G.homog n) ≤ (CN + 1) * Layer.hnorm (G.homog n) := by nlinarith
      _ ≤ (CN + 1) * (C0 n * γ ^ (n ^ 2) * (1 + T) ^ n * P ^ n) := by gcongr
      _ ≤ (CN + 1) * (Cmax * γ ^ (M ^ 2) * (1 + T) ^ (M ^ 2) * P ^ (M ^ 2)) := by gcongr
      _ = A := by rw [hA, mul_pow, mul_pow]; ring
  set C : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℝ :=
    fun k ↦
        ((if ((k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ)) then
          Analysis.vjet V k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) /
              ((Nat.factorial (k.2.1.2 : ℕ) : ℝ) *
            (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ)) else 0) *
        (G k.2.2 / ((Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) * (Nat.factorial (k.2.2.val.2 : ℕ) :
            ℝ))) *
        (if k.1 = 0 then ((k.2.2.val.1 : ℕ) : ℝ) else ((k.2.2.val.2 : ℕ) : ℝ))) with hC
  set Pf : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℕ :=
    fun k ↦
        (if k.1 = 0 then (k.2.1.2 : ℕ) + ((k.2.2.val.1 : ℕ) - 1) else (k.2.1.2 : ℕ) + (k.2.2.val.1
            : ℕ))
  set Qf : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℕ :=
    fun k ↦
        (if k.1 =
          0 then
          ((k.2.1.1 : ℕ) - k.2.1.2) +
           (k.2.2.val.2 : ℕ) else ((k.2.1.1 : ℕ) - k.2.1.2) + ((k.2.2.val.2 : ℕ) - 1))
  have hF : advect (Analysis.taylorTruncVec M V) (Analysis.Poly.eval G) =
      fun x ↦ ∑ k, C k * Analysis.monom (Pf k) (Qf k) x := by
    funext x
    exact Layer.advect_taylorTruncVec_eq_sum M V G x
  set C' : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℝ :=
    fun k ↦ if Pf k + Qf k ≤ M then 0 else C k with hC'
  have hRX : R.RX t = fun x ↦ ∑ k, C' k * Analysis.monom (Pf k) (Qf k) x := by
    funext x
    change advect (Analysis.taylorTruncVec M V) (Analysis.Poly.eval G) x -
      Analysis.taylorTrunc M (advect (Analysis.taylorTruncVec M V) (Analysis.Poly.eval G)) x = _
    rw [hF, Analysis.LA8_aux1 M _ _ (fun _ _ ↦ Analysis.const_mul_monom_contDiff _ _ _)]
    simp only [Analysis.LA8_aux2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hC']
    split_ifs <;> ring
  have hc : ∀ k, C' k ≠ 0 → |C' k| ≤ P * A * ((M : ℝ) + 1) ∧ M < Pf k + Qf k ∧
      Pf k + Qf k ≤ 2 * M := by
    intro k hk
    have hk' : C k ≠ 0 ∧ M < Pf k + Qf k := by grind
    obtain ⟨hCk, hdeg⟩ := hk'
    obtain ⟨_, hsum⟩ := advect_term_degree M V G k hCk
    have hsum' : Pf k + Qf k + 1 = (k.2.1.1 : ℕ) + ((k.2.2.val.1 : ℕ) + k.2.2.val.2) := hsum
    obtain ⟨hji, _, _⟩ := advect_term_indices M V G k hCk
    have habM : (k.2.2.val.1 : ℕ) + k.2.2.val.2 ≤ M := k.2.2.property
    have hval : C' k = C k := by simp only [hC']; rw [ite_eq_right (by omega)]
    refine ⟨?_, hdeg, by omega⟩
    rw [hval]
    have hi2 : 2 ≤ (k.2.1.1 : ℕ) := by omega
    have hab2 : 1 ≤ (k.2.2.val.1 : ℕ) + k.2.2.val.2 := by omega
    have hU : |(if ((k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ)) then
        Analysis.vjet V k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) / ((Nat.factorial (k.2.1.2 : ℕ) : ℝ) *
          (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ)) else 0)| ≤ P := by
      rw [ite_eq_left hji, abs_div]
      have hfac : (1 : ℝ) ≤ (Nat.factorial (k.2.1.2 : ℕ) : ℝ) *
          (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ) := by
        have h1 : (1 : ℝ) ≤ Nat.factorial (k.2.1.2 : ℕ) := by exact_mod_cast Nat.factorial_pos _
        have h2 : (1 : ℝ) ≤ Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) := by
          exact_mod_cast Nat.factorial_pos _
        nlinarith
      rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hfac)]
      refine (div_le_self (abs_nonneg _) hfac).trans ?_
      exact hL.gaugeJet t ht k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) (by omega) (by omega)
    have hGb : |(G k.2.2 / ((Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) *
        (Nat.factorial (k.2.2.val.2 : ℕ) : ℝ)))| ≤ A := by
      rw [abs_div]
      have hfac : (1 : ℝ) ≤ (Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) *
          (Nat.factorial (k.2.2.val.2 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ Nat.factorial (k.2.2.val.1 : ℕ) := by exact_mod_cast Nat.factorial_pos _
        have h2 : (1 : ℝ) ≤ Nat.factorial (k.2.2.val.2 : ℕ) := by exact_mod_cast Nat.factorial_pos _
        nlinarith
      rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hfac)]
      refine (div_le_self (abs_nonneg _) hfac).trans ?_
      exact hcoef k.2.2 hab2
    have hfacb : |(if k.1 = 0 then ((k.2.2.val.1 : ℕ) : ℝ) else ((k.2.2.val.2 : ℕ) : ℝ))| ≤
        (M : ℝ) + 1 := by
      split_ifs
      · rw [Nat.abs_cast]
        have : ((k.2.2.val.1 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : (k.2.2.val.1 : ℕ) ≤ M)
        linarith
      · rw [Nat.abs_cast]
        have : ((k.2.2.val.2 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : (k.2.2.val.2 : ℕ) ≤ M)
        linarith
    simp only [hC]
    rw [abs_mul, abs_mul]
    have hP0 : 0 ≤ P := by linarith
    exact mul_le_mul (mul_le_mul hU hGb (abs_nonneg _) hP0) hfacb (abs_nonneg _) (by positivity)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ k, C' k * Analysis.monom (Pf k) (Qf k) x) :=
    ContDiff.sum fun k _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  rw [hRX]
  apply Analysis.cnormOn_le_of_forall
  intro w hw x hx
  have hxn : ‖x‖ ≤ 2 * ℓ' := by
    have : dist x 0 < 2 * ℓ' := hx
    rw [dist_zero_right] at this
    exact this.le
  have hk : ContDiff ℝ (w.length : ℕ) (fun y ↦ ∑ k, C' k * Analysis.monom (Pf k) (Qf k) y) :=
    hsmooth.of_le (by exact_mod_cast le_top)
  rw [Analysis.iterPartial_eq_mixedPartial hk w le_rfl]
  have hcnt := PDE.count_zero_add_count_one w
  have hKc : 0 ≤ P * A * ((M : ℝ) + 1) := by positivity
  refine (Layer.abs_mixedPartial_sum_monom_le C' Pf Qf M (P * A * ((M : ℝ) + 1)) ℓ' hKc hℓ hℓ1 hc
    (w.count 0) (w.count 1) x hxn).trans ?_
  have hexp : ℓ' ^ ((M : ℤ) + 1 - (w.length : ℕ)) ≤ ℓ' ^ ((M : ℤ) + 1 - i) :=
    zpow_le_zpow_right_of_le_one₀ hℓ hℓ1 (by omega)
  have hPA : P * A ≤ (CN + 1) * Cmax * (γ * (1 + T) * P) ^ (M ^ 2 + 1) := by
    have hP0 : 0 ≤ P := by linarith
    have h1 : P ≤ γ * (1 + T) * P :=
      le_mul_of_one_le_left hP0 (one_le_mul_of_one_le_of_one_le hγ1 (by linarith))
    calc P * A = A * P := mul_comm _ _
      _ ≤ A * (γ * (1 + T) * P) := mul_le_mul_of_nonneg_left h1 hA0
      _ = (CN + 1) * Cmax * (γ * (1 + T) * P) ^ (M ^ 2 + 1) := by rw [hA, pow_succ]; ring
  calc (Fintype.card (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) : ℝ) *
        (P * A * ((M : ℝ) + 1) * ((2 * (M : ℝ)) + 1) ^ (2 * M) * ((2 * (M : ℝ)) + 1) ^
          (2 * M) * 2 ^ (2 * M)) *
        ℓ' ^ ((M : ℤ) + 1 - (w.count 0 + w.count 1 : ℕ))
      = Nι * K1 * (P * A) * ℓ' ^ ((M : ℤ) + 1 - (w.length : ℕ)) := by rw [hNι, hK1, ← hcnt]; ring
    _ ≤ Nι * K1 * ((CN + 1) * Cmax * (γ * (1 + T) * P) ^ (M ^ 2 + 1)) * ℓ' ^ ((M : ℤ) + 1 - i) := by
        have : 0 ≤ Nι * K1 := by positivity
        have : 0 ≤ ℓ' ^ ((M : ℤ) + 1 - (w.length : ℕ)) := (zpow_pos hℓ _).le
        gcongr
    _ = Nι * K1 * ((CN + 1) * Cmax) * (γ * (1 + T) * P) ^ (M ^ 2 + 1) * ℓ' ^
        ((M : ℤ) + 1 - i) := by ring

/-- The planar coefficients of the packet match the recipe: `p_l(ξ, G) ν l = σ a0` and
`q_l(ξ) / (ν l) = σ b0` for a nonzero wave vector. -/
theorem amp_check {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ M B)
    (hκ : 0 < κ) (hA : 0 < B.Aflat) (N : ℝ) (hN : 0 < N) (l : ℕ) (hl : 1 ≤ l) (t : ℝ)
    (hξ : R.xiN t ≠ 0) :
    Layer.pCoef l (R.xi N t) (B.G t) * (B.nu κ N * l) = B.sigma κ * R.a0 t ∧
      Layer.qCoef κ l (R.xi N t) / (B.nu κ N * l) = B.sigma κ * R.b0 t := by
  have hsA : Real.sqrt (κ * B.Aflat) = Real.sqrt κ * Real.sqrt B.Aflat := Real.sqrt_mul hκ.le _
  have hsd : Real.sqrt (κ / B.Aflat) = Real.sqrt κ / Real.sqrt B.Aflat := Real.sqrt_div hκ.le _
  have hk : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have ha : Real.sqrt B.Aflat ^ 2 = B.Aflat := Real.sq_sqrt hA.le
  have hxi : R.xi N t = N • R.xiN t := rfl
  constructor
  · unfold Layer.pCoef Layer.Background.nu Layer.Background.sigma NodeRecipeKin.a0 Layer.aCoef
    rw [hxi, smul_smul, Tower.frame2D_facts_aux_perp_smul, real_inner_smul_left, norm_smul,
        Real.norm_eq_abs,
      abs_of_pos (by positivity), hsA, hsd]
    have : R.xiN t = Layer.xiN R.Xt t := rfl
    rw [← this]
    field_simp
    rw [ha]
  · unfold Layer.qCoef Layer.Background.nu Layer.Background.sigma NodeRecipeKin.b0 Layer.bCoef
    rw [hxi, smul_smul, PiLp.smul_apply, smul_eq_mul, hsA, hsd]
    have : R.xiN t = Layer.xiN R.Xt t := rfl
    rw [← this]
    field_simp
    rw [hk]
    ring

end Layer
end Ring
end EulerBlowup
