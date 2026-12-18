/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.PresentationCalculus

public import BoussinesqBlowup.Layer.Iteration.Envelope.TransportTorque

/-!
# The envelope and source bounds

Bounds the quadratic row of the vorticity error (`exists_cnorm_ftOm_quad_le`) and turns the envelope
bound of the pieces so far into the source bound `SrcBoundAt` with its extra factor `N ^ (-3β)`
(`exists_srcBoundAt_of_envBound`), and back through the coefficients of an evolved presentation
(`exists_envBoundAt_of_srcBound`). Induction on the piece index gives the envelope bound
`exists_envBoundAt` and the source bound `exists_srcBoundAt` for every piece. The definition of
`SrcBoundAt` and the transport and torque rows are in
`BoussinesqBlowup.Layer.Iteration.Envelope.TransportTorque`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Layer

open PDE
variable {κ : ℝ} {M : ℕ} {B : Background}

/-- `EnvHyp` of a coefficient function `P.g l s t` passes to `P.coef l s t`, which agrees with it or
vanishes. -/
private theorem exists_cnorm_ftOm_quad_le_auxEcoef (P : Analysis.Pres) (l : ℕ) (s : Fin 2) (t : ℝ)
    {ℓ' G lam Nl : ℝ} {imax : ℕ}
    (h : EnvHyp (P.g l s t) ℓ' G lam Nl imax) : EnvHyp (P.coef l s t) ℓ' G lam Nl imax := by
  rcases Analysis.coef_eq_g_or_eq_zero P l s t with hc | hc <;> rw [hc]
  · exact h
  · exact envHyp_mono (envHyp_zero h) h.G0_nonneg le_rfl

/-- `EnvHyp` for the vorticity coefficients of a finite sum of presentations, with the sum of the
sizes. -/
private theorem exists_cnorm_ftOm_quad_le_auxEsum (F : ℕ → Pres2) (l : ℕ) (s : Fin 2) (t : ℝ)
    {ℓ' lam Nl : ℝ} {imax : ℕ}
    (Gf : ℕ → ℝ) {g0 : R2 → ℝ} {G0 : ℝ} (h0 : EnvHyp g0 ℓ' G0 lam Nl imax)
    (hF : ∀ i, EnvHyp ((F i).om.g l s t) ℓ' (Gf i) lam Nl imax) :
    ∀ n, EnvHyp ((Pres2.sum F n).om.g l s t) ℓ' (∑ i ∈ Finset.range n, Gf i) lam Nl imax
  | 0 => by
      change EnvHyp (fun _ : R2 ↦ (0 : ℝ)) ℓ' (∑ i ∈ Finset.range 0, Gf i) lam Nl imax
      simp only [Finset.range_zero, Finset.sum_empty]
      exact envHyp_zero h0
  | n + 1 => by
      have ih := exists_cnorm_ftOm_quad_le_auxEsum F l s t Gf h0 hF n
      have e : (Pres2.sum F (n + 1)).om.g l s t =
          fun x ↦ (Pres2.sum F n).om.coef l s t x + (F n).om.coef l s t x := rfl
      rw [e, Finset.sum_range_succ]
      exact envHyp_add (exists_cnorm_ftOm_quad_le_auxEcoef _ l s t ih)
        (exists_cnorm_ftOm_quad_le_auxEcoef _ l s t (hF n))

/-- `omToTrig` preserves envelope hypotheses that hold on both slots of a harmonic. -/
theorem envHyp_omToTrig (S : Analysis.Pres) (l : ℕ) (t : ℝ) {ℓ' G lam Nl : ℝ} {imax : ℕ}
    (h : ∀ s : Fin 2, EnvHyp (S.g l s t) ℓ' G lam Nl imax) :
      ∀ s : Fin 2, EnvHyp ((omToTrig S).g l s t) ℓ' G lam Nl imax := by
  intro s
  by_cases hs : s = 0
  · have : (omToTrig S).g l s t = fun x ↦ -S.g l 1 t x := by funext x; simp [omToTrig, hs]
    rw [this]; exact envHyp_neg (h 1)
  · have : (omToTrig S).g l s t = S.g l 0 t := by funext x; simp [omToTrig, hs]
    rw [this]; exact h 0

/-- A finite sum of presentations whose vorticity vanishes on harmonic 0 has vorticity vanishing on
harmonic 0. -/
theorem pres2_sum_om_harmonic_zero (F : ℕ → Pres2) (t : ℝ)
    (h : ∀ i (s : Fin 2), (F i).om.g 0 s t = fun _ ↦ 0) :
    ∀ n (s : Fin 2), (Pres2.sum F n).om.g 0 s t = fun _ ↦ 0
  | 0, s => rfl
  | n + 1, s => by
      funext x
      change (Pres2.sum F n).om.coef 0 s t x + (F n).om.coef 0 s t x = 0
      have h1 : (Pres2.sum F n).om.coef 0 s t x = 0 := by
        rcases Analysis.coef_eq_g_or_eq_zero (Pres2.sum F n).om 0 s t with hc | hc
        · rw [hc, pres2_sum_om_harmonic_zero F t h n s]
        · rw [hc]
      have h2 : (F n).om.coef 0 s t x = 0 := by
        rcases Analysis.coef_eq_g_or_eq_zero (F n).om 0 s t with hc | hc
        · rw [hc, h n s]
        · rw [hc]
      rw [h1, h2, add_zero]

/-- The `C^m` norm of a coefficient of a sum of presentations is at most the sum of the norms. -/
theorem cnorm_pres_add_coef_le (P Q : Analysis.Pres) (l : ℕ) (s : Fin 2) (t : ℝ) (m : ℕ)
    (hP : ContDiff ℝ m (P.g l s t)) (hQ : ContDiff ℝ m (Q.g l s t)) :
    Analysis.cnorm m ((Analysis.Pres.add P Q).g l s t) ≤ Analysis.cnorm m (P.g l s t) +
      Analysis.cnorm m (Q.g l s t) := by
  obtain ⟨hPl, hPs⟩ := Analysis.cnorm_coef_le P l s t m
  obtain ⟨hQl, hQs⟩ := Analysis.cnorm_coef_le Q l s t m
  exact (Analysis.cnorm_add_le (hPs hP) (hQs hQ)).trans (add_le_add hPl hQl)

/-- `√(κ/A) ≤ L` when `0 < κ ≤ L`, `A ≥ 1` and `L ≥ 1`. -/
theorem sqrt_div_le_of_le {κ A L : ℝ} (hk0 : 0 < κ) (hA1 : 1 ≤ A) (hk1 : κ ≤ L)
    (hL1 : 1 ≤ L) :
    Real.sqrt (κ / A) ≤ L := by
  have h1 : Real.sqrt (κ / A) ≤ Real.sqrt κ := Real.sqrt_le_sqrt (div_le_self hk0.le hA1)
  have h2 : Real.sqrt κ ≤ max κ 1 := by
    rcases le_or_gt 1 κ with hκ | hκ
    · calc Real.sqrt κ ≤ κ := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        _ ≤ max κ 1 := le_max_left _ _
    · calc Real.sqrt κ ≤ 1 := Real.sqrt_le_one.mpr hκ.le
        _ ≤ max κ 1 := le_max_right _ _
  exact h1.trans (h2.trans (max_le hk1 hL1))

/-- Arithmetic for the quadratic row: the product bound of the quadratic interaction collapses to
`C (log N) ^ C envScale_j N ^ (2βm) N ^ (-1 + 3β)` times `ν l`. -/
private theorem exists_cnorm_ftOm_quad_le_auxArith
    (ν N Lg E lamm Lb jr Cq C₀ Cg gC A0 C l N2 N1 N3 : ℝ) (e : ℕ)
    (hN : 0 < N) (hLg : 1 ≤ Lg) (hν0 : 0 ≤ ν) (hE : 0 ≤ E) (hlamm : 0 ≤ lamm)
    (hl : 1 ≤ l) (hCq : 0 ≤ Cq)
    (hLb0 : 0 ≤ Lb) (hjr : 0 ≤ jr) (hN3 : 0 ≤ N3) (hgC0 : 0 ≤ gC)
    (hνN : ν / N ≤ Lg ^ Cg) (hγCX : gC ^ e ≤ (2 : ℝ) ^ e * Lg ^ (Cg * (e : ℝ)))
    (hA0 : A0 = 4 * jr * Cq * 2 ^ e * (Lb + 1) ^ 3 * Lb * (C₀ ^ 2 + 1)) (hC : A0 ≤ C) (hC0 : 0 ≤ C)
    (hLtot : Lg ^ C₀ * Lg ^ C₀ * Lg ^ (Cg * (e : ℝ)) * Lg ^ Cg ≤ Lg ^ C) (hNrel : N2 * N1 = N3) :
    2 * (Cq * gC ^ e * ((Lb + 1) ^ 3 / N * (lamm * N2))) *
        (ν ^ 2 * Lb * (|C₀| * Lg ^ C₀ * E) * (jr * (|C₀| * Lg ^ C₀ * (2 * N1)))) ≤
      ν * l * (C * Lg ^ C * E * lamm * N3) := by
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  calc 2 * (Cq * gC ^ e * ((Lb + 1) ^ 3 / N * (lamm * N2))) *
        (ν ^ 2 * Lb * (|C₀| * Lg ^ C₀ * E) * (jr * (|C₀| * Lg ^ C₀ * (2 * N1))))
      = ν * ((4 * jr * Cq * (Lb + 1) ^ 3 * Lb * |C₀| ^ 2) * gC ^ e *
        (Lg ^ C₀ * Lg ^ C₀) * E * lamm *
          (N2 * N1) * (ν / N)) := by ring
    _ ≤ ν * ((4 * jr * Cq * (Lb + 1) ^ 3 * Lb * (C₀ ^ 2 + 1)) *
        ((2 : ℝ) ^ e * Lg ^ (Cg * (e : ℝ))) *
          (Lg ^ C₀ * Lg ^ C₀) * E * lamm * N3 * Lg ^ Cg) := by
        rw [hNrel, sq_abs]
        apply mul_le_mul_of_nonneg_left _ hν0
        have h4 : 4 * jr * Cq * (Lb + 1) ^ 3 * Lb * C₀ ^ 2 ≤
            4 * jr * Cq * (Lb + 1) ^ 3 * Lb * (C₀ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have : 0 ≤ ν / N := div_nonneg hν0 hN.le
        gcongr
    _ = ν * 1 * (A0 * (Lg ^ C₀ * Lg ^ C₀ * Lg ^ (Cg * (e : ℝ)) * Lg ^ Cg) * E * lamm * N3) := by
      rw [hA0]; ring
    _ ≤ ν * l * (C * Lg ^ C * E * lamm * N3) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hl hν0) _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ hN3
        apply mul_le_mul_of_nonneg_right _ hlamm
        apply mul_le_mul_of_nonneg_right _ hE
        exact mul_le_mul hC hLtot (by positivity) hC0

/-- Core of the quadratic vorticity row at one time: from a bilinear bound `hq` for the quadratic
interaction of two presentations with envelope hypotheses, the coefficients of `FtOm_quad` of piece
`j` satisfy the row bound. -/
private theorem exists_cnorm_ftOm_quad_le_auxCore (Pr : Profiles) {κ : ℝ} {B : Background}
    (p : LayerParams)
    (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ) (m j : ℕ) (hj : 1 ≤ j) (t : ℝ)
    (Cq : ℝ) (hCq0 : 0 ≤ Cq) (eq : ℕ) (Lb : ℕ) (hLb : Lb = 2 ^ j)
    (hq : ∀ (Xt : ℝ → R2 → ℝ) (t : ℝ) (γ CX ℓ' : ℝ), PhaseHyp (Xt t) p.M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (P Q : Analysis.Pres) (G1 G2 lam : ℝ), 0 ≤ G1 → 0 ≤ G2 →
      P.L ≤ Lb → Q.L ≤ Lb →
      (∀ s : Fin 2, P.g 0 s t = fun _ ↦ 0) → (∀ s : Fin 2, Q.g 0 s t = fun _ ↦ 0) →
      (∀ l : ℕ, 1 ≤ l → l ≤ P.L →
        ∀ s : Fin 2, EnvHyp (P.g l s t) ℓ' (G1 * l) lam (N * l) (m + 2 * p.M + 2)) →
      (∀ l : ℕ, 1 ≤ l → l ≤ Q.L →
        ∀ s : Fin 2, EnvHyp (Q.g l s t) ℓ' G2 lam (N * l) (m + 2 * p.M + 2)) →
      ∀ (l : ℕ) (s : Fin 2),
        ContDiff ℝ ∞
          ((Analysis.Pres.dot (fun q ↦ uMpres p.M Xt N P q) (fun q ↦ presGrad Xt N q Q)).g l s t) ∧
        Analysis.cnorm m
          ((Analysis.Pres.dot (fun q ↦ uMpres p.M Xt N P q) (fun q ↦ presGrad Xt N q Q)).g l s t) ≤
          ENNReal.ofReal (Cq * (γ + CX) ^ eq * (G1 * G2 * ((Lb : ℝ) + 1) ^ 3 / N * lam ^ (m + 1))))
    {ℓ' lam : ℝ} (hPh : PhaseHyp (R.X t) p.M p.gammaStar K.CX ℓ') (hN1 : 1 ≤ p.N)
    (hν0 : 0 ≤ B.nu κ p.N)
    (W Wabs : ℕ → ℝ) (hW0 : ∀ i, 0 ≤ Wabs i) (hWle : ∀ i, max 0 (W i) ≤ Wabs i)
    (hEω : ∀ i, 1 ≤ i → i ≤ j → ∀ l' : ℕ, 1 ≤ l' → ∀ q : Fin 2,
      EnvHyp ((piece Pr p R Nprev i).om.g l' q t) ℓ' (max 0 (B.nu κ p.N * l' * W i)) lam (p.N * l')
        (m + 2 * p.M + 2))
    (l : ℕ) (s : Fin 2) :
    Analysis.cnorm m ((Def46.quadOm R p.N (pieceFam Pr p R Nprev j) j).g l s t) ≤
      ENNReal.ofReal
        (2 * (Cq * (p.gammaStar + K.CX) ^ eq * (((Lb : ℝ) + 1) ^ 3 / p.N * lam ^ (m + 1))) *
        ((B.nu κ p.N) ^ 2 * Lb * Wabs j * ∑ i ∈ Finset.range j, Wabs (i + 1))) := by
  set Z := pieceFam Pr p R Nprev j
  have hZj : Z j = piece Pr p R Nprev j := (pieceFam_stable Pr p R Nprev j j).1 le_rfl
  have hZi : ∀ i, i ≤ j → Z i = piece Pr p R Nprev i :=
    fun i hi ↦ (pieceFam_stable Pr p R Nprev j i).1 hi
  have hZz : ∀ i, j < i → Z i = Pres2.zero := fun i hi ↦ (pieceFam_stable Pr p R Nprev j i).2 hi
  set ν := B.nu κ p.N
  set D1 := Analysis.Pres.dot (fun q ↦ uMpres p.M R.X p.N (Z j).om q)
    (fun q ↦ presGrad R.X p.N q (omToTrig (Def46.sumTo Z j).om))
  set D2 := Analysis.Pres.dot (fun q ↦ uMpres p.M R.X p.N (Def46.sumTo Z (j - 1)).om q)
    (fun q ↦ presGrad R.X p.N q (omToTrig (Z j).om))
  have hquad : Def46.quadOm R p.N Z j = Analysis.Pres.add D1 D2 := rfl
  have hWνle : ∀ (i l' : ℕ), (l' : ℝ) ≤ Lb → max 0 (ν * l' * W i) ≤ ν * Lb * Wabs i := by
    intro i l' hl'
    refine max_le (by have := hW0 i; positivity) ?_
    have h1 : ν * l' * W i ≤ ν * l' * Wabs i :=
      mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (hWle i))
        (mul_nonneg hν0 (Nat.cast_nonneg l'))
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl' hν0) (hW0 i))
  have hWν1 : ∀ i, max 0 (ν * W i) ≤ ν * Wabs i := fun i ↦
    max_le (mul_nonneg hν0 (hW0 i))
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (hWle i)) hν0)
  have hmaxmul : ∀ (a : ℝ) (l' : ℕ), max 0 (ν * l' * a) = max 0 (ν * a) * l' := by
    intro a l'
    rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg l'), zero_mul]; ring_nf
  have hRef : ∀ l' : ℕ, 1 ≤ l' → EnvHyp ((piece Pr p R Nprev j).om.g l' 0 t) ℓ'
      (max 0 (ν * l' * W j)) lam (p.N * l') (m + 2 * p.M + 2) :=
        fun l' hl' ↦ hEω j hj le_rfl l' hl' 0
  have hbandsF : ∀ i, (Z (i + 1)).th.L ≤ 2 ^ (i + 1) ∧ (Z (i + 1)).om.L ≤ 2 ^ (i + 1) := by
    intro i
    by_cases hi : i + 1 ≤ j
    · rw [hZi (i + 1) hi]
      obtain ⟨h1, h2, -⟩ := piece_bands Pr p R Nprev (i + 1) (by omega)
      exact ⟨h1, h2⟩
    · rw [hZz (i + 1) (by omega)]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hLP1 : (Z j).om.L ≤ Lb := by rw [hZj, hLb]; exact (piece_bands Pr p R Nprev j hj).2.1
  have hLS : ∀ n, n ≤ j → (Def46.sumTo Z n).om.L ≤ Lb := by
    intro n hn
    exact (piece_bands_auxLsum hbandsF n).2.trans
        (by rw [hLb]; exact Nat.pow_le_pow_right (by norm_num) hn)
  have hB0piece : ∀ i (q : Fin 2), (Z (i + 1)).om.g 0 q t = fun _ ↦ 0 := by
    intro i q
    by_cases hi : i + 1 ≤ j
    · rw [hZi (i + 1) hi]; exact (piece_bands Pr p R Nprev (i + 1) (by omega)).2.2.2.2.2.1 q t
    · rw [hZz (i + 1) (by omega)]; rfl
  have hB0j : ∀ q : Fin 2, (Z j).om.g 0 q t = fun _ ↦ 0 := by
    intro q; rw [hZj]; exact (piece_bands Pr p R Nprev j hj).2.2.2.2.2.1 q t
  have hB0S : ∀ n (q : Fin 2), (Def46.sumTo Z n).om.g 0 q t = fun _ ↦ 0 :=
    fun n q ↦ pres2_sum_om_harmonic_zero (fun i ↦ Z (i + 1)) t hB0piece n q
  have hB0T : ∀ (S : Analysis.Pres), (∀ q : Fin 2, S.g 0 q t = fun _ ↦ 0) →
      ∀ q : Fin 2, (omToTrig S).g 0 q t = fun _ ↦ 0 := by
    intro S h q
    funext x
    by_cases hq0 : q = 0
    · simp [omToTrig, hq0, congrFun (h 1) x]
    · simp [omToTrig, hq0, congrFun (h 0) x]
  have hEF : ∀ i (l' : ℕ), 1 ≤ l' → ∀ q : Fin 2,
      EnvHyp ((Z (i + 1)).om.g l' q t) ℓ' (max 0 (ν * l' * W (i + 1))) lam (p.N * l')
        (m + 2 * p.M + 2) := by
    intro i l' hl' q
    by_cases hi : i + 1 ≤ j
    · rw [hZi (i + 1) hi]; exact hEω (i + 1) (by omega) hi l' hl' q
    · rw [hZz (i + 1) (by omega)]
      exact envHyp_mono (envHyp_zero (hRef l' hl'))
          (le_max_left _ _) le_rfl
  have hP1 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (Z j).om.L → ∀ q : Fin 2,
      EnvHyp ((Z j).om.g l' q t) ℓ' (max 0 (ν * W j) * l') lam (p.N * l') (m + 2 * p.M + 2) := by
    grind
  have hQ1 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (omToTrig (Def46.sumTo Z j).om).L → ∀ q : Fin 2,
      EnvHyp ((omToTrig (Def46.sumTo Z j).om).g l' q t) ℓ'
        (∑ i ∈ Finset.range j, ν * Lb * Wabs (i + 1)) lam (p.N * l') (m + 2 * p.M + 2) := by
    intro l' hl' hl'L q
    have hl'Lb : (l' : ℝ) ≤ Lb := by exact_mod_cast (le_trans hl'L (hLS j le_rfl))
    refine envHyp_omToTrig _ l' t (fun q' ↦ ?_) q
    have hsum := exists_cnorm_ftOm_quad_le_auxEsum (fun i ↦ Z (i + 1)) l' q' t
      (fun i ↦ max 0 (ν * l' * W (i + 1))) (hRef l' hl') (fun i ↦ hEF i l' hl' q') j
    exact envHyp_mono hsum (Finset.sum_le_sum fun i _ ↦
        hWνle (i + 1) l' hl'Lb) le_rfl
  have hP2 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (Def46.sumTo Z (j - 1)).om.L → ∀ q : Fin 2,
      EnvHyp ((Def46.sumTo Z (j - 1)).om.g l' q t) ℓ'
        ((∑ i ∈ Finset.range (j - 1), max 0 (ν * W (i + 1))) * l') lam (p.N * l')
          (m + 2 * p.M + 2) := by
    intro l' hl' _ q
    have hsum := exists_cnorm_ftOm_quad_le_auxEsum (fun i ↦ Z (i + 1)) l' q t
      (fun i ↦ max 0 (ν * l' * W (i + 1))) (hRef l' hl') (fun i ↦ hEF i l' hl' q) (j - 1)
    rw [Finset.sum_mul]
    exact envHyp_mono hsum
        (le_of_eq (Finset.sum_congr rfl fun i _ ↦ hmaxmul _ _)) le_rfl
  have hQ2 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (omToTrig (Z j).om).L → ∀ q : Fin 2,
      EnvHyp ((omToTrig (Z j).om).g l' q t) ℓ' (ν * Lb * Wabs j) lam (p.N * l')
        (m + 2 * p.M + 2) := by
    intro l' hl' hl'L q
    have hl'Lb : (l' : ℝ) ≤ Lb := by exact_mod_cast (le_trans hl'L hLP1)
    refine envHyp_omToTrig _ l' t (fun q' ↦ ?_) q
    rw [hZj]
    exact envHyp_mono (hEω j hj le_rfl l' hl' q') (hWνle j l' hl'Lb) le_rfl
  have hG1 : 0 ≤ max 0 (ν * W j) := le_max_left _ _
  have hG2 : 0 ≤ ∑ i ∈ Finset.range j, ν * Lb * Wabs (i + 1) :=
    Finset.sum_nonneg fun i _ ↦ by have := hW0 (i + 1); positivity
  have hG1' : 0 ≤ ∑ i ∈ Finset.range (j - 1), max 0 (ν * W (i + 1)) :=
    Finset.sum_nonneg fun i _ ↦ le_max_left _ _
  have hG2' : 0 ≤ ν * Lb * Wabs j := by have := hW0 j; positivity
  obtain ⟨hs1, hb1⟩ := hq R.X t p.gammaStar K.CX ℓ' hPh p.N hN1 (Z j).om
      (omToTrig (Def46.sumTo Z j).om)
    _ _ lam hG1 hG2 hLP1 (hLS j le_rfl) hB0j (hB0T _ (hB0S j)) hP1 hQ1 l s
  obtain ⟨hs2, hb2⟩ := hq R.X t p.gammaStar K.CX ℓ' hPh p.N hN1 (Def46.sumTo Z (j - 1)).om
      (omToTrig (Z j).om)
    _ _ lam hG1' hG2' (hLS (j - 1) (by omega)) hLP1 (hB0S (j - 1)) (hB0T _ hB0j) hP2 hQ2 l s
  have hadd := cnorm_pres_add_coef_le D1 D2 l s t m (hs1.of_le (by exact_mod_cast le_top))
    (hs2.of_le (by exact_mod_cast le_top))
  rw [hquad]
  refine hadd.trans ?_
  set Φ : ℝ := Cq * (p.gammaStar + K.CX) ^ eq * (((Lb : ℝ) + 1) ^ 3 / p.N * lam ^ (m + 1)) with hΦ
  have hγ1 : 1 ≤ p.gammaStar := hPh.one_le_γ
  have hCX := hPh.CX_pos
  have hlam0 : 0 ≤ lam := by linarith [(hRef 1 le_rfl).one_le_lam]
  have hΦ0 : 0 ≤ Φ := by rw [hΦ]; positivity
  set Sg : ℝ := ∑ i ∈ Finset.range j, Wabs (i + 1) with hSg
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun i _ ↦ hW0 _
  have hprod1 : max 0 (ν * W j) * ∑ i ∈ Finset.range j, ν * Lb * Wabs (i + 1) ≤
      ν ^ 2 * Lb * Wabs j * Sg := by
    rw [show ∑ i ∈ Finset.range j, ν * Lb * Wabs (i + 1) = ν * Lb * Sg by rw [hSg, Finset.mul_sum]]
    calc max 0 (ν * W j) * (ν * Lb * Sg) ≤ (ν * Wabs j) * (ν * Lb * Sg) :=
          mul_le_mul_of_nonneg_right (hWν1 j) (by positivity)
      _ = ν ^ 2 * Lb * Wabs j * Sg := by ring
  have hprod2 : (∑ i ∈ Finset.range (j - 1), max 0 (ν * W (i + 1))) * (ν * Lb * Wabs j) ≤
      ν ^ 2 * Lb * Wabs j * Sg := by
    have h1 : ∑ i ∈ Finset.range (j - 1), max 0 (ν * W (i + 1)) ≤ ν * Sg := by
      rw [hSg, Finset.mul_sum]
      calc ∑ i ∈ Finset.range (j - 1), max 0 (ν * W (i + 1))
          ≤ ∑ i ∈ Finset.range (j - 1), ν * Wabs (i + 1) := Finset.sum_le_sum fun i _ ↦ hWν1 (i + 1)
        _ ≤ ∑ i ∈ Finset.range j, ν * Wabs (i + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun i _ _ ↦ mul_nonneg hν0 (hW0 _))
    calc (∑ i ∈ Finset.range (j - 1), max 0 (ν * W (i + 1))) * (ν * Lb * Wabs j)
        ≤ (ν * Sg) * (ν * Lb * Wabs j) :=
          mul_le_mul_of_nonneg_right h1 (by have := hW0 j; positivity)
      _ = ν ^ 2 * Lb * Wabs j * Sg := by ring
  calc Analysis.cnorm m (D1.g l s t) + Analysis.cnorm m (D2.g l s t)
      ≤ ENNReal.ofReal (Φ * (max 0 (ν * W j) * ∑ i ∈ Finset.range j, ν * Lb * Wabs (i + 1))) +
        ENNReal.ofReal
          (Φ * ((∑ i ∈ Finset.range (j - 1), max 0 (ν * W (i + 1))) * (ν * Lb * Wabs j))) := by
        refine add_le_add (hb1.trans (le_of_eq ?_)) (hb2.trans (le_of_eq ?_))
        · congr 1; rw [hΦ]; ring
        · congr 1; rw [hΦ]; ring
    _ = ENNReal.ofReal (Φ * (max 0 (ν * W j) * ∑ i ∈ Finset.range j, ν * Lb * Wabs (i + 1)) +
        Φ * ((∑ i ∈ Finset.range (j - 1), max 0 (ν * W (i + 1))) * (ν * Lb * Wabs j))) :=
        (ENNReal.ofReal_add (mul_nonneg hΦ0 (mul_nonneg hG1 hG2))
          (mul_nonneg hΦ0 (mul_nonneg hG1' hG2'))).symm
    _ ≤ ENNReal.ofReal (2 * Φ * (ν ^ 2 * Lb * Wabs j * Sg)) := by
        apply ENNReal.ofReal_le_ofReal
        have := add_le_add (mul_le_mul_of_nonneg_left hprod1 hΦ0)
            (mul_le_mul_of_nonneg_left hprod2 hΦ0)
        linarith

set_option maxHeartbeats 400000 in
-- 305445 heartbeats: 4 `nlinarith`, 6 `positivity`, 5 `linarith`; 144-line proof, 9-line statement
/-- Quadratic row of the vorticity error. Under the envelope bounds of the first `j` pieces, the
coefficients of `FtOm_quad`, the self interaction of the layer passed on to the next piece, are at
most `ν l C (log N) ^ C envScale_j N ^ (2βm) N ^ (-1 + 3β)` in `C^m`. -/
private theorem exists_cnorm_ftOm_quad_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      EnvBoundUpTo Pr p R Nprev C₀ j (m + 2 * p.M + 3) →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (s : Fin 2),
        Analysis.cnorm m ((Def46.FtOm_quad R p.N (pieceFam Pr p R Nprev j) j).g l s t) ≤
          ENNReal.ofReal (B.nu κ p.N * l *
            (C * Real.log p.N ^ C * envScale p R j t * lamPow p m * p.N ^ (-1 + 3 * p.β))) := by
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun m j _ C₀ ↦ ⟨0, fun p hβ _ _ _ _ _ _ _ _ _ _ ↦ absurd (hβ ▸ p.β_pos) hβ0⟩⟩
  obtain ⟨Nφ, hNφ⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨Ne, hNe⟩ := envHyp_of_envBoundUpTo Pr β Cg
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  refine ⟨max Nφ Ne, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨Lb, hLb⟩ : ∃ Lb : ℕ, Lb = 2 ^ j := ⟨_, rfl⟩
  choose Cq hCq0 eq hq using fun Mt ↦ exists_cnorm_quad_pres_le m Mt Lb
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = 4 * (j : ℝ) * Cq M₀ * 2 ^ (eq M₀) * ((Lb : ℝ) + 1) ^ 3 * Lb *
      (C₀ ^ 2 + 1) :=
    ⟨_, rfl⟩
  refine ⟨A0 + 2 * |C₀| + ((eq M₀ : ℝ) + 1) * |Cg| + 1, ?_⟩
  intro p hβ hN κ B R K Nprev hG hS hA hE t ht l s
  have hNφ' : Nφ ≤ p.N := (le_max_left _ _).trans hN
  have hNe' : Ne ≤ p.N := (le_max_right _ _).trans hN
  obtain ⟨hNpos, hlog, _, hg1⟩ := gauge_basic_bounds p hG
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold LayerParams.M; rw [hβ]
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = A0 + 2 * |C₀| + ((eq M₀ : ℝ) + 1) * |Cg| + 1 := ⟨_, rfl⟩
  rw [← hCdef]
  obtain ⟨Lg, hLgdef⟩ : ∃ Lg : ℝ, Lg = Real.log p.N := ⟨_, rfl⟩
  rw [← hLgdef]
  rw [← hLgdef] at hlog
  have hLgpos : 0 < Lg := by linarith
  have hA00 : 0 ≤ A0 := by rw [hA0]; have := hCq0 M₀; positivity
  have hC0 : 0 ≤ C := by have := abs_nonneg C₀; have := abs_nonneg Cg; rw [hCdef]; positivity
  have hAC : A0 ≤ C := by have := abs_nonneg C₀; have := abs_nonneg Cg; rw [hCdef]; nlinarith
  obtain ⟨hk0, hk1, _⟩ := hG.kappa
  obtain ⟨hA1, _⟩ := hG.Aflat
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hνpos : 0 < B.nu κ p.N := by cas
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : ∀ i, 0 ≤ envScale p R i t := fun i ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : 0 < lamPow p m := by unfold lamPow; exact Real.rpow_pos_of_pos hNpos _
  rcases Nat.eq_zero_or_pos l with hl0' | hlpos
  · subst hl0'
    have hz : (Def46.FtOm_quad R p.N (pieceFam Pr p R Nprev j) j).g 0 s t = fun _ ↦ (0 : ℝ) := by
      rfl
    rw [hz]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    exact Analysis.cnorm_zero_le m _ le_rfl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
  have hcoef : (Def46.FtOm_quad R p.N (pieceFam Pr p R Nprev j) j).g l s t =
      (Def46.quadOm R p.N (pieceFam Pr p R Nprev j) j).g l s t := by
    funext x; simp [Def46.FtOm_quad, Analysis.Pres.Ppos, hlpos.ne']
  rw [hcoef]
  have hPh := hNφ p hβ hNφ' R K Nprev hG hS t ht
  have hEnv := hNe p hβ hNe' R K Nprev hG hS C₀ j (m + 2 * p.M + 3) hE
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ → ℝ, W = fun i ↦ C₀ * Real.log p.N ^ C₀ * envScale p R i t := ⟨_, rfl⟩
  obtain ⟨Wabs, hWabs⟩ : ∃ Wabs : ℕ → ℝ, Wabs = fun i ↦
      |C₀| * Lg ^ C₀ * envScale p R i t := ⟨_, rfl⟩
  have hW0 : ∀ i, 0 ≤ Wabs i := fun i ↦ by
    have : 0 < Lg ^ C₀ := Real.rpow_pos_of_pos hLgpos _; have := henv i; rw [hWabs]; positivity
  have hWle : ∀ i, max 0 (W i) ≤ Wabs i := fun i ↦ by
    refine max_le (hW0 i) ?_
    rw [hWdef, hWabs, ← hLgdef]
    have : 0 ≤ Lg ^ C₀ * envScale p R i t := mul_nonneg (Real.rpow_nonneg hLgpos.le _) (henv i)
    calc C₀ * Lg ^ C₀ * envScale p R i t = C₀ * (Lg ^ C₀ * envScale p R i t) := by ring
      _ ≤ |C₀| * (Lg ^ C₀ * envScale p R i t) := mul_le_mul_of_nonneg_right (le_abs_self _) this
      _ = _ := by ring
  have hEω : ∀ i, 1 ≤ i → i ≤ j → ∀ l' : ℕ, 1 ≤ l' → ∀ q : Fin 2,
      EnvHyp ((piece Pr p R Nprev i).om.g l' q t) (p.gammaStar * p.ell)
        (max 0 (B.nu κ p.N * l' * W i))
        (p.N ^ (2 * p.β)) (p.N * l') (m + 2 * p.M + 2) := by
    intro i hi hij l' hl' q
    have := (hEnv i hi hij t ht l' hl' q).2
    rw [hWdef]
    exact envHyp_mono this le_rfl (by omega)
  have hcore := exists_cnorm_ftOm_quad_le_auxCore Pr p R K Nprev m j hj t (Cq p.M) (hCq0 p.M)
      (eq p.M) Lb hLb
    (hq p.M) hPh hN1 hνpos.le W Wabs hW0 hWle hEω l s
  refine hcore.trans (ENNReal.ofReal_le_ofReal ?_)
  have hEi : ∀ i, 1 ≤ i → envScale p R i t ≤ 2 * p.N ^ (-1 + p.β) := by
    intro i hi
    have h1 : p.N ^ (-(2 * p.β * ((i : ℝ) - 1))) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hN1
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi
      have := p.β_pos; nlinarith
    unfold envScale
    calc R.growth t * p.thetaSeed * p.N ^ (-(2 * p.β * ((i : ℝ) - 1)))
        ≤ R.growth t * p.thetaSeed * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (hA t ht).1 hth.le)
      _ ≤ 2 * p.thetaPark := by rw [mul_one]; exact (hA t ht).2
      _ = 2 * p.N ^ (-1 + p.β) := rfl
  have hSgle : ∑ i ∈ Finset.range j, Wabs (i + 1) ≤
      (j : ℝ) * (|C₀| * Lg ^ C₀ * (2 * p.N ^ (-1 + p.β))) := by
    calc ∑ i ∈ Finset.range j, Wabs (i + 1) ≤ ∑ _i ∈ Finset.range j,
          |C₀| * Lg ^ C₀ * (2 * p.N ^ (-1 + p.β)) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [hWabs]
            exact mul_le_mul_of_nonneg_left (hEi (i + 1) (by omega))
              (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hLgpos.le _))
      _ = (j : ℝ) * (|C₀| * Lg ^ C₀ * (2 * p.N ^ (-1 + p.β))) := by simp
  have hΦ0 :
      0 ≤ 2 * (Cq p.M * (p.gammaStar + K.CX) ^ (eq p.M) *
        (((Lb : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (m + 1))) *
      ((B.nu κ p.N) ^ 2 * Lb * Wabs j) := by
    have := hCq0 p.M; have := hW0 j; have := hPh.one_le_γ; have := K.CX_pos
    have : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
    positivity
  have step1 := mul_le_mul_of_nonneg_left hSgle hΦ0
  refine le_trans (le_of_eq (by ring)) (step1.trans ?_)
  have hCqe : Cq p.M = Cq M₀ ∧ eq p.M = eq M₀ := by rw [hMeq]; exact ⟨rfl, rfl⟩
  rw [hCqe.1, hCqe.2, hWabs]
  have hgauge : p.gauge Cg = Lg ^ Cg := by rw [hLgdef]; rfl
  have hLCg : 1 ≤ Lg ^ Cg := hgauge ▸ hg1
  have hγg : p.gammaStar ≤ Lg ^ Cg := hgauge ▸ hG.gammaStar
  have hCXg : K.CX ≤ Lg ^ Cg := hgauge ▸ hG.CX
  have hνN : B.nu κ p.N / p.N ≤ Lg ^ Cg := by
    have e : p.N * Real.sqrt (κ / B.Aflat) / p.N = Real.sqrt (κ / B.Aflat) := by grind
    rw [hν, e]
    exact sqrt_div_le_of_le hk0 hA1 (hgauge ▸ hk1) hLCg
  have hγCX : (p.gammaStar + K.CX) ^ (eq M₀) ≤ (2 : ℝ) ^ (eq M₀) * Lg ^ (Cg * (eq M₀ : ℝ)) := by
    calc (p.gammaStar + K.CX) ^ (eq M₀) ≤ (2 * Lg ^ Cg) ^ (eq M₀) :=
          pow_le_pow_left₀ (by linarith [hPh.one_le_γ, K.CX_pos]) (by linarith) _
      _ = 2 ^ (eq M₀) * Lg ^ (Cg * (eq M₀ : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast (Lg ^ Cg), ← Real.rpow_mul hLgpos.le]
  have hLtot : Lg ^ C₀ * Lg ^ C₀ * Lg ^ (Cg * (eq M₀ : ℝ)) * Lg ^ Cg ≤ Lg ^ C := by
    rw [← Real.rpow_add hLgpos, ← Real.rpow_add hLgpos, ← Real.rpow_add hLgpos]
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have := le_abs_self C₀; have := le_abs_self Cg; have := abs_nonneg Cg
    have : Cg * (eq M₀ : ℝ) ≤ (eq M₀ : ℝ) * |Cg| := by nlinarith
    rw [hCdef]; nlinarith
  have hlam1 : (p.N ^ (2 * p.β)) ^ (m + 1) = lamPow p m * p.N ^ (2 * p.β) := by
    unfold lamPow
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]; congr 1;
        push_cast; ring
  have hNrel : p.N ^ (2 * p.β) * p.N ^ (-1 + p.β) = p.N ^ (-1 + 3 * p.β) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  rw [hlam1]
  have harith := exists_cnorm_ftOm_quad_le_auxArith (B.nu κ p.N) p.N Lg (envScale p R j t)
      (lamPow p m) Lb j
    (Cq M₀) C₀ Cg (p.gammaStar + K.CX) A0 C l (p.N ^ (2 * p.β)) (p.N ^ (-1 + p.β))
      (p.N ^ (-1 + 3 * p.β))
    (eq M₀) hNpos hlog hνpos.le (henv j) hlam.le hl1 (hCq0 M₀) (by positivity) (by positivity)
    (Real.rpow_nonneg hNpos.le _) (by linarith [hPh.one_le_γ, K.CX_pos])
    hνN hγCX hA0 hAC hC0 hLtot hNrel
  refine le_trans (le_of_eq ?_) harith
  simp only []
  ring

/-- `P.coef l s t` has `C^m` norm at most that of `P.g l s t` and the same smoothness. -/
private theorem exists_srcBoundAt_of_envBound_auxCoef (P : Analysis.Pres) (l : ℕ) (s : Fin 2)
    (t : ℝ) (m : ℕ) (h : ContDiff ℝ m (P.g l s t)) :
    Analysis.cnorm m (P.coef l s t) ≤ Analysis.cnorm m (P.g l s t) ∧ ContDiff ℝ m (P.coef l s t) :=
  ⟨(Analysis.cnorm_coef_le P l s t m).1,
    (Analysis.cnorm_coef_le P l s t m).2 h⟩

/-- `C^m` norm and smoothness of a coefficient of a sum of two presentations. -/
private theorem exists_srcBoundAt_of_envBound_auxAdd (P Q : Analysis.Pres) (l : ℕ) (s : Fin 2)
    (t : ℝ) (m : ℕ) (hP : ContDiff ℝ m (P.g l s t)) (hQ : ContDiff ℝ m (Q.g l s t)) :
    Analysis.cnorm m ((Analysis.Pres.add P Q).g l s t) ≤ Analysis.cnorm m (P.g l s t) +
      Analysis.cnorm m (Q.g l s t) ∧
    ContDiff ℝ m ((Analysis.Pres.add P Q).g l s t) := by
  obtain ⟨hPl, hPs⟩ := exists_srcBoundAt_of_envBound_auxCoef P l s t m hP
  obtain ⟨hQl, hQs⟩ := exists_srcBoundAt_of_envBound_auxCoef Q l s t m hQ
  exact ⟨(Analysis.cnorm_add_le hPs hQs).trans (add_le_add hPl hQl), hPs.add hQs⟩

/-- `C^m` norm and smoothness of a coefficient of a sum of four presentations. -/
private theorem exists_srcBoundAt_of_envBound_auxAdd4 (P Q R S : Analysis.Pres) (l : ℕ) (s : Fin 2)
    (t : ℝ) (m : ℕ)
    (hP : ContDiff ℝ m (P.g l s t)) (hQ : ContDiff ℝ m (Q.g l s t)) (hR : ContDiff ℝ m (R.g l s t))
    (hS : ContDiff ℝ m (S.g l s t)) :
    Analysis.cnorm m ((Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add P Q) R) S).g l s t) ≤
      Analysis.cnorm m (P.g l s t) + Analysis.cnorm m (Q.g l s t) + Analysis.cnorm m (R.g l s t) +
        Analysis.cnorm m (S.g l s t) ∧
    ContDiff ℝ m ((Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add P Q) R) S).g l s t) := by
  obtain ⟨h1, h1s⟩ := exists_srcBoundAt_of_envBound_auxAdd P Q l s t m hP hQ
  obtain ⟨h2, h2s⟩ := exists_srcBoundAt_of_envBound_auxAdd _ R l s t m h1s hR
  obtain ⟨h3, h3s⟩ := exists_srcBoundAt_of_envBound_auxAdd _ S l s t m h2s hS
  exact ⟨h3.trans (add_le_add (h2.trans (add_le_add h1 le_rfl)) le_rfl), h3s⟩

/-- `C^m` norm and smoothness of a coefficient of a sum of five presentations. -/
private theorem exists_srcBoundAt_of_envBound_auxAdd5 (P Q R S T : Analysis.Pres) (l : ℕ)
    (s : Fin 2) (t : ℝ) (m : ℕ)
    (hP : ContDiff ℝ m (P.g l s t)) (hQ : ContDiff ℝ m (Q.g l s t)) (hR : ContDiff ℝ m (R.g l s t))
    (hS : ContDiff ℝ m (S.g l s t)) (hT : ContDiff ℝ m (T.g l s t)) :
    Analysis.cnorm m
      ((Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add P Q) R) S) T).g
        l s t) ≤
      Analysis.cnorm m (P.g l s t) + Analysis.cnorm m (Q.g l s t) + Analysis.cnorm m (R.g l s t) +
        Analysis.cnorm m (S.g l s t) + Analysis.cnorm m (T.g l s t) ∧
    ContDiff ℝ m
      ((Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add P Q) R) S) T).g l
        s t) := by
  obtain ⟨h4, h4s⟩ := exists_srcBoundAt_of_envBound_auxAdd4 P Q R S l s t m hP hQ hR hS
  obtain ⟨h5, h5s⟩ := exists_srcBoundAt_of_envBound_auxAdd _ T l s t m h4s hT
  exact ⟨h5.trans (add_le_add h4 le_rfl), h5s⟩

/-- Each of the gains `N ^ (-4β)`, `N ^ (-1 + 3β)`, `N ^ (-1)`, `N ^ (-1 + 2β)` of the rows is at
most `N ^ (-3β)` for `0 < β ≤ 1/80`. -/
private theorem exists_srcBoundAt_of_envBound_auxGain (N β : ℝ) (hN : 1 ≤ N) (hβ : 0 < β)
    (hβ1 : β ≤ 1 / 80) (g : ℝ)
    (hg : g = -(4 * β) ∨ g = -1 + 3 * β ∨ g = -(1 : ℝ) ∨ g = -1 + 2 * β) :
    N ^ g ≤ N ^ (-(3 * β)) := by
  apply Real.rpow_le_rpow_of_exponent_le hN
  rcases hg with h | h | h | h <;> rw [h] <;> linarith

/-- A row bound `Cr L ^ Cr E N ^ g` with one of the four gains is at most
`|Cr| L ^ C E N ^ (-3β)`. -/
theorem row_gain_le {L E N β Cr C g : ℝ} (hL : 1 ≤ L) (hE : 0 ≤ E) (hN : 1 ≤ N)
    (hβ : 0 < β) (hβ1 : β ≤ 1 / 80) (hC : |Cr| ≤ C)
    (hg : g = -(4 * β) ∨ g = -1 + 3 * β ∨ g = -(1 : ℝ) ∨ g = -1 + 2 * β) :
    Cr * L ^ Cr * E * N ^ g ≤ |Cr| * (L ^ C * E * N ^ (-(3 * β))) := by
  have hLpos : 0 < L := by linarith
  have h1 : L ^ Cr ≤ L ^ C := Real.rpow_le_rpow_of_exponent_le hL ((le_abs_self Cr).trans hC)
  have h2 := exists_srcBoundAt_of_envBound_auxGain N β hN hβ hβ1 g hg
  have h0 : 0 ≤ L ^ Cr * E * N ^ g := by positivity
  calc Cr * L ^ Cr * E * N ^ g = Cr * (L ^ Cr * E * N ^ g) := by ring
    _ ≤ |Cr| * (L ^ Cr * E * N ^ g) := mul_le_mul_of_nonneg_right (le_abs_self _) h0
    _ ≤ |Cr| * (L ^ C * E * N ^ (-(3 * β))) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have : 0 ≤ L ^ Cr := Real.rpow_nonneg hLpos.le _
        have : 0 ≤ N ^ (-(3 * β)) := Real.rpow_nonneg (by linarith) _
        gcongr

/-- `ofReal` is additive on four nonnegative reals. -/
theorem ofReal_add_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c + ENNReal.ofReal d =
      ENNReal.ofReal (a + b + c + d) := by
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (by positivity) hc,
    ← ENNReal.ofReal_add (by positivity) hd]

/-- `ofReal` is additive on five nonnegative reals. -/
theorem ofReal_add_five {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) :
    ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c + ENNReal.ofReal d + ENNReal.ofReal e =
      ENNReal.ofReal (a + b + c + d + e) := by
  rw [ofReal_add_four ha hb hc hd, ← ENNReal.ofReal_add (by positivity) he]

/-- Envelope bounds give source bounds. Above a threshold, if the first `j` pieces satisfy envelope
bounds with constant `C₀` up to order `m + 2M + 3`, the error passed on by piece `j` satisfies
`SrcBoundAt` with some constant `C`: every row gains at least `N ^ (-3β)`. -/
private theorem exists_srcBoundAt_of_envBound (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      EnvBoundUpTo Pr p R Nprev C₀ j (m + 2 * p.M + 3) →
      ∀ t ∈ Icc B.tIn B.τ, SrcBoundAt Pr p R Nprev C j m t := by
  obtain ⟨N1, h1⟩ := cnorm_ftTh_quad_le Pr β Cg
  obtain ⟨N2, h2⟩ := cnorm_ftTh_taylor_le Pr β Cg
  obtain ⟨N3, h3⟩ := cnorm_ftTh_frozen_le Pr β Cg
  obtain ⟨N4, h4⟩ := exists_cnorm_ftTh_transport_le Pr β Cg
  obtain ⟨N5, h5⟩ := exists_cnorm_ftOm_quad_le Pr β Cg
  obtain ⟨N6, h6⟩ := cnorm_ftOm_taylor_le Pr β Cg
  obtain ⟨N7, h7⟩ := exists_cnorm_ftOm_transport_le Pr β Cg
  obtain ⟨N8, h8⟩ := exists_cnorm_ftOm_torqueCurv_le Pr β Cg
  obtain ⟨N9, h9⟩ := exists_cnorm_ftOm_torqueEnv_le Pr β Cg
  obtain ⟨N0, h0⟩ := piece_smooth_auxRows Pr β Cg
  refine ⟨max (max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) (max N7 N8))) (max N9 N0), ?_⟩
  intro m j hj C₀
  obtain ⟨C1, hC1⟩ := h1 m j hj C₀
  obtain ⟨C2, hC2⟩ := h2 m j hj C₀
  obtain ⟨C3, hC3⟩ := h3 m j hj C₀
  obtain ⟨C4, hC4⟩ := h4 m j hj C₀
  obtain ⟨C5, hC5⟩ := h5 m j hj C₀
  obtain ⟨C6, hC6⟩ := h6 m j hj C₀
  obtain ⟨C7, hC7⟩ := h7 m j hj C₀
  obtain ⟨C8, hC8⟩ := h8 m j hj C₀
  obtain ⟨C9, hC9⟩ := h9 m j hj C₀
  set C : ℝ := |C1| + |C2| + |C3| + |C4| + |C5| + |C6| + |C7| + |C8| + |C9| + 1 with hCdef
  refine ⟨C, fun p hβ hN κ B R K Nprev hG hS hA hE t ht l q ↦ ?_⟩
  have hN1 : N1 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or]) hN
  have hN2 : N2 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN3 : N3 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN4 : N4 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN5 : N5 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN6 : N6 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN7 : N7 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN8 : N8 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN9 : N9 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN0 : N0 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, or_true]) hN
  obtain ⟨hNpos, hlog, -, -⟩ := gauge_basic_bounds p hG
  have hν : 0 ≤ B.nu κ p.N := by
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have henv : 0 ≤ envScale p R j t := by
    have hth : 0 < p.thetaSeed := by
      unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hNpos _
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hNone : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hβpos : 0 < p.β := p.β_pos
  have hβle : p.β ≤ 1 / 80 := p.β_le
  set L := Real.log p.N with hLdef
  have hlam : 0 ≤ lamPow p m := by unfold lamPow; exact Real.rpow_nonneg hNpos.le _
  set E : ℝ := envScale p R j t * lamPow p m with hEdef
  have hE0 : 0 ≤ E := mul_nonneg henv hlam
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := h0 p hβ hN0 R K Nprev hG hS j
  have hm : ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have s1 : ∀ s, ContDiff ℝ m ((Def46.FtTh_quad R p.N (pieceFam Pr p R Nprev j) j).g l s t) :=
    fun s ↦ ((r1 l s).1 t ht).of_le hm
  have s2 : ∀ s, ContDiff ℝ m ((Def46.FtTh_taylor R p.N (pieceFam Pr p R Nprev j) j).g l s t) :=
    fun s ↦ ((r2 l s).1 t ht).of_le hm
  have s3 : ∀ s, ContDiff ℝ m ((Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev j) j).g l s t) :=
    fun s ↦ ((r3 l s).1 t ht).of_le hm
  have s4 : ∀ s, ContDiff ℝ m ((Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev j) j).g l s t) :=
    fun s ↦ ((r4 l s).1 t ht).of_le hm
  have s5 : ∀ s, ContDiff ℝ m ((Def46.FtOm_quad R p.N (pieceFam Pr p R Nprev j) j).g l s t) :=
    fun s ↦ ((r5 l s).1 t ht).of_le hm
  have s6 : ∀ s, ContDiff ℝ m ((Def46.FtOm_taylor R p.N (pieceFam Pr p R Nprev j) j).g l s t) :=
    fun s ↦ ((r6 l s).1 t ht).of_le hm
  have s7 : ∀ s, ContDiff ℝ m ((Def46.FtOm_transport R p.N (pieceFam Pr p R Nprev j) j).g l s t) :=
    fun s ↦ ((r7 l s).1 t ht).of_le hm
  have s8 : ∀ s, ContDiff ℝ m ((Def46.FtOm_torqueCurv R p.N (pieceFam Pr p R Nprev j) j).g l s t) :=
    fun s ↦ ((r8 l s).1 t ht).of_le hm
  have s9 : ∀ s, ContDiff ℝ m ((Def46.FtOm_torqueEnv R p.N (pieceFam Pr p R Nprev j) j).g l s t) :=
    fun s ↦ ((r9 l s).1 t ht).of_le hm
  set X : ℝ := L ^ C * E * p.N ^ (-(3 * p.β)) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hCabs : ∀ Cr : ℝ, Cr = C1 ∨ Cr = C2 ∨ Cr = C3 ∨ Cr = C4 ∨ Cr = C5 ∨ Cr = C6 ∨
      Cr = C7 ∨ Cr = C8 ∨
      Cr = C9 → |Cr| ≤ C := by
    intro Cr h
    have := abs_nonneg C1; have := abs_nonneg C2; have := abs_nonneg C3; have := abs_nonneg C4
    have := abs_nonneg C5; have := abs_nonneg C6; have := abs_nonneg C7; have := abs_nonneg C8
    have := abs_nonneg C9
    rcases h with h | h | h | h | h | h | h | h | h <;> rw [h, hCdef] <;> linarith
  have hrow : ∀ (Cr g : ℝ), (Cr = C1 ∨ Cr = C2 ∨ Cr = C3 ∨ Cr = C4 ∨ Cr = C5 ∨ Cr = C6 ∨ Cr = C7 ∨
      Cr = C8 ∨ Cr = C9) → (g = -(4 * p.β) ∨ g = -1 + 3 * p.β ∨ g = -(1 : ℝ) ∨ g = -1 + 2 * p.β) →
      Cr * Real.log p.N ^ Cr * envScale p R j t * lamPow p m * p.N ^ g ≤ |Cr| * X := by
    intro Cr g hC hg
    have := row_gain_le (L := L) (E := E) hlog hE0 hNone hβpos hβle (hCabs Cr hC) hg
    calc Cr * Real.log p.N ^ Cr * envScale p R j t * lamPow p m * p.N ^ g
        = Cr * L ^ Cr * E * p.N ^ g := by rw [hLdef, hEdef]; ring
      _ ≤ |Cr| * X := by rw [hXdef]; exact this
  have hlift : ∀ {f : R2 → ℝ} {b Cr : ℝ}, Analysis.cnorm m f ≤ ENNReal.ofReal b → b ≤ |Cr| * X →
      Analysis.cnorm m f ≤ ENNReal.ofReal (|Cr| * X) :=
        fun h hb ↦ h.trans (ENNReal.ofReal_le_ofReal hb)
  have hliftν : ∀ {f : R2 → ℝ} {b Cr : ℝ}, Analysis.cnorm m f ≤
      ENNReal.ofReal (B.nu κ p.N * l * b) →
      b ≤ |Cr| * X → Analysis.cnorm m f ≤ ENNReal.ofReal (B.nu κ p.N * l * (|Cr| * X)) :=
    fun h hb ↦ h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb (mul_nonneg hν hl0)))
  have hcX : ∀ c : ℝ, 0 ≤ |c| * X := fun c ↦ mul_nonneg (abs_nonneg c) hX0
  have hsumθ : |C1| * X + |C2| * X + |C3| * X + |C4| * X ≤ C * X := by
    have : (|C1| + |C2| + |C3| + |C4|) ≤ C := by
      have := abs_nonneg C5; have := abs_nonneg C6; have := abs_nonneg C7; have := abs_nonneg C8
      have := abs_nonneg C9; rw [hCdef]; linarith
    nlinarith
  have hsumω : |C5| * X + |C6| * X + |C7| * X + |C8| * X + |C9| * X ≤ C * X := by
    have : (|C5| + |C6| + |C7| + |C8| + |C9|) ≤ C := by
      have := abs_nonneg C1; have := abs_nonneg C2; have := abs_nonneg C3; have := abs_nonneg C4
      rw [hCdef]; linarith
    nlinarith
  have hfinal : C * X = C * Real.log p.N ^ C * envScale p R j t * lamPow p m * p.N ^
      (-(3 * p.β)) := by
    linarith
  constructor
  · have b1 := hlift (hC1 p hβ hN1 R K Nprev hG hS hA hE t ht l q) (hrow C1 _ (by simp) (by simp))
    have b2 := hlift (hC2 p hβ hN2 R K Nprev hG hS hA hE t ht l q) (hrow C2 _ (by simp) (by simp))
    have b3 := hlift (hC3 p hβ hN3 R K Nprev hG hS hA hE t ht l q) (hrow C3 _ (by simp) (by simp))
    have b4 := hlift (hC4 p hβ hN4 R K Nprev hG hS hE t ht l q) (hrow C4 _ (by simp) (by simp))
    have hadd :=
      (exists_srcBoundAt_of_envBound_auxAdd4 _ _ _ _ l q t m (s1 q) (s2 q) (s3 q) (s4 q)).1
    change Analysis.cnorm m ((Def46.FtTh R p.N (pieceFam Pr p R Nprev j) j).g l q t) ≤ _
    refine hadd.trans ?_
    rw [← hfinal]
    calc _ ≤ ENNReal.ofReal (|C1| * X) + ENNReal.ofReal (|C2| * X) + ENNReal.ofReal (|C3| * X) +
          ENNReal.ofReal (|C4| * X) := add_le_add (add_le_add (add_le_add b1 b2) b3) b4
      _ = ENNReal.ofReal (|C1| * X + |C2| * X + |C3| * X + |C4| * X) :=
          ofReal_add_four (hcX C1) (hcX C2) (hcX C3) (hcX C4)
      _ ≤ ENNReal.ofReal (C * X) := ENNReal.ofReal_le_ofReal hsumθ
  · have hq01 : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    obtain ⟨q', σ, hrepair, hσ⟩ : ∃ (q' : Fin 2) (σ : ℝ),
        (Ftilde Pr p R Nprev j).om.g l q t =
          (fun x ↦ σ * (Def46.FtOmTrig R p.N (pieceFam Pr p R Nprev j) j).g l q' t x) ∧
          |σ| = 1 := by
      rcases hq01 with rfl | rfl
      · exact ⟨1, 1, by funext x; simp [Ftilde, Def46.Ft, trigToOm], by norm_num⟩
      · exact ⟨0, -1, by funext x; simp [Ftilde, Def46.Ft, trigToOm], by norm_num⟩
    rw [hrepair]
    have b5 := hliftν (hC5 p hβ hN5 R K Nprev hG hS hA hE t ht l q') (hrow C5 _ (by simp) (by simp))
    have b6 := hliftν (hC6 p hβ hN6 R K Nprev hG hS hA hE t ht l q') (hrow C6 _ (by simp) (by simp))
    have b7 := hliftν (hC7 p hβ hN7 R K Nprev hG hS hE t ht l q') (hrow C7 _ (by simp) (by simp))
    have b8 := hliftν (hC8 p hβ hN8 R K Nprev hG hS hE t ht l q') (hrow C8 _ (by simp) (by simp))
    have b9 := hliftν (hC9 p hβ hN9 R K Nprev hG hS hE t ht l q') (hrow C9 _ (by simp) (by simp))
    have hadd :=
      (exists_srcBoundAt_of_envBound_auxAdd5 _ _ _ _ _ l q' t m (s5 q') (s6 q') (s7 q') (s8 q')
        (s9 q')).1
    have htrig : Analysis.cnorm m ((Def46.FtOmTrig R p.N (pieceFam Pr p R Nprev j) j).g l q' t) ≤
        ENNReal.ofReal (B.nu κ p.N * l * (C * X)) := by
      refine hadd.trans ?_
      set ν := B.nu κ p.N * l
      have hν0 : 0 ≤ ν := mul_nonneg hν hl0
      have hνX : ∀ c : ℝ, 0 ≤ ν * (|c| * X) := fun c ↦ mul_nonneg hν0 (hcX c)
      calc _ ≤ ENNReal.ofReal (ν * (|C5| * X)) + ENNReal.ofReal (ν * (|C6| * X)) +
            ENNReal.ofReal (ν * (|C7| * X)) + ENNReal.ofReal (ν * (|C8| * X)) +
            ENNReal.ofReal (ν * (|C9| * X)) :=
            add_le_add (add_le_add (add_le_add (add_le_add b5 b6) b7) b8) b9
        _ = ENNReal.ofReal (ν * (|C5| * X + |C6| * X + |C7| * X + |C8| * X + |C9| * X)) := by
            rw [mul_add, mul_add, mul_add, mul_add]
            exact ofReal_add_five (hνX C5) (hνX C6) (hνX C7) (hνX C8) (hνX C9)
        _ ≤ ENNReal.ofReal (ν * (C * X)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsumω hν0)
    have := cnorm_const_mul_le_of_le (mul_nonneg (mul_nonneg hν hl0) (by positivity)) htrig σ
    rw [hσ, one_mul] at this
    rw [← hfinal]
    exact this

/-- The coefficients of an evolved presentation `solOp R N s H` at time `t`: the entries of
`R̂(t, s)` times the coefficients of `H` at time `s` pulled back by `Φ(s, t)`, with the vorticity
scaled by `ν l`. -/
private theorem exists_envBoundAt_of_srcBound_auxK {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (N : ℝ)
    (H : Pres2) (l : ℕ) (q : Fin 2) (s t : ℝ) (x : R2) :
    (solOp R N s H).th.g l q t x =
      (R.Rhat t s (e 0)) 0 * H.th.coef l q s (R.Phi s t x) +
        ((R.Rhat t s (e 1)) 0 / (B.nu κ N * l)) * H.om.coef l q s (R.Phi s t x) ∧
    (solOp R N s H).om.g l q t x = (B.nu κ N * l) *
      ((R.Rhat t s (e 0)) 1 * H.th.coef l q s (R.Phi s t x) +
        ((R.Rhat t s (e 1)) 1 / (B.nu κ N * l)) * H.om.coef l q s (R.Phi s t x)) := by
  simp only [solOp, solOpPair, RecipeKin.backLabel, map_add, map_smul, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  constructor <;> ring

/-- Chain rule bound for composition with a linear map of norm at most `γ`:
`|∂^w (F ∘ A)| ≤ (2γ) ^ |w| Mb` when all derivatives of `F` up to that order are at most `Mb`. -/
private theorem exists_envBoundAt_of_srcBound_auxChain (A : R2 →L[ℝ] R2) (γ : ℝ) (hγ : ‖A‖ ≤ γ)
    (w : List (Fin 2))
    (F : R2 → ℝ) (Mb : ℝ) (hM : 0 ≤ Mb) (hF : ContDiff ℝ w.length F)
    (hb : ∀ v : List (Fin 2), v.length ≤ w.length → ∀ y, |iteratedPartialDeriv v F y| ≤ Mb)
    (x : R2) :
    |iteratedPartialDeriv w (fun x ↦ F (A x)) x| ≤ (2 * γ) ^ w.length * Mb := by
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans hγ
  have hK : ∀ i j : Fin 2, |A (EuclideanSpace.single i (1 : ℝ)) j| ≤ γ := by
    intro i j
    calc |A (EuclideanSpace.single i (1 : ℝ)) j| =
          ‖A (EuclideanSpace.single i (1 : ℝ)) j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A (EuclideanSpace.single i (1 : ℝ))‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖A‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := A.le_opNorm _
      _ = ‖A‖ := by simp
      _ ≤ γ := hγ
  exact Analysis.abs_iteratedPartialDeriv_comp_clm_le A γ hK hγ0 w F Mb hM hF hb x

/-- Derivative bound for a combination `c₀ gθ ∘ A + c₁ gω ∘ A`, the form of an evolved coefficient,
given `|c₀| ≤ ρ` and `|c₁| Mω ≤ ρ Mθ`. -/
theorem abs_deriv_evolved_coef_le (A : R2 →L[ℝ] R2) (γ : ℝ) (hγA : ‖A‖ ≤ γ) (hγ1 : 1 ≤ γ)
    (gθ gω : R2 → ℝ) (hgθ : ContDiff ℝ (⊤ : ℕ∞) gθ) (hgω : ContDiff ℝ (⊤ : ℕ∞) gω)
    (m : ℕ) (Mθ Mω : ℝ)
    (hMθ : 0 ≤ Mθ) (hMω : 0 ≤ Mω)
    (hbθ : ∀ v : List (Fin 2), v.length ≤ m → ∀ y, |iteratedPartialDeriv v gθ y| ≤ Mθ)
    (hbω : ∀ v : List (Fin 2), v.length ≤ m → ∀ y, |iteratedPartialDeriv v gω y| ≤ Mω)
    (c0 c1 ρ : ℝ) (hρ : 0 ≤ ρ) (hc0 : |c0| ≤ ρ) (hc1 : |c1| * Mω ≤ ρ * Mθ)
    (w : List (Fin 2)) (hw : w.length ≤ m) (x : R2) :
    |iteratedPartialDeriv w (fun x ↦ c0 * gθ (A x) + c1 * gω (A x)) x| ≤
        2 * ρ * (2 * γ) ^ m * Mθ := by
  have hsθ : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ gθ (A x)) := hgθ.comp A.contDiff
  have hsω : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ gω (A x)) := hgω.comp A.contDiff
  have h1 : ContDiff ℝ w.length (fun x ↦ c0 * gθ (A x)) :=
    contDiff_const.mul (hsθ.of_le (by exact_mod_cast le_top))
  have h2 : ContDiff ℝ w.length (fun x ↦ c1 * gω (A x)) :=
    contDiff_const.mul (hsω.of_le (by exact_mod_cast le_top))
  rw [Analysis.iterPartial_add h1 h2 w le_rfl]
  simp only [Analysis.iterPartial_const_mul]
  have eθ := exists_envBoundAt_of_srcBound_auxChain A γ hγA w gθ Mθ hMθ
    (hgθ.of_le (by exact_mod_cast le_top)) (fun v hv y ↦ hbθ v (hv.trans hw) y) x
  have eω := exists_envBoundAt_of_srcBound_auxChain A γ hγA w gω Mω hMω
    (hgω.of_le (by exact_mod_cast le_top)) (fun v hv y ↦ hbω v (hv.trans hw) y) x
  have h2γ : (2 * γ) ^ w.length ≤ (2 * γ) ^ m := pow_le_pow_right₀ (by linarith) hw
  have hγm : 0 ≤ (2 * γ) ^ m := by positivity
  calc |c0 * iteratedPartialDeriv w (fun x ↦ gθ (A x)) x +
        c1 * iteratedPartialDeriv w (fun x ↦ gω (A x)) x|
      ≤ |c0| * |iteratedPartialDeriv w (fun x ↦ gθ (A x)) x| +
        |c1| * |iteratedPartialDeriv w (fun x ↦ gω (A x)) x| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ ρ * ((2 * γ) ^ m * Mθ) + |c1| * ((2 * γ) ^ m * Mω) := by
        apply add_le_add
        · exact mul_le_mul hc0 (eθ.trans (mul_le_mul_of_nonneg_right h2γ hMθ)) (abs_nonneg _) hρ
        · exact mul_le_mul_of_nonneg_left
              (eω.trans (mul_le_mul_of_nonneg_right h2γ hMω)) (abs_nonneg _)
    _ = ρ * (2 * γ) ^ m * Mθ + (2 * γ) ^ m * (|c1| * Mω) := by ring
    _ ≤ ρ * (2 * γ) ^ m * Mθ + (2 * γ) ^ m * (ρ * Mθ) := by nlinarith
    _ = 2 * ρ * (2 * γ) ^ m * Mθ := by ring

/-- A `C^m` bound `r` bounds every derivative of order at most `m` pointwise by `max r 0`. -/
theorem abs_iteratedPartialDeriv_le_of_cnorm_le {m : ℕ} {g : R2 → ℝ} {r : ℝ}
    (h : Analysis.cnorm m g ≤ ENNReal.ofReal r)
    (v : List (Fin 2)) (hv : v.length ≤ m) (y : R2) : |iteratedPartialDeriv v g y| ≤ max r 0 :=
  Analysis.abs_iterPartial_le_of_cnorm_le (le_max_right _ _)
    (h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) v hv y

/-- Pointwise derivative bounds for the coefficients of the negation of a presentation from `C^m`
bounds of its coefficients. -/
theorem abs_deriv_neg_coef_le (P : Analysis.Pres) (l : ℕ) (q : Fin 2) (s : ℝ) (m : ℕ) {r : ℝ}
    (h : Analysis.cnorm m (P.g l q s) ≤ ENNReal.ofReal r) :
    ∀ v : List (Fin 2), v.length ≤ m →
    ∀ y, |iteratedPartialDeriv v ((Analysis.Pres.neg P).coef l q s) y| ≤ max r 0 := by
  intro v hv y
  rcases Analysis.coef_eq_g_or_eq_zero (Analysis.Pres.neg P) l q s with hc | hc <;> rw [hc]
  · have hneg : (Analysis.Pres.neg P).g l q s = fun y ↦ (-1) * P.g l q s y := by
      funext y; simp [Analysis.Pres.neg]
    rw [hneg, Analysis.iterPartial_const_mul, abs_mul]
    simp only [abs_neg, abs_one, one_mul]
    exact abs_iteratedPartialDeriv_le_of_cnorm_le h v hv y
  · rw [Analysis.iterPartial_zero v]; simp

/-- The propagator step of `exists_envBoundAt_of_srcBound`: for `s ≤ t`, the norm of `R̂(t, s)`
times the source bound `Ch (log N) ^ Ch envScale_j(s) λ_m N ^ (-3β)` at `s` is at most
`|Ch| CR' (log N) ^ |Ch| envScale_j(t) λ_m N ^ (-3β)`. -/
private theorem envBound_propagator_le {p : LayerParams} {R : RecipeKin κ p.M B} {K : S4Const}
    (hS : S4Hyp R p K) (hA : AmpBound p R) (hNpos : 0 < p.N) (hlog : 1 ≤ Real.log p.N)
    (j m : ℕ) (Ch : ℝ) {s t : ℝ} (ht : t ∈ Icc B.tIn B.τ) (hs : s ∈ Icc B.tIn t) :
    ‖R.Rhat t s‖ * max (Ch * (Real.log p.N ^ Ch * envScale p R j s * lamPow p m *
        p.N ^ (-(3 * p.β)))) 0 ≤
      |Ch| * K.CR' * (Real.log p.N ^ |Ch| * envScale p R j t * lamPow p m *
        p.N ^ (-(3 * p.β))) := by
  set L := Real.log p.N with hLdef
  set W : ℝ := L ^ Ch * envScale p R j s * lamPow p m * p.N ^ (-(3 * p.β)) with hWdef
  have hLpos : 0 < L := by linarith
  have hs' : s ∈ Icc B.tIn B.τ := ⟨hs.1, hs.2.trans ht.2⟩
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have hW0 : 0 ≤ W := by
    have : 0 < L ^ Ch := Real.rpow_pos_of_pos hLpos _
    have : 0 < p.N ^ (-(3 * p.β)) := Real.rpow_pos_of_pos hNpos _
    have : 0 ≤ envScale p R j s :=
      mul_nonneg (mul_nonneg (hA s hs').1 hth.le) (Real.rpow_nonneg hNpos.le _)
    have := lamPow_pos p m
    simp only [hWdef]; positivity
  have hmax : max (Ch * W) 0 ≤ |Ch| * W :=
    max_le (mul_le_mul_of_nonneg_right (le_abs_self _) hW0) (mul_nonneg (abs_nonneg _) hW0)
  have hprop := hS.propagator s hs' t ht hs.2
  have hLCh : L ^ Ch ≤ L ^ |Ch| := Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  have hrest : 0 ≤ p.thetaSeed * p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) * lamPow p m * p.N ^
      (-(3 * p.β)) := by
    have := lamPow_pos p m
    positivity
  calc ‖R.Rhat t s‖ * max (Ch * W) 0 ≤ ‖R.Rhat t s‖ * (|Ch| * W) :=
        mul_le_mul_of_nonneg_left hmax (norm_nonneg _)
    _ = |Ch| * L ^ Ch * ((‖R.Rhat t s‖ * R.growth s) *
          (p.thetaSeed * p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) *
            lamPow p m * p.N ^ (-(3 * p.β)))) := by
        simp only [hWdef, envScale]; ring
    _ ≤ |Ch| * L ^ |Ch| * ((K.CR' * R.growth t) *
          (p.thetaSeed * p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) *
            lamPow p m * p.N ^ (-(3 * p.β)))) := by
        have h0 : 0 ≤ (‖R.Rhat t s‖ * R.growth s) := mul_nonneg (norm_nonneg _) (hA s hs').1
        apply mul_le_mul (mul_le_mul_of_nonneg_left hLCh (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hprop hrest) (mul_nonneg h0 hrest)
        exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hLpos.le _)
    _ = _ := by simp only [envScale]; ring

/-- The gain of `exists_envBoundAt_of_srcBound`: the length `T_era` of the stage, the propagator
constant `CR'` and `γ* ^ m` are powers of the gauge `(log N) ^ Cg`, and the factor `N ^ (-3β)` of
the source bound leaves the factor `N ^ (-2β)` that turns `envScale_j` into `envScale_(j + 1)`. -/
private theorem envBound_gain_le {p : LayerParams} {R : RecipeKin κ p.M B} {K : S4Const}
    {Nprev Cg Ch C L Q : ℝ} (hG : GaugeHyp κ p B K Nprev Cg) (m j : ℕ) (t : ℝ)
    (hCdef : C = 2 ^ (m + 1) * |Ch| + |Ch| + ((m : ℝ) + 2) * |Cg| + 1) (hLdef : L = Real.log p.N)
    (hQdef : Q = |Ch| * K.CR' * (L ^ |Ch| * envScale p R j t * lamPow p m * p.N ^ (-(3 * p.β))))
    (hγ1 : 1 ≤ p.gammaStar) (henv : 0 ≤ envScale p R j t) :
    K.Tera * (2 * (2 * p.gammaStar) ^ m * Q) ≤ C * L ^ C * envScale p R (j + 1) t * lamPow p m := by
  subst hQdef
  obtain ⟨hNpos, hlog, _, _⟩ := gauge_basic_bounds p hG
  rw [← hLdef] at hlog
  have hLpos : 0 < L := by linarith
  have hγpos : 0 < p.gammaStar := by linarith
  have hCR := K.CR'_pos
  have hT : 0 ≤ K.Tera := K.Tera_pos.le
  have hlam := lamPow_pos p m
  have hgauge : p.gauge Cg = L ^ Cg := by rw [hLdef]; rfl
  have hTg : K.Tera ≤ L ^ Cg := hgauge ▸ hG.Tera
  have hRg : K.CR' ≤ L ^ Cg := hgauge ▸ hG.CR'
  have hγg : p.gammaStar ≤ L ^ Cg := hgauge ▸ hG.gammaStar
  have henv1 : envScale p R (j + 1) t = envScale p R j t * p.N ^ (-(2 * p.β)) := by
    unfold envScale
    rw [show (-(2 * p.β * (((j + 1 : ℕ) : ℝ) - 1))) = -(2 * p.β * ((j : ℝ) - 1)) + -(2 * p.β) by
      push_cast; ring, Real.rpow_add hNpos]
    ring
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hNβ : p.N ^ (-(3 * p.β)) ≤ p.N ^ (-(2 * p.β)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_pos])
  have hpow : p.gammaStar ^ m * K.CR' * K.Tera ≤ L ^ (Cg * ((m : ℝ) + 2)) := by
    calc p.gammaStar ^ m * K.CR' * K.Tera ≤ (L ^ Cg) ^ m * L ^ Cg * L ^ Cg := by
          apply mul_le_mul (mul_le_mul (pow_le_pow_left₀ hγpos.le hγg m) hRg
              hCR.le (by positivity))
            hTg hT (by positivity)
      _ = L ^ (Cg * ((m : ℝ) + 2)) := by
          rw [← Real.rpow_natCast (L ^ Cg) m, ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos,
            ← Real.rpow_add hLpos]; ring_nf
  have hLtot : L ^ |Ch| * L ^ (Cg * ((m : ℝ) + 2)) ≤ L ^ C := by
    rw [← Real.rpow_add hLpos]
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have : Cg * ((m : ℝ) + 2) ≤ ((m : ℝ) + 2) * |Cg| := by
      nlinarith [le_abs_self Cg, abs_nonneg Cg]
    have : 0 ≤ 2 ^ (m + 1) * |Ch| := by positivity
    rw [hCdef]; linarith
  have hC1 : 2 ^ (m + 1) * |Ch| ≤ C := by
    have := abs_nonneg Ch; have := abs_nonneg Cg; rw [hCdef]; nlinarith
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  have hE0 : 0 ≤ envScale p R j t * lamPow p m := mul_nonneg henv hlam.le
  calc K.Tera * (2 * (2 * p.gammaStar) ^ m *
        (|Ch| * K.CR' * (L ^ |Ch| * envScale p R j t * lamPow p m * p.N ^ (-(3 * p.β)))))
      = (2 ^ (m + 1) * |Ch|) * (p.gammaStar ^ m * K.CR' * K.Tera) * L ^ |Ch| *
          (envScale p R j t * lamPow p m) * p.N ^ (-(3 * p.β)) := by ring
    _ ≤ C * L ^ (Cg * ((m : ℝ) + 2)) * L ^ |Ch| * (envScale p R j t * lamPow p m) * p.N ^
        (-(2 * p.β)) := by
        have : 0 ≤ L ^ |Ch| := Real.rpow_nonneg hLpos.le _
        have : 0 ≤ L ^ (Cg * ((m : ℝ) + 2)) := Real.rpow_nonneg hLpos.le _
        have : 0 ≤ p.gammaStar ^ m * K.CR' * K.Tera := by positivity
        have : 0 ≤ p.N ^ (-(3 * p.β)) := Real.rpow_nonneg hNpos.le _
        gcongr
    _ = C * (L ^ |Ch| * L ^ (Cg * ((m : ℝ) + 2))) *
        (envScale p R j t * lamPow p m * p.N ^ (-(2 * p.β))) := by
        linarith
    _ ≤ C * L ^ C * (envScale p R j t * lamPow p m * p.N ^ (-(2 * p.β))) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLtot hC0)
        have : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
        positivity
    _ = C * L ^ C * envScale p R (j + 1) t * lamPow p m := by rw [henv1]; ring

/-- The coefficient `a / (ν l)` of the vorticity slot against its bound `max (ν l X) 0`: when
`|a| ≤ n` and `0 < ν`, the product is at most `n max X 0`. For `l = 0` the left side vanishes. -/
private theorem abs_div_mul_max_le {a n ν X : ℝ} {l : ℕ} (hν : 0 < ν) (ha : |a| ≤ n) :
    |a / (ν * l)| * max (ν * l * X) 0 ≤ n * max X 0 := by
  have hM0 : 0 ≤ max X 0 := le_max_right _ _
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    simp only [Nat.cast_zero, mul_zero, div_zero, abs_zero, zero_mul]
    exact mul_nonneg ((abs_nonneg a).trans ha) hM0
  · have hνl : 0 < ν * l := mul_pos hν (by exact_mod_cast hlpos)
    have hmaxeq : max (ν * l * X) 0 = ν * l * max X 0 := by
      rw [mul_max_of_nonneg _ _ hνl.le, mul_zero]
    rw [hmaxeq, abs_div, abs_of_pos hνl]
    calc |a| / (ν * l) * (ν * l * max X 0) = |a| * max X 0 := by field_simp
      _ ≤ n * max X 0 := mul_le_mul_of_nonneg_right ha hM0

/-- Pulling a point back with the propagator: `‖x‖ ≤ ‖Φ(t, s)‖ ‖Φ(s, t) x‖` for `s` and `t` in the
stage, since `Φ(t, s)` inverts `Φ(s, t)`. -/
private theorem norm_le_opNorm_mul_norm_Phi (R : RecipeKin κ M B) (hwf : B.WellFormed) {s t : ℝ}
    (hs : s ∈ Icc B.tIn B.τ) (ht : t ∈ Icc B.tIn B.τ) (x : R2) :
    ‖x‖ ≤ ‖R.Phi t s‖ * ‖R.Phi s t x‖ := by
  have hinv : R.Phi t s (R.Phi s t x) = x := by
    have h := linPropagator_inv (fun t ↦ B.D t) B.tIn B.τ (continuousOn_D _ hwf) R.Phi R.flow s hs
      t ht
    simpa using DFunLike.congr_fun h x
  calc ‖x‖ = ‖R.Phi t s (R.Phi s t x)‖ := by rw [hinv]
    _ ≤ ‖R.Phi t s‖ * ‖R.Phi s t x‖ := ContinuousLinearMap.le_opNorm _ _

/-- The `C^m` norm of a time integral `x ↦ ∫ s in a..t, F s x` is at most `b T` when the slices
`F s` are smooth with support in a fixed ball, their derivatives up to order `m` are at most `b`,
and `|t - a| ≤ T`. -/
private theorem cnorm_intervalIntegral_le_of_abs_le {a t b T r : ℝ} {m : ℕ} {F : ℝ → R2 → ℝ}
    (hat : a ≤ t)
    (hF : (∀ s ∈ Icc a t, ContDiff ℝ (⊤ : ℕ∞) (F s)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w (F qz.1) qz.2) (Icc a t ×ˢ univ))
    (hsupp : ∀ s ∈ Icc a t, tsupport (F s) ⊆ Metric.closedBall (0 : R2) r)
    (hb : ∀ s ∈ Icc a t, ∀ w : List (Fin 2), w.length ≤ m → ∀ x,
      |iteratedPartialDeriv w (F s) x| ≤ b)
    (hb0 : 0 ≤ b) (hT : |t - a| ≤ T) :
    Analysis.cnorm m (fun x ↦ ∫ s in a..t, F s x) ≤ ENNReal.ofReal (b * T) := by
  have hbd := Analysis.Reg_auxD_bound_of_supp hF hsupp
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  rw [Analysis.Reg_auxD_int_iter a t hF hbd ⟨hat, le_rfl⟩ w]
  have hptw : ∀ s ∈ Set.uIoc a t, ‖iteratedPartialDeriv w (F s) x‖ ≤ b := by
    intro s hs
    rw [Set.uIoc_of_le hat] at hs
    rw [Real.norm_eq_abs]; exact hb s ⟨hs.1.le, hs.2⟩ w hw x
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hptw
  rw [Real.norm_eq_abs] at hI
  exact hI.trans (mul_le_mul_of_nonneg_left hT hb0)

/-- Source bounds give envelope bounds. Above a threshold, if the error passed on by piece `j`
satisfies `SrcBoundAt` with constant `Ch` at all times, the next piece `j + 1`, its Duhamel
integral, satisfies `EnvBoundAt` with some constant `C`. The gain `N ^ (-3β)` pays for the
propagator and the length of the stage, and leaves the factor `N ^ (-2β)` between consecutive
envelope scales. -/
private theorem exists_envBoundAt_of_srcBound (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ Ch : ℝ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      (∀ s ∈ Icc B.tIn B.τ, SrcBoundAt Pr p R Nprev Ch j m s) →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt Pr p R Nprev C (j + 1) m t := by
  obtain ⟨N0, hMain⟩ := piece_smooth_auxMain Pr β Cg
  refine ⟨N0, fun m j hj Ch ↦ ⟨2 ^ (m + 1) * |Ch| + |Ch| + ((m : ℝ) + 2) * |Cg| + 1, ?_⟩⟩
  intro p hβ hN κ B R K Nprev hG hS hA hSrc t ht l q
  obtain ⟨hNpos, hlog, _, _⟩ := gauge_basic_bounds p hG
  obtain ⟨hr, hpos, hξ, hFs, hFam⟩ := hMain p hβ hN R K Nprev hG hS
  have hwf := hS.wf
  have hN0 : p.N ≠ 0 := hNpos.ne'
  set C : ℝ := 2 ^ (m + 1) * |Ch| + |Ch| + ((m : ℝ) + 2) * |Cg| + 1 with hCdef
  set L := Real.log p.N with hLdef
  have hLpos : 0 < L := by linarith
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  obtain ⟨hFtTh, hFtOm⟩ := piece_smooth_auxFt R p.N hN0 hwf hr hpos hξ
    (Z := pieceFam Pr p R Nprev j)
    (fun i ↦ ⟨fun l sl ↦ (hFam j i l sl).1, fun l sl ↦ (hFam j i l sl).2⟩) (hFs j) j
  obtain ⟨H, hHdef⟩ : ∃ H : Pres2, H = Pres2.neg (Ftilde Pr p R Nprev j) := ⟨_, rfl⟩
  have hHth : ∀ (l : ℕ) (sl : Fin 2), (∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (H.th.g l sl tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w (H.th.g l sl qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ) := by rw [hHdef]; exact Analysis.Reg_auxD_P_neg hFtTh
  have hHom : ∀ (l : ℕ) (sl : Fin 2), (∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (H.om.g l sl tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w (H.om.g l sl qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ) := by rw [hHdef]; exact Analysis.Reg_auxD_P_neg hFtOm
  obtain ⟨hΦc, hRc⟩ := piece_smooth_auxProps R hwf hG.Aflat.1 hξ
  obtain ⟨hKθ, hKω⟩ := piece_smooth_auxSol R p.N hΦc hRc hHth hHom l q
  have hpiece : piece Pr p R Nprev (j + 1) = duhamel R p.N H := by
    rw [hHdef]; exact (piece_succ Pr p R Nprev).2.2 j hj
  have hγ1 : 1 ≤ p.gammaStar := by
    have h1 := hS.deform B.tIn htIn B.tIn htIn
    rwa [R.flow.init B.tIn htIn, ContinuousLinearMap.norm_id] at h1
  have hγpos : 0 < p.gammaStar := by linarith
  obtain ⟨hk0, _, _⟩ := hG.kappa
  obtain ⟨hA1, _⟩ := hG.Aflat
  have hνdef : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hApos : 0 < B.Aflat := by linarith
  have hνpos : 0 < B.nu κ p.N := by cas
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have hlam : 0 < lamPow p m := by unfold lamPow; exact Real.rpow_pos_of_pos hNpos _
  have henv : ∀ i, ∀ s ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i s := fun i s hs ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA s hs).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  set W : ℝ → ℝ := fun s ↦ L ^ Ch * envScale p R j s * lamPow p m * p.N ^ (-(3 * p.β)) with hWdef
  set Q : ℝ := |Ch| * K.CR' *
      (L ^ |Ch| * envScale p R j t * lamPow p m * p.N ^ (-(3 * p.β))) with hQdef
  have hCR := K.CR'_pos
  have hQ0 : 0 ≤ Q := by
    have : 0 < L ^ |Ch| := Real.rpow_pos_of_pos hLpos _
    have : 0 < p.N ^ (-(3 * p.β)) := Real.rpow_pos_of_pos hNpos _
    have := henv j t ht; simp only [hQdef]; positivity
  have hkey : ∀ s ∈ Icc B.tIn t, ‖R.Rhat t s‖ * max (Ch * W s) 0 ≤ Q :=
    fun s hs ↦ envBound_propagator_le hS hA hNpos hlog j m Ch ht hs
  have hbθ : ∀ s ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ m → ∀ y,
      |iteratedPartialDeriv v (H.th.coef l q s) y| ≤ max (Ch * W s) 0 := by
    intro s hs v hv y
    have h1 := (hSrc s hs l q).1
    have h1' : Analysis.cnorm m ((Ftilde Pr p R Nprev j).th.g l q s) ≤
        ENNReal.ofReal (Ch * W s) := by
      refine h1.trans (le_of_eq ?_); congr 1; simp only [hWdef, hLdef]; ring
    rw [hHdef]; exact abs_deriv_neg_coef_le _ l q s m h1' v hv y
  have hbω : ∀ s ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ m → ∀ y,
      |iteratedPartialDeriv v (H.om.coef l q s) y| ≤ max (B.nu κ p.N * l * (Ch * W s)) 0 := by
    intro s hs v hv y
    have h1 := (hSrc s hs l q).2
    have h1' : Analysis.cnorm m ((Ftilde Pr p R Nprev j).om.g l q s) ≤
        ENNReal.ofReal (B.nu κ p.N * l * (Ch * W s)) := by
      refine h1.trans (le_of_eq ?_); congr 1; simp only [hWdef, hLdef]; ring
    rw [hHdef]; exact abs_deriv_neg_coef_le _ l q s m h1' v hv y
  have hcθ : ∀ s ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (H.th.coef l q s) :=
    fun s hs ↦ (Analysis.Reg_auxD_P_coef hHth l q).1 s hs
  have hcω : ∀ s ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (H.om.coef l q s) :=
    fun s hs ↦ (Analysis.Reg_auxD_P_coef hHom l q).1 s hs
  have hint : ∀ (i : Fin 2), ∀ s ∈ Icc B.tIn t, ∀ w : List (Fin 2), w.length ≤ m → ∀ x,
      |iteratedPartialDeriv w (fun x ↦ (R.Rhat t s (e 0)) i * H.th.coef l q s (R.Phi s t x) +
        ((R.Rhat t s (e 1)) i / (B.nu κ p.N * l)) * H.om.coef l q s (R.Phi s t x)) x| ≤
        2 * (2 * p.gammaStar) ^ m * Q := by
    intro i s hs w hw x
    have hs' : s ∈ Icc B.tIn B.τ := ⟨hs.1, hs.2.trans ht.2⟩
    have hM0 : 0 ≤ max (Ch * W s) 0 := le_max_right _ _
    have hMω0 : 0 ≤ max (B.nu κ p.N * l * (Ch * W s)) 0 := le_max_right _ _
    have hc1 := abs_div_mul_max_le (X := Ch * W s) (l := l) hνpos
      (abs_apply_e_le_opNorm (R.Rhat t s) i 1)
    have hcore := abs_deriv_evolved_coef_le (R.Phi s t) p.gammaStar (hS.deform t ht s hs') hγ1
      (H.th.coef l q s) (H.om.coef l q s) (hcθ s hs') (hcω s hs') m _ _ hM0 hMω0
        (hbθ s hs') (hbω s hs')
      ((R.Rhat t s (e 0)) i) ((R.Rhat t s (e 1)) i / (B.nu κ p.N * l)) ‖R.Rhat t s‖ (norm_nonneg _)
      (abs_apply_e_le_opNorm _ i 0) hc1 w hw x
    refine hcore.trans ?_
    have := hkey s hs
    calc 2 * ‖R.Rhat t s‖ * (2 * p.gammaStar) ^ m * max (Ch * W s) 0
        = 2 * (2 * p.gammaStar) ^ m * (‖R.Rhat t s‖ * max (Ch * W s) 0) := by ring
      _ ≤ 2 * (2 * p.gammaStar) ^ m * Q := mul_le_mul_of_nonneg_left this (by positivity)
  obtain ⟨hsupp1, hsupp2⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS
    |> fun h ↦ (⟨fun s hs ↦ (h s hs).1, fun s hs ↦ (h s hs).2⟩ :
      (∀ s ∈ Icc B.tIn B.τ, _) ∧ (∀ s ∈ Icc B.tIn B.τ, _))
  have hvan0 : ∀ s ∈ Icc B.tIn B.τ, ∀ y : R2, p.gammaStar * p.ell < ‖y‖ →
      H.th.coef l q s y = 0 ∧ H.om.coef l q s y = 0 := by
    intro s hs y hy
    have hyb : y ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hθ0 : ∀ (l' : ℕ) (q' : Fin 2), ∀ y ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell),
        (Ftilde Pr p R Nprev j).th.g l' q' s y = 0 := fun l' q' y hy ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hy (hsupp2 s hs (((hsupp1 s hs) j hj l' q').2.2.1 hm))
    have hω0 : ∀ (l' : ℕ) (q' : Fin 2), ∀ y ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell),
        (Ftilde Pr p R Nprev j).om.g l' q' s y = 0 := fun l' q' y hy ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hy (hsupp2 s hs (((hsupp1 s hs) j hj l' q').2.2.2 hm))
    rw [hHdef]
    exact ⟨pres_coef_eq_zero_off (pres_neg_eq_zero_off hθ0) l q y hyb,
      pres_coef_eq_zero_off (pres_neg_eq_zero_off hω0) l q y hyb⟩
  have hvan : ∀ s ∈ Icc B.tIn B.τ, ∀ x : R2, p.gammaStar * (p.gammaStar * p.ell) < ‖x‖ →
      (solOp R p.N s H).th.g l q t x = 0 ∧ (solOp R p.N s H).om.g l q t x = 0 := by
    intro s hs x hx
    have hy : p.gammaStar * p.ell < ‖R.Phi s t x‖ := by
      by_contra hle
      push Not at hle
      have := (norm_le_opNorm_mul_norm_Phi R hwf hs ht x).trans
        (mul_le_mul (hS.deform s hs t ht) hle (norm_nonneg _) hγpos.le)
      linarith
    obtain ⟨h0, h1⟩ := hvan0 s hs _ hy
    obtain ⟨eθ, eω⟩ := exists_envBoundAt_of_srcBound_auxK R p.N H l q s t x
    rw [eθ, eω, h0, h1]
    simp
  have hT : 0 ≤ K.Tera := K.Tera_pos.le
  have hTt : |t - B.tIn| ≤ K.Tera := by
    rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2, hS.eraLength]
  have hBnd0 : 0 ≤ 2 * (2 * p.gammaStar) ^ m * Q := by positivity
  have hgain : K.Tera * (2 * (2 * p.gammaStar) ^ m * Q) ≤
      C * L ^ C * envScale p R (j + 1) t * lamPow p m :=
    envBound_gain_le hG m j t hCdef hLdef hQdef hγ1 (henv j t ht)
  have hslot : ∀ (i : Fin 2) (pref : ℝ), 0 ≤ pref →
      (∀ s x, (if i = 0 then (solOp R p.N s H).th.g l q t x else (solOp R p.N s H).om.g l q t x) =
        pref * ((R.Rhat t s (e 0)) i * H.th.coef l q s (R.Phi s t x) +
          ((R.Rhat t s (e 1)) i / (B.nu κ p.N * l)) * H.om.coef l q s (R.Phi s t x))) →
      Analysis.cnorm m (fun x ↦ ∫ s in B.tIn..t,
        (if i = 0 then (solOp R p.N s H).th.g l q t x else (solOp R p.N s H).om.g l q t x)) ≤
        ENNReal.ofReal (pref * (C * L ^ C * envScale p R (j + 1) t * lamPow p m)) := by
    intro i pref hpref hform
    have hpk : (∀ s ∈ Icc B.tIn t, ContDiff ℝ (⊤ : ℕ∞) ((fun s x ↦
        (if i = 0 then (solOp R p.N s H).th.g l q t x else (solOp R p.N s H).om.g l q t x)) s)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((fun s x ↦
        (if i = 0 then (solOp R p.N s H).th.g l q t x else (solOp R p.N s H).om.g l q t x))
          qz.1) qz.2)
          (Icc B.tIn t ×ˢ univ) := by
      have hmaps : MapsTo (fun s : ℝ ↦ (t, s)) (Icc B.tIn t) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) :=
        fun s hs ↦ mk_mem_prod ht ⟨hs.1, hs.2.trans ht.2⟩
      have hcont : ContinuousOn (fun s : ℝ ↦ (t, s)) (Icc B.tIn t) :=
        (continuousOn_const.prodMk continuousOn_id)
      by_cases hi : i = 0
      · have := Analysis.Reg_auxD_param hcont hmaps hKθ
        simp only [hi, ite_true]
        exact this
      · have := Analysis.Reg_auxD_param hcont hmaps hKω
        simp only [hi, ite_false]
        exact this
    have hsuppK : ∀ s ∈ Icc B.tIn t, tsupport ((fun s x ↦
        (if i = 0 then (solOp R p.N s H).th.g l q t x else (solOp R p.N s H).om.g l q t x)) s) ⊆
        Metric.closedBall (0 : R2) (p.gammaStar * (p.gammaStar * p.ell)) := by
      intro s hs
      apply BoussinesqBlowup.Evolution.tsupport_subset_of_vanish
      intro x hx
      have hs' : s ∈ Icc B.tIn B.τ := ⟨hs.1, hs.2.trans ht.2⟩
      obtain ⟨h0, h1⟩ := hvan s hs' x hx
      by_cases hi : i = 0 <;> simp [hi, h0, h1]
    refine (cnorm_intervalIntegral_le_of_abs_le ht.1 hpk hsuppK (fun s hs w hw x ↦ ?_)
      (mul_nonneg hpref hBnd0) hTt).trans (ENNReal.ofReal_le_ofReal ?_)
    · have hfun :
          (fun x ↦
            (if i = 0 then (solOp R p.N s H).th.g l q t x else (solOp R p.N s H).om.g l q t x)) =
          fun x ↦ pref * ((R.Rhat t s (e 0)) i * H.th.coef l q s (R.Phi s t x) +
            ((R.Rhat t s (e 1)) i / (B.nu κ p.N * l)) *
              H.om.coef l q s (R.Phi s t x)) := funext (hform s)
      change |iteratedPartialDeriv w (fun x ↦ (if i = 0 then (solOp R p.N s H).th.g l q t x
        else (solOp R p.N s H).om.g l q t x)) x| ≤ _
      rw [hfun, Analysis.iterPartial_const_mul, abs_mul, abs_of_nonneg hpref]
      exact mul_le_mul_of_nonneg_left (hint i s hs w hw x) hpref
    · calc pref * (2 * (2 * p.gammaStar) ^ m * Q) * K.Tera
          = pref * (K.Tera * (2 * (2 * p.gammaStar) ^ m * Q)) := by ring
        _ ≤ pref * (C * L ^ C * envScale p R (j + 1) t * lamPow p m) :=
          mul_le_mul_of_nonneg_left hgain hpref
  rw [hpiece]
  constructor
  · have h := hslot 0 1 zero_le_one (fun s x ↦ by
      rw [ite_eq_left rfl, (exists_envBoundAt_of_srcBound_auxK R p.N H l q s t x).1, one_mul])
    simp only [ite_true, one_mul] at h
    exact h
  · have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hνpos.le (Nat.cast_nonneg l)
    have h := hslot 1 (B.nu κ p.N * l) hνl (fun s x ↦ by
      rw [ite_eq_right (by decide), (exists_envBoundAt_of_srcBound_auxK R p.N H l q s t x).2])
    simp only [show ((1 : Fin 2) = 0) = False by decide, ite_false] at h
    exact h

/-- `EnvBoundAt` is monotone in its constant `C` once `log N ≥ 1`. -/
theorem envBoundAt_mono {κ : ℝ} {B : Background} (Pr : Profiles) (p : LayerParams)
    (R : RecipeKin κ p.M B) (Nprev : ℝ) {C C' : ℝ} (i m : ℕ) (t : ℝ) (hL : 1 ≤ Real.log p.N)
    (hN : 0 < p.N) (hν : 0 ≤ B.nu κ p.N) (henv : 0 ≤ envScale p R i t) (hC : |C| ≤ C')
    (h : EnvBoundAt Pr p R Nprev C i m t) : EnvBoundAt Pr p R Nprev C' i m t := by
  have hlam : 0 ≤ lamPow p m := by unfold lamPow; exact Real.rpow_nonneg hN.le _
  have hLpos : 0 < Real.log p.N := by linarith
  have hkey : C * Real.log p.N ^ C ≤ C' * Real.log p.N ^ C' := by
    have h1 : Real.log p.N ^ C ≤ Real.log p.N ^ C' :=
      Real.rpow_le_rpow_of_exponent_le hL ((le_abs_self C).trans hC)
    have h0 : 0 ≤ Real.log p.N ^ C := Real.rpow_nonneg hLpos.le _
    calc C * Real.log p.N ^ C ≤
          |C| * Real.log p.N ^ C := mul_le_mul_of_nonneg_right (le_abs_self C) h0
      _ ≤ C' * Real.log p.N ^ C' := mul_le_mul hC h1 h0 ((abs_nonneg C).trans hC)
  have hmul : C * Real.log p.N ^ C * envScale p R i t * lamPow p m ≤
      C' * Real.log p.N ^ C' * envScale p R i t * lamPow p m := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkey henv) hlam
    simpa [mul_assoc] using this
  intro l q
  obtain ⟨h1, h2⟩ := h l q
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal hmul), h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_left hmul (mul_nonneg hν (Nat.cast_nonneg l))

/-- Under the gauge and amplitude hypotheses, `N > 0`, `log N ≥ 1`, `ν ≥ 0` and the envelope scale
is nonnegative on the stage. -/
theorem env_basic_pos {κ : ℝ} {B : Background} (p : LayerParams)
    (R : RecipeKin κ p.M B) {K : S4Const}
    {Nprev Cg : ℝ} (hG : GaugeHyp κ p B K Nprev Cg) (hA : AmpBound p R) (i : ℕ) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ) :
    0 < p.N ∧ 1 ≤ Real.log p.N ∧ 0 ≤ B.nu κ p.N ∧ 0 ≤ envScale p R i t := by
  have hN : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hN
  have hlog : 1 ≤ Real.log p.N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN
  have hν : 0 ≤ B.nu κ p.N := by
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R i t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  exact ⟨hNpos, hlog, hν, henv⟩

/-- Above a threshold, for each `j ≥ 1` and order `mtop` there is one constant `C₀` with
`EnvBoundUpTo`: every piece `1 ≤ i ≤ j` satisfies the envelope bound in every order up to `mtop`.
Proved by induction on `j` alternating `exists_srcBoundAt_of_envBound` and
`exists_envBoundAt_of_srcBound`. -/
theorem exists_envBoundUpTo (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (j : ℕ), 1 ≤ j → ∀ mtop : ℕ, ∃ C₀ : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      EnvBoundUpTo Pr p R Nprev C₀ j mtop := by
  obtain ⟨Nb, hNb⟩ := exists_envBoundAt_main_piece Pr β Cg
  obtain ⟨Ns, hNs⟩ := exists_srcBoundAt_of_envBound Pr β Cg
  obtain ⟨Nd, hNd⟩ := exists_envBoundAt_of_srcBound Pr β Cg
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2) with hM₀
  refine ⟨max Nb (max Ns Nd), ?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
      intro mtop
      choose Cb hCb using hNb
      refine ⟨∑ m' ∈ Finset.range (mtop + 1), |Cb m'|, ?_⟩
      intro p hβ hN κ B R K Nprev hG hS hA i hi1 hi2 m' hm' s hs
      have hi : i = 1 := by omega
      subst hi
      have hNb' : Nb ≤ p.N := (le_max_left _ _).trans hN
      obtain ⟨hNpos, hlog, hν, henv⟩ := env_basic_pos p R hG hA 1 s hs
      refine envBoundAt_mono Pr p R Nprev 1 m' s hlog hNpos hν henv ?_
        (hCb m' p hβ hNb' R K Nprev hG hS hA s hs)
      exact Finset.single_le_sum (f := fun m' ↦ |Cb m'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
  | succ j hj ih =>
      intro mtop
      obtain ⟨C₀, hC₀⟩ := ih (mtop + 2 * M₀ + 3)
      have hstep : ∀ m' : ℕ, ∃ Cd : ℝ, ∀ (p : LayerParams), p.β = β → max Nb (max Ns Nd) ≤ p.N →
          ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
          GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → m' ≤ mtop →
          ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt Pr p R Nprev Cd (j + 1) m' t := by
        intro m'
        obtain ⟨Cs, hCs⟩ := hNs m' j hj C₀
        obtain ⟨Cd, hCd⟩ := hNd m' j hj Cs
        refine ⟨Cd, fun p hβ hN κ B R K Nprev hG hS hA hm' t ht ↦ ?_⟩
        have hNs' : Ns ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
        have hNd' : Nd ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
        have hMeq : p.M = M₀ := by rw [hM₀]; unfold LayerParams.M; rw [hβ]
        have hup : EnvBoundUpTo Pr p R Nprev C₀ j (m' + 2 * p.M + 3) := by
          intro i hi1 hi2 m'' hm'' s hs
          exact hC₀ p hβ hN R K Nprev hG hS hA i hi1 hi2 m'' (by rw [hMeq] at hm''; omega) s hs
        exact hCd p hβ hNd' R K Nprev hG hS hA
          (fun s hs ↦ hCs p hβ hNs' R K Nprev hG hS hA hup s hs) t ht
      choose Cd hCd using hstep
      obtain ⟨C₁, hC₁⟩ := ih mtop
      refine ⟨|C₁| + ∑ m' ∈ Finset.range (mtop + 1), |Cd m'|, ?_⟩
      intro p hβ hN κ B R K Nprev hG hS hA i hi1 hi2 m' hm' s hs
      obtain ⟨hNpos, hlog, hν, henv⟩ := env_basic_pos p R hG hA i s hs
      have hsum0 : 0 ≤ ∑ m' ∈ Finset.range (mtop + 1), |Cd m'| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rcases Nat.lt_or_ge i (j + 1) with hij | hij
      · refine envBoundAt_mono Pr p R Nprev i m' s hlog hNpos hν henv (by linarith)
          (hC₁ p hβ hN R K Nprev hG hS hA i hi1 (by omega) m' hm' s hs)
      · have hi : i = j + 1 := by omega
        subst hi
        refine envBoundAt_mono Pr p R Nprev (j + 1) m' s hlog hNpos hν henv ?_
          (hCd m' p hβ hN R K Nprev hG hS hA hm' s hs)
        have := Finset.single_le_sum (f := fun m' ↦ |Cd m'|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr (by omega : m' < mtop + 1))
        linarith [abs_nonneg C₁]

/-- The envelope lemma of Lemma 4.7. Above a threshold, for every order `m` and piece `j ≥ 1` there
is `C` such that the coefficients of piece `j` are at most `C (log N) ^ C envScale_j(t) N ^ (2βm)`
in `C^m` at every time of the stage, times `ν l` for the vorticity. -/
theorem exists_envBoundAt (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt Pr p R Nprev C j m t := by
  obtain ⟨Nthr, hup⟩ := exists_envBoundUpTo Pr β Cg
  refine ⟨Nthr, fun m j hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := hup j hj m
  exact ⟨C₀, fun p hβ hN κ B R K Nprev hG hS hA t ht ↦
    hC₀ p hβ hN R K Nprev hG hS hA j hj le_rfl m le_rfl t ht⟩

/-- The source bound of Lemma 4.7. Above a threshold, for every order `m` and piece `j ≥ 1` there is
`C` such that the error passed on by the first `j` pieces satisfies `SrcBoundAt`, the envelope bound
with an extra factor `N ^ (-3β)`. -/
theorem exists_srcBoundAt (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, SrcBoundAt Pr p R Nprev C j m t := by
  obtain ⟨Nu, hup⟩ := exists_envBoundUpTo Pr β Cg
  obtain ⟨Ns, hNs⟩ := exists_srcBoundAt_of_envBound Pr β Cg
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2) with hM₀
  refine ⟨max Nu Ns, fun m j hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := hup j hj (m + 2 * M₀ + 3)
  obtain ⟨Cs, hCs⟩ := hNs m j hj C₀
  refine ⟨Cs, fun p hβ hN κ B R K Nprev hG hS hA t ht ↦ ?_⟩
  have hNu' : Nu ≤ p.N := (le_max_left _ _).trans hN
  have hNs' : Ns ≤ p.N := (le_max_right _ _).trans hN
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold LayerParams.M; rw [hβ]
  have hE : EnvBoundUpTo Pr p R Nprev C₀ j (m + 2 * p.M + 3) := by grind
  exact hCs p hβ hNs' R K Nprev hG hS hA hE t ht

end Layer
end BoussinesqBlowup
