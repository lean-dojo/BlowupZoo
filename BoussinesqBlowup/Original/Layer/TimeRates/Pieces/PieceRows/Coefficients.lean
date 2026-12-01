/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation
import BoussinesqBlowup.Original.Layer.Propagator

public import BoussinesqBlowup.Original.Layer.TimeRates.Pieces.PieceRows.VorticityRows

/-!
# Time rows of the sources and coefficients of the pieces

`timeRows_pieces_src` turns envelope time bounds into source time bounds, the time version of
`exists_srcBoundAt_of_envBound`. The coefficients of piece `i + 1` are Duhamel integrals of the
error passed on by piece `i` (`timeRows_pieces_aux_repr`), and the time rows of transported pairs
(`timeRows_pieces_aux_transport`) give the step from the sources of piece `i` to the coefficients of
piece `i + 1` (`timeRows_pieces_aux_envStep`). Induction on the piece index gives time rows for the
sources and the coefficients of every piece (`timeRows_pieces`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The coefficient `P.coef l s` is jointly smooth when `P.g l s` is, and the `C^k` norms of its
time derivatives are at most those of `P.g l s`. -/
private theorem timeRows_pieces_src_auxCoefT {a b : ℝ} (P : Analysis.Pres) (l : ℕ) (s : Fin 2)
    (hP : EnvSmooth (Icc a b) (P.g l s)) :
    EnvSmooth (Icc a b) (P.coef l s) ∧ ∀ (n k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ P.coef l s s' x) (Icc a b) t) ≤
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ P.g l s s' x) (Icc a b) t) := by
  by_cases hl : l ≤ P.L
  · have hc : P.coef l s = P.g l s := by funext t x; simp [Analysis.Pres.coef, hl]
    rw [hc]; exact ⟨hP, fun n k t _ ↦ le_rfl⟩
  · have hc : P.coef l s = fun _ _ ↦ (0 : ℝ) := by funext t x; simp [Analysis.Pres.coef, hl]
    rw [hc]
    refine ⟨?_, fun n k t _ ↦ ?_⟩
    · change ContDiffOn ℝ ∞ (fun _ : ℝ × R2 ↦ (0 : ℝ)) (Icc a b ×ˢ univ)
      exact contDiffOn_const
    · have hz : (fun _ : R2 ↦ iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) t) =
          fun _ ↦ (0 : ℝ) := by
        norm_num
      rw [hz, Analysis.cnorm_zero]; exact zero_le

/-- A coefficient of the sum of two presentations is jointly smooth, and the `C^k` norms of its time
derivatives are at most the sums of those of the two coefficients. -/
theorem timeRows_pieces_src_auxAddT {a b : ℝ} (hab : a < b) (P Q : Analysis.Pres)
    (l : ℕ) (s : Fin 2)
    (hP : EnvSmooth (Icc a b) (P.g l s)) (hQ : EnvSmooth (Icc a b) (Q.g l s)) :
    EnvSmooth (Icc a b) ((Analysis.Pres.add P Q).g l s) ∧ ∀ (n k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦
        (Analysis.Pres.add P Q).g l s s' x) (Icc a b) t) ≤
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ P.g l s s' x) (Icc a b) t) +
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ Q.g l s s' x) (Icc a b) t) := by
  obtain ⟨hPc, hPb⟩ := timeRows_pieces_src_auxCoefT P l s hP
  obtain ⟨hQc, hQb⟩ := timeRows_pieces_src_auxCoefT Q l s hQ
  have hsum : EnvSmooth (Icc a b) (fun t x ↦ P.coef l s t x + Q.coef l s t x) := hPc.add hQc
  refine ⟨hsum, fun n k t ht ↦ ?_⟩
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hfun :
      (fun x ↦ iteratedDerivWithin n (fun s' ↦ (Analysis.Pres.add P Q).g l s s' x) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin n (fun s' ↦ P.coef l s s' x) (Icc a b) t +
        iteratedDerivWithin n (fun s' ↦ Q.coef l s s' x) (Icc a b) t := by
    funext x
    change iteratedDerivWithin n (fun s' ↦ P.coef l s s' x + Q.coef l s s' x) (Icc a b) t = _
    exact iteratedDerivWithin_fun_add ht hU
      (((timeRows_mul_fun_aux_tslice hab _ hPc x) t ht).of_le (by exact_mod_cast le_top))
      (((timeRows_mul_fun_aux_tslice hab _ hQc x) t ht).of_le (by exact_mod_cast le_top))
  rw [hfun]
  have hk : ((k : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast le_top
  have h1 : ContDiff ℝ k (fun x ↦ iteratedDerivWithin n (fun s' ↦ P.coef l s s' x) (Icc a b) t) :=
    (timeRows_mul_fun_aux_xsmooth hab _ hPc n t ht).of_le hk
  have h2 : ContDiff ℝ k (fun x ↦ iteratedDerivWithin n (fun s' ↦ Q.coef l s s' x) (Icc a b) t) :=
    (timeRows_mul_fun_aux_xsmooth hab _ hQc n t ht).of_le hk
  exact (Analysis.cnorm_add_le h1 h2).trans (add_le_add (hPb n k t ht) (hQb n k t ht))

/-- `timeRows_pieces_src_auxAddT` for a sum of four presentations, the shape of the temperature
error `FtTh`. -/
theorem timeRows_pieces_src_auxAdd4T {a b : ℝ} (hab : a < b) (P Q R S : Analysis.Pres)
    (l : ℕ) (s : Fin 2)
    (hP : EnvSmooth (Icc a b) (P.g l s)) (hQ : EnvSmooth (Icc a b) (Q.g l s))
    (hR : EnvSmooth (Icc a b) (R.g l s))
    (hS : EnvSmooth (Icc a b) (S.g l s)) :
    EnvSmooth (Icc a b)
      ((Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add P Q) R) S).g l s) ∧
    ∀ (n k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
          (fun s' ↦ (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add P Q) R) S).g l s s' x)
            (Icc a b) t) ≤
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ P.g l s s' x) (Icc a b) t) +
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ Q.g l s s' x) (Icc a b) t) +
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ R.g l s s' x) (Icc a b) t) +
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ S.g l s s' x) (Icc a b) t) := by
  obtain ⟨h1s, h1⟩ := timeRows_pieces_src_auxAddT hab P Q l s hP hQ
  obtain ⟨h2s, h2⟩ := timeRows_pieces_src_auxAddT hab _ R l s h1s hR
  obtain ⟨h3s, h3⟩ := timeRows_pieces_src_auxAddT hab _ S l s h2s hS
  exact ⟨h3s, fun n k t ht ↦
      (h3 n k t ht).trans (add_le_add
        ((h2 n k t ht).trans (add_le_add (h1 n k t ht) le_rfl)) le_rfl)⟩

/-- `timeRows_pieces_src_auxAddT` for a sum of five presentations, the shape of the vorticity error
`FtOmTrig`. -/
private theorem timeRows_pieces_src_auxAdd5T {a b : ℝ} (hab : a < b) (P Q R S T : Analysis.Pres)
    (l : ℕ) (s : Fin 2)
    (hP : EnvSmooth (Icc a b) (P.g l s)) (hQ : EnvSmooth (Icc a b) (Q.g l s))
    (hR : EnvSmooth (Icc a b) (R.g l s))
    (hS : EnvSmooth (Icc a b) (S.g l s)) (hT : EnvSmooth (Icc a b) (T.g l s)) :
    EnvSmooth (Icc a b)
      ((Analysis.Pres.add (Analysis.Pres.add
        (Analysis.Pres.add (Analysis.Pres.add P Q) R) S) T).g l s) ∧
    ∀ (n k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
          (fun s' ↦
            (Analysis.Pres.add (Analysis.Pres.add
              (Analysis.Pres.add (Analysis.Pres.add P Q) R) S) T).g l s s' x)
            (Icc a b) t) ≤
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ P.g l s s' x) (Icc a b) t) +
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ Q.g l s s' x) (Icc a b) t) +
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ R.g l s s' x) (Icc a b) t) +
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ S.g l s s' x) (Icc a b) t) +
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ T.g l s s' x) (Icc a b) t) := by
  obtain ⟨h4s, h4⟩ := timeRows_pieces_src_auxAdd4T hab P Q R S l s hP hQ hR hS
  obtain ⟨h5s, h5⟩ := timeRows_pieces_src_auxAddT hab _ T l s h4s hT
  exact ⟨h5s, fun n k t ht ↦ (h5 n k t ht).trans (add_le_add (h4 n k t ht) le_rfl)⟩

/-- Envelope time bounds give source time bounds, the time version of
`exists_srcBoundAt_of_envBound`. Above a threshold, if pieces `1` to `i` satisfy `EnvTimeBoundAt`
with constant `C₀` and rate `L + bbar σ` up to `n` time and `k + 2M + 3` space derivatives, the
error passed on by piece `i` satisfies `SrcTimeBoundAt` in orders `n` and `k` with some constant
`Cs ≥ 0`. The proof adds the time rows of the four temperature rows and the five vorticity rows. -/
private theorem timeRows_pieces_src (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (i n k : ℕ), 1 ≤ i → ∀ (C₀ : ℝ), ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (p : LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → n ≤ j →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      i ≤ p.M →
      (∀ (i' : ℕ), 1 ≤ i' → i' ≤ i → ∀ n' ≤ n, ∀ k' ≤ k + 2 * p.M + 3, ∀ t ∈ Icc B.tIn B.τ,
        EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C₀) (L + bbar * B.sigma κ) i' n' k' t) →
      ∀ t ∈ Icc B.tIn B.τ, SrcTimeBoundAt Pr p R Nprev (fun _ ↦ Cs)
        (L + bbar * B.sigma κ) i n k t := by
  obtain ⟨N1, h1⟩ := timeRows_rowTh_quad Pr β Cg
  obtain ⟨N2, h2⟩ := timeRows_rowTh_taylor Pr β Cg
  obtain ⟨N3, h3⟩ := timeRows_rowTh_frozen Pr β Cg
  obtain ⟨N4, h4⟩ := timeRows_rowTh_transport Pr β Cg
  obtain ⟨N5, h5⟩ := timeRows_rowOm_quad Pr β Cg
  obtain ⟨N6, h6⟩ := timeRows_rowOm_taylor Pr β Cg
  obtain ⟨N7, h7⟩ := timeRows_rowOm_transport Pr β Cg
  obtain ⟨N8, h8⟩ := timeRows_rowOm_torqueCurv Pr β Cg
  obtain ⟨N9, h9⟩ := timeRows_rowOm_torqueEnv Pr β Cg
  refine ⟨max (max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) (max N7 N8))) N9, ?_⟩
  intro i n k hi C₀
  obtain ⟨C1, hC1⟩ := h1 i n k hi C₀
  obtain ⟨C2, hC2⟩ := h2 i n k hi C₀
  obtain ⟨C3, hC3⟩ := h3 i n k hi C₀
  obtain ⟨C4, hC4⟩ := h4 i n k hi C₀
  obtain ⟨C5, hC5⟩ := h5 i n k hi C₀
  obtain ⟨C6, hC6⟩ := h6 i n k hi C₀
  obtain ⟨C7, hC7⟩ := h7 i n k hi C₀
  obtain ⟨C8, hC8⟩ := h8 i n k hi C₀
  obtain ⟨C9, hC9⟩ := h9 i n k hi C₀
  set C : ℝ := |C1| + |C2| + |C3| + |C4| + |C5| + |C6| + |C7| + |C8| + |C9| + 1 with hCdef
  refine ⟨C, by positivity, ?_⟩
  intro p hβ hN κ B R K Nprev hG hS hA j L hbg hNL hnj bbar hbbar hamp hiM hE t ht l q
  have hN1 : N1 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or]) hN
  have hN2 : N2 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN3 : N3 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN4 : N4 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN5 : N5 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN6 : N6 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN7 : N7 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN8 : N8 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN9 : N9 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, or_true]) hN
  obtain ⟨hNpos, hlog, -, -⟩ := gauge_basic_bounds p hG
  have hν : 0 ≤ B.nu κ p.N := by
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have henv : 0 ≤ envScale p R i t := by
    have hth : 0 < p.thetaSeed := by
      unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hNpos _
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hNone : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hβpos : 0 < p.β := p.β_pos
  have hβle : p.β ≤ 1 / 80 := p.β_le
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  set Lg := Real.log p.N with hLgdef
  have hlam : 0 ≤ lamPow p (k + n) := by unfold lamPow; exact Real.rpow_nonneg hNpos.le _
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hL'0 : 0 ≤ L + bbar * B.sigma κ := by
    have : 1 ≤ L := K.P_one.trans hbg.P_le
    have := mul_nonneg hbbar hσ0; linarith
  set E : ℝ := (L + bbar * B.sigma κ) ^ n * envScale p R i t * lamPow p (k + n) with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have r1 := hC1 p hβ hN1 R K Nprev hG hS hA j L hbg hNL hnj bbar hbbar hamp hiM hE l
  have r2 := hC2 p hβ hN2 R K Nprev hG hS hA j L hbg hNL hnj bbar hbbar hamp hiM hE l
  have r3 := hC3 p hβ hN3 R K Nprev hG hS hA j L hbg hNL hnj bbar hbbar hamp hiM hE l
  have r4 := hC4 p hβ hN4 R K Nprev hG hS hA j L hbg hNL hnj bbar hbbar hamp hiM hE l
  have r5 := hC5 p hβ hN5 R K Nprev hG hS hA j L hbg hNL hnj bbar hbbar hamp hiM hE l
  have r6 := hC6 p hβ hN6 R K Nprev hG hS hA j L hbg hNL hnj bbar hbbar hamp hiM hE l
  have r7 := hC7 p hβ hN7 R K Nprev hG hS hA j L hbg hNL hnj bbar hbbar hamp hiM hE l
  have r8 := hC8 p hβ hN8 R K Nprev hG hS hA j L hbg hNL hnj bbar hbbar hamp hiM hE l
  have r9 := hC9 p hβ hN9 R K Nprev hG hS hA j L hbg hNL hnj bbar hbbar hamp hiM hE l
  set X : ℝ := Lg ^ C * E * p.N ^ (-(3 * p.β)) with hXdef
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
      Cr * Real.log p.N ^ Cr * (L + bbar * B.sigma κ) ^ n * envScale p R i t * lamPow p (k + n) *
        p.N ^ g ≤ |Cr| * X := by
    intro Cr g hC hg
    have := row_gain_le (L := Lg) (E := E) hlog hE0 hNone hβpos hβle (hCabs Cr hC) hg
    calc Cr * Real.log p.N ^ Cr * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
          lamPow p (k + n) * p.N ^ g
        = Cr * Lg ^ Cr * E * p.N ^ g := by rw [hLgdef, hEdef]; ring
      _ ≤ |Cr| * X := by rw [hXdef]; exact this
  have hlift : ∀ {f : R2 → ℝ} {b Cr : ℝ}, Analysis.cnorm k f ≤ ENNReal.ofReal b → b ≤ |Cr| * X →
      Analysis.cnorm k f ≤ ENNReal.ofReal (|Cr| * X) :=
        fun h hb ↦ h.trans (ENNReal.ofReal_le_ofReal hb)
  have hliftν : ∀ {f : R2 → ℝ} {b Cr : ℝ}, Analysis.cnorm k f ≤
      ENNReal.ofReal (B.nu κ p.N * l * b) →
      b ≤ |Cr| * X → Analysis.cnorm k f ≤ ENNReal.ofReal (B.nu κ p.N * l * (|Cr| * X)) :=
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
  have hfinal : C * X = C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
      lamPow p (k + n) *
      p.N ^ (-(3 * p.β)) := by linarith
  constructor
  · have b1 := hlift ((r1 q).2 t ht) (hrow C1 _ (by simp) (by simp))
    have b2 := hlift ((r2 q).2 t ht) (hrow C2 _ (by simp) (by simp))
    have b3 := hlift ((r3 q).2 t ht) (hrow C3 _ (by simp) (by simp))
    have b4 := hlift ((r4 q).2 t ht) (hrow C4 _ (by simp) (by simp))
    have hadd :=
      (timeRows_pieces_src_auxAdd4T hab _ _ _ _ l q (r1 q).1 (r2 q).1 (r3 q).1 (r4 q).1).2 n k t ht
    change Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
        (fun s' ↦ (Def46.FtTh R p.N (pieceFam Pr p R Nprev i) i).g l q s' x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
        lamPow p (k + n) *
        p.N ^ (-(3 * p.β)))
    refine hadd.trans ?_
    rw [← hfinal]
    calc _ ≤ ENNReal.ofReal (|C1| * X) + ENNReal.ofReal (|C2| * X) + ENNReal.ofReal (|C3| * X) +
          ENNReal.ofReal (|C4| * X) := add_le_add (add_le_add (add_le_add b1 b2) b3) b4
      _ = ENNReal.ofReal (|C1| * X + |C2| * X + |C3| * X + |C4| * X) :=
          ofReal_add_four (hcX C1) (hcX C2) (hcX C3) (hcX C4)
      _ ≤ ENNReal.ofReal (C * X) := ENNReal.ofReal_le_ofReal hsumθ
  · have hq01 : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    obtain ⟨q', σ, hrepair, hσ⟩ : ∃ (q' : Fin 2) (σ : ℝ),
        (∀ (s' : ℝ) (x : R2), (Ftilde Pr p R Nprev i).om.g l q s' x =
          σ * (Def46.FtOmTrig R p.N (pieceFam Pr p R Nprev i) i).g l q' s' x) ∧ |σ| = 1 := by
      rcases hq01 with rfl | rfl
      · exact ⟨1, 1, fun s' x ↦ by simp [Ftilde, Def46.Ft, trigToOm], by norm_num⟩
      · exact ⟨0, -1, fun s' x ↦ by simp [Ftilde, Def46.Ft, trigToOm], by norm_num⟩
    have hfun :
        (fun x ↦ iteratedDerivWithin n (fun s' ↦
          (Ftilde Pr p R Nprev i).om.g l q s' x) (Icc B.tIn B.τ) t) =
        fun x ↦ σ * iteratedDerivWithin n
          (fun s' ↦ (Def46.FtOmTrig R p.N (pieceFam Pr p R Nprev i) i).g l q' s' x)
            (Icc B.tIn B.τ) t := by
      cas
    change Analysis.cnorm k (fun x ↦
        iteratedDerivWithin n (fun s' ↦ (Ftilde Pr p R Nprev i).om.g l q s' x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (B.nu κ p.N * l *
        (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
        lamPow p (k + n) * p.N ^ (-(3 * p.β))))
    rw [hfun]
    have b5 := hliftν ((r5 q').2 t ht) (hrow C5 _ (by simp) (by simp))
    have b6 := hliftν ((r6 q').2 t ht) (hrow C6 _ (by simp) (by simp))
    have b7 := hliftν ((r7 q').2 t ht) (hrow C7 _ (by simp) (by simp))
    have b8 := hliftν ((r8 q').2 t ht) (hrow C8 _ (by simp) (by simp))
    have b9 := hliftν ((r9 q').2 t ht) (hrow C9 _ (by simp) (by simp))
    have hadd :=
      (timeRows_pieces_src_auxAdd5T hab _ _ _ _ _ l q' (r5 q').1 (r6 q').1 (r7 q').1 (r8 q').1
      (r9 q').1).2 n k t ht
    have htrig : Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
        (fun s' ↦ (Def46.FtOmTrig R p.N (pieceFam Pr p R Nprev i) i).g l q' s' x)
          (Icc B.tIn B.τ) t) ≤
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

/-- If `E` has time derivative `F` at every time of `[a, b]`, then the derivative of order `n + 1`
of `E` is the derivative of order `n` of `F`. -/
private theorem timeRows_pieces_aux_step {a b : ℝ} (hab : a < b) (E F : ℝ → R2 → ℝ)
    (hPDE : ∀ t ∈ Icc a b, ∀ x : R2, HasDerivWithinAt (fun τ ↦ E τ x) (F t x) (Icc a b) t)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) (x : R2) :
    iteratedDerivWithin (n + 1) (fun τ ↦ E τ x) (Icc a b) t =
      iteratedDerivWithin n (fun τ ↦ F τ x) (Icc a b) t := by
  rw [iteratedDerivWithin_succ']
  refine iteratedDerivWithin_congr (fun τ hτ ↦ ?_) ht
  exact (hPDE τ hτ x).derivWithin (uniqueDiffOn_Icc hab τ hτ)

/-- A space derivative `∂_i E` of a jointly smooth field is jointly smooth, and a `C^(k + 1)` bound
on a time derivative of `E` is a `C^k` bound on the same time derivative of `∂_i E`. -/
private theorem timeRows_pieces_aux_pdRows {a b : ℝ} (hab : a < b) (E : ℝ → R2 → ℝ)
    (hE : EnvSmooth (Icc a b) E)
    (i : Fin 2) :
    EnvSmooth (Icc a b) (fun t x ↦ pd i (E t) x) ∧
    ∀ (m k : ℕ), ∀ t ∈ Icc a b, ∀ (A : ℝ),
      Analysis.cnorm (k + 1) (fun x ↦ iteratedDerivWithin m (fun s ↦ E s x) (Icc a b) t) ≤
        ENNReal.ofReal A →
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin m (fun s ↦ pd i (E s) x) (Icc a b) t) ≤
        ENNReal.ofReal A := by
  refine ⟨(Kit.iterPartial_slice_contDiffOn E a b hE [i]).1, fun m k t ht A hA ↦ ?_⟩
  have hcomm : (fun x ↦ iteratedDerivWithin m (fun s ↦ pd i (E s) x) (Icc a b) t) =
      ∂[i] (fun y ↦ iteratedDerivWithin m (fun s ↦ E s y) (Icc a b) t) := by
    funext x
    exact timeRows_Xt_aux_comm hab [i] E hE m t ht x
  rw [hcomm, ← Analysis.cnormOn_univ]
  rw [← Analysis.cnormOn_univ] at hA
  exact (Evolution.cnormOn_partialDeriv_le k _ i).trans hA

/-- Time rows of a product `c g` where `c` has coefficient time rows `Ac` on a set `S` that contains
the support of `g`, and `g` has time rows `A`: the product is jointly smooth with time rows
`rowConv Ac A`. -/
private theorem timeRows_pieces_aux_smul1 {a b : ℝ} (hab : a < b) (S : Set R2)
    (c g : ℝ → R2 → ℝ) (jm : ℕ)
    (Ac A : ℕ → ℕ → ℝ → ℝ) (hAc : ∀ i k t, 0 ≤ Ac i k t) (hA : ∀ i k t, 0 ≤ A i k t)
    (hc : CoefTimeRows (Icc a b) S c jm Ac) (hg : EnvSmooth (Icc a b) g)
    (hgA : ∀ j' ≤ jm, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦ g s x) (Icc a b) t) ≤
        ENNReal.ofReal (A j' k t))
    (hsupp : ∀ t ∈ Icc a b, tsupport (g t) ⊆ S) :
    EnvSmooth (Icc a b) (fun t x ↦ c t x * g t x) ∧
    ∀ j' ≤ jm, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦ c s x * g s x) (Icc a b) t) ≤
        ENNReal.ofReal (rowConv Ac A j' k t) := by
  have hP : PresTimeRows (Icc a b) (⟨0, fun _ _ ↦ g⟩ : Analysis.Pres) jm A :=
    ⟨fun _ _ ↦ hg, fun j' hj' k t ht _ _ ↦ hgA j' hj' k t ht⟩
  have h := timeRows_smulFun hab S c ⟨0, fun _ _ ↦ g⟩ jm Ac A hAc hA hc hP
      (fun _ _ t ht ↦ hsupp t ht)
  exact ⟨h.1 0 0, fun j' hj' k t ht ↦ h.2 j' hj' k t ht 0 0⟩

/-- Every space derivative of a linear functional `ψ` on the unit disc is at most `‖ψ‖`. -/
private theorem timeRows_pieces_aux_clmJet (ψ : R2 →L[ℝ] ℝ) (w : List (Fin 2)) (x : R2)
    (hx : ‖x‖ ≤ 1) :
    |iteratedPartialDeriv w (fun y : R2 ↦ ψ y) x| ≤ ‖ψ‖ := by
  have hpd : ∀ j : Fin 2, iteratedPartialDeriv [j] (fun y : R2 ↦ ψ y) = fun _ ↦ ψ (e j) := by
    intro j
    funext y
    change fderiv ℝ (fun y : R2 ↦ ψ y) y (EuclideanSpace.single j (1 : ℝ)) = ψ (e j)
    rw [show (fun y : R2 ↦ ψ y) = ⇑ψ from rfl, ContinuousLinearMap.fderiv]
    rfl
  rcases List.eq_nil_or_concat w with rfl | ⟨u, j, rfl⟩
  · change |ψ x| ≤ ‖ψ‖
    rw [← Real.norm_eq_abs]
    exact (ψ.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  · rw [List.concat_eq_append, Analysis.iterPartial_append, hpd j]
    rcases List.eq_nil_or_concat u with rfl | ⟨u', j', rfl⟩
    · change |ψ (e j)| ≤ ‖ψ‖
      rw [← Real.norm_eq_abs]
      refine (ψ.le_opNorm (e j)).trans ?_
      rw [show ‖(e j : R2)‖ = 1 by simp [e], mul_one]
    · have h2 : iteratedPartialDeriv [j'] (fun _ : R2 ↦ ψ (e j)) = fun _ ↦
          0 := Analysis.partialDeriv_const j' _
      rw [List.concat_eq_append, Analysis.iterPartial_append, h2, Analysis.iterPartial_zero]
      simp

/-- The component `-(D(t) x)_c` of the linear flow field has coefficient time rows on the ball of
radius `ρ ≤ 1`, with the bounds `AD m` on the time derivatives of `D`. -/
private theorem timeRows_pieces_aux_linRows {a b : ℝ} (hab : a < b) (D : ℝ → (R2 →L[ℝ] R2))
    (hD : ContDiffOn ℝ ∞ D (Icc a b)) (c : Fin 2) {ρ : ℝ} (hρ : ρ ≤ 1) (AD : ℕ → ℝ) (jm : ℕ)
    (hDr : ∀ m ≤ jm, ∀ t ∈ Icc a b, ‖iteratedDerivWithin m D (Icc a b) t‖ ≤ AD m) :
    CoefTimeRows (Icc a b) (Metric.ball (0 : R2) ρ) (fun t x ↦ -((D t x) c)) jm
      (fun m _ _ ↦ AD m) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  set Lx : R2 → ((R2 →L[ℝ] R2) →L[ℝ] ℝ) := fun x ↦
    -((EuclideanSpace.proj (𝕜 := ℝ) c).comp (ContinuousLinearMap.apply ℝ R2 x))
  have hLx_app : ∀ (x : R2) (T : R2 →L[ℝ] R2), Lx x T = -((T x) c) := fun x T ↦ by rfl
  refine ⟨?_, fun m hm k t ht ↦ ?_⟩
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ -((D z.1 z.2) c)) (Icc a b ×ˢ univ)
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ D z.1 z.2) (Icc a b ×ˢ univ) :=
      (hD.comp contDiffOn_fst (fun _ ↦ And.left)).clm_apply contDiffOn_snd
    exact ((EuclideanSpace.proj (𝕜 := ℝ) c).contDiff.comp_contDiffOn h1).neg
  have hDm : ContDiffWithinAt ℝ (m : ℕ) D (Icc a b) t := (hD t ht).of_le (by exact_mod_cast le_top)
  have hfun : (fun x : R2 ↦ iteratedDerivWithin m (fun s ↦ -((D s x) c)) (Icc a b) t) =
      fun x ↦ -(((iteratedDerivWithin m D (Icc a b) t) x) c) := by
    funext x
    have h1 : iteratedDerivWithin m (fun s ↦ Lx x (D s)) (Icc a b) t =
        Lx x (iteratedDerivWithin m D (Icc a b) t) := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
        show (fun s ↦ Lx x (D s)) = Lx x ∘ D from rfl,
        ContinuousLinearMap.iteratedFDerivWithin_comp_left (Lx x) hDm hU ht le_rfl]
      rfl
    simpa only [hLx_app] using h1
  rw [hfun]
  set ψ : R2 →L[ℝ] R2 := iteratedDerivWithin m D (Icc a b) t
  set ψc : R2 →L[ℝ] ℝ := -((EuclideanSpace.proj (𝕜 := ℝ) c).comp ψ) with hψc
  have hψc_app : (fun x : R2 ↦ -((ψ x) c)) = fun x ↦ ψc x := by rfl
  have hψc_norm : ‖ψc‖ ≤ AD m := by
    have h1 : ‖ψc‖ ≤ ‖ψ‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun v ↦
      calc ‖ψc v‖ = |(ψ v) c| := by simp [hψc]
        _ ≤ ‖ψ v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ψ v) c
        _ ≤ ‖ψ‖ * ‖v‖ := ψ.le_opNorm v
    exact h1.trans (hDr m hm t ht)
  rw [hψc_app]
  refine Analysis.cnormOn_le_of_forall fun w _ x hx ↦ ?_
  refine (timeRows_pieces_aux_clmJet ψc w x ?_).trans hψc_norm
  have : ‖x‖ < ρ := by simpa using hx
  linarith

/-- One step of the induction on time derivatives for a transported coefficient. If `E` is supported
in the ball of radius `ρ ≤ 1` and solves `∂_t E = H + γ F - D x · ∇E`, the `C^k` norm of the time
derivative of order `n + 1` of `E` is bounded by the row of the source `H` in order `n` plus the
Leibniz convolutions of the rows of `γ` with those of `F` and of the rows of `D` with the
`C^(k + 1)` rows of `E`. -/
private theorem timeRows_pieces_aux_slotStep {a b : ℝ} (hab : a < b) {ρ : ℝ} (hρ : ρ ≤ 1)
    (E F H : ℝ → R2 → ℝ) (γ : ℝ → ℝ) (D : ℝ → (R2 →L[ℝ] R2))
    (hE : EnvSmooth (Icc a b) E) (hF : EnvSmooth (Icc a b) F) (hH : EnvSmooth (Icc a b) H)
    (hγ : ContDiffOn ℝ ∞ γ (Icc a b)) (hD : ContDiffOn ℝ ∞ D (Icc a b))
    (hsupp : ∀ t ∈ Icc a b, tsupport (E t) ⊆ Metric.ball 0 ρ)
    (hPDE : ∀ t ∈ Icc a b, ∀ x : R2,
      HasDerivWithinAt (fun τ ↦ E τ x) (H t x + γ t * F t x -
        advect (fun y ↦ D t y) (E t) x) (Icc a b) t)
    (n : ℕ) (wE wF : ℝ) (hwE : 0 ≤ wE) (hwF : 0 ≤ wF) (X SH : ℕ → ℕ → ℝ → ℝ) (Aγ AD : ℕ → ℝ)
    (hX : ∀ n k t, 0 ≤ X n k t) (hSH : ∀ n k t, 0 ≤ SH n k t) (hAγ0 : ∀ m, 0 ≤ Aγ m)
    (hAD0 : ∀ m, 0 ≤ AD m)
    (hEr : ∀ m ≤ n, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin m (fun s ↦ E s x) (Icc a b) t) ≤
        ENNReal.ofReal (wE * X m k t))
    (hFr : ∀ m ≤ n, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin m (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal (wF * X m k t))
    (hHr : ∀ m ≤ n, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin m (fun s ↦ H s x) (Icc a b) t) ≤
        ENNReal.ofReal (wE * SH m k t))
    (hγr : ∀ m ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin m γ (Icc a b) t| ≤ Aγ m)
    (hDr : ∀ m ≤ n, ∀ t ∈ Icc a b, ‖iteratedDerivWithin m D (Icc a b) t‖ ≤ AD m)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    Analysis.cnorm k (fun x ↦ iteratedDerivWithin (n + 1) (fun s ↦ E s x) (Icc a b) t) ≤
      ENNReal.ofReal (wE * SH n k t + rowConv (fun m _ _ ↦ Aγ m) (fun m k t ↦ wF * X m k t) n k t +
        (rowConv (fun m _ _ ↦ AD m) (fun m k t ↦ wE * X m (k + 1) t) n k t +
         rowConv (fun m _ _ ↦ AD m) (fun m k t ↦ wE * X m (k + 1) t) n k t)) := by
  set RHS : ℝ → R2 → ℝ := fun t x ↦
    (H t x + γ t * F t x) + (-((D t x) 0) * pd 0 (E t) x + -((D t x) 1) * pd 1 (E t) x) with hRHS
  have hPDE' : ∀ t ∈ Icc a b, ∀ x : R2, HasDerivWithinAt (fun τ ↦ E τ x) (RHS t x) (Icc a b) t := by
    intro t ht x
    refine (hPDE t ht x).congr_deriv ?_
    simp only [hRHS, advect]
    ring
  have hstep : (fun x ↦ iteratedDerivWithin (n + 1) (fun s ↦ E s x) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ RHS s x) (Icc a b) t := by
    funext x
    exact timeRows_pieces_aux_step hab E RHS hPDE' n ht x
  rw [hstep]
  have hγF := timeRows_mul_fun hab (fun t _ ↦ γ t) F (hγ.comp contDiffOn_fst (fun z hz ↦ hz.1)) hF n
    (fun m _ _ ↦ Aγ m) (fun m k t ↦ wF * X m k t) (fun m _ _ ↦ hAγ0 m) (fun m k t ↦
      mul_nonneg hwF (hX m k t))
    (fun i hi k t ht ↦ by
      rw [← Analysis.cnormOn_univ]
      exact (Evolution.cnormOn_const_le _ _ _).trans (ENNReal.ofReal_le_ofReal (hγr i hi t ht))) hFr
  have hT : ∀ c : Fin 2, EnvSmooth (Icc a b) (fun t x ↦ -((D t x) c) * pd c (E t) x) ∧
      ∀ j' ≤ n, ∀ (k : ℕ), ∀ t ∈ Icc a b,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
          -((D s x) c) * pd c (E s) x) (Icc a b) t) ≤
          ENNReal.ofReal (rowConv (fun m _ _ ↦ AD m) (fun m k t ↦ wE * X m (k + 1) t) j' k t) := by
    intro c
    have hpd := timeRows_pieces_aux_pdRows hab E hE c
    refine timeRows_pieces_aux_smul1 hab (Metric.ball 0 ρ) (fun t x ↦ -((D t x) c))
        (fun t x ↦ pd c (E t) x) n
      (fun m _ _ ↦ AD m) (fun m k t ↦ wE * X m (k + 1) t) (fun m _ _ ↦ hAD0 m)
      (fun m k t ↦ mul_nonneg hwE (hX m (k + 1) t))
      (timeRows_pieces_aux_linRows hab D hD c hρ AD n hDr) hpd.1
      (fun j' hj' k t ht ↦ hpd.2 j' k t ht _ (hEr j' hj' (k + 1) t ht)) fun t ht ↦ ?_
    exact (tsupport_fderiv_apply_subset ℝ (e c)).trans (hsupp t ht)
  have hAγ3 : ∀ (i k : ℕ) (t : ℝ), 0 ≤ (fun (m : ℕ) (_ : ℕ) (_ : ℝ) ↦ Aγ m) i k t :=
    fun i _ _ ↦ hAγ0 i
  have hAD3 : ∀ (i k : ℕ) (t : ℝ), 0 ≤ (fun (m : ℕ) (_ : ℕ) (_ : ℝ) ↦ AD m) i k t :=
    fun i _ _ ↦ hAD0 i
  have hwFX : ∀ (i k : ℕ) (t : ℝ), 0 ≤ (fun (m k : ℕ) (t : ℝ) ↦ wF * X m k t) i k t :=
    fun i k t ↦ mul_nonneg hwF (hX i k t)
  have hwEX : ∀ (i k : ℕ) (t : ℝ), 0 ≤ (fun (m k : ℕ) (t : ℝ) ↦ wE * X m (k + 1) t) i k t :=
    fun i k t ↦ mul_nonneg hwE (hX i (k + 1) t)
  have hrc1 := timeRows_mul_dot_aux_rc_nonneg hAγ3 hwFX
  have hrc2 := timeRows_mul_dot_aux_rc_nonneg hAD3 hwEX
  have h12 := timeRows_add_aux_sum2 hab H (fun t x ↦ γ t * F t x) hH hγF.1 n
      (fun m k t ↦ wE * SH m k t)
    (rowConv (fun m _ _ ↦ Aγ m) (fun m k t ↦ wF * X m k t)) (fun m k t ↦ mul_nonneg hwE (hSH m k t))
    hrc1 hHr hγF.2
  have h34 := timeRows_add_aux_sum2 hab (fun t x ↦ -((D t x) 0) * pd 0 (E t) x)
    (fun t x ↦ -((D t x) 1) * pd 1 (E t) x) (hT 0).1 (hT 1).1 n
    (rowConv (fun m _ _ ↦ AD m) (fun m k t ↦ wE * X m (k + 1) t))
    (rowConv (fun m _ _ ↦ AD m) (fun m k t ↦ wE * X m (k + 1) t)) hrc2 hrc2 (hT 0).2 (hT 1).2
  have hAll := timeRows_add_aux_sum2 hab (fun t x ↦ H t x + γ t * F t x)
    (fun t x ↦ -((D t x) 0) * pd 0 (E t) x + -((D t x) 1) * pd 1 (E t) x) h12.1 h34.1 n
    (fun j' k t ↦ wE * SH j' k t + rowConv (fun m _ _ ↦ Aγ m) (fun m k t ↦ wF * X m k t) j' k t)
    (fun j' k t ↦ rowConv (fun m _ _ ↦ AD m) (fun m k t ↦ wE * X m (k + 1) t) j' k t +
      rowConv (fun m _ _ ↦ AD m) (fun m k t ↦ wE * X m (k + 1) t) j' k t)
    (fun j' k t ↦ add_nonneg (mul_nonneg hwE (hSH j' k t)) (hrc1 j' k t))
    (fun j' k t ↦ add_nonneg (hrc2 j' k t) (hrc2 j' k t)) h12.2 h34.2
  exact hAll.2 n le_rfl k t ht

/-- Time rows of a transported pair `(E0, E1)` whose second equation also carries the growth term
`μ E1`, from time rows of the sources `H0, H1`, of the coefficients `α, βc, μ` and of the transport
field `D`. -/
theorem timeRows_pieces_aux_transportGrowth {a b : ℝ} (hab : a < b) {ρ : ℝ} (hρ : ρ ≤ 1)
    (ν : ℝ) (hν : 0 < ν)
    (E0 E1 H0 H1 : ℝ → R2 → ℝ) (α βc μ : ℝ → ℝ) (D : ℝ → (R2 →L[ℝ] R2))
    (hE0 : EnvSmooth (Icc a b) E0) (hE1 : EnvSmooth (Icc a b) E1)
    (hH0 : EnvSmooth (Icc a b) H0) (hH1 : EnvSmooth (Icc a b) H1)
    (hα : ContDiffOn ℝ ∞ α (Icc a b)) (hβc : ContDiffOn ℝ ∞ βc (Icc a b))
    (hμ : ContDiffOn ℝ ∞ μ (Icc a b))
    (hD : ContDiffOn ℝ ∞ D (Icc a b))
    (hsupp : ∀ t ∈ Icc a b, tsupport (E0 t) ⊆ Metric.ball 0 ρ ∧ tsupport (E1 t) ⊆ Metric.ball 0 ρ)
    (hPDE : ∀ t ∈ Icc a b, ∀ x : R2,
      HasDerivWithinAt (fun τ ↦ E0 τ x) (H0 t x + α t * E1 t x -
        advect (fun y ↦ D t y) (E0 t) x) (Icc a b) t ∧
      HasDerivWithinAt (fun τ ↦ E1 τ x) (H1 t x + βc t * E0 t x + μ t * E1 t x -
        advect (fun y ↦ D t y) (E1 t) x)
        (Icc a b) t)
    (nmax : ℕ) (X SH : ℕ → ℕ → ℝ → ℝ) (Ac Aμ AD : ℕ → ℝ)
    (hX : ∀ n k t, 0 ≤ X n k t) (hSH : ∀ n k t, 0 ≤ SH n k t) (hAc0 : ∀ m, 0 ≤ Ac m)
    (hAμ0 : ∀ m, 0 ≤ Aμ m)
    (hAD0 : ∀ m, 0 ≤ AD m)
    (h0 : ∀ (k : ℕ), ∀ t ∈ Icc a b, Analysis.cnorm k (E0 t) ≤ ENNReal.ofReal (X 0 k t) ∧
      Analysis.cnorm k (E1 t) ≤ ENNReal.ofReal (ν * X 0 k t))
    (hHr : ∀ n ≤ nmax, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ H0 s x) (Icc a b) t) ≤
        ENNReal.ofReal (SH n k t) ∧
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ H1 s x) (Icc a b) t) ≤
        ENNReal.ofReal (ν * SH n k t))
    (hαr : ∀ m ≤ nmax, ∀ t ∈ Icc a b, ν * |iteratedDerivWithin m α (Icc a b) t| ≤ Ac m ∧
      |iteratedDerivWithin m βc (Icc a b) t| ≤ ν * Ac m)
    (hμr : ∀ m ≤ nmax, ∀ t ∈ Icc a b, |iteratedDerivWithin m μ (Icc a b) t| ≤ Aμ m)
    (hDr : ∀ m ≤ nmax, ∀ t ∈ Icc a b, ‖iteratedDerivWithin m D (Icc a b) t‖ ≤ AD m)
    (hcl : ∀ n < nmax + 1, ∀ (k : ℕ), ∀ t ∈ Icc a b, SH n k t + rowConv (fun m _ _ ↦ Ac m) X n k t +
      rowConv (fun m _ _ ↦ Aμ m) X n k t +
      2 * rowConv (fun m _ _ ↦ AD m) (fun m k t ↦ X m (k + 1) t) n k t ≤ X (n + 1) k t) :
    ∀ n ≤ nmax + 1, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ E0 s x) (Icc a b) t) ≤
          ENNReal.ofReal (X n k t) ∧
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ E1 s x) (Icc a b) t) ≤
          ENNReal.ofReal (ν * X n k t) := by
  have hν0 : ν ≠ 0 := hν.ne'
  set H1' : ℝ → R2 → ℝ := fun t x ↦ H1 t x + μ t * E1 t x
  have hμs : EnvSmooth (Icc a b) (fun t (_ : R2) ↦ μ t) :=
    hμ.comp contDiffOn_fst (fun z (hz : z ∈ Icc a b ×ˢ (univ : Set R2)) ↦ hz.1)
  have hμE1s : EnvSmooth (Icc a b) (fun t x ↦ μ t * E1 t x) := hμs.mul hE1
  have hH1's : EnvSmooth (Icc a b) H1' := hH1.add hμE1s
  have hPDE1 : ∀ t ∈ Icc a b, ∀ x : R2,
      HasDerivWithinAt (fun τ ↦ E1 τ x) (H1' t x + βc t * E0 t x - advect (fun y ↦ D t y) (E1 t) x)
        (Icc a b) t := by
    grind
  suffices key : ∀ n, n ≤ nmax + 1 → ∀ n' ≤ n, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n' (fun s ↦ E0 s x) (Icc a b) t) ≤
        ENNReal.ofReal (X n' k t) ∧
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n' (fun s ↦ E1 s x) (Icc a b) t) ≤
        ENNReal.ofReal (ν * X n' k t) from
    fun n hn k t ht ↦ key n hn n le_rfl k t ht
  intro n
  induction n with
  | zero =>
    intro _ n' hn' k t ht
    obtain rfl : n' = 0 := Nat.le_zero.mp hn'
    have e0 : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ E0 s x) (Icc a b) t) = E0 t := by rfl
    have e1 : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ E1 s x) (Icc a b) t) = E1 t := by rfl
    rw [e0, e1]
    exact h0 k t ht
  | succ n ih =>
    intro hn n' hn' k t ht
    by_cases hlt : n' ≤ n
    · exact ih (by omega) n' hlt k t ht
    obtain rfl : n' = n + 1 := by omega
    have hnm : n ≤ nmax := by omega
    have IH := ih (by omega)
    have hE0r : ∀ m ≤ n, ∀ (k : ℕ), ∀ t ∈ Icc a b,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin m (fun s ↦ E0 s x) (Icc a b) t) ≤
          ENNReal.ofReal (1 * X m k t) :=
      fun m hm k t ht ↦ by rw [one_mul]; exact (IH m hm k t ht).1
    have hE1r : ∀ m ≤ n, ∀ (k : ℕ), ∀ t ∈ Icc a b,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin m (fun s ↦ E1 s x) (Icc a b) t) ≤
          ENNReal.ofReal (ν * X m k t) :=
      fun m hm k t ht ↦ (IH m hm k t ht).2
    have hH0r : ∀ m ≤ n, ∀ (k : ℕ), ∀ t ∈ Icc a b,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin m (fun s ↦ H0 s x) (Icc a b) t) ≤
          ENNReal.ofReal (1 * SH m k t) :=
      fun m hm k t ht ↦ by rw [one_mul]; exact (hHr m (hm.trans hnm) k t ht).1
    have hμE' := timeRows_mul_fun hab (fun t _ ↦ μ t) E1 hμs hE1 n
      (fun m _ _ ↦ Aμ m) (fun m k t ↦ ν * X m k t) (fun m _ _ ↦ hAμ0 m) (fun m k t ↦
        mul_nonneg hν.le (hX m k t))
      (fun i hi k t ht ↦ by
        rw [← Analysis.cnormOn_univ]
        exact (Evolution.cnormOn_const_le _ _ _).trans
            (ENNReal.ofReal_le_ofReal (hμr i (hi.trans hnm) t ht))) hE1r
    have hrcμ : ∀ m k t, rowConv (fun m _ _ ↦ Aμ m) (fun m k t ↦ ν * X m k t) m k t =
        ν * rowConv (fun m _ _ ↦ Aμ m) X m k t := fun m k t ↦ by
      simp only [rowConv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hH1r : ∀ m ≤ n, ∀ (k : ℕ), ∀ t ∈ Icc a b,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin m (fun s ↦ H1' s x) (Icc a b) t) ≤
          ENNReal.ofReal (ν * (SH m k t + rowConv (fun m _ _ ↦ Aμ m) X m k t)) := by
      intro m hm k t ht
      have h :=
        (timeRows_add_aux_sum2 hab H1 (fun t x ↦ μ t * E1 t x) hH1 hμE1s n
            (fun m k t ↦ ν * SH m k t)
        (rowConv (fun m _ _ ↦ Aμ m) (fun m k t ↦ ν * X m k t)) (fun m k t ↦
          mul_nonneg hν.le (hSH m k t))
        (fun m k t ↦ by
          rw [hrcμ]; exact mul_nonneg hν.le
              (timeRows_mul_dot_aux_rc_nonneg (fun i _ _ ↦ hAμ0 i) hX m k t))
        (fun m hm k t ht ↦ (hHr m (hm.trans hnm) k t ht).2) hμE'.2).2 m hm k t ht
      refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [hrcμ]; ring
    have hαr' : ∀ m ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin m α (Icc a b) t| ≤ Ac m / ν :=
      fun m hm t ht ↦ by rw [le_div_iff₀ hν, mul_comm]; exact (hαr m (hm.trans hnm) t ht).1
    have hβr' : ∀ m ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin m βc (Icc a b) t| ≤ ν * Ac m :=
      fun m hm t ht ↦ (hαr m (hm.trans hnm) t ht).2
    have hDr' : ∀ m ≤ n, ∀ t ∈ Icc a b, ‖iteratedDerivWithin m D (Icc a b) t‖ ≤ AD m :=
      fun m hm t ht ↦ hDr m (hm.trans hnm) t ht
    have hcl' := hcl n (by omega) k t ht
    have eR : rowConv (fun m _ _ ↦ AD m) (fun m k t ↦ ν * X m (k + 1) t) n k t =
        ν * rowConv (fun m _ _ ↦ AD m) (fun m k t ↦ X m (k + 1) t) n k t := by
      simp only [rowConv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hrcμ0 : 0 ≤ rowConv (fun m _ _ ↦ Aμ m) X n k t :=
      timeRows_mul_dot_aux_rc_nonneg (fun i _ _ ↦ hAμ0 i) hX n k t
    constructor
    · have h := timeRows_pieces_aux_slotStep hab hρ E0 E1 H0 α D hE0 hE1 hH0 hα hD
          (fun t ht ↦ (hsupp t ht).1)
        (fun t ht x ↦ (hPDE t ht x).1) n 1 ν zero_le_one hν.le X SH (fun m ↦ Ac m / ν) AD hX hSH
        (fun m ↦ div_nonneg (hAc0 m) hν.le) hAD0 hE0r hE1r hH0r hαr' hDr' k ht
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have e1 : rowConv (fun m _ _ ↦ Ac m / ν) (fun m k t ↦ ν * X m k t) n k t =
          rowConv (fun m _ _ ↦ Ac m) X n k t := by
        simp only [rowConv]
        exact Finset.sum_congr rfl fun i _ ↦ by field_simp
      simp only [one_mul, e1]
      linarith
    · have h := timeRows_pieces_aux_slotStep hab hρ E1 E0 H1' βc D hE1 hE0 hH1's hβc hD
          (fun t ht ↦ (hsupp t ht).2)
        hPDE1 n ν 1 hν.le zero_le_one X (fun m k t ↦ SH m k t + rowConv (fun m _ _ ↦ Aμ m) X m k t)
        (fun m ↦ ν * Ac m) AD hX (fun m k t ↦ add_nonneg (hSH m k t)
          (timeRows_mul_dot_aux_rc_nonneg (fun i _ _ ↦ hAμ0 i) hX m k t))
        (fun m ↦ mul_nonneg hν.le (hAc0 m)) hAD0 hE1r hE0r hH1r hβr' hDr' k ht
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have e1 : rowConv (fun m _ _ ↦ ν * Ac m) (fun m k t ↦ 1 * X m k t) n k t =
          ν * rowConv (fun m _ _ ↦ Ac m) X n k t := by
        simp only [rowConv, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [e1, eR]
      have := mul_le_mul_of_nonneg_left hcl' hν.le
      nlinarith [hrcμ0, hν.le]

/-- The case `μ = 0` of `timeRows_pieces_aux_transportGrowth`. For a pair `(E0, E1)` supported in
the ball of radius `ρ ≤ 1` and solving `∂_t E0 = H0 + α E1 - D x · ∇E0` and
`∂_t E1 = H1 + βc E0 - D x · ∇E1`, rows `X n k t` for `E0` and `ν X n k t` for `E1` hold up to order
`nmax + 1` as soon as they hold at order zero and satisfy the closure inequality
`SH + rowConv Ac X + 2 rowConv AD X(k + 1) ≤ X(n + 1)`. -/
private theorem timeRows_pieces_aux_transport {a b : ℝ} (hab : a < b) {ρ : ℝ} (hρ : ρ ≤ 1)
    (ν : ℝ) (hν : 0 < ν)
    (E0 E1 H0 H1 : ℝ → R2 → ℝ) (α βc : ℝ → ℝ) (D : ℝ → (R2 →L[ℝ] R2))
    (hE0 : EnvSmooth (Icc a b) E0) (hE1 : EnvSmooth (Icc a b) E1)
    (hH0 : EnvSmooth (Icc a b) H0) (hH1 : EnvSmooth (Icc a b) H1)
    (hα : ContDiffOn ℝ ∞ α (Icc a b)) (hβc : ContDiffOn ℝ ∞ βc (Icc a b))
    (hD : ContDiffOn ℝ ∞ D (Icc a b))
    (hsupp : ∀ t ∈ Icc a b, tsupport (E0 t) ⊆ Metric.ball 0 ρ ∧ tsupport (E1 t) ⊆ Metric.ball 0 ρ)
    (hPDE : ∀ t ∈ Icc a b, ∀ x : R2,
      HasDerivWithinAt (fun τ ↦ E0 τ x) (H0 t x + α t * E1 t x -
        advect (fun y ↦ D t y) (E0 t) x) (Icc a b) t ∧
      HasDerivWithinAt (fun τ ↦ E1 τ x) (H1 t x + βc t * E0 t x -
        advect (fun y ↦ D t y) (E1 t) x) (Icc a b) t)
    (nmax : ℕ) (X SH : ℕ → ℕ → ℝ → ℝ) (Ac AD : ℕ → ℝ)
    (hX : ∀ n k t, 0 ≤ X n k t) (hSH : ∀ n k t, 0 ≤ SH n k t) (hAc0 : ∀ m, 0 ≤ Ac m)
    (hAD0 : ∀ m, 0 ≤ AD m)
    (h0 : ∀ (k : ℕ), ∀ t ∈ Icc a b, Analysis.cnorm k (E0 t) ≤ ENNReal.ofReal (X 0 k t) ∧
      Analysis.cnorm k (E1 t) ≤ ENNReal.ofReal (ν * X 0 k t))
    (hHr : ∀ n ≤ nmax, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ H0 s x) (Icc a b) t) ≤
        ENNReal.ofReal (SH n k t) ∧
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ H1 s x) (Icc a b) t) ≤
        ENNReal.ofReal (ν * SH n k t))
    (hαr : ∀ m ≤ nmax, ∀ t ∈ Icc a b, ν * |iteratedDerivWithin m α (Icc a b) t| ≤ Ac m ∧
      |iteratedDerivWithin m βc (Icc a b) t| ≤ ν * Ac m)
    (hDr : ∀ m ≤ nmax, ∀ t ∈ Icc a b, ‖iteratedDerivWithin m D (Icc a b) t‖ ≤ AD m)
    (hcl : ∀ n < nmax + 1, ∀ (k : ℕ), ∀ t ∈ Icc a b, SH n k t + rowConv (fun m _ _ ↦ Ac m) X n k t +
      2 * rowConv (fun m _ _ ↦ AD m) (fun m k t ↦ X m (k + 1) t) n k t ≤ X (n + 1) k t) :
    ∀ n ≤ nmax + 1, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ E0 s x) (Icc a b) t) ≤
          ENNReal.ofReal (X n k t) ∧
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ E1 s x) (Icc a b) t) ≤
          ENNReal.ofReal (ν * X n k t) := by
  have hz : ∀ m ≤ nmax, ∀ t ∈ Icc a b, |iteratedDerivWithin m (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) t| ≤
      (fun _ : ℕ ↦ (0 : ℝ)) m :=
    fun m _ t _ ↦ by rw [iteratedDerivWithin_const]; split_ifs <;> simp
  refine timeRows_pieces_aux_transportGrowth hab hρ ν hν E0 E1 H0 H1 α βc (fun _ ↦ 0) D hE0
      hE1 hH0 hH1 hα hβc
    contDiffOn_const hD hsupp (fun t ht x ↦
      ⟨(hPDE t ht x).1, (hPDE t ht x).2.congr_deriv (by simp only [zero_mul, add_zero])⟩)
    nmax X SH Ac (fun _ ↦ 0) AD hX hSH hAc0 (fun _ ↦ le_rfl) hAD0 h0 hHr hαr hz hDr
      fun n hn k t ht ↦ ?_
  have h0' : rowConv (fun _ (_ : ℕ) (_ : ℝ) ↦ (0 : ℝ)) X n k t = 0 := by simp [rowConv]
  simp only [h0', add_zero]
  exact hcl n hn k t ht

/-- A product of five nonnegative factors is monotone in each factor. -/
private theorem timeRows_pieces_aux_mul5 {a b c d f a' b' c' d' f' : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hf : 0 ≤ f) (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') (h4 : d ≤ d')
    (h5 : f ≤ f') :
    a * b * c * d * f ≤ a' * b' * c' * d' * f' := by
  have ha' := ha.trans h1
  have hb' := hb.trans h2
  have hc' := hc.trans h3
  have hd' := hd.trans h4
  exact mul_le_mul (mul_le_mul
      (mul_le_mul (mul_le_mul h1 h2 hb ha') h3 hc (mul_nonneg ha' hb')) h4 hd
    (mul_nonneg (mul_nonneg ha' hb') hc')) h5 hf (mul_nonneg
      (mul_nonneg (mul_nonneg ha' hb') hc') hd')

/-- The closure inequality of `timeRows_pieces_aux_transport` for rows of the shape
`Qe n k (log N)^Qe(n, k) L'^n e(t) lam(k + n)`. It holds when the constants satisfy the recursion
`Qs n k + 2^n 2^k (Qe n k + 2 Qe n (k + 1)) + Qe n k ≤ Qe (n + 1) k` and the source envelope times
the gain `δ` is at most the envelope `e`. -/
theorem timeRows_pieces_aux_closure (lg L' Lr σb δ : ℝ) (e e' : ℝ → ℝ) (lam : ℕ → ℝ)
    (hlg : 1 ≤ lg) (hL' : 1 ≤ L') (hLr : 0 ≤ Lr) (hLrL' : Lr ≤ L') (hσbL' : σb ≤ L')
    (hδ : 0 ≤ δ) (hlam0 : ∀ m, 0 ≤ lam m) (hlam : ∀ m m', m ≤ m' → lam m ≤ lam m')
    (Qe Qs : ℕ → ℕ → ℝ) (hQe : ∀ n k, 0 ≤ Qe n k) (hQs : ∀ n k, 0 ≤ Qs n k)
    (hrec : ∀ n k, Qs n k + 2 ^ n * 2 ^ k * (Qe n k + 2 * Qe n (k + 1)) + Qe n k ≤ Qe (n + 1) k)
    (n k : ℕ) (t : ℝ) (he : 0 ≤ e t) (he' : 0 ≤ e' t) (hee' : e' t * δ ≤ e t) :
    Qs n k * lg ^ Qs n k * L' ^ n * e' t * lam (k + n) * δ +
      rowConv (fun m _ _ ↦ σb * Lr ^ m) (fun m k t ↦
        Qe m k * lg ^ Qe m k * L' ^ m * e t * lam (k + m)) n k t +
      2 * rowConv (fun m _ _ ↦ Lr ^ (m + 1))
        (fun m k t ↦ Qe m (k + 1) * lg ^ Qe m (k + 1) * L' ^ m * e t * lam (k + 1 + m)) n k t ≤
      Qe (n + 1) k * lg ^ Qe (n + 1) k * L' ^ (n + 1) * e t * lam (k + (n + 1)) := by
  have hlg0 : 0 < lg := by linarith
  have hL'0 : 0 ≤ L' := by linarith
  have hrp : ∀ x y : ℝ, x ≤ y → lg ^ x ≤ lg ^ y :=
    fun x y h ↦ Real.rpow_le_rpow_of_exponent_le hlg h
  have hstep : ∀ m k, Qe m k ≤ Qe (m + 1) k := fun m k ↦ by
    have h1 := hrec m k
    have h2 : 0 ≤ Qs m k + 2 ^ m * 2 ^ k * (Qe m k + 2 * Qe m (k + 1)) := by
      have := hQs m k; have := hQe m k; have := hQe m (k + 1); positivity
    linarith
  have hmono : ∀ k m m', m ≤ m' → Qe m k ≤ Qe m' k := by
    intro k m m' h
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hstep _ k)
  set Q' := Qe (n + 1) k with hQ'
  have hQs_le : Qs n k ≤ Q' := by
    have := hrec n k; have := hQe n k; have := hQe n (k + 1)
    have : 0 ≤ (2 : ℝ) ^ n * 2 ^ k * (Qe n k + 2 * Qe n (k + 1)) := by positivity
    linarith
  have hQn_le : Qe n k ≤ Q' := hstep n k
  have hQn1_le : Qe n (k + 1) ≤ Q' := by
    have h1 := hrec n k; have := hQe n k; have := hQs n k; have h4 := hQe n (k + 1)
    have h22 : (1 : ℝ) ≤ 2 ^ n * 2 ^ k :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    nlinarith
  set M := lg ^ Q' * L' ^ (n + 1) * e t * lam (k + (n + 1)) with hM
  have hM0 : 0 ≤ M := by have := he; have := hlam0 (k + (n + 1)); positivity
  have h1 : Qs n k * lg ^ Qs n k * L' ^ n * e' t * lam (k + n) * δ ≤ Qs n k * M := by
    have e5 : lam (k + n) ≤ lam (k + (n + 1)) := hlam _ _ (by omega)
    have key := timeRows_pieces_aux_mul5 (hQs n k) (Real.rpow_nonneg hlg0.le _) (pow_nonneg hL'0 n)
      (mul_nonneg he' hδ) (hlam0 (k + n)) le_rfl (hrp _ _ hQs_le)
        (pow_le_pow_right₀ hL' (Nat.le_succ n))
      hee' e5
    calc Qs n k * lg ^ Qs n k * L' ^ n * e' t * lam (k + n) * δ
        = Qs n k * lg ^ Qs n k * L' ^ n * (e' t * δ) * lam (k + n) := by ring
      _ ≤ Qs n k * lg ^ Q' * L' ^ (n + 1) * e t * lam (k + (n + 1)) := key
      _ = Qs n k * M := by simp only [hM]; ring
  have h2 : rowConv (fun m _ _ ↦ σb * Lr ^ m) (fun m k t ↦
      Qe m k * lg ^ Qe m k * L' ^ m * e t * lam (k + m)) n k t ≤
      2 ^ n * 2 ^ k * (Qe n k * M) := by
    refine timeRows_solOp_aux_rowConvLe _ _ n k t _ fun i hi ↦ ?_
    show σb * Lr ^ i * (Qe (n - i) k * lg ^ Qe (n - i) k * L' ^ (n - i) * e t * lam (k + (n - i))) ≤
        Qe n k * M
    have hA : σb * Lr ^ i ≤ L' ^ (i + 1) := by
      rw [pow_succ']
      exact mul_le_mul hσbL' (pow_le_pow_left₀ hLr hLrL' i) (pow_nonneg hLr i) hL'0
    have e1 : Qe (n - i) k ≤ Qe n k := hmono k _ _ (Nat.sub_le n i)
    have hB := timeRows_pieces_aux_mul5 (hQe (n - i) k) (Real.rpow_nonneg hlg0.le _)
        (pow_nonneg hL'0 (n - i))
      he (hlam0 (k + (n - i))) e1 (hrp _ _ (e1.trans hQn_le)) le_rfl le_rfl
        (hlam _ (k + (n + 1)) (by omega))
    have hB0 : 0 ≤ Qe (n - i) k * lg ^ Qe (n - i) k * L' ^ (n - i) * e t * lam (k + (n - i)) := by
      have := hQe (n - i) k; have := he; have := hlam0 (k + (n - i)); positivity
    calc σb * Lr ^ i * (Qe (n - i) k * lg ^ Qe (n - i) k * L' ^ (n - i) * e t * lam (k + (n - i)))
        ≤ L' ^ (i + 1) * (Qe n k * lg ^ Q' * L' ^ (n - i) * e t * lam (k + (n + 1))) :=
          mul_le_mul hA hB hB0 (pow_nonneg hL'0 _)
      _ = Qe n k * (lg ^ Q' * (L' ^ (i + 1) * L' ^ (n - i)) * e t * lam (k + (n + 1))) := by ring
      _ = Qe n k * M := by rw [← pow_add, show i + 1 + (n - i) = n + 1 by omega]
  have h3 : rowConv (fun m _ _ ↦ Lr ^ (m + 1))
      (fun m k t ↦ Qe m (k + 1) * lg ^ Qe m (k + 1) * L' ^ m * e t * lam (k + 1 + m)) n k t ≤
      2 ^ n * 2 ^ k * (Qe n (k + 1) * M) := by
    refine timeRows_solOp_aux_rowConvLe _ _ n k t _ fun i hi ↦ ?_
    show Lr ^ (i + 1) * (Qe (n - i) (k + 1) * lg ^ Qe (n - i) (k + 1) * L' ^ (n - i) * e t *
        lam (k + 1 + (n - i))) ≤
      Qe n (k + 1) * M
    have hA : Lr ^ (i + 1) ≤ L' ^ (i + 1) := pow_le_pow_left₀ hLr hLrL' (i + 1)
    have e1 : Qe (n - i) (k + 1) ≤ Qe n (k + 1) := hmono (k + 1) _ _ (Nat.sub_le n i)
    have hB := timeRows_pieces_aux_mul5 (hQe (n - i) (k + 1)) (Real.rpow_nonneg hlg0.le _)
        (pow_nonneg hL'0 (n - i))
      he (hlam0 (k + 1 + (n - i))) e1 (hrp _ _ (e1.trans hQn1_le)) le_rfl le_rfl
      (hlam _ (k + (n + 1)) (by omega))
    have hB0 : 0 ≤ Qe (n - i) (k + 1) * lg ^ Qe (n - i) (k + 1) * L' ^ (n - i) * e t *
        lam (k + 1 + (n - i)) := by
      have := hQe (n - i) (k + 1); have := he; have := hlam0 (k + 1 + (n - i)); positivity
    calc Lr ^ (i + 1) * (Qe (n - i) (k + 1) * lg ^ Qe (n - i) (k + 1) * L' ^ (n - i) * e t *
        lam (k + 1 + (n - i)))
        ≤ L' ^ (i + 1) * (Qe n (k + 1) * lg ^ Q' * L' ^ (n - i) * e t * lam (k + (n + 1))) :=
          mul_le_mul hA hB hB0 (pow_nonneg hL'0 _)
      _ = Qe n (k + 1) * (lg ^ Q' * (L' ^ (i + 1) * L' ^ (n - i)) * e t * lam (k + (n + 1))) := by
        ring
      _ = Qe n (k + 1) * M := by rw [← pow_add, show i + 1 + (n - i) = n + 1 by omega]
  have hsum : Qs n k + 2 ^ n * 2 ^ k * (Qe n k + 2 * Qe n (k + 1)) ≤ Q' := by grind
  calc Qs n k * lg ^ Qs n k * L' ^ n * e' t * lam (k + n) * δ +
        rowConv (fun m _ _ ↦ σb * Lr ^ m) (fun m k t ↦
          Qe m k * lg ^ Qe m k * L' ^ m * e t * lam (k + m)) n k t +
        2 * rowConv (fun m _ _ ↦ Lr ^ (m + 1))
          (fun m k t ↦ Qe m (k + 1) * lg ^ Qe m (k + 1) * L' ^ m * e t * lam (k + 1 + m)) n k t
      ≤ Qs n k * M + 2 ^ n * 2 ^ k * (Qe n k * M) + 2 * (2 ^ n * 2 ^ k * (Qe n (k + 1) * M)) := by
        linarith
    _ = (Qs n k + 2 ^ n * 2 ^ k * (Qe n k + 2 * Qe n (k + 1))) * M := by ring
    _ ≤ Q' * M := mul_le_mul_of_nonneg_right hsum hM0
    _ = Qe (n + 1) k * lg ^ Qe (n + 1) k * L' ^ (n + 1) * e t * lam (k + (n + 1)) := by
      simp only [hM, hQ']; ring

/-- The coefficients of piece `i + 1` are Duhamel integrals: `∫_(t_in)^t` of `envTh` and `envOm`
applied to minus the coefficients of the error `Ftilde i` at time `s`. -/
private theorem timeRows_pieces_aux_repr (Pr : Profiles) (p : LayerParams) {κ : ℝ} {B : Background}
    (R : RecipeKin κ p.M B)
    (Nprev : ℝ) (i : ℕ) (hi : 1 ≤ i) (l : ℕ) (q : Fin 2) :
    ((piece Pr p R Nprev (i + 1)).th.g l q = fun t x ↦ ∫ s in B.tIn..t,
        envTh R p.N l ((Analysis.Pres.neg (Ftilde Pr p R Nprev i).th).coef l q s)
          ((Analysis.Pres.neg (Ftilde Pr p R Nprev i).om).coef l q s) s t x) ∧
    ((piece Pr p R Nprev (i + 1)).om.g l q = fun t x ↦ ∫ s in B.tIn..t,
        envOm R p.N l ((Analysis.Pres.neg (Ftilde Pr p R Nprev i).th).coef l q s)
          ((Analysis.Pres.neg (Ftilde Pr p R Nprev i).om).coef l q s) s t x) := by
  rw [(piece_succ Pr p R Nprev).2.2 i hi]
  exact ⟨rfl, rfl⟩

/-- The coefficients of `-P` are jointly smooth when those of `P` are, and every `C^k` bound on a
time derivative of `P.g l q` holds for them. -/
theorem timeRows_pieces_aux_negCoef {a b : ℝ} (P : Analysis.Pres) (l : ℕ) (q : Fin 2)
    (hP : EnvSmooth (Icc a b) (P.g l q)) :
    EnvSmooth (Icc a b) ((Analysis.Pres.neg P).coef l q) ∧
    ∀ (m k : ℕ) (t : ℝ) (A : ℝ), 0 ≤ A →
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin m (fun s ↦ P.g l q s x) (Icc a b) t) ≤
        ENNReal.ofReal A →
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin m (fun s ↦
        (Analysis.Pres.neg P).coef l q s x) (Icc a b) t) ≤
        ENNReal.ofReal A := by
  by_cases hl : l ≤ P.L
  · have hfun : (Analysis.Pres.neg P).coef l q = fun t x ↦ -P.g l q t x := by
      funext t x; simp [Analysis.Pres.coef, Analysis.Pres.neg, hl]
    rw [hfun]
    refine ⟨hP.neg, fun m k t A hA h ↦ ?_⟩
    have hfun' : (fun x ↦ iteratedDerivWithin m (fun s ↦ -P.g l q s x) (Icc a b) t) =
        fun x ↦ (-1 : ℝ) * iteratedDerivWithin m (fun s ↦ P.g l q s x) (Icc a b) t := by
      funext x; rw [iteratedDerivWithin_fun_neg, neg_one_mul]
    rw [hfun', ← Analysis.cnormOn_univ]
    have h' := Evolution.cnormOn_const_mul_le (-1 : ℝ) ((Analysis.cnormOn_univ k _).le.trans h)
    simpa only [abs_neg, abs_one, one_mul] using h'
  · have hfun : (Analysis.Pres.neg P).coef l q = fun _ _ ↦ 0 := by
      funext t x; simp [Analysis.Pres.coef, Analysis.Pres.neg, hl]
    rw [hfun]
    exact ⟨contDiffOn_const, fun m k t A _ _ ↦ timeRows_neg_Ppos_aux_zero _ m k t A⟩

/-- The step from the sources of piece `i` to the coefficients of piece `i + 1`. Above a threshold,
suppose the constants `Qe` and `Qs` satisfy the recursion of `timeRows_pieces_aux_closure`, piece
`i + 1` satisfies the space envelope bound `EnvBoundAt` with constants `Qe 0 k`, and the error
`Ftilde i` satisfies `SrcTimeBoundAt` with constants `Qs m k` and rate `L + bbar σ` up to order `n`.
Then piece `i + 1` satisfies `EnvTimeBoundAt` with constants `Qe n' k` up to order `n + 1`. The
coefficients of the piece solve the transport system of the amplitudes, with the error as source. -/
private theorem timeRows_pieces_aux_envStep (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ContDiffOn ℝ ∞ (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) →
      ∀ (i n : ℕ), 1 ≤ i → n ≤ j → ∀ (Qe Qs : ℕ → ℕ → ℝ), (∀ n k, 0 ≤ Qe n k) →
      (∀ n k, 0 ≤ Qs n k) →
      (∀ n k, Qs n k + 2 ^ n * 2 ^ k * (Qe n k + 2 * Qe n (k + 1)) + Qe n k ≤ Qe (n + 1) k) →
      (∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt Pr p R Nprev (Qe 0 k) (i + 1) k t) →
      (∀ m ≤ n, ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
        SrcTimeBoundAt Pr p R Nprev (fun _ ↦ Qs m k) (L + bbar * B.sigma κ) i m k t) →
      ∀ n' ≤ n + 1, ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
        EnvTimeBoundAt Pr p R Nprev (fun _ ↦ Qe n' k) (L + bbar * B.sigma κ) (i + 1) n' k t := by
  obtain ⟨N1, hN1⟩ := piece_jointSmooth Pr β Cg
  obtain ⟨N2, hN2⟩ := phaseHyp_of_gaugeHyp β Cg
  refine ⟨max N1 N2,
      fun p hpβ hpN κ B R K Nprev hG hS hA j L hBT bbar hbbar hrows hAgen i n hi hnj Qe
      Qs hQe hQs hrec
    h0 hsrc ↦ ?_⟩
  have hN1' : N1 ≤ p.N := (le_max_left _ _).trans hpN
  have hN2' : N2 ≤ p.N := (le_max_right _ _).trans hpN
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hab.le
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hN1le : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < p.N := by linarith
  have hlg : 1 ≤ Real.log p.N := by rwa [Real.le_log_iff_exp_le hNpos]
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hL0 : 0 ≤ L := by linarith
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hLL' : L ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ0; linarith
  have hL'1 : 1 ≤ L + bbar * B.sigma κ := hL1.trans hLL'
  have hσbL' : B.sigma κ * bbar ≤ L + bbar * B.sigma κ := by nlinarith
  have hM1 : 1 ≤ p.M := by
    change 1 ≤ Nat.ceil (1 / p.β ^ 2)
    exact Nat.one_le_iff_ne_zero.2
        (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by have := p.β_pos; positivity)))
  have h43 : FirstOrderHyp R p.N := firstOrderHyp_of_gaugeHyp p R K hG hS hM1
  have hρ1 : p.gammaStar * p.ell ≤ 1 :=
    (hN2 p hpβ hN2' R K Nprev hG hS B.tIn htIn).ℓ'_le.trans (min_le_left _ _)
  have hjs := hN1 p hpβ hN1' R K Nprev hG hS
  have hgr : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ R.growth t := fun t ht ↦ (hA t ht).1
  have hts : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have heS0 : ∀ (i' : ℕ), 1 ≤ i' → ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i' t :=
    fun i' hi' t ht ↦ (envScale_le_envScale_one p R t (hgr t ht) hN1le i' hi').1
  have hlam0 : ∀ m, 0 ≤ lamPow p m := fun m ↦ by unfold lamPow; positivity
  have hlam : ∀ m m' : ℕ, m ≤ m' → lamPow p m ≤ lamPow p m' := fun m m' h ↦ by
    unfold lamPow
    refine Real.rpow_le_rpow_of_exponent_le hN1le ?_
    have : (m : ℝ) ≤ m' := by exact_mod_cast h
    have := p.β_pos
    nlinarith
  have hee' : ∀ t ∈ Icc B.tIn B.τ, envScale p R i t * p.N ^ (-(3 * p.β)) ≤
      envScale p R (i + 1) t := by
    intro t ht
    unfold envScale
    have hexp : p.N ^ (-(2 * p.β * ((i : ℝ) - 1))) * p.N ^ (-(3 * p.β)) ≤
        p.N ^ (-(2 * p.β * (((i + 1 : ℕ) : ℝ) - 1))) := by
      rw [← Real.rpow_add hNpos]
      refine Real.rpow_le_rpow_of_exponent_le hN1le ?_
      push_cast
      nlinarith [p.β_pos]
    calc R.growth t * p.thetaSeed * p.N ^ (-(2 * p.β * ((i : ℝ) - 1))) * p.N ^ (-(3 * p.β))
        = R.growth t * p.thetaSeed *
          (p.N ^ (-(2 * p.β * ((i : ℝ) - 1))) * p.N ^ (-(3 * p.β))) := by ring
      _ ≤ R.growth t * p.thetaSeed * p.N ^ (-(2 * p.β * (((i + 1 : ℕ) : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg (hgr t ht) hts)
  set lg := Real.log p.N with hlg_def
  set L' := L + bbar * B.sigma κ with hL'_def
  set eS : ℝ → ℝ := fun t ↦ max (envScale p R (i + 1) t) 0
  set eS' : ℝ → ℝ := fun t ↦ max (envScale p R i t) 0
  have heS_eq : ∀ t ∈ Icc B.tIn B.τ, eS t = envScale p R (i + 1) t :=
    fun t ht ↦ max_eq_left (heS0 (i + 1) (by omega) t ht)
  have heS'_eq : ∀ t ∈ Icc B.tIn B.τ, eS' t = envScale p R i t :=
    fun t ht ↦ max_eq_left (heS0 i hi t ht)
  set X : ℕ → ℕ → ℝ → ℝ := fun n k t ↦
      Qe n k * lg ^ Qe n k * L' ^ n * eS t * lamPow p (k + n) with hX_def
  set SH : ℕ → ℕ → ℝ → ℝ := fun n k t ↦
    Qs n k * lg ^ Qs n k * L' ^ n * eS' t * lamPow p (k + n) * p.N ^ (-(3 * p.β)) with hSH_def
  have hX : ∀ n k t, 0 ≤ X n k t := fun n k t ↦ by
    have := hQe n k; have := hlam0 (k + n); have : 0 ≤ eS t := le_max_right _ _
    simp only [hX_def]; positivity
  have hSH : ∀ n k t, 0 ≤ SH n k t := fun n k t ↦ by
    have := hQs n k; have := hlam0 (k + n); have : 0 ≤ eS' t := le_max_right _ _
    simp only [hSH_def]; positivity
  have hcl : ∀ n₀, n₀ < n + 1 → ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
      SH n₀ k t + rowConv (fun m _ _ ↦ B.sigma κ * bbar * L ^ m) X n₀ k t +
        2 * rowConv (fun m _ _ ↦ L ^ (m + 1)) (fun m k t ↦ X m (k + 1) t) n₀ k t ≤
          X (n₀ + 1) k t := by
    intro n₀ _ k t ht
    have he : 0 ≤ eS t := le_max_right _ _
    have he' : 0 ≤ eS' t := le_max_right _ _
    have hee't : eS' t * p.N ^ (-(3 * p.β)) ≤ eS t := by
      rw [heS_eq t ht, heS'_eq t ht]; exact hee' t ht
    exact timeRows_pieces_aux_closure lg L' L (B.sigma κ * bbar) (p.N ^ (-(3 * p.β)))
        eS eS' (lamPow p)
      hlg hL'1 hL0 hLL' hσbL' (Real.rpow_nonneg hNpos.le _) hlam0 hlam Qe Qs hQe hQs hrec n₀ k t
      he he' hee't
  set Agen : ℝ → (R2 →L[ℝ] R2) := fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s) with hAgen_def
  have hArows : FunTimeRows (Icc B.tIn B.τ) Agen j (fun a ↦ bbar * L ^ a) := ⟨hAgen, hrows⟩
  set Lm0 : (R2 →L[ℝ] R2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.apply ℝ R2 (e 1)) with hLm0_def
  set Lm1 : (R2 →L[ℝ] R2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.apply ℝ R2 (e 0)) with hLm1_def
  have hLm0a : ∀ s, Lm0 (Agen s) = R.a s := fun s ↦ by
    simp only [hLm0_def, hAgen_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        PiLp.proj_apply,
      (ampGen_opNorm_apply_aux _ _ _).1, RecipeKin.a]
    simp [e]
  have hLm1b : ∀ s, Lm1 (Agen s) = R.b s := fun s ↦ by
    simp only [hLm1_def, hAgen_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        PiLp.proj_apply,
      (ampGen_opNorm_apply_aux _ _ _).2, RecipeKin.b]
    simp [e]
  have hLmn : ∀ (c : Fin 2) (v : R2), ‖v‖ ≤ 1 →
      ‖(EuclideanSpace.proj (𝕜 := ℝ) c).comp (ContinuousLinearMap.apply ℝ R2 v)‖ ≤ 1 := fun c v hv ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
      calc ‖((EuclideanSpace.proj (𝕜 := ℝ) c).comp (ContinuousLinearMap.apply ℝ R2 v)) T‖ =
            |T v c| := by simp
        _ ≤ ‖T v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T v) c
        _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
        _ ≤ 1 * ‖T‖ := by nlinarith [norm_nonneg T]
  have he1 : ‖(e 1 : R2)‖ ≤ 1 := by simp [e]
  have he0 : ‖(e 0 : R2)‖ ≤ 1 := by simp [e]
  have hLm0n : ‖Lm0‖ ≤ 1 := hLmn 0 (e 1) he1
  have hLm1n : ‖Lm1‖ ≤ 1 := hLmn 1 (e 0) he0
  have haRows := funTimeRows_clm hab Lm0 Agen j _ hArows
  have hbRows := funTimeRows_clm hab Lm1 Agen j _ hArows
  intro n' hn' k t ht l q
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · obtain ⟨-, -, -, -, hth0, hom0, -, -⟩ := piece_bands Pr p R Nprev (i + 1) (by omega)
    have e0 :
        (fun x ↦ iteratedDerivWithin n' (fun s ↦
          (piece Pr p R Nprev (i + 1)).th.g 0 q s x) (Icc B.tIn B.τ) t) =
        fun _ ↦ iteratedDerivWithin n' (fun _ : ℝ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t := by cas
    have e1 :
        (fun x ↦ iteratedDerivWithin n' (fun s ↦
          (piece Pr p R Nprev (i + 1)).om.g 0 q s x) (Icc B.tIn B.τ) t) =
        fun _ ↦ iteratedDerivWithin n' (fun _ : ℝ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t := by cas
    rw [e0, e1]
    exact ⟨timeRows_neg_Ppos_aux_zero _ _ _ _ _, timeRows_neg_Ppos_aux_zero _ _ _ _ _⟩
  set ν : ℝ := B.nu κ p.N * l
  have hν : 0 < ν := by
    have h1 : 0 < B.nu κ p.N := by
      unfold Background.nu
      exact mul_pos hNpos (Real.sqrt_pos.2 (div_pos h43.kappa_pos h43.Aflat_pos))
    have h2 : (0 : ℝ) < l := by exact_mod_cast hl
    exact mul_pos h1 h2
  set Fθ := (Ftilde Pr p R Nprev i).th
  set Fω := (Ftilde Pr p R Nprev i).om
  obtain ⟨-, -, hFθs, hFωs⟩ := hjs i hi l q
  have hcθ := timeRows_pieces_aux_negCoef Fθ l q hFθs
  have hcω := timeRows_pieces_aux_negCoef Fω l q hFωs
  set hθ : ℝ → R2 → ℝ := (Analysis.Pres.neg Fθ).coef l q
  set hω : ℝ → R2 → ℝ := (Analysis.Pres.neg Fω).coef l q
  obtain ⟨hreθ, hreω⟩ := timeRows_pieces_aux_repr Pr p R Nprev i hi l q
  set E0 : ℝ → R2 → ℝ := fun t x ↦ ∫ s in B.tIn..t, envTh R p.N l (hθ s) (hω s) s t x
  set E1 : ℝ → R2 → ℝ := fun t x ↦ ∫ s in B.tIn..t, envOm R p.N l (hθ s) (hω s) s t x
  have hE0eq : (piece Pr p R Nprev (i + 1)).th.g l q = E0 := hreθ
  have hE1eq : (piece Pr p R Nprev (i + 1)).om.g l q = E1 := hreω
  obtain ⟨hE0s, hE1s, -, -⟩ := hjs (i + 1) (by omega) l q
  rw [hE0eq] at hE0s
  rw [hE1eq] at hE1s
  have hsupp : ∀ t ∈ Icc B.tIn B.τ, tsupport (E0 t) ⊆ Metric.ball 0 (p.gammaStar * p.ell) ∧
      tsupport (E1 t) ⊆ Metric.ball 0 (p.gammaStar * p.ell) := by
    intro t ht
    obtain ⟨hpc, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht
    obtain ⟨h1, h2, -, -⟩ := hpc (i + 1) (by omega) l q
    rw [hE0eq] at h1
    rw [hE1eq] at h2
    exact ⟨h1.trans hball, h2.trans hball⟩
  set α : ℝ → ℝ := fun t ↦ B.sigma κ * R.a t / ν with hα_def
  set βc : ℝ → ℝ := fun t ↦ ν * (B.sigma κ * R.b t) with hβc_def
  have hαf : α = fun t ↦ (B.sigma κ / ν) • Lm0 (Agen t) := by
    funext t; rw [hLm0a, smul_eq_mul]; simp only [hα_def]; ring
  have hβf : βc = fun t ↦ (ν * B.sigma κ) • Lm1 (Agen t) := by
    funext t; rw [hLm1b, smul_eq_mul]; simp only [hβc_def]; ring
  have hαR :=
    (funTimeRows_add_smul hab (fun t ↦ Lm0 (Agen t)) (fun t ↦ Lm0 (Agen t)) j _ _ haRows haRows
    (B.sigma κ / ν)).2
  have hβR :=
    (funTimeRows_add_smul hab (fun t ↦ Lm1 (Agen t)) (fun t ↦ Lm1 (Agen t)) j _ _ hbRows hbRows
    (ν * B.sigma κ)).2
  rw [← hαf] at hαR
  rw [← hβf] at hβR
  have hαr : ∀ m ≤ n, ∀ t ∈ Icc B.tIn B.τ, ν * |iteratedDerivWithin m α (Icc B.tIn B.τ) t| ≤
      B.sigma κ * bbar * L ^ m ∧
      |iteratedDerivWithin m βc (Icc B.tIn B.τ) t| ≤ ν * (B.sigma κ * bbar * L ^ m) := by
    intro m hm t ht
    have hmj : m ≤ j := hm.trans hnj
    have h1 := hαR.2 m hmj t ht
    have h2 := hβR.2 m hmj t ht
    rw [Real.norm_eq_abs] at h1 h2
    have hbL : 0 ≤ bbar * L ^ m := mul_nonneg hbbar (pow_nonneg hL0 m)
    constructor
    · have h3 : |iteratedDerivWithin m α (Icc B.tIn B.τ) t| ≤ B.sigma κ / ν * (bbar * L ^ m) := by
        refine h1.trans ?_
        rw [abs_of_nonneg (div_nonneg hσ0 hν.le)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hbL hLm0n) (div_nonneg hσ0 hν.le)
      calc ν * |iteratedDerivWithin m α (Icc B.tIn B.τ) t| ≤ ν * (B.sigma κ / ν * (bbar * L ^ m)) :=
            mul_le_mul_of_nonneg_left h3 hν.le
        _ = B.sigma κ * bbar * L ^ m := by field_simp
    · refine h2.trans ?_
      rw [abs_of_nonneg (mul_nonneg hν.le hσ0)]
      calc ν * B.sigma κ * (‖Lm1‖ * (bbar * L ^ m)) ≤ ν * B.sigma κ * (bbar * L ^ m) :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hbL hLm1n) (mul_nonneg hν.le hσ0)
        _ = ν * (B.sigma κ * bbar * L ^ m) := by ring
  have hmain := timeRows_pieces_aux_transport hab hρ1 ν hν E0 E1 hθ hω α βc (fun t ↦ B.D t) hE0s
      hE1s hcθ.1 hcω.1
    hαR.1 hβR.1 hBT.smoothD hsupp
    (fun t ht x ↦ hasDerivWithinAt_integral_envTh_envOm R p.N h43 l hl hθ hω hcθ.1 hcω.1 t ht x)
    n X SH (fun m ↦ B.sigma κ * bbar * L ^ m) (fun m ↦ L ^ (m + 1)) hX hSH
    (fun m ↦ mul_nonneg (mul_nonneg hσ0 hbbar) (pow_nonneg hL0 m))
      (fun m ↦ pow_nonneg hL0 _) ?_ ?_ hαr
    (fun m hm t ht ↦ hBT.dtD m (hm.trans hnj) t ht) hcl
    n' (by omega) k t ht
  rotate_left
  · intro k t ht
    have h := h0 k t ht l q
    rw [hE0eq, hE1eq] at h
    have eX : Qe 0 k * Real.log p.N ^ Qe 0 k * envScale p R (i + 1) t * lamPow p k = X 0 k t := by
      cas
    rw [eX] at h
    exact h
  · intro m hm k t ht
    have h := hsrc m hm k t ht l q
    have eS : Qs m k * Real.log p.N ^ Qs m k * (L + bbar * B.sigma κ) ^ m * envScale p R i t *
        lamPow p (k + m) *
        p.N ^ (-(3 * p.β)) = SH m k t := by cas
    rw [eS] at h
    exact ⟨hcθ.2 m k t _ (hSH m k t) h.1, hcω.2 m k t _ (mul_nonneg hν.le (hSH m k t)) h.2⟩
  rw [hE0eq, hE1eq]
  have eX : (fun _ : ℕ ↦ Qe n' k) (n' + k) * Real.log p.N ^ (fun _ : ℕ ↦ Qe n' k) (n' + k) *
      (L + bbar * B.sigma κ) ^ n' *
      envScale p R (i + 1) t * lamPow p (k + n') = X n' k t := by cas
  rw [eX]
  exact hmain

/-- `EnvTimeBoundAt` and `SrcTimeBoundAt` with a constant `C` imply them with a family `Cp` once
`|C| ≤ Cp (n + k)`. -/
private theorem timeRows_pieces_aux_monoT {κ : ℝ} {B : Background} (Pr : Profiles) (p : LayerParams)
    (R : RecipeKin κ p.M B) (Nprev : ℝ) {C : ℝ} {Cp : ℕ → ℝ} {L : ℝ} (i n k : ℕ) (t : ℝ)
    (hL : 1 ≤ Real.log p.N)
    (hN : 0 < p.N) (hν : 0 ≤ B.nu κ p.N) (henv : 0 ≤ envScale p R i t) (hL0 : 0 ≤ L)
    (hC : |C| ≤ Cp (n + k)) :
    (EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C) L i n k t → EnvTimeBoundAt Pr p R Nprev Cp L i n k t) ∧
    (SrcTimeBoundAt Pr p R Nprev (fun _ ↦ C) L i n k t →
      SrcTimeBoundAt Pr p R Nprev Cp L i n k t) := by
  have hlam : 0 ≤ lamPow p (k + n) := by unfold lamPow; exact Real.rpow_nonneg hN.le _
  have hLpos : 0 < Real.log p.N := by linarith
  have hkey : C * Real.log p.N ^ C ≤ Cp (n + k) * Real.log p.N ^ Cp (n + k) := by
    have h1 : Real.log p.N ^ C ≤ Real.log p.N ^ Cp (n + k) :=
      Real.rpow_le_rpow_of_exponent_le hL ((le_abs_self C).trans hC)
    have h0 : 0 ≤ Real.log p.N ^ C := Real.rpow_nonneg hLpos.le _
    calc C * Real.log p.N ^ C ≤
          |C| * Real.log p.N ^ C := mul_le_mul_of_nonneg_right (le_abs_self C) h0
      _ ≤ Cp (n + k) * Real.log p.N ^ Cp (n + k) := mul_le_mul hC h1 h0 ((abs_nonneg C).trans hC)
  have hmul : C * Real.log p.N ^ C * L ^ n * envScale p R i t * lamPow p (k + n) ≤
      Cp (n + k) * Real.log p.N ^ Cp (n + k) * L ^ n * envScale p R i t * lamPow p (k + n) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hkey (pow_nonneg hL0 n)) henv) hlam
    simpa [mul_assoc] using this
  have hmul' : C * Real.log p.N ^ C * L ^ n * envScale p R i t * lamPow p (k + n) *
      p.N ^ (-(3 * p.β)) ≤
      Cp (n + k) * Real.log p.N ^ Cp (n + k) * L ^ n * envScale p R i t * lamPow p (k + n) * p.N ^
        (-(3 * p.β)) :=
    mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hN.le _)
  have hνl : ∀ l : ℕ, 0 ≤ B.nu κ p.N * l := fun l ↦ mul_nonneg hν (Nat.cast_nonneg l)
  constructor
  · intro h l q
    obtain ⟨h1, h2⟩ := h l q
    exact ⟨h1.trans (ENNReal.ofReal_le_ofReal hmul),
      h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmul (hνl l)))⟩
  · intro h l q
    obtain ⟨h1, h2⟩ := h l q
    exact ⟨h1.trans (ENNReal.ofReal_le_ofReal hmul'),
      h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmul' (hνl l)))⟩

/-- The induction on pieces. Above a threshold, for every `i` there are constants `T n k ≥ 0` such
that, for background time data of order `j` with rate `L ≥ Nprev`, every piece `1 ≤ i' ≤ min i M`
satisfies `EnvTimeBoundAt` for `n ≤ j + 1` and its error `SrcTimeBoundAt` for `n ≤ j`, with
constants `T n k` and rate `L + bbar σ`. -/
private theorem timeRows_pieces_aux_passes (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (i : ℕ), ∃ T : ℕ → ℕ → ℝ, (∀ n k, 0 ≤ T n k) ∧ ∀ (p : LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (i' : ℕ), 1 ≤ i' → i' ≤ i → i' ≤ p.M → ∀ (n k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
        (n ≤ j + 1 → EnvTimeBoundAt Pr p R Nprev (fun _ ↦ T n k) (L + bbar * B.sigma κ) i' n k t) ∧
        (n ≤ j → SrcTimeBoundAt Pr p R Nprev (fun _ ↦ T n k) (L + bbar * B.sigma κ) i' n k t) := by
  obtain ⟨c2, -, Cp2, hCp2, N2, hT2⟩ := timeRows_solOp Pr β Cg
  obtain ⟨Cb, -, -, Ng, hTg⟩ := timeRows_ampGen β Cg
  obtain ⟨N47, h47⟩ := exists_envBoundAt Pr β Cg
  obtain ⟨Ns, hNs⟩ := timeRows_pieces_src Pr β Cg
  obtain ⟨Ne, hNe⟩ := timeRows_pieces_aux_envStep Pr β Cg
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2) with hM₀
  refine ⟨max (max N2 Ng) (max N47 (max Ns Ne)), fun i ↦ ?_⟩
  induction i with
  | zero =>
    exact ⟨fun _ _ ↦ 0, fun _ _ ↦
        le_rfl, fun p _ _ κ B R K Nprev _ _ _ j L _ _ bbar _ _ i' hi' hi0 ↦
      absurd hi0 (by omega)⟩
  | succ i ih =>
    obtain ⟨T, hT0, hT⟩ := ih
    have h47' : ∀ m : ℕ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → N47 ≤ p.N →
        ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
        GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
        ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt Pr p R Nprev C (i + 1) m t :=
          fun m ↦ h47 m (i + 1) (by omega)
    choose C47 hC47 using h47'
    obtain ⟨Rt, hRt0, hRtS⟩ : ∃ Rt : ℕ → ℕ → ℝ, (∀ k, Rt 0 k = |C47 k|) ∧
        ∀ n k, Rt (n + 1) k = T n k + 2 ^ n * 2 ^ k * (Rt n k + 2 * Rt n (k + 1)) + Rt n k :=
      ⟨fun n ↦ Nat.rec (motive := fun _ ↦ ℕ → ℝ) (fun k ↦ |C47 k|)
        (fun n Rn ↦ fun k ↦ T n k + 2 ^ n * 2 ^ k * (Rn k + 2 * Rn (k + 1)) + Rn k) n,
        fun _ ↦ rfl, fun _ _ ↦ rfl⟩
    have hRt : ∀ n k, 0 ≤ Rt n k := by
      intro n
      induction n with
      | zero => intro k; rw [hRt0]; exact abs_nonneg _
      | succ n ihn =>
        intro k; rw [hRtS]
        have := hT0 n k; have := ihn k; have := ihn (k + 1)
        positivity
    set Et : ℕ → ℕ → ℝ := fun n k ↦ Cp2 (n + k) + Rt n k
    have hEt0 : ∀ n k, 0 ≤ Et n k := fun n k ↦ add_nonneg (hCp2 _) (hRt n k)
    set D : ℕ → ℕ → ℝ := fun n k ↦
      ∑ n' ∈ Finset.range (n + 1), ∑ k' ∈ Finset.range (k + 2 * M₀ + 3 + 1), (T n' k' + Et n' k')
    have hDdom : ∀ n k, ∀ n' ≤ n, ∀ k' ≤ k + 2 * M₀ + 3, T n' k' ≤ D n k ∧ Et n' k' ≤ D n k := by
      intro n k n' hn' k' hk'
      have hle : T n' k' + Et n' k' ≤ D n k := by
        have h1 : T n' k' + Et n' k' ≤ ∑ k'' ∈ Finset.range (k + 2 * M₀ + 3 + 1),
            (T n' k'' + Et n' k'') :=
          Finset.single_le_sum (f := fun k'' ↦ T n' k'' + Et n' k'') (fun k'' _ ↦
            add_nonneg (hT0 _ _) (hEt0 _ _))
            (Finset.mem_range.2 (by omega))
        refine h1.trans ?_
        exact Finset.single_le_sum (f := fun n'' ↦ ∑ k'' ∈ Finset.range (k + 2 * M₀ + 3 + 1),
            (T n'' k'' + Et n'' k''))
          (fun n'' _ ↦ Finset.sum_nonneg fun k'' _ ↦ add_nonneg (hT0 _ _) (hEt0 _ _))
            (Finset.mem_range.2 (by omega))
      exact ⟨le_trans (le_add_of_nonneg_right (hEt0 _ _)) hle,
          le_trans (le_add_of_nonneg_left (hT0 _ _)) hle⟩
    have hsrc' : ∀ n k : ℕ, ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (p : LayerParams), p.β = β → Ns ≤ p.N →
        ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
        GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
        ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → n ≤ j →
        ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
          ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ)
            s‖ ≤ bbar * L ^ a) →
        i + 1 ≤ p.M →
        (∀ (i' : ℕ), 1 ≤ i' → i' ≤ i + 1 → ∀ n' ≤ n, ∀ k' ≤ k + 2 * p.M + 3, ∀ t ∈ Icc B.tIn B.τ,
          EnvTimeBoundAt Pr p R Nprev (fun _ ↦ D n k) (L + bbar * B.sigma κ) i' n' k' t) →
        ∀ t ∈ Icc B.tIn B.τ, SrcTimeBoundAt Pr p R Nprev (fun _ ↦ Cs) (L + bbar * B.sigma κ)
          (i + 1) n k t :=
      fun n k ↦ hNs (i + 1) n k (by omega) (D n k)
    choose Cs hCs0 hCs using hsrc'
    refine ⟨fun n k ↦ T n k + Et n k + Cs n k, fun n k ↦ by
      have := hT0 n k; have := hEt0 n k; have := hCs0 n k; positivity, ?_⟩
    intro p hpβ hpN κ B R K Nprev hG hS hA j L hBT hNL bbar hbbar hrows i' hi' hi'le hi'M n k t ht
    have hN2 : N2 ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpN
    have hNg : Ng ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpN
    have hN47 : N47 ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpN
    have hNs' : Ns ≤ p.N :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hpN
    have hNe' : Ne ≤ p.N :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hpN
    have hMeq : p.M = M₀ := by rw [hM₀]; unfold LayerParams.M; rw [hpβ]
    obtain ⟨hNpos, hlg, hν, -⟩ := env_basic_pos p R hG hA 1 t ht
    have henv : ∀ (i₀ : ℕ), ∀ s ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i₀ s :=
      fun i₀ s hs ↦ (env_basic_pos p R hG hA i₀ s hs).2.2.2
    have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
    have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
    have hL'0 : 0 ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ0; linarith
    have mono : ∀ (i₀ n₀ k₀ : ℕ) (s : ℝ), s ∈ Icc B.tIn B.τ → ∀ {C C' : ℝ}, 0 ≤ C → C ≤ C' →
        (EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C) (L + bbar * B.sigma κ) i₀ n₀ k₀ s →
          EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C') (L + bbar * B.sigma κ) i₀ n₀ k₀ s) ∧
        (SrcTimeBoundAt Pr p R Nprev (fun _ ↦ C) (L + bbar * B.sigma κ) i₀ n₀ k₀ s →
          SrcTimeBoundAt Pr p R Nprev (fun _ ↦ C') (L + bbar * B.sigma κ) i₀ n₀ k₀ s) :=
      fun i₀ n₀ k₀ s hs C C' hC hCC' ↦
        timeRows_pieces_aux_monoT Pr p R Nprev (Cp := fun _ ↦ C') i₀ n₀ k₀ s hlg hNpos hν
          (henv i₀ s hs) hL'0
          (by rw [abs_of_nonneg hC]; exact hCC')
    by_cases hi'i : i' ≤ i
    · have h := hT p hpβ hpN R K Nprev hG hS hA j L hBT hNL bbar hbbar hrows i' hi' hi'i
          (by omega) n k t ht
      have hle : T n k ≤ T n k + Et n k + Cs n k := by have := hEt0 n k; have := hCs0 n k; linarith
      exact ⟨fun hn ↦ (mono i' n k t ht (hT0 n k) hle).1 (h.1 hn), fun hn ↦
          (mono i' n k t ht (hT0 n k) hle).2 (h.2 hn)⟩
    have hi'eq : i' = i + 1 := by omega
    subst hi'eq
    have henv : ∀ n₁ ≤ j + 1, ∀ (k₁ : ℕ), ∀ s ∈ Icc B.tIn B.τ,
        EnvTimeBoundAt Pr p R Nprev (fun _ ↦ Et n₁ k₁) (L + bbar * B.sigma κ) (i + 1) n₁ k₁ s := by
      intro n₁ hn₁ k₁ s hs
      have hle : Cp2 (n₁ + k₁) ≤ Et n₁ k₁ := le_add_of_nonneg_right (hRt n₁ k₁)
      have hle' : Rt n₁ k₁ ≤ Et n₁ k₁ := le_add_of_nonneg_left (hCp2 _)
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · subst hi0
        simp only [Nat.zero_add]
        refine (mono 1 n₁ k₁ s hs (hCp2 _) hle).1 ?_
        have hmain := (hT2 p hpβ hN2 R K Nprev hG hS hA j L hBT hNL bbar p.gammaStar hrows
          (fun s hs t ht ↦ hS.deform s hs t ht)).2
        have hp1 : piece Pr p R Nprev 1 = mainPiece Pr p R Nprev := (piece_succ Pr p R Nprev).2.1
        obtain ⟨⟨-, hθ⟩, ⟨-, hω⟩⟩ := hmain
        intro l q
        have h1 := hθ n₁ hn₁ k₁ s hs l q
        have h2 := hω n₁ hn₁ k₁ s hs l q
        rw [← hp1] at h1 h2
        refine ⟨h1, ?_⟩
        rcases Nat.eq_zero_or_pos l with rfl | hl
        · obtain ⟨-, -, -, -, -, hom0, -, -⟩ := piece_bands Pr p R Nprev 1 le_rfl
          have e1 :
              (fun x ↦ iteratedDerivWithin n₁ (fun s ↦
                (piece Pr p R Nprev 1).om.g 0 q s x) (Icc B.tIn B.τ) s) =
              fun _ ↦ iteratedDerivWithin n₁ (fun _ : ℝ ↦ (0 : ℝ)) (Icc B.tIn B.τ) s := by
            funext x; congr 1; funext s'; rw [hom0 q s']
          rw [e1]
          exact timeRows_neg_Ppos_aux_zero _ _ _ _ _
        · refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
          have hX0 : 0 ≤ Cp2 (n₁ + k₁) * Real.log p.N ^ Cp2 (n₁ + k₁) *
              (L + bbar * B.sigma κ) ^ n₁ *
              envScale p R 1 s * lamPow p (k₁ + n₁) := by
            have := hCp2 (n₁ + k₁); have := henv 1 s hs
            have : 0 ≤ lamPow p (k₁ + n₁) := by unfold lamPow; positivity
            positivity
          have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
          have hνX := mul_nonneg hν hX0
          nlinarith
      · have hAgen := (hTg p hpβ hNg R K Nprev hG hS hA j L hBT).1
        have h0 : ∀ (k₀ : ℕ), ∀ s ∈ Icc B.tIn B.τ,
            EnvBoundAt Pr p R Nprev (Rt 0 k₀) (i + 1) k₀ s := by
          intro k₀ s hs
          rw [hRt0]
          exact envBoundAt_mono Pr p R Nprev (i + 1) k₀ s hlg hNpos hν (henv _ s hs) le_rfl
            (hC47 k₀ p hpβ hN47 R K Nprev hG hS hA s hs)
        have hsrcT : ∀ m ≤ n₁ - 1, ∀ (k₀ : ℕ), ∀ s ∈ Icc B.tIn B.τ,
            SrcTimeBoundAt Pr p R Nprev (fun _ ↦ T m k₀) (L + bbar * B.sigma κ) i m k₀ s :=
          fun m hm k₀ s hs ↦
            (hT p hpβ hpN R K Nprev hG hS hA j L hBT hNL bbar hbbar hrows i hipos le_rfl (by omega)
            m k₀ s hs).2 (by omega)
        have hstep := hNe p hpβ hNe' R K Nprev hG hS hA j L hBT bbar hbbar hrows hAgen i (n₁ - 1)
            hipos (by omega) Rt T
          hRt hT0 (fun n k ↦ (hRtS n k).ge) h0 hsrcT n₁ (by omega) k₁ s hs
        exact (mono (i + 1) n₁ k₁ s hs (hRt _ _) hle').1 hstep
    have hsrc : n ≤ j → SrcTimeBoundAt Pr p R Nprev (fun _ ↦ Cs n k) (L + bbar * B.sigma κ)
        (i + 1) n k t := by
      intro hn
      refine hCs n k p hpβ hNs' R K Nprev hG hS hA j L hBT hNL hn bbar hbbar hrows hi'M ?_ t ht
      intro i'' hi''1 hi''le n' hn' k' hk' s hs
      have hk'' : k' ≤ k + 2 * M₀ + 3 := by rw [← hMeq]; exact hk'
      by_cases hii : i'' ≤ i
      · have h := (hT p hpβ hpN R K Nprev hG hS hA j L hBT hNL bbar hbbar hrows i'' hi''1 hii
            (by omega) n' k' s hs).1
          (by omega)
        exact (mono i'' n' k' s hs (hT0 n' k') (hDdom n k n' hn' k' hk'').1).1 h
      · have hii' : i'' = i + 1 := by omega
        subst hii'
        exact (mono (i + 1) n' k' s hs (hEt0 n' k') (hDdom n k n' hn' k' hk'').2).1
            (henv n' (by omega) k' s hs)
    have hle1 : Et n k ≤ T n k + Et n k + Cs n k := by have := hT0 n k; have := hCs0 n k; linarith
    have hle2 : Cs n k ≤ T n k + Et n k + Cs n k := by have := hT0 n k; have := hEt0 n k; linarith
    exact ⟨fun hn ↦ (mono (i + 1) n k t ht (hEt0 n k) hle1).1 (henv n hn k t ht),
      fun hn ↦ (mono (i + 1) n k t ht (hCs0 n k) hle2).2 (hsrc hn)⟩

/-- Time rows of the pieces of a layer. For each `β` and `Cg` there are constants `Cp n ≥ 0` and a
threshold such that, for every layer with this `β` and `N` above the threshold, background time data
of order `j` with rate `L ≥ Nprev` and amplitude generator rows `bbar L^a`, every piece `1 ≤ i ≤ M`
satisfies `EnvTimeBoundAt` up to `j + 1` time derivatives and its error `SrcTimeBoundAt` up to `j`,
with rate `L + bbar σ`. This is the time version of Lemma 4.7: each time derivative of a piece costs
`(L + bbar σ) N^(2β)` on top of its envelope bound. -/
theorem timeRows_pieces (Pr : Profiles) (β Cg : ℝ) :
    ∃ Cp : ℕ → ℝ, (∀ n, 0 ≤ Cp n) ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (i : ℕ), 1 ≤ i → i ≤ p.M → ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
        (∀ j' ≤ j + 1, EnvTimeBoundAt Pr p R Nprev Cp (L + bbar * B.sigma κ) i j' k t) ∧
        (∀ j' ≤ j, SrcTimeBoundAt Pr p R Nprev Cp (L + bbar * B.sigma κ) i j' k t) := by
  obtain ⟨Nthr, hP⟩ := timeRows_pieces_aux_passes Pr β Cg
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2) with hM₀
  obtain ⟨T, hT0, hT⟩ := hP M₀
  refine ⟨fun s ↦ ∑ n ∈ Finset.range (s + 1), ∑ k ∈ Finset.range (s + 1), T n k,
    fun s ↦ Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun k _ ↦ hT0 n k, Nthr, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hA j L hBT hNL bbar hbbar hrows i hi hiM k t ht
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold LayerParams.M; rw [hpβ]
  obtain ⟨hNpos, hlg, hν, -⟩ := env_basic_pos p R hG hA 1 t ht
  have henv : 0 ≤ envScale p R i t := (env_basic_pos p R hG hA i t ht).2.2.2
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hL'0 : 0 ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ0; linarith
  have hdom : ∀ n k : ℕ, |T n k| ≤ ∑ n' ∈ Finset.range (n + k + 1),
      ∑ k' ∈ Finset.range (n + k + 1), T n' k' := by
    intro n k
    rw [abs_of_nonneg (hT0 n k)]
    have h1 : T n k ≤ ∑ k' ∈ Finset.range (n + k + 1), T n k' :=
      Finset.single_le_sum (f := fun k' ↦ T n k') (fun k' _ ↦ hT0 _ _)
        (Finset.mem_range.2 (by omega))
    refine h1.trans ?_
    exact Finset.single_le_sum (f := fun n' ↦ ∑ k' ∈ Finset.range (n + k + 1), T n' k')
      (fun n' _ ↦ Finset.sum_nonneg fun k' _ ↦ hT0 _ _) (Finset.mem_range.2 (by omega))
  have key := fun (n : ℕ) ↦
      hT p hpβ hpN R K Nprev hG hS hA j L hBT hNL bbar hbbar hrows i hi (hMeq ▸ hiM) hiM n k t ht
  have mono := fun (n : ℕ) ↦ timeRows_pieces_aux_monoT Pr p R Nprev
    (Cp := fun s ↦ ∑ n ∈ Finset.range (s + 1), ∑ k ∈ Finset.range (s + 1), T n k) i n k t hlg hNpos
      hν henv hL'0 (hdom n k)
  exact ⟨fun j' hj' ↦ (mono j').1 ((key j').1 hj'), fun j' hj' ↦ (mono j').2 ((key j').2 hj')⟩

end Layer
end BoussinesqBlowup
