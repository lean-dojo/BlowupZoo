/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd

public import BoussinesqBlowup.Original.Layer.TimeRates.T3.VelocityRows.LocalVelocity

/-!
# Time rows of the quadratic term

Bounds the time derivatives of the quadratic term of two presentations, the dot product of the
model velocity `uMpres` of `P` with the gradient `presGrad` of `Q` (`timeRows_quad_pres`). The
proof bounds one pair product of harmonics (`timeRows_quad_pres_aux_pair`) and the slot sum
(`timeRows_slotSum_of_products`). Also writes out the coefficients of the frozen velocity
`uFrPres` (`timeRows_uFrPres_aux_env`). The rows of the local and model velocities are in
`BoussinesqBlowup.Layer.TimeRates.T3.VelocityRows.LocalVelocity`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- For nonnegative rows and rate, `phaseConv G R i t` is nonnegative and
`phaseConv G R i t R ^ (n - i) ≤ phaseConv G R n t` for `i ≤ n`. -/
private theorem timeRows_quad_pres_aux_pcGeo (G : ℕ → ℝ → ℝ) (R : ℝ) (n : ℕ) (t : ℝ)
    (hG : ∀ i, 0 ≤ G i t) (hR : 0 ≤ R) :
    ∀ i ≤ n, 0 ≤ phaseConv G R i t ∧ phaseConv G R i t * R ^ (n - i) ≤ phaseConv G R n t := by
  intro i hi
  refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hG j) (pow_nonneg hR _), ?_⟩
  unfold phaseConv
  rw [Finset.sum_mul]
  have hsub : Finset.range (i + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
  calc ∑ j ∈ Finset.range (i + 1), G j t * R ^ (i - j) * R ^ (n - i)
      = ∑ j ∈ Finset.range (i + 1), G j t * R ^ (n - j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [mul_assoc, ← pow_add, show i - j + (n - i) = n - j by omega]
    _ ≤ ∑ j ∈ Finset.range (n + 1), G j t * R ^ (n - j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ mul_nonneg (hG j) (pow_nonneg hR _))

/-- For nonnegative rows, `phaseConv2 G1 G2 R n t` is nonnegative and bounds each product
`phaseConv G1 R i t G2 (n - i) t` up to the factor `n + 1`. -/
theorem timeRows_quad_pres_aux_pcTwo (G1 G2 : ℕ → ℝ → ℝ) (R : ℝ) (n : ℕ) (t : ℝ)
    (hG1 : ∀ i, 0 ≤ G1 i t) (hG2 : ∀ i, 0 ≤ G2 i t) (hR : 0 ≤ R) :
    0 ≤ phaseConv2 G1 G2 R n t ∧
    ∀ i ≤ n, phaseConv G1 R i t * G2 (n - i) t ≤ ((n : ℝ) + 1) * phaseConv2 G1 G2 R n t := by
  have hnn : ∀ a i', 0 ≤ G1 a t * G2 i' t * R ^ (n - a - i') :=
    fun a i' ↦ mul_nonneg (mul_nonneg (hG1 a) (hG2 i')) (pow_nonneg hR _)
  have hP2 : 0 ≤ phaseConv2 G1 G2 R n t := Finset.sum_nonneg fun a _ ↦
      Finset.sum_nonneg fun i' _ ↦ hnn a i'
  refine ⟨hP2, fun i hi ↦ ?_⟩
  unfold phaseConv
  rw [Finset.sum_mul]
  have hterm : ∀ a ∈ Finset.range (i + 1), G1 a t * R ^ (i - a) * G2 (n - i) t ≤
      phaseConv2 G1 G2 R n t := by
    intro a ha
    have ha' : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have h1 : G1 a t * G2 (n - i) t * R ^ (n - a - (n - i)) ≤
        ∑ i' ∈ Finset.range (n + 1 - a), G1 a t * G2 i' t * R ^ (n - a - i') :=
      Finset.single_le_sum (f := fun i' ↦ G1 a t * G2 i' t * R ^ (n - a - i'))
        (fun i' _ ↦ hnn a i') (Finset.mem_range.2 (by omega))
    have h2 : ∑ i' ∈ Finset.range (n + 1 - a), G1 a t * G2 i' t * R ^ (n - a - i') ≤
        phaseConv2 G1 G2 R n t := by
      unfold phaseConv2
      exact Finset.single_le_sum (f := fun a' ↦ ∑ i' ∈ Finset.range (n + 1 - a'),
          G1 a' t * G2 i' t * R ^ (n - a' - i'))
        (fun a' _ ↦ Finset.sum_nonneg fun i' _ ↦ hnn a' i') (Finset.mem_range.2 (by omega))
    have h3 : n - a - (n - i) = i - a := by omega
    rw [h3] at h1
    calc G1 a t * R ^ (i - a) * G2 (n - i) t = G1 a t * G2 (n - i) t * R ^ (i - a) := by ring
      _ ≤ _ := h1.trans h2
  calc ∑ a ∈ Finset.range (i + 1), G1 a t * R ^ (i - a) * G2 (n - i) t
      ≤ ∑ _ ∈ Finset.range (i + 1), phaseConv2 G1 G2 R n t := Finset.sum_le_sum hterm
    _ = ((i : ℝ) + 1) * phaseConv2 G1 G2 R n t := by norm_num
    _ ≤ ((n : ℝ) + 1) * phaseConv2 G1 G2 R n t := by
        apply mul_le_mul_of_nonneg_right _ hP2
        have : (i : ℝ) ≤ n := by exact_mod_cast hi
        linarith

/-- Scaling the rows scales `phaseConv`: `phaseConv (G c) R n t = phaseConv G R n t · c`. -/
theorem timeRows_quad_pres_aux_pcScale (G : ℕ → ℝ → ℝ) (c R : ℝ) (n : ℕ) (t : ℝ) :
    phaseConv (fun i t ↦ G i t * c) R n t = phaseConv G R n t * c := by
  unfold phaseConv
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A `C^j` bound `r` on the `n`-th time derivative of a vector field bounds every space derivative
of order at most `j` of each component of it by `r` at every point. -/
theorem timeRows_quad_pres_aux_vrow {a b : ℝ} (hab : a < b) (F : ℝ → R2 → R2)
    (hF : ∀ k : Fin 2, EnvSmooth (Icc a b) (fun s x ↦ F s x k)) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc a b) (j : ℕ)
    {r : ℝ} (hr : 0 ≤ r)
    (h : cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ F s x) (Icc a b) t) ≤ ENNReal.ofReal r) :
    ∀ (k : Fin 2) (v : List (Fin 2)), v.length ≤ j → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin n (fun s ↦ F s x k) (Icc a b) t) y| ≤ r := by
  intro k v hv y
  have hsl : ∀ x : R2, ContDiffOn ℝ ∞ (fun s ↦ F s x) (Icc a b) := fun x ↦
    contDiffOn_euclidean.2 fun k' ↦ timeRows_mul_fun_aux_tslice hab (fun s x ↦ F s x k') (hF k') x
  have hcomp : (fun x ↦ iteratedDerivWithin n (fun s ↦ F s x k) (Icc a b) t) =
      fun x ↦ (iteratedDerivWithin n (fun s ↦ F s x) (Icc a b) t) k := by
    funext x; exact (timeRows_quad_pres_aux_proj hab (fun s ↦ F s x) (hsl x) n t ht k).symm
  rw [hcomp]
  apply Analysis.abs_iterPartial_le_of_cnorm_le hr _ v hv y
  refine le_trans ?_ h
  unfold cnormV
  fin_cases k
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The velocity factor of the quadratic term. Given the bounds of `timeRows_structure` with
constants `Cs, es`, and envelopes `g`, `g'` of harmonic `l` with time rows `l G1`, the velocity
`vS(g) + ε vC(g')` with `|ε| ≤ 1` splits componentwise into its parts along and across the rotated
phase gradient, both families are jointly smooth, and its dot product with `∇X` only sees the parts
`vPerpS`, `vPerpC`. The components have time rows
`4 Cs (γ + CX + Ξ₀) ^ es phaseConv G1 (μ Θ) n t / N λ ^ |v|` and the parts across carry the extra
factor `λ / (N l)`, for space orders `|v| ≤ m`. -/
private theorem timeRows_quad_pres_aux_W {jm imax : ℕ} {Cs : ℝ} {es : ℕ} (hCs : 0 ≤ Cs)
    (hst : ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam →
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ j K : ℕ, j + 2 * K + 2 ≤ imax →
        cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ vParS N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀) ^ es * (phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) ∧
        cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ vParC N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀) ^ es * (phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) ∧
        cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ vPerpS N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀) ^ es *
            (phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)) ∧
        cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ vPerpC N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀) ^ es *
            (phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)))
    {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ) (Mt : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ)
    (hX : ∀ t ∈ Icc a b, PhaseHyp (X t) Mt γ CX ℓ')
    (hXr : PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ)
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g g' : ℝ → R2 → ℝ) (G1 : ℕ → ℝ → ℝ) (lam : ℝ)
    (hG1 : ∀ i t, 0 ≤ G1 i t) (hμ : μ ≤ lam)
    (hg : EnvTimeRows (Icc a b) g ℓ' (fun i t ↦ G1 i t * l) lam (N * l) jm imax)
    (hg' : EnvTimeRows (Icc a b) g' ℓ' (fun i t ↦ G1 i t * l) lam (N * l) jm imax)
    (ε : ℝ) (hε : |ε| ≤ 1) (m : ℕ) (hm : m + 2 * Mt + 2 ≤ imax) :
    (∀ k, EnvSmooth (Icc a b) (fun s x ↦
      1 * (1 * vParS N l (X s) (g s) Mt x k + 1 * vPerpS N l (X s) (g s) Mt x k) +
      ε * (1 * vParC N l (X s) (g' s) Mt x k + 1 * vPerpC N l (X s) (g' s) Mt x k))) ∧
    (∀ k, EnvSmooth (Icc a b) (fun s x ↦
      1 * vPerpS N l (X s) (g s) Mt x k + ε * vPerpC N l (X s) (g' s) Mt x k)) ∧
    (∀ s ∈ Icc a b, ∀ (x : R2) (k : Fin 2),
      vS N l (X s) (g s) Mt x k + ε * vC N l (X s) (g' s) Mt x k =
        1 * (1 * vParS N l (X s) (g s) Mt x k + 1 * vPerpS N l (X s) (g s) Mt x k) +
          ε * (1 * vParC N l (X s) (g' s) Mt x k + 1 * vPerpC N l (X s) (g' s) Mt x k)) ∧
    (∀ s ∈ Icc a b, ∀ x : R2,
      (1 * (1 * vParS N l (X s) (g s) Mt x 0 + 1 * vPerpS N l (X s) (g s) Mt x 0) +
          ε * (1 * vParC N l (X s) (g' s) Mt x 0 + 1 * vPerpC N l (X s) (g' s) Mt x 0)) *
            pd 0 (X s) x +
        (1 * (1 * vParS N l (X s) (g s) Mt x 1 + 1 * vPerpS N l (X s) (g s) Mt x 1) +
          ε * (1 * vParC N l (X s) (g' s) Mt x 1 + 1 * vPerpC N l (X s) (g' s) Mt x 1)) *
            pd 1 (X s) x =
      (1 * vPerpS N l (X s) (g s) Mt x 0 + ε * vPerpC N l (X s) (g' s) Mt x 0) * pd 0 (X s) x +
        (1 * vPerpS N l (X s) (g s) Mt x 1 + ε * vPerpC N l (X s) (g' s) Mt x 1) * pd 1 (X s) x) ∧
    (∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (k : Fin 2) (v : List (Fin 2)), v.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦
          1 * (1 * vParS N l (X s) (g s) Mt x k + 1 * vPerpS N l (X s) (g s) Mt x k) +
            ε * (1 * vParC N l (X s) (g' s) Mt x k + 1 * vPerpC N l (X s) (g' s) Mt x k))
              (Icc a b) t) y| ≤
        (4 * (Cs * (γ + CX + Ξ₀) ^ es) * (phaseConv G1 (μ * Θ) n t / N)) * lam ^ v.length) ∧
    (∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (k : Fin 2) (v : List (Fin 2)), v.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦
          1 * vPerpS N l (X s) (g s) Mt x k + ε * vPerpC N l (X s) (g' s) Mt x k) (Icc a b) t) y| ≤
        (2 * (Cs * (γ + CX + Ξ₀) ^ es) * (phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)))) * lam ^
          v.length) := by
  set PS : Fin 2 → ℝ → R2 → ℝ := fun k s x ↦ vParS N l (X s) (g s) Mt x k
  set QS : Fin 2 → ℝ → R2 → ℝ := fun k s x ↦ vPerpS N l (X s) (g s) Mt x k
  set PC : Fin 2 → ℝ → R2 → ℝ := fun k s x ↦ vParC N l (X s) (g' s) Mt x k
  set QC : Fin 2 → ℝ → R2 → ℝ := fun k s x ↦ vPerpC N l (X s) (g' s) Mt x k
  set W : Fin 2 → ℝ → R2 → ℝ :=
    fun k s x ↦ 1 * (1 * PS k s x + 1 * QS k s x) + ε * (1 * PC k s x + 1 * QC k s x)
  set Wp : Fin 2 → ℝ → R2 → ℝ := fun k s x ↦ 1 * QS k s x + ε * QC k s x
  have hXr' := hXr
  obtain ⟨hXs, hΞ₀, hμ1, hΘ1, -⟩ := hXr'
  have hN0 : 0 < N := by linarith
  obtain ⟨hgs, hlam1, hlamNl, -, -, -, -⟩ := timeRows_parA_aux_grows hab hg
  obtain ⟨hg's, -, -, -, -, -, -⟩ := timeRows_parA_aux_grows hab hg'
  have hlam0 : 0 ≤ lam := by linarith
  have hratio : lam / (N * l) ≤ 1 := (div_le_one (by positivity)).mpr hlamNl
  have hratio0 : 0 ≤ lam / (N * l) := by positivity
  have hsup : ∀ t ∈ Icc a b, tsupport (g t) ⊆ Metric.ball (0 : R2) ℓ' :=
    fun t ht ↦ (timeRows_parA_aux_gslice hg t ht).2
  have hsup' : ∀ t ∈ Icc a b, tsupport (g' t) ⊆ Metric.ball (0 : R2) ℓ' :=
    fun t ht ↦ (timeRows_parA_aux_gslice hg' t ht).2
  have hsm := (timeRows_structure_aux_smooth hab X Mt γ CX ℓ' hX hXs N hN l hl g hgs hsup Mt).2.2
  have hsm' :=
    (timeRows_structure_aux_smooth hab X Mt γ CX ℓ' hX hXs N hN l hl g' hg's hsup' Mt).2.2
  have hPSs : ∀ k, EnvSmooth (Icc a b) (PS k) := fun k ↦ (hsm k).1
  have hQSs : ∀ k, EnvSmooth (Icc a b) (QS k) := fun k ↦ (hsm k).2.2.1
  have hPCs : ∀ k, EnvSmooth (Icc a b) (PC k) := fun k ↦ (hsm' k).2.1
  have hQCs : ∀ k, EnvSmooth (Icc a b) (QC k) := fun k ↦ (hsm' k).2.2.2
  set Cγ : ℝ := Cs * (γ + CX + Ξ₀) ^ es with hCγ
  have hb0 : 0 ≤ γ + CX + Ξ₀ := by
    have := (hX a (left_mem_Icc.2 hab.le)).one_le_γ; have :=
      (hX a (left_mem_Icc.2 hab.le)).CX_pos; linarith
  have hCγ0 : 0 ≤ Cγ := by positivity
  have hpc0 : ∀ n t, 0 ≤ phaseConv G1 (μ * Θ) n t := fun n t ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hG1 i t) (pow_nonneg (by nlinarith) _)
  have hscale : ∀ n t, phaseConv (fun i t ↦ G1 i t * l) (μ * Θ) n t / (N * l) =
      phaseConv G1 (μ * Θ) n t / N := by
    intro n t; rw [timeRows_quad_pres_aux_pcScale]; field_simp
  have hrows : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (k : Fin 2) (v : List (Fin 2)), v.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ PS k s x) (Icc a b) t) y| ≤
          (Cγ * (phaseConv G1 (μ * Θ) n t / N)) * lam ^ v.length ∧
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ QS k s x) (Icc a b) t) y| ≤
          (Cγ * (phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)))) * lam ^ v.length ∧
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ PC k s x) (Icc a b) t) y| ≤
          (Cγ * (phaseConv G1 (μ * Θ) n t / N)) * lam ^ v.length ∧
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ QC k s x) (Icc a b) t) y| ≤
          (Cγ * (phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)))) * lam ^ v.length := by
    intro n hn t ht k v hv y
    obtain ⟨h1, -, h3, -⟩ := hst hab X Mt γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g _ lam hg hμ n hn t ht
        v.length Mt (by omega)
    obtain ⟨-, h2, -, h4⟩ := hst hab X Mt γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g' _ lam hg' hμ n hn t ht
        v.length Mt (by omega)
    rw [hscale] at h1 h2 h3 h4
    have hA0 : 0 ≤ Cγ * (phaseConv G1 (μ * Θ) n t / N * lam ^ v.length) := by
      have := hpc0 n t; positivity
    have hB0 : 0 ≤ Cγ * (phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)) * lam ^ v.length) := by
      nlinarith
    have r1 := timeRows_quad_pres_aux_vrow hab (fun s x ↦ vParS N l (X s) (g s) Mt x)
        (fun k ↦ hPSs k) n t ht
      v.length hA0 h1 k v le_rfl y
    have r2 := timeRows_quad_pres_aux_vrow hab (fun s x ↦ vParC N l (X s) (g' s) Mt x)
        (fun k ↦ hPCs k) n t ht
      v.length hA0 h2 k v le_rfl y
    have r3 := timeRows_quad_pres_aux_vrow hab (fun s x ↦ vPerpS N l (X s) (g s) Mt x)
        (fun k ↦ hQSs k) n t ht
      v.length hB0 h3 k v le_rfl y
    have r4 := timeRows_quad_pres_aux_vrow hab (fun s x ↦ vPerpC N l (X s) (g' s) Mt x)
        (fun k ↦ hQCs k) n t ht
      v.length hB0 h4 k v le_rfl y
    refine ⟨r1.trans (le_of_eq (by ring)), r3.trans (le_of_eq (by ring)),
        r2.trans (le_of_eq (by ring)),
      r4.trans (le_of_eq (by ring))⟩
  have hWfacts : ∀ k, EnvSmooth (Icc a b) (W k) ∧ ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (v : List (Fin 2)),
      v.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ W k s x) (Icc a b) t) y| ≤
        (4 * Cγ * (phaseConv G1 (μ * Θ) n t / N)) * lam ^ v.length := by
    intro k
    have hSs := fun n t (ht : t ∈ Icc a b) ↦
        (timeRows_quad_pres_aux_lin2 hab (S := univ) (PS k) (QS k) (hPSs k) (hQSs k)
      1 1 n m (Cγ * (phaseConv G1 (μ * Θ) n t / N))
        (Cγ * (phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)))) lam t ht)
    have hCc := fun n t (ht : t ∈ Icc a b) ↦
        (timeRows_quad_pres_aux_lin2 hab (S := univ) (PC k) (QC k) (hPCs k) (hQCs k)
      1 1 n m (Cγ * (phaseConv G1 (μ * Θ) n t / N))
        (Cγ * (phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)))) lam t ht)
    have hSs1 :=
      (hSs 0 a (left_mem_Icc.2 hab.le) (fun v hv y _ ↦
          ((hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).1))
      (fun v hv y _ ↦ ((hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).2.1))).1
    have hCc1 :=
      (hCc 0 a (left_mem_Icc.2 hab.le) (fun v hv y _ ↦
          ((hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).2.2.1))
      (fun v hv y _ ↦ ((hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).2.2.2))).1
    have hWk := fun n t (ht : t ∈ Icc a b) ↦
        timeRows_quad_pres_aux_lin2 hab (S := univ) _ _ hSs1 hCc1 1 ε n m
      (|1| * (Cγ * (phaseConv G1 (μ * Θ) n t / N)) +
        |1| * (Cγ * (phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)))))
      (|1| * (Cγ * (phaseConv G1 (μ * Θ) n t / N)) +
        |1| * (Cγ * (phaseConv G1 (μ * Θ) n t / N * (lam / (N * l))))) lam t ht
    refine ⟨(hWk 0 a (left_mem_Icc.2 hab.le) (fun v hv y hy ↦ ?_) (fun v hv y hy ↦ ?_)).1, ?_⟩
    · exact (hSs 0 a (left_mem_Icc.2 hab.le) (fun v hv y _ ↦
          ((hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).1))
        (fun v hv y _ ↦ ((hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).2.1))).2
          v hv y hy
    · exact (hCc 0 a (left_mem_Icc.2 hab.le) (fun v hv y _ ↦
          ((hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).2.2.1))
        (fun v hv y _ ↦ ((hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).2.2.2))).2
          v hv y hy
    intro n hn t ht v hv y
    have h := (hWk n t ht
      (fun v hv y hy ↦ (hSs n t ht (fun v hv y _ ↦ ((hrows n hn t ht k v hv y).1))
        (fun v hv y _ ↦ ((hrows n hn t ht k v hv y).2.1))).2 v hv y hy)
      (fun v hv y hy ↦ (hCc n t ht (fun v hv y _ ↦ ((hrows n hn t ht k v hv y).2.2.1))
        (fun v hv y _ ↦ ((hrows n hn t ht k v hv y).2.2.2))).2 v hv y hy)).2 v hv y (mem_univ _)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam0 _))
    rw [abs_one]
    have hP := hpc0 n t
    have hε0 := abs_nonneg ε
    have : Cγ * (phaseConv G1 (μ * Θ) n t / N * (lam / (N * l))) ≤
        Cγ * (phaseConv G1 (μ * Θ) n t / N) := by
      have :=
        mul_le_of_le_one_right (by positivity : 0 ≤ Cγ * (phaseConv G1 (μ * Θ) n t / N)) hratio
      linarith [this]
    nlinarith [mul_nonneg hCγ0 (div_nonneg hP hN0.le)]
  have hWpfacts : ∀ k, EnvSmooth (Icc a b) (Wp k) ∧ ∀ n ≤ jm, ∀ t ∈ Icc a b,
      ∀ (v : List (Fin 2)), v.length ≤ m →
      ∀ y : R2, |iteratedPartialDeriv v (fun x ↦
        iteratedDerivWithin n (fun s ↦ Wp k s x) (Icc a b) t) y| ≤
        (2 * Cγ * (phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)))) * lam ^ v.length := by
    intro k
    have hL := fun n t (ht : t ∈ Icc a b) ↦
        timeRows_quad_pres_aux_lin2 hab (S := univ) (QS k) (QC k) (hQSs k) (hQCs k)
      1 ε n m (Cγ * (phaseConv G1 (μ * Θ) n t / N * (lam / (N * l))))
      (Cγ * (phaseConv G1 (μ * Θ) n t / N * (lam / (N * l)))) lam t ht
    refine ⟨(hL 0 a (left_mem_Icc.2 hab.le) (fun v hv y _ ↦
        (hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).2.1)
      (fun v hv y _ ↦ (hrows 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) k v hv y).2.2.2)).1, ?_⟩
    intro n hn t ht v hv y
    have h := (hL n t ht (fun v hv y _ ↦ (hrows n hn t ht k v hv y).2.1)
      (fun v hv y _ ↦ (hrows n hn t ht k v hv y).2.2.2)).2 v hv y (mem_univ _)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam0 _))
    rw [abs_one]
    have hP := hpc0 n t
    nlinarith [mul_nonneg hCγ0 (mul_nonneg (div_nonneg hP hN0.le) hratio0)]
  refine ⟨fun k ↦ (hWfacts k).1, fun k ↦ (hWpfacts k).1, ?_, ?_, fun n hn t ht k v hv y ↦ ?_,
    fun n hn t ht k v hv y ↦ ?_⟩
  · intro s _ x k
    change (vParS N l (X s) (g s) Mt x + vPerpS N l (X s) (g s) Mt x) k +
        ε * (vParC N l (X s) (g' s) Mt x + vPerpC N l (X s) (g' s) Mt x) k = _
    rw [PiLp.add_apply, PiLp.add_apply]
    show _ = 1 * (1 * vParS N l (X s) (g s) Mt x k + 1 * vPerpS N l (X s) (g s) Mt x k) +
      ε * (1 * vParC N l (X s) (g' s) Mt x k + 1 * vPerpC N l (X s) (g' s) Mt x k)
    ring
  · intro s _ x
    have hc := perpGrad_dot_grad_eq_zero (X s) x
    have hPS : PS 0 s x * pd 0 (X s) x + PS 1 s x * pd 1 (X s) x = 0 := by
      change vParS N l (X s) (g s) Mt x 0 * pd 0 (X s) x + vParS N l (X s) (g s) Mt x 1 *
          pd 1 (X s) x = 0
      unfold vParS
      rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      linear_combination (-(N * l * (parAK N (phiL l (X s)) (g s) Mt x).re)) * hc
    have hPC : PC 0 s x * pd 0 (X s) x + PC 1 s x * pd 1 (X s) x = 0 := by
      change vParC N l (X s) (g' s) Mt x 0 * pd 0 (X s) x + vParC N l (X s) (g' s) Mt x 1 *
          pd 1 (X s) x = 0
      unfold vParC
      rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      linear_combination (-(N * l * (parAK N (phiL l (X s)) (g' s) Mt x).im)) * hc
    change (1 * (1 * PS 0 s x + 1 * QS 0 s x) + ε * (1 * PC 0 s x + 1 * QC 0 s x)) * pd 0 (X s) x +
        (1 * (1 * PS 1 s x + 1 * QS 1 s x) + ε * (1 * PC 1 s x + 1 * QC 1 s x)) * pd 1 (X s) x =
      (1 * QS 0 s x + ε * QC 0 s x) * pd 0 (X s) x + (1 * QS 1 s x + ε * QC 1 s x) * pd 1 (X s) x
    linear_combination hPS + ε * hPC
  · exact ((hWfacts k).2 n hn t ht v hv y).trans (le_of_eq (by rw [hCγ]))
  · exact ((hWpfacts k).2 n hn t ht v hv y).trans (le_of_eq (by rw [hCγ]))

/-- For `n ≤ jm`, `1 ≤ b`, `0 ≤ cX ≤ 2b` and `0 ≤ r ≤ L`, the numerical factor
`8 2 ^ m 2 ^ n (n + 1)² + 4 4 ^ m 4 ^ n (n + 1)³ cX r` of `timeRows_quad_pres_aux_pairOf` is at most
`8 4 ^ m 4 ^ jm (jm + 1)³ b (L + 1)`. -/
private theorem timeRows_quad_pres_aux_coef (m n jm : ℕ) (hn : n ≤ jm) (b L cX r : ℝ) (hb : 1 ≤ b)
    (hcX0 : 0 ≤ cX) (hcX : cX ≤ 2 * b) (hr0 : 0 ≤ r) (hrL : r ≤ L) :
    8 * 2 ^ m * 2 ^ n * ((n : ℝ) + 1) ^ 2 + 4 * (2 ^ m * 2 ^ m) * (2 ^ n * 2 ^ n) *
      ((n : ℝ) + 1) ^ 3 * (cX * r) ≤
      8 * 4 ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3 * (b * (L + 1)) := by
  have h2m : (2 : ℝ) ^ m ≤ 4 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have h44 : (2 : ℝ) ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
  have h44n : (2 : ℝ) ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; norm_num
  have h2n : (2 : ℝ) ^ n ≤ 4 ^ jm :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num) n).trans (pow_le_pow_right₀ (by norm_num) hn)
  have h4n : (4 : ℝ) ^ n ≤ 4 ^ jm := pow_le_pow_right₀ (by norm_num) hn
  have hnR : (n : ℝ) ≤ jm := Nat.cast_le.mpr hn
  have hn1 : ((n : ℝ) + 1) ≤ (jm : ℝ) + 1 := by linarith
  have hn2 : ((n : ℝ) + 1) ^ 2 ≤ ((jm : ℝ) + 1) ^ 3 := by
    have h1 : ((n : ℝ) + 1) ^ 2 ≤ ((jm : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hn1 2
    have h2 : ((jm : ℝ) + 1) ^ 2 ≤ ((jm : ℝ) + 1) ^ 3 :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg jm : (0 : ℝ) ≤ jm)]) (by norm_num)
    exact h1.trans h2
  have hn3 : ((n : ℝ) + 1) ^ 3 ≤ ((jm : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) hn1 3
  have hcr : cX * r ≤ 2 * b * L := mul_le_mul hcX hrL hr0 (by linarith)
  have hA : 8 * 2 ^ m * 2 ^ n * ((n : ℝ) + 1) ^ 2 ≤
      8 * 4 ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3 := by gcongr
  have hB : 4 * (2 ^ m * 2 ^ m) * (2 ^ n * 2 ^ n) * ((n : ℝ) + 1) ^ 3 * (cX * r) ≤
      4 * 4 ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3 * (2 * b * L) := by
    rw [h44, h44n]; gcongr
  have hK0 : 0 ≤ 8 * (4 : ℝ) ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3 := by positivity
  have hlast : 1 + b * L ≤ b * (L + 1) := by nlinarith only [hb]
  calc _ ≤ 8 * 4 ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3 + 4 * 4 ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3 *
        (2 * b * L) := add_le_add hA hB
    _ = 8 * 4 ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3 * (1 + b * L) := by ring
    _ ≤ 8 * 4 ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3 * (b * (L + 1)) :=
      mul_le_mul_of_nonneg_left hlast hK0

/-- The arithmetic of `timeRows_quad_pres_aux_pairOf`: the bounds `ST` of the envelope gradient part
and `SJ` of the phase gradient part of the product add up to
`8 4 ^ m 4 ^ jm (jm + 1)³ Cs b ^ (es + 1) P (L + 1) / N λ`. The factor `N l₂` of the phase gradient
is paid by the gain `λ / (N l₁)` of the parts across the rotated phase gradient. -/
private theorem timeRows_quad_pres_aux_arith (m n jm es : ℕ) (hn : n ≤ jm)
    (Cs b lam N l₁ l₂ L cX P ST SJ : ℝ)
    (hCs : 0 ≤ Cs) (hb : 1 ≤ b) (hlam : 0 ≤ lam) (hN : 0 < N) (hl₁ : 1 ≤ l₁)
    (hl₂0 : 0 ≤ l₂) (hl₂ : l₂ ≤ L)
    (hcX0 : 0 ≤ cX) (hcX : cX ≤ 2 * b) (hP : 0 ≤ P)
    (hST : ST ≤ 2 ^ n * ((n : ℝ) + 1) * ((4 * (Cs * b ^ es) * (lam / N)) * (((n : ℝ) + 1) * P)))
    (hSJ : SJ ≤ 2 ^ n * ((n : ℝ) + 1) *
      ((2 * (2 ^ m * (2 ^ n * ((n : ℝ) + 1) * ((2 * (Cs * b ^ es) * (lam / (N * l₁)) * cX) / N)))) *
        (((n : ℝ) + 1) * P))) :
    2 * (2 ^ m * ST) + N * l₂ * (2 ^ m * SJ) ≤
      (8 * 4 ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3) * (Cs * b ^ (es + 1)) *
        (P * (L + 1) / N * lam) := by
  have hl₁0 : 0 < l₁ := by linarith
  have hL0 : 0 ≤ L := hl₂0.trans hl₂
  have hr0 : 0 ≤ l₂ / l₁ := div_nonneg hl₂0 hl₁0.le
  have hrL : l₂ / l₁ ≤ L := (div_le_iff₀ hl₁0).2 (by nlinarith only [hl₂, hl₁, hL0])
  have hU0 : 0 ≤ Cs * b ^ es * (lam / N) * P := by positivity
  have hcoef := timeRows_quad_pres_aux_coef m n jm hn b L cX (l₂ / l₁) hb hcX0 hcX hr0 hrL
  have hN1 : N ≠ 0 := hN.ne'
  have hl11 : l₁ ≠ 0 := hl₁0.ne'
  have e1 :
      2 *
      (2 ^ m * (2 ^ n * ((n : ℝ) + 1) * ((4 * (Cs * b ^ es) * (lam / N)) * (((n : ℝ) + 1) * P)))) =
      (8 * 2 ^ m * 2 ^ n * ((n : ℝ) + 1) ^ 2) * (Cs * b ^ es * (lam / N) * P) := by ring
  have e2 : N * l₂ * (2 ^ m * (2 ^ n * ((n : ℝ) + 1) *
      ((2 * (2 ^ m * (2 ^ n * ((n : ℝ) + 1) * ((2 * (Cs * b ^ es) * (lam / (N * l₁)) * cX) / N)))) *
        (((n : ℝ) + 1) * P)))) =
      (4 * (2 ^ m * 2 ^ m) * (2 ^ n * 2 ^ n) * ((n : ℝ) + 1) ^ 3 * (cX * (l₂ / l₁))) *
        (Cs * b ^ es * (lam / N) * P) := by
    grind
  have e3 : (8 * 4 ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3) * (Cs * b ^ (es + 1)) *
      (P * (L + 1) / N * lam) =
      (8 * 4 ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3 * (b * (L + 1))) *
        (Cs * b ^ es * (lam / N) * P) := by
    ring
  have hA0 : 0 ≤ (2 : ℝ) * 2 ^ m := by positivity
  have hB0 : 0 ≤ N * l₂ * 2 ^ m := by have := hN.le; positivity
  have hle1 : 2 * (2 ^ m * ST) ≤ (8 * 2 ^ m * 2 ^ n * ((n : ℝ) + 1) ^ 2) *
      (Cs * b ^ es * (lam / N) * P) := by
    rw [← e1, ← mul_assoc, ← mul_assoc (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hST hA0
  have hle2 : N * l₂ * (2 ^ m * SJ) ≤
      (4 * (2 ^ m * 2 ^ m) * (2 ^ n * 2 ^ n) * ((n : ℝ) + 1) ^ 3 * (cX * (l₂ / l₁))) *
        (Cs * b ^ es * (lam / N) * P) := by
    rw [← e2, ← mul_assoc, ← mul_assoc (N * l₂)]
    exact mul_le_mul_of_nonneg_left hSJ hB0
  rw [e3]
  calc 2 * (2 ^ m * ST) + N * l₂ * (2 ^ m * SJ)
      ≤ (8 * 2 ^ m * 2 ^ n * ((n : ℝ) + 1) ^ 2) * (Cs * b ^ es * (lam / N) * P) +
          (4 * (2 ^ m * 2 ^ m) * (2 ^ n * 2 ^ n) * ((n : ℝ) + 1) ^ 3 * (cX * (l₂ / l₁))) *
            (Cs * b ^ es * (lam / N) * P) :=
        add_le_add hle1 hle2
    _ = (8 * 2 ^ m * 2 ^ n * ((n : ℝ) + 1) ^ 2 + 4 * (2 ^ m * 2 ^ m) * (2 ^ n * 2 ^ n) *
        ((n : ℝ) + 1) ^ 3 * (cX * (l₂ / l₁))) *
          (Cs * b ^ es * (lam / N) * P) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hU0

/-- Time rows of the pair product `U · (∇h + σ h' N l₂ ∇X)` for a velocity pair `U = W` whose
components `W` and transverse parts `Wp` carry the rows `4 Cs Bc ^ es` and `2 Cs Bc ^ es`, when the
phase `X` satisfies `PhaseRows0`. -/
theorem timeRows_quad_pres_aux_pairOf {jm m Mt : ℕ} {Cs : ℝ} {es : ℕ} (hCs : 0 ≤ Cs)
    {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ) {γ CX ℓ' Ξ₀ μ Θ Bc : ℝ}
    (hX0 : PhaseRows0 X a b γ CX ℓ') (hXr : PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ)
    (hb1 : 1 ≤ Bc) (hcX : 2 * γ + CX + Ξ₀ ≤ 2 * Bc)
    (N : ℝ) (hN : 1 ≤ N) (L l₁ l₂ : ℕ) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₂L : l₂ ≤ L)
    (h h' : ℝ → R2 → ℝ) (G1 G2 : ℕ → ℝ → ℝ) (lam : ℝ)
    (hG1 : ∀ i t, 0 ≤ G1 i t) (hG2 : ∀ i t, 0 ≤ G2 i t) (hμ : μ ≤ lam)
    (hh : EnvTimeRows (Icc a b) h ℓ' G2 lam (N * l₂) jm (m + 2 * Mt + 2))
    (hh' : EnvTimeRows (Icc a b) h' ℓ' G2 lam (N * l₂) jm (m + 2 * Mt + 2))
    (σ : ℝ) (hσ : |σ| ≤ 1) (U W Wp : Fin 2 → ℝ → R2 → ℝ)
    (hWs : ∀ k, EnvSmooth (Icc a b) (W k)) (hWps : ∀ k, EnvSmooth (Icc a b) (Wp k))
    (hid : ∀ s ∈ Icc a b, ∀ (x : R2) (k : Fin 2), U k s x = W k s x)
    (hpar : ∀ s ∈ Icc a b, ∀ x : R2,
      W 0 s x * pd 0 (X s) x + W 1 s x * pd 1 (X s) x = Wp 0 s x * pd 0 (X s) x +
        Wp 1 s x * pd 1 (X s) x)
    (hWb : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (k : Fin 2) (v : List (Fin 2)), v.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ W k s x) (Icc a b) t) y| ≤
        (4 * (Cs * Bc ^ es) * (phaseConv G1 (μ * Θ) n t / N)) * lam ^ v.length)
    (hWpb : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (k : Fin 2) (v : List (Fin 2)), v.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ Wp k s x) (Icc a b) t) y| ≤
        (2 * (Cs * Bc ^ es) * (phaseConv G1 (μ * Θ) n t / N * (lam / (N * l₁)))) * lam ^ v.length) :
    EnvSmooth (Icc a b) (fun s x ↦
      U 0 s x * (pd 0 (h s) x + σ * (h' s x * (N * l₂ * pd 0 (X s) x))) +
      U 1 s x * (pd 1 (h s) x + σ * (h' s x * (N * l₂ * pd 1 (X s) x)))) ∧
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦
        U 0 s x * (pd 0 (h s) x + σ * (h' s x * (N * l₂ * pd 0 (X s) x))) +
        U 1 s x * (pd 1 (h s) x + σ * (h' s x * (N * l₂ * pd 1 (X s) x))))
        (Icc a b) t) y| ≤
      ((8 * 4 ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3) * (Cs * Bc ^ (es + 1)) *
        (phaseConv2 G1 G2 (μ * Θ) n t * ((L : ℝ) + 1) / N * lam)) * lam ^ w.length := by
  have hXr' := hXr
  obtain ⟨hXs, hΞ₀, hμ1, hΘ1, -⟩ := hXr'
  have hN0 : 0 < N := by linarith
  have hγ := hX0.one_le_γ
  have hCX := hX0.CX_pos
  have hℓ := hX0.ℓ'_pos
  have hR0 : 0 ≤ μ * Θ := by nlinarith
  have hμ0 : 0 ≤ μ := by linarith
  obtain ⟨_, hlam1, -, -, -, -, -⟩ := timeRows_parA_aux_grows hab hh
  have hlam0 : 0 ≤ lam := by linarith
  obtain ⟨hhs, -, -, -, -, -, hhrow⟩ := timeRows_parA_aux_grows hab hh
  obtain ⟨hh's, -, -, -, -, -, hh'row⟩ := timeRows_parA_aux_grows hab hh'
  have hsupp : ∀ s ∈ Icc a b, tsupport (h s) ⊆ Metric.ball (0 : R2) ℓ' ∧
      tsupport (h' s) ⊆ Metric.ball (0 : R2) ℓ' :=
    fun s hs ↦ ⟨(timeRows_parA_aux_gslice hh s hs).2, (timeRows_parA_aux_gslice hh' s hs).2⟩
  have hpc0 : ∀ n t, 0 ≤ phaseConv G1 (μ * Θ) n t := fun n t ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hG1 i t) (pow_nonneg hR0 _)
  have hcoreAll : ∀ n ≤ jm, ∀ t ∈ Icc a b,
      EnvSmooth (Icc a b) (fun s x ↦
        W 0 s x * (pd 0 (h s) x + σ * (h' s x * (N * l₂ * pd 0 (X s) x))) +
        W 1 s x * (pd 1 (h s) x + σ * (h' s x * (N * l₂ * pd 1 (X s) x)))) ∧
      ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
          (fun s ↦ W 0 s x * (pd 0 (h s) x + σ * (h' s x * (N * l₂ * pd 0 (X s) x))) +
            W 1 s x * (pd 1 (h s) x + σ * (h' s x * (N * l₂ * pd 1 (X s) x)))) (Icc a b) t) y| ≤
        ((8 * 4 ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3) * (Cs * Bc ^ (es + 1)) *
          (phaseConv2 G1 G2 (μ * Θ) n t * ((L : ℝ) + 1) / N * lam)) * lam ^ w.length := by
    intro n hn t ht
    have hcore := timeRows_quad_pres_aux_core hab hℓ m n lam hlam1 W Wp h h' X σ (N * l₂) hσ
        (by positivity)
      hWs hWps hhs hh's hXs hsupp hpar t ht
      (fun n' ↦ 4 * (Cs * Bc ^ es) * (phaseConv G1 (μ * Θ) n' t / N))
      (fun n' ↦ 2 * (Cs * Bc ^ es) * (phaseConv G1 (μ * Θ) n' t / N * (lam / (N * l₁))))
        (fun n' ↦ G2 n' t)
      (2 * γ + CX + Ξ₀) (μ * Θ)
      (fun i _ ↦ by have := hpc0 i t; positivity) (fun i _ ↦ by have := hpc0 i t; positivity)
      (fun i _ ↦ hG2 i t) (by linarith) hR0
      (fun n' hn' k v hv y ↦ hWb n' (hn'.trans hn) t ht k v hv y)
      (fun n' hn' k v hv y ↦ hWpb n' (hn'.trans hn) t ht k v hv y)
      (fun n' hn' v hv y ↦ hhrow n' (hn'.trans hn) t ht v (by omega) y)
      (fun n' hn' v hv y ↦ hh'row n' (hn'.trans hn) t ht v (by omega) y)
      (fun n' hn' k v y hy ↦
        (PhaseRows0.rows_pdX hab X γ CX ℓ' Ξ₀ μ Θ jm hX0 hXr k n' (hn'.trans hn)
        t ht v y hy).trans (by
          have h1 : μ ^ v.length ≤ lam ^ v.length := pow_le_pow_left₀ hμ0 hμ _
          have h2 : 0 ≤ (2 * γ + CX + Ξ₀) * (μ * Θ) ^ n' := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h1 h2]))
    refine ⟨hcore.1, fun w hw y ↦
        (hcore.2 w hw y).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam0 _))⟩
    obtain ⟨hP2, hpcTwo⟩ := timeRows_quad_pres_aux_pcTwo G1 G2 (μ * Θ) n t (fun i ↦ hG1 i t)
        (fun i ↦ hG2 i t) hR0
    have hpcGeo := fun n' ↦ timeRows_quad_pres_aux_pcGeo G1 (μ * Θ) n' t (fun i ↦ hG1 i t) hR0
    have hST := timeRows_quad_pres_aux_chooseSum n
      (fun i ↦ 4 * (Cs * Bc ^ es) * (phaseConv G1 (μ * Θ) i t / N)) (fun i ↦ G2 (n - i) t * lam)
      ((4 * (Cs * Bc ^ es) * (lam / N)) * (((n : ℝ) + 1) * phaseConv2 G1 G2 (μ * Θ) n t))
        (fun i hi ↦ by
        refine ⟨by have := hpc0 i t; have := hG2 (n - i) t; positivity, ?_⟩
        have h1 := hpcTwo i hi
        have h0 : 0 ≤ 4 * (Cs * Bc ^ es) * (lam / N) := by positivity
        calc 4 * (Cs * Bc ^ es) * (phaseConv G1 (μ * Θ) i t / N) * (G2 (n - i) t * lam)
            = (4 * (Cs * Bc ^ es) * (lam / N)) * (phaseConv G1 (μ * Θ) i t * G2 (n - i) t) := by
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 h0)
    have hCI0 : 0 ≤ ((2 * (Cs * Bc ^ es) * (lam / (N * l₁)) * (2 * γ + CX + Ξ₀)) / N) := by
      positivity
    have hSI : ∀ n' ≤ n, ∑ i ∈ Finset.range (n' + 1), (n'.choose i : ℝ) *
        (2 * (Cs * Bc ^ es) * (phaseConv G1 (μ * Θ) i t / N * (lam / (N * l₁)))) *
          ((2 * γ + CX + Ξ₀) * (μ * Θ) ^ (n' - i)) ≤
        2 ^ n * ((n : ℝ) + 1) * (((2 * (Cs * Bc ^ es) * (lam / (N * l₁)) * (2 * γ + CX + Ξ₀)) / N) *
          phaseConv G1 (μ * Θ) n' t) := by
      intro n' hn'
      have h1 := timeRows_quad_pres_aux_chooseSum n'
        (fun i ↦ 2 * (Cs * Bc ^ es) * (phaseConv G1 (μ * Θ) i t / N * (lam / (N * l₁)))) (fun i ↦
          (2 * γ + CX + Ξ₀) * (μ * Θ) ^ (n' - i))
        (((2 * (Cs * Bc ^ es) * (lam / (N * l₁)) * (2 * γ + CX + Ξ₀)) / N) *
          phaseConv G1 (μ * Θ) n' t) (fun i hi ↦ by
          refine ⟨by have := hpc0 i t; positivity, ?_⟩
          obtain ⟨-, h2⟩ := hpcGeo n' i hi
          calc 2 * (Cs * Bc ^ es) * (phaseConv G1 (μ * Θ) i t / N * (lam / (N * l₁))) *
                ((2 * γ + CX + Ξ₀) * (μ * Θ) ^ (n' - i))
              = ((2 * (Cs * Bc ^ es) * (lam / (N * l₁)) * (2 * γ + CX + Ξ₀)) / N) *
                (phaseConv G1 (μ * Θ) i t * (μ * Θ) ^ (n' - i)) := by ring
            _ ≤ ((2 * (Cs * Bc ^ es) * (lam / (N * l₁)) * (2 * γ + CX + Ξ₀)) / N) *
                phaseConv G1 (μ * Θ) n' t := mul_le_mul_of_nonneg_left h2 hCI0)
      refine h1.trans ?_
      have hP1 := hpc0 n' t
      have h2n : (2 : ℝ) ^ n' ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn'
      have hn1 : (n' : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_le.mpr hn' : (n' : ℝ) ≤ n)]
      have h0 := mul_nonneg hCI0 hP1
      exact mul_le_mul_of_nonneg_right (mul_le_mul h2n hn1 (by positivity) (by positivity)) h0
    have hSJ := timeRows_quad_pres_aux_chooseSum n (fun j ↦ G2 j t)
      (fun j ↦ 2 * (2 ^ m * ∑ i ∈ Finset.range (n - j + 1), ((n - j).choose i : ℝ) *
        (2 * (Cs * Bc ^ es) * (phaseConv G1 (μ * Θ) i t / N * (lam / (N * l₁)))) *
          ((2 * γ + CX + Ξ₀) * (μ * Θ) ^ (n - j - i))))
      ((2 *
        (2 ^ m * (2 ^ n * ((n : ℝ) + 1) *
          ((2 * (Cs * Bc ^ es) * (lam / (N * l₁)) * (2 * γ + CX + Ξ₀)) / N)))) *
        (((n : ℝ) + 1) * phaseConv2 G1 G2 (μ * Θ) n t)) (fun j hj ↦ by
        have hs0 : 0 ≤ ∑ i ∈ Finset.range (n - j + 1), ((n - j).choose i : ℝ) *
            (2 * (Cs * Bc ^ es) * (phaseConv G1 (μ * Θ) i t / N * (lam / (N * l₁)))) *
              ((2 * γ + CX + Ξ₀) * (μ * Θ) ^ (n - j - i)) :=
          Finset.sum_nonneg fun i _ ↦ by have := hpc0 i t; positivity
        refine ⟨by have := hG2 j t; positivity, ?_⟩
        have h1 := hSI (n - j) (Nat.sub_le n j)
        have h2 := hpcTwo (n - j) (Nat.sub_le n j)
        rw [show n - (n - j) = j by omega] at h2
        have hG0 := hG2 j t
        calc G2 j t * (2 * (2 ^ m * ∑ i ∈ Finset.range (n - j + 1), ((n - j).choose i : ℝ) *
              (2 * (Cs * Bc ^ es) * (phaseConv G1 (μ * Θ) i t / N * (lam / (N * l₁)))) *
                ((2 * γ + CX + Ξ₀) * (μ * Θ) ^ (n - j - i))))
            ≤ G2 j t *
              (2 *
                (2 ^ m * (2 ^ n * ((n : ℝ) + 1) *
                  (((2 * (Cs * Bc ^ es) * (lam / (N * l₁)) * (2 * γ + CX + Ξ₀)) / N) *
                    phaseConv G1 (μ * Θ) (n - j) t)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
                (by norm_num)) hG0
          _ =
              (2 *
                (2 ^ m * (2 ^ n * ((n : ℝ) + 1) *
                  ((2 * (Cs * Bc ^ es) * (lam / (N * l₁)) * (2 * γ + CX + Ξ₀)) / N)))) *
              (phaseConv G1 (μ * Θ) (n - j) t * G2 j t) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity))
    have harith := timeRows_quad_pres_aux_arith m n jm es hn Cs Bc lam N l₁ l₂ L (2 * γ + CX + Ξ₀)
      (phaseConv2 G1 G2 (μ * Θ) n t) _ _ hCs hb1 hlam0 hN0 (by exact_mod_cast hl₁) (by positivity)
        (by exact_mod_cast hl₂L)
      (by linarith) (by linarith) hP2 hST hSJ
    exact harith
  have hEq : ∀ s ∈ Icc a b, ∀ x : R2,
      U 0 s x * (pd 0 (h s) x + σ * (h' s x * (N * l₂ * pd 0 (X s) x))) +
      U 1 s x * (pd 1 (h s) x + σ * (h' s x * (N * l₂ * pd 1 (X s) x))) =
      W 0 s x * (pd 0 (h s) x + σ * (h' s x * (N * l₂ * pd 0 (X s) x))) +
        W 1 s x * (pd 1 (h s) x + σ * (h' s x * (N * l₂ * pd 1 (X s) x))) := by grind
  have h0 := hcoreAll 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le)
  refine ⟨h0.1.congr (fun z hz ↦ hEq z.1 hz.1 z.2), fun n hn t ht w hw y ↦ ?_⟩
  have hfun : (fun x ↦ iteratedDerivWithin n (fun s ↦
        U 0 s x * (pd 0 (h s) x + σ * (h' s x * (N * l₂ * pd 0 (X s) x))) +
        U 1 s x * (pd 1 (h s) x + σ * (h' s x * (N * l₂ * pd 1 (X s) x))))
        (Icc a b) t) =
      fun x ↦ iteratedDerivWithin n (fun s ↦
        W 0 s x * (pd 0 (h s) x + σ * (h' s x * (N * l₂ * pd 0 (X s) x))) +
        W 1 s x * (pd 1 (h s) x + σ * (h' s x * (N * l₂ * pd 1 (X s) x)))) (Icc a b) t := by
    funext x; exact iteratedDerivWithin_congr (fun s hs ↦ hEq s hs x) ht
  rw [hfun]
  exact (hcoreAll n hn t ht).2 w hw y

/-- Time rows of one pair product of the quadratic term, the velocity `vS(g) + ε vC(g')` of harmonic
`l₁` against the gradient `∇h + σ h' N l₂ ∇X` of harmonic `l₂`, with `|ε|, |σ| ≤ 1`. From the bounds
of `timeRows_structure`, the product is jointly smooth and its `n`-th time derivative has space
derivatives of order `|w| ≤ m` at most `8 4 ^ m 4 ^ jm (jm + 1)³ Cs (γ + CX + Ξ₀) ^ (es + 1)` times
`phaseConv2 G1 G2 (μ Θ) n t (L + 1) / N λ · λ ^ |w|`. -/
private theorem timeRows_quad_pres_aux_pair {jm m Mt : ℕ} {Cs : ℝ} {es : ℕ} (hCs : 0 ≤ Cs)
    (hst : ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm (m + 2 * Mt + 2) → μ ≤ lam →
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ j K : ℕ, j + 2 * K + 2 ≤ m + 2 * Mt + 2 →
        cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ vParS N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀) ^ es * (phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) ∧
        cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ vParC N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀) ^ es * (phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) ∧
        cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ vPerpS N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀) ^ es *
            (phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)) ∧
        cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ vPerpC N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (Cs * (γ + CX + Ξ₀) ^ es *
            (phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)))
    {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ : ℝ)
    (hX : ∀ t ∈ Icc a b, PhaseHyp (X t) Mt γ CX ℓ')
    (hXr : PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ)
    (N : ℝ) (hN : 1 ≤ N) (L l₁ l₂ : ℕ) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₂L : l₂ ≤ L)
    (g g' h h' : ℝ → R2 → ℝ) (G1 G2 : ℕ → ℝ → ℝ) (lam : ℝ)
    (hG1 : ∀ i t, 0 ≤ G1 i t) (hG2 : ∀ i t, 0 ≤ G2 i t) (hμ : μ ≤ lam)
    (hg : EnvTimeRows (Icc a b) g ℓ' (fun i t ↦ G1 i t * l₁) lam (N * l₁) jm (m + 2 * Mt + 2))
    (hg' : EnvTimeRows (Icc a b) g' ℓ' (fun i t ↦ G1 i t * l₁) lam (N * l₁) jm (m + 2 * Mt + 2))
    (hh : EnvTimeRows (Icc a b) h ℓ' G2 lam (N * l₂) jm (m + 2 * Mt + 2))
    (hh' : EnvTimeRows (Icc a b) h' ℓ' G2 lam (N * l₂) jm (m + 2 * Mt + 2))
    (ε σ : ℝ) (hε : |ε| ≤ 1) (hσ : |σ| ≤ 1) :
    EnvSmooth (Icc a b) (fun s x ↦
      (vS N l₁ (X s) (g s) Mt x 0 + ε * vC N l₁ (X s) (g' s) Mt x 0) *
        (pd 0 (h s) x + σ * (h' s x * (N * l₂ * pd 0 (X s) x))) +
      (vS N l₁ (X s) (g s) Mt x 1 + ε * vC N l₁ (X s) (g' s) Mt x 1) *
        (pd 1 (h s) x + σ * (h' s x * (N * l₂ * pd 1 (X s) x)))) ∧
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦
        (vS N l₁ (X s) (g s) Mt x 0 + ε * vC N l₁ (X s) (g' s) Mt x 0) *
          (pd 0 (h s) x + σ * (h' s x * (N * l₂ * pd 0 (X s) x))) +
        (vS N l₁ (X s) (g s) Mt x 1 + ε * vC N l₁ (X s) (g' s) Mt x 1) *
          (pd 1 (h s) x + σ * (h' s x * (N * l₂ * pd 1 (X s) x))))
        (Icc a b) t) y| ≤
      ((8 * 4 ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3) * (Cs * (γ + CX + Ξ₀) ^ (es + 1)) *
        (phaseConv2 G1 G2 (μ * Θ) n t * ((L : ℝ) + 1) / N * lam)) * lam ^ w.length := by
  have hX0 := PhaseRows0.of_phaseHyp hab.le hX
  have hγ := hX0.one_le_γ
  have hCX := hX0.CX_pos
  have hΞ₀ := hXr.2.1
  obtain ⟨hWs, hWps, hid, hpar, hWb, hWpb⟩ :=
    timeRows_quad_pres_aux_W hCs hst hab X Mt γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l₁ hl₁
    g g' G1 lam hG1 hμ hg hg' ε hε m le_rfl
  set W : Fin 2 → ℝ → R2 → ℝ :=
    fun k s x ↦ 1 * (1 * vParS N l₁ (X s) (g s) Mt x k + 1 * vPerpS N l₁ (X s) (g s) Mt x k) +
    ε * (1 * vParC N l₁ (X s) (g' s) Mt x k + 1 * vPerpC N l₁ (X s) (g' s) Mt x k)
  set Wp : Fin 2 → ℝ → R2 → ℝ :=
    fun k s x ↦ 1 * vPerpS N l₁ (X s) (g s) Mt x k + ε * vPerpC N l₁ (X s) (g' s) Mt x k
  exact timeRows_quad_pres_aux_pairOf hCs hab X hX0 hXr (by linarith) (by linarith) N hN L l₁ l₂ hl₁
      hl₂ hl₂L h h' G1 G2
    lam hG1 hG2 hμ hh hh' σ hσ
    (fun k s x ↦ vS N l₁ (X s) (g s) Mt x k + ε * vC N l₁ (X s) (g' s) Mt x k) W Wp hWs hWps
      hid hpar hWb hWpb

/-- Time rows of the slot sum `∑ l₁ l₂, E l₁ l₂` of a product of two packet pairs, where `E` weighs
the slot products `PiF` by `α1, α2, β1, β2` of size at most one, from the time rows of `PiF`. -/
theorem timeRows_slotSum_of_products {a b : ℝ} (hab : a < b) {jm m : ℕ}
    (PiF : Fin 2 → Fin 2 → ℕ → ℕ → ℝ → R2 → ℝ) {PL QL L : ℕ} (hPL : PL ≤ L) (hQL : QL ≤ L)
    (cb : ℕ → ℝ → ℝ) (hcb0 : ∀ n t, 0 ≤ cb n t) {lam : ℝ} (hlam1 : 1 ≤ lam)
    (hPi : ∀ l₁ ≤ PL, ∀ l₂ ≤ QL, ∀ a' b' : Fin 2, EnvSmooth (Icc a b) (PiF a' b' l₁ l₂) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s' ↦ PiF a' b' l₁ l₂ s' x) (Icc a b) t) y| ≤
          cb n t * lam ^ w.length)
    (s : Fin 2) (α1 α2 β1 β2 : ℕ → ℕ → ℝ)
    (hwt : ∀ l₁ l₂, |α1 l₁ l₂| ≤ 1 ∧ |α2 l₁ l₂| ≤ 1 ∧ |β1 l₁ l₂| ≤ 1 ∧ |β2 l₁ l₂| ≤ 1)
    (E : ℕ → ℕ → ℝ → R2 → ℝ) (hEdef : E = fun l₁ l₂ s' x ↦
      if s = 0 then α1 l₁ l₂ * PiF 0 1 l₁ l₂ s' x + α2 l₁ l₂ * PiF 1 0 l₁ l₂ s' x
      else β1 l₁ l₂ * PiF 1 1 l₁ l₂ s' x + β2 l₁ l₂ * PiF 0 0 l₁ l₂ s' x) :
    EnvSmooth (Icc a b) (fun s' x ↦ ∑ l₁ ∈ Finset.range (PL + 1),
            ∑ l₂ ∈ Finset.range (QL + 1), E l₁ l₂ s' x) ∧
    ∀ n ≤ jm, ∀ t ∈ Icc a b,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s' ↦ ∑ l₁ ∈ Finset.range (PL + 1),
        ∑ l₂ ∈ Finset.range (QL + 1), E l₁ l₂ s' x) (Icc a b) t) ≤
        ENNReal.ofReal (((L : ℝ) + 1) ^ 2 * (2 * cb n t) * lam ^ m) := by
  have hlam0 : 0 ≤ lam := by linarith
  have hE : ∀ l₁ < PL + 1, ∀ l₂ < QL + 1, EnvSmooth (Icc a b) (E l₁ l₂) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s' ↦ E l₁ l₂ s' x) (Icc a b) t) y| ≤
          (2 * cb n t) * lam ^ w.length := by
    intro l₁ hl₁ l₂ hl₂
    obtain ⟨w1, w2, w3, w4⟩ := hwt l₁ l₂
    have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    rcases hs with rfl | rfl
    · obtain ⟨f1, f2⟩ := hPi l₁ (by omega) l₂ (by omega) 0 1
      obtain ⟨g1, g2⟩ := hPi l₁ (by omega) l₂ (by omega) 1 0
      have hEf : E l₁ l₂ = fun s' x ↦
          α1 l₁ l₂ * PiF 0 1 l₁ l₂ s' x + α2 l₁ l₂ * PiF 1 0 l₁ l₂ s' x := by
        grind
      rw [hEf]
      refine ⟨(timeRows_quad_pres_aux_lin2 hab (S := univ) _ _ f1 g1 (α1 l₁ l₂) (α2 l₁ l₂) 0 m
          (cb 0 a) (cb 0 a) lam a
        (left_mem_Icc.2 hab.le) (fun w hw y _ ↦
          f2 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) w hw y)
        (fun w hw y _ ↦ g2 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) w hw y)).1,
          fun n hn t ht w hw y ↦ ?_⟩
      have h :=
        (timeRows_quad_pres_aux_lin2 hab (S := univ) _ _ f1 g1 (α1 l₁ l₂) (α2 l₁ l₂) n m (cb n t)
            (cb n t) lam t ht
        (fun w hw y _ ↦ f2 n hn t ht w hw y) (fun w hw y _ ↦ g2 n hn t ht w hw y)).2 w
          hw y (mem_univ _)
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam0 _))
      nlinarith [hcb0 n t, abs_nonneg (α1 l₁ l₂), abs_nonneg (α2 l₁ l₂)]
    · obtain ⟨f1, f2⟩ := hPi l₁ (by omega) l₂ (by omega) 1 1
      obtain ⟨g1, g2⟩ := hPi l₁ (by omega) l₂ (by omega) 0 0
      have hEf : E l₁ l₂ = fun s' x ↦
          β1 l₁ l₂ * PiF 1 1 l₁ l₂ s' x + β2 l₁ l₂ * PiF 0 0 l₁ l₂ s' x := by
        grind
      rw [hEf]
      refine ⟨(timeRows_quad_pres_aux_lin2 hab (S := univ) _ _ f1 g1 (β1 l₁ l₂) (β2 l₁ l₂) 0 m
          (cb 0 a) (cb 0 a) lam a
        (left_mem_Icc.2 hab.le) (fun w hw y _ ↦
          f2 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) w hw y)
        (fun w hw y _ ↦ g2 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le) w hw y)).1,
          fun n hn t ht w hw y ↦ ?_⟩
      have h :=
        (timeRows_quad_pres_aux_lin2 hab (S := univ) _ _ f1 g1 (β1 l₁ l₂) (β2 l₁ l₂) n m (cb n t)
            (cb n t) lam t ht
        (fun w hw y _ ↦ f2 n hn t ht w hw y) (fun w hw y _ ↦ g2 n hn t ht w hw y)).2 w
          hw y (mem_univ _)
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam0 _))
      nlinarith [hcb0 n t, abs_nonneg (β1 l₁ l₂), abs_nonneg (β2 l₁ l₂)]
  have hrowsAll : ∀ n ≤ jm, ∀ t ∈ Icc a b,
      EnvSmooth (Icc a b) (fun s' x ↦ ∑ l₁ ∈ Finset.range (PL + 1),
        ∑ l₂ ∈ Finset.range (QL + 1), E l₁ l₂ s' x) ∧
      ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
          (fun s' ↦ ∑ l₁ ∈ Finset.range (PL + 1), ∑ l₂ ∈ Finset.range (QL + 1), E l₁ l₂ s' x)
            (Icc a b) t) y| ≤
          (∑ l₁ ∈ Finset.range (PL + 1), ∑ l₂ ∈ Finset.range (QL + 1), 2 * cb n t) *
            lam ^ w.length := by
    intro n hn t ht
    have hin : ∀ l₁ < PL + 1,
        EnvSmooth (Icc a b) (fun s' x ↦ ∑ l₂ ∈ Finset.range (QL + 1), E l₁ l₂ s' x) ∧
        ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
          |iteratedPartialDeriv w (fun x ↦
              iteratedDerivWithin n (fun s' ↦ ∑ l₂ ∈ Finset.range (QL + 1), E l₁ l₂ s' x)
            (Icc a b) t) y| ≤ (∑ l₂ ∈ Finset.range (QL + 1), 2 * cb n t) * lam ^ w.length :=
      fun l₁ hl₁ ↦ timeRows_quad_pres_aux_linSum hab (fun l₂ ↦ E l₁ l₂) n m (fun _ ↦ 2 * cb n t)
              lam t ht (QL + 1)
        (fun l₂ hl₂ ↦ (hE l₁ hl₁ l₂ hl₂).1) (fun _ _ ↦ by have := hcb0 n t; positivity)
        (fun l₂ hl₂ w hw y ↦ (hE l₁ hl₁ l₂ hl₂).2 n hn t ht w hw y)
    exact timeRows_quad_pres_aux_linSum hab (fun l₁ ↦ fun s' x ↦
        ∑ l₂ ∈ Finset.range (QL + 1), E l₁ l₂ s' x) n m
      (fun _ ↦ ∑ l₂ ∈ Finset.range (QL + 1), 2 * cb n t) lam t ht (PL + 1)
        (fun l₁ hl₁ ↦ (hin l₁ hl₁).1)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by have := hcb0 n t; positivity) (fun l₁ hl₁ w hw y ↦
        (hin l₁ hl₁).2 w hw y)
  refine ⟨(hrowsAll 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le)).1, fun n hn t ht ↦ ?_⟩
  have hrow := (hrowsAll n hn t ht).2
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
      nsmul_eq_mul, nsmul_eq_mul] at hrow
  refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ (hrow w hw y).trans ?_
  have hPQ : ((PL + 1 : ℕ) : ℝ) * ((QL + 1 : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by
    have h1 : ((PL + 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hPL
    have h2 : ((QL + 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hQL
    nlinarith [h1, h2, (by positivity : (0 : ℝ) ≤ ((PL + 1 : ℕ) : ℝ)),
        (by positivity : (0 : ℝ) ≤ ((QL + 1 : ℕ) : ℝ))]
  rw [← mul_assoc]
  have := hcb0 n t
  exact mul_le_mul (mul_le_mul_of_nonneg_right hPQ (by positivity)) (pow_le_pow_right₀ hlam1 hw)
      (pow_nonneg hlam0 _)
    (by positivity)

/-- Time rows of the quadratic term of two presentations, the dot product of the model velocity
`uMpres` of `P` with the gradient `presGrad` of `Q`. Suppose `P` and `Q` have no harmonic zero,
harmonics up to `L`, envelope time rows `l G1` at harmonic `l` for `P` and `G2` for `Q`, and
`μ ≤ λ`. Then every coefficient of the product is jointly smooth and its `n`-th time derivative is
at most `C (γ + CX + Ξ₀) ^ e phaseConv2 G1 G2 (μ Θ) n t (L + 1)³ / N λ ^ (m + 1)` in `C^m`, with `C`
and `e` depending only on `jm`, `m`, `Mt` and `L`. -/
theorem timeRows_quad_pres : ∀ (jm m Mt L : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (Xt : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (Xt t) Mt γ CX ℓ') → PhaseTimeRows (Icc a b) Xt (2 * ℓ') jm Ξ₀ μ Θ →
    ∀ (N : ℝ), 1 ≤ N → ∀ (P Q : Analysis.Pres) (G1 G2 : ℕ → ℝ → ℝ) (lam : ℝ),
      (∀ i t, 0 ≤ G1 i t) → (∀ i t, 0 ≤ G2 i t) → μ ≤ lam → P.L ≤ L → Q.L ≤ L →
      (∀ (s : Fin 2) (t : ℝ), P.g 0 s t = fun _ ↦ 0) →
      (∀ (s : Fin 2) (t : ℝ), Q.g 0 s t = fun _ ↦ 0) →
      (∀ l : ℕ, 1 ≤ l → l ≤ P.L → ∀ s : Fin 2,
          EnvTimeRows (Icc a b) (P.g l s) ℓ' (fun i t ↦ G1 i t * l) lam (N * l) jm
            (m + 2 * Mt + 2)) →
      (∀ l : ℕ, 1 ≤ l → l ≤ Q.L → ∀ s : Fin 2,
          EnvTimeRows (Icc a b) (Q.g l s) ℓ' G2 lam (N * l) jm (m + 2 * Mt + 2)) →
      ∀ (l : ℕ) (s : Fin 2),
        EnvSmooth (Icc a b)
          ((Analysis.Pres.dot (fun q ↦ uMpres Mt Xt N P q) (fun q ↦ presGrad Xt N q Q)).g l s) ∧
        ∀ n ≤ jm, ∀ t ∈ Icc a b,
          Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
              (fun s' ↦
                (Analysis.Pres.dot (fun q ↦ uMpres Mt Xt N P q) (fun q ↦ presGrad Xt N q Q)).g
                  l s s' x)
                (Icc a b) t) ≤
            ENNReal.ofReal (C * (γ + CX + Ξ₀) ^ e *
              (phaseConv2 G1 G2 (μ * Θ) n t * ((L : ℝ) + 1) ^ 3 / N * lam ^ (m + 1))) := by
  intro jm m Mt L
  obtain ⟨Cs, hCs, es, hst⟩ := timeRows_structure jm (m + 2 * Mt + 2)
  set κ : ℝ := (8 * 4 ^ m * 4 ^ jm * ((jm : ℝ) + 1) ^ 3) * Cs with hκ
  refine ⟨2 * κ, by positivity, es + 1, ?_⟩
  intro a b hab Xt γ CX ℓ' Ξ₀ μ Θ hX hXr N hN P Q G1 G2 lam hG1 hG2 hμ hPL hQL hP0 hQ0 hEP hEQ l s
  have hXr' := hXr
  obtain ⟨_, hΞ₀, hμ1, hΘ1, -⟩ := hXr'
  have hγ := (hX a (left_mem_Icc.2 hab.le)).one_le_γ
  have hCX := (hX a (left_mem_Icc.2 hab.le)).CX_pos
  have hR0 : 0 ≤ μ * Θ := by nlinarith
  have hlam1 : 1 ≤ lam := hμ1.trans hμ
  have hlam0 : 0 ≤ lam := by linarith
  set D := Analysis.Pres.dot (fun q ↦ uMpres Mt Xt N P q) (fun q ↦ presGrad Xt N q Q) with hDdef
  have hUg : ∀ (q : Fin 2) (l₁ : ℕ) (a' : Fin 2) (s' : ℝ) (x : R2),
      (uMpres Mt Xt N P q).g l₁ a' s' x =
      ∑ q' : Fin 2, requad q' (uMpacket Mt N (fun y ↦ (l₁ : ℝ) * Xt s' y) (P.g l₁ q' s') q x).1
        (uMpacket Mt N (fun y ↦ (l₁ : ℝ) * Xt s' y) (P.g l₁ q' s') q x).2 a' := fun _ _ _ _ _ ↦ rfl
  have hVg0 : ∀ (q : Fin 2) (l₂ : ℕ) (s' : ℝ) (x : R2), (presGrad Xt N q Q).g l₂ 0 s' x =
      pd q (Q.g l₂ 0 s') x - Q.g l₂ 1 s' x * (N * l₂ * pd q (Xt s') x) := fun _ _ _ _ ↦ rfl
  have hVg1 : ∀ (q : Fin 2) (l₂ : ℕ) (s' : ℝ) (x : R2), (presGrad Xt N q Q).g l₂ 1 s' x =
      pd q (Q.g l₂ 1 s') x + Q.g l₂ 0 s' x * (N * l₂ * pd q (Xt s') x) := fun _ _ _ _ ↦ rfl
  have hU0 : ∀ (q a' : Fin 2) (s' : ℝ) (x : R2), (uMpres Mt Xt N P q).g 0 a' s' x = 0 := by
    intro q a' s' x
    rw [hUg]
    have hz : ∀ q' : Fin 2, uMpacket Mt N (fun y ↦ ((0 : ℕ) : ℝ) * Xt s' y) (P.g 0 q' s') q x =
        (0, 0) :=
      fun q' ↦ uMpacket_eq_zero_off isClosed_empty (fun y _ ↦ by rw [hP0 q' s']) N _ Mt q x
        (Set.notMem_empty x)
    simp only [Fin.sum_univ_two, hz, requad, ite_true, one_ne_zero, ite_false, neg_zero]
    split_ifs <;> simp
  have hV0 : ∀ (q b' : Fin 2) (s' : ℝ) (x : R2), (presGrad Xt N q Q).g 0 b' s' x = 0 := by
    intro q b' s' x
    have hpd : ∀ b'', pd q (Q.g 0 b'' s') x = 0 := fun b'' ↦ by rw [hQ0 b'' s']; simp [pd]
    have hb : b' = 0 ∨ b' = 1 := by fin_cases b' <;> simp
    rcases hb with rfl | rfl
    · rw [hVg0, hpd, hQ0 1 s']; simp
    · rw [hVg1, hpd, hQ0 0 s']; simp
  set PiF : Fin 2 → Fin 2 → ℕ → ℕ → ℝ → R2 → ℝ := fun a' b' l₁ l₂ s' x ↦
    (uMpres Mt Xt N P 0).g l₁ a' s' x * (presGrad Xt N 0 Q).g l₂ b' s' x +
      (uMpres Mt Xt N P 1).g l₁ a' s' x * (presGrad Xt N 1 Q).g l₂ b' s' x with hPiF
  set cb : ℕ → ℝ → ℝ := fun n t ↦ κ * (γ + CX + Ξ₀) ^ (es + 1) *
    (phaseConv2 G1 G2 (μ * Θ) n t * ((L : ℝ) + 1) / N * lam) with hcb
  have hcb0 : ∀ n t, 0 ≤ cb n t := by
    intro n t
    have hP2 :=
      (timeRows_quad_pres_aux_pcTwo G1 G2 (μ * Θ) n t (fun i ↦ hG1 i t) (fun i ↦ hG2 i t) hR0).1
    simp only [hcb]; positivity
  have hzero : ∀ F : ℝ → R2 → ℝ, (∀ s' x, F s' x = 0) → EnvSmooth (Icc a b) F ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s' ↦ F s' x) (Icc a b) t) y| ≤
            cb n t * lam ^ w.length := by
    intro F hF
    obtain rfl : F = fun _ _ ↦ (0 : ℝ) := funext fun s' ↦ funext fun x ↦ hF s' x
    refine ⟨contDiffOn_const, fun n _ t _ w _ y ↦ ?_⟩
    have h0 : (fun _ : R2 ↦ iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) t) =
        fun _ ↦ 0 := by
      norm_num
    rw [h0, Analysis.iterPartial_zero w, abs_zero]
    exact mul_nonneg (hcb0 n t) (pow_nonneg hlam0 _)
  have hPi : ∀ l₁ ≤ P.L, ∀ l₂ ≤ Q.L, ∀ a' b' : Fin 2, EnvSmooth (Icc a b) (PiF a' b' l₁ l₂) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s' ↦ PiF a' b' l₁ l₂ s' x) (Icc a b) t) y| ≤
          cb n t * lam ^ w.length := by
    intro l₁ hl₁ l₂ hl₂ a' b'
    rcases Nat.eq_zero_or_pos l₁ with h10 | h1p
    · subst h10
      exact hzero _ (fun s' x ↦ by simp only [hPiF, hU0]; ring)
    rcases Nat.eq_zero_or_pos l₂ with h20 | h2p
    · subst h20
      exact hzero _ (fun s' x ↦ by simp only [hPiF, hV0]; ring)
    have hl₂L : l₂ ≤ L := hl₂.trans hQL
    have hpk : ∀ s' ∈ Icc a b, ∀ (q k : Fin 2) (x : R2),
        uMpacket Mt N (fun y ↦ (l₁ : ℝ) * Xt s' y) (P.g l₁ q s') k x =
          (vS N l₁ (Xt s') (P.g l₁ q s') Mt x k, vC N l₁ (Xt s') (P.g l₁ q s') Mt x k) := by
      intro s' hs' q k x
      have hsl := timeRows_parA_aux_gslice (hEP l₁ h1p hl₁ q) s' hs'
      exact uMpacket_eq_vS_vC (Xt s') Mt γ CX ℓ' (hX s' hs') N hN l₁ h1p
          (P.g l₁ q s') hsl.1 hsl.2 k x
    have hUW : ∀ s' ∈ Icc a b, ∀ (k : Fin 2) (x : R2),
        (uMpres Mt Xt N P k).g l₁ 0 s' x =
          vS N l₁ (Xt s') (P.g l₁ 0 s') Mt x k + (-1) * vC N l₁ (Xt s') (P.g l₁ 1 s') Mt x k ∧
        (uMpres Mt Xt N P k).g l₁ 1 s' x =
          vS N l₁ (Xt s') (P.g l₁ 1 s') Mt x k + 1 * vC N l₁ (Xt s') (P.g l₁ 0 s') Mt x k := by
      intro s' hs' k x
      rw [hUg, hUg, Fin.sum_univ_two, Fin.sum_univ_two, hpk s' hs' 0 k x, hpk s' hs' 1 k x]
      unfold requad
      simp only [ite_true, one_ne_zero, ite_false]
      constructor <;> ring
    have ha : a' = 0 ∨ a' = 1 := by fin_cases a' <;> simp
    have hb : b' = 0 ∨ b' = 1 := by fin_cases b' <;> simp
    have key : ∀ (ga gb : Fin 2) (ε : ℝ), |ε| ≤ 1 →
        (∀ s' ∈ Icc a b, ∀ (k : Fin 2) (x : R2), (uMpres Mt Xt N P k).g l₁ a' s' x =
          vS N l₁ (Xt s') (P.g l₁ ga s') Mt x k + ε * vC N l₁ (Xt s') (P.g l₁ gb s') Mt x k) →
        ∀ (ha hb : Fin 2) (σ : ℝ), |σ| ≤ 1 →
        (∀ (s' : ℝ) (k : Fin 2) (x : R2), (presGrad Xt N k Q).g l₂ b' s' x =
          pd k (Q.g l₂ ha s') x + σ * (Q.g l₂ hb s' x * (N * l₂ * pd k (Xt s') x))) →
        EnvSmooth (Icc a b) (PiF a' b' l₁ l₂) ∧
        ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
          |iteratedPartialDeriv w (fun x ↦
              iteratedDerivWithin n (fun s' ↦ PiF a' b' l₁ l₂ s' x) (Icc a b) t) y| ≤
            cb n t * lam ^ w.length := by
      intro ga gb ε hε hU ha hb σ hσ hV
      obtain ⟨hsm, hrow⟩ := timeRows_quad_pres_aux_pair hCs hst hab Xt γ CX ℓ' Ξ₀ μ Θ hX hXr N hN L
          l₁ l₂ h1p h2p hl₂L
        (P.g l₁ ga) (P.g l₁ gb) (Q.g l₂ ha) (Q.g l₂ hb) G1 G2 lam hG1 hG2 hμ
        (hEP l₁ h1p hl₁ ga) (hEP l₁ h1p hl₁ gb) (hEQ l₂ h2p hl₂ ha) (hEQ l₂ h2p hl₂ hb) ε σ hε hσ
      have hEq : ∀ s' ∈ Icc a b, ∀ x : R2, PiF a' b' l₁ l₂ s' x =
          (vS N l₁ (Xt s') (P.g l₁ ga s') Mt x 0 + ε * vC N l₁ (Xt s') (P.g l₁ gb s') Mt x 0) *
              (pd 0 (Q.g l₂ ha s') x + σ * (Q.g l₂ hb s' x * (N * l₂ * pd 0 (Xt s') x))) +
            (vS N l₁ (Xt s') (P.g l₁ ga s') Mt x 1 + ε * vC N l₁ (Xt s') (P.g l₁ gb s') Mt x 1) *
              (pd 1 (Q.g l₂ ha s') x + σ * (Q.g l₂ hb s' x * (N * l₂ * pd 1 (Xt s') x))) := by grind
      refine ⟨hsm.congr (fun z hz ↦ hEq z.1 hz.1 z.2), fun n hn t ht w hw y ↦ ?_⟩
      have hfun : (fun x ↦ iteratedDerivWithin n (fun s' ↦ PiF a' b' l₁ l₂ s' x) (Icc a b) t) =
          fun x ↦ iteratedDerivWithin n (fun s' ↦
            (vS N l₁ (Xt s') (P.g l₁ ga s') Mt x 0 + ε * vC N l₁ (Xt s') (P.g l₁ gb s') Mt x 0) *
                (pd 0 (Q.g l₂ ha s') x + σ * (Q.g l₂ hb s' x * (N * l₂ * pd 0 (Xt s') x))) +
              (vS N l₁ (Xt s') (P.g l₁ ga s') Mt x 1 + ε * vC N l₁ (Xt s') (P.g l₁ gb s') Mt x 1) *
                (pd 1 (Q.g l₂ ha s') x + σ * (Q.g l₂ hb s' x * (N * l₂ * pd 1 (Xt s') x))))
                  (Icc a b) t := by
        funext x; exact iteratedDerivWithin_congr (fun s' hs' ↦ hEq s' hs' x) ht
      rw [hfun]
      exact (hrow n hn t ht w hw y).trans (le_of_eq (by simp only [hcb, hκ]; ring))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact key 0 1 (-1) (by norm_num) (fun s' hs' k x ↦ (hUW s' hs' k x).1) 0 1 (-1) (by norm_num)
        (fun s' k x ↦ by rw [hVg0]; ring)
    · exact key 0 1 (-1) (by norm_num) (fun s' hs' k x ↦ (hUW s' hs' k x).1) 1 0 1 (by norm_num)
        (fun s' k x ↦ by rw [hVg1]; ring)
    · exact key 1 0 1 (by norm_num) (fun s' hs' k x ↦ (hUW s' hs' k x).2) 0 1 (-1) (by norm_num)
        (fun s' k x ↦ by rw [hVg0]; ring)
    · exact key 1 0 1 (by norm_num) (fun s' hs' k x ↦ (hUW s' hs' k x).2) 1 0 1 (by norm_num)
        (fun s' k x ↦ by rw [hVg1]; ring)
  set α1 : ℕ → ℕ → ℝ := fun l₁ l₂ ↦ (if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) +
    (if ((l₁ : ℤ) - l₂).natAbs = l then (((l₁ : ℤ) - l₂).sign : ℝ) / 2 else 0) with hα1
  set α2 : ℕ → ℕ → ℝ := fun l₁ l₂ ↦ (if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) -
    (if ((l₁ : ℤ) - l₂).natAbs = l then (((l₁ : ℤ) - l₂).sign : ℝ) / 2 else 0) with hα2
  set β1 : ℕ → ℕ → ℝ := fun l₁ l₂ ↦ (if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) +
    (if ((l₁ : ℤ) - l₂).natAbs = l then (1 : ℝ) / 2 else 0) with hβ1
  set β2 : ℕ → ℕ → ℝ := fun l₁ l₂ ↦ -((if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) -
    (if ((l₁ : ℤ) - l₂).natAbs = l then (1 : ℝ) / 2 else 0)) with hβ2
  set E : ℕ → ℕ → ℝ → R2 → ℝ := fun l₁ l₂ s' x ↦
    if s = 0 then α1 l₁ l₂ * PiF 0 1 l₁ l₂ s' x + α2 l₁ l₂ * PiF 1 0 l₁ l₂ s' x
    else β1 l₁ l₂ * PiF 1 1 l₁ l₂ s' x + β2 l₁ l₂ * PiF 0 0 l₁ l₂ s' x with hEdef
  have hwt : ∀ l₁ l₂, |α1 l₁ l₂| ≤ 1 ∧ |α2 l₁ l₂| ≤ 1 ∧ |β1 l₁ l₂| ≤ 1 ∧ |β2 l₁ l₂| ≤ 1 := by
    intro l₁ l₂
    have hσ := abs_int_sign_le_one ((l₁ : ℤ) - l₂)
    obtain ⟨w1, w2⟩ := abs_product_to_sum_weights_le (l₁ + l₂ = l)
        (((l₁ : ℤ) - l₂).natAbs = l) _ hσ
    obtain ⟨w3, w4⟩ := abs_product_to_sum_weights_le (l₁ + l₂ = l)
        (((l₁ : ℤ) - l₂).natAbs = l) 1 (by norm_num)
    refine ⟨w1, w2, w3, ?_⟩
    simp only [hβ2]; rw [abs_neg]; exact w4
  have hexp : ∀ s' x, D.g l s s' x = if l ≤ P.L + Q.L then
      ∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1), E l₁ l₂ s' x else 0 := by
    intro s' x
    have hUL : (uMpres Mt Xt N P 0).L = P.L := rfl
    have hVL : (presGrad Xt N 0 Q).L = Q.L := rfl
    rw [hDdef, pres_dot_coef_eq _ _ rfl rfl s' l s x, hUL, hVL]
    by_cases hl : l ≤ P.L + Q.L
    · rw [ite_eq_left hl, ite_eq_left hl]
      refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
      by_cases hs : s = 0
      · simp only [hEdef, hα1, hα2, hPiF, ite_eq_left hs]; split_ifs <;> ring
      · simp only [hEdef, hβ1, hβ2, hPiF, ite_eq_right hs]; split_ifs <;> ring
    · rw [ite_eq_right hl, ite_eq_right hl]
  by_cases hl : l ≤ P.L + Q.L
  swap
  · have hz : D.g l s = fun _ _ ↦ 0 := by funext s' x; rw [hexp s' x, ite_eq_right hl]
    rw [hz]
    refine ⟨contDiffOn_const, fun n _ t _ ↦ ?_⟩
    have h0 : (fun _ : R2 ↦ iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) t) =
        fun _ ↦ 0 := by
      norm_num
    rw [h0, Analysis.cnorm_zero]
    exact bot_le
  have hfunD : D.g l s = fun s' x ↦ ∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1),
      E l₁ l₂ s' x := by
    funext s' x; rw [hexp s' x, ite_eq_left hl]
  rw [hfunD]
  obtain ⟨hsm, hcn⟩ := timeRows_slotSum_of_products hab PiF hPL hQL cb hcb0 hlam1 hPi s α1 α2
      β1 β2 hwt E hEdef
  refine ⟨hsm, fun n hn t ht ↦ (hcn n hn t ht).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))⟩
  simp only [hcb]; ring

/-- The coefficient of slot `s` and harmonic `l` of the frozen velocity presentation `uFrPres ξ P m`
is that of `P` times `(l ξ)^⊥_m / |l ξ|²`. -/
theorem timeRows_uFrPres_aux_env (ξ : ℝ → R2) (P : Analysis.Pres) (m : Fin 2) (l : ℕ) (s : Fin 2)
    (t : ℝ) (x : R2) :
    (uFrPres ξ P m).g l s t x = P.g l s t x * (perp ((l : ℝ) • ξ t) m / ‖(l : ℝ) • ξ t‖ ^ 2) := by
  fin_cases s <;> simp [uFrPres, requad, Fin.sum_univ_two, mul_div_assoc]

/-- The frozen velocity factor is homogeneous of degree minus one:
`(l v)^⊥_m / |l v|² = l⁻¹ v^⊥_m / |v|²`. -/
theorem timeRows_uFrPres_aux_homog (v : R2) (m : Fin 2) (l : ℕ) :
    perp ((l : ℝ) • v) m / ‖(l : ℝ) • v‖ ^ 2 = (l : ℝ)⁻¹ * (perp v m / ‖v‖ ^ 2) := by
  have hperp : perp ((l : ℝ) • v) m = (l : ℝ) * perp v m := by
    fin_cases m <;> simp [perp, e, smul_eq_mul]
  rw [hperp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg l), mul_pow]
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl; simp
  · have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
    by_cases hv : ‖v‖ = 0
    · simp [hv]
    · field_simp

end Layer
end BoussinesqBlowup
