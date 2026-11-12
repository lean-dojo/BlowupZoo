/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.SolutionConstruction.LayerRows.JunkRatio.SegmentRows

/-!
# The older layer sums of the background rows

We bound the terms of the background time data of `timeReg_bgTimeData_ring`: one older-layer term
(`timeReg_bgTimeData_ring_s_tr_1_aux_termRD`), the node sums
(`timeReg_bgTimeData_ring_s_tr_1_aux_nodeSum`) and the constant terms
(`timeReg_bgTimeData_ring_s_tr_1_aux_constW`). The sum over the older layers along the tower is at
most half the target (`timeReg_bgTimeData_ring_s_tr_1_aux_olderHalfD`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- Arithmetic bound of one older-layer term of the background rows. -/
private theorem timeReg_bgTimeData_ring_s_tr_1_aux_termRY
    (Λ lam Nl Np NM P g cg β Elp E Cf Kl Km K₀ K' Lf Jl Mν Y Λnd : ℝ) (p k q i : ℕ)
    (hΛ : 100 ≤ Λ) (hlam1 : 1 ≤ lam) (hlam : 2 * lam ≤ Λ) (hNl : Nl = Real.exp lam)
    (hNp0 : 0 ≤ Np) (hNp : Np ^ 2 ≤ Nl) (hNM : Nl ≤ NM) (hP : NM ≤ P)
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 80) (hcg : 0 ≤ cg) (hg : g = lam ^ cg) (hgN : g ≤ Nl ^ (β / 4))
    (hElp : 1 ≤ Elp) (hX : Elp ≤ E)
    (hJl : 0 ≤ Jl) (hCfN : Cf * lam ^ Cf ≤ Jl * NM ^ (1 / 5 : ℝ))
    (hKlm : Kl ≤ Km) (hKm1 : 1 ≤ Km) (hK : 1 ≤ K₀) (hK' : 1 ≤ K')
    (hLf0 : 0 ≤ Lf) (hLf : Lf ≤ K₀ * (Kl * lam ^ (4 * cg + Elp) * Np ^ 3))
    (hMν0 : 0 ≤ Mν) (hMν : Mν ≤ Nl * Real.sqrt g)
    (hY0 : 0 ≤ Y) (hYN : Y * Nl ≤ 1) (hΛnd0 : 0 ≤ Λnd)
    (hΛnd : Λnd ≤ 1 / 4 * K' * (Km * Λ ^ E * NM ^ 3))
    (hpi : p ≤ i) :
    Cf * lam ^ Cf * Lf ^ p * Mν * Nl ^ (-1 + β) * Nl ^ ((p + k + q : ℕ) : ℝ) * Y ^ q *
      Λnd ^ (i - p) ≤
      Jl * (NM ^ (-(1 / 2 : ℝ)) *
        (P ^ (k + 1) * (1 / 2 * max K₀ K' * (Km * Λ ^ E * NM ^ 3)) ^ i)) := by
  have hlam0 : 0 < lam := by linarith
  have hΛ1 : 1 ≤ Λ := by linarith
  have hNlpos : 0 < Nl := by rw [hNl]; exact Real.exp_pos _
  have hNl1 : 1 ≤ Nl := by rw [hNl]; exact Real.one_le_exp (by linarith)
  have hNM0 : 0 < NM := hNlpos.trans_le hNM
  have hNM1 : 1 ≤ NM := hNl1.trans hNM
  have hP0 : 0 ≤ P := hNM0.le.trans hP
  have hKm0 : 0 ≤ Km := by linarith
  have hK0 : 0 ≤ K₀ := by linarith
  have hK'0 : 0 ≤ K' := by linarith
  have hg1 : 1 ≤ g := by rw [hg]; exact Real.one_le_rpow hlam1 hcg
  have hg0 : 0 ≤ g := by linarith
  have hNr : ∀ r : ℝ, Nl ^ r = Real.exp (lam * r) := fun r ↦ by rw [hNl, Real.exp_mul]
  have hNp' : Np ≤ Real.exp (lam / 2) := by
    have h2 : Real.exp lam = Real.exp (lam / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hNl, h2] at hNp
    exact (pow_le_pow_iff_left₀ hNp0 (Real.exp_pos _).le (by norm_num)).1 hNp
  have hNp3 : Np ^ 3 ≤ Real.exp (lam * (3 / 2)) := by
    calc Np ^ 3 ≤ Real.exp (lam / 2) ^ 3 := pow_le_pow_left₀ hNp0 hNp' 3
      _ = Real.exp (lam * (3 / 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hD : 0 < (2 : ℝ) ^ Elp := Real.rpow_pos_of_pos (by norm_num) _
  have hD1 : (2 : ℝ) ≤ (2 : ℝ) ^ Elp := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (2 : ℝ) ^ Elp := Real.rpow_le_rpow_of_exponent_le (by norm_num) hElp
  have hsplit : lam ^ (4 * cg + Elp) = g ^ 4 * lam ^ Elp := by
    rw [Real.rpow_add hlam0, hg, ← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]; ring_nf
  have hlamE : lam ^ Elp ≤ Λ ^ E / (2 : ℝ) ^ Elp := by
    have h1 : lam ^ Elp ≤ (Λ / 2) ^ Elp := Real.rpow_le_rpow hlam0.le (by linarith) (by linarith)
    rw [Real.div_rpow (by linarith) (by norm_num)] at h1
    exact h1.trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hΛ1 hX) hD.le)
  have hg4 : g ^ 4 ≤ Real.exp (lam * β) := by
    calc g ^ 4 ≤ (Nl ^ (β / 4)) ^ 4 := pow_le_pow_left₀ hg0 hgN 4
      _ = Nl ^ β := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNlpos.le]; norm_num
      _ = Real.exp (lam * β) := hNr β
  set V : ℝ := Km * Λ ^ E with hV
  set M : ℝ := max K₀ K' with hM
  have hMK : K₀ ≤ M := le_max_left _ _
  have hMK' : K' ≤ M := le_max_right _ _
  set B : ℝ := K₀ * V * ((2 : ℝ) ^ Elp)⁻¹ * Real.exp (lam * (β + 3 / 2)) with hB
  have hLfB : Lf ≤ B := by
    calc Lf ≤ K₀ * (Kl * lam ^ (4 * cg + Elp) * Np ^ 3) := hLf
      _ = K₀ * Kl * (g ^ 4 * lam ^ Elp) * Np ^ 3 := by rw [hsplit]; ring
      _ ≤ K₀ * Km * (Real.exp (lam * β) * (Λ ^ E / (2 : ℝ) ^ Elp)) *
          Real.exp (lam * (3 / 2)) := by gcongr
      _ = B := by
          rw [hB, hV, show lam * (β + 3 / 2) = lam * β + lam * (3 / 2) by ring,
              Real.exp_add, div_eq_mul_inv]; ring
  have hLfp : Lf ^ p ≤ B ^ p := pow_le_pow_left₀ hLf0 hLfB p
  have hθ : Nl ^ (-1 + β) = Real.exp (lam * (-1 + β)) := hNr _
  have hMνθ : Mν * Nl ^ (-1 + β) ≤ Real.exp (lam * (β + β / 4)) := by
    have hsqrt : Real.sqrt g ≤ g := by
      calc Real.sqrt g ≤ Real.sqrt (g ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hg1 (by norm_num))
        _ = g := Real.sqrt_sq hg0
    have hMb : Mν ≤ Real.exp (lam * (1 + β / 4)) := by
      calc Mν ≤ Nl * Real.sqrt g := hMν
        _ ≤ Nl * g := mul_le_mul_of_nonneg_left hsqrt hNlpos.le
        _ ≤ Nl * Nl ^ (β / 4) := mul_le_mul_of_nonneg_left hgN hNlpos.le
        _ = Real.exp (lam * (1 + β / 4)) := by rw [hNr, hNl, ← Real.exp_add]; congr 1; ring
    calc Mν * Nl ^ (-1 + β) ≤ Real.exp (lam * (1 + β / 4)) * Nl ^ (-1 + β) :=
          mul_le_mul_of_nonneg_right hMb (Real.rpow_nonneg hNlpos.le _)
      _ = Real.exp (lam * (β + β / 4)) := by rw [hθ, ← Real.exp_add]; congr 1; ring
  have hNsplit : Nl ^ ((p + k + q : ℕ) : ℝ) * Y ^ q ≤ Real.exp (lam * (p : ℝ)) * P ^ k := by
    have hNk : Nl ^ k ≤ P ^ k := pow_le_pow_left₀ hNlpos.le (hNM.trans hP) k
    have hYq : (Y * Nl) ^ q ≤ 1 := pow_le_one₀ (mul_nonneg hY0 hNlpos.le) hYN
    have e1 : Nl ^ ((p + k + q : ℕ) : ℝ) * Y ^ q =
        Real.exp (lam * (p : ℝ)) * Nl ^ k * (Y * Nl) ^ q := by
      rw [Real.rpow_natCast, pow_add, pow_add, ← Real.rpow_natCast Nl p, hNr, mul_pow]; ring
    rw [e1]
    calc Real.exp (lam * (p : ℝ)) * Nl ^ k * (Y * Nl) ^ q ≤
          Real.exp (lam * (p : ℝ)) * P ^ k * 1 := by
          gcongr
      _ = Real.exp (lam * (p : ℝ)) * P ^ k := mul_one _
  have hΛp : Λnd ^ (i - p) ≤ (1 / 4 * K' * (V * NM ^ 3)) ^ (i - p) := by
    exact pow_le_pow_left₀ hΛnd0 hΛnd _
  have h1 : Cf * lam ^ Cf * Lf ^ p * Mν * Nl ^ (-1 + β) * Nl ^ ((p + k + q : ℕ) : ℝ) * Y ^ q *
      Λnd ^ (i - p) ≤
      (Jl * NM ^ (1 / 5 : ℝ)) * B ^ p * Real.exp (lam * (β + β / 4)) *
        (Real.exp (lam * (p : ℝ)) * P ^ k) *
        (1 / 4 * K' * (V * NM ^ 3)) ^ (i - p) := by
    calc Cf * lam ^ Cf * Lf ^ p * Mν * Nl ^ (-1 + β) * Nl ^ ((p + k + q : ℕ) : ℝ) * Y ^
          q * Λnd ^ (i - p)
        = Cf * lam ^ Cf * Lf ^ p * (Mν * Nl ^ (-1 + β)) * (Nl ^ ((p + k + q : ℕ) : ℝ) * Y ^ q) *
          Λnd ^ (i - p) := by ring
      _ ≤ (Jl * NM ^ (1 / 5 : ℝ)) * B ^ p * Real.exp (lam * (β + β / 4)) *
          (Real.exp (lam * (p : ℝ)) * P ^ k) *
          (1 / 4 * K' * (V * NM ^ 3)) ^ (i - p) := by gcongr
  refine h1.trans ?_
  have hBp : B ^ p = (K₀ * V) ^ p * (((2 : ℝ) ^ Elp)⁻¹) ^ p * Real.exp (lam * (β + 3 / 2)) ^ p := by
    rw [hB]; ring
  have hfree : (1 / 4 * K' * (V * NM ^ 3)) ^ (i - p) = (K' * V) ^ (i - p) * ((4 : ℝ)⁻¹) ^ (i - p) *
      (NM ^ 3) ^ (i - p) := by ring
  have hKV : (K₀ * V) ^ p * (K' * V) ^ (i - p) ≤ (M * V) ^ i := by
    calc (K₀ * V) ^ p * (K' * V) ^ (i - p) ≤ (M * V) ^ p * (M * V) ^ (i - p) := by gcongr
      _ = (M * V) ^ i := by rw [← pow_add, Nat.add_sub_cancel' hpi]
  have htwo : (((2 : ℝ) ^ Elp)⁻¹) ^ p * ((4 : ℝ)⁻¹) ^ (i - p) ≤ ((2 : ℝ)⁻¹) ^ i := by
    have h2 : (((2 : ℝ) ^ Elp)⁻¹) ^ p ≤ ((2 : ℝ)⁻¹) ^ p :=
      pow_le_pow_left₀ (inv_nonneg.2 hD.le) (inv_anti₀ (by norm_num) hD1) p
    have h4 : ((4 : ℝ)⁻¹) ^ (i - p) ≤ ((2 : ℝ)⁻¹) ^ (i - p) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc (((2 : ℝ) ^ Elp)⁻¹) ^ p * ((4 : ℝ)⁻¹) ^ (i - p) ≤
          ((2 : ℝ)⁻¹) ^ p * ((2 : ℝ)⁻¹) ^ (i - p) :=
          mul_le_mul h2 h4 (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)
      _ = ((2 : ℝ)⁻¹) ^ i := by rw [← pow_add, Nat.add_sub_cancel' hpi]
  have hexp_eq : Real.exp (lam * (β + 3 / 2)) ^ p * Real.exp (lam * (β + β / 4)) *
      Real.exp (lam * (p : ℝ)) =
      Real.exp (lam * ((β + 3 / 2) * p + (β + β / 4) + p)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hT : (β + 3 / 2) * (p : ℝ) + (β + β / 4) + p + 1 / 5 + 1 / 2 ≤ 1 + 3 * (p : ℝ) := by
    have hp0 : (0 : ℝ) ≤ p := by positivity
    have hβp : β * (p : ℝ) ≤ 1 / 80 * (p : ℝ) := mul_le_mul_of_nonneg_right hβ hp0
    have e1 : (β + 3 / 2) * (p : ℝ) = β * p + 3 / 2 * p := by ring
    rw [e1]; linarith
  have hkey : NM ^ (1 / 5 : ℝ) * Real.exp (lam * ((β + 3 / 2) * p + (β + β / 4) + p)) *
      (NM ^ 3) ^ (i - p) ≤
      NM ^ (-(1 / 2 : ℝ)) * P * (NM ^ 3) ^ i := by
    have hposE : 0 ≤ (β + 3 / 2) * (p : ℝ) + (β + β / 4) + p := by positivity
    have hNlNM : Real.exp (lam * ((β + 3 / 2) * p + (β + β / 4) + p)) ≤
        NM ^ ((β + 3 / 2) * (p : ℝ) + (β + β / 4) + p) := by
      rw [← hNr]; exact Real.rpow_le_rpow hNlpos.le hNM hposE
    have h3 : (NM ^ 3) ^ (i - p) = NM ^ (3 * ((i - p : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hNM0.le]; norm_num
    have h3i : (NM ^ 3) ^ i = NM ^ (3 * (i : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hNM0.le]; norm_num
    have hip : ((i - p : ℕ) : ℝ) = (i : ℝ) - p := by rw [Nat.cast_sub hpi]
    calc NM ^ (1 / 5 : ℝ) * Real.exp (lam * ((β + 3 / 2) * p + (β + β / 4) + p)) *
          (NM ^ 3) ^ (i - p)
        ≤ NM ^ (1 / 5 : ℝ) * NM ^ ((β + 3 / 2) * (p : ℝ) + (β + β / 4) + p) *
          (NM ^ 3) ^ (i - p) := by
          gcongr
      _ = NM ^ (1 / 5 + ((β + 3 / 2) * (p : ℝ) + (β + β / 4) + p) + 3 * ((i - p : ℕ) : ℝ)) := by
          rw [h3, ← Real.rpow_add hNM0, ← Real.rpow_add hNM0]
      _ ≤ NM ^ (-(1 / 2 : ℝ) + 1 + 3 * (i : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le hNM1 ?_
          rw [hip]; linarith
      _ = NM ^ (-(1 / 2 : ℝ)) * NM * (NM ^ 3) ^ i := by
          rw [h3i, Real.rpow_add hNM0, Real.rpow_add hNM0, Real.rpow_one]
      _ ≤ NM ^ (-(1 / 2 : ℝ)) * P * (NM ^ 3) ^ i := by gcongr
  have hunit : (1 / 2 * max K₀ K' * (Km * Λ ^ E * NM ^ 3)) ^ i =
      (M * V) ^ i * ((2 : ℝ)⁻¹) ^ i * (NM ^ 3) ^ i := by
    ring
  calc (Jl * NM ^ (1 / 5 : ℝ)) * B ^ p * Real.exp (lam * (β + β / 4)) *
        (Real.exp (lam * (p : ℝ)) * P ^ k) *
        (1 / 4 * K' * (V * NM ^ 3)) ^ (i - p)
      = Jl * P ^ k * ((K₀ * V) ^ p * (K' * V) ^ (i - p)) *
        ((((2 : ℝ) ^ Elp)⁻¹) ^ p * ((4 : ℝ)⁻¹) ^ (i - p)) *
          (NM ^ (1 / 5 : ℝ) * (Real.exp (lam * (β + 3 / 2)) ^ p * Real.exp (lam * (β + β / 4)) *
            Real.exp (lam * (p : ℝ))) *
            (NM ^ 3) ^ (i - p)) := by rw [hBp, hfree]; ring
    _ ≤ Jl * P ^ k * (M * V) ^ i * ((2 : ℝ)⁻¹) ^ i * (NM ^ (-(1 / 2 : ℝ)) * P * (NM ^ 3) ^ i) := by
        rw [hexp_eq]
        have ha : 0 ≤ Jl * P ^ k := mul_nonneg hJl (pow_nonneg hP0 _)
        have hc : 0 ≤ (((2 : ℝ) ^ Elp)⁻¹) ^ p * ((4 : ℝ)⁻¹) ^ (i - p) := by positivity
        have hd : 0 ≤ NM ^ (1 / 5 : ℝ) * Real.exp (lam * ((β + 3 / 2) * p + (β + β / 4) + p)) *
            (NM ^ 3) ^ (i - p) := by positivity
        have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hKV ha) htwo hc (by positivity))
            hkey hd (by positivity)
        simpa [mul_assoc] using this
    _ = Jl * (NM ^ (-(1 / 2 : ℝ)) *
        (P ^ (k + 1) * (1 / 2 * max K₀ K' * (Km * Λ ^ E * NM ^ 3)) ^ i)) := by
        ring

/-- A triangular sum of a nonnegative sequence is at most `(i + 1)` times its partial sum. -/
private theorem timeReg_bgTimeData_ring_s_tr_1_aux_triSumW (f : ℕ → ℝ)
    (hf : ∀ j, 0 ≤ f j) (i k Kj : ℕ)
    (hK : k + i < Kj) :
    f (i + k) + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p), f (p + k + q) ≤
      ((i : ℝ) + 1) * ∑ j ∈ Finset.range Kj, f j := by
  have htop : f (i + k) ≤ ∑ j ∈ Finset.range Kj, f j :=
    Finset.single_le_sum (f := f) (fun j _ ↦ hf j) (Finset.mem_range.2 (by omega))
  have hinner : ∀ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p), f (p + k + q) ≤
      ∑ j ∈ Finset.range Kj, f j := by
    intro p hp
    have hp' := Finset.mem_range.1 hp
    rw [show ∑ q ∈ Finset.Icc 1 (i - p), f (p + k + q) =
        ∑ j ∈ (Finset.Icc 1 (i - p)).map (addLeftEmbedding (p + k)), f j by
      rw [Finset.sum_map]; rfl]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ hf j)
    intro j hj
    rw [Finset.mem_map] at hj
    obtain ⟨q, hq, rfl⟩ := hj
    have hq' := Finset.mem_Icc.1 hq
    simp only [addLeftEmbedding_apply, Finset.mem_range]
    omega
  calc f (i + k) + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p), f (p + k + q)
      ≤ ∑ j ∈ Finset.range Kj, f j + ∑ _ ∈ Finset.range i, ∑ j ∈ Finset.range Kj, f j :=
        add_le_add htop (Finset.sum_le_sum hinner)
    _ = ((i : ℝ) + 1) * ∑ j ∈ Finset.range Kj, f j := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- `Y Λ^s ≤ (4 Kn U)^s Y + 2^s` under the support condition. -/
private theorem timeReg_bgTimeData_ring_s_tr_1_aux_nodeFactor (Λ U S Kn Y y : ℝ)
    (s : ℕ) (hKn : 1 ≤ Kn)
    (hU0 : 0 ≤ U) (hS0 : 0 ≤ S)
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 2 * Kn * (U + S)) (hY0 : 0 ≤ Y) (hYy : Y ≤ y)
    (hsupp : y * (2 * Kn * S) ^ s ≤ 1) :
    Y * Λ ^ s ≤ (4 * Kn * U) ^ s * Y + (2 : ℝ) ^ s := by
  have hmax : U + S ≤ 2 * max U S := by grind
  have hle' : 2 * Kn * (U + S) ≤ 4 * Kn * max U S := by nlinarith
  have h1 : Λ ^ s ≤ (4 * Kn * max U S) ^ s := pow_le_pow_left₀ hΛ0 (hΛ.trans hle') _
  have h2 : (4 * Kn * max U S) ^ s ≤ (4 * Kn * U) ^ s + (4 * Kn * S) ^ s := by
    rcases le_total U S with h | h
    · rw [max_eq_right h]; have : 0 ≤ (4 * Kn * U) ^ s := by positivity
      linarith
    · rw [max_eq_left h]; have : 0 ≤ (4 * Kn * S) ^ s := by positivity
      linarith
  have hSs : Y * (4 * Kn * S) ^ s ≤ (2 : ℝ) ^ s := by
    have e : (4 * Kn * S) ^ s = (2 : ℝ) ^ s * (2 * Kn * S) ^ s := by rw [← mul_pow]; ring
    rw [e]
    calc Y * ((2 : ℝ) ^ s * (2 * Kn * S) ^ s) = (2 : ℝ) ^ s * (Y * (2 * Kn * S) ^ s) := by ring
      _ ≤ (2 : ℝ) ^ s * (y * (2 * Kn * S) ^ s) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYy (by positivity))
              (by positivity)
      _ ≤ (2 : ℝ) ^ s * 1 := mul_le_mul_of_nonneg_left hsupp (by positivity)
      _ = (2 : ℝ) ^ s := mul_one _
  calc Y * Λ ^ s ≤ Y * ((4 * Kn * U) ^ s + (4 * Kn * S) ^ s) := mul_le_mul_of_nonneg_left
        (h1.trans h2) hY0
    _ = (4 * Kn * U) ^ s * Y + Y * (4 * Kn * S) ^ s := by ring
    _ ≤ (4 * Kn * U) ^ s * Y + (2 : ℝ) ^ s := by linarith

/-- Bound of the node sums of the background rows. -/
private theorem timeReg_bgTimeData_ring_s_tr_1_aux_nodeSum (f : ℕ → ℕ → ℝ)
    (F Λ U S Kn Y y : ℝ) (i n : ℕ)
    (hfF : ∀ p q, p < i → q ∈ Finset.Icc 1 (i - p) → f p q ≤ F) (hF0 : 0 ≤ F)
    (hKn : 1 ≤ Kn) (hU1 : 1 ≤ U) (hS0 : 0 ≤ S) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 2 * Kn * (U + S))
    (hY0 : 0 ≤ Y) (hYy : Y ≤ y) (hy1 : y ≤ 1)
    (hsupp : ∀ s, 1 ≤ s → s ≤ n → y * (2 * Kn * S) ^ s ≤ 1) (hin : i ≤ n) :
    ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p), f p q * Y ^ q * Λ ^ (i - p) ≤
      (i : ℝ) * i * F * ((4 * Kn * U) ^ i * Y + (2 : ℝ) ^ i) := by
  have hY1 : Y ≤ 1 := hYy.trans hy1
  have h4KU : 1 ≤ 4 * Kn * U := by nlinarith
  have hterm : ∀ p ∈ Finset.range i, ∀ q ∈ Finset.Icc 1 (i - p),
      f p q * Y ^ q * Λ ^ (i - p) ≤ F * ((4 * Kn * U) ^ i * Y + (2 : ℝ) ^ i) := by
    intro p hp q hq
    have hp' := Finset.mem_range.1 hp
    obtain ⟨hq1, hqi⟩ := Finset.mem_Icc.1 hq
    have hYq : Y ^ q ≤ Y := by
      calc Y ^ q ≤ Y ^ 1 := pow_le_pow_of_le_one hY0 hY1 hq1
        _ = Y := pow_one _
    have hnode := timeReg_bgTimeData_ring_s_tr_1_aux_nodeFactor Λ U S Kn Y y (i - p) hKn
        (by linarith) hS0 hΛ0 hΛ hY0 hYy
      (hsupp (i - p) (by omega) (by omega))
    have hmono : (4 * Kn * U) ^ (i - p) * Y + (2 : ℝ) ^ (i - p) ≤ (4 * Kn * U) ^ i * Y +
        (2 : ℝ) ^ i := by
      have h1 : (4 * Kn * U) ^ (i - p) ≤ (4 * Kn * U) ^ i := pow_le_pow_right₀ h4KU (by omega)
      have h2 : (2 : ℝ) ^ (i - p) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    calc f p q * Y ^ q * Λ ^ (i - p) ≤ F * Y * Λ ^ (i - p) := by
          have := mul_le_mul (hfF p q hp' hq) hYq (pow_nonneg hY0 _) hF0
          exact mul_le_mul_of_nonneg_right this (pow_nonneg hΛ0 _)
      _ = F * (Y * Λ ^ (i - p)) := by ring
      _ ≤ F * ((4 * Kn * U) ^ (i - p) * Y + (2 : ℝ) ^ (i - p)) :=
        mul_le_mul_of_nonneg_left hnode hF0
      _ ≤ F * ((4 * Kn * U) ^ i * Y + (2 : ℝ) ^ i) := mul_le_mul_of_nonneg_left hmono hF0
  have hcard : ∀ p ∈ Finset.range i, ((Finset.Icc 1 (i - p)).card : ℝ) ≤ i := by norm_num
  have hG0 : 0 ≤ F * ((4 * Kn * U) ^ i * Y + (2 : ℝ) ^ i) := by positivity
  calc ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p), f p q * Y ^ q * Λ ^ (i - p)
      ≤ ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        F * ((4 * Kn * U) ^ i * Y + (2 : ℝ) ^ i) :=
        Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hterm p hp q hq
    _ = ∑ p ∈ Finset.range i,
        ((Finset.Icc 1 (i - p)).card : ℝ) * (F * ((4 * Kn * U) ^ i * Y + (2 : ℝ) ^ i)) := by
        norm_num
    _ ≤ ∑ p ∈ Finset.range i, (i : ℝ) * (F * ((4 * Kn * U) ^ i * Y + (2 : ℝ) ^ i)) :=
        Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (hcard p hp) hG0
    _ = (i : ℝ) * i * F * ((4 * Kn * U) ^ i * Y + (2 : ℝ) ^ i) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Numerical choice of the constant `K'`. -/
private theorem timeReg_bgTimeData_ring_s_tr_1_aux_numW (c n2 cX Xb Kn K' : ℝ) (n : ℕ) (hc : 1 ≤ c)
    (hn2 : 1 ≤ n2) (hcX : 1 ≤ cX)
    (hXb : 0 ≤ Xb) (hKn : 1 ≤ Kn)
    (hK' : 2 ^ 12 * (c * c) * (n2 * n2 * n2) * (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn ≤ K') :
    4 * (c * (2 * (c * (n2 * n2) * cX * (1 + Xb) ^ n) +
      n2 * (8 * Kn * (c * (n2 * n2) * cX * (1 + Xb) ^ n) +
      2 ^ n * (2 * (c * (n2 * n2) * cX * (1 + Xb) ^ n))))) + 2 * (2 * Xb + (8 * Kn +
        2 * 2 ^ n)) ≤ K' ∧
    8 * Kn ≤ K' ∧ 2 ≤ K' := by
  have hX1 : 1 ≤ 1 + Xb := by linarith
  have hXn : 1 ≤ (1 + Xb) ^ n := one_le_pow₀ hX1
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (c * c) * (n2 * n2 * n2) * (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn :=
    ⟨_, rfl⟩
  have hXn1 : (1 + Xb) ^ (n + 1) = (1 + Xb) ^ n * (1 + Xb) := pow_succ _ _
  have hn20 : 0 ≤ n2 := by linarith
  have hQ1 : 1 ≤ Q := by
    rw [hQ]
    refine one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hc)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn2 hn2) hn2)) (one_le_pow₀
        hX1)) h2n) hcX) hKn
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (c * c) * (n2 * n2) * cX * (1 + Xb) ^ n := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hPQ : P * (n2 * ((1 + Xb) * (2 ^ n * Kn))) = Q := by rw [hP, hQ, hXn1]; ring
  have hrest1 : 1 ≤ n2 * ((1 + Xb) * (2 ^ n * Kn)) :=
    one_le_mul_of_one_le_of_one_le hn2
      (one_le_mul_of_one_le_of_one_le hX1 (one_le_mul_of_one_le_of_one_le h2n hKn))
  have hPQ' : P ≤ Q := by rw [← hPQ]; exact le_mul_of_one_le_right hP0 hrest1
  have hPKn : P * (n2 * Kn) ≤ Q := by
    rw [← hPQ]
    refine mul_le_mul_of_nonneg_left ?_ hP0
    refine mul_le_mul_of_nonneg_left ?_ hn20
    calc Kn = 1 * (1 * Kn) := by ring
      _ ≤ (1 + Xb) * (2 ^ n * Kn) := by gcongr
  have hP2n : P * (n2 * 2 ^ n) ≤ Q := by
    rw [← hPQ]
    refine mul_le_mul_of_nonneg_left ?_ hP0
    refine mul_le_mul_of_nonneg_left ?_ hn20
    calc (2 : ℝ) ^ n = 1 * (2 ^ n * 1) := by ring
      _ ≤ (1 + Xb) * (2 ^ n * Kn) := by gcongr
  have hXbQ : Xb ≤ Q := by
    have : Xb ≤ 1 + Xb := by linarith
    refine this.trans ?_
    rw [hQ, hXn1]
    calc 1 + Xb = 1 * 1 * (1 * (1 + Xb)) * 1 * 1 * 1 := by ring
      _ ≤ c * c * (n2 * n2 * n2) * ((1 + Xb) ^ n * (1 + Xb)) * 2 ^ n * cX * Kn := by
          gcongr
          · exact one_le_mul_of_one_le_of_one_le hc hc
          · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn2 hn2) hn2
  have hKnQ : Kn ≤ Q := by
    rw [hQ]
    calc Kn = 1 * 1 * 1 * 1 * 1 * Kn := by ring
      _ ≤ c * c * (n2 * n2 * n2) * (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn := by
          gcongr
          · exact one_le_mul_of_one_le_of_one_le hc hc
          · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn2 hn2) hn2
          · exact one_le_pow₀ hX1
  have h2Q : (2 : ℝ) ^ n ≤ Q := by
    rw [hQ]
    calc (2 : ℝ) ^ n = 1 * 1 * 1 * 2 ^ n * 1 * 1 := by ring
      _ ≤ c * c * (n2 * n2 * n2) * (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn := by
          gcongr
          · exact one_le_mul_of_one_le_of_one_le hc hc
          · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn2 hn2) hn2
          · exact one_le_pow₀ hX1
  have hmainEq :
      4 * (c * (2 * (c * (n2 * n2) * cX * (1 + Xb) ^ n) +
        n2 * (8 * Kn * (c * (n2 * n2) * cX * (1 + Xb) ^ n) +
      2 ^ n * (2 * (c * (n2 * n2) * cX * (1 + Xb) ^ n))))) + 2 * (2 * Xb + (8 * Kn + 2 * 2 ^ n)) =
      8 * P + 32 * (P * (n2 * Kn)) + 8 * (P * (n2 * 2 ^ n)) + 4 * Xb + 16 * Kn + 4 * 2 ^ n := by
        rw [hP]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hmainEq]; linarith
  · linarith
  · linarith

set_option maxHeartbeats 1000000 in
-- 406837 heartbeats: 32 `linarith`, 20 `positivity`; 264-line proof, 32-line statement
/-- The constant terms of the background rows are at most half the target `K₄.P^(k+1) L^i`. -/
theorem timeReg_bgTimeData_ring_s_tr_1_aux_constW (n kmax k i : ℕ)
    (U S Kn Y y Λ L K' Xb B cX K4P : ℝ) (C0 CSt CΓ : ℕ → ℝ)
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hk : k ≤ kmax)
    (hC : ∀ j, 0 ≤ C0 j ∧ 0 ≤ CSt j ∧ 0 ≤ CΓ j) (hcX : 1 ≤ cX)
    (hCB : ∀ j, j < n + kmax + 3 → C0 j ≤ cX * B ∧ CSt j ≤ cX * B ∧ CΓ j ≤ cX * B) (hB1 : 1 ≤ B)
    (hBU : B ≤ U) (hU1 : 1 ≤ U)
    (hKn : 1 ≤ Kn) (hS0 : 0 ≤ S) (hΛ1 : 1 ≤ Λ) (hΛ : Λ ≤ 2 * Kn * (U + S)) (hY0 : 0 ≤ Y)
    (hYy : Y ≤ y) (hy1 : y ≤ 1)
    (hsupp : ∀ s, 1 ≤ s → s ≤ n → y * (2 * Kn * S) ^ s ≤ 1) (hYB : Y * B ≤ 1) (hXb : 0 ≤ Xb)
    (hL : 1 / 2 * K' * U ≤ L)
    (hK' : 2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
      (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn ≤ K') (hK4P : 1 ≤ K4P) :
    ((n : ℝ) + 3) ^ n *
      ((((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i) +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p) *
            Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i +
        ((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          C0 (k + q) * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i
        ≤ 1 / 2 * (K4P ^ (k + 1) * L ^ i) ∧
    ((n : ℝ) + 3) ^ n *
      ((((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
        ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i) +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
              ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) * Y ^ q * Λ ^
            (i - p)) * (max 1 Y) ^ i +
          (Xb + Y * Λ ^ i) +
        ((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          C0 (k + q) * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i
        ≤ 1 / 2 * (K4P ^ (k + 1) * L ^ i) := by
  set c : ℝ := ((n : ℝ) + 3) ^ n with hc
  have hc1 : 1 ≤ c := by rw [hc]; exact one_le_pow₀ (by linarith)
  have hc0 : 0 ≤ c := by linarith
  have hY1 : Y ≤ 1 := hYy.trans hy1
  have hmaxY : (max 1 Y) ^ i = 1 := by rw [max_eq_left hY1, one_pow]
  have hU0 : 0 ≤ U := by linarith
  have hXb1 : 1 ≤ 1 + Xb := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hin
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  set n2 : ℝ := ((n : ℝ) + 1) ^ 2 with hn2
  have hn21 : 1 ≤ n2 := by rw [hn2]; exact one_le_pow₀ hn1
  have hii : (i : ℝ) * i ≤ n2 := by rw [hn2]; nlinarith
  have hcXB0 : 0 ≤ cX * B := by positivity
  have hsumB : ∀ (C : ℕ → ℝ), (∀ j, j < n + kmax + 3 → C j ≤ cX * B) →
      ∀ j₀ p, j₀ + p < n + kmax + 3 → p ≤ n → ∑ q' ∈ Finset.range (p + 1), C (j₀ + q') ≤
        n2 * (cX * B) := by
    intro C hCB' j₀ p hj hp
    calc ∑ q' ∈ Finset.range (p + 1), C (j₀ + q') ≤ ∑ _ ∈ Finset.range (p + 1), cX * B :=
          Finset.sum_le_sum fun q' hq' ↦ hCB' _ (by have := Finset.mem_range.1 hq'; omega)
      _ = ((p : ℝ) + 1) * (cX * B) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ n2 * (cX * B) := by
          refine mul_le_mul_of_nonneg_right ?_ hcXB0
          have : (p : ℝ) ≤ n := by exact_mod_cast hp
          rw [hn2]; nlinarith
  have hsumB2 : ∀ (C : ℕ → ℝ), (∀ j, j < n + kmax + 3 → C j ≤ cX * B) →
      ∀ j₀ p, j₀ + p < n + kmax + 3 → p ≤ n → ∑ p' ∈ Finset.range (p + 1),
        ∑ q' ∈ Finset.range (p + 1 - p'), C (j₀ + q') ≤ n2 * n2 * (cX * B) := by
    intro C hCB' j₀ p hj hp
    have hp' : (p : ℝ) ≤ n := by exact_mod_cast hp
    calc ∑ p' ∈ Finset.range (p + 1), ∑ q' ∈ Finset.range (p + 1 - p'), C (j₀ + q')
        ≤ ∑ _ ∈ Finset.range (p + 1), n2 * (cX * B) := Finset.sum_le_sum fun p' _ ↦ by
          calc ∑ q' ∈ Finset.range (p + 1 - p'), C (j₀ + q') ≤
                ∑ _ ∈ Finset.range (p + 1 - p'), cX * B :=
                Finset.sum_le_sum fun q' hq' ↦ hCB' _ (by have := Finset.mem_range.1 hq'; omega)
            _ = ((p + 1 - p' : ℕ) : ℝ) * (cX * B) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ n2 * (cX * B) := by
                refine mul_le_mul_of_nonneg_right ?_ hcXB0
                have : ((p + 1 - p' : ℕ) : ℝ) ≤ (p : ℝ) + 1 := by
                  exact_mod_cast (by omega : p + 1 - p' ≤ p + 1)
                rw [hn2]; nlinarith
      _ = ((p : ℝ) + 1) * (n2 * (cX * B)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ n2 * (n2 * (cX * B)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [hn2]; nlinarith
      _ = n2 * n2 * (cX * B) := by ring
  set F₁ : ℝ := c * (n2 * n2) * cX * (1 + Xb) ^ n with hF₁
  set F : ℝ := F₁ * B with hF
  have hF₁1 : 1 ≤ F₁ := by
    rw [hF₁]
    exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1
      (one_le_mul_of_one_le_of_one_le hn21 hn21)) hcX) (one_le_pow₀ hXb1)
  have hF₁0 : 0 ≤ F₁ := by linarith
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hFY : F * Y ≤ F₁ := by rw [hF]; nlinarith
  have hXbp : ∀ p ≤ n, (1 + Xb) ^ p ≤ (1 + Xb) ^ n := fun p hp ↦ pow_le_pow_right₀ hXb1 hp
  have hcoef : ∀ (W : ℝ) (p : ℕ), p ≤ n → W ≤ n2 * n2 * (cX * B) → 0 ≤ W →
      c * W * (1 + Xb) ^ p ≤ F := by
    intro W p hp hW _
    rw [hF, hF₁]
    calc c * W * (1 + Xb) ^ p ≤ c * (n2 * n2 * (cX * B)) * (1 + Xb) ^ n :=
          mul_le_mul (mul_le_mul_of_nonneg_left hW hc0) (hXbp p hp) (by positivity) (by positivity)
      _ = c * (n2 * n2) * cX * (1 + Xb) ^ n * B := by ring
  have hn2le : ∀ W : ℝ, W ≤ n2 * (cX * B) → W ≤ n2 * n2 * (cX * B) := fun W hW ↦
    hW.trans
      (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n2 - 1)
           (mul_nonneg (by linarith : (0 : ℝ) ≤ n2) hcXB0)])
  have hΓtop : c * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i ≤ F :=
    hcoef _ i hin (hn2le _ (hsumB CΓ (fun j hj ↦ (hCB j hj).2.2) k i (by omega) hin))
      (Finset.sum_nonneg fun q' _ ↦ (hC _).2.2)
  have hΓin : ∀ p q, p < i → q ∈ Finset.Icc 1 (i - p) →
      c * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p ≤ F := by
    intro p q hp hq; obtain ⟨_, hqi⟩ := Finset.mem_Icc.1 hq
    exact hcoef _ p (by omega)
        (hn2le _ (hsumB CΓ (fun j hj ↦ (hCB j hj).2.2) (k + q) p (by omega) (by omega)))
      (Finset.sum_nonneg fun q' _ ↦ (hC _).2.2)
  have hStop : c * (∑ p' ∈ Finset.range (i + 1), ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) *
      (1 + Xb) ^ i ≤ F :=
    hcoef _ i hin (hsumB2 CSt (fun j hj ↦ (hCB j hj).2.1) k i (by omega) hin)
      (Finset.sum_nonneg fun p' _ ↦ Finset.sum_nonneg fun q' _ ↦ (hC _).2.1)
  have hSin : ∀ p q, p < i → q ∈ Finset.Icc 1 (i - p) →
      c * (∑ p' ∈ Finset.range (p + 1), ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) *
        (1 + Xb) ^ p ≤ F := by
    intro p q hp hq; obtain ⟨_, hqi⟩ := Finset.mem_Icc.1 hq
    exact hcoef _ p (by omega)
        (hsumB2 CSt (fun j hj ↦ (hCB j hj).2.1) (k + q) p (by omega) (by omega))
      (Finset.sum_nonneg fun p' _ ↦ Finset.sum_nonneg fun q' _ ↦ (hC _).2.1)
  have hcXBF : cX * B ≤ F := by
    rw [hF, hF₁]
    have h1 : 1 ≤ c * (n2 * n2) :=
      one_le_mul_of_one_le_of_one_le hc1 (one_le_mul_of_one_le_of_one_le hn21 hn21)
    have h2 : 1 ≤ (1 + Xb) ^ n := one_le_pow₀ hXb1
    calc cX * B = 1 * cX * 1 * B := by ring
      _ ≤ c * (n2 * n2) * cX * (1 + Xb) ^ n * B := by gcongr
  have hC0k : C0 k ≤ F := ((hCB k (by omega)).1).trans hcXBF
  have hC0in : ∀ p q, p < i → q ∈ Finset.Icc 1 (i - p) → C0 (k + q) ≤ F := by grind
  set G : ℝ := (4 * Kn * U) ^ i * Y + (2 : ℝ) ^ i with hG
  have hG0 : 0 ≤ G := by positivity
  have hNS := fun (f : ℕ → ℕ → ℝ) (_ : ∀ p q, 0 ≤ f p q) (hfF : ∀ p q, p < i →
      q ∈ Finset.Icc 1 (i - p) → f p q ≤ F) ↦
    timeReg_bgTimeData_ring_s_tr_1_aux_nodeSum f F Λ U S Kn Y y i n hfF hF0 hKn hU1 hS0
      (by linarith) hΛ hY0 hYy hy1 hsupp hin
  have hNΓ := hNS (fun p q ↦ c * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p)
    (fun p q ↦ by
      have := Finset.sum_nonneg (fun q' (_ : q' ∈ Finset.range (p + 1)) ↦
          (hC ((k + q) + q')).2.2); positivity) hΓin
  have hNSt :=
    hNS (fun p q ↦ c * (∑ p' ∈ Finset.range (p + 1),
        ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p)
    (fun p q ↦ by
      have := Finset.sum_nonneg (fun p' (_ : p' ∈ Finset.range (p + 1)) ↦
        Finset.sum_nonneg (fun q' (_ : q' ∈ Finset.range (p + 1 - p')) ↦ (hC ((k + q) + q')).2.1))
      positivity) hSin
  have hN0 := hNS (fun _ q ↦ C0 (k + q)) (fun _ q ↦ (hC _).1) hC0in
  have hvel : Y * Λ ^ i ≤ G := by
    rw [hG]; exact timeReg_bgTimeData_ring_s_tr_1_aux_nodeFactor Λ U S Kn Y y i hKn hU0 hS0
        (by linarith) hΛ hY0 hYy (hsupp i hi1 hin)
  have h2i : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hin
  have hFG : (i : ℝ) * i * F * G ≤ n2 * (F₁ * (4 * Kn * U) ^ i + F * 2 ^ n) := by
    have h1 : F * G = (4 * Kn * U) ^ i * (F * Y) + F * 2 ^ i := by rw [hG]; ring
    have h2 : F * G ≤ F₁ * (4 * Kn * U) ^ i + F * 2 ^ n := by
      rw [h1]
      have := mul_le_mul_of_nonneg_left hFY (show 0 ≤ (4 * Kn * U) ^ i by positivity)
      have := mul_le_mul_of_nonneg_left h2i hF0
      linarith
    have h3 : 0 ≤ F * G := mul_nonneg hF0 hG0
    calc (i : ℝ) * i * F * G = ((i : ℝ) * i) * (F * G) := by ring
      _ ≤ n2 * (F₁ * (4 * Kn * U) ^ i + F * 2 ^ n) := mul_le_mul hii h2 h3 (by linarith)
  obtain ⟨hnum, h8, hK'2⟩ :=
    timeReg_bgTimeData_ring_s_tr_1_aux_numW c n2 cX Xb Kn K' n hc1 hn21 hcX hXb hKn
    (by rw [hc, hn2]; exact hK')
  have hK'0 : 0 < K' := by linarith
  have hKU : K' ≤ K' * U := le_mul_of_one_le_right hK'0.le hU1
  have hL1 : 1 ≤ L := by linarith only [hKU, hL, hK'2]
  have hLK : K' ≤ 2 * L := by linarith only [hKU, hL]
  have hLi : L ≤ L ^ i := le_self_pow₀ hL1 (by omega)
  have hLi0 : 0 ≤ L ^ i := by positivity
  have hBK : B * K' ≤ 2 * L ^ i := by
    have h1 : B * K' ≤ U * K' := mul_le_mul_of_nonneg_right hBU hK'0.le
    have h2 : U * K' = K' * U := mul_comm _ _
    linarith only [h1, h2, hL, hLi]
  have hUK : (4 * Kn * U) ^ i * K' ≤ 8 * Kn * L ^ i := by
    have h1 : 4 * Kn * U * K' ≤ 8 * Kn * L := by
      have e : 4 * Kn * U * K' = 8 * Kn * (1 / 2 * K' * U) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_left hL (by positivity)
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have h2 : (4 * Kn * U) ^ i' ≤ L ^ i' := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have h3 : 4 * Kn * U * (8 * Kn) ≤ 4 * Kn * U * K' :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
      have h4 : 4 * Kn * U * (8 * Kn) ≤ L * (8 * Kn) := by linarith only [h3, h1]
      exact le_of_mul_le_mul_right h4 (by positivity)
    calc (4 * Kn * U) ^ (i' + 1) * K' = (4 * Kn * U) ^ i' * (4 * Kn * U * K') := by ring
      _ ≤ L ^ i' * (8 * Kn * L) := mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 8 * Kn * L ^ (i' + 1) := by ring
  have hFK : F * K' ≤ 2 * F₁ * L ^ i := by
    rw [hF]; calc F₁ * B * K' = F₁ * (B * K') := by ring
      _ ≤ F₁ * (2 * L ^ i) := mul_le_mul_of_nonneg_left hBK hF₁0
      _ = 2 * F₁ * L ^ i := by ring
  have hFUK : F₁ * (4 * Kn * U) ^ i * K' ≤ 8 * Kn * F₁ * L ^ i := by
    calc F₁ * (4 * Kn * U) ^ i * K' = F₁ * ((4 * Kn * U) ^ i * K') := by ring
      _ ≤ F₁ * (8 * Kn * L ^ i) := mul_le_mul_of_nonneg_left hUK hF₁0
      _ = 8 * Kn * F₁ * L ^ i := by ring
  set V : ℝ := c * (F + n2 * (F₁ * (4 * Kn * U) ^ i + F * 2 ^ n)) with hV
  have hpieceV : c * (F + (i : ℝ) * i * F * G) ≤ V := by
    rw [hV]; exact mul_le_mul_of_nonneg_left (by linarith [hFG]) hc0
  have hn2G : 0 ≤ n2 := by linarith
  have hVK : V * K' ≤ c * (2 * F₁ + n2 * (8 * Kn * F₁ + 2 ^ n * (2 * F₁))) * L ^ i := by
    rw [hV]
    have h2n : (0 : ℝ) ≤ 2 ^ n := by positivity
    have e1 : c * (F + n2 * (F₁ * (4 * Kn * U) ^ i + F * 2 ^ n)) * K' =
        c * (F * K' + n2 * (F₁ * (4 * Kn * U) ^ i * K' + 2 ^ n * (F * K'))) := by ring
    have e2 : c * (2 * F₁ + n2 * (8 * Kn * F₁ + 2 ^ n * (2 * F₁))) * L ^ i =
        c * (2 * F₁ * L ^ i + n2 * (8 * Kn * F₁ * L ^ i + 2 ^ n * (2 * F₁ * L ^ i))) := by ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    refine add_le_add hFK (mul_le_mul_of_nonneg_left
        (add_le_add hFUK (mul_le_mul_of_nonneg_left hFK h2n)) hn2G)
  have hF₁eq : F₁ = c * (n2 * n2) * cX * (1 + Xb) ^ n := hF₁
  have hnum' : 4 * (c * (2 * F₁ + n2 * (8 * Kn * F₁ + 2 ^ n * (2 * F₁)))) +
      2 * (2 * Xb + (8 * Kn + 2 * 2 ^ n)) ≤ K' := by
    linarith
  have hextra0 : 0 ≤ 2 * (2 * Xb + (8 * Kn + 2 * 2 ^ n)) := by positivity
  have hV2 : (V + V) * K' ≤ 1 / 2 * L ^ i * K' := by
    have h3 : (V + V) * K' = 2 * (V * K') := by ring
    have h4 : 4 * (c * (2 * F₁ + n2 * (8 * Kn * F₁ + 2 ^ n * (2 * F₁)))) ≤ K' := by
      linarith only [hnum', hextra0]
    have h5 := mul_le_mul_of_nonneg_right h4 hLi0
    have h6 : K' * L ^ i = L ^ i * K' := mul_comm _ _
    linarith only [h3, hVK, h5, h6]
  have hP1 : 1 ≤ K4P ^ (k + 1) := one_le_pow₀ hK4P
  refine ⟨?_, ?_⟩
  · rw [hmaxY, mul_one, mul_one]
    calc c * (c * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i +
            ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
              c * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p * Y ^
              q * Λ ^ (i - p)) +
          c * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            C0 (k + q) * Y ^ q * Λ ^ (i - p))
        ≤ c * (F + (i : ℝ) * i * F * G) + c * (F + (i : ℝ) * i * F * G) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add hΓtop hNΓ) hc0)
              (mul_le_mul_of_nonneg_left (add_le_add hC0k hN0) hc0)
      _ ≤ V + V := add_le_add hpieceV hpieceV
      _ ≤ 1 / 2 * L ^ i := le_of_mul_le_mul_right hV2 hK'0
      _ ≤ 1 / 2 * (K4P ^ (k + 1) * L ^ i) := by
          have := le_mul_of_one_le_left hLi0 hP1
          linarith only [this]
  · rw [hmaxY, mul_one, mul_one]
    have hGK : G * K' ≤ (8 * Kn + 2 * 2 ^ n) * L ^ i := by
      rw [hG]
      have h2n : (0 : ℝ) ≤ 2 ^ n := by positivity
      have a : (4 * Kn * U) ^ i * Y * K' ≤ 8 * Kn * L ^ i := by
        calc (4 * Kn * U) ^ i * Y * K' = ((4 * Kn * U) ^ i * K') * Y := by ring
          _ ≤ (8 * Kn * L ^ i) * 1 := mul_le_mul hUK hY1 hY0 (by positivity)
          _ = 8 * Kn * L ^ i := mul_one _
      have b : (2 : ℝ) ^ i * K' ≤ 2 * 2 ^ n * L ^ i := by
        calc (2 : ℝ) ^ i * K' ≤ 2 ^ n * (2 * L) := mul_le_mul h2i hLK hK'0.le h2n
          _ ≤ 2 ^ n * (2 * L ^ i) := mul_le_mul_of_nonneg_left (by linarith only [hLi]) h2n
          _ = 2 * 2 ^ n * L ^ i := by ring
      linarith only [a, b]
    have hXK : Xb * K' ≤ 2 * Xb * L ^ i := by
      have h1 := mul_le_mul_of_nonneg_left hLK hXb
      have h2 := mul_le_mul_of_nonneg_left hLi hXb
      linarith only [h1, h2]
    have hV3 : (V + (Xb + G) + V) * K' ≤ 1 / 2 * L ^ i * K' := by
      have e : (V + (Xb + G) + V) * K' = (V + V) * K' + (Xb * K' + G * K') := by ring
      rw [e]
      have e3 : (V + V) * K' = 2 * (V * K') := by ring
      have hsum : (V + V) * K' + (Xb * K' + G * K') ≤
          (2 * (c * (2 * F₁ + n2 * (8 * Kn * F₁ + 2 ^ n * (2 * F₁)))) +
            (2 * Xb + (8 * Kn + 2 * 2 ^ n))) * L ^ i := by
        have e4 : (2 * (c * (2 * F₁ + n2 * (8 * Kn * F₁ + 2 ^ n * (2 * F₁)))) +
            (2 * Xb + (8 * Kn + 2 * 2 ^ n))) * L ^ i =
            2 * (c * (2 * F₁ + n2 * (8 * Kn * F₁ + 2 ^ n * (2 * F₁))) * L ^ i) +
              (2 * Xb * L ^ i + (8 * Kn + 2 * 2 ^ n) * L ^ i) := by ring
        rw [e3, e4]; linarith only [hVK, hGK, hXK]
      have h4 : 2 * (2 * (c * (2 * F₁ + n2 * (8 * Kn * F₁ + 2 ^ n * (2 * F₁)))) +
          (2 * Xb + (8 * Kn + 2 * 2 ^ n))) ≤ K' := by
        linarith
      have h5 := mul_le_mul_of_nonneg_right h4 hLi0
      have h6 : K' * L ^ i = L ^ i * K' := mul_comm _ _
      linarith only [hsum, h5, h6]
    calc c * (c * (∑ p' ∈ Finset.range (i + 1), ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) *
        (1 + Xb) ^ i +
            ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
              c * (∑ p' ∈ Finset.range (p + 1),
                ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p * Y ^
              q * Λ ^ (i - p)) +
            (Xb + Y * Λ ^ i) +
          c * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            C0 (k + q) * Y ^ q * Λ ^ (i - p))
        ≤ c * (F + (i : ℝ) * i * F * G) + (Xb + G) + c * (F + (i : ℝ) * i * F * G) := by
          refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hStop hNSt) hc0)
              (by linarith [hvel]))
            (mul_le_mul_of_nonneg_left (add_le_add hC0k hN0) hc0)
      _ ≤ V + (Xb + G) + V := by linarith [hpieceV]
      _ ≤ 1 / 2 * L ^ i := le_of_mul_le_mul_right hV3 hK'0
      _ ≤ 1 / 2 * (K4P ^ (k + 1) * L ^ i) := by
          have := le_mul_of_one_le_left hLi0 hP1
          linarith only [this]

/-- Arithmetic comparisons of the logarithmic and amplitude terms with the rate `L`. -/
private theorem timeReg_bgTimeData_ring_s_pot_3_aux_AB (lg c E κ A Np Kreg J K K' : ℝ)
    (hlg : 1 ≤ lg) (hcE : 2 * c ≤ E) (hκ0 : 0 ≤ κ) (hκ : κ ≤ lg ^ c) (hA1 : 1 ≤ A) (hA : A ≤ lg ^ c)
    (hNp : 1 ≤ Np) (hKreg : 1 ≤ Kreg) (hJ : 0 ≤ J) (hK' : 16 ≤ K') :
    lg ^ c + Real.sqrt (κ * A) ≤ 1 / 2 * max K K' * ((1 + J) * (Kreg * lg ^ E * Np ^ 3)) ∧
    lg ^ c ≤ (1 / 2 * max K K' * ((1 + J) * (Kreg * lg ^ E * Np ^ 3))) / 4 ∧
    4 * (lg ^ c) ^ 2 ≤ 1 / 2 * max K K' * ((1 + J) * (Kreg * lg ^ E * Np ^ 3)) := by
  have hg0 : 0 ≤ lg ^ c := by linarith
  have hg2 : (lg ^ c) ^ 2 ≤ lg ^ E := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hlg (by push_cast; linarith)
  have hgg2 : lg ^ c ≤ (lg ^ c) ^ 2 := by nlinarith
  have hU : lg ^ E ≤ Kreg * lg ^ E * Np ^ 3 := by
    have h3 : 1 ≤ Np ^ 3 := one_le_pow₀ hNp
    calc lg ^ E = 1 * lg ^ E * 1 := by ring
      _ ≤ Kreg * lg ^ E * Np ^ 3 := by gcongr
  have hmax : 16 ≤ max K K' := hK'.trans (le_max_right _ _)
  have hL8 : 8 * (Kreg * lg ^ E * Np ^ 3) ≤
      1 / 2 * max K K' * ((1 + J) * (Kreg * lg ^ E * Np ^ 3)) := by
    have h1 : Kreg * lg ^ E * Np ^ 3 ≤ (1 + J) * (Kreg * lg ^ E * Np ^ 3) := by nlinarith
    nlinarith
  have hsq : Real.sqrt (κ * A) ≤ lg ^ c := by
    rw [Real.sqrt_le_left hg0]
    calc κ * A ≤ lg ^ c * lg ^ c := mul_le_mul hκ hA (by linarith) hg0
      _ = (lg ^ c) ^ 2 := by ring
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The rate `L` dominates the gauge terms. -/
theorem timeReg_bgTimeData_ring_s_pot_3_aux_rate_gauge {g : RingGeom} {κc : ℝ}
    {Pr : Profiles} (Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (n m : ℕ) (E J K K' : ℝ)
    (hlg : 1 ≤ Real.log (T.pl.N m)) (hcE : 2 * Cg (T.pl.P m).β ≤ E)
    (hκ0 : 0 ≤ κc) (hκ : κc ≤ Real.log (T.pl.N m) ^ Cg (T.pl.P m).β)
    (hA1 : 1 ≤ T.pl.Aflat4 m) (hA : T.pl.Aflat4 m ≤ Real.log (T.pl.N m) ^ Cg (T.pl.P m).β)
    (hNp : 1 ≤ T.pl.N (m - 1)) (hKreg : 1 ≤ Layer.Kreg n (T.pl.P m).β) (hJ : 0 ≤ J)
    (hK' : 16 ≤ K') :
    let L := 1 / 2 * max K K' *
      ((1 + J) * (Layer.Kreg n (T.pl.P m).β * Real.log (T.pl.N m) ^ E * T.pl.N (m - 1) ^ 3))
    SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧ T.pl.gaugeJ Cg m ≤ L / 4 ∧
    4 * (T.pl.gaugeJ Cg m) ^ 2 ≤ L := by
  intro L
  obtain ⟨h1, h2, h3⟩ := timeReg_bgTimeData_ring_s_pot_3_aux_AB (Real.log (T.pl.N m))
      (Cg (T.pl.P m).β) E κc (T.pl.Aflat4 m)
    (T.pl.N (m - 1)) (Layer.Kreg n (T.pl.P m).β) J K K' hlg hcE hκ0 hκ hA1 hA hNp hKreg hJ hK'
  have hgJ : T.pl.gaugeJ Cg m = Real.log (T.pl.N m) ^ Cg (T.pl.P m).β := rfl
  refine ⟨?_, by rw [hgJ]; exact h2, by rw [hgJ]; exact h3⟩
  unfold SolutionConstruction.Reg.rate
  rw [hgJ]; exact h1

/-- Arithmetic bound of one older-layer term with the displacement factor `(1 + Dn)^(i-p)`. -/
private theorem timeReg_bgTimeData_ring_s_tr_1_aux_termRD
    (Λ lam Nl Np NM P g cg β Elp E Cf Kl Km K₀ K' Lf Jl Mν Dn : ℝ) (p k q i : ℕ)
    (hΛ : 100 ≤ Λ) (hlam1 : 1 ≤ lam) (hlam : 2 * lam ≤ Λ) (hNl : Nl = Real.exp lam)
    (hNp0 : 0 ≤ Np) (hNp : Np ^ 2 ≤ Nl) (hNM : Nl ≤ NM) (hP : NM ≤ P)
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 80) (hcg : 0 ≤ cg) (hg : g = lam ^ cg) (hgN : g ≤ Nl ^ (β / 4))
    (hElp : 1 ≤ Elp) (hX : Elp ≤ E)
    (hCf0 : 0 ≤ Cf) (hJl : 0 ≤ Jl) (hCfN : Cf * lam ^ Cf ≤ Jl * NM ^ (1 / 5 : ℝ))
    (hKlm : Kl ≤ Km) (hKm1 : 1 ≤ Km) (hK : 1 ≤ K₀) (hDn : 0 ≤ Dn) (hK' : 4 * (1 + Dn) ≤ K')
    (hLf0 : 0 ≤ Lf) (hLf : Lf ≤ K₀ * (Kl * lam ^ (4 * cg + Elp) * Np ^ 3))
    (hMν0 : 0 ≤ Mν) (hMν : Mν ≤ Nl * Real.sqrt g) (hq : q ≤ i - p) (hpi : p ≤ i) :
    Cf * lam ^ Cf * Lf ^ p * Mν * Nl ^ (-1 + β) * Nl ^ ((p + k + q : ℕ) : ℝ) * (1 + Dn) ^ (i - p) ≤
      Jl * (NM ^ (-(1 / 2 : ℝ)) *
        (P ^ (k + 1) * (1 / 2 * max K₀ K' * (Km * Λ ^ E * NM ^ 3)) ^ i)) := by
  have hlam0 : 0 < lam := by linarith
  have hΛ1 : 1 ≤ Λ := by linarith
  have hNlpos : 0 < Nl := by rw [hNl]; exact Real.exp_pos _
  have hNl1 : 1 ≤ Nl := by rw [hNl]; exact Real.one_le_exp (by linarith)
  have hNM1 : 1 ≤ NM := hNl1.trans hNM
  have hK'1 : 1 ≤ K' := by linarith
  have hY0 : 0 ≤ Nl⁻¹ := inv_nonneg.2 hNlpos.le
  have hYN : Nl⁻¹ * Nl ≤ 1 := by rw [inv_mul_cancel₀ hNlpos.ne']
  have hΛnd0 : 0 ≤ Nl * (1 + Dn) := by positivity
  have hU1 : Nl ≤ Km * Λ ^ E * NM ^ 3 := by
    have hΛE1 : 1 ≤ Λ ^ E := Real.one_le_rpow hΛ1 (by linarith)
    have h3 : NM ≤ NM ^ 3 := le_self_pow₀ hNM1 (by norm_num)
    calc Nl ≤ NM := hNM
      _ = 1 * 1 * NM := by ring
      _ ≤ Km * Λ ^ E * NM ^ 3 := by gcongr
  have hΛnd : Nl * (1 + Dn) ≤ 1 / 4 * K' * (Km * Λ ^ E * NM ^ 3) := by
    have : Nl * (1 + Dn) ≤ (Km * Λ ^ E * NM ^ 3) * (1 / 4 * K') :=
      mul_le_mul hU1 (by linarith) (by linarith) (by positivity)
    linarith
  have hmain := timeReg_bgTimeData_ring_s_tr_1_aux_termRY Λ lam Nl Np NM P g cg β Elp E Cf Kl Km K₀
      K' Lf Jl Mν Nl⁻¹ (Nl * (1 + Dn)) p k q i
    hΛ hlam1 hlam hNl hNp0 hNp hNM hP hβ0 hβ hcg hg hgN hElp hX hJl hCfN hKlm hKm1 hK hK'1
      hLf0 hLf hMν0 hMν
    hY0 hYN hΛnd0 hΛnd hpi
  refine le_trans ?_ hmain
  have hT0 : 0 ≤ Cf * lam ^ Cf * Lf ^ p * Mν * Nl ^ (-1 + β) * Nl ^ ((p + k + q : ℕ) : ℝ) := by
    positivity
  have hkey : (1 + Dn) ^ (i - p) ≤ Nl⁻¹ ^ q * (Nl * (1 + Dn)) ^ (i - p) := by
    obtain ⟨d, hd⟩ : ∃ d, i - p = q + d := ⟨i - p - q, by omega⟩
    rw [hd, mul_pow, pow_add Nl, pow_add (1 + Dn)]
    have e : Nl⁻¹ ^ q * (Nl ^ q * Nl ^ d * ((1 + Dn) ^ q * (1 + Dn) ^ d)) =
        (Nl⁻¹ * Nl) ^ q * Nl ^ d * ((1 + Dn) ^ q * (1 + Dn) ^ d) := by
      ring
    rw [e, inv_mul_cancel₀ hNlpos.ne', one_pow, one_mul]
    have hNd : 1 ≤ Nl ^ d := one_le_pow₀ hNl1
    calc (1 + Dn) ^ q * (1 + Dn) ^ d = 1 * ((1 + Dn) ^ q * (1 + Dn) ^ d) := by ring
      _ ≤ Nl ^ d * ((1 + Dn) ^ q * (1 + Dn) ^ d) := mul_le_mul_of_nonneg_right hNd (by positivity)
  calc Cf * lam ^ Cf * Lf ^ p * Mν * Nl ^ (-1 + β) * Nl ^ ((p + k + q : ℕ) : ℝ) * (1 + Dn) ^ (i - p)
      ≤ Cf * lam ^ Cf * Lf ^ p * Mν * Nl ^ (-1 + β) * Nl ^ ((p + k + q : ℕ) : ℝ) *
        (Nl⁻¹ ^ q * (Nl * (1 + Dn)) ^ (i - p)) :=
        mul_le_mul_of_nonneg_left hkey hT0
    _ = Cf * lam ^ Cf * Lf ^ p * Mν * Nl ^ (-1 + β) * Nl ^ ((p + k + q : ℕ) : ℝ) * Nl⁻¹ ^ q *
        (Nl * (1 + Dn)) ^ (i - p) := by ring

/-- Bound of the sum of the terms of one older layer. -/
private theorem timeReg_bgTimeData_ring_s_tr_1_aux_layerSumD
    (Λ lam Nl Np NM P g cg β Elp E Kl Km K₀ K' Lf Mν Dn : ℝ) (Cf : ℕ → ℝ)
    (k i Kj : ℕ)
    (hΛ : 100 ≤ Λ) (hlam1 : 1 ≤ lam) (hlam : 2 * lam ≤ Λ) (hNl : Nl = Real.exp lam)
    (hNp0 : 0 ≤ Np) (hNp : Np ^ 2 ≤ Nl) (hNM : Nl ≤ NM) (hP : NM ≤ P)
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 80) (hcg : 0 ≤ cg) (hg : g = lam ^ cg) (hgN : g ≤ Nl ^ (β / 4))
    (hElp : 1 ≤ Elp) (hX : Elp ≤ E) (hCf0 : ∀ j, 0 ≤ Cf j)
    (hKlm : Kl ≤ Km) (hKm1 : 1 ≤ Km) (hK : 1 ≤ K₀) (hDn : 0 ≤ Dn) (hK' : 4 * (1 + Dn) ≤ K')
    (hLf0 : 0 ≤ Lf) (hLf : Lf ≤ K₀ * (Kl * lam ^ (4 * cg + Elp) * Np ^ 3))
    (hMν0 : 0 ≤ Mν) (hMν : Mν ≤ Nl * Real.sqrt g)
    (hKi : k + i < Kj) :
    Cf (i + k) * lam ^ Cf (i + k) * Lf ^ i * Mν * Nl ^ (-1 + β) * Nl ^ ((i + k : ℕ) : ℝ) +
      ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        Cf (p + k + q) * lam ^ Cf (p + k + q) * Lf ^ p * Mν * Nl ^ (-1 + β) * Nl ^
          ((p + k + q : ℕ) : ℝ) * (1 + Dn) ^ (i - p) ≤
      ((i : ℝ) + 1) * ((∑ j ∈ Finset.range Kj, Cf j * lam ^ Cf j) / NM ^ (1 / 5 : ℝ)) *
        (NM ^ (-(1 / 2 : ℝ)) * (P ^ (k + 1) *
          (1 / 2 * max K₀ K' * (Km * Λ ^ E * NM ^ 3)) ^ i)) := by
  have hlam0 : 0 < lam := by linarith
  have hNlpos : 0 < Nl := by rw [hNl]; exact Real.exp_pos _
  have hNM0 : 0 < NM := hNlpos.trans_le hNM
  have hN15 : 0 < NM ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hNM0 _
  set W : ℝ := NM ^ (-(1 / 2 : ℝ)) *
      (P ^ (k + 1) * (1 / 2 * max K₀ K' * (Km * Λ ^ E * NM ^ 3)) ^ i) with hW
  have hW0 : 0 ≤ W := by
    have hP0 : 0 ≤ P := hNM0.le.trans hP
    have : 0 ≤ Km * Λ ^ E * NM ^ 3 := by positivity
    have : 0 ≤ NM ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hNM0.le _
    rw [hW]; positivity
  have hJ0 : ∀ j, 0 ≤ Cf j * lam ^ Cf j / NM ^ (1 / 5 : ℝ) := fun j ↦
    div_nonneg (mul_nonneg (hCf0 _) (Real.rpow_nonneg hlam0.le _)) hN15.le
  have hJ : ∀ j, Cf j * lam ^ Cf j ≤ (Cf j * lam ^ Cf j / NM ^ (1 / 5 : ℝ)) * NM ^ (1 / 5 : ℝ) :=
    fun j ↦ by
    rw [div_mul_cancel₀ _ hN15.ne']
  have hterm : ∀ p q : ℕ, p ≤ i → q ≤ i - p →
      Cf (p + k + q) * lam ^ Cf (p + k + q) * Lf ^ p * Mν * Nl ^ (-1 + β) * Nl ^
        ((p + k + q : ℕ) : ℝ) * (1 + Dn) ^ (i - p) ≤
        (Cf (p + k + q) * lam ^ Cf (p + k + q) / NM ^ (1 / 5 : ℝ)) * W := by
    intro p q hp hq
    rw [hW]
    exact timeReg_bgTimeData_ring_s_tr_1_aux_termRD Λ lam Nl Np NM P g cg β Elp E (Cf (p + k + q))
        Kl Km K₀ K' Lf _ Mν Dn p k q i
      hΛ hlam1 hlam hNl hNp0 hNp hNM hP hβ0 hβ hcg hg hgN hElp hX (hCf0 _) (hJ0 _) (hJ _) hKlm hKm1
        hK hDn hK' hLf0 hLf hMν0 hMν
      hq hp
  have htop : Cf (i + k) * lam ^ Cf (i + k) * Lf ^ i * Mν * Nl ^ (-1 + β) * Nl ^ ((i + k : ℕ) : ℝ) ≤
      (Cf (i + k) * lam ^ Cf (i + k) / NM ^ (1 / 5 : ℝ)) * W := by
    have h := hterm i 0 le_rfl (by omega)
    simpa [Nat.sub_self] using h
  calc Cf (i + k) * lam ^ Cf (i + k) * Lf ^ i * Mν * Nl ^ (-1 + β) * Nl ^ ((i + k : ℕ) : ℝ) +
        ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          Cf (p + k + q) * lam ^ Cf (p + k + q) * Lf ^ p * Mν * Nl ^ (-1 + β) * Nl ^
            ((p + k + q : ℕ) : ℝ) * (1 + Dn) ^ (i - p)
      ≤ (Cf (i + k) * lam ^ Cf (i + k) / NM ^ (1 / 5 : ℝ)) * W +
        ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          (Cf (p + k + q) * lam ^ Cf (p + k + q) / NM ^ (1 / 5 : ℝ)) * W := by
        refine add_le_add htop (Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ ?_)
        exact hterm p q (Finset.mem_range.1 hp).le (Finset.mem_Icc.1 hq).2
    _ = (Cf (i + k) * lam ^ Cf (i + k) / NM ^ (1 / 5 : ℝ) +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p), Cf (p + k + q) * lam ^ Cf (p + k + q) /
            NM ^ (1 / 5 : ℝ)) * W := by
        rw [add_mul, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun p _ ↦
            ?_; rw [Finset.sum_mul]
    _ ≤ (((i : ℝ) + 1) * ∑ j ∈ Finset.range Kj, Cf j * lam ^ Cf j / NM ^ (1 / 5 : ℝ)) * W :=
        mul_le_mul_of_nonneg_right (timeReg_bgTimeData_ring_s_tr_1_aux_triSumW (fun j ↦
          Cf j * lam ^ Cf j / NM ^ (1 / 5 : ℝ)) hJ0 i k Kj hKi) hW0
    _ = ((i : ℝ) + 1) * ((∑ j ∈ Finset.range Kj, Cf j * lam ^ Cf j) / NM ^ (1 / 5 : ℝ)) * W := by
      rw [Finset.sum_div]

/-- Bound of the sum over the older layers, abstract form. -/
private theorem timeReg_bgTimeData_ring_s_tr_1_aux_olderSumRD (N lg βf Cgf Ef Kregf Lf Mν : ℕ → ℝ)
    (Cf : ℕ → ℕ → ℝ) (m i k Kj : ℕ)
    (K₀ K' P E Km Dn : ℝ)
    (hlg : ∀ l, 1 ≤ l → l < m → 100 ≤ lg l ∧ 2 * lg l ≤ lg m ∧ N l = Real.exp (lg l))
    (hNl : ∀ l, 1 ≤ l → l < m → 0 ≤ N (l - 1) ∧ N (l - 1) ^ 2 ≤ N l ∧ N l ≤ N (m - 1) ∧ N 1 ≤ N l)
    (hP : N (m - 1) ≤ P) (hΛ : 100 ≤ lg m)
    (hβ : ∀ l, 0 < βf l ∧ βf l ≤ 1 / 80) (hCg : ∀ l, 0 ≤ Cgf l)
    (hNg : ∀ l, 1 ≤ l → l < m → lg l ^ Cgf l ≤ N l ^ (βf l / 4))
    (hE : ∀ l, 1 ≤ l → l < m → 1 ≤ Ef l - 4 * Cgf l ∧ Ef l - 4 * Cgf l ≤ E)
    (hCf0 : ∀ l j, 0 ≤ Cf l j) (hKreg : ∀ l, 1 ≤ l → l < m → 0 ≤ Kregf l ∧ Kregf l ≤ Km)
    (hKm1 : 1 ≤ Km) (hK : 1 ≤ K₀)
    (hDn : 0 ≤ Dn) (hK' : 4 * (1 + Dn) ≤ K')
    (hLf : ∀ l, 1 ≤ l → l < m → 0 ≤ Lf l ∧ Lf l ≤ K₀ * (Kregf l * lg l ^ Ef l * N (l - 1) ^ 3))
    (hMν : ∀ l, 1 ≤ l → l < m → 0 ≤ Mν l ∧ Mν l ≤ N l * Real.sqrt (lg l ^ Cgf l))
    (hKi : k + i < Kj) :
    ∑ l ∈ Finset.Ico 1 m, (Cf l (i + k) * lg l ^ Cf l (i + k) * Lf l ^ i * Mν l * N l ^
      (-1 + βf l) * N l ^ ((i + k : ℕ) : ℝ) +
      ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        Cf l (p + k + q) * lg l ^ Cf l (p + k + q) * Lf l ^ p * Mν l * N l ^ (-1 + βf l) * N l ^
          ((p + k + q : ℕ) : ℝ) *
          (1 + Dn) ^ (i - p)) ≤
      ((i : ℝ) + 1) * ((∑ l ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range Kj, Cf l j * lg l ^ Cf l j) /
        N (m - 1) ^ (1 / 5 : ℝ)) *
        (N (m - 1) ^ (-(1 / 2 : ℝ)) *
          (P ^ (k + 1) * (1 / 2 * max K₀ K' * (Km * lg m ^ E * N (m - 1) ^ 3)) ^ i)) := by
  set U : ℝ := N (m - 1) ^ (-(1 / 2 : ℝ)) *
      (P ^ (k + 1) * (1 / 2 * max K₀ K' * (Km * lg m ^ E * N (m - 1) ^ 3)) ^ i)
  have hlayer : ∀ l ∈ Finset.Ico 1 m,
      Cf l (i + k) * lg l ^ Cf l (i + k) * Lf l ^ i * Mν l * N l ^ (-1 + βf l) * N l ^
        ((i + k : ℕ) : ℝ) +
      ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        Cf l (p + k + q) * lg l ^ Cf l (p + k + q) * Lf l ^ p * Mν l * N l ^ (-1 + βf l) * N l ^
          ((p + k + q : ℕ) : ℝ) *
          (1 + Dn) ^ (i - p) ≤
      ((i : ℝ) + 1) * ((∑ j ∈ Finset.range Kj, Cf l j * lg l ^ Cf l j) /
        N (m - 1) ^ (1 / 5 : ℝ)) * U := by
    intro l hl
    obtain ⟨hl1, hlm⟩ := Finset.mem_Ico.1 hl
    obtain ⟨hlg100, hdbl, hNexp⟩ := hlg l hl1 hlm
    obtain ⟨hNp0, hNp2, hNM, -⟩ := hNl l hl1 hlm
    obtain ⟨hE1, hEX⟩ := hE l hl1 hlm
    obtain ⟨_, hKrm⟩ := hKreg l hl1 hlm
    obtain ⟨hLf0, hLfb⟩ := hLf l hl1 hlm
    obtain ⟨hM0, hMb⟩ := hMν l hl1 hlm
    have hsplitE : lg l ^ Ef l = lg l ^ (4 * Cgf l + (Ef l - 4 * Cgf l)) := by congr 1; ring
    exact timeReg_bgTimeData_ring_s_tr_1_aux_layerSumD (lg m) (lg l) (N l) (N (l - 1)) (N (m - 1))
        P (lg l ^ Cgf l)
      (Cgf l) (βf l) (Ef l - 4 * Cgf l) E (Kregf l) Km K₀ K' (Lf l) (Mν l) Dn (Cf l) k i Kj
      hΛ (by linarith) hdbl hNexp hNp0 hNp2 hNM hP (hβ l).1 (hβ l).2 (hCg l) rfl (hNg l hl1 hlm)
        hE1 hEX (hCf0 l)
      hKrm hKm1 hK hDn hK' hLf0 (by rw [← hsplitE]; exact hLfb) hM0 hMb hKi
  calc _ ≤ ∑ l ∈ Finset.Ico 1 m,
        ((i : ℝ) + 1) * ((∑ j ∈ Finset.range Kj, Cf l j * lg l ^ Cf l j) /
          N (m - 1) ^ (1 / 5 : ℝ)) * U :=
        Finset.sum_le_sum hlayer
    _ = ((i : ℝ) + 1) * ((∑ l ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range Kj, Cf l j * lg l ^ Cf l j) /
        N (m - 1) ^ (1 / 5 : ℝ)) * U := by
        rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]

/-- Bound of the sum over the older layers along the tower. -/
private theorem timeReg_bgTimeData_ring_s_tr_1_aux_olderSumD (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (NStar Cr Cg : ℝ → ℝ)
    {pde : Tower.PDEIface g κc Pr}
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde Kop NStar Cr Cg b T)
    (n m : ℕ) (hm : 1 ≤ m)
    (hCg0 : ∀ β : ℝ, 0 < β → 0 ≤ Cg β)
    (hNg : ∀ l, 1 ≤ l → l < m → Real.log (T.pl.N l) ^ Cg (T.pl.P l).β ≤
      T.pl.N l ^ ((T.pl.P l).β / 4))
    (hE : ∀ l, 1 ≤ l → l < m → 1 ≤ EregS7 Pr Cg n (T.pl.P l).β - 4 * Cg (T.pl.P l).β ∧
      EregS7 Pr Cg n (T.pl.P l).β - 4 * Cg (T.pl.P l).β ≤ EregS7 Pr Cg n (T.pl.P m).β)
    (K₀ K' : ℝ) (hK₀ : 1 ≤ K₀) (Lf Mν : ℕ → ℝ)
    (hLf : ∀ l, 1 ≤ l → l < m → 0 ≤ Lf l ∧ Lf l ≤ K₀ * envU Cg T n l)
    (hMν : ∀ l, 1 ≤ l → l < m → 0 ≤ Mν l ∧
      Mν l ≤ T.pl.N l * Real.sqrt (Real.log (T.pl.N l) ^ Cg (T.pl.P l).β))
    (Dn : ℝ) (hDn : 0 ≤ Dn) (hK'D : 4 * (1 + Dn) ≤ K')
    (P : ℝ) (hP : T.pl.N (m - 1) ≤ P) (i k : ℕ) (hin : i ≤ n) (hk : k ≤ Layer.kmaxβ (T.pl.P m).β) :
    ∑ l ∈ Finset.Ico 1 m, (CfR Cr Kop hK χ₀ hχ T l (i + k) * Real.log (T.pl.N l) ^
      CfR Cr Kop hK χ₀ hχ T l (i + k) * Lf l ^ i * Mν l *
          (T.pl.P l).thetaPark * T.pl.N l ^ ((i + k : ℕ) : ℝ) +
      ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        CfR Cr Kop hK χ₀ hχ T l (p + (k + q)) * Real.log (T.pl.N l) ^ CfR Cr Kop hK χ₀ hχ T l
          (p + (k + q)) * Lf l ^ p * Mν l *
          (T.pl.P l).thetaPark * T.pl.N l ^ ((p + (k + q) : ℕ) : ℝ) * (1 + Dn) ^ (i - p)) ≤
      ((i : ℝ) + 1) * ((∑ l ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.pl.P m).β + 2),
        CfR Cr Kop hK χ₀ hχ T l j * Real.log (T.pl.N l) ^ CfR Cr Kop hK χ₀ hχ T l j) / T.pl.N (m -
          1) ^ (1 / 5 : ℝ)) *
        (T.pl.N (m - 1) ^ (-(1 / 2 : ℝ)) *
          (P ^ (k + 1) * (1 / 2 * max K₀ K' * envU Cg T n m) ^ i)) := by
  obtain ⟨h100, hdbl, hone, hlmono, hsq, hNmono⟩ :=
    junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hNpos : ∀ l, 0 < T.pl.N l := fun l ↦ lt_of_lt_of_le one_pos (hone l)
  have hNeq : ∀ l, 1 ≤ l → T.pl.N l = (T.pl.P l).N := fun l hl ↦ by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hlg100 : ∀ l, 1 ≤ l → 100 ≤ Real.log (T.pl.N l) :=
    fun l hl ↦ h100.trans (hlmono 1 l le_rfl hl)
  have hdbl' : ∀ l, 1 ≤ l → l < m → 2 * Real.log (T.pl.N l) ≤ Real.log (T.pl.N m) := fun l hl hlm ↦
    (hdbl l hl).trans (hlmono (l + 1) m (by omega) (by omega))
  have hCf0 : ∀ l j, 0 ≤ CfR Cr Kop hK χ₀ hχ T l j := fun l j ↦ by
    obtain ⟨Ccr, h0, -⟩ := Classical.choose_spec (Layer.nthrRatesRing_spec g Kop hK Pr (T.pl.P l).β
      (max (Cr (T.pl.P l).β) 0) (le_max_right _ _) χ₀ hχ)
    exact (h0 j).1
  have hsummand : ∀ l ∈ Finset.Ico 1 m, ∀ p q : ℕ,
      CfR Cr Kop hK χ₀ hχ T l (p + (k + q)) * Real.log (T.pl.N l) ^ CfR Cr Kop hK χ₀ hχ T l
        (p + (k + q)) * Lf l ^ p * Mν l *
          (T.pl.P l).thetaPark * T.pl.N l ^ ((p + (k + q) : ℕ) : ℝ) * (1 + Dn) ^ (i - p) =
      CfR Cr Kop hK χ₀ hχ T l (p + k + q) * Real.log (T.pl.N l) ^ CfR Cr Kop hK χ₀ hχ T l
        (p + k + q) * Lf l ^ p * Mν l *
          T.pl.N l ^ (-1 + (T.pl.P l).β) * T.pl.N l ^ ((p + k + q : ℕ) : ℝ) *
            (1 + Dn) ^ (i - p) := by
    intro l hl p q
    have hl1 := (Finset.mem_Ico.1 hl).1
    rw [show p + (k + q) = p + k + q by omega]
    unfold Layer.LayerParams.thetaPark; rw [← hNeq l hl1]
  have htop : ∀ l ∈ Finset.Ico 1 m,
      CfR Cr Kop hK χ₀ hχ T l (i + k) * Real.log (T.pl.N l) ^ CfR Cr Kop hK χ₀ hχ T l (i + k) *
        Lf l ^ i * Mν l *
          (T.pl.P l).thetaPark * T.pl.N l ^ ((i + k : ℕ) : ℝ) =
      CfR Cr Kop hK χ₀ hχ T l (i + k) * Real.log (T.pl.N l) ^ CfR Cr Kop hK χ₀ hχ T l (i + k) *
        Lf l ^ i * Mν l *
          T.pl.N l ^ (-1 + (T.pl.P l).β) * T.pl.N l ^ ((i + k : ℕ) : ℝ) := by
    intro l hl
    have hl1 := (Finset.mem_Ico.1 hl).1
    unfold Layer.LayerParams.thetaPark; rw [← hNeq l hl1]
  rw [Finset.sum_congr rfl fun l hl ↦ by
    rw [htop l hl, Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hsummand l hl p q]]
  have henv : envU Cg T n m = Layer.Kreg n (T.pl.P m).β * Real.log (T.pl.N m) ^
      EregS7 Pr Cg n (T.pl.P m).β * T.pl.N (m - 1) ^ 3 := rfl
  rw [henv]
  refine timeReg_bgTimeData_ring_s_tr_1_aux_olderSumRD T.pl.N (fun l ↦ Real.log (T.pl.N l))
      (fun l ↦ (T.pl.P l).β)
    (fun l ↦ Cg (T.pl.P l).β) (fun l ↦ EregS7 Pr Cg n (T.pl.P l).β) (fun l ↦
      Layer.Kreg n (T.pl.P l).β) Lf Mν
    (fun l j ↦ CfR Cr Kop hK χ₀ hχ T l j) m i k (n + Layer.kmaxβ (T.pl.P m).β + 2) K₀ K' P
      (EregS7 Pr Cg n (T.pl.P m).β)
    (Layer.Kreg n (T.pl.P m).β) Dn
    (fun l hl hlm ↦ ⟨hlg100 l hl, hdbl' l hl hlm, (Real.exp_log (hNpos l)).symm⟩)
    (fun l hl hlm ↦ ⟨(hNpos _).le, ?_, hNmono l (m - 1) (by omega), hNmono 1 l hl⟩)
    hP (hlg100 m hm) (fun l ↦ ⟨(T.pl.P l).β_pos, (T.pl.P l).β_le⟩) (fun l ↦
      hCg0 _ (T.pl.P l).β_pos) hNg hE hCf0
    (fun l hl hlm ↦ ⟨by unfold Layer.Kreg; positivity,
      (junkRatio_eventually_ring_aux_beta NStar Cr Cg T hT l m hl (by omega)).2.2.2.2.2.2.1 n⟩)
    ?_ hK₀ hDn hK'D (fun l hl hlm ↦
      ⟨(hLf l hl hlm).1, by unfold envU at hLf; exact (hLf l hl hlm).2⟩) hMν (by omega)
  · have := hsq (l - 1); rwa [Nat.sub_add_cancel hl] at this
  · unfold Layer.Kreg
    exact one_le_pow₀ (by linarith)

/-- The older-layer sum is at most half the target, with the junk ratio in the rate. -/
theorem timeReg_bgTimeData_ring_s_tr_1_aux_olderHalfD (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (NStar Cr Cg : ℝ → ℝ)
    {pde : Tower.PDEIface g κc Pr}
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde Kop NStar Cr Cg b T)
    (n m : ℕ) (hm : 1 ≤ m)
    (hCg0 : ∀ β : ℝ, 0 < β → 0 ≤ Cg β)
    (hNg : ∀ l, 1 ≤ l → l < m → Real.log (T.pl.N l) ^ Cg (T.pl.P l).β ≤
      T.pl.N l ^ ((T.pl.P l).β / 4))
    (hE : ∀ l, 1 ≤ l → l ≤ m → 1 ≤ EregS7 Pr Cg n (T.pl.P l).β - 4 * Cg (T.pl.P l).β ∧
      EregS7 Pr Cg n (T.pl.P l).β - 4 * Cg (T.pl.P l).β ≤ EregS7 Pr Cg n (T.pl.P m).β -
        4 * Cg (T.pl.P m).β)
    (K₀ K' : ℝ) (hK₀ : 1 ≤ K₀) (Lf Mν : ℕ → ℝ)
    (hLf : ∀ l, 1 ≤ l → l < m → 0 ≤ Lf l ∧ Lf l ≤ K₀ * envU Cg T n l)
    (hMν : ∀ l, 1 ≤ l → l < m → 0 ≤ Mν l ∧
      Mν l ≤ T.pl.N l * Real.sqrt (Real.log (T.pl.N l) ^ Cg (T.pl.P l).β))
    (Dn : ℝ) (hDn : 0 ≤ Dn) (hK'D : 4 * (1 + Dn) ≤ K')
    (P : ℝ) (hP : T.pl.N (m - 1) ≤ P) (i k : ℕ) (hi : 1 ≤ i) (hin : i ≤ n)
    (hk : k ≤ Layer.kmaxβ (T.pl.P m).β) :
    ∑ l ∈ Finset.Ico 1 m, ((n : ℝ) + 3) ^ n *
      (CfR Cr Kop hK χ₀ hχ T l (i + k) * Real.log (T.pl.N l) ^ CfR Cr Kop hK χ₀ hχ T l (i + k) *
        Lf l ^ i * Mν l *
          (T.pl.P l).thetaPark * T.pl.N l ^ ((i + k : ℕ) : ℝ) +
      ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        CfR Cr Kop hK χ₀ hχ T l (p + (k + q)) * Real.log (T.pl.N l) ^ CfR Cr Kop hK χ₀ hχ T l
          (p + (k + q)) * Lf l ^ p * Mν l *
          (T.pl.P l).thetaPark * T.pl.N l ^ ((p + (k + q) : ℕ) : ℝ) * (1 + Dn) ^ (i - p)) ≤
      1 / 2 *
        (P ^ (k + 1) * (1 / 2 * max K₀ K' *
          ((1 + JunkRatioR Cr Kop hK χ₀ hχ T n m) * envU Cg T n m)) ^ i) := by
  obtain ⟨h100, _, hone, _, _, hNmono⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hNpos : ∀ l, 0 < T.pl.N l := fun l ↦ lt_of_lt_of_le one_pos (hone l)
  have hCm0 : 0 ≤ Cg (T.pl.P m).β := hCg0 _ (T.pl.P m).β_pos
  have hold := timeReg_bgTimeData_ring_s_tr_1_aux_olderSumD Kop hK χ₀ hχ NStar Cr Cg T hT
      n m hm hCg0 hNg
    (fun l hl hlm ↦ ⟨(hE l hl hlm.le).1, (hE l hl hlm.le).2.trans (by linarith)⟩) K₀ K' hK₀ Lf Mν
      hLf hMν Dn hDn hK'D P hP i k hin hk
  set J : ℝ := JunkRatioR Cr Kop hK χ₀ hχ T n m with hJdef
  set U : ℝ := envU Cg T n m with hUdef
  set Sj : ℝ := (∑ l ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.pl.P m).β + 2),
        CfR Cr Kop hK χ₀ hχ T l j * Real.log (T.pl.N l) ^ CfR Cr Kop hK χ₀ hχ T l j) / T.pl.N (m -
          1) ^ (1 / 5 : ℝ) with hSjdef
  have hCf0 : ∀ l j, 0 ≤ CfR Cr Kop hK χ₀ hχ T l j := fun l j ↦ by
    obtain ⟨Ccr, h0, -⟩ := Classical.choose_spec (Layer.nthrRatesRing_spec g Kop hK Pr (T.pl.P l).β
      (max (Cr (T.pl.P l).β) 0) (le_max_right _ _) χ₀ hχ)
    exact (h0 j).1
  have hSj0 : 0 ≤ Sj := by
    rw [hSjdef]
    exact div_nonneg (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hCf0 l j) (Real.rpow_nonneg (Real.log_nonneg (hone l)) _)) (Real.rpow_nonneg
        (hNpos _).le _)
  have hJS : J = ((n : ℝ) + 3) ^ n * ((n : ℝ) + 1) * Sj := by
    rw [hJdef, hSjdef]; unfold JunkRatioR; ring
  have hJ0 : 0 ≤ J := by rw [hJS]; positivity
  rw [← Finset.mul_sum]
  have hnum : ((n : ℝ) + 3) ^ n * (((i : ℝ) + 1) * Sj) ≤ J := by
    rw [hJS]
    have hin' : (i : ℝ) ≤ n := by exact_mod_cast hin
    have h3 : 0 ≤ ((n : ℝ) + 3) ^ n := by positivity
    have :=
      mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (show (i : ℝ) + 1 ≤ (n : ℝ) + 1 by linarith) hSj0) h3
    linarith [this]
  have hU0 : 0 ≤ U := by
    rw [hUdef]; unfold envU
    have := Real.rpow_nonneg (Real.log_nonneg (hone m)) (EregS7 Pr Cg n (T.pl.P m).β)
    have : 0 ≤ Layer.Kreg n (T.pl.P m).β := by unfold Layer.Kreg; positivity
    have := (hNpos (m - 1)).le
    positivity
  have hV0 : 0 ≤ 1 / 2 * max K₀ K' * U := by positivity
  have hJpow : J * (1 / 2 * max K₀ K' * U) ^ i ≤ (1 / 2 * max K₀ K' * ((1 + J) * U)) ^ i := by
    have h1 : (1 / 2 * max K₀ K' * ((1 + J) * U)) ^ i = (1 + J) ^ i * (1 / 2 * max K₀ K' * U) ^
        i := by rw [← mul_pow]; ring
    rw [h1]
    have hJ1 : J ≤ (1 + J) ^ i := by
      calc J ≤ 1 + J := by linarith
        _ ≤ (1 + J) ^ i := le_self_pow₀ (by linarith) (by omega)
    exact mul_le_mul_of_nonneg_right hJ1 (pow_nonneg hV0 _)
  have hP0 : 0 ≤ P := (hNpos _).le.trans hP
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · have hm1' : m = 1 := by omega
    subst hm1'
    simp only [Finset.Ico_self, Finset.sum_empty, mul_zero]
    positivity
  · have hN1 : T.pl.N 1 ≤ T.pl.N (m - 1) := hNmono 1 (m - 1) (by omega)
    have hNM16 : (4 : ℝ) ≤ T.pl.N (m - 1) := by
      have hN1ge : Real.exp 100 ≤ T.pl.N 1 := by rw [← Real.le_log_iff_exp_le (hNpos 1)]; exact h100
      have := Real.add_one_le_exp (100 : ℝ); linarith
    have hhalf : T.pl.N (m - 1) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg (hNpos _).le, ← Real.sqrt_eq_rpow]
      have hs2 : 2 ≤ Real.sqrt (T.pl.N (m - 1)) := by
        rw [show (2 : ℝ) = Real.sqrt
            4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hNM16
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc ((n : ℝ) + 3) ^ n * ∑ l ∈ Finset.Ico 1 m,
          (CfR Cr Kop hK χ₀ hχ T l (i + k) * Real.log (T.pl.N l) ^ CfR Cr Kop hK χ₀ hχ T l (i + k) *
            Lf l ^ i * Mν l *
            (T.pl.P l).thetaPark * T.pl.N l ^ ((i + k : ℕ) : ℝ) +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          CfR Cr Kop hK χ₀ hχ T l (p + (k + q)) * Real.log (T.pl.N l) ^ CfR Cr Kop hK χ₀ hχ T l
            (p + (k + q)) * Lf l ^ p * Mν l *
            (T.pl.P l).thetaPark * T.pl.N l ^ ((p + (k + q) : ℕ) : ℝ) * (1 + Dn) ^ (i - p))
        ≤ ((n : ℝ) + 3) ^ n * (((i : ℝ) + 1) * Sj *
          (T.pl.N (m - 1) ^ (-(1 / 2 : ℝ)) * (P ^ (k + 1) * (1 / 2 * max K₀ K' * U) ^ i))) :=
          mul_le_mul_of_nonneg_left hold (by positivity)
      _ = (((n : ℝ) + 3) ^ n * (((i : ℝ) + 1) * Sj)) * T.pl.N (m - 1) ^
          (-(1 / 2 : ℝ)) * P ^ (k + 1) *
          (1 / 2 * max K₀ K' * U) ^ i := by ring
      _ ≤ J * (1 / 2) * P ^ (k + 1) * (1 / 2 * max K₀ K' * U) ^ i := by
          gcongr
      _ = 1 / 2 * (P ^ (k + 1) * (J * (1 / 2 * max K₀ K' * U) ^ i)) := by ring
      _ ≤ 1 / 2 * (P ^ (k + 1) * (1 / 2 * max K₀ K' * ((1 + J) * U)) ^ i) := by
          gcongr

end SolutionConstruction
end Ring
end EulerBlowup
