/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanErrors.StructGauge

public import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsAbsorb.OlderSums

/-!
# Absorbing the seed and box terms of the site rows

Helpers for `siteRows_of_nodeRows_ring`: the clock-weighted seed plus a velocity term is a fixed
multiple of one power of `sigmaFlat` (`varpiS_mul_seed_add_le_mul_sigmaFlat_rpow`), and the box
terms and box constants have uniform bounds for the two node velocity exponents
(`siteRows_of_nodeRows_ring_s_cyl_6_auxv_MN`, `siteRows_of_nodeRows_ring_s_cyl_6_auxv_HcNT`). The
velocity rows are absorbed in the same way (`exists_envU_pow_mul_sigmaFlat_rpow_le`), and the swirl
error sums times `N^(-2+4β) P` are at most `CS N^(-4/5)`.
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

/-- The seed scale is at most `Ce N^(-3/2) P`. -/
private theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_seedScale74 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (Cv : ℝ) (hCv : 0 ≤ Cv) :
    ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ l, 1 ≤ l →
      2 * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) +
        Cv * (T.pl.sigmaFlat l * T.pl.N l ^ (-(7 / 4 : ℝ)) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) /
          T.pl.varpiS l ≤
      Ce * (T.pl.N l ^ (-(3 / 2 : ℝ)) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) := by
  have hκ := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨C₁, hC₁⟩ := hFS.sigma_psi
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  set B : ℝ := max 1 C₁
  refine ⟨2 + Cv * B * Cs, by positivity, fun l hl ↦ ?_⟩
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hl
  set N : ℝ := T.pl.N l
  set β : ℝ := (T.pl.P l).β
  set P : ℝ := (T.pl.P l).gauge (Cg (T.pl.P l).β) with hPdef
  have hβ : 0 < β := (T.pl.P l).β_pos
  have hβle : β ≤ 1 / 80 := (T.pl.P l).β_le
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < N := by linarith
  have hNleq : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
  have hP0 : 0 ≤ P := by
    rw [hPdef]; unfold LayerParams.gauge; rw [← hNleq]; exact Real.rpow_nonneg
        (Real.log_nonneg hN1) _
  have hψ : 0 < T.pl.psi0 (l + 1) := (hFS.pos l).1
  have hϖ : 0 < T.pl.varpiS l := (hFS.pos l).2
  have hσ0 : 0 ≤ T.pl.sigmaFlat l := Real.sqrt_nonneg _
  have hψle1 : T.pl.psi0 (l + 1) ≤ 1 := by
    have h := (Tower.schedule_sizes_ring _ T Cg (l + 1) (hT.state (l + 1) (by omega))).1 (l + 1)
        (by omega) le_rfl
    linarith [h.2.1]
  have hA1 := SolutionConstruction.fan_err_rows_aux_Aflat_ge NStar T.pl hT.toCore l
  have hσψ : T.pl.sigmaFlat l * T.pl.psi0 (l + 1) ≤ B * T.pl.varpiS l :=
    (hC₁ l).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hϖ.le)
  have hNψ : N ^ (-(3 / 2 * β)) ≤ Cs * T.pl.psi0 (l + 1) ^ 2 := by
    have hs := hsize l hl
    have h1 : 1 ≤ Real.sqrt (T.pl.Aflat l) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hA1
    calc N ^ (-(3 / 2 * β)) = N ^ (-(3 / 2 * β)) * 1 := (mul_one _).symm
      _ ≤ N ^ (-(3 / 2 * β)) * Real.sqrt (T.pl.Aflat l) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN0.le _)
      _ ≤ Cs * T.pl.psi0 (l + 1) ^ 2 := hs
  have hψN : 1 ≤ Cs * T.pl.psi0 (l + 1) * N ^ (3 / 2 * β) := by
    have hψ2 : T.pl.psi0 (l + 1) ^ 2 ≤ T.pl.psi0 (l + 1) := by nlinarith
    have h := mul_le_mul_of_nonneg_right (hNψ.trans (mul_le_mul_of_nonneg_left hψ2 (by linarith)))
        (Real.rpow_nonneg hN0.le (3 / 2 * β))
    rwa [← Real.rpow_add hN0, show -(3 / 2 * β) + 3 / 2 * β = 0 by ring, Real.rpow_zero] at h
  have hVbϖ : Cv * (T.pl.sigmaFlat l * N ^ (-(7 / 4 : ℝ)) * P) / T.pl.varpiS l ≤
      Cv * B * Cs * (N ^ (-(3 / 2 : ℝ)) * P) := by
    rw [div_le_iff₀ hϖ]
    have h1 : T.pl.sigmaFlat l ≤ Cs * N ^ (3 / 2 * β) * (B * T.pl.varpiS l) := by
      calc T.pl.sigmaFlat l = 1 * T.pl.sigmaFlat l := (one_mul _).symm
        _ ≤ (Cs * T.pl.psi0 (l + 1) * N ^ (3 / 2 * β)) * T.pl.sigmaFlat l :=
          mul_le_mul_of_nonneg_right hψN hσ0
        _ = Cs * N ^ (3 / 2 * β) * (T.pl.sigmaFlat l * T.pl.psi0 (l + 1)) := by ring
        _ ≤ Cs * N ^ (3 / 2 * β) * (B * T.pl.varpiS l) :=
          mul_le_mul_of_nonneg_left hσψ (by positivity)
    have hexp : N ^ (3 / 2 * β) * N ^ (-(7 / 4 : ℝ)) ≤ N ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hX0 : 0 ≤ N ^ (-(7 / 4 : ℝ)) := Real.rpow_nonneg hN0.le _
    calc Cv * (T.pl.sigmaFlat l * N ^ (-(7 / 4 : ℝ)) * P) ≤
          Cv * ((Cs * N ^ (3 / 2 * β) * (B * T.pl.varpiS l)) * N ^ (-(7 / 4 : ℝ)) * P) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hX0) hP0) hCv
      _ = Cv * B * Cs * T.pl.varpiS l * ((N ^ (3 / 2 * β) * N ^ (-(7 / 4 : ℝ))) * P) := by ring
      _ ≤ Cv * B * Cs * T.pl.varpiS l * (N ^ (-(3 / 2 : ℝ)) * P) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hP0) (by positivity)
      _ = Cv * B * Cs * (N ^ (-(3 / 2 : ℝ)) * P) * T.pl.varpiS l := by ring
  have hδ0 : 2 * (N ^ (-2 + 2 * β) * P) ≤ 2 * (N ^ (-(3 / 2 : ℝ)) * P) := by
    have : N ^ (-2 + 2 * β) ≤ N ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right this hP0]
  calc _ ≤ 2 * (N ^ (-(3 / 2 : ℝ)) * P) +
        Cv * B * Cs * (N ^ (-(3 / 2 : ℝ)) * P) := add_le_add hδ0 hVbϖ
    _ = (2 + Cv * B * Cs) * (N ^ (-(3 / 2 : ℝ)) * P) := by ring

/-- The box term times `varpiS^a` is bounded by `M`. -/
private theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_boxM74 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (n : ℕ) (Cv : ℝ) (hCv : 0 ≤ Cv) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ l, 1 ≤ l → ∀ a ≤ n,
      (2 * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) +
        Cv * (T.pl.sigmaFlat l * T.pl.N l ^ (-(7 / 4 : ℝ)) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) /
          T.pl.varpiS l) *
        T.pl.varpiS l ^ a ≤ M := by
  have hκ := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨C₁, hC₁⟩ := hFS.sigma_psi
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨Ce, hCe0, hseed⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_seedScale74 NStar Cr Cg K hK χ₀ hχ η T hT
        hNreg hCrle Cv hCv
  obtain ⟨l₀, hl₀⟩ := hFS.exceptional n
  set B : ℝ := max 1 C₁
  have hB1 : 1 ≤ B := le_max_left _ _
  set G : ℝ := max 1 (B * Real.sqrt κc * Cs)
  have hG1 : 1 ≤ G := le_max_left _ _
  set V : ℕ → ℕ → ℝ := fun l a ↦
    (2 * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) +
      Cv * (T.pl.sigmaFlat l * T.pl.N l ^ (-(7 / 4 : ℝ)) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) /
        T.pl.varpiS l) *
      T.pl.varpiS l ^ a with hVdef
  have hV0 : ∀ l, 1 ≤ l → ∀ a, 0 ≤ V l a := by
    intro l hl a
    obtain ⟨hNe, -, -, -, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hl
    have hN1 : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hN0 : 0 < T.pl.N l := by linarith
    have hNleq : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
    have hP0 : 0 ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β) := by
      unfold LayerParams.gauge; rw [← hNleq]; exact Real.rpow_nonneg (Real.log_nonneg hN1) _
    have hϖ : 0 < T.pl.varpiS l := (hFS.pos l).2
    simp only [hVdef]
    exact mul_nonneg (add_nonneg (by positivity)
        (div_nonneg (mul_nonneg hCv (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg hN0.le _)) hP0)) hϖ.le)) (pow_nonneg hϖ.le a)
  set Mg : ℝ := Ce * G ^ n with hMg
  set M : ℝ := Mg + ∑ l ∈ Finset.range l₀, ∑ a ∈ Finset.range (n + 1), if 1 ≤
      l then V l a else 0 with hMdef
  have hT0 : ∀ l a, 0 ≤ (if 1 ≤ l then V l a else 0) := by grind
  have hS0 : 0 ≤ ∑ l ∈ Finset.range l₀, ∑ a ∈ Finset.range (n + 1), (if 1 ≤ l then V l a else 0) :=
    Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun a _ ↦ hT0 l a
  refine ⟨M, by rw [hMdef, hMg]; positivity, fun l hl a ha ↦ ?_⟩
  change V l a ≤ M
  rcases Nat.lt_or_ge l l₀ with hlt | hge
  · have h1 : V l a ≤ ∑ a' ∈ Finset.range (n + 1), (if 1 ≤ l then V l a' else 0) := by
      have := Finset.single_le_sum (f := fun a' ↦ if 1 ≤ l then V l a' else 0)
        (fun a' _ ↦ hT0 l a') (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))
      simpa [hl] using this
    have h2 : ∑ a' ∈ Finset.range (n + 1), (if 1 ≤ l then V l a' else 0) ≤
        ∑ l' ∈ Finset.range l₀, ∑ a' ∈ Finset.range (n + 1), (if 1 ≤ l' then V l' a' else 0) :=
      Finset.single_le_sum (f := fun l' ↦ ∑ a' ∈ Finset.range (n + 1),
        (if 1 ≤ l' then V l' a' else 0))
        (fun l' _ ↦ Finset.sum_nonneg fun a' _ ↦ hT0 l' a') (Finset.mem_range.mpr hlt)
    rw [hMdef]; linarith [h1.trans h2, show 0 ≤ Mg by rw [hMg]; positivity]
  · have hguard : n ≤ Tower.m0β (T.pl.P l).β := hl₀ l hge
    obtain ⟨hNe, -, -, hP, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hl
    set N : ℝ := T.pl.N l
    set β : ℝ := (T.pl.P l).β
    have hβ : 0 < β := (T.pl.P l).β_pos
    have hβle : β ≤ 1 / 80 := (T.pl.P l).β_le
    have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hN0 : 0 < N := by linarith
    have hψ : 0 < T.pl.psi0 (l + 1) := (hFS.pos l).1
    have hϖ : 0 < T.pl.varpiS l := (hFS.pos l).2
    have hψle1 : T.pl.psi0 (l + 1) ≤ 1 := by
      have h :=
        (Tower.schedule_sizes_ring _ T Cg (l + 1) (hT.state (l + 1) (by omega))).1 (l + 1)
          (by omega) le_rfl
      linarith [h.2.1]
    have hσle : T.pl.sigmaFlat l ≤ Real.sqrt κc * Cs * N ^ (3 / 2 * β) := by
      have hs := hsize l hl
      have hX : 0 < N ^ (3 / 2 * β) := Real.rpow_pos_of_pos hN0 _
      have hsqA : Real.sqrt (T.pl.Aflat l) ≤ Cs * T.pl.psi0 (l + 1) ^ 2 * N ^ (3 / 2 * β) := by
        have h1 := mul_le_mul_of_nonneg_right hs hX.le
        rw [mul_comm (N ^ (-(3 / 2 * β))) _, mul_assoc, ← Real.rpow_add hN0, show -(3 / 2 * β) +
            3 / 2 * β = 0 by ring,
          Real.rpow_zero, mul_one] at h1
        exact h1
      have hψ2 : T.pl.psi0 (l + 1) ^ 2 ≤ 1 := by nlinarith
      unfold TowerData.sigmaFlat
      rw [Real.sqrt_mul hκ.le]
      calc Real.sqrt κc * Real.sqrt (T.pl.Aflat l) ≤
            Real.sqrt κc * (Cs * T.pl.psi0 (l + 1) ^ 2 * N ^ (3 / 2 * β)) :=
            mul_le_mul_of_nonneg_left hsqA (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt κc * (Cs * 1 * N ^ (3 / 2 * β)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ2 (by linarith)) hX.le
        _ = Real.sqrt κc * Cs * N ^ (3 / 2 * β) := by ring
    have hϖle : T.pl.varpiS l ≤ G * N ^ (3 / 2 * β) := by
      calc T.pl.varpiS l ≤ C₁ * T.pl.sigmaFlat l * T.pl.psi0 (l + 1) := (hC₁ l).2
        _ ≤ B * T.pl.sigmaFlat l * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
                hψle1 hψ.le
            exact mul_nonneg (zero_le_one.trans hB1) (Real.sqrt_nonneg _)
        _ ≤ B * (Real.sqrt κc * Cs * N ^ (3 / 2 * β)) * 1 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hσle (zero_le_one.trans hB1)) zero_le_one
        _ = (B * Real.sqrt κc * Cs) * N ^ (3 / 2 * β) := by ring
        _ ≤ G * N ^ (3 / 2 * β) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN0.le _)
    have hϖa : T.pl.varpiS l ^ a ≤ G ^ n * N ^ (3 / 2 * β * a) := by
      calc T.pl.varpiS l ^ a ≤ (G * N ^ (3 / 2 * β)) ^ a := pow_le_pow_left₀ hϖ.le hϖle a
        _ = G ^ a * N ^ (3 / 2 * β * a) := by
          rw [mul_pow, ← Real.rpow_natCast (N ^ (3 / 2 * β)) a, ← Real.rpow_mul hN0.le]
        _ ≤ G ^ n * N ^ (3 / 2 * β * a) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG1 ha) (Real.rpow_nonneg hN0.le _)
    have hm0 := timeReg_layer_ampRows_ring_s_cyl_6_aux_m0β_mul β hβ
    have haR : (a : ℝ) ≤ (Tower.m0β β : ℝ) := by exact_mod_cast ha.trans hguard
    have hexp : -(3 / 2 : ℝ) + β / 4 + 3 / 2 * β * a ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left haR (show (0 : ℝ) ≤ 3 / 2 * β by positivity)]
    have hNpow : N ^ (-(3 / 2 : ℝ)) * N ^ (β / 4) * N ^ (3 / 2 * β * a) ≤ 1 := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hN1 hexp
    have hs := hseed l hl
    calc V l a ≤ (Ce * (N ^ (-(3 / 2 : ℝ)) * (T.pl.P l).gauge (Cg β))) * T.pl.varpiS l ^ a :=
          mul_le_mul_of_nonneg_right hs (pow_nonneg hϖ.le a)
      _ ≤ (Ce * (N ^ (-(3 / 2 : ℝ)) * N ^ (β / 4))) * (G ^ n * N ^ (3 / 2 * β * a)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg hN0.le _)) hCe0) hϖa
            (pow_nonneg hϖ.le a) (by positivity)
      _ = Ce * G ^ n * (N ^ (-(3 / 2 : ℝ)) * N ^ (β / 4) * N ^ (3 / 2 * β * a)) := by ring
      _ ≤ Ce * G ^ n * 1 := mul_le_mul_of_nonneg_left hNpow (by positivity)
      _ = Mg := by rw [hMg, mul_one]
      _ ≤ M := by rw [hMdef]; linarith

/-- For an exponent with `-2 + 2 β ≤ e β`, the clock-weighted seed plus a velocity term at most
`Cv σ N ^ e P` is a fixed multiple of `σ N ^ e P`. -/
theorem varpiS_mul_seed_add_le_mul_sigmaFlat_rpow (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (Cv : ℝ) (hCv : 0 ≤ Cv) (e : ℝ → ℝ) (he : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → -2 + 2 * β ≤ e β) :
    ∃ CfN : ℝ, 0 ≤ CfN ∧ ∀ l : ℕ, ∀ Vbl : ℝ,
      Vbl ≤ Cv * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ e (T.betaL (max l 1)) *
        T.gaugeL Cg (max l 1)) →
      T.pl.varpiS l *
        (2 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1))) + Vbl ≤
        CfN * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ e (T.betaL (max l 1)) *
          T.gaugeL Cg (max l 1)) := by
  obtain ⟨B, hB1, hB⟩ := siteRows_of_nodeRows_ring_s_cyl_6_auxv_varpi_le_sigma NStar Cr Cg K
      hK χ₀ hχ η T hT
  obtain ⟨_, hclk⟩ := siteRows_of_nodeRows_ring_s_cyl_6_auxv_clockFloor NStar Cr Cg K
      hK χ₀ hχ η T hT
  refine ⟨2 * B + Cv, by positivity, fun l Vbl hVbl ↦ ?_⟩
  set m : ℕ := max l 1 with hmdef
  have hm : 1 ≤ m := le_max_right _ _
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  unfold TowerData.betaL TowerData.gaugeL at hVbl ⊢
  set N : ℝ := T.pl.N m with hNdef
  set β : ℝ := (T.pl.P m).β with hβdef
  set P : ℝ := (T.pl.P m).gauge (Cg (T.pl.P m).β) with hPdef
  have hβ : 0 < β := (T.pl.P m).β_pos
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < N := by linarith
  have hNleq : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
  have hP0 : 0 ≤ P := by
    rw [hPdef]; unfold LayerParams.gauge; rw [← hNleq]; exact Real.rpow_nonneg
        (Real.log_nonneg hN1) _
  have hσ0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
  have hϖlm : T.pl.varpiS l ≤ T.pl.varpiS m := by grind
  have hϖσ : T.pl.varpiS l ≤ B * T.pl.sigmaFlat m := hϖlm.trans (hB m).1
  have hβle : β ≤ 1 / 80 := (T.pl.P m).β_le
  have h2 : N ^ (-2 + 2 * β) ≤ N ^ e β := Real.rpow_le_rpow_of_exponent_le hN1 (he β hβ hβle)
  have hA : T.pl.varpiS l * (2 * (N ^ (-2 + 2 * β) * P)) ≤
      2 * B * (T.pl.sigmaFlat m * N ^ e β * P) := by
    calc T.pl.varpiS l * (2 * (N ^ (-2 + 2 * β) * P)) ≤
          (B * T.pl.sigmaFlat m) * (2 * (N ^ e β * P)) :=
          mul_le_mul hϖσ (by nlinarith [mul_le_mul_of_nonneg_right h2 hP0]) (by positivity)
            (by positivity)
      _ = 2 * B * (T.pl.sigmaFlat m * N ^ e β * P) := by ring
  calc _ ≤ 2 * B * (T.pl.sigmaFlat m * N ^ e β * P) +
        Cv * (T.pl.sigmaFlat m * N ^ e β * P) := add_le_add hA hVbl
    _ = (2 * B + Cv) * (T.pl.sigmaFlat m * N ^ e β * P) := by ring

/-- Uniform bound `MN` of the box terms with the `N^(-7/4)` node velocity. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_MN74 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (n : ℕ) (Cv : ℝ) (hCv : 0 ≤ Cv) :
    ∃ MN : ℝ, 0 ≤ MN ∧ ∀ l : ℕ, ∀ a ≤ n, ∀ Vbl : ℝ, 0 ≤ Vbl →
      Vbl ≤ Cv * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-(7 / 4 : ℝ)) *
        T.gaugeL Cg (max l 1)) →
      (2 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1)) +
        Vbl / T.pl.varpiS l) * T.pl.varpiS l ^ a ≤ MN := by
  obtain ⟨M, hM0, hM⟩ := siteRows_of_nodeRows_ring_s_cyl_6_auxv_boxM74 NStar Cr Cg K hK χ₀ hχ η T hT
      hNreg hCrle n Cv hCv
  obtain ⟨hϖ0, hclk⟩ := siteRows_of_nodeRows_ring_s_cyl_6_auxv_clockFloor NStar Cr Cg K
      hK χ₀ hχ η T hT
  have hϖ1 : 0 < T.pl.varpiS 1 := (hclk 1).2.1
  set r : ℝ := T.pl.varpiS 1 / T.pl.varpiS 0 with hrdef
  have hr1 : 1 ≤ r := by rw [hrdef, le_div_iff₀ hϖ0, one_mul]; exact (hclk 1).1
  refine ⟨r * M, by positivity, fun l a ha Vbl hVbl0 hVbl ↦ ?_⟩
  set m : ℕ := max l 1 with hmdef
  have hm : 1 ≤ m := le_max_right _ _
  have hMm := hM m hm a ha
  unfold TowerData.gaugeL at hVbl ⊢
  try unfold TowerData.betaL
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNleq : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
  have hP0 : 0 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β) := by
    unfold LayerParams.gauge; rw [← hNleq]; exact Real.rpow_nonneg (Real.log_nonneg hN1) _
  set δ0 : ℝ :=
    2 * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β)) with hδ0def
  have hδ00 : 0 ≤ δ0 := by
    rw [hδ0def]; have := Real.rpow_nonneg (show (0 : ℝ) ≤ T.pl.N m by linarith)
        (-2 + 2 * (T.pl.P m).β); positivity
  set S : ℝ :=
    Cv * (T.pl.sigmaFlat m * T.pl.N m ^ (-(7 / 4 : ℝ)) *
        (T.pl.P m).gauge (Cg (T.pl.P m).β)) with hSdef
  have hϖm : 0 < T.pl.varpiS m := (hclk m).2.1
  have hϖl : 0 < T.pl.varpiS l := (hclk l).2.1
  rcases Nat.eq_zero_or_pos l with h0 | hpos
  · subst h0
    have hm1 : m = 1 := by rw [hmdef]; rfl
    rw [hm1] at hMm hϖm
    have h01 : T.pl.varpiS 0 ≤ T.pl.varpiS 1 := (hclk 1).1
    have hS0 : 0 ≤ S := le_trans hVbl0 hVbl
    have hpow : T.pl.varpiS 0 ^ a ≤ T.pl.varpiS 1 ^ a := pow_le_pow_left₀ hϖ0.le h01 a
    have hV : Vbl / T.pl.varpiS 0 ≤ r * (S / T.pl.varpiS 1) := by
      rw [hrdef, div_mul_div_comm, mul_comm (T.pl.varpiS 1) S, ← div_mul_div_comm,
          div_self hϖ1.ne', mul_comm, one_mul]
      exact div_le_div_of_nonneg_right hVbl hϖ0.le
    calc (δ0 + Vbl / T.pl.varpiS 0) * T.pl.varpiS 0 ^ a ≤
          (r * δ0 + r * (S / T.pl.varpiS 1)) * T.pl.varpiS 1 ^ a := by
          apply mul_le_mul (add_le_add (by nlinarith) hV) hpow (pow_nonneg hϖ0.le a)
          exact add_nonneg (by nlinarith) (mul_nonneg (by linarith) (div_nonneg hS0 hϖ1.le))
      _ = r * ((δ0 + S / T.pl.varpiS 1) * T.pl.varpiS 1 ^ a) := by ring
      _ ≤ r * M := mul_le_mul_of_nonneg_left hMm (by linarith)
  · have hml : m = l := by rw [hmdef, max_eq_left hpos]
    rw [hml] at hMm hϖm
    have hV : Vbl / T.pl.varpiS l ≤ S / T.pl.varpiS l := div_le_div_of_nonneg_right hVbl hϖl.le
    calc (δ0 + Vbl / T.pl.varpiS l) * T.pl.varpiS l ^ a ≤
          (δ0 + S / T.pl.varpiS l) * T.pl.varpiS l ^ a :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl hV) (pow_nonneg hϖl.le a)
      _ ≤ M := hMm
      _ = 1 * M := (one_mul _).symm
      _ ≤ r * M := mul_le_mul_of_nonneg_right hr1 hM0

/-- Uniform bound `MN` of the box terms with the `N^(-2+17β/8)` node velocity. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_MN (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (n : ℕ) (Cv : ℝ) (hCv : 0 ≤ Cv) :
    ∃ MN : ℝ, 0 ≤ MN ∧ ∀ l : ℕ, ∀ a ≤ n, ∀ Vbl : ℝ, 0 ≤ Vbl →
      Vbl ≤ Cv * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-2 + 17 / 8 * T.betaL (max l 1)) *
        T.gaugeL Cg (max l 1)) →
      (2 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1)) +
        Vbl / T.pl.varpiS l) * T.pl.varpiS l ^ a ≤ MN := by
  obtain ⟨MN, hMN0, hMN⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_MN74 NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n Cv hCv
  exact ⟨MN, hMN0, fun l a ha Vbl hVbl0 hVbl ↦
      hMN l a ha Vbl hVbl0 (hVbl.trans (mul_le_mul_of_nonneg_left
    (sigmaFlat_mul_rpow_mul_gauge_le_seven_fourths NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle
      _ (le_max_right l 1)) hCv))⟩

/-- The site gradient sums are at most `αN varpiS l`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_alphaN (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (CG CG0 : ℝ) (hCG : 0 ≤ CG) (hCG0 : 0 ≤ CG0) :
    ∃ αN : ℝ, 0 ≤ αN ∧ ∀ l : ℕ, ∀ Gb : ℕ → ℝ,
      (∀ i, 1 ≤ i → i < l → Gb i ≤ CG * T.pl.sigmaFlat i) →
      (1 ≤ l → Gb 0 ≤ CG0 * T.pl.sigmaFlat 1) →
      ∑ i ∈ Finset.range l, Gb i ≤ αN * T.pl.varpiS l := by
  obtain ⟨α, hα0, hα⟩ := siteRows_of_nodeRows_ring_s_cyl_6_auxv_alpha NStar Cr Cg K hK χ₀ hχ η T hT
      0 (1 / 2) CG CG0 (by norm_num) hCG hCG0
  refine ⟨α, hα0, fun l Gb hGb hGb0 ↦ ?_⟩
  have h := hα (max 1 (l - 1)) (le_max_left _ _) l (by omega) Gb hGb hGb0
  simpa using h

/-- `σ_flat N^(-2+17β/8) P varpiS^a` is bounded uniformly. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_s17pow (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ) :
    ∃ M' : ℝ, 0 ≤ M' ∧ ∀ l, 1 ≤ l → ∀ a ≤ n + 1,
      (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * (T.pl.P l).β) * T.gaugeL Cg l) *
        T.pl.varpiS l ^ a ≤ M' := by
  obtain ⟨M, hM0, hM⟩ := siteRows_of_nodeRows_ring_s_cyl_6_auxv_boxM74 NStar Cr Cg K hK χ₀ hχ η T hT
      hNreg hCrle (n + 2) 1 zero_le_one
  refine ⟨M, hM0, fun l hl a ha ↦ le_trans ?_ (hM l hl (a + 1) (by omega))⟩
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hl
  have hN1 : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNleq : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
  have hP0 : 0 ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β) := by
    unfold LayerParams.gauge; rw [← hNleq]; exact Real.rpow_nonneg (Real.log_nonneg hN1) _
  have hϖ : 0 < T.pl.varpiS l := ((SolutionConstruction.fan_sched NStar T.pl hT.toCore).pos l).2
  calc T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * (T.pl.P l).β) * T.gaugeL Cg l *
        T.pl.varpiS l ^ a
      ≤ T.pl.sigmaFlat l * T.pl.N l ^ (-(7 / 4 : ℝ)) * (T.pl.P l).gauge (Cg (T.pl.P l).β) *
        T.pl.varpiS l ^ a :=
        mul_le_mul_of_nonneg_right (sigmaFlat_mul_rpow_mul_gauge_le_seven_fourths NStar Cr Cg K hK
          χ₀ hχ η T hT hNreg hCrle l hl)
          (pow_nonneg hϖ.le a)
    _ = 1 * (T.pl.sigmaFlat l * T.pl.N l ^ (-(7 / 4 : ℝ)) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) /
        T.pl.varpiS l *
        T.pl.varpiS l ^ (a + 1) := by rw [pow_succ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (pow_nonneg hϖ.le _)

/-- The amplitude error core is at most `Chc N^(-1/2)`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_CEcore (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (n : ℕ) (CS : ℝ) (hCS : 0 ≤ CS) :
    ∃ Chc : ℝ, 0 ≤ Chc ∧ ∀ l, 1 ≤ l → n ≤ Tower.m0β (T.pl.P l).β → ∀ d : ℕ, d ≤ 4 * (n + 1) →
      Real.sqrt (κc * T.pl.Aflat4 l) ≤ T.gaugeL Cg l → ∀ S : ℝ, 0 ≤ S →
      S * (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * T.gaugeL Cg l) ≤ CS * T.pl.N l ^ (-(4 / 5 : ℝ)) →
      T.gaugeL Cg l ^ d * ((T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l) +
          (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * (T.pl.P l).β) * T.gaugeL Cg l)) *
            Real.sqrt (κc * T.pl.Aflat4 l) * (1 + S) ≤
        Chc * T.pl.N l ^ (-(1 / 2 : ℝ)) := by
  have hκ := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  refine ⟨(1 + Real.sqrt κc * Cs) * (1 + CS), by positivity, ?_⟩
  intro l hl hguard d hd hκg S hS0 hS
  obtain ⟨hNe, -, -, hP, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hl
  set N : ℝ := T.pl.N l
  set β : ℝ := (T.pl.P l).β
  have hβ : 0 < β := (T.pl.P l).β_pos
  have hβle : β ≤ 1 / 80 := (T.pl.P l).β_le
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < N := by linarith
  have hNleq : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
  have hG0 : 0 ≤ T.gaugeL Cg l := by
    unfold TowerData.gaugeL LayerParams.gauge; rw [← hNleq]; exact Real.rpow_nonneg
        (Real.log_nonneg hN1) _
  have hGa : T.gaugeL Cg l ≤ N ^ (β / 4) := by unfold TowerData.gaugeL; exact hP
  have hψ : 0 < T.pl.psi0 (l + 1) := (hFS.pos l).1
  have hψle1 : T.pl.psi0 (l + 1) ≤ 1 := by
    have h := (Tower.schedule_sizes_ring _ T Cg (l + 1) (hT.state (l + 1) (by omega))).1 (l + 1)
        (by omega) le_rfl
    linarith [h.2.1]
  set D : ℝ := N ^ (-2 + 4 * β) * T.gaugeL Cg l with hDdef
  have hσle : T.pl.sigmaFlat l ≤ Real.sqrt κc * Cs * N ^ (3 / 2 * β) := by
    have hs := hsize l hl
    have hX : 0 < N ^ (3 / 2 * β) := Real.rpow_pos_of_pos hN0 _
    have hsqA : Real.sqrt (T.pl.Aflat l) ≤ Cs * T.pl.psi0 (l + 1) ^ 2 * N ^ (3 / 2 * β) := by
      have h1 := mul_le_mul_of_nonneg_right hs hX.le
      rw [mul_comm (N ^ (-(3 / 2 * β))) _, mul_assoc, ← Real.rpow_add hN0, show -(3 / 2 * β) +
          3 / 2 * β = 0 by ring,
        Real.rpow_zero, mul_one] at h1
      exact h1
    have hψ2 : T.pl.psi0 (l + 1) ^ 2 ≤ 1 := by nlinarith
    unfold TowerData.sigmaFlat
    rw [Real.sqrt_mul hκ.le]
    calc Real.sqrt κc * Real.sqrt (T.pl.Aflat l) ≤
          Real.sqrt κc * (Cs * T.pl.psi0 (l + 1) ^ 2 * N ^ (3 / 2 * β)) :=
          mul_le_mul_of_nonneg_left hsqA (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt κc * (Cs * 1 * N ^ (3 / 2 * β)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ2 (by linarith)) hX.le
      _ = Real.sqrt κc * Cs * N ^ (3 / 2 * β) := by ring
  have hs2 : N ^ (-2 + 2 * β) * T.gaugeL Cg l ≤ D := by
    rw [hDdef]; exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)) hG0
  have hs17 : T.pl.sigmaFlat l * N ^ (-2 + 17 / 8 * β) * T.gaugeL Cg l ≤ Real.sqrt κc * Cs * D := by
    have hexp : N ^ (3 / 2 * β) * N ^ (-2 + 17 / 8 * β) ≤ N ^ (-2 + 4 * β) := by
      rw [← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
    calc T.pl.sigmaFlat l * N ^ (-2 + 17 / 8 * β) * T.gaugeL Cg l ≤
          (Real.sqrt κc * Cs * N ^ (3 / 2 * β)) * N ^ (-2 + 17 / 8 * β) * T.gaugeL Cg l :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hσle (Real.rpow_nonneg hN0.le _)) hG0
      _ = Real.sqrt κc * Cs * ((N ^ (3 / 2 * β) * N ^ (-2 + 17 / 8 * β)) * T.gaugeL Cg l) := by ring
      _ ≤ Real.sqrt κc * Cs * D := by
        rw [hDdef]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hG0)
            (by positivity)
  have hsum : N ^ (-2 + 2 * β) * T.gaugeL Cg l + T.pl.sigmaFlat l * N ^ (-2 + 17 / 8 * β) *
      T.gaugeL Cg l ≤ (1 + Real.sqrt κc * Cs) * D := by
    linarith
  have hGpow : T.gaugeL Cg l ^ d * Real.sqrt (κc * T.pl.Aflat4 l) ≤
      N ^ (β / 4 * ((d + 1 : ℕ) : ℝ)) := by
    calc T.gaugeL Cg l ^ d * Real.sqrt (κc * T.pl.Aflat4 l) ≤
          T.gaugeL Cg l ^ d * T.gaugeL Cg l := mul_le_mul_of_nonneg_left hκg (pow_nonneg hG0 d)
      _ = T.gaugeL Cg l ^ (d + 1) := by ring
      _ ≤ (N ^ (β / 4)) ^ (d + 1) := pow_le_pow_left₀ hG0 hGa _
      _ = N ^ (β / 4 * ((d + 1 : ℕ) : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
  have hD45 : D ≤ N ^ (-(4 / 5 : ℝ)) := by
    rw [hDdef]
    calc N ^ (-2 + 4 * β) * T.gaugeL Cg l ≤
          N ^ (-2 + 4 * β) * N ^ (β / 4) := mul_le_mul_of_nonneg_left hGa
          (Real.rpow_nonneg hN0.le _)
      _ = N ^ (-2 + 4 * β + β / 4) := by rw [← Real.rpow_add hN0]
      _ ≤ N ^ (-(4 / 5 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  have h1S : D * (1 + S) ≤ (1 + CS) * N ^ (-(4 / 5 : ℝ)) := by linarith
  have hm0 := timeReg_layer_ampRows_ring_s_cyl_6_aux_m0β_mul β hβ
  have hnR : (n : ℝ) ≤ (Tower.m0β β : ℝ) := by exact_mod_cast hguard
  have hdR : (d : ℝ) ≤ 4 * ((n : ℝ) + 1) := by exact_mod_cast hd
  have hexp : β / 4 * ((d + 1 : ℕ) : ℝ) + (-(4 / 5 : ℝ)) ≤ -(1 / 2 : ℝ) := by
    have h1 : β * (d : ℝ) ≤ β * (4 * ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left hdR hβ.le
    have h2 : ((n : ℝ) + 1) * β ≤ 1 / 8 + β := by nlinarith
    push_cast
    nlinarith
  calc T.gaugeL Cg l ^ d * (N ^ (-2 + 2 * β) * T.gaugeL Cg l + T.pl.sigmaFlat l * N ^
        (-2 + 17 / 8 * β) * T.gaugeL Cg l) *
        Real.sqrt (κc * T.pl.Aflat4 l) * (1 + S)
      = (T.gaugeL Cg l ^ d * Real.sqrt (κc * T.pl.Aflat4 l)) *
          ((N ^ (-2 + 2 * β) * T.gaugeL Cg l + T.pl.sigmaFlat l * N ^
            (-2 + 17 / 8 * β) * T.gaugeL Cg l) * (1 + S)) := by ring
    _ ≤ N ^ (β / 4 * ((d + 1 : ℕ) : ℝ)) * (((1 + Real.sqrt κc * Cs) * D) * (1 + S)) := by
        apply mul_le_mul hGpow (mul_le_mul_of_nonneg_right hsum (by linarith)) _
            (Real.rpow_nonneg hN0.le _)
        exact mul_nonneg (add_nonneg (mul_nonneg (Real.rpow_nonneg hN0.le _) hG0)
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hN0.le _)) hG0))
            (by linarith)
    _ = N ^ (β / 4 * ((d + 1 : ℕ) : ℝ)) * (1 + Real.sqrt κc * Cs) * (D * (1 + S)) := by ring
    _ ≤ N ^ (β / 4 * ((d + 1 : ℕ) : ℝ)) * (1 + Real.sqrt κc * Cs) *
        ((1 + CS) * N ^ (-(4 / 5 : ℝ))) :=
        mul_le_mul_of_nonneg_left h1S (by positivity)
    _ = (1 + Real.sqrt κc * Cs) * (1 + CS) *
        (N ^ (β / 4 * ((d + 1 : ℕ) : ℝ)) * N ^ (-(4 / 5 : ℝ))) := by ring
    _ = (1 + Real.sqrt κc * Cs) * (1 + CS) * N ^ (β / 4 * ((d + 1 : ℕ) : ℝ) + (-(4 / 5 : ℝ))) := by
      rw [← Real.rpow_add hN0]
    _ ≤ (1 + Real.sqrt κc * Cs) * (1 + CS) * N ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hexp) (by positivity)

/-- `N^(-1/2) ≤ Cp ψ₀ σ_flat`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_smallVsParkedHalf (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ m, 1 ≤ m → T.pl.N m ^ (-(1 / 2 : ℝ)) ≤
      Cp * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hκ := hT.kpos
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  refine ⟨Cs / Real.sqrt κc, by positivity, fun m hm ↦ ?_⟩
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  set N : ℝ := T.pl.N m
  set β : ℝ := (T.pl.P m).β
  have hβ := (T.pl.P m).β_pos
  have hβle := (T.pl.P m).β_le
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < N := by linarith
  have hψ : 0 < T.pl.psi0 (m + 1) := (hFS.pos m).1
  have hψle1 : T.pl.psi0 (m + 1) ≤ 1 := by
    have h := (Tower.schedule_sizes_ring _ T Cg (m + 1) (hT.state (m + 1) (by omega))).1 (m + 1)
        (by omega) le_rfl
    linarith [h.2.1]
  have hA1 := SolutionConstruction.fan_err_rows_aux_Aflat_ge NStar T.pl hT.toCore m
  have hNψ : N ^ (-(3 / 2 * β)) ≤ Cs * T.pl.psi0 (m + 1) ^ 2 := by
    have hs := hsize m hm
    have h1 : 1 ≤ Real.sqrt (T.pl.Aflat m) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hA1
    calc N ^ (-(3 / 2 * β)) = N ^ (-(3 / 2 * β)) * 1 := (mul_one _).symm
      _ ≤ N ^ (-(3 / 2 * β)) * Real.sqrt (T.pl.Aflat m) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN0.le _)
      _ ≤ Cs * T.pl.psi0 (m + 1) ^ 2 := hs
  have hσ : Real.sqrt κc ≤ T.pl.sigmaFlat m := by
    unfold TowerData.sigmaFlat; rw [Real.sqrt_mul hκ.le]
    calc Real.sqrt κc = Real.sqrt κc * 1 := (mul_one _).symm
      _ ≤ Real.sqrt κc * Real.sqrt (T.pl.Aflat m) := by cas
  have h45 : N ^ (-(1 / 2 : ℝ)) ≤ N ^ (-(3 / 2 * β)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  have hψ2 : T.pl.psi0 (m + 1) ^ 2 ≤ T.pl.psi0 (m + 1) := by nlinarith
  calc N ^ (-(1 / 2 : ℝ)) ≤ Cs * T.pl.psi0 (m + 1) ^ 2 := h45.trans hNψ
    _ ≤ Cs * T.pl.psi0 (m + 1) := mul_le_mul_of_nonneg_left hψ2 (by linarith)
    _ = Cs / Real.sqrt κc * (T.pl.psi0 (m + 1) * Real.sqrt κc) := by field_simp
    _ ≤ Cs / Real.sqrt κc * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ hψ.le) (by positivity)

/-- The velocity row `(Kc (envU + ψ σ)) ^ a` times `Kc σ N ^ (-2 + c β) P` is at most
`Dv σ N ^ (-2 + c' β) P ϖ ^ a` when `c + 1 / 8 = c'`. -/
theorem exists_envU_pow_mul_sigmaFlat_rpow_le (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ) (Kc : ℝ) (hKc : 1 ≤ Kc)
    (c c' : ℝ) (hc : c + 1 / 8 = c') :
    ∃ Dv : ℝ, 0 ≤ Dv ∧ ∀ i, 1 ≤ i → ∀ a ≤ n + 1,
      (Kc * (envU Cg T n i + T.pl.psi0 (i + 1) * T.pl.sigmaFlat i)) ^ a *
          (Kc * (T.pl.sigmaFlat i * T.pl.N i ^ (-2 + c * (T.pl.P i).β) *
            (T.pl.P i).gauge (Cg (T.pl.P i).β))) ≤
        Dv * (T.pl.sigmaFlat i * T.pl.N i ^ (-2 + c' * (T.pl.P i).β) *
          (T.pl.P i).gauge (Cg (T.pl.P i).β)) * T.pl.varpiS i ^ a := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨C₁, hC₁⟩ := hFS.sigma_psi
  obtain ⟨U, hU1, hU⟩ := Snd_scale4_ring_aux_unit NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  have hϖ0 : 0 < T.pl.varpiS 0 := (hFS.pos 0).2
  set B : ℝ := max 1 C₁
  have hB1 : 1 ≤ B := le_max_left _ _
  set W : ℝ := max 1 ((T.pl.varpiS 0)⁻¹ ^ (n + 1))
  have hW1 : 1 ≤ W := le_max_left _ _
  refine ⟨Kc ^ (n + 1) * 2 ^ (n + 1) * (U * W + B ^ (n + 1)) * Kc,
      by positivity, fun i hi a ha ↦ ?_⟩
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle i hi
  set N : ℝ := T.pl.N i
  set β : ℝ := (T.pl.P i).β
  have hβ : 0 < β := (T.pl.P i).β_pos
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < N := by linarith
  have hψpos : 0 < T.pl.psi0 (i + 1) := (hFS.pos i).1
  have hϖpos : 0 < T.pl.varpiS i := (hFS.pos i).2
  have hϖmono : T.pl.varpiS 0 ≤ T.pl.varpiS i := by
    obtain ⟨q, hq0, hq1, hlad⟩ := hFS.varpi_ladder
    have hstep : ∀ j, T.pl.varpiS j ≤ T.pl.varpiS (j + 1) := fun j ↦
      (hlad j).trans (by nlinarith [(hFS.pos (j + 1)).2])
    have : ∀ j, T.pl.varpiS 0 ≤ T.pl.varpiS j := fun j ↦ by
      induction j with
      | zero => exact le_rfl
      | succ j ih => exact ih.trans (hstep j)
    exact this i
  have hσ0 : 0 ≤ T.pl.sigmaFlat i := by unfold TowerData.sigmaFlat; exact Real.sqrt_nonneg _
  have hψσϖ : T.pl.psi0 (i + 1) * T.pl.sigmaFlat i ≤ B * T.pl.varpiS i := by
    calc T.pl.psi0 (i + 1) * T.pl.sigmaFlat i = T.pl.sigmaFlat i * T.pl.psi0 (i + 1) := mul_comm _ _
      _ ≤ C₁ * T.pl.varpiS i := (hC₁ i).1
      _ ≤ B * T.pl.varpiS i := mul_le_mul_of_nonneg_right (le_max_right _ _) hϖpos.le
  have hun0 : 0 ≤ envU Cg T n i := by
    unfold envU
    have hK0 : 0 ≤ Layer.Kreg n (T.pl.P i).β := by unfold Layer.Kreg; positivity
    exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (Real.log_nonneg hN1) _)) (pow_nonneg (by
      have :=
        (Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle i hi).2.1; linarith) 3)
  have hψσ0 : 0 ≤ T.pl.psi0 (i + 1) * T.pl.sigmaFlat i := mul_nonneg hψpos.le hσ0
  have hunj : envU Cg T n i ^ a ≤ U * N ^ (β / 8) := hU i hi a ha
  have hWj : (T.pl.varpiS 0)⁻¹ ^ a ≤ W := by
    rcases le_or_gt 1 ((T.pl.varpiS 0)⁻¹) with h1 | h1
    · exact (pow_le_pow_right₀ h1 (by omega)).trans (le_max_right _ _)
    · exact (pow_le_one₀ (by positivity) h1.le).trans hW1
  have hun_cur : envU Cg T n i ^ a ≤ U * W * N ^ (β / 8) * T.pl.varpiS i ^ a := by
    have hratio : 1 ≤ (T.pl.varpiS 0)⁻¹ ^ a * T.pl.varpiS i ^ a := by
      rw [← mul_pow]
      apply one_le_pow₀
      rw [inv_mul_eq_div]
      exact (one_le_div hϖ0).mpr hϖmono
    have hX8 : 0 ≤ U * N ^ (β / 8) := mul_nonneg (by linarith) (Real.rpow_nonneg hNpos.le _)
    calc envU Cg T n i ^ a ≤ U * N ^ (β / 8) * 1 := by rw [mul_one]; exact hunj
      _ ≤ U * N ^ (β / 8) * ((T.pl.varpiS 0)⁻¹ ^ a * T.pl.varpiS i ^ a) :=
        mul_le_mul_of_nonneg_left hratio hX8
      _ ≤ U * N ^ (β / 8) * (W * T.pl.varpiS i ^ a) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWj (pow_nonneg hϖpos.le _)) hX8
      _ = U * W * N ^ (β / 8) * T.pl.varpiS i ^ a := by ring
  have hψσj : (T.pl.psi0 (i + 1) * T.pl.sigmaFlat i) ^ a ≤ B ^ (n + 1) * T.pl.varpiS i ^ a := by
    calc (T.pl.psi0 (i + 1) * T.pl.sigmaFlat i) ^ a ≤
          (B * T.pl.varpiS i) ^ a := pow_le_pow_left₀ hψσ0 hψσϖ a
      _ = B ^ a * T.pl.varpiS i ^ a := mul_pow _ _ _
      _ ≤ B ^ (n + 1) * T.pl.varpiS i ^ a :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by omega)) (pow_nonneg hϖpos.le _)
  have hN8 : 1 ≤ N ^ (β / 8) := Real.one_le_rpow hN1 (by positivity)
  have hbr : (Kc * (envU Cg T n i + T.pl.psi0 (i + 1) * T.pl.sigmaFlat i)) ^ a ≤
      Kc ^ (n + 1) * 2 ^ (n + 1) * (U * W + B ^ (n + 1)) * N ^ (β / 8) * T.pl.varpiS i ^ a := by
    have hK : Kc ^ a ≤ Kc ^ (n + 1) := pow_le_pow_right₀ hKc (by omega)
    have h2 : (2 : ℝ) ^ a ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsum : envU Cg T n i ^ a + (T.pl.psi0 (i + 1) * T.pl.sigmaFlat i) ^ a ≤
        (U * W + B ^ (n + 1)) * N ^ (β / 8) * T.pl.varpiS i ^ a := by
      have hB' : B ^ (n + 1) * T.pl.varpiS i ^ a ≤
          B ^ (n + 1) * N ^ (β / 8) * T.pl.varpiS i ^ a := by
        have : B ^ (n + 1) * T.pl.varpiS i ^ a * 1 ≤
            B ^ (n + 1) * T.pl.varpiS i ^ a * N ^ (β / 8) :=
          mul_le_mul_of_nonneg_left hN8 (by positivity)
        linarith [this]
      calc envU Cg T n i ^ a + (T.pl.psi0 (i + 1) * T.pl.sigmaFlat i) ^ a
          ≤ U * W * N ^ (β / 8) * T.pl.varpiS i ^ a + B ^ (n + 1) * N ^ (β / 8) * T.pl.varpiS i ^
            a := add_le_add hun_cur (hψσj.trans hB')
        _ = (U * W + B ^ (n + 1)) * N ^ (β / 8) * T.pl.varpiS i ^ a := by ring
    have hs0 : 0 ≤ envU Cg T n i ^ a + (T.pl.psi0 (i + 1) * T.pl.sigmaFlat i) ^ a :=
      add_nonneg (pow_nonneg hun0 _) (pow_nonneg hψσ0 _)
    calc (Kc * (envU Cg T n i + T.pl.psi0 (i + 1) * T.pl.sigmaFlat i)) ^ a
        = Kc ^ a * (envU Cg T n i + T.pl.psi0 (i + 1) * T.pl.sigmaFlat i) ^ a := mul_pow _ _ _
      _ ≤ Kc ^ a * (2 ^ a * (envU Cg T n i ^ a + (T.pl.psi0 (i + 1) * T.pl.sigmaFlat i) ^ a)) :=
          mul_le_mul_of_nonneg_left (fan_err_rows_aux_add_pow _ _ hun0 hψσ0 a)
            (pow_nonneg (by linarith) _)
      _ ≤ Kc ^ (n + 1) * (2 ^ (n + 1) *
          ((U * W + B ^ (n + 1)) * N ^ (β / 8) * T.pl.varpiS i ^ a)) :=
          mul_le_mul hK (mul_le_mul h2 hsum hs0 (by positivity)) (by positivity) (by positivity)
      _ = Kc ^ (n + 1) * 2 ^ (n + 1) * (U * W + B ^ (n + 1)) * N ^ (β / 8) *
          T.pl.varpiS i ^ a := by ring
  have hg0 : 0 ≤ (T.pl.P i).gauge (Cg β) := by
    unfold LayerParams.gauge
    have hNm : T.pl.N i = (T.pl.P i).N := by simp [TowerData.N, show i ≠ 0 by omega]
    exact Real.rpow_nonneg (Real.log_nonneg (by rw [← hNm]; exact hN1)) _
  have hNcomb : N ^ (β / 8) * N ^ (-2 + c * β) = N ^ (-2 + c' * β) := by
    rw [← Real.rpow_add hNpos, ← hc]; congr 1; ring
  set A : ℝ := Kc ^ (n + 1) * 2 ^ (n + 1) * (U * W + B ^ (n + 1)) with hAdef
  have hV0 : 0 ≤ Kc * (T.pl.sigmaFlat i * N ^ (-2 + c * β) * (T.pl.P i).gauge (Cg β)) :=
    mul_nonneg (by linarith) (mul_nonneg (mul_nonneg hσ0 (Real.rpow_nonneg hNpos.le _)) hg0)
  calc (Kc * (envU Cg T n i + T.pl.psi0 (i + 1) * T.pl.sigmaFlat i)) ^ a *
          (Kc * (T.pl.sigmaFlat i * T.pl.N i ^ (-2 + c * (T.pl.P i).β) *
            (T.pl.P i).gauge (Cg (T.pl.P i).β)))
      ≤ (A * N ^ (β / 8) * T.pl.varpiS i ^ a) *
        (Kc * (T.pl.sigmaFlat i * N ^ (-2 + c * β) * (T.pl.P i).gauge (Cg β))) :=
        mul_le_mul_of_nonneg_right hbr hV0
    _ = (A * Kc) * (T.pl.sigmaFlat i * (N ^ (β / 8) * N ^ (-2 + c * β)) * (T.pl.P i).gauge (Cg β)) *
        T.pl.varpiS i ^ a := by ring
    _ = (A * Kc) * (T.pl.sigmaFlat i * N ^ (-2 + c' * β) * (T.pl.P i).gauge (Cg β)) *
        T.pl.varpiS i ^ a := by rw [hNcomb]
    _ = _ := by rw [hAdef]

/-- The box constant `Hc` with the `N^(-7/4)` node velocity. -/
private theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_boxHc74 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (n : ℕ) (Kc Kw Crr Cv Cb Jc : ℝ) (hKc : 1 ≤ Kc) (hKw : 0 ≤ Kw) (hCrr : 0 ≤ Crr) (hCv : 0 ≤ Cv)
    (hCb : 0 ≤ Cb) (hJc : 0 ≤ Jc)
    (L : ℕ → ℝ) (hL : ∀ i, 1 ≤ i → 0 ≤ L i ∧ L i ≤ Kc * envU Cg T n i)
    (AF : ℕ → ℕ → ℕ → ℝ) (hAF0 : ∀ i p kk, 0 ≤ AF i p kk)
    (Chat : ℝ) (hChat : 0 ≤ Chat) (F : ℕ → ℝ)
    (hAFle : ∀ i, 1 ≤ i → ∀ p ≤ n, ∀ kk ≤ n + 2, AF i p kk ≤
      Chat * F i * (1 + L i) ^ n * (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^
      (((3 * n + 2 : ℕ)) : ℝ))
    (hAFbase : ∀ p ≤ n, ∀ kk ≤ n + 2, AF 0 p kk ≤ Cb) (hA4 : ∀ i, 1 ≤ i → 1 ≤ T.pl.Aflat4 i)
    (hF : ∀ l, 1 ≤ l → ∀ i, 1 ≤ i → i < l → F i ≤ Jc * T.pl.N l ^ (1 / 5 : ℝ)) :
    ∃ Hc : ℝ, 0 ≤ Hc ∧ ∀ l, 1 ≤ l →
      (∑ i ∈ Finset.range l, 2 *
        (2 ^ n * Kw * (Crr * Kw * ∑ p ∈ Finset.range (n + 1),
          ∑ q ∈ Finset.range (n + 1), AF i p (q + 2)))) *
        (2 * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) +
          Cv * (T.pl.sigmaFlat l * T.pl.N l ^ (-(7 / 4 : ℝ)) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) /
            T.pl.varpiS l) ≤ Hc := by
  have hκ := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨U, hU1, hU⟩ := Snd_scale4_ring_aux_unit NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  obtain ⟨Ce, hCe0, hseed⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_seedScale74 NStar Cr Cg K hK χ₀ hχ η T hT
        hNreg hCrle Cv hCv
  have hsumPow := siteRows_of_nodeRows_ring_s_cyl_6_auxv_olderPowSum NStar Cr Cg K hK χ₀ hχ η T hT
      hNreg hCrle ((3 * n + 4 : ℕ) : ℝ)
    (by push_cast; linarith)
  obtain ⟨l₀, hl₀⟩ := hFS.exceptional n
  have hroom := fun m hm ↦ Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have hN1 : ∀ m, 1 ≤ m → 1 ≤ T.pl.N m :=
    fun m hm ↦ le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) (hroom m hm).1
  set hfun : ℕ → ℝ := fun l ↦ ∑ i ∈ Finset.range l,
      2 * (2 ^ n * Kw * (Crr * Kw * ∑ p ∈ Finset.range (n + 1),
        ∑ q ∈ Finset.range (n + 1), AF i p (q + 2))) with hhdef
  set seed : ℕ → ℝ := fun l ↦
      2 * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) +
      Cv * (T.pl.sigmaFlat l * T.pl.N l ^ (-(7 / 4 : ℝ)) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) /
        T.pl.varpiS l with hseeddef
  have hh0 : ∀ l, 0 ≤ hfun l := fun l ↦ by
    simp only [hhdef]
    exact Finset.sum_nonneg fun i _ ↦ by
      have : 0 ≤ ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), AF i p (q + 2) :=
        Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hAF0 i p (q + 2)
      positivity
  have hgauge0 : ∀ l, 1 ≤ l → 0 ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β) := fun l hl ↦ by
    have hNleq : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
    unfold LayerParams.gauge; rw [← hNleq]; exact Real.rpow_nonneg (Real.log_nonneg (hN1 l hl)) _
  have hseed0 : ∀ l, 1 ≤ l → 0 ≤ seed l := fun l hl ↦ by
    have hN0 : 0 < T.pl.N l := by linarith [hN1 l hl]
    simp only [hseeddef]
    exact add_nonneg (by have := hgauge0 l hl; positivity)
        (div_nonneg (mul_nonneg hCv (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg hN0.le _)) (hgauge0 l hl))) (hFS.pos l).2.le)
  set Hg : ℝ := 2 * (2 ^ n * Kw * (Crr * Kw)) * ((n + 1 : ℕ) : ℝ) ^ 2 * Ce *
      (Cb + 2 * (Chat * 2 ^ (n + 1) * Jc * Kc ^ n * U * Real.sqrt κc)) with hHgdef
  have hHg0 : 0 ≤ Hg := by rw [hHgdef]; positivity
  set Hc : ℝ := Hg + ∑ l ∈ Finset.range l₀, (if 1 ≤ l then hfun l * seed l else 0) with hHcdef
  have hT0 : ∀ l, 0 ≤ (if 1 ≤ l then hfun l * seed l else 0) := fun l ↦ by
    split_ifs with h
    · exact mul_nonneg (hh0 l) (hseed0 l h)
    · exact le_rfl
  refine ⟨Hc,
      by rw [hHcdef]; exact add_nonneg hHg0 (Finset.sum_nonneg fun l _ ↦ hT0 l), fun l hl ↦ ?_⟩
  change hfun l * seed l ≤ Hc
  rcases Nat.lt_or_ge l l₀ with hlt | hge
  · have h1 : hfun l * seed l ≤ ∑ l' ∈ Finset.range l₀,
        (if 1 ≤ l' then hfun l' * seed l' else 0) := by
      have := Finset.single_le_sum (f := fun l' ↦ if 1 ≤ l' then hfun l' * seed l' else 0)
          (fun l' _ ↦ hT0 l') (Finset.mem_range.mpr hlt)
      simpa [hl] using this
    rw [hHcdef]; linarith
  have hguard : n ≤ Tower.m0β (T.pl.P l).β := hl₀ l hge
  set N : ℝ := T.pl.N l
  set β : ℝ := (T.pl.P l).β
  have hNl1 := hN1 l hl
  have hNl0 : 0 < N := by linarith
  have hX5 : 0 ≤ Jc * N ^ (1 / 5 : ℝ) := mul_nonneg hJc (Real.rpow_nonneg hNl0.le _)
  have hAFi : ∀ i, 1 ≤ i → i < l → ∀ p ∈ Finset.range (n + 1), ∀ q ∈ Finset.range (n + 1),
      AF i p (q + 2) ≤ (Jc * N ^ (1 / 5 : ℝ)) * (Chat * 2 ^ (n + 1) * Kc ^ n * U * Real.sqrt κc) *
        T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ) := by
    intro i hi hil p hp q hq
    have hp' : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hq' : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hNi1 := hN1 i hi
    have hNi0 : 0 < T.pl.N i := by linarith
    have hNieq : T.pl.N i = (T.pl.P i).N := by simp [TowerData.N, show i ≠ 0 by omega]
    obtain ⟨hL0, hLle⟩ := hL i hi
    have h0 := hAFle i hi p hp' (q + 2) (by omega)
    have hcf := hF l hl i hi hil
    have hνθ : T.pl.nu i * (T.pl.P i).thetaPark ≤ Real.sqrt κc * T.pl.N i := by
      unfold TowerData.nu LayerParams.thetaPark
      rw [← hNieq]
      have hs : Real.sqrt (κc / T.pl.Aflat4 i) ≤ Real.sqrt κc :=
        Real.sqrt_le_sqrt (div_le_self hκ.le (hA4 i hi))
      have hθ : T.pl.N i ^ (-1 + (T.pl.P i).β) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hNi1 (by linarith [(T.pl.P i).β_le])
      calc T.pl.N i * Real.sqrt (κc / T.pl.Aflat4 i) * T.pl.N i ^ (-1 + (T.pl.P i).β) ≤
            T.pl.N i * Real.sqrt κc * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs hNi0.le) hθ (Real.rpow_nonneg hNi0.le _)
              (by positivity)
        _ = Real.sqrt κc * T.pl.N i := by ring
    have hνθ0 : 0 ≤ T.pl.nu i * (T.pl.P i).thetaPark := by
      unfold TowerData.nu LayerParams.thetaPark; rw [← hNieq]
      exact mul_nonneg (mul_nonneg hNi0.le (Real.sqrt_nonneg _)) (Real.rpow_nonneg hNi0.le _)
    have hLn : L i ^ n ≤ Kc ^ n * U * T.pl.N i := by
      have h1 : L i ^ n ≤ Kc ^ n * envU Cg T n i ^ n := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hL0 hLle n
      have h2 : envU Cg T n i ^ n ≤ U * T.pl.N i ^ ((T.pl.P i).β / 8) := hU i hi n (by omega)
      have h3 : T.pl.N i ^ ((T.pl.P i).β / 8) ≤ T.pl.N i := by
        calc T.pl.N i ^ ((T.pl.P i).β / 8) ≤ T.pl.N i ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hNi1
                (by linarith [(T.pl.P i).β_le, (T.pl.P i).β_pos])
          _ = T.pl.N i := Real.rpow_one _
      calc L i ^ n ≤ Kc ^ n * envU Cg T n i ^ n := h1
        _ ≤ Kc ^ n * (U * T.pl.N i) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith)))
              (pow_nonneg (by linarith) _)
        _ = Kc ^ n * U * T.pl.N i := by ring
    have hKU1 : 1 ≤ Kc ^ n * U * T.pl.N i := by
      have : 1 ≤ Kc ^ n := one_le_pow₀ hKc
      nlinarith [mul_le_mul this hU1 zero_le_one (by positivity),
          mul_le_mul (le_refl (Kc ^ n * U)) hNi1 zero_le_one (by positivity)]
    have h1L : (1 + L i) ^ n ≤ 2 ^ (n + 1) * Kc ^ n * U * T.pl.N i := by
      have ha := fan_err_rows_aux_add_pow (1 : ℝ) (L i) zero_le_one hL0 n
      rw [one_pow] at ha
      calc (1 + L i) ^ n ≤ 2 ^ n * (1 + L i ^ n) := ha
        _ ≤ 2 ^ n * (Kc ^ n * U * T.pl.N i + Kc ^ n * U * T.pl.N i) :=
          mul_le_mul_of_nonneg_left (add_le_add hKU1 hLn) (by positivity)
        _ = 2 ^ (n + 1) * Kc ^ n * U * T.pl.N i := by rw [pow_succ]; ring
    have hcomb : T.pl.N i * T.pl.N i * T.pl.N i ^ (((3 * n + 2 : ℕ)) : ℝ) =
        T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ) := by
      rw [show T.pl.N i * T.pl.N i = T.pl.N i ^ (1 : ℝ) * T.pl.N i ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hNi0, ← Real.rpow_add hNi0]; push_cast; ring_nf
    have hX5' : 0 ≤ Jc * N ^ (1 / 5 : ℝ) := hX5
    calc AF i p (q + 2) ≤ _ := h0
      _ ≤ Chat * (Jc * N ^ (1 / 5 : ℝ)) * (2 ^ (n + 1) * Kc ^ n * U * T.pl.N i) *
          (Real.sqrt κc * T.pl.N i) * T.pl.N i ^ (((3 * n + 2 : ℕ)) : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNi0.le _)
          apply mul_le_mul _ hνθ hνθ0 (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hcf hChat) h1L (pow_nonneg (by linarith) _)
              (mul_nonneg hChat hX5')
      _ = (Jc * N ^ (1 / 5 : ℝ)) * (Chat * 2 ^ (n + 1) * Kc ^ n * U * Real.sqrt κc) *
          (T.pl.N i * T.pl.N i * T.pl.N i ^ (((3 * n + 2 : ℕ)) : ℝ)) := by ring
      _ = _ := by rw [hcomb]
  set Y : ℝ := (Jc * N ^ (1 / 5 : ℝ)) * (Chat * 2 ^ (n + 1) * Kc ^ n * U * Real.sqrt κc) with hYdef
  have hY0 : 0 ≤ Y := by rw [hYdef]; positivity
  have hinner : ∀ i ∈ Finset.range l, ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
      AF i p (q + 2) ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 * (if i = 0 then Cb else Y * T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ)) := by
    intro i hi
    have hil : i < l := Finset.mem_range.mp hi
    have hbd : ∀ p ∈ Finset.range (n + 1), ∀ q ∈ Finset.range (n + 1),
        AF i p (q + 2) ≤ (if i = 0 then Cb else Y * T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ)) := by
      intro p hp q hq
      split_ifs with h0
      · subst h0; exact hAFbase p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) (q + 2)
            (by have := Finset.mem_range.mp hq; omega)
      · exact hAFi i (by omega) hil p hp q hq
    calc _ ≤ ∑ _ ∈ Finset.range (n + 1), ∑ _ ∈ Finset.range (n + 1),
          (if i = 0 then Cb else Y * T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ)) :=
          Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hbd p hp q hq
      _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul];
            push_cast; ring
  have hsplitsum : ∑ i ∈ Finset.range l,
      (if i = 0 then Cb else Y * T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ)) =
      Cb + Y * ∑ i ∈ Finset.Ico 1 l, T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < l by omega),
        ite_eq_left rfl, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [ite_eq_right (by have := (Finset.mem_Ico.mp hi).1; omega)]
  have hh : hfun l ≤ 2 * (2 ^ n * Kw * (Crr * Kw)) * ((n + 1 : ℕ) : ℝ) ^ 2 *
      (Cb + Y * (2 * N ^ (((3 * n + 4 : ℕ) : ℝ) * (β / 4)))) := by
    have hS := hsumPow l hl
    calc hfun l ≤ ∑ i ∈ Finset.range l,
          2 *
          (2 ^ n * Kw * (Crr * Kw *
            (((n + 1 : ℕ) : ℝ) ^ 2 * (if i =
              0 then Cb else Y * T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ))))) := by
          simp only [hhdef]
          exact Finset.sum_le_sum fun i hi ↦ by
            have := hinner i hi
            exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left this (by positivity)) (by positivity)) (by norm_num)
      _ = 2 * (2 ^ n * Kw * (Crr * Kw)) * ((n + 1 : ℕ) : ℝ) ^ 2 * ∑ i ∈ Finset.range l,
          (if i = 0 then Cb else Y * T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 2 * (2 ^ n * Kw * (Crr * Kw)) * ((n + 1 : ℕ) : ℝ) ^ 2 * (Cb + Y * ∑ i ∈ Finset.Ico 1 l,
          T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ)) := by rw [hsplitsum]
      _ ≤ 2 * (2 ^ n * Kw * (Crr * Kw)) * ((n + 1 : ℕ) : ℝ) ^ 2 *
          (Cb + Y * (2 * N ^ (((3 * n + 4 : ℕ) : ℝ) * (β / 4)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hS hY0)
  have hs := hseed l hl
  set D : ℝ := T.pl.N l ^ (-(3 / 2 : ℝ)) * (T.pl.P l).gauge (Cg (T.pl.P l).β) with hDdef
  set D4 : ℝ := T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β) with hD4def
  have hDD : D = N ^ (1 / 2 - 4 * β) * D4 := by
    rw [hDdef, hD4def, ← mul_assoc, ← Real.rpow_add hNl0]; congr 2; ring
  have hNβ0 : 0 ≤ N ^ (1 / 2 - 4 * β) := Real.rpow_nonneg hNl0.le _
  have habsC := siteRows_of_nodeRows_ring_s_cyl_6_auxv_constAbsorb NStar Cr Cg K hK χ₀ hχ η T hT
      hNreg hCrle n l hl hguard 1 zero_le_one
  rw [one_mul, one_mul] at habsC
  have habsP := siteRows_of_nodeRows_ring_s_cyl_6_auxv_olderPowAbsorb NStar Cr Cg K hK χ₀ hχ η T hT
      hNreg hCrle n (((3 * n + 4 : ℕ)) : ℝ)
    (by push_cast; linarith) l hl hguard
  have hβle' : β ≤ 1 / 80 := (T.pl.P l).β_le
  have hβpos' : 0 < β := (T.pl.P l).β_pos
  have hNinv : N ^ (1 / 2 - 4 * β) * N ^ (-(1 : ℝ)) ≤ 1 := by
    rw [← Real.rpow_add hNl0]; exact Real.rpow_le_one_of_one_le_of_nonpos hNl1 (by linarith)
  have hN15 : N ^ (1 / 2 - 4 * β) * (N ^ (1 / 5 : ℝ) * N ^ (-(1 : ℝ))) ≤ 1 := by
    rw [← Real.rpow_add hNl0, ← Real.rpow_add hNl0]; exact Real.rpow_le_one_of_one_le_of_nonpos
        hNl1 (by linarith)
  have hYterm : Y * (2 * N ^ (((3 * n + 4 : ℕ) : ℝ) * (β / 4))) * D ≤
      2 * (Chat * 2 ^ (n + 1) * Jc * Kc ^ n * U * Real.sqrt κc) := by
    calc Y * (2 * N ^ (((3 * n + 4 : ℕ) : ℝ) * (β / 4))) * D
        = N ^ (1 / 2 - 4 * β) * ((Chat * 2 ^ (n + 1) * Jc * Kc ^ n * U * Real.sqrt κc) * N ^
          (1 / 5 : ℝ) * (2 * N ^ (((3 * n + 4 : ℕ) : ℝ) * (β / 4)) * D4)) := by
          rw [hYdef, hDD]; ring
      _ ≤ N ^ (1 / 2 - 4 * β) * ((Chat * 2 ^ (n + 1) * Jc * Kc ^ n * U * Real.sqrt κc) * N ^
          (1 / 5 : ℝ) * (2 * N ^ (-(1 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habsP (by positivity)) hNβ0
      _ = 2 * (Chat * 2 ^ (n + 1) * Jc * Kc ^ n * U * Real.sqrt κc) *
          (N ^ (1 / 2 - 4 * β) * (N ^ (1 / 5 : ℝ) * N ^ (-(1 : ℝ)))) := by ring
      _ ≤ 2 * (Chat * 2 ^ (n + 1) * Jc * Kc ^ n * U * Real.sqrt κc) * 1 :=
        mul_le_mul_of_nonneg_left hN15 (by positivity)
      _ = _ := mul_one _
  have hCbterm : Cb * D ≤ Cb := by
    have hD4le : D4 ≤ N ^ (-(1 : ℝ)) := by linarith [habsC]
    calc Cb * D = Cb * (N ^ (1 / 2 - 4 * β) * D4) := by rw [hDD]
      _ ≤ Cb * (N ^ (1 / 2 - 4 * β) * N ^ (-(1 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD4le hNβ0) hCb
      _ ≤ Cb * 1 := mul_le_mul_of_nonneg_left hNinv hCb
      _ = Cb := mul_one _
  calc hfun l * seed l ≤ (2 * (2 ^ n * Kw * (Crr * Kw)) * ((n + 1 : ℕ) : ℝ) ^ 2 *
        (Cb + Y * (2 * N ^ (((3 * n + 4 : ℕ) : ℝ) * (β / 4))))) * (Ce * D) :=
        mul_le_mul hh hs (hseed0 l hl) (by positivity)
    _ = 2 * (2 ^ n * Kw * (Crr * Kw)) * ((n + 1 : ℕ) : ℝ) ^ 2 * Ce *
        (Cb * D + Y * (2 * N ^ (((3 * n + 4 : ℕ) : ℝ) * (β / 4))) * D) := by ring
    _ ≤ 2 * (2 ^ n * Kw * (Crr * Kw)) * ((n + 1 : ℕ) : ℝ) ^ 2 * Ce *
        (Cb + 2 * (Chat * 2 ^ (n + 1) * Jc * Kc ^ n * U * Real.sqrt κc)) :=
        mul_le_mul_of_nonneg_left (add_le_add hCbterm hYterm) (by positivity)
    _ = Hg := by rw [hHgdef]
    _ ≤ Hc := by
      rw [hHcdef]; linarith [Finset.sum_nonneg fun l' (_ : l' ∈ Finset.range l₀) ↦ hT0 l']

/-- Uniform box constant `HcN` with the `N^(-7/4)` node velocity. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_HcN74 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (n : ℕ) (Kc Cv Cb Jc : ℝ) (hKc : 1 ≤ Kc) (hCv : 0 ≤ Cv) (hCb : 0 ≤ Cb) (hJc : 0 ≤ Jc)
    (L : ℕ → ℝ) (hL : ∀ i, 1 ≤ i → 0 ≤ L i ∧ L i ≤ Kc * envU Cg T n i)
    (AF : ℕ → ℕ → ℕ → ℝ) (hAF0 : ∀ i p kk, 0 ≤ AF i p kk)
    (Chat : ℝ) (hChat : 0 ≤ Chat) (F : ℕ → ℝ)
    (hAFle : ∀ i, 1 ≤ i → ∀ p ≤ n, ∀ kk ≤ n + 2, AF i p kk ≤
      Chat * F i * (1 + L i) ^ n * (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^
      (((3 * n + 2 : ℕ)) : ℝ))
    (hAFbase : ∀ p ≤ n, ∀ kk ≤ n + 2, AF 0 p kk ≤ Cb) (hA4 : ∀ i, 1 ≤ i → 1 ≤ T.pl.Aflat4 i)
    (hF : ∀ l, 1 ≤ l → ∀ i, 1 ≤ i → i < l → F i ≤ Jc * T.pl.N l ^ (1 / 5 : ℝ)) :
    ∃ HcN : ℝ, 0 ≤ HcN ∧ ∀ l : ℕ, ∀ Vbl : ℝ, 0 ≤ Vbl →
      Vbl ≤ Cv * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-(7 / 4 : ℝ)) *
        T.gaugeL Cg (max l 1)) →
      (∑ i ∈ Finset.range l, ∑ p ∈ Finset.range (n + 1),
        ∑ q ∈ Finset.range (n + 1), AF i p (q + 2)) *
        (2 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1)) +
          Vbl / T.pl.varpiS l) ≤ HcN := by
  obtain ⟨Hc, hHc0, hHc⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_boxHc74 NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n Kc 1
        (1 / 2) Cv Cb Jc
    hKc zero_le_one (by norm_num) hCv hCb hJc L hL AF hAF0 Chat hChat F hAFle hAFbase hA4 hF
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  refine ⟨Hc, hHc0, fun l Vbl hVbl0 hVbl ↦ ?_⟩
  rcases Nat.eq_zero_or_pos l with h0 | hpos
  · subst h0; simp only [Finset.range_zero, Finset.sum_empty, zero_le,
        sup_of_le_right, zero_mul]; exact hHc0
  have hml : max l 1 = l := max_eq_left hpos
  rw [hml] at hVbl ⊢
  unfold TowerData.gaugeL at hVbl ⊢
  try unfold TowerData.betaL
  have h := hHc l hpos
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hpos
  have hN1 : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNleq : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
  have hP0 : 0 ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β) := by
    unfold LayerParams.gauge; rw [← hNleq]; exact Real.rpow_nonneg (Real.log_nonneg hN1) _
  have hϖ : 0 < T.pl.varpiS l := (hFS.pos l).2
  set seedV : ℝ := 2 * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) +
      Vbl / T.pl.varpiS l with hsV
  set seedS : ℝ := 2 * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) +
      Cv * (T.pl.sigmaFlat l * T.pl.N l ^ (-(7 / 4 : ℝ)) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) /
        T.pl.varpiS l with hsS
  have hVS : seedV ≤ seedS := by
    rw [hsV, hsS]; exact add_le_add le_rfl (div_le_div_of_nonneg_right hVbl hϖ.le)
  have hV0 : 0 ≤ seedV := by positivity
  have hS0 : ∀ i, 0 ≤ ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
      AF i p (q + 2) := fun i ↦
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hAF0 i p (q + 2)
  have hsum : ∑ i ∈ Finset.range l, ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
      AF i p (q + 2) ≤
      ∑ i ∈ Finset.range l, 2 *
        (2 ^ n * (1 : ℝ) * (1 / 2 * 1 * ∑ p ∈ Finset.range (n + 1),
          ∑ q ∈ Finset.range (n + 1), AF i p (q + 2))) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    calc _ = 1 * ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
          AF i p (q + 2) := (one_mul _).symm
      _ ≤ 2 ^ n * ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), AF i p (q + 2) :=
        mul_le_mul_of_nonneg_right h2n (hS0 i)
      _ = _ := by ring
  have hbig0 : 0 ≤ ∑ i ∈ Finset.range l,
      2 * (2 ^ n * (1 : ℝ) * (1 / 2 * 1 * ∑ p ∈ Finset.range (n + 1),
        ∑ q ∈ Finset.range (n + 1), AF i p (q + 2))) :=
    Finset.sum_nonneg fun i _ ↦ by have := hS0 i; positivity
  calc _ ≤ (∑ i ∈ Finset.range l,
        2 * (2 ^ n * (1 : ℝ) * (1 / 2 * 1 * ∑ p ∈ Finset.range (n + 1),
          ∑ q ∈ Finset.range (n + 1), AF i p (q + 2)))) * seedS :=
        mul_le_mul hsum hVS hV0 hbig0
    _ ≤ Hc := h

/-- Uniform box constant `HcN` with the `N^(-2+17β/8)` node velocity. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_HcNT (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (n : ℕ) (Kc Cv Cb Jc : ℝ) (hKc : 1 ≤ Kc) (hCv : 0 ≤ Cv) (hCb : 0 ≤ Cb) (hJc : 0 ≤ Jc)
    (L : ℕ → ℝ) (hL : ∀ i, 1 ≤ i → 0 ≤ L i ∧ L i ≤ Kc * envU Cg T n i)
    (AF : ℕ → ℕ → ℕ → ℝ) (hAF0 : ∀ i p kk, 0 ≤ AF i p kk)
    (Chat : ℝ) (hChat : 0 ≤ Chat) (F : ℕ → ℝ)
    (hAFle : ∀ i, 1 ≤ i → ∀ p ≤ n, ∀ kk ≤ n + 2, AF i p kk ≤
      Chat * F i * (1 + L i) ^ n * (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^
      (((3 * n + 2 : ℕ)) : ℝ))
    (hAFbase : ∀ p ≤ n, ∀ kk ≤ n + 2, AF 0 p kk ≤ Cb) (hA4 : ∀ i, 1 ≤ i → 1 ≤ T.pl.Aflat4 i)
    (hF : ∀ l, 1 ≤ l → ∀ i, 1 ≤ i → i < l → F i ≤ Jc * T.pl.N l ^ (1 / 5 : ℝ)) :
    ∃ HcN : ℝ, 0 ≤ HcN ∧ ∀ l : ℕ, ∀ Vbl : ℝ, 0 ≤ Vbl →
      Vbl ≤ Cv * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-2 + 17 / 8 * T.betaL (max l 1)) *
        T.gaugeL Cg (max l 1)) →
      (∑ i ∈ Finset.range l, ∑ p ∈ Finset.range (n + 1),
        ∑ q ∈ Finset.range (n + 1), AF i p (q + 2)) *
        (2 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1)) +
          Vbl / T.pl.varpiS l) ≤ HcN := by
  obtain ⟨HcN, hHcN0, hHcN⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_HcN74 NStar Cr Cg K hK χ₀ hχ η T hT hNreg
        hCrle n Kc Cv Cb Jc
    hKc hCv hCb hJc L hL AF hAF0 Chat hChat F hAFle hAFbase hA4 hF
  exact ⟨HcN, hHcN0, fun l Vbl hVbl0 hVbl ↦ hHcN l Vbl hVbl0 (hVbl.trans (mul_le_mul_of_nonneg_left
    (sigmaFlat_mul_rpow_mul_gauge_le_seven_fourths NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle
      _ (le_max_right l 1)) hCv))⟩

/-- The swirl error sums times `N^(-2+4β) P` are at most `CS N^(-4/5)`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_EbAbsorbT (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (n : ℕ) (Kc Jc : ℝ) (hKc : 1 ≤ Kc) (hJc : 0 ≤ Jc) (Cb : ℕ → ℕ → ℝ) (hCb : ∀ p q, 0 ≤ Cb p q)
    (L : ℕ → ℝ) (hL : ∀ i, 1 ≤ i → 0 ≤ L i ∧ L i ≤ Kc * envU Cg T n i)
    (Eθ : ℕ → ℕ → ℕ → ℝ) (Chat : ℝ) (hChat : 0 ≤ Chat) (F : ℕ → ℝ)
    (hEle : ∀ i, 1 ≤ i → ∀ p ≤ n, ∀ kk ≤ n + 2, Eθ i p kk ≤
      Chat * F i * (1 + L i) ^ n * (T.pl.P i).thetaPark * T.pl.N i ^ (((3 * n + 3 : ℕ)) : ℝ))
    (hEbase : ∀ p ≤ n, ∀ kk ≤ n + 2, Eθ 0 p kk ≤ Cb p kk)
    (hF : ∀ l, 1 ≤ l → ∀ i, 1 ≤ i → i < l → F i ≤ Jc * T.pl.N l ^ (1 / 5 : ℝ)) :
    ∃ CS : ℝ, 0 ≤ CS ∧ ∀ l, 1 ≤ l → n ≤ Tower.m0β (T.pl.P l).β →
      (∑ i ∈ Finset.range l, ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
          Eθ i p (q + 2)) *
        (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * T.gaugeL Cg l) ≤ CS * T.pl.N l ^ (-(4 / 5 : ℝ)) := by
  obtain ⟨U, hU1, hU⟩ := Snd_scale4_ring_aux_unit NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  have hroom := fun m hm ↦ Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have hN1 : ∀ m, 1 ≤ m → 1 ≤ T.pl.N m :=
    fun m hm ↦ le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) (hroom m hm).1
  have hsum := siteRows_of_nodeRows_ring_s_cyl_6_auxv_olderPowSum NStar Cr Cg K hK χ₀ hχ η T hT
      hNreg hCrle ((3 * n + 4 : ℕ) : ℝ)
    (by push_cast; linarith)
  set CB : ℝ := ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), Cb p (q + 2) with hCBdef
  have hCB0 : 0 ≤ CB := Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hCb p (q + 2)
  refine ⟨CB + ((n + 1 : ℕ) : ℝ) ^ 2 * (Chat * 2 ^ (n + 1) * Kc ^ n * U) * 2 *
      Jc, by positivity, ?_⟩
  intro l hl hguard
  have hNl1 := hN1 l hl
  have hNl0 : 0 < T.pl.N l := by linarith
  set N : ℝ := T.pl.N l
  have hNleq : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
  have hG0 : 0 ≤ T.gaugeL Cg l := by
    unfold TowerData.gaugeL LayerParams.gauge; rw [← hNleq]; exact Real.rpow_nonneg
        (Real.log_nonneg hNl1) _
  set D : ℝ := N ^ (-2 + 4 * (T.pl.P l).β) * T.gaugeL Cg l with hDdef
  have hD0 : 0 ≤ D := by rw [hDdef]; exact mul_nonneg (Real.rpow_nonneg hNl0.le _) hG0
  have hX5 : 0 ≤ Jc * N ^ (1 / 5 : ℝ) := mul_nonneg hJc (Real.rpow_nonneg hNl0.le _)
  set Y : ℝ := (Jc * N ^ (1 / 5 : ℝ)) * (Chat * 2 ^ (n + 1) * Kc ^ n * U) with hYdef
  have hAFi : ∀ i, 1 ≤ i → i < l → ∀ p ∈ Finset.range (n + 1), ∀ q ∈ Finset.range (n + 1),
      Eθ i p (q + 2) ≤ Y * T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ) := by
    intro i hi hil p hp q hq
    have hp' : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hq' : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hNi1 := hN1 i hi
    have hNi0 : 0 < T.pl.N i := by linarith
    have hNieq : T.pl.N i = (T.pl.P i).N := by simp [TowerData.N, show i ≠ 0 by omega]
    obtain ⟨hL0, hLle⟩ := hL i hi
    have h0 := hEle i hi p hp' (q + 2) (by omega)
    have hcf := hF l hl i hi hil
    have hθ : (T.pl.P i).thetaPark ≤ 1 := by
      unfold LayerParams.thetaPark; rw [← hNieq]
      exact Real.rpow_le_one_of_one_le_of_nonpos hNi1 (by linarith [(T.pl.P i).β_le])
    have hθ0 : 0 ≤ (T.pl.P i).thetaPark := by
      unfold LayerParams.thetaPark; rw [← hNieq]; exact Real.rpow_nonneg hNi0.le _
    have hLn : L i ^ n ≤ Kc ^ n * U * T.pl.N i := by
      have h1 : L i ^ n ≤ Kc ^ n * envU Cg T n i ^ n := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hL0 hLle n
      have h2 : envU Cg T n i ^ n ≤ U * T.pl.N i ^ ((T.pl.P i).β / 8) := hU i hi n (by omega)
      have h3 : T.pl.N i ^ ((T.pl.P i).β / 8) ≤ T.pl.N i := by
        calc T.pl.N i ^ ((T.pl.P i).β / 8) ≤ T.pl.N i ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hNi1
                (by linarith [(T.pl.P i).β_le, (T.pl.P i).β_pos])
          _ = T.pl.N i := Real.rpow_one _
      calc L i ^ n ≤ Kc ^ n * envU Cg T n i ^ n := h1
        _ ≤ Kc ^ n * (U * T.pl.N i) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith)))
              (pow_nonneg (by linarith) _)
        _ = Kc ^ n * U * T.pl.N i := by ring
    have hKU1 : 1 ≤ Kc ^ n * U * T.pl.N i := by
      have : 1 ≤ Kc ^ n := one_le_pow₀ hKc
      nlinarith [mul_le_mul this hU1 zero_le_one (by positivity),
          mul_le_mul (le_refl (Kc ^ n * U)) hNi1 zero_le_one (by positivity)]
    have h1L : (1 + L i) ^ n ≤ 2 ^ (n + 1) * Kc ^ n * U * T.pl.N i := by
      have ha := fan_err_rows_aux_add_pow (1 : ℝ) (L i) zero_le_one hL0 n
      rw [one_pow] at ha
      calc (1 + L i) ^ n ≤ 2 ^ n * (1 + L i ^ n) := ha
        _ ≤ 2 ^ n * (Kc ^ n * U * T.pl.N i + Kc ^ n * U * T.pl.N i) :=
          mul_le_mul_of_nonneg_left (add_le_add hKU1 hLn) (by positivity)
        _ = 2 ^ (n + 1) * Kc ^ n * U * T.pl.N i := by rw [pow_succ]; ring
    have hcomb : T.pl.N i * T.pl.N i ^ (((3 * n + 3 : ℕ)) : ℝ) =
        T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ) := by
      rw [show T.pl.N i * T.pl.N i ^ (((3 * n + 3 : ℕ)) : ℝ) =
          T.pl.N i ^ (1 : ℝ) * T.pl.N i ^ (((3 * n + 3 : ℕ)) : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hNi0]; push_cast; ring_nf
    calc Eθ i p (q + 2) ≤ _ := h0
      _ ≤ Chat * (Jc * N ^ (1 / 5 : ℝ)) * (2 ^ (n + 1) * Kc ^ n * U * T.pl.N i) * 1 * T.pl.N i ^
          (((3 * n + 3 : ℕ)) : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNi0.le _)
          apply mul_le_mul _ hθ hθ0 (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hcf hChat) h1L (pow_nonneg (by linarith) _)
              (mul_nonneg hChat hX5)
      _ = (Jc * N ^ (1 / 5 : ℝ)) * (Chat * 2 ^ (n + 1) * Kc ^ n * U) *
          (T.pl.N i * T.pl.N i ^ (((3 * n + 3 : ℕ)) : ℝ)) := by ring
      _ = Y * T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ) := by rw [hcomb, hYdef]
  have hinner : ∀ i ∈ Finset.range l, ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
      Eθ i p (q + 2) ≤
      (if i = 0 then CB else ((n + 1 : ℕ) : ℝ) ^ 2 * (Y * T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ))) := by
    intro i hi
    have hil : i < l := Finset.mem_range.mp hi
    by_cases h0 : i = 0
    · subst h0; rw [ite_eq_left rfl, hCBdef]
      exact Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦
        hEbase p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) (q + 2)
          (by have := Finset.mem_range.mp hq; omega)
    · rw [ite_eq_right h0]
      calc ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), Eθ i p (q + 2)
          ≤ ∑ _ ∈ Finset.range (n + 1), ∑ _ ∈ Finset.range (n + 1),
            Y * T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ) :=
            Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦
              hAFi i (by omega) hil p hp q hq
        _ = _ := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul];
              push_cast; ring
  have hsplitsum : ∑ i ∈ Finset.range l,
      (if i = 0 then CB else ((n + 1 : ℕ) : ℝ) ^ 2 * (Y * T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ))) =
      CB + ((n + 1 : ℕ) : ℝ) ^ 2 * Y * ∑ i ∈ Finset.Ico 1 l,
        T.pl.N i ^ (((3 * n + 4 : ℕ)) : ℝ) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < l by omega),
        ite_eq_left rfl, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [ite_eq_right (by have := (Finset.mem_Ico.mp hi).1; omega)]; ring
  have hS : (∑ i ∈ Finset.range l, ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
      Eθ i p (q + 2)) ≤
      CB + ((n + 1 : ℕ) : ℝ) ^ 2 * Y * (2 * N ^ (((3 * n + 4 : ℕ) : ℝ) * ((T.pl.P l).β / 4))) := by
    refine (Finset.sum_le_sum hinner).trans ?_
    rw [hsplitsum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsum l hl) (by positivity))
  have habsC := siteRows_of_nodeRows_ring_s_cyl_6_auxv_constAbsorb NStar Cr Cg K hK χ₀ hχ η T hT
      hNreg hCrle n l hl hguard CB hCB0
  have habsP := siteRows_of_nodeRows_ring_s_cyl_6_auxv_olderPowAbsorb NStar Cr Cg K hK χ₀ hχ η T hT
      hNreg hCrle n (((3 * n + 4 : ℕ)) : ℝ)
    (by push_cast; linarith) l hl hguard
  have hD' : D = T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β) := by
    rw [hDdef]; unfold TowerData.gaugeL; rfl
  have hN45 : N ^ (-(1 : ℝ)) ≤ N ^ (-(4 / 5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hNl1 (by norm_num)
  have hN15 : N ^ (1 / 5 : ℝ) * N ^ (-(1 : ℝ)) = N ^ (-(4 / 5 : ℝ)) := by
    rw [← Real.rpow_add hNl0]; norm_num
  calc _ ≤
        (CB + ((n + 1 : ℕ) : ℝ) ^ 2 * Y * (2 * N ^ (((3 * n + 4 : ℕ) : ℝ) * ((T.pl.P l).β / 4)))) *
        D := mul_le_mul_of_nonneg_right hS hD0
    _ = CB * D + ((n + 1 : ℕ) : ℝ) ^ 2 * (Chat * 2 ^ (n + 1) * Kc ^ n * U) * Jc * N ^ (1 / 5 : ℝ) *
        (2 * N ^ (((3 * n + 4 : ℕ) : ℝ) * ((T.pl.P l).β / 4)) * D) := by
        linarith
    _ ≤ CB * N ^ (-(1 : ℝ)) + ((n + 1 : ℕ) : ℝ) ^ 2 * (Chat * 2 ^ (n + 1) * Kc ^ n * U) * Jc * N ^
        (1 / 5 : ℝ) * (2 * N ^ (-(1 : ℝ))) := by
        rw [hD'] ; exact add_le_add habsC (mul_le_mul_of_nonneg_left habsP (by positivity))
    _ = CB * N ^ (-(1 : ℝ)) + ((n + 1 : ℕ) : ℝ) ^ 2 * (Chat * 2 ^ (n + 1) * Kc ^ n * U) * 2 * Jc *
        (N ^ (1 / 5 : ℝ) * N ^ (-(1 : ℝ))) := by ring
    _ ≤ CB * N ^ (-(4 / 5 : ℝ)) + ((n + 1 : ℕ) : ℝ) ^ 2 * (Chat * 2 ^ (n + 1) * Kc ^ n * U) * 2 *
        Jc * N ^ (-(4 / 5 : ℝ)) := by
        rw [hN15]; exact add_le_add (mul_le_mul_of_nonneg_left hN45 hCB0) le_rfl
    _ = (CB + ((n + 1 : ℕ) : ℝ) ^ 2 * (Chat * 2 ^ (n + 1) * Kc ^ n * U) * 2 * Jc) * N ^
        (-(4 / 5 : ℝ)) := by ring

end SolutionConstruction
end Ring
end EulerBlowup
