/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanErrors.StructGauge
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes

public import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsAbsorb.BoxTerms

/-!
# Absorption estimates for the site rows

Helpers for `siteRows_of_nodeRows_ring`: the lower bounds `A_flat m ≥ 3.2 N^β` and
`σ_flat m ≥ cσ N^(β/2)`, the amplitude error terms, and the estimates that absorb the child term
and the node velocity sums into one power of `sigmaFlat`
(`siteRows_of_nodeRows_ring_s_cyl_6_auxv_nodeVelSum17V2u`). The sums over the older layers and the
sequence `Bseq` are in `EulerBlowup.SolutionConstruction.LayerRows.SiteRowsAbsorb.OlderSums`,
and the seed and box terms in
`EulerBlowup.SolutionConstruction.LayerRows.SiteRowsAbsorb.BoxTerms`.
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

/-- The amplitude error terms are at most `KC ψ₀ σ_flat`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_hCET (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (n : ℕ) (CU Kw KE AΓ Np CR Kc Jc : ℝ) (hCU : 0 ≤ CU) (hKw : 0 ≤ Kw) (hKE : 0 ≤ KE)
    (hAΓ : 0 ≤ AΓ) (hNp : 0 ≤ Np) (hCR : 0 ≤ CR)
    (hKc : 1 ≤ Kc) (hJc : 0 ≤ Jc) (Cb : ℕ → ℕ → ℝ) (hCb : ∀ p q, 0 ≤ Cb p q)
    (Eθ : ℕ → ℕ → ℕ → ℝ) (hE0 : ∀ i p kk, 0 ≤ Eθ i p kk) (Chat : ℝ) (hChat : 0 ≤ Chat) (F : ℕ → ℝ)
    (L : ℕ → ℝ) (hL : ∀ i, 1 ≤ i → 0 ≤ L i ∧ L i ≤ Kc * envU Cg T n i)
    (hEle : ∀ i, 1 ≤ i → ∀ p ≤ n, ∀ kk ≤ n + 2, Eθ i p kk ≤
      Chat * F i * (1 + L i) ^ n * (T.pl.P i).thetaPark * T.pl.N i ^ (((3 * n + 3 : ℕ)) : ℝ))
    (hEbase : ∀ p ≤ n, ∀ kk ≤ n + 2, Eθ 0 p kk ≤ Cb p kk)
    (hκg : ∀ l, 1 ≤ l → Real.sqrt (κc * T.pl.Aflat4 l) ≤ T.gaugeL Cg l)
    (hF : ∀ l, 1 ≤ l → ∀ i, 1 ≤ i → i < l → F i ≤ Jc * T.pl.N l ^ (1 / 5 : ℝ)) :
    ∃ KC : ℝ, 0 ≤ KC ∧ ∀ l, 1 ≤ l →
      (2 ^ n * 1 * (2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) +
        2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1)) *
        ((max 1
          (2 ^ n * 1 * (2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) *
          (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) +
            2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) *
              (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1)) / ((2 : ℝ) ^
              (-(1 / 2 : ℝ))) ^ 2)) ^ n /
          ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) *
      (CU *
        ((KE * Kw * (∑ i ∈ Finset.range l, ∑ p ∈ Finset.range (n + 1),
          ∑ q ∈ Finset.range (n + 1), Eθ i p (q + 2)) *
          (1 + CR * CU * (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l) *
            T.pl.varpiS l ^ n) ^ n +
        KE *
          (1 + Np + CR * CU * (T.pl.sigmaFlat l * T.pl.N l ^
            (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l) * T.pl.varpiS l ^ n) ^ n * Kw * AΓ) *
        (CR * (T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l + T.pl.sigmaFlat l * T.pl.N l ^
          (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l)))) *
      Real.sqrt (κc * T.pl.Aflat4 l) ≤ KC * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) := by
  have hκ := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨M', hM'0, hM'⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_s17pow NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  obtain ⟨CS, hCS0, hCS⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_EbAbsorbT NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n Kc
        Jc hKc hJc Cb hCb L hL Eθ Chat hChat F hEle hEbase hF
  obtain ⟨Chc, hChc0, hChc⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_CEcore NStar Cr Cg K hK χ₀ hχ η T hT hNreg
        hCrle n CS hCS0
  obtain ⟨Cp, hCp0, hCp⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_smallVsParkedHalf NStar Cr Cg K hK χ₀ hχ η
        T hT hNreg hCrle
  obtain ⟨l₀, hl₀⟩ := hFS.exceptional n
  set R : ℝ := max 1 (Layer.rowG 18 n) with hRdef
  have hR1 : 1 ≤ R := le_max_left _ _
  set Mb : ℝ := CR * CU * M' with hMbdef
  have hMb0 : 0 ≤ Mb := by rw [hMbdef]; positivity
  set Cce : ℝ := 2 ^ (2 * n * n + 4 * n + 2) * R ^ (2 * n + 1) with hCcedef
  set KCg : ℝ := Cce * (CU * (KE * Kw * (1 + Np + Mb) ^ n * (1 + AΓ) * CR)) * Chc * Cp with hKCgdef
  have hKCg0 : 0 ≤ KCg := by rw [hKCgdef, hCcedef]; positivity
  set Xf : ℕ → ℝ := fun l ↦ Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1 with hXfdef
  set CEf : ℕ → ℝ := fun l ↦ 2 ^ n * 1 * (2 ^ n * 1 * Xf l + 2 ^ n * 1 * Xf l) *
      ((max 1 (2 ^ n * 1 * (2 ^ n * 1 * Xf l * Xf l + 2 ^ n * 1 * Xf l * Xf l) /
        ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) ^ n / ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) with hCEfdef
  set Sf : ℕ → ℝ := fun l ↦ ∑ i ∈ Finset.range l, ∑ p ∈ Finset.range (n + 1),
      ∑ q ∈ Finset.range (n + 1), Eθ i p (q + 2) with hSfdef
  set s17 : ℕ → ℝ := fun l ↦
      T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l with hs17def
  set s2 : ℕ → ℝ := fun l ↦ T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l with hs2def
  set Ebf : ℕ → ℝ := fun l ↦ CU * ((KE * Kw * Sf l * (1 + CR * CU * s17 l * T.pl.varpiS l ^ n) ^ n +
      KE * (1 + Np + CR * CU * s17 l * T.pl.varpiS l ^ n) ^ n * Kw * AΓ) * (CR *
        (s2 l + s17 l))) with hEbfdef
  set LHS : ℕ → ℝ := fun l ↦ CEf l * Ebf l * Real.sqrt (κc * T.pl.Aflat4 l) with hLHSdef
  set V : ℕ → ℝ := fun l ↦ LHS l / (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) with hVdef
  set KC : ℝ := KCg + ∑ l ∈ Finset.range l₀, |V l| with hKCdef
  refine ⟨KC, by rw [hKCdef]; exact add_nonneg hKCg0 (Finset.sum_nonneg fun l _ ↦ abs_nonneg _),
      fun l hl ↦ ?_⟩
  change LHS l ≤ KC * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)
  have hψ : 0 < T.pl.psi0 (l + 1) := (hFS.pos l).1
  have hσpos : 0 < T.pl.sigmaFlat l := by
    unfold TowerData.sigmaFlat
    have hA1 := SolutionConstruction.fan_err_rows_aux_Aflat_ge NStar T.pl hT.toCore l
    exact Real.sqrt_pos.2 (mul_pos hκ (by linarith))
  have hden : 0 < T.pl.psi0 (l + 1) * T.pl.sigmaFlat l := mul_pos hψ hσpos
  rcases Nat.lt_or_ge l l₀ with hlt | hge
  · have hV : LHS l = V l * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) := by rw [hVdef]; field_simp
    have h1 : |V l| ≤ ∑ l' ∈ Finset.range l₀, |V l'| :=
      Finset.single_le_sum (f := fun l' ↦ |V l'|) (fun l' _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hlt)
    rw [hV]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by rw [hKCdef]; linarith)) hden.le
  have hguard : n ≤ Tower.m0β (T.pl.P l).β := hl₀ l hge
  obtain ⟨hgCr0, hgCr, hg1⟩ :=
    timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le NStar Cr Cg K hK χ₀ hχ η T hT
        hNreg hCrle hCg l hl
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hl
  have hN1 : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < T.pl.N l := by linarith
  have hG0 : 0 ≤ T.gaugeL Cg l := by linarith
  have hϖ : 0 < T.pl.varpiS l := (hFS.pos l).2
  have hrowG : 0 ≤ Layer.rowG 18 n := by unfold Layer.rowG; positivity
  have hX0 : 0 ≤ Xf l := by
    simp only [hXfdef]; exact mul_nonneg (mul_nonneg hrowG hgCr0) zero_le_one
  have hXY : Xf l ≤ R * T.gaugeL Cg l := by
    simp only [hXfdef]; rw [mul_one]
    exact mul_le_mul (le_max_right _ _) hgCr hgCr0 (by positivity)
  have hY1 : 1 ≤ R * T.gaugeL Cg l := by nlinarith
  have hCE : CEf l ≤ Cce * T.gaugeL Cg l ^ (2 * n + 1) := by
    have h := timeReg_layer_ampRows_ring_s_cyl_6_aux_CE_le n (Xf l) (R * T.gaugeL Cg l) hX0 hY1 hXY
    simp only [hCEfdef]
    refine h.trans (le_of_eq ?_)
    rw [hCcedef, mul_pow]; ring
  have hCE0 : 0 ≤ CEf l := by positivity
  have hs170 : 0 ≤ s17 l := by
    simp only [hs17def]; exact mul_nonneg (mul_nonneg hσpos.le (Real.rpow_nonneg hN0.le _)) hG0
  have hs20 : 0 ≤ s2 l := by simp only [hs2def]; exact mul_nonneg (Real.rpow_nonneg hN0.le _) hG0
  have hMy : CR * CU * s17 l * T.pl.varpiS l ^ n ≤ Mb := by
    have h := hM' l hl n (by omega)
    simp only [hs17def]; unfold TowerData.betaL
    rw [hMbdef, mul_assoc (CR * CU)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hMy0 : 0 ≤ CR * CU * s17 l * T.pl.varpiS l ^ n := by positivity
  have hSf0 : 0 ≤ Sf l := by
    simp only [hSfdef]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
        hE0 i p (q + 2)
  have hEb : Ebf l ≤ (CU * (KE * Kw * (1 + Np + Mb) ^ n * (1 + AΓ) * CR)) *
      ((s2 l + s17 l) * (1 + Sf l)) := by
    simp only [hEbfdef]
    have hb1 : (1 + CR * CU * s17 l * T.pl.varpiS l ^ n) ^ n ≤ (1 + Np + Mb) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    have hb2 : (1 + Np + CR * CU * s17 l * T.pl.varpiS l ^ n) ^ n ≤ (1 + Np + Mb) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    have hP0 : 0 ≤ (1 + Np + Mb) ^ n := pow_nonneg (by positivity) n
    have hin : KE * Kw * Sf l * (1 + CR * CU * s17 l * T.pl.varpiS l ^ n) ^ n +
        KE * (1 + Np + CR * CU * s17 l * T.pl.varpiS l ^ n) ^ n * Kw * AΓ ≤
        KE * Kw * (1 + Np + Mb) ^ n * (1 + AΓ) * (1 + Sf l) := by
      have h1 : KE * Kw * Sf l * (1 + CR * CU * s17 l * T.pl.varpiS l ^ n) ^ n ≤
          KE * Kw * Sf l * (1 + Np + Mb) ^ n :=
        mul_le_mul_of_nonneg_left hb1 (by positivity)
      have h2 : KE * (1 + Np + CR * CU * s17 l * T.pl.varpiS l ^ n) ^ n * Kw * AΓ ≤
          KE * (1 + Np + Mb) ^ n * Kw * AΓ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 hKE) hKw) hAΓ
      have h3 : KE * Kw * Sf l * (1 + Np + Mb) ^ n + KE * (1 + Np + Mb) ^ n * Kw * AΓ ≤
          KE * Kw * (1 + Np + Mb) ^ n * (1 + AΓ) * (1 + Sf l) := by
        have : KE * Kw * (1 + Np + Mb) ^ n * (1 + AΓ) * (1 + Sf l) =
            KE * Kw * Sf l * (1 + Np + Mb) ^ n + KE * (1 + Np + Mb) ^ n * Kw * AΓ
            + KE * Kw * (1 + Np + Mb) ^ n * (1 + AΓ * Sf l) := by ring
        rw [this]; have : 0 ≤ KE * Kw * (1 + Np + Mb) ^ n * (1 + AΓ * Sf l) := by positivity
        linarith
      linarith
    have hst0 : 0 ≤ CR * (s2 l + s17 l) := by positivity
    calc CU * ((KE * Kw * Sf l * (1 + CR * CU * s17 l * T.pl.varpiS l ^ n) ^ n +
        KE * (1 + Np + CR * CU * s17 l * T.pl.varpiS l ^ n) ^ n * Kw * AΓ) * (CR * (s2 l + s17 l)))
        ≤ CU * ((KE * Kw * (1 + Np + Mb) ^ n * (1 + AΓ) * (1 + Sf l)) * (CR * (s2 l + s17 l))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hin hst0) hCU
      _ = _ := by ring
  have hEb0 : 0 ≤ Ebf l := by simp only [hEbfdef]; positivity
  have hSD : Sf l * (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * T.gaugeL Cg l) ≤
      CS * T.pl.N l ^ (-(4 / 5 : ℝ)) := by
    grind
  have hcore := hChc l hl hguard (2 * n + 1) (by omega) (hκg l hl) (Sf l) hSf0 hSD
  have hcore' : T.gaugeL Cg l ^ (2 * n + 1) * ((s2 l + s17 l) * (1 + Sf l)) *
      Real.sqrt (κc * T.pl.Aflat4 l) ≤ Chc * T.pl.N l ^ (-(1 / 2 : ℝ)) := by
    simp only [hs2def, hs17def]; unfold TowerData.betaL
    refine le_trans (le_of_eq (by ring)) hcore
  have hhalf := hCp l hl
  have hsq0 : 0 ≤ Real.sqrt (κc * T.pl.Aflat4 l) := Real.sqrt_nonneg _
  calc LHS l = CEf l * Ebf l * Real.sqrt (κc * T.pl.Aflat4 l) := rfl
    _ ≤ (Cce * T.gaugeL Cg l ^ (2 * n + 1)) *
        ((CU * (KE * Kw * (1 + Np + Mb) ^ n * (1 + AΓ) * CR)) * ((s2 l + s17 l) * (1 + Sf l))) *
        Real.sqrt (κc * T.pl.Aflat4 l) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hCE hEb hEb0 (by rw [hCcedef]; positivity)) hsq0
    _ = Cce * (CU * (KE * Kw * (1 + Np + Mb) ^ n * (1 + AΓ) * CR)) *
        (T.gaugeL Cg l ^ (2 * n + 1) * ((s2 l + s17 l) * (1 + Sf l)) *
          Real.sqrt (κc * T.pl.Aflat4 l)) := by ring
    _ ≤ Cce * (CU * (KE * Kw * (1 + Np + Mb) ^ n * (1 + AΓ) * CR)) *
        (Chc * T.pl.N l ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hcore' (by rw [hCcedef]; positivity)
    _ ≤ Cce * (CU * (KE * Kw * (1 + Np + Mb) ^ n * (1 + AΓ) * CR)) *
        (Chc * (Cp * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhalf hChc0)
          (by rw [hCcedef]; positivity)
    _ = KCg * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) := by rw [hKCgdef]; ring
    _ ≤ KC * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) := by
        apply mul_le_mul_of_nonneg_right _ hden.le
        rw [hKCdef]; linarith [Finset.sum_nonneg fun l' (_ : l' ∈ Finset.range l₀) ↦
            abs_nonneg (V l')]

/-- `A_flat m ≥ 3.2 N^β`. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_AflatLower (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m) :
    3.2 * (T.pl.P m).N ^ (T.pl.P m).β ≤ T.pl.Aflat m := by
  have hκ := hT.kpos
  obtain ⟨hSR, hPDE⟩ := hT.state m hm
  obtain ⟨tv, -, -, -, -, -, -, hlamlo, -⟩ := hPDE.birth m hm le_rfl
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set k := m'
  set p : LayerParams := T.pl.P (k + 1) with hp
  set β : ℝ := p.β with hβdef
  set N : ℝ := p.N with hNdef
  clear_value p β N
  set m0r : ℝ := (p.m0 : ℝ) with hm0r
  clear_value m0r
  have hβ0 : 0 < β := by rw [hβdef]; exact p.β_pos
  have hNk : T.pl.N (k + 1) = N := by rw [hNdef, hp]; simp [TowerData.N]
  have hNpos : 0 < N := by rw [hNdef]; unfold LayerParams.N; exact Real.exp_pos _
  have hm0pos : 0 < m0r + β := by linarith
  have hexpΛ : p.thetaSeed * Real.exp p.Λ = N ^ (β - 1) := by
    unfold LayerParams.thetaSeed
    rw [← hNdef, ← hm0r, show Real.exp p.Λ = N ^ (m0r + β) by
      rw [hNdef]; unfold LayerParams.N; rw [← Real.exp_mul, ← hβdef, ← hm0r]; congr 1; field_simp,
          ← Real.rpow_add hNpos]
    congr 1; ring
  have hramp : T.pl.ramp (k + 1) (T.pl.t (k + 1)) = 1 := by
    unfold TowerData.ramp
    apply Pr.hw.one
    have hre := hSR.ramp_end (k + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hre
    have hNk0 : 0 < T.pl.N k := by
      by_cases hk0 : k = 0
      · simp only [TowerData.N, hk0, ↓reduceIte]; exact T.pl.base.N0_pos
      · simp only [TowerData.N, hk0, ↓reduceIte]; unfold LayerParams.N; exact Real.exp_pos _
    rw [Nat.add_sub_cancel]
    have : (T.pl.N k)⁻¹ ≤ T.pl.t (k + 1) - T.pl.tIn (k + 1) := by linarith
    calc (1 : ℝ) = T.pl.N k * (T.pl.N k)⁻¹ := by field_simp
      _ ≤ T.pl.N k * (T.pl.t (k + 1) - T.pl.tIn (k + 1)) := mul_le_mul_of_nonneg_left this hNk0.le
  have hψpos : 0 < p.psi0 := by
    have := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).pos k
    rw [hp]; exact this.1
  have hψle1 : p.psi0 ≤ 1 := by
    have h := (Tower.schedule_sizes_ring _ T Cg (k + 1) (hT.state (k + 1) (by omega))).1 (k + 1)
        (by omega) le_rfl
    rw [hp]; change T.pl.psi0 (k + 1) ≤ 1; linarith [h.2.1]
  have hW3 := (hSR.W3_stretch (k + 1) (by omega) le_rfl).1
  have hψeq : T.pl.psi0 (k + 1) = p.psi0 := by rw [hp]; rfl
  rw [hψeq] at hW3
  have hxi : 3.2 ≤ ‖T.pl.xiN (k + 1) (T.pl.t (k + 1))‖ := by nlinarith
  have hseedpos : 0 < p.thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos
        (by unfold LayerParams.N; exact Real.exp_pos _) _
  have hTheta : N ^ (β - 1) ≤ |T.pl.Theta (k + 1) (T.pl.t (k + 1))| := by
    unfold TowerData.Theta
    rw [ite_eq_right (Nat.succ_ne_zero k), hramp, one_mul, TowerData.sgnAmp, abs_mul, abs_neg,
        abs_one, one_mul, abs_mul, ← hp,
      abs_of_pos hseedpos]
    have hlo := hlamlo
    have hgpos : 0 < T.pl.growth (k + 1) (T.pl.t (k + 1)) := (Real.exp_pos _).trans_le hlo
    rw [abs_of_pos hgpos, ← hexpΛ]
    have hlo' : Real.exp p.Λ ≤ T.pl.growth (k + 1) (T.pl.t (k + 1)) := hlo
    exact mul_le_mul_of_nonneg_left hlo' hseedpos.le
  have hNβ1 : N ^ (β - 1) * N = N ^ β := by
    rw [show N ^ (β - 1) * N = N ^ (β - 1) * N ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hNpos]; congr 1; ring
  unfold TowerData.Aflat TowerData.Agrad TowerData.xi
  rw [norm_smul, Real.norm_eq_abs, hNk, abs_of_pos hNpos]
  calc 3.2 * N ^ β = (N ^ (β - 1) * N) * 3.2 := by rw [hNβ1]; ring
    _ ≤ (|T.pl.Theta (k + 1) (T.pl.t (k + 1))| * N) * ‖T.pl.xiN (k + 1) (T.pl.t (k + 1))‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hTheta hNpos.le) hxi (by norm_num)
          (mul_nonneg (abs_nonneg _) hNpos.le)
    _ = |T.pl.Theta (k + 1) (T.pl.t (k + 1))| * (N * ‖T.pl.xiN (k + 1) (T.pl.t (k + 1))‖) := by ring

/-- `σ_flat m ≥ cσ N^(β/2)`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_sigma_lower (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    ∃ cσ : ℝ, 0 < cσ ∧ ∀ m, 1 ≤ m → cσ * T.pl.N m ^ ((T.pl.P m).β / 2) ≤ T.pl.sigmaFlat m := by
  have hκ := hT.kpos
  have hA1pos : 0 < T.pl.Aflat 1 := (hT.state 1 le_rfl).1.Aflat_pos 1 le_rfl
  have hN1pos : 0 < T.pl.N 1 := by
    simp only [TowerData.N, one_ne_zero, ↓reduceIte]; unfold LayerParams.N; exact Real.exp_pos _
  set c1 : ℝ := T.pl.sigmaFlat 1 / T.pl.N 1 ^ ((T.pl.P 1).β / 2) with hc1
  have hσ1pos : 0 < T.pl.sigmaFlat 1 := by
    unfold TowerData.sigmaFlat; exact Real.sqrt_pos.2 (mul_pos hκ hA1pos)
  have hc1pos : 0 < c1 := by rw [hc1]; exact div_pos hσ1pos (Real.rpow_pos_of_pos hN1pos _)
  refine ⟨min c1 (Real.sqrt (3.2 * κc)),
      lt_min hc1pos (Real.sqrt_pos.2 (by positivity)), fun m hm ↦ ?_⟩
  rcases Nat.lt_or_ge m 2 with hlt | hge
  · have hm1 : m = 1 := by omega
    subst hm1
    calc min c1 (Real.sqrt (3.2 * κc)) * T.pl.N 1 ^ ((T.pl.P 1).β / 2) ≤
          c1 * T.pl.N 1 ^ ((T.pl.P 1).β / 2) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hN1pos.le _)
      _ = T.pl.sigmaFlat 1 := by rw [hc1]; field_simp
  · have hA := nodeRelN_deriv_bound_s_cyl_7_aux_AflatLower NStar Cr Cg K hK χ₀ hχ η T
        hT m (by omega)
    have hNm : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
    have hN0 : 0 < T.pl.N m := by rw [hNm]; unfold LayerParams.N; exact Real.exp_pos _
    rw [← hNm] at hA
    have hsq : Real.sqrt (3.2 * κc) * T.pl.N m ^ ((T.pl.P m).β / 2) ≤ T.pl.sigmaFlat m := by
      unfold TowerData.sigmaFlat
      have h1 : (3.2 * κc) * (T.pl.N m ^ ((T.pl.P m).β / 2)) ^ 2 ≤ κc * T.pl.Aflat m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast
        rw [show (T.pl.P m).β / 2 * 2 = (T.pl.P m).β by ring]
        nlinarith [mul_le_mul_of_nonneg_left hA hκ.le]
      calc Real.sqrt (3.2 * κc) * T.pl.N m ^ ((T.pl.P m).β / 2) =
            Real.sqrt ((3.2 * κc) * (T.pl.N m ^ ((T.pl.P m).β / 2)) ^ 2) := by
            rw [Real.sqrt_mul (show (0 : ℝ) ≤ 3.2 * κc by positivity)
                ((T.pl.N m ^ ((T.pl.P m).β / 2)) ^ 2), Real.sqrt_sq (Real.rpow_nonneg hN0.le _)]
        _ ≤ Real.sqrt (κc * T.pl.Aflat m) := Real.sqrt_le_sqrt h1
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hN0.le _)).trans hsq

/-- `N^(3βa/4) ≤ U' N^(1/8)` up to order `n + 1`. -/
private theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_clockRoom34 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ) :
    ∃ U' : ℝ, 1 ≤ U' ∧ ∀ i, 1 ≤ i → ∀ a ≤ n + 1,
      T.pl.N i ^ (3 / 4 * (T.pl.P i).β * (a : ℝ)) ≤ U' * T.pl.N i ^ (1 / 8 : ℝ) := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨l₀, hl₀⟩ := hFS.exceptional n
  have hroom := fun m hm ↦ Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have hN1 : ∀ m, 1 ≤ m → 1 ≤ T.pl.N m :=
    fun m hm ↦ le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) (hroom m hm).1
  set M : ℕ → ℝ := fun i ↦ T.pl.N i ^ (3 / 4 * (T.pl.P i).β * ((n : ℝ) + 1)) with hM
  have hM0 : ∀ i, 0 ≤ M i := fun i ↦ by
    rw [hM]; exact Real.rpow_nonneg (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl i).le _
  refine ⟨1 + ∑ i ∈ Finset.range l₀, M i,
      by have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.range l₀) ↦ hM0 i); linarith,
    fun i hi a ha ↦ ?_⟩
  have hNi1 := hN1 i hi
  have hβ := (T.pl.P i).β_pos
  have hβle := (T.pl.P i).β_le
  have hN8 : 1 ≤ T.pl.N i ^ (1 / 8 : ℝ) := Real.one_le_rpow hNi1 (by norm_num)
  have hmono : T.pl.N i ^ (3 / 4 * (T.pl.P i).β * (a : ℝ)) ≤ M i := by
    rw [hM]; apply Real.rpow_le_rpow_of_exponent_le hNi1
    have : (a : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast ha
    nlinarith
  rcases Nat.lt_or_ge i l₀ with hlt | hge
  · have hMi : M i ≤ ∑ j ∈ Finset.range l₀,
        M j := Finset.single_le_sum (fun j _ ↦ hM0 j) (Finset.mem_range.mpr hlt)
    calc T.pl.N i ^ (3 / 4 * (T.pl.P i).β * (a : ℝ)) ≤ M i := hmono
      _ ≤ (1 + ∑ j ∈ Finset.range l₀, M j) * 1 := by linarith
      _ ≤ (1 + ∑ j ∈ Finset.range l₀, M j) * T.pl.N i ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left hN8
            (by have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.range l₀) ↦ hM0 j); linarith)
  · have hguard : n ≤ Tower.m0β (T.pl.P i).β := hl₀ i hge
    have hm0 := timeReg_layer_ampRows_ring_s_cyl_6_aux_m0β_mul (T.pl.P i).β hβ
    have hnb : ((n : ℝ) + 1) * (T.pl.P i).β ≤ 1 / 8 + 2 * (T.pl.P i).β := by
      have h1 : (n : ℝ) ≤ (Tower.m0β (T.pl.P i).β : ℝ) := by exact_mod_cast hguard
      nlinarith
    have hexp : 3 / 4 * (T.pl.P i).β * ((n : ℝ) + 1) ≤ 1 / 8 := by nlinarith
    calc T.pl.N i ^ (3 / 4 * (T.pl.P i).β * (a : ℝ)) ≤ M i := hmono
      _ ≤ T.pl.N i ^ (1 / 8 : ℝ) := by rw [hM]; exact Real.rpow_le_rpow_of_exponent_le hNi1 hexp
      _ ≤ (1 + ∑ j ∈ Finset.range l₀, M j) * T.pl.N i ^ (1 / 8 : ℝ) := by
          have hS := Finset.sum_nonneg (fun j (_ : j ∈ Finset.range l₀) ↦ hM0 j)
          nlinarith [Real.rpow_nonneg (le_trans zero_le_one hNi1) (1 / 8 : ℝ)]

set_option maxHeartbeats 800000 in
-- 207010 heartbeats: 6 `nlinarith`, 11 `positivity`; 125-line proof, 15-line statement
/-- The child term `LsG^(a+1) LvG` is at most `Cc σ_flat N^(-7/4) P varpiS^a`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_childTermV2u (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (n : ℕ) (Kc : ℝ) (hKc : 1 ≤ Kc) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ i, 1 ≤ i → ∀ a ≤ n + 1, ∀ LsG LvG : ℝ, 0 ≤ LsG →
      LsG ≤ Kc * ((envU Cg T n i + T.pl.psi0 (i + 1) * T.pl.sigmaFlat i) * T.pl.N i ^
        (3 / 4 * (T.pl.P i).β)) →
      0 ≤ LvG →
      LvG ≤ Kc * (T.pl.N i ^ (-2 + 2 * (T.pl.P i).β) * (T.pl.P i).gauge (Cg (T.pl.P i).β) ^ 2) →
      LsG ^ (a + 1) * LvG ≤ Cc * (T.pl.sigmaFlat i * T.pl.N i ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg i) *
        T.pl.varpiS i ^ a := by
  have hκ := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨U, hU1, hU⟩ := Snd_scale4_ring_aux_unit NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  obtain ⟨cσ, hcσ, hσlow⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_sigma_lower NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨U', hU'1, hU'⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_clockRoom34 NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  set Ks : ℝ := Kc ^ 2 * (U / cσ + 1) with hKs
  have hUc : 0 ≤ U / cσ := div_nonneg (by linarith) hcσ.le
  have hKs1 : 1 ≤ Ks := by nlinarith
  have hKcKs : Kc ≤ Ks := by rw [hKs]; nlinarith
  obtain ⟨Dv, hDv0, hvel⟩ :=
    exists_envU_pow_mul_sigmaFlat_rpow_le NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n Ks hKs1
    (7 / 2) (29 / 8) (by norm_num)
  refine ⟨U' * Dv, by positivity, fun i hi a ha LsG LvG hLs0 hLs hLv0 hLv ↦ ?_⟩
  obtain ⟨hNe, -, -, hP, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle i hi
  set N : ℝ := T.pl.N i
  set β : ℝ := (T.pl.P i).β
  set gg : ℝ := (T.pl.P i).gauge (Cg (T.pl.P i).β) with hgg
  have hβ := (T.pl.P i).β_pos
  have hβle := (T.pl.P i).β_le
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < N := by linarith
  have hNleq : T.pl.N i = (T.pl.P i).N := by simp [TowerData.N, show i ≠ 0 by omega]
  have hgg0 : 0 ≤ gg := by
    rw [hgg]; unfold LayerParams.gauge; rw [← hNleq]; exact Real.rpow_nonneg (Real.log_nonneg hN1) _
  have hggN : gg ≤ N ^ (β / 4) := hP
  set R : ℝ := envU Cg T n i + T.pl.psi0 (i + 1) * T.pl.sigmaFlat i with hR
  have henv : envU Cg T n i ≤ U * N ^ (β / 8) := by
    have := hU i hi 1 (by omega); rwa [pow_one] at this
  have henv0 : 0 ≤ envU Cg T n i := by
    unfold envU
    have hK0 : 0 ≤ Layer.Kreg n (T.pl.P i).β := by unfold Layer.Kreg; positivity
    exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (Real.log_nonneg hN1) _)) (pow_nonneg (by
      have :=
        (Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle i hi).2.1; linarith) 3)
  have hψ0 : 0 < T.pl.psi0 (i + 1) := (hFS.pos i).1
  have hψle1 : T.pl.psi0 (i + 1) ≤ 1 := by
    have h := (Tower.schedule_sizes_ring _ T Cg (i + 1) (hT.state (i + 1) (by omega))).1 (i + 1)
        (by omega) le_rfl
    linarith [h.2.1]
  have hσ0 : 0 ≤ T.pl.sigmaFlat i := Real.sqrt_nonneg _
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hRle : R ≤ U * N ^ (β / 8) + T.pl.sigmaFlat i := by
    rw [hR]; nlinarith
  have hσl := hσlow i hi
  have hX58 : 0 ≤ N ^ (3 / 4 * β) := Real.rpow_nonneg hN0.le _
  have hX22 : 0 ≤ N ^ (-2 + 2 * β) := Real.rpow_nonneg hN0.le _
  have hprod : LsG * LvG ≤ Ks * (T.pl.sigmaFlat i * N ^ (-2 + 7 / 2 * β) * gg) := by
    have h1 : LsG * LvG ≤ (Kc * (R * N ^ (3 / 4 * β))) * (Kc * (N ^ (-2 + 2 * β) * gg ^ 2)) :=
      mul_le_mul hLs hLv hLv0 (by positivity)
    have e1 : N ^ (β / 8) * N ^ (3 / 4 * β) * N ^ (-2 + 2 * β) * N ^ (β / 4) ≤
        N ^ (β / 2) * N ^ (-2 + 7 / 2 * β) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
    have e2 : N ^ (3 / 4 * β) * N ^ (-2 + 2 * β) * N ^ (β / 4) ≤ N ^ (-2 + 7 / 2 * β) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le
          hN1 (by nlinarith)
    have hgg2 : gg ^ 2 ≤ N ^ (β / 4) * gg := by rw [sq]; exact mul_le_mul_of_nonneg_right hggN hgg0
    have t1 : (U * N ^ (β / 8)) * N ^ (3 / 4 * β) * (N ^ (-2 + 2 * β) * gg ^ 2) ≤
        (U / cσ) * (T.pl.sigmaFlat i * N ^ (-2 + 7 / 2 * β) * gg) := by
      calc (U * N ^ (β / 8)) * N ^ (3 / 4 * β) * (N ^ (-2 + 2 * β) * gg ^ 2)
          ≤ (U * N ^ (β / 8)) * N ^ (3 / 4 * β) * (N ^ (-2 + 2 * β) * (N ^ (β / 4) * gg)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgg2 hX22) (by positivity)
        _ = U * (N ^ (β / 8) * N ^ (3 / 4 * β) * N ^ (-2 + 2 * β) * N ^ (β / 4)) * gg := by ring
        _ ≤ U * (N ^ (β / 2) * N ^ (-2 + 7 / 2 * β)) * gg :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 (by linarith)) hgg0
        _ = (U / cσ) * ((cσ * N ^ (β / 2)) * N ^ (-2 + 7 / 2 * β) * gg) := by field_simp
        _ ≤ (U / cσ) * (T.pl.sigmaFlat i * N ^ (-2 + 7 / 2 * β) * gg) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hσl (Real.rpow_nonneg hN0.le _)) hgg0) hUc
    have t2 : T.pl.sigmaFlat i * N ^ (3 / 4 * β) * (N ^ (-2 + 2 * β) * gg ^ 2) ≤
        1 * (T.pl.sigmaFlat i * N ^ (-2 + 7 / 2 * β) * gg) := by
      calc T.pl.sigmaFlat i * N ^ (3 / 4 * β) * (N ^ (-2 + 2 * β) * gg ^ 2)
          ≤ T.pl.sigmaFlat i * N ^ (3 / 4 * β) * (N ^ (-2 + 2 * β) * (N ^ (β / 4) * gg)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgg2 hX22) (by positivity)
        _ = T.pl.sigmaFlat i * (N ^ (3 / 4 * β) * N ^ (-2 + 2 * β) * N ^ (β / 4)) * gg := by ring
        _ ≤ T.pl.sigmaFlat i * N ^ (-2 + 7 / 2 * β) * gg :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hσ0) hgg0
        _ = _ := (one_mul _).symm
    calc LsG * LvG ≤ (Kc * (R * N ^ (3 / 4 * β))) * (Kc * (N ^ (-2 + 2 * β) * gg ^ 2)) := h1
      _ ≤ (Kc * ((U * N ^ (β / 8) + T.pl.sigmaFlat i) * N ^ (3 / 4 * β))) *
          (Kc * (N ^ (-2 + 2 * β) * gg ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRle hX58) (by linarith)
      _ = Kc ^ 2 * ((U * N ^ (β / 8)) * N ^ (3 / 4 * β) * (N ^ (-2 + 2 * β) * gg ^ 2) +
            T.pl.sigmaFlat i * N ^ (3 / 4 * β) * (N ^ (-2 + 2 * β) * gg ^ 2)) := by ring
      _ ≤ Kc ^ 2 * ((U / cσ) * (T.pl.sigmaFlat i * N ^ (-2 + 7 / 2 * β) * gg) +
          1 * (T.pl.sigmaFlat i * N ^ (-2 + 7 / 2 * β) * gg)) :=
          mul_le_mul_of_nonneg_left (add_le_add t1 t2) (by positivity)
      _ = Ks * (T.pl.sigmaFlat i * N ^ (-2 + 7 / 2 * β) * gg) := by rw [hKs]; ring
  have hpowa : LsG ^ a ≤ N ^ (3 / 4 * β * (a : ℝ)) * (Ks * R) ^ a := by
    have h1 : LsG ≤ N ^ (3 / 4 * β) * (Ks * R) := by
      calc LsG ≤ Kc * (R * N ^ (3 / 4 * β)) := hLs
        _ ≤ Ks * (R * N ^ (3 / 4 * β)) := mul_le_mul_of_nonneg_right hKcKs (mul_nonneg hR0 hX58)
        _ = N ^ (3 / 4 * β) * (Ks * R) := by ring
    calc LsG ^ a ≤ (N ^ (3 / 4 * β) * (Ks * R)) ^ a := pow_le_pow_left₀ hLs0 h1 a
      _ = N ^ (3 / 4 * β * (a : ℝ)) * (Ks * R) ^ a := by
        rw [mul_pow, ← Real.rpow_natCast (N ^ (3 / 4 * β)) a, ← Real.rpow_mul hN0.le]
  have hclk := hU' i hi a ha
  have hv := hvel i hi a ha
  have hpin0 : 0 ≤ T.pl.sigmaFlat i * N ^ (-2 + 7 / 2 * β) * gg :=
    mul_nonneg (mul_nonneg hσ0 (Real.rpow_nonneg hN0.le _)) hgg0
  have hϖ0 : 0 ≤ T.pl.varpiS i ^ a := pow_nonneg (hFS.pos i).2.le _
  have hflat : N ^ (1 / 8 : ℝ) * N ^ (-2 + 29 / 8 * β) ≤ N ^ (-(7 / 4 : ℝ)) := by
    rw [← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  calc LsG ^ (a + 1) * LvG = LsG ^ a * (LsG * LvG) := by ring
    _ ≤ (N ^ (3 / 4 * β * (a : ℝ)) * (Ks * R) ^ a) *
        (Ks * (T.pl.sigmaFlat i * N ^ (-2 + 7 / 2 * β) * gg)) :=
        mul_le_mul hpowa hprod (mul_nonneg hLs0 hLv0) (by positivity)
    _ = N ^ (3 / 4 * β * (a : ℝ)) *
        ((Ks * R) ^ a * (Ks * (T.pl.sigmaFlat i * N ^ (-2 + 7 / 2 * β) * gg))) := by ring
    _ ≤ (U' * N ^ (1 / 8 : ℝ)) *
        (Dv * (T.pl.sigmaFlat i * N ^ (-2 + 29 / 8 * β) * gg) * T.pl.varpiS i ^ a) :=
        mul_le_mul hclk hv (mul_nonneg (pow_nonneg (mul_nonneg (by linarith) hR0) _)
          (mul_nonneg (by linarith) hpin0)) (by positivity)
    _ = U' * Dv * (T.pl.sigmaFlat i * (N ^ (1 / 8 : ℝ) * N ^ (-2 + 29 / 8 * β)) * gg) *
        T.pl.varpiS i ^ a := by ring
    _ ≤ U' * Dv * (T.pl.sigmaFlat i * N ^ (-(7 / 4 : ℝ)) * gg) * T.pl.varpiS i ^ a := by
        apply mul_le_mul_of_nonneg_right _ hϖ0
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hflat hσ0) hgg0

set_option maxHeartbeats 800000 in
-- 225564 heartbeats: 6 `nlinarith`, 16 `omega`, 12 `positivity`; 293-line proof, 22-line statement
/-- The node velocity sums are at most `Cv σ_flat N^(-2+15β/8) P Ufan`. -/
private theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_nodeVelSumV2u (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ) (Kc : ℝ) (hKc : 1 ≤ Kc) (Ls Lv LsG LvG : ℕ → ℝ)
    (hLs : ∀ m, 1 ≤ m → 0 ≤ Ls m ∧
      Ls m ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m))
    (hLv : ∀ m, 1 ≤ m → 0 ≤ Lv m ∧
      Lv m ≤ Kc * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) *
        (T.pl.P m).gauge (Cg (T.pl.P m).β)))
    (hLsG : ∀ m, 1 ≤ m → 0 ≤ LsG m ∧
      LsG m ≤ Kc * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
        (3 / 4 * (T.pl.P m).β)))
    (hLvG : ∀ m, 1 ≤ m → 0 ≤ LvG m ∧
      LvG m ≤ Kc * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β) ^ 2)) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ k, 1 ≤ k → ∀ m, 1 ≤ m → m ≤ k → ∀ a ≤ n + 1,
      ∑ i ∈ Finset.Icc m k, Ls i ^ a * Lv i + LsG (k + 1) ^ (a + 1) * LvG (k + 1) ≤
        Cv * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β) *
          (T.pl.P m).gauge (Cg (T.pl.P m).β)) * T.pl.Ufan m k a := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hκ := hT.kpos
  obtain ⟨Dv, hDv0, hvel⟩ :=
    exists_envU_pow_mul_sigmaFlat_rpow_le NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n Kc hKc
    (7 / 4) (15 / 8) (by norm_num)
  obtain ⟨Dw, hDw0, hchildV⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_childTermV2u NStar Cr Cg K hK χ₀ hχ η T hT
        hNreg hCrle n Kc hKc
  have hNpowFlat := N_rpow_le_N_rpow_of_lt NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle (-(3 / 2)) 0
      (by norm_num) le_rfl (by norm_num)
  simp only [zero_mul, add_zero] at hNpowFlat
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  have hNpowFrom := N_rpow_le_N_rpow_of_lt NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle (-2) (29 / 8)
      (by norm_num) (by norm_num) (by norm_num)
  choose Ξ hΞ using hFS.xi_sum
  set Ξs : ℝ := ∑ j ∈ Finset.range (n + 2), Ξ j with hΞs
  have hΞ0 : ∀ j, 0 ≤ Ξ j := fun j ↦ by have := hΞ j 0; simpa using this
  have hΞs0 : 0 ≤ Ξs := Finset.sum_nonneg fun j _ ↦ hΞ0 j
  have hϖ0 : 0 < T.pl.varpiS 0 := (hFS.pos 0).2
  set W : ℝ := (max 1 (T.pl.varpiS 0)⁻¹) ^ (n + 1)
  refine ⟨Dv * (1 + Cs) + Dw * Cs * Ξs * W, by positivity, fun k hk m hm hmk a ha ↦ ?_⟩
  obtain ⟨hNe, -, -, _, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have hNm1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNm0 : 0 < T.pl.N m := by linarith
  have hNmeq : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
  have hlogm : 1 ≤ Real.log (T.pl.N m) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hgm1 : 1 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β) := by
    unfold LayerParams.gauge; rw [← hNmeq]
    exact Real.one_le_rpow hlogm (hCg _ (T.pl.P m).β_pos).le
  have hσm0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
  have hσm_ge : Real.sqrt κc ≤ T.pl.sigmaFlat m := by
    unfold TowerData.sigmaFlat; rw [Real.sqrt_mul hκ.le]
    have hA1 := SolutionConstruction.fan_err_rows_aux_Aflat_ge NStar T.pl hT.toCore m
    calc Real.sqrt κc = Real.sqrt κc * 1 := (mul_one _).symm
      _ ≤ Real.sqrt κc * Real.sqrt (T.pl.Aflat m) := by cas
  set Tm : ℝ := T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β) *
      (T.pl.P m).gauge (Cg (T.pl.P m).β) with hTm
  have hTm0 : 0 ≤ Tm := by
    rw [hTm]; exact mul_nonneg (mul_nonneg hσm0 (Real.rpow_nonneg hNm0.le _)) (by linarith)
  have hU0 : 0 < T.pl.Ufan m k a := hFS.U_pos m k a hmk
  have hterm : ∀ i, 1 ≤ i → Ls i ^ a * Lv i ≤
      Dv * (T.pl.sigmaFlat i * T.pl.N i ^ (-2 + 15 / 8 * (T.pl.P i).β) *
        (T.pl.P i).gauge (Cg (T.pl.P i).β)) * T.pl.varpiS i ^ a := by
    intro i hi
    obtain ⟨hLs0, hLsle⟩ := hLs i hi
    obtain ⟨hLv0, hLvle⟩ := hLv i hi
    calc Ls i ^ a * Lv i ≤ (Kc * (envU Cg T n i + T.pl.psi0 (i + 1) * T.pl.sigmaFlat i)) ^ a *
          (Kc * (T.pl.sigmaFlat i * T.pl.N i ^ (-2 + 7 / 4 * (T.pl.P i).β) *
            (T.pl.P i).gauge (Cg (T.pl.P i).β))) :=
          mul_le_mul (pow_le_pow_left₀ hLs0 hLsle a) hLvle hLv0 (pow_nonneg (hLs0.trans hLsle) _)
      _ ≤ _ := hvel i hi a ha
  have htermG : ∀ i, 1 ≤ i → LsG i ^ (a + 1) * LvG i ≤
      Dw * (T.pl.sigmaFlat i * T.pl.N i ^ (-(7 / 4 : ℝ)) * (T.pl.P i).gauge (Cg (T.pl.P i).β)) *
        T.pl.varpiS i ^ a := by
    intro i hi
    obtain ⟨hLs0, hLsle⟩ := hLsG i hi
    obtain ⟨hLv0, hLvle⟩ := hLvG i hi
    have h := hchildV i hi a ha (LsG i) (LvG i) hLs0 hLsle hLv0 hLvle
    unfold TowerData.gaugeL at h
    exact h
  have hown : T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β) *
      (T.pl.P m).gauge (Cg (T.pl.P m).β) ≤ Tm := by
    rfl
  have hyoung : ∀ i, m < i →
      T.pl.sigmaFlat i * T.pl.N i ^ (-2 + 15 / 8 * (T.pl.P i).β) *
        (T.pl.P i).gauge (Cg (T.pl.P i).β) ≤
        Cs * T.pl.psi0 (i + 1) * Tm := by
    intro i hmi
    have hi : 1 ≤ i := by omega
    obtain ⟨hNei, -, -, hPi, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle i hi
    set Ni : ℝ := T.pl.N i
    set βi : ℝ := (T.pl.P i).β
    have hNi1 : 1 ≤ Ni := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNei
    have hNi0 : 0 < Ni := by linarith
    have hψi : 0 < T.pl.psi0 (i + 1) := (hFS.pos i).1
    have hψle1 : T.pl.psi0 (i + 1) ≤ 1 := by
      have h :=
        (Tower.schedule_sizes_ring _ T Cg (i + 1) (hT.state (i + 1) (by omega))).1 (i + 1)
          (by omega) le_rfl
      linarith [h.2.1]
    have hσle : T.pl.sigmaFlat i ≤ Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * Ni ^ (3 / 2 * βi) := by
      have hs := hsize i hi
      have hX : 0 < Ni ^ (3 / 2 * βi) := Real.rpow_pos_of_pos hNi0 _
      have hsqA : Real.sqrt (T.pl.Aflat i) ≤ Cs * T.pl.psi0 (i + 1) ^ 2 * Ni ^ (3 / 2 * βi) := by
        have h1 := mul_le_mul_of_nonneg_right hs hX.le
        rw [mul_comm (Ni ^ (-(3 / 2 * βi))) _, mul_assoc, ← Real.rpow_add hNi0, show -(3 / 2 * βi) +
            3 / 2 * βi = 0 by ring,
          Real.rpow_zero, mul_one] at h1
        exact h1
      have hψ2 : T.pl.psi0 (i + 1) ^ 2 ≤ T.pl.psi0 (i + 1) := by nlinarith
      unfold TowerData.sigmaFlat
      rw [Real.sqrt_mul hκ.le]
      calc Real.sqrt κc * Real.sqrt (T.pl.Aflat i) ≤
            Real.sqrt κc * (Cs * T.pl.psi0 (i + 1) ^ 2 * Ni ^ (3 / 2 * βi)) :=
            mul_le_mul_of_nonneg_left hsqA (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt κc * (Cs * T.pl.psi0 (i + 1) * Ni ^ (3 / 2 * βi)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ2 (by linarith)) hX.le
        _ = Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * Ni ^ (3 / 2 * βi) := by ring
    have hgi0 : 0 ≤ (T.pl.P i).gauge (Cg βi) := by
      have hNieq : T.pl.N i = (T.pl.P i).N := by simp [TowerData.N, show i ≠ 0 by omega]
      unfold LayerParams.gauge; exact Real.rpow_nonneg
          (Real.log_nonneg (by rw [← hNieq]; exact hNi1)) _
    have hpow := hNpowFrom m i hm hmi
    have hcomb : Ni ^ (3 / 2 * βi) * Ni ^ (-2 + 15 / 8 * βi) * Ni ^ (βi / 4) =
        Ni ^ (-2 + 29 / 8 * βi) := by
      rw [← Real.rpow_add hNi0, ← Real.rpow_add hNi0]; ring_nf
    have h1 : T.pl.sigmaFlat i * Ni ^ (-2 + 15 / 8 * βi) * (T.pl.P i).gauge (Cg βi) ≤
        (Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * Ni ^ (3 / 2 * βi)) * Ni ^ (-2 + 15 / 8 * βi) *
          Ni ^ (βi / 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hσle (Real.rpow_nonneg hNi0.le _)) hPi hgi0
        (by positivity)
    have h2 : (Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * Ni ^ (3 / 2 * βi)) * Ni ^
        (-2 + 15 / 8 * βi) * Ni ^ (βi / 4) =
        Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * Ni ^ (-2 + 29 / 8 * βi) := by rw [← hcomb]; ring
    have h3 : Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * Ni ^ (-2 + 29 / 8 * βi) ≤
        Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β) :=
      mul_le_mul_of_nonneg_left
        (hpow.trans (Real.rpow_le_rpow_of_exponent_le hNm1 (by nlinarith [(T.pl.P m).β_pos])))
        (by positivity)
    have h4 : Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β) ≤
        Cs * T.pl.psi0 (i + 1) * Tm := by
      rw [hTm]
      have hX0 : 0 ≤ T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β) := Real.rpow_nonneg hNm0.le _
      calc Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β)
          = Cs * T.pl.psi0 (i + 1) *
            (Real.sqrt κc * T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β) * 1) := by ring
        _ ≤ Cs * T.pl.psi0 (i + 1) * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β) *
            (T.pl.P m).gauge (Cg (T.pl.P m).β)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hσm_ge hX0) hgm1 zero_le_one
                (mul_nonneg hσm0 hX0)
    exact h1.trans (h2.le.trans (h3.trans h4))
  have hyoungG : ∀ i, m < i →
      T.pl.sigmaFlat i * T.pl.N i ^ (-(7 / 4 : ℝ)) * (T.pl.P i).gauge (Cg (T.pl.P i).β) ≤
        Cs * T.pl.psi0 (i + 1) * Tm := by
    intro i hmi
    have hi : 1 ≤ i := by omega
    obtain ⟨hNei, -, -, hPi, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle i hi
    set Ni : ℝ := T.pl.N i
    set βi : ℝ := (T.pl.P i).β
    have hβi := (T.pl.P i).β_pos
    have hβile := (T.pl.P i).β_le
    have hNi1 : 1 ≤ Ni := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNei
    have hNi0 : 0 < Ni := by linarith
    have hψi : 0 < T.pl.psi0 (i + 1) := (hFS.pos i).1
    have hψle1 : T.pl.psi0 (i + 1) ≤ 1 := by
      have h :=
        (Tower.schedule_sizes_ring _ T Cg (i + 1) (hT.state (i + 1) (by omega))).1 (i + 1)
          (by omega) le_rfl
      linarith [h.2.1]
    have hσle : T.pl.sigmaFlat i ≤ Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * Ni ^ (3 / 2 * βi) := by
      have hs := hsize i hi
      have hX : 0 < Ni ^ (3 / 2 * βi) := Real.rpow_pos_of_pos hNi0 _
      have hsqA : Real.sqrt (T.pl.Aflat i) ≤ Cs * T.pl.psi0 (i + 1) ^ 2 * Ni ^ (3 / 2 * βi) := by
        have h1 := mul_le_mul_of_nonneg_right hs hX.le
        rw [mul_comm (Ni ^ (-(3 / 2 * βi))) _, mul_assoc, ← Real.rpow_add hNi0, show -(3 / 2 * βi) +
            3 / 2 * βi = 0 by ring,
          Real.rpow_zero, mul_one] at h1
        exact h1
      have hψ2 : T.pl.psi0 (i + 1) ^ 2 ≤ T.pl.psi0 (i + 1) := by nlinarith
      unfold TowerData.sigmaFlat
      rw [Real.sqrt_mul hκ.le]
      calc Real.sqrt κc * Real.sqrt (T.pl.Aflat i) ≤
            Real.sqrt κc * (Cs * T.pl.psi0 (i + 1) ^ 2 * Ni ^ (3 / 2 * βi)) :=
            mul_le_mul_of_nonneg_left hsqA (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt κc * (Cs * T.pl.psi0 (i + 1) * Ni ^ (3 / 2 * βi)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ2 (by linarith)) hX.le
        _ = Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * Ni ^ (3 / 2 * βi) := by ring
    have hgi0 : 0 ≤ (T.pl.P i).gauge (Cg βi) := by
      have hNieq : T.pl.N i = (T.pl.P i).N := by simp [TowerData.N, show i ≠ 0 by omega]
      unfold LayerParams.gauge; exact Real.rpow_nonneg
          (Real.log_nonneg (by rw [← hNieq]; exact hNi1)) _
    have hpow := hNpowFlat m i hm hmi
    have hcomb : Ni ^ (3 / 2 * βi) * Ni ^ (-(7 / 4 : ℝ)) * Ni ^ (βi / 4) ≤ Ni ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hNi0, ← Real.rpow_add hNi0]; exact Real.rpow_le_rpow_of_exponent_le
          hNi1 (by nlinarith)
    have h1 : T.pl.sigmaFlat i * Ni ^ (-(7 / 4 : ℝ)) * (T.pl.P i).gauge (Cg βi) ≤
        (Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * Ni ^ (3 / 2 * βi)) * Ni ^ (-(7 / 4 : ℝ)) *
          Ni ^ (βi / 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hσle (Real.rpow_nonneg hNi0.le _)) hPi hgi0
        (by positivity)
    have h2 : (Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * Ni ^ (3 / 2 * βi)) * Ni ^ (-(7 / 4 : ℝ)) *
        Ni ^ (βi / 4) ≤
        Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * Ni ^ (-(3 / 2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hcomb (show 0 ≤
          Real.sqrt κc * Cs * T.pl.psi0 (i + 1) by positivity)
      refine le_trans (le_of_eq ?_) this; ring
    have h3 : Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * Ni ^ (-(3 / 2 : ℝ)) ≤
        Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β) :=
      mul_le_mul_of_nonneg_left
        (hpow.trans (Real.rpow_le_rpow_of_exponent_le hNm1 (by nlinarith [(T.pl.P m).β_pos])))
        (by positivity)
    have h4 : Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β) ≤
        Cs * T.pl.psi0 (i + 1) * Tm := by
      rw [hTm]
      have hX0 : 0 ≤ T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β) := Real.rpow_nonneg hNm0.le _
      calc Real.sqrt κc * Cs * T.pl.psi0 (i + 1) * T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β)
          = Cs * T.pl.psi0 (i + 1) *
            (Real.sqrt κc * T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β) * 1) := by ring
        _ ≤ Cs * T.pl.psi0 (i + 1) * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β) *
            (T.pl.P m).gauge (Cg (T.pl.P m).β)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hσm_ge hX0) hgm1 zero_le_one
                (mul_nonneg hσm0 hX0)
    exact h1.trans (h2.trans (h3.trans h4))
  have hcur0 : ∀ i, 0 ≤ T.pl.psi0 (i + 1) * T.pl.varpiS i ^ a := fun i ↦
    mul_nonneg (hFS.pos i).1.le (pow_nonneg (hFS.pos i).2.le _)
  have hψm : 0 < T.pl.psi0 (m + 1) := (hFS.pos m).1
  have hψmle1 : T.pl.psi0 (m + 1) ≤ 1 := by
    have h := (Tower.schedule_sizes_ring _ T Cg (m + 1) (hT.state (m + 1) (by omega))).1 (m + 1)
        (by omega) le_rfl
    linarith [h.2.1]
  have hUeq : T.pl.psi0 (m + 1) * T.pl.Ufan m k a = ∑ i ∈ Finset.Icc m k,
      T.pl.psi0 (i + 1) * T.pl.varpiS i ^ a := by
    unfold TowerData.Ufan; rw [mul_div_cancel₀ _ hψm.ne']
  have hUown : T.pl.varpiS m ^ a ≤ T.pl.Ufan m k a := hFS.U_own m k a hmk
  have hWU : 1 ≤ W * T.pl.Ufan m k a := by
    have hϖmono : T.pl.varpiS 0 ≤ T.pl.varpiS m := by
      obtain ⟨q, hq0, hq1, hlad⟩ := hFS.varpi_ladder
      have hstep : ∀ j, T.pl.varpiS j ≤ T.pl.varpiS (j + 1) :=
        fun j ↦ (hlad j).trans (by nlinarith [(hFS.pos (j + 1)).2])
      have : ∀ j, T.pl.varpiS 0 ≤ T.pl.varpiS j := fun j ↦ by
        induction j with
        | zero => exact le_rfl
        | succ j ih => exact ih.trans (hstep j)
      exact this m
    exact siteRows_of_nodeRows_ring_s_cyl_6_auxv_c0'' a n ha (T.pl.varpiS 0) (T.pl.varpiS m) _
        hϖ0 hϖmono hUown
  have hmain : ∑ i ∈ Finset.Icc m k, Ls i ^ a * Lv i ≤ Dv * (1 + Cs) * Tm * T.pl.Ufan m k a := by
    have hsplit : ∑ i ∈ Finset.Icc m k, Ls i ^ a * Lv i = Ls m ^ a * Lv m + ∑ i ∈ Finset.Ioc m k,
        Ls i ^ a * Lv i := by
      rw [← Finset.sum_Ioc_add_eq_sum_Icc hmk]; exact add_comm _ _
    rw [hsplit]
    have hA : Ls m ^ a * Lv m ≤ Dv * Tm * T.pl.Ufan m k a := by
      refine (hterm m hm).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left hown hDv0) hUown (pow_nonneg (hFS.pos m).2.le _)
          (mul_nonneg hDv0 hTm0)
    have hB : ∑ i ∈ Finset.Ioc m k, Ls i ^ a * Lv i ≤ Dv * Cs * Tm * T.pl.Ufan m k a := by
      calc ∑ i ∈ Finset.Ioc m k, Ls i ^ a * Lv i ≤ ∑ i ∈ Finset.Ioc m k,
            Dv * Cs * Tm * (T.pl.psi0 (i + 1) * T.pl.varpiS i ^ a) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hmi : m < i := (Finset.mem_Ioc.mp hi).1
            refine (hterm i (by omega)).trans ?_
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hyoung i hmi) hDv0)
                (pow_nonneg (hFS.pos i).2.le a)
            refine this.trans (le_of_eq ?_); ring
        _ = Dv * Cs * Tm * ∑ i ∈ Finset.Ioc m k, T.pl.psi0 (i + 1) * T.pl.varpiS i ^ a := by
          rw [Finset.mul_sum]
        _ ≤ Dv * Cs * Tm * ∑ i ∈ Finset.Icc m k, T.pl.psi0 (i + 1) * T.pl.varpiS i ^ a := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Icc_self)
                fun i _ _ ↦ hcur0 i
        _ = Dv * Cs * Tm * (T.pl.psi0 (m + 1) * T.pl.Ufan m k a) := by rw [hUeq]
        _ ≤ Dv * Cs * Tm * (1 * T.pl.Ufan m k a) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hψmle1 hU0.le) (by positivity)
        _ = Dv * Cs * Tm * T.pl.Ufan m k a := by ring
    calc Ls m ^ a * Lv m + ∑ i ∈ Finset.Ioc m k, Ls i ^ a * Lv i ≤ Dv * Tm * T.pl.Ufan m k a +
          Dv * Cs * Tm * T.pl.Ufan m k a :=
          add_le_add hA hB
      _ = Dv * (1 + Cs) * Tm * T.pl.Ufan m k a := by ring
  have hchild : LsG (k + 1) ^ (a + 1) * LvG (k + 1) ≤ Dw * Cs * Ξs * W * Tm * T.pl.Ufan m k a := by
    refine (htermG (k + 1) (by omega)).trans ?_
    have h1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hyoungG (k + 1) (by omega)) hDw0)
          (pow_nonneg (hFS.pos (k + 1)).2.le a)
    refine h1.trans ?_
    have hΞa : T.pl.psi0 (k + 1 + 1) * T.pl.varpiS (k + 1) ^ a ≤ Ξs := by
      have h := hΞ a (k + 2)
      have hmem : k + 1 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
      have h' :=
        (Finset.single_le_sum (f := fun m ↦ T.pl.psi0 (m + 1) * T.pl.varpiS m ^ a)
            (fun m _ ↦ hcur0 m) hmem).trans h
      have hΞj : Ξ a ≤ Ξs := by
        rw [hΞs]; exact Finset.single_le_sum (f := Ξ) (fun j _ ↦ hΞ0 j)
            (Finset.mem_range.mpr (by omega))
      exact h'.trans hΞj
    calc Dw * (Cs * T.pl.psi0 (k + 1 + 1) * Tm) * T.pl.varpiS (k + 1) ^ a
        = Dw * Cs * Tm * (T.pl.psi0 (k + 1 + 1) * T.pl.varpiS (k + 1) ^ a) := by ring
      _ ≤ Dw * Cs * Tm * Ξs := mul_le_mul_of_nonneg_left hΞa (by positivity)
      _ = Dw * Cs * Tm * Ξs * 1 := (mul_one _).symm
      _ ≤ Dw * Cs * Tm * Ξs * (W * T.pl.Ufan m k a) := mul_le_mul_of_nonneg_left hWU (by positivity)
      _ = Dw * Cs * Ξs * W * Tm * T.pl.Ufan m k a := by ring
  calc ∑ i ∈ Finset.Icc m k, Ls i ^ a * Lv i + LsG (k + 1) ^ (a + 1) * LvG (k + 1)
      ≤ Dv * (1 + Cs) * Tm * T.pl.Ufan m k a + Dw * Cs * Ξs * W * Tm * T.pl.Ufan m k a :=
        add_le_add hmain hchild
    _ = (Dv * (1 + Cs) + Dw * Cs * Ξs * W) * Tm * T.pl.Ufan m k a := by ring

/-- The node velocity sums are at most `Cv σ_flat N^(-2+17β/8) P Ufan`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_nodeVelSum17V2u (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ) (Kc : ℝ) (hKc : 1 ≤ Kc) (Ls Lv LsG LvG : ℕ → ℝ)
    (hLs : ∀ m, 1 ≤ m → 0 ≤ Ls m ∧
      Ls m ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m))
    (hLv : ∀ m, 1 ≤ m → 0 ≤ Lv m ∧
      Lv m ≤ Kc * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) *
        (T.pl.P m).gauge (Cg (T.pl.P m).β)))
    (hLsG : ∀ m, 1 ≤ m → 0 ≤ LsG m ∧
      LsG m ≤ Kc * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
        (3 / 4 * (T.pl.P m).β)))
    (hLvG : ∀ m, 1 ≤ m → 0 ≤ LvG m ∧
      LvG m ≤ Kc * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β) ^ 2)) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ k, 1 ≤ k → ∀ m, 1 ≤ m → m ≤ k → ∀ a ≤ n + 1,
      ∑ i ∈ Finset.Icc m k, Ls i ^ a * Lv i + LsG (k + 1) ^ (a + 1) * LvG (k + 1) ≤
        (Cv * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 17 / 8 * (T.pl.P m).β) * T.gaugeL Cg m)) *
          T.pl.Ufan m k a := by
  obtain ⟨Cv, hCv0, h⟩ := siteRows_of_nodeRows_ring_s_cyl_6_auxv_nodeVelSumV2u NStar Cr Cg K hK χ₀
      hχ η T hT hNreg hCrle hCg n Kc hKc
    Ls Lv LsG LvG hLs hLv hLsG hLvG
  refine ⟨Cv, hCv0, fun k hk m hm hmk a ha ↦ ?_⟩
  refine (h k hk m hm hmk a ha).trans ?_
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNmeq : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
  have hlogm : 1 ≤ Real.log (T.pl.N m) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hg0 : 0 ≤ T.gaugeL Cg m := by
    unfold TowerData.gaugeL LayerParams.gauge; rw [← hNmeq]; exact Real.rpow_nonneg (by linarith) _
  have hpow : T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β) ≤ T.pl.N m ^ (-2 + 17 / 8 * (T.pl.P m).β) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith [(T.pl.P m).β_pos])
  have hU0 : 0 ≤ T.pl.Ufan m k a :=
    ((SolutionConstruction.fan_sched NStar T.pl hT.toCore).U_pos m k a hmk).le
  have hσ0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
  apply mul_le_mul_of_nonneg_right _ hU0
  apply mul_le_mul_of_nonneg_left _ hCv0
  change T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 15 / 8 * (T.pl.P m).β) *
      (T.pl.P m).gauge (Cg (T.pl.P m).β) ≤
    T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 17 / 8 * (T.pl.P m).β) * T.gaugeL Cg m
  unfold TowerData.gaugeL
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hσ0)
      (by unfold TowerData.gaugeL at hg0; exact hg0)

/-- The node velocity sums from layer 1, with the base weights `Ufan 0`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_nodeVelSum17V2u_base (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ) (Kc : ℝ) (hKc : 1 ≤ Kc) (Ls Lv LsG LvG : ℕ → ℝ)
    (hLs : ∀ m, 1 ≤ m → 0 ≤ Ls m ∧
      Ls m ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m))
    (hLv : ∀ m, 1 ≤ m → 0 ≤ Lv m ∧
      Lv m ≤ Kc * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) *
        (T.pl.P m).gauge (Cg (T.pl.P m).β)))
    (hLsG : ∀ m, 1 ≤ m → 0 ≤ LsG m ∧
      LsG m ≤ Kc * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
        (3 / 4 * (T.pl.P m).β)))
    (hLvG : ∀ m, 1 ≤ m → 0 ≤ LvG m ∧
      LvG m ≤ Kc * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β) ^ 2)) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ k, 1 ≤ k → ∀ a ≤ n + 1,
      ∑ i ∈ Finset.Icc 1 k, Ls i ^ a * Lv i + LsG (k + 1) ^ (a + 1) * LvG (k + 1) ≤
        (Cb * (T.pl.sigmaFlat 1 * T.pl.N 1 ^ (-2 + 17 / 8 * (T.pl.P 1).β) * T.gaugeL Cg 1)) *
          T.pl.Ufan 0 k a := by
  obtain ⟨Cv, hCv0, h⟩ := siteRows_of_nodeRows_ring_s_cyl_6_auxv_nodeVelSum17V2u NStar Cr Cg K hK χ₀
      hχ η T hT hNreg hCrle hCg n Kc hKc
    Ls Lv LsG LvG hLs hLv hLsG hLvG
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hψ1 : 0 < T.pl.psi0 1 := (hFS.pos 0).1
  have hψ2 : 0 < T.pl.psi0 2 := (hFS.pos 1).1
  refine ⟨Cv * (T.pl.psi0 1 / T.pl.psi0 2), by positivity, fun k hk a ha ↦ ?_⟩
  obtain ⟨hU, _⟩ := siteRows_of_nodeRows_ring_s_cyl_6_auxv_Ufan1_le_base NStar Cr Cg K hK
      χ₀ hχ η T hT k a
  refine (h k hk 1 le_rfl hk a ha).trans ?_
  obtain ⟨-, -, hg1, -⟩ : Real.exp 1 ≤ T.pl.N 1 ∧ 1 ≤ Real.log (T.pl.N 1) ∧ 1 ≤ T.gaugeL Cg 1 ∧
      0 ≤ T.gaugeL Cg 1 := by
    have hSF := staircase_facts_ring NStar Cr Cg T hT
    obtain ⟨-, -, hst, -, -⟩ :=
      hT.older 1 le_rfl (T.pl.t 1) ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
          1 le_rfl le_rfl
    obtain ⟨R, -, -, Kc', hH, -, -⟩ := hst
    have hNm : T.pl.N 1 = (T.pl.P 1).N := by simp [TowerData.N, show (1 : ℕ) ≠ 0 by omega]
    have hNe : Real.exp 1 ≤ T.pl.N 1 := by rw [hNm]; exact hH.gauge.N_ge
    have hlog1 : 1 ≤ Real.log (T.pl.N 1) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
    have hg1 : 1 ≤ T.gaugeL Cg 1 := by
      unfold TowerData.gaugeL LayerParams.gauge; rw [← hNm]
      exact Real.one_le_rpow hlog1 (hCg _ (T.pl.P 1).β_pos).le
    exact ⟨hNe, hlog1, hg1, zero_le_one.trans hg1⟩
  have hT10 : 0 ≤ T.pl.sigmaFlat 1 * T.pl.N 1 ^ (-2 + 17 / 8 * (T.pl.P 1).β) * T.gaugeL Cg 1 :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl 1).le _)) (by linarith)
  calc Cv * (T.pl.sigmaFlat 1 * T.pl.N 1 ^ (-2 + 17 / 8 * (T.pl.P 1).β) * T.gaugeL Cg 1) *
        T.pl.Ufan 1 k a
      ≤ Cv * (T.pl.sigmaFlat 1 * T.pl.N 1 ^ (-2 + 17 / 8 * (T.pl.P 1).β) * T.gaugeL Cg 1) *
        ((T.pl.psi0 1 / T.pl.psi0 2) * T.pl.Ufan 0 k a) :=
        mul_le_mul_of_nonneg_left hU (mul_nonneg hCv0 hT10)
    _ = _ := by ring

end SolutionConstruction
end Ring
end EulerBlowup
