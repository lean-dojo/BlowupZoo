/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanOrderZero
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.TimeRegLayer.LayerRows

public import EulerBlowup.SolutionConstruction.LayerRows.FanRows
import CAS.CEGA
public import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness
import EulerBlowup.SolutionConstruction.LayerRows.JunkRatio.SegmentRows

/-!
# Inputs of the amplitude rows

Rows of the amplitude generator `ampGen (a, b)` on a window follow from rows of its coefficients
(`timeReg_layer_ampRows_ring_s_pot_12_aux_bbarRowsP`), with weighted rows of `1 / q` for
`|q| ≥ δ₀`. Along the tower the wave vector stays of length at least `2^(-1/2)`
(`timeReg_layer_ampRows_ring_s_pot_12_aux_bbarInputsW3`), the amplitude rate `aGen m` is smooth on
the era of layer `m` with time derivatives at most `C ψ₀ varpiS(m - 1)^a` on later stages
(`timeReg_layer_ampRows_ring_s_cyl_6_aux_aGen_rate`), and the gradient error of the node background
and the node offset have weighted rows (`timeReg_layer_ampRows_ring_s_pot_12_aux_ErowsK`,
`timeReg_layer_ampRows_ring_s_pot_12_aux_nodeRelP`).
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

set_option maxHeartbeats 1000000 in
-- 484826 heartbeats: 6 `nlinarith`, 11 `linarith`; 141-line proof, 23-line statement
/-- Arithmetic of the amplitude rows: the gauge and envelope factors of the error term are absorbed
into `K₄ KE Kn`. -/
theorem timeReg_layer_ampRows_ring_s_cyl_6_aux_CEEb_le (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ) :
    ∃ K₄ : ℝ, 1 ≤ K₄ ∧ ∀ m, 1 ≤ m → n + 1 ≤ Tower.m0β (T.pl.P m).β + 2 →
    ∀ Kn KE : ℝ, 0 ≤ Kn → 0 ≤ KE →
      (2 ^ n * 1 * (2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) +
        2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1)) *
          ((max 1
            (2 ^ n * 1 * (2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) *
              (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) +
              2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1) *
                (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * 1)) / ((2 : ℝ) ^
                (-(1 / 2 : ℝ))) ^ 2)) ^ n /
            ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) *
        (KE * (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ (n + 3) *
          (Kn * ((envU Cg T n m + T.pl.sigmaFlat m) * T.pl.N m ^
            (-2 + 2 * T.betaL m) * T.gaugeL Cg m)))
        ≤ K₄ * KE * Kn := by
  have hκ := hT.kpos
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨U, hU1, hU⟩ := Snd_scale4_ring_aux_unit NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  set R : ℝ := max 1 (Layer.rowG 18 n)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := by linarith
  have hrowG : 0 ≤ Layer.rowG 18 n := by unfold Layer.rowG; positivity
  set Cce : ℝ := 2 ^ (2 * n * n + 4 * n + 2) * R ^ (2 * n + 1) with hCcedef
  have hCce0 : 0 ≤ Cce := by rw [hCcedef]; positivity
  set a2 : ℝ := Cce * R ^ (n + 3) * (U + Real.sqrt κc * Cs) with ha2
  have ha20 : 0 ≤ a2 := by rw [ha2]; positivity
  refine ⟨1 + a2, by linarith, fun m hm hcap Kn KE hKn hKE ↦ ?_⟩
  have hβ := (T.pl.P m).β_pos
  have hβle := (T.pl.P m).β_le
  obtain ⟨hgCr0, hgCr, hg1⟩ :=
    timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le NStar Cr Cg K hK χ₀ hχ η T hT
        hNreg hCrle hCg m hm
  obtain ⟨hNe, -, -, hP, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  set N : ℝ := T.pl.N m
  set β : ℝ := (T.pl.P m).β
  set G : ℝ := T.gaugeL Cg m with hGdef
  set Gr : ℝ := (T.pl.P m).gauge (Cr (T.pl.P m).β)
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < N := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hGN : G ≤ N ^ (β / 4) := by rw [hGdef]; unfold TowerData.gaugeL; exact hP
  set X : ℝ := Layer.rowG 18 n * Gr * 1 with hXdef
  have hX0 : 0 ≤ X := by rw [hXdef, mul_one]; exact mul_nonneg hrowG hgCr0
  have hXY : X ≤ R * G := by rw [hXdef, mul_one]; exact mul_le_mul (le_max_right _ _) hgCr hgCr0 hR0
  have hY1 : 1 ≤ R * G := by nlinarith
  set CEv : ℝ := 2 ^ n * 1 * (2 ^ n * 1 * X + 2 ^ n * 1 * X) *
      ((max 1 (2 ^ n * 1 * (2 ^ n * 1 * X * X + 2 ^ n * 1 * X * X) /
        ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) ^ n / ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) with hCEv
  have hCE : CEv ≤ Cce * G ^ (2 * n + 1) := by
    have h := timeReg_layer_ampRows_ring_s_cyl_6_aux_CE_le n X (R * G) hX0 hY1 hXY
    rw [hCEv]; refine h.trans (le_of_eq ?_); rw [hCcedef, mul_pow]; ring
  have hGrpow : Gr ^ (n + 3) ≤ R ^ (n + 3) * G ^ (n + 3) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hgCr0 (hgCr.trans (by nlinarith)) _
  have henv : envU Cg T n m ≤ U * N ^ (β / 8) := by
    have := hU m hm 1 (by omega); rwa [pow_one] at this
  have henv0 : 0 ≤ envU Cg T n m := by
    unfold envU
    have hK0 : 0 ≤ Layer.Kreg n (T.pl.P m).β := by unfold Layer.Kreg; positivity
    exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (Real.log_nonneg hN1) _)) (pow_nonneg (by
      have := (Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm).2.1
      linarith) 3)
  have hσf0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
  set Sd : ℝ := (envU Cg T n m + T.pl.sigmaFlat m) * N ^ (-2 + 2 * β) * G with hSd
  have hSdEq : (envU Cg T n m + T.pl.sigmaFlat m) * T.pl.N m ^ (-2 + 2 * T.betaL m) *
      T.gaugeL Cg m = Sd := by
    rfl
  have hSd0 : 0 ≤ Sd := by
    rw [hSd]; exact mul_nonneg (mul_nonneg (add_nonneg henv0 hσf0) (Real.rpow_nonneg hN0.le _)) hG0
  have hψle1 : T.pl.psi0 (m + 1) ≤ 1 := by
    have h := (Tower.schedule_sizes_ring _ T Cg (m + 1) (hT.state (m + 1) (by omega))).1 (m + 1)
        (by omega) le_rfl
    linarith [h.2.1]
  have hψ0 : 0 < T.pl.psi0 (m + 1) := (hFS.pos m).1
  have hσle : T.pl.sigmaFlat m ≤ Real.sqrt κc * Cs * N ^ (3 / 2 * β) := by
    have hs := hsize m hm
    have hXp : 0 < N ^ (3 / 2 * β) := Real.rpow_pos_of_pos hN0 _
    have hsqA : Real.sqrt (T.pl.Aflat m) ≤ Cs * T.pl.psi0 (m + 1) ^ 2 * N ^ (3 / 2 * β) := by
      have h1 := mul_le_mul_of_nonneg_right hs hXp.le
      rw [mul_comm (N ^ (-(3 / 2 * β))) _, mul_assoc, ← Real.rpow_add hN0, show -(3 / 2 * β) +
          3 / 2 * β = 0 by ring,
        Real.rpow_zero, mul_one] at h1
      exact h1
    have hψ2 : T.pl.psi0 (m + 1) ^ 2 ≤ 1 := by nlinarith
    unfold TowerData.sigmaFlat
    rw [Real.sqrt_mul hκ.le]
    calc Real.sqrt κc * Real.sqrt (T.pl.Aflat m) ≤
          Real.sqrt κc * (Cs * T.pl.psi0 (m + 1) ^ 2 * N ^ (3 / 2 * β)) :=
          mul_le_mul_of_nonneg_left hsqA (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt κc * (Cs * 1 * N ^ (3 / 2 * β)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ2 (by linarith)) hXp.le
      _ = Real.sqrt κc * Cs * N ^ (3 / 2 * β) := by ring
  have hGtot : G ^ (2 * n + 1) * G ^ (n + 3) * G ≤ N ^ (β / 4 * (((3 * n + 5 : ℕ)) : ℝ)) := by
    calc G ^ (2 * n + 1) * G ^ (n + 3) * G = G ^ (3 * n + 5) := by ring
      _ ≤ (N ^ (β / 4)) ^ (3 * n + 5) := pow_le_pow_left₀ hG0 hGN _
      _ = N ^ (β / 4 * (((3 * n + 5 : ℕ)) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
  have hm0 := timeReg_layer_ampRows_ring_s_cyl_6_aux_m0β_mul β hβ
  have hnb : ((n : ℝ) + 1) * β ≤ 1 / 8 + 3 * β := by
    have h1 : ((n : ℝ) + 1) ≤ (Tower.m0β β : ℝ) + 2 := by exact_mod_cast hcap
    nlinarith
  have hb : β / 4 * (((3 * n + 5 : ℕ)) : ℝ) = 3 / 4 * (((n : ℝ) + 1) * β) + β / 2 := by
    push_cast; ring
  have hexp1 : β / 4 * (((3 * n + 5 : ℕ)) : ℝ) + (-2 + 2 * β) + β / 8 ≤ 0 := by rw [hb]; nlinarith
  have hexp2 : β / 4 * (((3 * n + 5 : ℕ)) : ℝ) + (-2 + 2 * β) + 3 / 2 * β ≤ 0 := by
    rw [hb]; nlinarith
  have hNp1 : N ^ (β / 4 * (((3 * n + 5 : ℕ)) : ℝ)) * N ^ (-2 + 2 * β) * N ^ (β / 8) ≤ 1 := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 hexp1
  have hNp2 : N ^ (β / 4 * (((3 * n + 5 : ℕ)) : ℝ)) * N ^ (-2 + 2 * β) * N ^ (3 / 2 * β) ≤ 1 := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 hexp2
  have hX22 : 0 ≤ N ^ (-2 + 2 * β) := Real.rpow_nonneg hN0.le _
  have hU0 : 0 ≤ U := by linarith
  have hCsK : 0 ≤ Real.sqrt κc * Cs := mul_nonneg (Real.sqrt_nonneg _) (le_trans zero_le_one hCs1)
  rw [hSdEq]
  have hq0 : 0 ≤ KE * Gr ^ (n + 3) * (Kn * Sd) :=
    mul_nonneg (mul_nonneg hKE (pow_nonneg hgCr0 _)) (mul_nonneg hKn hSd0)
  have hq1 : 0 ≤ Cce * G ^ (2 * n + 1) := mul_nonneg hCce0 (pow_nonneg hG0 _)
  have hstep1 : CEv * (KE * Gr ^ (n + 3) * (Kn * Sd)) ≤
      (Cce * G ^ (2 * n + 1)) * (KE * (R ^ (n + 3) * G ^ (n + 3)) * (Kn * Sd)) :=
    mul_le_mul hCE (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGrpow hKE)
      (mul_nonneg hKn hSd0)) hq0 hq1
  have hstep2 : (Cce * G ^ (2 * n + 1)) * (KE * (R ^ (n + 3) * G ^ (n + 3)) * (Kn * Sd)) =
      Cce * R ^ (n + 3) * KE * Kn *
        ((G ^ (2 * n + 1) * G ^ (n + 3) * G) * N ^ (-2 + 2 * β) *
          (envU Cg T n m + T.pl.sigmaFlat m)) := by
    ring
  have hstep3 : (G ^ (2 * n + 1) * G ^ (n + 3) * G) * N ^ (-2 + 2 * β) *
      (envU Cg T n m + T.pl.sigmaFlat m) ≤ U + Real.sqrt κc * Cs := by
    calc (G ^ (2 * n + 1) * G ^ (n + 3) * G) * N ^ (-2 + 2 * β) * (envU Cg T n m + T.pl.sigmaFlat m)
        ≤ (N ^ (β / 4 * (((3 * n + 5 : ℕ)) : ℝ)) * N ^ (-2 + 2 * β)) *
          (U * N ^ (β / 8) + Real.sqrt κc * Cs * N ^ (3 / 2 * β)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hGtot hX22) (add_le_add henv hσle)
            (add_nonneg henv0 hσf0)
            (mul_nonneg (Real.rpow_nonneg hN0.le _) hX22)
      _ = U * (N ^ (β / 4 * (((3 * n + 5 : ℕ)) : ℝ)) * N ^ (-2 + 2 * β) * N ^ (β / 8)) +
            Real.sqrt κc * Cs * (N ^ (β / 4 * (((3 * n + 5 : ℕ)) : ℝ)) * N ^
              (-2 + 2 * β) * N ^ (3 / 2 * β)) := by ring
      _ ≤ U * 1 + Real.sqrt κc * Cs * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hNp1 hU0) (mul_le_mul_of_nonneg_left hNp2 hCsK)
      _ = U + Real.sqrt κc * Cs := by ring
  calc CEv * (KE * Gr ^ (n + 3) * (Kn * Sd))
      ≤ Cce * R ^ (n + 3) * KE * Kn *
        ((G ^ (2 * n + 1) * G ^ (n + 3) * G) * N ^ (-2 + 2 * β) *
          (envU Cg T n m + T.pl.sigmaFlat m)) := by
        linarith
    _ ≤ Cce * R ^ (n + 3) * KE * Kn * (U + Real.sqrt κc * Cs) :=
        mul_le_mul_of_nonneg_left hstep3
          (mul_nonneg (mul_nonneg (mul_nonneg hCce0 (pow_nonneg hR0 _)) hKE) hKn)
    _ = a2 * KE * Kn := by rw [ha2]; ring
    _ ≤ (1 + a2) * KE * Kn :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hKE) hKn

/-- The time derivatives of the amplitude rate `aGen m` on later stages are at most
`C ψ₀ varpiS(m - 1)^a`. -/
theorem timeReg_layer_ampRows_ring_s_cyl_6_aux_aGen_rate (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n : ℕ) (hgen : T.pl.GenRows n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ≤ n, ∀ k, 1 ≤ k → ∀ m, 1 ≤ m → m ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
        |iteratedDerivWithin a (T.pl.aGen m) (Ici 0) t'| ≤
            C * T.pl.psi0 m * T.pl.varpiS (m - 1) ^ a := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨Cgen, hgen'⟩ := hgen
  choose CU hCU using hFS.U_varpi
  set CUm : ℝ := ∑ a ∈ Finset.range (n + 1), max 0 (CU a)
  have hCUa : ∀ a ≤ n, CU a ≤ CUm := fun a ha ↦
    (le_max_right _ _).trans (Finset.single_le_sum (f := fun a ↦ max 0 (CU a))
      (fun a _ ↦ le_max_left _ _) (Finset.mem_range.mpr (by omega)))
  refine ⟨max 0 Cgen * CUm, by positivity, fun a ha k hk m hm hmk t' ht' htT ↦ ?_⟩
  have hrow := (hgen' a ha k hk m hm hmk t' ht' htT).2
  have hpos := hFS.pos
  have hψ : 0 < T.pl.psi0 m := by
    have := (hpos (m - 1)).1; rwa [show m - 1 + 1 = m by omega] at this
  have hsum0 : 0 ≤ ∑ i ∈ Finset.Icc (m - 1) k, T.pl.psi0 (i + 1) * T.pl.varpiS i ^ a :=
    Finset.sum_nonneg fun i _ ↦ (mul_pos (hpos i).1 (pow_pos (hpos i).2 a)).le
  have hU : ∑ i ∈ Finset.Icc (m - 1) k, T.pl.psi0 (i + 1) * T.pl.varpiS i ^ a =
      T.pl.psi0 m * T.pl.Ufan (m - 1) k a := by
    unfold TowerData.Ufan; rw [show m - 1 + 1 = m by omega]; field_simp
  have hUle : T.pl.Ufan (m - 1) k a ≤ CUm * T.pl.varpiS (m - 1) ^ a :=
    (hCU a (m - 1) k (by omega)).trans
      (mul_le_mul_of_nonneg_right (hCUa a ha) (pow_nonneg (hpos (m - 1)).2.le _))
  calc |iteratedDerivWithin a (T.pl.aGen m) (Ici 0) t'|
      ≤ Cgen * ∑ i ∈ Finset.Icc (m - 1) k, T.pl.psi0 (i + 1) * T.pl.varpiS i ^ a := hrow
    _ ≤ max 0 Cgen * ∑ i ∈ Finset.Icc (m - 1) k, T.pl.psi0 (i + 1) * T.pl.varpiS i ^ a :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hsum0
    _ = max 0 Cgen * (T.pl.psi0 m * T.pl.Ufan (m - 1) k a) := by rw [hU]
    _ ≤ max 0 Cgen * (T.pl.psi0 m * (CUm * T.pl.varpiS (m - 1) ^ a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUle hψ.le) (le_max_left _ _)
    _ = max 0 Cgen * CUm * T.pl.psi0 m * T.pl.varpiS (m - 1) ^ a := by ring

/-- The `β` of each layer is in `(0, 1/80]` and in its own halving chain. -/
theorem timeReg_layer_ampRows_ring_s_pot_6_aux_betaSelf (NStar Cr Cg : ℝ → ℝ)
    {pde : Tower.PDEIface g κc Pr} {Kop : (R2 → ℝ) → R2 → R2}
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde Kop NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m) :
    0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80 ∧ (T.pl.P m).β ∈ Layer.halvingChain (T.pl.P m).β := by
  have hS := (hT.state m hm).1
  obtain ⟨hβm0, hβm1, -⟩ := hS.beta_dyadic m m hm le_rfl le_rfl
  obtain ⟨-, -, h', hh'⟩ := hS.beta_dyadic 1 m le_rfl hm le_rfl
  have hβ1 : (T.pl.P 1).β = 1 / 80 := hT.halving.1
  have e80 : (1 / 80 : ℝ) / (T.pl.P m).β = (2 : ℝ) ^ h' := by grind
  have hfl : ∀ k : ℕ, Nat.floor (Real.logb 2 ((2 : ℝ) ^ k)) = k := by
    intro k; rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.floor_natCast]
  refine ⟨hβm0, hβm1, ?_⟩
  unfold Layer.halvingChain
  rw [e80, hfl]
  refine Finset.mem_image.2 ⟨h', Finset.mem_range.2 (by omega), ?_⟩
  change (1 / 80 : ℝ) / 2 ^ h' = (T.pl.P m).β
  rw [div_eq_iff (by positivity), ← hβ1, hh']; ring

/-- Iterated derivatives within `[a, b]` and within `[a₀, ∞)` agree for a function smooth on the
era. -/
theorem timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : ℝ → V) {a₀ a b T' : ℝ}
    (ha : a₀ ≤ a) (hab : a < b) (hbT : b < T') (hf : ContDiffOn ℝ ∞ f (Ici a₀ ∩ Iio T')) (l : ℕ) :
    ∀ s ∈ Icc a b, iteratedDerivWithin l f (Icc a b) s = iteratedDerivWithin l f (Ici a₀) s := by
  intro s hs
  have hsub : Icc a b ⊆ Ici a₀ ∩ Iio T' := fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans_lt hbT⟩
  have hIco : Ici a₀ ∩ Iio T' = Ico a₀ T' := by ext x; simp [mem_Ico]
  have h1 : iteratedDerivWithin l f (Icc a b) s = iteratedDerivWithin l f (Ici a₀ ∩ Iio T') s := by
    unfold iteratedDerivWithin
    rw [iteratedFDerivWithin_subset (n := l) hsub (uniqueDiffOn_Icc hab)
        (by rw [hIco]; exact uniqueDiffOn_Ico _ _)
      ((hf.of_le (by exact_mod_cast le_top))) hs]
  have h2 : (Ici a₀ ∩ Iio T' : Set ℝ) =ᶠ[𝓝 s] (Ici a₀ : Set ℝ) := by
    filter_upwards [Iio_mem_nhds (hs.2.trans_lt hbT)] with x hx
    show (x ∈ Ici a₀ ∩ Iio T') = (x ∈ Ici a₀)
    exact propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
  rw [h1]
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_congr_set h2]

/-- `⟨v^⊥, w⟩ = -v₁ w₀ + v₀ w₁`. -/
theorem timeReg_layer_ampRows_ring_s_pot_12_aux_perp_inner (v w : R2) : inner ℝ (perp v) w =
    -(v 1) * w 0 + v 0 * w 1 := by
  unfold perp
  simp [e, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]

/-- `|v|² = v₀² + v₁²`. -/
theorem timeReg_layer_ampRows_ring_s_pot_12_aux_norm_sq (v : R2) :
    ‖v‖ ^ 2 = v 0 * v 0 + v 1 * v 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]; ring

/-- `|proj_i ⊗ e_j| ≤ 1`. -/
theorem timeReg_layer_ampRows_ring_s_pot_12_aux_projSmul_norm (i j : Fin 2) :
    ‖(EuclideanSpace.proj (𝕜 := ℝ) i : R2 →L[ℝ] ℝ).smulRight (e j : R2)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, one_mul]
  have h1 : ‖(EuclideanSpace.proj (𝕜 := ℝ) i : R2 →L[ℝ] ℝ) x‖ ≤ ‖x‖ := by
    change ‖x i‖ ≤ ‖x‖
    exact PiLp.norm_apply_le x i
  have h2 : ‖(e j : R2)‖ = 1 := by simp [e]
  rw [h2, mul_one]; exact h1

/-- Rows of `f P + g Q` from rows `A`, `B` of `f`, `g`. -/
theorem timeReg_layer_ampRows_ring_s_pot_12_aux_affW {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (f g : ℝ → ℝ) (P Q : F')
    {t₁ b : ℝ} (ht : t₁ < b) (n : ℕ) (W : ℕ → ℝ) (A B : ℝ)
    (hf : ContDiffOn ℝ ∞ f (Icc t₁ b)) (hg : ContDiffOn ℝ ∞ g (Icc t₁ b))
    (hfr : Kit.Weight.Bdd A W n f (Icc t₁ b)) (hgr : Kit.Weight.Bdd B W n g (Icc t₁ b)) :
    ContDiffOn ℝ ∞ (fun s ↦ f s • P + g s • Q) (Icc t₁ b) ∧
    ∀ a ≤ n, ∀ s ∈ Icc t₁ b,
      ‖iteratedDerivWithin a (fun s ↦ f s • P + g s • Q) (Icc t₁ b) s‖ ≤
        (A * ‖P‖ + B * ‖Q‖) * W a := by
  refine ⟨(hf.smul contDiffOn_const).add (hg.smul contDiffOn_const), ?_⟩
  intro a ha s hs
  have hu : UniqueDiffOn ℝ (Icc t₁ b) := uniqueDiffOn_Icc ht
  have hf' : ContDiffWithinAt ℝ a f (Icc t₁ b) s := (hf s hs).of_le (by exact_mod_cast le_top)
  have hg' : ContDiffWithinAt ℝ a g (Icc t₁ b) s := (hg s hs).of_le (by exact_mod_cast le_top)
  have h1 : iteratedDerivWithin a (fun s ↦ f s • P + g s • Q) (Icc t₁ b) s =
      iteratedDerivWithin a f (Icc t₁ b) s • P + iteratedDerivWithin a g (Icc t₁ b) s • Q := by
    have e := iteratedDerivWithin_add (h := hu) (hx := hs) (hf'.smul contDiffWithinAt_const)
      (hg'.smul contDiffWithinAt_const) (f := fun s ↦ f s • P) (g := fun s ↦ g s • Q)
    rw [show (fun s ↦ f s • P + g s • Q) = (fun s ↦ f s • P) + (fun s ↦ g s • Q) from rfl, e,
      iteratedDerivWithin_smul_const (h := hu) (hx := hs) hf',
        iteratedDerivWithin_smul_const (h := hu) (hx := hs) hg']
  rw [h1]
  calc ‖iteratedDerivWithin a f (Icc t₁ b) s • P + iteratedDerivWithin a g (Icc t₁ b) s • Q‖
      ≤ ‖iteratedDerivWithin a f (Icc t₁ b) s • P‖ + ‖iteratedDerivWithin a g (Icc t₁ b) s • Q‖ :=
        norm_add_le _ _
    _ = |iteratedDerivWithin a f (Icc t₁ b) s| * ‖P‖ +
        |iteratedDerivWithin a g (Icc t₁ b) s| * ‖Q‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ A * W a * ‖P‖ + B * W a * ‖Q‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (hfr a ha s hs) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hgr a ha s hs) (norm_nonneg _))
    _ = (A * ‖P‖ + B * ‖Q‖) * W a := by ring

/-- Weighted rows of `1 / q` for `|q| ≥ δ₀` with weighted rows `Q`. -/
theorem timeReg_layer_ampRows_ring_s_pot_12_aux_invRowsPoly (K Q δ₀ : ℝ)
    (hδ : 0 < δ₀) (hK : 0 ≤ K)
    (hQ : 0 ≤ Q) (n : ℕ)
    (W : ℕ → ℝ) (hW : Kit.Weight.SubMult K W) (hW0 : 1 ≤ W 0)
    {a b : ℝ} (hab : a < b) (q : ℝ → ℝ) (hq : ContDiffOn ℝ ∞ q (Icc a b))
    (hqδ : ∀ x ∈ Icc a b, δ₀ ≤ |q x|)
    (hQb : Kit.Weight.Bdd Q W n q (Icc a b)) :
    Kit.Weight.Bdd ((max 1 (2 ^ n * K * Q / δ₀)) ^ n / δ₀) W n (fun x ↦ (q x)⁻¹) (Icc a b) := by
  set A : ℝ := max 1 (2 ^ n * K * Q / δ₀)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hU := uniqueDiffOn_Icc hab
  have hq0 : ∀ x ∈ Icc a b, q x ≠ 0 := fun x hx h ↦ by grind
  set r : ℝ → ℝ := fun x ↦ (q x)⁻¹ with hr
  have hrs : ContDiffOn ℝ ∞ r (Icc a b) := hq.inv hq0
  have hWnn : ∀ m, 0 ≤ W m := fun m ↦ (hW.pos m).le
  have hLeib : ∀ m, 1 ≤ m → ∀ x ∈ Icc a b,
      q x * iteratedDerivWithin m r (Icc a b) x =
        -∑ i ∈ Finset.Ico 1 (m + 1), (m.choose i : ℝ) * iteratedDerivWithin i q (Icc a b) x *
          iteratedDerivWithin (m - i) r (Icc a b) x := by
    intro m hm x hx
    have hqm : ContDiffWithinAt ℝ m q (Icc a b) x := (hq x hx).of_le (by exact_mod_cast le_top)
    have hrm : ContDiffWithinAt ℝ m r (Icc a b) x := (hrs x hx).of_le (by exact_mod_cast le_top)
    have hprod := iteratedDerivWithin_mul hx hU hqm hrm
    have hone : iteratedDerivWithin m (q * r) (Icc a b) x = 0 := by
      have heq : EqOn (q * r) (fun _ ↦ (1 : ℝ)) (Icc a b) := fun y hy ↦ by cas
      rw [iteratedDerivWithin_congr heq hx, iteratedDerivWithin_const]
      simp [Nat.pos_iff_ne_zero.1 hm]
    rw [hone, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at hprod
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul,
        iteratedDerivWithin_zero, Nat.sub_zero] at hprod
    linarith
  have key : ∀ m, m ≤ n → ∀ j ≤ m, ∀ x ∈ Icc a b, |iteratedDerivWithin j r (Icc a b) x| ≤
      A ^ j / δ₀ * W j := by
    intro m
    induction m with
    | zero =>
      intro _ j hj x hx
      have hj0 : j = 0 := by omega
      subst hj0
      rw [iteratedDerivWithin_zero, pow_zero, hr]
      simp only [abs_inv]
      calc |q x|⁻¹ ≤ δ₀⁻¹ := inv_anti₀ hδ (hqδ x hx)
        _ = 1 / δ₀ * 1 := by ring
        _ ≤ 1 / δ₀ * W 0 := mul_le_mul_of_nonneg_left hW0 (by positivity)
    | succ m ih =>
      intro hmn j hj x hx
      by_cases hjm : j ≤ m
      · exact ih (by omega) j hjm x hx
      have hjeq : j = m + 1 := by omega
      subst hjeq
      have hL := hLeib (m + 1) (by omega) x hx
      have hqx : δ₀ ≤ |q x| := hqδ x hx
      have hsum : |∑ i ∈ Finset.Ico 1 (m + 1 + 1),
          ((m + 1).choose i : ℝ) * iteratedDerivWithin i q (Icc a b) x *
            iteratedDerivWithin (m + 1 - i) r (Icc a b) x| ≤
          ∑ i ∈ Finset.Ico 1 (m + 1 + 1),
            ((m + 1).choose i : ℝ) * (Q * W i) * (A ^ m / δ₀ * W (m + 1 - i)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
        have hi2 : i ≤ m + 1 := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hi).2
        rw [abs_mul, abs_mul, Nat.abs_cast]
        have e1 := hQb i (hi2.trans hmn) x hx
        have e2 : |iteratedDerivWithin (m + 1 - i) r (Icc a b) x| ≤ A ^ m / δ₀ * W (m + 1 - i) := by
          have h := ih (by omega) (m + 1 - i) (by omega) x hx
          refine h.trans (mul_le_mul_of_nonneg_right ?_ (hWnn _))
          exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hA1 (by omega)) hδ.le
        have hc0 : 0 ≤ ((m + 1).choose i : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left e1 hc0) e2 (abs_nonneg _)
            (mul_nonneg hc0 (mul_nonneg hQ (hWnn i)))
      have hsum2 : ∑ i ∈ Finset.Ico 1 (m + 1 + 1),
          ((m + 1).choose i : ℝ) * (Q * W i) * (A ^ m / δ₀ * W (m + 1 - i)) ≤
          (2 : ℝ) ^ (m + 1) * (Q * (A ^ m / δ₀) * (K * W (m + 1))) := by
        calc ∑ i ∈ Finset.Ico 1 (m + 1 + 1), ((m + 1).choose i : ℝ) * (Q * W i) * (A ^
            m / δ₀ * W (m + 1 - i))
            ≤ ∑ i ∈ Finset.Ico 1 (m + 1 + 1),
              ((m + 1).choose i : ℝ) * (Q * (A ^ m / δ₀) * (K * W (m + 1))) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi2 : i ≤ m + 1 := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hi).2
              have hw := hW.mul_le i (m + 1 - i)
              rw [Nat.add_sub_cancel' hi2] at hw
              have : ((m + 1).choose i : ℝ) * (Q * W i) * (A ^ m / δ₀ * W (m + 1 - i)) =
                  ((m + 1).choose i : ℝ) * (Q * (A ^ m / δ₀) * (W i * W (m + 1 - i))) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hw
                    (mul_nonneg hQ (div_nonneg (pow_nonneg hA0 _) hδ.le))) (Nat.cast_nonneg _)
          _ = (∑ i ∈ Finset.Ico 1 (m + 1 + 1), ((m + 1).choose i : ℝ)) *
              (Q * (A ^ m / δ₀) * (K * W (m + 1))) := by
              rw [Finset.sum_mul]
          _ ≤ (2 : ℝ) ^ (m + 1) * (Q * (A ^ m / δ₀) * (K * W (m + 1))) := by
              apply mul_le_mul_of_nonneg_right _
                  (mul_nonneg (mul_nonneg hQ (div_nonneg (pow_nonneg hA0 _) hδ.le))
                    (mul_nonneg hK (hWnn _)))
              have hfull : (∑ i ∈ Finset.range (m + 1 + 1), ((m + 1).choose i : ℝ)) =
                  2 ^ (m + 1) := by
                exact_mod_cast Nat.sum_range_choose (m + 1)
              rw [← hfull, Finset.range_eq_Ico]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl)
                  (fun i _ _ ↦ Nat.cast_nonneg _)
      have hmain : |q x| * |iteratedDerivWithin (m + 1) r (Icc a b) x| ≤
          (2 : ℝ) ^ (m + 1) * (Q * (A ^ m / δ₀) * (K * W (m + 1))) := by
        rw [← abs_mul, hL, abs_neg]
        exact hsum.trans hsum2
      have hstep : (2 : ℝ) ^ (m + 1) * (Q * (A ^ m / δ₀) * (K * W (m + 1))) ≤
          δ₀ * (A ^ (m + 1) / δ₀ * W (m + 1)) := by
        have h2 : (2 : ℝ) ^ (m + 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hmn
        have hAge : 2 ^ n * K * Q / δ₀ ≤ A := le_max_right _ _
        have : (2 : ℝ) ^ (m + 1) * (Q * (A ^ m / δ₀) * (K * W (m + 1))) =
            (2 ^ (m + 1) * K * Q / δ₀) * A ^ m * W (m + 1) := by
          ring
        rw [this, show δ₀ * (A ^ (m + 1) / δ₀ * W (m + 1)) =
            A * A ^ m * W (m + 1) by field_simp; ring]
        apply mul_le_mul_of_nonneg_right _ (hWnn _)
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hA0 _)
        calc (2 : ℝ) ^ (m + 1) * K * Q / δ₀ ≤ 2 ^ n * K * Q / δ₀ := by
              apply div_le_div_of_nonneg_right _ hδ.le
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hK) hQ
          _ ≤ A := hAge
      have hqpos : 0 < |q x| := hδ.trans_le hqx
      have h3 : |q x| * |iteratedDerivWithin (m + 1) r (Icc a b) x| ≤
          |q x| * (A ^ (m + 1) / δ₀ * W (m + 1)) := by
        refine (hmain.trans hstep).trans ?_
        exact mul_le_mul_of_nonneg_right hqx
            (mul_nonneg (div_nonneg (pow_nonneg hA0 _) hδ.le) (hWnn _))
      exact le_of_mul_le_mul_left h3 hqpos
  intro m hm x hx
  refine (key n le_rfl m hm x hx).trans ?_
  apply mul_le_mul_of_nonneg_right _ (hWnn m)
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hA1 hm) hδ.le

/-- Rows of the amplitude generator `ampGen (a, b)` on a window from rows of its coefficients. -/
theorem timeReg_layer_ampRows_ring_s_pot_12_aux_bbarRowsP (n : ℕ) (Kw Xb ξlo : ℝ) (hKw : 1 ≤ Kw)
    (hXb : 0 ≤ Xb) (hξlo : 0 < ξlo)
    (hκ : 0 < κc) :
    ∃ CE Cκ : ℝ, 0 ≤ CE ∧ 0 ≤ Cκ ∧
    CE = 2 ^ n * Kw * (2 ^ n * Kw * Xb + 2 ^ n * Kw * Xb) *
      ((max 1 (2 ^ n * Kw * (2 ^ n * Kw * Xb * Xb + 2 ^ n * Kw * Xb * Xb) / ξlo ^ 2)) ^ n /
        ξlo ^ 2) ∧
    Cκ = 2 ^ n * Kw * κc⁻¹ * Xb ∧
    ∀ (T : Tower.TowerData g κc Pr) (m : ℕ), 1 ≤ m →
    ∀ (t' : ℝ) (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')),
      T.IsKinOnRing m t' R → (T.nbg m t').Aflat = T.pl.Aflat4 m → 1 ≤ T.pl.Aflat4 m →
    ∀ {t₁ b' : ℝ}, T.pl.tIn m ≤ t₁ → t₁ < b' → b' ≤ t' →
    ∀ {W : ℕ → ℝ}, Kit.Weight.SubMult Kw W → 1 ≤ W 0 →
    ContDiffOn ℝ ∞ (T.pl.xiN m) (Icc t₁ b') →
    (∀ c : Fin 2, Kit.Weight.Bdd Xb W n (fun s ↦ T.pl.xiN m s c) (Icc t₁ b')) →
    (∀ s ∈ Icc t₁ b', ξlo ≤ ‖T.pl.xiN m s‖) →
    ∀ (Ab : ℝ), ContDiffOn ℝ ∞ (T.pl.aGen m) (Icc t₁ b') →
    Kit.Weight.Bdd Ab W n (T.pl.aGen m) (Icc t₁ b') →
    ∀ (Eb : ℝ), (∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun s ↦ ((T.nbg m t').G s - T.pl.Glt m s) c) (Icc t₁ b')) →
    (∀ c : Fin 2, Kit.Weight.Bdd Eb W n (fun s ↦ ((T.nbg m t').G s - T.pl.Glt m s) c) (Icc t₁ b')) →
    ∀ (Pb : ℝ), ContDiffOn ℝ ∞ (T.nbg m t').kappaC (Icc t₁ b') →
    Kit.Weight.Bdd Pb W n (T.nbg m t').kappaC (Icc t₁ b') →
    ContDiffOn ℝ ∞ (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ b') ∧
    ∀ a ≤ n, ∀ s ∈ Icc t₁ b',
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ b') s‖ ≤
        (Ab + CE * Eb + Cκ * Pb) * W a := by
  have hKw0 : 0 ≤ Kw := zero_le_one.trans hKw
  set Rq : ℝ := (max 1 (2 ^ n * Kw * (2 ^ n * Kw * Xb * Xb + 2 ^ n * Kw * Xb * Xb) / ξlo ^ 2)) ^
      n / ξlo ^ 2
  have hRq : ∀ (W : ℕ → ℝ), Kit.Weight.SubMult Kw W → 1 ≤ W 0 → ∀ (a b : ℝ), a < b → ∀ (q : ℝ → ℝ),
      ContDiffOn ℝ ∞ q (Icc a b) → (∀ x ∈ Icc a b, ξlo ^ 2 ≤ |q x|) →
      Kit.Weight.Bdd (2 ^ n * Kw * Xb * Xb + 2 ^ n * Kw * Xb * Xb) W n q (Icc a b) →
      Kit.Weight.Bdd Rq W n (fun x ↦ (q x)⁻¹) (Icc a b) :=
    fun W hW hW0 a b hab q hq hqδ hQb ↦
      timeReg_layer_ampRows_ring_s_pot_12_aux_invRowsPoly Kw _ (ξlo ^ 2) (by positivity) hKw0
        (by positivity) n W hW hW0 hab q hq hqδ hQb
  set CE : ℝ := 2 ^ n * Kw * (2 ^ n * Kw * Xb + 2 ^ n * Kw * Xb) * Rq with hCE
  set Cκ : ℝ := 2 ^ n * Kw * κc⁻¹ * Xb with hCκ
  refine ⟨CE, Cκ, by positivity, by positivity, by rw [hCE], rfl, ?_⟩
  intro T m _ t' R hKin hAf hA1 t₁ b' ht₁ ht₁' hb' W hW hW0 hξs hX hlo Ab has hA Eb hEs hE Pb hκs hP
  have hle : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hsub : Icc t₁ b' ⊆ Icc (T.pl.tIn m) t' := Icc_subset_Icc ht₁ hb'
  have hA0 : 0 < T.pl.Aflat4 m := lt_of_lt_of_le zero_lt_one hA1
  set ξv : ℝ → R2 := T.pl.xiN m
  set Ev : ℝ → R2 := fun s ↦ (T.nbg m t').G s - T.pl.Glt m s with hEv
  have hξc : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ ξv s c) (Icc t₁ b') :=
    fun c ↦ (EuclideanSpace.proj (𝕜 := ℝ) c).contDiff.comp_contDiffOn hξs
  have hEc : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ Ev s c) (Icc t₁ b') := fun c ↦ hEs c
  have hf : Kit.Weight.Bdd (2 ^ n * Kw * Xb * Eb + |(-1 : ℝ)| * (2 ^ n * Kw * Xb * Eb)) W n
      (fun s ↦ ξv s 0 * Ev s 1 + (-1) * (ξv s 1 * Ev s 0)) (Icc t₁ b') :=
    Kit.Weight.Bdd.add ht₁' (((hξc 0).mul (hEc 1)).of_le hle)
      ((contDiffOn_const.mul ((hξc 1).mul (hEc 0))).of_le hle)
      (Kit.Weight.Bdd.mul ht₁' hW ((hξc 0).of_le hle) ((hEc 1).of_le hle) (hX 0) (hE 1))
      (Kit.Weight.Bdd.const_mul ht₁' (-1) (((hξc 1).mul (hEc 0)).of_le hle)
        (Kit.Weight.Bdd.mul ht₁' hW ((hξc 1).of_le hle) ((hEc 0).of_le hle) (hX 1) (hE 0)))
  have hfs : ContDiffOn ℝ ∞ (fun s ↦ ξv s 0 * Ev s 1 + (-1) * (ξv s 1 * Ev s 0)) (Icc t₁ b') :=
    ((hξc 0).mul (hEc 1)).add (contDiffOn_const.mul ((hξc 1).mul (hEc 0)))
  have hq : Kit.Weight.Bdd (2 ^ n * Kw * Xb * Xb + 2 ^ n * Kw * Xb * Xb) W n
      (fun s ↦ ξv s 0 * ξv s 0 + ξv s 1 * ξv s 1) (Icc t₁ b') :=
    Kit.Weight.Bdd.add ht₁' (((hξc 0).mul (hξc 0)).of_le hle) (((hξc 1).mul (hξc 1)).of_le hle)
      (Kit.Weight.Bdd.mul ht₁' hW ((hξc 0).of_le hle) ((hξc 0).of_le hle) (hX 0) (hX 0))
      (Kit.Weight.Bdd.mul ht₁' hW ((hξc 1).of_le hle) ((hξc 1).of_le hle) (hX 1) (hX 1))
  have hqs : ContDiffOn ℝ ∞ (fun s ↦ ξv s 0 * ξv s 0 + ξv s 1 * ξv s 1) (Icc t₁ b') :=
    ((hξc 0).mul (hξc 0)).add ((hξc 1).mul (hξc 1))
  have hq_eq : ∀ s, ξv s 0 * ξv s 0 + ξv s 1 * ξv s 1 = ‖ξv s‖ ^ 2 :=
    fun s ↦ (timeReg_layer_ampRows_ring_s_pot_12_aux_norm_sq (ξv s)).symm
  have hqlo : ∀ s ∈ Icc t₁ b', ξlo ^ 2 ≤ |ξv s 0 * ξv s 0 + ξv s 1 * ξv s 1| := by
    intro s hs
    rw [hq_eq, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hξlo.le (hlo s hs) 2
  have hqpos : ∀ s ∈ Icc t₁ b', 0 < ξv s 0 * ξv s 0 + ξv s 1 * ξv s 1 := fun s hs ↦ by
    rw [hq_eq]; exact pow_pos (lt_of_lt_of_le hξlo (hlo s hs)) 2
  have hqinv : Kit.Weight.Bdd Rq W n (fun s ↦ (ξv s 0 * ξv s 0 + ξv s 1 * ξv s 1)⁻¹) (Icc t₁ b') :=
    hRq W hW hW0 t₁ b' ht₁' _ hqs hqlo hq
  have hqinvs : ContDiffOn ℝ ∞ (fun s ↦ (ξv s 0 * ξv s 0 + ξv s 1 * ξv s 1)⁻¹) (Icc t₁ b') :=
    hqs.inv fun s hs ↦ (hqpos s hs).ne'
  set aE : ℝ → ℝ := fun s ↦ (-(T.pl.Aflat4 m)⁻¹) *
      ((ξv s 0 * Ev s 1 + (-1) * (ξv s 1 * Ev s 0)) *
        (ξv s 0 * ξv s 0 + ξv s 1 * ξv s 1)⁻¹) with haEdef
  have haEs : ContDiffOn ℝ ∞ aE (Icc t₁ b') := contDiffOn_const.mul (hfs.mul hqinvs)
  have haE : Kit.Weight.Bdd (CE * Eb) W n aE (Icc t₁ b') := by
    have h1 := Kit.Weight.Bdd.mul ht₁' hW (hfs.of_le hle) (hqinvs.of_le hle) hf hqinv
    have h2 := Kit.Weight.Bdd.const_mul ht₁' (-(T.pl.Aflat4 m)⁻¹) ((hfs.mul hqinvs).of_le hle) h1
    refine Kit.Weight.Bdd.mono h2 le_rfl ?_ hW
    have hEb0 : 0 ≤ Eb := by
      have h := hE 0 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁'.le)
      nlinarith [abs_nonneg (iteratedDerivWithin 0 (fun s ↦ Ev s 0) (Icc t₁ b') t₁)]
    have hAinv : |(-(T.pl.Aflat4 m)⁻¹)| ≤ 1 := by
      rw [abs_neg, abs_of_pos (inv_pos.2 hA0)]; exact inv_le_one_of_one_le₀ hA1
    have hcore : 0 ≤ 2 ^ n * Kw * (2 ^ n * Kw * Xb * Eb + |(-1 : ℝ)| * (2 ^ n * Kw * Xb * Eb)) *
        Rq := by positivity
    calc |(-(T.pl.Aflat4 m)⁻¹)| * (2 ^ n * Kw *
        (2 ^ n * Kw * Xb * Eb + |(-1 : ℝ)| * (2 ^ n * Kw * Xb * Eb)) * Rq)
        ≤ 1 * (2 ^ n * Kw * (2 ^ n * Kw * Xb * Eb + |(-1 : ℝ)| * (2 ^ n * Kw * Xb * Eb)) * Rq) :=
          mul_le_mul_of_nonneg_right hAinv hcore
      _ = CE * Eb := by rw [hCE, abs_neg, abs_one]; ring
  set bF : ℝ → ℝ := fun s ↦ (κc⁻¹ * (T.nbg m t').kappaC s) * ξv s 0 with hbFdef
  have hbFs : ContDiffOn ℝ ∞ bF (Icc t₁ b') := (contDiffOn_const.mul hκs).mul (hξc 0)
  have hbF : Kit.Weight.Bdd (Cκ * Pb) W n bF (Icc t₁ b') := by
    have h1 := Kit.Weight.Bdd.const_mul ht₁' κc⁻¹ (hκs.of_le hle) hP
    have h2 := Kit.Weight.Bdd.mul ht₁' hW ((contDiffOn_const.mul hκs).of_le hle)
        ((hξc 0).of_le hle) h1 (hX 0)
    refine Kit.Weight.Bdd.mono h2 le_rfl (le_of_eq ?_) hW
    rw [hCκ, abs_of_pos (inv_pos.2 hκ)]; ring
  have hident : ∀ s ∈ Icc t₁ b', R.a s = T.pl.aGen m s + aE s ∧ R.b s = bF s := by
    intro s hs
    have hsE := hsub hs
    obtain ⟨ha0, hb0⟩ := hKin.exact s hsE
    have hxi : Layer.xiN R.Xt s = ξv s := by
      change R.xiN s = T.pl.xiN m s; exact (hKin.xiN_eq s hsE).symm
    refine ⟨?_, ?_⟩
    · rw [ha0]
      unfold Layer.NodeRecipeKin.a0 Layer.aCoef Tower.TowerData.aGen
      rw [hxi]
      have hG : Layer.Background.G (T.nbg m t').toBackground s = T.pl.Glt m s + Ev s := by grind
      have hinner : inner ℝ (perp (ξv s)) (Layer.Background.G (T.nbg m t').toBackground s) =
          inner ℝ (perp (ξv s)) (T.pl.Glt m s) + (ξv s 0 * Ev s 1 + (-1) * (ξv s 1 * Ev s 0)) := by
        rw [hG, inner_add_right, timeReg_layer_ampRows_ring_s_pot_12_aux_perp_inner (ξv s) (Ev s)]
        ring
      have hAf' : (T.nbg m t').toBackground.Aflat = T.pl.Aflat4 m := hAf
      rw [hinner, hAf', haEdef, ← hq_eq s]
      simp only []
      field_simp
      ring
    · have hb : R.b s = κc⁻¹ * ((T.nbg m t').kappaC s * R.b0 s) := by grind
      rw [hb]
      unfold Layer.NodeRecipeKin.b0 Layer.bCoef
      rw [hxi]
      simp only [hbFdef]; ring
  set P : R2 →L[ℝ] R2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0 : R2)
  set Q : R2 →L[ℝ] R2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1 : R2)
  have hEqOn : EqOn (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (fun s ↦
      (T.pl.aGen m s + aE s) • P + bF s • Q) (Icc t₁ b') := by
    intro s hs
    change Layer.ampGen (R.a s) (R.b s) = (T.pl.aGen m s + aE s) • P + bF s • Q
    rw [timeReg_layer_aux_ampGen_affine, (hident s hs).1, (hident s hs).2]
  have haS : ContDiffOn ℝ ∞ (fun s ↦ T.pl.aGen m s + aE s) (Icc t₁ b') := has.add haEs
  have haB : Kit.Weight.Bdd (Ab + CE * Eb) W n (fun s ↦ T.pl.aGen m s + aE s) (Icc t₁ b') :=
    Kit.Weight.Bdd.add ht₁' (has.of_le hle) (haEs.of_le hle) hA haE
  obtain ⟨hsm, hrows⟩ := timeReg_layer_ampRows_ring_s_pot_12_aux_affW (fun s ↦ T.pl.aGen m s + aE s)
      bF P Q ht₁' n W
    (Ab + CE * Eb) (Cκ * Pb) haS hbFs haB hbF
  refine ⟨hsm.congr hEqOn, fun a ha s hs ↦ ?_⟩
  rw [iteratedDerivWithin_congr hEqOn hs]
  refine (hrows a ha s hs).trans ?_
  have hP1 : ‖P‖ ≤ 1 := timeReg_layer_ampRows_ring_s_pot_12_aux_projSmul_norm 1 0
  have hQ1 : ‖Q‖ ≤ 1 := timeReg_layer_ampRows_ring_s_pot_12_aux_projSmul_norm 0 1
  have hAb0 : 0 ≤ Ab + CE * Eb := by
    have h := haB 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁'.le)
    nlinarith [abs_nonneg (iteratedDerivWithin 0 (fun s ↦ T.pl.aGen m s + aE s) (Icc t₁ b') t₁)]
  have hCb0 : 0 ≤ Cκ * Pb := by
    have h := hbF 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁'.le)
    nlinarith [abs_nonneg (iteratedDerivWithin 0 bF (Icc t₁ b') t₁)]
  have hWa : 0 ≤ W a := (hW.pos a).le
  calc ((Ab + CE * Eb) * ‖P‖ + Cκ * Pb * ‖Q‖) * W a ≤ ((Ab + CE * Eb) * 1 + Cκ * Pb * 1) * W a := by
        apply mul_le_mul_of_nonneg_right _ hWa
        exact add_le_add (mul_le_mul_of_nonneg_left hP1 hAb0) (mul_le_mul_of_nonneg_left hQ1 hCb0)
    _ = (Ab + CE * Eb + Cκ * Pb) * W a := by ring

/-- Inputs of the amplitude rows: the wave vector stays of length at least `2^(-1/2)` and the node
buoyancy `κ_C` is smooth with weighted rows. -/
theorem timeReg_layer_ampRows_ring_s_pot_12_aux_bbarInputsW3 (Cr : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (n m : ℕ) (t' : ℝ)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (hKin : T.IsKinOnRing m t' R)
    (K₅ : Layer.S4Const)
    (hH : Layer.RecipeHyp (T.pl.P m) R K₅ (T.pl.N (m - 1)) (Cr (T.pl.P m).β))
    (L : ℝ) (hBg : Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₅ n L)
    {t₁ b' : ℝ} (ht₁ : T.pl.tIn m ≤ t₁) (ht₁' : t₁ < b') (hb' : b' ≤ t')
    (W : ℕ → ℝ) (Cθ : ℝ) (hLW : ∀ a ≤ n, L ^ a ≤ Cθ * W a) :
    ContDiffOn ℝ ∞ (T.pl.xiN m) (Icc t₁ b') ∧
    (∀ c : Fin 2, Kit.Weight.Bdd (Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * Cθ) W n
      (fun s ↦ T.pl.xiN m s c) (Icc t₁ b')) ∧
    (∀ s ∈ Icc t₁ b', (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.pl.xiN m s‖) ∧
    ContDiffOn ℝ ∞ (T.nbg m t').kappaC (Icc t₁ b') ∧
    Kit.Weight.Bdd (K₅.P * Cθ) W n (T.nbg m t').kappaC (Icc t₁ b') := by
  have hξF := Layer.timeRows_kin_ring_s_unq_4_aux_xi (T.pl.P m) R K₅ (T.pl.N (m - 1))
      (Cr (T.pl.P m).β) hH n L hBg
  have hera : T.pl.tIn m < t' := lt_of_le_of_lt ht₁ (lt_of_lt_of_le ht₁' hb')
  have hsub : Icc t₁ b' ⊆ Icc (T.pl.tIn m) t' := Icc_subset_Icc ht₁ hb'
  have hξE : ContDiffOn ℝ ∞ (fun s ↦ R.xiN s) (Icc (T.pl.tIn m) t') := hξF.1
  have hEq : EqOn (T.pl.xiN m) (fun s ↦ R.xiN s) (Icc (T.pl.tIn m) t') :=
    fun s hs ↦ hKin.xiN_eq s hs
  have hξT : ContDiffOn ℝ ∞ (T.pl.xiN m) (Icc t₁ b') := (hξE.congr hEq).mono hsub
  have hL0 : 0 ≤ L := le_trans (zero_le_one.trans K₅.P_one) hBg.planar.P_le
  have hg1 : 1 ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := K₅.P_one.trans hH.gauge.P
  have hg0 : 0 ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := zero_le_one.trans hg1
  have hrowG : ∀ a ≤ n, Layer.rowG 18 a ≤ Layer.rowG 18 n := by
    intro a ha
    unfold Layer.rowG
    exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
  have hrowG0 : 0 ≤ Layer.rowG 18 n := by unfold Layer.rowG; positivity
  refine ⟨hξT, ?_, ?_, hBg.smoothKappaC.mono hsub, ?_⟩
  · intro c a ha s hs
    have hsE := hsub hs
    have hrowE := hξF.2 a (by omega) s hsE
    have heq1 : iteratedDerivWithin a (fun s ↦ T.pl.xiN m s c) (Icc t₁ b') s =
        (iteratedDerivWithin a (T.pl.xiN m) (Icc t₁ b') s) c := by
      have hU : UniqueDiffOn ℝ (Icc t₁ b') := uniqueDiffOn_Icc ht₁'
      have hfm : ContDiffWithinAt ℝ (a : ℕ) (T.pl.xiN m) (Icc t₁ b') s :=
        (hξT s hs).of_le (by exact_mod_cast le_top)
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
        show (fun s ↦ T.pl.xiN m s c) = (EuclideanSpace.proj (𝕜 := ℝ) c) ∘ (T.pl.xiN m) from rfl,
        ContinuousLinearMap.iteratedFDerivWithin_comp_left _ hfm hU hs le_rfl]
      rfl
    have heq2 : iteratedDerivWithin a (T.pl.xiN m) (Icc t₁ b') s =
        iteratedDerivWithin a (fun s ↦ R.xiN s) (Icc (T.pl.tIn m) t') s := by
      rw [iteratedDerivWithin_congr (hEq.mono hsub) hs]
      unfold iteratedDerivWithin
      rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc ht₁') (uniqueDiffOn_Icc hera)
          (hξE.of_le (by exact_mod_cast le_top)) hs]
    rw [heq1]
    refine (by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (iteratedDerivWithin a (T.pl.xiN m) (Icc t₁ b') s) c :
      |(iteratedDerivWithin a (T.pl.xiN m) (Icc t₁ b') s) c| ≤
          ‖iteratedDerivWithin a (T.pl.xiN m) (Icc t₁ b') s‖).trans ?_
    rw [heq2]
    refine hrowE.trans ?_
    change Layer.rowG 18 a * (T.pl.P m).gauge (Cr (T.pl.P m).β) * L ^ a ≤ _
    calc Layer.rowG 18 a * (T.pl.P m).gauge (Cr (T.pl.P m).β) * L ^ a
        ≤ Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * (Cθ * W a) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hrowG a ha) hg0) (hLW a ha) (pow_nonneg hL0 a)
            (mul_nonneg hrowG0 hg0)
      _ = Layer.rowG 18 n * (T.pl.P m).gauge (Cr (T.pl.P m).β) * Cθ * W a := by ring
  · intro s hs
    have h := (hH.stretch s (hsub hs)).1
    rwa [← hKin.xiN_eq s (hsub hs)] at h
  · intro a ha s hs
    have hsE := hsub hs
    have heq : iteratedDerivWithin a (T.nbg m t').kappaC (Icc t₁ b') s =
        iteratedDerivWithin a (T.nbg m t').kappaC (Icc (T.pl.tIn m) t') s := by
      unfold iteratedDerivWithin
      rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc ht₁') (uniqueDiffOn_Icc hera)
        (hBg.smoothKappaC.of_le (by exact_mod_cast le_top)) hs]
    rw [heq]
    refine (hBg.dtKappaC a ha s hsE).trans ?_
    have hP0 : 0 ≤ K₅.P := zero_le_one.trans K₅.P_one
    calc K₅.P * L ^ a ≤ K₅.P * (Cθ * W a) := mul_le_mul_of_nonneg_left (hLW a ha) hP0
      _ = K₅.P * Cθ * W a := by ring

/-- The amplitude rate `aGen m` is smooth on the era of layer `m`. -/
theorem timeReg_layer_ampRows_ring_s_pot_12_aux_aGenSmoothEra (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (m : ℕ) (hm : 1 ≤ m) (k₁ : ℕ) (hk₁ : m ≤ k₁) (t' : ℝ) (ht' : t' ∈ T.pl.I k₁) :
    ContDiffOn ℝ ∞ (T.pl.aGen m) (Icc (T.pl.tIn m) t') := by
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  obtain ⟨hera, hfloor, hξs, -, -, -⟩ :=
    fanBridge_kin_facts NStar Cr Cg K hK χ₀ hχ η T hT hΘ.core m k₁ hm hk₁ t' ht'
  have hsf := staircase_facts_ring NStar Cr Cg T hT
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have ht'le : t' ≤ T.pl.t (k₁ + 1) := ht'.2
  have hT' : t' < T.pl.Tstar := lt_of_le_of_lt ht'le (hsf.t_lt (k₁ + 1))
  have hsiteG : ∀ l' ∈ Finset.range m,
      ContDiffOn ℝ ∞ (SolutionConstruction.Reg.siteG T.pl l') (Icc (T.pl.tIn m) t') := by
    intro l' hl'
    have hl'm : l' < m := Finset.mem_range.1 hl'
    have htl : T.pl.tIn l' ≤ T.pl.tIn m := by
      change T.pl.t (l' - 1) ≤ T.pl.t (m - 1); exact hmono (by omega)
    have hsubT : Icc (T.pl.tIn m) t' ⊆ Iic (T.pl.t (k₁ + 1)) := fun s hs ↦ hs.2.trans ht'le
    rcases Nat.eq_zero_or_pos l' with h0 | hl'1
    · subst h0
      have htIn0 : 0 ≤ T.pl.tIn m := by
        change 0 ≤ T.pl.t (m - 1); rw [← hsf.t_zero]; exact hmono (Nat.zero_le _)
      obtain ⟨hθ0, -, -⟩ := fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT t'
          (lt_of_le_of_lt htIn0 hera) hT'
      have hθJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL 0 z.1 z.2)
          (Icc (T.pl.tIn m) t' ×ˢ (univ : Set R2)) :=
        hθ0.mono (Set.prod_mono (Icc_subset_Icc htIn0 le_rfl) le_rfl)
      have h0 := timeReg_layer_ampRows_ring_s_pot_12_aux_pdSlice hera isOpen_univ
          (mem_univ (0 : R2))
          (fun s x ↦ T.pl.θL 0 s x) hθJ 0
      have h1 := timeReg_layer_ampRows_ring_s_pot_12_aux_pdSlice hera isOpen_univ
          (mem_univ (0 : R2))
          (fun s x ↦ T.pl.θL 0 s x) hθJ 1
      exact ((h0.smul (contDiffOn_const (c := (e 0 : R2)))).add
          (h1.smul (contDiffOn_const (c := (e 1 : R2))))).congr (fun s _ ↦ rfl)
    · obtain ⟨hθcut, -, -⟩ :=
        fanBridge_layer_cut NStar Cr Cg thr4 Kc hKc hNring hΘ.cg K hK χ₀ hχ η hΘ.cutR
        T hT hΘ l' hl'1 (k₁ + 1) (by omega) (by omega)
      have hθJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL l' z.1 z.2)
          (Icc (T.pl.tIn m) t' ×ˢ (univ : Set R2)) := by
        refine (hθcut.mono (Set.prod_mono hsubT le_rfl)).congr (fun z hz ↦ ?_)
        have h1 : T.pl.tIn l' ≤ z.1 := htl.trans (Set.mem_prod.1 hz).1.1
        simp [h1]
      have h0 := timeReg_layer_ampRows_ring_s_pot_12_aux_pdSlice hera isOpen_univ
          (mem_univ (0 : R2))
          (fun s x ↦ T.pl.θL l' s x) hθJ 0
      have h1 := timeReg_layer_ampRows_ring_s_pot_12_aux_pdSlice hera isOpen_univ
          (mem_univ (0 : R2))
          (fun s x ↦ T.pl.θL l' s x) hθJ 1
      exact ((h0.smul (contDiffOn_const (c := (e 0 : R2)))).add
          (h1.smul (contDiffOn_const (c := (e 1 : R2))))).congr (fun s _ ↦ rfl)
  have hc0 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hne : ∀ s ∈ Icc (T.pl.tIn m) t', T.pl.xiN m s ≠ 0 :=
    fun s hs ↦ norm_pos_iff.1 (hc0.trans_le (hfloor s hs))
  have hnorm : ContDiffOn ℝ ∞ (fun s ↦ ‖T.pl.xiN m s‖) (Icc (T.pl.tIn m) t') :=
    hξs.norm ℝ (fun s hs ↦ hne s hs)
  have hnne : ∀ s ∈ Icc (T.pl.tIn m) t', ‖T.pl.xiN m s‖ ≠ 0 :=
    fun s hs ↦ norm_ne_zero_iff.2 (hne s hs)
  have hperp : ContDiffOn ℝ ∞ (fun s ↦ perp (T.pl.xiN m s)) (Icc (T.pl.tIn m) t') := by
    have hlin : ContDiff ℝ ∞ (perp : R2 → R2) := by
      unfold perp
      exact ((((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff (n := ∞)).neg.smul
          contDiff_const)).add
        ((((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff (n := ∞))).smul contDiff_const)
    exact hlin.comp_contDiffOn hξs
  have hf : ∀ l' ∈ Finset.range m, ContDiffOn ℝ ∞
      (fun u ↦ inner ℝ (perp (T.pl.xiN m u))
        (SolutionConstruction.Reg.siteG T.pl l' u) / ‖T.pl.xiN m u‖)
        (Icc (T.pl.tIn m) t') :=
    fun l' hl' ↦ (hperp.inner ℝ (hsiteG l' hl')).div hnorm hnne
  have hsum : ContDiffOn ℝ ∞ (fun u ↦ ∑ l' ∈ Finset.range m,
      inner ℝ (perp (T.pl.xiN m u)) (SolutionConstruction.Reg.siteG T.pl l' u) /
        ‖T.pl.xiN m u‖) (Icc
        (T.pl.tIn m) t') :=
    ContDiffOn.sum fun l' hl' ↦ hf l' hl'
  have hinv : ContDiffOn ℝ ∞ (fun u ↦ 1 / ‖T.pl.xiN m u‖) (Icc (T.pl.tIn m) t') :=
    contDiffOn_const.div hnorm hnne
  have hall : ContDiffOn ℝ ∞ (fun u ↦ -(1 / T.pl.Aflat4 m) * ((1 / ‖T.pl.xiN m u‖) *
      ∑ l' ∈ Finset.range m, inner ℝ (perp (T.pl.xiN m u))
        (SolutionConstruction.Reg.siteG T.pl l' u) /
        ‖T.pl.xiN m u‖)) (Icc (T.pl.tIn m) t') :=
    contDiffOn_const.mul (hinv.mul hsum)
  refine hall.congr (fun u hu ↦ ?_)
  have huT : u < T.pl.Tstar := lt_of_le_of_lt hu.2 hT'
  have hui : ∀ i, i < m → T.pl.t i ≤ u :=
    fun i hi ↦ (show T.pl.t i ≤ T.pl.t (m - 1) from hmono (by omega)).trans hu.1
  have hsplit := genRows_of_fan_ring_s_unq_4_aux_split NStar Cr Cg K hK χ₀ hχ η T hT m u hui huT
  exact SolutionConstruction.genRows_of_fan_aux_aGen_eq T.pl m u hsplit

/-- The swirl of the node background of layer `m` is jointly smooth in time and space. -/
theorem timeReg_layer_ampRows_ring_s_pot_12_aux_bg_thJoint (NStar Cr Cg : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNcutR : ∀ β : ℝ, 0 < β →
      Classical.choose (Layer.layer_cut_jointSmooth_ring g K hK Pr β (Cr β) χ₀ hχ) ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hB : T.BaseOKRing Cg b)
    (m : ℕ) (k₁ : ℕ) (hk₁ : m ≤ k₁) (t' : ℝ)
    (ha0 : 0 ≤ T.pl.tIn m) (hab : T.pl.tIn m < t') (hb : t' < T.pl.t (k₁ + 2))
    (hT2 : T.pl.t (k₁ + 2) < T.pl.Tstar)
    (hInle : ∀ l, l < m → T.pl.tIn l ≤ T.pl.tIn m)
    (hnodeSm : ContDiffOn ℝ ∞ (T.node m) (Icc (T.pl.tIn m) t'))
    (hrelSm : ContDiffOn ℝ ∞ (T.nodeRel m) (Icc (T.pl.tIn m) t')) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (T.nbg m t').Th z.1 z.2) (Icc (T.pl.tIn m) t' ×ˢ univ) := by
  set a := T.pl.tIn m
  set T₂ := T.pl.t (k₁ + 2)
  have hT2pos : 0 < T₂ := lt_of_le_of_lt ha0 (hab.trans hb)
  have hα : ContDiffOn ℝ ∞ (T.nodeRel m) (Icc a t') := hrelSm
  have hcut : ∀ l, 1 ≤ l → l < m →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn l ≤ z.1 then T.pl.θL l z.1 z.2 else 0)
        (Icc 0 T₂ ×ˢ univ) := by
    intro l hl hlm
    obtain ⟨hθ, -, -⟩ := fanBridge_layer_cut NStar Cr Cg thr4 Kc hKc hNring hCg K hK χ₀ hχ η hNcutR
      T hT hΘ l hl (k₁ + 2) (by omega) (by omega)
    exact hθ.mono (prod_mono (fun s hs ↦ hs.2) le_rfl)
  obtain ⟨h0θsm, -, -⟩ := fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT T₂ hT2pos hT2
  have hsh : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, T.nodeRel m z.1 + z.2) : ℝ × R2))
      (Icc a t' ×ˢ univ) :=
    contDiffOn_fst.prodMk ((hα.comp contDiffOn_fst (fun z hz ↦ hz.1)).add contDiffOn_snd)
  have hmaps : MapsTo (fun z : ℝ × R2 ↦ ((z.1, T.nodeRel m z.1 + z.2) : ℝ × R2)) (Icc a t' ×ˢ univ)
      (Icc 0 T₂ ×ˢ univ) :=
    fun z hz ↦ ⟨⟨ha0.trans hz.1.1, hz.1.2.trans hb.le⟩, mem_univ _⟩
  have h0θsm' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL 0 z.1 (T.nodeRel m z.1 + z.2))
      (Icc a t' ×ˢ univ) := h0θsm.comp hsh hmaps
  have hΓeq : T.GamBar = b.GamBar := hB.GamBar_eq
  have hΓsm' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.GamBar (T.node m z.1 + z.2))
      (Icc a t' ×ˢ univ) := by
    have hsh2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.node m z.1 + z.2) (Icc a t' ×ˢ univ) :=
      (hnodeSm.comp contDiffOn_fst (fun z hz ↦ hz.1)).add contDiffOn_snd
    rw [hΓeq]
    exact (timeReg_layer_ampRows_ring_s_pot_12_aux_bg_gamBar_smooth b).comp_contDiffOn hsh2
  have holdTh : ∀ l, 1 ≤ l → l < m →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL l z.1 (T.nodeRel m z.1 + z.2))
        (Icc a t' ×ˢ univ) := by
    intro l hl hlm
    refine ((hcut l hl hlm).comp hsh hmaps).congr ?_
    rintro ⟨s, x⟩ ⟨hs, -⟩
    change T.pl.θL l s (T.nodeRel m s + x) =
        if T.pl.tIn l ≤ s then T.pl.θL l s (T.nodeRel m s + x) else 0
    rw [ite_eq_left ((hInle l hlm).trans hs.1)]
  have hsum : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.GamBar (T.node m z.1 + z.2) +
      ∑ l ∈ Finset.range m, T.pl.θL l z.1 (T.nodeRel m z.1 + z.2)) (Icc a t' ×ˢ univ) := by
    refine hΓsm'.add (ContDiffOn.sum fun l hl ↦ ?_)
    rcases Nat.eq_zero_or_pos l with rfl | hl1
    · exact h0θsm'
    · exact holdTh l hl1 (Finset.mem_range.1 hl)
  refine hsum.congr ?_
  rintro ⟨s, x⟩ ⟨hs, -⟩
  exact (timeReg_layer_ampRows_ring_s_pot_12_aux_bg_nbgEra T m t' s hs x).1

/-- Weighted rows of the gradient error `G - Glt` of the node background. -/
theorem timeReg_layer_ampRows_ring_s_pot_12_aux_ErowsK (n : ℕ) : ∃ CE : ℝ, 0 ≤ CE ∧
    ∀ (T : Tower.TowerData g κc Pr) (m : ℕ) (t' t₁ : ℝ), T.pl.tIn m ≤ t₁ → t₁ < t' →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (T.nbg m t').Th z.1 z.2) (Icc (T.pl.tIn m) t' ×ˢ univ) →
    ∀ (KK : ℕ), n + 2 ≤ KK → ∀ (P L : ℝ), 1 ≤ P → 0 ≤ L →
    (∀ i ≤ n, ∀ t ∈ Icc (T.pl.tIn m) t', ∀ k ≤ KK,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.nbg m t').Th s x)
        (Icc (T.pl.tIn m) t') t) ≤
        ENNReal.ofReal (P ^ (k + 1) * L ^ i)) →
    (∀ s ∈ Icc t₁ t', HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc s)) →
    ContDiffOn ℝ ∞ (T.nodeRel m) (Icc t₁ t') →
    ∀ (Lg : ℝ), 1 ≤ Lg → L ≤ Lg → ∀ (δ : ℝ), 0 < δ → (∀ s ∈ Icc t₁ t', ‖T.nodeRel m s‖ ≤ 1) →
    (∀ c' : Fin 2, Kit.Weight.Bdd δ (fun a ↦ Lg ^ a) n (fun s ↦ T.nodeRel m s c') (Icc t₁ t')) →
    ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ ((T.nbg m t').G s - T.pl.Glt m s) c) (Icc t₁ t') ∧
      Kit.Weight.Bdd (CE * (∑ q ∈ Finset.range (n + 1), P ^ (q + 3)) * (1 + 2 * δ) ^ n * δ)
        (fun a ↦ Lg ^ a) n (fun s ↦ ((T.nbg m t').G s - T.pl.Glt m s) c) (Icc t₁ t') := by
  obtain ⟨Cr, hCr0, hcore⟩ := timeReg_layer_ampRows_ring_s_asm_5_aux_ErowsCore n
  refine ⟨Cr * (n + 1), by positivity, ?_⟩
  intro T m t' t₁ htIn hab hTh KK hKK P L hP hL hrows hflat hys Lg hLg hLLg δ hδ hd1 hyδ c
  set F : ℝ → R2 → ℝ := fun s x ↦ (T.nbg m t').Th s x with hFdef
  have htIn' : T.pl.tIn m < t' := lt_of_le_of_lt htIn hab
  have hLg0 : 0 < Lg := lt_of_lt_of_le one_pos hLg
  have hFw : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc t₁ t' ×ˢ univ) :=
    hTh.mono (Set.prod_mono (Icc_subset_Icc_left htIn) subset_rfl)
  set S : ℝ := Lg * (t' - t₁) with hSdef
  have hS : 0 < S := mul_pos hLg0 (by linarith)
  set ψ : ℝ → ℝ := fun τ ↦ t₁ + τ / Lg with hψdef
  have hψmaps : MapsTo ψ (Icc 0 S) (Icc t₁ t') := by
    intro τ hτ
    refine ⟨by simp only [hψdef]; linarith [div_nonneg hτ.1 hLg0.le], ?_⟩
    simp only [hψdef]
    have : τ / Lg ≤ t' - t₁ := by rw [div_le_iff₀ hLg0, hSdef] at *; linarith [hτ.2]
    linarith
  have hψsm : ContDiff ℝ ∞ ψ := contDiff_const.add (contDiff_id.div_const _)
  have hφψ : ∀ s, ψ (Lg * (s - t₁)) = s := fun s ↦ by simp only [hψdef]; field_simp; ring
  have hψφ : ∀ τ, Lg * (ψ τ - t₁) = τ := fun τ ↦ by simp only [hψdef]; field_simp; ring
  have haff := SolutionConstruction.lever_excursion_rows_aux_affine Lg t₁ t' S hLg0 hab hSdef
  set Ft : ℝ → R2 → ℝ := fun τ x ↦ F (ψ τ) x with hFtdef
  set yt : ℝ → R2 := fun τ ↦ -T.nodeRel m (ψ τ) with hytdef
  have hFt : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ft z.1 z.2) (Icc 0 S ×ˢ univ) :=
    hFw.comp ((hψsm.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun z hz ↦
      ⟨hψmaps hz.1, mem_univ _⟩)
  have hyt : ContDiffOn ℝ ∞ yt (Icc 0 S) := (hys.comp hψsm.contDiffOn hψmaps).neg
  have hrowsW : ∀ p ≤ n, ∀ kk ≤ n + 1 + 1, ∀ t ∈ Icc t₁ t',
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * 2)) kk (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s x) (Icc t₁ t') t) ≤
        ENNReal.ofReal (P ^ (kk + 1) * L ^ p) := by
    intro p hp kk hkk t ht
    have hfun : (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc t₁ t') t) =
        fun x ↦ iteratedDerivWithin p (fun s ↦ (T.nbg m t').Th s x) (Icc (T.pl.tIn m) t') t := by
      funext x
      exact iteratedDerivWithin_Icc_subset hab htIn le_rfl
          (Layer.timeRows_mul_fun_aux_tslice htIn' _ hTh x) ht
    rw [hfun]
    refine le_trans (Analysis.cnormOn_mono_set (subset_univ _) kk _) ?_
    rw [Analysis.cnormOn_univ]
    exact hrows p hp t ⟨htIn.trans ht.1, ht.2⟩ kk (by omega)
  have hrowsT : ∀ p ≤ n, ∀ kk ≤ n + 1 + 1, ∀ τ ∈ Icc 0 S,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * 2)) kk (fun x ↦
        iteratedDerivWithin p (fun σ ↦ Ft σ x) (Icc 0 S) τ) ≤
        ENNReal.ofReal (P ^ (kk + 1) * 1 ^ p) := by
    intro p hp kk hkk τ hτ
    have ht : ψ τ ∈ Icc t₁ t' := hψmaps hτ
    have hpt : ∀ x, iteratedDerivWithin p (fun σ ↦ Ft σ x) (Icc 0 S) τ =
        (Lg ^ p)⁻¹ * iteratedDerivWithin p (fun s ↦ F s x) (Icc t₁ t') (ψ τ) := by
      intro x
      have hpx : ContDiffOn ℝ ∞ (fun σ ↦ Ft σ x) (Icc 0 S) :=
        Layer.timeRows_mul_fun_aux_tslice hS _ hFt x
      have h1 := haff p (fun σ ↦ Ft σ x) hpx (ψ τ) ht
      have hfun : (fun s ↦ Ft (Lg * (s - t₁)) x) = fun s ↦ F s x := by
        funext s; simp only [hFtdef, hφψ]
      rw [hfun, hψφ] at h1
      rw [h1, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hLg0.ne'), one_mul]
    have hfun : (fun x ↦ iteratedDerivWithin p (fun σ ↦ Ft σ x) (Icc 0 S) τ) =
        fun x ↦ (Lg ^ p)⁻¹ * iteratedDerivWithin p (fun s ↦ F s x) (Icc t₁ t') (ψ τ) := funext hpt
    rw [hfun]
    refine (BoussinesqBlowup.Evolution.cnormOn_const_mul_le ((Lg ^ p)⁻¹)
        (hrowsW p hp kk hkk (ψ τ) ht)).trans ?_
    rw [abs_of_pos (by positivity), one_pow, mul_one]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_le_iff₀ (by positivity)]
    have hLp : L ^ p ≤ Lg ^ p := pow_le_pow_left₀ hL hLLg p
    have hP0 : 0 ≤ P ^ (kk + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hLp hP0]
  have hcoordB : ∀ c' : Fin 2, ∀ l ≤ n, ∀ τ ∈ Icc 0 S,
      |iteratedDerivWithin l (fun σ ↦ yt σ c') (Icc 0 S) τ| ≤ δ := by
    intro c' l hl τ hτ
    have ht : ψ τ ∈ Icc t₁ t' := hψmaps hτ
    have hcs : ContDiffOn ℝ ∞ (fun s ↦ -T.nodeRel m s c') (Icc t₁ t') :=
      ((EuclideanSpace.proj (𝕜 := ℝ) c').contDiff.comp_contDiffOn hys).neg
    have hpx : ContDiffOn ℝ ∞ (fun σ ↦ yt σ c') (Icc 0 S) := hcs.comp hψsm.contDiffOn hψmaps
    have h1 := haff l (fun σ ↦ yt σ c') hpx (ψ τ) ht
    have hfun : (fun s ↦ yt (Lg * (s - t₁)) c') = fun s ↦ -1 * T.nodeRel m s c' := by cas
    rw [hfun, hψφ] at h1
    have hder : iteratedDerivWithin l (fun σ ↦ yt σ c') (Icc 0 S) τ =
        (Lg ^ l)⁻¹ * iteratedDerivWithin l (fun s ↦ -1 * T.nodeRel m s c') (Icc t₁ t') (ψ τ) := by
      rw [h1, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hLg0.ne'), one_mul]
    have hcs' : ContDiffOn ℝ (n : ℕ∞) (fun s ↦ T.nodeRel m s c') (Icc t₁ t') :=
      ((EuclideanSpace.proj (𝕜 := ℝ) c').contDiff.comp_contDiffOn hys).of_le
        (by exact_mod_cast le_top)
    have hB := Kit.Weight.Bdd.const_mul (f := fun s ↦ T.nodeRel m s c') hab (-1) hcs' (hyδ c')
    rw [abs_neg, abs_one, one_mul] at hB
    have h2 := hB l hl (ψ τ) ht
    rw [hder, abs_mul, abs_inv, abs_of_pos (pow_pos hLg0 l)]
    rw [inv_mul_le_iff₀ (pow_pos hLg0 l)]
    linarith
  have hytB : ∀ c' : Fin 2, Kit.Weight.Bdd δ (fun _ ↦ (1 : ℝ)) n (fun σ ↦ yt σ c') (Icc 0 S) := by
    intro c' l hl τ hτ; rw [mul_one]; exact hcoordB c' l hl τ hτ
  have hyt2 : ∀ τ ∈ Icc 0 S, ‖yt τ‖ ≤ 2 := by
    intro τ hτ
    have hmem : ψ τ ∈ Icc t₁ t' := hψmaps hτ
    have h := hd1 (ψ τ) hmem
    have hy : yt τ = -T.nodeRel m (ψ τ) := by rw [hytdef]
    rw [hy, norm_neg]; linarith
  have hytMy : ∀ l, 1 ≤ l → l ≤ n →
      ∀ τ ∈ Icc 0 S, ‖iteratedDerivWithin l yt (Icc 0 S) τ‖ ≤ 2 * δ := by
    intro l _ hln τ hτ
    have e0 := Layer.timeRows_quad_pres_aux_proj hS _ hyt l _ hτ 0
    have e1 := Layer.timeRows_quad_pres_aux_proj hS _ hyt l _ hτ 1
    have h0 := hcoordB 0 l hln τ hτ
    have h1 := hcoordB 1 l hln τ hτ
    rw [← e0] at h0; rw [← e1] at h1
    calc ‖iteratedDerivWithin l yt (Icc 0 S) τ‖ ≤ |iteratedDerivWithin l yt (Icc 0 S) τ 0| +
          |iteratedDerivWithin l yt (Icc 0 S) τ 1| :=
          norm_le_abs_add_abs _
      _ ≤ 2 * δ := by linarith
  have hW1 : Kit.Weight.SubMult 1 (fun _ : ℕ ↦ (1 : ℝ)) := ⟨fun _ ↦ one_pos, fun _ _ ↦ by norm_num⟩
  obtain ⟨hDt, hBt⟩ := hcore hS hW1 le_rfl (fun _ ↦ le_rfl) Ft hFt P 1 (by linarith) zero_le_one
      hrowsT yt hyt hyt2
    (2 * δ) (by positivity) hytMy δ hδ hytB c
  set Dt : ℝ → ℝ := fun σ ↦ ∂[c] (Ft σ) (yt σ) - ∂[c] (Ft σ) 0 with hDtdef
  have hDeq : ∀ s ∈ Icc t₁ t', ((T.nbg m t').G s - T.pl.Glt m s) c = -1 * Dt (Lg * (s - t₁)) := by
    intro s hs
    have hFs : ContDiff ℝ ∞ (F s) := by
      have := Layer.timeRows_mul_fun_aux_xsmooth hab F hFw 0 s hs
      simpa only [iteratedDerivWithin_zero] using this
    rw [timeReg_layer_ampRows_ring_s_asm_5_aux_Eident T m t' s (htIn.trans hs.1) hs.2
      ((hFs.differentiable (by simp)).differentiableAt) (hflat s hs)]
    simp only [hDtdef, hFtdef, hytdef, hφψ, hFdef]
    ring
  have hcomp : ContDiffOn ℝ ∞ (fun s ↦ Dt (Lg * (s - t₁))) (Icc t₁ t') :=
    hDt.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn
      (fun s hs ↦ ⟨mul_nonneg hLg0.le (by linarith [hs.1]),
        by rw [hSdef]; exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hLg0.le⟩)
  constructor
  · exact (contDiffOn_const.mul hcomp).congr hDeq
  · intro a ha s hs
    rw [iteratedDerivWithin_congr (f := fun s ↦ ((T.nbg m t').G s - T.pl.Glt m s) c) hDeq hs]
    rw [iteratedDerivWithin_const_mul hs (uniqueDiffOn_Icc hab) (-1)
        ((hcomp.of_le (by exact_mod_cast le_top)).contDiffWithinAt hs)]
    rw [haff a Dt hDt s hs, abs_mul, abs_mul, abs_neg, abs_one, one_mul,
        abs_of_pos (pow_pos hLg0 a)]
    have hτ : Lg * (s - t₁) ∈ Icc 0 S :=
      ⟨mul_nonneg hLg0.le (by linarith [hs.1]),
        by rw [hSdef]; exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hLg0.le⟩
    have hb := hBt a ha (Lg * (s - t₁)) hτ
    rw [mul_one] at hb
    have hsum : ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), P ^ (q + 3) * (1 : ℝ) ^ p =
        (n + 1) * ∑ q ∈ Finset.range (n + 1), P ^ (q + 3) := by norm_num
    rw [hsum] at hb
    have hLa : 0 < Lg ^ a := pow_pos hLg0 a
    calc Lg ^ a * |iteratedDerivWithin a Dt (Icc 0 S) (Lg * (s - t₁))|
        ≤ Lg ^ a *
          (Cr * 1 * ((↑n + 1) * ∑ q ∈ Finset.range (n + 1), P ^ (q + 3)) * (1 + 2 * δ) ^ n * δ) :=
          mul_le_mul_of_nonneg_left hb hLa.le
      _ = Cr * (↑n + 1) * (∑ q ∈ Finset.range (n + 1), P ^ (q + 3)) * (1 + 2 * δ) ^ n * δ *
          Lg ^ a := by ring

/-- The displacement scale `N^(-2+2β) P` decreases from layer 1. -/
theorem timeReg_layer_ampRows_ring_s_cyl_6_aux_scaleMono (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (l : ℕ) (hl : 1 ≤ l) :
    T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l ≤
      T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 := by
  rcases Nat.lt_or_ge l 2 with h1 | h2
  · have : l = 1 := by omega
    subst this; exact le_rfl
  have hroomL := Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hl
  have hroom1 := Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle 1 le_rfl
  obtain ⟨hNeL, -, -, hPL, -, -⟩ := hroomL
  obtain ⟨hNe1, -, -, -, -, -⟩ := hroom1
  have hNL1 : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNeL
  have hN11 : 1 ≤ T.pl.N 1 := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe1
  have hNL0 : 0 < T.pl.N l := by linarith
  have hN1eq : T.pl.N 1 = (T.pl.P 1).N := by simp [TowerData.N, show (1 : ℕ) ≠ 0 by omega]
  have hlog1 : 1 ≤ Real.log (T.pl.N 1) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe1
  have hg1 : 1 ≤ T.gaugeL Cg 1 := by
    unfold TowerData.gaugeL LayerParams.gauge; rw [← hN1eq]
    exact Real.one_le_rpow hlog1 (hCg _ (T.pl.P 1).β_pos).le
  have hpow := N_rpow_le_N_rpow_of_lt NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle (-2) (27 / 8)
      (by norm_num) (by norm_num) (by norm_num)
    1 l le_rfl (by omega)
  have hβ := (T.pl.P l).β_pos
  unfold TowerData.betaL TowerData.gaugeL
  calc T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)
      ≤ T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.pl.N l ^ ((T.pl.P l).β / 4) :=
        mul_le_mul_of_nonneg_left hPL (Real.rpow_nonneg hNL0.le _)
    _ = T.pl.N l ^ (-2 + 9 / 4 * (T.pl.P l).β) := by rw [← Real.rpow_add hNL0]; ring_nf
    _ ≤ T.pl.N l ^ (-2 + 27 / 8 * (T.pl.P l).β) :=
      Real.rpow_le_rpow_of_exponent_le hNL1 (by nlinarith)
    _ ≤ T.pl.N 1 ^ (-2 + 7 / 4 * (T.pl.P 1).β) := hpow
    _ ≤ T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) :=
      Real.rpow_le_rpow_of_exponent_le hN11 (by nlinarith [(T.pl.P 1).β_pos])
    _ = T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * 1 := (mul_one _).symm
    _ ≤ T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * (T.pl.P 1).gauge (Cg (T.pl.P 1).β) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith) _)
        unfold TowerData.gaugeL at hg1; exact hg1

/-- After `t_m` the node offset of layer `m` has weighted rows `Kn Snd`. -/
theorem timeReg_layer_ampRows_ring_s_pot_12_aux_nodeRelP (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (n : ℕ) (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hnodeRel : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T n m) * (Kn * RndGrow Cg T n m) ^ (j' - 1)))
    (m : ℕ) (hm : 1 ≤ m) (hcap : n + 1 ≤ Tower.m0β (T.pl.P m).β + 2) (k₁ : ℕ)
    (hk₁ : m ≤ k₁) (t' : ℝ)
    (ht' : t' ∈ T.pl.I k₁)
    (Lg : ℝ) (hLg1 : 1 ≤ Lg) (hLgR : Kn * Rnd Cg T n m ≤ Lg)
    (henv1 : 1 ≤ envU Cg T n m) :
    ContDiffOn ℝ ∞ (T.node m) (Icc (T.pl.tIn m) t') ∧
    ContDiffOn ℝ ∞ (T.nodeRel m) (Icc (T.pl.tIn m) t') ∧
    0 < Kn * Snd Cg T n m ∧
    (∀ t₁, T.pl.t m ≤ t₁ → t₁ < t' → ∀ c' : Fin 2,
       Kit.Weight.Bdd (Kn * Snd Cg T n m) (fun a ↦ Lg ^ a) n (fun s ↦ T.nodeRel m s c')
         (Icc t₁ t')) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmonoT := hSF.t_strictMono.monotone
  obtain ⟨hNe, _, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have htIn : T.pl.tIn m = T.pl.t (m - 1) := rfl
  have ht'T : t' < T.pl.Tstar := ht'.2.trans_lt (hSF.t_lt _)
  have htIn0 : 0 ≤ T.pl.tIn m := by rw [htIn, ← hSF.t_zero]; exact hmonoT (Nat.zero_le _)
  have hsubN : Icc (T.pl.tIn m) t' ⊆ Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar :=
    fun u hu ↦ ⟨hu.1, hu.2.trans_lt ht'T⟩
  have hsubX : Icc (T.pl.tIn m) t' ⊆ Ico 0 T.pl.Tstar :=
    fun u hu ↦ ⟨htIn0.trans hu.1, hu.2.trans_lt ht'T⟩
  have hnode : ContDiffOn ℝ ∞ (T.node m) (Icc (T.pl.tIn m) t') := (hΘ.node m).mono hsubN
  have hxc : ContDiffOn ℝ ∞ T.xc (Icc (T.pl.tIn m) t') := hΘ.xc.mono hsubX
  have hrel : ContDiffOn ℝ ∞ (T.nodeRel m) (Icc (T.pl.tIn m) t') := by
    have : T.nodeRel m = fun u ↦ T.node m u - T.xc u := rfl
    rw [this]; exact hnode.sub hxc
  have hrelI : ContDiffOn ℝ ∞ (T.nodeRel m) (Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar) := by
    have : T.nodeRel m = fun u ↦ T.node m u - T.xc u := rfl
    rw [this]; exact (hΘ.node m).sub (hΘ.xc.mono fun u hu ↦ ⟨htIn0.trans hu.1, hu.2⟩)
  have hNm : 0 < T.pl.N m := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hlog0 : 0 < Real.log (T.pl.N m) :=
    Real.log_pos (lt_of_lt_of_le (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe)
  have hgauge : 0 < T.gaugeL Cg m := by
    unfold TowerData.gaugeL LayerParams.gauge
    have hNleq : (T.pl.P m).N = T.pl.N m := by simp [TowerData.N, show m ≠ 0 by omega]
    rw [hNleq]; exact Real.rpow_pos_of_pos hlog0 _
  obtain ⟨-, -, hpos, -⟩ := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hσ : 0 < T.pl.sigmaFlat m := (hpos m).2.2
  have hβL : T.betaL m = (T.pl.P m).β := by simp [Tower.TowerData.betaL]
  have hSnd_pos : 0 < Snd Cg T n m := by
    unfold Snd
    have h1 : 0 < envU Cg T n m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m :=
      mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hNm _)) hgauge
    have h2 : 0 ≤ T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m :=
      mul_nonneg (mul_nonneg hσ.le (Real.rpow_nonneg hNm.le _)) hgauge.le
    linarith
  have hKn0 : 0 < Kn := by linarith
  have hδpos : 0 < Kn * Snd Cg T n m := mul_pos hKn0 hSnd_pos
  have hψσ : 0 ≤ T.pl.psi0 (m + 1) * T.pl.sigmaFlat m := (mul_pos (hpos m).1 hσ).le
  have hRnd1 : 1 ≤ Kn * Rnd Cg T n m := by
    have : 1 ≤ Rnd Cg T n m := by unfold Rnd; linarith
    nlinarith
  have hdistSnd : T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m ≤ Kn * Snd Cg T n m := by
    have h1 : T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m ≤ Snd Cg T n m := by
      unfold Snd
      rw [hβL]
      have hpg : 0 ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m := by positivity
      have h2 : 0 ≤ T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m :=
        mul_nonneg (mul_nonneg hσ.le (Real.rpow_nonneg hNm.le _)) hgauge.le
      calc _ = 1 * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) := by rw [one_mul]
        _ ≤ envU Cg T n m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) :=
          mul_le_mul_of_nonneg_right henv1 hpg
        _ = envU Cg T n m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m := by ring
        _ ≤ _ := le_add_of_nonneg_right h2
    exact h1.trans (le_mul_of_one_le_left hSnd_pos.le hKn)
  have hdist : ∀ u ∈ Icc (T.pl.tIn m) t', ‖T.nodeRel m u‖ ≤
      T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m := fun u hu ↦
    (hT.older k₁ (hm.trans hk₁) t' ht' m hm hk₁).1.Lnode.dist u hu
  have htm : T.pl.tIn m ≤ T.pl.t m := by rw [htIn]; exact hmonoT (Nat.sub_le m 1)
  have hrowsIcc : ∀ a', T.pl.t m ≤ a' → a' < t' → ∀ l, 1 ≤ l → l ≤ n + 1 → ∀ s ∈ Icc a' t',
      ‖iteratedDerivWithin l (T.nodeRel m) (Icc a' t') s‖ ≤
        (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (l - 1) := by
    intro a' ha'' hlt' l hl1 hl s hs
    have ha' : T.pl.tIn m ≤ a' := htm.trans ha''
    rw [timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra (T.nodeRel m) ha' hlt' ht'T hrelI l s hs]
    obtain ⟨hpark, -⟩ := hnodeRel m hm l hl1 hl (hl.trans hcap) s
        ⟨htIn0.trans (ha'.trans hs.1), hs.2.trans_lt ht'T⟩ (ha'.trans hs.1)
    exact hpark (ha''.trans hs.1)
  refine ⟨hnode, hrel, hδpos, ?_⟩
  · intro t₁ ht₁' ht₁t c' a ha s hs
    have ht₁ : T.pl.tIn m ≤ t₁ := htm.trans ht₁'
    have hsE : s ∈ Icc (T.pl.tIn m) t' := ⟨ht₁.trans hs.1, hs.2⟩
    have hrel₁ : ContDiffOn ℝ ∞ (T.nodeRel m) (Icc t₁ t') := hrel.mono (Icc_subset_Icc_left ht₁)
    have hcoord : |iteratedDerivWithin a (fun s ↦ T.nodeRel m s c') (Icc t₁ t') s| ≤
        ‖iteratedDerivWithin a (T.nodeRel m) (Icc t₁ t') s‖ := by
      have he : iteratedDerivWithin a (fun s ↦ T.nodeRel m s c') (Icc t₁ t') s =
          (iteratedDerivWithin a (T.nodeRel m) (Icc t₁ t') s) c' := by
        have h1 : (fun s ↦ T.nodeRel m s c') = (EuclideanSpace.proj c' : R2 →L[ℝ] ℝ) ∘
            T.nodeRel m := rfl
        rw [h1, iteratedDerivWithin_eq_iteratedFDerivWithin,
          ContinuousLinearMap.iteratedFDerivWithin_comp_left _
            ((hrel₁ s hs).of_le
              (by exact_mod_cast le_top : ((a : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))
            (uniqueDiffOn_Icc ht₁t) hs (i := a) le_rfl,
          iteratedDerivWithin_eq_iteratedFDerivWithin]
        rfl
      rw [he]
      have h := PiLp.norm_apply_le (iteratedDerivWithin a (T.nodeRel m) (Icc t₁ t') s) c'
      simpa [Real.norm_eq_abs] using h
    refine hcoord.trans ?_
    rcases Nat.eq_zero_or_pos a with h0 | hapos
    · subst h0
      rw [iteratedDerivWithin_zero]
      change ‖T.nodeRel m s‖ ≤ Kn * Snd Cg T n m * Lg ^ 0
      rw [pow_zero, mul_one]
      exact (hdist s hsE).trans hdistSnd
    · refine (hrowsIcc t₁ ht₁' ht₁t a hapos (by omega) s hs).trans ?_
      have hR0 : 0 ≤ Kn * Rnd Cg T n m := by linarith
      have h1 : (Kn * Rnd Cg T n m) ^ (a - 1) ≤ Lg ^ (a - 1) := pow_le_pow_left₀ hR0 hLgR _
      have h2 : Lg ^ (a - 1) ≤ Lg ^ a := pow_le_pow_right₀ hLg1 (by omega)
      change _ ≤ Kn * Snd Cg T n m * Lg ^ a
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hδpos.le

end SolutionConstruction
end Ring
end EulerBlowup
