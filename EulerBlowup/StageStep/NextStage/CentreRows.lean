/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave
import BoussinesqBlowup.StageStep.WindowKit
import BoussinesqBlowup.TowerEstimates.PDE.SiteJet
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.TowerData.CentreWeight

public import EulerBlowup.StageStep.NextStage.CentreRows.PhaseRow
public import EulerBlowup.Evolution.PDE.BackgroundRows.Propagators

/-!
# The rows of the centre speed, the gradients and the lever

The speed row (`pdeR_rowSpeed`): on the step window the centre speed satisfies
`‖xcDot u‖ ≤ 16 N 1 ^ (-2 + 2 betaL 1)` times a gauge, from majorants for the base, layer 1, the
parked layers and the child. The gradient row (`pdeR_rowE`) bounds the velocity gradients of the
parent and the child with an error `δE ≤ 10⁻⁸ sigmaFlat (k - 1)`, and the lever rows bound the
error of the parent shear (`pdeR_leverCross`, `pdeR_leverNormalRow`). If the parent shear vanishes
at `t k`, it stays zero on the free window (`lever_shear_zero_window_ring`). The node bounds of the
growing layer are in `EulerBlowup.StageStep.NextStage.CentreRows.GrowingNode`, and the phase row
`pdeR_rowPhase` is in `EulerBlowup.StageStep.NextStage.CentreRows.PhaseRow`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section Rows
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ ts : ℝ)
  (m : ℕ)

/-- The recorded centre velocity `xcDot` is at most the norm of any derivative of the centre
path. -/
private theorem pdeR_rowSpeed_s_asm_6_aux_xcDot_le {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : TowerData g κc Pr) {τ u : ℝ}
    (hτ : 0 < τ) (hu : u ∈ Icc 0 τ) {V : R2} (hd : HasDerivWithinAt T'.xc V (Icc 0 τ) u) :
      ‖T'.xcDot u‖ ≤ ‖V‖ := by
  unfold TowerData.xcDot nodeVel
  by_cases h : DifferentiableWithinAt ℝ T'.xc (Ici 0) u
  · have h1 : HasDerivWithinAt T'.xc (derivWithin T'.xc (Ici 0) u) (Icc 0 τ) u :=
      h.hasDerivWithinAt.mono fun t ht ↦ ht.1
    rw [(uniqueDiffOn_Icc hτ u hu).eq_deriv _ h1 hd]
  · rw [derivWithin_zero_of_not_differentiableWithinAt h, norm_zero]
    exact norm_nonneg _

/-- Triangle inequality for a sum with guarded terms. -/
private theorem pdeR_rowSpeed_s_asm_6_aux_norm_guarded_sum {ι : Type*} (S : Finset ι) (P : ι → Prop)
    [DecidablePred P] (v : ι → R2) :
    ‖∑ j ∈ S, (if P j then v j else 0)‖ ≤ ∑ j ∈ S, (if P j then ‖v j‖ else 0) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  split_ifs <;> simp

/-- Under the node kinematics the centre speed is at most the sum of the weighted layer speeds, and
that sum is at most the unweighted one. -/
private theorem pdeR_rowSpeed_s_asm_6_aux_centre_sum {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : TowerData g κc Pr) (k : ℕ) {τ : ℝ}
    (hτ : 0 < τ) (hkin : T'.NodeKinematics k τ) :
    ∀ u ∈ Icc 0 τ,
      ‖T'.xcDot u‖ ≤ ∑ j ∈ Finset.range (k + 2),
        (if T'.pl.tIn j ≤ u then ‖T'.cwt j u • T'.pl.uL j u 0‖ else 0) ∧
      (∑ j ∈ Finset.range (k + 2), (if T'.pl.tIn j ≤ u then ‖T'.cwt j u • T'.pl.uL j u 0‖ else 0)) ≤
        ∑ j ∈ Finset.range (k + 2), (if T'.pl.tIn j ≤ u then ‖T'.pl.uL j u 0‖ else 0) := by
  intro u hu
  refine ⟨(pdeR_rowSpeed_s_asm_6_aux_xcDot_le T' hτ hu (hkin.centre u hu)).trans
    (pdeR_rowSpeed_s_asm_6_aux_norm_guarded_sum _ _ _), Finset.sum_le_sum fun j _ ↦ ?_⟩
  split_ifs with h
  · obtain ⟨hw0, hw1⟩ : 0 ≤ T'.cwt j u ∧ T'.cwt j u ≤ 1 := by
      exact T'.cwt_mem_Icc j u
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)).trans (by rw [one_mul])
  · exact le_rfl

/-- The centre speed is at most `∑ bnd j` when each born layer has speed at most `bnd j`. -/
private theorem pdeR_rowSpeed_s_asm_6_aux_centre_bnd {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : TowerData g κc Pr) (k : ℕ) {τ : ℝ}
    (hτ : 0 < τ) (hkin : T'.NodeKinematics k τ) (u : ℝ) (hu : u ∈ Icc 0 τ) (bnd : ℕ → ℝ)
    (hbnd0 : ∀ j, j < k + 2 → 0 ≤ bnd j)
    (hbnd : ∀ j, j < k + 2 → T'.pl.tIn j ≤ u → ‖T'.pl.uL j u 0‖ ≤ bnd j) :
    ‖T'.xcDot u‖ ≤ ∑ j ∈ Finset.range (k + 2), bnd j := by
  obtain ⟨h1, h2⟩ := pdeR_rowSpeed_s_asm_6_aux_centre_sum T' k hτ hkin u hu
  refine (h1.trans h2).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj := Finset.mem_range.mp hj
  split_ifs with h
  · exact hbnd j hj h
  · exact hbnd0 j hj

/-- A sum of bounds with a geometric tail is at most `V0 + V1 + Vt`. -/
private theorem pdeR_rowSpeed_s_asm_6_aux_geom_sum (bnd : ℕ → ℝ) (k : ℕ)
    (V0 V1 Vt : ℝ) (hVt : 0 ≤ Vt)
    (h0 : bnd 0 ≤ V0) (h1 : bnd 1 ≤ V1)
    (htail : ∀ j, 2 ≤ j → j < k + 2 → bnd j ≤ Vt * (1 / 2) ^ (j - 1)) :
    ∑ j ∈ Finset.range (k + 2), bnd j ≤ V0 + V1 + Vt := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h2 : ∀ i ∈ Finset.range k, bnd (i + 1 + 1) ≤ Vt * ((1 / 2) * (1 / 2) ^ i) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := htail (i + 1 + 1) (by omega) (by omega)
    rw [show i + 1 + 1 - 1 = i + 1 by omega, pow_succ] at this
    linarith [this]
  have hs : ∑ i ∈ Finset.range k, bnd (i + 1 + 1) ≤
      Vt * ((1 / 2) * ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum h2
  have hgeo := sum_geometric_two_le k
  have hhalf : (1 / 2 : ℝ) * ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i ≤ 1 := by linarith
  have : Vt * ((1 / 2) * ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i) ≤ Vt * 1 :=
    mul_le_mul_of_nonneg_left hhalf hVt
  simp only [zero_add] at h1 ⊢
  linarith

/-- The same geometric sum with the child term added: at most `V0 + V1 + Vt + Vc`. -/
private theorem pdeR_rowSpeed_s_ba_1_aux_geom_sum2 (bnd : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (V0 V1 Vt Vc : ℝ) (hVt : 0 ≤ Vt)
    (h0 : bnd 0 ≤ V0) (h1 : bnd 1 ≤ V1)
    (htail : ∀ j, 2 ≤ j → j ≤ k → bnd j ≤ Vt * (1 / 2) ^ (j - 1))
    (hchild : bnd (k + 1) ≤ Vc) :
    ∑ j ∈ Finset.range (k + 2), bnd j ≤ V0 + V1 + Vt + Vc := by
  rw [Finset.sum_range_succ]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h3 : ∑ j ∈ Finset.range (k' + 2), bnd j ≤ V0 + V1 + Vt :=
    pdeR_rowSpeed_s_asm_6_aux_geom_sum bnd k' V0 V1 Vt hVt h0 h1
      (fun j hj2 hjk ↦ htail j hj2 (by omega))
  have : k' + 1 + 1 = k' + 2 := by ring
  rw [this]
  linarith

/-- The centre speed is at most `V0 + V1 + Vt + Vc` from majorants for the base, layer 1, the parked
tail and the child. -/
private theorem pdeR_rowSpeed_s_ba_1_aux_speed_of_majorants2 {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T' : TowerData g κc Pr)
    (k : ℕ) (hk : 1 ≤ k) {τ : ℝ} (hτ : 0 < τ) (hkin : T'.NodeKinematics k τ) (u : ℝ)
    (hu : u ∈ Icc 0 τ) (bnd : ℕ → ℝ)
    (hbnd0 : ∀ j, j < k + 2 → 0 ≤ bnd j) (hbnd : ∀ j, j < k + 2 → T'.pl.tIn j ≤ u →
      ‖T'.pl.uL j u 0‖ ≤ bnd j)
    (V0 V1 Vt Vc : ℝ) (hVt : 0 ≤ Vt) (h0 : bnd 0 ≤ V0) (h1 : bnd 1 ≤ V1)
    (htail : ∀ j, 2 ≤ j → j ≤ k → bnd j ≤ Vt * (1 / 2) ^ (j - 1)) (hchild : bnd (k + 1) ≤ Vc) :
    ‖T'.xcDot u‖ ≤ V0 + V1 + Vt + Vc :=
  (pdeR_rowSpeed_s_asm_6_aux_centre_bnd T' k hτ hkin u hu bnd hbnd0 hbnd).trans
    (pdeR_rowSpeed_s_ba_1_aux_geom_sum2 bnd k hk V0 V1 Vt Vc hVt h0 h1 htail hchild)

/-- Arithmetic step: four majorants with coefficients summing to at most 16 give `v ≤ 16 X`. -/
private theorem pdeR_rowSpeed_s_ba_1_aux_units16 {v V0 V1 Vt Vc X n0 n1 nt nc : ℝ} (hX : 0 ≤ X)
    (hv : v ≤ V0 + V1 + Vt + Vc)
    (h0 : V0 ≤ n0 * X) (h1 : V1 ≤ n1 * X) (ht : Vt ≤ nt * X) (hc : Vc ≤ nc * X)
    (hn : n0 + n1 + nt + nc ≤ 16) :
    v ≤ 16 * X := by nlinarith

/-- A phase bound `|basePhaseOff| ≤ Φ` inside the core gives `‖uL 0 u 0‖ ≤ 2400 Φ` for the base
velocity. -/
private theorem pdeR_rowSpeed_s_ba_1_aux_base_bnd {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (b : RingBaseParams g) {Cn : ℝ → ℝ}
    (T T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k) (hB : T'.BaseOKRing Cn b)
    (hA : T.pl.AgreesUpTo T'.pl k) (hSR : T.StateRed Cn k) {ts : ℝ}
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s)
    (Φ : ℝ) (hphase : ∀ u ∈ Icc (T.pl.t k) ts, |T'.basePhaseOff u| ≤ Φ)
    (ρ : ℝ) (hf1 : ∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1)
    (hcore : ∀ u ∈ Icc 0 ts, ‖T'.xc u‖ < ρ * b.ell0 ∧ ‖T'.xc u‖ ≤ g.r₀ / 2) :
    ∀ u ∈ Icc (T.pl.t k) ts, ‖T'.pl.uL 0 u 0‖ ≤ 2400 * Φ := by
  intro u hu
  have hmonoT : ∀ a b, a ≤ b → b ≤ k → T.pl.t a ≤ T.pl.t b := fun a b hab hbk ↦
    (hSR.t_mono.le_iff_le (by simpa using hab.trans hbk) (by simpa using hbk)).2 hab
  have ht0 : 0 ≤ T.pl.t k := by
    have h0 := hmonoT 0 k (Nat.zero_le _) le_rfl
    rwa [hSR.t_zero] at h0
  have hu0 : 0 ≤ u := ht0.trans hu.1
  have huI : u ∈ Icc 0 ts := ⟨hu0, hu.2⟩
  obtain ⟨hcr, hxc⟩ := hcore u huI
  have hOm := pdeR_row4_interval_form_s_cyl_6_aux_Om0 Cn T T' k hk hA hSR hcar u hu
  rw [hB.normalisation] at hOm
  have hsq : Real.sqrt 1e5 ≤ 317 := by cega
  have hc := hphase u hu
  have h3 := pdeR_rowPhase_s_ba_1_aux_base_site_le b T' hB u hu0 ρ hf1 hcr hxc
  have hO : |T'.pl.Om0 u| ≤ 3.3 * 317 := hOm.trans (by nlinarith)
  have hc0 : 0 ≤ |T'.basePhaseOff u| := abs_nonneg _
  calc ‖T'.pl.uL 0 u 0‖ ≤ 2 * |T'.pl.Om0 u| * |T'.basePhaseOff u| := h3
    _ ≤ 2 * (3.3 * 317) * Φ := by nlinarith [mul_le_mul hO hc hc0 (by positivity)]
    _ ≤ 2400 * Φ := by nlinarith [hc0.trans hc]

/-- The centre speed is at most `16 X` from the parked-layer majorants with coefficients summing to
at most 14. -/
private theorem pdeR_rowSpeed_s_ba_1_aux_main_of_parked {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (b : RingBaseParams g) {Cn : ℝ → ℝ}
    (T T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k) (hB : T'.BaseOKRing Cn b)
    (hA : T.pl.AgreesUpTo T'.pl k) (hSR : T.StateRed Cn k) {t₁ ts : ℝ}
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hNK : T'.NodeKinematics k t₁)
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s)
    (X : ℝ) (hX : 0 ≤ X)
    (Vc : ℝ) (hchildVel : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.tIn (k + 1) ≤ u →
      ‖T'.pl.uL (k + 1) u 0‖ ≤ Vc) (hVc : Vc ≤ X)
    (Φ : ℝ) (hphase : ∀ u ∈ Icc (T.pl.t k) ts, |T'.basePhaseOff u| ≤ Φ) (hΦ : 2400 * Φ ≤ X)
    (ρ : ℝ) (hf1 : ∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1)
    (hcore : ∀ u ∈ Icc 0 ts, ‖T'.xc u‖ < ρ * b.ell0 ∧ ‖T'.xc u‖ ≤ g.r₀ / 2)
    (pk : ℕ → ℝ) (n1 nt : ℝ) (hnt : 0 ≤ nt) (hn : n1 + nt ≤ 14)
    (hpk0 : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ pk j)
    (hparked : ∀ j, 1 ≤ j → j ≤ k → ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.tIn j ≤ u →
      ‖T'.pl.uL j u 0‖ ≤ pk j)
    (hpk1 : pk 1 ≤ n1 * X) (hpkt : ∀ j, 2 ≤ j → j ≤ k → pk j ≤ nt * X * (1 / 2) ^ (j - 1)) :
    ∀ u ∈ Icc (T'.pl.t k) ts, ‖T'.xcDot u‖ ≤ 16 * X := by
  intro u hu
  have hmonoT : ∀ a b, a ≤ b → b ≤ k → T.pl.t a ≤ T.pl.t b := fun a b hab hbk ↦
    (hSR.t_mono.le_iff_le (by simpa using hab.trans hbk) (by simpa using hbk)).2 hab
  have ht0 : 0 ≤ T.pl.t k := by
    have h0 := hmonoT 0 k (Nat.zero_le _) le_rfl
    rwa [hSR.t_zero] at h0
  have htpos : 0 < T.pl.t k := by
    have h := (hSR.t_mono.lt_iff_lt (by simp) (by simp)).2 (show 0 < k by omega)
    rwa [hSR.t_zero] at h
  have htk : T'.pl.t k = T.pl.t k := (hA.times k le_rfl).1
  have hu' : u ∈ Icc (T.pl.t k) ts := by rw [htk] at hu; exact hu
  have hτ : 0 < t₁ := lt_of_lt_of_le htpos (hu'.1.trans (hu'.2.trans hts.2))
  have huI : u ∈ Icc 0 t₁ := ⟨ht0.trans hu'.1, hu'.2.trans hts.2⟩
  have htInk : T'.pl.tIn (k + 1) ≤ u := by
    change T'.pl.t (k + 1 - 1) ≤ u; rw [Nat.add_sub_cancel, htk]; exact hu'.1
  have hVc0 : 0 ≤ Vc := (norm_nonneg _).trans (hchildVel u hu' htInk)
  have hΦ0 : 0 ≤ Φ := (abs_nonneg _).trans (hphase u hu')
  have hbase := pdeR_rowSpeed_s_ba_1_aux_base_bnd b T T' k hk hB hA hSR hcar Φ hphase ρ
      hf1 hcore u hu'
  set bnd : ℕ → ℝ := fun j ↦ if j = 0 then 2400 * Φ else if j ≤ k then pk j else Vc with hdef
  have e0 : bnd 0 = 2400 * Φ := by simp [hdef]
  have ep : ∀ j, 1 ≤ j → j ≤ k → bnd j = pk j := fun j hj1 hjk ↦ by grind
  have ec : bnd (k + 1) = Vc := by grind
  have hbnd0 : ∀ j, j < k + 2 → 0 ≤ bnd j := by grind
  have hbnd : ∀ j, j < k + 2 → T'.pl.tIn j ≤ u → ‖T'.pl.uL j u 0‖ ≤ bnd j := by grind
  have key := pdeR_rowSpeed_s_ba_1_aux_speed_of_majorants2 T' k hk hτ hNK u huI bnd hbnd0 hbnd X
      (n1 * X) (nt * X) Vc
    (mul_nonneg hnt hX) (by rw [e0]; exact hΦ) (by rw [ep 1 le_rfl hk]; exact hpk1)
    (fun j hj2 hjk ↦ by rw [ep j (by omega) hjk]; exact hpkt j hj2 hjk) (by rw [ec])
  exact pdeR_rowSpeed_s_ba_1_aux_units16 hX key (by rw [one_mul]) le_rfl le_rfl
      (by rw [one_mul]; exact hVc) (by linarith)

/-- The velocity of layer 1 at the centre is at most
`N 1 ^ (-2 + 2 betaL 1) gaugeL (speedLetter En) 1²`. -/
private theorem pdeR_rowSpeed_s_asm_6_aux_layer1
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts k)
    (hk : 1 ≤ k)
    (hnodes : ∀ j, 1 ≤ j → j ≤ k → T'.Lnode En j (T'.pl.tIn j) ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hgrow : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts,
      ‖T'.nodeRel (k + 1) u‖ ≤ T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cd (k + 1))
    (hthrvlR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlNthrRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤ T'.pl.N j)
    (hvlCR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
          Real.log (T'.pl.N j) ^ NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤
            T'.pl.N j ^ ((T'.pl.P j).β / 2))
    (hgap : ∀ m, 1 ≤ m → m ≤ k → T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL En m ≤
      T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β))
    (hP1 : ∀ m, 1 ≤ m → m ≤ k → 1 ≤ T'.gaugeL Cr m ∧ T'.gaugeL Cr m ≤ T'.gaugeL En m)
    (hroom : 12000 * (T'.gaugeL Cr 1 * T'.gaugeL En 1) ≤ T'.gaugeL (speedLetter En) 1 ^ 2)
    (hNβ : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL En j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) ∧
      T'.pl.N j ^ (-(T'.pl.P j).β / 2) ≤ 1e-2)
    (hσ1 : T'.pl.sigmaFlat 1 ≤ 1910 * T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1) :
    ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.tIn 1 ≤ u →
      ‖T'.pl.uL 1 u 0‖ ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (speedLetter En) 1 ^ 2 := by
  intro u hu htIn1u
  have hsite := pdeR_rowPhase_s_asm_6_aux_layer1_raw K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn
      NCd Nrow Kc b T T' k βnext Λnext
    aPrevNext c t₁ ts h hk hnodes hgrow hthrvlR hvlCR hgap hP1 hNβ hσ1 u hu htIn1u
  have hN1 : T'.pl.N 1 = (T'.pl.P 1).N := by rfl
  have hβL : T'.betaL 1 = (T'.pl.P 1).β := rfl
  have he0 : 0 ≤ T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) :=
    Real.rpow_nonneg (by rw [hN1]; exact (Real.exp_pos _).le) _
  rw [hβL]
  calc ‖T'.pl.uL 1 u 0‖ ≤ 12000 * T'.gaugeL Cr 1 * T'.gaugeL En 1 * T'.pl.N 1 ^
        (-2 + 2 * (T'.pl.P 1).β) := hsite
    _ = 12000 * (T'.gaugeL Cr 1 * T'.gaugeL En 1) * T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) := by ring
    _ ≤ T'.gaugeL (speedLetter En) 1 ^ 2 * T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) :=
      mul_le_mul_of_nonneg_right hroom he0
    _ = T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * T'.gaugeL (speedLetter En) 1 ^ 2 := by ring

/-- The speed row: on the step window the centre speed satisfies
`‖xcDot u‖ ≤ 16 N 1 ^ (-2 + 2 betaL 1) gaugeL (speedLetter En) 1²`. -/
theorem pdeR_rowSpeed
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts k)
    (hk : 1 ≤ k)
    (hnodes : ∀ j, 1 ≤ j → j ≤ k → T'.Lnode En j (T'.pl.tIn j) ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hgrow : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts,
      ‖T'.nodeRel (k + 1) u‖ ≤ T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cd (k + 1))
    (Vc : ℝ) (hchildVel : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.tIn (k + 1) ≤ u →
      ‖T'.pl.uL (k + 1) u 0‖ ≤ Vc)
    (hVc : Vc ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (speedLetter En) 1 ^ 2)
    (Φ : ℝ) (hphase : ∀ u ∈ Icc (T'.pl.t k) ts, |T'.basePhaseOff u| ≤ Φ)
    (hΦ : 2400 * Φ ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (speedLetter En) 1 ^ 2)
    (ρ : ℝ) (hf1 : ∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1)
    (hcore : ∀ u ∈ Icc 0 ts, ‖T'.xc u‖ < ρ * b.ell0 ∧ ‖T'.xc u‖ ≤ g.r₀ / 2)
    (hthrvlR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlNthrRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤ T'.pl.N j)
    (hvlCR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
          Real.log (T'.pl.N j) ^ NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤
            T'.pl.N j ^ ((T'.pl.P j).β / 2))
    (hgap : ∀ m, 1 ≤ m → m ≤ k → T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL En m ≤
      T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β))
    (hP1 : ∀ m, 1 ≤ m → m ≤ k → 1 ≤ T'.gaugeL Cr m ∧ T'.gaugeL Cr m ≤ T'.gaugeL En m)
    (hγ : ∀ j, 1 ≤ j → j ≤ k + 1 → 10 / T'.pl.psi0 j ≤ T'.gaugeL Cr j)
    (hroom : 12000 * (T'.gaugeL Cr 1 * T'.gaugeL En 1) ≤ T'.gaugeL (speedLetter En) 1 ^ 2)
    (hpark : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ T.pl.growth j (T.pl.t j) ∧
      T.pl.growth j (T.pl.t j) * (T.pl.P j).thetaSeed ≤ 64 * (T.pl.P j).thetaPark)
    (hNβ : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL En j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) ∧
      T'.pl.N j ^ (-(T'.pl.P j).β / 2) ≤ 1e-2) :
    ∀ u ∈ Icc (T'.pl.t k) ts,
      ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (speedLetter En) 1 ^ 2 := by
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hNK, -⟩ := h.run
  have hyps := h.hyps
  have hSR := hyps.state.1
  have hcar : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s :=
    fun s hs ↦ (h.carried s hs).1.1
  have htk : T'.pl.t k = T.pl.t k := (hA.pl.times k le_rfl).1
  have hphaseT : ∀ u ∈ Icc (T.pl.t k) ts, |T'.basePhaseOff u| ≤ Φ :=
    fun u hu ↦ hphase u (by rw [htk]; exact hu)
  have hNpos : 0 < T'.pl.N 1 := by
    have e : T'.pl.N 1 = (T'.pl.P 1).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    rw [e]; exact Real.exp_pos _
  have hN1 : 1 ≤ T'.pl.N 1 := by
    have h4 := h.logN4 1 le_rfl (by omega)
    have : 0 ≤ Real.log (T'.pl.N 1) := by linarith
    rwa [Real.log_nonneg_iff hNpos] at this
  have hβ1pos : 0 < T'.betaL 1 := by
    obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
    obtain ⟨hb, -, -⟩ := hSR.beta_dyadic 1 1 le_rfl le_rfl hk
    change 0 < (T'.pl.P 1).β
    rw [(hsc 1 hk).2.2.1]; exact hb
  have hG2 : 1 ≤ T'.gaugeL (speedLetter En) 1 ^ 2 := by
    have h1 := (hP1 1 le_rfl hk).1
    have h2 := (hP1 1 le_rfl hk).2
    nlinarith [hroom]
  have hX : 0 ≤ (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (speedLetter En) 1 ^ 2) := by
    positivity
  have hX2 : T'.pl.N 1 ^ (-2 : ℝ) ≤
      (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (speedLetter En) 1 ^ 2) := by
    calc T'.pl.N 1 ^ (-2 : ℝ) = T'.pl.N 1 ^ (-2 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (speedLetter En) 1 ^ 2) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) hG2 zero_le_one
            (Real.rpow_nonneg hNpos.le _)
  have hσ := pdeR_rowPhase_s_ba_1_aux_sigmaFlat_le b Cr T T' k h.baseRun hyps.kpos hA.pl hSR hpark
    (fun j hj hjk ↦ hγ j hj (by omega)) (fun j hj hjk ↦ (hP1 j hj hjk).1)
  have hL1 := pdeR_rowSpeed_s_asm_6_aux_layer1 K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
      Nrow Kc b T T' k βnext Λnext
    aPrevNext c t₁ ts h hk hnodes hgrow hthrvlR hvlCR hgap hP1 hroom hNβ (hσ 1 le_rfl hk)
  obtain ⟨-, htail⟩ := pdeR_rowPhase_s_ba_1_aux_tail K hK χ₀ hχ η b NStar Cr Cn En T T' k h.baseRun
      hyps.kpos hA.pl hSR
    hyps.thr hyps.cg hcar hnodes hthrvlR hvlCR hgap hP1 hγ hpark hNβ h.logN4
  have hmain := pdeR_rowSpeed_s_ba_1_aux_main_of_parked b T T' k hk h.baseRun hA.pl hSR
      h.ts_mem hNK hcar
    (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (speedLetter En) 1 ^ 2) hX Vc hchildVel hVc Φ
      hphaseT hΦ ρ hf1 hcore
    (fun j ↦
      if j =
      1 then
      (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (speedLetter En) 1 ^ 2) else
       T'.pl.N 1 ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ (j - 1)) 1 1 zero_le_one (by norm_num)
    (fun j _ _ ↦ by positivity)
    (fun j hj hjk u hu hin ↦ by grind)
    (by rw [ite_eq_left rfl, one_mul])
    (fun j hj2 _ ↦ by
      rw [ite_eq_right (by omega), one_mul]
      exact mul_le_mul_of_nonneg_right hX2 (pow_nonneg (by norm_num) _))
  intro u hu
  calc ‖T'.xcDot u‖ ≤ 16 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) *
        T'.gaugeL (speedLetter En) 1 ^ 2) := hmain u hu
    _ = 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (speedLetter En) 1 ^ 2 := by ring

/-- The layer gradient `Dlt m u` is the steering rotation `ψ' J` plus the gradients at the centre of
the older layer velocities. -/
theorem pdeR_rowE_aux_Dlt {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T' : TowerData g κc Pr)
    (m : ℕ) (u : ℝ)
    (hdiff : ∀ i < m, DifferentiableAt ℝ (T'.pl.uL i u) 0) :
    T'.pl.Dlt m u = (deriv T'.pl.ψ u) • Tower.Jop + ∑ i ∈ Finset.range m,
      fderiv ℝ (T'.pl.uL i u) 0 := by
  have hdu : ∀ i ∈ Finset.range m, DifferentiableAt ℝ (T'.pl.uL i u) 0 :=
    fun i hi ↦ hdiff i (Finset.mem_range.mp hi)
  have hev : T'.pl.uSt u =ᶠ[nhds 0] ⇑((deriv T'.pl.ψ u) • Tower.Jop) := by
    filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
    rw [smul_apply, Tower.TowerData.uSt,
      TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
  have hdSt : DifferentiableAt ℝ (T'.pl.uSt u) 0 :=
    ((deriv T'.pl.ψ u) • Tower.Jop).differentiableAt.congr_of_eventuallyEq hev
  have hU : (T'.pl.bg m u).U u = fun x ↦ T'.pl.uSt u x + ∑ i ∈ Finset.range m, T'.pl.uL i u x := by
    funext x; simp [Tower.TowerData.bg, Tower.TowerData.Ult]
  rw [Tower.TowerData.Dlt, Layer.Background.D, hU,
      fderiv_fun_add hdSt (DifferentiableAt.fun_sum hdu),
    fderiv_fun_sum hdu, TowerEstimates.TowerData.steering_site_gradient T'.pl u]

/-- The gradient row: there is an error `δE ≤ 10⁻⁸ sigmaFlat (k - 1)` such that the node background
fields of the parent and the child differ by the parent velocity gradient up to `δE`, the parent
field is within the gauge error of `Dlt k`, and both fields have trace at most `δE`. -/
theorem pdeR_rowE
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts k)
    (htk : T.pl.t k < ts) (hgrowAt : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k ts)
    (hk : 1 ≤ k) (hreg : T'.RunRegular k t₁)
    (hkout : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr k ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr k ts)
    (hsteer : ∀ u ∈ Icc (T.pl.t k) ts, HasFDerivAt (T'.vStS u) ((deriv T'.pl.ψ u) • Tower.Jop) 0)
    (hhessE : ∀ m', m' = k ∨ m' = k + 1 → ∀ u ∈ Icc (T.pl.t k) ts,
      ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m' u),
      DifferentiableAt ℝ (T'.Vlt m' u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m' u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.Vlt m' u)) x‖ ≤ T'.gaugeL Cn m')
    (hdist1 : ∀ u ∈ Icc (T.pl.t k) ts, ‖T'.nodeRel (k + 1) u‖ ≤
      T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1))
    (μB : ℝ) (hmu : ∀ u ∈ Icc (T.pl.t k) ts, |(T'.nbg k ts).mu u| ≤ μB ∧
      |(T'.nbg (k + 1) ts).mu u| ≤ μB)
    (hthrE : T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) + μB ≤ 1e-8 * T.pl.sigmaFlat (k - 1)) :
    ∃ δE : ℝ, 0 ≤ δE ∧ δE ≤ 1e-8 * T.pl.sigmaFlat (k - 1) ∧
      T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) ≤ δE ∧
      (∀ u ∈ Icc (T.pl.t k) ts, ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u -
        fderiv ℝ (T'.pl.uL k u) 0‖ ≤
        T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
          T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
            T'.gaugeL Cn (k + 1))) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤
        T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k)) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, |Tower.tr2 ((T'.nbg k u).D u)| ≤ δE ∧
        |Tower.tr2 ((T'.nbg (k + 1) u).D u)| ≤ δE) := by
  have hmk : k ≤ k := le_rfl
  have hSR := h.hyps.state.1
  have hA : T.AgreesUpTo T' k := h.run.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  have htk : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
  have hNk1 : 0 < T'.pl.N (k - 1) := (h.burnin hk).1
  have htin : T'.pl.tIn k ≤ T.pl.t k := by
    rw [← htk]; exact le_trans (le_add_of_nonneg_right (inv_pos.2 hNk1).le) (h.ramp_in_era hk)
  have htin1 : T'.pl.tIn (k + 1) = T.pl.t k := by rw [← htk]; rfl
  have hts1 : ts ≤ t₁ := h.ts_mem.2
  have ht0 : 0 ≤ T.pl.t k := by rw [← htin1]; exact hreg.tIn_nonneg (k + 1) le_rfl
  obtain ⟨Rk, -, -, Kk, hRHk, -⟩ := hkout.1
  obtain ⟨Rk1, -, -, Kk1, hRHk1, -⟩ := hgrowAt.1
  have hwfk : (T'.nbg k ts).WellFormed := hRHk.wf
  have hwfk1 : (T'.nbg (k + 1) ts).WellFormed := hRHk1.wf
  have hdiff : ∀ u ∈ Icc (T.pl.t k) ts, ∀ i < k + 1, DifferentiableAt ℝ (T'.pl.uL i u) 0 := by
    intro u hu i hi
    have hi' : i ≤ k + 1 := by omega
    have hu0 : 0 ≤ u := ht0.trans hu.1
    have hut : u ∈ Icc (T'.pl.tIn i) t₁ :=
      ⟨(hreg.tIn_mono i (k + 1) hi' le_rfl).trans (htin1.le.trans hu.1), hu.2.trans hts1⟩
    have hV : IsOpen (Layer.halfPlaneN g (T'.xc u)) := by
      unfold Layer.halfPlaneN RingGeom.radN RingGeom.rad Ring3D.rr
      exact isOpen_lt continuous_const (by fun_prop)
    have h0 : (0 : R2) ∈ Layer.halfPlaneN g (T'.xc u) := by
      change 0 < g.radN (T'.xc u) 0
      simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, add_zero]
      have h1 : |T'.xc u 1| ≤ ‖T'.xc u‖ := by
        have := PiLp.norm_apply_le (T'.xc u) 1; rwa [Real.norm_eq_abs] at this
      have h2 := hreg.siteOK u ⟨hu0, hut.2⟩
      have := g.R₀_le; have := g.r₀_pos; have := (abs_le.mp (h1.trans h2)).1
      linarith
    have hsl : ContDiffOn ℝ ∞ (T'.pl.uL i u) (Layer.halfPlaneN g (T'.xc u)) :=
      (hreg.uL i hi').comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨hut, hy⟩)
    exact (hsl.contDiffAt (hV.mem_nhds h0)).differentiableAt (by simp)
  have hE : ∀ m', m' = k ∨ m' = k + 1 → ∀ u ∈ Icc (T.pl.t k) ts,
      ∃ E : R2 →L[ℝ] R2, (T'.nbg m' u).D u = T'.pl.Dlt m' u + E ∧
      ‖E‖ ≤ T'.gaugeL Cn m' * ‖T'.nodeRel m' u‖ := by
    intro m' hm' u hu
    have hl : T'.pl.tIn m' ≤ u := by
      rcases hm' with rfl | rfl
      · exact htin.trans hu.1
      · exact htin1.le.trans hu.1
    exact K0f'_nbg_D_eq_Dlt T' m' u u hl le_rfl (hsteer u hu) (fun i hi ↦
        hdiff u hu i (by rcases hm' with rfl | rfl <;> omega))
      (T'.gaugeL Cn m') (hhessE m' hm' u hu)
  have hNk : 0 < T'.pl.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl k
  have hNk1' : 0 < T'.pl.N (k + 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl (k + 1)
  have hpk : 0 < T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) := Real.rpow_pos_of_pos hNk _
  have hpk1 : 0 < T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) := Real.rpow_pos_of_pos hNk1' _
  have hI : T.pl.t k ∈ Icc (T.pl.t k) ts := ⟨le_rfl, h.ts_mem.1⟩
  have hdk : ∀ u ∈ Icc (T.pl.t k) ts, ‖T'.nodeRel k u‖ ≤
      T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k :=
    fun u hu ↦ ((h.carried ts ⟨h.ts_mem.1, le_rfl⟩).2.1 k hk le_rfl).dist u ⟨htin.trans hu.1, hu.2⟩
  have hGk0 : 0 ≤ T'.gaugeL Cn k := by
    have h1 := (norm_nonneg _).trans (hdk _ hI)
    by_contra hneg; push Not at hneg
    have := mul_neg_of_pos_of_neg hpk hneg; linarith
  have hGk10 : 0 ≤ T'.gaugeL Cn (k + 1) := by
    have h1 := (norm_nonneg _).trans (hdist1 _ hI)
    by_contra hneg; push Not at hneg
    have := mul_neg_of_pos_of_neg hpk1 hneg; linarith
  have hμ0 : 0 ≤ μB := (abs_nonneg _).trans (hmu _ hI).1
  set A₁ : ℝ := T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) with hA₁
  set A₂ : ℝ := T'.gaugeL Cn (k + 1) *
      (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1)) with hA₂
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  have hEkb : ∀ u ∈ Icc (T.pl.t k) ts, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ A₁ := by
    intro u hu
    obtain ⟨E, hEq, hEb⟩ := hE k (Or.inl rfl) u hu
    rw [hEq, add_sub_cancel_left]
    refine hEb.trans ?_
    rw [hA₁]
    exact mul_le_mul_of_nonneg_left (hdk u hu) hGk0
  have hEk1b : ∀ u ∈ Icc (T.pl.t k) ts, ‖(T'.nbg (k + 1) u).D u - T'.pl.Dlt (k + 1) u‖ ≤ A₂ := by
    intro u hu
    obtain ⟨E, hEq, hEb⟩ := hE (k + 1) (Or.inr rfl) u hu
    rw [hEq, add_sub_cancel_left]
    refine hEb.trans ?_
    rw [hA₂]
    exact mul_le_mul_of_nonneg_left (hdist1 u hu) hGk10
  have hDlt : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.Dlt (k + 1) u =
      T'.pl.Dlt k u + fderiv ℝ (T'.pl.uL k u) 0 := by
    intro u hu
    rw [pdeR_rowE_aux_Dlt T' (k + 1) u (hdiff u hu),
        pdeR_rowE_aux_Dlt T' k u (fun i hi ↦ hdiff u hu i (by omega)),
      Finset.sum_range_succ, add_assoc]
  refine ⟨A₁ + A₂ + μB, by positivity, hthrE, by linarith, fun u hu ↦ ?_, fun u hu ↦
      hEkb u hu, fun u hu ↦ ?_⟩
  · have e : (T'.nbg (k + 1) u).D u - (T'.nbg k u).D u - fderiv ℝ (T'.pl.uL k u) 0 =
        ((T'.nbg (k + 1) u).D u - T'.pl.Dlt (k + 1) u) - ((T'.nbg k u).D u - T'.pl.Dlt k u) := by
      rw [hDlt u hu]; abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith [hEkb u hu, hEk1b u hu])
  · have hk' := K0g_nbg_trace T' k ts hwfk u ⟨htin.trans hu.1, hu.2⟩
    have hk1' := K0g_nbg_trace T' (k + 1) ts hwfk1 u ⟨htin1.le.trans hu.1, hu.2⟩
    rw [row11_Lnode_parked_ring_s_pr_1_aux_D_horizon T' k u ts u le_rfl hu.2,
      row11_Lnode_parked_ring_s_pr_1_aux_D_horizon T' (k + 1) u ts u le_rfl hu.2, hk', hk1',
        abs_neg, abs_neg]
    exact ⟨(hmu u hu).1.trans (by linarith), (hmu u hu).2.trans (by linarith)⟩

/-- Adding a multiple of the shear map `shearCLM ξ` does not change the cross component
`⟨ξ̂, F (perp ξ̂)⟩`. -/
private theorem pdeR_leverCross_s_pot_0_aux_cross (ξ : R2) (F : R2 →L[ℝ] R2) (Ω : ℝ) :
    inner ℝ ((‖ξ‖)⁻¹ • ξ) ((F + Ω • Layer.shearCLM ξ) (Layer.perp ((‖ξ‖)⁻¹ • ξ))) =
      inner ℝ ((‖ξ‖)⁻¹ • ξ) (F (Layer.perp ((‖ξ‖)⁻¹ • ξ))) := by
  rw [← BoussinesqBlowup.TowerEstimates.R1primeRow_above_auxCLM ξ]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, Tower.frame2D_facts_aux_inner_self_perp, zero_smul, smul_zero, add_zero]

/-- Absorption step of the lever rows: a bound on `|x|` by the explicit constant expression times
`nv` becomes `thr · nv` once `|Ω| ≤ 3.4 σ`, the node is close and that expression is at most
`thr`. -/
private theorem pdeR_leverNormalRow_s_pot_0_aux_absorb (C L N β g σ Ω dn thr x nv : ℝ) (hN : 0 < N)
    (hΩ : |Ω| ≤ 3.4 * σ) (hdn : dn ≤ N ^ (-2 + 9 / 4 * β)) (hdn0 : 0 ≤ dn) (hg : 0 ≤ g)
    (hthr0 : 0 ≤ thr) (hnv : 0 ≤ nv)
    (hx : |x| ≤ C * L * (|Ω| * N ^ (-1 + 4 * β) + N ^ β * g * (N ^ (-1 + 2 * β) + N * dn)) * nv)
    (hthr : C * L * (3.4 * σ * N ^ (-1 + 4 * β) +
      N ^ β * g * (N ^ (-1 + 2 * β) + N ^ (-1 + 9 / 4 * β))) ≤ thr) :
    |x| ≤ thr * nv := by
  have ha : 0 < N ^ (-1 + 4 * β) := Real.rpow_pos_of_pos hN _
  have hc : N * dn ≤ N ^ (-1 + 9 / 4 * β) := by
    have e : N ^ (-1 + 9 / 4 * β) = N * N ^ (-2 + 9 / 4 * β) := by
      rw [show (-1 + 9 / 4 * β : ℝ) = 1 + (-2 + 9 / 4 * β) by ring, Real.rpow_add hN, Real.rpow_one]
    rw [e]; exact mul_le_mul_of_nonneg_left hdn hN.le
  have hA0 : 0 ≤ |Ω| * N ^ (-1 + 4 * β) + N ^ β * g * (N ^ (-1 + 2 * β) + N * dn) := by positivity
  have hAA : |Ω| * N ^ (-1 + 4 * β) + N ^ β * g * (N ^ (-1 + 2 * β) + N * dn) ≤
      3.4 * σ * N ^ (-1 + 4 * β) + N ^ β * g * (N ^ (-1 + 2 * β) + N ^ (-1 + 9 / 4 * β)) := by
    have h1 : |Ω| * N ^ (-1 + 4 * β) ≤ 3.4 * σ * N ^ (-1 + 4 * β) :=
      mul_le_mul_of_nonneg_right hΩ ha.le
    have h2 : N ^ β * g * (N ^ (-1 + 2 * β) + N * dn) ≤
        N ^ β * g * (N ^ (-1 + 2 * β) + N ^ (-1 + 9 / 4 * β)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  rcases le_or_gt 0 (C * L) with hCL | hCL
  · have h1 : C * L * (|Ω| * N ^ (-1 + 4 * β) + N ^ β * g * (N ^ (-1 + 2 * β) + N * dn)) ≤ thr :=
      (mul_le_mul_of_nonneg_left hAA hCL).trans hthr
    exact hx.trans (mul_le_mul_of_nonneg_right h1 hnv)
  · have h1 : C * L * (|Ω| * N ^ (-1 + 4 * β) + N ^ β * g * (N ^ (-1 + 2 * β) + N * dn)) ≤
        0 := by nlinarith
    have h2 : C * L * (|Ω| * N ^ (-1 + 4 * β) + N ^ β * g * (N ^ (-1 + 2 * β) + N * dn)) * nv ≤ 0 :=
      mul_nonpos_iff.2 (Or.inr ⟨h1, hnv⟩)
    have h3 : 0 ≤ thr * nv := mul_nonneg hthr0 hnv
    linarith

/-- The same absorption with `nv = 1`. -/
private theorem pdeR_leverCross_s_pot_0_aux_absorb (C L N β g σ Ω dn thr x : ℝ) (hN : 0 < N)
    (hΩ : |Ω| ≤ 3.4 * σ) (hdn : dn ≤ N ^ (-2 + 9 / 4 * β)) (hdn0 : 0 ≤ dn) (hg : 0 ≤ g)
    (hthr0 : 0 ≤ thr)
    (hx : |x| ≤ C * L * (|Ω| * N ^ (-1 + 4 * β) + N ^ β * g * (N ^ (-1 + 2 * β) + N * dn)))
    (hthr : C * L * (3.4 * σ * N ^ (-1 + 4 * β) +
      N ^ β * g * (N ^ (-1 + 2 * β) + N ^ (-1 + 9 / 4 * β))) ≤ thr) :
    |x| ≤ thr := by
  have h := pdeR_leverNormalRow_s_pot_0_aux_absorb C L N β g σ Ω dn thr x 1 hN hΩ hdn hdn0 hg
      hthr0 zero_le_one
    (by rwa [mul_one]) hthr
  rwa [mul_one] at h

/-- The lever cross row: under the row context and the cross-threshold conditions on `N k`, layer
`k` satisfies `LeverCross` with the jet errors `epsJRing Cε` up to `ts`. -/
theorem pdeR_leverCross
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts k)
    (hk : 1 ≤ k)
    (hkout : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr k ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr k ts)
    (hthrNcr : NcrNthrRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ ≤ T'.pl.N k)
    (hthrNcrAbs : NcrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
          Real.log (T'.pl.N k) ^ NcrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
          (3.4 * T'.pl.sigmaFlat k * T'.pl.N k ^ (-1 + 4 * (T'.pl.P k).β) +
            T'.pl.N k ^ (T'.pl.P k).β * (T'.pl.P k).gauge (max (Cr (T'.pl.P k).β) 0) *
              (T'.pl.N k ^ (-1 + 2 * (T'.pl.P k).β) + T'.pl.N k ^ (-1 + 9 / 4 * (T'.pl.P k).β))) ≤
        T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.gaugeL Cε k * T'.pl.sigmaFlat k * T'.pl.N k ^
          (-(1 / 2 : ℝ)) ∧
      T'.gaugeL Cn k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4)) :
    T'.pl.LeverCross (T'.epsJRing Cε) k ts := by
  classical
  have hSR := h.hyps.state.1
  have hA : T.AgreesUpTo T' k := h.run.1
  have hts : ts ∈ Icc (T.pl.t k) t₁ := h.ts_mem
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  obtain ⟨htk, -, hP, _, -, -, -, _, -⟩ := hsc k le_rfl
  obtain ⟨hβ0, hβ1, -⟩ := hSR.beta_dyadic k k hk le_rfl le_rfl
  have hCg : 0 < Cr (T.pl.P k).β := by
    have h1 := h.hyps.cg _ hβ0 hβ1
    have h2 : 0 < 8 / (T.pl.P k).β := by positivity
    linarith
  have hCg' : 0 ≤ Cr (T'.pl.P k).β := by rw [hP]; exact hCg.le
  have hk0 : k ≠ 0 := by omega
  have hNm : T'.pl.N k = (T'.pl.P k).N := by
    change (if k = 0 then T'.pl.base.N0 else (T'.pl.P k).N) = _; rw [ite_eq_right hk0]
  have hNpos : 0 < (T'.pl.P k).N := (T'.pl.P k).N_pos
  obtain ⟨hpde, hsz⟩ := hkout
  obtain ⟨R, hKin, hAmp, Kc', hRec, -, εr, -, hDress⟩ := hpde
  have hsz' : T'.StageSizesAtRing K hK χ₀ hχ Cr k ts := hsz
  obtain ⟨R', hKin', tv, -, -, hΩeq, -, -, hu', -⟩ := hsz'
  have hκ : 0 < κc := hRec.gauge.kappa.1
  have hcong := layerR_congr_of_isKinOnRing K T' k ts (T'.pl.N (k - 1)) χ₀ R R' hKin hKin'
  have hNprev : 0 < T'.pl.N (k - 1) := (h.burnin hk).1
  have htIn : T'.pl.tIn k ≤ ts := by
    have h1 := h.ramp_in_era hk
    have h2 : T'.pl.tIn k ≤ T'.pl.t k := le_trans (le_add_of_nonneg_right (inv_pos.2 hNprev).le) h1
    rw [htk] at h2; exact h2.trans hts.1
  have hu : ts ∈ Icc (T'.pl.tIn k) ts := ⟨htIn, le_rfl⟩
  have hspec := Classical.choose_spec (Classical.choose_spec
    (Layer.vLayer_nodeCross_ring g K hK Pr (T'.pl.P k).β (max (Cr (T'.pl.P k).β) 0)
      (le_max_right (Cr (T'.pl.P k).β) 0) χ₀ hχ))
  have hRec' : Layer.RecipeHyp (T'.pl.P k) R Kc' (T'.pl.N (k - 1)) (max (Cr (T'.pl.P k).β) 0) := by
    rw [max_eq_left hCg']; exact hRec
  have hthr1 : NcrNthrRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ ≤ (T'.pl.P k).N := by
    rw [← hNm]; exact hthrNcr
  have hβL : T'.betaL k = (T'.pl.P k).β := rfl
  have hdist := ((h.carried ts ⟨hts.1, le_rfl⟩).2.1 k hk le_rfl).dist ts hu
  rw [hβL, hNm] at hdist
  have hgL : T'.gaugeL Cn k ≤ (T'.pl.P k).N ^ ((T'.pl.P k).β / 4) := by
    rw [← hNm]; exact hthrNcrAbs.2
  have hd : ‖-T'.nodeRel k ts‖ ≤ (T'.pl.P k).N ^ (-2 + 9 / 4 * (T'.pl.P k).β) := by
    rw [norm_neg]
    refine hdist.trans ?_
    calc (T'.pl.P k).N ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k
        ≤ (T'.pl.P k).N ^ (-2 + 2 * (T'.pl.P k).β) * (T'.pl.P k).N ^ ((T'.pl.P k).β / 4) :=
          mul_le_mul_of_nonneg_left hgL (Real.rpow_nonneg hNpos.le _)
      _ = (T'.pl.P k).N ^ (-2 + 9 / 4 * (T'.pl.P k).β) := by rw [← Real.rpow_add hNpos]; ring_nf
  have hmain := hspec (T'.pl.P k) rfl hthr1 R Kc' (T'.pl.N (k - 1)) hRec' hAmp ts hu
      (-T'.nodeRel k ts) hd
  obtain ⟨-, hxi, -⟩ := R1primeRowRing_above_s_pot_0_auxKin0 T' k hk ts ts R hKin hu
  have hufun : T'.pl.uL k ts = fun y ↦
      Layer.vLayer K Pr (T'.pl.P k) R (T'.pl.N (k - 1)) χ₀ ts (y - T'.nodeRel k ts) := by
    funext y; rw [hu' ts hu y, ← (hcong ts hu (y - T'.nodeRel k ts)).2.2.1]
  have hfd : fderiv ℝ (T'.pl.uL k ts) 0 =
      fderiv ℝ (Layer.vLayer K Pr (T'.pl.P k) R (T'.pl.N (k - 1)) χ₀ ts) (-T'.nodeRel k ts) := by
    rw [hufun, fderiv_comp_sub, zero_sub]
  have hΩpl : |T'.pl.Omega k ts| ≤ 3.3 * T'.pl.sigmaFlat k := by
    obtain ⟨⟨-, -, hL, -⟩, -⟩ := (h.carried ts ⟨hts.1, le_rfl⟩).1
    exact ((hL k hk le_rfl).1).Omega_le ts hu (by rw [htk]; exact hts.1)
  have hΩid := hΩeq hk ts hu
  rw [← (hcong ts hu 0).2.2.2.2.2.2] at hΩid
  have himu : |(T'.nbg k ts).imu ts| ≤ 1e-7 := R1primeRowRing_above_s_pot_0_aux_imu R hDress hu
  have hσ0 : 0 ≤ T'.pl.sigmaFlat k := Real.sqrt_nonneg _
  have hΩR : |R.Omega (T'.pl.P k).N (Layer.ramp Pr (T'.nbg k ts) (T'.pl.N (k - 1)))
      (T'.pl.P k).thetaSeed ts| ≤
      3.4 * T'.pl.sigmaFlat k := by
    have hsg : |Tower.TowerData.sgnAmp| = 1 := by unfold Tower.TowerData.sgnAmp; norm_num
    have hexp : Real.exp (-(T'.nbg k ts).imu ts) ≥ Real.exp (-1e-7) :=
      Real.exp_le_exp.2 (by linarith [(abs_le.1 himu).2])
    have he0 : 0 < Real.exp (-(T'.nbg k ts).imu ts) := Real.exp_pos _
    have h1 : |T'.pl.Omega k ts| = Real.exp (-(T'.nbg k ts).imu ts) *
        |R.Omega (T'.pl.P k).N (Layer.ramp Pr (T'.nbg k ts) (T'.pl.N (k - 1)))
            (T'.pl.P k).thetaSeed ts| := by
      rw [hΩid, abs_mul, abs_mul, hsg, one_mul, abs_of_pos he0]
    have he7 : (0.99 : ℝ) ≤ Real.exp (-1e-7) := by cega
    nlinarith [abs_nonneg (R.Omega (T'.pl.P k).N (Layer.ramp Pr (T'.nbg k ts) (T'.pl.N (k - 1)))
        (T'.pl.P k).thetaSeed ts), he7]
  unfold Tower.TowerData.LeverCross
  rw [hfd, hxi, ← pdeR_leverCross_s_pot_0_aux_cross (R.xi (T'.pl.P k).N ts) _
    (R.Omega (T'.pl.P k).N (Layer.ramp Pr (T'.nbg k ts) (T'.pl.N (k - 1)))
      (T'.pl.P k).thetaSeed ts)]
  have heps : T'.epsJRing Cε k * T'.pl.sigmaFlat k * T'.pl.N k ^ (-(1 / 2 : ℝ)) =
      T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.gaugeL Cε k * T'.pl.sigmaFlat k * T'.pl.N k ^
        (-(1 / 2 : ℝ)) := by
    unfold Tower.TowerData.epsJRing; rw [ite_eq_right hk0]
  rw [heps]
  have hg0 : 0 ≤ (T'.pl.P k).gauge (max (Cr (T'.pl.P k).β) 0) := by
    unfold Layer.LayerParams.gauge; exact Real.rpow_nonneg (Real.log_nonneg (by
      have := hRec.gauge.N_ge; linarith [Real.add_one_le_exp (1 : ℝ)])) _
  have hthr0 : 0 ≤ T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.gaugeL Cε k * T'.pl.sigmaFlat k *
      T'.pl.N k ^ (-(1 / 2 : ℝ)) := by
    have : 0 ≤ T'.gaugeL Cε k := by
      unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge; exact Real.rpow_nonneg
          (Real.log_nonneg (by
        have := hRec.gauge.N_ge; linarith [Real.add_one_le_exp (1 : ℝ)])) _
    rw [hNm]; positivity
  have hthrA := hthrNcrAbs.1
  rw [hNm] at hthrA hthr0
  rw [hNm]
  exact pdeR_leverCross_s_pot_0_aux_absorb _ _ _ _ _ _ _ _ _ _ hNpos hΩR hd (norm_nonneg _) hg0
      hthr0 hmain hthrA

/-- Adding a multiple of the shear map does not change the normal component `⟨ξ̂, F v⟩`. -/
private theorem pdeR_leverNormalRow_s_pot_0_aux_rowS (ξ : R2) (F : R2 →L[ℝ] R2) (a : ℝ) (v : R2) :
    inner ℝ ((‖ξ‖)⁻¹ • ξ) ((F + a • Layer.shearCLM ξ) v) = inner ℝ ((‖ξ‖)⁻¹ • ξ) (F v) := by
  rw [← BoussinesqBlowup.TowerEstimates.R1primeRow_above_auxCLM ξ]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_add_right, inner_smul_right, Tower.frame2D_facts_aux_inner_self_perp,
      mul_zero, add_zero]

/-- Subtracting a multiple of `ξ̂ ⊗ perp ξ̂` does not change the normal component `⟨ξ̂, F v⟩`. -/
private theorem pdeR_leverNormalRow_s_pot_0_aux_rowS' (ξ : R2) (F : R2 →L[ℝ] R2) (b : ℝ) (v : R2) :
    inner ℝ ((‖ξ‖)⁻¹ • ξ) ((F - b • ContinuousLinearMap.smulRight (innerSL ℝ ((‖ξ‖)⁻¹ • ξ))
      (Layer.perp ((‖ξ‖)⁻¹ • ξ))) v) =
      inner ℝ ((‖ξ‖)⁻¹ • ξ) (F v) := by
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_sub_right, inner_smul_right, Tower.frame2D_facts_aux_inner_self_perp,
      mul_zero, sub_zero]

/-- The lever normal row: the normal component of the parent velocity gradient minus its conjugated
shear part is at most `epsJRing Cε k · N k ^ (-(1 - 6β)) · sigmaFlat k · ‖v‖`. -/
theorem pdeR_leverNormalRow
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts k)
    (hk : 1 ≤ k)
    (hkout : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr k ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr k ts)
    (hthrNnr : NnrNthrRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ ≤ T'.pl.N k)
    (hthrNnrAbs : NnrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
          Real.log (T'.pl.N k) ^ NnrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
          (3.4 * T'.pl.sigmaFlat k * T'.pl.N k ^ (-1 + 4 * (T'.pl.P k).β) +
            T'.pl.N k ^ (T'.pl.P k).β * (T'.pl.P k).gauge (max (Cr (T'.pl.P k).β) 0) *
              (T'.pl.N k ^ (-1 + 2 * (T'.pl.P k).β) + T'.pl.N k ^ (-1 + 9 / 4 * (T'.pl.P k).β))) ≤
        T'.epsJRing Cε k * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β)) * T'.pl.sigmaFlat k ∧
      T'.gaugeL Cn k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4)) :
    ∀ u ∈ Icc (T.pl.t k) ts, ∀ v : R2,
      |inner ℝ ((‖T'.pl.xi k u‖)⁻¹ • T'.pl.xi k u)
          ((fderiv ℝ (T'.pl.uL k u) 0 -
              (T'.conjFactor k u * T'.pl.Omega k u) •
                ContinuousLinearMap.smulRight (innerSL ℝ ((‖T'.pl.xi k u‖)⁻¹ • T'.pl.xi k u))
                  (Layer.perp ((‖T'.pl.xi k u‖)⁻¹ • T'.pl.xi k u))) v)| ≤
        T'.epsJRing Cε k * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β)) * T'.pl.sigmaFlat k * ‖v‖ := by
  classical
  have hSR := h.hyps.state.1
  have hA : T.AgreesUpTo T' k := h.run.1
  have hts : ts ∈ Icc (T.pl.t k) t₁ := h.ts_mem
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  obtain ⟨htk, -, hP, _, -, -, -, _, -⟩ := hsc k le_rfl
  obtain ⟨hβ0, hβ1, -⟩ := hSR.beta_dyadic k k hk le_rfl le_rfl
  have hCg : 0 < Cr (T.pl.P k).β := by
    have h1 := h.hyps.cg _ hβ0 hβ1
    have h2 : 0 < 8 / (T.pl.P k).β := by positivity
    linarith
  have hCg' : 0 ≤ Cr (T'.pl.P k).β := by rw [hP]; exact hCg.le
  have hk0 : k ≠ 0 := by omega
  have hNm : T'.pl.N k = (T'.pl.P k).N := by
    change (if k = 0 then T'.pl.base.N0 else (T'.pl.P k).N) = _; rw [ite_eq_right hk0]
  have hNpos : 0 < (T'.pl.P k).N := (T'.pl.P k).N_pos
  obtain ⟨hpde, hsz⟩ := hkout
  obtain ⟨R, hKin, hAmp, Kc', hRec, -, εr, -, hDress⟩ := hpde
  have hsz' : T'.StageSizesAtRing K hK χ₀ hχ Cr k ts := hsz
  obtain ⟨R', hKin', tv, -, -, hΩeq, -, -, hu', -⟩ := hsz'
  have hκ : 0 < κc := hRec.gauge.kappa.1
  have hcong := layerR_congr_of_isKinOnRing K T' k ts (T'.pl.N (k - 1)) χ₀ R R' hKin hKin'
  have hNprev : 0 < T'.pl.N (k - 1) := (h.burnin hk).1
  have htInk : T'.pl.tIn k ≤ T'.pl.t k :=
    le_trans (le_add_of_nonneg_right (inv_pos.2 hNprev).le) (h.ramp_in_era hk)
  intro u huk v
  have hu : u ∈ Icc (T'.pl.tIn k) ts := ⟨htInk.trans (by rw [htk]; exact huk.1), huk.2⟩
  have hspec := Classical.choose_spec (Classical.choose_spec
    (Layer.vLayer_nodeNormalRow_ring g K hK Pr (T'.pl.P k).β (max (Cr (T'.pl.P k).β) 0)
      (le_max_right (Cr (T'.pl.P k).β) 0) χ₀ hχ))
  have hRec' : Layer.RecipeHyp (T'.pl.P k) R Kc' (T'.pl.N (k - 1)) (max (Cr (T'.pl.P k).β) 0) := by
    rw [max_eq_left hCg']; exact hRec
  have hthr1 : NnrNthrRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ ≤ (T'.pl.P k).N := by
    rw [← hNm]; exact hthrNnr
  have hβL : T'.betaL k = (T'.pl.P k).β := rfl
  have hdist := ((h.carried ts ⟨hts.1, le_rfl⟩).2.1 k hk le_rfl).dist u hu
  rw [hβL, hNm] at hdist
  have hgL : T'.gaugeL Cn k ≤ (T'.pl.P k).N ^ ((T'.pl.P k).β / 4) := by
    rw [← hNm]; exact hthrNnrAbs.2
  have hd : ‖-T'.nodeRel k u‖ ≤ (T'.pl.P k).N ^ (-2 + 9 / 4 * (T'.pl.P k).β) := by
    rw [norm_neg]
    refine hdist.trans ?_
    calc (T'.pl.P k).N ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k
        ≤ (T'.pl.P k).N ^ (-2 + 2 * (T'.pl.P k).β) * (T'.pl.P k).N ^ ((T'.pl.P k).β / 4) :=
          mul_le_mul_of_nonneg_left hgL (Real.rpow_nonneg hNpos.le _)
      _ = (T'.pl.P k).N ^ (-2 + 9 / 4 * (T'.pl.P k).β) := by rw [← Real.rpow_add hNpos]; ring_nf
  have hmain := hspec (T'.pl.P k) rfl hthr1 R Kc' (T'.pl.N (k - 1)) hRec' hAmp u hu
      (-T'.nodeRel k u) hd v
  obtain ⟨-, hxi, -⟩ := R1primeRowRing_above_s_pot_0_auxKin0 T' k hk ts u R hKin hu
  have hufun : T'.pl.uL k u = fun y ↦
      Layer.vLayer K Pr (T'.pl.P k) R (T'.pl.N (k - 1)) χ₀ u (y - T'.nodeRel k u) := by
    funext y; rw [hu' u hu y, ← (hcong u hu (y - T'.nodeRel k u)).2.2.1]
  have hfd : fderiv ℝ (T'.pl.uL k u) 0 =
      fderiv ℝ (Layer.vLayer K Pr (T'.pl.P k) R (T'.pl.N (k - 1)) χ₀ u) (-T'.nodeRel k u) := by
    rw [hufun, fderiv_comp_sub, zero_sub]
  have hΩpl : |T'.pl.Omega k u| ≤ 3.3 * T'.pl.sigmaFlat k := by
    obtain ⟨⟨-, -, hL, -⟩, -⟩ := (h.carried ts ⟨hts.1, le_rfl⟩).1
    exact ((hL k hk le_rfl).1).Omega_le u hu (by rw [htk]; exact huk.1)
  have hΩid := hΩeq hk u hu
  rw [← (hcong u hu 0).2.2.2.2.2.2] at hΩid
  have himu : |(T'.nbg k ts).imu u| ≤ 1e-7 := R1primeRowRing_above_s_pot_0_aux_imu R hDress hu
  have hσ0 : 0 ≤ T'.pl.sigmaFlat k := Real.sqrt_nonneg _
  have hΩR : |R.Omega (T'.pl.P k).N (Layer.ramp Pr (T'.nbg k ts) (T'.pl.N (k - 1)))
      (T'.pl.P k).thetaSeed u| ≤
      3.4 * T'.pl.sigmaFlat k := by
    have hsg : |Tower.TowerData.sgnAmp| = 1 := by unfold Tower.TowerData.sgnAmp; norm_num
    have hexp : Real.exp (-(T'.nbg k ts).imu u) ≥ Real.exp (-1e-7) :=
      Real.exp_le_exp.2 (by linarith [(abs_le.1 himu).2])
    have he0 : 0 < Real.exp (-(T'.nbg k ts).imu u) := Real.exp_pos _
    have h1 : |T'.pl.Omega k u| = Real.exp (-(T'.nbg k ts).imu u) *
        |R.Omega (T'.pl.P k).N (Layer.ramp Pr (T'.nbg k ts) (T'.pl.N (k - 1)))
            (T'.pl.P k).thetaSeed u| := by
      rw [hΩid, abs_mul, abs_mul, hsg, one_mul, abs_of_pos he0]
    have he7 : (0.99 : ℝ) ≤ Real.exp (-1e-7) := by cega
    nlinarith [abs_nonneg (R.Omega (T'.pl.P k).N (Layer.ramp Pr (T'.nbg k ts) (T'.pl.N (k - 1)))
        (T'.pl.P k).thetaSeed u), he7]
  rw [pdeR_leverNormalRow_s_pot_0_aux_rowS', hfd, hxi]
  rw [pdeR_leverNormalRow_s_pot_0_aux_rowS] at hmain
  have heps : T'.epsJRing Cε k * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β)) * T'.pl.sigmaFlat k =
      T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.gaugeL Cε k * T'.pl.N k ^
        (-(1 - 6 * (T'.pl.P k).β)) * T'.pl.sigmaFlat k := by
    unfold Tower.TowerData.epsJRing; rw [ite_eq_right hk0]
  rw [heps]
  have hg0 : 0 ≤ (T'.pl.P k).gauge (max (Cr (T'.pl.P k).β) 0) := by
    unfold Layer.LayerParams.gauge; exact Real.rpow_nonneg (Real.log_nonneg (by
      have := hRec.gauge.N_ge; linarith [Real.add_one_le_exp (1 : ℝ)])) _
  have hthr0 : 0 ≤ T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.gaugeL Cε k * T'.pl.N k ^
      (-(1 - 6 * (T'.pl.P k).β)) * T'.pl.sigmaFlat k := by
    have : 0 ≤ T'.gaugeL Cε k := by
      unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge; exact Real.rpow_nonneg
          (Real.log_nonneg (by
        have := hRec.gauge.N_ge; linarith [Real.add_one_le_exp (1 : ℝ)])) _
    rw [hNm]; positivity
  have hthrA := hthrNnrAbs.1
  have heps2 : T'.epsJRing Cε k * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β)) * T'.pl.sigmaFlat k =
      T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.gaugeL Cε k * T'.pl.N k ^
        (-(1 - 6 * (T'.pl.P k).β)) * T'.pl.sigmaFlat k := heps
  rw [heps2] at hthrA
  rw [hNm] at hthrA hthr0
  rw [hNm]
  exact pdeR_leverNormalRow_s_pot_0_aux_absorb _ _ _ _ _ _ _ _ _ _ _ hNpos hΩR hd (norm_nonneg _)
      hg0 hthr0 (norm_nonneg v) hmain hthrA

/-- If the parent shear vanishes at `t k`, it stays zero on the free window before the manoeuvre
start. -/
theorem lever_shear_zero_window_ring
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts k)
    (hk : 1 ≤ k)
    (hkout : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr k ts)
    (hexc : ∀ t' ∈ Icc (T.pl.t k) ts, t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0)
    (hΩ0 : T'.pl.Omega k (T.pl.t k) = 0) :
    ∀ u ∈ Ico (T.pl.t k) (min ts (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0 := by
  have hrun := h.run
  have hts := h.ts_mem
  have hκ := h.hyps.kpos
  have hSR := h.hyps.state.1
  have hrun' := hrun
  obtain ⟨hag, -, -, -, ht0D, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hrun'
  have hagree := Tower.WindowKit.child_sweep_band_aux_agree T.pl T'.pl k hag.pl hSR.t_mono
  have htkm1 : T.pl.t (k - 1) < T.pl.t k :=
    hSR.t_mono (show k - 1 ∈ {i : ℕ | i ≤ k} by change k - 1 ≤ k; omega) (show k ∈
      {i : ℕ | i ≤ k} by
      change k ≤ k; exact le_rfl) (by omega)
  have htInk : T'.pl.tIn k = T.pl.t (k - 1) := by
    change T'.pl.t (k - 1) = _; exact (hagree (k - 1) (by omega)).2.2.2.2.2
  have htInle : T'.pl.tIn k ≤ T.pl.t k := by rw [htInk]; exact htkm1.le
  obtain ⟨R, hKR, -, Kc', hRH, -⟩ := hkout
  have hwf := hRH.wf
  have hμ := K2_amp_ode_ring_aux_mu_cont T' k ts hwf
  have hprop := Layer.Rtil_prop R hμ
  have hJ : Icc (T'.nbg k ts).tIn (T'.nbg k ts).τ = Icc (T'.pl.tIn k) ts := rfl
  have hsJ : T'.pl.tIn k ∈ Icc (T'.pl.tIn k) ts := ⟨le_rfl, htInle.trans hts.1⟩
  have hReq : ∀ s ∈ Icc (T'.pl.tIn k) ts, R.Rtil s (T'.pl.tIn k) = T'.pl.Rhat k s (T'.pl.tIn k) :=
    fun s hs ↦ hKR.Rtil_eq (T'.pl.tIn k) hsJ s hs
  have hode : ∀ t ∈ Icc (T'.pl.tIn k) ts, HasDerivWithinAt (T'.pl.whatD k)
      ((T'.nbg k ts).sigma κc * R.bc t * T'.pl.growth k t) (Icc (T'.pl.tIn k) ts) t := by
    intro t ht
    have heqn := hprop.eqn (T'.pl.tIn k) (by rw [hJ]; exact hsJ) t (by rw [hJ]; exact ht)
    rw [hJ] at heqn
    have h1 : HasDerivWithinAt (fun τ ↦ T'.pl.Rhat k τ (T'.pl.tIn k))
        ((((T'.nbg k ts).sigma κc • ampGen (R.ac t) (R.bc t)).comp (T'.pl.Rhat k t (T'.pl.tIn k))))
          (Icc (T'.pl.tIn k) ts) t := by
      rw [← hReq t ht]
      exact heqn.congr_of_mem (fun τ hτ ↦ (hReq τ hτ).symm) ht
    have hvec : HasDerivWithinAt (fun τ ↦ T'.pl.Rhat k τ (T'.pl.tIn k) (e 0))
        ((((T'.nbg k ts).sigma κc • ampGen (R.ac t) (R.bc t)).comp
          (T'.pl.Rhat k t (T'.pl.tIn k))) (e 0))
        (Icc (T'.pl.tIn k) ts) t := by
      simpa using h1.clm_apply (hasDerivWithinAt_const t _ (e 0))
    have h2 := Tower.hasDerivWithinAt_apply_coord hvec 1
    refine h2.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (ampGen_opNorm_apply_aux _ _ _).2, mul_assoc]
    rfl
  set S := min ts (T'.pl.manStart (k + 1)) with hSdef
  have hSts : S ≤ ts := min_le_left _ _
  have hbc0 : ∀ t ∈ Icc (T.pl.t k) S, R.bc t = 0 := by
    intro t ht
    have htJ : t ∈ Icc (T'.pl.tIn k) ts := ⟨htInle.trans ht.1, ht.2.trans hSts⟩
    have hx : T'.pl.xiN k t = Layer.xiN R.Xt t := hKR.xiN_eq t htJ
    have h0 : T'.pl.xiN k t 0 = 0 :=
      Tower.WindowKit.lever_shear_zero_on_window_aux_vertical _
        (hexc t ⟨ht.1, ht.2.trans hSts⟩ (ht.2.trans (min_le_right _ _)))
    have hb0 : R.b0 t = 0 := by
      change Layer.xiN R.Xt t 0 = 0
      rw [← hx]; exact h0
    have hex := (hKR.exact t (by rw [hJ]; exact htJ)).2
    rw [hb0, mul_zero] at hex
    have hb : R.bd t = 0 := by
      have : R.b t = 0 := by nlinarith
      exact this
    change R.bd t * Real.exp (-(T'.nbg k ts).imu t) = 0
    rw [hb, zero_mul]
  have hWc : ContinuousOn (T'.pl.whatD k) (Icc (T.pl.t k) S) :=
    fun t ht ↦ ((hode t ⟨htInle.trans ht.1, ht.2.trans hSts⟩).continuousWithinAt).mono
      (Icc_subset_Icc htInle hSts)
  have hW : ∀ t ∈ Icc (T.pl.t k) S, T'.pl.whatD k t = T'.pl.whatD k (T.pl.t k) :=
    constant_of_has_deriv_right_zero hWc (fun x hx ↦ by
      have hd := hode x ⟨htInle.trans hx.1, hx.2.le.trans hSts⟩
      rw [hbc0 x ⟨hx.1, hx.2.le⟩, mul_zero, zero_mul] at hd
      exact hd.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hx.2)
        (Icc_subset_Icc (htInle.trans hx.1) hSts)))
  have hN : T'.pl.N (k - 1) = T.pl.N (k - 1) := (hagree (k - 1) (by omega)).2.1
  have hNpos : 0 < T.pl.N (k - 1) := by
    unfold Tower.TowerData.N; split_ifs
    · exact T.pl.base.N0_pos
    · exact Real.exp_pos _
  have hramp : ∀ t, T.pl.t k ≤ t → T'.pl.ramp k t = 1 := by
    intro t ht
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    have hre := hSR.ramp_end k hk le_rfl
    have hre' : (T.pl.N (k - 1))⁻¹ ≤ t - T'.pl.tIn k := by
      rw [htInk]; have : T.pl.tIn k = T.pl.t (k - 1) := rfl; rw [this] at hre; linarith
    rw [hN]
    calc (1 : ℝ) = T.pl.N (k - 1) * (T.pl.N (k - 1))⁻¹ := by rw [mul_inv_cancel₀ hNpos.ne']
      _ ≤ T.pl.N (k - 1) * (t - T'.pl.tIn k) := mul_le_mul_of_nonneg_left hre' hNpos.le
  intro u hu
  have huS : u ∈ Icc (T.pl.t k) S := ⟨hu.1, hu.2.le⟩
  have hk0 : k ≠ 0 := by omega
  unfold Tower.TowerData.Omega at hΩ0 ⊢
  rw [ite_eq_right hk0] at hΩ0 ⊢
  rw [hramp u hu.1, hW u huS]
  rw [hramp (T.pl.t k) le_rfl] at hΩ0
  exact hΩ0

end Rows

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)

/-- The effective buoyancy `kappaC` of a node background at time `u` does not depend on its end time
and equals `2 GamFlat m u (nodeRel m u) / (r₀ + (node m u) 1)³`. -/
theorem manR_laws_aux_kread (T' : TowerData g κc Pr) (m : ℕ) (τ u : ℝ)
    (hl : T'.pl.tIn m ≤ u) (hu : u ≤ τ) :
    (T'.nbg m τ).kappaC u = (T'.nbg m u).kappaC u ∧
    (T'.nbg m τ).kappaC u = 2 * T'.GamFlat m u (T'.nodeRel m u) / (g.r₀ + (T'.node m u) 1) ^ 3 := by
  have hcl : max (min u τ) (T'.pl.tIn m) = u := by rw [min_eq_left hu, max_eq_left hl]
  have h1 : (T'.nbg m τ).kappaC u =
      2 * T'.GamFlat m u (T'.nodeRel m u) / (g.r₀ + (T'.node m u) 1) ^ 3 := by
    have hG : (T'.nbg m τ).GamC u = T'.GamFlat m u (T'.nodeRel m u) := by
      change T'.GamFlat m (min u τ) (T'.nodeRel m (max (min u τ) (T'.pl.tIn m)) + 0) = _
      rw [hcl, min_eq_left hu, add_zero]
    have hxc : (T'.nbg m τ).xc u = T'.node m u := by
      change T'.node m (max (min u τ) (T'.pl.tIn m)) + (u - max (min u τ) (T'.pl.tIn m)) •
          _ = T'.node m u
      rw [hcl, sub_self, zero_smul, add_zero]
    have hrc : (T'.nbg m τ).rc u = g.r₀ + (T'.node m u) 1 := by
      change g.r₀ + ((T'.nbg m τ).xc u) 1 = _
      rw [hxc]
    change 2 * (T'.nbg m τ).GamC u / (T'.nbg m τ).rc u ^ 3 = _
    rw [hG, hrc]
  refine ⟨?_, h1⟩
  rw [h1, (pdeR_row4_interval_form_s_asm_2_aux_kc_read T' m u hl).2.2]

/-- For a well-formed node background, the fields `D u` and `G u` are `C¹` in time. -/
theorem manR_laws_aux_smoothDG (T' : TowerData g κc Pr) (m : ℕ) (t₁ : ℝ)
    (hwf : (T'.nbg m t₁).WellFormed) :
    ContDiffOn ℝ 1 (fun u ↦ (T'.nbg m u).D u) (Icc (T'.pl.tIn m) t₁) ∧
    ContDiffOn ℝ 1 (fun u ↦ (T'.nbg m u).G u) (Icc (T'.pl.tIn m) t₁) := by
  set B := T'.nbg m t₁
  have hIcc : Icc B.tIn B.τ = Icc (T'.pl.tIn m) t₁ := rfl
  set V : Set R2 := {x | -(3 * g.r₀ / 4) < x 1}
  have hVo : IsOpen V := isOpen_lt continuous_const (by fun_prop)
  have hsub : Icc B.tIn B.τ ×ˢ V ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ Layer.halfPlaneN g (B.xc z.1)} := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨ht, ?_⟩
    change 0 < g.radN (B.xc t) x
    have hn := hwf.node_ok t ht
    have h1 : |B.xc t 1| ≤ ‖B.xc t‖ := by
      have := PiLp.norm_apply_le (B.xc t) 1; rwa [Real.norm_eq_abs] at this
    simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply]
    have := g.R₀_le; have := g.r₀_pos; have := (abs_le.mp (h1.trans hn)).1
    have hx' : -(3 * g.r₀ / 4) < x 1 := hx
    linarith
  have h0V : (0 : R2) ∈ V := by
    change -(3 * g.r₀ / 4) < (0 : R2) 1
    have := g.r₀_pos; simp; linarith
  have hmap : MapsTo (fun u : ℝ ↦ ((u, (0 : R2)) : ℝ × R2)) (Icc B.tIn B.τ) (Icc B.tIn B.τ ×ˢ V) :=
    fun u hu ↦ ⟨hu, h0V⟩
  have hφ : ContDiff ℝ ∞ (fun u : ℝ ↦ ((u, (0 : R2)) : ℝ × R2)) := contDiff_id.prodMk contDiff_const
  constructor
  · have hsm := hwf.smoothU.mono hsub
    have hj := (EulerBlowup.Kit.fderiv_slice_contDiffOn_open B.U B.tIn B.τ hwf.tIn_lt V hVo hsm).2
    have hF : ContDiffOn ℝ ∞ (fun u ↦ fderiv ℝ (B.U u) 0) (Icc B.tIn B.τ) :=
      hj.comp hφ.contDiffOn hmap
    rw [← hIcc]
    refine (hF.of_le (by simp)).congr fun u hu ↦ ?_
    change (T'.nbg m u).D u = fderiv ℝ (B.U u) 0
    rw [← (K0c_nbg_clamp T' m t₁ u hu.2).1]; rfl
  · have hsm := hwf.smoothTh.mono hsub
    have hj := (EulerBlowup.Kit.fderiv_slice_contDiffOn_open B.Th B.tIn B.τ hwf.tIn_lt V hVo hsm).2
    have hF : ContDiffOn ℝ ∞ (fun u ↦ fderiv ℝ (B.Th u) 0) (Icc B.tIn B.τ) :=
      hj.comp hφ.contDiffOn hmap
    have hG : ContDiffOn ℝ ∞ (fun u ↦ B.G u) (Icc B.tIn B.τ) := by
      change ContDiffOn ℝ ∞ (fun u ↦ (pd 0 (B.Th u) 0) • e 0 + (pd 1 (B.Th u) 0) • e 1)
          (Icc B.tIn B.τ)
      simp only [pd]
      exact ((hF.clm_apply contDiffOn_const).smul contDiffOn_const).add
        ((hF.clm_apply contDiffOn_const).smul contDiffOn_const)
    rw [← hIcc]
    refine (hG.of_le (by simp)).congr fun u hu ↦ ?_
    show (T'.nbg m u).G u = B.G u
    rw [← (K0c_nbg_clamp T' m t₁ u hu.2).2]

/-- The coefficients `ac`, `bc` of a kinematic recipe are continuous on the life of the layer. -/
theorem manR_laws_aux_coefCont (T' : TowerData g κc Pr) (m : ℕ) (hm : 1 ≤ m) (hκ : 0 < κc) (τ : ℝ)
    (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m τ)) (hK : T'.IsKinOnRing m τ R)
    (hwf : (T'.nbg m τ).WellFormed) :
    ContinuousOn R.ac (Icc (T'.pl.tIn m) τ) ∧ ContinuousOn R.bc (Icc (T'.pl.tIn m) τ) := by
  have hIcc : Icc (T'.nbg m τ).tIn (T'.nbg m τ).τ = Icc (T'.pl.tIn m) τ := rfl
  have hμ := K2_amp_ode_ring_aux_mu_cont T' m τ hwf
  have himu : ContinuousOn (T'.nbg m τ).imu (Icc (T'.pl.tIn m) τ) := fun u _ ↦ by
    have h := Layer.Rtil_prop_aux_imu (T'.nbg m τ) (by rw [hIcc]; exact hμ) u
    rw [hIcc] at h
    exact h.continuousWithinAt
  obtain ⟨hξc, -, -, -, -, -⟩ := K3_reduced_continuity_ring T' m hm τ R hK hwf hμ
  obtain ⟨-, -, hxi0⟩ := K1_xiN_transport_ring T' m τ R hK hwf
  have hxeq : ∀ u ∈ Icc (T'.pl.tIn m) τ, Layer.xiN R.Xt u = T'.pl.xiN m u :=
    fun u hu ↦ (hK.xiN_eq u hu).symm
  have hGc : ContinuousOn (fun u ↦ (T'.nbg m τ).G u) (Icc (T'.pl.tIn m) τ) := by
    refine (manR_laws_aux_smoothDG T' m τ hwf).2.continuousOn.congr fun u hu ↦ ?_
    exact (K0c_nbg_clamp T' m τ u hu.2).2
  set V : Set R2 := {x | -(3 * g.r₀ / 4) < x 1}
  have hsub : Icc (T'.nbg m τ).tIn (T'.nbg m τ).τ ×ˢ V ⊆
      {z : ℝ × R2 | z.1 ∈ Icc (T'.nbg m τ).tIn (T'.nbg m τ).τ ∧
        z.2 ∈ Layer.halfPlaneN g ((T'.nbg m τ).xc z.1)} := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨ht, ?_⟩
    change 0 < g.radN ((T'.nbg m τ).xc t) x
    have hn := hwf.node_ok t ht
    have h1 : |(T'.nbg m τ).xc t 1| ≤ ‖(T'.nbg m τ).xc t‖ := by
      have := PiLp.norm_apply_le ((T'.nbg m τ).xc t) 1; rwa [Real.norm_eq_abs] at this
    simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply]
    have := g.R₀_le; have := g.r₀_pos; have := (abs_le.mp (h1.trans hn)).1
    have hx' : -(3 * g.r₀ / 4) < x 1 := hx
    linarith
  have h0V : (0 : R2) ∈ V := by
    change -(3 * g.r₀ / 4) < (0 : R2) 1
    have := g.r₀_pos; simp; linarith
  have hmap : MapsTo (fun u : ℝ ↦ ((u, (0 : R2)) : ℝ × R2)) (Icc (T'.nbg m τ).tIn (T'.nbg m τ).τ)
      (Icc (T'.nbg m τ).tIn (T'.nbg m τ).τ ×ˢ V) := fun u hu ↦ ⟨hu, h0V⟩
  have hφ : Continuous (fun u : ℝ ↦ ((u, (0 : R2)) : ℝ × R2)) :=
    continuous_id.prodMk continuous_const
  have hTh0 : ContinuousOn (fun u ↦ (T'.nbg m τ).Th u 0) (Icc (T'.pl.tIn m) τ) := by
    have h := (hwf.smoothTh.mono hsub).continuousOn.comp hφ.continuousOn hmap
    rw [hIcc] at h; exact h
  have hrc : ContinuousOn (T'.nbg m τ).rc (Icc (T'.pl.tIn m) τ) := by
    have hxc : ContinuousOn (T'.nbg m τ).xc (Icc (T'.pl.tIn m) τ) := by
      have h := hwf.smoothxc.continuousOn; rw [hIcc] at h; exact h
    have hproj1 : Continuous (fun v : R2 ↦ v 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
    change ContinuousOn (fun t ↦ g.r₀ + ((T'.nbg m τ).xc t) 1) (Icc (T'.pl.tIn m) τ)
    exact continuousOn_const.add (hproj1.comp_continuousOn hxc)
  have hrc0 : ∀ u ∈ Icc (T'.pl.tIn m) τ, (T'.nbg m τ).rc u ^ 3 ≠ 0 := fun u hu ↦
    pow_ne_zero 3 (conjFactor_eq_exp_imu_s_cyl_7_aux_rad_pos g _
      (hwf.node_ok u (by rw [hIcc]; exact hu))).ne'
  have hκC : ContinuousOn (T'.nbg m τ).kappaC (Icc (T'.pl.tIn m) τ) := by
    change ContinuousOn (fun t ↦ 2 * (T'.nbg m τ).GamC t / (T'.nbg m τ).rc t ^ 3)
        (Icc (T'.pl.tIn m) τ)
    exact (continuousOn_const.mul hTh0).div (hrc.pow 3) hrc0
  have ha0 : ContinuousOn R.a0 (Icc (T'.pl.tIn m) τ) := by
    change ContinuousOn (fun t ↦
        -(inner ℝ (perp (Layer.xiN R.Xt t)) ((T'.nbg m τ).G t)) /
        (‖Layer.xiN R.Xt t‖ ^ 2 * (T'.nbg m τ).Aflat)) (Icc (T'.pl.tIn m) τ)
    have hξ' : ContinuousOn (fun t ↦ Layer.xiN R.Xt t) (Icc (T'.pl.tIn m) τ) := hξc.congr hxeq
    have hnum : ContinuousOn (fun t ↦ -(inner ℝ (perp (Layer.xiN R.Xt t)) ((T'.nbg m τ).G t)))
        (Icc (T'.pl.tIn m) τ) :=
      ((Tower.frame2D_facts_aux_perp_continuous.comp_continuousOn hξ').inner hGc).neg
    by_cases hA : (T'.nbg m τ).Aflat = 0
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun t _ ↦ ?_
      simp [hA]
    · exact hnum.div ((hξ'.norm.pow 2).mul continuousOn_const) fun t ht ↦
        mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (by rw [hxeq t ht]; exact hxi0 t ht))) hA
  have hb0 : ContinuousOn R.b0 (Icc (T'.pl.tIn m) τ) := by
    change ContinuousOn (fun t ↦ Layer.xiN R.Xt t 0) (Icc (T'.pl.tIn m) τ)
    exact ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous.comp_continuousOn hξc).congr
      fun t ht ↦ by simp [hxeq t ht]
  have had : ContinuousOn R.ad (Icc (T'.pl.tIn m) τ) :=
    ha0.congr fun t ht ↦ (hK.exact t (by rw [hIcc]; exact ht)).1
  have hbd : ContinuousOn R.bd (Icc (T'.pl.tIn m) τ) := by
    refine ((hκC.mul hb0).div_const κc).congr fun t ht ↦ ?_
    have h := (hK.exact t (by rw [hIcc]; exact ht)).2
    change R.bd t = (T'.nbg m τ).kappaC t * R.b0 t / κc
    rw [eq_div_iff hκ.ne', mul_comm]
    exact h
  exact ⟨had.mul himu.rexp, hbd.mul himu.neg.rexp⟩

/-- Continuity of the run along the step: the gradient amplitudes, the wave vector norms and the
growths of the layers are continuous on `[tk, t₁]`, given continuity of the frames and kinematic
recipes for every layer. -/
theorem theoremHR_chain_at_aux_cont {Tr : TowerData g κc Pr} {kk : ℕ} {tk t₁ : ℝ}
    (ht0 : 0 ≤ tk) (htin : ∀ m, m ≤ kk + 1 → Tr.pl.tIn m ≤ tk)
    (hsmooth : ContDiffOn ℝ ∞ Tr.pl.ψ (Icc 0 t₁))
    (hkc : ∀ m, 1 ≤ m → m ≤ kk + 1 →
      ContinuousOn (fun p : ℝ × ℝ ↦ Tr.pl.Phi m p.1 p.2)
        (Icc (Tr.pl.tIn m) t₁ ×ˢ Icc (Tr.pl.tIn m) t₁) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ Tr.pl.Rhat m p.1 p.2)
        (Icc (Tr.pl.tIn m) t₁ ×ˢ Icc (Tr.pl.tIn m) t₁))
    (hkin : ∀ m, 1 ≤ m → m ≤ kk + 1 → ∃ R : Layer.NodeRecipeKin κc (Tr.pl.P m).M (Tr.nbg m t₁),
      Tr.IsKinOnRing m t₁ R) :
    (∀ m, m ≤ kk + 1 → ContinuousOn (Tr.pl.Agrad m) (Icc tk t₁) ∧
      ContinuousOn (fun u ↦ ‖Tr.pl.xi m u‖) (Icc tk t₁)) ∧
    (∀ m, 1 ≤ m → m ≤ kk + 1 → ContinuousOn (Tr.pl.growth m) (Icc tk t₁)) := by
  have hsub : Icc tk t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc ht0 le_rfl
  have hψc : ContinuousOn Tr.pl.ψ (Icc tk t₁) := hsmooth.continuousOn.mono hsub
  have hxiN : ∀ m, m ≤ kk + 1 → ContinuousOn (Tr.pl.xiN m) (Icc tk t₁) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have heq : Tr.pl.xiN 0 = fun s ↦ frameE2 (Tr.pl.ψ s) := by
        funext s; simp [Tower.TowerData.xiN]
      rw [heq]
      unfold frameE2
      exact ((Real.continuous_sin.comp_continuousOn hψc).neg.smul continuousOn_const).add
        ((Real.continuous_cos.comp_continuousOn hψc).smul continuousOn_const)
    · obtain ⟨R, hR⟩ := hkin m hpos hm
      have hsubm : Icc tk t₁ ⊆ Icc (Tr.pl.tIn m) t₁ := Icc_subset_Icc (htin m (by omega)) le_rfl
      have hXc : ContinuousOn R.Xt (Icc (Tr.pl.tIn m) t₁) :=
        fun s hs ↦ (R.phase.solves s hs).continuousWithinAt
      have hlin : ContinuousOn (fun s ↦ Analysis.Poly.linVec (R.Xt s)) (Icc (Tr.pl.tIn m) t₁) := by
        have h1 : Continuous (fun G : Analysis.Poly (Tr.pl.P m).M ↦ Analysis.Poly.linVec G) :=
          Evolution.reg_uFrPres_pkg_aux_linVec_cont (Tr.pl.P m).M
        exact h1.comp_continuousOn hXc
      refine (hlin.mono hsubm).congr fun s hs ↦ ?_
      rw [hR.xiN_eq s (hsubm hs)]; rfl
  have hGW : ∀ m, 1 ≤ m → m ≤ kk + 1 → ContinuousOn (Tr.pl.growth m) (Icc tk t₁) := by
    intro m hm1 hm
    obtain ⟨-, hRc⟩ := hkc m hm1 hm
    have htin' : Tr.pl.tIn m ≤ tk := htin m (by omega)
    have hmaps : MapsTo (fun t : ℝ ↦ (t, Tr.pl.tIn m)) (Icc tk t₁)
        (Icc (Tr.pl.tIn m) t₁ ×ˢ Icc (Tr.pl.tIn m) t₁) :=
      fun t ht ↦ ⟨⟨htin'.trans ht.1, ht.2⟩, ⟨le_rfl, htin'.trans (ht.1.trans ht.2)⟩⟩
    have hsl : ContinuousOn (fun t ↦ Tr.pl.Rhat m t (Tr.pl.tIn m)) (Icc tk t₁) :=
      hRc.comp (continuousOn_id.prodMk continuousOn_const) hmaps
    have hv : ContinuousOn (fun t ↦ Tr.pl.Rhat m t (Tr.pl.tIn m) (e 0)) (Icc tk t₁) :=
      (ContinuousLinearMap.apply ℝ R2 (e 0)).continuous.comp_continuousOn hsl
    exact (continuous_apply 0).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn hv)
  have hramp : ∀ m, ContinuousOn (Tr.pl.ramp m) (Icc tk t₁) := fun m ↦
    (Pr.hw.smooth.continuous.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hTheta : ∀ m, m ≤ kk + 1 → ContinuousOn (Tr.pl.Theta m) (Icc tk t₁) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; have : Tr.pl.Theta 0 = fun _ ↦
          Tr.pl.base.Theta0 := by funext s; simp [Tower.TowerData.Theta]
      rw [this]; exact continuousOn_const
    · have heq : Tr.pl.Theta m = fun s ↦
          Tower.TowerData.sgnAmp * (Tr.pl.ramp m s * (Tr.pl.P m).thetaSeed * Tr.pl.growth m s) := by
        funext s; simp [Tower.TowerData.Theta, Nat.pos_iff_ne_zero.1 hpos]
      rw [heq]
      exact continuousOn_const.mul
          ((((hramp m).mul continuousOn_const)).mul (hGW m hpos (by omega)))
  have hxi : ∀ m, m ≤ kk + 1 → ContinuousOn (fun u ↦ ‖Tr.pl.xi m u‖) (Icc tk t₁) := fun m hm ↦ by
    change ContinuousOn (fun u ↦ ‖Tr.pl.N m • Tr.pl.xiN m u‖) (Icc tk t₁)
    exact ((hxiN m hm).const_smul (Tr.pl.N m)).norm
  refine ⟨fun m hm ↦ ⟨?_, hxi m hm⟩, hGW⟩
  change ContinuousOn (fun u ↦ |Tr.pl.Theta m u| * ‖Tr.pl.xi m u‖) (Icc tk t₁)
  exact ContinuousOn.mul (continuous_abs.comp_continuousOn (hTheta m hm)) (hxi m hm)

end Chain
end Tower
end EulerBlowup.Ring
