/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Evolution.PDE.Rows.NodeSeparation

/-!
# The row hypotheses and the node row

We prove row 11 for the node of a growing layer (`row11_Lnode_ring`) and bound the support of the
layers of a stage (`layer_tsupport_ring`). The constants, the stage sizes and the hypotheses of
the rows (`StageSizesAtRing`, `RowAnteRing`, `BackgroundGaugeRowsRing`, `R1primeRowRing`) are in
`EulerBlowup.Evolution.PDE.Rows.RowHypotheses`, and the separation of consecutive nodes in
`EulerBlowup.Evolution.PDE.Rows.NodeSeparation`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- Absorbing constants into the gauge: `c X^k ≤ L^(ke + 1)` for `c ≤ L` and `1 ≤ X ≤ L^e`. -/
private theorem row11_Lnode_ring_s_unq_2_aux_absorb (c k L X e : ℝ) (hk : 0 ≤ k)
    (hL : 1 ≤ L) (hcL : c ≤ L)
    (hX1 : 1 ≤ X) (hX : X ≤ L ^ e) : c * X ^ k ≤ L ^ (k * e + 1) := by
  have hL0 : 0 < L := by linarith
  have h1 : X ^ k ≤ (L ^ e) ^ k := Real.rpow_le_rpow (by linarith) hX hk
  rw [← Real.rpow_mul hL0.le] at h1
  calc c * X ^ k ≤ L * L ^ (e * k) := mul_le_mul hcL h1 (Real.rpow_nonneg (by linarith) _) hL0.le
    _ = L ^ (k * e + 1) := by rw [Real.rpow_add hL0, Real.rpow_one, mul_comm L, mul_comm e k]

set_option maxHeartbeats 800000 in
-- 579044 heartbeats: 49 `linarith`, 14 `simp`, 3 `nlinarith`; 437-line proof, 60-line statement
/-- Row 11 for the node of a growing layer: under the row hypotheses, a landed layer `m` whose node
stays near the centre until the next insertion and whose next node stays close satisfies the node
bounds `Lnode` from its insertion to `s`. -/
theorem row11_Lnode_ring (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∀ (Cr Cd : ℝ → ℝ), ∃ E₁ : ℝ → ℝ, ∀ Cgh : ℝ → ℝ, (∀ β, 0 < β → β ≤ 1 / 80 → E₁ β ≤ Cgh β) →
    ∃ thr : ℝ → ℝ, ∀ (T : Tower.TowerData g κc Pr) (Cg Cε : ℝ → ℝ) (k m : ℕ), 1 ≤ m →
    m + 1 ≤ k + 1 →
    ∀ (s : ℝ), T.pl.tIn m ≤ s →
    T.pl.tIn m ≤ T.pl.tIn (m + 1) → 0 ≤ T.pl.tIn (m + 1) →
    (0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80) → thr (T.pl.P m).β ≤ T.pl.N m →
    thr (T.pl.P (m + 1)).β ≤ T.pl.N (m + 1) →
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
      T.Lnode Cgh m (T.pl.tIn m) s) := by
  intro Cr Cd
  refine ⟨fun β ↦ Tower.driftK * (3 * |Cr β| + |Cd β| + |CshRingOf g K hK Pr β (Cr β) χ₀ hχ| + 4) +
      (|CshRingOf g K hK Pr β (Cr β) χ₀ hχ| + |Cr β| + 4) + (|Cd β| + 1), ?_⟩
  intro Cgh hE
  have hkpos : 0 < Tower.driftK :=
    (Classical.choose_spec (Classical.choose_spec Tower.node_separation_le)).2.1
  have hcpos : 0 < Tower.driftC :=
    (Classical.choose_spec (Classical.choose_spec Tower.node_separation_le)).1
  refine ⟨fun β ↦ if hb : 0 < β then
      max (max (Real.exp (max 3 (max |CshRingOf g K hK Pr β (Cr β) χ₀ hχ| (2 * Tower.driftC + 2))))
          (2 / g.r₀ + 1))
        (max (Classical.choose (Layer.polylog_absorb (2 * Tower.driftC)
            (Tower.driftK * (3 * |Cr β| + |Cd β| +
              |CshRingOf g K hK Pr β (Cr β) χ₀ hχ| + 4)) (β / 4)
              (by positivity)))
          (Classical.choose (Layer.polylog_absorb 2 (Cd β) (β / 4) (by positivity))))
    else 0, ?_⟩
  intro T Cg Cε k m hm hmk s hs htin h0 hβ hthr _hthr' _ _ _hGq1 R hkin hRH hdress hxiT hsz hH2 hcvR
      hV hcont9 hNK _ _ hdat
    hpark hlen hGA hled hpre hchild
  have hm0 : m ≠ 0 := by omega
  simp only [dite_eq_left hβ.1] at hthr
  set Csh : ℝ := CshRingOf g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ with hCsh
  set Cbig : ℝ := 3 * |Cr (T.pl.P m).β| + |Cd (T.pl.P m).β| + |Csh| + 4 with hCbig
  set Cg3 : ℝ → ℝ := fun β ↦ 3 * |Cr β| + |Cd β| + 2 with hCg3
  have hCbig0 : 0 ≤ Cbig := by rw [hCbig]; positivity
  have hNm : T.pl.N m = (T.pl.P m).N := by simp [Tower.TowerData.N, hm0]
  obtain ⟨hNe, hG1, hσ0, hσN, hψ0, hψ1, hσle, hψ0le, hψ1le⟩ := hGA
  have hNpos : 0 < T.pl.N m := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hthrA := ((le_max_left _ _).trans (le_max_left _ _)).trans hthr
  have hthrR : 2 / g.r₀ + 1 ≤ T.pl.N m := ((le_max_right _ _).trans (le_max_left _ _)).trans hthr
  have hthrB := ((le_max_left _ _).trans (le_max_right _ _)).trans hthr
  have hthrC := ((le_max_right _ _).trans (le_max_right _ _)).trans hthr
  have hlog : max 3 (max |Csh| (2 * Tower.driftC + 2)) ≤ Real.log (T.pl.N m) := by
    have h := Real.log_le_log (Real.exp_pos _) hthrA
    rwa [Real.log_exp] at h
  have hL2 : 3 ≤ Real.log (T.pl.N m) := (le_max_left _ _).trans hlog
  have hL1 : 1 ≤ Real.log (T.pl.N m) := by linarith
  have hLC : |Csh| ≤ Real.log (T.pl.N m) := ((le_max_left _ _).trans (le_max_right _ _)).trans hlog
  have hLc : 2 * Tower.driftC + 2 ≤ Real.log (T.pl.N m) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlog
  have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hpoly1 : 2 * Tower.driftC * Real.log (T.pl.N m) ^ (Tower.driftK * Cbig) ≤
      T.pl.N m ^ ((T.pl.P m).β / 4) :=
    Classical.choose_spec (Layer.polylog_absorb (2 * Tower.driftC) (Tower.driftK * Cbig)
      ((T.pl.P m).β / 4)
      (by linarith [hβ.1])) _ hthrB
  have hpoly2 : 2 * Real.log (T.pl.N m) ^ (Cd (T.pl.P m).β) ≤ T.pl.N m ^ ((T.pl.P m).β / 4) :=
    Classical.choose_spec (Layer.polylog_absorb 2 (Cd (T.pl.P m).β) ((T.pl.P m).β / 4)
      (by linarith [hβ.1])) _ hthrC
  have hGr : T.gaugeL Cr m = Real.log (T.pl.N m) ^ (Cr (T.pl.P m).β) := by
    simp [Tower.TowerData.gaugeL, Layer.LayerParams.gauge, hNm]
  have hGh : T.gaugeL Cgh m = Real.log (T.pl.N m) ^ (Cgh (T.pl.P m).β) := by
    simp [Tower.TowerData.gaugeL, Layer.LayerParams.gauge, hNm]
  have hG3 : T.gaugeL Cg3 m =
      Real.log (T.pl.N m) ^ (3 * |Cr (T.pl.P m).β| + |Cd (T.pl.P m).β| + 2) := by
    simp [Tower.TowerData.gaugeL, Layer.LayerParams.gauge, hNm, hCg3]
  have hGd : T.gaugeL Cd m = Real.log (T.pl.N m) ^ (Cd (T.pl.P m).β) := by
    simp [Tower.TowerData.gaugeL, Layer.LayerParams.gauge, hNm]
  have hE' := hE (T.pl.P m).β hβ.1 hβ.2
  dsimp only at hE'
  have hG0 : 0 ≤ T.gaugeL Cr m := by linarith
  have hGh0 : 0 ≤ T.gaugeL Cgh m := by rw [hGh]; exact Real.rpow_nonneg (by linarith) _
  have hmonoL : ∀ a b : ℝ, a ≤ b → Real.log (T.pl.N m) ^ a ≤ Real.log (T.pl.N m) ^ b :=
    fun a b hab ↦ Real.rpow_le_rpow_of_exponent_le hL1 hab
  set A : ℝ := |Csh * Real.log (T.pl.N m) ^ Csh| + 3 with hA
  have hA2 : 3 ≤ A := by rw [hA]; linarith [abs_nonneg (Csh * Real.log (T.pl.N m) ^ Csh)]
  have hAabs : |Csh * Real.log (T.pl.N m) ^ Csh| ≤ A := by rw [hA]; linarith
  have hAle : A ≤ Real.log (T.pl.N m) ^ (|Csh| + 2) := by
    have h1 : |Csh * Real.log (T.pl.N m) ^ Csh| ≤ Real.log (T.pl.N m) ^ (|Csh| + 1) := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
          Real.rpow_add_one (by linarith), mul_comm]
      exact mul_le_mul (hmonoL _ _ (le_abs_self _)) hLC (abs_nonneg _)
          (Real.rpow_nonneg (by linarith) _)
    have h2 : (3 : ℝ) ≤ Real.log (T.pl.N m) ^ (|Csh| + 1) := by
      calc (3 : ℝ) ≤ Real.log (T.pl.N m) := hL2
        _ = Real.log (T.pl.N m) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := hmonoL _ _ (by linarith [abs_nonneg Csh])
    calc A = |Csh * Real.log (T.pl.N m) ^ Csh| + 3 := hA
      _ ≤ 2 * Real.log (T.pl.N m) ^ (|Csh| + 1) := by linarith
      _ ≤ Real.log (T.pl.N m) * Real.log (T.pl.N m) ^ (|Csh| + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
      _ = Real.log (T.pl.N m) ^ (|Csh| + 2) := by
          rw [show |Csh| + 2 = (|Csh| + 1) + 1 by ring,
              Real.rpow_add_one (by linarith) (|Csh| + 1), mul_comm]
  have hL2sq : (8 : ℝ) ≤ Real.log (T.pl.N m) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ):ℝ) by norm_num, Real.rpow_natCast]; nlinarith [hL2]
  have hL2sq9 : (9 : ℝ) ≤ Real.log (T.pl.N m) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ):ℝ) by norm_num, Real.rpow_natCast]; nlinarith [hL2]
  have hG31 : T.gaugeL Cr m ≤ T.gaugeL Cg3 m := by
    rw [hGr, hG3]; exact hmonoL _ _
        (by linarith [le_abs_self (Cr (T.pl.P m).β), abs_nonneg (Cd (T.pl.P m).β),
             abs_nonneg (Cr (T.pl.P m).β)])
  have hGd1 : T.gaugeL Cd m ≤ T.gaugeL Cg3 m := by
    rw [hGd, hG3]; exact hmonoL _ _
        (by linarith [le_abs_self (Cd (T.pl.P m).β), abs_nonneg (Cr (T.pl.P m).β)])
  have hG38 : 8 * T.gaugeL Cr m ^ 3 ≤ T.gaugeL Cg3 m := by
    have h1 : T.gaugeL Cr m ^ 3 ≤ Real.log (T.pl.N m) ^ (3 * |Cr (T.pl.P m).β|) := by
      rw [hGr, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      exact hmonoL _ _ (by push_cast; nlinarith [le_abs_self (Cr (T.pl.P m).β)])
    rw [hG3, show 3 * |Cr (T.pl.P m).β| + |Cd (T.pl.P m).β| + 2 =
        (3 * |Cr (T.pl.P m).β| + |Cd (T.pl.P m).β|) + 2 by ring,
      Real.rpow_add (by linarith)]
    have h2 : Real.log (T.pl.N m) ^ (3 * |Cr (T.pl.P m).β|) ≤
        Real.log (T.pl.N m) ^ (3 * |Cr (T.pl.P m).β| + |Cd (T.pl.P m).β|) :=
      hmonoL _ _ (by linarith [abs_nonneg (Cd (T.pl.P m).β)])
    have h0 : 0 ≤ Real.log (T.pl.N m) ^ (3 * |Cr (T.pl.P m).β| + |Cd (T.pl.P m).β|) :=
      Real.rpow_nonneg (by linarith) _
    calc 8 * T.gaugeL Cr m ^ 3 ≤ Real.log (T.pl.N m) ^ (2 : ℝ) * Real.log (T.pl.N m) ^
          (3 * |Cr (T.pl.P m).β| + |Cd (T.pl.P m).β|) :=
          mul_le_mul hL2sq (h1.trans h2) (pow_nonneg hG0 3) (Real.rpow_nonneg (by linarith) _)
      _ = _ := mul_comm _ _
  have hG3_1 : 1 ≤ T.gaugeL Cg3 m := hG1.trans hG31
  have hNβ0 : 0 ≤ T.pl.N m ^ ((T.pl.P m).β / 2) := Real.rpow_nonneg hNpos.le _
  have h9G : 9 * T.gaugeL Cr m ≤ T.gaugeL Cg3 m := by
    have hL0 : 0 ≤ Real.log (T.pl.N m) := by linarith
    rw [hGr, hG3, show 3 * |Cr (T.pl.P m).β| + |Cd (T.pl.P m).β| + 2 =
        (3 * |Cr (T.pl.P m).β| + |Cd (T.pl.P m).β|) + 2 by ring,
      Real.rpow_add (by linarith)]
    have h1 : Real.log (T.pl.N m) ^ (Cr (T.pl.P m).β) ≤
        Real.log (T.pl.N m) ^ (3 * |Cr (T.pl.P m).β| + |Cd (T.pl.P m).β|) :=
      hmonoL _ _
        (by linarith [le_abs_self (Cr (T.pl.P m).β), abs_nonneg (Cr (T.pl.P m).β),
             abs_nonneg (Cd (T.pl.P m).β)])
    calc 9 * Real.log (T.pl.N m) ^ (Cr (T.pl.P m).β)
        ≤ Real.log (T.pl.N m) ^ (2 : ℝ) * Real.log (T.pl.N m) ^
          (3 * |Cr (T.pl.P m).β| + |Cd (T.pl.P m).β|) := by
          exact mul_le_mul hL2sq9 h1 (Real.rpow_nonneg hL0 _) (Real.rpow_nonneg hL0 _)
      _ = _ := mul_comm _ _
  have hσle3 : T.pl.sigmaFlat m ≤ T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cg3 m := by
    have hG23 : T.gaugeL Cr m ^ 2 ≤ T.gaugeL Cr m ^ 3 := by
      calc T.gaugeL Cr m ^ 2 = T.gaugeL Cr m ^ 2 * 1 := by ring
        _ ≤ T.gaugeL Cr m ^ 2 * T.gaugeL Cr m := mul_le_mul_of_nonneg_left hG1 (sq_nonneg _)
        _ = T.gaugeL Cr m ^ 3 := by ring
    have h68 : 6 * T.gaugeL Cr m ^ 2 ≤ T.gaugeL Cg3 m := by
      linarith [hG38, hG23, sq_nonneg (T.gaugeL Cr m)]
    linarith [hσle, mul_le_mul_of_nonneg_left h68 hNβ0, mul_nonneg hNβ0 (sq_nonneg (T.gaugeL Cr m))]
  have hψ0le3 : (T.pl.psi0 m)⁻¹ ≤ T.gaugeL Cg3 m := hψ0le.trans hG31
  have hψ1le3 : (T.pl.psi0 (m + 1))⁻¹ ≤ T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cg3 m :=
    hψ1le.trans (mul_le_mul_of_nonneg_left hG31 hNβ0)
  have hV3 : ∀ u ∈ Icc (T.pl.tIn m) s,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
      DifferentiableAt ℝ (T.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.Vlt m u)) x‖ ≤ T.gaugeL Cg3 m := by
    intro u hu x hx
    obtain ⟨d1, d2, -, d4⟩ := hV u hu x hx
    exact ⟨d1, d2, d4.trans hG38⟩
  have hGAle : T.gaugeL Cg3 m * A ≤ Real.log (T.pl.N m) ^ Cbig := by
    have hL0 : 0 ≤ Real.log (T.pl.N m) := by linarith
    calc T.gaugeL Cg3 m * A =
          Real.log (T.pl.N m) ^ (3 * |Cr (T.pl.P m).β| + |Cd (T.pl.P m).β| + 2) * A := by rw [hG3]
      _ ≤ Real.log (T.pl.N m) ^ (3 * |Cr (T.pl.P m).β| + |Cd (T.pl.P m).β| + 2) *
          Real.log (T.pl.N m) ^ (|Csh| + 2) :=
          mul_le_mul_of_nonneg_left hAle (Real.rpow_nonneg hL0 _)
      _ = Real.log (T.pl.N m) ^ Cbig := by
          rw [← Real.rpow_add (by linarith), hCbig]; ring_nf
  have hGA1 : 1 ≤ T.gaugeL Cg3 m * A := one_le_mul_of_one_le_of_one_le hG3_1 (by linarith)
  have hQle : Tower.driftC * (T.gaugeL Cg3 m * A) ^ Tower.driftK ≤ T.gaugeL Cgh m := by
    have h := row11_Lnode_ring_s_unq_2_aux_absorb Tower.driftC Tower.driftK (Real.log (T.pl.N m))
        (T.gaugeL Cg3 m * A) Cbig
      hkpos.le hL1 (by linarith) hGA1 hGAle
    rw [hGh]
    exact h.trans (hmonoL _ _
        (by rw [hCbig]; linarith [abs_nonneg Csh, abs_nonneg (Cr (T.pl.P m).β),
             abs_nonneg (Cd (T.pl.P m).β)]))
  have hQlog : Tower.driftC * (T.gaugeL Cg3 m * A) ^ Tower.driftK * Real.log (T.pl.N m) ≤
      T.gaugeL Cgh m := by
    have h := row11_Lnode_ring_s_unq_2_aux_absorb Tower.driftC Tower.driftK (Real.log (T.pl.N m))
        (T.gaugeL Cg3 m * A) Cbig
      hkpos.le hL1 (by linarith) hGA1 hGAle
    rw [hGh]
    calc Tower.driftC * (T.gaugeL Cg3 m * A) ^ Tower.driftK * Real.log (T.pl.N m)
        ≤ Real.log (T.pl.N m) ^ (Tower.driftK * Cbig + 1) * Real.log (T.pl.N m) :=
          mul_le_mul_of_nonneg_right h (by linarith)
      _ = Real.log (T.pl.N m) ^ (Tower.driftK * Cbig + 1 + 1) :=
        (Real.rpow_add_one (by linarith) _).symm
      _ ≤ _ :=
        hmonoL _ _
            (by rw [hCbig]; linarith [abs_nonneg Csh, abs_nonneg (Cr (T.pl.P m).β),
                 abs_nonneg (Cd (T.pl.P m).β)])
  obtain ⟨R'', hkin'', tv, hSO, hσ'', hΩ'', _, _, huL, hsmooth''⟩ := hsz
  have hera : ∀ u ∈ Icc (T.pl.tIn m) s, u ∈ Icc (T.nbg m s).tIn (T.nbg m s).τ := fun u hu ↦ hu
  have hxiN : ∀ u ∈ Icc (T.pl.tIn m) s, R''.xiN u = T.pl.xiN m u :=
    fun u hu ↦ (hkin''.xiN_eq u hu).symm
  have hv : ∀ u ∈ Icc (T.pl.tIn m) s,
      T.vNode m u = Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0 := by
    intro u hu
    unfold Tower.TowerData.vNode
    rw [huL u hu, sub_self]
  have hxiHat : ∀ u ∈ Icc (T.pl.tIn m) s,
      T.xiHat m u = (‖R''.xi (T.pl.N m) u‖)⁻¹ • R''.xi (T.pl.N m) u := by
    intro u hu
    unfold Tower.TowerData.xiHat Tower.TowerData.Nprime
    rw [Tower.TowerData.xi, Layer.NodeRecipeKin.xi, hxiN u hu]
  have hvn0 : T.pl.t m ≤ s → ∀ u ∈ Icc (T.pl.tIn m) s,
      |inner ℝ ((‖R''.xi (T.pl.N m) u‖)⁻¹ • R''.xi (T.pl.N m) u)
          (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0)| ≤
        Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
          (-2 + (T.pl.P m).β / 2) := by
    intro hT u hu
    have h2 :=
      hSO.node_vel_normal u (hera u hu) 0
          (by rw [norm_zero]; exact Real.rpow_nonneg (Real.exp_pos _).le _)
    rw [hσ'' hT, ← hNm] at h2
    exact h2
  have hsite : T.pl.t m ≤ s → ∀ u ∈ Icc (T.pl.tIn m) s,
      ‖Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0‖ ≤
        Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
          (-2 + 3 * (T.pl.P m).β / 2) := by
    intro hT u hu
    have h1 := hSO.site_vel u (hera u hu)
    rw [hσ'' hT, ← hNm] at h1
    exact h1
  have hσ0' : 0 ≤ T.pl.sigmaFlat m := hσ0.le
  have hCA : Csh * Real.log (T.pl.N m) ^ Csh ≤ T.gaugeL Cgh m := by
    refine ((le_abs_self _).trans hAabs).trans ?_
    calc A ≤ Real.log (T.pl.N m) ^ (|Csh| + 2) := hAle
      _ ≤ _ := by
          rw [hGh]; refine hmonoL _ _ ?_
          have : 0 ≤ Tower.driftK * Cbig := mul_nonneg hkpos.le hCbig0
          rw [hCbig] at this
          linarith [abs_nonneg (Cr (T.pl.P m).β), abs_nonneg (Cd (T.pl.P m).β)]
  have hvel : T.pl.t m ≤ s → ∀ u ∈ Icc (T.pl.tIn m) s,
      ‖T.vNode m u‖ ≤ T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 3 / 2 * T.betaL m) * T.gaugeL Cgh m := by
    intro hT u hu
    rw [hv u hu]
    calc _ ≤ Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
          (-2 + 3 * (T.pl.P m).β / 2) := hsite hT u hu
      _ = (Csh * Real.log (T.pl.N m) ^ Csh) *
          (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 3 / 2 * T.betaL m)) := by
          simp only [Tower.TowerData.betaL]; ring_nf
      _ ≤ T.gaugeL Cgh m * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 3 / 2 * T.betaL m)) :=
          mul_le_mul_of_nonneg_right hCA (mul_nonneg hσ0' (Real.rpow_nonneg hNpos.le _))
      _ = _ := by ring
  have hveln : T.pl.t m ≤ s → ∀ u ∈ Icc (T.pl.tIn m) s, |inner ℝ (T.xiHat m u) (T.vNode m u)| ≤
      T.pl.sigmaFlat m * T.pl.N m ^ (-2 + T.betaL m / 2) * T.gaugeL Cgh m := by
    intro hT u hu
    rw [hv u hu, hxiHat u hu]
    calc _ ≤ Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
          (-2 + (T.pl.P m).β / 2) := hvn0 hT u hu
      _ = (Csh * Real.log (T.pl.N m) ^ Csh) *
          (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + T.betaL m / 2)) := by
          cas
      _ ≤ T.gaugeL Cgh m * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + T.betaL m / 2)) :=
          mul_le_mul_of_nonneg_right hCA (mul_nonneg hσ0' (Real.rpow_nonneg hNpos.le _))
      _ = _ := by ring
  have hveln' : T.pl.t m ≤ s → ∀ u ∈ Icc (T.pl.tIn m) s, |inner ℝ (T.xiHat m u) (T.vNode m u)| ≤
      T.pl.sigmaFlat m * T.pl.N m ^ (-2 + T.betaL m) * T.gaugeL Cgh m := by
    intro hT u hu
    refine (hveln hT u hu).trans ?_
    have hexp : T.pl.N m ^ (-2 + T.betaL m / 2) ≤ T.pl.N m ^ (-2 + T.betaL m) := by
      simp only [Tower.TowerData.betaL]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ.1])
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hσ0') hGh0
  have hsepAll : ∀ u ∈ Icc (T.pl.tIn m) s, T.pl.tIn (m + 1) ≤ u →
      ‖T.sepVec m u‖ ≤ Tower.driftC * (T.gaugeL Cg3 m * A) ^ Tower.driftK * T.pl.N m ^
        (-2 + 2 * (T.pl.P m).β) ∧
      ‖T.sepVec m u‖ ≤ T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cgh m ∧
      T.Nprime m u * |T.sepPerp m u| ≤ T.pl.N m ^ (-1 + 3 / 2 * T.betaL m) * T.gaugeL Cgh m := by
    intro u hu hau
    have ha : T.pl.tIn (m + 1) ≤ s := hau.trans hu.2
    obtain ⟨hd1, hd2⟩ := hdat ha
    obtain ⟨hΩi, hΛi, hΛle, hαi, hαc, hαle, heold⟩ := hled ha
    obtain ⟨Kc, hRH'⟩ := hRH
    have hmk' : m + 1 ≤ k + 1 := hmk
    have hcv0 : ContinuousOn (fun u ↦ Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u 0)
        (Icc (T.pl.tIn (m + 1)) s) := by
      have hcongr := layerR_congr_of_isKinOnRing K T m s (T.pl.N (m - 1)) χ₀ R R'' hkin hkin''
      refine (hcvR.mono (Icc_subset_Icc_left htin)).congr (fun u hu ↦ ?_)
      exact ((hcongr u ⟨htin.trans hu.1, hu.2⟩ 0).2.2.1).symm
    have hNsmall : (T.pl.N m)⁻¹ ≤ g.r₀ / 2 := by
      rw [inv_le_comm₀ hNpos (by linarith [g.r₀_pos])]
      have : (g.r₀ / 2)⁻¹ = 2 / g.r₀ := by rw [inv_div]
      linarith [this ▸ hthrR]
    obtain ⟨hcδv', hcw, hcD, hΩc, hdiffv⟩ :=
      row11_Lnode_ring_s_unq_2_aux_cont K χ₀ T m s hNK hmk' R'' hs htin h0 hβ.2 hN1
      hNsmall hRH'.wf (fun u hu ↦ (hsmooth'' u hu).2.2) huL
    have hE0 : 0 ≤ max (∑ j ∈ Finset.range (m + 1), T.epsJRing Cε j * T.pl.sigmaFlat j) 0 :=
      le_max_right _ _
    have hΩabs : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s,
        |R''.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
            (T.pl.P m).thetaSeed u| ≤
            3 * |T.pl.Omega m u| := by
      intro u hu
      have hu' : u ∈ Icc (T.pl.tIn m) s := ⟨htin.trans hu.1, hu.2⟩
      obtain ⟨εr, -, hD⟩ := hdress
      have hμi : |(T.nbg m s).imu u| ≤ 1e-7 := R1primeRowRing_above_s_pot_0_aux_imu _ hD hu'
      have hsgn : |Tower.TowerData.sgnAmp| = 1 := by norm_num [Tower.TowerData.sgnAmp]
      refine row11_Lnode_ring_s_unq_2_aux_conj _ _ _ hμi (abs_nonneg _) ?_
      exact Or.inl (by rw [hΩ'' hm u hu', abs_mul, abs_mul, hsgn, one_mul, Real.abs_exp])
    have hresid : ∀ u ∈ Icc (T.pl.tIn (m + 1)) s, ∀ δ : R2, ‖δ‖ ≤
        T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) →
        DifferentiableAt ℝ (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u) δ ∧
        ‖fderiv ℝ (Layer.vLayer K Pr (T.pl.P m) R'' (T.pl.N (m - 1)) χ₀ u) δ +
            R''.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
              (T.pl.P m).thetaSeed u •
              Layer.shearCLM (T.pl.xi m u)‖ ≤
          Csh * Real.log (T.pl.N m) ^ Csh * T.pl.sigmaFlat m * T.pl.N m ^
            (-(3 * (T.pl.P m).β / 2)) := by
      intro u hu δ hδ
      refine ⟨hdiffv u hu δ hδ, ?_⟩
      have h := hSO.node_resid_shear u ⟨hpark.trans hu.1, hu.2⟩ δ (by rwa [← hNm])
      have hxi : R''.xi (T.pl.P m).N u = T.pl.xi m u := by
        rw [Layer.NodeRecipeKin.xi, ← hNm, hxiN u ⟨htin.trans hu.1, hu.2⟩, Tower.TowerData.xi]
      rw [hxi, hσ'' (hpark.trans ha)] at h
      convert h using 3; simp [hNm, hCsh]
    have heold : (s - T.pl.tIn (m + 1)) * max (∑ j ∈ Finset.range (m + 1),
        T.epsJRing Cε j * T.pl.sigmaFlat j) 0 ≤ 1e-6 := by
      have h1 := heold; rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      rcases le_or_gt 0 (∑ j ∈ Finset.range (m + 1),
          T.epsJRing Cε j * T.pl.sigmaFlat j) with hp | hn
      · rwa [max_eq_left hp]
      · rw [max_eq_right hn.le, mul_zero]; norm_num
    have hdat9 : ‖T.sepVec m (T.pl.tIn (m + 1))‖ ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) / 2 := by
      have he : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.pl.N m ^ ((T.pl.P m).β / 4) =
          T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := by rw [← Real.rpow_add hNpos]; congr 1; ring
      have hN0 : 0 ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) := Real.rpow_nonneg hNpos.le _
      calc ‖T.sepVec m (T.pl.tIn (m + 1))‖ ≤
            T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cd m := hd1
        _ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * (T.pl.N m ^ ((T.pl.P m).β / 4) / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hN0
        _ = _ := by rw [← mul_div_assoc, he]
    have hthr2 : 2 * (Tower.driftC * (T.gaugeL Cg3 m * A) ^ Tower.driftK) ≤
        T.pl.N m ^ ((T.pl.P m).β / 4) := by
      have h1 : (T.gaugeL Cg3 m * A) ^ Tower.driftK ≤ (Real.log (T.pl.N m) ^ Cbig) ^ Tower.driftK :=
        Real.rpow_le_rpow (by linarith) hGAle hkpos.le
      rw [← Real.rpow_mul (by linarith)] at h1
      calc 2 * (Tower.driftC * (T.gaugeL Cg3 m * A) ^ Tower.driftK)
          ≤ 2 * (Tower.driftC * Real.log (T.pl.N m) ^ (Cbig * Tower.driftK)) := by
            have := mul_le_mul_of_nonneg_left h1 hcpos.le; linarith
        _ = 2 * Tower.driftC * Real.log (T.pl.N m) ^ (Tower.driftK * Cbig) := by
          rw [mul_comm Cbig]; ring
        _ ≤ _ := hpoly1
    have hboot := row11_Lnode_ring_s_unq_2_aux_boot K χ₀ T m s Cg3 Csh A
      (fun u ↦ R''.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed u) R''
      ha htin h0 hlen hβ hNe hG3_1 hσ0 hσN hψ0 hψ1 hσle3 hψ0le3 hψ1le3 hA2 hAabs
        (hvn0 (hpark.trans ha)) (hsite (hpark.trans ha))
      hresid hxiN huL hxiT hH2 hV3 hNK hmk'
      hcont9 ⟨hd1.trans (mul_le_mul_of_nonneg_left hGd1 (Real.rpow_nonneg hNpos.le _)),
        hd2.trans (mul_le_mul_of_nonneg_left hGd1 (Real.rpow_nonneg hNpos.le _))⟩ hΩi hΛi hΛle hαi
          hαc hαle hE0 heold
      hcv0 hcw hcD hΩc hΩabs hcδv' hthr2 hdat9 u ⟨hau, hu.2⟩
    obtain ⟨hb1, hb2⟩ := hboot
    have hNe1 : 0 ≤ T.pl.N m ^ (-1 + 3 / 2 * (T.pl.P m).β) := Real.rpow_nonneg hNpos.le _
    have hNe2 : 0 ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) := Real.rpow_nonneg hNpos.le _
    have hnle : ‖T.sepVec m u‖ ≤ |T.sepPerp m u| + |T.sepPar m u| := by
      have hst := (hH2 s ⟨hs, le_rfl⟩).2 u hu
      have hξ0 : T.pl.xi m u ≠ 0 := by
        have hp : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T.pl.N m := by positivity
        exact norm_pos_iff.1 (lt_of_lt_of_le hp hst.1)
      have hu1 : ‖(‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ0)]
      have hdec := row11_Lnode_ring_s_cyl_0_aux_decomp ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u)
          (T.sepVec m u) hu1
      have e1 : T.sepPerp m u = inner ℝ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u) (T.sepVec m u) := rfl
      have e2 : T.sepPar m u = inner ℝ (Frame.rotJ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u))
          (T.sepVec m u) := rfl
      have hJ1 : ‖Frame.rotJ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u)‖ = 1 := by
        rw [(row11_Lnode_ring_s_cyl_0_aux_J (fun _ ↦ (‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u)
            (fun _ ↦ (0 : R2)) 0 0
          (fun t _ ↦ hasDerivWithinAt_const _ _ _)).2.2.1, hu1]
      have a1 : ‖T.sepPerp m u • ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u)‖ = |T.sepPerp m u| := by
        rw [norm_smul, hu1, mul_one, Real.norm_eq_abs]
      have a2 : ‖T.sepPar m u • Frame.rotJ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u)‖ = |T.sepPar m u| := by
        rw [norm_smul, hJ1, mul_one, Real.norm_eq_abs]
      calc ‖T.sepVec m u‖ = ‖T.sepPerp m u • ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u) +
            T.sepPar m u • Frame.rotJ ((‖T.pl.xi m u‖)⁻¹ • T.pl.xi m u)‖ := by
              rw [e1, e2]; exact congrArg _ hdec
        _ ≤ _ := norm_add_le _ _
        _ = |T.sepPerp m u| + |T.sepPar m u| := by rw [a1, a2]
    refine ⟨hnle.trans hb2, ?_, ?_⟩
    · simp only [Tower.TowerData.betaL]
      calc ‖T.sepVec m u‖ ≤ |T.sepPerp m u| + |T.sepPar m u| := hnle
        _ ≤ Tower.driftC * (T.gaugeL Cg3 m * A) ^ Tower.driftK * T.pl.N m ^
            (-2 + 2 * (T.pl.P m).β) := hb2
        _ ≤ T.gaugeL Cgh m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) :=
          mul_le_mul_of_nonneg_right hQle hNe2
        _ = _ := mul_comm _ _
    · simp only [Tower.TowerData.betaL]
      calc T.Nprime m u * |T.sepPerp m u|
          ≤ Tower.driftC * (T.gaugeL Cg3 m * A) ^ Tower.driftK * T.pl.N m ^
            (-1 + 3 / 2 * (T.pl.P m).β) := hb1
        _ ≤ T.gaugeL Cgh m * T.pl.N m ^ (-1 + 3 / 2 * (T.pl.P m).β) :=
          mul_le_mul_of_nonneg_right hQle hNe1
        _ = _ := mul_comm _ _
  have hGdh : T.gaugeL Cd m ≤ T.gaugeL Cgh m := by
    have h0 : 0 ≤ Tower.driftK * Cbig := mul_nonneg hkpos.le hCbig0
    rw [hCbig] at h0
    rw [hGd, hGh]
    exact hmonoL _ _
        (by linarith [le_abs_self (Cd (T.pl.P m).β), abs_nonneg (Cr (T.pl.P m).β), abs_nonneg Csh,
             mul_nonneg hkpos.le hCbig0])
  have hCgh1 : (1 : ℝ) ≤ Cgh (T.pl.P m).β := by
    have h0 : 0 ≤ Tower.driftK * Cbig := mul_nonneg hkpos.le hCbig0
    rw [hCbig] at h0
    linarith [abs_nonneg (Cd (T.pl.P m).β), abs_nonneg (Cr (T.pl.P m).β), abs_nonneg Csh,
        mul_nonneg hkpos.le hCbig0]
  have hGh3 : 3 ≤ T.gaugeL Cgh m := by
    rw [hGh]
    calc (3 : ℝ) ≤ Real.log (T.pl.N m) := hL2
      _ = Real.log (T.pl.N m) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := hmonoL _ _ hCgh1
  have hNe2 : 0 ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) := Real.rpow_nonneg hNpos.le _
  have hQ0 : 0 ≤ Tower.driftC * (T.gaugeL Cg3 m * A) ^ Tower.driftK :=
    mul_nonneg hcpos.le (Real.rpow_nonneg (by linarith [hGA1]) _)
  have hdistAll : ∀ u ∈ Icc (T.pl.tIn m) s, ‖T.nodeRel m u‖ ≤
      T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cgh m := by
    intro u hu
    simp only [Tower.TowerData.betaL]
    rcases le_or_gt (T.pl.tIn (m + 1)) u with hau | hua
    · have hrel : T.nodeRel m u = T.nodeRel (m + 1) u - T.sepVec m u := by
        unfold Tower.TowerData.nodeRel Tower.TowerData.sepVec; abel
      have h1 : ‖T.nodeRel (m + 1) u‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) := by
        have h := hchild u ⟨hau, hu.2⟩; simpa only [Tower.TowerData.betaL] using h
      have h2 := (hsepAll u hu hau).1
      have hroom : 1 + Tower.driftC * (T.gaugeL Cg3 m * A) ^ Tower.driftK ≤ T.gaugeL Cgh m := by
        have h3 : Tower.driftC * (T.gaugeL Cg3 m * A) ^ Tower.driftK * 3 ≤
            Tower.driftC * (T.gaugeL Cg3 m * A) ^ Tower.driftK * Real.log (T.pl.N m) :=
              mul_le_mul_of_nonneg_left hL2 hQ0
        linarith [h3, hQlog, hGh3, hQ0]
      calc ‖T.nodeRel m u‖ = ‖T.nodeRel (m + 1) u - T.sepVec m u‖ := by rw [hrel]
        _ ≤ ‖T.nodeRel (m + 1) u‖ + ‖T.sepVec m u‖ := norm_sub_le _ _
        _ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) +
              Tower.driftC * (T.gaugeL Cg3 m * A) ^ Tower.driftK * T.pl.N m ^
                (-2 + 2 * (T.pl.P m).β) :=
                add_le_add h1 h2
        _ = T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) *
            (1 + Tower.driftC * (T.gaugeL Cg3 m * A) ^ Tower.driftK) := by ring
        _ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cgh m :=
          mul_le_mul_of_nonneg_left hroom hNe2
    · have h := hpre u ⟨hu.1, hua.le⟩
      simp only [Tower.TowerData.betaL] at h
      exact h.trans (mul_le_mul_of_nonneg_left hGdh hNe2)
  exact ⟨hvel, hveln', hveln, fun u hu hau ↦ (hsepAll u hu hau).2.2,
    fun u hu hau ↦ (hsepAll u hu hau).2.1, hdistAll⟩

/-- With the node within `R₀/2`, the swirl and vorticity of layer `i` are supported in the closed
ball of radius `R₀`. -/
private theorem layer_tsupport_ring_s_cyl_7_aux_sizes {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (hχR : tsupport χ₀ ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2))
    (T : Tower.TowerData g κc Pr) (Cr : ℝ → ℝ) (i : ℕ) (s : ℝ)
    (hsz : T.StageSizesAtRing K hK χ₀ hχ Cr i s)
    (hℓ : (T.pl.P i).gammaStar * (T.pl.P i).ell ≤ g.R₀ / 2)
    (u : ℝ) (hu : u ∈ Icc (T.pl.tIn i) s) (hrel : ‖T.nodeRel i u‖ ≤ g.R₀ / 2) :
    tsupport (T.pl.θL i u) ⊆ Metric.closedBall (0 : R2) g.R₀ ∧ tsupport (T.pl.omL i u) ⊆
      Metric.closedBall (0 : R2) g.R₀ := by
  obtain ⟨R, -, tv, hOut, -, -, hθL, homL, -⟩ := hsz
  have hu' : u ∈ Icc (T.nbg i s).tIn (T.nbg i s).τ := hu
  have hballG : tsupport (Layer.gamLayer Pr (T.pl.P i) R (T.pl.N (i - 1)) u) ⊆
      Metric.closedBall (0 : R2) (g.R₀ / 2) :=
    (hOut.supp_gam u hu').trans (Metric.closedBall_subset_closedBall hℓ)
  have hballO : tsupport (Layer.omegaLayerR Pr (T.pl.P i) R (T.pl.N (i - 1)) χ₀ u) ⊆
      Metric.closedBall (0 : R2) (g.R₀ / 2) :=
    (hOut.supp_om u hu').trans (Set.union_subset (Metric.closedBall_subset_closedBall hℓ) hχR)
  have hshift : ∀ (F : R2 → ℝ), tsupport F ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2) →
      tsupport (fun x ↦ F (x - T.nodeRel i u)) ⊆ Metric.closedBall (0 : R2) g.R₀ := by
    intro F hF
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    have hmem : x - T.nodeRel i u ∈ Metric.closedBall (0 : R2) (g.R₀ / 2) := hF (subset_closure hx)
    rw [mem_closedBall_zero_iff] at hmem ⊢
    calc ‖x‖ = ‖(x - T.nodeRel i u) + T.nodeRel i u‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - T.nodeRel i u‖ + ‖T.nodeRel i u‖ := norm_add_le _ _
      _ ≤ g.R₀ / 2 + g.R₀ / 2 := add_le_add hmem hrel
      _ = g.R₀ := by ring
  have eθ : T.pl.θL i u = fun x ↦
      Layer.gamLayer Pr (T.pl.P i) R (T.pl.N (i - 1)) u (x - T.nodeRel i u) := by
    grind
  have eω : T.pl.omL i u = fun x ↦
      Layer.omegaLayerR Pr (T.pl.P i) R (T.pl.N (i - 1)) χ₀ u (x - T.nodeRel i u) := by
    grind
  rw [eθ, eω]
  exact ⟨hshift _ hballG, hshift _ hballO⟩

/-- Support of the layers of a stage: with `γ* ℓ ≤ R₀/2`, the swirl and vorticity of every inserted
layer are supported in the ball of radius `R₀` during the stage. -/
theorem layer_tsupport_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (hχR : tsupport χ₀ ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2))
    (T' : Tower.TowerData g κc Pr) (Cr : ℝ → ℝ) (k : ℕ) (ts : ℝ)
    (hsz : ∀ i, 1 ≤ i → i < k + 1 → T'.StageSizesAtRing K hK χ₀ hχ Cr i ts)
    (hord : ∀ i, i < k + 1 → T'.pl.tIn i ≤ T'.pl.tIn (k + 1))
    (hnode : ∀ i, i < k + 1 → ∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts, ‖T'.nodeRel i u‖ ≤ g.R₀ / 2)
    (hℓ : ∀ i, 1 ≤ i → i < k + 1 → (T'.pl.P i).gammaStar * (T'.pl.P i).ell ≤ g.R₀ / 2) :
    ∀ i, 1 ≤ i → i < k + 1 → ∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts,
      tsupport (T'.pl.θL i u) ⊆ Metric.closedBall (0 : R2) g.R₀ ∧ tsupport (T'.pl.omL i u) ⊆
        Metric.closedBall (0 : R2) g.R₀ := by
  intro i hi hik u hu
  exact layer_tsupport_ring_s_cyl_7_aux_sizes K hK χ₀ hχ hχR T' Cr i ts (hsz i hi hik)
      (hℓ i hi hik) u
    ⟨(hord i hik).trans hu.1, hu.2⟩ (hnode i hik u hu)

end Tower
end EulerBlowup.Ring
