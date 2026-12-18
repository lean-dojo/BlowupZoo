/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Layer.TimeRates.Force.RXBrace
import EulerBlowup.Layer.Recipe.RowsG5O12.QuadraticSources
import EulerBlowup.Layer.TimeRates.Kinematics.RowO3
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows

public import EulerBlowup.Layer.TimeRates.RXEnds.EndTerms

/-!
# Time rates of the RX term

Time rates of the RX term of the good force (`time_rates_force_good_RX_ring`): past a threshold in
`N`, the `j'`-th time derivatives of the swirl and vorticity `RX` parts of the good force are
bounded. The proof bounds the time rows of the transport remainder `RX` on the ball of radius `2 ρ`
(`time_rates_force_good_RX_ring_s_cyl_0_aux_dtRX`) and of the `RX` parts of each piece
(`time_rates_force_good_RX_ring_s_cyl_0_aux_pos`). The time rows of the force of the last piece and
the time rates of the end terms are in `EulerBlowup.Layer.TimeRates.RXEnds.LastPiece` and
`EulerBlowup.Layer.TimeRates.RXEnds.EndTerms`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {g : RingGeom}

/-- `32 K0 (E1 / 32 X) = K0 E1 X`. -/
private theorem time_rates_force_good_RX_ring_s_cyl_1_aux_k32a (K0 E1 X : ℝ) :
    32 * K0 * (E1 / 32 * X) =
    K0 * (E1 * X) := by ring

/-- `32 K0 Y (E1 / 32 X) = K0 Y E1 X`. -/
private theorem time_rates_force_good_RX_ring_s_cyl_1_aux_k32b (K0 Y E1 X : ℝ) :
    32 * K0 * Y * (E1 / 32 * X) = K0 * Y * (E1 * X) := by ring

/-- A field jointly smooth on `P × U` that vanishes outside a closed `C ⊆ U` is jointly smooth on
`P × R2`. -/
theorem time_rates_force_good_RX_ring_s_cyl_0_aux_jglue {P : Set ℝ} {U C : Set R2} (hU : IsOpen U)
    (hC : IsClosed C) (hCU : C ⊆ U)
    {F : ℝ × R2 → ℝ} (hF : ContDiffOn ℝ ∞ F (P ×ˢ U)) (hzero : ∀ z : ℝ × R2, z.2 ∉ C → F z = 0) :
    ContDiffOn ℝ ∞ F (P ×ˢ univ) := by
  intro z hz
  by_cases h2 : z.2 ∈ U
  · have hmem : P ×ˢ U ∈ 𝓝[P ×ˢ univ] z := by
      have hn : (univ : Set ℝ) ×ˢ U ∈ 𝓝 z := prod_mem_nhds Filter.univ_mem (hU.mem_nhds h2)
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (P ×ˢ univ) hn) ?_
      rintro w ⟨hw1, hw2⟩
      exact ⟨hw1.1, hw2.2⟩
    exact (hF z ⟨hz.1, h2⟩).mono_of_mem_nhdsWithin hmem
  · have hzC : z.2 ∉ C := fun h ↦ h2 (hCU h)
    have hnb : (univ : Set ℝ) ×ˢ Cᶜ ∈ 𝓝 z :=
      (isOpen_univ.prod hC.isOpen_compl).mem_nhds ⟨mem_univ _, hzC⟩
    have hev : F =ᶠ[𝓝[P ×ˢ univ] z] fun _ ↦ 0 := by
      refine Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds hnb) ?_
      rintro w ⟨-, hwC⟩
      exact hzero w hwC
    exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev (hzero z hzC)

/-- Time rows of the transport remainder `RX` on the ball of radius `2 ρ`:
`C P ^ e rowG c i (L + P²) ^ i MX ρ ^ (M + 1 - |v|)`. -/
private theorem time_rates_force_good_RX_ring_s_cyl_0_aux_dtRX (g : RingGeom) (β Cg : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ (e : ℕ) (c : ℝ), 1 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) →
      Layer.EnvSmooth (Icc B.tIn B.τ) R.RX ∧
      ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        ∀ (v : List (Fin 2)), ∀ y ∈ Metric.ball (0 : R2) (2 * ρ),
          |iteratedPartialDeriv v (fun x ↦
              iteratedDerivWithin i (fun s ↦ R.RX s x) (Icc B.tIn B.τ) t) y| ≤
            C * K.P ^ e * Layer.rowG c i * (L + K.P ^ 2) ^ i * MX * ρ ^
              ((p.M : ℤ) + 1 - v.length) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, le_rfl, 0, 1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨cX, hcX1, N₁, hXs⟩ := timeRows_Xt_split_ring g β Cg
  obtain ⟨c₃, -, N₂, hXt⟩ := timeRows_Xt_ring g β Cg
  refine ⟨2 * (((Mβ : ℝ) + 1) * ((Mβ : ℝ) + 1)) * ((Mβ : ℝ) + 1) ^ 2 *
    (((2 * (Mβ : ℝ)) + 1) ^ (2 * Mβ) * ((2 * (Mβ : ℝ)) + 1) ^ (2 * Mβ) * 2 ^ (2 * Mβ)) *
      ((Mβ : ℝ) + 1), by positivity,
    2 * Mβ + 1, 2 * cX, by linarith, max N₁ N₂, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j L hBT MX hMX
  have hpN1 : N₁ ≤ p.N := (le_max_left _ _).trans hpN
  have hpN2 : N₂ ≤ p.N := (le_max_right _ _).trans hpN
  have hMp : p.M = Mβ := by rw [hMβ]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  subst hMp
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hMX0 : 0 ≤ MX := (norm_nonneg _).trans (hMX B.tIn (left_mem_Icc.2 hab.le))
  have hXtC : ContDiffOn ℝ ∞ R.Xt (Icc B.tIn B.τ) :=
    (hXt p hpβ hpN2 R K Nprev hH hA j L hBT MX hMX).1
  have hXsp := hXs p hpβ hpN1 R K Nprev hH hA j L hBT MX hMX
  have hr0 := g.r₀_pos
  have hballHP : ∀ t' ∈ Icc B.tIn B.τ, Metric.ball (0 : R2) (g.r₀ / 2) ⊆
      halfPlaneN g (B.xc t') := by
    intro t' ht' y hy
    change 0 < g.radN (B.xc t') y
    have h1 : |(B.xc t') 1| ≤ g.R₀ / 2 := by
      have := PiLp.norm_apply_le (B.xc t') 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (hwf.node_ok t' ht')
    have h2 : |y 1| < g.r₀ / 2 := by
      have := PiLp.norm_apply_le y 1
      rw [Real.norm_eq_abs] at this
      exact lt_of_le_of_lt this (mem_ball_zero_iff.1 hy)
    have e : g.radN (B.xc t') y = g.r₀ + ((B.xc t') 1 + y 1) := by rfl
    rw [e]
    have := g.R₀_le
    linarith [abs_le.1 h1, abs_lt.1 h2]
  have hUball : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (g.r₀ / 2)) := by
    exact hwf.smoothU.mono fun z hz ↦
        ⟨(Set.mem_prod.1 hz).1, hballHP z.1 (Set.mem_prod.1 hz).1 (Set.mem_prod.1 hz).2⟩
  obtain ⟨ρ₀, hρ₀⟩ : ∃ x : ℝ, x = min (g.r₀ / 8) 1 := ⟨_, rfl⟩
  have hρ₀0 : 0 < ρ₀ := by rw [hρ₀]; exact lt_min (by positivity) one_pos
  have hρ₀r : ρ₀ ≤ g.r₀ / 8 := by rw [hρ₀]; exact min_le_left _ _
  have hρ₀1 : ρ₀ ≤ 1 := by rw [hρ₀]; exact min_le_right _ _
  let χ : ContDiffBump (0 : R2) := ⟨ρ₀, 2 * ρ₀, hρ₀0, by linarith⟩
  have hCU : Metric.closedBall (0 : R2) (2 * ρ₀) ⊆ Metric.ball (0 : R2) (g.r₀ / 2) :=
    Metric.closedBall_subset_ball (by linarith)
  have hGm : ∀ m : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ χ y * B.U s y m) := by
    intro m
    have hUm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 m)
        (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (g.r₀ / 2)) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) m).contDiff.comp_contDiffOn
        ((EuclideanSpace.equiv (Fin 2) ℝ).contDiff.comp_contDiffOn hUball)
    have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χ z.2 * B.U z.1 z.2 m)
        (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (g.r₀ / 2)) :=
      (χ.contDiff.comp contDiff_snd).contDiffOn.mul hUm
    exact time_rates_force_good_RX_ring_s_cyl_0_aux_jglue Metric.isOpen_ball
        Metric.isClosed_closedBall hCU hF (fun z hz ↦ by
      change χ z.2 * B.U z.1 z.2 m = 0
      rw [χ.zero_of_le_dist
          (by rw [dist_zero_right]; exact le_of_lt (not_le.1 fun h ↦
               hz (mem_closedBall_zero_iff.2 h))), zero_mul])
  have hχ1 : ∀ y ∈ Metric.ball (0 : R2) ρ₀, χ y = 1 :=
    fun y hy ↦ χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hvjG : ∀ (m : Fin 2) (a b : ℕ) (s : ℝ), Analysis.vjet (B.U s) m a b =
      Analysis.mixedPartial a b (fun y ↦ χ y * B.U s y m) 0 := by
    intro m a b s
    unfold Analysis.vjet Analysis.mixedPartial
    exact BoussinesqBlowup.Evolution.iterPartial_congr Metric.isOpen_ball (fun y hy ↦ by
      change B.U s y m = χ y * B.U s y m; rw [hχ1 y hy, one_mul]) _
      (Metric.mem_ball_self hρ₀0)
  have hvj : ∀ (m : Fin 2) (a b : ℕ),
      ContDiffOn ℝ ∞ (fun s ↦ Analysis.vjet (B.U s) m a b) (Icc B.tIn B.τ) := by
    intro m a b
    refine ((Kit.iterPartial_slice_contDiffOn (fun s y ↦ χ y * B.U s y m) B.tIn B.τ (hGm m) []).2 a
        b).congr fun s _ ↦ ?_
    exact hvjG m a b s
  have hvjb : ∀ (m : Fin 2) (a b : ℕ), a + b ≤ p.M → ∀ n ≤ j, ∀ t ∈ Icc B.tIn B.τ,
      |iteratedDerivWithin n (fun s ↦ Analysis.vjet (B.U s) m a b) (Icc B.tIn B.τ) t| ≤
          K.P ^ (p.M + 1) * L ^ n := by
    intro m a b hab' n hn t ht
    have hk : a + b ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by
      nlinarith only [hab', Nat.zero_le p.m0, Nat.zero_le p.M]
    have h1 := hBT.planar.dtU' n hn t ht m (a + b) hk
    have e1 : (fun s ↦ Analysis.vjet (B.U s) m a b) = fun s ↦
        Analysis.mixedPartial a b (fun y ↦ χ y * B.U s y m) 0 :=
      funext fun s ↦ hvjG m a b s
    rw [e1]
    unfold Analysis.mixedPartial
    rw [Layer.timeRows_Xt_aux_comm hab _ (fun s y ↦ χ y * B.U s y m) (hGm m) n t ht 0]
    have e2 : EqOn (fun y ↦ iteratedDerivWithin n (fun s ↦ χ y * B.U s y m) (Icc B.tIn B.τ) t)
        (fun y ↦ iteratedDerivWithin n (fun s ↦ B.U s y m) (Icc B.tIn B.τ) t)
          (Metric.ball (0 : R2) ρ₀) := by
      intro y hy
      change iteratedDerivWithin n (fun s ↦ χ y * B.U s y m) (Icc B.tIn B.τ) t = _
      simp only [hχ1 y hy, one_mul]
    rw [BoussinesqBlowup.Evolution.iterPartial_congr Metric.isOpen_ball e2 _
        (Metric.mem_ball_self hρ₀0)]
    have hsub2 : Metric.ball (0 : R2) ρ₀ ⊆ Metric.ball (0 : R2) 2 :=
      Metric.ball_subset_ball (by linarith)
    have h1' := (Analysis.cnormOn_mono_set hsub2 _ _).trans h1
    have h2 := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (by positivity) h1'
        (List.replicate a (0 : Fin 2) ++ List.replicate b 1)
      (by simp) 0 (Metric.mem_ball_self hρ₀0)
    exact h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by omega)) (by positivity))
  exact Layer.time_rates_force_good_RX_aux_rows hab hcX1 hP1 hL1 hMX0 hXtC hXsp hvj hvjb
    (fun s _ k hk ↦ (advect_term_degree p.M (B.U s) (R.Xt s) k hk).1) R.RX fun _ _ ↦ rfl

/-- Time rows of the `RX` parts of the good force of piece `jp`, under the hypotheses of
`time_rates_force_good_RX_ring`. -/
private theorem time_rates_force_good_RX_ring_s_cyl_0_aux_pos (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 → 1 ≤ j' →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              Def46r.FgG_RX B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
              velCnormRing g (B.xc t) (p.m0 - j')
                (velFormRing Kop (B.xc t) (fun x ↦
                  iteratedDerivWithin j' (fun s ↦
                    Def46r.FgO_RX B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  set Lb : ℕ := 2 ^ Mβ with hLbdef
  obtain ⟨N₁, _⟩ : ∃ N₁ : ℝ, N₁ = 0 := ⟨_, rfl⟩
  obtain ⟨cX, _, N₆, hXN⟩ := timeRows_X_node_ring g β Cg
  obtain ⟨Crp, hCrp1, _, N₂, hrp⟩ := timeRows_realPacket_ring g β Cg
  obtain ⟨Cω, hCω0, N₃, hkit⟩ := rpk_s_for_2_aux_kit g Pr β Cg hCg k
  obtain ⟨Cx, Cb, hCxb1, hCbm, N₄, hamp⟩ := timeRows_kin_ring g β Cg hCg
  have hCb1 : ∀ n, 1 ≤ Cb n := fun n ↦ (hCxb1 n).2
  obtain ⟨CA, hCA0, eA, cA, hcA1, N₅, hdt⟩ := time_rates_force_good_RX_ring_s_cyl_0_aux_dtRX g β Cg
  choose CKf hCKf using fun m ↦ vM_ring_s_cyl_4_aux_p9_KN_cbound hK m
  obtain ⟨CKs, hCKs⟩ : ∃ C : ℝ, C = ∑ m ∈ Finset.range (k + 1), (CKf m : ℝ) := ⟨_, rfl⟩
  have hCKs0 : 0 ≤ CKs := by rw [hCKs]; exact Finset.sum_nonneg fun m _ ↦ (CKf m).val_nonneg
  have hCKle : ∀ m ≤ k, (CKf m : ℝ) ≤ CKs := fun m hm ↦ by
    rw [hCKs]; exact Finset.single_le_sum (f := fun m ↦ (CKf m : ℝ)) (fun m _ ↦ (CKf m).val_nonneg)
        (Finset.mem_range.mpr (by omega))
  obtain ⟨CωS, hCωS⟩ : ∃ C : ℝ, C = ∑ a ∈ Finset.range (k + 1), Cω a := ⟨_, rfl⟩
  have hCωS0 : 0 ≤ CωS := by rw [hCωS]; exact Finset.sum_nonneg fun a _ ↦ hCω0 a
  obtain ⟨N₇, hN₇f⟩ := Layer.polylog_absorb
    (32 * (256 * ((k : ℝ) + 1) * Crp k * (((2 : ℝ) ^ Mβ) + 1) ^ 2 * ((((2 : ℝ) ^ Mβ) + 1) * 2) ^ k *
      (2 ^ k * 4 ^ k * CωS * (CA * Layer.rowG cA k) * ((2 : ℝ) ^ Mβ)) *
        (8 * (((2 : ℝ) ^ Mβ) + 1) * (1 + Cb k)) ^ k) * (1 + CKs))
    (CωS + |Cg| * ((eA : ℝ) + Mβ + 6 * k + 5) + Cb k * k) (7 / 4 - 2 * β) (by linarith)
  refine ⟨max (max (max (max N₂ N₃) (max N₄ N₅)) (max N₁ N₆)) N₇, ?_⟩
  intro p hp hN'' κ B R K Nprev hH _ hA _ _ j L hBT hNL j' hj' hj'm hj1 t ht jp hjp hjpM
  have hG := hH.gauge
  have hN' := le_trans (le_max_left _ _) hN''
  have hN₇ : N₇ ≤ p.N := le_trans (le_max_right _ _) hN''
  have hN := le_trans (le_max_left _ _) hN'
  have hN₆ : N₆ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN'
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₄ : N₄ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN₅ : N₅ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hjMβ : jp ≤ Mβ := hM ▸ hjpM
  have hj'k : j' ≤ k := hm0 ▸ hj'm
  have hBT' : BgTimeDataRing κ p B K j' L := bgTimeDataRing_mono hBT hj'
  have hBT'' : BgTimeDataRing κ p B K (j' - 1) L := bgTimeDataRing_mono hBT (by omega)
  have hab : B.tIn < B.τ := hH.wf.tIn_lt
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := by linarith
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hG1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hG0 : 0 ≤ p.gauge Cg := by linarith
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  set bbar : ℝ := Cb j' * Real.log p.N ^ Cb j' * L with hbbar
  have hCb0 : 0 ≤ Cb j' := zero_le_one.trans (hCb1 j')
  have hbbar0 : 0 ≤ bbar := by positivity
  have hB : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    have h := (hamp p hp hN₄ R K Nprev hH hA j' L hBT').2.2 a ha s hs
    have h1 := hCbm a j' ha
    have h2 := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    calc _ ≤ Cb a * Real.log p.N ^ Cb a * L ^ (a + 1) := h
      _ ≤ Cb j' * Real.log p.N ^ Cb j' * L ^ (a + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hCb0)
            (pow_nonneg hL0 _)
      _ = bbar * L ^ a := by rw [hbbar, pow_succ]; ring
  have hMX := Xt_le_gauge_ring g Cg p R K Nprev hH
  obtain ⟨hRXs, hRX⟩ := hdt p hp hN₅ R K Nprev hH hA j' L hBT' (p.gauge Cg ^ 2) hMX
  obtain ⟨hΛ1, hΛN, hPcs⟩ := hkit p hp hN₃ R K Nprev hH hA j' L hBT' hNL bbar hbbar0 hB
  obtain ⟨hzP, hLP, hEP, hEsP, hsuppP, hGθ0, _, -⟩ :=
    hPcs jp hjp hjpM 1 (pieceFam Pr p R Nprev jp jp) (Or.inl ⟨rfl, rfl⟩)
  set A : ℕ → ℝ → ℝ := fun i t ↦
    Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 t)
      0 * Layer.lamPow p i
  have hPH := hH.phase t ht
  have hρpos : 0 < p.gammaStar * p.ell := hPH.ℓ'_pos
  have hρ1 : p.gammaStar * p.ell ≤ 1 := le_trans hPH.ℓ'_le (min_le_left _ _)
  have hlamell : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell) :=
    (((hEP 1 le_rfl 0).1).2 0 (Nat.zero_le _) t ht).lam_ell
  set BR : ℕ → ℝ → ℝ := fun n _ ↦
    p.N * Lb * (CA * K.P ^ eA * Layer.rowG cA n * (L + K.P ^ 2) ^ n * p.gauge Cg ^ 2 *
      (p.gammaStar * p.ell) ^ (Mβ + 1)) with hBRdef
  have hrG0 : ∀ n, 0 ≤ Layer.rowG cA n := fun n ↦ by unfold Layer.rowG; positivity
  have hBR0 : ∀ n t, 0 ≤ BR n t := fun n t ↦ by rw [hBRdef]; have := hrG0 n; positivity
  have hrows : ∀ (l : ℕ), l ≤ Lb → ∀ (σ : ℝ), σ = 1 ∨ σ = -1 →
      Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ σ * (p.N * l * R.RX s x)) ∧
      ∀ n ≤ j', ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)), v.length ≤ k →
      ∀ y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
        |iteratedPartialDeriv v (fun x ↦
            iteratedDerivWithin n (fun s ↦ σ * (p.N * l * R.RX s x)) (Icc B.tIn B.τ) t) y| ≤
          BR n t * (p.N ^ (2 * p.β)) ^ v.length := by
    intro l hl σ hσ
    have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    refine ⟨contDiffOn_const.mul (contDiffOn_const.mul hRXs), fun n hn t' ht' v _ y hy ↦ ?_⟩
    have e1 :
        (fun x ↦ iteratedDerivWithin n (fun s ↦ σ * (p.N * l * R.RX s x)) (Icc B.tIn B.τ) t') =
        fun x ↦ (σ * (p.N * l)) * iteratedDerivWithin n (fun s ↦ R.RX s x) (Icc B.tIn B.τ) t' := by
      funext x
      have : (fun s ↦ σ * (p.N * l * R.RX s x)) = fun s ↦
          (σ * (p.N * l)) * R.RX s x := by funext s; ring
      rw [this]; exact iteratedDerivWithin_const_mul_field _ _
    rw [e1, Analysis.iterPartial_const_mul, abs_mul, abs_mul, hσ1, one_mul,
        abs_of_nonneg (by positivity : 0 ≤ p.N * (l : ℝ))]
    have h1 := hRX n hn t' ht' _ hρpos hρ1 v y hy
    rw [show ((p.M : ℤ)) = (Mβ : ℤ) by exact_mod_cast hM] at h1
    have h2 := Layer.zpow_le_pow_mul_pow _ (p.N ^ (2 * p.β)) hρpos hlamell Mβ v.length
    have hlR : (l : ℝ) ≤ Lb := by exact_mod_cast hl
    have hK0 : 0 ≤ CA * K.P ^ eA * Layer.rowG cA n * (L + K.P ^ 2) ^ n * p.gauge Cg ^ 2 := by
      have := hrG0 n; positivity
    calc p.N * l * |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin n (fun s ↦ R.RX s x) (Icc B.tIn B.τ) t') y|
        ≤ p.N * Lb * (CA * K.P ^ eA * Layer.rowG cA n * (L + K.P ^ 2) ^ n * p.gauge Cg ^ 2 *
            ((p.gammaStar * p.ell) ^ (Mβ + 1) * (p.N ^ (2 * p.β)) ^ v.length)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hlR hNpos.le)
              (h1.trans (mul_le_mul_of_nonneg_left h2 hK0))
            (abs_nonneg _) (by positivity)
      _ = BR n t' * (p.N ^ (2 * p.β)) ^ v.length := by rw [hBRdef]; ring
  set Gθ : ℕ → ℝ → ℝ := fun n t ↦ 2 ^ k * ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ((((1 : ℕ) : ℝ) * A i t) * BR (n - i) t)
    with hGθdef
  set Gω : ℕ → ℝ → ℝ := fun n t ↦ 2 ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      ((B.nu κ p.N * (((1 : ℕ) : ℝ) * A i t) * Lb) * BR (n - i) t) with hGωdef
  have hA0 : ∀ i t, 0 ≤ ((1 : ℕ) : ℝ) * A i t := hGθ0
  have hGθ0' : ∀ n t, 0 ≤ Gθ n t := fun n t ↦ by
    rw [hGθdef]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (by positivity) (mul_nonneg (hA0 i t) (hBR0 _ t)))
  have hGω0' : ∀ n t, 0 ≤ Gω n t := fun n t ↦ by
    rw [hGωdef]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg hν0 (hA0 i t)) (by positivity)) (hBR0 _ t)))
  set P' : Layer.Pres2 := ⟨⟨(pieceFam Pr p R Nprev jp jp).om.L, fun l q s x ↦
      (pieceFam Pr p R Nprev jp jp).om.g l q s x * ((-1) * (p.N * l * R.RX s x))⟩,
    ⟨(pieceFam Pr p R Nprev jp jp).th.L, fun l q s x ↦
      (pieceFam Pr p R Nprev jp jp).th.g l q s x * (1 * (p.N * l * R.RX s x))⟩⟩ with hP'def
  have hLb : (pieceFam Pr p R Nprev jp jp).th.L ≤ Lb ∧ (pieceFam Pr p R Nprev jp jp).om.L ≤ Lb :=
    ⟨hLP.1.trans (Nat.pow_le_pow_right (by norm_num) hjMβ),
      hLP.2.trans (Nat.pow_le_pow_right (by norm_num) hjMβ)⟩
  obtain ⟨hPs', hsupp', hPr'⟩ :=
    Layer.time_rates_force_good_RX_aux_twist hab _ R.RX hj1 A BR hν0 hA0 hBR0 hzP hLb hEP hEsP
    hsuppP hRXs hrows Gθ Gω hGθdef hGωdef P' hP'def
  obtain ⟨hTh, hOm⟩ := hrp p hp hN₂ R K Nprev hH hA (j' - 1) L hBT'' (p.gauge Cg ^ 2) hMX P' k
      (p.N ^ (2 * p.β)) Gω Gθ
    hΛ1 hΛN hGω0' hGθ0' hPs' hPr' hsupp' j' (by omega) (k - j') (by omega) t ht
  have hFθ : ∀ s x, Def46r.FgG_RX B R p.N (pieceFam Pr p R Nprev jp) jp s x =
      Layer.Pres2.realOm R.X p.N P' s x := by
    intro s x
    change (∑ l ∈ Finset.range ((pieceFam Pr p R Nprev jp jp).th.L + 1), ∑ q : Fin 2,
        (pieceFam Pr p R Nprev jp jp).th.g l q s x * (p.N * l * R.RX s x) *
          Real.cos (Layer.Pres2.phase R.X p.N l q s x)) =
      ∑ l ∈ Finset.range ((pieceFam Pr p R Nprev jp jp).th.L + 1), ∑ q : Fin 2,
        (pieceFam Pr p R Nprev jp jp).th.g l q s x * (1 * (p.N * l * R.RX s x)) *
          Real.cos (Layer.Pres2.phase R.X p.N l q s x)
    simp only [one_mul]
  have hFω : ∀ s x, Def46r.FgO_RX B R p.N (pieceFam Pr p R Nprev jp) jp s x =
      Layer.Pres2.realTh R.X p.N P' s x := by
    intro s x
    change -(∑ l ∈ Finset.range ((pieceFam Pr p R Nprev jp jp).om.L + 1), ∑ q : Fin 2,
        (pieceFam Pr p R Nprev jp jp).om.g l q s x * (p.N * l * R.RX s x) *
          Real.sin (Layer.Pres2.phase R.X p.N l q s x)) =
      ∑ l ∈ Finset.range ((pieceFam Pr p R Nprev jp jp).om.L + 1), ∑ q : Fin 2,
        (pieceFam Pr p R Nprev jp jp).om.g l q s x * ((-1) * (p.N * l * R.RX s x)) *
          Real.sin (Layer.Pres2.phase R.X p.N l q s x)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  have hθfun :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        Def46r.FgG_RX B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦ Layer.Pres2.realOm R.X p.N P' s x)
        (Icc B.tIn B.τ) t := by
    cas
  have hωfun :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        Def46r.FgO_RX B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦ Layer.Pres2.realTh R.X p.N P' s x)
        (Icc B.tIn B.τ) t := by
    cas
  rw [hm0, hθfun, hωfun]
  have hXs : Layer.EnvSmooth (Icc B.tIn B.τ) R.X :=
    (hXN p hp hN₆ R K Nprev hH hA j' L hBT' _ hMX).1.1
  have hThs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Layer.Pres2.realTh R.X p.N P' s x) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ l ∈ Finset.range (P'.th.L + 1), ∑ q : Fin 2,
      P'.th.g l q z.1 z.2 * Real.sin (Layer.Pres2.phase R.X p.N l q z.1 z.2)) (Icc
        B.tIn B.τ ×ˢ univ)
    refine ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦ ?_
    exact ((hPs' l q).1).mul (Layer.timeRows_realPacket_aux_smooth R.X hXs
        (p.N * l) (Analysis.slotPhase q)).1
  have hωsm : ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin j' (fun s ↦ Layer.Pres2.realTh R.X p.N P' s x) (Icc B.tIn B.τ) t) :=
    Layer.timeRows_mul_fun_aux_xsmooth hab _ hThs j' t ht
  have hωsupp : tsupport (fun x ↦
      iteratedDerivWithin j' (fun s ↦ Layer.Pres2.realTh R.X p.N P' s x) (Icc B.tIn B.τ) t) ⊆
      Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)) := by
    have hz : ∀ x, x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
        iteratedDerivWithin j' (fun s ↦ Layer.Pres2.realTh R.X p.N P' s x)
          (Icc B.tIn B.τ) t = 0 := by
      intro x hx
      have h0 : ∀ s ∈ Icc B.tIn B.τ, Layer.Pres2.realTh R.X p.N P' s x = 0 := by
        intro s hs
        change (∑ l ∈ Finset.range (P'.th.L + 1), ∑ q : Fin 2,
            P'.th.g l q s x * Real.sin (Layer.Pres2.phase R.X p.N l q s x)) = 0
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx ((hsupp' l q s hs).1 h)), zero_mul]
      have hEq : Set.EqOn (fun s ↦ Layer.Pres2.realTh R.X p.N P' s x) (fun _ ↦ (0 : ℝ))
          (Icc B.tIn B.τ) := fun s hs ↦ h0 s hs
      rw [iteratedDerivWithin_congr hEq ht, iteratedDerivWithin_const]
      split_ifs <;> rfl
    intro x hx
    by_contra hxb
    have hxc : x ∉ closure (Metric.ball (0 : R2) (p.gammaStar * p.ell)) := by
      rw [closure_ball (0 : R2) (ne_of_gt hρpos)]
      intro hx'
      exact hxb (Metric.closedBall_subset_ball (by linarith) hx')
    have hV : IsOpen (closure (Metric.ball (0 : R2) (p.gammaStar * p.ell)))ᶜ :=
      isClosed_closure.isOpen_compl
    have : x ∉ tsupport (fun x ↦
        iteratedDerivWithin j' (fun s ↦ Layer.Pres2.realTh R.X p.N P' s x) (Icc B.tIn B.τ) t) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      exact Filter.eventuallyEq_of_mem (hV.mem_nhds hxc) fun y hy ↦ hz y fun hyb ↦
          hy (subset_closure hyb)
    exact this hx
  have hωsuppR : tsupport (fun x ↦
      iteratedDerivWithin j' (fun s ↦ Layer.Pres2.realTh R.X p.N P' s x) (Icc B.tIn B.τ) t) ⊆
      Metric.closedBall (0 : R2) g.R₀ := by
    refine hωsupp.trans (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall ?_))
    have h1 := hPH.ℓ'_le
    have h2 : ell0Ring g p.gammaStar K.CX ≤ g.R₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hωcpt : HasCompactSupport (fun x ↦
      iteratedDerivWithin j' (fun s ↦ Layer.Pres2.realTh R.X p.N P' s x) (Icc B.tIn B.τ) t) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) g.R₀)
      ((subset_tsupport _).trans hωsuppR)
  have hvel := hCKf (k - j') (B.xc t) (hH.wf.node_ok t ht) _ hωsm hωcpt hωsuppR
  have hγ0 : 0 ≤ p.gammaStar := le_trans zero_le_one hPH.one_le_γ
  have hCrp0 : ∀ n, 0 ≤ Crp n := fun n ↦ zero_le_one.trans (hCrp1 n)
  have h0ω : (0 : ℝ) ≤ Crp (j' + (k - j')) * ((P'.th.L : ℝ) + 1) *
      (p.N * ((P'.th.L : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ (k - j') *
      ∑ a ∈ Finset.range (j' + 1),
        (p.N ^ (1 - 2 * p.β) * ((P'.th.L : ℝ) + 1) * p.gammaStar *
          (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gω (j' - a) t :=
    mul_nonneg (mul_nonneg (mul_nonneg (hCrp0 _) (by positivity)) (by positivity))
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg (by positivity) (hGω0' _ _))
  have hω' : velCnormRing g (B.xc t) (k - j')
      (KN Kop (B.xc t) (fun x ↦
        iteratedDerivWithin j' (fun s ↦ Layer.Pres2.realTh R.X p.N P' s x) (Icc B.tIn B.τ) t)) ≤
      ENNReal.ofReal (CKs * (Crp (j' + (k - j')) * ((P'.th.L : ℝ) + 1) *
        (p.N * ((P'.th.L : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ (k - j') *
      ∑ a ∈ Finset.range (j' + 1),
        (p.N ^ (1 - 2 * p.β) * ((P'.th.L : ℝ) + 1) * p.gammaStar *
          (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gω (j' - a) t)) := by
    calc _ ≤ _ := hvel
      _ ≤ (CKf (k - j') : ℝ≥0∞) * ENNReal.ofReal (Crp (j' + (k - j')) * ((P'.th.L : ℝ) + 1) *
            (p.N * ((P'.th.L : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ (k - j') *
            ∑ a ∈ Finset.range (j' + 1),
              (p.N ^ (1 - 2 * p.β) * ((P'.th.L : ℝ) + 1) * p.gammaStar *
                (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gω (j' - a) t) :=
          mul_le_mul_right hTh _
      _ = ENNReal.ofReal ((CKf (k - j') : ℝ) * (Crp (j' + (k - j')) * ((P'.th.L : ℝ) + 1) *
            (p.N * ((P'.th.L : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ (k - j') *
            ∑ a ∈ Finset.range (j' + 1),
              (p.N ^ (1 - 2 * p.β) * ((P'.th.L : ℝ) + 1) * p.gammaStar *
                (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gω (j' - a) t)) := by
          norm_num
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hCKle _ (by omega)) h0ω)
  have hfin0 : 0 ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16 :=
    div_nonneg (mul_nonneg (pow_nonneg hL0 _) (Real.rpow_nonneg hNpos.le _)) (by norm_num)
  have hgoal : ∀ (x y : ENNReal), x ≤ ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) →
      y ≤ ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) →
      x + y ≤ ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
    intro x y hx hy
    calc x + y ≤ ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) +
          ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) :=
          add_le_add hx hy
      _ = ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
        rw [← ENNReal.ofReal_add hfin0 hfin0]; congr 1; ring
  have hβp : 0 < p.β := p.β_pos
  have hβ80' : p.β ≤ 1 / 80 := by rw [hp]; exact hβ80
  have hexpo' : 1 + p.β + (k : ℝ) - 2 * p.β * ((Mβ : ℝ) + 1) ≤ -3 := by
    rw [hp]; exact Layer.one_add_beta_add_m0_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  have hγ1 : 1 ≤ p.gammaStar := hPH.one_le_γ
  obtain ⟨sq, hsq⟩ : ∃ sq : ℝ, sq = Real.sqrt (κ / B.Aflat) := ⟨_, rfl⟩
  have hsq0 : 0 ≤ sq := by rw [hsq]; exact Real.sqrt_nonneg _
  have hν : B.nu κ p.N = p.N * sq := by rw [hsq]; rfl
  obtain ⟨-, hnuG⟩ := Layer.piece_size_om_aux_nu p B.toBackground K Nprev Cg hG
  have hsqG : sq ≤ p.gauge Cg := by
    have : p.N * sq ≤ p.N * p.gauge Cg := by rw [hν] at hnuG; exact hnuG
    exact le_of_mul_le_mul_left this hNpos
  obtain ⟨E1, hE1def⟩ : ∃ E1 : ℝ, E1 = envScale p R 1 t := ⟨_, rfl⟩
  obtain ⟨hgr0, hgr⟩ := hA t ht
  have hE10 : 0 ≤ E1 := by
    rw [hE1def]; exact (envScale_le_envScale_one_ring p R t hgr0 hN1 1 le_rfl).1
  have hθP : p.thetaPark = p.N ^ (-1 + p.β) := rfl
  have hθP0 : 0 ≤ p.N ^ (-1 + p.β) := Real.rpow_nonneg hNpos.le _
  have hgr64 : R.growth t * p.thetaSeed ≤ 64 * p.N ^ (-1 + p.β) := by linarith
  have hE1 : E1 / 32 ≤ 2 * p.N ^ (-1 + p.β) := by
    have hE1' : E1 ≤ 64 * p.N ^ (-1 + p.β) := by
      rw [hE1def]; unfold envScale
      have : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
      rw [this, mul_one]; exact hgr64
    linarith
  have hmaxE : max (envScale p R 1 t) 0 = E1 := by rw [hE1def] at hE10 ⊢; exact max_eq_left hE10
  have hσ0 : 0 ≤ B.sigma κ := by unfold Layer.Background.sigma; exact Real.sqrt_nonneg _
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = 1 + Cb j' * Real.log p.N ^ Cb j' * B.sigma κ := ⟨_, rfl⟩
  have hlc0 : 0 ≤ Real.log p.N ^ Cb j' := Real.rpow_nonneg hlog0 _
  have hr₁1 : 1 ≤ r₁ := by
    have : 0 ≤ Cb j' * Real.log p.N ^ Cb j' * B.sigma κ := mul_nonneg (mul_nonneg hCb0 hlc0) hσ0
    linarith only [this, hr₁]
  have hr₁0 : 0 ≤ r₁ := zero_le_one.trans hr₁1
  have hLr₁ : L + bbar * B.sigma κ = L * r₁ := by rw [hbbar, hr₁]; ring
  have hΛ0 : 0 ≤ p.N ^ (2 * p.β) := zero_le_one.trans hΛ1
  have hLbR : (1 : ℝ) ≤ (Lb : ℝ) := by rw [hLbdef]; exact_mod_cast Nat.one_le_two_pow
  have hLb0 : (0 : ℝ) ≤ (Lb : ℝ) := zero_le_one.trans hLbR
  have hrGk : ∀ n ≤ k, Layer.rowG cA n ≤ Layer.rowG cA k := fun n hn ↦ by
    unfold Layer.rowG; exact pow_le_pow_right₀ hcA1 (Nat.pow_le_pow_left (by omega) 2)
  have hrG1 : ∀ n, 1 ≤ Layer.rowG cA n := fun n ↦ one_le_pow₀ hcA1
  have hP2L : K.P ^ 2 ≤ L := hBT.planar.P2_le
  have hAi : ∀ i ≤ k, ((1 : ℕ) : ℝ) * A i t ≤
      (CωS * Real.log p.N ^ CωS * E1) * (L * r₁ * p.N ^ (2 * p.β)) ^ i := by
    intro i hi
    have hCi : Cω i ≤ CωS := by
      rw [hCωS]; exact Finset.single_le_sum (fun a _ ↦ hCω0 a) (Finset.mem_range.mpr (by omega))
    have hlogi : Real.log p.N ^ Cω i ≤ Real.log p.N ^ CωS :=
      Real.rpow_le_rpow_of_exponent_le hlog1 hCi
    have hlp : Layer.lamPow p i = (p.N ^ (2 * p.β)) ^ i := by
      unfold Layer.lamPow; rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    rw [Nat.cast_one, one_mul]
    change Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 t) 0 *
        Layer.lamPow p i ≤ _
    rw [hmaxE, hLr₁, hlp]
    calc Cω i * Real.log p.N ^ Cω i * (L * r₁) ^ i * E1 * (p.N ^ (2 * p.β)) ^ i
        = (Cω i * Real.log p.N ^ Cω i * E1) * (L * r₁ * p.N ^ (2 * p.β)) ^ i := by
          rw [mul_pow (L * r₁)]; ring
      _ ≤ (CωS * Real.log p.N ^ CωS * E1) * (L * r₁ * p.N ^ (2 * p.β)) ^ i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul hCi hlogi (Real.rpow_nonneg hlog0 _) hCωS0) hE10)
            (pow_nonneg (mul_nonneg (mul_nonneg hL0 hr₁0) hΛ0) _)
  obtain ⟨Bh, hBh⟩ : ∃ Bh : ℝ, Bh =
      p.N * Lb * (CA * K.P ^ eA * Layer.rowG cA k * p.gauge Cg ^ 2 *
        (p.gammaStar * p.ell) ^ (Mβ + 1)) :=
    ⟨_, rfl⟩
  have hBh0 : 0 ≤ Bh := by rw [hBh]; have := hrG1 k; positivity
  have hBRle : ∀ m ≤ k, BR m t ≤ Bh * (2 * L) ^ m := by
    intro m hm
    have h2L : L + K.P ^ 2 ≤ 2 * L := by linarith only [hP2L]
    have hLP0 : 0 ≤ L + K.P ^ 2 := by positivity
    rw [hBRdef, hBh]
    have := hrG1 m
    calc p.N * Lb * (CA * K.P ^ eA * Layer.rowG cA m * (L + K.P ^ 2) ^ m * p.gauge Cg ^ 2 *
        (p.gammaStar * p.ell) ^ (Mβ + 1))
        ≤ p.N * Lb * (CA * K.P ^ eA * Layer.rowG cA k * (2 * L) ^ m * p.gauge Cg ^ 2 *
          (p.gammaStar * p.ell) ^ (Mβ + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left (hrGk m hm) (by positivity))
              (pow_le_pow_left₀ hLP0 h2L m)
              (pow_nonneg hLP0 _) (by have := hrG1 k; positivity)) (by positivity)) (by positivity))
                (by positivity)
      _ = _ := by ring
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = 2 ^ k * 4 ^ k * (CωS * Real.log p.N ^ CωS) *
      (CA * K.P ^ eA * Layer.rowG cA k * p.gauge Cg ^ 2) * Lb :=
    ⟨_, rfl⟩
  have hK00 : 0 ≤ K0 := by rw [hK0]; have := hrG1 k; positivity
  have hconv : ∀ n ≤ j', ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ((((1 : ℕ) : ℝ) * A i t) * BR (n - i) t) ≤
      4 ^ k * ((CωS * Real.log p.N ^ CωS * E1) * Bh) * (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ n := by
    intro n hn
    have hnk : n ≤ k := hn.trans hj'k
    have hxy : L * r₁ * p.N ^ (2 * p.β) + 2 * L ≤ 2 * (L * (2 * r₁ * p.N ^ (2 * p.β))) := by
      have h1 : 1 ≤ r₁ * p.N ^ (2 * p.β) := one_le_mul_of_one_le_of_one_le hr₁1 hΛ1
      nlinarith only [h1, hL0]
    have h24 : (2 : ℝ) ^ n ≤ 4 ^ k :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) n).trans
        (pow_le_pow_right₀ (by norm_num) hnk)
    calc _ ≤ (CωS * Real.log p.N ^ CωS * E1) * Bh * (L * r₁ * p.N ^ (2 * p.β) + 2 * L) ^ n :=
          Layer.sum_choose_mul_le_mul_add_pow (fun i _ ↦ hBR0 i t) (by positivity) (by positivity)
            (fun i hi ↦ hAi i (hi.trans hnk)) (fun i hi ↦ hBRle i (hi.trans hnk))
      _ ≤ (CωS * Real.log p.N ^ CωS * E1) * Bh *
          (2 ^ n * (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ n) := by
          rw [← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxy n) (by positivity)
      _ ≤ _ := by
          rw [mul_left_comm]
          exact (mul_le_mul_of_nonneg_right h24 (by positivity)).trans_eq (by ring)
  have hKE : 2 ^ k * (4 ^ k * ((CωS * Real.log p.N ^ CωS * E1) * Bh)) =
      K0 * (E1 * (p.N * (p.gammaStar * p.ell) ^ (Mβ + 1))) := by
    rw [hK0, hBh]; ring
  have hGθb : ∀ n ≤ j', Gθ n t ≤ (K0 * (E1 * (p.N * (p.gammaStar * p.ell) ^ (Mβ + 1)))) *
      (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ n := by
    intro n hn
    rw [hGθdef, ← hKE]
    calc 2 ^ k * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ((((1 : ℕ) : ℝ) * A i t) * BR (n - i) t)
        ≤ 2 ^ k * (4 ^ k * ((CωS * Real.log p.N ^ CωS * E1) * Bh) *
          (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ n) :=
          mul_le_mul_of_nonneg_left (hconv n hn) (by positivity)
      _ = _ := by ring
  have hGωb : ∀ n ≤ j', Gω n t ≤
      (K0 * (Lb * (p.N * sq)) * (E1 * (p.N * (p.gammaStar * p.ell) ^ (Mβ + 1)))) *
      (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ n := by
    intro n hn
    have hsum : ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ((B.nu κ p.N * (((1 : ℕ) : ℝ) * A i t) * Lb) * BR (n - i) t) =
        (B.nu κ p.N * Lb) * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ((((1 : ℕ) : ℝ) * A i t) * BR (n - i) t) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hGωdef]
    dsimp only
    rw [hsum, hν]
    calc 2 ^ k * (p.N * sq * Lb * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ((((1 : ℕ) : ℝ) * A i t) * BR (n - i) t))
        ≤ 2 ^ k * (p.N * sq * Lb *
          (4 ^ k * ((CωS * Real.log p.N ^ CωS * E1) * Bh) *
            (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hconv n hn) (by positivity))
            (by positivity)
      _ = (p.N * sq * Lb) * (2 ^ k * (4 ^ k * ((CωS * Real.log p.N ^ CωS * E1) * Bh))) *
          (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ n := by
          linarith
      _ = _ := by rw [hKE]; ring
  have hT0 : ∀ (Lr : ℕ), 0 ≤ p.N ^ (1 - 2 * p.β) * ((Lr : ℝ) + 1) * p.gammaStar *
      (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2) :=
    fun Lr ↦ by positivity
  have hSθb : ∑ a ∈ Finset.range (j' + 1),
      (p.N ^ (1 - 2 * p.β) * ((P'.om.L : ℝ) + 1) * p.gammaStar *
        (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gθ (j' - a) t ≤
      ∑ a ∈ Finset.range (j' + 1),
      (p.N ^ (1 - 2 * p.β) * ((P'.om.L : ℝ) + 1) * p.gammaStar *
        (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a *
        ((K0 * (E1 * (p.N * (p.gammaStar * p.ell) ^ (Mβ + 1)))) *
          (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ (j' - a)) :=
    Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (hGθb (j' - a) (Nat.sub_le _ _)) (pow_nonneg (hT0 _) _)
  have hSωb : ∑ a ∈ Finset.range (j' + 1),
      (p.N ^ (1 - 2 * p.β) * ((P'.th.L : ℝ) + 1) * p.gammaStar *
        (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gω (j' - a) t ≤
      ∑ a ∈ Finset.range (j' + 1),
      (p.N ^ (1 - 2 * p.β) * ((P'.th.L : ℝ) + 1) * p.gammaStar *
        (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a *
        ((K0 * (Lb * (p.N * sq)) * (E1 * (p.N * (p.gammaStar * p.ell) ^ (Mβ + 1)))) *
          (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ (j' - a)) :=
    Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (hGωb (j' - a) (Nat.sub_le _ _)) (pow_nonneg (hT0 _) _)
  have hSθ0 : 0 ≤ ∑ a ∈ Finset.range (j' + 1),
      (p.N ^ (1 - 2 * p.β) * ((P'.om.L : ℝ) + 1) * p.gammaStar *
        (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gθ (j' - a) t :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (pow_nonneg (hT0 _) _) (hGθ0' _ _)
  have hSω0 : 0 ≤ ∑ a ∈ Finset.range (j' + 1),
      (p.N ^ (1 - 2 * p.β) * ((P'.th.L : ℝ) + 1) * p.gammaStar *
        (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gω (j' - a) t :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (pow_nonneg (hT0 _) _) (hGω0' _ _)
  obtain ⟨G', hG'⟩ : ∃ G' : ℝ, G' = Real.log p.N ^ |Cg| := ⟨_, rfl⟩
  have hGG' : p.gauge Cg ≤ G' := by
    rw [hG']; change Real.log p.N ^ Cg ≤ Real.log p.N ^ |Cg|
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (le_abs_self _)
  have hG'1 : 1 ≤ G' := hG1.trans hGG'
  have hCbk : Cb j' ≤ Cb k := hCbm _ _ hj'k
  have hCbk1 : 1 ≤ Cb k := hCb1 k
  have hCbk0 : 0 ≤ Cb k := zero_le_one.trans hCbk1
  have hσG : B.sigma κ ≤ G' := by
    have h1 : κ * B.Aflat ≤ p.gauge Cg * p.gauge Cg :=
      mul_le_mul hG.kappa.2.1 hG.Aflat.2 (zero_le_one.trans hG.Aflat.1) hG0
    have h2 : B.sigma κ ≤ p.gauge Cg := by
      unfold Layer.Background.sigma
      calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) := Real.sqrt_le_sqrt h1
        _ = p.gauge Cg := Real.sqrt_mul_self hG0
    exact h2.trans hGG'
  have hlk1 : 1 ≤ Real.log p.N ^ Cb k := Real.one_le_rpow hlog1 hCbk0
  have hlk0 : 0 ≤ Real.log p.N ^ Cb k := zero_le_one.trans hlk1
  have hr₁le : r₁ ≤ (1 + Cb k) * (Real.log p.N ^ Cb k * G') := by
    have h1 : Cb j' * Real.log p.N ^ Cb j' * B.sigma κ ≤ Cb k * (Real.log p.N ^ Cb k * G') := by
      calc Cb j' * Real.log p.N ^ Cb j' * B.sigma κ ≤ Cb k * Real.log p.N ^ Cb k * G' :=
            mul_le_mul (mul_le_mul hCbk
              (Real.rpow_le_rpow_of_exponent_le hlog1 hCbk) hlc0 hCbk0) hσG hσ0
              (mul_nonneg hCbk0 hlk0)
        _ = _ := by ring
    have h2 : (1 : ℝ) ≤ Real.log p.N ^ Cb k * G' := one_le_mul_of_one_le_of_one_le hlk1 hG'1
    rw [hr₁]; nlinarith only [h1, h2, hCbk1]
  have hLbR' : (Lb : ℝ) = (2 : ℝ) ^ Mβ := by rw [hLbdef]; push_cast; rfl
  have hkk : j' + (k - j') = k := by omega
  have hbase : 256 * ((k : ℝ) + 1) * Crp (j' + (k - j')) * ((Lb : ℝ) + 1) ^ 2 *
      (((Lb : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ k * K0 *
      p.gauge Cg ^ (Mβ + 3) * (4 * ((Lb : ℝ) + 1) * p.gauge Cg * (p.gauge Cg ^ 2 + 1) * r₁) ^ k ≤
      (256 * ((k : ℝ) + 1) * Crp k * (((2 : ℝ) ^ Mβ) + 1) ^ 2 * ((((2 : ℝ) ^ Mβ) + 1) * 2) ^ k *
        (2 ^ k * 4 ^ k * CωS * (CA * Layer.rowG cA k) * ((2 : ℝ) ^ Mβ)) *
          (8 * (((2 : ℝ) ^ Mβ) + 1) * (1 + Cb k)) ^ k) *
        Real.log p.N ^ (CωS + |Cg| * ((eA : ℝ) + Mβ + 6 * k + 5) + Cb k * k) := by
    rw [hkk]
    exact Layer.time_rates_force_good_RX_aux_absorb k Mβ eA (p.gauge Cg) G' K.P
        (Lb : ℝ) K0 r₁ CωS CA
        (Layer.rowG cA k) (Cb k)
      (Real.log p.N) (Crp k) Cg hG1 hGG' hP0 hG.P hLb0 hLbR' hK0 hK00 (hrG1 k) hCA0 hCωS0 hr₁0 hr₁le
        hlog1 hG' (hCrp0 k)
  have habs : 256 * ((k : ℝ) + 1) * (Crp (j' + (k - j')) * (1 + CKs * p.N ^ (2 * p.β))) *
      ((Lb : ℝ) + 1) ^ 2 *
      (((Lb : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ k * (32 * K0) *
      p.gauge Cg ^ (Mβ + 3) * (4 * ((Lb : ℝ) + 1) * p.gauge Cg * (p.gauge Cg ^ 2 + 1) * r₁) ^ k ≤
        p.N ^ (7 / 4 : ℝ) := by
    have h := hN₇f p.N hN₇
    rw [← hp] at h
    have hfac : 1 + CKs * p.N ^ (2 * p.β) ≤ (1 + CKs) * p.N ^ (2 * p.β) := by
      nlinarith only [hΛ1, hCKs0]
    have hlhs0 : 0 ≤ 256 * ((k : ℝ) + 1) * Crp (j' + (k - j')) * ((Lb : ℝ) + 1) ^ 2 *
        (((Lb : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ k * K0 *
        p.gauge Cg ^ (Mβ + 3) * (4 * ((Lb : ℝ) + 1) * p.gauge Cg *
          (p.gauge Cg ^ 2 + 1) * r₁) ^ k := by
      have := hCrp0 (j' + (k - j')); positivity
    calc 256 * ((k : ℝ) + 1) * (Crp (j' + (k - j')) * (1 + CKs * p.N ^ (2 * p.β))) *
          ((Lb : ℝ) + 1) ^ 2 *
          (((Lb : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ k * (32 * K0) *
          p.gauge Cg ^ (Mβ + 3) * (4 * ((Lb : ℝ) + 1) * p.gauge Cg * (p.gauge Cg ^ 2 + 1) * r₁) ^ k
        = 32 * ((256 * ((k : ℝ) + 1) * Crp (j' + (k - j')) * ((Lb : ℝ) + 1) ^ 2 *
          (((Lb : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ k * K0 *
          p.gauge Cg ^ (Mβ + 3) * (4 * ((Lb : ℝ) + 1) * p.gauge Cg * (p.gauge Cg ^ 2 + 1) * r₁) ^
            k) * (1 + CKs * p.N ^ (2 * p.β))) := by
          ring
      _ ≤ 32 *
          (((256 * ((k : ℝ) + 1) * Crp k * (((2 : ℝ) ^ Mβ) + 1) ^ 2 *
            ((((2 : ℝ) ^ Mβ) + 1) * 2) ^ k *
            (2 ^ k * 4 ^ k * CωS * (CA * Layer.rowG cA k) * ((2 : ℝ) ^ Mβ)) *
              (8 * (((2 : ℝ) ^ Mβ) + 1) * (1 + Cb k)) ^ k) *
            Real.log p.N ^ (CωS + |Cg| * ((eA : ℝ) + Mβ + 6 * k + 5) + Cb k * k)) * ((1 + CKs) *
              p.N ^ (2 * p.β))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hbase hfac (by positivity) (le_trans hlhs0 hbase))
            (by norm_num)
      _ =
          ((32 * (256 * ((k : ℝ) + 1) * Crp k * (((2 : ℝ) ^ Mβ) + 1) ^ 2 *
            ((((2 : ℝ) ^ Mβ) + 1) * 2) ^ k *
            (2 ^ k * 4 ^ k * CωS * (CA * Layer.rowG cA k) * ((2 : ℝ) ^ Mβ)) *
              (8 * (((2 : ℝ) ^ Mβ) + 1) * (1 + Cb k)) ^ k) * (1 + CKs)) *
            Real.log p.N ^ (CωS + |Cg| * ((eA : ℝ) + Mβ + 6 * k + 5) + Cb k * k)) * p.N ^ (2 *
              p.β) := by ring
      _ ≤ p.N ^ (7 / 4 - 2 * p.β) * p.N ^ (2 * p.β) := mul_le_mul_of_nonneg_right h hΛ0
      _ = p.N ^ (7 / 4 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hC0'0 : 0 ≤ Crp (j' + (k - j')) * (1 + CKs * p.N ^ (2 * p.β)) :=
    mul_nonneg (hCrp0 _) (add_nonneg zero_le_one (mul_nonneg hCKs0 hΛ0))
  have hC0le : Crp (j' + (k - j')) ≤ Crp (j' + (k - j')) * (1 + CKs * p.N ^ (2 * p.β)) :=
    le_mul_of_one_le_right (hCrp0 _) (le_add_of_nonneg_right (mul_nonneg hCKs0 hΛ0))
  obtain ⟨hθa, hωa⟩ := Layer.time_rates_force_good_RX_aux_fin k j' Mβ hj'k p.N p.β (p.gauge Cg)
      p.gammaStar K.P L (Lb : ℝ)
    ((P'.om.L : ℕ) : ℝ) ((P'.th.L : ℕ) : ℝ) (p.gammaStar * p.ell) (E1 / 32) sq (p.N ^ (2 * p.β)) r₁
    (Crp (j' + (k - j')) * (1 + CKs * p.N ^ (2 * p.β))) (32 * K0) _ _
    hN1 hβp hβ80' hexpo' hγ1 hG.gammaStar hP2L hL1 hLbR (Nat.cast_nonneg _)
      (by exact_mod_cast hLb.1)
    (Nat.cast_nonneg _) (by exact_mod_cast hLb.2) hρpos
    (by change p.gammaStar * p.N ^ (-(2 * p.β)) ≤
         _; exact mul_le_mul_of_nonneg_right hG.gammaStar (Real.rpow_nonneg hNpos.le _))
    (div_nonneg hE10 (by norm_num)) hE1 hsq0 hsqG rfl hr₁1 hC0'0 (mul_nonneg (by norm_num) hK00)
    (by simpa only [time_rates_force_good_RX_ring_s_cyl_1_aux_k32a] using hSθb)
    (by simpa only [time_rates_force_good_RX_ring_s_cyl_1_aux_k32b] using hSωb) hSθ0 hSω0 habs
  have hPw0 : 0 ≤ (p.N * (((P'.om.L : ℕ) : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ (k - j') := by
    positivity
  have hQw0 : 0 ≤ (p.N * (((P'.th.L : ℕ) : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ (k - j') := by
    positivity
  have hθb :=
    le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0le
    (by positivity : (0 : ℝ) ≤ ((P'.om.L : ℕ) : ℝ) + 1)) hPw0) hSθ0) hθa
  have hcoef : CKs * Crp (j' + (k - j')) ≤
      4 * (2 * (p.gammaStar * p.ell)) * (Crp (j' + (k - j')) * (1 + CKs * p.N ^ (2 * p.β))) := by
    have h1 : CKs * Crp (j' + (k - j')) ≤
        (p.gammaStar * p.ell) * (Crp (j' + (k - j')) * (CKs * p.N ^ (2 * p.β))) := by
      have e : (p.gammaStar * p.ell) * (Crp (j' + (k - j')) * (CKs * p.N ^ (2 * p.β))) =
          (CKs * Crp (j' + (k - j'))) * (p.N ^ (2 * p.β) * (p.gammaStar * p.ell)) := by ring
      rw [e]
      exact le_mul_of_one_le_right (mul_nonneg hCKs0 (hCrp0 _)) hlamell
    have h2 : (p.gammaStar * p.ell) * (Crp (j' + (k - j')) * (CKs * p.N ^ (2 * p.β))) ≤
        (p.gammaStar * p.ell) * (Crp (j' + (k - j')) * (1 + CKs * p.N ^ (2 * p.β))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (hCrp0 _)) hρpos.le
    have h3 : (p.gammaStar * p.ell) * (Crp (j' + (k - j')) * (1 + CKs * p.N ^ (2 * p.β))) ≤
        4 * (2 * (p.gammaStar * p.ell)) * (Crp (j' + (k - j')) * (1 + CKs * p.N ^ (2 * p.β))) := by
      have : 0 ≤ (p.gammaStar * p.ell) * (Crp (j' + (k - j')) * (1 + CKs * p.N ^ (2 * p.β))) :=
        mul_nonneg hρpos.le hC0'0
      linarith
    exact h1.trans (h2.trans h3)
  have hωb :
      CKs * (Crp (j' + (k - j')) * (((P'.th.L : ℕ) : ℝ) + 1) *
        (p.N * (((P'.th.L : ℕ) : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ (k - j') *
      ∑ a ∈ Finset.range (j' + 1),
        (p.N ^ (1 - 2 * p.β) * (((P'.th.L : ℕ) : ℝ) + 1) * p.gammaStar *
          (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gω (j' - a) t) ≤
      L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16 := by
    refine le_trans ?_ hωa
    have hY : 0 ≤ (((P'.th.L : ℕ) : ℝ) + 1) *
        (p.N * (((P'.th.L : ℕ) : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ (k - j') *
        ∑ a ∈ Finset.range (j' + 1),
          (p.N ^ (1 - 2 * p.β) * (((P'.th.L : ℕ) : ℝ) + 1) * p.gammaStar *
            (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gω (j' - a) t :=
      mul_nonneg (mul_nonneg (by positivity) hQw0) hSω0
    calc CKs * (Crp (j' + (k - j')) * (((P'.th.L : ℕ) : ℝ) + 1) *
        (p.N * (((P'.th.L : ℕ) : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ (k - j') *
          ∑ a ∈ Finset.range (j' + 1),
            (p.N ^ (1 - 2 * p.β) * (((P'.th.L : ℕ) : ℝ) + 1) * p.gammaStar *
              (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gω (j' - a) t)
        = (CKs * Crp (j' + (k - j'))) *
          ((((P'.th.L : ℕ) : ℝ) + 1) *
            (p.N * (((P'.th.L : ℕ) : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ (k - j') *
          ∑ a ∈ Finset.range (j' + 1),
            (p.N ^ (1 - 2 * p.β) * (((P'.th.L : ℕ) : ℝ) + 1) * p.gammaStar *
              (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gω (j' - a) t) := by
          ring
      _ ≤ (4 * (2 * (p.gammaStar * p.ell)) * (Crp (j' + (k - j')) * (1 + CKs * p.N ^ (2 * p.β)))) *
          ((((P'.th.L : ℕ) : ℝ) + 1) *
            (p.N * (((P'.th.L : ℕ) : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ (k - j') *
          ∑ a ∈ Finset.range (j' + 1),
            (p.N ^ (1 - 2 * p.β) * (((P'.th.L : ℕ) : ℝ) + 1) * p.gammaStar *
              (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gω (j' - a) t) :=
          mul_le_mul_of_nonneg_right hcoef hY
      _ = _ := by ring
  unfold velFormRing
  exact hgoal _ _ (hOm.trans (ENNReal.ofReal_le_ofReal hθb))
      (hω'.trans (ENNReal.ofReal_le_ofReal hωb))

/-- Time rates of the `RX` term: past a threshold in `N`, the `j'`-th time derivatives of the swirl
and vorticity `RX` parts of the good force of piece `jp` have combined norm of order `m0 - j'` at
most `L ^ j' N ^ (-1/4) / 8`. -/
theorem time_rates_force_good_RX_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              Def46r.FgG_RX B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
              velCnormRing g (B.xc t) (p.m0 - j')
                (velFormRing Kop (B.xc t) (fun x ↦
                  iteratedDerivWithin j' (fun s ↦
                    Def46r.FgO_RX B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2)
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨N₀, hg0⟩ := cnorm_phase_remainder_forces_le_ring g Kop hK Pr β Cg
  obtain ⟨N₁, hpos⟩ := time_rates_force_good_RX_ring_s_cyl_0_aux_pos g Kop hK Pr β Cg hCg
  refine ⟨max (max N₀ 16) N₁, ?_⟩
  intro p hp hN κ B R K Nprev hH hGl hA hRh hNp j L hBT hNL j' hj' hj'm t ht jp hjp hjpM
  have hN₀ : N₀ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN16 : (16 : ℝ) ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₁ : N₁ ≤ p.N := le_trans (le_max_right _ _) hN
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith
  rcases Nat.eq_zero_or_pos j' with hj0 | hj1
  · subst hj0
    obtain ⟨hθ0, hω0⟩ := hg0 p hp hN₀ R K Nprev hH hA jp hjp hjpM t ht
    simp only [iteratedDerivWithin_zero, Nat.sub_zero, pow_zero, one_mul]
    have hroom : p.N ^ (-(2 : ℝ)) ≤ p.N ^ (-(1 / 4 : ℝ)) / 16 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
      have h1 : p.N ^ (-(2 : ℝ)) * 16 ≤ p.N ^ (-(2 : ℝ)) * p.N :=
        mul_le_mul_of_nonneg_left hN16 (Real.rpow_nonneg hNpos.le _)
      have h2 : p.N ^ (-(2 : ℝ)) * p.N = p.N ^ (-(1 : ℝ)) := by
        rw [show p.N ^ (-(2 : ℝ)) * p.N = p.N ^ (-(2 : ℝ)) * p.N ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hNpos]
        norm_num
      have h3 : p.N ^ (-(1 : ℝ)) ≤ p.N ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      linarith
    have h0 : 0 ≤ p.N ^ (-(1 / 4 : ℝ)) / 16 := by positivity
    calc Analysis.cnorm p.m0 (fun x ↦ Def46r.FgG_RX B R p.N (pieceFam Pr p R Nprev jp) jp t x) +
          velCnormRing g (B.xc t) p.m0 (velFormRing Kop (B.xc t) fun x ↦
            Def46r.FgO_RX B R p.N (pieceFam Pr p R Nprev jp) jp t x)
        ≤ ENNReal.ofReal (p.N ^ (-(1 / 4 : ℝ)) / 16) + ENNReal.ofReal (p.N ^ (-(1 / 4 : ℝ)) / 16) :=
          add_le_add (hθ0.trans (ENNReal.ofReal_le_ofReal hroom))
            (hω0.trans (ENNReal.ofReal_le_ofReal hroom))
      _ = ENNReal.ofReal (p.N ^ (-(1 / 4 : ℝ)) / 8) := by
        rw [← ENNReal.ofReal_add h0 h0]; congr 1; ring
  · exact hpos p hp hN₁ R K Nprev hH hGl hA hRh hNp j L hBT hNL j' hj' hj'm hj1 t ht jp hjp hjpM

end Layer
end Ring
end EulerBlowup
