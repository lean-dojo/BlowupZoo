/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.PresentationCalculus
import BoussinesqBlowup.Kit.ParamLinearOp
import EulerBlowup.Layer.Recipe.RowsG5O12.QuadraticSources
import EulerBlowup.Layer.TimeRates.Kinematics.RowO3
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import EulerBlowup.Layer.TimeRates.PresRows

public import EulerBlowup.Layer.TimeRates.NonlocalShear
import CAS.CEGA
import BoussinesqBlowup.Layer.TimeRates.Force.Total.Quadratic

/-!
# Time rates of the quadratic stretching term

The quadratic stretching term `stretchQuadO` of the good force is smooth in time, supported in a
fixed ball, and its time derivatives are small in the norm of the layer
(`cnorm_iteratedDerivWithin_quad_le_ring`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

variable {g : RingGeom}

set_option maxHeartbeats 1000000 in
-- 327320 heartbeats: 29 `positivity`, 20 `simp`, 18 `linarith`; 678-line proof, 53-line statement
/-- The time derivatives of the quadratic forcings `FgG_quad`, `quadO` and `stretchQuadO` of a piece
have small `C^m` norm, and the last two are smooth with support in the ring ball. -/
theorem cnorm_iteratedDerivWithin_quad_le_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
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
          (Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              Def46r.FgG_quad B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) ∧
          (ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin j' (fun s ↦
            Analysis.Pres.P0 (Def46r.quadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x)
            (Icc B.tIn B.τ) t) ∧
            HasCompactSupport (fun x ↦
              iteratedDerivWithin j' (fun s ↦
                Analysis.Pres.P0 (Def46r.quadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x)
              (Icc B.tIn B.τ) t) ∧
            tsupport (fun x ↦ iteratedDerivWithin j' (fun s ↦
              Analysis.Pres.P0 (Def46r.quadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x)
              (Icc B.tIn B.τ) t) ⊆
              Metric.closedBall 0 g.R₀) ∧
          (∀ x, ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦
            Analysis.Pres.P0 (Def46r.quadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x)
            (Icc B.tIn B.τ) t) ∧
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              Analysis.Pres.P0 (Def46r.quadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x)
            (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) * p.N ^ (-(1 / 28 : ℝ)) / 64)) ∧
          ((ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin j' (fun s ↦
            Analysis.Pres.P0 (Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x)
            (Icc B.tIn B.τ) t) ∧
            HasCompactSupport (fun x ↦
              iteratedDerivWithin j' (fun s ↦
                Analysis.Pres.P0 (Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x)
              (Icc B.tIn B.τ) t) ∧
            tsupport (fun x ↦ iteratedDerivWithin j' (fun s ↦
              Analysis.Pres.P0 (Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x)
              (Icc B.tIn B.τ) t) ⊆
              Metric.closedBall 0 g.R₀) ∧
          (∀ x, ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦
            Analysis.Pres.P0 (Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x)
            (Icc B.tIn B.τ) t) ∧
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              Analysis.Pres.P0 (Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x)
            (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) * p.N ^ (-(1 / 28 : ℝ)) / 64)) := by
  -- the bounds do not use the facts `hK` about the Biot–Savart operator
  have _ := hK
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hp _ ↦ absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ80⟩ := hβ
  set Lb : ℕ := 2 ^ Mβ with hLbdef
  choose Cq' hCq0' eq' hquad using fun jm ↦ timeRows_quad_pres_ring g jm k Mβ Lb
  choose Cs hCs0 es hstr using fun jm ↦ timeRows_stretch_pres_ring g jm k Mβ Lb
  obtain ⟨Cq, hCqdef⟩ : ∃ Cq : ℕ → ℝ, Cq = fun a ↦ Cq' a + Cs a := ⟨_, rfl⟩
  obtain ⟨eq, heqdef⟩ : ∃ eq : ℕ → ℕ, eq = fun a ↦ eq' a + es a := ⟨_, rfl⟩
  have hCq0 : ∀ a, 0 ≤ Cq a := fun a ↦ by rw [hCqdef]; exact add_nonneg (hCq0' a) (hCs0 a)
  have hCq'le : ∀ a, Cq' a ≤ Cq a := fun a ↦ by rw [hCqdef]; simp only; linarith [hCs0 a]
  have hCsle : ∀ a, Cs a ≤ Cq a := fun a ↦ by rw [hCqdef]; simp only; linarith [hCq0' a]
  have heq'le : ∀ a, eq' a ≤ eq a := fun a ↦ by rw [heqdef]; simp only; omega
  have hesle : ∀ a, es a ≤ eq a := fun a ↦ by rw [heqdef]; simp only; omega
  choose Cw hCw0 hPMw using fun jm ↦ timeRows_PMweights_ring g jm k Mβ
  set CwS : ℝ := ∑ a ∈ Finset.range (k + 2), Cw a with hCwS
  have hCwS0 : 0 ≤ CwS := Finset.sum_nonneg fun a _ ↦ hCw0 a
  obtain ⟨Cω, hCω0, N₁, hkit⟩ := rpk_s_for_2_aux_kit g Pr β Cg hCg (k + 2 * Mβ + 2)
  obtain ⟨Cx, Cb, hCxb, hCbm, N₂, hamp⟩ := timeRows_kin_ring g β Cg hCg
  have hCb1 : ∀ n, 1 ≤ Cb n := fun n ↦ (hCxb n).2
  obtain ⟨c, hc1, N₃, hpf⟩ := timeRows_phaseFactors_ring g β Cg
  obtain ⟨N₄, hN₄f⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by positivity)
  set CqS : ℝ := ∑ a ∈ Finset.range (k + 2), Cq a with hCqS
  set eS : ℕ := ∑ a ∈ Finset.range (k + 2), eq a with heS
  set CωS : ℝ := ∑ a ∈ Finset.range (k + 2), Cω a with hCωS
  have hCωS0 : 0 ≤ CωS := Finset.sum_nonneg fun a _ ↦ hCω0 a
  obtain ⟨N₅, hN₅f⟩ := Layer.polylog_absorb
    (1024 * ((k : ℝ) + 1) ^ 2 * (Mβ : ℝ) * (((2 : ℝ) ^ Mβ : ℝ) + 1) ^ 4 * CqS) 0 (1 / 28)
    (by norm_num)
  obtain ⟨N₆, hN₆f⟩ := Layer.polylog_absorb ((3 + 2 * c) ^ eS) (|Cg| * (2 * eS)) (1 / 28)
    (by norm_num)
  obtain ⟨N₇, hN₇f⟩ := Layer.polylog_absorb (1024 * CωS ^ 2) (2 * CωS) (1 / 28) (by norm_num)
  obtain ⟨N₈, hN₈f⟩ := Layer.polylog_absorb ((2 * (1 + Cb k) * Layer.rowG c (k + 1)) ^ k)
    (k * (Cb k + 4 * |Cg|)) (1 / 28) (by norm_num)
  obtain ⟨N₉, hN₉f⟩ := Layer.polylog_absorb 1 (3 * |Cg|) (1 / 28) (by norm_num)
  obtain ⟨N₁₀, hN₁₀f⟩ := Layer.polylog_absorb (4 ^ k * (1 + CwS)) 0 (1 / 28) (by norm_num)
  refine ⟨max N₁ (max N₂ (max N₃ (max N₄ (max N₅ (max N₆ (max N₇ (max N₈ (max N₉ N₁₀)))))))),
    ?_⟩
  intro p hp hN κ B R K Nprev hS _ hA _ _ j L hBT hNL j' hj' hj'm t ht jp hjp hjpM
  simp only [max_le_iff] at hN
  obtain ⟨hN₁, hN₂, hN₃, hN₄, hN₅, hN₆, hN₇, hN₈, hN₉, hN₁₀⟩ := hN
  have hG := hS.gauge
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hjMβ : jp ≤ Mβ := hM ▸ hjpM
  have hj'k : j' ≤ k := hm0 ▸ hj'm
  have hBT' : BgTimeDataRing κ p B K j' L := bgTimeDataRing_mono hBT hj'
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hG1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  have hpow : 2 ^ jp ≤ Lb := Nat.pow_le_pow_right (by norm_num) hjMβ
  have hLb0 : (0 : ℝ) ≤ Lb := Nat.cast_nonneg Lb
  set bbar : ℝ := Cb j' * Real.log p.N ^ Cb j' * L with hbbar
  have hCb0 : 0 ≤ Cb j' := zero_le_one.trans (hCb1 j')
  have hbbar0 : 0 ≤ bbar := by positivity
  have hB : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    have h1 := hCbm a j' ha
    calc _ ≤ Cb a * Real.log p.N ^ Cb a * L ^ (a + 1) :=
          (hamp p hp hN₂ R K Nprev hS hA j' L hBT').2.2 a ha s hs
      _ ≤ Cb j' * Real.log p.N ^ Cb j' * L ^ (a + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h1)
            (Real.rpow_nonneg hlog0 _) hCb0) (pow_nonneg hL0 _)
      _ = bbar * L ^ a := by rw [hbbar, pow_succ]; ring
  have hPT := hpf p hp hN₃ R K Nprev hS hA j' L hBT' (p.gauge Cg ^ 2)
    (Xt_le_gauge_ring g Cg p R K Nprev hS) hL1
  have hPH : ∀ s ∈ Icc B.tIn B.τ,
      PhaseRegimeRing g (R.X s) Mβ p.gammaStar K.CX (p.gammaStar * p.ell) :=
    fun s hs ↦ hM ▸ hS.phase s hs
  have hrG1 : ∀ n, 1 ≤ Layer.rowG c n := fun n ↦ one_le_pow₀ hc1
  have hxcR : ∀ n, 1 ≤ n → n ≤ j' + 1 → ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin n B.xc (Icc B.tIn B.τ) s‖ ≤
        K.P * (Layer.rowG c (j' + 1) * (L + K.P ^ 2)) ^ n := by
    intro n hn hnj s hs
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    refine (hBT'.dtXc i (by omega) s hs).trans (mul_le_mul_of_nonneg_left ?_ hP0)
    have hΘ1 : L ≤ Layer.rowG c (j' + 1) * (L + K.P ^ 2) := by
      linarith [mul_nonneg (sub_nonneg.2 (hrG1 (j' + 1))) hL0,
        mul_nonneg (zero_le_one.trans (hrG1 (j' + 1))) (sq_nonneg K.P)]
    calc L ^ i ≤ L ^ (i + 1) := pow_le_pow_right₀ hL1 (by omega)
      _ ≤ (Layer.rowG c (j' + 1) * (L + K.P ^ 2)) ^ (i + 1) := pow_le_pow_left₀ hL0 hΘ1 _
  obtain ⟨hr0lam, hμ⟩ : g.r₀⁻¹ ≤ p.N ^ (2 * p.β) ∧ K.P ≤ p.N ^ (2 * p.β) := by
    have h := hN₄f p.N hN₄
    rw [one_mul, ← hp] at h
    exact ⟨hS.r0_gauge.2.trans h, hG.P.trans h⟩
  obtain ⟨hΛ1, -, hPcs⟩ := hkit p hp hN₁ R K Nprev hS hA j' L hBT' hNL bbar hbbar0 hB
  set A : ℕ → ℝ → ℝ := fun i t ↦
    Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 t) 0 *
      Layer.lamPow p i
  set P₁ := pieceFam Pr p R Nprev jp jp
  set S₁ := sumTo (pieceFam Pr p R Nprev jp) jp
  set S₂ := sumTo (pieceFam Pr p R Nprev jp) (jp - 1)
  obtain ⟨hzP, hLP, hEP, -, hspP, hθP, -, -⟩ := hPcs jp hjp hjpM 1 P₁ (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hzS1, hLS1, hES1, -, hspS1, -, -, -⟩ := hPcs jp hjp hjpM jp S₁ (Or.inr ⟨le_rfl, rfl⟩)
  obtain ⟨hzS2, hLS2, hES2, -, hspS2, -, -, -⟩ :=
    hPcs jp hjp hjpM (jp - 1) S₂ (Or.inr ⟨Nat.sub_le _ _, rfl⟩)
  have hA0 : ∀ i t, 0 ≤ A i t := fun i t ↦ by simpa only [Nat.cast_one, one_mul] using hθP i t
  set F : ℕ → ℕ → ℝ → ℝ := fun cnt i t ↦ (cnt : ℝ) * A i t
  set G : ℕ → ℕ → ℝ → ℝ := fun cnt i t ↦ B.nu κ p.N * F cnt i t
  have hF0 : ∀ cnt i t, 0 ≤ F cnt i t := fun cnt i t ↦ mul_nonneg (Nat.cast_nonneg _) (hA0 i t)
  have hG0 : ∀ cnt i t, 0 ≤ G cnt i t := fun cnt i t ↦ mul_nonneg hν0 (hF0 cnt i t)
  have hGL0 : ∀ cnt i t, 0 ≤ G cnt i t * Lb := fun cnt i t ↦ mul_nonneg (hG0 cnt i t) hLb0
  have hTrig : ∀ (cnt : ℕ) (Q : Analysis.Pres), Q.L ≤ Lb →
      (∀ l, 1 ≤ l → ∀ q, Layer.EnvTimeRows (Icc B.tIn B.τ) (Q.g l q) (p.gammaStar * p.ell)
        (fun i t ↦ G cnt i t * l) (p.N ^ (2 * p.β)) (p.N * l) (j' + 1) (k + 2 * Mβ + 2)) →
      ∀ l, 1 ≤ l → l ≤ (Layer.omToTrig Q).L → ∀ s,
        Layer.EnvTimeRows (Icc B.tIn B.τ) ((Layer.omToTrig Q).g l s) (p.gammaStar * p.ell)
          (fun i t ↦ G cnt i t * Lb) (p.N ^ (2 * p.β)) (p.N * l) (j' + 1) (k + 2 * Mβ + 2) := by
    intro cnt Q hQ hE l hl hlL
    refine Layer.timeRows_rowOm_quad_auxTomTrig _ _ fun q ↦
      BoussinesqBlowup.Layer.timeRows_rowTh_quad_aux_etrMono (hE l hl q) fun n _ t _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlL.trans hQ) (hG0 cnt n t)
  have hTr₁ := hTrig jp S₁.om (hLS1.2.trans hpow) fun l hl q ↦ (hES1 l hl q).2
  have hTr₂ := hTrig 1 P₁.om (hLP.2.trans hpow) fun l hl q ↦ (hEP l hl q).2
  have hzT₁ : ∀ s t, (Layer.omToTrig S₁.om).g 0 s t = fun _ ↦ 0 := fun s t ↦
    (Layer.omToTrig_harmonic_zero _ t fun q ↦ (hzS1 q t).2).2 s
  have hzT₂ : ∀ s t, (Layer.omToTrig P₁.om).g 0 s t = fun _ ↦ 0 := fun s t ↦
    (Layer.omToTrig_harmonic_zero _ t fun q ↦ (hzP q t).2).2 s
  have hq := hquad (j' + 1) hab B.xc hS.wf.node_ok hS.wf.smoothxc R.X p.gammaStar K.CX
    (p.gammaStar * p.ell) _ _ _ K.P hPH hPT K.P_one hxcR p.N hN1
  have hst := hstr (j' + 1) hab B.xc hS.wf.node_ok hS.wf.smoothxc R.X p.gammaStar K.CX
    (p.gammaStar * p.ell) _ _ _ K.P hPH hPT K.P_one hxcR p.N hN1
  obtain ⟨hs1, hr1⟩ := hq P₁.om S₁.th (G 1) (F jp) (p.N ^ (2 * p.β)) (hG0 1) (hF0 jp) hμ hr0lam
    (hLP.2.trans hpow) (hLS1.1.trans hpow) (fun s t ↦ (hzP s t).2) (fun s t ↦ (hzS1 s t).1)
    (fun l hl _ s ↦ (hEP l hl s).2) (fun l hl _ s ↦ (hES1 l hl s).1) 0 1
  obtain ⟨hs2, hr2⟩ := hq S₂.om P₁.th (G (jp - 1)) (F 1) (p.N ^ (2 * p.β)) (hG0 _) (hF0 1) hμ
    hr0lam (hLS2.2.trans hpow) (hLP.1.trans hpow) (fun s t ↦ (hzS2 s t).2)
    (fun s t ↦ (hzP s t).1) (fun l hl _ s ↦ (hES2 l hl s).2) (fun l hl _ s ↦ (hEP l hl s).1) 0 1
  obtain ⟨hs3, hr3⟩ := hq P₁.om (Layer.omToTrig S₁.om) (G 1) (fun i t ↦ G jp i t * Lb)
    (p.N ^ (2 * p.β)) (hG0 1) (hGL0 jp) hμ hr0lam (hLP.2.trans hpow)
    (hLS1.2.trans hpow : S₁.om.L ≤ Lb) (fun s t ↦ (hzP s t).2) hzT₁
    (fun l hl _ s ↦ (hEP l hl s).2) hTr₁ 0 1
  obtain ⟨hs4, hr4⟩ := hq S₂.om (Layer.omToTrig P₁.om) (G (jp - 1)) (fun i t ↦ G 1 i t * Lb)
    (p.N ^ (2 * p.β)) (hG0 _) (hGL0 1) hμ hr0lam (hLS2.2.trans hpow)
    (hLP.2.trans hpow : P₁.om.L ≤ Lb) (fun s t ↦ (hzS2 s t).2) hzT₂
    (fun l hl _ s ↦ (hES2 l hl s).2) hTr₂ 0 1
  obtain ⟨hs5, hr5⟩ := hst P₁.om (Layer.omToTrig S₁.om) (G 1) (fun i t ↦ G jp i t * Lb)
    (p.N ^ (2 * p.β)) (hG0 1) (hGL0 jp) hμ hr0lam (hLP.2.trans hpow)
    (hLS1.2.trans hpow : S₁.om.L ≤ Lb) (fun s t ↦ (hzP s t).2) hzT₁
    (fun l hl _ s ↦ (hEP l hl s).2) hTr₁ 0 1
  obtain ⟨hs6, hr6⟩ := hst S₂.om (Layer.omToTrig P₁.om) (G (jp - 1)) (fun i t ↦ G 1 i t * Lb)
    (p.N ^ (2 * p.β)) (hG0 _) (hGL0 1) hμ hr0lam (hLS2.2.trans hpow)
    (hLP.2.trans hpow : P₁.om.L ≤ Lb) (fun s t ↦ (hzS2 s t).2) hzT₂
    (fun l hl _ s ↦ (hES2 l hl s).2) hTr₂ 0 1
  have e1 := hr1 j' (Nat.le_succ _) t ht
  have e2 := hr2 j' (Nat.le_succ _) t ht
  have e3 := hr3 j' (Nat.le_succ _) t ht
  have e4 := hr4 j' (Nat.le_succ _) t ht
  have e5 := fun n (hn : n ≤ j') ↦ hr5 n (hn.trans (Nat.le_succ _)) t ht
  have e6 := fun n (hn : n ≤ j') ↦ hr6 n (hn.trans (Nat.le_succ _)) t ht
  obtain ⟨⟨hwsm, -, -⟩, -, hww⟩ := hPMw j' p K L hS.wf hBT' hL1 hBT.planar.P_le
  set D₁ := Analysis.Pres.dot (fun q ↦ vMpres g B.xc Mβ R.X p.N P₁.om q)
    (fun q ↦ Layer.presGrad R.X p.N q S₁.th) with hD₁
  set D₂ := Analysis.Pres.dot (fun q ↦ vMpres g B.xc Mβ R.X p.N S₂.om q)
    (fun q ↦ Layer.presGrad R.X p.N q P₁.th) with hD₂
  set D₃ := Analysis.Pres.dot (fun q ↦ vMpres g B.xc Mβ R.X p.N P₁.om q)
    (fun q ↦ Layer.presGrad R.X p.N q (Layer.omToTrig S₁.om)) with hD₃
  set D₄ := Analysis.Pres.dot (fun q ↦ vMpres g B.xc Mβ R.X p.N S₂.om q)
    (fun q ↦ Layer.presGrad R.X p.N q (Layer.omToTrig P₁.om)) with hD₄
  set D₅ := Analysis.Pres.mul (vMpres g B.xc Mβ R.X p.N P₁.om 1) (Layer.omToTrig S₁.om) with hD₅
  set D₆ := Analysis.Pres.mul (vMpres g B.xc Mβ R.X p.N S₂.om 1) (Layer.omToTrig P₁.om) with hD₆
  have hUM : ∀ (P : Analysis.Pres) (q : Fin 2), vMpres g B.xc p.M R.X p.N P q =
      vMpres g B.xc Mβ R.X p.N P q :=
    fun P q ↦ congrArg (fun M' : ℕ ↦ vMpres g B.xc M' R.X p.N P q) hM
  have hFθ : ∀ s x, Def46r.FgG_quad B R p.N (pieceFam Pr p R Nprev jp) jp s x =
      D₁.g 0 1 s x + D₂.g 0 1 s x := by
    intro s x
    change Analysis.Pres.coef (Analysis.Pres.dot (fun q ↦ vMpres g B.xc p.M R.X p.N P₁.om q)
        (fun q ↦ Layer.presGrad R.X p.N q S₁.th)) 0 1 s x +
      Analysis.Pres.coef (Analysis.Pres.dot (fun q ↦ vMpres g B.xc p.M R.X p.N S₂.om q)
        (fun q ↦ Layer.presGrad R.X p.N q P₁.th)) 0 1 s x = _
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _)]
    simp only [hUM, hD₁, hD₂]
  have hFω : ∀ s x, Analysis.Pres.P0 (Def46r.quadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x =
      D₃.g 0 1 s x + D₄.g 0 1 s x := by
    intro s x
    change Analysis.Pres.coef (Analysis.Pres.dot (fun q ↦ vMpres g B.xc p.M R.X p.N P₁.om q)
        (fun q ↦ Layer.presGrad R.X p.N q (Layer.omToTrig S₁.om))) 0 1 s x +
      Analysis.Pres.coef (Analysis.Pres.dot (fun q ↦ vMpres g B.xc p.M R.X p.N S₂.om q)
        (fun q ↦ Layer.presGrad R.X p.N q (Layer.omToTrig P₁.om))) 0 1 s x = _
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _)]
    simp only [hUM, hD₃, hD₄]
  have hPMeq : ∀ s x, B.PMinvR p.M s x = B.PMinvR Mβ s x := fun s x ↦ by rw [hM]
  have hFst : ∀ s x,
      Analysis.Pres.P0 (Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x =
        -B.PMinvR Mβ s x * (D₅.g 0 1 s x + D₆.g 0 1 s x) := by
    intro s x
    change -B.PMinvR p.M s x *
      (Analysis.Pres.coef (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N P₁.om 1)
          (Layer.omToTrig S₁.om)) 0 1 s x +
        Analysis.Pres.coef (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N S₂.om 1)
          (Layer.omToTrig P₁.om)) 0 1 s x) = _
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _), hPMeq]
    simp only [hUM, hD₅, hD₆]
  clear hr1 hr2 hr3 hr4 hr5 hr6 hEP hES1 hES2 hPcs hkit hquad hstr hamp hpf hB hPT hμ hq hst hTr₁
    hTr₂ hTrig
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hsl : ∀ {f : ℝ → R2 → ℝ} (n : ℕ), Layer.EnvSmooth (Icc B.tIn B.τ) f → ∀ x : R2,
      ContDiffWithinAt ℝ n (fun s ↦ f s x) (Icc B.tIn B.τ) t := fun n hf x ↦
    ((Layer.timeRows_mul_fun_aux_tslice hab _ hf x) t ht).of_le (by exact_mod_cast le_top)
  have hxs : ∀ {f : ℝ → R2 → ℝ} (n : ℕ), Layer.EnvSmooth (Icc B.tIn B.τ) f →
      ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc B.tIn B.τ) t) :=
    fun n hf ↦ Layer.timeRows_mul_fun_aux_xsmooth hab _ hf n t ht
  have hadd : ∀ {f₁ f₂ : ℝ → R2 → ℝ} (n : ℕ), Layer.EnvSmooth (Icc B.tIn B.τ) f₁ →
      Layer.EnvSmooth (Icc B.tIn B.τ) f₂ →
      (fun x ↦ iteratedDerivWithin n (fun s ↦ f₁ s x + f₂ s x) (Icc B.tIn B.τ) t) =
        fun x ↦ iteratedDerivWithin n (fun s ↦ f₁ s x) (Icc B.tIn B.τ) t +
          iteratedDerivWithin n (fun s ↦ f₂ s x) (Icc B.tIn B.τ) t :=
    fun n h₁ h₂ ↦ funext fun x ↦ iteratedDerivWithin_fun_add ht hU (hsl n h₁ x) (hsl n h₂ x)
  have hs34 : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ D₃.g 0 1 s x + D₄.g 0 1 s x) :=
    hs3.add hs4
  have hs56 : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ D₅.g 0 1 s x + D₆.g 0 1 s x) :=
    hs5.add hs6
  have hcsm : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ -B.PMinvR Mβ s x) := hwsm.neg
  have hsm : Layer.EnvSmooth (Icc B.tIn B.τ)
      (fun s x ↦ -B.PMinvR Mβ s x * (D₅.g 0 1 s x + D₆.g 0 1 s x)) := hcsm.mul hs56
  have hρ : 0 < p.gammaStar * p.ell := (hPH t ht).ℓ'_pos
  set sq : ℝ := Real.sqrt (κ / B.Aflat)
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hν : B.nu κ p.N = p.N * sq := rfl
  obtain ⟨-, hnuG⟩ := Layer.piece_size_om_aux_nu p B.toBackground K Nprev Cg hG
  have hsqG : sq ≤ p.gauge Cg :=
    le_of_mul_le_mul_left (hnuG : p.N * sq ≤ p.N * p.gauge Cg) hNpos
  set E1 : ℝ := envScale p R 1 t with hE1def
  obtain ⟨hgr0, hgr⟩ := hA t ht
  have hE10 : 0 ≤ E1 := (envScale_le_envScale_one_ring p R t hgr0 hN1 1 le_rfl).1
  have hE1 : E1 ≤ 64 * p.N ^ (-1 + p.β) := by
    have hθ : 0 ≤ p.thetaPark := p.thetaPark_pos.le
    rw [hE1def]; unfold envScale
    rw [show p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 by norm_num, mul_one]
    exact (by linarith : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark)
  have hE0 : 0 ≤ E1 / 32 := by positivity
  have hE : E1 / 32 ≤ 2 * p.N ^ (-1 + p.β) := by linarith
  have hmaxE : max (envScale p R 1 t) 0 = E1 := max_eq_left hE10
  have hσ0 : 0 ≤ B.sigma κ := by unfold Layer.Background.sigma; exact Real.sqrt_nonneg _
  set r₁ : ℝ := 1 + Cb j' * Real.log p.N ^ Cb j' * B.sigma κ with hr₁
  set r₂ : ℝ := K.P * Layer.rowG c (j' + 1) * (1 + K.P ^ 2) with hr₂
  have hlc0 : 0 ≤ Real.log p.N ^ Cb j' := Real.rpow_nonneg hlog0 _
  have hr₁1 : 1 ≤ r₁ := by
    have : 0 ≤ Cb j' * Real.log p.N ^ Cb j' * B.sigma κ := by positivity
    linarith only [this]
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have hr₂1 : 1 ≤ r₂ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hP1 (hrG1 _))
      (le_add_of_nonneg_right (sq_nonneg _))
  have hΛ0 : 0 ≤ p.N ^ (2 * p.β) := zero_le_one.trans hΛ1
  have hLX : L ≤ L * r₁ * p.N ^ (2 * p.β) :=
    (le_mul_of_one_le_right hL0 hr₁1).trans
      (le_mul_of_one_le_right (mul_nonneg hL0 (zero_le_one.trans hr₁1)) hΛ1)
  have hLW : L ≤ L * r₁ * p.N ^ (2 * p.β) * r₂ :=
    hLX.trans (le_mul_of_one_le_right (hL0.trans hLX) hr₂1)
  have hW1 : 1 ≤ L * r₁ * p.N ^ (2 * p.β) * r₂ := hL1.trans hLW
  have hΘ0 : 0 ≤ K.P * (Layer.rowG c (j' + 1) * (L + K.P ^ 2)) := by
    have := hrG1 (j' + 1); positivity
  have hΘW : K.P * (Layer.rowG c (j' + 1) * (L + K.P ^ 2)) ≤ L * r₁ * p.N ^ (2 * p.β) * r₂ := by
    have := hrG1 (j' + 1)
    calc K.P * (Layer.rowG c (j' + 1) * (L + K.P ^ 2))
        ≤ K.P * (Layer.rowG c (j' + 1) * (L * (1 + K.P ^ 2))) := by
          gcongr; nlinarith only [mul_nonneg (sub_nonneg.2 hL1) (sq_nonneg K.P)]
      _ = L * r₂ := by rw [hr₂]; ring
      _ ≤ L * r₁ * p.N ^ (2 * p.β) * r₂ := mul_le_mul_of_nonneg_right hLX (by linarith)
  have hAh0 : 0 ≤ CωS * Real.log p.N ^ CωS := mul_nonneg hCωS0 (Real.rpow_nonneg hlog0 _)
  have hAi : ∀ i ≤ j', A i t ≤
      32 * (CωS * Real.log p.N ^ CωS) * (E1 / 32) * (L * r₁ * p.N ^ (2 * p.β) * r₂) ^ i := by
    intro i hi
    have hCi : Cω i ≤ CωS := by
      rw [hCωS]
      exact Finset.single_le_sum (fun a _ ↦ hCω0 a) (Finset.mem_range.mpr (by omega))
    have hlp : Layer.lamPow p i = (p.N ^ (2 * p.β)) ^ i := by
      unfold Layer.lamPow; rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    have hX0 : 0 ≤ L * r₁ * p.N ^ (2 * p.β) := hL0.trans hLX
    change Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 t) 0 *
        Layer.lamPow p i ≤ _
    rw [hmaxE, hlp, show L + bbar * B.sigma κ = L * r₁ by rw [hbbar, hr₁]; ring]
    calc Cω i * Real.log p.N ^ Cω i * (L * r₁) ^ i * E1 * (p.N ^ (2 * p.β)) ^ i
        = Cω i * Real.log p.N ^ Cω i * E1 * (L * r₁ * p.N ^ (2 * p.β)) ^ i := by
          rw [mul_pow (L * r₁)]; ring
      _ ≤ CωS * Real.log p.N ^ CωS * E1 * (L * r₁ * p.N ^ (2 * p.β) * r₂) ^ i :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hCi
            (Real.rpow_le_rpow_of_exponent_le hlog1 hCi) (Real.rpow_nonneg hlog0 _) hCωS0) hE10)
            (pow_le_pow_left₀ hX0 (le_mul_of_one_le_right hX0 hr₂1) i) (pow_nonneg hX0 _)
            (mul_nonneg hAh0 hE10)
      _ = _ := by ring
  replace hAh0 : 0 ≤ 32 * (CωS * Real.log p.N ^ CωS) := mul_nonneg (by norm_num) hAh0
  set Ah : ℝ := 32 * (CωS * Real.log p.N ^ CωS) with hAhdef
  set E : ℝ := E1 / 32
  set W : ℝ := L * r₁ * p.N ^ (2 * p.β) * r₂
  set Θ : ℝ := K.P * (Layer.rowG c (j' + 1) * (L + K.P ^ 2))
  have hW0 : 0 ≤ W := zero_le_one.trans hW1
  have hFb : ∀ cnt, ∀ i ≤ j', 0 ≤ F cnt i t ∧ F cnt i t ≤ cnt * (Ah * E) * W ^ i :=
    fun cnt i hi ↦ ⟨hF0 cnt i t,
      (mul_le_mul_of_nonneg_left (hAi i hi) (Nat.cast_nonneg _)).trans_eq (by ring)⟩
  have hGb : ∀ cnt, ∀ i ≤ j', 0 ≤ G cnt i t ∧ G cnt i t ≤ p.N * sq * (cnt * (Ah * E)) * W ^ i :=
    fun cnt i hi ↦ ⟨hG0 cnt i t,
      (mul_le_mul_of_nonneg_left (hFb cnt i hi).2 hν0).trans_eq (by rw [hν]; ring)⟩
  have hGLb : ∀ cnt, ∀ i ≤ j', 0 ≤ G cnt i t * Lb ∧
      G cnt i t * Lb ≤ p.N * sq * cnt * Lb * (Ah * E) * W ^ i :=
    fun cnt i hi ↦ ⟨hGL0 cnt i t,
      (mul_le_mul_of_nonneg_right (hGb cnt i hi).2 hLb0).trans_eq (by ring)⟩
  have hPC0 : ∀ {H₁ H₂ : ℕ → ℝ → ℝ}, (∀ i, 0 ≤ H₁ i t) → (∀ i, 0 ≤ H₂ i t) → ∀ n,
      0 ≤ Layer.phaseConv2 H₁ H₂ Θ n t := by
    intro H₁ H₂ h₁ h₂ n
    unfold Layer.phaseConv2
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun i' _ ↦
      mul_nonneg (mul_nonneg (h₁ i) (h₂ i')) (pow_nonneg hΘ0 _)
  have hpc : ∀ {H₁ H₂ : ℕ → ℝ → ℝ} {g₁ g₂ : ℝ},
      (∀ i ≤ j', 0 ≤ H₁ i t ∧ H₁ i t ≤ g₁ * W ^ i) →
      (∀ i ≤ j', 0 ≤ H₂ i t ∧ H₂ i t ≤ g₂ * W ^ i) →
      ∀ n ≤ j', Layer.phaseConv2 H₁ H₂ Θ n t ≤ ((j' : ℝ) + 1) ^ 2 * g₁ * g₂ * W ^ n := by
    intro H₁ H₂ g₁ g₂ h₁ h₂ n hn
    have hg₁ : 0 ≤ g₁ := by simpa using (h₁ 0 (Nat.zero_le _)).1.trans (h₁ 0 (Nat.zero_le _)).2
    have hg₂ : 0 ≤ g₂ := by simpa using (h₂ 0 (Nat.zero_le _)).1.trans (h₂ 0 (Nat.zero_le _)).2
    refine (Layer.time_rates_force_good_quad_aux_pc H₁ H₂ Θ g₁ g₂ W n t hg₁ hg₂ hW1 hΘ0 hΘW
      (fun i hi ↦ h₁ i (hi.trans hn)) fun i hi ↦ h₂ i (hi.trans hn)).trans ?_
    have hnj : (n : ℝ) ≤ j' := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) hg₁) hg₂) (pow_nonneg hW0 _)
  have hk' : ((k : ℕ) : ℝ) ≤ 1 / (8 * p.β) - 10 := by
    rw [hp]; exact Layer.m0_le_inv_eight_beta_sub_ten β hβ0 hβ80 k hkdef
  have hβp : 0 < p.β := p.β_pos
  set bX : ℝ := p.gammaStar + K.CX + c * (1 + |p.gauge Cg ^ 2|) + K.P with hbXdef
  have hbX1 : 1 ≤ bX := by
    have : 0 ≤ c * (1 + |p.gauge Cg ^ 2|) := by positivity
    linarith only [this, (hPH t ht).one_le_γ, K.CX_pos, hbXdef, K.P_one]
  have hbX0 : 0 ≤ bX := zero_le_one.trans hbX1
  have hbXe0 : 0 ≤ bX ^ eq (j' + 1) := pow_nonneg hbX0 _
  have hCqj : 0 ≤ Cq (j' + 1) := hCq0 _
  have hr120 : 0 ≤ r₁ * r₂ := mul_nonneg (zero_le_one.trans hr₁1) (zero_le_one.trans hr₂1)
  have hB₀0 : 0 ≤ Cq (j' + 1) * bX ^ eq (j' + 1) *
      (((k : ℝ) + 1) ^ 2 * Ah ^ 2 * ((Lb : ℝ) + 1) ^ 3) * (r₁ * r₂) ^ k :=
    mul_nonneg (mul_nonneg (mul_nonneg hCqj hbXe0) (by positivity)) (pow_nonneg hr120 _)
  set B₀ : ℝ := Cq (j' + 1) * bX ^ eq (j' + 1) *
    (((k : ℝ) + 1) ^ 2 * Ah ^ 2 * ((Lb : ℝ) + 1) ^ 3) * (r₁ * r₂) ^ k with hB₀
  set X : ℝ := 4 * (p.N ^ (2 * (-1 + p.β)) * p.N ^ (2 * p.β * (2 * k + 1)))
  have hT : ∀ {c₁ c₂ c₃ PC : ℝ}, 0 ≤ c₁ → 0 ≤ c₂ → c₁ * c₂ ≤ c₃ →
      PC ≤ ((j' : ℝ) + 1) ^ 2 * (p.N * sq * (c₁ * (Ah * E))) * (c₂ * (Ah * E)) * W ^ j' →
      Cq (j' + 1) * bX ^ eq (j' + 1) *
        (PC * ((Lb : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) ≤
        B₀ * (sq * c₃) * X * L ^ j' := fun hc₁ hc₂ hc hPC ↦
    Layer.time_rates_force_good_quad_aux_T p.N p.β sq E (p.N ^ (2 * p.β)) L r₁ r₂ Ah
      (bX ^ eq (j' + 1)) (Cq (j' + 1)) _ _ _ _ j' k Lb hN1 hβp hj'k hsq0 hE0 hE rfl hL1 hr₁1 hr₂1
      hbXe0 hCqj hc₁ hc₂ hc hPC
  have hcc : ∀ {a b : ℕ}, a * b ≤ Mβ → (a : ℝ) * b ≤ Mβ := fun h ↦ by exact_mod_cast h
  have hccL : ∀ {a b : ℕ}, a * b ≤ Mβ → (a : ℝ) * (p.N * sq * b * Lb) ≤ Mβ * (p.N * sq * Lb) :=
    fun {a b} h ↦ by
      rw [show (a : ℝ) * (p.N * sq * b * Lb) = (a * b : ℕ) * (p.N * sq * Lb) by push_cast; ring]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have h1jp : 1 * jp ≤ Mβ := by omega
  have hjp1 : (jp - 1) * 1 ≤ Mβ := by omega
  have hPθ₁ := hPC0 (fun i ↦ hG0 1 i t) (fun i ↦ hF0 jp i t) j'
  have hPθ₂ := hPC0 (fun i ↦ hG0 (jp - 1) i t) (fun i ↦ hF0 1 i t) j'
  have hPω₁ := hPC0 (H₂ := fun i t ↦ G jp i t * Lb) (fun i ↦ hG0 1 i t) (fun i ↦ hGL0 jp i t) j'
  have hPω₂ := hPC0 (H₂ := fun i t ↦ G 1 i t * Lb) (fun i ↦ hG0 (jp - 1) i t)
    (fun i ↦ hGL0 1 i t) j'
  have hT₁ := hT (Nat.cast_nonneg 1) (Nat.cast_nonneg jp) (hcc h1jp)
    (hpc (hGb 1) (hFb jp) j' le_rfl)
  have hT₂ := hT (Nat.cast_nonneg (jp - 1)) (Nat.cast_nonneg 1) (hcc hjp1)
    (hpc (hGb (jp - 1)) (hFb 1) j' le_rfl)
  have hT₃ := hT (Nat.cast_nonneg 1) (by positivity) (hccL h1jp)
    (hpc (H₂ := fun i t ↦ G jp i t * Lb) (hGb 1) (hGLb jp) j' le_rfl)
  have hT₄ := hT (Nat.cast_nonneg (jp - 1)) (by positivity) (hccL hjp1)
    (hpc (H₂ := fun i t ↦ G 1 i t * Lb) (hGb (jp - 1)) (hGLb 1) j' le_rfl)
  set G' : ℝ := Real.log p.N ^ |Cg| with hG'
  have hGG' : p.gauge Cg ≤ G' := by
    change Real.log p.N ^ Cg ≤ Real.log p.N ^ |Cg|
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (le_abs_self _)
  have hG'1 : 1 ≤ G' := hG1.trans hGG'
  have hG'0 : 0 ≤ G' := zero_le_one.trans hG'1
  have hpowG' : ∀ (a : ℝ) (n : ℕ), (Real.log p.N ^ a) ^ n = Real.log p.N ^ (a * n) := fun a n ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
  have hLbR : (Lb : ℝ) = (2 : ℝ) ^ Mβ := by rw [hLbdef]; push_cast; rfl
  have hf1 : 1024 * ((k : ℝ) + 1) ^ 2 * (Mβ : ℝ) * ((Lb : ℝ) + 1) ^ 4 * Cq (j' + 1) ≤
      p.N ^ (1 / 28 : ℝ) := by
    have hCq1 : Cq (j' + 1) ≤ CqS := by
      rw [hCqS]; exact Finset.single_le_sum (fun a _ ↦ hCq0 a) (Finset.mem_range.mpr (by omega))
    have h := hN₅f p.N hN₅
    rw [Real.rpow_zero, mul_one] at h
    rw [hLbR]
    exact le_trans (mul_le_mul_of_nonneg_left hCq1 (by positivity)) h
  have hf2 : bX ^ eq (j' + 1) ≤ p.N ^ (1 / 28 : ℝ) := by
    have hbXle : bX ≤ (3 + 2 * c) * G' ^ 2 := by
      have hγG : p.gammaStar ≤ G' := hG.gammaStar.trans hGG'
      have hCXG : K.CX ≤ G' := hG.CX.trans hGG'
      have habs : |p.gauge Cg ^ 2| = p.gauge Cg ^ 2 := abs_of_nonneg (by positivity)
      have hG2 : p.gauge Cg ^ 2 ≤ G' ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hG1) hGG' 2
      have h1G : G' ≤ G' ^ 2 := by nlinarith only [hG'1]
      have hPG : K.P ≤ G' := hG.P.trans hGG'
      rw [hbXdef, habs]
      nlinarith only [hγG, hCXG, hG2, h1G, hc0, hG'1, hPG]
    have he : eq (j' + 1) ≤ eS := by
      rw [heS]; exact Finset.single_le_sum (fun a _ ↦ Nat.zero_le (eq a))
          (Finset.mem_range.mpr (by omega))
    calc bX ^ eq (j' + 1) ≤ bX ^ eS := pow_le_pow_right₀ hbX1 he
      _ ≤ ((3 + 2 * c) * G' ^ 2) ^ eS := pow_le_pow_left₀ hbX0 hbXle eS
      _ = (3 + 2 * c) ^ eS * Real.log p.N ^ (|Cg| * (2 * eS)) := by
          rw [mul_pow, ← pow_mul, hG', hpowG']; push_cast; ring_nf
      _ ≤ p.N ^ (1 / 28 : ℝ) := hN₆f p.N hN₆
  have hf3 : Ah ^ 2 ≤ p.N ^ (1 / 28 : ℝ) := by
    have hA2 : Ah ^ 2 = 1024 * CωS ^ 2 * Real.log p.N ^ (2 * CωS) := by
      rw [hAhdef, mul_pow, mul_pow, hpowG']; push_cast; ring_nf
    rw [hA2]; exact hN₇f p.N hN₇
  have hf4 : (r₁ * r₂) ^ k ≤ p.N ^ (1 / 28 : ℝ) := by
    have hCbk : Cb j' ≤ Cb k := hCbm _ _ hj'k
    have hCbk1 : 1 ≤ Cb k := hCb1 k
    have hσG : B.sigma κ ≤ G' := by
      have h1 : κ * B.Aflat ≤ p.gauge Cg * p.gauge Cg :=
        mul_le_mul hG.kappa.2.1 hG.Aflat.2 (zero_le_one.trans hG.Aflat.1) (zero_le_one.trans hG1)
      have h2 : B.sigma κ ≤ p.gauge Cg := by
        unfold Layer.Background.sigma
        calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) := Real.sqrt_le_sqrt h1
          _ = p.gauge Cg := Real.sqrt_mul_self (zero_le_one.trans hG1)
      exact h2.trans hGG'
    have hlk1 : 1 ≤ Real.log p.N ^ Cb k := Real.one_le_rpow hlog1 (zero_le_one.trans hCbk1)
    have hlk0 : 0 ≤ Real.log p.N ^ Cb k := zero_le_one.trans hlk1
    have hr₁le : r₁ ≤ (1 + Cb k) * (Real.log p.N ^ Cb k * G') := by
      have h1 : Cb j' * Real.log p.N ^ Cb j' * B.sigma κ ≤ Cb k * (Real.log p.N ^ Cb k * G') := by
        calc Cb j' * Real.log p.N ^ Cb j' * B.sigma κ ≤ Cb k * Real.log p.N ^ Cb k * G' :=
              mul_le_mul (mul_le_mul hCbk (Real.rpow_le_rpow_of_exponent_le hlog1 hCbk) hlc0
                (zero_le_one.trans hCbk1))
                hσG hσ0 (mul_nonneg (zero_le_one.trans hCbk1) hlk0)
          _ = _ := by ring
      have h2 : (1 : ℝ) ≤ Real.log p.N ^ Cb k * G' := one_le_mul_of_one_le_of_one_le hlk1 hG'1
      rw [hr₁]
      nlinarith only [h1, h2, hCbk1]
    have hr₂le : r₂ ≤ 2 * Layer.rowG c (k + 1) * G' ^ 3 := by
      have hPG : K.P ≤ G' := hG.P.trans hGG'
      have hrg : Layer.rowG c (j' + 1) ≤ Layer.rowG c (k + 1) := by
        unfold Layer.rowG; exact pow_le_pow_right₀ hc1 (Nat.pow_le_pow_left (by omega) 2)
      have h1 : 1 + K.P ^ 2 ≤ 2 * G' ^ 2 := by nlinarith only [pow_le_pow_left₀ hP0 hPG 2, hG'1]
      have := hrG1 (k + 1)
      rw [hr₂]
      calc K.P * Layer.rowG c (j' + 1) * (1 + K.P ^ 2) ≤ G' * Layer.rowG c (k + 1) * (2 * G' ^ 2) :=
            mul_le_mul (mul_le_mul hPG hrg (zero_le_one.trans (hrG1 _)) hG'0) h1 (by positivity)
              (mul_nonneg hG'0 (zero_le_one.trans (hrG1 _)))
        _ = 2 * Layer.rowG c (k + 1) * G' ^ 3 := by ring
    have hrr : r₁ * r₂ ≤ (2 * (1 + Cb k) * Layer.rowG c (k + 1)) * Real.log p.N ^
        (Cb k + 4 * |Cg|) := by
      calc r₁ * r₂ ≤ ((1 + Cb k) * (Real.log p.N ^ Cb k * G')) *
            (2 * Layer.rowG c (k + 1) * G' ^ 3) :=
            mul_le_mul hr₁le hr₂le (zero_le_one.trans hr₂1) (by positivity)
        _ = (2 * (1 + Cb k) * Layer.rowG c (k + 1)) * (Real.log p.N ^ Cb k * G' ^ 4) := by ring
        _ = (2 * (1 + Cb k) * Layer.rowG c (k + 1)) * Real.log p.N ^ (Cb k + 4 * |Cg|) := by
            rw [hG', hpowG', ← Real.rpow_add (by linarith)]; push_cast; ring_nf
    calc (r₁ * r₂) ^ k ≤ ((2 * (1 + Cb k) * Layer.rowG c (k + 1)) *
          Real.log p.N ^ (Cb k + 4 * |Cg|)) ^ k := pow_le_pow_left₀ hr120 hrr k
      _ = (2 * (1 + Cb k) * Layer.rowG c (k + 1)) ^ k * Real.log p.N ^ (k * (Cb k + 4 * |Cg|)) := by
          rw [mul_pow, hpowG']; ring_nf
      _ ≤ p.N ^ (1 / 28 : ℝ) := hN₈f p.N hN₈
  have hf5 : p.gauge Cg ^ 3 ≤ p.N ^ (1 / 28 : ℝ) := by
    have h := hN₉f p.N hN₉
    rw [one_mul] at h
    calc p.gauge Cg ^ 3 ≤ G' ^ 3 := pow_le_pow_left₀ (zero_le_one.trans hG1) hGG' 3
      _ = Real.log p.N ^ (3 * |Cg|) := by rw [hG', hpowG']; ring_nf
      _ ≤ p.N ^ (1 / 28 : ℝ) := h
  have hfS : 4 ^ k * (1 + CwS) ≤ p.N ^ (1 / 28 : ℝ) := by
    simpa only [Real.rpow_zero, mul_one] using hN₁₀f p.N hN₁₀
  set Mc : ℝ := (Mβ : ℝ) * (((Lb : ℝ) + 1) * p.gauge Cg ^ 3) with hMc
  have hΨ5 : 1024 * (B₀ * Mc) ≤ p.N ^ (5 / 28 : ℝ) := by
    calc 1024 * (B₀ * Mc)
        = (1024 * ((k : ℝ) + 1) ^ 2 * (Mβ : ℝ) * ((Lb : ℝ) + 1) ^ 4 * Cq (j' + 1)) *
          bX ^ eq (j' + 1) * Ah ^ 2 * (r₁ * r₂) ^ k * p.gauge Cg ^ 3 := by rw [hB₀, hMc]; ring
      _ ≤ p.N ^ (1 / 28 : ℝ) * p.N ^ (1 / 28 : ℝ) * p.N ^ (1 / 28 : ℝ) * p.N ^ (1 / 28 : ℝ) *
          p.N ^ (1 / 28 : ℝ) := by gcongr
      _ = p.N ^ (5 / 28 : ℝ) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
            ← Real.rpow_add hNpos]; norm_num
  have hN28 : 0 < p.N ^ (1 / 28 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hΨc : ∀ {CK : ℝ}, 0 ≤ CK → CK ≤ p.N ^ (1 / 28 : ℝ) * p.N ^ (1 / 28 : ℝ) →
      1024 * (B₀ * Mc) * CK ≤ p.N ^ (1 / 4 : ℝ) := fun {CK} hCK0 hCK ↦ by
    calc 1024 * (B₀ * Mc) * CK ≤ p.N ^ (5 / 28 : ℝ) * (p.N ^ (1 / 28 : ℝ) * p.N ^ (1 / 28 : ℝ)) :=
          mul_le_mul hΨ5 hCK hCK0 (by positivity)
      _ = p.N ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
  set RS : ℝ := B₀ * (sq * (Mβ * (p.N * sq * Lb))) * X * L ^ j'
  have hfin : ∀ {CK T : ℝ}, 0 ≤ CK → 1024 * (B₀ * Mc) * CK ≤ p.N ^ (1 / 4 : ℝ) → T ≤ RS →
      CK * T ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 256 := fun hCK hΨ hT' ↦
    time_rates_force_good_quad_ring_s_for_2_aux_finOm p.N p.β sq (p.gauge Cg) _ _ B₀ X L Mβ j' k
      Lb _ hN1 hβp hk' hsq0 hsqG hG1 hB₀0 (Nat.cast_nonneg _) le_rfl hCK hΨ hL0 rfl hT'
  have hdiv : ∀ {T : ℝ}, p.N ^ (1 / 28 : ℝ) * T ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 256 →
      T ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) * p.N ^ (-(1 / 28 : ℝ)) / 256 := fun h ↦ by
    rw [Real.rpow_neg hNpos.le (1 / 28 : ℝ), ← div_eq_mul_inv, div_right_comm, le_div_iff₀ hN28]
    exact (mul_comm _ _).trans_le h
  have h0 : 0 ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) * p.N ^ (-(1 / 28 : ℝ)) := by positivity
  have hmj : p.m0 - j' ≤ k := hm0 ▸ Nat.sub_le _ _
  have emono : ∀ {m : ℕ} {f : R2 → ℝ} {P : ℝ}, 0 ≤ P →
      Analysis.cnorm m f ≤ ENNReal.ofReal (Cq' (j' + 1) * bX ^ eq' (j' + 1) * P) →
      Analysis.cnorm m f ≤ ENNReal.ofReal (Cq (j' + 1) * bX ^ eq (j' + 1) * P) := fun hP h ↦
    h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul (hCq'le _) (pow_le_pow_right₀ hbX1 (heq'le _)) (pow_nonneg hbX0 _) (hCq0 _)) hP))
  have hDP : ∀ {PC : ℝ}, 0 ≤ PC →
      0 ≤ PC * ((Lb : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1) := fun h ↦ by positivity
  have hθ : Analysis.cnorm (p.m0 - j') (fun x ↦ iteratedDerivWithin j'
      (fun s ↦ Def46r.FgG_quad B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) := by
    have hρle : 2 * (p.gammaStar * p.ell) ≤ 2 * p.gauge Cg * p.N ^ (-(2 * p.β)) := by
      rw [show p.ell = p.N ^ (-(2 * p.β)) from rfl, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hG.gammaStar (Real.rpow_nonneg hNpos.le _)) (by norm_num)
    have hθfin := (Layer.time_rates_force_good_quad_aux_fin p.N p.β sq (p.gauge Cg) _
      (2 * (p.gammaStar * p.ell)) B₀ X L Mβ j' k Lb _ _ _ _ hN1 hβp hk' hsq0 hsqG hG1 hB₀0
      (Nat.cast_nonneg _) le_rfl (hΨ5.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)))
      (by linarith) hρle hL0 rfl hT₁ hT₂ hT₃ hT₄).1
    simp only [hFθ]
    rw [hadd j' hs1 hs2]
    exact (Kit.integral_iteratedDerivWithin_comm_aux_mono hmj _).trans
      ((Analysis.cnorm_add_le_ofReal (hxs j' hs1) (hxs j' hs2)
        (mul_nonneg (mul_nonneg hCqj hbXe0) (hDP hPθ₁))
        (mul_nonneg (mul_nonneg hCqj hbXe0) (hDP hPθ₂))
        (emono (hDP hPθ₁) e1) (emono (hDP hPθ₂) e2)).trans (ENNReal.ofReal_le_ofReal hθfin))
  have hR : p.gammaStar * p.ell ≤ g.R₀ := by
    have h2 : ell0Ring g p.gammaStar K.CX ≤ g.R₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [(hPH t ht).ℓ'_le, h2, g.R₀_pos]
  have hclK : IsClosed (Metric.closedBall (0 : R2) (p.gammaStar * p.ell)) :=
    Metric.isClosed_closedBall
  have hsupp : ∀ {f : ℝ → R2 → ℝ},
      (∀ s ∈ Icc B.tIn B.τ, tsupport (f s) ⊆ Metric.closedBall 0 (p.gammaStar * p.ell)) →
      ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin j' (fun s ↦ f s x) (Icc B.tIn B.τ) t) →
      ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin j' (fun s ↦ f s x) (Icc B.tIn B.τ) t) ∧
        HasCompactSupport (fun x ↦ iteratedDerivWithin j' (fun s ↦ f s x) (Icc B.tIn B.τ) t) ∧
        tsupport (fun x ↦ iteratedDerivWithin j' (fun s ↦ f s x) (Icc B.tIn B.τ) t) ⊆
          Metric.closedBall 0 g.R₀ := fun hvan hsm' ↦ by
    have hsub := (time_rates_force_good_quad_ring_s_for_2_aux_sliceSupp _ hclK hvan ht j').trans
      (Metric.closedBall_subset_closedBall hR)
    exact ⟨hsm', IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _) hsub,
      hsub⟩
  have hoff : ∀ {Q : Analysis.Pres} {s : ℝ},
      (∀ l q, tsupport (Q.g l q s) ⊆ Metric.ball 0 (p.gammaStar * p.ell)) →
      ∀ l q, ∀ y ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell), Q.g l q s y = 0 :=
    fun hQ l q y hy ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hy (hQ l q h)
  have hoffC : ∀ {Q : Analysis.Pres} {s : ℝ},
      (∀ l q, tsupport (Q.g l q s) ⊆ Metric.ball 0 (p.gammaStar * p.ell)) →
      ∀ l q, ∀ y ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell), Q.g l q s y = 0 :=
    fun hQ l q y hy ↦ hoff hQ l q y fun h ↦ hy (Metric.ball_subset_closedBall h)
  have hvan1 : ∀ s ∈ Icc B.tIn B.τ,
      tsupport (Analysis.Pres.P0 (Def46r.quadO B R p.N (pieceFam Pr p R Nprev jp) jp) s) ⊆
        Metric.closedBall (0 : R2) (p.gammaStar * p.ell) := by
    intro s hs
    refine Layer.tsupport_subset_of_eq_zero_off hclK fun x hx ↦ ?_
    have h1 := Layer.pres_dot_eq_zero_off (U := fun m ↦ vMpres g B.xc p.M R.X p.N P₁.om m)
      (V := fun m ↦ Layer.presGrad R.X p.N m (Layer.omToTrig S₁.om)) (t := s) fun m ↦
        vMpres_eq_zero_off g B.xc (X := R.X) (N := p.N) (t := s) hclK p.M
          (hoffC fun l q ↦ (hspP l q s hs).2) m
    have h2 := Layer.pres_dot_eq_zero_off (U := fun m ↦ vMpres g B.xc p.M R.X p.N S₂.om m)
      (V := fun m ↦ Layer.presGrad R.X p.N m (Layer.omToTrig P₁.om)) (t := s) fun m ↦
        vMpres_eq_zero_off g B.xc (X := R.X) (N := p.N) (t := s) hclK p.M
          (hoffC fun l q ↦ (hspS2 l q s hs).2) m
    exact Layer.pres_add_eq_zero_off h1 h2 0 1 x hx
  have hQ1 := hsupp hvan1 (by simp only [hFω]; exact hxs j' hs34)
  have hslq : ∀ x, ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦
      Analysis.Pres.P0 (Def46r.quadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x)
      (Icc B.tIn B.τ) t := fun x ↦ by simp only [hFω]; exact hsl j' hs34 x
  have hq0 : p.N ^ (1 / 28 : ℝ) ≤ p.N ^ (1 / 28 : ℝ) * p.N ^ (1 / 28 : ℝ) :=
    le_mul_of_one_le_right hN28.le (Real.one_le_rpow hN1 (by norm_num))
  have hcn : Analysis.cnorm (p.m0 - j') (fun x ↦ iteratedDerivWithin j'
      (fun s ↦ Analysis.Pres.P0 (Def46r.quadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x)
      (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) * p.N ^ (-(1 / 28 : ℝ)) / 64) := by
    simp only [hFω]
    rw [hadd j' hs3 hs4]
    refine (Kit.integral_iteratedDerivWithin_comm_aux_mono hmj _).trans
      ((Analysis.cnorm_add_le_ofReal (hxs j' hs3) (hxs j' hs4)
        (mul_nonneg (mul_nonneg hCqj hbXe0) (hDP hPω₁))
        (mul_nonneg (mul_nonneg hCqj hbXe0) (hDP hPω₂))
        (emono (hDP hPω₁) e3) (emono (hDP hPω₂) e4)).trans (ENNReal.ofReal_le_ofReal ?_))
    linarith only [hdiv (hfin hN28.le (hΨc hN28.le hq0) hT₃),
      hdiv (hfin hN28.le (hΨc hN28.le hq0) hT₄), h0]
  have hcb : ∀ i ≤ j', Analysis.cnormOn (Metric.ball (0 : R2) 2) k
      (fun x ↦ iteratedDerivWithin i (fun s ↦ -B.PMinvR Mβ s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Cw j' * L ^ i) := by
    intro i hi
    have hfun : (fun x ↦ iteratedDerivWithin i (fun s ↦ -B.PMinvR Mβ s x) (Icc B.tIn B.τ) t) =
        fun x ↦ (-1) * iteratedDerivWithin i (fun s ↦ B.PMinvR Mβ s x) (Icc B.tIn B.τ) t := by
      funext x
      have : (fun s ↦ -B.PMinvR Mβ s x) = fun s ↦ (-1) * B.PMinvR Mβ s x := funext fun s ↦ by ring
      rw [this]; exact iteratedDerivWithin_const_mul_field (-1 : ℝ) _
    rw [hfun]
    refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw y hy ↦ ?_
    rw [Analysis.iterPartial_const_mul, abs_mul, abs_neg, abs_one, one_mul]
    exact (hww i hi t ht w hw y hy).1
  set Fs : ℕ → ℕ → ℕ → ℝ := fun c₁ c₂ n ↦ Cs (j' + 1) * bX ^ es (j' + 1) *
    (Layer.phaseConv2 (G c₁) (fun i t ↦ G c₂ i t * Lb) Θ n t * ((Lb : ℝ) + 1) ^ 3 / p.N *
      (p.N ^ (2 * p.β)) ^ k)
  have hFs0 : ∀ c₁ c₂ n, 0 ≤ Fs c₁ c₂ n := fun c₁ c₂ n ↦
    mul_nonneg (mul_nonneg (hCs0 _) (pow_nonneg hbX0 _)) (mul_nonneg (div_nonneg (mul_nonneg
      (hPC0 (H₂ := fun i t ↦ G c₂ i t * Lb) (fun i ↦ hG0 c₁ i t) (fun i ↦ hGL0 c₂ i t) n)
      (by positivity)) hNpos.le) (pow_nonneg hΛ0 _))
  have hgb : ∀ i ≤ j', Analysis.cnorm k (fun x ↦ iteratedDerivWithin i
      (fun s ↦ D₅.g 0 1 s x + D₆.g 0 1 s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (Fs 1 jp i + Fs (jp - 1) 1 i) := fun i hi ↦ by
    rw [hadd i hs5 hs6]
    exact Analysis.cnorm_add_le_ofReal (hxs i hs5) (hxs i hs6) (hFs0 _ _ _) (hFs0 _ _ _)
      (e5 i hi) (e6 i hi)
  have hvanQ : ∀ {Q : Analysis.Pres} {s : ℝ},
      (∀ l q, tsupport (Q.g l q s) ⊆ Metric.ball 0 (p.gammaStar * p.ell)) →
      ∀ l sl, ∀ x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell),
        (Layer.omToTrig Q).g l sl s x = 0 := by
    intro Q s hQ l sl x hx
    have h0 := fun q ↦ hoff hQ l q x hx
    by_cases hsl : sl = 0 <;> simp [Layer.omToTrig, hsl, h0]
  have hz56 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell),
      D₅.g 0 1 s x + D₆.g 0 1 s x = 0 := fun s hs x hx ↦ by
    rw [hD₅, hD₆, time_rates_force_good_quad_ring_s_for_2_aux_mulRight
        (hvanQ fun l q ↦ (hspS1 l q s hs).2) 0 1 x hx,
      time_rates_force_good_quad_ring_s_for_2_aux_mulRight
        (hvanQ fun l q ↦ (hspP l q s hs).2) 0 1 x hx, add_zero]
  have hsuppg : ∀ s ∈ Icc B.tIn B.τ, tsupport (fun x ↦ D₅.g 0 1 s x + D₆.g 0 1 s x) ⊆
      Metric.ball (0 : R2) 2 := fun s hs ↦
    (Layer.tsupport_subset_of_eq_zero_off hclK fun x hx ↦
      hz56 s hs x fun h ↦ hx (Metric.ball_subset_closedBall h)).trans
      (Metric.closedBall_subset_ball (by linarith [(hPH t ht).ℓ'_le.trans (min_le_left _ _)]))
  have hcnS_raw := time_rates_force_good_quad_ring_s_for_2_aux_smulPt hab (Metric.ball (0 : R2) 2)
    _ _ hcsm hs56 j' k (fun i ↦ Cw j' * L ^ i) (fun i ↦ Fs 1 jp i + Fs (jp - 1) 1 i)
    (fun i ↦ mul_nonneg (hCw0 _) (pow_nonneg hL0 _)) (fun i ↦ add_nonneg (hFs0 _ _ _) (hFs0 _ _ _))
    ht hcb hgb hsuppg le_rfl
  have hCsq : Cs (j' + 1) * bX ^ es (j' + 1) ≤ Cq (j' + 1) * bX ^ eq (j' + 1) :=
    mul_le_mul (hCsle _) (pow_le_pow_right₀ hbX1 (hesle _)) (pow_nonneg hbX0 _) hCqj
  set P₅ : ℕ → ℕ → ℝ := fun c₁ c₂ ↦ Cq (j' + 1) * bX ^ eq (j' + 1) *
    (((j' : ℝ) + 1) ^ 2 * (p.N * sq * (c₁ * (Ah * E))) * (p.N * sq * c₂ * Lb * (Ah * E)) *
      ((Lb : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1))
  have hP₅0 : ∀ c₁ c₂, 0 ≤ P₅ c₁ c₂ := fun c₁ c₂ ↦
    mul_nonneg (mul_nonneg hCqj hbXe0) (hDP (by positivity))
  have hSt : ∀ c₁ c₂, ∀ n ≤ j', Fs c₁ c₂ n ≤ P₅ c₁ c₂ * W ^ n := fun c₁ c₂ n hn ↦
    time_rates_force_good_quad_ring_s_for_2_aux_digS _ _ _ _ _ _ _ _ _ _ _
      (hPC0 (H₂ := fun i t ↦ G c₂ i t * Lb) (fun i ↦ hG0 c₁ i t) (fun i ↦ hGL0 c₂ i t) n)
      (by positivity) (by positivity) hNpos (pow_nonneg hΛ0 _) (pow_nonneg hW0 _)
      (mul_nonneg hCqj hbXe0) hCsq (hpc (H₂ := fun i t ↦ G c₂ i t * Lb) (hGb c₁) (hGLb c₂) n hn)
      (pow_le_pow_right₀ hΛ1 (Nat.le_succ _))
  have hAW : ∀ {c₁ c₂ : ℕ}, c₁ * c₂ ≤ Mβ → P₅ c₁ c₂ * W ^ j' ≤ RS := fun h ↦
    (time_rates_force_good_quad_ring_s_for_2_aux_assocW _ _ _ _ _ _ _).trans_le
      (hT (Nat.cast_nonneg _) (by positivity) (hccL h) le_rfl)
  have h22 : (2 : ℝ) ^ j' * 2 ^ k ≤ 4 ^ k := by
    rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj'k) (by positivity)
  have hCw1 : Cw j' ≤ 1 + CwS := by
    have : Cw j' ≤ CwS := by
      rw [hCwS]; exact Finset.single_le_sum (fun a _ ↦ hCw0 a) (Finset.mem_range.mpr (by omega))
    linarith
  have hcnS : Analysis.cnorm (p.m0 - j') (fun x ↦ iteratedDerivWithin j'
      (fun s ↦ Analysis.Pres.P0 (Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x)
      (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) * p.N ^ (-(1 / 28 : ℝ)) / 64) := by
    simp only [hFst]
    refine (Kit.integral_iteratedDerivWithin_comm_aux_mono hmj _).trans (hcnS_raw.trans
      (ENNReal.ofReal_le_ofReal ((time_rates_force_good_quad_ring_s_for_2_aux_convW L W (2 ^ k)
        (Cw j') (P₅ 1 jp) (P₅ (jp - 1) 1) j' (Fs 1 jp) (Fs (jp - 1) 1) hL0 hLW (by positivity)
        (hCw0 _) (hP₅0 _ _) (hP₅0 _ _) (hSt 1 jp) (hSt (jp - 1) 1)).trans
      ((time_rates_force_good_quad_ring_s_for_2_aux_finS _ _ _ _ _ _ _ _ _ _ h22 hCw1 (hCw0 _)
        (by positivity) (hAW h1jp) (hAW hjp1) (mul_nonneg (hP₅0 _ _) (pow_nonneg hW0 _))
        (mul_nonneg (hP₅0 _ _) (pow_nonneg hW0 _))).trans ?_))))
    have h := hdiv (T := 4 ^ k * (1 + CwS) * RS) (by
      rw [← mul_assoc]
      exact hfin (by positivity) (hΨc (by positivity) (mul_le_mul_of_nonneg_left hfS hN28.le))
        le_rfl)
    linarith
  have hvan2 : ∀ s ∈ Icc B.tIn B.τ,
      tsupport (Analysis.Pres.P0 (Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev jp) jp) s) ⊆
        Metric.closedBall (0 : R2) (p.gammaStar * p.ell) := fun s hs ↦
    Layer.tsupport_subset_of_eq_zero_off hclK fun x hx ↦ by
      rw [hFst s x, hz56 s hs x fun h ↦ hx (Metric.ball_subset_closedBall h), mul_zero]
  exact ⟨⟨hθ, hQ1, hslq, hcn⟩, hsupp hvan2 (by simp only [hFst]; exact hxs j' hsm),
    fun x ↦ by simp only [hFst]; exact hsl j' hsm x, hcnS⟩

end Layer
end Ring
end EulerBlowup
