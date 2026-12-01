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
import BoussinesqBlowup.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.StageStep.StepRecords.RunFacts.ParkingTime

public import EulerBlowup.StageStep.NextStage.NodeBackgrounds
public import EulerBlowup.StageStep.GrowthTailRing.DipFloor
import BoussinesqBlowup.Layer.TimeRates.Core.RecipeRows
import CAS.CEGA
import EulerBlowup.Layer.TimeRates.JointSmooth.Layer
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Kinematic records of the step facts

The bounds on the phase, the flows and their inverses that the step facts read off a recipe
(`sfR_kin_records_ring`), and the same bounds along a live stage run with the constants `sfRKD` and
`sfRKX` (`sfR_kin_live_ring`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer
open EulerBlowup.Ring.Evolution

section Chain

open PDE
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- The constant of `sfR_kin_s_for_2_aux_grad_ball` on the unit ball for polynomials of degree
`M`. -/
def sfRGradC (M : ℕ) : ℝ := Classical.choose (sfR_kin_s_for_2_aux_grad_ball M 1)

/-- On the unit ball, the partial derivatives of a degree `M` polynomial `G` differ from their
values at 0 by at most `2 sfRGradC M ‖G‖ ‖x‖`. -/
theorem sfR_gradC_spec (M : ℕ) : 0 ≤ sfRGradC M ∧ ∀ (G : Analysis.Poly M) (j : Fin 2),
    ∀ x ∈ ball (0 : R2) 1,
    |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G) 0| ≤ 2 * sfRGradC M * ‖G‖ * ‖x‖ :=
  Classical.choose_spec (sfR_kin_s_for_2_aux_grad_ball M 1)

/-- Radii of the frame balls: `8 γ*² ℓ` of each landed layer, and of the child layer for the last
slot. -/
@[expose] def sfRr0 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (T : TowerData g κc Pr) (k : ℕ)
    (pn : Layer.LayerParams) : Fin (k + 1) → ℝ :=
  fun i ↦ 8 * (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).gammaStar ^ 2 *
    (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).ell

/-- The flat amplitude of the node background of layer `k + 1` is `A_flat4(k + 1)`, at least 1 and
between `(1 - 2.4·10⁻⁸) A_flat` and `1.1 A_flat` of stage `k`. -/
theorem sfR_adapt_p15_aux_Aflat_child
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hcar : StageCarried Cn T T' k t₁) :
    (T'.nbg (k + 1) t₁).Aflat = T.pl.Aflat4 (k + 1) ∧ 1 ≤ (T'.nbg (k + 1) t₁).Aflat ∧
    (T'.nbg (k + 1) t₁).Aflat ≤ 1.1 * T.pl.Aflat k ∧
      (1 - 2.4e-8) * T.pl.Aflat k ≤ (T'.nbg (k + 1) t₁).Aflat := by
  obtain ⟨h1, h2, h3, h4, -⟩ :=
    theoremHR_chain_at_aux_nbgA4 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
    aPrevNext hD c T' t₁ hrun hB' hcar
  exact ⟨h1, h2, by linarith, h4⟩

/-- Bound `max(P², P · 64 θ_park/θ_seed, exp(11 P⁴))` on the jets and amplitude propagators of a
recipe. -/
def sfRKinRr (p : Layer.LayerParams) (C : ℝ) : ℝ :=
  max (p.gauge C ^ 2) (max (p.gauge C * (64 * p.thetaPark / p.thetaSeed))
    (Real.exp (11 * p.gauge C ^ 4)))

/-- Under the recipe hypotheses the kinematic propagator `Φ(t, s)` is invertible with inverse
`Φ(s, t)` and both have norm at most `γ*`. -/
private theorem sfR_kin_s_for_2_aux_Phi {κ : ℝ} {g : RingGeom} {B : Layer.NodeBackground g}
    (p : Layer.LayerParams)
    (R : Layer.NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev Cg : ℝ}
    (hH : Layer.RecipeHyp p R K Nprev Cg) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ s ∈ Icc B.tIn B.τ,
      IsUnit (R.Phi t s) ∧ Ring.inverse (R.Phi t s) = R.Phi s t ∧ ‖R.Phi t s‖ ≤ p.gammaStar ∧
        ‖Ring.inverse (R.Phi t s)‖ ≤ p.gammaStar := by
  intro t ht s hs
  have hDc : ContinuousOn (fun τ ↦ B.D τ) (Icc B.tIn B.τ) := hH.wf.continuousOn_D
  have h1 : (R.Phi t s).comp (R.Phi s t) = ContinuousLinearMap.id ℝ R2 :=
    Layer.linPropagator_inv _ B.tIn B.τ hDc R.Phi R.flow s hs t ht
  have h2 : (R.Phi s t).comp (R.Phi t s) = ContinuousLinearMap.id ℝ R2 :=
    Layer.linPropagator_inv _ B.tIn B.τ hDc R.Phi R.flow t ht s hs
  have hu : IsUnit (R.Phi t s) :=
    isUnit_iff_exists.2 ⟨R.Phi s t, by rw [ContinuousLinearMap.mul_def, h1]; rfl,
      by rw [ContinuousLinearMap.mul_def, h2]; rfl⟩
  have hinv : Ring.inverse (R.Phi t s) = R.Phi s t := by
    have hab : R.Phi t s * R.Phi s t = 1 := by rw [ContinuousLinearMap.mul_def, h1]; rfl
    calc Ring.inverse (R.Phi t s) =
          Ring.inverse (R.Phi t s) * (R.Phi t s * R.Phi s t) := by rw [hab, mul_one]
      _ = R.Phi s t := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  exact ⟨hu, hinv, hH.deform s hs t ht, by rw [hinv]; exact hH.deform t ht s hs⟩

/-- Under the recipe hypotheses the linear part of the phase jet has length between `2^(-1/2)` and
`6.5/ψ₀`. -/
private theorem sfR_kin_s_for_2_aux_xiN {κ : ℝ} {g : RingGeom} {B : Layer.NodeBackground g}
    (p : Layer.LayerParams)
    (R : Layer.NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev Cg : ℝ}
    (hH : Layer.RecipeHyp p R K Nprev Cg) :
    ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (R.Xt t)‖ ∧
    ‖Analysis.Poly.linVec (R.Xt t)‖ ≤ 6.5 / p.psi0 :=
  fun t ht ↦ hH.stretch t ht

/-- Under the recipe hypotheses, an amplitude bound and a small dressing, the amplitude propagator
`R̂(t, t_in)` is invertible, at most `P · 64 θ_park/θ_seed`, with inverse at most `exp(11 P⁴)`. -/
private theorem sfR_kin_s_for_2_aux_Rhat {κ : ℝ} {g : RingGeom} {B : Layer.NodeBackground g}
    (p : Layer.LayerParams)
    (R : Layer.NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev Cg : ℝ}
    (hH : Layer.RecipeHyp p R K Nprev Cg) (hA : Layer.AmpBound p R)
    {ε : ℝ} (hε : ε ≤ 1e-5) (hDr : Layer.DressHyp R ε) :
    ∀ t ∈ Icc B.tIn B.τ,
      IsUnit (R.Rhat t B.tIn) ∧ Ring.inverse (R.Rhat t B.tIn) = R.Rhat B.tIn t ∧
        ‖R.Rhat t B.tIn‖ ≤ p.gauge Cg * (64 * p.thetaPark / p.thetaSeed) ∧
        ‖Ring.inverse (R.Rhat t B.tIn)‖ ≤ Real.exp (11 * p.gauge Cg ^ 4) := by
  have hG := hH.gauge
  have hg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hg0 : 0 ≤ p.gauge Cg := zero_le_one.trans hg1
  have hψ : 0 < p.psi0 := hG.psi0_pos
  have htin : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hH.wf.tIn_lt.le⟩
  have hGbd : ∀ τ ∈ Icc B.tIn B.τ, ‖B.G τ‖ ≤ 2 * K.P ^ 2 := by
    intro τ hτ
    have hTh := hH.taylorTh τ hτ 1 (by omega)
    have h0 : (0 : R2) ∈ ball (0 : R2) 2 := mem_ball_self (by norm_num)
    have hb : 0 ≤ K.P ^ (1 + 1) := by have := K.P_one; positivity
    have hpd : ∀ i : Fin 2, |pd i (B.Th τ) 0| ≤ K.P ^ 2 := fun i ↦ by
      have := Evolution.abs_iterPartial_le_of_cnormOn hb hTh [i] (by simp) 0 h0
      exact this
    calc ‖B.G τ‖ ≤ |B.G τ 0| + |B.G τ 1| := BoussinesqBlowup.norm_le_abs_add_abs (B.G τ)
      _ = |pd 0 (B.Th τ) 0| + |pd 1 (B.Th τ) 0| := by simp [Layer.Background.G, e]
      _ ≤ K.P ^ 2 + K.P ^ 2 := add_le_add (hpd 0) (hpd 1)
      _ = 2 * K.P ^ 2 := by ring
  have hAgen : ∀ τ ∈ Icc B.tIn B.τ,
      ‖Layer.ampGenRing (B.sigma κ * R.ad τ) (B.sigma κ * R.bd τ) (B.mu τ)‖ ≤
      11 * p.gauge Cg ^ 3 := by
    intro τ hτ
    obtain ⟨hξlo, hξhi⟩ := hH.stretch τ hτ
    have hξpos : 0 < ‖Layer.xiN R.Xt τ‖ := lt_of_lt_of_le (by positivity) hξlo
    have hξinv : ‖Layer.xiN R.Xt τ‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hξpos (by norm_num)]
      refine le_trans ?_ hξlo
      rw [show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hAf := hG.Aflat
    have ha0 : |R.a0 τ| ≤ 2 * (2 * K.P ^ 2) := by
      change |Layer.aCoef B.toBackground R.Xt τ| ≤ _
      unfold Layer.aCoef
      rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖Layer.xiN R.Xt τ‖),
          abs_of_nonneg (zero_le_one.trans hAf.1)]
      have hden : 0 < ‖Layer.xiN R.Xt τ‖ ^ 2 * B.Aflat := by have := hAf.1; positivity
      rw [div_le_iff₀ hden]
      calc |inner ℝ (perp (Layer.xiN R.Xt τ)) (B.G τ)| ≤
            ‖perp (Layer.xiN R.Xt τ)‖ * ‖B.G τ‖ := abs_real_inner_le_norm _ _
        _ = ‖Layer.xiN R.Xt τ‖ * ‖B.G τ‖ := by rw [(Evolution.aFun_lipschitz_aux_perp _ 0).1]
        _ ≤ ‖Layer.xiN R.Xt τ‖ * (2 * K.P ^ 2) := by gcongr; exact hGbd τ hτ
        _ = (‖Layer.xiN R.Xt τ‖⁻¹ * (2 * K.P ^ 2)) * (‖Layer.xiN R.Xt τ‖ ^ 2 * 1) := by field_simp
        _ ≤ (2 * (2 * K.P ^ 2)) * (‖Layer.xiN R.Xt τ‖ ^ 2 * B.Aflat) := by
            have hP := K.P_one
            gcongr
            · exact hAf.1
    have hb0 : |R.b0 τ| ≤ 6.5 / p.psi0 := by
      change |Layer.bCoef R.Xt τ| ≤ _
      unfold Layer.bCoef
      calc |Layer.xiN R.Xt τ 0| ≤ ‖Layer.xiN R.Xt
            τ‖ :=
              (BoussinesqBlowup.Evolution.coord_sub_le (Layer.xiN R.Xt τ) (Layer.xiN R.Xt τ) 0).2
        _ ≤ 6.5 / p.psi0 := hξhi
    obtain ⟨εa, hεa, ha⟩ := hDr.dress_a τ hτ
    obtain ⟨εb, hεb, hb⟩ := hDr.dress_b τ hτ
    have h1a : |1 + εa| ≤ 2 := by
      have := (abs_add_le 1 εa); rw [abs_one] at this; linarith [hεa.trans hε]
    have h1b : |1 + εb| ≤ 2 := by
      have := (abs_add_le 1 εb); rw [abs_one] at this; linarith [hεb.trans hε]
    have had : |R.ad τ| ≤ 2 * (2 * (2 * K.P ^ 2)) := by
      change |R.a τ| ≤ _
      rw [ha, abs_mul]
      calc |R.a0 τ| * |1 + εa| ≤ (2 * (2 * K.P ^ 2)) * 2 := mul_le_mul ha0 h1a (abs_nonneg _)
            (by positivity)
        _ = 2 * (2 * (2 * K.P ^ 2)) := by ring
    have hbd : |R.bd τ| ≤ 2 * (6.5 / p.psi0) := by
      change |R.b τ| ≤ _
      rw [hb, abs_mul]
      calc |R.b0 τ| * |1 + εb| ≤
            (6.5 / p.psi0) * 2 := mul_le_mul hb0 h1b (abs_nonneg _) (by positivity)
        _ = 2 * (6.5 / p.psi0) := by ring
    have hσ : |B.sigma κ| ≤ p.gauge Cg := by
      unfold Layer.Background.sigma
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) :=
            Real.sqrt_le_sqrt (mul_le_mul hG.kappa.2.1 hAf.2 (zero_le_one.trans hAf.1) hg0)
        _ = p.gauge Cg := Real.sqrt_mul_self hg0
    have hP : K.P ≤ p.gauge Cg := hG.P
    have hψg : 1 / p.psi0 ≤ p.gauge Cg / 10 := by
      have := hG.gammaStar; unfold LayerParams.gammaStar at this
      rw [div_le_div_iff₀ hψ (by norm_num)]; rw [div_le_iff₀ hψ] at this; linarith
    have hμ : |B.mu τ| ≤ p.gauge Cg := hH.mu_gauge τ hτ
    refine (sfR_kin_s_for_2_aux_gen _ _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hA : |R.ad τ| ≤ 8 * p.gauge Cg ^ 2 := had.trans (by nlinarith [K.P_one])
    have hB : |R.bd τ| ≤ 2 * p.gauge Cg ^ 2 := by
      refine hbd.trans ?_
      calc 2 * (6.5 / p.psi0) = 13 * (1 / p.psi0) := by ring
        _ ≤ 13 * (p.gauge Cg / 10) := by gcongr
        _ ≤ 2 * p.gauge Cg ^ 2 := by nlinarith
    have h3 : p.gauge Cg ≤ p.gauge Cg ^ 3 := by nlinarith
    calc |B.sigma κ| * |R.ad τ| + |B.sigma κ| * |R.bd τ| + |B.mu τ|
        ≤ p.gauge Cg * (8 * p.gauge Cg ^ 2) + p.gauge Cg * (2 * p.gauge Cg ^ 2) + p.gauge Cg := by
          gcongr
      _ = 8 * p.gauge Cg ^ 3 + 2 * p.gauge Cg ^ 3 + p.gauge Cg := by ring
      _ ≤ 11 * p.gauge Cg ^ 3 := by nlinarith
  intro t ht
  obtain ⟨hu, hinv⟩ := Tower.child_kin_bounds_aux_unit _ B.tIn B.τ
      (11 * p.gauge Cg ^ 3) hAgen R.Rhat
      R.prop t ht B.tIn htin
  have hgr1 : R.growth B.tIn = 1 := by
    change R.Rhat B.tIn B.tIn (e 0) 0 = 1
    rw [R.prop.init B.tIn htin]; simp [e]
  have hseed : 0 < p.thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos
        (by unfold LayerParams.N; exact Real.exp_pos _) _
  have hpark0 : 0 ≤ p.thetaPark := by
    unfold LayerParams.thetaPark; exact Real.rpow_nonneg (by unfold LayerParams.N; positivity) _
  have hfw : ‖R.Rhat t B.tIn‖ ≤ p.gauge Cg * (64 * p.thetaPark / p.thetaSeed) := by
    have hp := hH.propagator B.tIn htin t ht ht.1
    rw [hgr1, mul_one] at hp
    obtain ⟨hg0', hgb⟩ := hA t ht
    have hgb64 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by linarith
    have hgr : R.growth t ≤ 64 * p.thetaPark / p.thetaSeed := by rw [le_div_iff₀ hseed]; exact hgb64
    calc ‖R.Rhat t B.tIn‖ ≤ K.CR' * R.growth t := hp
      _ ≤ p.gauge Cg * (64 * p.thetaPark / p.thetaSeed) := mul_le_mul hG.CR' hgr hg0' hg0
  have hgron := Evolution.linPropagator_opNorm_le _ B.tIn B.τ (11 * p.gauge Cg ^ 3)
      hAgen R.Rhat R.prop
      t ht B.tIn htin
  have hera : |B.tIn - t| ≤ p.gauge Cg := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2, hH.eraLength, hG.Tera]
  have hbw : ‖R.Rhat B.tIn t‖ ≤ Real.exp (11 * p.gauge Cg ^ 4) := by
    refine hgron.trans (Real.exp_le_exp.2 ?_)
    calc 11 * p.gauge Cg ^ 3 * |B.tIn - t| ≤ 11 * p.gauge Cg ^ 3 * p.gauge Cg := by gcongr
      _ = 11 * p.gauge Cg ^ 4 := by ring
  exact ⟨hu, hinv, hfw, by rw [hinv]; exact hbw⟩

/-- Under the recipe hypotheses `|∇X|² ≥ 1/18` on the ball of radius `2 γ* ℓ`. -/
private theorem sfR_kin_s_for_2_aux_gradSq {κ : ℝ} {g : RingGeom} {B : Layer.NodeBackground g}
    (p : Layer.LayerParams)
    (R : Layer.NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev Cg : ℝ}
    (hH : Layer.RecipeHyp p R K Nprev Cg) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)), 1 / 18 ≤
      Layer.gradSq (R.X t) x := by
  intro t ht x hx
  have hband := Layer.phaseRing_grad_band_X g (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell)
      (hH.phase t ht) x hx
  have h13 : 1 / 3 ≤ gradSize (R.X t) x := hband.1
  have hop : gradSize (R.X t) x ≤ |pd 0 (R.X t) x| + |pd 1 (R.X t) x| := by
    unfold gradSize
    exact BoussinesqBlowup.norm_le_abs_apply_e_add (fderiv ℝ (R.X t) x)
  have hsq : (1 / 3 : ℝ) ^ 2 ≤ (|pd 0 (R.X t) x| + |pd 1 (R.X t) x|) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (h13.trans hop) 2
  unfold Layer.gradSq
  nlinarith [sq_abs (pd 0 (R.X t) x), sq_abs (pd 1 (R.X t) x),
      sq_nonneg (|pd 0 (R.X t) x| - |pd 1 (R.X t) x|)]

/-- Kinematic records read off a recipe: the phase jet is at most `sfRKinRr`, the propagators `Φ`
are invertible and at most `γ*`, `R̂` and its inverse are at most `sfRKinRr`, `|∇X|² ≥ 1/18` on the
support ball, and the linear part of the phase has length in `[2^(-1/2), 6.5/ψ₀]`. -/
private theorem sfR_kin_records_ring {κ : ℝ} {g : RingGeom} {B : Layer.NodeBackground g}
    (p : Layer.LayerParams)
    (R : Layer.NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev : ℝ} (Cg : ℝ)
    (hH : Layer.RecipeHyp p R K Nprev Cg) (hA : Layer.AmpBound p R) {ε : ℝ} (hε : ε ≤ 1e-5)
    (hDr : Layer.DressHyp R ε) :
    ∀ t ∈ Icc B.tIn B.τ,
      ‖R.Xt t‖ ≤ sfRKinRr p Cg ∧
      (∀ s ∈ Icc B.tIn B.τ, IsUnit (R.Phi t s) ∧ Ring.inverse (R.Phi t s) = R.Phi s t ∧
        ‖R.Phi t s‖ ≤ p.gammaStar ∧ ‖Ring.inverse (R.Phi t s)‖ ≤ p.gammaStar) ∧
      (IsUnit (R.Rhat t B.tIn) ∧ Ring.inverse (R.Rhat t B.tIn) = R.Rhat B.tIn t ∧
        ‖R.Rhat t B.tIn‖ ≤ sfRKinRr p Cg ∧ ‖Ring.inverse (R.Rhat t B.tIn)‖ ≤ sfRKinRr p Cg) ∧
      (∀ x ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)), 1 / 18 ≤ Layer.gradSq (R.X t) x) ∧
      ((2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (R.Xt t)‖ ∧
        ‖Analysis.Poly.linVec (R.Xt t)‖ ≤ 6.5 / p.psi0) := by
  intro t ht
  have h1 := Layer.Xt_le_gauge_ring _ _ p R K _ hH t ht
  have h2 := sfR_kin_s_for_2_aux_Phi p R K hH t ht
  obtain ⟨h3u, h3i, h3f, h3b⟩ := sfR_kin_s_for_2_aux_Rhat p R K hH hA hε hDr t ht
  have h4 := sfR_kin_s_for_2_aux_gradSq p R K hH t ht
  have h5 := sfR_kin_s_for_2_aux_xiN p R K hH t ht
  refine ⟨h1.trans (le_max_left _ _), h2,
      ⟨h3u, h3i, h3f.trans ((le_max_left _ _).trans (le_max_right _ _)),
    h3b.trans ((le_max_right _ _).trans (le_max_right _ _))⟩, h4, h5⟩

/-- The conjugated propagator `R̃(t, s)` is invertible with inverse `R̃(s, t)`, and with
`|∫μ| ≤ K_I` at both times its norm and that of its inverse are at most `e^(2K_I)` times the bounds
for `R̂`. -/
private theorem sfR_kin_s_tr_5_aux_RtilK {κ : ℝ} {M : ℕ} {g : RingGeom} {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B)
    (t s KI : ℝ) (hKI : 0 ≤ KI) (hIt : |B.imu t| ≤ KI) (hIs : |B.imu s| ≤ KI) (Kf Kb : ℝ)
    (hu : IsUnit (R.Rhat t s)) (hinv : Ring.inverse (R.Rhat t s) = R.Rhat s t)
    (hf : ‖R.Rhat t s‖ ≤ Kf) (hb : ‖R.Rhat s t‖ ≤ Kb) :
    IsUnit (R.Rtil t s) ∧ Ring.inverse (R.Rtil t s) = R.Rtil s t ∧
      ‖R.Rtil t s‖ ≤ Real.exp (2 * KI) * Kf ∧ ‖Ring.inverse (R.Rtil t s)‖ ≤
        Real.exp (2 * KI) * Kb := by
  set Dm : ℝ → (R2 →L[ℝ] R2) := fun c ↦
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (c • e 1)
  have hDmul : ∀ a c, (Dm a).comp (Dm c) = Dm (a * c) :=
    fun a c ↦ base_stepFacts_aux_kin_ring_s_pot_4_aux_diag_mul a c
  have hD1 : Dm 1 = ContinuousLinearMap.id ℝ R2 := base_stepFacts_aux_kin_ring_s_pot_4_aux_diag_one
  have hRt : ∀ t s, R.Rtil t s =
      (Dm (Real.exp (-B.imu t))).comp ((R.Rhat t s).comp (Dm (Real.exp (B.imu s)))) := fun t s ↦ rfl
  have hprod : ∀ t s, Ring.inverse (R.Rhat t s) = R.Rhat s t → IsUnit (R.Rhat t s) →
      (R.Rtil t s).comp (R.Rtil s t) = ContinuousLinearMap.id ℝ R2 := by
    intro t s hinv hu
    have hRR : (R.Rhat t s).comp (R.Rhat s t) = ContinuousLinearMap.id ℝ R2 := by
      have : R.Rhat t s * R.Rhat s t = 1 := by rw [← hinv, Ring.mul_inverse_cancel _ hu]
      rw [ContinuousLinearMap.mul_def] at this; exact this
    have hcanc : ∀ (a : ℝ) (Y : R2 →L[ℝ] R2),
        (Dm (Real.exp a)).comp ((Dm (Real.exp (-a))).comp Y) = Y := by
      intro a Y
      rw [← ContinuousLinearMap.comp_assoc, hDmul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          hD1, ContinuousLinearMap.id_comp]
    rw [hRt, hRt s t, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
    rw [hcanc (B.imu s), ← ContinuousLinearMap.comp_assoc (R.Rhat t s) (R.Rhat s t), hRR,
        ContinuousLinearMap.id_comp,
      hDmul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, hD1]
  have hmul1 : R.Rhat s t * R.Rhat t s = 1 := by rw [← hinv, Ring.inverse_mul_cancel _ hu]
  have hmul2 : R.Rhat t s * R.Rhat s t = 1 := by rw [← hinv, Ring.mul_inverse_cancel _ hu]
  have hu' : IsUnit (R.Rhat s t) := isUnit_iff_exists.2 ⟨_, hmul1, hmul2⟩
  have hinv' : Ring.inverse (R.Rhat s t) = R.Rhat t s := by
    calc Ring.inverse (R.Rhat s t) =
          Ring.inverse (R.Rhat s t) * (R.Rhat s t * R.Rhat t s) := by rw [hmul1, mul_one]
      _ = R.Rhat t s := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu', one_mul]
  have h1 := hprod t s hinv hu
  have h2 := hprod s t hinv' hu'
  have huT : IsUnit (R.Rtil t s) :=
    isUnit_iff_exists.2 ⟨R.Rtil s t, by rw [ContinuousLinearMap.mul_def, h1]; rfl,
      by rw [ContinuousLinearMap.mul_def, h2]; rfl⟩
  have hinvT : Ring.inverse (R.Rtil t s) = R.Rtil s t := by
    have hab : R.Rtil t s * R.Rtil s t = 1 := by rw [ContinuousLinearMap.mul_def, h1]; rfl
    calc Ring.inverse (R.Rtil t s) =
          Ring.inverse (R.Rtil t s) * (R.Rtil t s * R.Rtil s t) := by rw [hab, mul_one]
      _ = R.Rtil s t := by rw [← mul_assoc, Ring.inverse_mul_cancel _ huT, one_mul]
  have hexp : ∀ x : ℝ, |x| ≤ KI → max 1 |Real.exp x| ≤ Real.exp KI := fun x hx ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact max_le (Real.one_le_exp hKI) (Real.exp_le_exp.2 ((le_abs_self _).trans hx))
  have hnorm : ∀ t s K, |B.imu t| ≤ KI → |B.imu s| ≤ KI → ‖R.Rhat t s‖ ≤ K →
      ‖R.Rtil t s‖ ≤ Real.exp (2 * KI) * K := by
    intro t s K ht hs hK
    have hd1 := (sfR_kin_s_for_2_aux_diag_norm (Real.exp (-B.imu t))).trans
        (hexp _ (by rw [abs_neg]; exact ht))
    have hd2 := (sfR_kin_s_for_2_aux_diag_norm (Real.exp (B.imu s))).trans (hexp _ hs)
    have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
    rw [hRt]
    calc ‖(Dm (Real.exp (-B.imu t))).comp ((R.Rhat t s).comp (Dm (Real.exp (B.imu s))))‖
        ≤ ‖Dm (Real.exp (-B.imu t))‖ * (‖R.Rhat t s‖ * ‖Dm (Real.exp (B.imu s))‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ Real.exp KI * (K * Real.exp KI) :=
        mul_le_mul hd1 (mul_le_mul hK hd2 (norm_nonneg _) hK0) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (2 * KI) * K := by rw [show (2 : ℝ) * KI = KI + KI by ring, Real.exp_add]; ring
  exact ⟨huT, hinvT, hnorm t s Kf hIt hIs hf, by rw [hinvT]; exact hnorm s t Kb hIs hIt hb⟩

/-- Under the recipe hypotheses and the nondegeneracy bound on `C_M`, `|∇X|² ≥ 1/8` on the ball of
radius `8 γ*² ℓ`. -/
private theorem sfR_kin_s_for_2_aux_nondegR {κ : ℝ} {g : RingGeom} {B : Layer.NodeBackground g}
    (p : Layer.LayerParams)
    (R : Layer.NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev Cg : ℝ}
    (hH : Layer.RecipeHyp p R K Nprev Cg) (hM : 1 ≤ p.M)
    (CM : ℕ → ℝ) (hCM : ∀ M : ℕ, 0 ≤ CM M ∧ ∀ (G : Analysis.Poly M) (j : Fin 2),
      ∀ x ∈ ball (0 : R2) 1,
      |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G) 0| ≤ 2 * CM M * ‖G‖ * ‖x‖)
    (hr1 : 8 * p.gammaStar ^ 2 * p.ell ≤ 1)
    (hsmall : p.gauge Cg ^ 2 *
          (2 * CM p.M * p.gauge Cg ^ 2 * (8 * p.gammaStar ^ 2 * p.ell)) ≤ 1 / 32) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ ball (0 : R2) (8 * p.gammaStar ^ 2 * p.ell), 1 / 8 ≤
          Layer.gradSq (R.X t) x := by
  intro t ht
  obtain ⟨hC0, hC⟩ := hCM p.M
  have hKX : 0 ≤ p.gauge Cg ^ 2 := by positivity
  have hXt := Layer.Xt_le_gauge_ring _ _ p R K _ hH t ht
  have hlin := (sfR_kin_s_for_2_aux_xiN p R K hH t ht).1
  exact sfR_kin_s_for_2_aux_gradSq_ball hM hC0 hKX hC hr1 hsmall (R.Xt t) hXt hlin

/-- Kinematic records with the conjugated propagator: jets at most `sfRKinRr`, `Φ` invertible and
at most `γ*`, `R̃` and its inverse at most `e² sfRKinRr`, `|∇X|² ≥ 1/8` on the frame ball, and
linear part at least `2^(-1/2)`. -/
private theorem sfR_kinT_aux_records_T_ring {κ : ℝ} {g : RingGeom} {B : Layer.NodeBackground g}
    (p : Layer.LayerParams)
    (R : Layer.NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev : ℝ} (Cg : ℝ)
    (hH : Layer.RecipeHyp p R K Nprev Cg) (hA : Layer.AmpBound p R) {ε : ℝ} (hε : ε ≤ 1e-5)
    (hDr : Layer.DressHyp R ε) (hM : 1 ≤ p.M)
    (CM : ℕ → ℝ) (hCM : ∀ M : ℕ, 0 ≤ CM M ∧ ∀ (G : Analysis.Poly M) (j : Fin 2),
      ∀ x ∈ ball (0 : R2) 1,
      |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G) 0| ≤ 2 * CM M * ‖G‖ * ‖x‖)
    (hr1 : 8 * p.gammaStar ^ 2 * p.ell ≤ 1)
    (hsmall : p.gauge Cg ^ 2 *
          (2 * CM p.M * p.gauge Cg ^ 2 * (8 * p.gammaStar ^ 2 * p.ell)) ≤ 1 / 32) :
    ∀ t ∈ Icc B.tIn B.τ,
      ‖R.Xt t‖ ≤ sfRKinRr p Cg ∧
      (IsUnit (R.Phi t B.tIn) ∧ ‖R.Phi t B.tIn‖ ≤ p.gammaStar ∧
          ‖Ring.inverse (R.Phi t B.tIn)‖ ≤ p.gammaStar) ∧
      (IsUnit (R.Rtil t B.tIn) ∧ Ring.inverse (R.Rtil t B.tIn) = R.Rtil B.tIn t ∧
        ‖R.Rtil t B.tIn‖ ≤ Real.exp 2 * sfRKinRr p Cg ∧ ‖Ring.inverse (R.Rtil t B.tIn)‖ ≤
          Real.exp 2 * sfRKinRr p Cg) ∧
      (∀ x ∈ ball (0 : R2) (8 * p.gammaStar ^ 2 * p.ell), 1 / 8 ≤ Layer.gradSq (R.X t) x) ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (R.Xt t)‖ := by
  intro t ht
  have htin : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hH.wf.tIn_lt.le⟩
  obtain ⟨hX, hΦ, ⟨hu, hinv, hf, hb⟩, -, hxi⟩ := sfR_kin_records_ring p R K Cg hH hA hε hDr t ht
  obtain ⟨hΦu, -, hΦf, hΦb⟩ := hΦ B.tIn htin
  have hI0 : |B.imu B.tIn| ≤ 1 := by
    change |∫ s in B.tIn..B.tIn, B.mu s| ≤ 1
    rw [intervalIntegral.integral_same, abs_zero]; exact zero_le_one
  have hIt : |B.imu t| ≤ 1 := hH.imu_le t ht
  have hb' : ‖R.Rhat B.tIn t‖ ≤ sfRKinRr p Cg := by rw [← hinv]; exact hb
  have hT := sfR_kin_s_tr_5_aux_RtilK R t B.tIn 1 zero_le_one hIt hI0 _ _ hu hinv hf hb'
  simp only [mul_one] at hT
  exact ⟨hX, ⟨hΦu, hΦf, hΦb⟩, hT,
      sfR_kin_s_for_2_aux_nondegR p R K hH hM CM hCM hr1 hsmall t ht, hxi.1⟩

/-- The kinematic records of `sfR_kinT_aux_records_T_ring` for a landed layer `m` of a tower, read
off its recipe at time `s`. -/
private theorem sfR_kinT_aux_frozen_T_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : TowerData g κc Pr) (Cg : ℝ → ℝ) (m : ℕ) (s : ℝ)
    (hrec : T'.StagePDEAtRing Cg m s) (hM : 1 ≤ (T'.pl.P m).M)
    (CM : ℕ → ℝ) (hCM : ∀ M : ℕ, 0 ≤ CM M ∧ ∀ (G : Analysis.Poly M) (j : Fin 2),
      ∀ x ∈ ball (0 : R2) 1,
      |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G) 0| ≤ 2 * CM M * ‖G‖ * ‖x‖)
    (hr1 : 8 * (T'.pl.P m).gammaStar ^ 2 * (T'.pl.P m).ell ≤ 1)
    (hsmall : (T'.pl.P m).gauge (Cg (T'.pl.P m).β) ^ 2 *
      (2 * CM (T'.pl.P m).M * (T'.pl.P m).gauge (Cg (T'.pl.P m).β) ^ 2 *
          (8 * (T'.pl.P m).gammaStar ^ 2 * (T'.pl.P m).ell)) ≤ 1 / 32) :
    ∃ Rw : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m s), T'.IsKinOnRing m s Rw ∧
      ∀ t ∈ Icc (T'.pl.tIn m) s,
        ‖Rw.Xt t‖ ≤ sfRKinRr (T'.pl.P m) (Cg (T'.pl.P m).β) ∧
        (IsUnit (Rw.Phi t (T'.pl.tIn m)) ∧ ‖Rw.Phi t (T'.pl.tIn m)‖ ≤ (T'.pl.P m).gammaStar ∧
          ‖Ring.inverse (Rw.Phi t (T'.pl.tIn m))‖ ≤ (T'.pl.P m).gammaStar) ∧
        (IsUnit (Rw.Rtil t (T'.pl.tIn m)) ∧ Ring.inverse (Rw.Rtil t (T'.pl.tIn m)) =
          Rw.Rtil (T'.pl.tIn m) t ∧
          ‖Rw.Rtil t (T'.pl.tIn m)‖ ≤ Real.exp 2 * sfRKinRr (T'.pl.P m) (Cg (T'.pl.P m).β) ∧
          ‖Ring.inverse (Rw.Rtil t (T'.pl.tIn m))‖ ≤
            Real.exp 2 * sfRKinRr (T'.pl.P m) (Cg (T'.pl.P m).β)) ∧
        (∀ x ∈ ball (0 : R2) (8 * (T'.pl.P m).gammaStar ^ 2 * (T'.pl.P m).ell), 1 / 8 ≤
          Layer.gradSq (Rw.X t) x) ∧
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (Rw.Xt t)‖ := by
  obtain ⟨R, hkin, hA, Kc, hH, -, ε, hε, hDr⟩ := hrec
  exact ⟨R, hkin, fun t ht ↦
      sfR_kinT_aux_records_T_ring (T'.pl.P m) R Kc (Cg (T'.pl.P m).β) hH hA hε hDr hM
      CM hCM hr1 hsmall t ht⟩

/-- The propagator bound `γ_L i` of the frame of the stage is `|2 γ*|` of the corresponding
layer. -/
theorem sfR_kin_s_for_2_aux_gammaL {g : RingGeom} {Pr : Layer.Profiles} {b : RingBaseParams g}
    (T : TowerData g b.kapC Pr) (k : ℕ)
    (pn : Layer.LayerParams) (Te : ℝ) (i : Fin (k + 1)) :
    Evolution.γL (Evolution.frameOf T b k pn Te) (sfRr0 T k pn) i =
      |2 * (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).gammaStar| := by
  set p : Layer.LayerParams := (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn)
  have hℓ : 0 < p.ell := by
    unfold LayerParams.ell; exact Real.rpow_pos_of_pos
        (by unfold LayerParams.N; exact Real.exp_pos _) _
  change Real.sqrt (8 * p.gammaStar ^ 2 * p.ell / (2 * p.ell)) = |2 * p.gammaStar|
  rw [show 8 * p.gammaStar ^ 2 * p.ell / (2 * p.ell) = (2 * p.gammaStar) ^ 2 by field_simp; ring]
  exact Real.sqrt_sq_eq_abs _

/-- For a landed layer, a kinematic recipe whose bounds sit within half the frame region: jets at
most `R/2`, `Φ` and its inverse at most `γ_L/2`, `R̃` and its inverse at most `R/2`, and gradients
at least `2c`. -/
theorem sfR_kinT_aux_to_half_frozen {g : RingGeom} {Pr : Layer.Profiles} {b : RingBaseParams g}
    (T T' : TowerData g b.kapC Pr)
    (k : ℕ) (pn : Layer.LayerParams) (Te : ℝ) (Cg : ℝ → ℝ) (i : Fin (k + 1))
    (hi : i.val + 1 ≤ k) (t₁ : ℝ)
    (hP : T'.pl.P (i.val + 1) = T.pl.P (i.val + 1))
    (htin : T'.pl.tIn (i.val + 1) = T.pl.tIn (i.val + 1))
    (hrec : T'.StagePDEAtRing Cg (i.val + 1) t₁) (hM : 1 ≤ (T.pl.P (i.val + 1)).M)
    (CM : ℕ → ℝ) (hCM : ∀ M : ℕ, 0 ≤ CM M ∧ ∀ (G : Analysis.Poly M) (j : Fin 2),
      ∀ x ∈ ball (0 : R2) 1,
      |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G) 0| ≤ 2 * CM M * ‖G‖ * ‖x‖)
    (hr1 : 8 * (T.pl.P (i.val + 1)).gammaStar ^ 2 * (T.pl.P (i.val + 1)).ell ≤ 1)
    (hsmall : (T.pl.P (i.val + 1)).gauge (Cg (T.pl.P (i.val + 1)).β) ^ 2 *
      (2 * CM (T.pl.P (i.val + 1)).M * (T.pl.P (i.val + 1)).gauge (Cg (T.pl.P (i.val + 1)).β) ^ 2 *
        (8 * (T.pl.P (i.val + 1)).gammaStar ^ 2 * (T.pl.P (i.val + 1)).ell)) ≤ 1 / 32)
    (R c : ℝ) (hR : 2 * (Real.exp 2 * sfRKinRr (T.pl.P (i.val + 1)) (Cg (T.pl.P (i.val + 1)).β)) ≤
          R) (hc : 2 * c ≤ 1 / 8) :
    ∃ Rw : Layer.NodeRecipeKin b.kapC (T'.pl.P (i.val + 1)).M (T'.nbg (i.val + 1) t₁),
          T'.IsKinOnRing (i.val + 1) t₁ Rw ∧
      ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) t₁, ‖Rw.Xt t‖ ≤ R / 2 ∧
        (IsUnit (Rw.Phi t (T.pl.tIn (i.val + 1))) ∧ ‖Rw.Phi t (T.pl.tIn (i.val + 1))‖ ≤
          Evolution.γL (Evolution.frameOf T b k pn Te) (sfRr0 T k pn) i / 2 ∧
          ‖Ring.inverse (Rw.Phi t (T.pl.tIn (i.val + 1)))‖ ≤
            Evolution.γL (Evolution.frameOf T b k pn Te) (sfRr0 T k pn) i / 2) ∧
        (IsUnit (Rw.Rtil t (T.pl.tIn (i.val + 1))) ∧ ‖Rw.Rtil t (T.pl.tIn (i.val + 1))‖ ≤ R / 2 ∧
          ‖Ring.inverse (Rw.Rtil t (T.pl.tIn (i.val + 1)))‖ ≤ R / 2) ∧
        (∀ x ∈ ball (0 : R2) (sfRr0 T k pn i), 2 * c ≤ gradSq (Rw.X t) x) ∧
          2 * c ≤ ‖Analysis.Poly.linVec (Rw.Xt t)‖ := by
  have hM' : 1 ≤ (T'.pl.P (i.val + 1)).M := by rw [hP]; exact hM
  have hr1' : 8 * (T'.pl.P (i.val + 1)).gammaStar ^ 2 * (T'.pl.P (i.val + 1)).ell ≤ 1 := by
    rw [hP]; exact hr1
  have hsmall' : (T'.pl.P (i.val + 1)).gauge (Cg (T'.pl.P (i.val + 1)).β) ^ 2 *
      (2 * CM (T'.pl.P (i.val + 1)).M * (T'.pl.P (i.val + 1)).gauge
        (Cg (T'.pl.P (i.val + 1)).β) ^ 2 *
        (8 * (T'.pl.P (i.val + 1)).gammaStar ^ 2 * (T'.pl.P (i.val + 1)).ell)) ≤
          1 / 32 := by rw [hP]; exact hsmall
  obtain ⟨Rw, hkin, hb⟩ := sfR_kinT_aux_frozen_T_ring T' Cg (i.val + 1) t₁ hrec hM' CM
      hCM hr1' hsmall'
  refine ⟨Rw, hkin, fun t ht ↦ ?_⟩
  have ht' : t ∈ Icc (T'.pl.tIn (i.val + 1)) t₁ := by rw [htin]; exact ht
  obtain ⟨hX, ⟨hΦu, hΦf, hΦb⟩, ⟨hRu, -, hRf, hRb⟩, hgs, hlv⟩ := hb t ht'
  have hγL : (T'.pl.P (i.val + 1)).gammaStar ≤
      Evolution.γL (Evolution.frameOf T b k pn Te) (sfRr0 T k pn) i / 2 := by
    rw [sfR_kin_s_for_2_aux_gammaL, ite_eq_left hi, hP, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := le_abs_self (T.pl.P (i.val + 1)).gammaStar
    linarith
  have hr0 : sfRr0 T k pn i = 8 * (T'.pl.P (i.val + 1)).gammaStar ^ 2 *
      (T'.pl.P (i.val + 1)).ell := by
    unfold sfRr0; rw [ite_eq_left hi, hP]
  have hR2 : Real.exp 2 * sfRKinRr (T'.pl.P (i.val + 1)) (Cg (T'.pl.P (i.val + 1)).β) ≤ R / 2 := by
    rw [hP]; linarith
  have hkR : sfRKinRr (T'.pl.P (i.val + 1)) (Cg (T'.pl.P (i.val + 1)).β) ≤ R / 2 := by
    refine le_trans ?_ hR2
    have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have h0 : 0 ≤ sfRKinRr (T'.pl.P (i.val + 1)) (Cg (T'.pl.P (i.val + 1)).β) :=
      le_trans (by positivity) (le_max_left _ _)
    nlinarith
  have hsq : (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
  rw [htin] at hΦu hΦf hΦb hRu hRf hRb
  refine ⟨hX.trans hkR, ⟨hΦu, hΦf.trans hγL, hΦb.trans hγL⟩, ⟨hRu, hRf.trans hR2, hRb.trans hR2⟩,
      fun x hx ↦ ?_, hc.trans (hsq.trans hlv)⟩
  rw [hr0] at hx
  exact hc.trans (hgs x hx)

/-- Constant `4 K_J` that bounds the growth rate of the wave vector. -/
noncomputable def sfRKD (KJ : ℝ) : ℝ := 4 * KJ

/-- Jet bound `max(1, √2 exp(2 (M+1)² (M!)² K_J Tlen))` for the phase of a live recipe. -/
noncomputable def sfRKX (Mb : ℕ) (KJ Tlen : ℝ) : ℝ :=
  max 1 (Real.sqrt 2 * Real.exp (2 * ((Mb : ℝ) + 1) ^ 2 * (Mb.factorial : ℝ) ^ 2 * KJ * Tlen))

/-- With coefficient bounds `K_a`, `K_b` and `|μ| ≤ K_μ` over a window of length at most `Tlen`, the
amplitude propagator is invertible with norm at most `exp((K_a + K_b + K_μ) Tlen)`. -/
private theorem sfR_kin_s_tr_5_aux_Rhat {κ : ℝ} {M : ℕ} {g : RingGeom} {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (Ka Kb Kμ Tlen : ℝ) (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb) (hKμ : 0 ≤ Kμ)
    (ha : ∀ t ∈ Icc B.tIn B.τ, |B.sigma κ * R.ad t| ≤ Ka)
    (hb : ∀ t ∈ Icc B.tIn B.τ, |B.sigma κ * R.bd t| ≤ Kb)
    (hμ : ∀ t ∈ Icc B.tIn B.τ, |B.mu t| ≤ Kμ) (hlen : B.τ - B.tIn ≤ Tlen) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ s ∈ Icc B.tIn B.τ, IsUnit (R.Rhat t s) ∧
    Ring.inverse (R.Rhat t s) = R.Rhat s t ∧
      ‖R.Rhat t s‖ ≤ Real.exp ((Ka + Kb + Kμ) * Tlen) := by
  have hgen : ∀ τ ∈ Icc B.tIn B.τ,
      ‖Layer.ampGenRing (B.sigma κ * R.ad τ) (B.sigma κ * R.bd τ) (B.mu τ)‖ ≤
        Ka + Kb + Kμ := fun τ hτ ↦
    (sfR_kin_s_for_2_aux_gen _ _ _).trans (add_le_add (add_le_add (ha τ hτ) (hb τ hτ)) (hμ τ hτ))
  have hunit := Tower.child_kin_bounds_aux_unit _ B.tIn B.τ (Ka + Kb + Kμ) hgen R.Rhat R.prop
  have hgr := Evolution.linPropagator_opNorm_le _ B.tIn B.τ (Ka + Kb + Kμ) hgen R.Rhat R.prop
  intro t ht s hs
  have hspan : |t - s| ≤ Tlen := by
    rw [abs_sub_le_iff]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  exact ⟨(hunit t ht s hs).1, (hunit t ht s hs).2,
    (hgr s hs t ht).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hspan (by positivity)))⟩

/-- With background velocity gradients bounded by `K_D`, the kinematic propagator is invertible with
norm at most `exp(K_D Tlen)` and the wave vector stays within the factor `e^(±K_D Tlen)` of its
initial length. -/
private theorem sfR_kin_s_tr_5_aux_Phi {κ : ℝ} {M : ℕ} {g : RingGeom} {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (hM : 1 ≤ M) (hera : B.tIn ≤ B.τ) (KD Tlen : ℝ) (hKD : 0 ≤ KD)
    (hD : ∀ t ∈ Icc B.tIn B.τ, ‖B.D t‖ ≤ KD) (hlen : B.τ - B.tIn ≤ Tlen)
    (h0 : ∀ t ∈ Icc B.tIn B.τ, B.U t 0 = 0)
    (hd : ∀ t ∈ Icc B.tIn B.τ, DifferentiableAt ℝ (B.U t) 0) :
    (∀ t ∈ Icc B.tIn B.τ, ∀ s ∈ Icc B.tIn B.τ,
      IsUnit (R.Phi t s) ∧ Ring.inverse (R.Phi t s) = R.Phi s t ∧
      ‖R.Phi t s‖ ≤ Real.exp (KD * Tlen)) ∧
    (∀ t ∈ Icc B.tIn B.τ,
      Real.exp (-(KD * Tlen)) * ‖Layer.xiN R.Xt B.tIn‖ ≤ ‖Layer.xiN R.Xt t‖ ∧
        ‖Layer.xiN R.Xt t‖ ≤ Real.exp (KD * Tlen) * ‖Layer.xiN R.Xt B.tIn‖) := by
  have hunit := Tower.child_kin_bounds_aux_unit (fun t ↦ B.D t) B.tIn B.τ KD hD R.Phi R.flow
  have hgr := Evolution.linPropagator_opNorm_le (fun t ↦ B.D t) B.tIn B.τ KD hD R.Phi R.flow
  have hspan : ∀ t ∈ Icc B.tIn B.τ, ∀ s ∈ Icc B.tIn B.τ, |t - s| ≤ Tlen := fun t ht s hs ↦ by
    rw [abs_sub_le_iff]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  have hPhi : ∀ t ∈ Icc B.tIn B.τ, ∀ s ∈ Icc B.tIn B.τ, ‖R.Phi t s‖ ≤ Real.exp (KD * Tlen) :=
    fun t ht s hs ↦
    (hgr s hs t ht).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hspan t ht s hs) hKD))
  have htin : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hera⟩
  set A' : ℝ → (R2 →L[ℝ] R2) :=
    fun τ ↦ -(ContinuousLinearMap.adjoint (B.D τ) : R2 →L[ℝ] R2) with hA'
  have hxiODE : ∀ τ ∈ Icc B.tIn B.τ,
      HasDerivWithinAt (fun s ↦ Layer.xiN R.Xt s) (A' τ (Layer.xiN R.Xt τ))
      (Icc B.tIn B.τ) τ := by
    intro τ hτ
    have h := Analysis.LA6_linVec M M hM hM B.U (Icc B.tIn B.τ) h0 R.Xt R.phase.solves τ hτ
    rw [linField_jacobianAtZero_eq_neg_adjoint B.toBackground τ (hd τ hτ)] at h
    refine h.congr_deriv ?_
    simp [hA', Layer.xiN]
  have hA'K : ∀ τ ∈ Icc B.tIn B.τ, ‖A' τ‖ ≤ KD := fun τ hτ ↦ by cas
  have hξgr := BoussinesqBlowup.Evolution.linODE_norm_le_exp_mul_norm A' B.tIn B.τ KD hA'K
      (fun s ↦ Layer.xiN R.Xt s) hxiODE
  have hE1 : 0 < Real.exp (KD * Tlen) := Real.exp_pos _
  have hxi : ∀ t ∈ Icc B.tIn B.τ, Real.exp (-(KD * Tlen)) * ‖Layer.xiN R.Xt B.tIn‖ ≤
      ‖Layer.xiN R.Xt t‖ ∧
      ‖Layer.xiN R.Xt t‖ ≤ Real.exp (KD * Tlen) * ‖Layer.xiN R.Xt B.tIn‖ := by
    intro t ht
    have hup := (hξgr B.tIn htin t ht).trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hspan t ht B.tIn htin) hKD))
        (norm_nonneg _))
    have hlo := (hξgr t ht B.tIn htin).trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hspan B.tIn htin t ht) hKD))
        (norm_nonneg _))
    refine ⟨?_, hup⟩
    rw [Real.exp_neg, inv_mul_le_iff₀ hE1]
    exact hlo
  exact ⟨fun t ht s hs ↦ ⟨(hunit t ht s hs).1, (hunit t ht s hs).2, hPhi t ht s hs⟩, hxi⟩

/-- Kinematic bounds of the child layer along a live stage run: every time has a kinematic recipe
with phase jet at most `sfRKX`, `Φ` and its inverse at most `γ*`, `R̃` and its inverse at most
`γ_R`, `|∇X|² ≥ 1/8` on the frame ball under the nondegeneracy bound, and linear part at least
`2^(-1/2)`. -/
theorem sfR_kin_live_ring {g : RingGeom} {κc : ℝ} {Pr : Profiles} (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (k : ℕ) (hk : 1 ≤ k) (Mb : ℕ) (hMb : 1 ≤ Mb) (KJ Tlen : ℝ) (hKJ : 0 ≤ KJ) (hTlen : 0 ≤ Tlen)
    (CM : ℕ → ℝ) (hCM0 : ∀ M, 0 ≤ CM M)
    (hCM : ∀ (M : ℕ) (G : Analysis.Poly M) (j : Fin 2), ∀ x ∈ ball (0 : R2) 1,
      |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G) 0| ≤ 2 * CM M * ‖G‖ * ‖x‖) :
    ∀ (Kμ : ℝ), 0 ≤ Kμ →
    ∀ (Smax Gmax Kκ : ℝ), 0 ≤ Smax → 0 ≤ Gmax → 0 ≤ Kκ → 0 < κc →
    ∃ γR : ℝ, 1 ≤ γR ∧
    ∀ (T T' : TowerData g κc Pr) (c : Tower.ControlMember Tower.flatScheme)
          (pn : LayerParams) (t₁ Λ' : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₁ →
          T'.RunRegular k t₁ →
      (T'.pl.P (k + 1)).M = Mb → T'.pl.tIn (k + 1) = T.pl.t k → 0 ≤ T.pl.t k → T.pl.t k < t₁ →
          t₁ ≤ T.pl.t k + Tlen →
      (∀ t ∈ Icc (T.pl.t k) t₁, (T'.nbg (k + 1) t₁).U t 0 = 0 ∧
          ∀ (q : Fin 2) (a b' : ℕ), a + b' ≤ Mb →
          ContDiffOn ℝ ∞ (fun x ↦ (T'.nbg (k + 1) t₁).U t x q) (Metric.ball 0 2) ∧
          |Analysis.mixedPartial a b' (fun x ↦ (T'.nbg (k + 1) t₁).U t x q) 0| ≤ KJ) →
      |(T'.nbg (k + 1) t₁).sigma κc| ≤ Smax →
          (∀ t ∈ Icc (T.pl.t k) t₁, ‖(T'.nbg (k + 1) t₁).G t‖ ≤ Gmax) →
      1 ≤ (T'.nbg (k + 1) t₁).Aflat →
          (∀ t ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).kappaC t| ≤ Kκ) →
      (∀ t ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).mu t| ≤ Kμ ∧ |(T'.nbg (k + 1) t₁).imu t| ≤
          Kμ * (t₁ - T.pl.t k)) →
      ContinuousOn (T'.nbg (k + 1) t₁).mu (Icc (T.pl.t k) t₁) →
      (∀ s ∈ Icc (T.pl.t k) t₁, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN (k + 1) s‖ ∧
          ‖T'.pl.xiN (k + 1) s‖ ≤ 6.5 / T'.pl.psi0 (k + 1)) →
      (∀ s ∈ Icc (T.pl.t k) t₁, ∀ t ∈ Icc (T.pl.t k) t₁, ‖T'.pl.Phi (k + 1) t s‖ ≤ pn.gammaStar) →
      (T'.pl.P (k + 1)).gammaStar = pn.gammaStar → 8 * pn.gammaStar ^ 2 * pn.ell ≤ 1 →
      ∃ Rw : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) t₁),
          T'.IsKinOnRing (k + 1) t₁ Rw ∧
        (∀ t ∈ Icc (T'.pl.tIn (k + 1)) t₁, ‖(T'.nbg (k + 1) t₁).D t‖ ≤ sfRKD KJ ∧
          (T'.nbg (k + 1) t₁).U t 0 = 0 ∧
          DifferentiableAt ℝ ((T'.nbg (k + 1) t₁).U t) 0) ∧
        ∀ t ∈ Icc (T'.pl.tIn (k + 1)) t₁,
          ‖Rw.Xt t‖ ≤ sfRKX Mb KJ Tlen ∧
          (IsUnit (Rw.Phi t (T'.pl.tIn (k + 1))) ∧ ‖Rw.Phi t (T'.pl.tIn (k + 1))‖ ≤ pn.gammaStar ∧
            ‖Ring.inverse (Rw.Phi t (T'.pl.tIn (k + 1)))‖ ≤ pn.gammaStar) ∧
          (IsUnit (Rw.Rtil t (T'.pl.tIn (k + 1))) ∧ Ring.inverse (Rw.Rtil t (T'.pl.tIn (k + 1))) =
            Rw.Rtil (T'.pl.tIn (k + 1)) t ∧
            ‖Rw.Rtil t (T'.pl.tIn (k + 1))‖ ≤ γR ∧
            ‖Ring.inverse (Rw.Rtil t (T'.pl.tIn (k + 1)))‖ ≤ γR) ∧
          (∀ Xb : ℝ, 0 ≤ Xb → ‖Rw.Xt t‖ ≤ Xb →
            Xb * (2 * CM Mb * Xb * (8 * pn.gammaStar ^ 2 * pn.ell)) ≤ 1 / 32 →
            ∀ x ∈ ball (0 : R2) (8 * pn.gammaStar ^ 2 * pn.ell), 1 / 8 ≤ Layer.gradSq (Rw.X t) x) ∧
          (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (Rw.Xt t)‖ := by
  set KD : ℝ := 4 * KJ with hKD
  have hKD0 : 0 ≤ KD := by positivity
  set Kop : ℝ := 2 * ((Mb : ℝ) + 1) ^ 2 * (Mb.factorial : ℝ) ^ 2 * KJ with hKop
  have hKop0 : 0 ≤ Kop := by positivity
  set KX : ℝ := max 1 (Real.sqrt 2 * Real.exp (Kop * Tlen)) with hKX
  set γΦ : ℝ := Real.exp (KD * Tlen)
  have eKD : sfRKD KJ = KD := by rw [hKD]; rfl
  have eKX : sfRKX Mb KJ Tlen = KX := by rw [hKX, hKop]; rfl
  rw [eKD, eKX]
  intro Kμ hKμ Smax Gmax Kκ hSmax _ hKκ hκ
  set Ka : ℝ := Smax * (Gmax * Real.exp (2 * (KD * Tlen))) with hKa
  set Kb : ℝ := Smax * (Kκ * κc⁻¹ * (Real.exp (KD * Tlen) * Real.sqrt 2)) with hKb
  have hKa0 : 0 ≤ Ka := by positivity
  have hKb0 : 0 ≤ Kb := by have := hκ.le; positivity
  set γR : ℝ := Real.exp (2 * (Kμ * Tlen)) * Real.exp ((Ka + Kb + Kμ) * Tlen) with hγR
  have hγR1 : 1 ≤ γR := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (Real.one_le_exp (by positivity))
  refine ⟨γR, hγR1, ?_⟩
  intro T T' c pn t₁ Λ' hrun _hreg hMb htIn _ htk1 ht₁T hjets hσ hGb hAf hκC hμ _ hwin hdef _hγ hr1
  subst hMb
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := id hrun
  obtain ⟨R, hR, -⟩ := hreal (k + 1) (by omega) le_rfl
  refine ⟨R, hR, ?_⟩
  have hM1 : 1 ≤ (T'.pl.P (k + 1)).M := hMb
  have hBtIn : (T'.nbg (k + 1) t₁).tIn = T.pl.t k := htIn
  have hBτ : (T'.nbg (k + 1) t₁).τ = t₁ := rfl
  have hIcc : Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ = Icc (T.pl.t k) t₁ := by
    rw [hBtIn, hBτ]
  have hIccT : Icc (T'.pl.tIn (k + 1)) t₁ = Icc (T.pl.t k) t₁ := by rw [htIn]
  have hera : (T'.nbg (k + 1) t₁).tIn ≤ (T'.nbg (k + 1) t₁).τ := by rw [hBtIn, hBτ]; exact htk1.le
  have hlen : (T'.nbg (k + 1) t₁).τ - (T'.nbg (k + 1) t₁).tIn ≤ Tlen := by rw [hBtIn, hBτ]; linarith
  have h0B : T.pl.t k ∈ Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ := by
    rw [hIcc]; exact ⟨le_rfl, htk1.le⟩
  have hJt : ∀ t ∈ Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ, ∀ (q : Fin 2) (a b' : ℕ),
      a + b' ≤ (T'.pl.P (k + 1)).M →
      |Analysis.mixedPartial a b' (fun x ↦ (T'.nbg (k + 1) t₁).U t x q) 0| ≤ KJ := by
    rw [hIcc]; intro t ht q a b' hab; exact ((hjets t ht).2 q a b' hab).2
  have hD : ∀ t ∈ Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ,
      ‖(T'.nbg (k + 1) t₁).D t‖ ≤ KD := by
    rw [hIcc]; intro t ht
    have hsm : ∀ q : Fin 2, DifferentiableAt ℝ (fun x ↦ (T'.nbg (k + 1) t₁).U t x q) 0 := fun q ↦
      ((((hjets t ht).2 q 0 0 (Nat.zero_le _)).1.differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))))
    refine sfR_kin_s_tr_5_aux_Dnorm ((T'.nbg (k + 1) t₁).U t) hsm KJ (fun q i ↦ ?_)
    fin_cases i
    · exact ((hjets t ht).2 q 1 0 (by omega)).2
    · exact ((hjets t ht).2 q 0 1 (by omega)).2
  have h0 : ∀ t ∈ Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ,
      (T'.nbg (k + 1) t₁).U t 0 = 0 := by
    grind
  have hd : ∀ t ∈ Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ,
      DifferentiableAt ℝ ((T'.nbg (k + 1) t₁).U t) 0 := by
    rw [hIcc]; intro t ht
    have hc : ∀ q : Fin 2, DifferentiableAt ℝ (fun x ↦ (T'.nbg (k + 1) t₁).U t x q) 0 := fun q ↦
      ((((hjets t ht).2 q 0 0 (Nat.zero_le _)).1.differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))))
    rw [show (T'.nbg (k + 1) t₁).U t = fun x ↦ (T'.nbg (k + 1) t₁).U t x from rfl,
        differentiableAt_euclidean]
    exact hc
  have hXin : (T'.nbg (k + 1) t₁).Xin = 1 := by
    change Tower.TowerData.entryXOf (k + 1) = 1
    unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
  obtain ⟨hdat, -, hseedn⟩ :=
    Tower.stepFacts_suppliers_aux_phaseDatum_facts (T'.nbg (k + 1) t₁).toBackground
        (T'.pl.P (k + 1)).M hM1
  have hXin' : (T'.nbg (k + 1) t₁).toBackground.Xin = 1 := hXin
  rw [hXin'] at hdat hseedn
  norm_num at hdat hseedn
  have hxi0 : ‖Layer.xiN R.Xt (T'.nbg (k + 1) t₁).tIn‖ = Real.sqrt 2 := by
    rw [show (T'.nbg (k + 1) t₁).tIn = (T'.nbg (k + 1) t₁).toBackground.tIn from rfl,
      BoussinesqBlowup.Layer.xiN_tIn_eq_seedDir (T'.nbg (k + 1) t₁).toBackground (T'.pl.P (k + 1)).M
        hM1 R.Xt R.phase]
    exact hseedn
  have hX0 : ‖R.Xt (T'.nbg (k + 1) t₁).tIn‖ ≤ Real.sqrt 2 := by
    rw [show (T'.nbg (k + 1) t₁).tIn =
        (T'.nbg (k + 1) t₁).toBackground.tIn from rfl, R.phase.datum]; exact hdat
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨hPhi, hxi⟩ := sfR_kin_s_tr_5_aux_Phi R hM1 hera KD Tlen hKD0 hD hlen h0 hd
  have hGb' : ∀ τ ∈ Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ, ‖(T'.nbg (k + 1) t₁).G τ‖ ≤
      Gmax := by rw [hIcc]; exact hGb
  have hab := sfR_kin_s_tr_5_aux_a0 R Gmax KD Tlen hGb' hAf
      (by rw [hxi0]; positivity) hxi
  have ha : ∀ t ∈ Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ,
      |(T'.nbg (k + 1) t₁).sigma κc * R.ad t| ≤ Ka := by
    intro t ht
    have hex : R.ad t = R.a0 t := (hR.exact t ht).1
    rw [abs_mul, hex, hKa]
    refine mul_le_mul hσ (((hab t ht).1).trans ?_) (abs_nonneg _) hSmax
    rw [hxi0]
    exact div_le_self (by positivity) hsqrt2
  have hbd : ∀ t ∈ Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ,
      |(T'.nbg (k + 1) t₁).sigma κc * R.bd t| ≤ Kb := by
    intro t ht
    have hex := (hR.exact t ht).2
    have ht' : t ∈ Icc (T.pl.t k) t₁ := by rw [← hIcc]; exact ht
    have hkap := hκC t ht'
    have hbd' : R.bd t = (T'.nbg (k + 1) t₁).kappaC t * R.b0 t / κc := by
      rw [eq_div_iff hκ.ne', mul_comm]; exact hex
    have hb0 : |R.b0 t| ≤ Real.exp (KD * Tlen) * Real.sqrt 2 := by
      have := (hab t ht).2; rw [hxi0] at this; exact this
    rw [abs_mul, hbd', abs_div, abs_mul, hKb, abs_of_pos hκ]
    refine mul_le_mul hσ ?_ (by positivity) hSmax
    have hkb := mul_le_mul hkap hb0 (abs_nonneg _) hKκ
    calc |(T'.nbg (k + 1) t₁).kappaC t| * |R.b0 t| / κc =
          (|(T'.nbg (k + 1) t₁).kappaC t| * |R.b0 t|) * κc⁻¹ := div_eq_mul_inv _ _
      _ ≤ (Kκ * (Real.exp (KD * Tlen) * Real.sqrt 2)) * κc⁻¹ :=
        mul_le_mul_of_nonneg_right hkb (inv_nonneg.2 hκ.le)
      _ = Kκ * κc⁻¹ * (Real.exp (KD * Tlen) * Real.sqrt 2) := by ring
  have hμ' : ∀ t ∈ Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ,
      |(T'.nbg (k + 1) t₁).mu t| ≤ Kμ := by
    grind
  have hRhat := sfR_kin_s_tr_5_aux_Rhat R Ka Kb Kμ Tlen hKa0 hKb0 hKμ ha hbd hμ' hlen
  have hKI0 : 0 ≤ Kμ * Tlen := by positivity
  have hI : ∀ τ ∈ Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ, |(T'.nbg (k + 1) t₁).imu τ| ≤
      Kμ * Tlen := by
    rw [hIcc]; intro τ hτ
    refine ((hμ τ hτ).2).trans (mul_le_mul_of_nonneg_left (by linarith) hKμ)
  have hC0 := hCM0 (T'.pl.P (k + 1)).M
  have hC := hCM (T'.pl.P (k + 1)).M
  refine ⟨fun t ht ↦ ⟨hD t (by rw [hIcc, ← hIccT]; exact ht),
      h0 t (by rw [hIcc, ← hIccT]; exact ht),
    hd t (by rw [hIcc, ← hIccT]; exact ht)⟩, ?_⟩
  intro t ht
  have htB : t ∈ Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ := by
    rw [hIcc, ← hIccT]; exact ht
  have ht' : t ∈ Icc (T.pl.t k) t₁ := by rw [← hIccT]; exact ht
  rw [htIn]
  have hXt : ‖R.Xt t‖ ≤ KX := by
    have h1 := sfR_kin_s_tr_5_aux_Xt R KJ Tlen (T'.nbg (k + 1) t₁).tIn hKJ
        ⟨le_rfl, htB.1.trans htB.2⟩
      hJt hlen t htB
    refine h1.trans ?_
    rw [hKX, ← hKop]
    calc Real.exp (Kop * Tlen) * ‖R.Xt (T'.nbg (k + 1) t₁).tIn‖ ≤
          Real.exp (Kop * Tlen) * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_left hX0 (Real.exp_pos _).le
      _ = Real.sqrt 2 * Real.exp (Kop * Tlen) := mul_comm _ _
      _ ≤ max 1 (Real.sqrt 2 * Real.exp (Kop * Tlen)) := le_max_right _ _
  have hlv : Analysis.Poly.linVec (R.Xt t) = T'.pl.xiN (k + 1) t := (hR.xiN_eq t ht).symm
  have hlin : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (R.Xt t)‖ := by
    rw [hlv]; exact (hwin t ht').1
  obtain ⟨hPu, hPinv, -⟩ := hPhi t htB (T.pl.t k) h0B
  have h0T : T.pl.t k ∈ Icc (T'.pl.tIn (k + 1)) t₁ := by rw [hIccT]; exact ⟨le_rfl, htk1.le⟩
  have hPb : ‖R.Phi t (T.pl.t k)‖ ≤ pn.gammaStar := by
    rw [hR.Phi_eq (T.pl.t k) h0T t ht]; exact hdef _ ⟨le_rfl, htk1.le⟩ t ht'
  have hPb' : ‖R.Phi (T.pl.t k) t‖ ≤ pn.gammaStar := by
    rw [hR.Phi_eq t ht (T.pl.t k) h0T]; exact hdef t ht' _ ⟨le_rfl, htk1.le⟩
  obtain ⟨hRu, hRinv, hRb⟩ := hRhat t htB (T.pl.t k) h0B
  obtain ⟨-, -, hRb'⟩ := hRhat (T.pl.t k) h0B t htB
  have hT := sfR_kin_s_tr_5_aux_RtilK R t (T.pl.t k) (Kμ * Tlen) hKI0 (hI t htB) (hI _ h0B) _ _
      hRu hRinv hRb hRb'
  refine ⟨hXt, ⟨hPu, hPb, by rw [hPinv]; exact hPb'⟩, ⟨hT.1, hT.2.1, ?_, ?_⟩, ?_, hlin⟩
  · exact hT.2.2.1.trans (le_of_eq (by rw [hγR]))
  · exact hT.2.2.2.trans (le_of_eq (by rw [hγR]))
  · intro Xb hXb hXtb hsmall
    exact sfR_kin_s_for_2_aux_gradSq_ball hM1 hC0 hXb hC hr1 hsmall (R.Xt t) hXtb hlin

end Chain
end Tower
end EulerBlowup.Ring
