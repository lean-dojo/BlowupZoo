/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.NextStage.Bootstrap
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.NextStage.OlderLayerInputs
import EulerBlowup.TowerData.CentreWeight

public import EulerBlowup.StageStep.NextStage.Bootstrap
import EulerBlowup.StageStep.NextStage.StandingFacts
import CAS.CEGA
import BoussinesqBlowup.Evolution.StageLaws.StageLaw.Regularity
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
import Mathlib.Data.Rat.Cast.OfScientific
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Resetting the amplitude of a partial run

Before the manoeuvre a partial run can be restarted with any previous amplitude `a'`, with all other
data unchanged (`aPrev_reset`), and a window run gives the starting amplitude of the next stage
(`aStar_of_window`). The remaining lemmas check the arithmetic hypotheses of the chain step.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

/-- Restarting a partial run with another previous amplitude: before the manoeuvre, a regular
partial run of stage `k + 1` can be rebuilt with units `a' > 0` in place of `aPrev`, keeping the
base conditions, regularity and all other data, and then `ψ₀ = steerSched · a'^(-1/3)`. -/
private theorem aPrev_reset {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cn : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : TowerData g κc Pr) (b : RingBaseParams g) (k : ℕ) (hk : 1 ≤ k)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (t₁ a' : ℝ) (ha' : 0 < a')
    (hψ : 0 < T.pl.steerSched (k + 1) * a' ^ (-(1 / 3 : ℝ)) ∧
      T.pl.steerSched (k + 1) * a' ^ (-(1 / 3 : ℝ)) ≤ 1)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁) (hB : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁) (hms : t₁ ≤ T'.pl.manStart (k + 1)) :
    ∃ Tp : TowerData g κc Pr, T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop Tp k c
      pn.β pn.Λ a' t₁ ∧
      Tp.BaseOKRing Cn b ∧ Tp.RunRegular k t₁ ∧
      Tp.pl.P (k + 1) = ⟨(T'.pl.P (k + 1)).β, (T'.pl.P (k + 1)).Λ, (T'.pl.P (k + 1)).steer, a',
        (T'.pl.P (k + 1)).β_pos,
        (T'.pl.P (k + 1)).β_le, ha'⟩ ∧
      (∀ m, m ≠ k + 1 → Tp.pl.P m = T'.pl.P m) ∧ Tp.pl.Agrad = T'.pl.Agrad ∧
      Tp.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * a' ^ (-(1 / 3 : ℝ)) ∧
      Tp.pl.base = T'.pl.base ∧ Tp.pl.t = T'.pl.t ∧ Tp.pl.manStart = T'.pl.manStart ∧
      Tp.pl.ψ = T'.pl.ψ ∧ Tp.pl.Dsel = T'.pl.Dsel ∧
      Tp.pl.θL = T'.pl.θL ∧ Tp.pl.omL = T'.pl.omL ∧ Tp.pl.uL = T'.pl.uL ∧ Tp.pl.X = T'.pl.X ∧
      Tp.pl.Phi = T'.pl.Phi ∧
      Tp.pl.Rhat = T'.pl.Rhat ∧ Tp.GamBar = T'.GamBar ∧ Tp.vSt = T'.vSt ∧ Tp.omSt = T'.omSt ∧
      Tp.xc = T'.xc ∧ Tp.node = T'.node := by
  classical
  have cong_main : ∀ (Pr' : Profiles) (p p' : LayerParams), p'.N = p.N → Layer.seedMode Pr' p' =
      Layer.seedMode Pr' p →
      ∀ {κ' : ℝ} {M' : ℕ} {B' : Layer.NodeBackground g}
      (R' : Layer.NodeRecipeKin κ' M' B') (Np : ℝ),
      Layer.mainPiece Pr' p' R' Np = Layer.mainPiece Pr' p R' Np := by
    intro Pr' p p' hN hseed κ' M' B' R' Np
    unfold Layer.mainPiece; rw [hN, hseed]
  have cong_fam : ∀ (Pr' : Profiles) (p p' : LayerParams), p'.N = p.N → Layer.seedMode Pr' p' =
      Layer.seedMode Pr' p →
      ∀ {κ' : ℝ} {M' : ℕ} {B' : Layer.NodeBackground g}
      (R' : Layer.NodeRecipeKin κ' M' B') (Np : ℝ),
      Layer.pieceFam Pr' p' R' Np = Layer.pieceFam Pr' p R' Np := by
    intro Pr' p p' hN hseed κ' M' B' R' Np
    funext j
    induction j with
    | zero => rfl
    | succ j ih =>
      funext i
      simp only [Layer.pieceFam, ih, hN, cong_main Pr' p p' hN hseed R' Np]
  have cong_layers : ∀ (Pr' : Profiles) (p p' : LayerParams), p'.N = p.N → p'.M = p.M →
      Layer.seedMode Pr' p' = Layer.seedMode Pr' p →
      ∀ {κ' : ℝ} {M' : ℕ} {B' : Layer.NodeBackground g} (R' : Layer.NodeRecipeKin κ' M' B') (Np : ℝ)
      (χ : R2 → ℝ) (K' : (R2 → ℝ) → R2 → R2),
      Layer.gamLayer Pr' p' R' Np = Layer.gamLayer Pr' p R' Np ∧ Layer.omegaLayerR Pr' p' R' Np χ =
        Layer.omegaLayerR Pr' p R' Np χ ∧
        Layer.vLayer K' Pr' p' R' Np χ = Layer.vLayer K' Pr' p R' Np χ := by
    intro Pr' p p' hN hM hseed κ' M' B' R' Np χ K'
    have hpf := cong_fam Pr' p p' hN hseed R' Np
    have hpiece : ∀ j, Layer.piece Pr' p' R' Np j = Layer.piece Pr' p R' Np j := fun j ↦ by
      unfold Layer.piece; rw [hpf]
    have hG : Layer.gamLayer Pr' p' R' Np = Layer.gamLayer Pr' p R' Np := by
      funext t x; unfold Layer.gamLayer Layer.gamUpTo; simp only [hpiece, hN, hM]
    have hO : Layer.omegaLayerR Pr' p' R' Np χ = Layer.omegaLayerR Pr' p R' Np χ := by
      have hP : Layer.omegaPiecesR Pr' p' R' Np = Layer.omegaPiecesR Pr' p R' Np := by
        funext t x; unfold Layer.omegaPiecesR Layer.omUpTo; simp only [hpiece, hN, hM]
      funext t x; unfold Layer.omegaLayerR; rw [hP]
    exact ⟨hG, hO, by funext t; unfold Layer.vLayer; rw [hO]⟩
  have lp_eq : ∀ (p : LayerParams) (x : ℝ) (hx : 0 < x), x = p.aPrev →
      (⟨p.β, p.Λ, p.steer, x, p.β_pos, p.β_le, hx⟩ : LayerParams) = p := by
    intro p x hx h; subst h; rfl
  have lp_eq' : ∀ (p : LayerParams) (x y : ℝ) (hx : 0 < x) (hy : 0 < y), x = y →
      (⟨p.β, p.Λ, p.steer, x, p.β_pos, p.β_le, hx⟩ : LayerParams) =
        ⟨p.β, p.Λ, p.steer, y, p.β_pos, p.β_le, hy⟩ := by
    norm_num
  have hrun' := hrun
  obtain ⟨hA, hβ, hst, htk, htm, hhon, hΛ, _, hpin, hlt, hout, hwin, hψs, hends, hkc, _,
      hsteer, hreal, hNK, hUK⟩ := hrun'
  set anew : ℕ → ℝ := Function.update (fun m ↦ (T'.pl.P m).aPrev) (k + 1) a' with hanew_def
  have hanew : ∀ m, 0 < anew m := fun m ↦ by
    rcases eq_or_ne m (k + 1) with h | h
    · rw [hanew_def, h, Function.update_self]; exact ha'
    · rw [hanew_def, Function.update_of_ne h]; exact (T'.pl.P m).aPrev_pos
  have hanew_k : anew (k + 1) = a' := by rw [hanew_def, Function.update_self]
  have hanew_ne : ∀ {m : ℕ}, m ≠ k + 1 → anew m = (T'.pl.P m).aPrev := fun {m} h ↦ by
    rw [hanew_def, Function.update_of_ne h]
  let Pf : ℕ → LayerParams := fun m ↦
    ⟨(T'.pl.P m).β, (T'.pl.P m).Λ, (T'.pl.P m).steer, anew m, (T'.pl.P m).β_pos,
      (T'.pl.P m).β_le, hanew m⟩
  let Tpl : BoussinesqBlowup.Tower.TowerData κc Pr := ⟨T'.pl.base, Pf, T'.pl.t, T'.pl.manStart,
      T'.pl.ψ, T'.pl.Dsel,
      T'.pl.θL, T'.pl.omL, T'.pl.uL,
    T'.pl.X, T'.pl.Phi, T'.pl.Rhat⟩
  let Tf : TowerData g κc Pr := ⟨Tpl, T'.GamBar, T'.vSt, T'.omSt, T'.xc, T'.node⟩
  have rl_P : ∀ {m : ℕ}, m ≠ k + 1 → Tf.pl.P m = T'.pl.P m :=
    fun {m} h ↦ lp_eq (T'.pl.P m) (anew m) (hanew m) (hanew_ne h)
  have rl_P_same : Tf.pl.P (k + 1) =
      ⟨(T'.pl.P (k + 1)).β, (T'.pl.P (k + 1)).Λ, (T'.pl.P (k + 1)).steer, a',
        (T'.pl.P (k + 1)).β_pos,
      (T'.pl.P (k + 1)).β_le, ha'⟩ := lp_eq' (T'.pl.P (k + 1)) (anew (k + 1)) a' (hanew
        (k + 1)) ha' hanew_k
  have ha'pow : 0 < a' ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos ha' _
  have hθpos : 0 < T.pl.steerSched (k + 1) :=
    lt_of_mul_lt_mul_right (by rw [zero_mul]; exact hψ.1) ha'pow.le
  have hψT : 0 < T'.pl.psi0 (k + 1) := by
    change 0 < (T'.pl.P (k + 1)).steer * (T'.pl.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ))
    rw [hst]; exact mul_pos hθpos (Real.rpow_pos_of_pos (T'.pl.P (k + 1)).aPrev_pos _)
  have hψf_eq : Tf.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * a' ^ (-(1 / 3 : ℝ)) := by
    change (T'.pl.P (k + 1)).steer * anew (k + 1) ^ (-(1 / 3 : ℝ)) = _; rw [hanew_k, hst]
  have hψf : 0 < Tf.pl.psi0 (k + 1) := by rw [hψf_eq]; exact hψ.1
  have hψf1 : Tf.pl.psi0 (k + 1) ≤ 1 := by rw [hψf_eq]; exact hψ.2
  have hchild : ∀ t, Tf.pl.childC k t = Tf.pl.psi0 (k + 1) / T'.pl.psi0 (k + 1) *
      T'.pl.childC k t := fun t ↦ by
    change Tf.pl.psi0 (k + 1) * inner ℝ (T'.pl.xiN (k + 1) t)
        ((‖T'.pl.xiN k t‖)⁻¹ • T'.pl.xiN k t) /
        inner ℝ (perp (T'.pl.xiN (k + 1) t)) ((‖T'.pl.xiN k t‖)⁻¹ • T'.pl.xiN k t) =
      Tf.pl.psi0 (k + 1) / T'.pl.psi0 (k + 1) *
        (T'.pl.psi0 (k + 1) * inner ℝ (T'.pl.xiN (k + 1) t) ((‖T'.pl.xiN k t‖)⁻¹ • T'.pl.xiN k t) /
        inner ℝ (perp (T'.pl.xiN (k + 1) t)) ((‖T'.pl.xiN k t‖)⁻¹ • T'.pl.xiN k t))
    rw [mul_div_assoc, mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hψT.ne']
  have hX1 : Tower.TowerData.entryXOf (k + 1) ≤ 1 := by
    unfold Tower.TowerData.entryXOf; split_ifs <;> norm_num
  have hscale : ∀ r : ℝ, Tf.pl.psi0 (k + 1) / T'.pl.psi0 (k + 1) * (r * T'.pl.psi0 (k + 1)) =
      r * Tf.pl.psi0 (k + 1) := fun r ↦ by
    field_simp
  have hA' : T.AgreesUpTo Tf k :=
    ⟨⟨hA.pl.base, fun m hm ↦ ⟨by rw [rl_P (by omega)]; exact (hA.pl.params m hm).1,
      (hA.pl.params m hm).2⟩,
      hA.pl.times, hA.pl.control, hA.pl.control_deriv, hA.pl.fields, hA.pl.kin⟩,
      hA.gamBar, hA.steer, hA.site, hA.site_deriv, hA.nodes, hA.nodes_deriv, hA.node_succ⟩
  have hreal' : ∀ m, 1 ≤ m → m ≤ k + 1 →
      (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b).realised Tf m t₁ := by
    intro m hm1 hm
    obtain ⟨R', hK', hθ, hom, hu, hσ, hΩ, hsm⟩ := hreal m hm1 hm
    obtain ⟨hlg, hlo, hlv⟩ := cong_layers Pr (T'.pl.P m) (Tf.pl.P m) rfl rfl rfl (κ' := κc)
        (M' := (Tf.pl.P m).M) (B' := Tf.nbg m t₁)
      R' (Tf.pl.N (m - 1)) χ₀ Kop
    refine ⟨R', ⟨hK'.X_eq, hK'.Phi_eq, hK'.Rtil_eq, hK'.xiN_eq, hK'.exact⟩, fun t' ht' x ↦
        ?_, fun t' ht' x ↦ ?_, fun t' ht' x ↦ ?_,
      hσ, hΩ, fun t' ht' ↦ ?_⟩
    · rw [hlg]; exact hθ t' ht' x
    · rw [hlo]; exact hom t' ht' x
    · rw [hlv]; exact hu t' ht' x
    · rw [hlg, hlo, hlv]; exact hsm t' ht'
  have hAgradK : ∀ t, Tf.pl.Agrad k t = T'.pl.Agrad k t := fun t ↦ by rfl
  have hcwtR : ∀ m, ∀ t', t' ≤ t₁ → Tf.cwt m t' = T'.cwt m t' := by
    intro m t' ht'
    rcases eq_or_ne m (k + 1) with h1 | h1
    · subst h1
      have hslow_le : ∀ (ψ A : ℝ), 0 ≤ ψ →
          ψ * Real.sqrt (κc * A) * (t' - T'.pl.manStart (k + 1)) ≤ 8 / 5 := by
        intro ψ A hψ0
        have h2 : t' - T'.pl.manStart (k + 1) ≤ 0 := by linarith
        have h3 : ψ * Real.sqrt (κc * A) * (t' - T'.pl.manStart (k + 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hψ0 (Real.sqrt_nonneg _)) h2
        linarith
      refine TowerData.cwt_eq_of_slow_le Tf T' (k + 1) t' (by omega) ?_ ?_
      · change Tf.pl.psi0 (k + 1 - 1 + 1) *
            Real.sqrt (κc * Tf.pl.Agrad (k + 1 - 1) (Tf.pl.manStart (k + 1 - 1 + 1))) *
          (t' - Tf.pl.manStart (k + 1 - 1 + 1)) ≤ 8 / 5
        rw [Nat.add_sub_cancel, hAgradK]; exact hslow_le _ _ hψf.le
      · change T'.pl.psi0 (k + 1 - 1 + 1) *
            Real.sqrt (κc * T'.pl.Agrad (k + 1 - 1) (T'.pl.manStart (k + 1 - 1 + 1))) *
          (t' - T'.pl.manStart (k + 1 - 1 + 1)) ≤ 8 / 5
        rw [Nat.add_sub_cancel]; exact hslow_le _ _ hψT.le
    · refine TowerData.cwt_congr_of_slow Tf T' m t' fun h0 ↦ ?_
      have hm : m - 1 + 1 = m := by omega
      change Tf.pl.psi0 (m - 1 + 1) *
          Real.sqrt (κc * Tf.pl.Agrad (m - 1) (Tf.pl.manStart (m - 1 + 1))) *
          (t' - Tf.pl.manStart (m - 1 + 1)) =
        T'.pl.psi0 (m - 1 + 1) * Real.sqrt (κc * T'.pl.Agrad (m - 1) (T'.pl.manStart (m - 1 + 1))) *
          (t' - T'.pl.manStart (m - 1 + 1))
      have hψm : Tf.pl.psi0 (m - 1 + 1) = T'.pl.psi0 (m - 1 + 1) := by
        unfold Tower.TowerData.psi0; rw [hm, rl_P h1]
      have hAm : Tf.pl.Agrad (m - 1) (Tf.pl.manStart (m - 1 + 1)) =
          T'.pl.Agrad (m - 1) (T'.pl.manStart (m - 1 + 1)) := by
        rfl
      rw [hψm, hAm]
  have hsumR : ∀ t', t' ≤ t₁ →
      (∑ m ∈ Finset.range (k + 2), if Tf.pl.tIn m ≤ t' then Tf.cwt m t' • Tf.pl.uL m t' 0 else 0) =
      ∑ m ∈ Finset.range (k + 2), if T'.pl.tIn m ≤
        t' then T'.cwt m t' • T'.pl.uL m t' 0 else 0 := fun t' ht' ↦
    Finset.sum_congr rfl fun m _ ↦ by rw [hcwtR m t' ht']; rfl
  have hrunf : T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop Tf k c pn.β
      pn.Λ a' t₁ := by
    refine ⟨hA', hβ, hst, htk, htm, hhon, hΛ, hanew_k, ?_, fun hk1 t' ht' hlt' ↦ ?_, fun h ↦
        ?_, hwin, hψs, hends, hkc, fun h ↦ ?_,
      hsteer, hreal', ⟨fun t' ht' ↦ by rw [hsumR t' ht'.2]; exact hNK.centre t' ht', hNK.nodes,
        hNK.insert, hNK.centre_cont, hNK.nodes_cont, hNK.nodes_C1,
        by rw [hsumR t₁ le_rfl]; exact hNK.centre_at, hNK.nodes_at⟩,
      hUK⟩
    · rw [hchild, hpin, show -(Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)) =
          (-Tower.TowerData.entryXOf (k + 1)) * T'.pl.psi0 (k + 1)
        by ring, hscale]; ring
    · rw [hchild]
      have h1 := mul_lt_mul_of_pos_left (hlt hk1 t' ht' hlt') (div_pos hψf hψT)
      rwa [hscale] at h1
    · rw [hchild, hout h, hscale]
    · have heq : t₁ = Tf.pl.manStart (k + 1) := le_antisymm hms h
      obtain ⟨pe, C, SD, hE, hC0, hpe0⟩ :=
        BoussinesqBlowup.Evolution.Tower.local_step_repack_aux_fakeExc (Tf.pl.psi0 (k + 1))
            (Tower.TowerData.entryXOf (k + 1)) c.D
        hψf hψf1 hX1
      have hsub : (Icc (Tf.pl.manStart (k + 1)) t₁).Subsingleton :=
        Set.subsingleton_Icc_of_ge (le_of_eq heq)
      have hslow0 : Tf.pl.slow k (Tf.pl.manStart (k + 1)) = 0 := by
        unfold Tower.TowerData.slow; rw [sub_self, mul_zero]
      have houtf : Tf.pl.childC k (Tf.pl.manStart (k + 1)) =
          Tower.TowerData.entryXOf (k + 1) * Tf.pl.psi0 (k + 1) := by
        rw [hchild, hout h, hscale]
      refine ⟨Tf.pl.ψ, pe, C, SD, rfl, fun t' _ ↦ ?_, hE, fun t' ht' ↦ ?_⟩
      · exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivWithinAt.of_subsingleton hsub)
      · have ht'eq : t' = Tf.pl.manStart (k + 1) := le_antisymm (ht'.2.trans (le_of_eq heq)) ht'.1
        rw [ht'eq, hslow0, hC0, houtf, hpe0, add_zero]; exact ⟨rfl, rfl⟩
  have hBf : Tf.BaseOKRing Cn b := by
    refine ⟨hB.t_zero, hB.rest, hB.free_window, hB.kapC_eq, hB.normalisation, hB.N0_ge, hB.N0r0,
        hB.GamBar_eq, hB.xc_zero, hB.node_zero,
      hB.gam0_init, hB.om0_init, hB.v0_init, hB.layer0, hB.beta1, hB.steer1, ?_, hB.manStart1,
        hB.free_growth⟩
    change anew 1 = κc * T'.pl.base.A0
    rw [hanew_ne (by omega)]; exact hB.units1
  have hregf : Tf.RunRegular k t₁ :=
    ⟨hreg.uL, hreg.omL, hreg.thL, hreg.vSt, hreg.omSt, hreg.gamBar, hreg.site, hreg.siteOK,
      hreg.nodes, hreg.nodesOK, hreg.xi,
      hreg.tIn_nonneg, hreg.tIn_mono, hreg.t_next, hreg.adm, hreg.admSt, hreg.X2⟩
  have hAgrad : Tf.pl.Agrad = T'.pl.Agrad := by rfl
  exact ⟨Tf, hrunf, hBf, hregf, rl_P_same, fun m hm ↦ rl_P hm, hAgrad, hψf_eq, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

/-- The window run gives the starting amplitude of the next stage: the manoeuvre amplitude `𝔞_man`
of the window run `W` lies in `[κ_c e^(-10⁻⁶) A_flat, κ_c e^(0.123) A_flat]`, and restarting with it
gives a regular partial run `W'` up to the window end `tW` with the same steering and stage records,
carried bounds and `|κ_C| ≤ 2κ_c` along it. -/
theorem aStar_of_window {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts)
    (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (pn : LayerParams)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
    (W : TowerData g κc Pr) (tW : ℝ)
    (hW : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K W k c pn.β pn.Λ pn.aPrev tW)
    (hBW : W.BaseOKRing Cn b) (hregW : W.RunRegular k tW) (hmsW : W.pl.manStart (k + 1) = tW)
    (htW : tW ≤ T.pl.t k + 1.09 / T.pl.sigmaFlat (k - 1))
    (hψ : 0 < T.pl.steerSched (k + 1) * W.pl.frakAman k ^ (-(1 / 3 : ℝ)) ∧
      T.pl.steerSched (k + 1) * W.pl.frakAman k ^ (-(1 / 3 : ℝ)) ≤ 1)
    (hCH : ∀ (T' : TowerData g κc Pr) (t₁ : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ (W.pl.frakAman k)
        t₁ → T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      ∀ ts ∈ Icc (T.pl.t k) t₁, (T'.pl.manStart (k + 1) ≤ ts → W.pl.frakAman k = T'.pl.frakAman k) →
      (T'.pl.manStart (k + 1) ≤ ts →
        (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8) →
      (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20) →
      (∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T T' k s ∧ GwClause T T' k pn.Λ s) →
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k ts ∧
      StageCarried Cn T T' k ts ∧
        (T.pl.t k < ts → ∀ t ∈ Icc (T.pl.t k) ts, |(T'.nbg (k + 1) ts).kappaC t| ≤ 2 * κc) ∧
        GwClause T T' k pn.Λ ts ∧
        ∃ ε > 0, ∀ s ∈ Ico ts (ts + ε), s ≤ t₁ → StageCarried Cn T T' k s ∧
        GwClause T T' k pn.Λ s) :
    W.pl.frakAman k ∈ Icc (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k))
      (κc * (Real.exp 0.123 * T.pl.Aflat k)) ∧
    ∃ W' : TowerData g κc Pr, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K W' k c pn.β
      pn.Λ (W.pl.frakAman k) tW ∧
      W'.BaseOKRing Cn b ∧ W'.RunRegular k tW ∧ W'.pl.manStart (k + 1) = tW ∧
      W'.pl.frakAman k = W.pl.frakAman k ∧
      (W'.pl.P (k + 1)).β = pn.β ∧ (W'.pl.P (k + 1)).Λ = pn.Λ ∧ (W'.pl.P (k + 1)).steer = pn.steer ∧
      (W'.pl.P (k + 1)).aPrev = W.pl.frakAman k ∧
      (∀ s ∈ Icc (T.pl.t k) tW, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T W' k
        s ∧ StageCarried Cn T W' k s ∧
        (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(W'.nbg (k + 1) s).kappaC t| ≤ 2 * κc)) ∧
      W'.pl.ψ = W.pl.ψ ∧ W'.pl.t = W.pl.t ∧ W'.pl.manStart = W.pl.manStart ∧
      W'.pl.Agrad = W.pl.Agrad ∧ W'.xc = W.xc ∧ W'.node = W.node ∧
      (∀ m, m ≠ k + 1 → W'.pl.P m = W.pl.P m) := by
  classical
  set aS : ℝ := W.pl.frakAman k with haS
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have htkW : T.pl.t k ≤ tW := hW.2.2.2.1
  have haS0 : 0 < aS := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hneg
    · have : T.pl.steerSched (k + 1) * aS ^ (-(1 / 3 : ℝ)) =
          0 := by rw [h0, Real.zero_rpow (by norm_num)]; ring
      linarith [hψ.1]
    · have : 0 ≤ aS := by
        rw [haS]; unfold Tower.TowerData.frakAman Tower.TowerData.Agrad; positivity
      linarith
  obtain ⟨W', hW', hB', hreg', hP', hPm, hAgrad, hψ0', -, hteq, hmseq, hψeq, -, -, -, -, -, -,
      -, -, -, -, hxc, hnode⟩ :=
    aPrev_reset Cn K hK χ₀ hχ η T W b k hk pn c tW aS haS0 hψ hW hBW hregW (le_of_eq hmsW.symm)
  have hms' : W'.pl.manStart (k + 1) = tW := by rw [hmseq]; exact hmsW
  have hfrak : W'.pl.frakAman k = aS := by
    rw [haS]; unfold Tower.TowerData.frakAman; rw [hAgrad, hmseq]
  have hAf : 0 < T.pl.Aflat k := hD.state.1.Aflat_pos k le_rfl
  have hθ : 0 < T.pl.steerSched (k + 1) :=
    lt_of_mul_lt_mul_right (by rw [zero_mul]; exact hψ.1) (Real.rpow_pos_of_pos haS0 _).le
  have hlen : tW ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
      3.75 / (T.pl.steerSched (k + 1) *
        (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) := by
    have :
        0 ≤
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)) := by positivity
    linarith
  have hψ'pos : 0 < W'.pl.psi0 (k + 1) := by rw [hψ0']; exact hψ.1
  have hch : ∀ ts ∈ Icc (T.pl.t k) tW, (∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T W' k s ∧
      GwClause T W' k pn.Λ s) →
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T W' k ts ∧
      StageCarried Cn T W' k ts ∧
        (T.pl.t k < ts → ∀ t ∈ Icc (T.pl.t k) ts, |(W'.nbg (k + 1) ts).kappaC t| ≤ 2 * κc) ∧
        GwClause T W' k pn.Λ ts ∧
        ∃ ε > 0, ∀ s ∈ Ico ts (ts + ε), s ≤ tW → StageCarried Cn T W' k s ∧
        GwClause T W' k pn.Λ s := by
    intro ts hts hcar
    refine hCH W' tW hW' hB' hreg' hlen ts hts (fun _ ↦ hfrak.symm) (fun _ ↦ ?_)
        (fun sv hsv ↦ ?_) hcar
    · have h1 : ts - W'.pl.manStart (k + 1) ≤ 0 := by rw [hms']; linarith [hts.2]
      have h2 : 0 ≤ W'.pl.psi0 (k + 1) * W'.pl.sigmaFlat k :=
        mul_nonneg hψ'pos.le (Real.sqrt_nonneg _)
      nlinarith
    · have h1 : W'.pl.slow k ts ≤ 0 := by
        unfold Tower.TowerData.slow
        have : ts - W'.pl.manStart (k + 1) ≤ 0 := by rw [hms']; linarith [hts.2]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hψ'pos.le (Real.sqrt_nonneg _)) this
      have hDpos : 0 < c.D := c.pos
      linarith [hsv.1]
  have hcarAll : ∀ s ∈ Icc (T.pl.t k) tW, StageCarried Cn T W' k s ∧ GwClause T W' k pn.Λ s :=
    Tower.theoremH_bootstrap_aux_induction (T.pl.t k) tW (fun s ↦ StageCarried Cn T W' k s ∧
      GwClause T W' k pn.Λ s)
      (fun t ht hIco ↦ ⟨(hch t ht hIco).2.1, (hch t ht hIco).2.2.2.1⟩)
      (fun t ht hIcc ↦ by
        obtain ⟨-, -, -, -, ε, hε, hop⟩ := hch t ⟨ht.1, ht.2.le⟩ (fun s hs ↦ hIcc s ⟨hs.1, hs.2.le⟩)
        exact ⟨ε, hε, hop⟩)
  have hrecAll : ∀ s ∈ Icc (T.pl.t k) tW,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T W' k s ∧
      StageCarried Cn T W' k s ∧
      (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(W'.nbg (k + 1) s).kappaC t| ≤ 2 * κc) :=
    fun s hs ↦ let h := hch s hs (fun u hu ↦ hcarAll u ⟨hu.1, hu.2.le.trans hs.2⟩);
      ⟨h.1, h.2.1, h.2.2.1⟩
  have hwin := (hrecAll tW ⟨htkW, le_rfl⟩).2.1.1.1.2.2.2.2.1 tW ⟨htkW, le_rfl⟩
  have hAflat : W'.pl.Aflat k = T.pl.Aflat k :=
    ((TowerEstimates.TowerData.agrees_scalars T.pl W'.pl k hW'.1.pl hD.state.1.t_mono).1 k
      le_rfl).2.2.2.2.1
  rw [hAflat] at hwin
  have haSeq : aS = κc * W'.pl.Agrad k tW := by
    rw [← hfrak]; unfold Tower.TowerData.frakAman; rw [hms']
  have hmem : aS ∈ Icc (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k))
      (κc * (Real.exp 0.123 * T.pl.Aflat k)) := by
    rw [haSeq]
    obtain ⟨hlo, hhi⟩ := hwin
    rw [le_div_iff₀ hAf] at hlo
    rw [div_le_iff₀ hAf] at hhi
    exact ⟨mul_le_mul_of_nonneg_left hlo hκ.le, mul_le_mul_of_nonneg_left hhi hκ.le⟩
  refine ⟨hmem, W', hW', hB', hreg', hms', hfrak, ?_, ?_, ?_, ?_, hrecAll, hψeq, hteq, hmseq,
      hAgrad, hxc, hnode, hPm⟩
  · rw [hP']; exact hW.2.1
  · rw [hP']; exact hW.2.2.2.2.2.2.1
  · rw [hP']; change (W.pl.P (k + 1)).steer = pn.steer; rw [hpns]; exact hW.2.2.1
  · rw [hP']

/-- Arithmetic of the era of the tower used by the chain step: the stage lengths `ς_j` with
`1 ≤ j ≤ k` sum to at most `0.0037`, the free window fits below `log N₁`, and the first manoeuvre
lasts at most `1.76`. -/
theorem hCH_of_chain_at_aux_era {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts)
    (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) :
    (∑ j ∈ Finset.Ico 1 (k + 1), T'.pl.varsigma j ≤ 0.0037) ∧
    (T'.pl.base.firstFreeLength / Real.sqrt (κc * T'.pl.base.A0) ≤ Real.log (T'.pl.N 1)) ∧
    (T'.pl.t 1 - T'.pl.manStart 1 ≤ 1.76) := by
  have hk : 1 ≤ k := hD.hk
  have hSR := hD.state.1
  have hA : T.AgreesUpTo T' k := hrun.1
  obtain ⟨hsc, -, hvs, hbase⟩ :=
    TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  have hnorm : κc * T.pl.base.A0 = 1e5 := hD.base.normalisation
  refine ⟨?_, ?_, ?_⟩
  · have hsz := schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state
    have hΛ := hsz.2.2.2.2.2.2.2.2.1 1 le_rfl hk
    have hA0 : T.pl.frakA 0 = 1e5 := by
      unfold Tower.TowerData.frakA;
          rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0]; exact hnorm
    have hsq : (316.22 : ℝ) ≤ Real.sqrt (T.pl.frakA 0) := by
      rw [hA0, show (316.22 : ℝ) = Real.sqrt (316.22 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsum : ∑ k' ∈ Finset.Ico 1 (k + 1), T.pl.incrLambda 1 k' =
        2.621 * Real.sqrt (T.pl.frakA 0) * ∑ j ∈ Finset.Ico 1 (k + 1), T.pl.varsigma j := by
      simp only [Tower.TowerData.incrLambda, Finset.mul_sum]
    have hςpos : 0 ≤ ∑ j ∈ Finset.Ico 1 (k + 1), T.pl.varsigma j := Finset.sum_nonneg fun j hj ↦ by
      have hj' := Finset.mem_Ico.1 hj
      exact (hsz.2.2.2.2.2.2.2.2.2.2 j hj'.1 (by omega)).1.le
    rw [hsum] at hΛ
    have h1 := mul_le_mul_of_nonneg_right hsq hςpos
    have hvs' : ∑ j ∈ Finset.Ico 1 (k + 1), T'.pl.varsigma j = ∑ j ∈ Finset.Ico 1 (k + 1),
        T.pl.varsigma j :=
      Finset.sum_congr rfl fun j hj ↦ hvs j (by have := (Finset.mem_Ico.1 hj).2; omega)
    rw [hvs']
    nlinarith [h1, hΛ, hςpos]
  · rw [hbase, (hsc 1 hk).2.2.2.1]; exact hD.free
  · have hdur := hSR.dur1
    have hψ1 : T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      change (T.pl.P 1).steer * (T.pl.P 1).aPrev ^ (-(1 / 3 : ℝ)) = _
      rw [hD.base.steer1, hD.base.units1, hnorm]
    have hcube : (1e5 : ℝ) ^ (1 / 3 : ℝ) ≤ 46.42 := by cega
    have hψlow : (0.00685 : ℝ) ≤ T.pl.psi0 1 := by
      rw [hψ1, Real.rpow_neg (by norm_num)]
      have ha : (0.318 : ℝ) ≤ 0.45 / Real.sqrt 2 := by cega
      have hb : (1 / 46.42 : ℝ) ≤ ((1e5 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
        rw [one_div]; exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hcube
      calc (0.00685 : ℝ) ≤ 0.318 * (1 / 46.42) := by norm_num
        _ ≤ 0.45 / Real.sqrt 2 * ((1e5 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := mul_le_mul ha hb (by norm_num) (by
            positivity)
    have h316 : (316.22 : ℝ) ≤ Real.sqrt (κc * T.pl.base.A0) := by
      rw [hnorm, show (316.22 : ℝ) = Real.sqrt (316.22 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hden : (0.00685 * 316.22 : ℝ) ≤ T.pl.psi0 1 * Real.sqrt (κc * T.pl.base.A0) :=
      mul_le_mul hψlow h316 (by norm_num) (by linarith)
    have hq : 3.8 / (T.pl.psi0 1 * Real.sqrt (κc * T.pl.base.A0)) ≤ 3.8 / (0.00685 * 316.22) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    rw [(hsc 1 hk).1, (hsc 1 hk).2.1]
    calc T.pl.t 1 - T.pl.manStart 1 ≤ _ := hdur
      _ ≤ 3.8 / (0.00685 * 316.22) := hq
      _ ≤ 1.76 := by norm_num

/-- Numerical value `0.0068 ≤ 0.45/√2 · (10⁵)^(-1/3)` of the first steering angle. -/
private theorem hCH_of_chain_at_aux_psi0one :
    (0.0068 : ℝ) ≤ 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hcube : (1e5 : ℝ) ^ (1 / 3 : ℝ) ≤ 46.42 := by cega
  rw [Real.rpow_neg (by norm_num)]
  have ha : (0.318 : ℝ) ≤ 0.45 / Real.sqrt 2 := by cega
  have hb : (1 / 46.42 : ℝ) ≤ ((1e5 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
    rw [one_div]; exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hcube
  calc (0.0068 : ℝ) ≤ 0.318 * (1 / 46.42) := by norm_num
    _ ≤ 0.45 / Real.sqrt 2 * ((1e5 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := mul_le_mul ha hb (by norm_num) (by
        positivity)

/-- Budget of the linear `H2` errors in the chain step: for every inserted layer the accumulated
stretching, jet and node errors since its insertion, times the growth factor of the linear equation,
stay below `2·10⁻³` at every time `ts` of the stage. -/
theorem hCH_of_chain_at_aux_linH2R {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ) (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (habsLinR : ∀ (T' : TowerData g κc Pr) (m : ℕ) (e d : ℝ), 2 ≤ m → NStar (T'.pl.P (m - 1)).β ≤
      T'.pl.N (m - 1) →
      NStar (T'.pl.P m).β ≤ T'.pl.N m → T'.pl.N (m - 1) ^ 2 ≤ T'.pl.N m →
      1 ≤ T'.pl.sigmaFlat (m - 2) → 0 < T'.pl.psi0 (m - 1) →
      T'.pl.rho (m - 1) ≤ 364.8 * T'.pl.N (m - 1) ^ (T'.pl.P (m - 1)).β / T'.pl.psi0 (m - 1) →
      10 / T'.pl.psi0 (m - 1) ≤ T'.gaugeL Cn (m - 1) →
      T'.pl.sigmaFlat (m - 1) ≤ T'.pl.sigmaFlat (m - 2) * Real.sqrt (T'.pl.rho (m - 1)) →
      0 ≤ e → e * T'.pl.sigmaFlat (m - 2) ≤ 2.4 →
      0 ≤ d → d ≤ (2.4 / T'.pl.sigmaFlat (m - 2)) * (60 / g.r₀) *
        (T'.pl.sigmaFlat (m - 1) + T'.gaugeL Cn (m - 1)) *
        T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) * T'.gaugeL Cn (m - 1) ^ 2 →
      g.r₀⁻¹ ≤ Real.log (T'.pl.N (m - 1)) →
      (e * (T'.epsJRing Cε (m - 1) * T'.pl.sigmaFlat (m - 1) +
          (max (T'.gaugeL Cn (m - 1)) 0 *
            (T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) * max (T'.gaugeL Cn (m - 1)) 0) +
            T'.gaugeL Cn m * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m))) + d) *
        (2 +
          3 * (e * (1 + 6.7 * T'.pl.sigmaFlat (m - 1) + T'.gaugeL Cn m ^ 2 * T'.pl.N m ^
            (-2 + 2 * (T'.pl.P m).β)) + 1e-7)) ≤ 2e-3) (habsLin1R :
          ∀ (T' : TowerData g κc Pr) (e d : ℝ), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
      T'.pl.sigmaFlat 0 ≤ Real.log (T'.pl.N 1) →
      0 ≤ e → e ≤ 2 * Real.log (T'.pl.N 1) →
      0 ≤ d → d ≤ 50 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2 *
        Real.log (T'.pl.N 1) ^ 2 →
      (e * (T'.epsJRing Cε 0 * T'.pl.sigmaFlat 0 +
          T'.gaugeL Cn 1 * (T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * T'.gaugeL Cn 1)) + d) *
        (2 +
          3 * (e * (1 + 6.7 * T'.pl.sigmaFlat 0 + T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^
            (-2 + 2 * (T'.pl.P 1).β)) + 1e-7)) ≤ 2e-3)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hlenS : t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))))
    (hlamR : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hlogN4' : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j))
    (hera : t₁ - T.pl.t k ≤ T.pl.varsigma k)
    (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) :
    ((1 ≤ k →
      ((ts - T'.pl.tIn 1) * (T'.epsJRing Cε 0 * T'.pl.sigmaFlat 0 +
      T'.gaugeL Cn 1 * (T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * T'.gaugeL Cn 1)) + DmuR Cn T' 1 ts) *
      (2 + 3 * ((ts - T'.pl.tIn 1) * (1 + 6.7 * T'.pl.sigmaFlat 0 + T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^
        (-2 + 2 * (T'.pl.P 1).β)) + 1e-7)) ≤ 2e-3) ∧
      ∀ m, 2 ≤ m → m ≤ k →
      ((ts - T'.pl.tIn m) * (T'.epsJRing Cε (m - 1) * T'.pl.sigmaFlat (m - 1) +
      (max (T'.gaugeL Cn (m - 1)) 0 *
        (T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) * max (T'.gaugeL Cn (m - 1)) 0) +
      T'.gaugeL Cn m * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m))) +
        DmuR Cn T' m ts) *
      (2 + 3 * ((ts - T'.pl.tIn m) * (1 + 6.7 * T'.pl.sigmaFlat (m - 1) +
      T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β)) + 1e-7)) ≤ 2e-3) := by
  have hposN : ∀ j, 1 ≤ j → 0 < T'.pl.N j := fun j _ ↦
    TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl j
  have hlog2 : ∀ n, 1 ≤ n → n ≤ k → 2 * Real.log (T'.pl.N n) ≤ Real.log (T'.pl.N (n + 1)) :=
    hD.state.1.two_mul_log_N_le_succ hrun.1.pl hlamR.2.1
  have hNsq : ∀ n, 1 ≤ n → n ≤ k → T'.pl.N n ^ 2 ≤ T'.pl.N (n + 1) :=
    hD.state.1.N_sq_le_succ hrun.1.pl hlamR.2.1
  have hNmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ k + 1 → T'.pl.N i ≤ T'.pl.N j := by
    have hstep : ∀ n, 1 ≤ n → n ≤ k → T'.pl.N n ≤ T'.pl.N (n + 1) := by
      intro n hn1 hnk
      have h4 : 4 ≤ Real.log (T'.pl.N n) := hlogN4' n hn1 (by omega)
      exact (Real.log_le_log_iff (hposN n hn1) (hposN (n + 1) (by omega))).1
          (by linarith [hlog2 n hn1 hnk])
    intro i j hi hij hjk
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · exact (ih (by omega) (by omega)).trans (hstep j (by omega) (by omega))
      · rw [le_antisymm hij hge]
  have heraAll : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T.pl.t k) t₁, s - T'.pl.tIn m ≤
      2 * Real.log (T'.pl.N m) := by
    have hE := hCH_of_chain_at_aux_era K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
        aPrevNext hD c T' t₁ hrun
    have hςk : t₁ - T.pl.t k ≤ Real.exp 0.0022 * T.pl.varsigma k := by
      have h0 : 0 ≤ T.pl.varsigma k := by linarith [hrun.2.2.2.1, hera]
      exact hera.trans (le_mul_of_one_le_left h0 (Real.one_le_exp (by norm_num)))
    exact era_le_two_log_ring (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
        (hB' := hB') (hlen := hςk)
      (hς := hE.1) (hfree := hE.2.1) (hdur1 := hE.2.2) (hNmono := hNmono) (hlogN4 := hlogN4')
  have htIn_le : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k := fun m _ hmk ↦
    hD.state.1.tIn_le_t hrun.1.pl m hmk
  have hNst : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j :=
    hD.nStar_le_N_succ hrun.1.pl hrun.2.1 hlamR.1
  have hk : 1 ≤ k := hD.hk
  obtain ⟨hκ, -, _, -, -, -, _, -, -, _, -, -, _, _, -, -⟩ :=
    chainR_drive_window_aux_consts (hD := hD) (c := c) (T' := T') (t₁ := t₁) (ts := t₁)
      (hrun := hrun) (hts := ⟨hrun.2.2.2.1, le_rfl⟩)
  have hσ1 : ∀ m, m ≤ k → 1 ≤ T.pl.sigmaFlat m := hD.state.1.one_le_sigmaFlat
  have hr0inv : g.r₀⁻¹ ≤ Real.log (T'.pl.N 1) :=
    le_trans (inv_le_one_of_one_le₀ (by linarith [g.four_le_r₀]))
      (by linarith [hlogN4' 1 le_rfl (by omega)])
  have hlinH2R : (1 ≤ k →
      ((ts - T'.pl.tIn 1) * (T'.epsJRing Cε 0 * T'.pl.sigmaFlat 0 +
          T'.gaugeL Cn 1 * (T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * T'.gaugeL Cn 1)) +
            DmuR Cn T' 1 ts) *
        (2 + 3 * ((ts - T'.pl.tIn 1) *
          (1 + 6.7 * T'.pl.sigmaFlat 0 + T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^
            (-2 + 2 * (T'.pl.P 1).β)) + 1e-7)) ≤ 2e-3) ∧
      ∀ m, 2 ≤ m → m ≤ k →
      ((ts - T'.pl.tIn m) * (T'.epsJRing Cε (m - 1) * T'.pl.sigmaFlat (m - 1) +
          (max (T'.gaugeL Cn (m - 1)) 0 *
            (T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) * max (T'.gaugeL Cn (m - 1)) 0) +
            T'.gaugeL Cn m * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m))) +
              DmuR Cn T' m ts) *
        (2 + 3 * ((ts - T'.pl.tIn m) * (1 + 6.7 * T'.pl.sigmaFlat (m - 1) +
          T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β)) + 1e-7)) ≤ 2e-3 := by
    refine ⟨fun _ ↦ ?_, fun m hm2 hmk ↦ ?_⟩
    · obtain ⟨hsc, -, -, -⟩ :=
        TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hD.state.1.t_mono
      have he0 : 0 ≤ ts - T'.pl.tIn 1 := by linarith [htIn_le 1 le_rfl (by omega), hts.1]
      have hE : ts - T'.pl.tIn 1 ≤ 2 * Real.log (T'.pl.N 1) := heraAll 1 le_rfl (by omega) ts hts
      have hσ0 : T'.pl.sigmaFlat 0 ≤ Real.log (T'.pl.N 1) := by
        rw [(hsc 0 (Nat.zero_le _)).2.2.2.2.2.2.2.1, (hsc 1 hk).2.2.2.1]
        unfold Tower.TowerData.sigmaFlat; rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0]
        exact hD.basesmall.2.2.1
      have hd0 : 0 ≤ DmuR Cn T' 1 ts := by
        unfold DmuR; rw [ite_eq_left (le_refl 1)]
        have := Real.rpow_nonneg (hposN 1 le_rfl).le (-2 + 2 * T'.betaL 1)
        positivity
      have hdle : DmuR Cn T' 1 ts ≤ 50 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2 *
          Real.log (T'.pl.N 1) ^ 2 := by
        rfl
      exact habsLin1R T' (ts - T'.pl.tIn 1) (DmuR Cn T' 1 ts) (hNst 1 le_rfl (by omega)) hσ0
          he0 hE hd0 hdle
    · have hm1 : 1 ≤ m := by omega
      obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl
          hD.state.1.t_mono
      have e1 := hsc (m - 1) (by omega)
      have e2 := hsc (m - 2) (by omega)
      obtain ⟨hψpos, hγ, hNe⟩ :=
        rInputsRing_at_ofPDE_aux_gauge T Cn Cn (fun _ ↦ le_rfl) (m - 1) (by omega) (T.pl.t k)
        (hD.state.2.recipes (m - 1) (by omega) (by omega)).1
      have hψpos' : 0 < T'.pl.psi0 (m - 1) := by rw [e1.2.2.2.2.2.2.2.2]; exact hψpos
      have hNm : T.pl.N (m - 1) = (T.pl.P (m - 1)).N := by
        unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
      have hγ' : 10 / T'.pl.psi0 (m - 1) ≤ T'.gaugeL Cn (m - 1) := by
        unfold TowerData.gaugeL Layer.LayerParams.gauge
        rw [e1.2.2.2.2.2.2.2.2, e1.2.2.1, ← hNm]; exact hγ
      have hρ : T'.pl.rho (m - 1) ≤ 364.8 * T'.pl.N (m - 1) ^ (T'.pl.P (m - 1)).β /
          T'.pl.psi0 (m - 1) := by
        obtain ⟨-, -, -, -, -, -, -, hwin⟩ := hD.state.2.birth32 (m - 1) (by omega) (by omega)
        have hg0 : 0 ≤ T.pl.growth (m - 1) (T.pl.t (m - 1)) := (Real.exp_pos _).le.trans hwin.1
        have hNp : 0 < (T.pl.P (m - 1)).N := by unfold Layer.LayerParams.N; positivity
        have hpk : 0 ≤ (T.pl.P (m - 1)).thetaPark := by
          unfold Layer.LayerParams.thetaPark; exact Real.rpow_nonneg hNp.le _
        have hup : T.pl.growth (m - 1) (T.pl.t (m - 1)) * (T.pl.P (m - 1)).thetaSeed ≤
            64 * (T.pl.P (m - 1)).thetaPark := by
          linarith
        have h :=
          (rInputsRing_of_run_aux_rho (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state
              (m - 1) (by omega)
          (by omega) hNe hg0 hup).1
        rw [e1.2.2.2.2.2.2.1, e1.2.2.2.1, e1.2.2.1, e1.2.2.2.2.2.2.2.2]; exact h
      have hσrat : T'.pl.sigmaFlat (m - 1) ≤
          T'.pl.sigmaFlat (m - 2) * Real.sqrt (T'.pl.rho (m - 1)) := by
        rw [e1.2.2.2.2.2.2.2.1, e2.2.2.2.2.2.2.2.1, e1.2.2.2.2.2.2.1]
        have hA2 := hD.state.1.Aflat_pos (m - 2) (by omega)
        have hm12 : m - 1 - 1 = m - 2 := by omega
        apply le_of_eq
        unfold Tower.TowerData.sigmaFlat Tower.TowerData.rho
        rw [hm12, ← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp
      have he0 : 0 ≤ ts - T'.pl.tIn m := by linarith [htIn_le m hm1 (by omega), hts.1]
      have hlife := (sigma_life_le (hD := hD) (c := c) (T' := T') (t₁ := t₁)
          (hrun := hrun) (hlenS := hlenS)) m hm2
        (by omega) ts hts
      have hσpos2 : 0 < T.pl.sigmaFlat (m - 2) := by linarith [hσ1 (m - 2) (by omega)]
      have heσ : (ts - T'.pl.tIn m) * T'.pl.sigmaFlat (m - 2) ≤ 2.4 := by
        rw [e2.2.2.2.2.2.2.2.1]; rwa [le_div_iff₀ hσpos2] at hlife
      have hσ2one : 1 ≤ T'.pl.sigmaFlat (m - 2) := by
        rw [e2.2.2.2.2.2.2.2.1]; exact hσ1 (m - 2) (by omega)
      have hσ1' : 0 ≤ T'.pl.sigmaFlat (m - 1) := by
        rw [e1.2.2.2.2.2.2.2.1]; linarith [hσ1 (m - 1) (by omega)]
      have hG0 : 0 ≤ T'.gaugeL Cn (m - 1) := le_trans (by positivity) hγ'
      have hNpow : 0 ≤ T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) :=
        Real.rpow_nonneg (hposN (m - 1) (by omega)).le _
      have hr₀ := g.r₀_pos
      have hd0 : 0 ≤ DmuR Cn T' m ts := by
        unfold DmuR; rw [ite_eq_right (by omega)]
        have : 0 < T'.pl.sigmaFlat (m - 2) := by linarith
        positivity
      have hdle : DmuR Cn T' m ts ≤ (2.4 / T'.pl.sigmaFlat (m - 2)) * (60 / g.r₀) *
          (T'.pl.sigmaFlat (m - 1) + T'.gaugeL Cn (m - 1)) *
          T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) * T'.gaugeL Cn (m - 1) ^ 2 := by
        unfold DmuR; rw [ite_eq_right (by omega)]
      have hr0' : g.r₀⁻¹ ≤ Real.log (T'.pl.N (m - 1)) :=
        hr0inv.trans ((Real.log_le_log_iff (hposN 1 le_rfl) (hposN (m - 1) (by omega))).2
          (hNmono 1 (m - 1) le_rfl (by omega) (by omega)))
      exact habsLinR T' m (ts - T'.pl.tIn m) (DmuR Cn T' m ts) hm2
          (hNst (m - 1) (by omega) (by omega)) (hNst m hm1 (by omega))
        (by have h := hNsq (m - 1) (by omega) (by omega); rwa [show m - 1 + 1 = m by omega] at h)
          hσ2one hψpos' hρ hγ' hσrat he0 heσ hd0 hdle hr0'
  exact hlinH2R

/-- Budget of the offsets in the `H2` bound: `P_m² N_m^(-2+2β) (ts - t_in(m)) ≤ 10⁻⁵` for every
layer `m ≤ k` at every time `ts` of the stage. -/
theorem hCH_of_chain_at_aux_offH2 {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ) (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (habsH2R : ∀ (T' : TowerData g κc Pr) (m : ℕ) (e : ℝ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
      0 ≤ e → e ≤ 2 * Real.log (T'.pl.N m) + 2.4 →
      T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * e ≤ 1e-5)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hlamR : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hlogN4' : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j))
    (hera : t₁ - T.pl.t k ≤ T.pl.varsigma k)
    (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) :
    (∀ m, 1 ≤ m → m ≤ k → T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) *
      (ts - T'.pl.tIn m) ≤ 1e-5) := by
  have hposN : ∀ j, 1 ≤ j → 0 < T'.pl.N j := fun j _ ↦
    TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl j
  have hlog2 : ∀ n, 1 ≤ n → n ≤ k → 2 * Real.log (T'.pl.N n) ≤ Real.log (T'.pl.N (n + 1)) :=
    hD.state.1.two_mul_log_N_le_succ hrun.1.pl hlamR.2.1
  have hNmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ k + 1 → T'.pl.N i ≤ T'.pl.N j := by
    have hstep : ∀ n, 1 ≤ n → n ≤ k → T'.pl.N n ≤ T'.pl.N (n + 1) := by
      intro n hn1 hnk
      have h4 : 4 ≤ Real.log (T'.pl.N n) := hlogN4' n hn1 (by omega)
      exact (Real.log_le_log_iff (hposN n hn1) (hposN (n + 1) (by omega))).1
          (by linarith [hlog2 n hn1 hnk])
    intro i j hi hij hjk
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · exact (ih (by omega) (by omega)).trans (hstep j (by omega) (by omega))
      · rw [le_antisymm hij hge]
  have heraAll : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T.pl.t k) t₁, s - T'.pl.tIn m ≤
      2 * Real.log (T'.pl.N m) := by
    have hE := hCH_of_chain_at_aux_era K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
        aPrevNext hD c T' t₁ hrun
    have hςk : t₁ - T.pl.t k ≤ Real.exp 0.0022 * T.pl.varsigma k := by
      have h0 : 0 ≤ T.pl.varsigma k := by linarith [hrun.2.2.2.1, hera]
      exact hera.trans (le_mul_of_one_le_left h0 (Real.one_le_exp (by norm_num)))
    exact era_le_two_log_ring (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
        (hB' := hB') (hlen := hςk)
      (hς := hE.1) (hfree := hE.2.1) (hdur1 := hE.2.2) (hNmono := hNmono) (hlogN4 := hlogN4')
  have htIn_le : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k := fun m _ hmk ↦
    hD.state.1.tIn_le_t hrun.1.pl m hmk
  have hNst : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j :=
    hD.nStar_le_N_succ hrun.1.pl hrun.2.1 hlamR.1
  have hoffH2 : ∀ m, 1 ≤ m → m ≤ k → T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) *
      (ts - T'.pl.tIn m) ≤ 1e-5 := by
    grind
  exact hoffH2

/-- Budget of the offsets in the angle bound: the node offsets of consecutive layers, accumulated
since landing, stay below `5·10⁻⁸ ψ₀` for every layer at every time `ts` of the stage. -/
theorem hCH_of_chain_at_aux_offAng {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ) (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (habsAngR : ∀ (T' : TowerData g κc Pr) (m : ℕ) (e : ℝ), 1 ≤ m →
      NStar (T'.pl.P m).β ≤ T'.pl.N m →
      NStar (T'.pl.P (m + 1)).β ≤ T'.pl.N (m + 1) → T'.pl.N m ^ 2 ≤ T'.pl.N (m + 1) →
      T'.pl.N m ^ (-((T'.pl.P m).β / 2)) ≤ T'.pl.psi0 (m + 1) * T'.pl.gaugeJ Cn m →
      0 ≤ e → e ≤ 2.4 →
      (T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) +
          T'.gaugeL Cn (m + 1) ^ 2 * T'.pl.N (m + 1) ^ (-2 + 2 * (T'.pl.P (m + 1)).β)) * e ≤
            5e-8 * T'.pl.psi0 (m + 1)) (habsAng0R : ∀ (T' : TowerData g κc Pr) (e :
              ℝ), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 → (0.0068 : ℝ) ≤ T'.pl.psi0 1 →
      0 ≤ e → e ≤ 2.4 → T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * e ≤
        5e-8 * T'.pl.psi0 1)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hlenS : t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))))
    (hlamR : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) :
    ((1 ≤ k → T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) *
      (ts - T'.pl.t 1) ≤ 5e-8 * T'.pl.psi0 1) ∧
      ∀ m, 1 ≤ m → m + 1 ≤ k →
      (T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) +
      T'.gaugeL Cn (m + 1) ^ 2 * T'.pl.N (m + 1) ^ (-2 + 2 * (T'.pl.P (m + 1)).β)) * (ts -
        T'.pl.t (m + 1)) ≤
      5e-8 * T'.pl.psi0 (m + 1)) := by
  have hNsq : ∀ n, 1 ≤ n → n ≤ k → T'.pl.N n ^ 2 ≤ T'.pl.N (n + 1) :=
    hD.state.1.N_sq_le_succ hrun.1.pl hlamR.2.1
  have hNst : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j :=
    hD.nStar_le_N_succ hrun.1.pl hrun.2.1 hlamR.1
  have hk : 1 ≤ k := hD.hk
  obtain ⟨hκ, -, _, -, -, -, _, -, -, _, -, -, _, _, -, -⟩ :=
    chainR_drive_window_aux_consts (hD := hD) (c := c) (T' := T') (t₁ := t₁) (ts := t₁)
      (hrun := hrun) (hts := ⟨hrun.2.2.2.1, le_rfl⟩)
  have hσ1 : ∀ m, m ≤ k → 1 ≤ T.pl.sigmaFlat m := hD.state.1.one_le_sigmaFlat
  have hoffAng : (1 ≤ k → T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) *
      (ts - T'.pl.t 1) ≤ 5e-8 * T'.pl.psi0 1) ∧
      ∀ m, 1 ≤ m → m + 1 ≤ k →
      (T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) +
        T'.gaugeL Cn (m + 1) ^ 2 * T'.pl.N (m + 1) ^ (-2 + 2 * (T'.pl.P (m + 1)).β)) * (ts -
          T'.pl.t (m + 1)) ≤
      5e-8 * T'.pl.psi0 (m + 1) := by
    refine ⟨fun _ ↦ ?_, fun m hm1 hmk ↦ ?_⟩
    · obtain ⟨hsc, -, -, -⟩ :=
        TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hD.state.1.t_mono
      have hψ1 : (0.0068 : ℝ) ≤ T'.pl.psi0 1 := by
        rw [(hsc 1 hk).2.2.2.2.2.2.2.2]
        change (0.0068 : ℝ) ≤ (T.pl.P 1).steer * (T.pl.P 1).aPrev ^ (-(1 / 3 : ℝ))
        rw [hD.base.steer1, hD.base.units1, hD.base.normalisation]
        exact hCH_of_chain_at_aux_psi0one
      have he0 : 0 ≤ ts - T'.pl.t 1 := by
        rw [(hsc 1 hk).1]
        have := hD.state.1.t_mono.monotoneOn (show (1 : ℕ) ∈
            {i : ℕ | i ≤ k} from show 1 ≤ k from hk)
          (show k ∈ {i : ℕ | i ≤ k} from show k ≤ k from le_rfl) hk
        linarith [hts.1]
      have hlife := (sigma_life_le (hD := hD) (c := c) (T' := T') (t₁ := t₁)
          (hrun := hrun) (hlenS := hlenS)) 2 le_rfl
        (by omega) ts hts
      rw [show (2 : ℕ) - 2 = 0 from rfl, show T'.pl.tIn 2 = T'.pl.t 1 from rfl] at hlife
      have he24 : ts - T'.pl.t 1 ≤ 2.4 :=
        hlife.trans (div_le_self (by norm_num) (hσ1 0 (Nat.zero_le _)))
      exact habsAng0R T' (ts - T'.pl.t 1) (hNst 1 le_rfl (by omega)) hψ1 he0 he24
    · obtain ⟨hsc, -, -, -⟩ :=
        TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hD.state.1.t_mono
      have hsq : T'.pl.N m ^ 2 ≤ T'.pl.N (m + 1) := hNsq m hm1 (by omega)
      have hψ : T'.pl.N m ^ (-((T'.pl.P m).β / 2)) ≤ T'.pl.psi0 (m + 1) * T'.pl.gaugeJ Cn m := by
        have h := hD.psi0Floor m hm1 hmk
        have e1 := hsc m (by omega)
        have e2 := hsc (m + 1) hmk
        rw [show T'.pl.gaugeJ Cn m =
            T.pl.gaugeJ Cn m by unfold Tower.TowerData.gaugeJ; rw [e1.2.2.2.1, e1.2.2.1],
          e1.2.2.2.1, e1.2.2.1, e2.2.2.2.2.2.2.2.2, show (-((T.pl.P m).β / 2)) =
            -((T.pl.P m).β) / 2 by ring]
        exact h
      have hlife := (sigma_life_le (hD := hD) (c := c) (T' := T') (t₁ := t₁)
          (hrun := hrun) (hlenS := hlenS)) (m + 2)
        (by omega) (by omega) ts hts
      rw [Nat.add_sub_cancel, show T'.pl.tIn (m + 2) = T'.pl.t (m + 1) from rfl] at hlife
      have he24 : ts - T'.pl.t (m + 1) ≤ 2.4 :=
        hlife.trans (div_le_self (by norm_num) (hσ1 m (by omega)))
      have he0 : 0 ≤ ts - T'.pl.t (m + 1) := by
        rw [(hsc (m + 1) hmk).1]
        have := hD.state.1.t_mono.monotoneOn (show m + 1 ∈
            {i : ℕ | i ≤ k} from show m + 1 ≤ k from hmk)
          (show k ∈ {i : ℕ | i ≤ k} from show k ≤ k from le_rfl) hmk
        linarith [hts.1]
      exact habsAngR T' m (ts - T'.pl.t (m + 1)) hm1 (hNst m hm1 (by omega))
          (hNst (m + 1) (by omega) (by omega)) hsq hψ he0 he24
  exact hoffAng

section StageLrChain

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext : ℝ)
  (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
    (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
  (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
  (hlam : ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ),
    T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' t₁ →
    NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log ((T'.pl.P (k + 1)).N) ∧
    T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
    Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
    T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
    5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
  (CM : ℕ → ℝ)
  (hthr : RingThresholdHyps κc Pr K hK χ₀ hχ η NStar Cr Cn Cε En EnFloor b CM)
  (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
  (hR : ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ),
    T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' t₁ →
    T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
    (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) →
    t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
      3.75 / (T.pl.steerSched (k + 1) *
        (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
    ∀ s ∈ Icc (T.pl.t k) t₁, (T'.pl.manStart (k + 1) ≤ s → aPrev' = T'.pl.frakAman k) →
    (∀ s' ∈ Icc (T.pl.t k) s, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
      s' ∧ StageCarried Cn T T' k s') →
    TowerEstimates.TowerData.ClassFacts T'.pl k s → WindowsEvalRing Cn T'.pl k s)
  (pn : LayerParams) (hpnβ : pn.β = βnext) (hpnΛ : pn.Λ = Λnext)
  (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
    pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
  (c : Tower.ControlMember Tower.flatScheme)
include hK hχ hD hNR hlam hthr hlogN4 hR hpnβ hpnΛ hpa

set_option maxHeartbeats 800000 in
-- 326787 heartbeats: 9 `omega`, 2 `nlinarith`, 3 `simp`; 106-line proof, 42-line statement
/-- The three budgets of the chain step at a time `ts` of the stage, the linear `H2` budget, the
offset budget and the angle budget, collected from the tower hypotheses. -/
theorem hCH_of_chain_at_aux_feedTs
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁)
    (hlenS : t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))))
    (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) (hamanI : T'.pl.manStart (k + 1) ≤ ts →
      pn.aPrev = T'.pl.frakAman k) :
      (T'.pl.manStart (k + 1) ≤ ts →
        T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) ≤
        1e-14 * T'.pl.psi0 (k + 1) * T'.pl.varpiS k) ∧
      (T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) ≤ 1e-12 * T'.pl.psi0 (k + 1)) ∧
      ((1 ≤ k →
        ((ts - T'.pl.tIn 1) * (T'.epsJRing Cε 0 * T'.pl.sigmaFlat 0 +
        T'.gaugeL Cn 1 * (T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * T'.gaugeL Cn 1)) +
          DmuR Cn T' 1 ts) *
        (2 + 3 * ((ts - T'.pl.tIn 1) *
          (1 + 6.7 * T'.pl.sigmaFlat 0 + T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^
            (-2 + 2 * (T'.pl.P 1).β)) + 1e-7)) ≤ 2e-3) ∧
        ∀ m, 2 ≤ m → m ≤ k →
        ((ts - T'.pl.tIn m) * (T'.epsJRing Cε (m - 1) * T'.pl.sigmaFlat (m - 1) +
        (max (T'.gaugeL Cn (m - 1)) 0 *
          (T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) * max (T'.gaugeL Cn (m - 1)) 0) +
        T'.gaugeL Cn m * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m))) +
          DmuR Cn T' m ts) *
        (2 + 3 * ((ts - T'.pl.tIn m) * (1 + 6.7 * T'.pl.sigmaFlat (m - 1) +
        T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β)) + 1e-7)) ≤ 2e-3) ∧
      (∀ m, 1 ≤ m → m ≤ k → T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) *
        (ts - T'.pl.tIn m) ≤ 1e-5) ∧
      ((1 ≤ k → T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) *
        (ts - T'.pl.t 1) ≤ 5e-8 * T'.pl.psi0 1) ∧
        ∀ m, 1 ≤ m → m + 1 ≤ k →
        (T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) +
        T'.gaugeL Cn (m + 1) ^ 2 * T'.pl.N (m + 1) ^ (-2 + 2 * (T'.pl.P (m + 1)).β)) * (ts -
          T'.pl.t (m + 1)) ≤
        5e-8 * T'.pl.psi0 (m + 1)) := by
  obtain ⟨-, _, _, -, -, hCrCn, -, -, -, -, -, -, hthrMR, hthrMpR, -, -, -, -, -, -, -, -, -, -,
      habsH2R, habsAngR, habsAng0R,
    habsLinR, habsLin1R, hcoreL0R, -, hL0coreR, hL0roomR, hμthrR, -, hthrvlR, hvlCR,
      hstJR⟩ := id hthr
  subst hpnβ hpnΛ
  have hlamR := hlam pn.aPrev c T' t₁ hrun
  obtain ⟨ρ, μB, _, hlogN4', hcwtOld, hlen2, hera, _, _, _, hspeed0, hphase0, hψmono, hγ, hlife, -,
      -, _, _, hsteer, hcontG, hcontXi, hthrE, hmu_of⟩ :=
    chainAt_binders_of_hyps (hD := hD) (hNR := hNR) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
      (hB' := hB') (hreg := hreg)
      (hlam := hlamR) (hpa := hpa) (hlogN4T := hlogN4)
      (hlenS := hlenS) (hcoreL0R := hcoreL0R) (hL0coreR := hL0coreR) (hL0roomR := hL0roomR)
      (hμthrR := hμthrR) (hthrvlR := hthrvlR) (hvlCR := hvlCR) (hstJR := hstJR)
  have hNsq : ∀ n, 1 ≤ n → n ≤ k → T'.pl.N n ^ 2 ≤ T'.pl.N (n + 1) :=
    hD.state.1.N_sq_le_succ hrun.1.pl hlamR.2.1
  have hNst : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j :=
    hD.nStar_le_N_succ hrun.1.pl hrun.2.1 hlamR.1
  have hk : 1 ≤ k := hD.hk
  obtain ⟨hκ, -, _, -, -, -, _, -, -, _, -, -, _, _, -, -⟩ :=
    chainR_drive_window_aux_consts (hD := hD) (c := c) (T' := T') (t₁ := t₁) (ts := t₁)
      (hrun := hrun) (hts := ⟨hrun.2.2.2.1, le_rfl⟩)
  have hthrMboth := by
    refine fun hms : T'.pl.manStart (k + 1) ≤ ts ↦
        hthrMR T' k hk (hNst k hk (by omega)) (hNst (k + 1) (by omega) le_rfl)
      (hNsq k hk le_rfl) ?_ ?_
    · obtain ⟨-, hγk, -⟩ := rInputsRing_at_ofPDE_aux_gauge T Cn Cn (fun _ ↦ le_rfl) k hk (T.pl.t k)
        (hD.state.2.recipes k hk le_rfl).1
      have hCn1 : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 3 ≤ Cn β := fun β h0 h1 ↦ by
        have := hD.cg β h0 h1; have := hCrCn β; have : 0 < 8 / β := by positivity
        linarith
      exact psi0_next_floor_k (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun) (hpa := hpa)
        (hψk := by unfold Tower.TowerData.gaugeJ; exact hγk) (C := Cn) (hC := hCn1)
    · have h1 : κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)) = pn.aPrev := (hamanI hms).symm
      rw [h1]
      refine le_trans ?_ hpa.1
      have hA := (rInputsRing_of_run_aux_aflat T Cn k hD.state.1).1 0 k
          (Nat.zero_le _) le_rfl
      have hA0 : T.pl.Aflat 0 = T.pl.base.A0 := by
        rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0]
      have h5 := hD.state.1.S7_base
      have hpos0 := hD.state.1.Aflat_pos 0 (Nat.zero_le _)
      have hpow : (1 : ℝ) ≤ (1e10 : ℝ) ^ (k - 0) := one_le_pow₀ (by norm_num)
      have hAk0 : T.pl.Aflat 0 ≤ T.pl.Aflat k := by nlinarith
      have he : 0 < Real.exp (-(1e-6 : ℝ)) := Real.exp_pos _
      rw [hA0] at hAk0
      have h6 : (1e5 : ℝ) ≤ κc * T.pl.Aflat k :=
        h5.trans (mul_le_mul_of_nonneg_left hAk0 hD.kpos.le)
      nlinarith [h6, he]
  have hthrM : T'.pl.manStart (k + 1) ≤ ts →
      T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
    T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
      T'.gaugeL Cn (k + 1)) ≤
    1e-14 * T'.pl.psi0 (k + 1) * T'.pl.varpiS k := fun hms ↦ (hthrMboth hms).1
  have hthrM' : T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
      T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
        T'.gaugeL Cn (k + 1)) ≤ 1e-12 * T'.pl.psi0 (k + 1) := by
    refine hthrMpR T' k hk (hNst k hk (by omega)) (hNst (k + 1) (by omega) le_rfl)
        (hNsq k hk le_rfl) ?_
    obtain ⟨-, hγk, -⟩ := rInputsRing_at_ofPDE_aux_gauge T Cn Cn (fun _ ↦ le_rfl) k hk (T.pl.t k)
      (hD.state.2.recipes k hk le_rfl).1
    have hCn1 : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 3 ≤ Cn β := fun β h0 h1 ↦ by
      have := hD.cg β h0 h1; have := hCrCn β; have : 0 < 8 / β := by positivity
      linarith
    exact psi0_next_floor_k (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun) (hpa := hpa)
      (hψk := by unfold Tower.TowerData.gaugeJ; exact hγk) (C := Cn) (hC := hCn1)
  have hlinH2R := hCH_of_chain_at_aux_linH2R (hD := hD) (habsLinR := habsLinR)
    (habsLin1R := habsLin1R) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun) (hB' := hB')
    (hlenS := hlenS) (hlamR := hlamR) (hlogN4' := hlogN4') (hera := hera)
    (ts := ts) (hts := hts)
  have hoffH2 := hCH_of_chain_at_aux_offH2 (hD := hD) (habsH2R := habsH2R) (c := c) (T' := T')
    (t₁ := t₁) (hrun := hrun) (hB' := hB') (hlamR := hlamR) (hlogN4' := hlogN4')
    (hera := hera) (ts := ts) (hts := hts)
  have hoffAng := hCH_of_chain_at_aux_offAng (hD := hD) (habsAngR := habsAngR)
    (habsAng0R := habsAng0R) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
    (hlenS := hlenS) (hlamR := hlamR) (ts := ts) (hts := hts)
  exact ⟨hthrM, hthrM', hlinH2R, hoffH2, hoffAng⟩

end StageLrChain
end Tower
end EulerBlowup.Ring
