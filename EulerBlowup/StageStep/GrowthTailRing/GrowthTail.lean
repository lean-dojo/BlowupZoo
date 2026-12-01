/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.StageStep.GrowthTailRing.DipFloor
import EulerBlowup.StageStep.OverTiltTail
import EulerBlowup.StageStep.NextStage.RunDressed.Manoeuvre

public import EulerBlowup.StageStep.GrowthTailRing.GrowthTail.HoldSegment

/-!
# The growth tail of a ring stage

Along a partial run the H1 condition holds for the growing child (`growing_H1R_along`,
`growing_H1R_pre`): there is `C ∈ [1, 1000/ψ₀²)` bounding the recipe propagator. The growth of the
child stays positive after the manoeuvre start (`childR_growth_pos_along`). The growth tail, the
uniqueness of the flat over-tilt trajectory and the propagator bounds are in
`EulerBlowup.StageStep.GrowthTailRing.GrowthTail.FlatManoeuvre` and
`EulerBlowup.StageStep.GrowthTailRing.GrowthTail.HoldSegment`.
-/

public section

noncomputable section
open Real Set
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring
variable {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}

/-- `H1` constant of the growing layer: there is `C ∈ [1, 1000/ψ₀²)` with
`‖R̂(u, s')‖ growth(s') ≤ C growth(u)` for all `t_k ≤ s' ≤ u ≤ s ≤ t₁` and every kinematic recipe
whose coefficients are positive before the manoeuvre and at most `3/2` early on. -/
theorem growing_H1R_along {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (hW : LandingWindowsW)
    (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cn : ℝ → ℝ) (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (c : Tower.ControlMember Tower.flatScheme)
    (hcD : c.D ≤ if k = 1 then rbD2 else rsD2)
    (βnext Λnext aPrevNext t₁ : ℝ) (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (htkms : T.pl.t k ≤ T'.pl.manStart (k + 1))
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ8 : T'.pl.psi0 (k + 1) ≤ 1 / 800)
    (hΘ₀ : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl sv)
        (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 → T'.pl.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : T'.pl.manStart (k + 1) ≤ t₁ → ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d
      (fun s ↦ T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1)) (T'.pl.zOf k) 0
        (T'.pl.slow k t₁))
    (hland : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl sv)
        (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 → T'.pl.slow k t₁ ≤ sv + c.D + 1 / 20)
    (hCpost : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) t₁,
      (∃ s' ∈ Icc 0 (T'.pl.slow k u),
        BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s')
        (T'.pl.childC k (T'.pl.ofSlow k s')) = 1) →
      T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤ T'.pl.childC k u)
    (hgrowth : ∀ u ∈ Icc (T.pl.t k) t₁, 0 < T'.pl.growth (k + 1) u)
    (hls : 0.95 ≤ T'.pl.levelScale k ∧ T'.pl.levelScale k ≤ 1.014)
    (hσB : ∀ s ∈ Icc (T.pl.t k) t₁, 0.9936 * (T'.pl.varpiS k / T'.pl.psi0 (k + 1)) ≤
      (T'.nbg (k + 1) s).sigma κc ∧
      (T'.nbg (k + 1) s).sigma κc ≤ 1.006 * (T'.pl.varpiS k / T'.pl.psi0 (k + 1)))
    (hw : 0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
      T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
      T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1)) ≤ 3 / 2)
    (hμ : ∀ s ∈ Icc (T.pl.t k) t₁,
      ContinuousOn (T'.nbg (k + 1) s).mu (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ))
    (hburn : ∀ s ∈ Icc (T.pl.t k) t₁, T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc ≤
      T'.pl.manStart (k + 1))
    (hwinWG : ∀ s ∈ Icc (T.pl.t k) t₁, ∀ u ∈ Icc (T.pl.t k) (min s (T'.pl.manStart (k + 1))),
      T'.pl.whatD (k + 1) u ≤ (0.32 / T'.pl.psi0 (k + 1)) * T'.pl.growth (k + 1) u ∧
      (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc ≤ u → 0.619 * T'.pl.growth (k + 1) u ≤
        T'.pl.whatD (k + 1) u))
    (hAfl : ∀ s ∈ Icc (T.pl.t k) t₁, (T'.nbg (k + 1) s).Aflat = T'.pl.Aflat4 (k + 1))
    (hconj : ∀ s ∈ Icc (T.pl.t k) t₁, ∀ u ∈ Icc (T'.pl.tIn (k + 1)) s, T'.conjFactor (k + 1) u =
      Real.exp ((T'.nbg (k + 1) s).imu u))
    (hfeed : T'.pl.manStart (k + 1) ≤ t₁ → ∀ σ ∈ Ioc 0 (T'.pl.slow k t₁), 1 + d.ε₂ σ =
      Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.conjFactor (k + 1) (T'.pl.ofSlow k σ) *
        (-(inner ℝ (perp (T'.pl.xiN (k + 1) (T'.pl.ofSlow k σ)))
          ((T'.nbg (k + 1) (T'.pl.ofSlow k σ)).G (T'.pl.ofSlow k σ))) /
          (‖T'.pl.xiN (k + 1) (T'.pl.ofSlow k σ)‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
        feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k (T'.pl.ofSlow k σ)) /
          (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.varpiS k)) :
    ∃ C : ℝ, 1 ≤ C ∧ C < 1000 / T'.pl.psi0 (k + 1) ^ 2 ∧
      ∀ s ∈ Icc (T.pl.t k) t₁, ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
        T'.IsKinOnRing (k + 1) s R →
        (ContinuousOn R.ac (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ) ∧
          ContinuousOn R.bc (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) →
        (∀ u ∈ Icc (T.pl.t k) (min s (T'.pl.manStart (k + 1))), 0 < R.ac u ∧ 0 < R.bc u ∧
          (u ≤ T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc → R.ac u ≤ 3 / 2 ∧ |R.bc u| ≤ 3 / 2)) →
        ∀ s' ∈ Icc (T.pl.t k) s, ∀ u ∈ Icc s' s,
          ‖T'.pl.Rhat (k + 1) u s'‖ * T'.pl.growth (k + 1) s' ≤ C * T'.pl.growth (k + 1) u := by
  have hψ100 : T'.pl.psi0 (k + 1) ≤ 1 / 100 := hψ8.trans (by norm_num)
  refine ⟨Real.exp 3 * ((Real.sqrt 2 * ((0.34 / T'.pl.psi0 (k + 1)) / 0.6)) *
          (Real.exp (max (1.35 * T'.pl.psi0 (k + 1) ^ 2 / T'.pl.psi0 (k + 1) ^ 2) 0.36 * 1.62) /
            (T'.pl.psi0 (k + 1) * (1 - 0.47)))),
    (growing_H1R_along_s_asm_6_aux_KR31 _ hψ₀ hψ100).1,
      (growing_H1R_along_s_asm_6_aux_KR31 _ hψ₀ hψ100).2, ?_⟩
  intro s hs R hKR hcont hrows s' hs' u hu
  have hRB : d.InRealizedBigBox := by
    rcases Nat.lt_or_ge k 2 with h | h
    · exact hbig (by omega)
    · exact growth_tail_ring_aux_box (hsmall h)
  have hcD' : c.D ≤ rbD2 := by
    by_cases h1 : k = 1
    · rw [ite_eq_left h1] at hcD; exact hcD
    · rw [ite_eq_right h1] at hcD; exact hcD.trans (by unfold rsD2 rbD2; norm_num)
  have h := growing_H1R_along_s_bh_1_aux_mainR hW K hK χ₀ hχ η Cn b T T' k hk c hcD' βnext Λnext
      aPrevNext t₁ hSR hrun hreg htkms
    hϖ hψ₀ hψ8 hΘ₀ hsvc d hd1 hRB hsol hland hCpost hgrowth hls hw s hs (hσB s hs) (hμ s hs)
      (hburn s hs) (hwinWG s hs)
    R hKR hcont hrows (hAfl s hs) (hconj s hs) hfeed s' hs' u hu
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
    change T'.pl.t (k + 1 - 1) = T.pl.t k
    rw [Nat.add_sub_cancel]
    exact (hrun.1.pl.times k le_rfl).1
  have hs'I : s' ∈ Icc (T'.pl.tIn (k + 1)) s := ⟨by rw [htIn]; exact hs'.1, hs'.2⟩
  have huI : u ∈ Icc (T'.pl.tIn (k + 1)) s := ⟨by rw [htIn]; exact hs'.1.trans hu.1, hu.2⟩
  rw [hKR.Rtil_eq s' hs'I u huI] at h
  rw [(K0h_growth_eq T' (k + 1) s R hKR s' hs'I).1, (K0h_growth_eq T' (k + 1) s R hKR u huI).1]
  exact h

/-- `H1` constant of the growing layer before the manoeuvre, from the bounds
`whatD ≤ 0.32 growth / ψ₀` and, after the burn-in time, `0.619 growth ≤ whatD`. -/
theorem growing_H1R_pre {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (c : Tower.ControlMember Tower.flatScheme)
    (βnext Λnext aPrevNext t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ100 : T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (hgrowth : ∀ u ∈ Icc (T.pl.t k) t₁, 0 < T'.pl.growth (k + 1) u)
    (hσpos : ∀ s ∈ Icc (T.pl.t k) t₁, 0 < (T'.nbg (k + 1) s).sigma κc)
    (hμ : ∀ s ∈ Icc (T.pl.t k) t₁,
      ContinuousOn (T'.nbg (k + 1) s).mu (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ))
    (hwinWG : ∀ s ∈ Icc (T.pl.t k) t₁, ∀ u ∈ Icc (T.pl.t k) s,
      T'.pl.whatD (k + 1) u ≤ (0.32 / T'.pl.psi0 (k + 1)) * T'.pl.growth (k + 1) u ∧
      (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc ≤ u → 0.619 * T'.pl.growth (k + 1) u ≤
        T'.pl.whatD (k + 1) u)) :
    ∃ C : ℝ, 1 ≤ C ∧ C < 1000 / T'.pl.psi0 (k + 1) ^ 2 ∧
      ∀ s ∈ Icc (T.pl.t k) t₁, ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
        T'.IsKinOnRing (k + 1) s R →
        (ContinuousOn R.ac (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ) ∧
          ContinuousOn R.bc (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) →
        (∀ u ∈ Icc (T.pl.t k) s, 0 < R.ac u ∧ 0 < R.bc u ∧
          (u ≤ T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc → R.ac u ≤ 3 / 2 ∧ |R.bc u| ≤ 3 / 2)) →
        ∀ s' ∈ Icc (T.pl.t k) s, ∀ u ∈ Icc s' s,
          ‖T'.pl.Rhat (k + 1) u s'‖ * T'.pl.growth (k + 1) s' ≤ C * T'.pl.growth (k + 1) u := by
  refine ⟨Real.exp 3 * ((Real.sqrt 2 * ((0.34 / T'.pl.psi0 (k + 1)) / 0.6)) *
          (Real.exp (max (1.35 * T'.pl.psi0 (k + 1) ^ 2 / T'.pl.psi0 (k + 1) ^ 2) 0.36 * 1.62) /
            (T'.pl.psi0 (k + 1) * (1 - 0.47)))),
    (growing_H1R_along_s_asm_6_aux_KR31 _ hψ₀ hψ100).1,
      (growing_H1R_along_s_asm_6_aux_KR31 _ hψ₀ hψ100).2, ?_⟩
  intro s hs R hKR hcont hrows s' hs' u hu
  have hψpos := hψ₀
  have hψ1 := hψ100
  have hKc := growing_H1R_along_s_asm_6_aux_KR31 _ hψpos hψ1
  obtain ⟨hAg, -, -, -, -, -, -, -, -, -, -, -, -, -, hpropag, -, -⟩ := id hrun
  have htk' : T'.pl.t k = T.pl.t k := (hAg.pl.times k le_rfl).1
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by cas
  have hBtIn : (T'.nbg (k + 1) s).tIn = T.pl.t k := htIn
  have hBτ : (T'.nbg (k + 1) s).τ = s := rfl
  have hσpos := hσpos s hs
  have hμ := hμ s hs
  have hwinWG := hwinWG s hs
  have h : ‖R.Rtil u s'‖ * R.growth s' ≤
      Real.exp 3 * ((Real.sqrt 2 * ((0.34 / T'.pl.psi0 (k + 1)) / 0.6)) *
      (Real.exp (max (1.35 * T'.pl.psi0 (k + 1) ^ 2 / T'.pl.psi0 (k + 1) ^ 2) 0.36 * 1.62) /
        (T'.pl.psi0 (k + 1) * (1 - 0.47)))) * R.growth u := by
    rcases eq_or_lt_of_le hs.1 with hseq | _
    · have hu' : u = T.pl.t k := le_antisymm (hseq ▸ hu.2) (hs'.1.trans hu.1)
      have hs'' : s' = T.pl.t k := le_antisymm (hseq ▸ (hu.1.trans hu.2)) hs'.1
      have hid := (Layer.Rtil_prop R hμ).init (T.pl.t k) ⟨by rw [hBtIn], by rw [hBτ]; exact hs.1⟩
      rw [hu', hs'', hid]
      have hG0 : 0 < R.growth (T.pl.t k) := by
        rw [← (K0h_growth_eq T' (k + 1) s R hKR (T.pl.t k) ⟨by rw [htIn], hs.1⟩).1]
        exact hgrowth _ ⟨le_rfl, hs.1.trans hs.2⟩
      calc ‖ContinuousLinearMap.id ℝ R2‖ * R.growth (T.pl.t k) ≤ 1 * R.growth (T.pl.t k) :=
            mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le hG0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right hKc.1 hG0.le
    have hGW : ∀ t ∈ Icc (T.pl.t k) s, R.growth t = T'.pl.growth (k + 1) t ∧
        R.whatDc t = T'.pl.whatD (k + 1) t := fun t ht ↦ by
      have h := K0h_growth_eq T' (k + 1) s R hKR t ⟨by rw [htIn]; exact ht.1, ht.2⟩
      exact ⟨h.1.symm, h.2.symm⟩
    have hg : ∀ t ∈ Icc (T.pl.t k) (T'.nbg (k + 1) s).τ, 0 < R.growth t := fun t ht ↦ by
      rw [(hGW t ht).1]; exact hgrowth t ⟨ht.1, ht.2.trans hs.2⟩
    have hcoc : ∀ s₁ ∈ Icc (T.pl.t k) (T'.nbg (k + 1) s).τ,
        ∀ m ∈ Icc (T.pl.t k) (T'.nbg (k + 1) s).τ, ∀ u₁ ∈ Icc (T.pl.t k) (T'.nbg (k + 1) s).τ,
        s₁ ≤ m → m ≤ u₁ →
        R.Rtil u₁ s₁ = (R.Rtil u₁ m).comp (R.Rtil m s₁) := by
      obtain ⟨-, -, hP⟩ := hpropag (k + 1) (by omega) le_rfl
      have hc := growing_H1R_along_s_bh_1_aux_cocycle R (T'.pl.Rhat (k + 1)) (T'.pl.tIn (k + 1)) s
        (fun s₁ hs₁ t ht ↦ hKR.Rtil_eq s₁ hs₁ t ht)
        (fun s₁ hs₁ t ht ↦ by
          obtain ⟨-, -, hu1, hu2⟩ := hP s₁ ⟨hs₁.1, hs₁.2.trans hs.2⟩ t ⟨ht.1, ht.2.trans hs.2⟩
          exact ⟨hu1, hu2⟩)
      rw [htIn] at hc; exact hc
    have htb0 : T.pl.t k ≤ T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc :=
      le_add_of_nonneg_right (by positivity)
    have hburnB : ∀ v u₁ : ℝ, T.pl.t k ≤ v → v ≤ u₁ →
        u₁ ≤ min (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) (T'.nbg (k + 1) s).τ →
        ‖R.Rtil u₁ v‖ ≤ Real.exp 3 := by
      intro v u₁ hv hvu hu₁
      have hG := norm_Rtil_le_exp_of_abs_le R (T.pl.t k)
          (min (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) (T'.nbg (k + 1) s).τ) (3 / 2)
        (by rw [hBtIn]) (min_le_right _ _) hσpos.le hμ
        (fun τ hτ ↦ by
          have hτw : τ ∈ Icc (T.pl.t k) s :=
            ⟨hτ.1, by have h2 := hτ.2.trans (min_le_right _ _); rwa [hBτ] at h2⟩
          obtain ⟨ha0, _, hsz⟩ := hrows τ hτw
          obtain ⟨ha1, hb1⟩ := hsz (hτ.2.trans (min_le_left _ _))
          exact ⟨by rw [abs_of_pos ha0]; exact ha1, hb1⟩)
        v u₁ hv hvu hu₁
      refine hG.trans (Real.exp_le_exp.2 ?_)
      have h1 : u₁ - v ≤ 2 / (T'.nbg (k + 1) s).sigma κc := by
        linarith [hu₁.trans (min_le_left _ _)]
      calc (T'.nbg (k + 1) s).sigma κc * (3 / 2) * (u₁ - v) ≤
            (T'.nbg (k + 1) s).sigma κc * (3 / 2) * (2 / (T'.nbg (k + 1) s).sigma κc) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 3 := by field_simp
    have hCW1 : (1 : ℝ) ≤ 0.34 / T'.pl.psi0 (k + 1) := by rw [le_div_iff₀ hψpos]; linarith
    have hfloorW : ∀ t ∈ Icc (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s, 0.6 * R.growth t ≤
        R.whatDc t := fun t ht ↦ by
      have hts : t ∈ Icc (T.pl.t k) s := ⟨htb0.trans ht.1, ht.2⟩
      rw [(hGW t hts).1, (hGW t hts).2]
      have h1 := (hwinWG t hts).2 ht.1
      have hGp := hgrowth t ⟨hts.1, hts.2.trans hs.2⟩
      linarith
    have hcapW : ∀ t ∈ Icc (T.pl.t k) s, R.whatDc t ≤ 0.34 / T'.pl.psi0 (k + 1) * R.growth t :=
      fun t ht ↦ by
      rw [(hGW t ht).1, (hGW t ht).2]
      have h1 := (hwinWG t ht).1
      have hGp := hgrowth t ⟨ht.1, ht.2.trans hs.2⟩
      have h2 : 0.32 / T'.pl.psi0 (k + 1) ≤ 0.34 / T'.pl.psi0 (k + 1) :=
        div_le_div_of_nonneg_right (by norm_num) hψpos.le
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hGp.le)
    have hτlt : s < (max (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s + 1) := by
      have := le_max_right (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s; linarith
    have hmin : min (max (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s + 1) (T'.nbg (k + 1) s).τ =
        s := by rw [hBτ]; exact min_eq_right hτlt.le
    have haw :
        ∀ t ∈ Icc (T'.nbg (k + 1) s).tIn (min
          (max (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s + 1) (T'.nbg (k + 1) s).τ), 0 ≤
        R.ac t := fun t ht ↦ by
      rw [hBtIn, hmin] at ht; exact (hrows t ht).1.le
    have hbw :
        ∀ t ∈ Icc (T'.nbg (k + 1) s).tIn (min
          (max (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s + 1) (T'.nbg (k + 1) s).τ), 0 ≤
        R.bc t := fun t ht ↦ by
      rw [hBtIn, hmin] at ht; exact (hrows t ht).2.1.le
    have hacw :
        ContinuousOn R.ac (Icc (T'.nbg (k + 1) s).tIn
          (min (max (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s + 1) (T'.nbg (k + 1) s).τ)) := by
      grind
    have hbcw :
        ContinuousOn R.bc (Icc (T'.nbg (k + 1) s).tIn
          (min (max (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s + 1) (T'.nbg (k + 1) s).τ)) := by
      grind
    have hWnn :
        ∀ τ ∈ Icc (T'.nbg (k + 1) s).tIn (min
          (max (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s + 1) (T'.nbg (k + 1) s).τ), 0 ≤
        R.whatDc τ := fun τ hτ ↦ by
      have hnn :=
        Layer.rtil_apply_nonneg R (min (max (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s + 1)
            (T'.nbg (k + 1) s).τ) (min_le_right _ _) hσpos.le hμ haw hbw hacw hbcw
      rw [← (Layer.Rtil_design R τ).2]; exact hnn (T'.nbg (k + 1) s).tIn τ le_rfl hτ.1 hτ.2 1 0
    have hmono := growing_H1R_along_s_bh_1_aux_growthMono R
        (min (max (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s + 1) (T'.nbg (k + 1) s).τ)
        (min_le_right _ _) hσpos.le hμ haw hWnn
    rw [hBtIn] at hmono
    have hfl :
        ∀ t ∈ Icc (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) (min
          (max (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s + 1) (T'.nbg (k + 1) s).τ),
        0.6 * R.growth t ≤ R.whatDc t := fun t ht ↦ by
      rw [hmin] at ht; exact hfloorW t ht
    have hcp :
        ∀ t ∈ Icc (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) (min
          (max (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s + 1) (T'.nbg (k + 1) s).τ),
        R.whatDc t ≤ 0.34 / T'.pl.psi0 (k + 1) * R.growth t := fun t ht ↦ by
      rw [hmin] at ht; exact hcapW t ⟨htb0.trans ht.1, ht.2⟩
    have hemp :
        ∀ t ∈ Icc (max (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s + 1) (T'.nbg (k + 1) s).τ,
        False := fun t ht ↦
      absurd (ht.1.trans ht.2) (not_le.2 (by rw [hBτ]; exact hτlt))
    have hdurw : (T'.nbg (k + 1) s).sigma κc * T'.pl.psi0 (k + 1) *
        ((T'.nbg (k + 1) s).τ - (max (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s + 1)) ≤
        1.62 := by
      have hneg : (T'.nbg (k + 1) s).τ - (max (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s + 1) ≤
          0 := by rw [hBτ]; linarith
      linarith [mul_le_mul_of_nonneg_left hneg (mul_pos hσpos hψpos).le]
    have hcore3 := growing_H1R_along_s_bh_1_aux_core3 R (T'.pl.psi0 (k + 1)) (T.pl.t k)
        (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc)
        (max (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s + 1) 0.6 (0.34 / T'.pl.psi0 (k + 1))
      (1.35 * T'.pl.psi0 (k + 1) ^ 2) 0.36 1.62 0.47 (Real.exp 3)
      (by rw [hBtIn]) htb0 ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) hσpos hμ
        hψpos (hψ1.trans (by norm_num))
      hcoc (Real.one_le_exp (by norm_num)) hburnB hmono haw hbw hacw hbcw (by norm_num)
        (by norm_num) hCW1 hg hfl hcp (by norm_num) (by norm_num)
      (fun t ht ↦ (hemp t ht).elim) (fun t ht ↦ (hemp t ht).elim) hdurw (by norm_num)
        (fun s₁ t h1 h2 h3 ↦ (hemp s₁ ⟨h1, h2.trans h3⟩).elim)
    exact hcore3 s' u hs'.1 hu.1 hu.2
  have hs'I : s' ∈ Icc (T'.pl.tIn (k + 1)) s := ⟨by rw [htIn]; exact hs'.1, hs'.2⟩
  have huI : u ∈ Icc (T'.pl.tIn (k + 1)) s := ⟨by rw [htIn]; exact hs'.1.trans hu.1, hu.2⟩
  rw [hKR.Rtil_eq s' hs'I u huI] at h
  rw [(K0h_growth_eq T' (k + 1) s R hKR s' hs'I).1, (K0h_growth_eq T' (k + 1) s R hKR u huI).1]
  exact h

/-- Growth of the child layer after the manoeuvre start: it stays positive, it stays at least its
value at the manoeuvre start with nonnegative drive while the run is under tilt, and it never drops
below `(1 - 0.47)` times that value. -/
theorem childR_growth_pos_along {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (hW : LandingWindowsW)
    (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cn : ℝ → ℝ) (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (c : Tower.ControlMember Tower.flatScheme)
    (hcD : c.D ≤ if k = 1 then rbD2 else rsD2)
    (βnext Λnext aPrevNext t₁ : ℝ) (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (hmst : T'.pl.manStart (k + 1) ≤ t₁)
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ8 : T'.pl.psi0 (k + 1) ≤ 1 / 800)
    (hΘ₀ : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl sv)
        (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 → T'.pl.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : T'.pl.manStart (k + 1) ≤ t₁ → ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d
      (fun s ↦ T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1)) (T'.pl.zOf k) 0
        (T'.pl.slow k t₁))
    (hland : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl sv)
        (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 → T'.pl.slow k t₁ ≤ sv + c.D + 1 / 20)
    (hCpost : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) t₁,
      (∃ s' ∈ Icc 0 (T'.pl.slow k u),
        BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s')
        (T'.pl.childC k (T'.pl.ofSlow k s')) = 1) →
      T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤ T'.pl.childC k u)
    (hw : T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
      (T'.pl.manStart (k + 1)) ∈
      Icc (0 : ℝ) (3 / 2))
    (hls : 0 < T'.pl.levelScale k) :
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) t₁, 0 < T'.pl.growth (k + 1) u) ∧
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) t₁,
      (∀ s' ∈ Icc 0 (T'.pl.slow k u),
        BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s')
          (T'.pl.childC k (T'.pl.ofSlow k s')) < 1) →
      T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤ T'.pl.growth (k + 1) u ∧
      0 ≤ T'.pl.whatD (k + 1) u) ∧
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) t₁,
      (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤ T'.pl.growth (k + 1) u) := by
  have hψ100 : T'.pl.psi0 (k + 1) ≤ 1 / 100 := hψ8.trans (by norm_num)
  have hψpos := hψ₀
  have hψ1 := hψ100
  have hRB : d.InRealizedBigBox := by
    rcases Nat.lt_or_ge k 2 with h | h
    · exact hbig (by omega)
    · exact growth_tail_ring_aux_box (hsmall h)
  have hcD' : c.D ≤ rbD2 := by
    by_cases h1 : k = 1
    · rw [ite_eq_left h1] at hcD; exact hcD
    · rw [ite_eq_right h1] at hcD; exact hcD.trans (by unfold rsD2 rbD2; norm_num)
  have heps : ∀ σ, |d.ε₁ σ| ≤ 0.0015 ∧ |d.ε₂ σ| ≤ 0.0015 ∧ |d.ε₃ σ| ≤ 0.0015 :=
    fun σ ↦ ⟨hRB.eps1 σ, hRB.eps2 σ, hRB.eps3 σ⟩
  have hC9999' : 0.9999 ≤ T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) :=
    (crossC_bounds _ hψpos hψ1).1
  have hrb : rbD2 ≤ 1.558 := by unfold rbD2; norm_num
  have hslow : ∀ t', T'.pl.slow k t' = T'.pl.varpiS k * (t' - (T'.pl.manStart (k + 1))) :=
    fun _ ↦ rfl
  have hofs : ∀ σ, T'.pl.slow k (T'.pl.ofSlow k σ) = σ := fun σ ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hsof : ∀ t', T'.pl.ofSlow k (T'.pl.slow k t') = t' := fun t' ↦ by grind
  have hofmono : ∀ a₁ a₂ : ℝ, a₁ ≤ a₂ → T'.pl.ofSlow k a₁ ≤ T'.pl.ofSlow k a₂ := fun a₁ a₂ h ↦ by
    unfold Tower.TowerData.ofSlow; linarith [div_le_div_of_nonneg_right h hϖ.le]
  have hslowmono : ∀ a₁ a₂ : ℝ, a₁ ≤ a₂ → T'.pl.slow k a₁ ≤ T'.pl.slow k a₂ := fun a₁ a₂ h ↦ by cas
  have hof0 : T'.pl.ofSlow k 0 = (T'.pl.manStart (k + 1)) := by
    unfold Tower.TowerData.ofSlow; rw [zero_div, add_zero]
  have hslms : T'.pl.slow k (T'.pl.manStart (k + 1)) = 0 := by rw [hslow, sub_self, mul_zero]
  have hS0 : 0 ≤ T'.pl.slow k t₁ := by rw [hslow]; exact mul_nonneg hϖ.le (by linarith)
  have hofS : T'.pl.ofSlow k (T'.pl.slow k t₁) = t₁ := hsof t₁
  have hslowI : ∀ t ∈ Icc (T'.pl.manStart (k + 1)) t₁, T'.pl.slow k t ∈ Icc 0 (T'.pl.slow k t₁) :=
    fun t ht ↦
    ⟨by rw [← hslms]; exact hslowmono _ _ ht.1, hslowmono _ _ ht.2⟩
  obtain ⟨sv, σv, hsv0, hreal, hz0, -, hsolpre, hbefore, hpost, -⟩ :=
    theoremHR_runDressed_aux_preCrossing K hK χ₀ hχ η Cn b T T' k c βnext Λnext aPrevNext t₁ hSR
      hrun hreg hϖ hψpos hΘ₀ hsvc
      (hψ1.trans (by norm_num)) t₁ ⟨hmst, le_rfl⟩ d hd1 (hsol hmst)
  have hsolS := hsol hmst
  have hX01 : (Tower.TowerData.entryXOf (k + 1)) ∈ Icc (0 : ℝ) 1 := by
    unfold Tower.TowerData.entryXOf; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hbox : IsBoxPoint (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
      (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
      (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1))) :=
    ⟨⟨hψpos, hψ1, hX01, hw, InBox.cell_of_le hψpos hψ8 hX01.2⟩, hΘ₀⟩
  have hz0' : T'.pl.zOf k 0 = rsInit (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
      (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
      ((T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1))) *
        (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))) := by cas
  have hzC : ∀ σ, (T'.pl.zOf k σ).C = T'.pl.childC k (T'.pl.ofSlow k σ) := fun σ ↦ by rfl
  have hzΘ : ∀ σ, (T'.pl.zOf k σ).Θ = T'.pl.growth (k + 1) (T'.pl.ofSlow k σ) := fun σ ↦ by rfl
  have hzV : ∀ σ, (T'.pl.zOf k σ).V = T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.whatD (k + 1)
      (T'.pl.ofSlow k σ) := fun σ ↦ by
    rfl
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℝ, S₀ = min (T'.pl.slow k t₁) (sv + c.D) := ⟨_, rfl⟩
  have hS₀le : S₀ ≤ T'.pl.slow k t₁ := by rw [hS₀]; exact min_le_left _ _
  have hS₀leD : S₀ ≤ sv + c.D := by rw [hS₀]; exact min_le_right _ _
  have hsvS₀ : sv ≤ T'.pl.slow k t₁ → sv ≤ S₀ := fun h ↦ by
    rw [hS₀]; exact le_min h (by linarith [c.pos])
  have hS₀0 : 0 ≤ S₀ := by rw [hS₀]; exact le_min hS0 (by linarith [c.pos])
  have hminS₀sv : min S₀ sv = min (T'.pl.slow k t₁) sv := by
    rw [hS₀]
    rcases le_total (T'.pl.slow k t₁) (sv + c.D) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, min_eq_right (by linarith [c.pos] : sv ≤ sv + c.D),
          min_eq_right (le_trans (by linarith [c.pos]) h)]
  have hS₀min : min S₀ (sv + c.D) = S₀ := min_eq_left hS₀leD
  have hS₀eq : S₀ < T'.pl.slow k t₁ → S₀ = sv + c.D := fun h ↦ by
    rw [hS₀] at h ⊢
    rcases le_total (T'.pl.slow k t₁) (sv + c.D) with h' | h'
    · rw [min_eq_left h'] at h; exact absurd h (lt_irrefl _)
    · exact min_eq_right h'
  have hhold : sv ≤ T'.pl.slow k t₁ → T'.pl.slow k t₁ ≤ S₀ + 1 / 20 := fun hsvS ↦ by
    obtain ⟨hbef, hcross, -⟩ := hpost hsvS
    have h1 := hland sv hsv0 hbef hcross
    rw [hS₀]
    rcases le_total (T'.pl.slow k t₁) (sv + c.D) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hland' : sv ≤ S₀ → S₀ ≤ sv + c.D := fun _ ↦ hS₀leD
  have hCpost' : ∀ σ ∈ Icc sv (T'.pl.slow k t₁),
      T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤ (T'.pl.zOf k σ).C := by
    intro σ hσ
    obtain ⟨-, hcross, -⟩ := hpost (hσ.1.trans hσ.2)
    rw [hzC]
    refine hCpost (T'.pl.ofSlow k σ) ⟨by rw [← hof0]; exact hofmono _ _ (hsv0.le.trans hσ.1),
      (hofmono _ _ hσ.2).trans (by rw [hofS])⟩ ⟨sv, ⟨hsv0.le, by rw [hofs]; exact hσ.1⟩, hcross⟩
  have hpost' : sv ≤ S₀ → BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl sv)
      (T'.pl.zOf k sv).C = 1 ∧ 1 ≤ sv ∧
      σv = ReducedSystem.dressedCoastSigma (T'.pl.psi0 (k + 1)) d sv (T'.pl.zOf k sv) ∧
      (∃ Rr : ReducedSystem.DressedPreCrossingRun (T'.pl.psi0 (k + 1))
        (Tower.TowerData.entryXOf (k + 1))
        (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
          (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
            (T'.pl.manStart (k + 1))) flatControl d,
          Rr.x = T'.pl.zOf k ∧ Rr.sv = sv) ∧
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun σ ↦
        ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv c.D (σ - sv) (T'.pl.zOf k σ).C)
        (T'.pl.zOf k) sv (min S₀ (sv + c.D)) := by
    intro hsvS₀
    obtain ⟨-, hcross, -, hsv1, hσv, hR, -, hsolpost⟩ := hpost (hsvS₀.trans hS₀le)
    refine ⟨by rw [hzC]; exact hcross, hsv1, hσv, hR, ?_⟩
    rw [hS₀min, hS₀]; exact hsolpost
  obtain ⟨hΘpos₀, hpreΘV, -, hpfpost, -, hyF⟩ :=
    dressedPrefix_facts_at hW (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
      (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
      (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1))) hbox d hd1 hRB
      (T'.pl.zOf k) S₀ sv σv c.D hS₀0 hsv0 c.pos hcD' hz0' (by rw [hminS₀sv]; exact hsolpre)
        (by rw [hminS₀sv]; exact hbefore) hpost' hland'
      (fun σ hσ ↦ hCpost' σ ⟨hσ.1, hσ.2.trans hS₀le⟩)
  rw [hminS₀sv] at hpreΘV
  have hratio := ratio_band_prefix hW (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
      (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
    (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
      (T'.pl.manStart (k + 1))) hbox d hd1 hRB (T'.pl.zOf k)
    (min (T'.pl.slow k t₁) sv) hz0' hsolpre hbefore
  have hOT : ∀ _ : sv ≤ T'.pl.slow k t₁,
      (∀ σ₁ σ₂ : ℝ, sv ≤ σ₁ → σ₁ ≤ σ₂ → σ₂ ≤ S₀ → (1 - 0.43) * ((T'.pl.zOf k) σ₁).Θ ≤
        ((T'.pl.zOf k) σ₂).Θ) ∧
      -(1.33 * ((T'.pl.zOf k) S₀).Θ) ≤ ((T'.pl.zOf k) S₀).V := by
    intro hsvS
    have hsvS₀ := hsvS₀ hsvS
    obtain ⟨-, -, hσv, ⟨Rr, hRx, hRsv⟩, hsolpost⟩ := hpost' hsvS₀
    rw [hS₀min] at hsolpost
    obtain ⟨y, hy, hzy, -⟩ := hyF hsvS₀
    have hy' : ReducedSystem.IsFlatOverTiltTrajectory (T'.pl.psi0 (k + 1))
        (ReducedSystem.dressedCoastSigma (T'.pl.psi0 (k + 1)) d Rr.sv (Rr.x Rr.sv)) c.D Rr.sv d
        (Rr.x Rr.sv) y := by
      rw [hRx, hRsv, ← hσv]; exact hy
    obtain ⟨-, hβy, hdipy⟩ :=
      overTilt_dip_floor hW (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
      (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
      (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1))) hbox d hd1 hRB
      Rr c.D ⟨c.pos, hcD'⟩ y hy'
    rw [hRx, hRsv, ← hσv] at hβy
    rw [hRsv] at hdipy
    have hIcc : ∀ σ ∈ Icc sv S₀, σ ∈ Icc sv (sv + c.D) := fun σ hσ ↦ ⟨hσ.1, hσ.2.trans hS₀leD⟩
    have hβz : ∀ σ ∈ Icc sv S₀, 1 ≤
        ReducedSystem.flatBeta (T'.pl.psi0 (k + 1)) σv c.D (σ - sv) ((T'.pl.zOf k) σ).C ∧
        ReducedSystem.flatBeta (T'.pl.psi0 (k + 1)) σv c.D (σ - sv) ((T'.pl.zOf k) σ).C ≤
          1.33 := fun σ hσ ↦ by
      rw [hzy hσ]; exact hβy σ (hIcc σ hσ)
    have hdipz : ∀ σ₁ σ₂ : ℝ, sv ≤ σ₁ → σ₁ ≤ σ₂ → σ₂ ≤ S₀ → (1 - 0.43) * ((T'.pl.zOf k) σ₁).Θ ≤
        ((T'.pl.zOf k) σ₂).Θ := by
      intro σ₁ σ₂ h1 h2 h3
      rw [hzy ⟨h1, h2.trans h3⟩, hzy ⟨h1.trans h2, h3⟩]
      exact hdipy σ₁ σ₂ h1 h2 (h3.trans hS₀leD)
    refine ⟨hdipz, ?_⟩
    have hpf := hpfpost hsvS₀
    exact growing_H1R_along_s_asm_6_aux_landingRatio (T'.pl.psi0 (k + 1)) hψpos hψ1 d heps
      (fun σ ↦ ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv c.D
        (σ - sv) ((T'.pl.zOf k) σ).C)
        (T'.pl.zOf k) sv S₀ hsvS₀
      (by linarith [hS₀leD, hcD', hrb]) hsolpost
      (fun σ hσ ↦ by
        obtain ⟨hp0, hp1, hoβ, -⟩ := hpf σ ⟨hσ.1, hσ.2.le⟩
        have hb := hβz σ ⟨hσ.1.le, hσ.2.le⟩
        rw [hoβ]; exact ⟨hp0, hp1, hb.1, hb.2⟩)
      (fun σ hσ ↦ hC9999'.trans (hCpost' σ ⟨hσ.1, hσ.2.trans hS₀le⟩))
      (fun σ hσ ↦ hΘpos₀ σ ⟨hsv0.le.trans hσ.1, hσ.2⟩)
      (hpreΘV sv ⟨hsv0.le, by rw [min_eq_right hsvS]⟩).2
      (by
        have hr := (hratio sv ⟨hsv0.le, by rw [min_eq_right hsvS]⟩).1
        have hΘ := hΘpos₀ sv ⟨hsv0.le, hsvS₀⟩
        rwa [div_le_iff₀ hΘ] at hr)
      (by have := hdipz sv S₀ le_rfl hsvS₀ le_rfl; linarith)
  have hsol_hold : ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun σ ↦
      T'.pl.tauTilt k (T'.pl.ofSlow k σ) / T'.pl.psi0 (k + 1)) (T'.pl.zOf k)
      S₀ (T'.pl.slow k t₁) :=
    ⟨hsolS.1.mono (Icc_subset_Icc_left hS₀0), fun σ hσ ↦ hsolS.2 σ ⟨hS₀0.trans_lt hσ.1, hσ.2⟩⟩
  have hp_hold : ∀ σ ∈ Ioo S₀ (T'.pl.slow k t₁),
      (fun σ ↦ T'.pl.tauTilt k (T'.pl.ofSlow k σ) / T'.pl.psi0 (k + 1)) σ =
        holdControl (T'.pl.psi0 (k + 1)) ((T'.pl.zOf k) σ).C := by
    intro σ hσ
    have hSD := hS₀eq (hσ.1.trans hσ.2)
    change T'.pl.tauTilt k (T'.pl.ofSlow k σ) / T'.pl.psi0 (k + 1) = _
    rw [hreal σ ⟨hS₀0.trans hσ.1.le, hσ.2.le⟩, hzC]
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_right (not_le.2 (by linarith [hσ.1, c.pos])),
        ite_eq_right (not_le.2 (by linarith [hσ.1]))]
  have hC_hold : sv ≤ T'.pl.slow k t₁ → ∀ σ ∈ Icc S₀ (T'.pl.slow k t₁), 0.9999 ≤
      ((T'.pl.zOf k) σ).C := fun hsvS σ hσ ↦
    hC9999'.trans (hCpost' σ ⟨(hsvS₀ hsvS).trans hσ.1, hσ.2⟩)
  have hL1 := fun hsvS : sv ≤ T'.pl.slow k t₁ ↦
    growing_H1R_along_s_asm_6_aux_holdFacts (T'.pl.psi0 (k + 1)) hψpos hψ1 d heps
      (fun σ ↦ T'.pl.tauTilt k (T'.pl.ofSlow k σ) / T'.pl.psi0 (k + 1)) (T'.pl.zOf k) S₀
        (T'.pl.slow k t₁) hS₀le hsol_hold hp_hold (hC_hold hsvS)
  have hholdFloor : ∀ σ ∈ Icc 0 (T'.pl.slow k t₁), S₀ < σ →
      (1 - 1.002 * 1.33 * (1 / 20)) * ((T'.pl.zOf k) S₀).Θ ≤ ((T'.pl.zOf k) σ).Θ ∧
      0 < ((T'.pl.zOf k) S₀).Θ ∧
      sv ≤ T'.pl.slow k t₁ := by
    intro σ hσ hgt
    have hSD := hS₀eq (hgt.trans_le hσ.2)
    have hsvS : sv ≤ T'.pl.slow k t₁ := by linarith [c.pos]
    obtain ⟨-, hr⟩ := hOT hsvS
    have hΘS₀ := hΘpos₀ S₀ ⟨hS₀0, le_rfl⟩
    have hfl := (hL1 hsvS).2.2.2.2.2.2 1.33 (by norm_num) hΘS₀.le hr σ ⟨hgt.le, hσ.2⟩
    have hlen : σ - S₀ ≤ 1 / 20 := by linarith [hhold hsvS, hσ.2]
    have h1 : (1 - 1.002 * 1.33 * (1 / 20)) * ((T'.pl.zOf k) S₀).Θ ≤
        (1 - 1.002 * 1.33 * (σ - S₀)) * ((T'.pl.zOf k) S₀).Θ :=
      mul_le_mul_of_nonneg_right (by linarith) hΘS₀.le
    exact ⟨h1.trans hfl, hΘS₀, hsvS⟩
  have hΘpos : ∀ σ ∈ Icc 0 (T'.pl.slow k t₁), 0 < ((T'.pl.zOf k) σ).Θ := by
    intro σ hσ
    rcases le_or_gt σ S₀ with hle | hgt
    · exact hΘpos₀ σ ⟨hσ.1, hle⟩
    · obtain ⟨hfl, hΘS₀, -⟩ := hholdFloor σ hσ hgt
      have h0 : 0 < (1 - 1.002 * 1.33 * (1 / 20)) * ((T'.pl.zOf k) S₀).Θ :=
        mul_pos (by norm_num) hΘS₀
      linarith [hfl, h0]
  refine ⟨fun u hu ↦ ?_, fun u hu hnocross ↦ ?_, fun u hu ↦ ?_⟩
  · have h := hΘpos (T'.pl.slow k u) (hslowI u hu)
    rwa [hzΘ, hsof] at h
  · have hsu : T'.pl.slow k u ∈ Icc 0 (min (T'.pl.slow k t₁) sv) := by
      refine ⟨(hslowI u hu).1, le_min (hslowI u hu).2 ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨-, hcross, -⟩ := hpost (hlt.le.trans (hslowI u hu).2)
      have h1 := hnocross sv ⟨hsv0.le, hlt.le⟩
      rw [hcross] at h1
      exact lt_irrefl _ h1
    obtain ⟨hΘge, hVge⟩ := hpreΘV (T'.pl.slow k u) hsu
    rw [hzΘ, hsof] at hΘge
    rw [hzV, hsof] at hVge
    refine ⟨hΘge, ?_⟩
    exact (mul_nonneg_iff_of_pos_left (mul_pos hψpos hls)).1 hVge
  · obtain ⟨hs0, hsS⟩ := hslowI u hu
    have hgoal : (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤
        ((T'.pl.zOf k) (T'.pl.slow k u)).Θ := by
      rcases le_or_gt (T'.pl.slow k u) sv with hle | hgt
      · obtain ⟨hΘge, -⟩ := hpreΘV (T'.pl.slow k u) ⟨hs0, le_min hsS hle⟩
        linarith [hΘ₀.le, hΘge]
      · have hsvS : sv ≤ T'.pl.slow k t₁ := hgt.le.trans hsS
        obtain ⟨hdipz, -⟩ := hOT hsvS
        obtain ⟨hΘsv, -⟩ := hpreΘV sv ⟨hsv0.le, le_min hsvS le_rfl⟩
        rcases le_or_gt (T'.pl.slow k u) S₀ with hle0 | hgt0
        · have h1 := hdipz sv (T'.pl.slow k u) le_rfl hgt.le hle0
          linarith [hΘsv, h1, hΘ₀.le]
        · obtain ⟨hfl, hΘS₀, -⟩ := hholdFloor (T'.pl.slow k u) ⟨hs0, hsS⟩ hgt0
          have h2 := hdipz sv S₀ le_rfl (hsvS₀ hsvS) le_rfl
          have h3 : (1 - 1.002 * 1.33 * (1 / 20)) * ((1 - 0.43) * ((T'.pl.zOf k) sv).Θ) ≤
              (1 - 1.002 * 1.33 * (1 / 20)) * ((T'.pl.zOf k) S₀).Θ :=
                mul_le_mul_of_nonneg_left h2 (by norm_num)
          linarith [hΘsv, h3, hfl, hΘ₀.le]
    rwa [hzΘ, hsof] at hgoal

end EulerBlowup.Ring.Tower
