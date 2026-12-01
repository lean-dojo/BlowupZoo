/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Readout
public import AffineCore.Assembly.Statement.Data

/-!
# Theorem 7.6 (c): the vorticity at the origin is unbounded

At the landing of stage `n ≥ 2` the vorticity of the assembled solution at the origin is at least
`c_W σ_{n-1}`, and the vorticity is unbounded near `T*` (`VorticityBlowupStatement.proof`). The
vorticity at the origin is `2ψ' + ∑ ρ_j Ω_j` (Proposition 7.3), the next layer is not yet switched
on at the landing, and `σ_n → ∞` while the landing times tend to `T*`.
-/

public section

noncomputable section
open Set MeasureTheory Filter Topology

namespace AffineCore

open BoussinesqBlowup

namespace Assembly

namespace VorticityBlowupStatement

/-- From Lemma S (d) with `0 < ε ≤ 1/2`, the stage scales `σ_n` tend to infinity. -/
theorem sigma_tendsto_atTop (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ)
    (S : SkeletonReadout) (hε : 0 < ε) (hεle : ε ≤ 1 / 2)
    (hd : StageAnalysis.VorticityScaleBounds W P ε N1 S) :
    Tendsto S.sigma atTop atTop := by
  obtain ⟨-, -, -, hclock, -, hpos⟩ := hd
  have h2 : (2 : ℝ) ≤ ε⁻¹ := by
    rw [show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]
    exact inv_anti₀ hε hεle
  refine tendsto_atTop_of_geom_le (hpos 0) one_lt_two (fun n ↦ ?_)
  have h := (hclock (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).2.2.2.2.2.1
  rw [Nat.add_sub_cancel] at h
  exact (mul_le_mul_of_nonneg_right h2 (hpos n).le).trans h

/-- From Lemma S (b), the landing times `t_B(n + 2)` tend to `T*` from below. -/
private theorem tB_tendsto (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (hb : StageAnalysis.Timeline W P ε N1 k S) :
    Tendsto (fun n : ℕ ↦ S.tB (n + 2)) atTop (𝓝[<] S.Tstar) := by
  obtain ⟨-, -, hstage, -, hlim, -⟩ := hb
  have heq : (fun n : ℕ ↦ S.tB (n + 2)) = fun n : ℕ ↦ S.tIn (n + 2 + 1) := by
    funext n
    exact (hstage (n + 2) (by omega)).2.2.2.1
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall (fun n ↦ (hstage (n + 2) (by omega)).2.2.2.2.1)⟩
  rw [heq]
  exact hlim.comp (tendsto_add_atTop_nat (2 + 1))

/-- At the landing time of stage `n`, the layer `n + 1` contributes nothing to `∑ ρ_j Ω_j`, so the
sum over `1..n+1` equals the sum over `1..n`. -/
private theorem sum_at_landing (W : StageWindows) (P : DesignParams)
    (ε : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (hP : P.Admissible) (hb : StageAnalysis.Timeline W P ε N1 k S)
    (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (n + 1), S.ramp P N1 k j (S.tB n) * S.Omega j (S.tB n) =
      ∑ j ∈ Finset.Icc 1 n, S.ramp P N1 k j (S.tB n) * S.Omega j (S.tB n) := by
  obtain ⟨-, -, hstage, -⟩ := hb
  have hIn : S.tB n = S.tIn (n + 1) := (hstage n hn).2.2.2.1
  have hw : S.ramp P N1 k (n + 1) (S.tB n) = 0 := by
    unfold SkeletonReadout.ramp
    rw [ite_eq_right (Nat.succ_ne_zero n), hIn, sub_self, mul_zero]
    exact hP.eta_zero 0 le_rfl
  rw [Finset.sum_Icc_succ_top (by omega), hw, zero_mul, add_zero]

/-- Part (c) for any velocity whose curl at the origin is read off as `2ψ' + ∑ ρ_j Ω_j` at each
landing time. -/
private theorem core (W : StageWindows) (P : DesignParams) (ε : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hW : W.Valid) (hP : P.Admissible) (hε : 0 < ε) (hεle : ε ≤ 1 / 2)
    (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (u : ℝ → R2 → R2)
    (hread : ∀ n : ℕ, 1 ≤ n → DifferentiableAt ℝ (u (S.tB n)) 0 ∧
      curl2 (u (S.tB n)) 0 = 2 * S.psidot (S.tB n) +
        ∑ j ∈ Finset.Icc 1 (n + 1), S.ramp P N1 k j (S.tB n) * S.Omega j (S.tB n)) :
    VorticityBlowup W S u := by
  have hfloor : ∀ n : ℕ, 2 ≤ n → W.cW * S.sigma (n - 1) ≤ curl2 (u (S.tB n)) 0 := by
    intro n hn
    rw [(hread n (by omega)).2, sum_at_landing W P ε N1 k S hP hS.b n (by omega)]
    exact (hS.witness n hn).1
  refine ⟨fun n hn ↦ ⟨(hread n (by omega)).1, hfloor n hn⟩, fun M ↦ ?_⟩
  have hσ := sigma_tendsto_atTop W P ε N1 S hε hεle hS.d
  have hgrow : Tendsto (fun n : ℕ ↦ W.cW * S.sigma (n + 1)) atTop atTop :=
    (hσ.comp (tendsto_add_atTop_nat 1)).const_mul_atTop hW.cW_pos
  have hev : ∀ᶠ n : ℕ in atTop, ∃ x : R2, |curl2 (u (S.tB (n + 2))) x| ≥ M := by
    filter_upwards [hgrow.eventually_ge_atTop M] with n hn
    refine ⟨0, ?_⟩
    have h := hfloor (n + 2) (by omega)
    rw [show n + 2 - 1 = n + 1 by omega] at h
    exact hn.trans (h.trans (le_abs_self _))
  exact (tB_tendsto W P ε N1 k S hS.b).frequently hev.frequently

end VorticityBlowupStatement

open Assembly.VorticityBlowupStatement in
/-- Theorem 7.6 (c), from Proposition 7.3, for every assembled solution on a readout in full
standing. -/
theorem VorticityBlowupStatement.proof (h : AssembledDataClassStatement) :
    VorticityBlowupStatement := by
  intro W A C P B ε N1 k S hH θ p fθ u fu hassembled
  have hW : W.Valid := hH.budg.skel.valid
  have hP : P.Admissible := hH.budg.skel.admissible
  have hε : 0 < ε := hH.budg.skel.eps_pos
  have hS : StageAnalysis.ReadoutFacts W P ε N1 k S := hH.budg.skel.facts
  have hεh : ε ≤ 1 / 2 :=
    ((hH.budg.skel.eps_le.trans (min_le_left _ _)).trans (min_le_left _ _)).trans (by norm_num)
  refine core W P ε N1 k S hW hP hε hεh hS u (fun n hn ↦ ?_)
  obtain ⟨-, -, hstage, -⟩ := hS.b
  have hIn : S.tB n = S.tIn (n + 1) := (hstage n hn).2.2.2.1
  have hlt : S.tIn (n + 1) < S.tIn (n + 1 + 1) := by
    have h1 := hstage (n + 1) (by omega)
    calc S.tIn (n + 1) < S.tA (n + 1) := h1.1
      _ < S.tOne (n + 1) := h1.2.1
      _ < S.tB (n + 1) := h1.2.2.1
      _ = S.tIn (n + 1 + 1) := h1.2.2.2.1
  have hT : S.tB n < S.Tstar := (hstage n hn).2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := h W A C P B ε N1 k S hH θ p fθ u fu hassembled
  obtain ⟨-, hDu, -, hcurl⟩ := h7 (n + 1) (by omega) (S.tB n) ⟨hIn.ge, (hIn ▸ hlt).le⟩ hT
  exact ⟨hDu.differentiableAt, hcurl⟩

end Assembly

end AffineCore
