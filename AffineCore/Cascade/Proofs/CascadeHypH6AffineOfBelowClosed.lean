/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.OwnedOmegaLinear
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The background of layer `m` is affine on its core

Hypothesis H6 of the cascade, in its closed form: during the window of stage `m`, on the core ball
of radius `K ℓ_m`, the base plus the layers below `m` have temperature `⟪G_below, x⟫`, velocity
`D_below x` and vorticity `2ψ' + ∑_{1 ≤ j < m} ρ_j Ω_j`, with a stream function that is `C^3` near
the ball (`CascadeHypH6AffineOfBelowClosed.proof`). The hypotheses are the nesting of the
cores, the exact affine form of the base on the core ball, parts (i) and (ii) of the cascade lemma
for every earlier layer, the polar form of their covectors and the order of the planting times.
-/

public section

noncomputable section
open Real Set InnerProductSpace
open scoped ContDiff Topology

namespace AffineCore.Cascade

open BoussinesqBlowup

namespace CascadeHypH6AffineOfBelowClosed

/-- The rotated gradient of a finite sum of differentiable functions is the sum of the rotated
gradients. -/
private theorem h6aff_perpGrad_sum {ι : Type} (s : Finset ι) (F : ι → R2 → ℝ) (x : R2)
    (h : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    perpGrad (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, perpGrad (F i) x := by
  unfold perpGrad pd
  rw [fderiv_fun_sum h]
  simp only [sum_apply]
  rw [Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_smul, Finset.sum_smul]

/-- The Laplacian of a finite sum of functions that are `C^2` at `x` is the sum of the Laplacians.
-/
private theorem h6aff_laplacian_sum {ι : Type} (s : Finset ι) (F : ι → R2 → ℝ) (x : R2)
    (h : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) x) :
    Laplacian.laplacian (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, Laplacian.laplacian (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun InnerProductSpace.laplacian_const x
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) x := fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hsum : ContDiffAt ℝ 2 (fun y ↦ ∑ i ∈ s, F i y) x := ContDiffAt.sum hs
    have hfun : (fun y ↦ ∑ i ∈ insert a s, F i y) = (F a) + (fun y ↦ ∑ i ∈ s, F i y) := by
      funext y; simp [Finset.sum_insert ha]
    rw [hfun, (h a (Finset.mem_insert_self a s)).laplacian_add hsum, Finset.sum_insert ha, ih hs]

/-- The Laplacian of a sum of two functions that are `C^2` at `x` is the sum of the Laplacians. -/
private theorem h6aff_laplacian_add (f g : R2 → ℝ) (x : R2) (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    Laplacian.laplacian (fun y ↦ f y + g y) x
      = Laplacian.laplacian f x + Laplacian.laplacian g x := by
  rw [show (fun y ↦ f y + g y) = f + g from rfl]
  exact hf.laplacian_add hg

/-- If `ζ = |ζ| u` with `|ζ| > 0`, then the unit vector `ζ / |ζ|` is `u`. -/
private theorem h6aff_unit_of_polar {ζ u : R2} (hpos : 0 < ‖ζ‖) (h : ζ = ‖ζ‖ • u) :
    ‖ζ‖⁻¹ • ζ = u := by
  have h1 : ‖ζ‖⁻¹ • ζ = ‖ζ‖⁻¹ • (‖ζ‖ • u) := by rw [← h]
  rw [h1, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- If `ζ = |ζ| u`, then `⟪ζ, x⟫ = |ζ| ⟪u, x⟫`. -/
private theorem h6aff_inner_of_polar {ζ u : R2} (h : ζ = ‖ζ‖ • u) (x : R2) :
    inner ℝ ζ x = ‖ζ‖ * inner ℝ u x := by
  have := congrArg (fun v : R2 ↦ inner ℝ v x) h
  simp only [real_inner_smul_left] at this
  exact this

end CascadeHypH6AffineOfBelowClosed

open Cascade.CascadeHypH6AffineOfBelowClosed in
/-- Hypothesis H6 for layer `m`. Given the nesting of the cores, the exact affine form of the base
on the ball of radius `K ℓ_m`, parts (i) (regularity) and (ii) (exactness) of the cascade lemma for
every layer `j < m`, the polar form `ζ_j = |ζ_j| ê_j` of their covectors and `t_in(j) ≤ t_in(m)`,
the base plus the layers `j < m` satisfy `CascadeHypH6Affine` on that ball. -/
theorem CascadeHypH6AffineOfBelowClosed.proof : CascadeHypH6AffineOfBelowClosed := by
  intro P N1 k S m K Θbase Ψbase Ls Ys hnest hbase hlay hpolar htin htin1 t ht
  obtain ⟨O, hO, hballO, hΨb, hΘb, hbeq⟩ := hbase t ht
  have ht0 : t ∈ Ico (0 : ℝ) S.Tstar := ⟨zero_le_one.trans (htin1.trans ht.1), ht.2⟩
  have htj : ∀ j, 1 ≤ j → j < m → t ∈ S.Iwin j :=
    fun j hj hjm ↦ ⟨(htin j hj hjm).trans ht.1, ht.2⟩
  have hθs : ∀ j ∈ Finset.Ico 1 m, ContDiff ℝ ∞ (layerTheta P N1 k S j (Ys j) t) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨hreg, -, -, -⟩ := (hlay j hj.1 hj.2).1
    exact contDiff_time_slice hreg ht0
  have hψs : ∀ j ∈ Finset.Ico 1 m, ContDiff ℝ ∞ (layerPsi P N1 k S j (Ls j) (Ys j) t) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨-, hreg, -, -⟩ := (hlay j hj.1 hj.2).1
    exact contDiff_time_slice hreg ht0
  have hex : ∀ j ∈ Finset.Ico 1 m, ∀ x ∈ Metric.closedBall (0 : R2) (K * ell P N1 m),
      layerTheta P N1 k S j (Ys j) t x
          = S.ramp P N1 k j t * S.Theta j t * (N P N1 j * inner ℝ (S.zeta j t) x) ∧
        perpGrad (layerPsi P N1 k S j (Ls j) (Ys j) t) x
          = (S.ramp P N1 k j t * S.Omega j t * inner ℝ (‖S.zeta j t‖⁻¹ • S.zeta j t) x) •
              Mat2.perp (‖S.zeta j t‖⁻¹ • S.zeta j t) ∧
        Laplacian.laplacian (layerPsi P N1 k S j (Ls j) (Ys j) t) x
          = S.ramp P N1 k j t * S.Omega j t := by
    intro j hj x hx
    rw [Finset.mem_Ico] at hj
    have hxc := (hnest t ht).2.2.2.2.2.1 j hj.1 hj.2 hx
    exact (hlay j hj.1 hj.2).2 t (htj j hj.1 hj.2) x hxc.1 hxc.2
  refine ⟨O, hO, hballO, ?_, ?_, ?_⟩
  · exact hΨb.add (ContDiffOn.sum
      (fun j hj ↦ ((hψs j hj).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn))
  · exact hΘb.add (DifferentiableOn.fun_sum
      (fun j hj ↦ ((hθs j hj).differentiable (by simp)).differentiableOn))
  · intro x hx
    dsimp only
    have hxO : x ∈ O := hballO hx
    obtain ⟨hb1, hb2, hb3⟩ := hbeq x hx
    have hun : ∀ j ∈ Finset.Ico 1 m, ‖S.zeta j t‖⁻¹ • S.zeta j t = S.ehat j t := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact h6aff_unit_of_polar (hpolar j hj.1 hj.2 t ht).1 (hpolar j hj.1 hj.2 t ht).2
    have hin : ∀ j ∈ Finset.Ico 1 m,
        inner ℝ (S.zeta j t) x = ‖S.zeta j t‖ * inner ℝ (S.ehat j t) x := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact h6aff_inner_of_polar (hpolar j hj.1 hj.2 t ht).2 x
    refine ⟨?_, ?_, ?_⟩
    · rw [hb1]
      unfold SkeletonReadout.Gbelow
      rw [inner_neg_left, sum_inner, Finset.range_eq_Ico]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        have hx0 : x = 0 := by
          have : ‖x‖ ≤ K * ell P N1 0 := by simpa using hx
          simp only [ell, mul_zero] at this
          exact norm_le_zero_iff.mp this
        simp [hx0]
      · rw [Finset.sum_eq_sum_Ico_succ_bot hm, real_inner_smul_left]
        have h0 : S.ramp P N1 k 0 t * S.Aamp P N1 0 t = P.A0 := by cas
        rw [h0, neg_add]
        congr 1
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j hj ↦ ?_)
        have hj' := Finset.mem_Ico.mp hj
        have hj0 : j ≠ 0 := by omega
        rw [(hex j hj x hx).1, real_inner_smul_left, hin j hj]
        simp only [SkeletonReadout.Aamp, SkeletonReadout.Pamp, ite_eq_right hj0]
        ring
    · have hdΨ : DifferentiableAt ℝ (Ψbase t) x :=
        (hΨb.differentiableOn (by simp) x hxO).differentiableAt (hO.mem_nhds hxO)
      have hdψ : ∀ j ∈ Finset.Ico 1 m,
          DifferentiableAt ℝ (layerPsi P N1 k S j (Ls j) (Ys j) t) x :=
        fun j hj ↦ ((hψs j hj).differentiable (by simp)) x
      change perpGrad
          (fun y ↦ Ψbase t y + ∑ j ∈ Finset.Ico 1 m, layerPsi P N1 k S j (Ls j) (Ys j) t y) x
          = S.Dbelow P N1 k m t x
      rw [Construction.Cascade.OwnedOmegaLinear.perpGrad_add_58 hdΨ (DifferentiableAt.fun_sum hdψ),
        h6aff_perpGrad_sum _ _ x hdψ, hb2]
      unfold SkeletonReadout.Dbelow
      simp only [add_apply, sum_apply, smul_apply,
        Mat2.outer_apply]
      congr 1
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      rw [(hex j hj x hx).2.1, hun j hj, smul_smul]
    · have hcΨ : ContDiffAt ℝ 2 (Ψbase t) x :=
        (hΨb.contDiffAt (hO.mem_nhds hxO)).of_le (by norm_num)
      have hcψ : ∀ j ∈ Finset.Ico 1 m, ContDiffAt ℝ 2 (layerPsi P N1 k S j (Ls j) (Ys j) t) x :=
        fun j hj ↦ ((hψs j hj).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      change Laplacian.laplacian
          (fun y ↦ Ψbase t y + ∑ j ∈ Finset.Ico 1 m, layerPsi P N1 k S j (Ls j) (Ys j) t y) x = _
      rw [h6aff_laplacian_add _ _ x hcΨ (ContDiffAt.sum hcψ), h6aff_laplacian_sum _ _ x hcψ, hb3]
      congr 1
      exact Finset.sum_congr rfl (fun j hj ↦ (hex j hj x hx).2.2)

end AffineCore.Cascade
