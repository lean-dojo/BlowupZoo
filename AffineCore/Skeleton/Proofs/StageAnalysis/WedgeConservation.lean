/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Proofs.StageAnalysis.CovectorTransport

public import AffineCore.Skeleton.Statement.StageAnalysis.Identities
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Framework.ODE.Linear

/-!
# Lemma 4.1 (v): the conserved wedge

We prove `WedgeConservationStatement`: the wedge `ζ_{m-1} ∧ ζ_m` of two consecutive covectors is
conserved, and if layer `m - 1` is flat at planting then
`e^{ρ_{m-1} + ρ_m} sin ϑ_m = sin s_m e^{ρ_{m-1}(t_in)}`. The key step is that a trace free strain
and a shear along the older covector leave the wedge unchanged (`key`).
-/

public section

noncomputable section

open Set Filter Topology
open BoussinesqBlowup BoussinesqBlowup.Tower

namespace AffineCore
namespace StageAnalysis

namespace WedgeConservationStatement

/-- The strain below is trace free. -/
private theorem tr_Dbelow (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (t : ℝ) : tr2 (S.Dbelow P N1 k m t) = 0 := by
  rw [← Mat2.tr_eq_tr2]
  unfold SkeletonReadout.Dbelow
  rw [Mat2.tr_add, Mat2.tr_smul, Mat2.tr_rotGen, mul_zero, zero_add,
    Mat2.tr_sum]
  refine Finset.sum_eq_zero (fun i _ ↦ ?_)
  rw [Mat2.tr_smul, Mat2.tr_outer_perp, mul_zero]

/-- The strain below layer `j + 1` is that below layer `j` plus the shear `ρ_j Ω_j ê_j^⊥ ⊗ ê_j` of
layer `j`. -/
private theorem Dbelow_succ (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    S.Dbelow P N1 k (j + 1) t = S.Dbelow P N1 k j t +
      (S.ramp P N1 k j t * S.Omega j t) • Mat2.outer (Mat2.perp (S.ehat j t)) (S.ehat j t) := by
  unfold SkeletonReadout.Dbelow
  rw [Finset.sum_Ico_succ_top hj, add_assoc]

/-- The adjoint of `a ⊗ b` maps `v` to `⟨a, v⟩ b`. -/
private theorem adjoint_outer_apply (a b v : R2) :
    ContinuousLinearMap.adjoint (Mat2.outer a b) v = (inner ℝ a v) • b := by
  rw [show Mat2.outer a b = InnerProductSpace.rankOne ℝ a b from rfl,
    InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply]

/-- The wedge of two multiples of the same vector vanishes. -/
private theorem det2_smul_smul (r s : ℝ) (u : R2) : det2 (r • u) (s • u) = 0 := by
  unfold det2
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- Bilinear expansion of the wedge used in the derivative of `ζ_{m-1} ∧ ζ_m`. -/
private theorem det2_expand (X v Y Z w : R2) (c : ℝ) :
    det2 (-X) w + det2 v (-(Y + c • Z)) = -(det2 X w + det2 v Y) - c * det2 v Z := by
  unfold det2
  simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- For a trace free `D` the derivative of the wedge vanishes: with `ζ_{m-1} = r u` transported by
`D` and `ζ_m` by `D + c u^⊥ ⊗ u`, the two terms cancel. -/
private theorem key (D : Mat2) (c r : ℝ) (u w : R2) (htr : tr2 D = 0) :
    det2 (-(ContinuousLinearMap.adjoint D (r • u))) w +
      det2 (r • u) (-(ContinuousLinearMap.adjoint
        (D + c • Mat2.outer (Mat2.perp u) u) w)) = 0 := by
  have hsplit : ContinuousLinearMap.adjoint (D + c • Mat2.outer (Mat2.perp u) u) w =
      ContinuousLinearMap.adjoint D w +
        c • ContinuousLinearMap.adjoint (Mat2.outer (Mat2.perp u) u) w := by norm_num
  have htrace := det2_apply_add_det2_apply (ContinuousLinearMap.adjoint D) (r • u) w
  rw [tr2_adjoint, htr, zero_mul] at htrace
  have hpar : det2 (r • u) (ContinuousLinearMap.adjoint (Mat2.outer (Mat2.perp u) u) w) = 0 := by
    rw [adjoint_outer_apply]
    exact det2_smul_smul r _ u
  rw [hsplit, det2_expand, htrace, hpar]
  ring

/-- The wedge of `r e(a)` and `s e(b)` is `-r s sin(b - a)`. -/
private theorem det2_polar (r s a b : ℝ) :
    det2 (r • Mat2.unitAt a) (s • Mat2.unitAt b) = -(r * s * Real.sin (b - a)) := by
  obtain ⟨ha0, ha1⟩ := Mat2.unitAt_coord a
  obtain ⟨hb0, hb1⟩ := Mat2.unitAt_coord b
  unfold det2
  simp only [PiLp.smul_apply, smul_eq_mul, ha0, ha1, hb0, hb1, Real.sin_sub]
  ring

/-- A function with zero derivative on `[a, T)` is constant there. -/
private theorem eq_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {a T : ℝ}
    (hf : ∀ s ∈ Ico a T, HasDerivWithinAt f 0 (Ico a T) s) : ∀ t ∈ Ico a T, f t = f a := by
  intro t ht
  have hcont : ContinuousOn f (Icc a t) := fun s hs ↦
    ((hf s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt.mono
      (Icc_subset_Ico_right ht.2)).mono_of_mem_nhdsWithin (self_mem_nhdsWithin)
  have hder : ∀ s ∈ Ioo a t, HasDerivAt f 0 s := fun s hs ↦
    (hf s ⟨hs.1.le, hs.2.trans ht.2⟩).hasDerivAt (Ico_mem_nhds hs.1 (hs.2.trans ht.2))
  exact ODE.eq_of_hasDerivAt_zero hcont hder t ⟨ht.1, le_rfl⟩

end WedgeConservationStatement

open StageAnalysis.WedgeConservationStatement in
/-- For every readout with the facts of Lemma S, part (v) of Lemma 4.1 holds. Derived from part
(i). -/
theorem WedgeConservationStatement.proof : WedgeConservationStatement := by
  intro W P ε N1 k S hW hP hS m hm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hj : 1 ≤ j := by omega
  simp only [Nat.add_sub_cancel]
  have hbj := hS.b.2.2.1 j hj
  have hbj1 := hS.b.2.2.1 (j + 1) (by omega)
  have hle : S.tIn j ≤ S.tIn (j + 1) := by linarith
  have hsub : S.Iwin (j + 1) ⊆ S.Iwin j := Ico_subset_Ico hle le_rfl
  have htIn : S.tIn (j + 1) ∈ S.Iwin (j + 1) := by
    refine ⟨le_rfl, ?_⟩
    linarith [hbj1.1, hbj1.2.1, hbj1.2.2.1, hbj1.2.2.2.2.1]
  have hi' := CovectorTransportStatement.proof W P ε N1 k S hW hP hS
  have hcj : ∀ t ∈ S.Iwin j, S.zeta j t = ‖S.zeta j t‖ • Mat2.unitAt (S.phi j t) :=
    fun t ht ↦ (hS.zeta_polar hj ht).1
  have hcj1 : ∀ t ∈ S.Iwin (j + 1),
      S.zeta (j + 1) t = ‖S.zeta (j + 1) t‖ • Mat2.unitAt (S.phi (j + 1) t) :=
    fun t ht ↦ (hS.zeta_polar (j := j + 1) (by omega) ht).1
  have hehat : ∀ t, S.ehat j t = Mat2.unitAt (S.phi j t) := fun t ↦ by
    unfold SkeletonReadout.ehat
    rw [ite_eq_right (by omega)]
  have hderiv : ∀ t ∈ S.Iwin (j + 1),
      HasDerivWithinAt (fun s ↦ det2 (S.zeta j s) (S.zeta (j + 1) s)) 0 (S.Iwin (j + 1)) t := by
    intro t ht
    have hz1 := (hi' j hj t (hsub ht)).mono hsub
    have hz2 := hi' (j + 1) (by omega) t ht
    refine (hasDerivWithinAt_det2 hz1 hz2).congr_deriv ?_
    have hpol := hcj t (hsub ht)
    rw [Dbelow_succ S P N1 k hj t, hehat t, hpol]
    exact key _ _ _ _ _ (tr_Dbelow S P N1 k j t)
  have hconst : ∀ t ∈ S.Iwin (j + 1), det2 (S.zeta j t) (S.zeta (j + 1) t) =
      det2 (S.zeta j (S.tIn (j + 1))) (S.zeta (j + 1) (S.tIn (j + 1))) :=
    eq_of_hasDerivWithinAt_zero hderiv
  have hwedge : ∀ ξ η : R2, TwoScale.wedge ξ η = det2 ξ η := fun _ _ ↦ rfl
  refine ⟨fun t ht ↦ by rw [hwedge, hwedge]; exact hconst t ht, ?_⟩
  intro hφ t ht
  have hpos : ∀ i, 1 ≤ i → ∀ s ∈ S.Iwin i, 0 < ‖S.zeta i s‖ := fun i hi1 s hs ↦
    hW.zetaLo_pos.trans_le (hS.zeta_window hi1 hs).1
  have hϑ : S.vartheta (j + 1) t = S.phi (j + 1) t - S.phi j t := by
    unfold SkeletonReadout.vartheta SkeletonReadout.tilt
    rw [Nat.add_sub_cancel, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hexp : Real.exp (S.rho j t + S.rho (j + 1) t) = ‖S.zeta j t‖ * ‖S.zeta (j + 1) t‖ := by
    unfold SkeletonReadout.rho
    rw [Real.exp_add, Real.exp_log (hpos j hj t (hsub ht)),
      Real.exp_log (hpos (j + 1) (by omega) t ht)]
  have hlhs : Real.exp (S.rho j t + S.rho (j + 1) t) * Real.sin (S.vartheta (j + 1) t) =
      -det2 (S.zeta j t) (S.zeta (j + 1) t) := by
    rw [hexp, hϑ]
    conv_rhs => rw [hcj t (hsub ht), hcj1 t ht]
    rw [det2_polar]
    ring
  obtain ⟨hM0, hloopI, -, hp⟩ := hS.loop.1 (j + 1) (by omega)
  have hzeta0 : S.zeta (j + 1) (S.tIn (j + 1)) = Mat2.unitAt (S.sTilt P N1 k (j + 1)) := by
    obtain ⟨-, hz, -, -⟩ := hloopI (S.tIn (j + 1)) htIn
    have hinv := (hS.minv_inverse (j := j + 1) (by omega) htIn).2
    rw [hM0, ContinuousLinearMap.comp_id] at hinv
    rw [hz, hinv, ← hp]
    change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ R2) (S.p (j + 1)) = S.p (j + 1)
    rw [ContinuousLinearMap.adjoint_id]
    rfl
  have hlow0 : S.zeta j (S.tIn (j + 1)) = ‖S.zeta j (S.tIn (j + 1))‖ • Mat2.unitAt 0 := by
    have h := hcj (S.tIn (j + 1)) (hsub htIn)
    rw [hφ] at h
    exact h
  have hup0 : S.zeta (j + 1) (S.tIn (j + 1)) = (1 : ℝ) • Mat2.unitAt (S.sTilt P N1 k (j + 1)) := by
    rw [one_smul, hzeta0]
  rw [hlhs, hconst t ht, hlow0, hup0, det2_polar, sub_zero]
  unfold SkeletonReadout.rho
  rw [Real.exp_log (hpos j hj _ (hsub htIn))]
  ring

end StageAnalysis
end AffineCore
