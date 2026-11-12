/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Structure
import AffineCore.Cascade.Framework.Operators
import AffineCore.Cascade.Construction.Lem56CMeansAux
import AffineCore.Cascade.Construction.Lem56CLevel12Aux
import AffineCore.Cascade.Construction.Lem55Kit

/-!
# Unfolding and regularity of the statement operators, for part C of Lemma 5.6

The helpers of part C of Lemma 5.6 (namespace `SourceMeans`) work with the statement's level
operators. Their defining equations are rewriting lemmas (`Psi`, `Zflat`, `Zq`, `termU1` to
`termU5` and the vorticity fluxes `fluxOmega1`, `fluxOmega2`), the stream functions and corrections
of a smooth `s` periodic family are smooth and `s` periodic, and the stream functions have zero `s`
mean.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.SourceMeans

open AffineCore.CascadeClasses

/-- The statement's stream function is `(N σ)⁻¹ kinv(t)` times the `s` antiderivative. -/
private theorem lem_5_6_C_asm_Psi_def (L : Cascade.LayerCoeffs) (X : P3 → ℝ) :
    Cascade.Psi L X = fun y ↦ (L.N * L.sigma)⁻¹ * (L.kinv y.1 * sAnti X y) := rfl

/-- The stream function of a smooth function is smooth on the slab. -/
theorem lem_5_6_C_asm_Psi_smooth {D : Frame} (L : Cascade.LayerCoeffs) {X : P3 → ℝ}
    (hk : ContDiffOn ℝ ∞ L.kinv D.cdom) (hX : ContDiffOn ℝ ∞ X D.slab) :
    ContDiffOn ℝ ∞ (Cascade.Psi L X) D.slab := by
  rw [lem_5_6_C_asm_Psi_def]
  exact contDiffOn_const.mul
    ((contDiffOn_tlift hk).mul (contDiffOn_sAnti D.isOpen_slab D.sCyl_slab hX))

/-- The stream function of an `s` periodic function is `s` periodic. -/
private theorem lem_5_6_C_asm_Psi_periodic (L : Cascade.LayerCoeffs) {X : P3 → ℝ}
    (hXp : SPeriodic X) :
    SPeriodic (Cascade.Psi L X) := by
  rw [lem_5_6_C_asm_Psi_def]
  intro y
  have h1 : (y + sPer).1 = y.1 := by simp [sPer]
  change (L.N * L.sigma)⁻¹ * (L.kinv (y + sPer).1 * sAnti X (y + sPer)) = _
  rw [h1, sAnti_periodic hXp y]

/-- The stream function of a smooth `s` periodic function has zero `s` mean on the slab. -/
private theorem lem_5_6_C_asm_Psi_mean_zero {D : Frame} (L : Cascade.LayerCoeffs) {X : P3 → ℝ}
    (hX : ContDiffOn ℝ ∞ X D.slab) (hXp : SPeriodic X) {x : P3} (hx : x ∈ D.slab) :
    smean (Cascade.Psi L X) x = 0 := by
  rw [lem_5_6_C_asm_Psi_def]
  refine lem_5_6_C_smean_sIndep_mul_eq_zero (fun _ _ ↦ rfl) ?_
  exact lem_5_6_C_smean_sIndep_mul_eq_zero (lem_5_6_C_tcoeff_sIndep L.kinv)
    (smean_sAnti D.isOpen_slab D.sCyl_slab hX hXp hx)

/-- The stream functions of a family with smooth vorticities are smooth on the slab. -/
theorem lem_5_6_C_asm_PsiLv_smooth {D : Frame} (L : Cascade.LayerCoeffs) {Y : ℕ → Cascade.LevelPair}
    (hk : ContDiffOn ℝ ∞ L.kinv D.cdom) (hW : ∀ j, ContDiffOn ℝ ∞ (Cascade.lvW Y j) D.slab)
    (i : ℕ) : ContDiffOn ℝ ∞ (Cascade.PsiLv L Y i) D.slab :=
  lem_5_6_C_asm_Psi_smooth L hk (hW i)

/-- The stream functions of a family with `s` periodic vorticities are `s` periodic. -/
theorem lem_5_6_C_asm_PsiLv_periodic (L : Cascade.LayerCoeffs) {Y : ℕ → Cascade.LevelPair}
    (hWp : ∀ j, SPeriodic (Cascade.lvW Y j)) (i : ℕ) : SPeriodic (Cascade.PsiLv L Y i) :=
  lem_5_6_C_asm_Psi_periodic L (hWp i)

/-- The stream functions of a family with smooth `s` periodic vorticities have zero `s` mean. -/
theorem lem_5_6_C_asm_PsiLv_mean_zero {D : Frame} (L : Cascade.LayerCoeffs)
    {Y : ℕ → Cascade.LevelPair} (hW : ∀ j, ContDiffOn ℝ ∞ (Cascade.lvW Y j) D.slab)
    (hWp : ∀ j, SPeriodic (Cascade.lvW Y j)) (i : ℕ) {x : P3} (hx : x ∈ D.slab) :
    smean (Cascade.PsiLv L Y i) x = 0 :=
  lem_5_6_C_asm_Psi_mean_zero L (hW i) (hWp i) hx

/-- `Zflat` vanishes at level 0. -/
theorem lem_5_6_C_asm_Zflat_zero (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair) :
    Cascade.Zflat L Y 0 = fun _ ↦ 0 := by rfl

/-- `Zflat` at level 1 is `N D1 cp Ψ_0`. -/
theorem lem_5_6_C_asm_Zflat_one (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair) :
    Cascade.Zflat L Y 1 = fun x ↦ L.N * D1 L.cp (Cascade.PsiLv L Y 0) x := by rfl

/-- `Zflat` at level `q + 2` is `N D1 cp Ψ_(q+1) + DeltaM Cm Ψ_q`. -/
private theorem lem_5_6_C_asm_Zflat_add_two (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair)
    (q : ℕ) : Cascade.Zflat L Y (q + 2) = fun x ↦
      L.N * D1 L.cp (Cascade.PsiLv L Y (q + 1)) x + DeltaM L.Cm (Cascade.PsiLv L Y q) x := rfl

/-- `Zq` of level `q` is `N² kap ∂_s² Ψ_q + Zflat_q`. -/
theorem lem_5_6_C_asm_Zq_def (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair) (q : ℕ) :
    Cascade.Zq L Y q = fun x ↦ L.N ^ 2 * L.kap x.1
      * dd Ltr.s.vec (dd Ltr.s.vec (Cascade.PsiLv L Y q)) x + Cascade.Zflat L Y q x := by rfl

/-- `termU1` of level `n` is the time derivative of `N D1 cp Ψ_(n-1)`. -/
theorem lem_5_6_C_asm_termU1_def (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair) (n : ℕ) :
    Cascade.termU1 L Y n
      = dd Ltr.t.vec (fun x ↦ L.N * D1 L.cp (Cascade.PsiLv L Y (n - 1)) x) := by rfl

/-- `termU2` vanishes at level 0. -/
theorem lem_5_6_C_asm_termU2_zero (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair) :
    Cascade.termU2 L Y 0 = fun _ ↦ 0 := by rfl

/-- `termU2` vanishes at level 1. -/
theorem lem_5_6_C_asm_termU2_one (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair) :
    Cascade.termU2 L Y 1 = fun _ ↦ 0 := by rfl

/-- `termU2` at level `n + 2` is the time derivative of `DeltaM Cm Ψ_n`. -/
theorem lem_5_6_C_asm_termU2_add_two (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair)
    (n : ℕ) : Cascade.termU2 L Y (n + 2) = dd Ltr.t.vec (DeltaM L.Cm (Cascade.PsiLv L Y n)) :=
  by rfl

/-- `termU3` of level `n` is minus the derivative of `V_(n-1)` along the coefficients `e1t`. -/
theorem lem_5_6_C_asm_termU3_def (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair) (n : ℕ) :
    Cascade.termU3 L Y n = fun x ↦ -(L.e1t 0 x.1 * dd (Ltr.a 0).vec (Cascade.lvV Y (n - 1)) x
      + L.e1t 1 x.1 * dd (Ltr.a 1).vec (Cascade.lvV Y (n - 1)) x) := by rfl

/-- `termU4` of level `n` is `N ∑_(i < n) Js p Ψ_i Zq_(n-1-i)`. -/
theorem lem_5_6_C_asm_termU4_def (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair) (n : ℕ) :
    Cascade.termU4 L Y n = fun x ↦
      L.N * ∑ i ∈ Finset.range n, Js L.p (Cascade.PsiLv L Y i) (Cascade.Zq L Y (n - 1 - i)) x :=
  by rfl

/-- `termU5` of level `n` is `∑_(i < n-1) brA Ψ_i Zq_(n-2-i)`. -/
theorem lem_5_6_C_asm_termU5_def (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair) (n : ℕ) :
    Cascade.termU5 L Y n = fun x ↦
      ∑ i ∈ Finset.range (n - 1), brA (Cascade.PsiLv L Y i) (Cascade.Zq L Y (n - 2 - i)) x :=
  by rfl

/-- The fast flux of level `n` is `∑_(i < n)` of the `s` mean of `∂_s Ψ_i Zflat_(n-1-i)`. -/
theorem lem_5_6_C_asm_fluxOmega1_def (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair)
    (n : ℕ) :
    Cascade.fluxOmega1 L Y n = fun x ↦ ∑ i ∈ Finset.range n,
      smean (fun y ↦ dd Ltr.s.vec (Cascade.PsiLv L Y i) y * Cascade.Zflat L Y (n - 1 - i) y) x :=
  by rfl

/-- The first component of the slow flux of level `n`. -/
theorem lem_5_6_C_asm_fluxOmega2_zero (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair)
    (n : ℕ) :
    Cascade.fluxOmega2 L Y n 0 = fun x ↦ ∑ i ∈ Finset.range (n - 1),
      smean (fun y ↦ Cascade.Zflat L Y (n - 2 - i) y
        * -dd (Ltr.a 1).vec (Cascade.PsiLv L Y i) y) x := by rfl

/-- The second component of the slow flux of level `n`. -/
theorem lem_5_6_C_asm_fluxOmega2_one (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair)
    (n : ℕ) :
    Cascade.fluxOmega2 L Y n 1 = fun x ↦ ∑ i ∈ Finset.range (n - 1),
      smean (fun y ↦ Cascade.Zflat L Y (n - 2 - i) y
        * dd (Ltr.a 0).vec (Cascade.PsiLv L Y i) y) x := by rfl

/-- `DeltaM Cm` of an `s` periodic function is `s` periodic. -/
theorem lem_5_6_C_asm_DeltaM_periodic (Cm : Fin 2 → Fin 2 → ℝ → ℝ) {Ψ : P3 → ℝ}
    (hΨ : SPeriodic Ψ) : SPeriodic (DeltaM Cm Ψ) := by
  intro y
  have ht : (y + sPer).1 = y.1 := by simp [sPer]
  have hk : ∀ k l, dd (Ltr.a k).vec (dd (Ltr.a l).vec Ψ) (y + sPer)
      = dd (Ltr.a k).vec (dd (Ltr.a l).vec Ψ) y := fun k l ↦ ((hΨ.dd _).dd _) y
  simp only [DeltaM, ht, hk]

/-- The flat corrections of a family with smooth vorticities are smooth on the slab. -/
theorem lem_5_6_C_asm_Zflat_smooth {D : Frame} (L : Cascade.LayerCoeffs)
    {Y : ℕ → Cascade.LevelPair} (hk : ContDiffOn ℝ ∞ L.kinv D.cdom)
    (hcp : ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom) (hCm : ∀ k l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom)
    (hW : ∀ j, ContDiffOn ℝ ∞ (Cascade.lvW Y j) D.slab) :
    ∀ q, ContDiffOn ℝ ∞ (Cascade.Zflat L Y q) D.slab
  | 0 => by rw [lem_5_6_C_asm_Zflat_zero]; exact contDiffOn_const
  | 1 => by
    rw [lem_5_6_C_asm_Zflat_one]
    exact contDiffOn_const.mul
      (GradedSumCalculus.contDiffOn_D1 hcp (lem_5_6_C_asm_PsiLv_smooth L hk hW _))
  | q + 2 => by
    rw [lem_5_6_C_asm_Zflat_add_two]
    exact (contDiffOn_const.mul
      (GradedSumCalculus.contDiffOn_D1 hcp (lem_5_6_C_asm_PsiLv_smooth L hk hW _))).add
      (GradedSumCalculus.contDiffOn_DeltaM hCm (lem_5_6_C_asm_PsiLv_smooth L hk hW _))

/-- The flat corrections of a family with `s` periodic vorticities are `s` periodic. -/
private theorem lem_5_6_C_asm_Zflat_periodic (L : Cascade.LayerCoeffs) {Y : ℕ → Cascade.LevelPair}
    (hWp : ∀ j, SPeriodic (Cascade.lvW Y j)) :
    ∀ q, SPeriodic (Cascade.Zflat L Y q)
  | 0 => by rw [lem_5_6_C_asm_Zflat_zero]; exact SPeriodic.const 0
  | 1 => by
    rw [lem_5_6_C_asm_Zflat_one]
    exact lem_5_6_C_sPeriodic_tcoeff_mul (fun _ ↦ L.N)
      (lem_5_6_C_lvl_D1_periodic L.cp (lem_5_6_C_asm_PsiLv_periodic L hWp _))
  | q + 2 => by
    rw [lem_5_6_C_asm_Zflat_add_two]
    exact (lem_5_6_C_sPeriodic_tcoeff_mul (fun _ ↦ L.N)
      (lem_5_6_C_lvl_D1_periodic L.cp (lem_5_6_C_asm_PsiLv_periodic L hWp _))).add
      (lem_5_6_C_asm_DeltaM_periodic L.Cm (lem_5_6_C_asm_PsiLv_periodic L hWp _))

/-- The corrections `Zq` of a family with smooth vorticities are smooth on the slab. -/
theorem lem_5_6_C_asm_Zq_smooth {D : Frame} (L : Cascade.LayerCoeffs)
    {Y : ℕ → Cascade.LevelPair} (hk : ContDiffOn ℝ ∞ L.kinv D.cdom)
    (hkap : ContDiffOn ℝ ∞ L.kap D.cdom) (hcp : ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom)
    (hCm : ∀ k l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom)
    (hW : ∀ j, ContDiffOn ℝ ∞ (Cascade.lvW Y j) D.slab) (q : ℕ) :
    ContDiffOn ℝ ∞ (Cascade.Zq L Y q) D.slab := by
  have hU := D.isOpen_slab
  rw [lem_5_6_C_asm_Zq_def]
  exact ((contDiffOn_const.mul (contDiffOn_tlift hkap)).mul (contDiffOn_dd hU
    (contDiffOn_dd hU (lem_5_6_C_asm_PsiLv_smooth L hk hW q) _) _)).add
    (lem_5_6_C_asm_Zflat_smooth L hk hcp hCm hW q)

/-- The corrections `Zq` of a family with `s` periodic vorticities are `s` periodic. -/
theorem lem_5_6_C_asm_Zq_periodic (L : Cascade.LayerCoeffs) {Y : ℕ → Cascade.LevelPair}
    (hWp : ∀ j, SPeriodic (Cascade.lvW Y j)) (q : ℕ) : SPeriodic (Cascade.Zq L Y q) := by
  rw [lem_5_6_C_asm_Zq_def]
  intro y
  have ht : (y + sPer).1 = y.1 := by simp [sPer]
  have h2 := (((lem_5_6_C_asm_PsiLv_periodic L hWp q).dd Ltr.s.vec).dd Ltr.s.vec) y
  have h3 := lem_5_6_C_asm_Zflat_periodic L hWp q y
  simp only [ht, h2, h3]

end AffineCore.Construction.Cascade.SourceMeans
