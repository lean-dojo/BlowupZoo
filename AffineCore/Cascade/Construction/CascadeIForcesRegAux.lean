/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Classes
import Mathlib.Analysis.InnerProductSpace.Calculus

public import AffineCore.Cascade.Construction.NaturalLiftBound
public import AffineCore.Cascade.Statement.LayerFields

/-!
# Smoothness of the layer residuals

The force regularity part of the cascade lemma needs the residuals `Planar.Etheta` and
`Planar.Eomega` of the summed levels to be smooth on the slab. Smoothness passes through the
derivatives of `TwoScale`, the coefficient functions read off smooth flow maps (covector, `kappaOf`,
metric, transported gradient), the Laplacian in natural coordinates and the bracket `brN`
(`cd_Etheta`, `cd_Eomega`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.CascadeIForcesRegAux


/-- A directional derivative of a smooth function is smooth on the slab. -/
private theorem cd_dd (D : CascadeClasses.Frame) {Φ : CascadeClasses.P3 → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ D.slab) (v : CascadeClasses.P3) :
    ContDiffOn ℝ ∞ (CascadeClasses.dd v Φ) D.slab :=
  CascadeClasses.contDiffOn_dd D.isOpen_slab hΦ v

/-- The time derivative of a smooth function is smooth on the slab. -/
private theorem cd_dT (D : CascadeClasses.Frame) {Φ : CascadeClasses.P3 → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ D.slab) : ContDiffOn ℝ ∞ (TwoScale.dT Φ) D.slab := cd_dd D hΦ _

/-- The `s` derivative of a smooth function is smooth on the slab. -/
private theorem cd_dS (D : CascadeClasses.Frame) {Φ : CascadeClasses.P3 → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ D.slab) : ContDiffOn ℝ ∞ (TwoScale.dS Φ) D.slab := cd_dd D hΦ _

/-- A slow derivative of a smooth function is smooth on the slab. -/
private theorem cd_dA (D : CascadeClasses.Frame) {Φ : CascadeClasses.P3 → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ D.slab) (k : Fin 2) : ContDiffOn ℝ ∞ (TwoScale.dA k Φ) D.slab :=
  cd_dd D hΦ _

/-- The derivative along `p⊥` of a smooth function is smooth on the slab. -/
private theorem cd_dperpAt (D : CascadeClasses.Frame) {Φ : CascadeClasses.P3 → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ D.slab) (p : BoussinesqBlowup.R2) :
    ContDiffOn ℝ ∞ (CascadeClasses.dperp p Φ) D.slab := cd_dd D hΦ _

/-- A smooth coefficient of time is smooth on the slab. -/
private theorem cd_tlift (D : CascadeClasses.Frame) {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c D.cdom) :
    ContDiffOn ℝ ∞ (fun z : CascadeClasses.P3 ↦ c z.1) D.slab :=
  CascadeClasses.contDiffOn_tlift (D := D) hc

/-- The entries of a smooth matrix function are smooth. -/
private theorem cd_entry {s : Set ℝ} {A : ℝ → Mat2} (hA : ContDiffOn ℝ ∞ A s)
    (v : BoussinesqBlowup.R2) (k : Fin 2) : ContDiffOn ℝ ∞ (fun t ↦ (A t v) k) s :=
  (EuclideanSpace.proj k : BoussinesqBlowup.R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
    ((ContinuousLinearMap.apply ℝ BoussinesqBlowup.R2 v).contDiff.comp_contDiffOn hA)

/-- The components of a smooth vector function are smooth. -/
theorem cd_proj {s : Set ℝ} {G : ℝ → BoussinesqBlowup.R2} (hG : ContDiffOn ℝ ∞ G s) (k : Fin 2) :
    ContDiffOn ℝ ∞ (fun t ↦ G t k) s :=
  (EuclideanSpace.proj k : BoussinesqBlowup.R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hG

/-- The components of the covector `Aᵀ p` of a smooth `A` are smooth. -/
private theorem cd_covec {s : Set ℝ} {A : ℝ → Mat2} (hA : ContDiffOn ℝ ∞ A s)
    (p : BoussinesqBlowup.R2)
    (i : Fin 2) : ContDiffOn ℝ ∞ (fun t ↦ (TwoScale.covec (A t) p) i) s := by
  have h : (fun t ↦ (TwoScale.covec (A t) p) i)
      = fun t ↦ p 0 * (A t (BoussinesqBlowup.e i)) 0 + p 1 * (A t (BoussinesqBlowup.e i)) 1 := by
    funext t; simp [TwoScale.covec, Mat2.transpose, Mat2.adjoint_coord]
  rw [h]
  exact (contDiffOn_const.mul (cd_entry hA _ 0)).add (contDiffOn_const.mul (cd_entry hA _ 1))

/-- The covector `Aᵀ p` of a smooth `A` is smooth. -/
theorem cd_covecVec {s : Set ℝ} {A : ℝ → Mat2} (hA : ContDiffOn ℝ ∞ A s) (p : BoussinesqBlowup.R2) :
    ContDiffOn ℝ ∞ (fun t ↦ TwoScale.covec (A t) p) s :=
  contDiffOn_euclidean.2 (fun i ↦ cd_covec hA p i)

/-- `kappaOf A p` of a smooth `A` is smooth. -/
private theorem cd_kappaOf {s : Set ℝ} {A : ℝ → Mat2} (hA : ContDiffOn ℝ ∞ A s)
    (p : BoussinesqBlowup.R2) :
    ContDiffOn ℝ ∞ (fun t ↦ TwoScale.kappaOf (A t) p) s := by
  have h : (fun t ↦ TwoScale.kappaOf (A t) p)
      = fun t ↦ (TwoScale.covec (A t) p) 0 ^ 2 + (TwoScale.covec (A t) p) 1 ^ 2 := by
    funext t; simp [TwoScale.kappaOf, BoussinesqBlowup.normSq_coord]
  rw [h]
  exact ((cd_covec hA p 0).pow 2).add ((cd_covec hA p 1).pow 2)

/-- The components of the metric `metricC A v` of a smooth `A` are smooth. -/
private theorem cd_metricC {s : Set ℝ} {A : ℝ → Mat2} (hA : ContDiffOn ℝ ∞ A s)
    (v : BoussinesqBlowup.R2)
    (k : Fin 2) : ContDiffOn ℝ ∞ (fun t ↦ (TwoScale.metricC (A t) v) k) s := by
  have h : (fun t ↦ (TwoScale.metricC (A t) v) k)
      = fun t ↦ (A t (BoussinesqBlowup.e 0)) k * (TwoScale.covec (A t) v) 0
          + (A t (BoussinesqBlowup.e 1)) k * (TwoScale.covec (A t) v) 1 := by
    funext t
    simp only [TwoScale.metricC, TwoScale.covec, ContinuousLinearMap.coe_comp, Function.comp_apply]
    exact NaturalLiftBound.apply_coord (A t) _ k
  rw [h]
  exact ((cd_entry hA _ k).mul (cd_covec hA v 0)).add ((cd_entry hA _ k).mul (cd_covec hA v 1))

/-- The components of the transported gradient `gTilde M G` are smooth for smooth `M` and `G`. -/
private theorem cd_gTilde {s : Set ℝ} {M : ℝ → Mat2} (hM : ContDiffOn ℝ ∞ M s)
    {G : ℝ → BoussinesqBlowup.R2} (hG : ContDiffOn ℝ ∞ G s) (k : Fin 2) :
    ContDiffOn ℝ ∞ (fun t ↦ (TwoScale.gTilde (M t) (G t)) k) s := by
  have h : (fun t ↦ (TwoScale.gTilde (M t) (G t)) k)
      = fun t ↦ G t 0 * (M t (BoussinesqBlowup.e k)) 0 +
        G t 1 * (M t (BoussinesqBlowup.e k)) 1 := by
    funext t; simp [TwoScale.gTilde, Mat2.transpose, Mat2.adjoint_coord]
  rw [h]
  exact ((cd_proj hG 0).mul (cd_entry hM _ 0)).add ((cd_proj hG 1).mul (cd_entry hM _ 1))

/-- A sum of smooth levels is smooth on the slab. -/
private theorem cd_sumUpTo (D : CascadeClasses.Frame) {V : ℕ → CascadeClasses.P3 → ℝ} {J : ℕ}
    (hV : ∀ n ≤ J, ContDiffOn ℝ ∞ (V n) D.slab) :
    ContDiffOn ℝ ∞ (Fields.sumUpTo J V) D.slab := by
  unfold Fields.sumUpTo
  exact ContDiffOn.sum (fun n hn ↦ hV n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)))

/-- The Laplacian in natural coordinates of a smooth function is smooth on the slab for smooth
`Minv`. -/
private theorem cd_DeltaNMAt (D : CascadeClasses.Frame) (N : ℝ) {Minv : ℝ → Mat2}
    (hMinv : ContDiffOn ℝ ∞ Minv D.cdom) (p : BoussinesqBlowup.R2) {Ψ : CascadeClasses.P3 → ℝ}
    (hΨ : ContDiffOn ℝ ∞ Ψ D.slab) :
    ContDiffOn ℝ ∞ (fun z : CascadeClasses.P3 ↦ TwoScale.DeltaNMAt N (Minv z.1) p Ψ z) D.slab := by
  have h1 : ContDiffOn ℝ ∞ (fun z : CascadeClasses.P3 ↦
      N ^ 2 * TwoScale.kappaOf (Minv z.1) p * TwoScale.dS (TwoScale.dS Ψ) z) D.slab :=
    (contDiffOn_const.mul (cd_tlift D (cd_kappaOf hMinv p))).mul (cd_dS D (cd_dS D hΨ))
  have h2 : ContDiffOn ℝ ∞ (fun z : CascadeClasses.P3 ↦ TwoScale.D1At (Minv z.1) p Ψ z)
      D.slab := by
    unfold TwoScale.D1At
    exact contDiffOn_const.mul (ContDiffOn.sum (fun k _ ↦
      (cd_tlift D (cd_metricC hMinv p k)).mul (cd_dA D (cd_dS D hΨ) k)))
  have h3 : ContDiffOn ℝ ∞ (fun z : CascadeClasses.P3 ↦ TwoScale.DeltaMAt (Minv z.1) Ψ z)
      D.slab := by
    unfold TwoScale.DeltaMAt
    exact ContDiffOn.sum (fun k _ ↦ ContDiffOn.sum (fun l _ ↦
      (cd_tlift D (cd_metricC hMinv (BoussinesqBlowup.e l) k)).mul (cd_dA D (cd_dA D hΨ l) k)))
  unfold TwoScale.DeltaNMAt
  exact (h1.add (contDiffOn_const.mul h2)).add h3

/-- The full bracket `brN` of two smooth functions is smooth on the slab. -/
private theorem cd_brN (D : CascadeClasses.Frame) (N : ℝ) (p : BoussinesqBlowup.R2)
    {Ψ Φ : CascadeClasses.P3 → ℝ} (hΨ : ContDiffOn ℝ ∞ Ψ D.slab) (hΦ : ContDiffOn ℝ ∞ Φ D.slab) :
    ContDiffOn ℝ ∞ (TwoScale.brN N p Ψ Φ) D.slab := by
  have hJ : ContDiffOn ℝ ∞ (CascadeClasses.Js p Ψ Φ) D.slab := by
    unfold CascadeClasses.Js
    exact ((cd_dS D hΨ).mul (cd_dperpAt D hΦ p)).sub ((cd_dS D hΦ).mul (cd_dperpAt D hΨ p))
  have hB : ContDiffOn ℝ ∞ (CascadeClasses.brA Ψ Φ) D.slab := by
    unfold CascadeClasses.brA
    exact ((cd_dA D hΨ 1).mul (cd_dA D hΦ 0)).neg.add ((cd_dA D hΨ 0).mul (cd_dA D hΦ 1))
  unfold TwoScale.brN
  exact (contDiffOn_const.mul hJ).add hB

/-- The temperature residual of smooth summed levels is smooth on the slab, for smooth `M`, `Minv`
and gradient below `G`. -/
theorem cd_Etheta (D : CascadeClasses.Frame) (N : ℝ) {M Minv : ℝ → Mat2}
    (hM : ContDiffOn ℝ ∞ M D.cdom) (hMinv : ContDiffOn ℝ ∞ Minv D.cdom) (p : BoussinesqBlowup.R2)
    {G : ℝ → BoussinesqBlowup.R2} (hG : ContDiffOn ℝ ∞ G D.cdom)
    {V Ψ : ℕ → CascadeClasses.P3 → ℝ} {J : ℕ} (hV : ∀ n ≤ J, ContDiffOn ℝ ∞ (V n) D.slab)
    (hΨ : ∀ n ≤ J, ContDiffOn ℝ ∞ (Ψ n) D.slab) :
    ContDiffOn ℝ ∞ (Planar.Etheta N M Minv p G (Fields.sumUpTo J V) (Fields.sumUpTo J Ψ))
      D.slab := by
  have hVs := cd_sumUpTo D hV
  have hΨs := cd_sumUpTo D hΨ
  have hperp : ContDiffOn ℝ ∞ (fun t ↦ Mat2.perp (TwoScale.covec (Minv t) p)) D.cdom := by
    unfold Mat2.perp
    exact ((cd_covec hMinv p 1).neg.smul contDiffOn_const).add
      ((cd_covec hMinv p 0).smul contDiffOn_const)
  have hc1 : ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (Mat2.perp (TwoScale.covec (Minv t) p)) (G t))
      D.cdom := hperp.inner ℝ hG
  have hmid : ContDiffOn ℝ ∞ (fun z : CascadeClasses.P3 ↦
      -(TwoScale.dA 1 (Fields.sumUpTo J Ψ) z) * (TwoScale.gTilde (M z.1) (G z.1)) 0
        + TwoScale.dA 0 (Fields.sumUpTo J Ψ) z * (TwoScale.gTilde (M z.1) (G z.1)) 1) D.slab :=
    ((cd_dA D hΨs 1).neg.mul (cd_tlift D (cd_gTilde hM hG 0))).add
      ((cd_dA D hΨs 0).mul (cd_tlift D (cd_gTilde hM hG 1)))
  unfold Planar.Etheta
  exact (((cd_dT D hVs).add ((contDiffOn_const.mul (cd_tlift D hc1)).mul (cd_dS D hΨs))).add
    hmid).add (cd_brN D N p hΨs hVs)

/-- The vorticity residual of smooth summed levels is smooth on the slab, for smooth `Minv`. -/
theorem cd_Eomega (D : CascadeClasses.Frame) (N : ℝ) {Minv : ℝ → Mat2}
    (hMinv : ContDiffOn ℝ ∞ Minv D.cdom) (p : BoussinesqBlowup.R2)
    {V Ψ : ℕ → CascadeClasses.P3 → ℝ} {J : ℕ} (hV : ∀ n ≤ J, ContDiffOn ℝ ∞ (V n) D.slab)
    (hΨ : ∀ n ≤ J, ContDiffOn ℝ ∞ (Ψ n) D.slab) :
    ContDiffOn ℝ ∞ (Planar.Eomega N Minv p (Fields.sumUpTo J V) (Fields.sumUpTo J Ψ))
      D.slab := by
  have hVs := cd_sumUpTo D hV
  have hΨs := cd_sumUpTo D hΨ
  have hΔ := cd_DeltaNMAt D N hMinv p hΨs
  have hlast : ContDiffOn ℝ ∞ (fun z : CascadeClasses.P3 ↦
      ∑ k : Fin 2, (TwoScale.eTilde (Minv z.1) 0) k * TwoScale.dA k (Fields.sumUpTo J V) z)
      D.slab := by
    unfold TwoScale.eTilde
    exact ContDiffOn.sum (fun k _ ↦ (cd_tlift D (cd_entry hMinv _ k)).mul (cd_dA D hVs k))
  unfold Planar.Eomega
  exact (((cd_dT D hΔ).add (cd_brN D N p hΨs hΔ)).sub
    ((contDiffOn_const.mul (cd_tlift D (cd_covec hMinv p 0))).mul (cd_dS D hVs))).sub hlast

end AffineCore.Construction.Cascade.CascadeIForcesRegAux
