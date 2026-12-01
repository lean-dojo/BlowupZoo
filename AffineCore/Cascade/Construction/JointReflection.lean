/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Planar
public import AffineCore.Cascade.Framework.LevelsParity

/-!
# Shape of the residuals for Lemma 5.8 (a)

Part (a) of Lemma 5.8 needs the shape of the residuals `Planar.Etheta` and `Planar.Eomega` of a
layer. Under the joint reflection `jNegL : (t, s, a) ↦ (t, -s, -a)`, a temperature odd and a stream
function even give an odd temperature residual and an even vorticity residual (`Etheta_jointOdd`,
`Eomega_jointEven`), which in space become oddness and evenness in `x`. A residual of functions that
vanish where `|a| > ℓ` (`OffTube`) vanishes outside the tube (`Eomega_natural_eq_zero`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.JointReflection

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The joint reflection `(t, s, a) ↦ (t, -s, -a)`. -/
@[expose] def jNegL : P3 →L[ℝ] P3 := sNegL.comp aNegL

/-- `jNegL (t, s, a) = (t, -s, -a)`. -/
@[simp] theorem jNegL_apply (x : P3) : jNegL x = (x.1, -x.2.1, -x.2.2) := by rfl

/-- The joint reflection is an involution. -/
private theorem jNegL_jNegL (x : P3) : jNegL (jNegL x) = x := by simp

/-- The joint reflection keeps time. -/
private theorem jNegL_fst (x : P3) : (jNegL x).1 = x.1 := rfl

/-- The joint reflection fixes the time direction. -/
private theorem jNegL_vec_t : jNegL CascadeClasses.Ltr.t.vec = CascadeClasses.Ltr.t.vec := by
  simp [CascadeClasses.Ltr.vec]

/-- The joint reflection reverses the `s` direction. -/
private theorem jNegL_vec_s : jNegL CascadeClasses.Ltr.s.vec = -CascadeClasses.Ltr.s.vec := by
  simp [CascadeClasses.Ltr.vec]

/-- The joint reflection reverses the slow directions. -/
private theorem jNegL_dirA (v : BoussinesqBlowup.R2) : jNegL (CascadeClasses.dirA v) =
    -CascadeClasses.dirA v := by
  simp [CascadeClasses.dirA]

/-- Signs `ε` under `s ↦ -s` and `ε'` under `a ↦ -a` give the sign `ε ε'` under the joint
reflection. -/
theorem joint_of_bi {ε ε' : ℝ} {φ : P3 → ℝ} (hs : HasParity sNegL ε φ) (ha : HasParity aNegL ε' φ) :
    HasParity jNegL (ε * ε') φ := by
  intro x
  change φ (sNegL (aNegL x)) = (ε * ε') • φ x
  rw [hs, ha, smul_smul]

/-- Joint signs multiply under products. -/
private theorem jp_mul {ε ε' : ℝ} {φ ψ : P3 → ℝ} (h : HasParity jNegL ε φ)
    (h' : HasParity jNegL ε' ψ) :
    HasParity jNegL (ε * ε') (fun x ↦ φ x * ψ x) := h.mul h'

/-- A sum of functions with the same joint sign has that sign. -/
private theorem jp_add {ε : ℝ} {φ ψ : P3 → ℝ} (h : HasParity jNegL ε φ) (h' : HasParity jNegL ε ψ) :
    HasParity jNegL ε (fun x ↦ φ x + ψ x) := h.add h'

/-- A difference of functions with the same joint sign has that sign. -/
private theorem jp_sub {ε : ℝ} {φ ψ : P3 → ℝ} (h : HasParity jNegL ε φ) (h' : HasParity jNegL ε ψ) :
    HasParity jNegL ε (fun x ↦ φ x - ψ x) := by
  intro x; simp only [h x, h' x, smul_eq_mul]; ring

/-- Negation keeps the joint sign. -/
private theorem jp_neg {ε : ℝ} {φ : P3 → ℝ} (h : HasParity jNegL ε φ) :
    HasParity jNegL ε (fun x ↦ -φ x) := h.neg'

/-- A constant factor keeps the joint sign. -/
private theorem jp_const_mul {ε : ℝ} {φ : P3 → ℝ} (h : HasParity jNegL ε φ) (c : ℝ) :
    HasParity jNegL ε (fun x ↦ c * φ x) := by
  intro x; simp only [h x, smul_eq_mul]; ring

/-- A function of time is even under the joint reflection. -/
private theorem jp_coef (c : ℝ → ℝ) : HasParity jNegL 1 (fun x : P3 ↦ c x.1) :=
  HasParity.of_t jNegL jNegL_fst c

/-- A factor of time keeps the joint sign. -/
private theorem jp_coef_mul {ε : ℝ} {φ : P3 → ℝ} (c : ℝ → ℝ) (h : HasParity jNegL ε φ) :
    HasParity jNegL ε (fun x ↦ c x.1 * φ x) := by
  have := (jp_coef c).mul h; rwa [one_mul] at this

/-- A sum over `Fin 2` of functions with the same joint sign has that sign. -/
private theorem jp_sum2 {ε : ℝ} {f : Fin 2 → P3 → ℝ} (h : ∀ k, HasParity jNegL ε (f k)) :
    HasParity jNegL ε (fun x ↦ ∑ k : Fin 2, f k x) := by
  intro x; simp only [Fin.sum_univ_two, (h 0) x, (h 1) x, smul_eq_mul]; ring

/-- The time derivative keeps the joint sign. -/
private theorem jp_dT {ε : ℝ} (hε : ε ≠ 0) {Φ : P3 → ℝ} (h : HasParity jNegL ε Φ) :
    HasParity jNegL ε (TwoScale.dT Φ) :=
  h.dd_fixed jNegL_jNegL hε jNegL_vec_t

/-- The `s` derivative reverses the joint sign. -/
private theorem jp_dS {ε : ℝ} (hε : ε ≠ 0) {Φ : P3 → ℝ} (h : HasParity jNegL ε Φ) :
    HasParity jNegL (-ε) (TwoScale.dS Φ) :=
  h.dd_reversed jNegL_jNegL hε jNegL_vec_s

/-- A slow derivative reverses the joint sign. -/
private theorem jp_dA {ε : ℝ} (hε : ε ≠ 0) {Φ : P3 → ℝ} (h : HasParity jNegL ε Φ) (k : Fin 2) :
    HasParity jNegL (-ε) (TwoScale.dA k Φ) :=
  h.dd_reversed jNegL_jNegL hε (jNegL_dirA _)

/-- The derivative along `p⊥` reverses the joint sign. -/
private theorem jp_dperp {ε : ℝ} (hε : ε ≠ 0) {Φ : P3 → ℝ} (h : HasParity jNegL ε Φ)
    (p : BoussinesqBlowup.R2) : HasParity jNegL (-ε) (CascadeClasses.dperp p Φ) :=
  h.dd_reversed jNegL_jNegL hε (jNegL_dirA _)

/-- The Jacobian `Js` has the product of the joint signs. -/
private theorem jp_Js {ε ε' : ℝ} (hε : ε ≠ 0) (hε' : ε' ≠ 0) {Ψ Φ : P3 → ℝ}
    (hΨ : HasParity jNegL ε Ψ) (hΦ : HasParity jNegL ε' Φ) (p : BoussinesqBlowup.R2) :
    HasParity jNegL (ε * ε') (CascadeClasses.Js p Ψ Φ) := by
  have h := jp_sub (jp_mul (jp_dS hε hΨ) (jp_dperp hε' hΦ p))
    (by have := jp_mul (jp_dS hε' hΦ) (jp_dperp hε hΨ p); rwa [mul_comm] at this)
  rw [neg_mul_neg] at h
  exact h

/-- The bracket `brA` has the product of the joint signs. -/
private theorem jp_brA {ε ε' : ℝ} (hε : ε ≠ 0) (hε' : ε' ≠ 0) {Ψ Φ : P3 → ℝ}
    (hΨ : HasParity jNegL ε Ψ) (hΦ : HasParity jNegL ε' Φ) :
    HasParity jNegL (ε * ε') (CascadeClasses.brA Ψ Φ) := by
  have h := jp_add (jp_neg (jp_mul (jp_dA hε hΨ 1) (jp_dA hε' hΦ 0)))
    (jp_mul (jp_dA hε hΨ 0) (jp_dA hε' hΦ 1))
  rw [neg_mul_neg] at h
  exact h

/-- The full bracket `brN` has the product of the joint signs. -/
private theorem jp_brN {ε ε' : ℝ} (hε : ε ≠ 0) (hε' : ε' ≠ 0) {Ψ Φ : P3 → ℝ}
    (hΨ : HasParity jNegL ε Ψ) (hΦ : HasParity jNegL ε' Φ) (N : ℝ) (p : BoussinesqBlowup.R2) :
    HasParity jNegL (ε * ε') (TwoScale.brN N p Ψ Φ) :=
  jp_add (jp_const_mul (jp_Js hε hε' hΨ hΦ p) N) (jp_brA hε hε' hΨ hΦ)

/-- The Laplacian in natural coordinates keeps the joint sign. -/
private theorem jp_DeltaNMAt {ε : ℝ} (hε : ε ≠ 0) {Ψ : P3 → ℝ} (hΨ : HasParity jNegL ε Ψ) (N : ℝ)
    (Minv : ℝ → Mat2) (p : BoussinesqBlowup.R2) :
    HasParity jNegL ε (fun z ↦ TwoScale.DeltaNMAt N (Minv z.1) p Ψ z) := by
  have hεn : -ε ≠ 0 := neg_ne_zero.2 hε
  have hss : HasParity jNegL ε (TwoScale.dS (TwoScale.dS Ψ)) := by
    have := jp_dS hεn (jp_dS hε hΨ); rwa [neg_neg] at this
  have has : ∀ k, HasParity jNegL ε (TwoScale.dA k (TwoScale.dS Ψ)) := fun k ↦ by
    have := jp_dA hεn (jp_dS hε hΨ) k; rwa [neg_neg] at this
  have haa : ∀ k l, HasParity jNegL ε (TwoScale.dA k (TwoScale.dA l Ψ)) := fun k l ↦ by
    have := jp_dA hεn (jp_dA hε hΨ l) k; rwa [neg_neg] at this
  have h1 : HasParity jNegL ε (fun z : P3 ↦ N ^ 2 * TwoScale.kappaOf (Minv z.1) p
      * TwoScale.dS (TwoScale.dS Ψ) z) := by
    have := jp_const_mul (jp_coef_mul (fun t ↦ TwoScale.kappaOf (Minv t) p) hss) (N ^ 2)
    intro x; have e := this x; simp only [smul_eq_mul] at e ⊢; linear_combination e
  have h2 : HasParity jNegL ε (fun z : P3 ↦ N * TwoScale.D1At (Minv z.1) p Ψ z) := by
    have := jp_const_mul (jp_const_mul (jp_sum2 (fun k ↦
      jp_coef_mul (fun t ↦ (TwoScale.metricC (Minv t) p) k) (has k))) 2) N
    intro x; have e := this x
    simp only [TwoScale.D1At, smul_eq_mul] at e ⊢; linear_combination e
  have h3 : HasParity jNegL ε (fun z : P3 ↦ TwoScale.DeltaMAt (Minv z.1) Ψ z) := by
    have := jp_sum2 (fun k ↦ jp_sum2 (fun l ↦
      jp_coef_mul (fun t ↦ (TwoScale.metricC (Minv t) (BoussinesqBlowup.e l)) k) (haa k l)))
    intro x; have e := this x
    simp only [TwoScale.DeltaMAt, smul_eq_mul] at e ⊢; linear_combination e
  intro x
  have e1 := h1 x; have e2 := h2 x; have e3 := h3 x
  simp only [TwoScale.DeltaNMAt, smul_eq_mul] at e1 e2 e3 ⊢
  linear_combination e1 + e2 + e3

/-- For `V` odd and `Ψ` even under the joint reflection, the vorticity residual is even. -/
private theorem Eomega_jointEven {V Ψ : P3 → ℝ} (hV : HasParity jNegL (-1) V)
    (hΨ : HasParity jNegL 1 Ψ) (N : ℝ) (Minv : ℝ → Mat2) (p : BoussinesqBlowup.R2) :
    HasParity jNegL 1 (Planar.Eomega N Minv p V Ψ) := by
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have hm1 : (-1 : ℝ) ≠ 0 := by norm_num
  have hD := jp_DeltaNMAt h1 hΨ N Minv p
  have hT := jp_dT h1 hD
  have hB := jp_brN h1 h1 hΨ hD N p
  have hS : HasParity jNegL 1 (TwoScale.dS V) := by have := jp_dS hm1 hV; rwa [neg_neg] at this
  have hA : ∀ k, HasParity jNegL 1 (TwoScale.dA k V) := fun k ↦ by
    have := jp_dA hm1 hV k; rwa [neg_neg] at this
  have h3 := jp_const_mul (jp_coef_mul (fun t ↦ (TwoScale.covec (Minv t) p) 0) hS) N
  have h4 := jp_sum2 (fun k ↦ jp_coef_mul (fun t ↦ (TwoScale.eTilde (Minv t) 0) k) (hA k))
  intro x
  have eT := hT x; have eB := hB x; have e3 := h3 x; have e4 := h4 x
  simp only [Planar.Eomega, smul_eq_mul, one_mul, jNegL_fst] at eT eB e3 e4 ⊢
  linear_combination eT + eB - e3 - e4

/-- For `V` odd and `Ψ` even under the joint reflection, the temperature residual is odd. -/
private theorem Etheta_jointOdd {V Ψ : P3 → ℝ} (hV : HasParity jNegL (-1) V)
    (hΨ : HasParity jNegL 1 Ψ) (N : ℝ) (M Minv : ℝ → Mat2) (p : BoussinesqBlowup.R2)
    (G : ℝ → BoussinesqBlowup.R2) : HasParity jNegL (-1) (Planar.Etheta N M Minv p G V Ψ) := by
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have hm1 : (-1 : ℝ) ≠ 0 := by norm_num
  have hT := jp_dT hm1 hV
  have hS := jp_dS h1 hΨ
  have hA : ∀ k, HasParity jNegL (-1) (TwoScale.dA k Ψ) := fun k ↦ jp_dA h1 hΨ k
  have hB : HasParity jNegL (-1) (TwoScale.brN N p Ψ V) := by
    have := jp_brN h1 hm1 hΨ hV N p; rwa [one_mul] at this
  have h2 := jp_const_mul (jp_coef_mul
    (fun t ↦ inner ℝ (Mat2.perp (TwoScale.covec (Minv t) p)) (G t)) hS) N
  have h3 := jp_add (jp_neg (jp_mul (hA 1) (jp_coef (fun t ↦ (TwoScale.gTilde (M t) (G t)) 0))))
    (jp_mul (hA 0) (jp_coef (fun t ↦ (TwoScale.gTilde (M t) (G t)) 1)))
  intro x
  have eT := hT x; have eB := hB x; have e2 := h2 x; have e3 := h3 x
  simp only [Planar.Etheta, smul_eq_mul, mul_one, jNegL_fst] at eT eB e2 e3 ⊢
  linear_combination eT + e2 + e3 + eB

/-- A function with joint sign `ε` lifts to a function with `Φ(-x) = ε Φ(x)` in space. -/
private theorem jp_natural_neg {ε : ℝ} {Φ : P3 → ℝ} (h : HasParity jNegL ε Φ) (N : ℝ)
    (ζ : ℝ → BoussinesqBlowup.R2) (Minv : ℝ → Mat2) (t : ℝ) (x : BoussinesqBlowup.R2) :
    CascadeClasses.natural N ζ Minv Φ (t, -x) = ε * CascadeClasses.natural N ζ Minv Φ (t, x) := by
  simp only [CascadeClasses.natural, inner_neg_right, mul_neg, map_neg]
  have h1 := h ((t, N * inner ℝ (ζ t) x, Minv t x) : P3)
  simp only [jNegL_apply, smul_eq_mul] at h1
  exact h1

/-- The lifted vorticity residual is even in `x`. -/
theorem Eomega_natural_even {V Ψ : P3 → ℝ} (hV : HasParity jNegL (-1) V)
    (hΨ : HasParity jNegL 1 Ψ) (N : ℝ) (ζ : ℝ → BoussinesqBlowup.R2) (Minv : ℝ → Mat2)
    (p : BoussinesqBlowup.R2) (t : ℝ) (x : BoussinesqBlowup.R2) :
    CascadeClasses.natural N ζ Minv (Planar.Eomega N Minv p V Ψ) (t, -x)
      = CascadeClasses.natural N ζ Minv (Planar.Eomega N Minv p V Ψ) (t, x) := by
  rw [jp_natural_neg (Eomega_jointEven hV hΨ N Minv p), one_mul]

/-- The lifted temperature residual is odd in `x`. -/
theorem Etheta_natural_odd {V Ψ : P3 → ℝ} (hV : HasParity jNegL (-1) V)
    (hΨ : HasParity jNegL 1 Ψ) (N : ℝ) (ζ : ℝ → BoussinesqBlowup.R2) (M Minv : ℝ → Mat2)
    (p : BoussinesqBlowup.R2) (G : ℝ → BoussinesqBlowup.R2) (t : ℝ) (x : BoussinesqBlowup.R2) :
    CascadeClasses.natural N ζ Minv (Planar.Etheta N M Minv p G V Ψ) (t, -x)
      = -CascadeClasses.natural N ζ Minv (Planar.Etheta N M Minv p G V Ψ) (t, x) := by
  rw [jp_natural_neg (Etheta_jointOdd hV hΨ N M Minv p G), neg_one_mul]

/-- Vanishing for `|a| > ℓ` passes to the time derivative. -/
theorem vo_dT {ℓ : ℝ} {φ : P3 → ℝ} (h : OffTube ℓ φ) : OffTube ℓ (TwoScale.dT φ) := OffTube.dd h _
/-- Vanishing for `|a| > ℓ` passes to the `s` derivative. -/
theorem vo_dS {ℓ : ℝ} {φ : P3 → ℝ} (h : OffTube ℓ φ) : OffTube ℓ (TwoScale.dS φ) := OffTube.dd h _
/-- Vanishing for `|a| > ℓ` passes to slow derivatives. -/
theorem vo_dA {ℓ : ℝ} {φ : P3 → ℝ} (h : OffTube ℓ φ) (k : Fin 2) : OffTube ℓ (TwoScale.dA k φ) :=
  OffTube.dd h _

/-- The full bracket `brN` of two functions that vanish for `|a| > ℓ` vanishes there. -/
theorem vo_brN {ℓ : ℝ} {Ψ Φ : P3 → ℝ} (hΨ : OffTube ℓ Ψ) (hΦ : OffTube ℓ Φ) (N : ℝ)
    (p : BoussinesqBlowup.R2) : OffTube ℓ (TwoScale.brN N p Ψ Φ) := fun z hz ↦ by
  simp only [TwoScale.brN, OffTube.Js hΨ hΦ p z hz, OffTube.brA hΨ Φ z hz, mul_zero, add_zero]

/-- The Laplacian in natural coordinates keeps vanishing for `|a| > ℓ`. -/
theorem vo_DeltaNMAt {ℓ : ℝ} {Ψ : P3 → ℝ} (hΨ : OffTube ℓ Ψ) (N : ℝ) (Minv : ℝ → Mat2)
    (p : BoussinesqBlowup.R2) : OffTube ℓ (fun z ↦ TwoScale.DeltaNMAt N (Minv z.1) p Ψ z) := by
  intro z hz
  have h1 := vo_dS (vo_dS hΨ) z hz
  have h2 : ∀ k, TwoScale.dA k (TwoScale.dS Ψ) z = 0 := fun k ↦ vo_dA (vo_dS hΨ) k z hz
  have h3 : ∀ k l, TwoScale.dA k (TwoScale.dA l Ψ) z = 0 := fun k l ↦ vo_dA (vo_dA hΨ l) k z hz
  simp [TwoScale.DeltaNMAt, TwoScale.D1At, TwoScale.DeltaMAt, h1, h2, h3]

/-- The vorticity residual of functions that vanish for `|a| > ℓ` vanishes there. -/
private theorem Eomega_vanOut {ℓ : ℝ} {V Ψ : P3 → ℝ} (hV : OffTube ℓ V) (hΨ : OffTube ℓ Ψ) (N : ℝ)
    (Minv : ℝ → Mat2) (p : BoussinesqBlowup.R2) : OffTube ℓ (Planar.Eomega N Minv p V Ψ) := by
  intro z hz
  have hD := vo_DeltaNMAt hΨ N Minv p
  have e1 := vo_dT hD z hz
  have e2 := vo_brN hΨ hD N p z hz
  have e3 := vo_dS hV z hz
  have e4 : ∀ k, TwoScale.dA k V z = 0 := fun k ↦ vo_dA hV k z hz
  simp only [Planar.Eomega, e1, e2, e3, e4, mul_zero, zero_add, sub_zero, Finset.sum_const_zero]

/-- The lift of a function that vanishes for `|a| > ℓ` vanishes at points with `|Minv x| > ℓ`. -/
private theorem natural_eq_zero_of_vanOut {ℓ : ℝ} {Φ : P3 → ℝ} (h : OffTube ℓ Φ) (N : ℝ)
    (ζ : ℝ → BoussinesqBlowup.R2) (Minv : ℝ → Mat2) {t : ℝ} {x : BoussinesqBlowup.R2}
    (hx : ℓ < ‖Minv t x‖) : CascadeClasses.natural N ζ Minv Φ (t, x) = 0 :=
  h _ hx

/-- The lifted vorticity residual vanishes at points with `|Minv x| > ℓ`, outside the tube. -/
theorem Eomega_natural_eq_zero {ℓ : ℝ} {V Ψ : P3 → ℝ} (hV : OffTube ℓ V) (hΨ : OffTube ℓ Ψ)
    (N : ℝ) (ζ : ℝ → BoussinesqBlowup.R2) (Minv : ℝ → Mat2) (p : BoussinesqBlowup.R2) {t : ℝ}
    {x : BoussinesqBlowup.R2} (hx : ℓ < ‖Minv t x‖) :
    CascadeClasses.natural N ζ Minv (Planar.Eomega N Minv p V Ψ) (t, x) = 0 :=
  natural_eq_zero_of_vanOut (Eomega_vanOut hV hΨ N Minv p) N ζ Minv hx

end AffineCore.Construction.Cascade.JointReflection
