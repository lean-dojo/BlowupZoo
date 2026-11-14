/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.ModelSize
import PDE.FDeriv.PartialDeriv.Regularity

public import EulerBlowup.Evolution.RawRecipe
import CAS.CEGA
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
import Mathlib.Topology.Sheaves.Init

/-!
# Smoothness and size of the piece velocity

On regular ring data the ring velocity `vMpres` of a piece stays in the regularity package of the
recipe (`reg_vMpres_pkg`): the ring transport operator `TLop`, the ring amplitude coefficients
`aRing`, their partial sum `ARing` and the ring packet velocities form smooth families and vanish
where the amplitude does. Its coefficients have `C^n` size bounds near the node (`reg_vMpres_size`),
from `C^m` bounds on `TLop`, `aRing` and `ARing`. We also take the first steps of the Lipschitz
bound: `TLop` and `aRing` change by explicit multiples of the change in amplitude and phase.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer BoussinesqBlowup.Evolution

/-- The ring transport operator `TLop` of an amplitude vanishing on an open set vanishes there. -/
private theorem reg_vMpres_pkg_s_cyl_7_aux_TLop_zero (rg : RingGeom) (xc : R2) (N : ℝ) (φl : R2 → ℝ)
    (a : R2 → ℂ) {U : Set R2}
    (hU : IsOpen U) (ha : ∀ x ∈ U, a x = 0) : ∀ x ∈ U, Layer.TLop rg xc N φl a x = 0 := by
  intro x hx
  unfold Layer.TLop
  rw [reg_uMpres_pkg_aux_parT_zero N φl a hU ha x hx,
      reg_uMpres_pkg_aux_pdC_zero a hU ha 1 x hx, ha x hx]
  simp

/-- The ring amplitude coefficients `aRing` of a coefficient vanishing on an open set vanish
there. -/
theorem reg_vMpres_pkg_s_cyl_7_aux_aRing_zero (rg : RingGeom) (xc : R2)
    (N : ℝ) (φl : R2 → ℝ)
    (g : R2 → ℝ) {U : Set R2}
    (hU : IsOpen U) (hg : ∀ x ∈ U, g x = 0) :
      ∀ k : ℕ, ∀ x ∈ U, Layer.aRing rg xc N φl g k x = 0 := by
  intro k
  induction k with
  | zero => intro x hx; simp [Layer.aRing, hg x hx]
  | succ k ih =>
    intro x hx
    change Layer.TLop rg xc N φl (Layer.aRing rg xc N φl g k) x /
        ((N ^ 2 * gradSq φl x : ℝ) : ℂ) = 0
    rw [reg_vMpres_pkg_s_cyl_7_aux_TLop_zero rg xc N φl _ hU ih x hx, zero_div]

/-- The ring amplitude coefficients vanish when the phase gradient term `N² |∇φ|²` is zero, by the
convention of the division. -/
theorem reg_vMpres_pkg_s_cyl_7_aux_aRing_deg (rg : RingGeom) (xc : R2) (N : ℝ)
    (φl : R2 → ℝ) (g : R2 → ℝ)
    (hden : ∀ x, N ^ 2 * gradSq φl x = 0) : ∀ k : ℕ, ∀ x, Layer.aRing rg xc N φl g k x = 0 := by
  intro k
  induction k with
  | zero => intro x; simp [Layer.aRing, hden x]
  | succ k ih =>
    intro x
    change Layer.TLop rg xc N φl (Layer.aRing rg xc N φl g k) x /
        ((N ^ 2 * gradSq φl x : ℝ) : ℂ) = 0
    rw [hden x, Complex.ofReal_zero, div_zero]

/-- The partial sum `ARing` vanishes on an open set where the coefficient does. -/
theorem reg_vMpres_pkg_s_cyl_7_aux_ARing_zero (rg : RingGeom) (xc : R2) (N : ℝ) (φl : R2 → ℝ)
    (g : R2 → ℝ) {U : Set R2}
    (hU : IsOpen U) (hg : ∀ x ∈ U, g x = 0) (K : ℕ) :
      ∀ x ∈ U, Layer.ARing rg xc N φl g K x = 0 := by
  intro x hx
  unfold Layer.ARing
  exact Finset.sum_eq_zero fun k _ ↦ reg_vMpres_pkg_s_cyl_7_aux_aRing_zero rg xc N φl g hU hg k x hx

/-- `ARing` vanishes when `N² |∇φ|²` is zero. -/
theorem reg_vMpres_pkg_s_cyl_7_aux_ARing_deg (rg : RingGeom) (xc : R2) (N : ℝ)
    (φl : R2 → ℝ) (g : R2 → ℝ)
    (hden : ∀ x, N ^ 2 * gradSq φl x = 0) (K : ℕ) : ∀ x ∈ (univ : Set R2),
      Layer.ARing rg xc N φl g K x = 0 := by
  intro x _
  unfold Layer.ARing
  exact Finset.sum_eq_zero fun k _ ↦ reg_vMpres_pkg_s_cyl_7_aux_aRing_deg rg xc N φl g hden k x

/-- The rotated gradient vanishes on an open set where the function does. -/
private theorem reg_vMpres_pkg_s_cyl_7_aux_perpGrad_zero (f : R2 → ℝ) {U : Set R2} (hU : IsOpen U)
    (hf : ∀ x ∈ U, f x = 0) :
    ∀ x ∈ U, perpGrad f x = 0 := by
  intro x hx
  have h : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hf
  unfold perpGrad pd
  rw [h.fderiv_eq]
  simp

/-- The two ring packet velocities vanish where `ARing` does. -/
private theorem reg_vMpres_pkg_s_cyl_7_aux_vSC_zero (rg : RingGeom) (xc : R2) (N : ℝ)
    (l : ℕ) (X g : R2 → ℝ)
    (K : ℕ) {U : Set R2}
    (hU : IsOpen U) (hA : ∀ x ∈ U, Layer.ARing rg xc N (phiL l X) g K x = 0) :
    ∀ x ∈ U, Layer.vSRing rg xc N l X g K x = 0 ∧ Layer.vCRing rg xc N l X g K x = 0 := by
  intro x hx
  have hre : ∀ y ∈ U, (fun y ↦ (Layer.ARing rg xc N (phiL l X) g K y).re) y = 0 := fun y hy ↦ by cas
  have him : ∀ y ∈ U, (fun y ↦ (Layer.ARing rg xc N (phiL l X) g K y).im) y = 0 := fun y hy ↦ by cas
  have h1 := reg_vMpres_pkg_s_cyl_7_aux_perpGrad_zero _ hU hre x hx
  have h2 := reg_vMpres_pkg_s_cyl_7_aux_perpGrad_zero _ hU him x hx
  unfold Layer.vSRing Layer.vCRing Layer.vParSRing Layer.vParCRing Layer.vPerpSRing
      Layer.vPerpCRing
  rw [h1, h2, hA x hx]
  simp

/-- The coefficients of `vMpres` vanish on an open set where the amplitudes `ARing` of both slots
do. -/
theorem reg_vMpres_pkg_s_cyl_7_aux_out_zero (rg : RingGeom) (xc : ℝ → R2) (M : ℕ) (X : ℝ → R2 → ℝ)
    (N : ℝ) (P : Analysis.Pres)
    (m : Fin 2) (l : ℕ) (s : Fin 2) (t : ℝ) {U : Set R2} (hU : IsOpen U)
    (hA : ∀ q : Fin 2, ∀ x ∈ U, Layer.ARing rg (xc t) N (phiL l (X t)) (P.g l q t) M x = 0) :
    ∀ x ∈ U, (Layer.vMpres rg xc M X N P m).g l s t x = 0 := by
  intro x hx
  change ∑ q : Fin 2, requad q ((Layer.vSRing rg (xc t) N l (X t) (P.g l q t) M x) m)
      ((Layer.vCRing rg (xc t) N l (X t) (P.g l q t) M x) m) s = 0
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  obtain ⟨h1, h2⟩ := reg_vMpres_pkg_s_cyl_7_aux_vSC_zero rg (xc t) N l (X t) (P.g l q t)
      M hU (hA q) x hx
  rw [h1, h2, PiLp.zero_apply, reg_uFrPres_pkg_aux_requad_zero]

/-- Smooth families of complex functions, by real and imaginary parts, are closed under
subtraction. -/
private theorem reg_vMpres_pkg_s_cyl_7_aux_csub {α : Type*} [TopologicalSpace α]
    {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {A B : α → R2 → ℂ} (hA : SmoothFam Q S (fun p x ↦ (A p x).re) ∧
      SmoothFam Q S (fun p x ↦ (A p x).im))
    (hB : SmoothFam Q S (fun p x ↦ (B p x).re) ∧ SmoothFam Q S (fun p x ↦ (B p x).im)) :
    SmoothFam Q S (fun p x ↦ (A p x - B p x).re) ∧ SmoothFam Q S (fun p x ↦ (A p x - B p x).im) :=
  ⟨reg_bgScalars_fam_aux_congr hS (smoothFam_sub hS hA.1 hB.1) (fun _ _ _ _ ↦ by simp),
    reg_bgScalars_fam_aux_congr hS (smoothFam_sub hS hA.2 hB.2) (fun _ _ _ _ ↦ by simp)⟩

/-- The distance to the axis seen from a continuously moving node is a smooth family. -/
private theorem reg_vMpres_pkg_s_cyl_7_aux_radN {α : Type*} [TopologicalSpace α]
    {Q : Set α} {S : Set R2}
    (hS : IsOpen S) (rg : RingGeom)
    {xc : α → R2} (hxc : ContinuousOn xc Q) : SmoothFam Q S (fun p x ↦ rg.radN (xc p) x) := by
  have hc : ContinuousOn (fun p ↦ rg.r₀ + xc p 1) Q :=
    continuousOn_const.add ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hxc)
  refine reg_bgScalars_fam_aux_congr hS
      (smoothFam_add hS (smoothFam_const S hc) (smoothFam_coord Q S 1))
    (fun p _ x _ ↦ ?_)
  change rg.r₀ + xc p 1 + x 1 = rg.r₀ + (xc p + x) 1
  rw [PiLp.add_apply, add_assoc]

/-- The reciprocal of a nonvanishing smooth family is a smooth family. -/
private theorem reg_vMpres_pkg_s_cyl_7_aux_inv {α : Type*} [TopologicalSpace α]
    {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {r : α → R2 → ℝ} (hr : SmoothFam Q S r) (hr0 : ∀ p ∈ Q, ∀ x ∈ S, r p x ≠ 0) :
    SmoothFam Q S (fun p x ↦ (r p x)⁻¹) :=
  reg_bgScalars_fam_aux_congr hS
    (smoothFam_div hS (smoothFam_const S (c := fun _ ↦ (1 : ℝ)) continuousOn_const) hr hr0)
    (fun _ _ _ _ ↦ by simp)

/-- `TLop` maps smooth families of amplitudes and phases to smooth families, off the axis. -/
private theorem reg_vMpres_pkg_s_cyl_7_aux_TLop {α : Type*} [TopologicalSpace α]
    {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {A : α → R2 → ℂ} (hA : SmoothFam Q S (fun p x ↦ (A p x).re) ∧
      SmoothFam Q S (fun p x ↦ (A p x).im))
    {φ : α → R2 → ℝ} (hφ : SmoothFam Q S φ) (N : ℝ) (rg : RingGeom) {xc : α → R2}
    (hxc : ContinuousOn xc Q)
    (hr0 : ∀ p ∈ Q, ∀ x ∈ S, rg.radN (xc p) x ≠ 0) :
    SmoothFam Q S (fun p x ↦ (Layer.TLop rg (xc p) N (φ p) (A p) x).re) ∧
      SmoothFam Q S (fun p x ↦ (Layer.TLop rg (xc p) N (φ p) (A p) x).im) := by
  have hT := reg_uMpres_pkg_aux_parT hS hA hφ N
  have h1 := reg_uMpres_pkg_aux_pdC hS hA 1
  have hφ1 : SmoothFam Q S (fun p x ↦ pd 1 (φ p) x) := smoothFam_localOp_aux_pd hS hφ 1
  have hinv := reg_vMpres_pkg_s_cyl_7_aux_inv hS (reg_vMpres_pkg_s_cyl_7_aux_radN hS rg hxc) hr0
  have hB := reg_uMpres_pkg_aux_cmul hS (reg_uMpres_pkg_aux_cofReal hinv)
    (reg_uMpres_pkg_aux_cadd hS h1
      (reg_uMpres_pkg_aux_cmul hS
        (reg_uMpres_pkg_aux_cmul hS (reg_uMpres_pkg_aux_cconst Q S (Complex.I * N))
          (reg_uMpres_pkg_aux_cofReal hφ1)) hA))
  have hsub := reg_vMpres_pkg_s_cyl_7_aux_csub hS hT hB
  exact ⟨reg_bgScalars_fam_aux_congr hS hsub.1 (fun _ _ _ _ ↦ rfl),
      reg_bgScalars_fam_aux_congr hS hsub.2 (fun _ _ _ _ ↦ rfl)⟩

/-- The ring amplitude coefficients form smooth families where `N² |∇φ|² ≠ 0`. -/
private theorem reg_vMpres_pkg_s_cyl_7_aux_aRing {α : Type*} [TopologicalSpace α]
    {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {g φ : α → R2 → ℝ} (hg : SmoothFam Q S g) (hφ : SmoothFam Q S φ) (N : ℝ)
    (rg : RingGeom) {xc : α → R2}
    (hxc : ContinuousOn xc Q) (hr0 : ∀ p ∈ Q, ∀ x ∈ S, rg.radN (xc p) x ≠ 0)
    (hden : ∀ p ∈ Q, ∀ x ∈ S, N ^ 2 * gradSq (φ p) x ≠ 0) :
    ∀ k : ℕ, SmoothFam Q S (fun p x ↦ (Layer.aRing rg (xc p) N (φ p) (g p) k x).re) ∧
      SmoothFam Q S (fun p x ↦ (Layer.aRing rg (xc p) N (φ p) (g p) k x).im) := by
  have hφ0 : SmoothFam Q S (fun p x ↦ pd 0 (φ p) x) := smoothFam_localOp_aux_pd hS hφ 0
  have hφ1 : SmoothFam Q S (fun p x ↦ pd 1 (φ p) x) := smoothFam_localOp_aux_pd hS hφ 1
  have hd : SmoothFam Q S (fun p x ↦
      N ^ 2 * (pd 0 (φ p) x * pd 0 (φ p) x + pd 1 (φ p) x * pd 1 (φ p) x)) :=
    smoothFam_mul hS (smoothFam_const S (c := fun _ ↦ N ^ 2) continuousOn_const)
      (smoothFam_add hS (smoothFam_mul hS hφ0 hφ0) (smoothFam_mul hS hφ1 hφ1))
  have hd' : SmoothFam Q S (fun p x ↦ N ^ 2 * gradSq (φ p) x) :=
    reg_bgScalars_fam_aux_congr hS hd (fun _ _ _ _ ↦ by simp [gradSq, sq])
  have hrg : SmoothFam Q S (fun p x ↦ rg.radN (xc p) x * g p x) :=
    smoothFam_mul hS (reg_vMpres_pkg_s_cyl_7_aux_radN hS rg hxc) hg
  intro k
  induction k with
  | zero =>
    have h0 := reg_uMpres_pkg_aux_cdiv hS (reg_uMpres_pkg_aux_cofReal hrg) hd' hden
    exact ⟨reg_bgScalars_fam_aux_congr hS h0.1 (fun _ _ _ _ ↦ rfl),
        reg_bgScalars_fam_aux_congr hS h0.2 (fun _ _ _ _ ↦ rfl)⟩
  | succ k ih =>
    have h1 :=
      reg_uMpres_pkg_aux_cdiv hS (reg_vMpres_pkg_s_cyl_7_aux_TLop hS ih hφ N rg hxc hr0) hd' hden
    exact ⟨reg_bgScalars_fam_aux_congr hS h1.1 (fun _ _ _ _ ↦ rfl),
        reg_bgScalars_fam_aux_congr hS h1.2 (fun _ _ _ _ ↦ rfl)⟩

/-- `ARing` forms a smooth family where `N² |∇φ|² ≠ 0`. -/
private theorem reg_vMpres_pkg_s_cyl_7_aux_ARing {α : Type*} [TopologicalSpace α]
    {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {g φ : α → R2 → ℝ} (hg : SmoothFam Q S g) (hφ : SmoothFam Q S φ) (N : ℝ)
    (rg : RingGeom) {xc : α → R2}
    (hxc : ContinuousOn xc Q) (hr0 : ∀ p ∈ Q, ∀ x ∈ S, rg.radN (xc p) x ≠ 0)
    (hden : ∀ p ∈ Q, ∀ x ∈ S, N ^ 2 * gradSq (φ p) x ≠ 0) (K : ℕ) :
    SmoothFam Q S (fun p x ↦ (Layer.ARing rg (xc p) N (φ p) (g p) K x).re) ∧
      SmoothFam Q S (fun p x ↦ (Layer.ARing rg (xc p) N (φ p) (g p) K x).im) := by
  have h := reg_vMpres_pkg_s_cyl_7_aux_aRing hS hg hφ N rg hxc hr0 hden
  refine ⟨reg_bgScalars_fam_aux_congr hS (smoothFam_sum hS (Finset.range (K + 1))
      (fun k p x ↦ (Layer.aRing rg (xc p) N (φ p) (g p) k x).re) (fun k _ ↦ (h k).1))
        (fun _ _ _ _ ↦ ?_),
    reg_bgScalars_fam_aux_congr hS (smoothFam_sum hS (Finset.range (K + 1))
      (fun k p x ↦ (Layer.aRing rg (xc p) N (φ p) (g p) k x).im) (fun k _ ↦ (h k).2))
        (fun _ _ _ _ ↦ ?_)⟩
  · simp [Layer.ARing, Complex.re_sum]
  · simp [Layer.ARing, Complex.im_sum]

/-- The components of the rotated gradient of a smooth family form smooth families. -/
private theorem reg_vMpres_pkg_s_cyl_7_aux_perp_comp {α : Type*} [TopologicalSpace α] {Q : Set α}
    {S : Set R2} (hS : IsOpen S)
    {f : α → R2 → ℝ} (hf : SmoothFam Q S f) (m : Fin 2) :
      SmoothFam Q S (fun p x ↦ perpGrad (f p) x m) := by
  fin_cases m
  · exact reg_bgScalars_fam_aux_congr hS
        (reg_uMpres_pkg_aux_rneg hS (smoothFam_localOp_aux_pd hS hf 1))
      (fun _ _ _ _ ↦ by simp [perpGrad, e]; rfl)
  · exact reg_bgScalars_fam_aux_congr hS (smoothFam_localOp_aux_pd hS hf 0) (fun _ _ _ _ ↦ by
    simp [perpGrad, e]; rfl)

/-- The components of the ring packet velocity `vCRing` written out. -/
theorem reg_vMpres_pkg_s_cyl_7_aux_vSC_apply (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ)
    (X g : R2 → ℝ) (K : ℕ) (x : R2) (m : Fin 2) :
    (Layer.vSRing rg xc N l X g K x) m =
      (rg.radN xc x)⁻¹ * (N * l * (Layer.ARing rg xc N (phiL l X) g K x).re) * (perpGrad X x) m +
        (rg.radN xc x)⁻¹ * (perpGrad (fun y ↦ (Layer.ARing rg xc N (phiL l X) g K y).im) x) m ∧
    (Layer.vCRing rg xc N l X g K x) m =
      (rg.radN xc x)⁻¹ * (N * l * (Layer.ARing rg xc N (phiL l X) g K x).im) * (perpGrad X x) m +
        -((rg.radN xc x)⁻¹ * (perpGrad (fun y ↦
          (Layer.ARing rg xc N (phiL l X) g K y).re) x) m) := by
  simp only [Layer.vSRing, Layer.vCRing, Layer.vParSRing, Layer.vParCRing, Layer.vPerpSRing,
      Layer.vPerpCRing,
    PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  exact ⟨trivial, trivial⟩

/-- The ring packet velocities form smooth families. -/
private theorem reg_vMpres_pkg_s_cyl_7_aux_vSC {α : Type*} [TopologicalSpace α]
    {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {g X : α → R2 → ℝ} (hg : SmoothFam Q S g) (hX : SmoothFam Q S X) (N : ℝ) (l : ℕ) (rg : RingGeom)
    {xc : α → R2} (hxc : ContinuousOn xc Q) (hr0 : ∀ p ∈ Q, ∀ x ∈ S, rg.radN (xc p) x ≠ 0)
    (hden : ∀ p ∈ Q, ∀ x ∈ S, N ^ 2 * gradSq (phiL l (X p)) x ≠ 0) (K : ℕ) (m : Fin 2) :
    SmoothFam Q S (fun p x ↦ (Layer.vSRing rg (xc p) N l (X p) (g p) K x) m) ∧
      SmoothFam Q S (fun p x ↦ (Layer.vCRing rg (xc p) N l (X p) (g p) K x) m) := by
  have hφ : SmoothFam Q S (fun p ↦ phiL l (X p)) :=
    smoothFam_mul hS (smoothFam_const S (c := fun _ ↦ (l : ℝ)) continuousOn_const) hX
  have hA := reg_vMpres_pkg_s_cyl_7_aux_ARing hS hg hφ N rg hxc hr0 hden K
  have hinv := reg_vMpres_pkg_s_cyl_7_aux_inv hS (reg_vMpres_pkg_s_cyl_7_aux_radN hS rg hxc) hr0
  have hNl : SmoothFam Q S (fun (_ : α) (_ : R2) ↦ N * l) := smoothFam_const S continuousOn_const
  have hpX := reg_vMpres_pkg_s_cyl_7_aux_perp_comp hS hX m
  have hpre := reg_vMpres_pkg_s_cyl_7_aux_perp_comp hS hA.1 m
  have hpim := reg_vMpres_pkg_s_cyl_7_aux_perp_comp hS hA.2 m
  have hS1 :=
    smoothFam_add hS (smoothFam_mul hS (smoothFam_mul hS hinv (smoothFam_mul hS hNl hA.1)) hpX)
    (smoothFam_mul hS hinv hpim)
  have hC1 :=
    smoothFam_sub hS (smoothFam_mul hS (smoothFam_mul hS hinv (smoothFam_mul hS hNl hA.2)) hpX)
    (smoothFam_mul hS hinv hpre)
  refine ⟨reg_bgScalars_fam_aux_congr hS hS1 (fun p _ x _ ↦ ?_),
      reg_bgScalars_fam_aux_congr hS hC1 (fun p _ x _ ↦ ?_)⟩
  · rw [(reg_vMpres_pkg_s_cyl_7_aux_vSC_apply rg (xc p) N l (X p) (g p) K x m).1]
  · rw [(reg_vMpres_pkg_s_cyl_7_aux_vSC_apply rg (xc p) N l (X p) (g p) K x m).2, sub_eq_add_neg]

/-- On regular ring data, the ring approximate velocity `vMpres` of a presentation in the regularity
package is in the package. -/
theorem reg_vMpres_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ) (P : Analysis.Pres)
    (hP : Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) P)
    (m : Fin 2) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Layer.vMpres g B.xc p.M D.X N P m) := by
  have hρr : γ * p.ell < r₀ := h.planar.radii
  have hsub : ∀ t ∈ Icc B.tIn τ, Evolution.Raw.seedSupp Pr p B.toBackground D t ⊆
      closedBall (0 : R2) (γ * p.ell) :=
    seedSupp_subset h.planar
  have hxc : ContinuousOn B.xc (Icc B.tIn τ) := h.xc_cont
  have hr₀ : r₀ ≤ g.R₀ := h.r₀_le
  have hr0 : ∀ t ∈ Icc B.tIn τ, ∀ x ∈ ball (0 : R2) r₀, g.radN (B.xc t) x ≠ 0 := by
    intro t ht x hx
    have hn : ‖B.xc t‖ ≤ g.R₀ / 2 := h.node_ok t ht
    have h1 : |B.xc t 1| ≤ ‖B.xc t‖ := by
      have h := PiLp.norm_apply_le (B.xc t) 1
      rwa [Real.norm_eq_abs] at h
    have h2 : |x 1| ≤ ‖x‖ := by
      have h := PiLp.norm_apply_le x 1
      rwa [Real.norm_eq_abs] at h
    rw [mem_ball, dist_zero_right] at hx
    have hR := g.R₀_le
    have hr := g.r₀_pos
    change g.r₀ + (B.xc t + x) 1 ≠ 0
    rw [PiLp.add_apply]
    have := (abs_le.mp h1).1; have := (abs_le.mp h2).1
    linarith
  refine ⟨fun l s ↦ ?_, fun l s t ht ↦ ?_, fun l hl s t ht x ↦ ?_⟩
  · by_cases hNl : N = 0 ∨ l = 0
    · have hzero : ∀ t x, (Layer.vMpres g B.xc p.M D.X N P m).g l s t x = 0 := by
        intro t x
        refine reg_vMpres_pkg_s_cyl_7_aux_out_zero g B.xc p.M D.X N P m l s t isOpen_univ
            (fun q ↦ ?_) x (mem_univ x)
        refine reg_vMpres_pkg_s_cyl_7_aux_ARing_deg g _ N _ _ (fun y ↦ ?_) p.M
        rcases hNl with hN | hl
        · simp [hN]
        · subst hl
          have : phiL 0 (D.X t) = fun _ ↦ 0 := by funext y; simp [phiL]
          rw [this]
          simp [gradSq, pd]
      exact reg_bgScalars_fam_aux_congr isOpen_univ
        (smoothFam_const univ (c := fun _ : ℝ ↦ (0 : ℝ)) continuousOn_const)
          (fun t _ x _ ↦ (hzero t x).symm)
    · obtain ⟨hN, hl⟩ := not_or.1 hNl
      have hX : SmoothFam (Icc B.tIn τ) univ (fun t x ↦ D.X t x) :=
        smoothFam_polyEval (Icc B.tIn τ) D.Xt h.planar.Xt_cont
      have hX' : SmoothFam (Icc B.tIn τ) (ball (0 : R2) r₀) (fun t x ↦ D.X t x) :=
        hX.mono subset_rfl (subset_univ _)
      have hg : ∀ q : Fin 2, SmoothFam (Icc B.tIn τ) (ball (0 : R2) r₀) (P.g l q) := fun q ↦
        (hP.fam l q).mono subset_rfl (subset_univ _)
      have hden : ∀ t ∈ Icc B.tIn τ, ∀ x ∈ ball (0 : R2) r₀,
          N ^ 2 * gradSq (phiL l (D.X t)) x ≠ 0 := by
        intro t ht x hx
        have hdiff : DifferentiableAt ℝ (D.X t) x :=
          ((Analysis.D3_2_equiv_aux2 (D.Xt t)).differentiable (by simp)).differentiableAt
        have hphi : phiL l (D.X t) = fun y ↦ (l : ℝ) * D.X t y := rfl
        rw [hphi, reg_uMpres_pkg_aux_gradSq_smul _ _ _ hdiff]
        have hc : 0 < gradSq (D.X t) x := h.planar.c_pos.trans_le (h.planar.nondeg t ht x hx)
        have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl
        positivity
      have hpk := fun q : Fin 2 ↦
          reg_vMpres_pkg_s_cyl_7_aux_vSC isOpen_ball (hg q) hX' N l g hxc hr0 hden p.M m
      have hout : SmoothFam (Icc B.tIn τ) (ball (0 : R2) r₀) (fun t x ↦
          (Layer.vMpres g B.xc p.M D.X N P m).g l s t x) :=
        smoothFam_sum isOpen_ball Finset.univ
          (fun q t x ↦ requad q ((Layer.vSRing g (B.xc t) N l (D.X t) (P.g l q t) p.M x) m)
            ((Layer.vCRing g (B.xc t) N l (D.X t) (P.g l q t) p.M x) m) s)
          (fun q _ ↦ reg_uFrPres_pkg_aux_requad isOpen_ball (hpk q).1 (hpk q).2 q s)
      refine smoothFam_univ_of_vanish hρr hout (fun t ht x hx ↦ ?_)
      have hUo : IsOpen (closedBall (0 : R2) (γ * p.ell))ᶜ := isClosed_closedBall.isOpen_compl
      refine reg_vMpres_pkg_s_cyl_7_aux_out_zero g B.xc p.M D.X N P m l s t hUo
          (fun q y hy ↦ ?_) x ?_
      · exact reg_vMpres_pkg_s_cyl_7_aux_ARing_zero g _ N _ _ hUo
          (fun z hz ↦ image_eq_zero_of_notMem_tsupport fun h' ↦
            hz ((hP.supp l q t ht).trans (hsub t ht) h'))
          p.M y hy
      · rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; exact hx
  · have hcl : IsClosed (tsupport (P.g l 0 t) ∪ tsupport (P.g l 1 t)) :=
      (isClosed_tsupport _).union (isClosed_tsupport _)
    have hz := reg_vMpres_pkg_s_cyl_7_aux_out_zero g B.xc p.M D.X N P m l s t
        hcl.isOpen_compl (fun q y hy ↦
      reg_vMpres_pkg_s_cyl_7_aux_ARing_zero g _ N _ _ hcl.isOpen_compl (fun z hz ↦ by
        apply image_eq_zero_of_notMem_tsupport
        intro hz'
        apply hz
        fin_cases q
        · exact Or.inl hz'
        · exact Or.inr hz') p.M y hy)
    refine (closure_minimal (fun x hx ↦ ?_) hcl).trans
        (union_subset (hP.supp l 0 t ht) (hP.supp l 1 t ht))
    by_contra hx'
    exact hx (hz x hx')
  · exact reg_vMpres_pkg_s_cyl_7_aux_out_zero g B.xc p.M D.X N P m l s t isOpen_univ
      (fun q ↦ reg_vMpres_pkg_s_cyl_7_aux_ARing_zero g _ N _ _ isOpen_univ (fun y _ ↦
        hP.clean l hl q t ht y) p.M) x (mem_univ x)

/-- On the disc of radius `r₀ ≤ R₀` around a node, the distance to the axis lies in
`[5 r₀/8, 11 r₀/8]` and `1 / r` is smooth with a `C^m` bound. -/
theorem reg_vMpres_size_s_unq_3_aux_W (g : RingGeom) (r₀ : ℝ) (hr₀ : r₀ ≤ g.R₀) (m : ℕ) :
    ∃ Wb Bw : ℝ, 0 ≤ Wb ∧ 0 ≤ Bw ∧ ∀ xc : R2, g.NodeOK xc →
      ContDiff ℝ ∞ (fun x ↦ g.radN xc x) ∧
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦ g.radN xc x) ≤ ENNReal.ofReal Wb ∧
      (∀ x ∈ ball (0 : R2) r₀, 5 * g.r₀ / 8 ≤ g.radN xc x ∧ g.radN xc x ≤ 11 * g.r₀ / 8) ∧
      ContDiffOn ℝ ∞ (fun x ↦ (g.radN xc x)⁻¹) (ball (0 : R2) r₀) ∧
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦ (g.radN xc x)⁻¹) ≤ ENNReal.ofReal Bw := by
  have hR := g.R₀_pos
  have hr := g.r₀_pos
  have hRr := g.R₀_le
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  obtain ⟨C1, hC10, hC1⟩ :=
    Evolution.cnormOn_sum_monom_le (ι := Fin 2) 1 m r₀ Finset.univ (fun i ↦ 0)
    (fun i ↦ if i = 0 then 0 else 1) (fun i _ ↦ by fin_cases i <;> simp)
  set Wb : ℝ := C1 * (11 * g.r₀ / 8 + 1) with hWbdef
  set lo : ℝ := 5 * g.r₀ / 8 with hlodef
  have hlo : 0 < lo := by positivity
  set Ω : Set (Fin 1 → ℝ) := {y | lo / 2 < y 0} with hΩ_def
  set K : Set (Fin 1 → ℝ) := Set.pi univ (fun _ ↦ Icc lo (max lo (11 * g.r₀ / 8))) with hK_def
  have hΩ : IsOpen Ω := isOpen_lt continuous_const (continuous_apply 0)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKc : Convex ℝ K := convex_pi fun _ _ ↦ convex_Icc _ _
  have hKΩ : K ⊆ Ω := fun y hy ↦ by grind
  have hF : ContDiffOn ℝ ∞ (fun y : Fin 1 → ℝ ↦ (y 0)⁻¹) Ω :=
    (contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 1)).contDiffOn.inv fun y hy ↦ by grind
  obtain ⟨B, Lc, hB, -, H⟩ :=
    Evolution.localOp_bound (fun y : Fin 1 → ℝ ↦ (y 0)⁻¹) hΩ hK hKc hKΩ hF m Wb
  refine ⟨Wb, B, by positivity, hB, fun xc hxc ↦ ?_⟩
  have hxc1 : |xc 1| ≤ g.R₀ / 2 := by
    have h2 : |xc 1| ≤ ‖xc‖ := by have := PiLp.norm_apply_le xc 1; rwa [Real.norm_eq_abs] at this
    exact h2.trans hxc
  have hWfun : (fun x : R2 ↦ g.radN xc x) = fun x ↦ ∑ i : Fin 2,
      (fun i : Fin 2 ↦ if i = 0 then g.r₀ + xc 1 else 1) i * Analysis.monom ((fun _ : Fin 2 ↦ 0) i)
        ((fun i : Fin 2 ↦ if i = 0 then 0 else 1) i) x := by
    funext x
    simp only [Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false, Analysis.monom,
        pow_zero, pow_one, mul_one,
      one_mul]
    change g.rad (xc + x) = _
    change g.r₀ + (xc + x) 1 = _
    rw [PiLp.add_apply]; ring
  have hWs : ContDiff ℝ ∞ (fun x : R2 ↦ g.radN xc x) := by
    have : (fun x : R2 ↦ g.radN xc x) = fun x ↦ (g.r₀ + xc 1) + x 1 := by cas
    rw [this]; exact contDiff_const.add (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hWb : Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦ g.radN xc x) ≤ ENNReal.ofReal Wb := by
    rw [hWfun]
    refine (hC1 _ (11 * g.r₀ / 8 + 1) (by positivity) fun i _ ↦ ?_).trans le_rfl
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ite_true]
      have := abs_le.mp hxc1
      rw [abs_le]; constructor <;> linarith
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false, abs_one]; linarith
  have hWv : ∀ x ∈ ball (0 : R2) r₀, 5 * g.r₀ / 8 ≤ g.radN xc x ∧ g.radN xc x ≤ 11 * g.r₀ / 8 := by
    intro x hx
    rw [mem_ball, dist_zero_right] at hx
    have h1 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at this
    have := abs_le.mp hxc1
    have := abs_le.mp h1
    have e : g.radN xc x = g.r₀ + (xc 1 + x 1) := by
      change g.r₀ + (xc + x) 1 = _; rw [PiLp.add_apply]
    rw [e]; constructor <;> linarith
  have hne : ∀ x ∈ ball (0 : R2) r₀, g.radN xc x ≠ 0 := fun x hx ↦ by linarith [(hWv x hx).1]
  have hinvs : ContDiffOn ℝ ∞ (fun x ↦ (g.radN xc x)⁻¹) (ball (0 : R2) r₀) := hWs.contDiffOn.inv hne
  refine ⟨hWs, hWb, hWv, hinvs, ?_⟩
  have hu := H (ball (0 : R2) r₀) hS (fun _ ↦ fun x ↦ g.radN xc x) (fun _ ↦ fun x ↦ g.radN xc x)
    (fun _ ↦ hWs.contDiffOn) (fun _ ↦ hWs.contDiffOn)
    (fun x hx i _ ↦ ⟨(hWv x hx).1, (hWv x hx).2.trans (le_max_right _ _)⟩)
    (fun x hx i _ ↦ ⟨(hWv x hx).1, (hWv x hx).2.trans (le_max_right _ _)⟩)
    (fun _ ↦ hWb) (fun _ ↦ hWb)
  exact hu.1

/-- `TLop` is the planar `parT` plus the ring term `-(1/r)(∂_r a + i N ∂_r φ a)`, componentwise. -/
private theorem reg_vMpres_size_s_unq_3_aux_TLop_eq {S : Set R2} (hS : IsOpen S) (g : RingGeom)
    (xc : R2) {a : R2 → ℂ}
    (hre : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) S) (him : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) S)
    (N : ℝ) (φ : R2 → ℝ) :
    EqOn (fun x ↦ (Layer.TLop g xc N φ a x).re) (fun x ↦ (Layer.parT N φ a x).re +
      (-1) * ((g.radN xc x)⁻¹ * (pd 1 (fun y ↦ (a y).re) x + (-1) * N * pd 1 φ x * (a x).im))) S ∧
    EqOn (fun x ↦ (Layer.TLop g xc N φ a x).im) (fun x ↦ (Layer.parT N φ a x).im +
      (-1) * ((g.radN xc x)⁻¹ * (pd 1 (fun y ↦ (a y).im) x + 1 * N * pd 1 φ x * (a x).re))) S := by
  have h1 := Evolution.reg_uMpres_size_aux_pdC_re hS hre him (1 : Fin 2)
  constructor
  · intro x hx
    have e1 : (Layer.pdC 1 a x).re = pd 1 (fun y ↦ (a y).re) x := h1.1 hx
    simp only [Layer.TLop, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, e1]
    ring
  · intro x hx
    have e1 : (Layer.pdC 1 a x).im = pd 1 (fun y ↦ (a y).im) x := h1.2 hx
    simp only [Layer.TLop, Complex.sub_im, Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, e1]
    ring

/-- The planar `parT` of smooth amplitude and phase is smooth. -/
private theorem reg_vMpres_size_s_unq_3_aux_parT_smooth {S : Set R2} (hS : IsOpen S) {a : R2 → ℂ}
    (hre : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) S) (him : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) S)
    (N : ℝ) {φ : R2 → ℝ} (hφ : ContDiffOn ℝ ∞ φ S) :
    ContDiffOn ℝ ∞ (fun x ↦ (Layer.parT N φ a x).re) S ∧
    ContDiffOn ℝ ∞ (fun x ↦ (Layer.parT N φ a x).im) S := by
  obtain ⟨heqr, heqi⟩ := Evolution.reg_uMpres_size_aux_parT_eq hS hre him N φ
  have P := fun {f : R2 → ℝ} (hf : ContDiffOn ℝ ∞ f S) (i : Fin 2) ↦
      ContDiffOn.partialDeriv (k := ∞) hf i hS le_rfl
  have hlap : ContDiffOn ℝ ∞ (Layer.lap φ) S := (P (P hφ 0) 0).add (P (P hφ 1) 1)
  refine ⟨ContDiffOn.congr ?_ heqr, ContDiffOn.congr ?_ heqi⟩
  · exact ((((P (P hre 0) 0).add (P (P hre 1) 1)).sub
      (contDiffOn_const.mul (((P hφ 0).mul (P him 0)).add ((P hφ 1).mul (P him 1))))).sub
      ((contDiffOn_const.mul him).mul hlap))
  · exact ((((P (P him 0) 0).add (P (P him 1) 1)).add
      (contDiffOn_const.mul (((P hφ 0).mul (P hre 0)).add ((P hφ 1).mul (P hre 1))))).add
      ((contDiffOn_const.mul hre).mul hlap))

/-- `C^m` bound for the ring term `-(1/r)(∂_r u + σ N ∂_r φ v)`. -/
private theorem reg_vMpres_size_s_unq_3_aux_extra_bound {S : Set R2} (hS : IsOpen S)
    (g : RingGeom) (xc : R2)
    (N : ℝ) {φ : R2 → ℝ} (hφ : ContDiffOn ℝ ∞ φ S)
    (hWs : ContDiffOn ℝ ∞ (fun x ↦ (g.radN xc x)⁻¹) S) (m : ℕ) {α Φb Bw : ℝ}
    (hα : 0 ≤ α) (hΦ : 0 ≤ Φb)
    (hBw : 0 ≤ Bw) (hφb : Analysis.cnormOn S (m + 2) φ ≤ ENNReal.ofReal Φb)
    (hWb : Analysis.cnormOn S m (fun x ↦ (g.radN xc x)⁻¹) ≤ ENNReal.ofReal Bw)
    (u v : R2 → ℝ) (σ : ℝ) (hσ : |σ| = 1) (hu : ContDiffOn ℝ ∞ u S) (hv : ContDiffOn ℝ ∞ v S)
    (hub : Analysis.cnormOn S (m + 2) u ≤ ENNReal.ofReal α)
    (hvb : Analysis.cnormOn S (m + 2) v ≤ ENNReal.ofReal α) :
    ContDiffOn ℝ ∞ (fun x ↦ (-1) * ((g.radN xc x)⁻¹ * (pd 1 u x + σ * N * pd 1 φ x * v x))) S ∧
      Analysis.cnormOn S m (fun x ↦ (-1) * ((g.radN xc x)⁻¹ * (pd 1 u x + σ * N * pd 1 φ x * v x)))
        ≤ ENNReal.ofReal (2 ^ m * Bw * (1 + |N| * (2 ^ m * Φb)) * α) := by
  have hφ1 := ContDiffOn.partialDeriv (k := ∞) hφ 1 hS le_rfl
  have bφ1 : Analysis.cnormOn S m (pd 1 φ) ≤ ENNReal.ofReal Φb :=
    reg_bgScalars_size_aux_pd_le m _ 1
      ((BoussinesqBlowup.Evolution.cnormOn_mono_order (by omega) φ).trans hφb)
  have hu1 := ContDiffOn.partialDeriv (k := ∞) hu 1 hS le_rfl
  have bu1 : Analysis.cnormOn S m (pd 1 u) ≤ ENNReal.ofReal α :=
    reg_bgScalars_size_aux_pd_le m _ 1
      ((BoussinesqBlowup.Evolution.cnormOn_mono_order (by omega) u).trans hub)
  have bv : Analysis.cnormOn S m v ≤ ENNReal.ofReal α :=
    (Evolution.cnormOn_mono_order (by omega) v).trans hvb
  have b2 : Analysis.cnormOn S m (fun x ↦ pd 1 φ x * v x) ≤ ENNReal.ofReal (2 ^ m * Φb * α) :=
    Evolution.cnormOn_mul_le hS hφ1 hv hΦ hα bφ1 bv
  have b3 : Analysis.cnormOn S m (fun x ↦ σ * N * (pd 1 φ x * v x)) ≤
      ENNReal.ofReal (|σ * N| * (2 ^ m * Φb * α)) :=
    Evolution.cnormOn_const_mul_le _ b2
  have hs3 : ContDiffOn ℝ ∞ (fun x ↦ σ * N * (pd 1 φ x * v x)) S :=
    contDiffOn_const.mul (hφ1.mul hv)
  have b4 := Evolution.cnormOn_add_le hS hu1 hs3 hα (by positivity) bu1 b3
  have hs4 : ContDiffOn ℝ ∞ (fun x ↦ pd 1 u x + σ * N * (pd 1 φ x * v x)) S := hu1.add hs3
  have b5 := Evolution.cnormOn_mul_le hS hWs hs4 hBw (by positivity) hWb b4
  have b6 := Evolution.cnormOn_const_mul_le (-1 : ℝ) b5
  have heq : EqOn (fun x ↦ (-1 : ℝ) * ((g.radN xc x)⁻¹ * (pd 1 u x + σ * N * (pd 1 φ x * v x))))
      (fun x ↦ (-1) * ((g.radN xc x)⁻¹ * (pd 1 u x + σ * N * pd 1 φ x * v x))) S :=
        fun x _ ↦ by ring
  refine ⟨(contDiffOn_const.mul (hWs.mul hs4)).congr fun x hx ↦ (heq hx).symm, ?_⟩
  rw [← Evolution.cnormOn_congr hS heq]
  refine b6.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [abs_mul, hσ, one_mul, abs_neg, abs_one, one_mul]; ring

/-- `C^m` bound for `TLop` from bounds on the amplitude, the phase and `1 / r`. -/
theorem reg_vMpres_size_s_unq_3_aux_TLop_bound {S : Set R2} (hS : IsOpen S) (g : RingGeom)
    (xc : R2) {a : R2 → ℂ}
    (hre : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) S) (him : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) S)
    (N : ℝ) {φ : R2 → ℝ} (hφ : ContDiffOn ℝ ∞ φ S)
    (hWs : ContDiffOn ℝ ∞ (fun x ↦ (g.radN xc x)⁻¹) S) (m : ℕ) {α Φb Bw : ℝ}
    (hα : 0 ≤ α) (hΦ : 0 ≤ Φb)
    (hBw : 0 ≤ Bw)
    (hra : Analysis.cnormOn S (m + 2) (fun y ↦ (a y).re) ≤ ENNReal.ofReal α)
    (hia : Analysis.cnormOn S (m + 2) (fun y ↦ (a y).im) ≤ ENNReal.ofReal α)
    (hφb : Analysis.cnormOn S (m + 2) φ ≤ ENNReal.ofReal Φb)
    (hWb : Analysis.cnormOn S m (fun x ↦ (g.radN xc x)⁻¹) ≤ ENNReal.ofReal Bw) :
    (ContDiffOn ℝ ∞ (fun x ↦ (Layer.TLop g xc N φ a x).re) S ∧
      Analysis.cnormOn S m (fun x ↦ (Layer.TLop g xc N φ a x).re) ≤
        ENNReal.ofReal (((2 + 6 * 2 ^ m * |N| * Φb) + 2 ^ m * Bw * (1 + |N| * (2 ^ m * Φb))) * α)) ∧
    (ContDiffOn ℝ ∞ (fun x ↦ (Layer.TLop g xc N φ a x).im) S ∧
      Analysis.cnormOn S m (fun x ↦ (Layer.TLop g xc N φ a x).im) ≤
        ENNReal.ofReal (((2 + 6 * 2 ^ m * |N| * Φb) +
          2 ^ m * Bw * (1 + |N| * (2 ^ m * Φb))) * α)) := by
  obtain ⟨heqr, heqi⟩ := reg_vMpres_size_s_unq_3_aux_TLop_eq hS g xc hre him N φ
  obtain ⟨pre, pim⟩ := Evolution.reg_uMpres_size_aux_parT_bound hS hre him N hφ m hα hΦ hra hia hφb
  obtain ⟨sre, sim⟩ := reg_vMpres_size_s_unq_3_aux_parT_smooth hS hre him N hφ
  obtain ⟨kre_s, kre_b⟩ := reg_vMpres_size_s_unq_3_aux_extra_bound hS g xc N hφ hWs m
      hα hΦ hBw hφb hWb
    (fun y ↦ (a y).re) (fun y ↦ (a y).im) (-1) (by norm_num) hre him hra hia
  obtain ⟨kim_s, kim_b⟩ := reg_vMpres_size_s_unq_3_aux_extra_bound hS g xc N hφ hWs m
      hα hΦ hBw hφb hWb
    (fun y ↦ (a y).im) (fun y ↦ (a y).re) 1 (by norm_num) him hre hia hra
  have hA0 : 0 ≤ (2 + 6 * 2 ^ m * |N| * Φb) * α := by positivity
  have hB0 : 0 ≤ 2 ^ m * Bw * (1 + |N| * (2 ^ m * Φb)) * α := by positivity
  have t_re := Evolution.cnormOn_add_le hS sre kre_s hA0 hB0 pre kre_b
  have t_im := Evolution.cnormOn_add_le hS sim kim_s hA0 hB0 pim kim_b
  have efin : (2 + 6 * 2 ^ m * |N| * Φb) * α + 2 ^ m * Bw * (1 + |N| * (2 ^ m * Φb)) * α =
      ((2 + 6 * 2 ^ m * |N| * Φb) + 2 ^ m * Bw * (1 + |N| * (2 ^ m * Φb))) * α := by ring
  refine ⟨⟨(sre.add kre_s).congr heqr, ?_⟩, ⟨(sim.add kim_s).congr heqi, ?_⟩⟩
  · rw [Evolution.cnormOn_congr hS heqr, ← efin]; exact t_re
  · rw [Evolution.cnormOn_congr hS heqi, ← efin]; exact t_im

/-- `C^m` bounds for the ring amplitude coefficients near the node. -/
theorem reg_vMpres_size_s_unq_3_aux_aRing (g : RingGeom) (r₀ : ℝ)
    (hr₀ : r₀ ≤ g.R₀) (Mdeg : ℕ)
    (N R c : ℝ) (l : ℕ) :
    ∀ k m : ℕ, ∃ A : ℝ, 0 ≤ A ∧
    ∀ (xc : R2) (Xt : Analysis.Poly Mdeg) (gf : R2 → ℝ) (β : ℝ), g.NodeOK xc → 0 ≤ β → ‖Xt‖ ≤ R →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ Layer.gradSq (Analysis.Poly.eval Xt) x) → N ≠ 0 → l ≠ 0 → 0 < c →
      ContDiffOn ℝ ∞ gf (ball (0 : R2) r₀) → Analysis.cnormOn (ball (0 : R2) r₀) (m + 2 * k) gf ≤
        ENNReal.ofReal β →
      (ContDiffOn ℝ ∞ (fun x ↦
        (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf k x).re)
        (ball (0 : R2) r₀) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m
          (fun x ↦ (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf k x).re) ≤
            ENNReal.ofReal (A * β)) ∧
      (ContDiffOn ℝ ∞ (fun x ↦
        (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf k x).im)
        (ball (0 : R2) r₀) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m
          (fun x ↦ (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf k x).im) ≤
            ENNReal.ofReal (A * β)) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  intro k
  induction k with
  | zero =>
    intro m
    obtain ⟨Bi, hBi0, hBi⟩ := Evolution.reg_uMpres_size_aux_inv Mdeg N R c r₀ l m
    obtain ⟨Wb, Bw, hWb0, hBw0, hW⟩ := reg_vMpres_size_s_unq_3_aux_W g r₀ hr₀ m
    refine ⟨2 ^ m * (2 ^ m * Wb * 1) * Bi, by positivity,
        fun xc Xt gf β hxc hβ hXt hnd hN hl hc hg hgb ↦ ?_⟩
    simp only [Nat.mul_zero, Nat.add_zero] at hgb
    obtain ⟨hinvs, hinvb⟩ := hBi Xt hXt hnd hN hl hc
    obtain ⟨hWs, hWbd, -, -, -⟩ := hW xc hxc
    have hre :
        EqOn (fun x ↦ (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf 0 x).re)
        (fun x ↦ (g.radN xc x * gf x) *
          (N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x)⁻¹)
        (ball (0 : R2) r₀) := fun x _ ↦ by
      change (((g.radN xc x * gf x : ℝ) : ℂ) /
          ((N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x : ℝ) : ℂ)).re = _
      rw [Complex.div_ofReal_re, Complex.ofReal_re, div_eq_mul_inv]
    have him :
        EqOn (fun x ↦ (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf 0 x).im)
        (fun _ ↦ (0 : ℝ)) (ball (0 : R2) r₀) := fun x _ ↦ by
      change (((g.radN xc x * gf x : ℝ) : ℂ) /
          ((N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x : ℝ) : ℂ)).im = _
      rw [Complex.div_ofReal_im, Complex.ofReal_im, zero_div]
    have hWg_s : ContDiffOn ℝ ∞ (fun x ↦ g.radN xc x * gf x) (ball (0 : R2) r₀) :=
      hWs.contDiffOn.mul hg
    have hWg_b : Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦ g.radN xc x * gf x) ≤
        ENNReal.ofReal (2 ^ m * Wb * β) :=
      Evolution.cnormOn_mul_le hS hWs.contDiffOn hg hWb0 hβ hWbd hgb
    have h1 := Evolution.cnormOn_mul_le hS hWg_s hinvs (by positivity) hBi0 hWg_b hinvb
    constructor
    · refine ⟨(hWg_s.mul hinvs).congr hre, ?_⟩
      rw [Evolution.cnormOn_congr hS hre]
      exact h1.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
    · refine ⟨contDiffOn_const.congr him, ?_⟩
      rw [Evolution.cnormOn_congr hS him]
      refine (Evolution.cnormOn_const_le _ m 0).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [abs_zero]; positivity
  | succ k ih =>
    intro m
    obtain ⟨A', hA'0, hA'⟩ := ih (m + 2)
    obtain ⟨Φb, hΦ0, hΦ⟩ := Evolution.reg_uMpres_size_aux_phi Mdeg R r₀ l (m + 2)
    obtain ⟨Bi, hBi0, hBi⟩ := Evolution.reg_uMpres_size_aux_inv Mdeg N R c r₀ l m
    obtain ⟨Wb, Bw, hWb0, hBw0, hW⟩ := reg_vMpres_size_s_unq_3_aux_W g r₀ hr₀ m
    refine ⟨2 ^ m * (((2 + 6 * 2 ^ m * |N| * Φb) + 2 ^ m * Bw * (1 + |N| * (2 ^ m * Φb))) * A') *
        Bi, by positivity,
      fun xc Xt gf β hxc hβ hXt hnd hN hl hc hg hgb ↦ ?_⟩
    have hgb' : Analysis.cnormOn (ball (0 : R2) r₀) (m + 2 + 2 * k) gf ≤
        ENNReal.ofReal β := by grind
    obtain ⟨⟨sre, bre⟩, ⟨sim, bim⟩⟩ := hA' xc Xt gf β hxc hβ hXt hnd hN hl hc hg hgb'
    obtain ⟨hφs, hφb⟩ := hΦ Xt hXt
    obtain ⟨hinvs, hinvb⟩ := hBi Xt hXt hnd hN hl hc
    obtain ⟨-, -, -, hWis, hWib⟩ := hW xc hxc
    obtain ⟨⟨tre_s, tre_b⟩, ⟨tim_s, tim_b⟩⟩ :=
      reg_vMpres_size_s_unq_3_aux_TLop_bound hS g xc sre sim N hφs.contDiffOn
      hWis m (by positivity) hΦ0 hBw0 bre bim hφb hWib
    have hre :
        EqOn (fun x ↦
          (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf (k + 1) x).re)
        (fun x ↦ (Layer.TLop g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y)
          (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf k) x).re *
          (N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x)⁻¹) (ball
            (0 : R2) r₀) :=
      fun x _ ↦ by
        change (Layer.TLop g xc N _ _ x / ((N ^ 2 * Layer.gradSq _ x : ℝ) : ℂ)).re = _
        rw [Complex.div_ofReal_re, div_eq_mul_inv]
    have him :
        EqOn (fun x ↦
          (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf (k + 1) x).im)
        (fun x ↦ (Layer.TLop g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y)
          (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf k) x).im *
          (N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x)⁻¹) (ball
            (0 : R2) r₀) :=
      fun x _ ↦ by
        change (Layer.TLop g xc N _ _ x / ((N ^ 2 * Layer.gradSq _ x : ℝ) : ℂ)).im = _
        rw [Complex.div_ofReal_im, div_eq_mul_inv]
    have hfin :
        2 ^ m *
        ((((2 + 6 * 2 ^ m * |N| * Φb) + 2 ^ m * Bw * (1 + |N| * (2 ^ m * Φb))) * (A' * β))) * Bi =
        2 ^ m * (((2 + 6 * 2 ^ m * |N| * Φb) + 2 ^ m * Bw * (1 + |N| * (2 ^ m * Φb))) * A') *
          Bi * β := by ring
    constructor
    · refine ⟨(tre_s.mul hinvs).congr hre, ?_⟩
      rw [Evolution.cnormOn_congr hS hre]
      exact (Evolution.cnormOn_mul_le hS tre_s hinvs (by positivity) hBi0 tre_b hinvb).trans
          (ENNReal.ofReal_le_ofReal hfin.le)
    · refine ⟨(tim_s.mul hinvs).congr him, ?_⟩
      rw [Evolution.cnormOn_congr hS him]
      exact (Evolution.cnormOn_mul_le hS tim_s hinvs (by positivity) hBi0 tim_b hinvb).trans
          (ENNReal.ofReal_le_ofReal hfin.le)

/-- `C^m` bounds for `ARing` near the node. -/
theorem reg_vMpres_size_s_unq_3_aux_ARing (g : RingGeom) (r₀ : ℝ) (hr₀ : r₀ ≤ g.R₀)
    (Mdeg : ℕ) (N R c : ℝ)
    (l Kdeg m : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (xc : R2) (Xt : Analysis.Poly Mdeg) (gf : R2 → ℝ) (β : ℝ), g.NodeOK xc → 0 ≤ β → ‖Xt‖ ≤ R →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ Layer.gradSq (Analysis.Poly.eval Xt) x) → N ≠ 0 → l ≠ 0 → 0 < c →
      ContDiffOn ℝ ∞ gf (ball (0 : R2) r₀) → Analysis.cnormOn (ball (0 : R2) r₀) (m + 2 * Kdeg) gf ≤
        ENNReal.ofReal β →
      (ContDiffOn ℝ ∞ (fun x ↦
        (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf Kdeg x).re)
        (ball (0 : R2) r₀) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m
          (fun x ↦ (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf Kdeg x).re) ≤
            ENNReal.ofReal (A * β)) ∧
      (ContDiffOn ℝ ∞ (fun x ↦
        (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf Kdeg x).im)
        (ball (0 : R2) r₀) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m
          (fun x ↦ (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf Kdeg x).im) ≤
            ENNReal.ofReal (A * β)) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  choose A hA0 hA using reg_vMpres_size_s_unq_3_aux_aRing g r₀ hr₀ Mdeg N R c l
  refine ⟨∑ k ∈ Finset.range (Kdeg + 1), A k m, Finset.sum_nonneg (fun k _ ↦ hA0 k m),
    fun xc Xt gf β hxc hβ hXt hnd hN hl hc hg hgb ↦ ?_⟩
  have hk : ∀ k ∈ Finset.range (Kdeg + 1),
      (ContDiffOn ℝ ∞ (fun x ↦
        (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf k x).re)
        (ball (0 : R2) r₀) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m
          (fun x ↦ (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf k x).re) ≤
            ENNReal.ofReal (A k m * β)) ∧
      (ContDiffOn ℝ ∞ (fun x ↦
        (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf k x).im)
        (ball (0 : R2) r₀) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m
          (fun x ↦ (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf k x).im) ≤
            ENNReal.ofReal (A k m * β)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact hA k m xc Xt gf β hxc hβ hXt hnd hN hl hc hg
        ((Evolution.cnormOn_mono_order (by omega) gf).trans hgb)
  have hre :
      EqOn (fun x ↦ (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf Kdeg x).re)
      (fun x ↦ ∑ k ∈ Finset.range (Kdeg + 1),
        (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf k x).re)
      (ball (0 : R2) r₀) := fun x _ ↦ by simp only [Layer.ARing, Complex.re_sum]
  have him :
      EqOn (fun x ↦ (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf Kdeg x).im)
      (fun x ↦ ∑ k ∈ Finset.range (Kdeg + 1),
        (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf k x).im)
      (ball (0 : R2) r₀) := fun x _ ↦ by simp only [Layer.ARing, Complex.im_sum]
  have hβs : ∀ k ∈ Finset.range (Kdeg + 1), 0 ≤ A k m * β := fun k _ ↦ mul_nonneg (hA0 k m) hβ
  constructor
  · refine ⟨(ContDiffOn.sum fun k hk' ↦ (hk k hk').1.1).congr hre, ?_⟩
    rw [Evolution.cnormOn_congr hS hre, Finset.sum_mul]
    exact Evolution.cnormOn_sum_le hS _ _ (fun k hk' ↦ (hk k hk').1.1) _ hβs
        (fun k hk' ↦ (hk k hk').1.2)
  · refine ⟨(ContDiffOn.sum fun k hk' ↦ (hk k hk').2.1).congr him, ?_⟩
    rw [Evolution.cnormOn_congr hS him, Finset.sum_mul]
    exact Evolution.cnormOn_sum_le hS _ _ (fun k hk' ↦ (hk k hk').2.1) _ hβs
        (fun k hk' ↦ (hk k hk').2.2)

/-- A `C^(m+1)` bound `b` on `f` bounds each component of its rotated gradient by `b` in `C^m`. -/
theorem reg_vMpres_size_s_unq_3_aux_perp {S : Set R2} (hS : IsOpen S) {m : ℕ} {f : R2 → ℝ}
    {b : ℝ}
    (hf : ContDiffOn ℝ ∞ f S) (hfb : Analysis.cnormOn S (m + 1) f ≤ ENNReal.ofReal b) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun x ↦ (perpGrad f x) i) S ∧ Analysis.cnormOn S m (fun x ↦ (perpGrad f x) i) ≤
      ENNReal.ofReal b := by
  have h0 : ∀ x, (perpGrad f x) 0 = -(pd 1 f x) := fun x ↦ by simp [perpGrad, e]
  have h1 : ∀ x, (perpGrad f x) 1 = pd 0 f x := fun x ↦ by simp [perpGrad, e]
  fin_cases i
  · have heq : EqOn (fun x ↦ (perpGrad f x) 0) (fun x ↦ -(pd 1 f x)) S := fun x _ ↦ h0 x
    obtain ⟨hs, hb'⟩ := reg_uFrPres_size_aux_neg
      ⟨(ContDiffOn.partialDeriv (k := ∞) hf 1 hS le_rfl), reg_bgScalars_size_aux_pd_le m f 1 hfb⟩
    exact ⟨hs.congr heq, (Evolution.cnormOn_congr hS heq m).le.trans hb'⟩
  · have heq : EqOn (fun x ↦ (perpGrad f x) 1) (fun x ↦ pd 0 f x) S := fun x _ ↦ h1 x
    exact ⟨(ContDiffOn.partialDeriv (k := ∞) hf 0 hS le_rfl).congr heq,
      (BoussinesqBlowup.Evolution.cnormOn_congr hS heq m).le.trans
        (reg_bgScalars_size_aux_pd_le m f 0 hfb)⟩

/-- `C^m` bounds for the ring packet velocities near the node. -/
theorem reg_vMpres_size_s_unq_3_aux_env (g : RingGeom) (r₀ : ℝ) (hr₀ : r₀ ≤ g.R₀)
    (Mdeg : ℕ) (N R c : ℝ)
    (l Kdeg m : ℕ) : ∃ E : ℝ, 0 ≤ E ∧
    ∀ (xc : R2) (Xt : Analysis.Poly Mdeg) (gf : R2 → ℝ) (β : ℝ), g.NodeOK xc → 0 ≤ β → ‖Xt‖ ≤ R →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ Layer.gradSq (Analysis.Poly.eval Xt) x) → N ≠ 0 → l ≠ 0 → 0 < c →
      ContDiffOn ℝ ∞ gf (ball (0 : R2) r₀) →
      Analysis.cnormOn (ball (0 : R2) r₀) (m + 1 + 2 * Kdeg) gf ≤
        ENNReal.ofReal β →
      ∀ i : Fin 2,
      (ContDiffOn ℝ ∞ (fun x ↦ (Layer.vSRing g xc N l (Analysis.Poly.eval Xt) gf Kdeg x) i)
        (ball (0 : R2) r₀) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
          (Layer.vSRing g xc N l (Analysis.Poly.eval Xt) gf Kdeg x) i) ≤
          ENNReal.ofReal (E * β)) ∧
      (ContDiffOn ℝ ∞ (fun x ↦ (Layer.vCRing g xc N l (Analysis.Poly.eval Xt) gf Kdeg x) i)
        (ball (0 : R2) r₀) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
          (Layer.vCRing g xc N l (Analysis.Poly.eval Xt) gf Kdeg x) i) ≤
          ENNReal.ofReal (E * β)) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  obtain ⟨A0, hA00, hA0⟩ := reg_vMpres_size_s_unq_3_aux_ARing g r₀ hr₀ Mdeg N R c l Kdeg m
  obtain ⟨A1, hA10, hA1⟩ := reg_vMpres_size_s_unq_3_aux_ARing g r₀ hr₀ Mdeg N R c l Kdeg (m + 1)
  obtain ⟨Wb, Bw, hWb0, hBw0, hW⟩ := reg_vMpres_size_s_unq_3_aux_W g r₀ hr₀ m
  obtain ⟨CX, hCX0, hCX⟩ := Evolution.cnormOn_polyEval_le Mdeg (m + 1) r₀
  refine ⟨2 ^ m * (2 ^ m * Bw * (|N * (l : ℝ)| * A0)) * (CX * |R|) + 2 ^ m * Bw * A1, by positivity,
    fun xc Xt gf β hxc hβ hXt hnd hN hl hc hg hgb i ↦ ?_⟩
  have hR0 : ‖Xt‖ ≤ |R| := hXt.trans (le_abs_self R)
  obtain ⟨-, -, -, hWis, hWib⟩ := hW xc hxc
  have hgb0 : Analysis.cnormOn (ball (0 : R2) r₀) (m + 2 * Kdeg) gf ≤ ENNReal.ofReal β :=
    (Evolution.cnormOn_mono_order (by omega) gf).trans hgb
  have hgb1 : Analysis.cnormOn (ball (0 : R2) r₀) (m + 1 + 2 * Kdeg) gf ≤ ENNReal.ofReal β := hgb
  obtain ⟨⟨sre0, bre0⟩, ⟨sim0, bim0⟩⟩ := hA0 xc Xt gf β hxc hβ hXt hnd hN hl hc hg hgb0
  obtain ⟨⟨sre1, bre1⟩, ⟨sim1, bim1⟩⟩ := hA1 xc Xt gf β hxc hβ hXt hnd hN hl hc hg hgb1
  have hXs : ContDiffOn ℝ ∞ (Analysis.Poly.eval Xt) (ball (0 : R2) r₀) :=
    (Analysis.D3_2_equiv_aux2 Xt).contDiffOn
  have hXb : Analysis.cnormOn (ball (0 : R2) r₀) (m + 1) (Analysis.Poly.eval Xt) ≤
      ENNReal.ofReal (CX * |R|) :=
    (hCX Xt).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hR0 hCX0))
  obtain ⟨hq_s, hq_b⟩ := reg_vMpres_size_s_unq_3_aux_perp hS hXs hXb i
  obtain ⟨hpim_s, hpim_b⟩ := reg_vMpres_size_s_unq_3_aux_perp hS sim1 bim1 i
  obtain ⟨hpre_s, hpre_b⟩ := reg_vMpres_size_s_unq_3_aux_perp hS sre1 bre1 i
  have hφ : Layer.phiL l (Analysis.Poly.eval Xt) = fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y := rfl
  have eS : EqOn (fun x ↦ (Layer.vSRing g xc N l (Analysis.Poly.eval Xt) gf Kdeg x) i)
      (fun x ↦ (g.radN xc x)⁻¹ *
        (N * (l : ℝ) * (Layer.ARing g xc N (fun y ↦
          (l : ℝ) * Analysis.Poly.eval Xt y) gf Kdeg x).re) *
          (perpGrad (Analysis.Poly.eval Xt) x) i +
        (g.radN xc x)⁻¹ * (perpGrad (fun y ↦
          (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf Kdeg y).im) x) i)
      (ball (0 : R2) r₀) := fun x _ ↦ by rfl
  have eC : EqOn (fun x ↦ (Layer.vCRing g xc N l (Analysis.Poly.eval Xt) gf Kdeg x) i)
      (fun x ↦ (g.radN xc x)⁻¹ *
        (N * (l : ℝ) * (Layer.ARing g xc N (fun y ↦
          (l : ℝ) * Analysis.Poly.eval Xt y) gf Kdeg x).im) *
          (perpGrad (Analysis.Poly.eval Xt) x) i +
        -((g.radN xc x)⁻¹ * (perpGrad (fun y ↦
          (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) gf Kdeg y).re) x) i))
      (ball (0 : R2) r₀) := fun x _ ↦ by rfl
  have key : ∀ (u : R2 → ℝ), ContDiffOn ℝ ∞ u (ball (0 : R2) r₀) →
      Analysis.cnormOn (ball (0 : R2) r₀) m u ≤ ENNReal.ofReal (A0 * β) →
      ContDiffOn ℝ ∞ (fun x ↦ (g.radN xc x)⁻¹ * (N * (l : ℝ) * u x) *
        (perpGrad (Analysis.Poly.eval Xt) x) i) (ball (0 : R2) r₀) ∧
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        (g.radN xc x)⁻¹ * (N * (l : ℝ) * u x) * (perpGrad (Analysis.Poly.eval Xt) x) i) ≤
        ENNReal.ofReal (2 ^ m * (2 ^ m * Bw * (|N * (l : ℝ)| * (A0 * β))) * (CX * |R|)) := by
    intro u hu hub
    have b1 := Evolution.cnormOn_const_mul_le (N * (l : ℝ)) hub
    have s1 : ContDiffOn ℝ ∞ (fun x ↦ N * (l : ℝ) * u x) (ball (0 : R2) r₀) :=
      contDiffOn_const.mul hu
    have b2 := Evolution.cnormOn_mul_le hS hWis s1 hBw0 (by positivity) hWib b1
    have b3 := Evolution.cnormOn_mul_le hS (hWis.mul s1) hq_s (by positivity)
        (by positivity) b2 hq_b
    exact ⟨(hWis.mul s1).mul hq_s, b3⟩
  have kp : ∀ (p : R2 → ℝ), ContDiffOn ℝ ∞ p (ball (0 : R2) r₀) →
      Analysis.cnormOn (ball (0 : R2) r₀) m p ≤ ENNReal.ofReal (A1 * β) →
      ContDiffOn ℝ ∞ (fun x ↦ (g.radN xc x)⁻¹ * p x) (ball (0 : R2) r₀) ∧
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦ (g.radN xc x)⁻¹ * p x) ≤
        ENNReal.ofReal (2 ^ m * Bw * (A1 * β)) :=
    fun p hp hpb ↦ ⟨hWis.mul hp, Evolution.cnormOn_mul_le hS hWis hp hBw0 (by positivity) hWib hpb⟩
  have hfin : 2 ^ m * (2 ^ m * Bw * (|N * (l : ℝ)| * (A0 * β))) * (CX * |R|) +
      2 ^ m * Bw * (A1 * β) =
      (2 ^ m * (2 ^ m * Bw * (|N * (l : ℝ)| * A0)) * (CX * |R|) + 2 ^ m * Bw * A1) * β := by ring
  constructor
  · obtain ⟨s1, b1⟩ := key _ sre0 bre0
    obtain ⟨s2, b2⟩ := kp _ hpim_s hpim_b
    refine ⟨(s1.add s2).congr eS, ?_⟩
    rw [Evolution.cnormOn_congr hS eS, ← hfin]
    exact Evolution.cnormOn_add_le hS s1 s2 (by positivity) (by positivity) b1 b2
  · obtain ⟨s1, b1⟩ := key _ sim0 bim0
    obtain ⟨s2, b2⟩ := reg_uFrPres_size_aux_neg (kp _ hpre_s hpre_b)
    refine ⟨(s1.add s2).congr eC, ?_⟩
    rw [Evolution.cnormOn_congr hS eC, ← hfin]
    exact Evolution.cnormOn_add_le hS s1 s2 (by positivity) (by positivity) b1 b2

/-- `ARing` vanishes where all `aRing` coefficients vanish. -/
private theorem reg_vMpres_size_s_unq_3_aux_ARing_zero (g : RingGeom) (xc : R2)
    (N : ℝ) (φl : R2 → ℝ)
    (gf : R2 → ℝ) {U : Set R2}
    (hz : ∀ k : ℕ, ∀ x ∈ U, Layer.aRing g xc N φl gf k x = 0) (K : ℕ) :
    ∀ x ∈ U, Layer.ARing g xc N φl gf K x = 0 := by
  intro x hx
  unfold Layer.ARing
  exact Finset.sum_eq_zero fun k _ ↦ hz k x hx

/-- The ring packet velocities vanish where all `aRing` coefficients vanish. -/
private theorem reg_vMpres_size_s_unq_3_aux_env_zero (g : RingGeom) (xc : R2) (N : ℝ) (l : ℕ)
    (X gf : R2 → ℝ) (K : ℕ)
    {U : Set R2} (hU : IsOpen U)
    (hz : ∀ k : ℕ, ∀ x ∈ U, Layer.aRing g xc N (Layer.phiL l X) gf k x = 0)
    (i : Fin 2) :
    ∀ x ∈ U, (Layer.vSRing g xc N l X gf K x) i = 0 ∧ (Layer.vCRing g xc N l X gf K x) i = 0 := by
  intro x hx
  have hA := reg_vMpres_size_s_unq_3_aux_ARing_zero g xc N (Layer.phiL l X) gf hz K
  have hre : ∀ y ∈ U, (fun y ↦ (Layer.ARing g xc N (Layer.phiL l X) gf K y).re) y =
      0 := fun y hy ↦ by
    cas
  have him : ∀ y ∈ U, (fun y ↦ (Layer.ARing g xc N (Layer.phiL l X) gf K y).im) y =
      0 := fun y hy ↦ by
    cas
  have hp : ∀ (f : R2 → ℝ), (∀ y ∈ U, f y = 0) → perpGrad f x = 0 := by
    intro f hf
    simp only [perpGrad, BoussinesqBlowup.Layer.pd_eq_zero_of_eqOn_zero hU hf 0 x hx,
        BoussinesqBlowup.Layer.pd_eq_zero_of_eqOn_zero hU hf 1 x hx,
      neg_zero, zero_smul, add_zero]
  simp only [Layer.vSRing, Layer.vCRing, Layer.vParSRing, Layer.vParCRing, Layer.vPerpSRing,
      Layer.vPerpCRing, hA x hx,
    Complex.zero_re, Complex.zero_im, mul_zero, zero_smul, hp _ hre, hp _ him, smul_zero,
      neg_zero, add_zero,
    PiLp.zero_apply, and_self]

/-- The coefficients of `vMpres` vanish where all `aRing` coefficients of both slots vanish. -/
theorem reg_vMpres_size_s_unq_3_aux_out_zero (g : RingGeom) (xc : ℝ → R2) (M : ℕ)
    (X : ℝ → R2 → ℝ)
    (N : ℝ) (P : Analysis.Pres)
    (m : Fin 2) (l : ℕ) (s : Fin 2) (t : ℝ) {U : Set R2} (hU : IsOpen U)
    (hz : ∀ q : Fin 2, ∀ k : ℕ, ∀ x ∈ U,
      Layer.aRing g (xc t) N (Layer.phiL l (X t)) (P.g l q t) k x = 0) :
    ∀ x ∈ U, (Layer.vMpres g xc M X N P m).g l s t x = 0 := by
  intro x hx
  change ∑ q : Fin 2, Layer.requad q ((Layer.vSRing g (xc t) N l (X t) (P.g l q t) M x) m)
    ((Layer.vCRing g (xc t) N l (X t) (P.g l q t) M x) m) s = 0
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  obtain ⟨h1, h2⟩ := reg_vMpres_size_s_unq_3_aux_env_zero g (xc t) N l (X t) (P.g l q t) M
      hU (hz q) m x hx
  rw [h1, h2, reg_uFrPres_pkg_aux_requad_zero]

/-- Size bound for the ring approximate velocity: its coefficients have `C^n` size at most `C β`
when the presentation has size `β` in `C^(n + 2M + 1)`. -/
theorem reg_vMpres_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ) (l n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (P : Analysis.Pres) (β : ℝ), 0 ≤ β →
      Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) P →
      Evolution.PresSize (Icc B.tIn τ) (n + 2 * p.M + 1) β P →
      ∀ (m s : Fin 2), ∀ t ∈ Icc B.tIn τ,
        Analysis.cnorm n ((Layer.vMpres g B.xc p.M D.X N P m).g l s t) ≤
          ENNReal.ofReal (C * β) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  by_cases hr₀ : r₀ ≤ g.R₀
  swap
  · exact ⟨0, le_rfl, fun B D τ _ h ↦ absurd h.r₀_le hr₀⟩
  obtain ⟨E, hE0, hE⟩ := reg_vMpres_size_s_unq_3_aux_env g r₀ hr₀ p.M N R c l p.M n
  refine ⟨E + E, by positivity, fun B D τ _ h P β hβ hP hPs m s t ht ↦ ?_⟩
  have hρr : γ * p.ell < r₀ := h.planar.radii
  have hsub : Evolution.Raw.seedSupp Pr p B.toBackground D t ⊆ closedBall (0 : R2) (γ * p.ell) :=
    Evolution.seedSupp_subset h.planar t ht
  by_cases hNl : N = 0 ∨ l = 0
  · have hden : ∀ x, N ^ 2 * Layer.gradSq (Layer.phiL l (D.X t)) x = 0 := by
      intro x
      rcases hNl with hN | hl
      · simp [hN]
      · subst hl
        have : Layer.phiL 0 (D.X t) = fun _ ↦ 0 := by funext y; simp [Layer.phiL]
        rw [this]
        simp [Layer.gradSq, pd]
    have hzero : (Layer.vMpres g B.xc p.M D.X N P m).g l s t = fun _ ↦ 0 := by
      funext x
      exact reg_vMpres_size_s_unq_3_aux_out_zero g B.xc p.M D.X N P m l s t isOpen_univ
        (fun q k y _ ↦ reg_vMpres_pkg_s_cyl_7_aux_aRing_deg g (B.xc t) N _ _ hden k y) x
          (mem_univ x)
    rw [hzero, ← Analysis.cnormOn_univ]
    refine (Evolution.cnormOn_const_le _ n 0).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [abs_zero]; positivity
  · obtain ⟨hN, hl⟩ := not_or.1 hNl
    have hXt : ‖D.Xt t‖ ≤ R := h.planar.Xt_bd t ht
    have hnd : ∀ x ∈ ball (0 : R2) r₀, c ≤ Layer.gradSq (Analysis.Poly.eval (D.Xt t)) x :=
      fun x hx ↦ h.planar.nondeg t ht x hx
    have hc : 0 < c := h.planar.c_pos
    have hxc : g.NodeOK (B.xc t) := h.node_ok t ht
    have hq : ∀ q : Fin 2,
        (ContDiffOn ℝ ∞ (fun x ↦ (Layer.vSRing g (B.xc t) N l (D.X t) (P.g l q t) p.M x) m)
          (ball (0 : R2) r₀) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
            (Layer.vSRing g (B.xc t) N l (D.X t) (P.g l q t) p.M x) m) ≤
            ENNReal.ofReal (E * β)) ∧
        (ContDiffOn ℝ ∞ (fun x ↦ (Layer.vCRing g (B.xc t) N l (D.X t) (P.g l q t) p.M x) m)
          (ball (0 : R2) r₀) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
            (Layer.vCRing g (B.xc t) N l (D.X t) (P.g l q t) p.M x) m) ≤
            ENNReal.ofReal (E * β)) := by
      intro q
      have hg : ContDiffOn ℝ ∞ (P.g l q t) (ball (0 : R2) r₀) :=
        ((hP.fam l q).smooth t ht).mono (subset_univ _)
      have hgb : Analysis.cnormOn (ball (0 : R2) r₀) (n + 1 + 2 * p.M) (P.g l q t) ≤
          ENNReal.ofReal β :=
        reg_presGrad_size_aux_le_of_cnorm _ (by omega) _ (hPs l q t ht)
      exact hE (B.xc t) (D.Xt t) (P.g l q t) β hxc hβ hXt hnd hN hl hc hg hgb m
    have hterm := fun q : Fin 2 ↦ reg_uFrPres_size_aux_requad (hq q).1 (hq q).2 q s
    have hsum : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ ∑ q : Fin 2,
        Layer.requad q ((Layer.vSRing g (B.xc t) N l (D.X t) (P.g l q t) p.M x) m)
          ((Layer.vCRing g (B.xc t) N l (D.X t) (P.g l q t) p.M x) m) s) ≤
            ENNReal.ofReal (∑ q : Fin 2, E * β) :=
      Evolution.cnormOn_sum_le hS Finset.univ _ (fun q _ ↦ (hterm q).1) (fun _ ↦ E * β)
        (fun _ _ ↦ by positivity)
        (fun q _ ↦ (hterm q).2)
    have hvan : ∀ x : R2, γ * p.ell < ‖x‖ → (Layer.vMpres g B.xc p.M D.X N P m).g l s t x = 0 := by
      intro x hx
      have hUo : IsOpen (closedBall (0 : R2) (γ * p.ell))ᶜ := isClosed_closedBall.isOpen_compl
      refine reg_vMpres_size_s_unq_3_aux_out_zero g B.xc p.M D.X N P m l s t hUo
          (fun q k y hy ↦ ?_) x ?_
      · exact reg_vMpres_pkg_s_cyl_7_aux_aRing_zero g (B.xc t) N _ _ hUo
          (fun z hz ↦ image_eq_zero_of_notMem_tsupport fun h' ↦
            hz ((hP.supp l q t ht).trans hsub h')) k y hy
      · rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; exact hx
    rw [Evolution.cnorm_eq_cnormOn_ball_of_vanish hρr hvan n]
    refine hsum.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    simp; ring

/-- For nodes within `δ`, the distances to the axis and their reciprocals differ in `C^m` by a
multiple of `δ`. -/
theorem reg_vMpres_lip_s_pot_4_aux_W_sub (g : RingGeom) (r₀ : ℝ) (hr₀ : r₀ ≤ g.R₀) (m : ℕ) :
    ∃ Lw : ℝ, 0 ≤ Lw ∧ ∀ (xc₁ xc₂ : R2) (δ : ℝ), g.NodeOK xc₁ → g.NodeOK xc₂ → 0 ≤ δ →
    ‖xc₁ - xc₂‖ ≤ δ →
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦ g.radN xc₁ x - g.radN xc₂ x) ≤
        ENNReal.ofReal δ ∧
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦ (g.radN xc₁ x)⁻¹ - (g.radN xc₂ x)⁻¹) ≤
        ENNReal.ofReal (Lw * δ) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  have hr := g.r₀_pos
  obtain ⟨Wb, Bw, hWb0, hBw0, hW⟩ := reg_vMpres_size_s_unq_3_aux_W g r₀ hr₀ m
  set lo : ℝ := 5 * g.r₀ / 8 with hlo_def
  set hi : ℝ := 11 * g.r₀ / 8 with hhi_def
  have hlo : 0 < lo := by positivity
  have hlohi : lo ≤ hi := by rw [hlo_def, hhi_def]; linarith
  set Ω : Set (Fin 1 → ℝ) := {y | lo / 2 < y 0} with hΩ_def
  set K : Set (Fin 1 → ℝ) := Set.pi univ (fun _ ↦ Icc lo hi) with hK_def
  have hΩ : IsOpen Ω := isOpen_lt continuous_const (continuous_apply 0)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKc : Convex ℝ K := convex_pi fun _ _ ↦ convex_Icc _ _
  have hKΩ : K ⊆ Ω := fun y hy ↦ by grind
  have hF : ContDiffOn ℝ ∞ (fun y : Fin 1 → ℝ ↦ (y 0)⁻¹) Ω :=
    (contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 1)).contDiffOn.inv fun y hy ↦ by grind
  obtain ⟨B, L, -, hL, H⟩ := localOp_bound (fun y : Fin 1 → ℝ ↦ (y 0)⁻¹) hΩ hK hKc hKΩ hF m Wb
  refine ⟨L, hL, fun xc₁ xc₂ δ h1 h2 hδ h12 ↦ ?_⟩
  obtain ⟨hr1s, hr1b, hr1v, -, -⟩ := hW xc₁ h1
  obtain ⟨hr2s, hr2b, hr2v, -, -⟩ := hW xc₂ h2
  have hdiff : Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦ g.radN xc₁ x - g.radN xc₂ x) ≤
      ENNReal.ofReal δ := by
    have heq : EqOn (fun x ↦ g.radN xc₁ x - g.radN xc₂ x) (fun _ ↦ xc₁ 1 - xc₂ 1)
        (ball (0 : R2) r₀) :=
      fun x _ ↦ by
        change g.r₀ + (xc₁ + x) 1 - (g.r₀ + (xc₂ + x) 1) = xc₁ 1 - xc₂ 1
        rw [PiLp.add_apply, PiLp.add_apply]; ring
    rw [cnormOn_congr hS heq m]
    refine (cnormOn_const_le _ m _).trans (ENNReal.ofReal_le_ofReal ?_)
    calc |xc₁ 1 - xc₂ 1| = ‖(xc₁ - xc₂) 1‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖xc₁ - xc₂‖ := PiLp.norm_apply_le _ 1
      _ ≤ δ := h12
  refine ⟨hdiff, ?_⟩
  have hu := H (ball (0 : R2) r₀) hS (fun _ ↦ fun x ↦ g.radN xc₁ x) (fun _ ↦ fun x ↦ g.radN xc₂ x)
    (fun _ ↦ hr1s.contDiffOn) (fun _ ↦ hr2s.contDiffOn)
    (fun x hx i _ ↦ ⟨(hr1v x hx).1, (hr1v x hx).2⟩) (fun x hx i _ ↦ ⟨(hr2v x hx).1, (hr2v x hx).2⟩)
    (fun _ ↦ hr1b) (fun _ ↦ hr2b)
  exact hu.2 δ hδ (fun _ ↦ hdiff)

/-- `C^m` bound for `w (∂_r u + σ N ∂_r φ v)`. -/
private theorem reg_vMpres_lip_s_pot_4_aux_wE {S : Set R2} (hS : IsOpen S) (N σ : ℝ)
    {w u v φ : R2 → ℝ}
    (hw : ContDiffOn ℝ ∞ w S) (hu : ContDiffOn ℝ ∞ u S) (hv : ContDiffOn ℝ ∞ v S)
    (hφ : ContDiffOn ℝ ∞ φ S)
    (m : ℕ) {Bw αu αv Φb : ℝ} (hBw : 0 ≤ Bw) (hαu : 0 ≤ αu) (hαv : 0 ≤ αv) (hΦ : 0 ≤ Φb)
    (hwb : Analysis.cnormOn S m w ≤ ENNReal.ofReal Bw)
    (hub : Analysis.cnormOn S (m + 1) u ≤ ENNReal.ofReal αu)
    (hvb : Analysis.cnormOn S m v ≤ ENNReal.ofReal αv)
    (hφb : Analysis.cnormOn S (m + 1) φ ≤ ENNReal.ofReal Φb) :
    ContDiffOn ℝ ∞ (fun x ↦ w x * (pd 1 u x + σ * N * pd 1 φ x * v x)) S ∧
      Analysis.cnormOn S m (fun x ↦ w x * (pd 1 u x + σ * N * pd 1 φ x * v x)) ≤
        ENNReal.ofReal (2 ^ m * Bw * (αu + |σ * N| * (2 ^ m * Φb * αv))) := by
  have hu1 := ContDiffOn.partialDeriv (k := ∞) hu 1 hS le_rfl
  have hφ1 := ContDiffOn.partialDeriv (k := ∞) hφ 1 hS le_rfl
  have bu1 : Analysis.cnormOn S m (pd 1 u) ≤ ENNReal.ofReal αu :=
    reg_bgScalars_size_aux_pd_le m _ 1 hub
  have bφ1 : Analysis.cnormOn S m (pd 1 φ) ≤ ENNReal.ofReal Φb :=
    reg_bgScalars_size_aux_pd_le m _ 1 hφb
  have b2 : Analysis.cnormOn S m (fun x ↦ pd 1 φ x * v x) ≤ ENNReal.ofReal (2 ^ m * Φb * αv) :=
    cnormOn_mul_le hS hφ1 hv hΦ hαv bφ1 hvb
  have b3 : Analysis.cnormOn S m (fun x ↦ σ * N * (pd 1 φ x * v x)) ≤
      ENNReal.ofReal (|σ * N| * (2 ^ m * Φb * αv)) :=
    cnormOn_const_mul_le _ b2
  have hs3 : ContDiffOn ℝ ∞ (fun x ↦ σ * N * (pd 1 φ x * v x)) S :=
    contDiffOn_const.mul (hφ1.mul hv)
  have b4 : Analysis.cnormOn S m (fun x ↦ pd 1 u x + σ * N * (pd 1 φ x * v x)) ≤
      ENNReal.ofReal (αu + |σ * N| * (2 ^ m * Φb * αv)) :=
        cnormOn_add_le hS hu1 hs3 hαu (by positivity) bu1 b3
  have heq : EqOn (fun x ↦ w x * (pd 1 u x + σ * N * pd 1 φ x * v x))
      (fun x ↦ w x * (pd 1 u x + σ * N * (pd 1 φ x * v x))) S := fun x _ ↦ by ring
  have hsE : ContDiffOn ℝ ∞ (fun x ↦ pd 1 u x + σ * N * pd 1 φ x * v x) S :=
    hu1.add ((contDiffOn_const.mul hφ1).mul hv)
  refine ⟨hw.mul hsE, ?_⟩
  rw [cnormOn_congr hS heq m]
  exact cnormOn_mul_le hS hw (hu1.add hs3) hBw (by positivity) hwb b4

/-- `TLop` of amplitudes that agree on an open set agree there. -/
private theorem reg_vMpres_lip_s_pot_4_aux_TLop_congr {S : Set R2} (hS : IsOpen S)
    (g : RingGeom) (xc : R2)
    (N : ℝ) (φ : R2 → ℝ)
    {a b : R2 → ℂ} (h : EqOn a b S) : EqOn (Layer.TLop g xc N φ a) (Layer.TLop g xc N φ b) S :=
      fun x hx ↦ by
  have h1 := Evolution.reg_uMpres_lip_aux_pdC_congr hS h (1 : Fin 2)
  unfold Layer.TLop
  rw [Evolution.reg_uMpres_lip_aux_parT_congr hS N φ h hx, h1 hx, h hx]

/-- `TLop` is additive in the amplitude. -/
theorem reg_vMpres_lip_s_pot_4_aux_TLop_sub {S : Set R2} (hS : IsOpen S)
    (g : RingGeom) (xc : R2)
    (N : ℝ) (φ : R2 → ℝ)
    {a b : R2 → ℂ}
    (har : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) S) (hai : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) S)
    (hbr : ContDiffOn ℝ ∞ (fun y ↦ (b y).re) S) (hbi : ContDiffOn ℝ ∞ (fun y ↦ (b y).im) S) :
    EqOn (Layer.TLop g xc N φ (fun y ↦ a y - b y)) (fun x ↦
      Layer.TLop g xc N φ a x - Layer.TLop g xc N φ b x) S :=
  fun x hx ↦ by
    have h1 := Evolution.reg_uMpres_lip_aux_pdC_sub hS har hai hbr hbi (1 : Fin 2)
    unfold Layer.TLop
    rw [Evolution.reg_uMpres_lip_aux_parT_sub hS N φ har hai hbr hbi hx, h1 hx]
    ring

/-- `TLop` changes in `C^m` by an explicit multiple of the change in node and phase. -/
theorem reg_vMpres_lip_s_pot_4_aux_TLop_phase {S : Set R2} (hS : IsOpen S) (g : RingGeom)
    (xc₁ xc₂ : R2) {a : R2 → ℂ}
    (hre : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) S) (him : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) S)
    (N : ℝ) {φ₁ φ₂ : R2 → ℝ} (hφ₁ : ContDiffOn ℝ ∞ φ₁ S) (hφ₂ : ContDiffOn ℝ ∞ φ₂ S)
    (hw₁ : ContDiffOn ℝ ∞ (fun x ↦ (g.radN xc₁ x)⁻¹) S)
    (hw₂ : ContDiffOn ℝ ∞ (fun x ↦ (g.radN xc₂ x)⁻¹) S)
    (m : ℕ) {α Φb Ψb Bw Dw : ℝ} (hα : 0 ≤ α) (hΦ : 0 ≤ Φb) (hΨ : 0 ≤ Ψb)
    (hBw : 0 ≤ Bw) (hDw : 0 ≤ Dw)
    (hra : Analysis.cnormOn S (m + 2) (fun y ↦ (a y).re) ≤ ENNReal.ofReal α)
    (hia : Analysis.cnormOn S (m + 2) (fun y ↦ (a y).im) ≤ ENNReal.ofReal α)
    (hφb : Analysis.cnormOn S (m + 2) φ₁ ≤ ENNReal.ofReal Φb)
    (hψb : Analysis.cnormOn S (m + 2) (fun y ↦ φ₁ y - φ₂ y) ≤ ENNReal.ofReal Ψb)
    (hw2b : Analysis.cnormOn S m (fun x ↦ (g.radN xc₂ x)⁻¹) ≤ ENNReal.ofReal Bw)
    (hwd : Analysis.cnormOn S m (fun x ↦ (g.radN xc₁ x)⁻¹ - (g.radN xc₂ x)⁻¹) ≤ ENNReal.ofReal Dw) :
    Analysis.cnormOn S m (fun x ↦ (Layer.TLop g xc₁ N φ₁ a x).re - (Layer.TLop g xc₂ N φ₂ a x).re) ≤
        ENNReal.ofReal ((6 * 2 ^ m * |N| * Ψb + 2 ^ m * Dw * (1 + |N| * (2 ^ m * Φb)) +
          2 ^ m * Bw * (|N| * (2 ^ m * Ψb))) * α) ∧
      Analysis.cnormOn S m (fun x ↦
        (Layer.TLop g xc₁ N φ₁ a x).im - (Layer.TLop g xc₂ N φ₂ a x).im) ≤
        ENNReal.ofReal ((6 * 2 ^ m * |N| * Ψb + 2 ^ m * Dw * (1 + |N| * (2 ^ m * Φb)) +
          2 ^ m * Bw * (|N| * (2 ^ m * Ψb))) * α) := by
  obtain ⟨e1r, e1i⟩ := reg_vMpres_size_s_unq_3_aux_TLop_eq hS g xc₁ hre him N φ₁
  obtain ⟨e2r, e2i⟩ := reg_vMpres_size_s_unq_3_aux_TLop_eq hS g xc₂ hre him N φ₂
  obtain ⟨pre, pim⟩ := Evolution.reg_uMpres_lip_aux_parT_phase hS hre him N hφ₁ hφ₂ m
      hα hΨ hra hia hψb
  have hψ : ContDiffOn ℝ ∞ (fun y ↦ φ₁ y - φ₂ y) S := hφ₁.sub hφ₂
  have hwd' : ContDiffOn ℝ ∞ (fun x ↦ (g.radN xc₁ x)⁻¹ - (g.radN xc₂ x)⁻¹) S := hw₁.sub hw₂
  have hra' : Analysis.cnormOn S (m + 1) (fun y ↦ (a y).re) ≤ ENNReal.ofReal α :=
    (cnormOn_mono_order (by omega) _).trans hra
  have hia' : Analysis.cnormOn S (m + 1) (fun y ↦ (a y).im) ≤ ENNReal.ofReal α :=
    (cnormOn_mono_order (by omega) _).trans hia
  have hra0 : Analysis.cnormOn S m (fun y ↦ (a y).re) ≤ ENNReal.ofReal α :=
    (cnormOn_mono_order (by omega) _).trans hra
  have hia0 : Analysis.cnormOn S m (fun y ↦ (a y).im) ≤ ENNReal.ofReal α :=
    (cnormOn_mono_order (by omega) _).trans hia
  have hφb' : Analysis.cnormOn S (m + 1) φ₁ ≤ ENNReal.ofReal Φb :=
    (cnormOn_mono_order (by omega) _).trans hφb
  have hψb' : Analysis.cnormOn S (m + 1) (fun y ↦ φ₁ y - φ₂ y) ≤ ENNReal.ofReal Ψb :=
    (cnormOn_mono_order (by omega) _).trans hψb
  obtain ⟨sDr, bDr⟩ := reg_vMpres_lip_s_pot_4_aux_wE hS N (-1) hwd' hre him hφ₁ m hDw hα hα hΦ
      hwd hra' hia0 hφb'
  obtain ⟨sDi, bDi⟩ := reg_vMpres_lip_s_pot_4_aux_wE hS N 1 hwd' him hre hφ₁ m hDw hα hα hΦ
      hwd hia' hra0 hφb'
  have hψ1 := ContDiffOn.partialDeriv (k := ∞) hψ 1 hS le_rfl
  have bψ1 : Analysis.cnormOn S m (pd 1 (fun y ↦ φ₁ y - φ₂ y)) ≤ ENNReal.ofReal Ψb :=
    reg_bgScalars_size_aux_pd_le m _ 1 hψb'
  have hP : ∀ (σ : ℝ) (v : R2 → ℝ), |σ| = 1 → ContDiffOn ℝ ∞ v S → Analysis.cnormOn S m v ≤
      ENNReal.ofReal α →
      ContDiffOn ℝ ∞ (fun x ↦ (g.radN xc₂ x)⁻¹ * (σ * N * pd 1 (fun y ↦ φ₁ y - φ₂ y) x * v x)) S ∧
      Analysis.cnormOn S m (fun x ↦
        (g.radN xc₂ x)⁻¹ * (σ * N * pd 1 (fun y ↦ φ₁ y - φ₂ y) x * v x)) ≤
        ENNReal.ofReal (2 ^ m * Bw * (|N| * (2 ^ m * Ψb * α))) := by
    intro σ v hσ hv hvb
    have b1 : Analysis.cnormOn S m (fun x ↦ pd 1 (fun y ↦ φ₁ y - φ₂ y) x * v x) ≤
        ENNReal.ofReal (2 ^ m * Ψb * α) :=
      cnormOn_mul_le hS hψ1 hv hΨ hα bψ1 hvb
    have b2 : Analysis.cnormOn S m (fun x ↦ σ * N * (pd 1 (fun y ↦ φ₁ y - φ₂ y) x * v x)) ≤
        ENNReal.ofReal (|σ * N| * (2 ^ m * Ψb * α)) := cnormOn_const_mul_le _ b1
    have hs : ContDiffOn ℝ ∞ (fun x ↦ σ * N * (pd 1 (fun y ↦ φ₁ y - φ₂ y) x * v x)) S :=
      contDiffOn_const.mul (hψ1.mul hv)
    have heq : EqOn (fun x ↦ (g.radN xc₂ x)⁻¹ * (σ * N * pd 1 (fun y ↦ φ₁ y - φ₂ y) x * v x))
        (fun x ↦ (g.radN xc₂ x)⁻¹ * (σ * N * (pd 1 (fun y ↦ φ₁ y - φ₂ y) x * v x))) S :=
          fun x _ ↦ by ring
    refine ⟨(hw₂.mul hs).congr (fun x hx ↦ by ring), ?_⟩
    rw [cnormOn_congr hS heq m]
    refine (cnormOn_mul_le hS hw₂ hs hBw (by positivity) hw2b b2).trans
        (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [abs_mul, hσ, one_mul]
  obtain ⟨sPr, bPr⟩ := hP (-1) (fun y ↦ (a y).im) (by norm_num) him hia0
  obtain ⟨sPi, bPi⟩ := hP 1 (fun y ↦ (a y).re) (by norm_num) hre hra0
  have hpd : EqOn (pd 1 (fun y ↦ φ₁ y - φ₂ y)) (fun x ↦ pd 1 φ₁ x - pd 1 φ₂ x) S :=
    reg_bgScalars_lip_aux_pd_sub hS hφ₁ hφ₂ 1
  obtain ⟨s1r, s1i⟩ := reg_vMpres_size_s_unq_3_aux_parT_smooth hS hre him N hφ₁
  obtain ⟨s2r, s2i⟩ := reg_vMpres_size_s_unq_3_aux_parT_smooth hS hre him N hφ₂
  have hfin : 6 * 2 ^ m * |N| * Ψb * α +
      |(-1 : ℝ)| * (2 ^ m * Dw * (α + |(-1 : ℝ) * N| * (2 ^ m * Φb * α)) +
      2 ^ m * Bw * (|N| * (2 ^ m * Ψb * α))) =
      (6 * 2 ^ m * |N| * Ψb + 2 ^ m * Dw * (1 + |N| * (2 ^ m * Φb)) +
        2 ^ m * Bw * (|N| * (2 ^ m * Ψb))) * α := by
    rw [abs_mul, abs_neg, abs_one, one_mul, one_mul]; ring
  have hfin' : 6 * 2 ^ m * |N| * Ψb * α +
      |(-1 : ℝ)| * (2 ^ m * Dw * (α + |(1 : ℝ) * N| * (2 ^ m * Φb * α)) +
      2 ^ m * Bw * (|N| * (2 ^ m * Ψb * α))) =
      (6 * 2 ^ m * |N| * Ψb + 2 ^ m * Dw * (1 + |N| * (2 ^ m * Φb)) +
        2 ^ m * Bw * (|N| * (2 ^ m * Ψb))) * α := by
    grind
  constructor
  · have heq : EqOn (fun x ↦ (Layer.TLop g xc₁ N φ₁ a x).re - (Layer.TLop g xc₂ N φ₂ a x).re)
        (fun x ↦ ((Layer.parT N φ₁ a x).re - (Layer.parT N φ₂ a x).re) +
          (-1) * (((g.radN xc₁ x)⁻¹ - (g.radN xc₂ x)⁻¹) *
            (pd 1 (fun y ↦ (a y).re) x + (-1) * N * pd 1 φ₁ x * (a x).im) +
            (g.radN xc₂ x)⁻¹ * ((-1) * N * pd 1 (fun y ↦ φ₁ y - φ₂ y) x * (a x).im)))
              S := fun x hx ↦ by
      grind
    rw [cnormOn_congr hS heq m]
    have b23 := cnormOn_add_le hS sDr sPr (by positivity) (by positivity) bDr bPr
    have b23' := cnormOn_const_mul_le (-1 : ℝ) b23
    have b1 : Analysis.cnormOn S m (fun x ↦ (Layer.parT N φ₁ a x).re - (Layer.parT N φ₂ a x).re) ≤
        ENNReal.ofReal (6 * 2 ^ m * |N| * Ψb * α) := pre
    refine (cnormOn_add_le hS (s1r.sub s2r) (contDiffOn_const.mul (sDr.add sPr)) (by positivity)
        (by positivity)
      b1 b23').trans (ENNReal.ofReal_le_ofReal hfin.le)
  · have heq : EqOn (fun x ↦ (Layer.TLop g xc₁ N φ₁ a x).im - (Layer.TLop g xc₂ N φ₂ a x).im)
        (fun x ↦ ((Layer.parT N φ₁ a x).im - (Layer.parT N φ₂ a x).im) +
          (-1) * (((g.radN xc₁ x)⁻¹ - (g.radN xc₂ x)⁻¹) *
            (pd 1 (fun y ↦ (a y).im) x + 1 * N * pd 1 φ₁ x * (a x).re) +
            (g.radN xc₂ x)⁻¹ * (1 * N * pd 1 (fun y ↦ φ₁ y - φ₂ y) x * (a x).re)))
              S := fun x hx ↦ by
      grind
    rw [cnormOn_congr hS heq m]
    have b23 := cnormOn_add_le hS sDi sPi (by positivity) (by positivity) bDi bPi
    have b23' := cnormOn_const_mul_le (-1 : ℝ) b23
    have b1 : Analysis.cnormOn S m (fun x ↦ (Layer.parT N φ₁ a x).im - (Layer.parT N φ₂ a x).im) ≤
        ENNReal.ofReal (6 * 2 ^ m * |N| * Ψb * α) := pim
    refine (cnormOn_add_le hS (s1i.sub s2i) (contDiffOn_const.mul (sDi.add sPi)) (by positivity)
        (by positivity)
      b1 b23').trans (ENNReal.ofReal_le_ofReal hfin'.le)

/-- `aRing` and `ARing` are smooth near the node. -/
theorem reg_vMpres_lip_s_pot_4_aux_aRing_smooth (g : RingGeom) {Mdeg : ℕ}
    {N c r₀ : ℝ} {l : ℕ}
    {Xt : Analysis.Poly Mdeg}
    {xc : R2} {f : R2 → ℝ} (hxc : g.NodeOK xc) (hr₀ : r₀ ≤ g.R₀)
    (hnd : ∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt) x) (hN : N ≠ 0)
    (hl : l ≠ 0) (hc : 0 < c)
    (hf : ContDiffOn ℝ ∞ f (ball (0 : R2) r₀)) :
    (∀ k : ℕ, ContDiffOn ℝ ∞ (fun x ↦
      (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) f k x).re)
        (ball (0 : R2) r₀) ∧
      ContDiffOn ℝ ∞ (fun x ↦
        (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) f k x).im)
        (ball (0 : R2) r₀)) ∧
    (∀ K : ℕ, ContDiffOn ℝ ∞ (fun x ↦
      (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) f K x).re)
        (ball (0 : R2) r₀) ∧
      ContDiffOn ℝ ∞ (fun x ↦
        (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) f K x).im)
        (ball (0 : R2) r₀)) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  have hgF := Evolution.reg_uMpres_size_aux_fam hS hf
  have hφF :=
    Evolution.reg_uMpres_size_aux_fam hS
      ((contDiff_const.mul (Analysis.D3_2_equiv_aux2 Xt)).contDiffOn :
    ContDiffOn ℝ ∞ (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) (ball (0 : R2) r₀))
  have hden : ∀ p ∈ (univ : Set Unit), ∀ x ∈ ball (0 : R2) r₀,
      N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x ≠ 0 := by
    intro _ _ x hx
    have hdiff : DifferentiableAt ℝ (Analysis.Poly.eval Xt) x :=
      ((Analysis.D3_2_equiv_aux2 Xt).differentiable (by simp)).differentiableAt
    rw [Evolution.reg_uMpres_pkg_aux_gradSq_smul _ _ _ hdiff]
    have hcx : 0 < gradSq (Analysis.Poly.eval Xt) x := hc.trans_le (hnd x hx)
    have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl
    positivity
  obtain ⟨Wb, Bw, -, -, hW⟩ := reg_vMpres_size_s_unq_3_aux_W g r₀ hr₀ 0
  obtain ⟨-, -, hrv, -, -⟩ := hW xc hxc
  have hr0 : ∀ p ∈ (univ : Set Unit), ∀ x ∈ ball (0 : R2) r₀,
      g.radN ((fun _ : Unit ↦ xc) p) x ≠ 0 := by
    intro _ _ x hx
    have := (hrv x hx).1
    have hr := g.r₀_pos
    exact ne_of_gt (by linarith)
  have hxcF : ContinuousOn (fun _ : Unit ↦ xc) univ := continuousOn_const
  refine ⟨fun k ↦ ?_, fun K ↦ ?_⟩
  · have h := reg_vMpres_pkg_s_cyl_7_aux_aRing hS hgF hφF N g hxcF hr0 hden k
    exact ⟨h.1.smooth () (mem_univ _), h.2.smooth () (mem_univ _)⟩
  · have h := reg_vMpres_pkg_s_cyl_7_aux_ARing hS hgF hφF N g hxcF hr0 hden K
    exact ⟨h.1.smooth () (mem_univ _), h.2.smooth () (mem_univ _)⟩

/-- `aRing` and `ARing` are linear in the coefficient. -/
theorem reg_vMpres_lip_s_pot_4_aux_aRing_lin (g : RingGeom) {Mdeg : ℕ} {N c r₀ : ℝ} {l : ℕ}
    {Xt : Analysis.Poly Mdeg}
    {xc : R2} {f₁ f₂ : R2 → ℝ} (hxc : g.NodeOK xc) (hr₀ : r₀ ≤ g.R₀)
    (hnd : ∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt) x) (hN : N ≠ 0)
    (hl : l ≠ 0) (hc : 0 < c)
    (hf₁ : ContDiffOn ℝ ∞ f₁ (ball (0 : R2) r₀)) (hf₂ : ContDiffOn ℝ ∞ f₂ (ball (0 : R2) r₀)) :
    (∀ k : ℕ, EqOn (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y)
      (fun y ↦ f₁ y - f₂ y) k)
      (fun x ↦ Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) f₁ k x
        - Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) f₂ k x) (ball
          (0 : R2) r₀)) ∧
    (∀ K : ℕ, EqOn (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y)
      (fun y ↦ f₁ y - f₂ y) K)
      (fun x ↦ Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) f₁ K x
        - Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) f₂ K x) (ball
          (0 : R2) r₀)) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  obtain ⟨h1, -⟩ := reg_vMpres_lip_s_pot_4_aux_aRing_smooth g hxc hr₀ hnd hN hl hc hf₁
  obtain ⟨h2, -⟩ := reg_vMpres_lip_s_pot_4_aux_aRing_smooth g hxc hr₀ hnd hN hl hc hf₂
  have hk :
      ∀ k : ℕ, EqOn (Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y)
        (fun y ↦ f₁ y - f₂ y) k)
      (fun x ↦ Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) f₁ k x
        - Layer.aRing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) f₂ k x) (ball
          (0 : R2) r₀) := by
    intro k
    induction k with
    | zero => intro x _; simp only [Layer.aRing]; push_cast; ring
    | succ k ih =>
      intro x hx
      change Layer.TLop g xc N _ (Layer.aRing g xc N _ (fun y ↦ f₁ y - f₂ y) k) x / _ =
        Layer.TLop g xc N _ (Layer.aRing g xc N _ f₁ k) x / _ -
          Layer.TLop g xc N _ (Layer.aRing g xc N _ f₂ k) x / _
      rw [reg_vMpres_lip_s_pot_4_aux_TLop_congr hS g xc N _ ih hx,
        reg_vMpres_lip_s_pot_4_aux_TLop_sub hS g xc N _ (h1 k).1 (h1 k).2 (h2 k).1 (h2 k).2 hx,
          sub_div]
  refine ⟨hk, fun K x hx ↦ ?_⟩
  simp only [Layer.ARing]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ hk k hx

end Evolution
end Ring
end EulerBlowup
