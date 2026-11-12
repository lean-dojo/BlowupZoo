/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Analysis.PolyFam
import PDE.FDeriv.PartialDeriv.Regularity

public import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave

/-!
# Smoothness and size of the model velocity

Complex smooth families are closed under `pdC`, sums, products and division by a nonvanishing real
family, so `parT`, `parA`, the partial sums `parAK` and the envelope `uMenvC` keep them when
`N^2 |∇φ|^2` does not vanish. This gives the package `reg_uMpres_pkg` of the model velocity
`uMpres`. With `parT` losing two derivatives (`reg_uMpres_size_aux_parT_bound`) and the inverse of
the denominator bounded on the ball, `reg_uMpres_size` bounds `uMpres` by `C β` in `C^n`. For two
nearby phases the scaled phases, the denominators and their inverses differ by `O(δ)`, and `parT`
is additive (`reg_uMpres_lip_aux_parT_sub`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Evolution
open Layer PDE

/-- A complex function whose real and imaginary parts are smooth families is differentiable at each
point of the open set. -/
private theorem reg_uMpres_pkg_aux_diffAt {α : Type*} [TopologicalSpace α] {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {A : α → R2 → ℂ} (hre : SmoothFam Q S (fun p x ↦ (A p x).re))
    (him : SmoothFam Q S (fun p x ↦ (A p x).im))
    {p : α} (hp : p ∈ Q) {x : R2} (hx : x ∈ S) : DifferentiableAt ℝ (A p) x := by
  have h1 : DifferentiableAt ℝ (fun y ↦ (A p y).re) x :=
    ((hre.smooth p hp).differentiableOn (by simp) x hx).differentiableAt (hS.mem_nhds hx)
  have h2 : DifferentiableAt ℝ (fun y ↦ (A p y).im) x :=
    ((him.smooth p hp).differentiableOn (by simp) x hx).differentiableAt (hS.mem_nhds hx)
  have h3 : DifferentiableAt ℝ (fun y ↦ ((A p y).re, (A p y).im)) x := h1.prodMk h2
  have h4 : (fun y ↦ ((A p y).re, (A p y).im)) =
      (Complex.equivRealProdCLM : ℂ → ℝ × ℝ) ∘ (A p) := by
    rfl
  rw [h4] at h3
  exact Complex.equivRealProdCLM.comp_differentiableAt_iff.1 h3

/-- The real and imaginary parts of the complex partial derivative `pdC i a` are the partial
derivatives of the real and imaginary parts of `a`. -/
theorem reg_uMpres_pkg_aux_pdC_parts (a : R2 → ℂ) {x : R2}
    (ha : DifferentiableAt ℝ a x) (i : Fin 2) :
    (pdC i a x).re = ∂[i] (fun y ↦ (a y).re) x ∧
      (pdC i a x).im = ∂[i] (fun y ↦ (a y).im) x := by
  have hre : fderiv ℝ (fun y ↦ (a y).re) x = Complex.reCLM.comp (fderiv ℝ a x) :=
    (Complex.reCLM.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  have him : fderiv ℝ (fun y ↦ (a y).im) x = Complex.imCLM.comp (fderiv ℝ a x) :=
    (Complex.imCLM.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  unfold pdC PDE.partialDeriv
  rw [hre, him]
  exact ⟨rfl, rfl⟩

/-- The complex partial derivative keeps continuous families of smooth functions, in real and
imaginary parts. -/
theorem reg_uMpres_pkg_aux_pdC {α : Type*} [TopologicalSpace α] {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {A : α → R2 → ℂ} (hA : SmoothFam Q S (fun p x ↦ (A p x).re) ∧
      SmoothFam Q S (fun p x ↦ (A p x).im))
    (i : Fin 2) :
    SmoothFam Q S (fun p x ↦ (pdC i (A p) x).re) ∧
    SmoothFam Q S (fun p x ↦ (pdC i (A p) x).im) := by
  constructor
  · refine reg_bgScalars_fam_aux_congr hS (smoothFam_localOp_aux_pd hS hA.1 i) fun p hp x hx ↦ ?_
    exact (reg_uMpres_pkg_aux_pdC_parts (A p)
        (reg_uMpres_pkg_aux_diffAt hS hA.1 hA.2 hp hx) i).1.symm
  · refine reg_bgScalars_fam_aux_congr hS (smoothFam_localOp_aux_pd hS hA.2 i) fun p hp x hx ↦ ?_
    exact (reg_uMpres_pkg_aux_pdC_parts (A p)
        (reg_uMpres_pkg_aux_diffAt hS hA.1 hA.2 hp hx) i).2.symm

/-- The sum of two complex smooth families is a complex smooth family. -/
theorem reg_uMpres_pkg_aux_cadd {α : Type*} [TopologicalSpace α] {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {A B : α → R2 → ℂ} (hA : SmoothFam Q S (fun p x ↦ (A p x).re) ∧
      SmoothFam Q S (fun p x ↦ (A p x).im))
    (hB : SmoothFam Q S (fun p x ↦ (B p x).re) ∧ SmoothFam Q S (fun p x ↦ (B p x).im)) :
    SmoothFam Q S (fun p x ↦ (A p x + B p x).re) ∧ SmoothFam Q S (fun p x ↦ (A p x + B p x).im) :=
  ⟨reg_bgScalars_fam_aux_congr hS (smoothFam_add hS hA.1 hB.1) (fun _ _ _ _ ↦ by simp),
    reg_bgScalars_fam_aux_congr hS (smoothFam_add hS hA.2 hB.2) (fun _ _ _ _ ↦ by simp)⟩

/-- The product of two complex smooth families is a complex smooth family. -/
theorem reg_uMpres_pkg_aux_cmul {α : Type*} [TopologicalSpace α] {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {A B : α → R2 → ℂ} (hA : SmoothFam Q S (fun p x ↦ (A p x).re) ∧
      SmoothFam Q S (fun p x ↦ (A p x).im))
    (hB : SmoothFam Q S (fun p x ↦ (B p x).re) ∧ SmoothFam Q S (fun p x ↦ (B p x).im)) :
    SmoothFam Q S (fun p x ↦ (A p x * B p x).re) ∧ SmoothFam Q S (fun p x ↦ (A p x * B p x).im) :=
  ⟨reg_bgScalars_fam_aux_congr hS
    (smoothFam_sub hS (smoothFam_mul hS hA.1 hB.1) (smoothFam_mul hS hA.2 hB.2))
      (fun _ _ _ _ ↦ by simp [Complex.mul_re]),
    reg_bgScalars_fam_aux_congr hS
      (smoothFam_add hS (smoothFam_mul hS hA.1 hB.2) (smoothFam_mul hS hA.2 hB.1))
      (fun _ _ _ _ ↦ by simp [Complex.mul_im])⟩

/-- A complex constant is a complex smooth family. -/
theorem reg_uMpres_pkg_aux_cconst {α : Type*} [TopologicalSpace α] (Q : Set α)
    (S : Set R2) (c : ℂ) :
    SmoothFam Q S (fun (_ : α) (_ : R2) ↦ c.re) ∧ SmoothFam Q S (fun (_ : α) (_ : R2) ↦ c.im) :=
  ⟨smoothFam_const S (c := fun _ ↦ c.re) continuousOn_const,
    smoothFam_const S (c := fun _ ↦ c.im) continuousOn_const⟩

/-- A real smooth family seen as complex-valued is a complex smooth family. -/
theorem reg_uMpres_pkg_aux_cofReal {α : Type*} [TopologicalSpace α] {Q : Set α} {S : Set R2}
    {r : α → R2 → ℝ} (hr : SmoothFam Q S r) :
    SmoothFam Q S (fun p x ↦ ((r p x : ℝ) : ℂ).re) ∧
    SmoothFam Q S (fun p x ↦ ((r p x : ℝ) : ℂ).im) := by
  refine ⟨?_, ?_⟩
  · simpa using hr
  · simpa using (smoothFam_const S (c := fun _ ↦ (0 : ℝ)) continuousOn_const : SmoothFam Q S _)

/-- Dividing a complex smooth family by a real smooth family that does not vanish gives a complex
smooth family. -/
theorem reg_uMpres_pkg_aux_cdiv {α : Type*} [TopologicalSpace α] {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {A : α → R2 → ℂ} (hA : SmoothFam Q S (fun p x ↦ (A p x).re) ∧
      SmoothFam Q S (fun p x ↦ (A p x).im))
    {r : α → R2 → ℝ} (hr : SmoothFam Q S r) (hr0 : ∀ p ∈ Q, ∀ x ∈ S, r p x ≠ 0) :
    SmoothFam Q S (fun p x ↦ (A p x / ((r p x : ℝ) : ℂ)).re) ∧
      SmoothFam Q S (fun p x ↦ (A p x / ((r p x : ℝ) : ℂ)).im) :=
  ⟨reg_bgScalars_fam_aux_congr hS (smoothFam_div hS hA.1 hr hr0) (fun _ _ _ _ ↦
    (Complex.div_ofReal_re _ _).symm),
    reg_bgScalars_fam_aux_congr hS (smoothFam_div hS hA.2 hr hr0) (fun _ _ _ _ ↦
      (Complex.div_ofReal_im _ _).symm)⟩

/-- The operator `parT N φ` keeps complex smooth families. -/
theorem reg_uMpres_pkg_aux_parT {α : Type*} [TopologicalSpace α] {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {A : α → R2 → ℂ} (hA : SmoothFam Q S (fun p x ↦ (A p x).re) ∧
      SmoothFam Q S (fun p x ↦ (A p x).im))
    {φ : α → R2 → ℝ} (hφ : SmoothFam Q S φ) (N : ℝ) :
    SmoothFam Q S (fun p x ↦ (parT N (φ p) (A p) x).re) ∧
    SmoothFam Q S (fun p x ↦ (parT N (φ p) (A p) x).im) := by
  have h0 := reg_uMpres_pkg_aux_pdC hS hA 0
  have h1 := reg_uMpres_pkg_aux_pdC hS hA 1
  have h00 := reg_uMpres_pkg_aux_pdC hS h0 0
  have h11 := reg_uMpres_pkg_aux_pdC hS h1 1
  have hφ0 : SmoothFam Q S (fun p x ↦ pd 0 (φ p) x) := smoothFam_localOp_aux_pd hS hφ 0
  have hφ1 : SmoothFam Q S (fun p x ↦ pd 1 (φ p) x) := smoothFam_localOp_aux_pd hS hφ 1
  have hφ00 : SmoothFam Q S (fun p x ↦ pd 0 (pd 0 (φ p)) x) := smoothFam_localOp_aux_pd hS hφ0 0
  have hφ11 : SmoothFam Q S (fun p x ↦ pd 1 (pd 1 (φ p)) x) := smoothFam_localOp_aux_pd hS hφ1 1
  have hlap : SmoothFam Q S (fun p x ↦ lap (φ p) x) := smoothFam_add hS hφ00 hφ11
  have hT := reg_uMpres_pkg_aux_cadd hS
    (reg_uMpres_pkg_aux_cadd hS (reg_uMpres_pkg_aux_cadd hS h00 h11)
      (reg_uMpres_pkg_aux_cmul hS (reg_uMpres_pkg_aux_cconst Q S (2 * Complex.I * N))
        (reg_uMpres_pkg_aux_cadd hS
          (reg_uMpres_pkg_aux_cmul hS (reg_uMpres_pkg_aux_cofReal hφ0) h0)
          (reg_uMpres_pkg_aux_cmul hS (reg_uMpres_pkg_aux_cofReal hφ1) h1))))
    (reg_uMpres_pkg_aux_cmul hS
      (reg_uMpres_pkg_aux_cmul hS (reg_uMpres_pkg_aux_cconst Q S (Complex.I * N)) hA)
      (reg_uMpres_pkg_aux_cofReal hlap))
  exact ⟨reg_bgScalars_fam_aux_congr hS hT.1 (fun _ _ _ _ ↦ rfl),
      reg_bgScalars_fam_aux_congr hS hT.2 (fun _ _ _ _ ↦ rfl)⟩

/-- Every term `parA N φ g k` is a complex smooth family when `N^2 |∇φ|^2` does not vanish. -/
private theorem reg_uMpres_pkg_aux_parA {α : Type*} [TopologicalSpace α] {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {g φ : α → R2 → ℝ} (hg : SmoothFam Q S g) (hφ : SmoothFam Q S φ) (N : ℝ)
    (hden : ∀ p ∈ Q, ∀ x ∈ S, N ^ 2 * gradSq (φ p) x ≠ 0) :
    ∀ k : ℕ, SmoothFam Q S (fun p x ↦ (parA N (φ p) (g p) k x).re) ∧
      SmoothFam Q S (fun p x ↦ (parA N (φ p) (g p) k x).im) := by
  have hφ0 : SmoothFam Q S (fun p x ↦ pd 0 (φ p) x) := smoothFam_localOp_aux_pd hS hφ 0
  have hφ1 : SmoothFam Q S (fun p x ↦ pd 1 (φ p) x) := smoothFam_localOp_aux_pd hS hφ 1
  have hd : SmoothFam Q S (fun p x ↦
      N ^ 2 * (pd 0 (φ p) x * pd 0 (φ p) x + pd 1 (φ p) x * pd 1 (φ p) x)) :=
    smoothFam_mul hS (smoothFam_const S (c := fun _ ↦ N ^ 2) continuousOn_const)
      (smoothFam_add hS (smoothFam_mul hS hφ0 hφ0) (smoothFam_mul hS hφ1 hφ1))
  have hd' : SmoothFam Q S (fun p x ↦ N ^ 2 * gradSq (φ p) x) :=
    reg_bgScalars_fam_aux_congr hS hd (fun _ _ _ _ ↦ by simp [gradSq, sq])
  intro k
  induction k with
  | zero =>
    have h0 := reg_uMpres_pkg_aux_cdiv hS (reg_uMpres_pkg_aux_cofReal hg) hd' hden
    exact ⟨reg_bgScalars_fam_aux_congr hS (reg_uMpres_pkg_aux_rneg hS h0.1)
        (fun _ _ _ _ ↦ by simp [parA]),
      reg_bgScalars_fam_aux_congr hS (reg_uMpres_pkg_aux_rneg hS h0.2)
        (fun _ _ _ _ ↦ by simp [parA])⟩
  | succ k ih =>
    have h1 := reg_uMpres_pkg_aux_cdiv hS (reg_uMpres_pkg_aux_parT hS ih hφ N) hd' hden
    exact ⟨reg_bgScalars_fam_aux_congr hS h1.1 (fun _ _ _ _ ↦ rfl),
        reg_bgScalars_fam_aux_congr hS h1.2 (fun _ _ _ _ ↦ rfl)⟩

/-- The partial sums `parAK N φ g K` are complex smooth families when `N^2 |∇φ|^2` does not vanish.
-/
private theorem reg_uMpres_pkg_aux_parAK {α : Type*} [TopologicalSpace α] {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {g φ : α → R2 → ℝ} (hg : SmoothFam Q S g) (hφ : SmoothFam Q S φ) (N : ℝ)
    (hden : ∀ p ∈ Q, ∀ x ∈ S, N ^ 2 * gradSq (φ p) x ≠ 0) (K : ℕ) :
    SmoothFam Q S (fun p x ↦ (parAK N (φ p) (g p) K x).re) ∧
      SmoothFam Q S (fun p x ↦ (parAK N (φ p) (g p) K x).im) := by
  have h := reg_uMpres_pkg_aux_parA hS hg hφ N hden
  refine ⟨reg_bgScalars_fam_aux_congr hS (smoothFam_sum hS (Finset.range (K + 1))
      (fun k p x ↦ (parA N (φ p) (g p) k x).re) (fun k _ ↦ (h k).1)) (fun _ _ _ _ ↦ ?_),
    reg_bgScalars_fam_aux_congr hS (smoothFam_sum hS (Finset.range (K + 1))
      (fun k p x ↦ (parA N (φ p) (g p) k x).im) (fun k _ ↦ (h k).2)) (fun _ _ _ _ ↦ ?_)⟩
  · simp [parAK, Complex.re_sum]
  · simp [parAK, Complex.im_sum]

/-- The complex velocity envelope `uMenvC` is a complex smooth family when `N^2 |∇φ|^2` does not
vanish. -/
private theorem reg_uMpres_pkg_aux_uMenvC {α : Type*} [TopologicalSpace α] {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {g φ : α → R2 → ℝ} (hg : SmoothFam Q S g) (hφ : SmoothFam Q S φ) (N : ℝ)
    (hden : ∀ p ∈ Q, ∀ x ∈ S, N ^ 2 * gradSq (φ p) x ≠ 0) (M : ℕ) (i : Fin 2) :
    SmoothFam Q S (fun p x ↦ (uMenvC M N (φ p) (g p) i x).re) ∧
      SmoothFam Q S (fun p x ↦ (uMenvC M N (φ p) (g p) i x).im) := by
  have hK := reg_uMpres_pkg_aux_parAK hS hg hφ N hden M
  have hφi : SmoothFam Q S (fun p x ↦ pd i (φ p) x) := smoothFam_localOp_aux_pd hS hφ i
  have hT := reg_uMpres_pkg_aux_cadd hS (reg_uMpres_pkg_aux_pdC hS hK i)
    (reg_uMpres_pkg_aux_cmul hS
      (reg_uMpres_pkg_aux_cmul hS
        (reg_uMpres_pkg_aux_cmul hS (reg_uMpres_pkg_aux_cconst Q S Complex.I)
        (reg_uMpres_pkg_aux_cconst Q S (N : ℂ))) (reg_uMpres_pkg_aux_cofReal hφi)) hK)
  exact ⟨reg_bgScalars_fam_aux_congr hS hT.1 (fun _ _ _ _ ↦ rfl),
      reg_bgScalars_fam_aux_congr hS hT.2 (fun _ _ _ _ ↦ rfl)⟩

/-- Both coefficients of `uMpacket` are smooth families when `N^2 |∇φ|^2` does not vanish. -/
private theorem reg_uMpres_pkg_aux_packet {α : Type*} [TopologicalSpace α] {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {g φ : α → R2 → ℝ} (hg : SmoothFam Q S g) (hφ : SmoothFam Q S φ) (N : ℝ)
    (hden : ∀ p ∈ Q, ∀ x ∈ S, N ^ 2 * gradSq (φ p) x ≠ 0) (M : ℕ) (m : Fin 2) :
    SmoothFam Q S (fun p x ↦ (uMpacket M N (φ p) (g p) m x).1) ∧
      SmoothFam Q S (fun p x ↦ (uMpacket M N (φ p) (g p) m x).2) := by
  obtain ⟨h0r, h0i⟩ := reg_uMpres_pkg_aux_uMenvC hS hg hφ N hden M 0
  obtain ⟨h1r, h1i⟩ := reg_uMpres_pkg_aux_uMenvC hS hg hφ N hden M 1
  by_cases hm : m = 0
  · subst hm
    exact ⟨reg_bgScalars_fam_aux_congr hS h1i (fun _ _ _ _ ↦ by simp [uMpacket]),
      reg_bgScalars_fam_aux_congr hS (reg_uMpres_pkg_aux_rneg hS h1r)
        (fun _ _ _ _ ↦ by simp [uMpacket])⟩
  · exact ⟨reg_bgScalars_fam_aux_congr hS (reg_uMpres_pkg_aux_rneg hS h0i)
        (fun _ _ _ _ ↦ by simp [uMpacket, hm]),
      reg_bgScalars_fam_aux_congr hS h0r (fun _ _ _ _ ↦ by simp [uMpacket, hm])⟩

/-- `|∇(c f)|^2 = c^2 |∇f|^2`. -/
theorem reg_uMpres_pkg_aux_gradSq_smul (c : ℝ) (f : R2 → ℝ) (x : R2) (hf : DifferentiableAt ℝ f x) :
    gradSq (fun y ↦ c * f y) x = c ^ 2 * gradSq f x := by
  have h : ∀ i, pd i (fun y ↦ c * f y) x = c * pd i f x := fun i ↦ by
    unfold pd; rw [fderiv_const_mul hf]; simp
  unfold gradSq
  rw [h 0, h 1]
  ring

/-- Under `RegData` the approximate velocity presentation `uMpres` of a packaged presentation is
packaged. -/
theorem reg_uMpres_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background} {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) (P : Analysis.Pres)
    (hP : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) P) (m : Fin 2) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (uMpres p.M D.X N P m) := by
  have hρr : γ * p.ell < r₀ := h.radii
  have hsub : ∀ t ∈ Icc B.tIn τ, Raw.seedSupp Pr p B D t ⊆ closedBall (0 : R2) (γ * p.ell) :=
    seedSupp_subset h
  refine ⟨fun l s ↦ ?_, fun l s t ht ↦ ?_, fun l hl s t ht x ↦ ?_⟩
  · by_cases hNl : N = 0 ∨ l = 0
    · have hzero : ∀ t x, (uMpres p.M D.X N P m).g l s t x = 0 := by
        intro t x
        refine reg_uMpres_pkg_aux_out_zero p.M D.X N P m l s t isOpen_univ
            (fun q ↦ ?_) x (mem_univ x)
        refine reg_uMpres_pkg_aux_parAK_deg N _ _ (fun y ↦ ?_) p.M
        rcases hNl with hN | hl
        · simp [hN]
        · subst hl
          have : (fun y : R2 ↦ ((0 : ℕ) : ℝ) * D.X t y) = fun _ ↦ 0 := by funext y; simp
          rw [this]
          simp [gradSq, pd]
      exact reg_bgScalars_fam_aux_congr isOpen_univ
        (smoothFam_const univ (c := fun _ : ℝ ↦ (0 : ℝ)) continuousOn_const)
          (fun t _ x _ ↦ (hzero t x).symm)
    · obtain ⟨hN, hl⟩ := not_or.1 hNl
      have hX : SmoothFam (Icc B.tIn τ) univ (fun t x ↦ D.X t x) :=
        smoothFam_polyEval (Icc B.tIn τ) D.Xt h.Xt_cont
      have hφ : SmoothFam (Icc B.tIn τ) (ball (0 : R2) r₀) (fun t y ↦ (l : ℝ) * D.X t y) :=
        (smoothFam_mul isOpen_univ
          (smoothFam_const univ (c := fun _ : ℝ ↦ (l : ℝ)) continuousOn_const) hX).mono
          subset_rfl (subset_univ _)
      have hg : ∀ q : Fin 2, SmoothFam (Icc B.tIn τ) (ball (0 : R2) r₀) (P.g l q) := fun q ↦
        (hP.fam l q).mono subset_rfl (subset_univ _)
      have hden : ∀ t ∈ Icc B.tIn τ, ∀ x ∈ ball (0 : R2) r₀,
          N ^ 2 * gradSq (fun y ↦ (l : ℝ) * D.X t y) x ≠ 0 := by
        intro t ht x hx
        have hdiff : DifferentiableAt ℝ (D.X t) x :=
          ((Analysis.D3_2_equiv_aux2 (D.Xt t)).differentiable (by simp)).differentiableAt
        rw [reg_uMpres_pkg_aux_gradSq_smul _ _ _ hdiff]
        have hc : 0 < gradSq (D.X t) x := h.c_pos.trans_le (h.nondeg t ht x hx)
        positivity
      have hpk := fun q : Fin 2 ↦ reg_uMpres_pkg_aux_packet isOpen_ball (hg q) hφ N hden p.M m
      have hout : SmoothFam (Icc B.tIn τ) (ball (0 : R2) r₀) (fun t x ↦
          (uMpres p.M D.X N P m).g l s t x) :=
        smoothFam_sum isOpen_ball Finset.univ
          (fun q t x ↦ requad q (uMpacket p.M N (fun y ↦ (l : ℝ) * D.X t y) (P.g l q t) m x).1
            (uMpacket p.M N (fun y ↦ (l : ℝ) * D.X t y) (P.g l q t) m x).2 s)
          (fun q _ ↦ reg_uFrPres_pkg_aux_requad isOpen_ball (hpk q).1 (hpk q).2 q s)
      refine smoothFam_univ_of_vanish hρr hout (fun t ht x hx ↦ ?_)
      have hUo : IsOpen (closedBall (0 : R2) (γ * p.ell))ᶜ := isClosed_closedBall.isOpen_compl
      refine reg_uMpres_pkg_aux_out_zero p.M D.X N P m l s t hUo (fun q y hy ↦ ?_) x ?_
      · exact reg_uMpres_pkg_aux_parAK_zero N _ _ hUo
          (fun z hz ↦ image_eq_zero_of_notMem_tsupport fun h' ↦
            hz ((hP.supp l q t ht).trans (hsub t ht) h'))
          p.M y hy
      · rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; exact hx
  · have hcl : IsClosed (tsupport (P.g l 0 t) ∪ tsupport (P.g l 1 t)) :=
      (isClosed_tsupport _).union (isClosed_tsupport _)
    have hz := reg_uMpres_pkg_aux_out_zero p.M D.X N P m l s t hcl.isOpen_compl (fun q y hy ↦
      reg_uMpres_pkg_aux_parAK_zero N _ _ hcl.isOpen_compl (fun z hz ↦ by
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
  · exact reg_uMpres_pkg_aux_out_zero p.M D.X N P m l s t isOpen_univ
      (fun q ↦ reg_uMpres_pkg_aux_parAK_zero N _ _ isOpen_univ (fun y _ ↦
        hP.clean l hl q t ht y) p.M) x (mem_univ x)

/-- A single smooth function on an open set is a smooth family over a one-point parameter set. -/
theorem reg_uMpres_size_aux_fam {S : Set R2} (hS : IsOpen S) {g : R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ g S) :
    SmoothFam (univ : Set Unit) S (fun _ ↦ g) := by
  refine ⟨fun _ _ ↦ hg, fun w ↦ ?_⟩
  have hc : ContinuousOn (iteratedPartialDeriv w g) S :=
    (cnormOn_add_le_aux_smooth hS hg w).continuousOn
  exact hc.comp continuousOn_snd fun q hq ↦ hq.2

/-- Functions equal on an open set have equal partial derivatives there. -/
theorem reg_uMpres_size_aux_pd_congr {S : Set R2} (hS : IsOpen S) {f g : R2 → ℝ}
    (h : EqOn f g S) {x : R2}
    (hx : x ∈ S) (i : Fin 2) : pd i f x = pd i g x := by
  unfold pd
  rw [(Filter.eventuallyEq_of_mem (hS.mem_nhds hx) h).fderiv_eq]

/-- A complex function with smooth real and imaginary parts on an open set is differentiable at each
point of it. -/
private theorem reg_uMpres_size_aux_diffAt {S : Set R2} (hS : IsOpen S) {a : R2 → ℂ}
    (hre : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) S) (him : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) S)
    {x : R2} (hx : x ∈ S) : DifferentiableAt ℝ a x :=
  reg_uMpres_pkg_aux_diffAt (Q := (univ : Set Unit)) (A := fun _ ↦ a) hS
    (reg_uMpres_size_aux_fam hS hre) (reg_uMpres_size_aux_fam hS him) (mem_univ ()) hx

/-- On an open set, the real and imaginary parts of `pdC i a` are the partial derivatives of the
real and imaginary parts of `a`. -/
theorem reg_uMpres_size_aux_pdC_re {S : Set R2} (hS : IsOpen S) {a : R2 → ℂ}
    (hre : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) S)
    (him : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) S) (i : Fin 2) :
    EqOn (fun x ↦ (pdC i a x).re) (pd i (fun y ↦ (a y).re)) S ∧
      EqOn (fun x ↦ (pdC i a x).im) (pd i (fun y ↦ (a y).im)) S :=
  ⟨fun _x hx ↦ (reg_uMpres_pkg_aux_pdC_parts a (reg_uMpres_size_aux_diffAt hS hre him hx) i).1,
    fun _x hx ↦ (reg_uMpres_pkg_aux_pdC_parts a (reg_uMpres_size_aux_diffAt hS hre him hx) i).2⟩

/-- On an open set, `pdC i a` has smooth real and imaginary parts when `a` does. -/
private theorem reg_uMpres_size_aux_pdC_smooth {S : Set R2} (hS : IsOpen S) {a : R2 → ℂ}
    (hre : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) S)
    (him : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) S) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun x ↦ (pdC i a x).re) S ∧ ContDiffOn ℝ ∞ (fun x ↦ (pdC i a x).im) S :=
  ⟨(cnormOn_add_le_aux_smooth hS hre [i]).congr (reg_uMpres_size_aux_pdC_re hS hre him i).1,
    (cnormOn_add_le_aux_smooth hS him [i]).congr (reg_uMpres_size_aux_pdC_re hS hre him i).2⟩

/-- The real and imaginary parts of `parT N φ a` written with real partial derivatives:
`Δ Re a - 2N ∇φ · ∇ Im a - N Im a Δφ` and `Δ Im a + 2N ∇φ · ∇ Re a + N Re a Δφ`. -/
theorem reg_uMpres_size_aux_parT_eq {S : Set R2} (hS : IsOpen S) {a : R2 → ℂ}
    (hre : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) S) (him : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) S)
    (N : ℝ) (φ : R2 → ℝ) :
    EqOn (fun x ↦ (parT N φ a x).re) (fun x ↦
      (pd 0 (pd 0 (fun y ↦ (a y).re)) x + pd 1 (pd 1 (fun y ↦ (a y).re)) x)
        - 2 * N * (pd 0 φ x * pd 0 (fun y ↦ (a y).im) x + pd 1 φ x * pd 1 (fun y ↦ (a y).im) x)
        - N * (a x).im * lap φ x) S ∧
    EqOn (fun x ↦ (parT N φ a x).im) (fun x ↦
      (pd 0 (pd 0 (fun y ↦ (a y).im)) x + pd 1 (pd 1 (fun y ↦ (a y).im)) x)
        + 2 * N * (pd 0 φ x * pd 0 (fun y ↦ (a y).re) x + pd 1 φ x * pd 1 (fun y ↦ (a y).re) x)
        + N * (a x).re * lap φ x) S := by
  have h1 := fun i ↦ reg_uMpres_size_aux_pdC_re hS hre him i
  have hs := fun i ↦ reg_uMpres_size_aux_pdC_smooth hS hre him i
  have h2 := fun i j ↦ reg_uMpres_size_aux_pdC_re hS (hs j).1 (hs j).2 i
  have h2re : ∀ i j, ∀ x ∈ S, (pdC i (pdC j a) x).re = pd i (pd j (fun y ↦ (a y).re)) x :=
    fun i j x hx ↦ by
    rw [show (pdC i (pdC j a) x).re = pd i (fun y ↦ (pdC j a y).re) x from (h2 i j).1 hx]
    exact reg_uMpres_size_aux_pd_congr hS (h1 j).1 hx i
  have h2im : ∀ i j, ∀ x ∈ S, (pdC i (pdC j a) x).im = pd i (pd j (fun y ↦ (a y).im)) x :=
    fun i j x hx ↦ by
    rw [show (pdC i (pdC j a) x).im = pd i (fun y ↦ (pdC j a y).im) x from (h2 i j).2 hx]
    exact reg_uMpres_size_aux_pd_congr hS (h1 j).2 hx i
  constructor
  · intro x hx
    simp only [parT, lapC, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        h2re 0 0 x hx, h2re 1 1 x hx,
      (h1 0).1 hx, (h1 1).1 hx, (h1 0).2 hx, (h1 1).2 hx, Complex.re_ofNat, Complex.im_ofNat]
    ring
  · intro x hx
    simp only [parT, lapC, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        h2im 0 0 x hx, h2im 1 1 x hx,
      (h1 0).1 hx, (h1 1).1 hx, (h1 0).2 hx, (h1 1).2 hx, Complex.re_ofNat, Complex.im_ofNat]
    ring

/-- `parT` loses two derivatives: its parts are bounded in `C^m` by `(2 + 6 · 2^m |N| Φb) α` when
`a` is bounded by `α` and `φ` by `Φb` in `C^{m+2}`. -/
theorem reg_uMpres_size_aux_parT_bound {S : Set R2} (hS : IsOpen S) {a : R2 → ℂ}
    (hre : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) S) (him : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) S)
    (N : ℝ) {φ : R2 → ℝ} (hφ : ContDiffOn ℝ ∞ φ S) (m : ℕ) {α Φb : ℝ} (hα : 0 ≤ α) (hΦ : 0 ≤ Φb)
    (hra : Analysis.cnormOn S (m + 2) (fun y ↦ (a y).re) ≤ ENNReal.ofReal α)
    (hia : Analysis.cnormOn S (m + 2) (fun y ↦ (a y).im) ≤ ENNReal.ofReal α)
    (hφb : Analysis.cnormOn S (m + 2) φ ≤ ENNReal.ofReal Φb) :
    Analysis.cnormOn S m (fun x ↦ (parT N φ a x).re) ≤
      ENNReal.ofReal ((2 + 6 * 2 ^ m * |N| * Φb) * α) ∧
      Analysis.cnormOn S m (fun x ↦ (parT N φ a x).im) ≤
        ENNReal.ofReal ((2 + 6 * 2 ^ m * |N| * Φb) * α) := by
  obtain ⟨heqr, heqi⟩ := reg_uMpres_size_aux_parT_eq hS hre him N φ
  have key : ∀ (u v : R2 → ℝ) (σ : ℝ), |σ| = 1 → ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ v S →
      Analysis.cnormOn S (m + 2) u ≤ ENNReal.ofReal α → Analysis.cnormOn S (m + 2) v ≤
        ENNReal.ofReal α →
      Analysis.cnormOn S m (fun x ↦ (pd 0 (pd 0 u) x + pd 1 (pd 1 u) x)
        + σ * (2 * N) * (pd 0 φ x * pd 0 v x + pd 1 φ x * pd 1 v x) + σ * N * v x * lap φ x)
        ≤ ENNReal.ofReal ((2 + 6 * 2 ^ m * |N| * Φb) * α) := by
    intro u v σ hσ hu hv hub hvb
    have hu0 := ContDiffOn.partialDeriv (k := ∞) hu 0 hS le_rfl
    have hu1 := ContDiffOn.partialDeriv (k := ∞) hu 1 hS le_rfl
    have hu00 := ContDiffOn.partialDeriv (k := ∞) hu0 0 hS le_rfl
    have hu11 := ContDiffOn.partialDeriv (k := ∞) hu1 1 hS le_rfl
    have hv0 := ContDiffOn.partialDeriv (k := ∞) hv 0 hS le_rfl
    have hv1 := ContDiffOn.partialDeriv (k := ∞) hv 1 hS le_rfl
    have hφ0 := ContDiffOn.partialDeriv (k := ∞) hφ 0 hS le_rfl
    have hφ1 := ContDiffOn.partialDeriv (k := ∞) hφ 1 hS le_rfl
    have hφ00 := ContDiffOn.partialDeriv (k := ∞) hφ0 0 hS le_rfl
    have hφ11 := ContDiffOn.partialDeriv (k := ∞) hφ1 1 hS le_rfl
    have hlap : ContDiffOn ℝ ∞ (lap φ) S := hφ00.add hφ11
    have bu00 : Analysis.cnormOn S m (pd 0 (pd 0 u)) ≤ ENNReal.ofReal α :=
      reg_bgScalars_size_aux_pd_le m _ 0 (reg_bgScalars_size_aux_pd_le (m + 1) _ 0 hub)
    have bu11 : Analysis.cnormOn S m (pd 1 (pd 1 u)) ≤ ENNReal.ofReal α :=
      reg_bgScalars_size_aux_pd_le m _ 1 (reg_bgScalars_size_aux_pd_le (m + 1) _ 1 hub)
    have bv : Analysis.cnormOn S m v ≤ ENNReal.ofReal α :=
      (cnormOn_mono_order (by omega) v).trans hvb
    have bv0 : Analysis.cnormOn S m (pd 0 v) ≤ ENNReal.ofReal α :=
      reg_bgScalars_size_aux_pd_le m _ 0 ((cnormOn_mono_order (by omega) v).trans hvb)
    have bv1 : Analysis.cnormOn S m (pd 1 v) ≤ ENNReal.ofReal α :=
      reg_bgScalars_size_aux_pd_le m _ 1 ((cnormOn_mono_order (by omega) v).trans hvb)
    have bφ0 : Analysis.cnormOn S m (pd 0 φ) ≤ ENNReal.ofReal Φb :=
      reg_bgScalars_size_aux_pd_le m _ 0 ((cnormOn_mono_order (by omega) φ).trans hφb)
    have bφ1 : Analysis.cnormOn S m (pd 1 φ) ≤ ENNReal.ofReal Φb :=
      reg_bgScalars_size_aux_pd_le m _ 1 ((cnormOn_mono_order (by omega) φ).trans hφb)
    have bφ00 : Analysis.cnormOn S m (pd 0 (pd 0 φ)) ≤ ENNReal.ofReal Φb :=
      reg_bgScalars_size_aux_pd_le m _ 0 (reg_bgScalars_size_aux_pd_le (m + 1) _ 0 hφb)
    have bφ11 : Analysis.cnormOn S m (pd 1 (pd 1 φ)) ≤ ENNReal.ofReal Φb :=
      reg_bgScalars_size_aux_pd_le m _ 1 (reg_bgScalars_size_aux_pd_le (m + 1) _ 1 hφb)
    have blap : Analysis.cnormOn S m (lap φ) ≤ ENNReal.ofReal (Φb + Φb) :=
      cnormOn_add_le hS hφ00 hφ11 hΦ hΦ bφ00 bφ11
    have T1 : Analysis.cnormOn S m (fun x ↦ pd 0 (pd 0 u) x + pd 1 (pd 1 u) x) ≤
        ENNReal.ofReal (α + α) :=
      cnormOn_add_le hS hu00 hu11 hα hα bu00 bu11
    have P0 : Analysis.cnormOn S m (fun x ↦ pd 0 φ x * pd 0 v x) ≤
        ENNReal.ofReal (2 ^ m * Φb * α) :=
      cnormOn_mul_le hS hφ0 hv0 hΦ hα bφ0 bv0
    have P1 : Analysis.cnormOn S m (fun x ↦ pd 1 φ x * pd 1 v x) ≤
        ENNReal.ofReal (2 ^ m * Φb * α) :=
      cnormOn_mul_le hS hφ1 hv1 hΦ hα bφ1 bv1
    have T2' : Analysis.cnormOn S m (fun x ↦ pd 0 φ x * pd 0 v x + pd 1 φ x * pd 1 v x)
        ≤ ENNReal.ofReal (2 ^ m * Φb * α + 2 ^ m * Φb * α) :=
      cnormOn_add_le hS (hφ0.mul hv0) (hφ1.mul hv1) (by positivity) (by positivity) P0 P1
    have T2 : Analysis.cnormOn S m (fun x ↦
        σ * (2 * N) * (pd 0 φ x * pd 0 v x + pd 1 φ x * pd 1 v x))
        ≤ ENNReal.ofReal (|σ * (2 * N)| * (2 ^ m * Φb * α + 2 ^ m * Φb * α)) :=
      cnormOn_const_mul_le _ T2'
    have T3a : Analysis.cnormOn S m (fun x ↦ σ * N * v x) ≤ ENNReal.ofReal (|σ * N| * α) :=
      cnormOn_const_mul_le _ bv
    have T3 : Analysis.cnormOn S m (fun x ↦ σ * N * v x * lap φ x) ≤
        ENNReal.ofReal (2 ^ m * (|σ * N| * α) * (Φb + Φb)) :=
      cnormOn_mul_le hS (contDiffOn_const.mul hv) hlap (by positivity) (by positivity) T3a blap
    have T12 :=
      cnormOn_add_le hS (hu00.add hu11) (contDiffOn_const.mul ((hφ0.mul hv0).add (hφ1.mul hv1)))
      (by positivity) (by positivity) T1 T2
    have T123 :=
      cnormOn_add_le hS ((hu00.add hu11).add
          (contDiffOn_const.mul ((hφ0.mul hv0).add (hφ1.mul hv1))))
      ((contDiffOn_const.mul hv).mul hlap) (by positivity) (by positivity) T12 T3
    refine T123.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [abs_mul, hσ, one_mul, abs_two]
    exact le_of_eq (by ring)
  constructor
  · rw [cnormOn_congr hS heqr]
    have := key (fun y ↦ (a y).re) (fun y ↦ (a y).im) (-1) (by norm_num) hre him hra hia
    refine le_trans (le_of_eq (cnormOn_congr hS (fun x _ ↦ ?_) m)) this
    ring
  · rw [cnormOn_congr hS heqi]
    have := key (fun y ↦ (a y).im) (fun y ↦ (a y).re) 1 (by norm_num) him hre hia hra
    refine le_trans (le_of_eq (cnormOn_congr hS (fun x _ ↦ ?_) m)) this
    ring

/-- The scaled phase `l X` of a polynomial phase with `‖Xt‖ ≤ R` is smooth, with `C^m` norm on the
ball at most a constant `Φb`. -/
theorem reg_uMpres_size_aux_phi (Mdeg : ℕ) (R r₀ : ℝ) (l m : ℕ) : ∃ Φb : ℝ, 0 ≤ Φb ∧
    ∀ (Xt : Analysis.Poly Mdeg), ‖Xt‖ ≤ R →
      ContDiff ℝ ∞ (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) ∧
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) ≤
        ENNReal.ofReal Φb := by
  obtain ⟨CX, hCX0, hCX⟩ := cnormOn_polyEval_le Mdeg m r₀
  refine ⟨|(l : ℝ)| * (CX * |R|), by positivity, fun Xt hXt ↦
      ⟨contDiff_const.mul (Analysis.D3_2_equiv_aux2 Xt), ?_⟩⟩
  have h1 := cnormOn_const_mul_le (l : ℝ) (hCX Xt)
  refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
  exact mul_le_mul_of_nonneg_left (hXt.trans (le_abs_self R)) hCX0

/-- The denominator `N^2 |∇(l X)|^2` is smooth and bounded in `C^m` on the ball, and lies between
`N^2 l^2 c` and a constant `Dn` when `|∇X|^2 ≥ c`. -/
private theorem reg_uMpres_size_aux_den (Mdeg : ℕ) (N R c r₀ : ℝ) (l m : ℕ) : ∃ Dn : ℝ, 0 ≤ Dn ∧
    ∀ (Xt : Analysis.Poly Mdeg), ‖Xt‖ ≤ R →
    (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt) x) →
      ContDiffOn ℝ ∞ (fun x ↦ N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x)
        (ball (0 : R2) r₀) ∧
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x) ≤
        ENNReal.ofReal Dn ∧
      ∀ x ∈ ball (0 : R2) r₀, N ^ 2 * (l : ℝ) ^ 2 * c ≤
        N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x ∧
        N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x ≤ Dn := by
  obtain ⟨Φb, hΦ0, hΦ⟩ := reg_uMpres_size_aux_phi Mdeg R r₀ l (m + 1)
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  refine ⟨|N ^ 2| * (2 ^ m * Φb * Φb + 2 ^ m * Φb * Φb), by positivity, fun Xt hXt hnd ↦ ?_⟩
  obtain ⟨hφs, hφb⟩ := hΦ Xt hXt
  have hφS : ContDiffOn ℝ ∞ (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) (ball (0 : R2) r₀) :=
    hφs.contDiffOn
  have h0 := ContDiffOn.partialDeriv (k := ∞) hφS 0 hS le_rfl
  have h1 := ContDiffOn.partialDeriv (k := ∞) hφS 1 hS le_rfl
  have b0 := reg_bgScalars_size_aux_pd_le m _ 0 hφb
  have b1 := reg_bgScalars_size_aux_pd_le m _ 1 hφb
  have hsq : Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
      pd 0 (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x *
      pd 0 (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x +
        pd 1 (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x *
      pd 1 (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x) ≤ ENNReal.ofReal (2 ^ m * Φb * Φb +
        2 ^ m * Φb * Φb) :=
    cnormOn_add_le hS (h0.mul h0) (h1.mul h1) (by positivity) (by positivity)
      (cnormOn_mul_le hS h0 h0 hΦ0 hΦ0 b0 b0) (cnormOn_mul_le hS h1 h1 hΦ0 hΦ0 b1 b1)
  have heq : EqOn (fun x ↦ N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x)
      (fun x ↦ N ^ 2 * (pd 0 (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x *
        pd 0 (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x +
          pd 1 (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x *
        pd 1 (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x)) (ball (0 : R2) r₀) := fun x _ ↦ by
    simp only [gradSq, sq]
  have hden_le := (le_of_eq (cnormOn_congr hS heq m)).trans
      (cnormOn_const_mul_le (N ^ 2) hsq)
  refine ⟨(contDiffOn_const.mul ((h0.mul h0).add (h1.mul h1))).congr heq,
      hden_le, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hdiff : DifferentiableAt ℝ (Analysis.Poly.eval Xt) x :=
      ((Analysis.D3_2_equiv_aux2 Xt).differentiable (by simp)).differentiableAt
    rw [reg_uMpres_pkg_aux_gradSq_smul _ _ _ hdiff, mul_assoc]
    exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hnd x hx) (sq_nonneg _)) (sq_nonneg _)
  · have := abs_iterPartial_le_of_cnormOn (by positivity) hden_le [] (by simp) x hx
    exact (le_abs_self _).trans this

/-- The inverse of the denominator `N^2 |∇(l X)|^2` is smooth and bounded in `C^m` on the ball when
`N`, `l` and `c` are nonzero and `|∇X|^2 ≥ c`. -/
theorem reg_uMpres_size_aux_inv (Mdeg : ℕ) (N R c r₀ : ℝ) (l m : ℕ) : ∃ Bi : ℝ, 0 ≤ Bi ∧
    ∀ (Xt : Analysis.Poly Mdeg), ‖Xt‖ ≤ R →
    (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt) x) →
      N ≠ 0 → l ≠ 0 → 0 < c →
      ContDiffOn ℝ ∞ (fun x ↦ (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x)⁻¹)
        (ball (0 : R2) r₀) ∧
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x)⁻¹) ≤
        ENNReal.ofReal Bi := by
  by_cases hgood : N ≠ 0 ∧ l ≠ 0 ∧ 0 < c
  swap
  · refine ⟨0, le_rfl, fun Xt _ _ hN hl hc ↦ (hgood ⟨hN, hl, hc⟩).elim⟩
  obtain ⟨hN, hl, hc⟩ := hgood
  obtain ⟨Dn, _, hDn⟩ := reg_uMpres_size_aux_den Mdeg N R c r₀ l m
  set lo : ℝ := N ^ 2 * (l : ℝ) ^ 2 * c
  have hlo : 0 < lo := by positivity
  set Ω : Set (Fin 1 → ℝ) := {y | lo / 2 < y 0}
  set K : Set (Fin 1 → ℝ) := Set.pi univ (fun _ ↦ Icc lo (max lo Dn))
  have hΩ : IsOpen Ω := isOpen_lt continuous_const (continuous_apply 0)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKc : Convex ℝ K := convex_pi fun _ _ ↦ convex_Icc _ _
  have hKΩ : K ⊆ Ω := fun y hy ↦ by grind
  have hF : ContDiffOn ℝ ∞ (fun y : Fin 1 → ℝ ↦ (y 0)⁻¹) Ω :=
    (contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 1)).contDiffOn.inv fun y hy ↦ by grind
  obtain ⟨B, L, hB, -, H⟩ := localOp_bound (fun y : Fin 1 → ℝ ↦ (y 0)⁻¹) hΩ hK hKc hKΩ hF m Dn
  refine ⟨B, hB, fun Xt hXt hnd _ _ _ ↦ ?_⟩
  obtain ⟨hds, hdb, hdv⟩ := hDn Xt hXt hnd
  have hne : ∀ x ∈ ball (0 : R2) r₀,
      N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x ≠ 0 :=
    fun x hx ↦ ne_of_gt (hlo.trans_le (hdv x hx).1)
  refine ⟨hds.inv hne, ?_⟩
  have hu := H (ball (0 : R2) r₀) isOpen_ball (fun _ ↦ fun x ↦
      N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x)
    (fun _ ↦ fun x ↦ N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x)
    (fun _ ↦ hds) (fun _ ↦ hds)
    (fun x hx i _ ↦ ⟨(hdv x hx).1, (hdv x hx).2.trans (le_max_right _ _)⟩)
    (fun x hx i _ ↦ ⟨(hdv x hx).1, (hdv x hx).2.trans (le_max_right _ _)⟩)
    (fun _ ↦ hdb) (fun _ ↦ hdb)
  exact hu.1

/-- The terms `parA` and partial sums `parAK` for the phase `l X` have smooth real and imaginary
parts on the ball when `g` is smooth and the phase gradient is nondegenerate. -/
theorem reg_uMpres_size_aux_parA_smooth {Mdeg : ℕ} {N c r₀ : ℝ} {l : ℕ}
    {Xt : Analysis.Poly Mdeg} {g : R2 → ℝ}
    (hnd : ∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt) x) (hN : N ≠ 0)
    (hl : l ≠ 0) (hc : 0 < c)
    (hg : ContDiffOn ℝ ∞ g (ball (0 : R2) r₀)) :
    (∀ k : ℕ, ContDiffOn ℝ ∞ (fun x ↦ (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g k x).re)
      (ball (0 : R2) r₀) ∧
      ContDiffOn ℝ ∞ (fun x ↦ (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g k x).im)
        (ball (0 : R2) r₀)) ∧
    (∀ K : ℕ, ContDiffOn ℝ ∞ (fun x ↦
      (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g K x).re)
      (ball (0 : R2) r₀) ∧
      ContDiffOn ℝ ∞ (fun x ↦ (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g K x).im)
        (ball (0 : R2) r₀)) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  have hgF := reg_uMpres_size_aux_fam hS hg
  have hφF :=
    reg_uMpres_size_aux_fam hS ((contDiff_const.mul (Analysis.D3_2_equiv_aux2 Xt)).contDiffOn :
    ContDiffOn ℝ ∞ (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) (ball (0 : R2) r₀))
  have hden : ∀ p ∈ (univ : Set Unit), ∀ x ∈ ball (0 : R2) r₀,
      N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x ≠ 0 := by
    intro _ _ x hx
    have hdiff : DifferentiableAt ℝ (Analysis.Poly.eval Xt) x :=
      ((Analysis.D3_2_equiv_aux2 Xt).differentiable (by simp)).differentiableAt
    rw [reg_uMpres_pkg_aux_gradSq_smul _ _ _ hdiff]
    have hcx : 0 < gradSq (Analysis.Poly.eval Xt) x := hc.trans_le (hnd x hx)
    positivity
  refine ⟨fun k ↦ ?_, fun K ↦ ?_⟩
  · have h := reg_uMpres_pkg_aux_parA hS hgF hφF N hden k
    exact ⟨h.1.smooth () (mem_univ _), h.2.smooth () (mem_univ _)⟩
  · have h := reg_uMpres_pkg_aux_parAK hS hgF hφF N hden K
    exact ⟨h.1.smooth () (mem_univ _), h.2.smooth () (mem_univ _)⟩

/-- Each term `parA N (l X) g k` is bounded by `A β` in `C^m` on the ball when `g` is bounded by `β`
in `C^{m + 2k}`. -/
theorem reg_uMpres_size_aux_parA_bound (Mdeg : ℕ) (N R c r₀ : ℝ) (l : ℕ) :
    ∀ k m : ℕ, ∃ A : ℝ, 0 ≤ A ∧
    ∀ (Xt : Analysis.Poly Mdeg) (g : R2 → ℝ) (β : ℝ), 0 ≤ β → ‖Xt‖ ≤ R →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt) x) → N ≠ 0 → l ≠ 0 → 0 < c →
      ContDiffOn ℝ ∞ g (ball (0 : R2) r₀) → Analysis.cnormOn (ball (0 : R2) r₀) (m + 2 * k) g ≤
        ENNReal.ofReal β →
      Analysis.cnormOn (ball (0 : R2) r₀) m
          (fun x ↦ (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g k x).re) ≤
            ENNReal.ofReal (A * β) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m
          (fun x ↦ (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g k x).im) ≤
            ENNReal.ofReal (A * β) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  intro k
  induction k with
  | zero =>
    intro m
    obtain ⟨Bi, hBi0, hBi⟩ := reg_uMpres_size_aux_inv Mdeg N R c r₀ l m
    refine ⟨2 ^ m * Bi, by positivity, fun Xt g β hβ hXt hnd hN hl hc hg hgb ↦ ?_⟩
    simp only [Nat.mul_zero, Nat.add_zero] at hgb
    obtain ⟨hinvs, hinvb⟩ := hBi Xt hXt hnd hN hl hc
    have hre : EqOn (fun x ↦ (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g 0 x).re)
        (fun x ↦ (-1) * (g x * (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x)⁻¹))
          (ball (0 : R2) r₀) :=
      fun x _ ↦ by
        change (-((g x : ℂ) /
            ((N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x : ℝ) : ℂ))).re = _
        rw [Complex.neg_re, Complex.div_ofReal_re, Complex.ofReal_re, div_eq_mul_inv]; ring
    have him : EqOn (fun x ↦ (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g 0 x).im)
        (fun _ ↦ (0 : ℝ)) (ball (0 : R2) r₀) :=
      fun x _ ↦ by
        change (-((g x : ℂ) /
            ((N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x : ℝ) : ℂ))).im = _
        rw [Complex.neg_im, Complex.div_ofReal_im, Complex.ofReal_im, zero_div, neg_zero]
    constructor
    · rw [cnormOn_congr hS hre]
      have h1 := cnormOn_mul_le hS hg hinvs hβ hBi0 hgb hinvb
      have h2 := cnormOn_const_mul_le (-1 : ℝ) h1
      refine h2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      simp; ring
    · rw [cnormOn_congr hS him]
      refine (cnormOn_const_le _ m 0).trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [abs_zero]; positivity
  | succ k ih =>
    intro m
    obtain ⟨A', hA'0, hA'⟩ := ih (m + 2)
    obtain ⟨Φb, hΦ0, hΦ⟩ := reg_uMpres_size_aux_phi Mdeg R r₀ l (m + 2)
    obtain ⟨Bi, hBi0, hBi⟩ := reg_uMpres_size_aux_inv Mdeg N R c r₀ l m
    refine ⟨2 ^ m * ((2 + 6 * 2 ^ m * |N| * Φb) * A') * Bi, by positivity,
      fun Xt g β hβ hXt hnd hN hl hc hg hgb ↦ ?_⟩
    have hgb' : Analysis.cnormOn (ball (0 : R2) r₀) (m + 2 + 2 * k) g ≤ ENNReal.ofReal β := by grind
    obtain ⟨bre, bim⟩ := hA' Xt g β hβ hXt hnd hN hl hc hg hgb'
    obtain ⟨hφs, hφb⟩ := hΦ Xt hXt
    obtain ⟨hinvs, hinvb⟩ := hBi Xt hXt hnd hN hl hc
    obtain ⟨hks, -⟩ := reg_uMpres_size_aux_parA_smooth hnd hN hl hc hg
    obtain ⟨hkre, hkim⟩ := hks k
    obtain ⟨pre, pim⟩ := reg_uMpres_size_aux_parT_bound hS hkre hkim N hφs.contDiffOn m
        (by positivity) hΦ0 bre bim hφb
    have hTs := reg_uMpres_pkg_aux_parT hS ⟨reg_uMpres_size_aux_fam hS hkre,
        reg_uMpres_size_aux_fam hS hkim⟩
      (reg_uMpres_size_aux_fam hS hφs.contDiffOn) N
    have hTre := hTs.1.smooth () (mem_univ _)
    have hTim := hTs.2.smooth () (mem_univ _)
    have hre : EqOn (fun x ↦ (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g (k + 1) x).re)
        (fun x ↦ (parT N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y)
          (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g k) x).re *
          (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x)⁻¹) (ball (0 : R2) r₀) :=
      fun x _ ↦ by
        change (parT N _ _ x / ((N ^ 2 * gradSq _ x : ℝ) : ℂ)).re = _
        rw [Complex.div_ofReal_re, div_eq_mul_inv]
    have him : EqOn (fun x ↦ (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g (k + 1) x).im)
        (fun x ↦ (parT N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y)
          (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g k) x).im *
          (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x)⁻¹) (ball (0 : R2) r₀) :=
      fun x _ ↦ by
        change (parT N _ _ x / ((N ^ 2 * gradSq _ x : ℝ) : ℂ)).im = _
        rw [Complex.div_ofReal_im, div_eq_mul_inv]
    have hfin : 2 ^ m * ((2 + 6 * 2 ^ m * |N| * Φb) * (A' * β)) * Bi =
        2 ^ m * ((2 + 6 * 2 ^ m * |N| * Φb) * A') * Bi * β := by ring
    constructor
    · rw [cnormOn_congr hS hre]
      exact (cnormOn_mul_le hS hTre hinvs (by positivity) hBi0 pre hinvb).trans
          (ENNReal.ofReal_le_ofReal hfin.le)
    · rw [cnormOn_congr hS him]
      exact (cnormOn_mul_le hS hTim hinvs (by positivity) hBi0 pim hinvb).trans
          (ENNReal.ofReal_le_ofReal hfin.le)

/-- The partial sum `parAK N (l X) g K` is bounded by `A β` in `C^m` on the ball when `g` is bounded
by `β` in `C^{m + 2K}`. -/
theorem reg_uMpres_size_aux_parAK_bound (Mdeg : ℕ) (N R c r₀ : ℝ) (l Kdeg m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ (Xt : Analysis.Poly Mdeg) (g : R2 → ℝ) (β : ℝ), 0 ≤ β → ‖Xt‖ ≤ R →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt) x) → N ≠ 0 → l ≠ 0 → 0 < c →
      ContDiffOn ℝ ∞ g (ball (0 : R2) r₀) → Analysis.cnormOn (ball (0 : R2) r₀) (m + 2 * Kdeg) g ≤
        ENNReal.ofReal β →
      Analysis.cnormOn (ball (0 : R2) r₀) m
          (fun x ↦ (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g Kdeg x).re) ≤
            ENNReal.ofReal (A * β) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m
          (fun x ↦ (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g Kdeg x).im) ≤
            ENNReal.ofReal (A * β) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  choose A hA0 hA using reg_uMpres_size_aux_parA_bound Mdeg N R c r₀ l
  refine ⟨∑ k ∈ Finset.range (Kdeg + 1), A k m, Finset.sum_nonneg (fun k _ ↦ hA0 k m),
    fun Xt g β hβ hXt hnd hN hl hc hg hgb ↦ ?_⟩
  obtain ⟨hks, -⟩ := reg_uMpres_size_aux_parA_smooth hnd hN hl hc hg
  have hk : ∀ k ∈ Finset.range (Kdeg + 1),
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g k x).re) ≤
          ENNReal.ofReal (A k m * β) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
          (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g k x).im) ≤
          ENNReal.ofReal (A k m * β) := fun k hk ↦ by
    have hkle : k ≤ Kdeg := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact hA k m Xt g β hβ hXt hnd hN hl hc hg ((cnormOn_mono_order (by omega) g).trans hgb)
  have hre : EqOn (fun x ↦ (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g Kdeg x).re)
      (fun x ↦ ∑ k ∈ Finset.range (Kdeg + 1),
        (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g k x).re)
      (ball (0 : R2) r₀) := fun x _ ↦ by simp only [parAK, Complex.re_sum]
  have him : EqOn (fun x ↦ (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g Kdeg x).im)
      (fun x ↦ ∑ k ∈ Finset.range (Kdeg + 1),
        (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g k x).im)
      (ball (0 : R2) r₀) := fun x _ ↦ by simp only [parAK, Complex.im_sum]
  rw [cnormOn_congr hS hre m, cnormOn_congr hS him m, Finset.sum_mul]
  exact ⟨cnormOn_sum_le hS _ (fun k x ↦
      (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g k x).re)
      (fun k _ ↦ (hks k).1) (fun k ↦ A k m * β) (fun k _ ↦ mul_nonneg (hA0 k m) hβ)
        (fun k hk' ↦ (hk k hk').1),
    cnormOn_sum_le hS _ (fun k x ↦ (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g k x).im)
      (fun k _ ↦ (hks k).2) (fun k ↦ A k m * β) (fun k _ ↦ mul_nonneg (hA0 k m) hβ)
        (fun k hk' ↦ (hk k hk').2)⟩

/-- The complex velocity envelope `uMenvC` for the phase `l X` is smooth and bounded by `E β` in
`C^m` on the ball when `g` is bounded by `β` in `C^{m + 1 + 2K}`. -/
theorem reg_uMpres_size_aux_uMenvC_bound (Mdeg : ℕ) (N R c r₀ : ℝ) (l Kdeg m : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧
    ∀ (Xt : Analysis.Poly Mdeg) (g : R2 → ℝ) (β : ℝ), 0 ≤ β → ‖Xt‖ ≤ R →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt) x) → N ≠ 0 → l ≠ 0 → 0 < c →
      ContDiffOn ℝ ∞ g (ball (0 : R2) r₀) →
      Analysis.cnormOn (ball (0 : R2) r₀) (m + 1 + 2 * Kdeg) g ≤
        ENNReal.ofReal β →
      ∀ i : Fin 2,
        (ContDiffOn ℝ ∞ (fun x ↦
          (uMenvC Kdeg N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g i x).re)
          (ball (0 : R2) r₀) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) m
            (fun x ↦ (uMenvC Kdeg N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g i x).re) ≤
              ENNReal.ofReal (E * β)) ∧
        (ContDiffOn ℝ ∞ (fun x ↦
          (uMenvC Kdeg N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g i x).im)
          (ball (0 : R2) r₀) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) m
            (fun x ↦ (uMenvC Kdeg N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g i x).im) ≤
              ENNReal.ofReal (E * β)) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  obtain ⟨A1, hA10, hA1⟩ := reg_uMpres_size_aux_parAK_bound Mdeg N R c r₀ l Kdeg (m + 1)
  obtain ⟨A0, hA00, hA0⟩ := reg_uMpres_size_aux_parAK_bound Mdeg N R c r₀ l Kdeg m
  obtain ⟨Φb, hΦ0, hΦ⟩ := reg_uMpres_size_aux_phi Mdeg R r₀ l (m + 1)
  refine ⟨A1 + |N| * (2 ^ m * Φb * A0), by positivity, fun Xt g β hβ hXt hnd hN hl hc hg hgb i ↦ ?_⟩
  have hgb1 : Analysis.cnormOn (ball (0 : R2) r₀) (m + 1 + 2 * Kdeg) g ≤ ENNReal.ofReal β := hgb
  have hgb0 : Analysis.cnormOn (ball (0 : R2) r₀) (m + 2 * Kdeg) g ≤ ENNReal.ofReal β :=
    (cnormOn_mono_order (by omega) g).trans hgb
  obtain ⟨b1re, b1im⟩ := hA1 Xt g β hβ hXt hnd hN hl hc hg hgb1
  obtain ⟨b0re, b0im⟩ := hA0 Xt g β hβ hXt hnd hN hl hc hg hgb0
  obtain ⟨hφs, hφb⟩ := hΦ Xt hXt
  obtain ⟨-, hKs⟩ := reg_uMpres_size_aux_parA_smooth hnd hN hl hc hg
  obtain ⟨hKre, hKim⟩ := hKs Kdeg
  have hgF := reg_uMpres_size_aux_fam hS hg
  have hφF := reg_uMpres_size_aux_fam hS (hφs.contDiffOn : ContDiffOn ℝ ∞ _ (ball (0 : R2) r₀))
  have hden : ∀ p ∈ (univ : Set Unit), ∀ x ∈ ball (0 : R2) r₀,
      N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x ≠ 0 := by
    intro _ _ x hx
    have hdiff : DifferentiableAt ℝ (Analysis.Poly.eval Xt) x :=
      ((Analysis.D3_2_equiv_aux2 Xt).differentiable (by simp)).differentiableAt
    rw [reg_uMpres_pkg_aux_gradSq_smul _ _ _ hdiff]
    have hcx : 0 < gradSq (Analysis.Poly.eval Xt) x := hc.trans_le (hnd x hx)
    positivity
  have hW := reg_uMpres_pkg_aux_uMenvC hS hgF hφF N hden Kdeg i
  have hWre := hW.1.smooth () (mem_univ _)
  have hWim := hW.2.smooth () (mem_univ _)
  have hpd := reg_uMpres_size_aux_pdC_re hS hKre hKim i
  have hre : EqOn (fun x ↦ (uMenvC Kdeg N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g i x).re)
      (fun x ↦ pd i (fun y ↦ (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g Kdeg y).re) x
        + (-N) * (pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x *
          (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g Kdeg x).im)) (ball (0 :
            R2) r₀) := fun x hx ↦ by
    have e1 : (pdC i (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g Kdeg) x).re = _ :=
      hpd.1 hx
    simp only [uMenvC, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, e1]
    ring
  have him : EqOn (fun x ↦ (uMenvC Kdeg N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g i x).im)
      (fun x ↦ pd i (fun y ↦ (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g Kdeg y).im) x
        + N * (pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) x *
          (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g Kdeg x).re)) (ball (0 :
            R2) r₀) := fun x hx ↦ by
    have e2 : (pdC i (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g Kdeg) x).im = _ :=
      hpd.2 hx
    simp only [uMenvC, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, e2]
    ring
  have hφ0s := ContDiffOn.partialDeriv (k := ∞)
      (hφs.contDiffOn : ContDiffOn ℝ ∞ _ (ball (0 : R2) r₀)) i hS le_rfl
  have bφ : Analysis.cnormOn (ball (0 : R2) r₀) m
      (pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y)) ≤
      ENNReal.ofReal Φb :=
    reg_bgScalars_size_aux_pd_le m _ i hφb
  have hfin : A1 * β + |N| * (2 ^ m * Φb * (A0 * β)) = (A1 + |N| * (2 ^ m * Φb * A0)) * β := by ring
  have hfin' : A1 * β + |-N| * (2 ^ m * Φb * (A0 * β)) = (A1 + |N| * (2 ^ m * Φb * A0)) * β := by
    rw [abs_neg]; ring
  refine ⟨⟨hWre, ?_⟩, ⟨hWim, ?_⟩⟩
  · rw [cnormOn_congr hS hre m]
    have t1 := reg_bgScalars_size_aux_pd_le m _ i b1re
    have t2 := cnormOn_const_mul_le (-N)
        (cnormOn_mul_le hS hφ0s hKim hΦ0 (by positivity) bφ b0im)
    exact (cnormOn_add_le hS (ContDiffOn.partialDeriv (k := ∞) hKre i hS le_rfl)
        (contDiffOn_const.mul (hφ0s.mul hKim))
      (by positivity) (by positivity) t1 t2).trans (ENNReal.ofReal_le_ofReal hfin'.le)
  · rw [cnormOn_congr hS him m]
    have t1 := reg_bgScalars_size_aux_pd_le m _ i b1im
    have t2 :=
      cnormOn_const_mul_le N
          (cnormOn_mul_le hS hφ0s hKre hΦ0 (by positivity) bφ b0re)
    exact (cnormOn_add_le hS (ContDiffOn.partialDeriv (k := ∞) hKim i hS le_rfl)
        (contDiffOn_const.mul (hφ0s.mul hKre))
      (by positivity) (by positivity) t1 t2).trans (ENNReal.ofReal_le_ofReal hfin.le)

/-- The approximate velocity presentation of a packaged presentation of size `β` in `C^{n + 2M + 1}`
has `C^n` norm at most `C β`, uniformly over data with `RegData` on intervals of length at most `T`.
-/
theorem reg_uMpres_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (l n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (P : Analysis.Pres) (β : ℝ), 0 ≤ β →
      PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) P →
      PresSize (Icc B.tIn τ) (n + 2 * p.M + 1) β P →
      ∀ (m s : Fin 2), ∀ t ∈ Icc B.tIn τ,
        Analysis.cnorm n ((uMpres p.M D.X N P m).g l s t) ≤ ENNReal.ofReal (C * β) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  obtain ⟨E, hE0, hE⟩ := reg_uMpres_size_aux_uMenvC_bound p.M N R c r₀ l p.M n
  refine ⟨E + E, by positivity, fun B D τ _ h P β hβ hP hPs m s t ht ↦ ?_⟩
  have hρr : γ * p.ell < r₀ := h.radii
  have hsub : Raw.seedSupp Pr p B D t ⊆ closedBall (0 : R2) (γ * p.ell) := seedSupp_subset h t ht
  by_cases hNl : N = 0 ∨ l = 0
  · have hzero : (uMpres p.M D.X N P m).g l s t = fun _ ↦ 0 := by
      funext x
      refine reg_uMpres_pkg_aux_out_zero p.M D.X N P m l s t isOpen_univ (fun q ↦ ?_) x (mem_univ x)
      refine reg_uMpres_pkg_aux_parAK_deg N _ _ (fun y ↦ ?_) p.M
      rcases hNl with hN | hl
      · simp [hN]
      · subst hl
        have : (fun y : R2 ↦ ((0 : ℕ) : ℝ) * D.X t y) = fun _ ↦ 0 := by funext y; simp
        rw [this]
        simp [gradSq, pd]
    rw [hzero, ← Analysis.cnormOn_univ]
    refine (cnormOn_const_le _ n 0).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [abs_zero]; positivity
  · obtain ⟨hN, hl⟩ := not_or.1 hNl
    have hXt : ‖D.Xt t‖ ≤ R := h.Xt_bd t ht
    have hnd : ∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval (D.Xt t)) x :=
      fun x hx ↦ h.nondeg t ht x hx
    have hc : 0 < c := h.c_pos
    have hq : ∀ q : Fin 2,
        (ContDiffOn ℝ ∞ (fun x ↦ (uMpacket p.M N (fun y ↦ (l : ℝ) * D.X t y) (P.g l q t) m x).1)
          (ball (0 : R2) r₀) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) n
            (fun x ↦ (uMpacket p.M N (fun y ↦ (l : ℝ) * D.X t y) (P.g l q t) m x).1) ≤
              ENNReal.ofReal (E * β)) ∧
        (ContDiffOn ℝ ∞ (fun x ↦ (uMpacket p.M N (fun y ↦ (l : ℝ) * D.X t y) (P.g l q t) m x).2)
          (ball (0 : R2) r₀) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) n
            (fun x ↦ (uMpacket p.M N (fun y ↦ (l : ℝ) * D.X t y) (P.g l q t) m x).2) ≤
              ENNReal.ofReal (E * β)) := by
      intro q
      have hg : ContDiffOn ℝ ∞ (P.g l q t) (ball (0 : R2) r₀) :=
        ((hP.fam l q).smooth t ht).mono (subset_univ _)
      have hgb : Analysis.cnormOn (ball (0 : R2) r₀) (n + 1 + 2 * p.M) (P.g l q t) ≤
          ENNReal.ofReal β :=
        reg_presGrad_size_aux_le_of_cnorm _ (by omega) _ (hPs l q t ht)
      have hW := hE (D.Xt t) (P.g l q t) β hβ hXt hnd hN hl hc hg hgb
      obtain ⟨⟨h0rs, h0rb⟩, ⟨h0is, h0ib⟩⟩ := hW 0
      obtain ⟨⟨h1rs, h1rb⟩, ⟨h1is, h1ib⟩⟩ := hW 1
      by_cases hm : m = 0
      · subst hm
        constructor
        · simpa only [uMpacket, ite_true, KinData.X] using (⟨h1is, h1ib⟩ : _ ∧ _)
        · simpa only [uMpacket, ite_true, KinData.X] using reg_uFrPres_size_aux_neg ⟨h1rs, h1rb⟩
      · constructor
        · simpa only [uMpacket, ite_eq_right hm, KinData.X] using
            reg_uFrPres_size_aux_neg ⟨h0is, h0ib⟩
        · simpa only [uMpacket, ite_eq_right hm, KinData.X] using (⟨h0rs, h0rb⟩ : _ ∧ _)
    have hterm := fun q : Fin 2 ↦ reg_uFrPres_size_aux_requad (hq q).1 (hq q).2 q s
    have hsum : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ ∑ q : Fin 2,
        requad q (uMpacket p.M N (fun y ↦ (l : ℝ) * D.X t y) (P.g l q t) m x).1
          (uMpacket p.M N (fun y ↦ (l : ℝ) * D.X t y) (P.g l q t) m x).2 s) ≤
            ENNReal.ofReal (∑ _ : Fin 2, E * β) :=
      cnormOn_sum_le hS Finset.univ _ (fun q _ ↦ (hterm q).1) (fun _ ↦ E * β)
        (fun _ _ ↦ by positivity)
        (fun q _ ↦ (hterm q).2)
    have hvan : ∀ x : R2, γ * p.ell < ‖x‖ → (uMpres p.M D.X N P m).g l s t x = 0 := by
      intro x hx
      have hUo : IsOpen (closedBall (0 : R2) (γ * p.ell))ᶜ := isClosed_closedBall.isOpen_compl
      refine reg_uMpres_pkg_aux_out_zero p.M D.X N P m l s t hUo (fun q y hy ↦ ?_) x ?_
      · exact reg_uMpres_pkg_aux_parAK_zero N _ _ hUo
          (fun z hz ↦ image_eq_zero_of_notMem_tsupport fun h' ↦
            hz ((hP.supp l q t ht).trans hsub h')) p.M y hy
      · rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; exact hx
    rw [cnorm_eq_cnormOn_ball_of_vanish hρr hvan n]
    refine hsum.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    simp; ring

/-- The scaled phases `l X₁` and `l X₂` of two polynomial phases within `δ` differ by at most `Cφ δ`
in `C^m` on the ball. -/
theorem reg_uMpres_lip_aux_phi_sub (Mdeg : ℕ) (r₀ : ℝ) (l m : ℕ) : ∃ Cφ : ℝ, 0 ≤ Cφ ∧
    ∀ (Xt₁ Xt₂ : Analysis.Poly Mdeg) (δ : ℝ), ‖Xt₁ - Xt₂‖ ≤ δ →
      ContDiff ℝ ∞ (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y -
        (l : ℝ) * Analysis.Poly.eval Xt₂ y) ∧
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun y ↦
        (l : ℝ) * Analysis.Poly.eval Xt₁ y - (l : ℝ) * Analysis.Poly.eval Xt₂ y) ≤
        ENNReal.ofReal (Cφ * δ) := by
  obtain ⟨CX, hCX0, hCX⟩ := cnormOn_polyEval_le Mdeg m r₀
  refine ⟨|(l : ℝ)| * CX, by positivity, fun Xt₁ Xt₂ δ hδ ↦ ⟨?_, ?_⟩⟩
  · exact (contDiff_const.mul (Analysis.D3_2_equiv_aux2 Xt₁)).sub
        (contDiff_const.mul (Analysis.D3_2_equiv_aux2 Xt₂))
  · have heq : (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y - (l : ℝ) * Analysis.Poly.eval Xt₂ y) =
        fun y ↦ (l : ℝ) * Analysis.Poly.eval (Xt₁ - Xt₂) y := by
      funext y; rw [← polyEval_sub]; ring
    rw [heq]
    refine (cnormOn_const_mul_le (l : ℝ) (hCX _)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ hCX0) (abs_nonneg _)

/-- The denominators `N^2 |∇(l X)|^2` of two phases within `δ` differ by at most `Cd δ` in `C^m` on
the ball. -/
private theorem reg_uMpres_lip_aux_den_sub (Mdeg : ℕ) (N R r₀ : ℝ) (l m : ℕ) : ∃ Cd : ℝ, 0 ≤ Cd ∧
    ∀ (Xt₁ Xt₂ : Analysis.Poly Mdeg) (δ : ℝ), 0 ≤ δ → ‖Xt₁‖ ≤ R → ‖Xt₂‖ ≤ R → ‖Xt₁ - Xt₂‖ ≤ δ →
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x
        - N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x) ≤
          ENNReal.ofReal (Cd * δ) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  obtain ⟨Φb, hΦ0, hΦ⟩ := reg_uMpres_size_aux_phi Mdeg R r₀ l (m + 1)
  obtain ⟨Cφ, hCφ0, hCφ⟩ := reg_uMpres_lip_aux_phi_sub Mdeg r₀ l (m + 1)
  refine ⟨|N ^ 2| * (2 ^ m * Cφ * (Φb + Φb) + 2 ^ m * Cφ * (Φb + Φb)), by positivity,
    fun Xt₁ Xt₂ δ hδ h1 h2 h12 ↦ ?_⟩
  obtain ⟨hφ1s, hφ1b⟩ := hΦ Xt₁ h1
  obtain ⟨hφ2s, hφ2b⟩ := hΦ Xt₂ h2
  obtain ⟨hψs, hψb⟩ := hCφ Xt₁ Xt₂ δ h12
  have hφ1S : ContDiffOn ℝ ∞ (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) (ball (0 : R2) r₀) :=
    hφ1s.contDiffOn
  have hφ2S : ContDiffOn ℝ ∞ (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) (ball (0 : R2) r₀) :=
    hφ2s.contDiffOn
  have hψS : ContDiffOn ℝ ∞ (fun y ↦
      (l : ℝ) * Analysis.Poly.eval Xt₁ y - (l : ℝ) * Analysis.Poly.eval Xt₂ y)
      (ball (0 : R2) r₀) := hψs.contDiffOn
  have hp1 := fun i ↦ ContDiffOn.partialDeriv (k := ∞) hφ1S i hS le_rfl
  have hp2 := fun i ↦ ContDiffOn.partialDeriv (k := ∞) hφ2S i hS le_rfl
  have hpψ := fun i ↦ ContDiffOn.partialDeriv (k := ∞) hψS i hS le_rfl
  have bp1 := fun i ↦ reg_bgScalars_size_aux_pd_le m _ i hφ1b
  have bp2 := fun i ↦ reg_bgScalars_size_aux_pd_le m _ i hφ2b
  have bpψ := fun i ↦ reg_bgScalars_size_aux_pd_le m _ i hψb
  have hterm : ∀ i : Fin 2, Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
      pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y - (l : ℝ) * Analysis.Poly.eval Xt₂ y) x *
        (pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x +
          pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x))
      ≤ ENNReal.ofReal (2 ^ m * (Cφ * δ) * (Φb + Φb)) := fun i ↦
    cnormOn_mul_le hS (hpψ i) ((hp1 i).add (hp2 i)) (by positivity) (by positivity) (bpψ i)
      (cnormOn_add_le hS (hp1 i) (hp2 i) hΦ0 hΦ0 (bp1 i) (bp2 i))
  have heq : EqOn (fun x ↦ N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x
        - N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x)
      (fun x ↦
        N ^ 2 * (pd 0 (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y -
          (l : ℝ) * Analysis.Poly.eval Xt₂ y) x *
        (pd 0 (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x +
          pd 0 (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x)
        + pd 1 (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y - (l : ℝ) * Analysis.Poly.eval Xt₂ y) x *
        (pd 1 (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x +
          pd 1 (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x)))
      (ball (0 : R2) r₀) := fun x hx ↦ by
    simp only [gradSq]
    rw [reg_bgScalars_lip_aux_pd_sub hS hφ1S hφ2S 0 hx,
        reg_bgScalars_lip_aux_pd_sub hS hφ1S hφ2S 1 hx]
    ring
  rw [cnormOn_congr hS heq m]
  refine (cnormOn_const_mul_le (N ^ 2)
      (cnormOn_add_le hS ((hpψ 0).mul ((hp1 0).add (hp2 0)))
    ((hpψ 1).mul ((hp1 1).add (hp2 1))) (by positivity) (by positivity) (hterm 0) (hterm 1))).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

/-- The inverse denominators of two nondegenerate phases within `δ` differ by at most `Li δ` in
`C^m` on the ball. -/
theorem reg_uMpres_lip_aux_inv_sub (Mdeg : ℕ) (N R c r₀ : ℝ) (l m : ℕ) : ∃ Li : ℝ, 0 ≤ Li ∧
    ∀ (Xt₁ Xt₂ : Analysis.Poly Mdeg) (δ : ℝ), 0 ≤ δ → ‖Xt₁‖ ≤ R → ‖Xt₂‖ ≤ R → ‖Xt₁ - Xt₂‖ ≤ δ →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt₁) x) →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt₂) x) → N ≠ 0 → l ≠ 0 → 0 < c →
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x)⁻¹
        - (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x)⁻¹) ≤
          ENNReal.ofReal (Li * δ) := by
  by_cases hgood : N ≠ 0 ∧ l ≠ 0 ∧ 0 < c
  swap
  · refine ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ hN hl hc ↦ (hgood ⟨hN, hl, hc⟩).elim⟩
  obtain ⟨hN, hl, hc⟩ := hgood
  obtain ⟨Dn, _, hDn⟩ := reg_uMpres_size_aux_den Mdeg N R c r₀ l m
  obtain ⟨Cd, hCd0, hCd⟩ := reg_uMpres_lip_aux_den_sub Mdeg N R r₀ l m
  set lo : ℝ := N ^ 2 * (l : ℝ) ^ 2 * c
  have hlo : 0 < lo := by positivity
  set Ω : Set (Fin 1 → ℝ) := {y | lo / 2 < y 0}
  set K : Set (Fin 1 → ℝ) := Set.pi univ (fun _ ↦ Icc lo (max lo Dn))
  have hΩ : IsOpen Ω := isOpen_lt continuous_const (continuous_apply 0)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKc : Convex ℝ K := convex_pi fun _ _ ↦ convex_Icc _ _
  have hKΩ : K ⊆ Ω := fun y hy ↦ by grind
  have hF : ContDiffOn ℝ ∞ (fun y : Fin 1 → ℝ ↦ (y 0)⁻¹) Ω :=
    (contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 1)).contDiffOn.inv fun y hy ↦ by grind
  obtain ⟨B, L, -, hL, H⟩ := localOp_bound (fun y : Fin 1 → ℝ ↦ (y 0)⁻¹) hΩ hK hKc hKΩ hF m Dn
  refine ⟨L * Cd, by positivity, fun Xt₁ Xt₂ δ hδ h1 h2 h12 hnd1 hnd2 _ _ _ ↦ ?_⟩
  obtain ⟨hds1, hdb1, hdv1⟩ := hDn Xt₁ h1 hnd1
  obtain ⟨hds2, hdb2, hdv2⟩ := hDn Xt₂ h2 hnd2
  have hu := H (ball (0 : R2) r₀) isOpen_ball
    (fun _ ↦ fun x ↦ N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x)
    (fun _ ↦ fun x ↦ N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x)
    (fun _ ↦ hds1) (fun _ ↦ hds2)
    (fun x hx i _ ↦ ⟨(hdv1 x hx).1, (hdv1 x hx).2.trans (le_max_right _ _)⟩)
    (fun x hx i _ ↦ ⟨(hdv2 x hx).1, (hdv2 x hx).2.trans (le_max_right _ _)⟩)
    (fun _ ↦ hdb1) (fun _ ↦ hdb2)
  have h2 := hu.2 (Cd * δ) (by positivity) (fun _ ↦ hCd Xt₁ Xt₂ δ hδ h1 h2 h12)
  refine h2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

/-- The phase-dependent part `σ 2N ∇ψ · ∇v + σ N v Δψ` of `parT` is smooth and bounded by
`6 · 2^m |N| Ψb α` in `C^m`. -/
private theorem reg_uMpres_lip_aux_key2 {S : Set R2} (hS : IsOpen S) (N σ : ℝ)
    (hσ : |σ| = 1) {v ψ : R2 → ℝ}
    (hv : ContDiffOn ℝ ∞ v S) (hψ : ContDiffOn ℝ ∞ ψ S) (m : ℕ) {α Ψb : ℝ}
    (hα : 0 ≤ α) (hΨ : 0 ≤ Ψb)
    (hvb : Analysis.cnormOn S (m + 2) v ≤ ENNReal.ofReal α)
    (hψb : Analysis.cnormOn S (m + 2) ψ ≤ ENNReal.ofReal Ψb) :
    ContDiffOn ℝ ∞ (fun x ↦ σ * (2 * N) * (pd 0 ψ x * pd 0 v x + pd 1 ψ x * pd 1 v x) +
      σ * N * v x * lap ψ x) S ∧
    Analysis.cnormOn S m (fun x ↦ σ * (2 * N) * (pd 0 ψ x * pd 0 v x + pd 1 ψ x * pd 1 v x) +
      σ * N * v x * lap ψ x)
      ≤ ENNReal.ofReal ((6 * 2 ^ m * |N| * Ψb) * α) := by
  have hv0 := ContDiffOn.partialDeriv (k := ∞) hv 0 hS le_rfl
  have hv1 := ContDiffOn.partialDeriv (k := ∞) hv 1 hS le_rfl
  have hψ0 := ContDiffOn.partialDeriv (k := ∞) hψ 0 hS le_rfl
  have hψ1 := ContDiffOn.partialDeriv (k := ∞) hψ 1 hS le_rfl
  have hψ00 := ContDiffOn.partialDeriv (k := ∞) hψ0 0 hS le_rfl
  have hψ11 := ContDiffOn.partialDeriv (k := ∞) hψ1 1 hS le_rfl
  have hlap : ContDiffOn ℝ ∞ (lap ψ) S := hψ00.add hψ11
  have bv : Analysis.cnormOn S m v ≤ ENNReal.ofReal α := (cnormOn_mono_order (by omega) v).trans hvb
  have bv0 : Analysis.cnormOn S m (pd 0 v) ≤ ENNReal.ofReal α :=
    reg_bgScalars_size_aux_pd_le m _ 0 ((cnormOn_mono_order (by omega) v).trans hvb)
  have bv1 : Analysis.cnormOn S m (pd 1 v) ≤ ENNReal.ofReal α :=
    reg_bgScalars_size_aux_pd_le m _ 1 ((cnormOn_mono_order (by omega) v).trans hvb)
  have bψ0 : Analysis.cnormOn S m (pd 0 ψ) ≤ ENNReal.ofReal Ψb :=
    reg_bgScalars_size_aux_pd_le m _ 0 ((cnormOn_mono_order (by omega) ψ).trans hψb)
  have bψ1 : Analysis.cnormOn S m (pd 1 ψ) ≤ ENNReal.ofReal Ψb :=
    reg_bgScalars_size_aux_pd_le m _ 1 ((cnormOn_mono_order (by omega) ψ).trans hψb)
  have bψ00 : Analysis.cnormOn S m (pd 0 (pd 0 ψ)) ≤ ENNReal.ofReal Ψb :=
    reg_bgScalars_size_aux_pd_le m _ 0 (reg_bgScalars_size_aux_pd_le (m + 1) _ 0 hψb)
  have bψ11 : Analysis.cnormOn S m (pd 1 (pd 1 ψ)) ≤ ENNReal.ofReal Ψb :=
    reg_bgScalars_size_aux_pd_le m _ 1 (reg_bgScalars_size_aux_pd_le (m + 1) _ 1 hψb)
  have blap : Analysis.cnormOn S m (lap ψ) ≤ ENNReal.ofReal (Ψb + Ψb) :=
    cnormOn_add_le hS hψ00 hψ11 hΨ hΨ bψ00 bψ11
  have P0 : Analysis.cnormOn S m (fun x ↦ pd 0 ψ x * pd 0 v x) ≤ ENNReal.ofReal (2 ^ m * Ψb * α) :=
    cnormOn_mul_le hS hψ0 hv0 hΨ hα bψ0 bv0
  have P1 : Analysis.cnormOn S m (fun x ↦ pd 1 ψ x * pd 1 v x) ≤ ENNReal.ofReal (2 ^ m * Ψb * α) :=
    cnormOn_mul_le hS hψ1 hv1 hΨ hα bψ1 bv1
  have T2' : Analysis.cnormOn S m (fun x ↦ pd 0 ψ x * pd 0 v x + pd 1 ψ x * pd 1 v x)
      ≤ ENNReal.ofReal (2 ^ m * Ψb * α + 2 ^ m * Ψb * α) :=
    cnormOn_add_le hS (hψ0.mul hv0) (hψ1.mul hv1) (by positivity) (by positivity) P0 P1
  have T2 : Analysis.cnormOn S m (fun x ↦ σ * (2 * N) * (pd 0 ψ x * pd 0 v x + pd 1 ψ x * pd 1 v x))
      ≤ ENNReal.ofReal (|σ * (2 * N)| * (2 ^ m * Ψb * α + 2 ^ m * Ψb * α)) :=
    cnormOn_const_mul_le _ T2'
  have T3a : Analysis.cnormOn S m (fun x ↦ σ * N * v x) ≤ ENNReal.ofReal (|σ * N| * α) :=
    cnormOn_const_mul_le _ bv
  have T3 : Analysis.cnormOn S m (fun x ↦ σ * N * v x * lap ψ x) ≤
      ENNReal.ofReal (2 ^ m * (|σ * N| * α) * (Ψb + Ψb)) :=
    cnormOn_mul_le hS (contDiffOn_const.mul hv) hlap (by positivity) (by positivity) T3a blap
  have hsm : ContDiffOn ℝ ∞ (fun x ↦ σ * (2 * N) * (pd 0 ψ x * pd 0 v x + pd 1 ψ x * pd 1 v x) +
      σ * N * v x * lap ψ x) S :=
    (contDiffOn_const.mul ((hψ0.mul hv0).add (hψ1.mul hv1))).add
      ((contDiffOn_const.mul hv).mul hlap)
  refine ⟨hsm, (cnormOn_add_le hS (contDiffOn_const.mul ((hψ0.mul hv0).add (hψ1.mul hv1)))
    ((contDiffOn_const.mul hv).mul hlap) (by positivity) (by positivity) T2 T3).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
  simp only [abs_mul, hσ, one_mul, abs_two]
  exact le_of_eq (by ring)

/-- `parT` with two phases `φ₁` and `φ₂` differs by at most `6 · 2^m |N| Ψb α` in `C^m`, where `Ψb`
bounds `φ₁ - φ₂` and `α` bounds `a` in `C^{m+2}`. -/
theorem reg_uMpres_lip_aux_parT_phase {S : Set R2} (hS : IsOpen S) {a : R2 → ℂ}
    (hre : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) S) (him : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) S)
    (N : ℝ) {φ₁ φ₂ : R2 → ℝ} (hφ₁ : ContDiffOn ℝ ∞ φ₁ S) (hφ₂ : ContDiffOn ℝ ∞ φ₂ S)
    (m : ℕ) {α Ψb : ℝ}
    (hα : 0 ≤ α) (hΨ : 0 ≤ Ψb)
    (hra : Analysis.cnormOn S (m + 2) (fun y ↦ (a y).re) ≤ ENNReal.ofReal α)
    (hia : Analysis.cnormOn S (m + 2) (fun y ↦ (a y).im) ≤ ENNReal.ofReal α)
    (hψb : Analysis.cnormOn S (m + 2) (fun y ↦ φ₁ y - φ₂ y) ≤ ENNReal.ofReal Ψb) :
    Analysis.cnormOn S m (fun x ↦ (parT N φ₁ a x).re - (parT N φ₂ a x).re) ≤
      ENNReal.ofReal ((6 * 2 ^ m * |N| * Ψb) * α) ∧
      Analysis.cnormOn S m (fun x ↦ (parT N φ₁ a x).im - (parT N φ₂ a x).im) ≤
        ENNReal.ofReal ((6 * 2 ^ m * |N| * Ψb) * α) := by
  obtain ⟨e1r, e1i⟩ := reg_uMpres_size_aux_parT_eq hS hre him N φ₁
  obtain ⟨e2r, e2i⟩ := reg_uMpres_size_aux_parT_eq hS hre him N φ₂
  have hψ : ContDiffOn ℝ ∞ (fun y ↦ φ₁ y - φ₂ y) S := hφ₁.sub hφ₂
  have hp := fun i ↦ reg_bgScalars_lip_aux_pd_sub hS hφ₁ hφ₂ i
  have hφ₁0 := ContDiffOn.partialDeriv (k := ∞) hφ₁ 0 hS le_rfl
  have hφ₁1 := ContDiffOn.partialDeriv (k := ∞) hφ₁ 1 hS le_rfl
  have hφ₂0 := ContDiffOn.partialDeriv (k := ∞) hφ₂ 0 hS le_rfl
  have hφ₂1 := ContDiffOn.partialDeriv (k := ∞) hφ₂ 1 hS le_rfl
  have hpp : ∀ i, EqOn (pd i (pd i (fun y ↦ φ₁ y - φ₂ y))) (fun x ↦
      pd i (pd i φ₁) x - pd i (pd i φ₂) x) S := by
    intro i x hx
    have h1 : EqOn (pd i (fun y ↦ φ₁ y - φ₂ y)) (fun y ↦ pd i φ₁ y - pd i φ₂ y) S := hp i
    rw [reg_uMpres_size_aux_pd_congr hS h1 hx i]
    fin_cases i
    · exact reg_bgScalars_lip_aux_pd_sub hS hφ₁0 hφ₂0 0 hx
    · exact reg_bgScalars_lip_aux_pd_sub hS hφ₁1 hφ₂1 1 hx
  have hlap : EqOn (lap (fun y ↦ φ₁ y - φ₂ y)) (fun x ↦ lap φ₁ x - lap φ₂ x) S := fun x hx ↦ by
    simp only [lap]; rw [hpp 0 hx, hpp 1 hx]; ring
  obtain ⟨-, kre⟩ := reg_uMpres_lip_aux_key2 hS N (-1) (by norm_num) him hψ m hα hΨ hia hψb
  obtain ⟨-, kim⟩ := reg_uMpres_lip_aux_key2 hS N 1 (by norm_num) hre hψ m hα hΨ hra hψb
  constructor
  · refine le_trans (le_of_eq (cnormOn_congr hS (fun x hx ↦ ?_) m)) kre
    have E1 : (parT N φ₁ a x).re = _ := e1r hx
    have E2 : (parT N φ₂ a x).re = _ := e2r hx
    have P0 : pd 0 (fun y ↦ φ₁ y - φ₂ y) x = _ := (hp 0) hx
    have P1 : pd 1 (fun y ↦ φ₁ y - φ₂ y) x = _ := (hp 1) hx
    have PL : lap (fun y ↦ φ₁ y - φ₂ y) x = _ := hlap hx
    simp only [E1, E2, P0, P1, PL]
    ring
  · refine le_trans (le_of_eq (cnormOn_congr hS (fun x hx ↦ ?_) m)) kim
    have E1 : (parT N φ₁ a x).im = _ := e1i hx
    have E2 : (parT N φ₂ a x).im = _ := e2i hx
    have P0 : pd 0 (fun y ↦ φ₁ y - φ₂ y) x = _ := (hp 0) hx
    have P1 : pd 1 (fun y ↦ φ₁ y - φ₂ y) x = _ := (hp 1) hx
    have PL : lap (fun y ↦ φ₁ y - φ₂ y) x = _ := hlap hx
    simp only [E1, E2, P0, P1, PL]
    ring

/-- Complex functions equal on an open set have equal partial derivatives there. -/
theorem reg_uMpres_lip_aux_pdC_congr {S : Set R2} (hS : IsOpen S) {a b : R2 → ℂ}
    (h : EqOn a b S) (i : Fin 2) :
    EqOn (pdC i a) (pdC i b) S := fun x hx ↦ by
  unfold pdC
  rw [(Filter.eventuallyEq_of_mem (hS.mem_nhds hx) h).fderiv_eq]

/-- `parT N φ` of complex functions equal on an open set agree there. -/
theorem reg_uMpres_lip_aux_parT_congr {S : Set R2} (hS : IsOpen S) (N : ℝ)
    (φ : R2 → ℝ) {a b : R2 → ℂ}
    (h : EqOn a b S) : EqOn (parT N φ a) (parT N φ b) S := fun x hx ↦ by
  have h1 := fun i ↦ reg_uMpres_lip_aux_pdC_congr hS h i
  have h2 := fun i j ↦ reg_uMpres_lip_aux_pdC_congr hS (h1 j) i
  unfold parT lapC
  rw [h1 0 hx, h1 1 hx, h2 0 0 hx, h2 1 1 hx, h hx]

/-- On an open set, `pdC` of a difference of smooth complex functions is the difference of the
`pdC`. -/
theorem reg_uMpres_lip_aux_pdC_sub {S : Set R2} (hS : IsOpen S) {a b : R2 → ℂ}
    (har : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) S) (hai : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) S)
    (hbr : ContDiffOn ℝ ∞ (fun y ↦ (b y).re) S)
    (hbi : ContDiffOn ℝ ∞ (fun y ↦ (b y).im) S) (i : Fin 2) :
    EqOn (pdC i (fun y ↦ a y - b y)) (fun x ↦ pdC i a x - pdC i b x) S := fun x hx ↦ by
  have ha := reg_uMpres_size_aux_diffAt hS har hai hx
  have hb := reg_uMpres_size_aux_diffAt hS hbr hbi hx
  unfold pdC
  rw [fderiv_fun_sub ha hb]
  rfl

/-- `parT N φ` is additive on smooth complex functions: `parT (a - b) = parT a - parT b` on the open
set. -/
theorem reg_uMpres_lip_aux_parT_sub {S : Set R2} (hS : IsOpen S) (N : ℝ) (φ : R2 → ℝ) {a b : R2 → ℂ}
    (har : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) S) (hai : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) S)
    (hbr : ContDiffOn ℝ ∞ (fun y ↦ (b y).re) S) (hbi : ContDiffOn ℝ ∞ (fun y ↦ (b y).im) S) :
    EqOn (parT N φ (fun y ↦ a y - b y)) (fun x ↦ parT N φ a x - parT N φ b x) S := fun x hx ↦ by
  have h1 := fun i ↦ reg_uMpres_lip_aux_pdC_sub hS har hai hbr hbi i
  have hsa := fun i ↦ reg_uMpres_size_aux_pdC_smooth hS har hai i
  have hsb := fun i ↦ reg_uMpres_size_aux_pdC_smooth hS hbr hbi i
  have h2 : ∀ i j, ∀ y ∈ S, pdC i (pdC j (fun y ↦ a y - b y)) y = pdC i (pdC j a) y -
      pdC i (pdC j b) y := by
    intro i j y hy
    rw [reg_uMpres_lip_aux_pdC_congr hS (h1 j) i hy]
    exact reg_uMpres_lip_aux_pdC_sub hS (hsa j).1 (hsa j).2 (hsb j).1 (hsb j).2 i hy
  unfold parT lapC
  rw [h1 0 hx, h1 1 hx, h2 0 0 x hx, h2 1 1 x hx]
  ring

end Evolution
end BoussinesqBlowup
