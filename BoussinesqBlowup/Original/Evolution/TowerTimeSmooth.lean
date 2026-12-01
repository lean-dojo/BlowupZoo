/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.Regularity.RawCongr

public import BoussinesqBlowup.Original.Layer.Regularity.RecipeTimeSmooth
public import BoussinesqBlowup.Original.Evolution.Tower
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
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
# Time smoothness of the tower field

If a path `Z` of tower states is `C^n` in time, then so is the tower field along it. `PathClass`
records the regularity of the path one coordinate at a time (stirrer angle, base vorticity, and the
phase, Jacobian and propagator of each layer, each on its own time interval). `tower_timeSmooth`
shows that `fun t => G F κ Pr φ t Z` is `C^n` on `[t₀, T']` when the steering law is smooth on a set
containing the trajectory.

`stage_path_smooth` supplies the `PathClass` hypothesis. A Volterra solution whose coordinates
satisfy the tower equations on the interval, and whose stirrer angle is smooth up to a little past
`t_s`, is in `PathClass F ⊤ Z T'`. The local step (`BoussinesqBlowup.Evolution.LocalStep`) calls it.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution
namespace Tower

open Layer PDE

variable (F : Frame) (κ : ℝ) (Pr : Profiles)

/-- A path `Z` of tower states is `C^n` coordinate by coordinate: the stirrer angle and base
vorticity on `[0, T']`, and the phase `Xt`, Jacobian `Y` and propagator `YR` of layer `i` on
`[tIn (i + 1), T']`, where that layer exists. -/
structure PathClass (n : ℕ∞) (Z : ℝ → E F) (T' : ℝ) : Prop where
  /-- The stirrer angle is `C^n` on `[0, T']`. -/
  ψ : ContDiffOn ℝ n (ψOf F Z) (Icc 0 T')
  /-- The base vorticity is `C^n` on `[0, T']`. -/
  Om0 : ContDiffOn ℝ n (Om0Of F Z) (Icc 0 T')
  /-- Each layer phase is `C^n` from the layer's start time to `T'`. -/
  Xt : ∀ i : Fin (F.k + 1), ContDiffOn ℝ n (XtOf F Z i) (Icc (F.tIn (i.val + 1)) T')
  /-- Each layer Jacobian is `C^n` from the layer's start time to `T'`. -/
  Y : ∀ i : Fin (F.k + 1), ContDiffOn ℝ n (YOf F Z i) (Icc (F.tIn (i.val + 1)) T')
  /-- Each layer propagator is `C^n` from the layer's start time to `T'`. -/
  YR : ∀ i : Fin (F.k + 1), ContDiffOn ℝ n (YROf F Z i) (Icc (F.tIn (i.val + 1)) T')

/-- If `Y` is `C^n` on `I` with invertible values, then `(s, t) ↦ Y s ∘ (Y t)⁻¹` is `C^n` on
`I × I`. This is the two-time kinematic factor that appears in the layer recipes. -/
theorem tower_timeSmooth_aux_kinN {n : ℕ∞} (Y : ℝ → (R2 →L[ℝ] R2)) (I : Set ℝ)
    (hY : ContDiffOn ℝ n Y I)
    (hU : ∀ t ∈ I, IsUnit (Y t)) :
    ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ (Y z.1).comp (Ring.inverse (Y z.2))) (I ×ˢ I) := by
  have h1 : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ Y z.1) (I ×ˢ I) :=
    hY.comp contDiffOn_fst fun z hz ↦ hz.1
  have h2 : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ Ring.inverse (Y z.2)) (I ×ˢ I) := by
    intro z hz
    obtain ⟨u, hu⟩ := hU z.2 hz.2
    have hA : ContDiffAt ℝ n Ring.inverse (Y z.2) := by rw [← hu]; exact contDiffAt_ringInverse ℝ u
    exact hA.comp_contDiffWithinAt z ((hY.comp contDiffOn_snd fun _ ↦ And.right) z hz)
  exact h1.clm_comp h2

/-- If both components of a family of planar vector fields are `C^n` jointly in time and space, then
the derivative at the origin `t ↦ D v(t)(0)` is `C^n` in time. -/
private theorem tower_timeSmooth_aux_fderivN {n : ℕ∞} {I : Set ℝ} (v : ℝ → R2 → R2)
    (hv : ∀ q : Fin 2, SmoothFamN n I univ (fun t x ↦ v t x q)) :
    ContDiffOn ℝ n (fun t ↦ fderiv ℝ (v t) 0) I := by
  have hdiff : ∀ t ∈ I, DifferentiableAt ℝ (v t) 0 := fun t ht ↦
    ((contDiff_euclidean.2 fun q ↦
      contDiffOn_univ.1 ((hv q).smooth t ht)).differentiable (by simp)).differentiableAt
  have hentry : ∀ t ∈ I, ∀ j q : Fin 2, fderiv ℝ (v t) 0 (e j) q =
      iteratedPartialDeriv [j] (fun x ↦ v t x q) 0 := by
    intro t ht j q
    have hc :=
      ((EuclideanSpace.proj (𝕜 := ℝ) q).hasFDerivAt.comp (0 : R2) (hdiff t ht).hasFDerivAt).fderiv
    change _ = fderiv ℝ (fun x ↦ v t x q) 0 (e j)
    have e1 : (fun x ↦ v t x q) = (EuclideanSpace.proj q) ∘ v t := rfl
    rw [e1, hc]; rfl
  refine contDiffOn_clm_apply.2 fun y ↦ ?_
  have hv2 : ∀ w : R2, w = (w 0) • e 0 + (w 1) • e 1 := fun w ↦ by ext i; fin_cases i <;> simp [e]
  have hexp : ∀ t ∈ I, fderiv ℝ (v t) 0 y =
      ∑ j : Fin 2, ∑ q : Fin 2, (y j * iteratedPartialDeriv [j] (fun x ↦ v t x q) 0) • e q := by
    intro t ht
    conv_lhs => rw [hv2 y]
    rw [map_add, map_smul, map_smul, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [hv2 (fderiv ℝ (v t) 0 (e 0)), hv2 (fderiv ℝ (v t) 0 (e 1))]
    simp only [hentry t ht, smul_add, smul_smul]
  refine ContDiffOn.congr ?_ hexp
  refine ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun q _ ↦ ?_
  exact (contDiffOn_const.mul ((hv q).contDiffOn_eval [j] (mem_univ 0))).smul contDiffOn_const

/-- A mixed partial at the origin of a finite sum of `C^n` families is `C^n` in time. -/
private theorem tower_timeSmooth_aux_jetsN {n : ℕ∞} {I : Set ℝ} (m : ℕ) (f : ℕ → ℝ → R2 → ℝ)
    (hf : ∀ i < m, SmoothFamN n I univ (f i)) (a b : ℕ) :
    ContDiffOn ℝ n (fun t ↦ Analysis.mixedPartial a b (fun x ↦
      ∑ i ∈ Finset.range m, f i t x) 0) I := by
  have hS : SmoothFamN n I univ (fun t x ↦ ∑ i ∈ Finset.range m, f i t x) :=
    smoothFamN_sum isOpen_univ _ (fun i ↦ f i) fun i hi ↦ hf i (Finset.mem_range.1 hi)
  exact hS.contDiffOn_eval (List.replicate a 0 ++ List.replicate b 1) (mem_univ 0)

/-- The base layer profile `A(p) φ(N e₂(p₁) · x) χ₀(rot(-p₁) x)` is a `C^n` family in the parameter
`p ∈ ℝ²` and the point `x`, for smooth `A` and `φ`. -/
theorem tower_timeSmooth_aux_baseFamN {n : ℕ∞} (N : ℝ) (A : ℝ × ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) :
    SmoothFamN n (univ : Set (ℝ × ℝ)) univ
      (fun p x ↦ A p * φ (inner ℝ (N • frameE2 p.1) x) * Pr.χ0 (Tower.rot (-p.1) x)) := by
  have hcast : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g → ContDiffOn ℝ n g univ := fun hg ↦
    (hg.of_le (by exact_mod_cast le_top)).contDiffOn
  have hc : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → SmoothFamN n (univ : Set (ℝ × ℝ))
      (univ : Set R2) (fun p _ ↦ g p.1) :=
    fun g hg ↦ smoothFamN_const univ (hcast (hg.comp contDiff_fst))
  have hx0 : SmoothFamN n (univ : Set (ℝ × ℝ)) (univ : Set R2) (fun _ x ↦ x 0) :=
    smoothFamN_fixed univ univ (g := fun x : R2 ↦ x 0)
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hx1 : SmoothFamN n (univ : Set (ℝ × ℝ)) (univ : Set R2) (fun _ x ↦ x 1) :=
    smoothFamN_fixed univ univ (g := fun x : R2 ↦ x 1)
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  set u : Fin 2 → ℝ × ℝ → R2 → ℝ := ![fun p x ↦ Real.cos (-p.1) * x 0 - Real.sin (-p.1) * x 1,
    fun p x ↦ Real.sin (-p.1) * x 0 + Real.cos (-p.1) * x 1] with hu
  have hu0 : SmoothFamN n univ univ (u 0) := by
    simp only [hu, Matrix.cons_val_zero]
    exact smoothFamN_sub isOpen_univ
      (smoothFamN_mul isOpen_univ (hc _ (Real.contDiff_cos.comp contDiff_neg)) hx0)
      (smoothFamN_mul isOpen_univ (hc _ (Real.contDiff_sin.comp contDiff_neg)) hx1)
  have hu1 : SmoothFamN n univ univ (u 1) := by
    simp only [hu, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact smoothFamN_add isOpen_univ
      (smoothFamN_mul isOpen_univ (hc _ (Real.contDiff_sin.comp contDiff_neg)) hx0)
      (smoothFamN_mul isOpen_univ (hc _ (Real.contDiff_cos.comp contDiff_neg)) hx1)
  have hFχ : ContDiffOn ℝ ∞ (fun y : Fin 2 → ℝ ↦ Pr.χ0 (y 0 • e 0 + y 1 • e 1)) univ :=
    (Pr.hχ.smooth.comp (((contDiff_apply ℝ (fun _ ↦ ℝ) 0).smul contDiff_const).add
      ((contDiff_apply ℝ (fun _ ↦ ℝ) 1).smul contDiff_const))).contDiffOn
  have hχfam : SmoothFamN n (univ : Set (ℝ × ℝ)) univ (fun p x ↦ Pr.χ0 (Tower.rot (-p.1) x)) := by
    have key := smoothFamN_localOp (fun y : Fin 2 → ℝ ↦ Pr.χ0 (y 0 • e 0 + y 1 • e 1))
        isOpen_univ hFχ
      isOpen_univ u (fun i ↦ by fin_cases i <;> assumption) (fun _ _ _ _ ↦ mem_univ _)
    refine (show (fun (p : ℝ × ℝ) (x : R2) ↦ Pr.χ0 (Tower.rot (-p.1) x)) =
      fun p x ↦ Pr.χ0 ((fun i ↦ u i p x) 0 • e 0 + (fun i ↦ u i p x) 1 • e 1) from ?_) ▸ key
    funext p x
    simp only [hu, Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  have hinner : SmoothFamN n (univ : Set (ℝ × ℝ)) univ (fun p x ↦
      φ (inner ℝ (N • frameE2 p.1) x)) := by
    have h1 : SmoothFamN n (univ : Set (ℝ × ℝ)) univ (fun p x ↦
        N * (-Real.sin p.1 * x 0 + Real.cos p.1 * x 1)) :=
      smoothFamN_mul isOpen_univ (smoothFamN_const univ contDiffOn_const)
        (smoothFamN_add isOpen_univ
          (smoothFamN_mul isOpen_univ (hc _ Real.contDiff_sin.neg) hx0)
          (smoothFamN_mul isOpen_univ (hc _ Real.contDiff_cos) hx1))
    have h2 := smoothFamN_comp_smooth isOpen_univ h1 hφ
    refine (show (fun (p : ℝ × ℝ) (x : R2) ↦ φ (inner ℝ (N • frameE2 p.1) x)) =
      fun p x ↦ φ (N * (-Real.sin p.1 * x 0 + Real.cos p.1 * x 1)) from ?_) ▸ h2
    funext p x
    rw [tower_layers_reg_aux_innerFrame]
  exact smoothFamN_mul isOpen_univ
      (smoothFamN_mul isOpen_univ (smoothFamN_const univ (hcast hA)) hinner) hχfam

/-- If the stirrer angle and base vorticity of `Z` are `C^n` on `[0, T']`, then the base layer's
temperature, vorticity and both velocity components are `C^n` families there. -/
theorem tower_timeSmooth_aux_baseN {n : ℕ∞} (T' : ℝ) (hT0 : 0 < T') (Z : ℝ → E F)
    (hψ : ContDiffOn ℝ n (ψOf F Z) (Icc 0 T')) (hΩ : ContDiffOn ℝ n (Om0Of F Z) (Icc 0 T')) :
    SmoothFamN n (Icc 0 T') univ (baseLF F Pr Z).th ∧
    SmoothFamN n (Icc 0 T') univ (baseLF F Pr Z).om ∧
      ∀ q : Fin 2, SmoothFamN n (Icc 0 T') univ (fun t x ↦ (baseLF F Pr Z).u t x q) := by
  have hI : UniqueDiffOn ℝ (Icc 0 T') := uniqueDiffOn_Icc hT0
  have hfθ := tower_timeSmooth_aux_baseFamN Pr (n := n) F.base.N0 (fun _ ↦ F.base.Theta0)
      contDiff_const Real.sin
    Real.contDiff_sin
  have hfψ := tower_timeSmooth_aux_baseFamN Pr (n := n) F.base.N0 (fun p ↦ -(p.2 / F.base.N0 ^ 2))
    (by fun_prop) Real.cos Real.contDiff_cos
  have hpg0 : ∀ (g : R2 → ℝ) (x : R2), perpGrad g x 0 = (-1 : ℝ) * ∂[1] g x := fun g x ↦ by
    have : perpGrad g x 0 = -(pd 1 g x) := by simp [perpGrad, e]
    rw [this, neg_one_mul]; rfl
  have hpg1 : ∀ (g : R2 → ℝ) (x : R2), perpGrad g x 1 = ∂[0] g x := fun g x ↦ by
    have : perpGrad g x 1 = pd 0 g x := by simp [perpGrad, e]
    exact this
  have hcurl : ∀ (g : R2 → ℝ) (x : R2), curl2 (perpGrad g) x =
      ∂[0] (∂[0] g) x + ∂[1] (∂[1] g) x := by
    intro g x
    have h0 : (fun y ↦ perpGrad g y 0) = fun y ↦ -(∂[1] g y) := by grind
    have h1 : (fun y ↦ perpGrad g y 1) = ∂[0] g := by funext y; exact hpg1 g y
    change pd 0 (fun y ↦ perpGrad g y 1) x - pd 1 (fun y ↦ perpGrad g y 0) x = _
    rw [h0, h1]
    change ∂[0] (∂[0] g) x - fderiv ℝ (-(∂[1] g)) x (e 1) = _
    rw [fderiv_neg, neg_apply, sub_neg_eq_add]
    rfl
  set πZ : ℝ → ℝ × ℝ := fun s ↦ ((Z s).1, (Z s).2.1)
  have hπc : ContDiffOn ℝ n πZ (Icc 0 T') := hψ.prodMk hΩ
  set ψf : ℝ → R2 → ℝ := fun s x ↦ -((Z s).2.1 / F.base.N0 ^ 2) *
    Real.cos (inner ℝ (F.base.N0 • frameE2 (Z s).1) x) * Pr.χ0 (Tower.rot (-(Z s).1) x)
  have hth : (baseLF F Pr Z).th = fun s x ↦
      F.base.Theta0 * Real.sin (inner ℝ (F.base.N0 • frameE2 (Z s).1) x) *
        Pr.χ0 (Tower.rot (-(Z s).1) x) := rfl
  have hu : (baseLF F Pr Z).u = fun s x ↦ perpGrad (ψf s) x := rfl
  have hom : (baseLF F Pr Z).om = fun s x ↦ curl2 (perpGrad (ψf s)) x := rfl
  have hthF : SmoothFamN n (Icc 0 T') univ (baseLF F Pr Z).th := by
    rw [hth]; exact hfθ.comp_param πZ hπc (mapsTo_univ _ _)
  have hψF : SmoothFamN n (Icc 0 T') univ ψf := hfψ.comp_param πZ hπc (mapsTo_univ _ _)
  have hu0 : (fun t x ↦ (baseLF F Pr Z).u t x 0) = fun t x ↦ (-1 : ℝ) * ∂[1] (ψf t) x := by grind
  have hu1 : (fun t x ↦ (baseLF F Pr Z).u t x 1) = fun t x ↦ ∂[0] (ψf t) x := by grind
  have hom' : (baseLF F Pr Z).om = fun t x ↦
      ∂[0] (∂[0] (ψf t)) x + ∂[1] (∂[1] (ψf t)) x := by grind
  refine ⟨hthF, ?_, ?_⟩
  · rw [hom']
    exact smoothFamN_add isOpen_univ
      (smoothFamN_localOp_aux_pd isOpen_univ (smoothFamN_localOp_aux_pd isOpen_univ hψF 0) 0)
      (smoothFamN_localOp_aux_pd isOpen_univ (smoothFamN_localOp_aux_pd isOpen_univ hψF 1) 1)
  · intro q
    fin_cases q
    · rw [show (fun t x ↦ (baseLF F Pr Z).u t x ((fun i ↦ i) ⟨0, by norm_num⟩)) = _ from hu0]
      exact smoothFamN_mul isOpen_univ (smoothFamN_const univ contDiffOn_const)
        (smoothFamN_localOp_aux_pd isOpen_univ hψF 1)
    · rw [show (fun t x ↦ (baseLF F Pr Z).u t x ((fun i ↦ i) ⟨1, by norm_num⟩)) = _ from hu1]
      exact smoothFamN_localOp_aux_pd isOpen_univ hψF 0

/-- A Volterra-admissible path whose history stays in the region stays in the region on all of
`[0, T']`. -/
private theorem tower_timeSmooth_aux_region {R γ c : ℝ} {r₀ : Fin (F.k + 1) → ℝ} {t₀ T' : ℝ}
    {h Z : ℝ → E F}
    (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hZ : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z) :
    ∀ s ∈ Icc 0 T', Z s ∈ Region F R γ c r₀ := by
  intro s hs
  by_cases hst : s ≤ t₀
  · rw [hZ.hist s ⟨hs.1, hst⟩]; exact hhR s ⟨hs.1, hst⟩
  · exact hZ.mem s ⟨le_of_not_ge hst, hs.2⟩

/-- If the layers below `n' + 1` are `C^n` families on their own intervals, then every jet of the
background `bg0` seen by layer `n' + 1` (velocity components and vorticity at the origin) is `C^n`
in time from `tIn (n' + 1)` to `T'`. -/
private theorem tower_timeSmooth_aux_bgJetsN {n : ℕ∞} (Z : ℝ → E F) (T' : ℝ) (n' : ℕ)
    (hn' : n' < F.k + 1)
    (hmono : ∀ j m : ℕ, j ≤ m → F.tIn j ≤ F.tIn m)
    (hf : ∀ i < n' + 1, SmoothFamN n (Icc (F.tIn i) T') univ (fieldOf F κ Pr Z i).th ∧
      SmoothFamN n (Icc (F.tIn i) T') univ (fieldOf F κ Pr Z i).om ∧
      (∀ q : Fin 2, SmoothFamN n (Icc (F.tIn i) T') univ (fun t x ↦
        (fieldOf F κ Pr Z i).u t x q))) :
    ∀ a b : ℕ,
      ContDiffOn ℝ n (fun t ↦ (bg0 F κ Pr Z (n' + 1)).jTh a b t) (Icc (F.tIn (n' + 1)) T') ∧
      (∀ q : Fin 2, ContDiffOn ℝ n (fun t ↦ (bg0 F κ Pr Z (n' + 1)).jU q a b t)
        (Icc (F.tIn (n' + 1)) T')) ∧
      ContDiffOn ℝ n (fun t ↦ (bg0 F κ Pr Z (n' + 1)).jOm a b t) (Icc (F.tIn (n' + 1)) T') := by
  intro a b
  obtain ⟨-, -, hTh, hU, hOm⟩ := fieldOf_succ F κ Pr Z n' hn'
  have hI : ∀ i < n' + 1, Icc (F.tIn (n' + 1)) T' ⊆ Icc (F.tIn i) T' := fun i hi ↦
    Icc_subset_Icc_left (hmono i (n' + 1) hi.le)
  have eTh : ∀ t, (bg0 F κ Pr Z (n' + 1)).jTh a b t =
      Analysis.mixedPartial a b (fun x ↦ ∑ i ∈ Finset.range (n' + 1),
        (fieldOf F κ Pr Z i).th t x) 0 :=
        fun t ↦ by
    unfold Layer.Background.jTh; congr 1; funext x; exact hTh t x
  have eOm : ∀ t, (bg0 F κ Pr Z (n' + 1)).jOm a b t =
      Analysis.mixedPartial a b (fun x ↦ ∑ i ∈ Finset.range (n' + 1),
        (fieldOf F κ Pr Z i).om t x) 0 :=
        fun t ↦ by
    unfold Layer.Background.jOm; congr 1; funext x; exact hOm t x
  have eU : ∀ (q : Fin 2) t, (bg0 F κ Pr Z (n' + 1)).jU q a b t =
      Analysis.mixedPartial a b (fun x ↦ ∑ i ∈ Finset.range (n' + 1),
        (fieldOf F κ Pr Z i).u t x q) 0 :=
        fun q t ↦ by
    unfold Layer.Background.jU; congr 1; funext x
    show (bg0 F κ Pr Z (n' + 1)).U t x q = _
    rw [hU t x]; exact tower_layers_reg_aux_sumApply _ _ q
  have cTh := tower_timeSmooth_aux_jetsN (n' + 1) (fun i ↦ (fieldOf F κ Pr Z i).th)
    (fun i hi ↦ (hf i hi).1.mono (hI i hi) subset_rfl) a b
  have cOm := tower_timeSmooth_aux_jetsN (n' + 1) (fun i ↦ (fieldOf F κ Pr Z i).om)
    (fun i hi ↦ (hf i hi).2.1.mono (hI i hi) subset_rfl) a b
  have cU := fun q : Fin 2 ↦
      tower_timeSmooth_aux_jetsN (n' + 1) (fun i t x ↦ (fieldOf F κ Pr Z i).u t x q)
    (fun i hi ↦ ((hf i hi).2.2 q).mono (hI i hi) subset_rfl) a b
  exact ⟨cTh.congr fun t _ ↦ eTh t, fun q ↦ (cU q).congr fun t _ ↦
      eU q t, cOm.congr fun t _ ↦ eOm t⟩

/-- Along an admissible path in `PathClass F n`, every layer `m ≤ k + 1` of the tower has
temperature, vorticity and velocity components that are `C^n` families on `[tIn m, T']`. The proof
is an induction on the layer, with the base layer and `tower_timeSmooth_aux_bgJetsN` as the two
steps. -/
theorem tower_timeSmooth_aux_layersN (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κ T R γ c r₀) {n : ℕ∞} (t₀ T' : ℝ) (h Z : ℝ → E F) (ht₀ : 0 ≤ t₀)
    (hT' : t₀ < T')
    (hT : T' ≤ T) (htIn : ∀ m, m ≤ F.k + 1 → F.tIn m < T')
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hH : HistOK F κ Pr h t₀ R)
    (hZ : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z) (hcl : PathClass F n Z T') :
    ∀ m : ℕ, m ≤ F.k →
      SmoothFamN n (Icc (F.tIn m) T') univ (fieldOf F κ Pr Z m).th ∧
      SmoothFamN n (Icc (F.tIn m) T') univ (fieldOf F κ Pr Z m).om ∧
      (∀ q : Fin 2, SmoothFamN n (Icc (F.tIn m) T') univ (fun t x ↦
        (fieldOf F κ Pr Z m).u t x q)) := by
  obtain ⟨Rb, -, hfacts⟩ := tower_layers_reg F κ Pr T R γ c r₀ hF
  obtain ⟨hReg, -, -, -, -, -⟩ := hfacts t₀ T' h Z ht₀ hT'.le hT hh hhR hH hZ
  have hreg := tower_timeSmooth_aux_region F hhR hZ
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hmk
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have hT0 : 0 < T' := lt_of_le_of_lt ht₀ hT'
      obtain ⟨s1, s2, s3⟩ := tower_timeSmooth_aux_baseN F Pr T' hT0 Z hcl.ψ hcl.Om0
      have hsub : Icc (F.tIn 0) T' ⊆ Icc 0 T' :=
        Icc_subset_Icc_left (hF.tIn_mem 0 (Nat.zero_le _)).1
      have e0 : fieldOf F κ Pr Z 0 = baseLF F Pr Z := (fieldOf_succ F κ Pr Z 0 (Nat.succ_pos _)).2.1
      rw [e0]
      exact ⟨s1.mono hsub subset_rfl, s2.mono hsub subset_rfl, fun q ↦ (s3 q).mono hsub subset_rfl⟩
    · obtain ⟨n', rfl⟩ : ∃ n', m = n' + 1 := ⟨m - 1, by omega⟩
      have hn1 : n' < F.k + 1 := by omega
      have IH : ∀ i < n' + 1, SmoothFamN n (Icc (F.tIn i) T') univ (fieldOf F κ Pr Z i).th ∧
          SmoothFamN n (Icc (F.tIn i) T') univ (fieldOf F κ Pr Z i).om ∧
          (∀ q : Fin 2, SmoothFamN n (Icc (F.tIn i) T') univ (fun t x ↦
            (fieldOf F κ Pr Z i).u t x q)) :=
        fun i hi ↦ ih i hi (by omega)
      have hRegL : RegData Pr (F.P (n' + 1)) κ (bg0 F κ Pr Z (n' + 1)) (kinOf F Z ⟨n', hn1⟩) T' Rb
          (γL F r₀ ⟨n', hn1⟩ ^ 2) c (r₀ ⟨n', hn1⟩) := hReg ⟨n', hn1⟩ hmk
      have htIn' : F.tIn (n' + 1) < T' := htIn (n' + 1) (by omega)
      have hjets := tower_timeSmooth_aux_bgJetsN F κ Pr Z T' n' hn1 hF.tIn_mono IH
      have htIn0 : 0 ≤ F.tIn (n' + 1) := (hF.tIn_mem (n' + 1) (by omega)).1
      have hIsub : Icc (F.tIn (n' + 1)) T' ⊆ Icc 0 T' := Icc_subset_Icc_left htIn0
      have hUY : ∀ t ∈ Icc (F.tIn (n' + 1)) T', IsUnit (YOf F Z ⟨n', hn1⟩ t) := fun t ht ↦
        ((hreg t (hIsub ht)).2.2 ⟨n', hn1⟩).2.1
      have hUYR : ∀ t ∈ Icc (F.tIn (n' + 1)) T', IsUnit (YROf F Z ⟨n', hn1⟩ t) := fun t ht ↦
        ((hreg t (hIsub ht)).2.2 ⟨n', hn1⟩).2.2.2.2.1
      have hRegN : RegDataN n (F.P (n' + 1)) (bg0 F κ Pr Z (n' + 1)) (kinOf F Z ⟨n', hn1⟩) T' :=
        { Xt := hcl.Xt ⟨n', hn1⟩
          Phi := tower_timeSmooth_aux_kinN (YOf F Z ⟨n', hn1⟩) _ (hcl.Y ⟨n', hn1⟩) hUY
          Rhat := tower_timeSmooth_aux_kinN (YROf F Z ⟨n', hn1⟩) _ (hcl.YR ⟨n', hn1⟩) hUYR
          jTh := fun a b _ ↦ (hjets a b).1
          jU := fun q a b _ ↦ (hjets a b).2.1 q
          jOm := fun a b _ ↦ (hjets a b).2.2 }
      obtain ⟨hθ, -, -, hΩ, hu⟩ := regN_fields hRegL hRegN htIn' (F.Nof n')
      rw [(fieldOf_succ F κ Pr Z n' hn1).1]
      exact ⟨hθ, hΩ, hu⟩

/-- Reading off one coefficient of a polynomial in `Analysis.Poly M` is a smooth map. -/
theorem tower_timeSmooth_aux_coeff (M a b : ℕ) :
    ContDiff ℝ ∞ (fun G : Analysis.Poly M ↦ G.coeff a b) := by
  unfold Analysis.Poly.coeff
  split_ifs with hab
  · exact contDiff_apply ℝ (fun _ ↦ ℝ) _
  · exact contDiff_const

/-- The amplification generator `ampGen a b` written with coordinate projections: it sends `x` to
`a x₁ e₀ + b x₀ e₁`. -/
theorem tower_timeSmooth_aux_ampGen (a b : ℝ) :
    ampGen a b = a • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      b • (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ampGen, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_smul, mul_comm a, mul_comm b]

/-- A path in `PathClass F n` is `C^n` as a map into the state space on `[t₀, T']` once all layers
have started by `t₀`. -/
private theorem tower_timeSmooth_aux_state {n : ℕ∞} {t₀ T' : ℝ} (Z : ℝ → E F) (ht₀ : 0 ≤ t₀)
    (htIn : ∀ m, m ≤ F.k + 1 → F.tIn m ≤ t₀) (hcl : PathClass F n Z T') :
    ContDiffOn ℝ n Z (Icc t₀ T') := by
  have hsub : Icc t₀ T' ⊆ Icc 0 T' := Icc_subset_Icc_left ht₀
  have hsubi : ∀ i : Fin (F.k + 1), Icc t₀ T' ⊆ Icc (F.tIn (i.val + 1)) T' := fun i ↦
    Icc_subset_Icc_left (htIn (i.val + 1) (by omega))
  have e : Z = fun t ↦ (ψOf F Z t, Om0Of F Z t, fun i ↦
      (XtOf F Z i t, YOf F Z i t, YROf F Z i t)) := by
    rfl
  rw [e]
  exact (hcl.ψ.mono hsub).prodMk ((hcl.Om0.mono hsub).prodMk (contDiffOn_pi.2 fun i ↦
    ((hcl.Xt i).mono (hsubi i)).prodMk
      (((hcl.Y i).mono (hsubi i)).prodMk ((hcl.YR i).mono (hsubi i)))))

/-- Time smoothness of the tower field. Along an admissible path `Z` in `PathClass F n` whose
history is continuous, stays in the region and satisfies `HistOK`, the field `t ↦ G F κ Pr φ t Z` is
`C^n` on `[t₀, T']`, provided the steering law `φ` is smooth on a set that contains
`(t, Z t, siteGrads F κ Pr Z t)` for all such `t`. -/
theorem tower_timeSmooth (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κ T R γ c r₀)
    {n : ℕ∞} (φ : SteeringLaw F) (t₀ T' : ℝ) (h Z : ℝ → E F) (ht₀ : 0 ≤ t₀)
    (hT' : t₀ < T') (hT : T' ≤ T)
    (htIn : ∀ m, m ≤ F.k + 1 → F.tIn m < T')
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hH : HistOK F κ Pr h t₀ R)
    (hZ : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z) (hcl : PathClass F n Z T')
    (U : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2))))
    (hφ : ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦ φ w.1 w.2.1 w.2.2) U)
    (htraj : ∀ t ∈ Icc t₀ T', (t, Z t, siteGrads F κ Pr Z t) ∈ U) :
    ContDiffOn ℝ n (fun t ↦ G F κ Pr φ t Z) (Icc t₀ T') := by
  set I := Icc t₀ T'
  have hsub0 : I ⊆ Icc 0 T' := Icc_subset_Icc_left ht₀
  have hsubm : ∀ m, m ≤ F.k + 1 → I ⊆ Icc (F.tIn m) T' :=
    fun m hm ↦ Icc_subset_Icc_left (hH.tIn_le m hm)
  have hcast : ∀ {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] {g : α → ℝ}, ContDiff ℝ ∞ g →
      ContDiff ℝ n g := fun hg ↦ hg.of_le (by exact_mod_cast le_top)
  obtain ⟨Rb, -, hfacts⟩ := tower_layers_reg F κ Pr T R γ c r₀ hF
  obtain ⟨-, -, -, -, hAflat, -⟩ := hfacts t₀ T' h Z ht₀ hT'.le hT hh hhR hH hZ
  have hreg := tower_timeSmooth_aux_region F hhR hZ
  have hL := tower_timeSmooth_aux_layersN F κ Pr T R γ c r₀ hF t₀ T' h Z ht₀ hT' hT htIn
      hh hhR hH hZ hcl
  have hjets : ∀ i : Fin (F.k + 1), ∀ a b : ℕ,
      ContDiffOn ℝ n (fun t ↦ (bg0 F κ Pr Z (i.val + 1)).jTh a b t) I ∧
      (∀ q : Fin 2, ContDiffOn ℝ n (fun t ↦ (bg0 F κ Pr Z (i.val + 1)).jU q a b t) I) ∧
      ContDiffOn ℝ n (fun t ↦ (bg0 F κ Pr Z (i.val + 1)).jOm a b t) I := by
    intro i a b
    have hj := tower_timeSmooth_aux_bgJetsN F κ Pr Z T' i.val i.isLt hF.tIn_mono
      (fun j hj ↦ hL j (by omega)) a b
    exact ⟨hj.1.mono (hsubm _ (by omega)), fun q ↦ (hj.2.1 q).mono (hsubm _ (by omega)),
      hj.2.2.mono (hsubm _ (by omega))⟩
  have hZs : ContDiffOn ℝ n Z I := tower_timeSmooth_aux_state F Z ht₀ hH.tIn_le hcl
  have hfu : ∀ (i : Fin (F.k + 1)) (q : Fin 2),
      SmoothFamN n I univ (fun t x ↦ (fieldOf F κ Pr Z i.val).u t x q) :=
    fun i q ↦ ((hL i.val (by omega)).2.2 q).mono (hsubm i.val (by omega)) subset_rfl
  have hJi : ∀ i : Fin (F.k + 1), ContDiffOn ℝ n (fun t ↦ siteGrads F κ Pr Z t i) I := fun i ↦
    tower_timeSmooth_aux_fderivN (fun t ↦ (fieldOf F κ Pr Z i.val).u t) (hfu i)
  have hJ : ContDiffOn ℝ n (fun t ↦ siteGrads F κ Pr Z t) I := contDiffOn_pi.2 hJi
  have hFψ : ContDiffOn ℝ n (fun t ↦ Fψ F κ Pr φ Z t) I := by
    change ContDiffOn ℝ n (fun t ↦ φ t (Z t) (siteGrads F κ Pr Z t)) I
    exact (hφ.of_le (by exact_mod_cast le_top)).comp (contDiffOn_id.prodMk (hZs.prodMk hJ)) htraj
  obtain ⟨hpg, -, -, -⟩ := steering_invisible_aux_jets Pr
  have hUfull : ∀ (i : Fin (F.k + 1)) (q : Fin 2),
      SmoothFamN n I univ (fun t x ↦ Ufull F κ Pr φ Z (i.val + 1) t x q) := by
    intro i q
    obtain ⟨-, -, -, hU, -⟩ := fieldOf_succ F κ Pr Z i.val i.isLt
    have h1 : SmoothFamN n I univ (fun t x ↦ Fψ F κ Pr φ Z t * perpGrad Pr.H x q) :=
      smoothFamN_mul isOpen_univ (smoothFamN_const univ hFψ)
        (smoothFamN_fixed I univ (g := fun x ↦ perpGrad Pr.H x q)
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) q).contDiff.comp hpg))
    have h2 : SmoothFamN n I univ (fun t x ↦ ∑ j ∈ Finset.range (i.val + 1),
        (fieldOf F κ Pr Z j).u t x q) :=
      smoothFamN_sum isOpen_univ _ (fun j t x ↦ (fieldOf F κ Pr Z j).u t x q) fun j hj ↦
        ((hL j (by have := Finset.mem_range.1 hj; omega)).2.2 q).mono
          (hsubm j (by have := Finset.mem_range.1 hj; omega)) subset_rfl
    refine ⟨fun t ht ↦ ((h1.smooth t ht).add (h2.smooth t ht)).congr fun x _ ↦ ?_, fun w ↦ ?_⟩
    · change Ufull F κ Pr φ Z (i.val + 1) t x q = _
      simp only [Ufull, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hU t x,
          tower_layers_reg_aux_sumApply]
    · have hj := (smoothFamN_add isOpen_univ h1 h2).joint w
      refine hj.congr fun z _ ↦ ?_
      congr 1
      funext x
      show Ufull F κ Pr φ Z (i.val + 1) z.1 x q = _
      simp only [Ufull, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hU z.1 x,
          tower_layers_reg_aux_sumApply]
  have hrowOm : ContDiffOn ℝ n (fun t ↦ κ * F.base.A0 * Real.sin (ψOf F Z t)) I :=
    contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn (hcl.ψ.mono hsub0))
  have hrowXt : ∀ i : Fin (F.k + 1), ContDiffOn ℝ n
      (fun t ↦ Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
        (Ufull F κ Pr φ Z (i.val + 1)) t
        (XtOf F Z i t)) I := by
    intro i
    have hjet : ∀ (q : Fin 2) (a b : ℕ), ContDiffOn ℝ n
        (fun t ↦ Analysis.truncJet (F.P (i.val + 1)).M
          (Ufull F κ Pr φ Z (i.val + 1) t) q a b) I := by
      intro q a b
      unfold Analysis.truncJet Analysis.vjet
      split_ifs
      · exact (hUfull i q).contDiffOn_eval (List.replicate a 0 ++ List.replicate b 1) (mem_univ 0)
      · exact contDiffOn_const
    have hco : ∀ a b : ℕ, ContDiffOn ℝ n (fun t ↦ (XtOf F Z i t).coeff a b) I := fun a b ↦
      (hcast (tower_timeSmooth_aux_coeff _ a b)).comp_contDiffOn
        ((hcl.Xt i).mono (hsubm _ (by omega)))
    refine contDiffOn_pi.2 fun idx ↦ ?_
    change ContDiffOn ℝ n (fun t ↦
        (-(∑ a ∈ Finset.range (idx.1.1.val + 1), ∑ b ∈ Finset.range (idx.1.2.val + 1),
        Analysis.truncJet (F.P (i.val + 1)).M (Ufull F κ Pr φ Z (i.val + 1) t) 0 a b *
          ((Nat.factorial idx.1.1.val : ℝ) * Nat.factorial idx.1.2.val /
            (Nat.factorial a * Nat.factorial b)) *
          (XtOf F Z i t).coeff (idx.1.1.val - a + 1) (idx.1.2.val - b) /
            ((Nat.factorial (idx.1.1.val - a) : ℝ) * Nat.factorial (idx.1.2.val - b))) -
      (∑ a ∈ Finset.range (idx.1.1.val + 1), ∑ b ∈ Finset.range (idx.1.2.val + 1),
        Analysis.truncJet (F.P (i.val + 1)).M (Ufull F κ Pr φ Z (i.val + 1) t) 1 a b *
          ((Nat.factorial idx.1.1.val : ℝ) * Nat.factorial idx.1.2.val /
            (Nat.factorial a * Nat.factorial b)) *
          (XtOf F Z i t).coeff (idx.1.1.val - a) (idx.1.2.val - b + 1) /
            ((Nat.factorial (idx.1.1.val - a) : ℝ) * Nat.factorial (idx.1.2.val - b))))) I
    refine (ContDiffOn.neg (ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_)).sub
      (ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_)
    · exact (((hjet 0 a b).mul contDiffOn_const).mul (hco _ _)).div_const _
    · exact (((hjet 1 a b).mul contDiffOn_const).mul (hco _ _)).div_const _
  have hrowY : ∀ i : Fin (F.k + 1), ContDiffOn ℝ n
      (fun t ↦ (fderiv ℝ (Ufull F κ Pr φ Z (i.val + 1) t) 0).comp (YOf F Z i t)) I := fun i ↦
    (tower_timeSmooth_aux_fderivN _ (hUfull i)).clm_comp ((hcl.Y i).mono (hsubm _ (by omega)))
  have hrowYR : ∀ i : Fin (F.k + 1), ContDiffOn ℝ n
      (fun t ↦ ((bg0 F κ Pr Z (i.val + 1)).sigma κ •
        ampGen (aCoef (bg0 F κ Pr Z (i.val + 1)) (XtOf F Z i) t) (bCoef (XtOf F Z i) t)).comp (YROf
          F Z i t)) I := by
    intro i
    have hxi : ContDiffOn ℝ n (fun t ↦ xiN (XtOf F Z i) t) I := by
      change ContDiffOn ℝ n (fun t ↦ Analysis.Poly.linVec (XtOf F Z i t)) I
      exact (regN_Ft_aux_linVec _ |>.of_le (by exact_mod_cast le_top)).comp_contDiffOn
        ((hcl.Xt i).mono (hsubm _ (by omega)))
    have hxi0 : ∀ t ∈ I, xiN (XtOf F Z i) t ≠ 0 := by
      intro t ht h0
      have hc := ((hreg t (hsub0 ht)).2.2 i).2.2.2.2.2.2.2.2.1
      have : ‖Analysis.Poly.linVec ((Z t).2.2 i).1‖ = 0 := by
        change ‖xiN (XtOf F Z i) t‖ = 0
        rw [h0, norm_zero]
      linarith [hF.c_pos]
    have hAf : 1 ≤ (bg0 F κ Pr Z (i.val + 1)).Aflat := by
      rw [hAflat i]; exact (hH.Aflat (i.val + 1) (by omega) (by omega)).1
    have hG : ContDiffOn ℝ n (fun t ↦ (bg0 F κ Pr Z (i.val + 1)).G t) I := by
      change ContDiffOn ℝ n (fun t ↦ (pd 0 ((bg0 F κ Pr Z (i.val + 1)).Th t) 0) • e 0 +
        (pd 1 ((bg0 F κ Pr Z (i.val + 1)).Th t) 0) • e 1) I
      exact ((hjets i 1 0).1.smul contDiffOn_const).add ((hjets i 0 1).1.smul contDiffOn_const)
    have ha : ContDiffOn ℝ n (fun t ↦ aCoef (bg0 F κ Pr Z (i.val + 1)) (XtOf F Z i) t) I := by
      unfold aCoef
      refine ContDiffOn.div ?_ ((hxi.norm_sq (𝕜 := ℝ)).mul contDiffOn_const) fun t ht ↦ ?_
      · exact (((regN_Ft_aux_perp.of_le (by exact_mod_cast le_top)).comp_contDiffOn hxi).inner
            (𝕜 := ℝ) hG).neg
      · exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hxi0 t ht))) (by linarith)
    have hb : ContDiffOn ℝ n (fun t ↦ bCoef (XtOf F Z i) t) I := by
      unfold bCoef
      exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) (0 : Fin 2)).contDiff.comp_contDiffOn hxi
    have hamp : ContDiffOn ℝ n (fun t ↦ ampGen (aCoef (bg0 F κ Pr Z (i.val + 1)) (XtOf F Z i) t)
        (bCoef (XtOf F Z i) t)) I := by
      simp only [tower_timeSmooth_aux_ampGen]
      exact (ha.smul contDiffOn_const).add (hb.smul contDiffOn_const)
    exact (hamp.const_smul _).clm_comp ((hcl.YR i).mono (hsubm _ (by omega)))
  change ContDiffOn ℝ n (fun t ↦ (Fψ F κ Pr φ Z t, κ * F.base.A0 * Real.sin (ψOf F Z t),
    fun i : Fin (F.k + 1) ↦ (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
        (Ufull F κ Pr φ Z (i.val + 1)) t (XtOf F Z i t),
      (fderiv ℝ (Ufull F κ Pr φ Z (i.val + 1) t) 0).comp (YOf F Z i t),
      ((bg0 F κ Pr Z (i.val + 1)).sigma κ •
          ampGen (aCoef (bg0 F κ Pr Z (i.val + 1)) (XtOf F Z i) t) (bCoef (XtOf F Z i) t)).comp
            (YROf F Z i t)))) I
  exact hFψ.prodMk (hrowOm.prodMk (contDiffOn_pi.2 fun i ↦
      (hrowXt i).prodMk ((hrowY i).prodMk (hrowYR i))))

/-- The velocity that moves layer `n` along a path: the stirrer rate `ψdot s` times the rotation
field `perpGrad Pr.H`, plus the background velocity of `bg0 F κ Pr Z n`. -/
@[expose] def Unat (ψdot : ℝ → ℝ) (Z : ℝ → E F) (n : ℕ) (s : ℝ) (x : R2) : R2 :=
  ψdot s • perpGrad Pr.H x + (bg0 F κ Pr Z n).U s x

/-- A function that is `C^n` on `[a, b]` and on `[c, d]` with `c < b` is `C^n` on `[a, d]`. -/
theorem stage_path_smooth_aux_glue {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : WithTop ℕ∞}
    {f : ℝ → V} {a b c d : ℝ} (hcb : c < b) (h1 : ContDiffOn ℝ n f (Icc a b))
    (h2 : ContDiffOn ℝ n f (Icc c d)) :
    ContDiffOn ℝ n f (Icc a d) := by
  intro x hx
  by_cases hxb : x < b
  · have hx1 : x ∈ Icc a b := ⟨hx.1, hxb.le⟩
    have hmem : Icc a b ∈ 𝓝[Icc a d] x :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a d) (Iio_mem_nhds hxb)) fun y hy ↦
        ⟨hy.1.1, hy.2.le⟩
    exact (h1 x hx1).mono_of_mem_nhdsWithin hmem
  · have hxc : c < x := hcb.trans_le (le_of_not_gt hxb)
    have hx2 : x ∈ Icc c d := ⟨hxc.le, hx.2⟩
    have hmem : Icc c d ∈ 𝓝[Icc a d] x :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a d) (Ioi_mem_nhds hxc)) fun y hy ↦
        ⟨hy.2.le, hy.1.2⟩
    exact (h2 x hx2).mono_of_mem_nhdsWithin hmem

/-- The right side of the phase equation, `t ↦ truncField M M v t (Xt t)`, is `C^n` on `I` when the
velocity family `v` and the phase `Xt` are. -/
private theorem stage_path_smooth_aux_rowXt {n : ℕ∞} {I : Set ℝ} (M : ℕ) (v : ℝ → R2 → R2)
    (hv : ∀ q : Fin 2, SmoothFamN n I univ (fun t x ↦ v t x q)) (Xt : ℝ → Analysis.Poly M)
    (hXt : ContDiffOn ℝ n Xt I) :
      ContDiffOn ℝ n (fun t ↦ Analysis.truncField M M v t (Xt t)) I := by
  have hcast : ∀ {g : Analysis.Poly M → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ n g := fun hg ↦
    hg.of_le (by exact_mod_cast le_top)
  have hjet : ∀ (q : Fin 2) (a b : ℕ),
      ContDiffOn ℝ n (fun t ↦ Analysis.truncJet M (v t) q a b) I := by
    intro q a b
    unfold Analysis.truncJet Analysis.vjet
    split_ifs
    · exact (hv q).contDiffOn_eval (List.replicate a 0 ++ List.replicate b 1) (mem_univ 0)
    · exact contDiffOn_const
  have hco : ∀ a b : ℕ, ContDiffOn ℝ n (fun t ↦ (Xt t).coeff a b) I := fun a b ↦
    (hcast (tower_timeSmooth_aux_coeff _ a b)).comp_contDiffOn hXt
  refine contDiffOn_pi.2 fun idx ↦ ?_
  change ContDiffOn ℝ n (fun t ↦
      (-(∑ a ∈ Finset.range (idx.1.1.val + 1), ∑ b ∈ Finset.range (idx.1.2.val + 1),
      Analysis.truncJet M (v t) 0 a b *
        ((Nat.factorial idx.1.1.val : ℝ) * Nat.factorial idx.1.2.val /
          (Nat.factorial a * Nat.factorial b)) *
        (Xt t).coeff (idx.1.1.val - a + 1) (idx.1.2.val - b) /
          ((Nat.factorial (idx.1.1.val - a) : ℝ) * Nat.factorial (idx.1.2.val - b))) -
    (∑ a ∈ Finset.range (idx.1.1.val + 1), ∑ b ∈ Finset.range (idx.1.2.val + 1),
      Analysis.truncJet M (v t) 1 a b *
        ((Nat.factorial idx.1.1.val : ℝ) * Nat.factorial idx.1.2.val /
          (Nat.factorial a * Nat.factorial b)) *
        (Xt t).coeff (idx.1.1.val - a) (idx.1.2.val - b + 1) /
          ((Nat.factorial (idx.1.1.val - a) : ℝ) * Nat.factorial (idx.1.2.val - b))))) I
  refine (ContDiffOn.neg (ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_)).sub
    (ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_)
  · exact (((hjet 0 a b).mul contDiffOn_const).mul (hco _ _)).div_const _
  · exact (((hjet 1 a b).mul contDiffOn_const).mul (hco _ _)).div_const _

/-- The right side of the propagator equation, the strain generator `σ ampGen(a, b)` composed with
`YR t`, is `C^n` on `I`. The hypotheses are that the phase, the background `G` and `YR` are `C^n`
and that the frequency `xiN Xt t` and `B.Aflat` do not vanish. -/
private theorem stage_path_smooth_aux_rowYR {n : ℕ∞} {I : Set ℝ} {M : ℕ} (B : Background)
    (Xt : ℝ → Analysis.Poly M)
    (hXt : ContDiffOn ℝ n Xt I) (hG : ContDiffOn ℝ n (fun t ↦ B.G t) I)
    (hxi0 : ∀ t ∈ I, xiN Xt t ≠ 0)
    (hAf : B.Aflat ≠ 0) (YR : ℝ → (R2 →L[ℝ] R2)) (hYR : ContDiffOn ℝ n YR I) (κ : ℝ) :
    ContDiffOn ℝ n (fun t ↦ (B.sigma κ • ampGen (aCoef B Xt t) (bCoef Xt t)).comp (YR t)) I := by
  have hxi : ContDiffOn ℝ n (fun t ↦ xiN Xt t) I := by
    change ContDiffOn ℝ n (fun t ↦ Analysis.Poly.linVec (Xt t)) I
    exact (regN_Ft_aux_linVec _ |>.of_le (by exact_mod_cast le_top)).comp_contDiffOn hXt
  have ha : ContDiffOn ℝ n (fun t ↦ aCoef B Xt t) I := by
    unfold aCoef
    refine ContDiffOn.div ?_ ((hxi.norm_sq (𝕜 := ℝ)).mul contDiffOn_const) fun t ht ↦ ?_
    · exact (((regN_Ft_aux_perp.of_le (by exact_mod_cast le_top)).comp_contDiffOn hxi).inner
          (𝕜 := ℝ) hG).neg
    · exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hxi0 t ht))) hAf
  have hb : ContDiffOn ℝ n (fun t ↦ bCoef Xt t) I := by
    unfold bCoef
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) (0 : Fin 2)).contDiff.comp_contDiffOn hxi
  have hamp : ContDiffOn ℝ n (fun t ↦ ampGen (aCoef B Xt t) (bCoef Xt t)) I := by
    simp only [tower_timeSmooth_aux_ampGen]
    exact (ha.smul contDiffOn_const).add (hb.smul contDiffOn_const)
  exact (hamp.const_smul _).clm_comp hYR

/-- If the layers below `i + 1` have `C^n` velocity families and the stirrer rate is `C^n`, then
both components of `Unat` for layer `i + 1` are `C^n` families on `[tIn (i + 1), T']`. -/
private theorem stage_path_smooth_aux_Unat {n : ℕ∞} (Z : ℝ → E F) (T' : ℝ) (ψdot : ℝ → ℝ)
    (hψd : ContDiffOn ℝ n ψdot (Icc 0 T')) (i : Fin (F.k + 1))
    (htIn0 : 0 ≤ F.tIn (i.val + 1)) (hmono : ∀ j m : ℕ, j ≤ m → F.tIn j ≤ F.tIn m)
    (hL : ∀ j < i.val + 1, ∀ q : Fin 2, SmoothFamN n (Icc (F.tIn j) T') univ (fun t x ↦
      (fieldOf F κ Pr Z j).u t x q)) :
    ∀ q : Fin 2, SmoothFamN n (Icc (F.tIn (i.val + 1)) T') univ (fun t x ↦
      Unat F κ Pr ψdot Z (i.val + 1) t x q) := by
  intro q
  set I := Icc (F.tIn (i.val + 1)) T'
  obtain ⟨hpg, -, -, -⟩ := steering_invisible_aux_jets Pr
  obtain ⟨-, -, -, hU, -⟩ := fieldOf_succ F κ Pr Z i.val i.isLt
  have h1 : SmoothFamN n I univ (fun t x ↦ ψdot t * perpGrad Pr.H x q) :=
    smoothFamN_mul isOpen_univ (smoothFamN_const univ (hψd.mono (Icc_subset_Icc_left htIn0)))
      (smoothFamN_fixed I univ (g := fun x ↦ perpGrad Pr.H x q)
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) q).contDiff.comp hpg))
  have h2 : SmoothFamN n I univ (fun t x ↦ ∑ j ∈ Finset.range (i.val + 1),
      (fieldOf F κ Pr Z j).u t x q) :=
    smoothFamN_sum isOpen_univ _ (fun j t x ↦ (fieldOf F κ Pr Z j).u t x q) fun j hj ↦
      (hL j (Finset.mem_range.1 hj) q).mono
        (Icc_subset_Icc_left (hmono j (i.val + 1) (Finset.mem_range.1 hj).le)) subset_rfl
  refine ⟨fun t ht ↦ ((h1.smooth t ht).add (h2.smooth t ht)).congr fun x _ ↦ ?_, fun w ↦ ?_⟩
  · change Unat F κ Pr ψdot Z (i.val + 1) t x q = _
    simp only [Unat, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hU t x,
        tower_layers_reg_aux_sumApply]
  · have hj := (smoothFamN_add isOpen_univ h1 h2).joint w
    refine hj.congr fun z _ ↦ ?_
    congr 1
    funext x
    show Unat F κ Pr ψdot Z (i.val + 1) z.1 x q = _
    simp only [Unat, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hU z.1 x,
        tower_layers_reg_aux_sumApply]

/-- A Volterra solution of the tower equations is smooth. Suppose `Z` is admissible on `[t₀, T']`,
its stirrer angle is smooth on `[0, t_s + ε]`, and on the relevant intervals its coordinates have
the derivatives given by the steering law `φ`, the base equation and the layer equations with
velocity `Unat`. If `φ` is smooth near the trajectory, then `PathClass F ⊤ Z T'` holds. -/
theorem stage_path_smooth (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κ T R γ c r₀) (φ : SteeringLaw F) (t₀ t_s ε T' : ℝ) (h Z : ℝ → E F)
    (ht₀ : 0 ≤ t₀) (hT' : t₀ < T') (hT : T' ≤ T) (hts : t_s ≤ t₀) (hε : 0 < ε)
    (htIn : ∀ m, m ≤ F.k + 1 → F.tIn m ≤ t_s) (htIn' : ∀ m, m ≤ F.k + 1 → F.tIn m < T')
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hH : HistOK F κ Pr h t₀ R)
    (hZ : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z)
    (hψ0 : ContDiffOn ℝ ∞ (ψOf F Z) (Icc 0 (t_s + ε))) (ψdot : ℝ → ℝ)
    (hψdot : ∀ t ∈ Icc 0 T', HasDerivWithinAt (ψOf F Z) (ψdot t) (Icc 0 T') t)
    (U : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2))))
    (hφ : ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦ φ w.1 w.2.1 w.2.2) U)
    (htraj : ∀ t ∈ Icc t_s T', (t, Z t, siteGrads F κ Pr Z t) ∈ U)
    (hψ : ∀ t ∈ Icc t_s T', HasDerivWithinAt (ψOf F Z) (Fψ F κ Pr φ Z t) (Icc t_s T') t)
    (hOm : ∀ t ∈ Icc 0 T', HasDerivWithinAt (Om0Of F Z)
      (κ * F.base.A0 * Real.sin (ψOf F Z t)) (Icc 0 T') t)
    (hX : ∀ i : Fin (F.k + 1), ∀ t ∈ Icc (F.tIn (i.val + 1)) T',
      HasDerivWithinAt (XtOf F Z i)
        (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
          (Unat F κ Pr ψdot Z (i.val + 1)) t (XtOf F Z i t))
        (Icc (F.tIn (i.val + 1)) T') t)
    (hY : ∀ i : Fin (F.k + 1), ∀ t ∈ Icc (F.tIn (i.val + 1)) T',
      HasDerivWithinAt (YOf F Z i)
        ((fderiv ℝ (Unat F κ Pr ψdot Z (i.val + 1) t) 0).comp (YOf F Z i t))
        (Icc (F.tIn (i.val + 1)) T') t)
    (hR : ∀ i : Fin (F.k + 1), ∀ t ∈ Icc (F.tIn (i.val + 1)) T',
      HasDerivWithinAt (YROf F Z i)
        (((bg0 F κ Pr Z (i.val + 1)).sigma κ •
            ampGen (aCoef (bg0 F κ Pr Z (i.val + 1)) (XtOf F Z i) t) (bCoef (XtOf F Z i) t)).comp
              (YROf F Z i t))
        (Icc (F.tIn (i.val + 1)) T') t) :
    PathClass F ⊤ Z T' := by
  have hts0 : 0 ≤ t_s := (hF.tIn_mem 0 (Nat.zero_le _)).1.trans (htIn 0 (Nat.zero_le _))
  have htsT : t_s < T' := by linarith
  have hT0 : 0 < T' := by linarith
  have hU0 : UniqueDiffOn ℝ (Icc 0 T') := uniqueDiffOn_Icc hT0
  have htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m := fun m hm ↦ (hF.tIn_mem m hm).1
  have hera : ∀ i : Fin (F.k + 1), Icc (F.tIn (i.val + 1)) T' ⊆ Icc 0 T' := fun i ↦
    Icc_subset_Icc_left (htIn0 _ (by omega))
  have heraU : ∀ i : Fin (F.k + 1), UniqueDiffOn ℝ (Icc (F.tIn (i.val + 1)) T') := fun i ↦
    uniqueDiffOn_Icc (htIn' _ (by omega))
  obtain ⟨Rb, -, hfacts⟩ := tower_layers_reg F κ Pr T R γ c r₀ hF
  obtain ⟨-, -, -, -, hAflat, -⟩ := hfacts t₀ T' h Z ht₀ hT'.le hT hh hhR hH hZ
  have hreg := tower_timeSmooth_aux_region F hhR hZ
  have hZs : Kit.VolterraAdm 0 t_s T' h (Region F R γ c r₀) Z :=
    ⟨fun s hs ↦ hZ.hist s ⟨hs.1, hs.2.trans hts⟩, hZ.cont, fun s hs ↦
      hreg s ⟨hts0.trans hs.1, hs.2⟩⟩
  have hHs : HistOK F κ Pr h t_s R := ⟨htIn, hH.Aflat⟩
  have hhs : ContinuousOn h (Icc 0 t_s) := hh.mono (Icc_subset_Icc_right hts)
  have hhRs : ∀ s ∈ Icc 0 t_s, h s ∈ Region F R γ c r₀ := fun s hs ↦ hhR s ⟨hs.1, hs.2.trans hts⟩
  have claim : ∀ n : ℕ, ContDiffOn ℝ n (ψOf F Z) (Icc 0 T') ∧
      ContDiffOn ℝ n (Om0Of F Z) (Icc 0 T') ∧
      (∀ i : Fin (F.k + 1), ContDiffOn ℝ n (XtOf F Z i) (Icc (F.tIn (i.val + 1)) T')) ∧
      (∀ i : Fin (F.k + 1), ContDiffOn ℝ n (YOf F Z i) (Icc (F.tIn (i.val + 1)) T')) ∧
      (∀ i : Fin (F.k + 1), ContDiffOn ℝ n (YROf F Z i) (Icc (F.tIn (i.val + 1)) T')) := by
    intro n
    induction n with
    | zero =>
      have hc := hZ.cont
      have h3 : ∀ i : Fin (F.k + 1), ContinuousOn (fun s ↦ (Z s).2.2 i) (Icc 0 T') := fun i ↦
        (continuous_apply i).comp_continuousOn
          (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hc))
      simp only [Nat.cast_zero, contDiffOn_zero]
      exact ⟨continuous_fst.comp_continuousOn hc,
        continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hc),
        fun i ↦ (continuous_fst.comp_continuousOn (h3 i)).mono (hera i),
        fun i ↦ (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn (h3 i))).mono
          (hera i),
        fun i ↦ (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn (h3 i))).mono
          (hera i)⟩
    | succ n ih =>
      obtain ⟨iψ, iΩ, iX, iY, iR⟩ := ih
      have hclN : PathClass F (n : ℕ∞) Z T' :=
        ⟨by exact_mod_cast iψ, by exact_mod_cast iΩ, fun i ↦ by exact_mod_cast iX i, fun i ↦ by
          exact_mod_cast iY i,
          fun i ↦ by exact_mod_cast iR i⟩
      have hL := tower_timeSmooth_aux_layersN F κ Pr T R γ c r₀ hF t₀ T' h Z ht₀ hT' hT htIn'
          hh hhR hH hZ hclN
      have hG := tower_timeSmooth F κ Pr T R γ c r₀ hF φ t_s T' h Z hts0 htsT hT htIn' hhs
          hhRs hHs hZs hclN
        U hφ htraj
      have hFψ' : ContDiffOn ℝ (n : ℕ∞) (fun t ↦ (G F κ Pr φ t Z).1) (Icc t_s T') :=
        contDiff_fst.comp_contDiffOn hG
      have hFψ : ContDiffOn ℝ n (fun t ↦ Fψ F κ Pr φ Z t) (Icc t_s T') := by exact_mod_cast hFψ'
      have hψs : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (ψOf F Z) (Icc t_s T') := by
        rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc htsT)]
        exact ⟨fun t ht ↦ (hψ t ht).differentiableWithinAt, fun h ↦ absurd h (by simp),
          hFψ.congr fun t ht ↦ (hψ t ht).derivWithin (uniqueDiffOn_Icc htsT t ht)⟩
      have hψ1 : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (ψOf F Z) (Icc 0 T') :=
        stage_path_smooth_aux_glue (lt_add_of_pos_right t_s hε)
          (hψ0.of_le (by exact_mod_cast le_top))
          (hψs.mono (Icc_subset_Icc_right le_rfl))
      have hΩ1 : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Om0Of F Z) (Icc 0 T') := by
        rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hU0]
        refine ⟨fun t ht ↦ (hOm t ht).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
        exact (contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn iψ)).congr
          fun t ht ↦ (hOm t ht).derivWithin (hU0 t ht)
      have hψd : ContDiffOn ℝ n ψdot (Icc 0 T') := by
        have h1 :=
          ((contDiffOn_succ_iff_derivWithin hU0).1 (by rw [← Nat.cast_succ]; exact hψ1)).2.2
        exact h1.congr fun t ht ↦ ((hψdot t ht).derivWithin (hU0 t ht)).symm
      have hψdN : ContDiffOn ℝ (n : ℕ∞) ψdot (Icc 0 T') := by exact_mod_cast hψd
      have hUn : ∀ (i : Fin (F.k + 1)) (q : Fin 2),
          SmoothFamN (n : ℕ∞) (Icc (F.tIn (i.val + 1)) T') univ
          (fun t x ↦ Unat F κ Pr ψdot Z (i.val + 1) t x q) := fun i ↦
        stage_path_smooth_aux_Unat F κ Pr Z T' ψdot hψdN i (htIn0 _ (by omega)) hF.tIn_mono
          (fun j hj q ↦ (hL j (by omega)).2.2 q)
      have hX1 : ∀ i : Fin (F.k + 1), ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (XtOf F Z i)
          (Icc (F.tIn (i.val + 1)) T') := by
        intro i
        have hrow := stage_path_smooth_aux_rowXt (F.P (i.val + 1)).M
            (Unat F κ Pr ψdot Z (i.val + 1))
          (hUn i) (XtOf F Z i) (hclN.Xt i)
        rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (heraU i)]
        refine ⟨fun t ht ↦ (hX i t ht).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
        refine (ContDiffOn.congr (by exact_mod_cast hrow) fun t ht ↦
            (hX i t ht).derivWithin (heraU i t ht))
      have hY1 : ∀ i : Fin (F.k + 1), ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (YOf F Z i)
          (Icc (F.tIn (i.val + 1)) T') := by
        intro i
        have hrow := (tower_timeSmooth_aux_fderivN _ (hUn i)).clm_comp (hclN.Y i)
        rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (heraU i)]
        refine ⟨fun t ht ↦ (hY i t ht).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
        exact ContDiffOn.congr (by exact_mod_cast hrow) fun t ht ↦
            (hY i t ht).derivWithin (heraU i t ht)
      have hR1 : ∀ i : Fin (F.k + 1), ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (YROf F Z i)
          (Icc (F.tIn (i.val + 1)) T') := by
        intro i
        have hjets := tower_timeSmooth_aux_bgJetsN F κ Pr Z T' i.val i.isLt hF.tIn_mono
          (fun j hj ↦ hL j (by omega))
        have hGi : ContDiffOn ℝ (n : ℕ∞) (fun t ↦ (bg0 F κ Pr Z (i.val + 1)).G t)
            (Icc (F.tIn (i.val + 1)) T') := by
          change ContDiffOn ℝ (n : ℕ∞) (fun t ↦ (pd 0 ((bg0 F κ Pr Z (i.val + 1)).Th t) 0) • e 0 +
            (pd 1 ((bg0 F κ Pr Z (i.val + 1)).Th t) 0) • e 1) (Icc (F.tIn (i.val + 1)) T')
          exact ((hjets 1 0).1.smul contDiffOn_const).add ((hjets 0 1).1.smul contDiffOn_const)
        have hxi0 : ∀ t ∈ Icc (F.tIn (i.val + 1)) T', xiN (XtOf F Z i) t ≠ 0 := by
          intro t ht h0
          have hc := ((hreg t (hera i ht)).2.2 i).2.2.2.2.2.2.2.2.1
          have : ‖Analysis.Poly.linVec ((Z t).2.2 i).1‖ = 0 := by
            change ‖xiN (XtOf F Z i) t‖ = 0
            rw [h0, norm_zero]
          linarith [hF.c_pos]
        have hAf : (bg0 F κ Pr Z (i.val + 1)).Aflat ≠ 0 := by
          rw [hAflat i]; linarith [(hH.Aflat (i.val + 1) (by omega) (by omega)).1]
        have hrow := stage_path_smooth_aux_rowYR (bg0 F κ Pr Z (i.val + 1)) (XtOf F Z i)
            (hclN.Xt i) hGi hxi0 hAf
          (YROf F Z i) (hclN.YR i) κ
        rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (heraU i)]
        refine ⟨fun t ht ↦ (hR i t ht).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
        exact ContDiffOn.congr (by exact_mod_cast hrow) fun t ht ↦
            (hR i t ht).derivWithin (heraU i t ht)
      exact ⟨hψ1, hΩ1, hX1, hY1, hR1⟩
  refine ⟨contDiffOn_infty.2 fun n ↦ (claim n).1, contDiffOn_infty.2 fun n ↦ (claim n).2.1,
    fun i ↦ contDiffOn_infty.2 fun n ↦ (claim n).2.2.1 i, fun i ↦ contDiffOn_infty.2 fun n ↦
      (claim n).2.2.2.1 i,
    fun i ↦ contDiffOn_infty.2 fun n ↦ (claim n).2.2.2.2 i⟩

end Tower
end Evolution
end BoussinesqBlowup
