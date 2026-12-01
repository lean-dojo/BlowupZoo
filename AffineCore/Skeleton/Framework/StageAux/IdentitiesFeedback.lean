/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Identities
import AffineCore.Framework.ODE.Along
import AffineCore.Framework.ODE.Linear
import AffineCore.Framework.ODE.Propagator
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Topology.Sheaves.Init

/-!
# Lemma 4.1 (iv): the feedback rate in polar form

Part (iv) of Lemma 4.1 (`StageAnalysis.FeedbackForms`) writes the feedback rate of layer `j`, the
rotation rate that keeps the horizontal covector component fixed, in polar coordinates:
`feedback = Σ ramp_i Ω_i sin (phi_i) sin (θ_{i,j}) / cos (phi_j)` (`feedback_sin_form`), and the
equivalent strain form (`feedback_sigma_form`). We also show that `psidot` equals the feedback
exactly when `ζ_j 0` is stationary (`psidot_eq_feedback_iff`), and that on the steer `ζ 0` follows
`Zsteer` (`zeta_fst_eq_Zsteer`). `feedbackForms_of_covectorTransport` derives part (iv) from part
(i), the loop part and parts (b), (c) of Lemma S.
-/

public section

noncomputable section

open Set Filter Topology
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace IdentitiesFeedback

/-- `⟨(unitAt a)^⊥, r unitAt b⟩ = -r sin (b - a)`. -/
private theorem inner_perp_unitAt (a b r : ℝ) :
    inner ℝ (Mat2.perp (Mat2.unitAt a)) (r • Mat2.unitAt b) = -(r * Real.sin (b - a)) := by
  rw [inner_coord, (Mat2.perp_coord _).1, (Mat2.perp_coord _).2, (Mat2.unitAt_coord a).1,
    (Mat2.unitAt_coord a).2]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [(Mat2.unitAt_coord b).1, (Mat2.unitAt_coord b).2, Real.sin_sub]
  ring

/-- The feedback sum in polar coordinates: with the covectors `unitAt φ_i` and `r unitAt φj`, the
quotient by the vertical component becomes `Σ w Ω sin (φ_i) sin (φj - φ_i) / cos φj`. -/
theorem closed_form {ι : Type*} (s : Finset ι) (w Ω φ : ι → ℝ) {r : ℝ} (φj : ℝ) (hr : r ≠ 0) :
    -(∑ i ∈ s, w i * Ω i * (Mat2.unitAt (φ i)) 0 *
        inner ℝ (Mat2.perp (Mat2.unitAt (φ i))) (r • Mat2.unitAt φj)) / ((r • Mat2.unitAt φj) 1) =
      (∑ i ∈ s, w i * Ω i * Real.sin (φ i) * Real.sin (φj - φ i)) / Real.cos φj := by
  have h1 : (r • Mat2.unitAt φj) 1 = r * Real.cos φj := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [(Mat2.unitAt_coord φj).2]
  have hsum : ∑ i ∈ s, w i * Ω i * (Mat2.unitAt (φ i)) 0 *
        inner ℝ (Mat2.perp (Mat2.unitAt (φ i))) (r • Mat2.unitAt φj) =
      -(r * ∑ i ∈ s, w i * Ω i * Real.sin (φ i) * Real.sin (φj - φ i)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [(Mat2.unitAt_coord (φ i)).1, inner_perp_unitAt]
    ring
  rw [hsum, h1, neg_neg, mul_div_mul_left _ _ hr]

/-- The polar feedback sum rewritten as minus the strain sum `Σ w Ω sin² θ` plus a `tan φj` term. -/
theorem sigma_form {ι : Type*} (s : Finset ι) (w Ω θ : ι → ℝ) (φj : ℝ) (hcos : Real.cos φj ≠ 0) :
    (∑ i ∈ s, w i * Ω i * Real.sin (φj - θ i) * Real.sin (θ i)) / Real.cos φj =
      -(∑ i ∈ s, w i * Ω i * Real.sin (θ i) ^ 2) +
        (∑ i ∈ s, w i * Ω i * Real.sin (θ i) * Real.cos (θ i)) * Real.tan φj := by
  rw [Real.tan_eq_sin_div_cos, Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Real.sin_sub]
  field_simp
  ring

/-- The first coordinate of `-(ψ' R + Σ c_i u_i^⊥ ⊗ u_i)ᵀ ζ`. -/
private theorem neg_transpose_apply_fst {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → R2) (ψd : ℝ)
    (ζ : R2) :
    (-(Mat2.transpose (ψd • Mat2.rotGen + ∑ i ∈ s, c i • Mat2.outer (Mat2.perp (u i)) (u i)) ζ)) 0 =
      -(ψd * ζ 1) - ∑ i ∈ s, c i * (u i) 0 * inner ℝ (Mat2.perp (u i)) ζ := by
  have hterm : ∀ i ∈ s, (Mat2.transpose (c i • Mat2.outer (Mat2.perp (u i)) (u i))) ζ =
      (c i * inner ℝ (Mat2.perp (u i)) ζ) • u i := by
    intro i _
    rw [Mat2.transpose_smul, FunLike.coe_smul, Pi.smul_apply, Mat2.transpose_outer_swap,
      Mat2.outer_apply, smul_smul]
  rw [Mat2.transpose_add, Mat2.transpose_smul, Mat2.transpose_sum]
  simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  rw [Mat2.transpose_rotGen_apply, Finset.sum_congr rfl hterm, PiLp.neg_apply,
      PiLp.add_apply, R2.sum_apply]
  simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  rw [(Mat2.perp_coord ζ).1]
  have hs : ∑ i ∈ s, c i * inner ℝ (Mat2.perp (u i)) ζ * (u i) 0 =
      ∑ i ∈ s, c i * (u i) 0 * inner ℝ (Mat2.perp (u i)) ζ :=
    Finset.sum_congr rfl (fun i _ ↦ by ring)
  rw [hs]
  ring

/-- That first coordinate as `ζ 1` times (feedback minus `ψ'`), when `ζ 1 ≠ 0`. -/
private theorem fst_eq_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → R2) (ψd : ℝ) (ζ : R2)
    (hz2 : ζ 1 ≠ 0) :
    -(ψd * ζ 1) - ∑ i ∈ s, c i * (u i) 0 * inner ℝ (Mat2.perp (u i)) ζ =
      ζ 1 * (-(∑ i ∈ s, c i * (u i) 0 * inner ℝ (Mat2.perp (u i)) ζ) / ζ 1 - ψd) := by grind

/-- If `f' = z2 (F - ψd)` with `z2 ≠ 0`, then `ψd = F` exactly when `f' = 0`. -/
private theorem eq_iff_hasDerivWithinAt_zero {f : ℝ → ℝ} {s : Set ℝ} {t z2 F ψd : ℝ}
    (hf : HasDerivWithinAt f (z2 * (F - ψd)) s t) (hz2 : z2 ≠ 0) (hu : UniqueDiffWithinAt ℝ s t) :
    ψd = F ↔ HasDerivWithinAt f 0 s t := by
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at hf
    exact hf
  · intro h0
    have h1 : z2 * (F - ψd) = 0 := hu.eq_deriv _ hf h0
    have h2 : F - ψd = 0 := (mul_eq_zero.1 h1).resolve_left hz2
    linarith

/-- Two continuous functions with the same derivative on `(a, b)` and the same value at `a` agree on
`[a, b]`. -/
private theorem eq_of_hasDerivAt_eq {f Z g : ℝ → ℝ} {a b : ℝ} (hfc : ContinuousOn f (Icc a b))
    (hZc : ContinuousOn Z (Icc a b)) (hf : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hZ : ∀ t ∈ Ioo a b, HasDerivAt Z (g t) t) (h0 : f a = Z a) :
    ∀ t ∈ Icc a b, f t = Z t := by
  intro t ht
  have hd : ∀ s ∈ Ioo a b, HasDerivAt (fun x ↦ f x - Z x) 0 s := fun s hs ↦ by
    have := (hf s hs).sub (hZ s hs)
    rwa [sub_self] at this
  have key := ODE.eq_of_hasDerivAt_zero (f := fun s ↦ f s - Z s) (hfc.sub hZc) hd t ht
  have : f t - Z t = 0 := by rw [key, h0, sub_self]
  linarith

/-- For a layer `i ≠ 0`, the readout unit covector is `unitAt (phi i)`. -/
private theorem ehat_of_ne_zero (S : SkeletonReadout) {i : ℕ} (hi : i ≠ 0) (t : ℝ) :
    S.ehat i t = Mat2.unitAt (S.phi i t) := by
  unfold SkeletonReadout.ehat
  rw [ite_eq_right hi]

/-- For layers `i, j ≠ 0`, the pair angle is `phi j - phi i`. -/
private theorem thetaPair_of_ne_zero (S : SkeletonReadout) {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0)
    (t : ℝ) :
    S.thetaPair i j t = S.phi j t - S.phi i t := by
  unfold SkeletonReadout.thetaPair SkeletonReadout.tilt
  rw [ite_eq_right hj, ite_eq_right hi]

/-- In polar form, `feedback_j = Σ_{1 ≤ i < j} ramp_i Ω_i sin (phi_i) sin (θ_{i,j}) / cos
(phi_j)`. -/
private theorem feedback_sin_form (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {j : ℕ}
    {t : ℝ} (hpol : S.zeta j t = ‖S.zeta j t‖ • Mat2.unitAt (S.phi j t)) (hne : S.zeta j t ≠ 0) :
    S.feedback P N1 k j t =
      (∑ i ∈ Finset.Ico 1 j, S.ramp P N1 k i t * S.Omega i t * Real.sin (S.phi i t) *
          Real.sin (S.thetaPair i j t)) / Real.cos (S.phi j t) := by
  have hr : ‖S.zeta j t‖ ≠ 0 := norm_ne_zero_iff.2 hne
  have key := closed_form (Finset.Ico 1 j) (fun i ↦ S.ramp P N1 k i t) (fun i ↦ S.Omega i t)
    (fun i ↦ S.phi i t) (S.phi j t) hr
  unfold SkeletonReadout.feedback
  have hsum : ∀ i ∈ Finset.Ico 1 j,
      S.ramp P N1 k i t * S.Omega i t * (S.ehat i t) 0 *
          inner ℝ (Mat2.perp (S.ehat i t)) (S.zeta j t) =
        S.ramp P N1 k i t * S.Omega i t * (Mat2.unitAt (S.phi i t)) 0 *
          inner ℝ (Mat2.perp (Mat2.unitAt (S.phi i t)))
            (‖S.zeta j t‖ • Mat2.unitAt (S.phi j t)) := by
    intro i hi
    have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.1 hi).1; omega
    rw [ehat_of_ne_zero S hi0, ← hpol]
  have hden : (S.zeta j t) 1 = (‖S.zeta j t‖ • Mat2.unitAt (S.phi j t)) 1 := by rw [← hpol]
  rw [Finset.sum_congr rfl hsum, hden, key]
  refine congrArg (fun y ↦ y / Real.cos (S.phi j t)) (Finset.sum_congr rfl (fun i hi ↦ ?_))
  have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.1 hi).1; omega
  have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.1 hi).2; omega
  rw [thetaPair_of_ne_zero S hi0 hj0]

/-- In polar form, `feedback_j = -SigmaK_j + (Σ ramp_i Ω_i sin θ_{i,j} cos θ_{i,j}) tan (phi_j)`. -/
private theorem feedback_sigma_form (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {j : ℕ}
    {t : ℝ} (hpol : S.zeta j t = ‖S.zeta j t‖ • Mat2.unitAt (S.phi j t)) (hne : S.zeta j t ≠ 0)
    (hcos : Real.cos (S.phi j t) ≠ 0) :
    S.feedback P N1 k j t =
      -S.SigmaK P N1 k j t +
        (∑ i ∈ Finset.Ico 1 j, S.ramp P N1 k i t * S.Omega i t * Real.sin (S.thetaPair i j t) *
            Real.cos (S.thetaPair i j t)) * Real.tan (S.phi j t) := by
  rw [feedback_sin_form S P N1 k hpol hne]
  have hsum : ∀ i ∈ Finset.Ico 1 j,
      S.ramp P N1 k i t * S.Omega i t * Real.sin (S.phi i t) * Real.sin (S.thetaPair i j t) =
        S.ramp P N1 k i t * S.Omega i t * Real.sin (S.phi j t - S.thetaPair i j t) *
          Real.sin (S.thetaPair i j t) := by
    intro i hi
    have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.1 hi).1; omega
    have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.1 hi).2; omega
    rw [thetaPair_of_ne_zero S hi0 hj0, sub_sub_cancel]
  rw [Finset.sum_congr rfl hsum]
  have key := sigma_form (Finset.Ico 1 j) (fun i ↦ S.ramp P N1 k i t) (fun i ↦ S.Omega i t)
    (fun i ↦ S.thetaPair i j t) (S.phi j t) hcos
  rw [key]
  unfold SkeletonReadout.SigmaK
  rfl

/-- The adjoint of a planar matrix is its transpose. -/
private theorem adjoint_eq_transpose (D : Mat2) :
    ContinuousLinearMap.adjoint D = Mat2.transpose D := rfl

/-- `(-Dᵀ ζ_j) 0 = ζ_j 1 (feedback_j - psidot)`. -/
private theorem neg_adjoint_Dbelow_fst (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (j : ℕ) (t : ℝ) (hz2 : (S.zeta j t) 1 ≠ 0) :
    (-(ContinuousLinearMap.adjoint (S.Dbelow P N1 k j t) (S.zeta j t))) 0 =
      (S.zeta j t) 1 * (S.feedback P N1 k j t - S.psidot t) := by
  have key := neg_transpose_apply_fst (Finset.Ico 1 j) (fun i ↦ S.ramp P N1 k i t * S.Omega i t)
    (fun i ↦ S.ehat i t) (S.psidot t) (S.zeta j t)
  rw [adjoint_eq_transpose]
  unfold SkeletonReadout.feedback SkeletonReadout.Dbelow
  rw [key, fst_eq_mul _ _ _ _ _ hz2]

/-- Under the covector law, `(ζ_j 0)' = ζ_j 1 (feedback_j - psidot)`. -/
private theorem hasDerivWithinAt_zeta_fst (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {j : ℕ} {t : ℝ}
    (hD : HasDerivWithinAt (S.zeta j)
      (-(ContinuousLinearMap.adjoint (S.Dbelow P N1 k j t) (S.zeta j t))) (S.Iwin j) t)
    (hz2 : (S.zeta j t) 1 ≠ 0) :
    HasDerivWithinAt (fun s ↦ (S.zeta j s) 0)
      ((S.zeta j t) 1 * (S.feedback P N1 k j t - S.psidot t)) (S.Iwin j) t := by
  have := Tower.hasDerivWithinAt_apply_coord hD 0
  rwa [neg_adjoint_Dbelow_fst S P N1 k j t hz2] at this

/-- On the window of layer `j`, `psidot = feedback_j` exactly when `ζ_j 0` has zero derivative. -/
private theorem psidot_eq_feedback_iff (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {j : ℕ} {t : ℝ} (ht : t ∈ S.Iwin j)
    (hD : HasDerivWithinAt (S.zeta j)
      (-(ContinuousLinearMap.adjoint (S.Dbelow P N1 k j t) (S.zeta j t))) (S.Iwin j) t)
    (hz2 : (S.zeta j t) 1 ≠ 0) :
    S.psidot t = S.feedback P N1 k j t ↔
      HasDerivWithinAt (fun s ↦ (S.zeta j s) 0) 0 (S.Iwin j) t :=
  eq_iff_hasDerivWithinAt_zero (hasDerivWithinAt_zeta_fst S P N1 k hD hz2) hz2
    (uniqueDiffOn_Ico (S.tIn j) S.Tstar t ht)

/-- For differentiable profiles, `ZsteerAt` has derivative `ZdotAt`. -/
private theorem hasDerivAt_ZsteerAt (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (l t : ℝ) (heta : Differentiable ℝ P.eta) (heta2 : Differentiable ℝ P.eta2) :
    HasDerivAt (S.ZsteerAt P N1 k m l) (S.ZdotAt P N1 k m l t) t := by
  unfold SkeletonReadout.ZsteerAt SkeletonReadout.ZdotAt
  have h1 : HasDerivAt (fun s ↦ P.eta (S.Gam P N1 k m * (s - S.tOne m)))
      (deriv P.eta (S.Gam P N1 k m * (t - S.tOne m)) * (S.Gam P N1 k m * 1)) t :=
    (heta _).hasDerivAt.comp t (((hasDerivAt_id t).sub_const (S.tOne m)).const_mul (S.Gam P N1 k m))
  have h2 : HasDerivAt (fun s ↦ P.eta2 (SkeletonReadout.Lam P N1 k m * S.Gam P N1 k m *
        (s - S.tOne m - (S.Gam P N1 k m)⁻¹)))
      (deriv P.eta2 (SkeletonReadout.Lam P N1 k m * S.Gam P N1 k m *
          (t - S.tOne m - (S.Gam P N1 k m)⁻¹)) * (SkeletonReadout.Lam P N1 k m *
            S.Gam P N1 k m * 1)) t :=
    (heta2 _).hasDerivAt.comp t ((((hasDerivAt_id t).sub_const (S.tOne m)).sub_const
      ((S.Gam P N1 k m)⁻¹)).const_mul (SkeletonReadout.Lam P N1 k m * S.Gam P N1 k m))
  have H := ((h1.const_sub 1).const_mul ((S.zeta m (S.tOne m)) 0)).sub
    (h2.const_mul (l * ‖S.zeta m (S.tOne m)‖))
  refine H.congr_deriv ?_
  ring

/-- At `tOne` the steer prescription equals the horizontal covector component. -/
private theorem ZsteerAt_tOne (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    (l : ℝ) (heta0 : P.eta 0 = 0) (heta2 : ∀ y : ℝ, y ≤ 0 → P.eta2 y = 0)
    (hLam : 0 ≤ SkeletonReadout.Lam P N1 k m) (hGam : S.Gam P N1 k m ≠ 0) :
    S.ZsteerAt P N1 k m l (S.tOne m) = (S.zeta m (S.tOne m)) 0 := by
  unfold SkeletonReadout.ZsteerAt
  have h1 : S.Gam P N1 k m * (S.tOne m - S.tOne m) = 0 := by ring
  have h2 : SkeletonReadout.Lam P N1 k m * S.Gam P N1 k m *
      (S.tOne m - S.tOne m - (S.Gam P N1 k m)⁻¹) = -SkeletonReadout.Lam P N1 k m := by grind
  rw [h1, heta0, h2, heta2 _ (neg_nonpos.2 hLam)]
  ring

/-- On the steer window, under the steer control law, `ζ_m 0 = Zsteer`. -/
private theorem zeta_fst_eq_Zsteer (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (hsub : S.Swin m ⊆ S.Iwin m)
    (hD : ∀ t ∈ S.Swin m, HasDerivWithinAt (S.zeta m)
      (-(ContinuousLinearMap.adjoint (S.Dbelow P N1 k m t) (S.zeta m t))) (S.Iwin m) t)
    (hctl : ∀ t ∈ S.Swin m,
      S.psidot t = S.feedback P N1 k m t - S.Zdot P N1 k m t / (S.zeta m t) 1)
    (hz2 : ∀ t ∈ S.Swin m, (S.zeta m t) 1 ≠ 0)
    (heta : Differentiable ℝ P.eta) (heta2 : Differentiable ℝ P.eta2) (heta0 : P.eta 0 = 0)
    (heta2z : ∀ y : ℝ, y ≤ 0 → P.eta2 y = 0) (hLam : 0 ≤ SkeletonReadout.Lam P N1 k m)
    (hGam : S.Gam P N1 k m ≠ 0) :
    ∀ t ∈ S.Swin m, (S.zeta m t) 0 = S.Zsteer P N1 k m t := by
  have hder : ∀ t ∈ S.Swin m,
      HasDerivWithinAt (fun s ↦ (S.zeta m s) 0) (S.Zdot P N1 k m t) (S.Iwin m) t := by
    intro t ht
    refine (hasDerivWithinAt_zeta_fst S P N1 k (hD t ht) (hz2 t ht)).congr_deriv ?_
    rw [hctl t ht]
    field_simp [hz2 t ht]
    ring
  have hfc : ContinuousOn (fun s ↦ (S.zeta m s) 0) (S.Swin m) := fun t ht ↦
    (hder t ht).continuousWithinAt.mono hsub
  have hZ : ∀ t : ℝ, HasDerivAt (S.Zsteer P N1 k m) (S.Zdot P N1 k m t) t := fun t ↦
    hasDerivAt_ZsteerAt S P N1 k m (S.lam m) t heta heta2
  have hZc : ContinuousOn (S.Zsteer P N1 k m) (S.Swin m) := fun t _ ↦
    (hZ t).continuousAt.continuousWithinAt
  have h0 : (S.zeta m (S.tOne m)) 0 = S.Zsteer P N1 k m (S.tOne m) :=
    (ZsteerAt_tOne S P N1 k m (S.lam m) heta0 heta2z hLam hGam).symm
  intro t ht
  have h1b : S.tOne m ≤ S.tB m := ht.1.trans ht.2
  have hIn : S.tIn m ≤ S.tOne m := (hsub (left_mem_Icc.2 h1b)).1
  have hT : S.tB m < S.Tstar := (hsub (right_mem_Icc.2 h1b)).2
  refine eq_of_hasDerivAt_eq (g := S.Zdot P N1 k m) hfc hZc ?_ (fun s _ ↦ hZ s) h0 t ht
  intro s hs
  have hsI : S.Iwin m ∈ 𝓝 s := Ico_mem_nhds (hIn.trans_lt hs.1) (hs.2.trans hT)
  exact (hder s (Ioo_subset_Icc_self hs)).hasDerivAt hsI

/-- Lemma 4.1 (iv) from part (i), the loop part and parts (b), (c) of Lemma S. -/
theorem feedbackForms_of_covectorTransport (W : StageWindows) (P : DesignParams)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (hW : W.Valid) (hA : P.Admissible)
    (hloop : StageAnalysis.LoopEquations P N1 k S) (hb : StageAnalysis.Timeline W P ε N1 k S)
    (hc : StageAnalysis.CovectorAmplitudeBounds W P ε N1 k S)
    (hi : StageAnalysis.CovectorTransport P N1 k S) : StageAnalysis.FeedbackForms P N1 k S := by
  have hz2pos : 0 < W.zeta2Lo := hW.zeta2Lo_pos
  have hclause : ∀ j : ℕ, 1 ≤ j → ∀ t ∈ S.Iwin j,
      S.zeta j t = ‖S.zeta j t‖ • Mat2.unitAt (S.phi j t) ∧ (S.zeta j t) 1 ≠ 0 ∧
        Real.cos (S.phi j t) ≠ 0 := by
    intro j hj t ht
    obtain ⟨hpol, -, -, -, -, -, -, hz2, hcos, -⟩ := (hc j hj).2 t ht
    exact ⟨hpol, (hz2pos.trans_le hz2).ne', (hz2pos.trans_le hcos).ne'⟩
  refine ⟨fun j hj t ht ↦ ?_, fun m hm t ht ↦ ?_⟩
  · obtain ⟨hpol, hz2, hcos⟩ := hclause j hj t ht
    have hne : S.zeta j t ≠ 0 := fun h0 ↦ hz2 (by rw [h0]; rfl)
    exact ⟨feedback_sin_form S P N1 k hpol hne, feedback_sigma_form S P N1 k hpol hne hcos,
      psidot_eq_feedback_iff S P N1 k ht (hi j hj t ht) hz2⟩
  · obtain ⟨-, -, hbm, -⟩ := hb
    obtain ⟨hIA, hA1, _, -, hBT, hGam, hLam, -⟩ := hbm m hm
    have hsub : S.Swin m ⊆ S.Iwin m := fun s hs ↦
      ⟨(hIA.le.trans hA1.le).trans hs.1, lt_of_le_of_lt hs.2 hBT⟩
    obtain ⟨-, -, hctl⟩ := hloop
    have heta2z : ∀ y : ℝ, y ≤ 0 → P.eta2 y = 0 := fun y hy ↦
      image_eq_zero_of_notMem_tsupport (fun hmem ↦ absurd (hA.eta2_support hmem).1 (not_lt.2 hy))
    exact zeta_fst_eq_Zsteer S P N1 k m hsub (fun s hs ↦ hi m hm s (hsub hs)) (hctl m hm).2.2.1
      (fun s hs ↦ (hclause m hm s (hsub hs)).2.1) (hA.eta_smooth.differentiable (by simp))
      (hA.eta2_smooth.differentiable (by simp)) (hA.eta_zero 0 le_rfl) heta2z hLam.le hGam.ne' t ht

end IdentitiesFeedback
end StageAux
end Skeleton
end AffineCore
