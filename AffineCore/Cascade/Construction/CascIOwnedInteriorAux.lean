/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Mul

public import AffineCore.Cascade.Statement.Main

/-!
# The owned forces inside the core

Inside the core after planting, the background is affine, and Proposition 2.7 expresses the owned
residuals of a lifted layer in natural coordinates as the lifts of `Etheta` and `Eomega`
(`casc_i_own_i_E12`, `casc_i_own_i_main`). The vorticity of the background strain, the curl
`casc_i_own_i_curlF` of `Dbelow`, is `2 ψ' + ∑ ramp_j Ω_j` (`casc_i_own_i_curl_Dbelow`), which
matches the Laplacian of the background stream function in `H6`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.CascIOwnedInteriorAux

open Laplacian BoussinesqBlowup AffineCore AffineCore.Cascade AffineCore.TwoScale
open AffineCore.CascadeClasses (dd dirA natural dperp Js brA)

/-- If `M` and `Minv` are inverse near `t`, `M' = D M` and `Minv` is differentiable at `t`, then
`Minv' = -Minv D`. -/
private theorem casc_i_own_i_hasDerivAt_inv {M Minv : ℝ → Mat2} {Dp : Mat2} {t : ℝ} {J : Set ℝ}
    (hJ : J ∈ 𝓝 t) (hinv : ∀ τ ∈ J, IsTwoSidedInv (M τ) (Minv τ))
    (hM : HasDerivAt M (Dp ∘L M t) t) (hMinv : DifferentiableAt ℝ Minv t) :
    HasDerivAt Minv (-(Minv t ∘L Dp)) t := by
  have ht : t ∈ J := mem_of_mem_nhds hJ
  have hd := hMinv.hasDerivAt
  have hprod : HasDerivAt (fun τ ↦ Minv τ ∘L M τ)
      (deriv Minv t ∘L M t + Minv t ∘L (Dp ∘L M t)) t :=
    hd.clm_comp hM
  have hconst : HasDerivAt (fun τ ↦ Minv τ ∘L M τ) 0 t := by
    refine (hasDerivAt_const t (1 : Mat2)).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem hJ (fun τ hτ ↦ (hinv τ hτ).1)
  have hzero : deriv Minv t ∘L M t + Minv t ∘L (Dp ∘L M t) = 0 := hprod.unique hconst
  have hkey : deriv Minv t ∘L M t = -(Minv t ∘L (Dp ∘L M t)) := eq_neg_of_add_eq_zero_left hzero
  have hMMinv : M t ∘L Minv t = 1 := (hinv t ht).2
  have hone : ∀ A : Mat2, A ∘L (1 : Mat2) = A := fun A ↦ by rfl
  have h1 : deriv Minv t = (deriv Minv t ∘L M t) ∘L Minv t := by
    rw [ContinuousLinearMap.comp_assoc, hMMinv, hone]
  have h2 : (-(Minv t ∘L (Dp ∘L M t))) ∘L Minv t = -(Minv t ∘L Dp) := by
    simp only [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc, hMMinv, hone]
  rw [hkey, h2] at h1
  rw [← h1]; exact hd

/-- The curl of a matrix, `A_10 - A_01`, the vorticity of the linear field `x ↦ A x`. -/
@[expose] def casc_i_own_i_curlF : Mat2 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.apply ℝ R2 (e 0))
    - (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.apply ℝ R2 (e 1))

/-- `casc_i_own_i_curlF A = (A e_0)_1 - (A e_1)_0`. -/
private theorem casc_i_own_i_curlF_apply (A : Mat2) :
    casc_i_own_i_curlF A = (A (e 0)) 1 - (A (e 1)) 0 := by rfl

/-- The rotation generator has curl 2. -/
private theorem casc_i_own_i_curlF_rotGen : casc_i_own_i_curlF Mat2.rotGen = 2 := by
  rw [casc_i_own_i_curlF_apply, Mat2.rotGen_apply, Mat2.rotGen_apply, (Mat2.perp_coord _).2,
    (Mat2.perp_coord _).1]
  simp [Mat2.e_apply]
  norm_num

/-- The shear `v⊥ ⊗ v` has curl `|v|²`. -/
private theorem casc_i_own_i_curlF_outer (v : R2) :
    casc_i_own_i_curlF (Mat2.outer (Mat2.perp v) v) = v 0 * v 0 + v 1 * v 1 := by
  rw [casc_i_own_i_curlF_apply, Mat2.outer_apply, Mat2.outer_apply,
      _root_.BoussinesqBlowup.inner_e_right,
    _root_.BoussinesqBlowup.inner_e_right]
  simp only [PiLp.smul_apply, smul_eq_mul, (Mat2.perp_coord v).1, (Mat2.perp_coord v).2]
  ring

/-- The directions `ehat j` are unit vectors. -/
private theorem casc_i_own_i_ehat_unit (S : SkeletonReadout) (j : ℕ) (τ : ℝ) :
    (S.ehat j τ) 0 * (S.ehat j τ) 0 + (S.ehat j τ) 1 * (S.ehat j τ) 1 = 1 := by
  have key : ∀ φ : ℝ,
      (Mat2.unitAt φ) 0 * (Mat2.unitAt φ) 0 + (Mat2.unitAt φ) 1 * (Mat2.unitAt φ) 1 = 1 := by
    intro φ
    obtain ⟨h0, h1⟩ := Mat2.unitAt_coord φ
    rw [h0, h1]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  unfold SkeletonReadout.ehat
  split_ifs <;> exact key _

/-- The curl of the strain below is `2 ψ' + ∑_(1 ≤ j < m) ramp_j Ω_j`. -/
theorem casc_i_own_i_curl_Dbelow (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (τ : ℝ) :
    casc_i_own_i_curlF (S.Dbelow P N1 k m τ)
      = 2 * S.psidot τ + ∑ j ∈ Finset.Ico 1 m, S.ramp P N1 k j τ * S.Omega j τ := by
  simp only [SkeletonReadout.Dbelow, map_add, map_smul, map_sum, casc_i_own_i_curlF_rotGen,
    casc_i_own_i_curlF_outer, casc_i_own_i_ehat_unit, smul_eq_mul, mul_one]
  ring

/-- The frame facts and the affine background facts at a point of the core that Proposition 2.7
needs. -/
private theorem casc_i_own_i_ownedData {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {m : ℕ} {K : ℝ} {Θb Ψb : ℝ → R2 → ℝ} {V Ψ : ℝ × ℝ × R2 → ℝ}
    (htin : 0 < S.tIn m)
    (hinv : ∀ τ ∈ S.Iwin m, IsTwoSidedInv (S.M m τ) (S.Minv m τ))
    (hdet : ∀ τ ∈ S.Iwin m, Mat2.det (S.M m τ) = 1)
    (htr : ∀ τ ∈ S.Iwin m, Mat2.tr (S.Dbelow P N1 k m τ) = 0)
    (hMlaw : ∀ τ ∈ S.Iwin m,
      HasDerivWithinAt (S.M m) ((S.Dbelow P N1 k m τ) ∘L S.M m τ) (S.Iwin m) τ)
    (hMinvS : ContDiffOn ℝ ∞ (S.Minv m) (S.Iwin m))
    (hG : ContDiffOn ℝ ∞ (S.Gbelow P N1 k m) (Ioo 0 S.Tstar))
    (hD : ContDiffOn ℝ ∞ (S.Dbelow P N1 k m) (Ioo 0 S.Tstar))
    (haff : CascadeHypH6Affine P N1 k S m K Θb Ψb)
    (hV : ContDiffOn ℝ 3 V {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar})
    (hΨ : ContDiffOn ℝ 3 Ψ {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar})
    {t : ℝ} (ht : t ∈ Ioo (S.tIn m) S.Tstar) {x : R2} (hx : ‖x‖ < K * ell P N1 m) :
    Planar.OwnedData (Ioo (S.tIn m) S.Tstar) (S.Dbelow P N1 k m) (S.M m) (S.Minv m)
      (S.Gbelow P N1 k m) (N P N1 m) (S.p m) Θb Ψb V Ψ
      {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar} (Metric.ball 0 (K * ell P N1 m)) t x := by
  have hJI : Ioo (S.tIn m) S.Tstar ⊆ S.Iwin m := Ioo_subset_Ico_self
  have htI : t ∈ S.Iwin m := hJI ht
  have hnhds : S.Iwin m ∈ 𝓝 t := Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) hJI
  have ht0 : t ∈ Ioo 0 S.Tstar := ⟨htin.trans ht.1, ht.2⟩
  have hball : Metric.ball (0 : R2) (K * ell P N1 m) ⊆ Metric.closedBall 0 (K * ell P N1 m) :=
    Metric.ball_subset_closedBall
  have hxO : x ∈ Metric.ball (0 : R2) (K * ell P N1 m) := by simpa using hx
  have hM : HasDerivAt (S.M m) ((S.Dbelow P N1 k m t) ∘L S.M m t) t :=
    (hMlaw t htI).hasDerivAt hnhds
  have hMinvd : DifferentiableAt ℝ (S.Minv m) t :=
    ((hMinvS.differentiableOn (by simp)) t htI).differentiableAt hnhds
  have hMinv := casc_i_own_i_hasDerivAt_inv hnhds hinv hM hMinvd
  have hGd : DifferentiableAt ℝ (S.Gbelow P N1 k m) t :=
    ((hG.differentiableOn (by simp)) t ht0).differentiableAt (Ioo_mem_nhds ht0.1 ht0.2)
  have hΔ : DifferentiableAt ℝ (fun τ ↦ Δ (Ψb τ) x) t := by
    have hcurl : DifferentiableAt ℝ (fun τ ↦ casc_i_own_i_curlF (S.Dbelow P N1 k m τ)) t :=
      (casc_i_own_i_curlF.differentiableAt).comp t
        (((hD.differentiableOn (by simp)) t ht0).differentiableAt (Ioo_mem_nhds ht0.1 ht0.2))
    refine (Filter.EventuallyEq.differentiableAt_iff ?_).2 hcurl
    refine Filter.eventually_of_mem hnhds (fun τ hτ ↦ ?_)
    obtain ⟨O, -, -, -, -, hid⟩ := haff τ hτ
    change Δ (Ψb τ) x = casc_i_own_i_curlF (S.Dbelow P N1 k m τ)
    rw [(hid x (hball hxO)).2.2, casc_i_own_i_curl_Dbelow]
  refine ⟨isOpen_Ioo, fun τ hτ ↦ htin.trans hτ.1, ht, fun τ hτ ↦ hinv τ (hJI hτ),
    fun τ hτ ↦ hdet τ (hJI hτ), htr t htI, hM, hMinv, hGd, Metric.isOpen_ball, hxO,
    fun τ hτ y hy ↦ ?_, fun τ hτ y hy y' hy' ↦ ?_, fun τ hτ ↦ ?_, hΔ, ?_, ⟨ht0.1, ht0.2⟩, hV, hΨ⟩
  · obtain ⟨O, -, -, -, -, hid⟩ := haff τ (hJI hτ)
    exact ⟨(hid y (hball hy)).1, (hid y (hball hy)).2.1⟩
  · obtain ⟨O, -, -, -, -, hid⟩ := haff τ (hJI hτ)
    rw [(hid y (hball hy)).2.2, (hid y' (hball hy')).2.2]
  · obtain ⟨O, -, hsub, hC3, hdiff, -⟩ := haff τ (hJI hτ)
    exact ⟨hC3.mono (hball.trans hsub), hdiff.mono (hball.trans hsub)⟩
  · exact (isOpen_Ioo.preimage continuous_fst : IsOpen {z : ℝ × ℝ × R2 | z.1 ∈ Ioo 0 S.Tstar})

/-- Given Proposition 2.7, inside the core after planting the owned residuals of the lifted layer
are the lifts of `Etheta` and `Eomega`. -/
theorem casc_i_own_i_E12 (h27θ : Planar.OwnedThetaNaturalStatement)
    (h27ω : Planar.OwnedOmegaNaturalStatement)
    {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {m : ℕ} {K : ℝ} {Θb Ψb : ℝ → R2 → ℝ} {V Ψ : ℝ × ℝ × R2 → ℝ}
    (htin : 0 < S.tIn m)
    (hinv : ∀ τ ∈ S.Iwin m, IsTwoSidedInv (S.M m τ) (S.Minv m τ))
    (hdet : ∀ τ ∈ S.Iwin m, Mat2.det (S.M m τ) = 1)
    (htr : ∀ τ ∈ S.Iwin m, Mat2.tr (S.Dbelow P N1 k m τ) = 0)
    (hMlaw : ∀ τ ∈ S.Iwin m,
      HasDerivWithinAt (S.M m) ((S.Dbelow P N1 k m τ) ∘L S.M m τ) (S.Iwin m) τ)
    (hMinvS : ContDiffOn ℝ ∞ (S.Minv m) (S.Iwin m))
    (hG : ContDiffOn ℝ ∞ (S.Gbelow P N1 k m) (Ioo 0 S.Tstar))
    (hD : ContDiffOn ℝ ∞ (S.Dbelow P N1 k m) (Ioo 0 S.Tstar))
    (haff : CascadeHypH6Affine P N1 k S m K Θb Ψb)
    (hV : ContDiffOn ℝ 3 V {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar})
    (hΨ : ContDiffOn ℝ 3 Ψ {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar})
    {t : ℝ} (ht : t ∈ Ioo (S.tIn m) S.Tstar) {x : R2} (hx : ‖x‖ < K * ell P N1 m) :
    Planar.ownedTheta Θb Ψb
        (fun τ y ↦ natural (N P N1 m) (fun τ' ↦ covec (S.Minv m τ') (S.p m)) (S.Minv m) V (τ, y))
        (fun τ y ↦ natural (N P N1 m) (fun τ' ↦ covec (S.Minv m τ') (S.p m)) (S.Minv m) Ψ (τ, y))
        t x
      = Planar.Etheta (N P N1 m) (S.M m) (S.Minv m) (S.p m) (S.Gbelow P N1 k m) V Ψ
          (t, N P N1 m * inner ℝ (covec (S.Minv m t) (S.p m)) x, S.Minv m t x) ∧
    Planar.ownedOmega Θb Ψb
        (fun τ y ↦ natural (N P N1 m) (fun τ' ↦ covec (S.Minv m τ') (S.p m)) (S.Minv m) V (τ, y))
        (fun τ y ↦ natural (N P N1 m) (fun τ' ↦ covec (S.Minv m τ') (S.p m)) (S.Minv m) Ψ (τ, y))
        t x
      = Planar.Eomega (N P N1 m) (S.Minv m) (S.p m) V Ψ
          (t, N P N1 m * inner ℝ (covec (S.Minv m t) (S.p m)) x, S.Minv m t x) := by
  have hOD := casc_i_own_i_ownedData htin hinv hdet htr hMlaw hMinvS hG hD haff hV hΨ ht hx
  exact ⟨h27θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hOD, (h27ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hOD).1⟩

/-- The frame facts of Section 2 on the window, as four separate statements. -/
private theorem casc_i_own_i_frame_of_asInSec2 {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (h2 : FrameRelations P N1 k S m) :
    (∀ τ ∈ S.Iwin m, IsTwoSidedInv (S.M m τ) (S.Minv m τ)) ∧
    (∀ τ ∈ S.Iwin m, Mat2.det (S.M m τ) = 1) ∧
    (∀ τ ∈ S.Iwin m, Mat2.tr (S.Dbelow P N1 k m τ) = 0) ∧
    (∀ τ ∈ S.Iwin m,
      HasDerivWithinAt (S.M m) ((S.Dbelow P N1 k m τ) ∘L S.M m τ) (S.Iwin m) τ) :=
  ⟨fun τ hτ ↦ (h2 τ hτ).1, fun τ hτ ↦ (h2 τ hτ).2.1, fun τ hτ ↦ (h2 τ hτ).2.2.2.2.2,
    fun τ hτ ↦ (h2 τ hτ).2.2.2.2.1⟩

/-- `H8` gives the smoothness of `Minv` on the window and of `Dbelow`, `Gbelow` on `(0, T*)`. -/
private theorem casc_i_own_i_smooth_of_H8 {W : LemmaSWindows} {Lc : CascadeLetters}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (h8 : CascadeHypH8 W Lc P B ε N1 k S m) :
    ContDiffOn ℝ ∞ (S.Minv m) (S.Iwin m) ∧ ContDiffOn ℝ ∞ (S.Dbelow P N1 k m) (Ioo 0 S.Tstar) ∧
      ContDiffOn ℝ ∞ (S.Gbelow P N1 k m) (Ioo 0 S.Tstar) := by
  obtain ⟨-, -, hMinv, -, -, -, -, -, -, -, -, -, ⟨hD, hG⟩, -⟩ := h8
  exact ⟨hMinv.1, hD, hG⟩

/-- The interior identity of the owned forces under the frame facts, `H8` and the affine background
`H6`, for smooth summed levels. -/
theorem casc_i_own_i_main (h27θ : Planar.OwnedThetaNaturalStatement)
    (h27ω : Planar.OwnedOmegaNaturalStatement)
    {W : LemmaSWindows} {Lc : CascadeLetters} {B : ProfileBounds} {ε : ℝ}
    {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {m : ℕ} {K : ℝ} {Θb Ψb : ℝ → R2 → ℝ} {V Ψ : ℝ × ℝ × R2 → ℝ}
    (htin : 0 < S.tIn m) (h2 : FrameRelations P N1 k S m) (h8 : CascadeHypH8 W Lc P B ε N1 k S m)
    (haff : CascadeHypH6Affine P N1 k S m K Θb Ψb)
    (hV : ContDiffOn ℝ ∞ V {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar})
    (hΨ : ContDiffOn ℝ ∞ Ψ {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar})
    {t : ℝ} (ht : t ∈ Ioo (S.tIn m) S.Tstar) {x : R2} (hx : ‖x‖ < K * ell P N1 m) :
    Planar.ownedTheta Θb Ψb
        (fun τ y ↦ natural (N P N1 m) (fun τ' ↦ covec (S.Minv m τ') (S.p m)) (S.Minv m) V (τ, y))
        (fun τ y ↦ natural (N P N1 m) (fun τ' ↦ covec (S.Minv m τ') (S.p m)) (S.Minv m) Ψ (τ, y))
        t x
      = Planar.Etheta (N P N1 m) (S.M m) (S.Minv m) (S.p m) (S.Gbelow P N1 k m) V Ψ
          (t, N P N1 m * inner ℝ (covec (S.Minv m t) (S.p m)) x, S.Minv m t x) ∧
    Planar.ownedOmega Θb Ψb
        (fun τ y ↦ natural (N P N1 m) (fun τ' ↦ covec (S.Minv m τ') (S.p m)) (S.Minv m) V (τ, y))
        (fun τ y ↦ natural (N P N1 m) (fun τ' ↦ covec (S.Minv m τ') (S.p m)) (S.Minv m) Ψ (τ, y))
        t x
      = Planar.Eomega (N P N1 m) (S.Minv m) (S.p m) V Ψ
          (t, N P N1 m * inner ℝ (covec (S.Minv m t) (S.p m)) x, S.Minv m t x) := by
  obtain ⟨hinv, hdet, htr, hMlaw⟩ := casc_i_own_i_frame_of_asInSec2 h2
  obtain ⟨hMinvS, hD, hG⟩ := casc_i_own_i_smooth_of_H8 h8
  exact casc_i_own_i_E12 h27θ h27ω htin hinv hdet htr hMlaw hMinvS hG hD haff
    (hV.of_le (WithTop.coe_le_coe.mpr le_top)) (hΨ.of_le (WithTop.coe_le_coe.mpr le_top)) ht hx

end AffineCore.Construction.Cascade.CascIOwnedInteriorAux
