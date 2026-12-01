/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Data.PhysicalCoefficients
import Euler.Analysis.Smooth.TimeField.Calculus.Chain

/-!
# The Riccati equation for the parent strain

The inverse frame of a parent is the cofactor of its frame, so its time derivative `-F⁻¹ F' F⁻¹`
follows from the frame identity, with the one-sided derivatives at the endpoints of the lifetime
included. Differentiating `M = F' F⁻¹` then gives the matrix Riccati equation `M' = -M² - H` for the
strain `M` and the Jacobi curvature `H`, from `Fₜ = MF` and `Fₜₜ = -HF` in (3.6) of the paper. The
derivative is bounded by `‖M‖² + ‖H‖`. At the center `x = 0` this bounds the strain derivative on
`[τ,T]` by `K²` once `CM² + CH ≤ K²`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames

open Set ContinuousLinearMap Euler.PacketCofactor Euler.VolterraConvolution
open scoped ContDiff BoundedContinuousFunction

namespace Parent

variable (G : Parent)

/-- The time derivative `-F⁻¹ F' F⁻¹` of the inverse frame. -/
@[expose] def inverseDerivative : SmoothTimeField (Icc (0 : ℝ) G.T) ℝ^3 EndSpace :=
  (SmoothTimeField.bilinear (compL ℝ ℝ^3 ℝ^3 ℝ^3) G.inverse
    (SmoothTimeField.bilinear (compL ℝ ℝ^3 ℝ^3 ℝ^3) G.first G.inverse)).map
      (-ContinuousLinearMap.id ℝ EndSpace)

/-- The inverse derivative is `-F⁻¹ F' F⁻¹` pointwise. -/
@[simp] theorem inverseDerivative_apply (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    G.inverseDerivative.field t x =
      -((G.inverse.field t x).comp ((G.first.field t x).comp (G.inverse.field t x))) := by rfl

/-- The inverse frame has `inverseDerivative` as its time derivative. -/
theorem inverse_time :
    SmoothTimeField.TimeDerivative G.T G.T_pos.le G.inverse G.inverseDerivative := by
  let J := (SmoothTimeField.bilinear cofactorBilinear G.first G.frame).add
    (SmoothTimeField.bilinear cofactorBilinear G.frame G.first)
  have hJ : SmoothTimeField.TimeDerivative G.T G.T_pos.le G.inverse J :=
    G.frame_time.bilinear cofactorBilinear G.frame_time
  apply hJ.congr_fields (fun _ _ ↦ rfl)
  intro t x
  have hd := (hJ t x).clm_comp (G.frame_time t x)
  have he : (fun s ↦ (G.inverse.realField G.T G.T_pos.le s x).comp
      (G.frame.realField G.T G.T_pos.le s x)) = fun _ ↦ ContinuousLinearMap.id ℝ ℝ^3 := by
    funext s
    apply ContinuousLinearMap.ext
    intro v
    exact G.inverse_left (projIcc 0 G.T G.T_pos.le s) x v
  rw [he] at hd
  simp only [SmoothTimeField.realField_apply] at hd
  have hz : (J.field t x).comp (G.frame.field t x)+
      (G.inverse.field t x).comp (G.first.field t x)=0 :=
    (hd.derivWithin (uniqueDiffOn_Icc G.T_pos t t.property)).symm.trans
      ((hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) G.T)
        (ContinuousLinearMap.id ℝ ℝ^3)).derivWithin
          (uniqueDiffOn_Icc G.T_pos t t.property))
  rw [G.inverseDerivative_apply]
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun A : EndSpace ↦ A (G.inverse.field t x v)) hz
  simp only [add_apply,comp_apply,G.inverse_right,zero_apply] at hv
  simpa only [neg_apply,comp_apply] using eq_neg_of_add_eq_zero_left hv

/-- The Riccati right-hand side `-M² - H`. -/
def strainDerivative : SmoothTimeField (Icc (0 : ℝ) G.T) ℝ^3 EndSpace :=
  ((SmoothTimeField.bilinear (compL ℝ ℝ^3 ℝ^3 ℝ^3) G.strain G.strain).add G.curvature).map
    (-ContinuousLinearMap.id ℝ EndSpace)

/-- The strain derivative is `-M² - H` pointwise. -/
@[simp] private theorem strainDerivative_apply (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    G.strainDerivative.field t x =
      -(G.strain.field t x).comp (G.strain.field t x)-G.curvature.field t x := by
  change -((G.strain.field t x).comp (G.strain.field t x)+G.curvature.field t x)=_
  abel

/-- The strain has `strainDerivative` as its time derivative. -/
private theorem strain_time :
    SmoothTimeField.TimeDerivative G.T G.T_pos.le G.strain G.strainDerivative := by
  have h := G.first_time.bilinear (compL ℝ ℝ^3 ℝ^3 ℝ^3) G.inverse_time
  apply h.congr_fields (fun _ _ ↦ rfl)
  intro t x
  change (G.second.field t x).comp (G.inverse.field t x)+
    (G.first.field t x).comp (G.inverseDerivative.field t x)=G.strainDerivative.field t x
  rw [G.strainDerivative_apply,G.inverseDerivative_apply,G.strain_apply,G.curvature_apply]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply,comp_apply,neg_apply,sub_apply,map_neg]
  abel

/-- The Riccati equation in the clamped-time form used by the source ray and velocity dynamics. -/
theorem strain_within (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    HasDerivWithinAt (fun s ↦ extendPath G.T G.T_pos.le G.strain.field s x)
      (-(G.strain.field t x).comp (G.strain.field t x)-G.curvature.field t x)
      (Icc (0 : ℝ) G.T) t := by
  simpa only [SmoothTimeField.realField,G.strainDerivative_apply] using G.strain_time t x

/-- The strain derivative is at most `‖M‖² + ‖H‖`. -/
private theorem strainDerivative_norm_le (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    ‖G.strainDerivative.field t x‖ ≤ ‖G.strain.field t x‖^2+‖G.curvature.field t x‖ := by
  rw [G.strainDerivative_apply]
  calc
    _ ≤ ‖-(G.strain.field t x).comp (G.strain.field t x)‖+‖G.curvature.field t x‖ :=
      norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_neg,pow_two]
      exact add_le_add (opNorm_comp_le _ _) le_rfl

/-- Bounds `CM` on the strain and `CH` on the curvature bound the strain derivative by
`CM² + CH`. -/
private theorem strainDerivative_norm_bound (CM CH : ℝ) (hCM : 0 ≤ CM)
    (t : Icc (0 : ℝ) G.T) (x : ℝ^3)
    (hM : ‖G.strain.field t x‖ ≤ CM) (hH : ‖G.curvature.field t x‖ ≤ CH) :
    ‖G.strainDerivative.field t x‖ ≤ CM^2+CH := by
  apply (G.strainDerivative_norm_le t x).trans
  simpa only [pow_two] using add_le_add (mul_le_mul hM hM (norm_nonneg _) hCM) hH

/-- The strain at the center, extended to all times. -/
@[expose] def centerStrain (t : ℝ) : EndSpace :=
  extendPath G.T G.T_pos.le G.strain.field t 0

/-- The curvature at the center, extended to all times. -/
@[expose] def centerCurvature (t : ℝ) : EndSpace :=
  extendPath G.T G.T_pos.le G.curvature.field t 0

/-- The strain derivative at the center, extended to all times. -/
def centerStrainDerivative (t : ℝ) : EndSpace :=
  extendPath G.T G.T_pos.le G.strainDerivative.field t 0

/-- The center strain has the center strain derivative as its derivative on `[τ,T]`. -/
theorem centerStrain_derivative (τ : ℝ) (hτ : 0 ≤ τ)
    (t : ℝ) (ht : t ∈ Icc τ G.T) :
    HasDerivWithinAt G.centerStrain (G.centerStrainDerivative t) (Icc τ G.T) t := by
  have ht0 : t ∈ Icc (0 : ℝ) G.T := ⟨hτ.trans ht.1,ht.2⟩
  have hd := G.strain_time ⟨t,ht0⟩ 0
  have hd' := hd.mono (show Icc τ G.T ⊆ Icc (0 : ℝ) G.T from fun _ hs ↦ ⟨hτ.trans hs.1,hs.2⟩)
  unfold centerStrain centerStrainDerivative
  simpa only [SmoothTimeField.realField,extendPath,
    projIcc_of_mem G.T_pos.le ht0] using hd'

/-- Center bounds `CM` and `CH` with `CM² + CH ≤ K²` bound the center strain derivative by `K²`
on `[τ,T]`. -/
theorem centerStrainDerivative_bound (τ CM CH K : ℝ) (hτ : 0 ≤ τ) (hCM : 0 ≤ CM)
    (hM : ∀ t ∈ Icc τ G.T, ‖G.centerStrain t‖ ≤ CM)
    (hH : ∀ t ∈ Icc τ G.T, ‖G.centerCurvature t‖ ≤ CH)
    (hK : CM ^ 2 + CH ≤ K ^ 2) (t : ℝ) (ht : t ∈ Icc τ G.T) :
    ‖G.centerStrainDerivative t‖ ≤ K^2 := by
  have ht0 : t ∈ Icc (0 : ℝ) G.T := ⟨hτ.trans ht.1,ht.2⟩
  have hm := hM t ht
  have hh := hH t ht
  simp only [centerStrain,centerCurvature,extendPath,projIcc_of_mem G.T_pos.le ht0] at hm hh
  have hb := (G.strainDerivative_norm_bound CM CH hCM ⟨t,ht0⟩ 0 hm hh).trans hK
  simpa only [centerStrainDerivative,extendPath,projIcc_of_mem G.T_pos.le ht0] using hb

end Parent
end Euler.ParentPacketFrames
