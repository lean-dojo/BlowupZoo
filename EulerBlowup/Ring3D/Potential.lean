/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import PDE.Analysis.Integration.CompactByParts
import PDE.FDeriv.PartialDeriv.Support

public import EulerBlowup.Ring3D.Potential.BiotSavart
import CAS.ExactTactic

/-!
# The meridional velocity law

The meridional law `Kaxi r₀ z₀ f` applies the Biot–Savart law of space to the azimuthal lift of a
vorticity `f` on the half-plane and reads the result in the plane `φ = 0`. Everything rests on the
hypothesis `PotentialTheoryR3`, the Poisson equation, the decay of Newtonian potentials and the
Weyl–Liouville lemma, discharged by `Lit3.potential_theory_R3`. The kernel, the potentials, the
Biot–Savart velocity and its bounds are in `EulerBlowup.Ring3D.Potential.BiotSavart`.

## Main results

* `bs_of_curl`: a smooth, square integrable, divergence-free field whose curl has compact support
  is the Biot–Savart velocity of its curl.
* `kaxi_trace`: for an admissible source the Biot–Savart velocity of the vorticity ring is, off the
  axis, the poloidal lift of `Kaxi`, and `Kaxi` is the velocity of the Stokes stream function.
* `kaxi_linear`, `kaxi_smooth`, `kaxi_cbound`, `kaxi_sup`: `Kaxi` is linear on admissible sources
  and smooth on the half-plane, and for sources supported in a disc of radius `R₀ < r₀` its `C^j`
  norms and its supremum on the half-plane are at most constants times those of the source.
* `kaxi_rep`: for an admissible stream function `Ψ`, `Kaxi` applied to `-Lop Ψ / r` is the
  velocity of `Ψ`.
* `kaxiFacts`: `Kaxi` satisfies the interface `KaxiFacts` that the ring tower is written against.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2001, [doi:10.1017/CBO9780511613203](https://doi.org/10.1017/CBO9780511613203).
  Chapter 2, The Vorticity-Stream Formulation of the Euler and the Navier–Stokes Equations.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring3D

open PDE

/-- The coordinates of the meridional point. -/
private theorem s_pot_7_aux_merid (r₀ z₀ : ℝ) (x : R3) :
    (merid r₀ z₀ x) 0 = x 2 - z₀ ∧ (merid r₀ z₀ x) 1 = cylR x - r₀ := by
  constructor <;> simp [merid, e]

/-- Off the axis the meridional point lies in the half-plane at distance `cylR x` from the axis. -/
private theorem s_pot_7_aux_merid_mem (r₀ z₀ : ℝ) (x : R3) (hx : x ∈ offAxis) :
    merid r₀ z₀ x ∈ halfPlane r₀ ∧ rr r₀ (merid r₀ z₀ x) = cylR x := by
  have h := (s_pot_7_aux_merid r₀ z₀ x).2
  have hpos : 0 < cylR x := hx
  refine ⟨?_, ?_⟩
  · change -r₀ < (merid r₀ z₀ x) 1
    rw [h]; linarith
  · unfold rr; rw [h]; ring

/-- Fields that agree near `x` have the same curl at `x`. -/
theorem s_pot_7_aux_curl3_congr {u v : R3 → R3} {x : R3} (h : u =ᶠ[𝓝 x] v) :
    curl3 u x = curl3 v x := by
  have hj : ∀ j : Fin 3, fderiv ℝ (fun y ↦ u y j) x = fderiv ℝ (fun y ↦ v y j) x :=
    fun j ↦ (h.fun_comp (fun w : R3 ↦ w j)).fderiv_eq
  simp only [curl3, pd3, hj]

/-- Planar fields that agree near `x` have the same curl at `x`. -/
private theorem s_pot_7_aux_curl2_congr {u v : R2 → R2} {x : R2} (h : u =ᶠ[𝓝 x] v) :
    curl2 u x = curl2 v x := by
  have hj : ∀ j : Fin 2, fderiv ℝ (fun y ↦ u y j) x = fderiv ℝ (fun y ↦ v y j) x :=
    fun j ↦ (h.fun_comp (fun w : R2 ↦ w j)).fderiv_eq
  simp only [curl2, pd, hj]

/-- The Stokes stream function of an admissible source is smooth. -/
private theorem s_pot_7_aux_stream (hP : PotentialTheoryR3) (r₀ z₀ : ℝ) (hr₀ : 0 < r₀) (f : R2 → ℝ)
    (hf : AdmSrc r₀ f) : ContDiff ℝ ∞ (stokesStream r₀ z₀ f) := by
  obtain ⟨-, -, hξ, hc, -⟩ := lift_contDiff_adm r₀ z₀ hr₀ f hf
  have hA : ContDiff ℝ ∞ (vecPot (liftAzim r₀ z₀ f)) := (biotSavart3_contDiff hP _ hξ hc).1
  have hE : ContDiff ℝ ∞ (embed0 r₀ z₀) := (embed0_facts r₀ z₀).1
  have hp1 : ContDiff ℝ ∞ (fun v : R3 ↦ v 1) :=
    (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
  have hq1 : ContDiff ℝ ∞ (fun v : R2 ↦ v 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : R2 ↦ vecPot (liftAzim r₀ z₀ f) (embed0 r₀ z₀ x) 1) :=
    hp1.comp (hA.comp hE)
  have hrr : ContDiff ℝ ∞ (rr r₀) := by
    change ContDiff ℝ ∞ (fun x : R2 ↦ r₀ + x 1)
    exact contDiff_const.add hq1
  change ContDiff ℝ ∞ (fun x ↦ rr r₀ x * vecPot (liftAzim r₀ z₀ f) (embed0 r₀ z₀ x) 1)
  exact hrr.mul h1

/-- Off the axis the Biot–Savart velocity of an azimuthal lift is
`-(∂_z Ψ / r) e_r + (∂_r Ψ / r) e_z` with `Ψ` the Stokes stream function. -/
private theorem s_pot_7_aux_bs (hP : PotentialTheoryR3) (r₀ z₀ : ℝ) (hr₀ : 0 < r₀) (f : R2 → ℝ)
    (hf : AdmSrc r₀ f) (x : R3) (hx : x ∈ offAxis) :
    biotSavart3 (liftAzim r₀ z₀ f) x =
      (-(pd 0 (stokesStream r₀ z₀ f) (merid r₀ z₀ x) / cylR x)) • eR x
        + (pd 1 (stokesStream r₀ z₀ f) (merid r₀ z₀ x) / cylR x) • eZ := by
  have hopen : IsOpen offAxis := cylR_contDiffOn.1
  have hΨ : ContDiff ℝ ∞ (stokesStream r₀ z₀ f) := s_pot_7_aux_stream hP r₀ z₀ hr₀ f hf
  have hev : vecPot (liftAzim r₀ z₀ f) =ᶠ[𝓝 x]
      (fun y ↦ liftPol r₀ z₀ 0 y + liftSwirl r₀ z₀ (stokesStream r₀ z₀ f) y) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [vecPot_azimuthal hP r₀ z₀ hr₀ f hf y hy, (lift_zero r₀ z₀).1]
    simp
  have h0 : curl2 (0 : R2 → R2) (merid r₀ z₀ x) = 0 := by simp [curl2, pd]
  unfold biotSavart3
  rw [s_pot_7_aux_curl3_congr hev, curl3_lift r₀ z₀ 0 _ x hx (differentiableAt_const _)
    ((hΨ.differentiable (by simp)).differentiableAt), h0, zero_smul, add_zero]

/-- Where `r ≠ 0`, `1 / r` is differentiable with `z` derivative 0 and radial derivative
`-1 / r²`. -/
private theorem s_pot_7_aux_rr_inv (r₀ : ℝ) (x : R2) (hx : rr r₀ x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ (rr r₀ y)⁻¹) x ∧
    pd 0 (fun y ↦ (rr r₀ y)⁻¹) x = 0 ∧ pd 1 (fun y ↦ (rr r₀ y)⁻¹) x = -((rr r₀ x) ^ 2)⁻¹ := by
  have hL : HasFDerivAt (rr r₀) (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) x :=
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt (x := x)).const_add r₀
  have hI : HasFDerivAt (fun y ↦ (rr r₀ y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(rr r₀ x ^ 2)⁻¹)).comp
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) x :=
    (hasFDerivAt_inv hx).comp x hL
  refine ⟨hI.differentiableAt, ?_, ?_⟩ <;>
    simp [pd, hI.fderiv, e, ContinuousLinearMap.toSpanSingleton_apply]

/-- The vorticity of the velocity of a stream function is `-(1/r) Lop Ψ`. -/
private theorem s_pot_7_aux_curl_stream (r₀ : ℝ) (Ψ : R2 → ℝ) (hΨ : ContDiff ℝ ∞ Ψ) (x : R2)
    (hx : 0 < rr r₀ x) :
    curl2 (streamVel r₀ Ψ) x = -(rr r₀ x)⁻¹ * Lop r₀ Ψ x := by
  have hc0 : (fun y ↦ streamVel r₀ Ψ y 0) = fun y ↦ (rr r₀ y)⁻¹ * pd 1 Ψ y := by
    funext y; simp [streamVel, perpGrad, e]
  have hc1 : (fun y ↦ streamVel r₀ Ψ y 1) = fun y ↦ -((rr r₀ y)⁻¹ * pd 0 Ψ y) := by
    funext y; simp [streamVel, perpGrad, e]
  have hpd : ∀ i : Fin 2, Differentiable ℝ (pd i Ψ) := fun i ↦ by
    have h := (contDiff_infty_iff_fderiv.mp hΨ).2
    exact (h.clm_apply contDiff_const).differentiable (by simp)
  obtain ⟨hdinv, hinv0, hinv1⟩ := s_pot_7_aux_rr_inv r₀ x hx.ne'
  unfold curl2
  rw [hc0, hc1, pd_neg, pd_mul hdinv ((hpd 0) x) 0,
    pd_mul hdinv ((hpd 1) x) 1, hinv0, hinv1]
  unfold Lop
  ring

/-- On the half-plane, `Kaxi f = (∂_r Ψ / r, -∂_z Ψ / r)` with `Ψ` the Stokes stream function. -/
private theorem s_pot_7_aux_trace (hP : PotentialTheoryR3) (r₀ z₀ : ℝ) (hr₀ : 0 < r₀) (f : R2 → ℝ)
    (hf : AdmSrc r₀ f) (x : R2) (hx : x ∈ halfPlane r₀) :
    Kaxi r₀ z₀ f x 0 = pd 1 (stokesStream r₀ z₀ f) x / rr r₀ x ∧
    Kaxi r₀ z₀ f x 1 = -(pd 0 (stokesStream r₀ z₀ f) x / rr r₀ x) := by
  obtain ⟨hcyl, hoff, hmer, heR, -⟩ := (embed0_facts r₀ z₀).2.2.1 x hx
  have hbs := s_pot_7_aux_bs hP r₀ z₀ hr₀ f hf (embed0 r₀ z₀ x) hoff
  rw [hmer, hcyl, heR] at hbs
  have hZ : eZ = e3 2 := rfl
  constructor <;> simp [Kaxi, hbs, hZ, e, e3]
/-- For an admissible source `f`: the Biot–Savart velocity of the vorticity ring is the poloidal
lift of `Kaxi f` everywhere off the axis, `Kaxi f` is the velocity of the Stokes stream function
`Ψ`, `Ψ` is smooth on the half-plane, and `-Lop Ψ = r f`. -/
theorem kaxi_trace (hP : PotentialTheoryR3) (r₀ z₀ : ℝ) (hr₀ : 0 < r₀) (f : R2 → ℝ)
    (hf : AdmSrc r₀ f) :
    (∀ x ∈ offAxis, biotSavart3 (liftAzim r₀ z₀ f) x = liftPol r₀ z₀ (Kaxi r₀ z₀ f) x) ∧
    (∀ x ∈ halfPlane r₀, Kaxi r₀ z₀ f x = streamVel r₀ (stokesStream r₀ z₀ f) x) ∧
    ContDiffOn ℝ ∞ (stokesStream r₀ z₀ f) (halfPlane r₀) ∧
    (∀ x ∈ halfPlane r₀, -Lop r₀ (stokesStream r₀ z₀ f) x = rr r₀ x * f x) := by
  have hopen : IsOpen offAxis := cylR_contDiffOn.1
  have hHopen : IsOpen (halfPlane r₀) :=
    isOpen_lt continuous_const ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous)
  have hΨ : ContDiff ℝ ∞ (stokesStream r₀ z₀ f) := s_pot_7_aux_stream hP r₀ z₀ hr₀ f hf
  have h1 : ∀ x ∈ offAxis, biotSavart3 (liftAzim r₀ z₀ f) x = liftPol r₀ z₀ (Kaxi r₀ z₀ f) x := by
    intro x hx
    obtain ⟨hm, hrr⟩ := s_pot_7_aux_merid_mem r₀ z₀ x hx
    obtain ⟨hK0, hK1⟩ := s_pot_7_aux_trace hP r₀ z₀ hr₀ f hf _ hm
    rw [s_pot_7_aux_bs hP r₀ z₀ hr₀ f hf x hx, liftPol, hK0, hK1, hrr]
  have h2 : ∀ x ∈ halfPlane r₀, Kaxi r₀ z₀ f x = streamVel r₀ (stokesStream r₀ z₀ f) x := by
    intro x hx
    obtain ⟨hK0, hK1⟩ := s_pot_7_aux_trace hP r₀ z₀ hr₀ f hf _ hx
    ext i
    fin_cases i
    · simp [hK0, streamVel, perpGrad, e, div_eq_inv_mul]
    · simp [hK1, streamVel, perpGrad, e, div_eq_inv_mul]
  refine ⟨h1, h2, hΨ.contDiffOn, ?_⟩
  intro x hx
  have hrpos : 0 < rr r₀ x := by
    have : -r₀ < x 1 := hx
    unfold rr; linarith
  obtain ⟨-, -, hξ, hc, -, -, -, -, hdiv⟩ := lift_contDiff_adm r₀ z₀ hr₀ f hf
  obtain ⟨_, hoff, hmer, _, hePhi⟩ := (embed0_facts r₀ z₀).2.2.1 x hx
  have hcurl := (biotSavart3_div_curl hP _ hξ hc hdiv).2 (embed0 r₀ z₀ x)
  have hev : biotSavart3 (liftAzim r₀ z₀ f) =ᶠ[𝓝 (embed0 r₀ z₀ x)]
      (fun w ↦ liftPol r₀ z₀ (Kaxi r₀ z₀ f) w + liftSwirl r₀ z₀ 0 w) := by
    filter_upwards [hopen.mem_nhds hoff] with w hw
    rw [h1 w hw, (lift_zero r₀ z₀).2.1]
    simp
  have hKcd : ContDiff ℝ ∞ (Kaxi r₀ z₀ f) := by
    have hBS : ContDiff ℝ ∞ (biotSavart3 (liftAzim r₀ z₀ f)) := (biotSavart3_contDiff hP _ hξ hc).2
    have hE : ContDiff ℝ ∞ (embed0 r₀ z₀) := (embed0_facts r₀ z₀).1
    have hp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun v : R3 ↦ v i) :=
      fun i ↦ (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff
    change ContDiff ℝ ∞ (fun x ↦ (biotSavart3 (liftAzim r₀ z₀ f) (embed0 r₀ z₀ x) 2) • e 0
      + (biotSavart3 (liftAzim r₀ z₀ f) (embed0 r₀ z₀ x) 0) • e 1)
    exact (((hp 2).comp (hBS.comp hE)).smul contDiff_const).add
      (((hp 0).comp (hBS.comp hE)).smul contDiff_const)
  have hKd : DifferentiableAt ℝ (Kaxi r₀ z₀ f) (merid r₀ z₀ (embed0 r₀ z₀ x)) := by
    rw [hmer]; exact (hKcd.differentiable (by simp)).differentiableAt
  have hpd0 : ∀ i : Fin 2, pd i (0 : R2 → ℝ) x = 0 := fun i ↦ by simp [pd]
  rw [s_pot_7_aux_curl3_congr hev, curl3_lift r₀ z₀ (Kaxi r₀ z₀ f) 0 _ hoff hKd
      (differentiableAt_const _), hmer, hePhi, hpd0, hpd0] at hcurl
  have hc1 : curl2 (Kaxi r₀ z₀ f) x = f x := by
    have := congrArg (fun v : R3 ↦ v 1) hcurl
    simpa [liftAzim, hmer, hePhi, e3] using this
  have hev2 : Kaxi r₀ z₀ f =ᶠ[𝓝 x] streamVel r₀ (stokesStream r₀ z₀ f) := by
    filter_upwards [hHopen.mem_nhds hx] with w hw using h2 w hw
  rw [s_pot_7_aux_curl2_congr hev2, s_pot_7_aux_curl_stream r₀ _ hΨ x hrpos] at hc1
  rw [← hc1]
  field_simp

/-- The components of a smooth field are smooth. -/
theorem s_pot_8_auxA1 (u : R3 → R3) (hu : ContDiff ℝ ∞ u) (i : Fin 3) :
    ContDiff ℝ ∞ (fun y ↦ u y i) := contDiff_euclidean.1 hu i

/-- `pd3` of a difference at a point of differentiability. -/
theorem s_pot_8_auxA3 (f g : R3 → ℝ) (x : R3) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd3 i (fun y ↦ f y - g y) x = pd3 i f x - pd3 i g x := PDE.partialDeriv_sub hf hg

/-- A smooth function is `C^2`. -/
private theorem s_pot_8_auxA6 (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ 2 g :=
  hg.of_le (WithTop.coe_le_coe.mpr le_top)

/-- A smooth field is `C^2`. -/
private theorem s_pot_8_auxA6v (u : R3 → R3) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ 2 u :=
  hu.of_le (WithTop.coe_le_coe.mpr le_top)

/-- The divergence of a curl is zero. -/
private theorem s_pot_8_auxA7 (u : R3 → R3) (hu : ContDiff ℝ ∞ u) (x : R3) :
    div3 (curl3 u) x = 0 := by
  have hc : ∀ i, ContDiff ℝ ∞ (fun y ↦ u y i) := s_pot_8_auxA1 u hu
  have hc2 : ∀ i, ContDiff ℝ 2 (fun y ↦ u y i) := fun i ↦ s_pot_8_auxA6 _ (hc i)
  have hd : ∀ i j, DifferentiableAt ℝ (pd3 j (fun y ↦ u y i)) x := fun i j ↦
    ((contDiff_top_partialDeriv (i := j) (hc i)).differentiable (by simp)).differentiableAt
  have h0 : (fun y ↦ curl3 u y 0) = fun y ↦ pd3 1 (fun y ↦ u y 2) y - pd3 2 (fun y ↦ u y 1) y :=
    funext fun y ↦ (s_cyl_0_aux_curl_apply u y).1
  have h1 : (fun y ↦ curl3 u y 1) = fun y ↦ pd3 2 (fun y ↦ u y 0) y - pd3 0 (fun y ↦ u y 2) y :=
    funext fun y ↦ (s_cyl_0_aux_curl_apply u y).2.1
  have h2 : (fun y ↦ curl3 u y 2) = fun y ↦ pd3 0 (fun y ↦ u y 1) y - pd3 1 (fun y ↦ u y 0) y :=
    funext fun y ↦ (s_cyl_0_aux_curl_apply u y).2.2
  simp only [div3, Fin.sum_univ_three, h0, h1, h2]
  rw [s_pot_8_auxA3 (pd3 1 (fun y ↦ u y 2)) (pd3 2 (fun y ↦ u y 1)) x (hd 2 1) (hd 1 2) 0,
    s_pot_8_auxA3 (pd3 2 (fun y ↦ u y 0)) (pd3 0 (fun y ↦ u y 2)) x (hd 0 2) (hd 2 0) 1,
    s_pot_8_auxA3 (pd3 0 (fun y ↦ u y 1)) (pd3 1 (fun y ↦ u y 0)) x (hd 1 0) (hd 0 1) 2]
  have hs := calc3_kit.2.1
  rw [hs _ (hc2 2) 0 1 x, hs _ (hc2 1) 0 2 x, hs _ (hc2 0) 1 2 x]
  ring

/-- Curl and divergence are additive on smooth fields. -/
private theorem s_pot_8_auxA8 (u v : R3 → R3) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : R3) :
    curl3 (fun y ↦ u y - v y) x = curl3 u x - curl3 v x ∧
    div3 (fun y ↦ u y - v y) x = div3 u x - div3 v x := by
  have hdu : ∀ i, DifferentiableAt ℝ (fun y ↦ u y i) x := fun i ↦
    ((s_pot_8_auxA1 u hu i).differentiable (by simp)).differentiableAt
  have hdv : ∀ i, DifferentiableAt ℝ (fun y ↦ v y i) x := fun i ↦
    ((s_pot_8_auxA1 v hv i).differentiable (by simp)).differentiableAt
  have hs : ∀ i, pd3 i (fun y ↦ (u y - v y) i) x = pd3 i (fun y ↦ u y i) x -
      pd3 i (fun y ↦ v y i) x := by
    intro i
    have : (fun y ↦ (u y - v y) i) = fun y ↦ u y i - v y i := funext fun y ↦ by simp
    rw [this, s_pot_8_auxA3 _ _ x (hdu i) (hdv i)]
  have hs' : ∀ i j, pd3 j (fun y ↦ (u y - v y) i) x = pd3 j (fun y ↦ u y i) x -
      pd3 j (fun y ↦ v y i) x := by
    intro i j
    have : (fun y ↦ (u y - v y) i) = fun y ↦ u y i - v y i := funext fun y ↦ by simp
    rw [this, s_pot_8_auxA3 _ _ x (hdu i) (hdv i)]
  refine ⟨?_, ?_⟩
  · simp only [curl3, hs']
    ext k
    fin_cases k <;> simp [e3] <;> ring
  · simp only [div3, hs, Finset.sum_sub_distrib]

/-- The curl of a smooth field is smooth. -/
private theorem s_pot_8_auxA9 (u : R3 → R3) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (curl3 u) := by
  have hc := s_pot_8_auxA1 u hu
  have hp : ∀ i j, ContDiff ℝ ∞ (pd3 j (fun y ↦ u y i)) :=
    fun i j ↦ contDiff_top_partialDeriv (i := j) (hc i)
  change ContDiff ℝ ∞ (fun x ↦ curl3 u x)
  simp only [curl3]
  exact ((((hp 2 1).sub (hp 1 2)).smul contDiff_const).add
    (((hp 0 2).sub (hp 2 0)).smul contDiff_const)).add (((hp 1 0).sub (hp 0 1)).smul contDiff_const)

/-- Integration by parts against a smooth compactly supported function. -/
private theorem s_pot_8_auxA10 (f g : R3 → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hcg : HasCompactSupport g) (i : Fin 3) :
    ∫ x, f x * pd3 i g x = - ∫ x, pd3 i f x * g x := by
  have h := PDE.Analysis.integral_mul_partialDeriv_eq_neg i (hg.of_le (by simp))
      (hf.of_le (by simp)) hcg
  change ∫ x, g x * pd3 i f x = -∫ x, pd3 i g x * f x at h
  simp only [mul_comm (g _)] at h
  simp only [mul_comm (f _)]
  linarith

/-- A smooth harmonic function is weakly harmonic. -/
private theorem s_pot_8_auxA11 (f : R3 → ℝ) (hf : ContDiff ℝ ∞ f) (hlap : ∀ x, Δ f x = 0)
    (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    ∫ x, f x * Δ φ x = 0 := by
  have hlapφ : ∀ x, Δ φ x = ∑ j : Fin 3, pd3 j (pd3 j φ) x := calc3_kit.1 φ (s_pot_8_auxA6 φ hφ)
  have hlapf : ∀ x, ∑ j : Fin 3, pd3 j (pd3 j f) x = 0 := fun x ↦
    (calc3_kit.1 f (s_pot_8_auxA6 f hf) x).symm.trans (hlap x)
  have hpφ : ∀ j, ContDiff ℝ ∞ (pd3 j φ) := (fun i ↦ contDiff_top_partialDeriv (i := i) hφ)
  have hpf : ∀ j, ContDiff ℝ ∞ (pd3 j f) := (fun i ↦ contDiff_top_partialDeriv (i := i) hf)
  have hcpφ : ∀ j, HasCompactSupport (pd3 j φ) := HasCompactSupport.partialDeriv hcφ
  have hj : ∀ j, ∫ x, f x * pd3 j (pd3 j φ) x = ∫ x, pd3 j (pd3 j f) x * φ x := by
    intro j
    rw [s_pot_8_auxA10 f (pd3 j φ) hf (hpφ j) (hcpφ j) j,
      s_pot_8_auxA10 (pd3 j f) φ (hpf j) hφ hcφ j, neg_neg]
  have hint1 : ∀ j, Integrable (fun x ↦ f x * pd3 j (pd3 j φ) x) := fun j ↦
    (hf.continuous.mul
      (contDiff_top_partialDeriv (i := j) (hpφ j)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.partialDeriv (hcpφ j) j).mul_left
  have hint2 : ∀ j, Integrable (fun x ↦ pd3 j (pd3 j f) x * φ x) := fun j ↦
    ((contDiff_top_partialDeriv (i := j) (hpf j)).continuous.mul
      hφ.continuous).integrable_of_hasCompactSupport
      hcφ.mul_left
  calc ∫ x, f x * Δ φ x = ∫ x, ∑ j : Fin 3, f x * pd3 j (pd3 j φ) x := by
        simp_rw [hlapφ, Finset.mul_sum]
    _ = ∑ j : Fin 3, ∫ x, f x * pd3 j (pd3 j φ) x := integral_finsetSum _ (fun j _ ↦ hint1 j)
    _ = ∑ j : Fin 3, ∫ x, pd3 j (pd3 j f) x * φ x := Finset.sum_congr rfl (fun j _ ↦ hj j)
    _ = ∫ x, ∑ j : Fin 3, pd3 j (pd3 j f) x * φ x := (integral_finsetSum _ (fun j _ ↦ hint2 j)).symm
    _ = 0 := by simp_rw [← Finset.sum_mul, hlapf]; simp

/-- A smooth, square integrable, divergence-free field whose curl has compact support is the
Biot–Savart velocity of its curl. The difference is harmonic and square integrable, hence zero. -/
theorem bs_of_curl (hP : PotentialTheoryR3) (w : R3 → R3) (hw : ContDiff ℝ ∞ w)
    (hL2 : MemLp w 2 volume)
    (hdiv : ∀ x, div3 w x = 0) (hc : HasCompactSupport (curl3 w)) :
    ∀ x, w x = biotSavart3 (curl3 w) x := by
  have hξ : ContDiff ℝ ∞ (curl3 w) := s_pot_8_auxA9 w hw
  have hξdiv : ∀ x, div3 (curl3 w) x = 0 := s_pot_8_auxA7 w hw
  obtain ⟨-, hB⟩ := biotSavart3_contDiff hP (curl3 w) hξ hc
  obtain ⟨hBdiv, hBcurl⟩ := biotSavart3_div_curl hP (curl3 w) hξ hc hξdiv
  have hBL2 : MemLp (biotSavart3 (curl3 w)) 2 volume := biotSavart3_memLp hP (curl3 w) hξ hc
  set d : R3 → R3 := fun y ↦ w y - biotSavart3 (curl3 w) y
  have hd : ContDiff ℝ ∞ d := hw.sub hB
  have hdL2 : MemLp d 2 volume := hL2.sub hBL2
  have hdcurl : ∀ x, curl3 d x = 0 := by
    intro x
    rw [(s_pot_8_auxA8 w _ hw hB x).1, hBcurl, sub_self]
  have hddiv : ∀ x, div3 d x = 0 := by
    intro x
    rw [(s_pot_8_auxA8 w _ hw hB x).2, hdiv, hBdiv, sub_self]
  have hlap : ∀ (i : Fin 3) (x : R3), Δ (fun y ↦ d y i) x = 0 := by
    intro i x
    have h := calc3_kit.2.2.1 d (s_pot_8_auxA6v d hd) x i
    have h1 : curl3 (curl3 d) x = 0 := by
      have : curl3 d = fun _ ↦ 0 := funext hdcurl
      rw [this]
      simp [curl3, pd3]
    have h2 : pd3 i (div3 d) x = 0 := by
      have : div3 d = fun _ ↦ 0 := funext hddiv
      rw [this]
      simp [pd3]
    rw [h1, h2] at h
    simpa using h.symm
  have hcomp0 : ∀ i : Fin 3, (fun y ↦ d y i) = fun _ ↦ 0 := by
    intro i
    have hdi : ContDiff ℝ ∞ (fun y ↦ d y i) := s_pot_8_auxA1 d hd i
    have hmem : MemLp (fun y ↦ d y i) 2 volume := hdL2.eval_piLp i
    have hae := hP.weylLiouville_L2 _ hmem
      (fun φ hφ hcφ ↦ s_pot_8_auxA11 _ hdi (hlap i) φ hφ hcφ)
    exact (hdi.continuous.ae_eq_iff_eq volume continuous_const).1 hae
  intro x
  have h0 : d x = 0 := by
    ext i
    simpa using congrFun (hcomp0 i) x
  have : w x - biotSavart3 (curl3 w) x = 0 := h0
  exact sub_eq_zero.1 this

/-- The Newtonian potential is linear on continuous compactly supported functions. -/
private theorem s_pot_0_auxL1 (F G : R3 → ℝ) (hF : Continuous F) (hFc : HasCompactSupport F)
    (hG : Continuous G) (hGc : HasCompactSupport G) (a b : ℝ) :
    newton3 (a • F + b • G) = a • newton3 F + b • newton3 G := by
  funext x
  have hIF := (G3_locallyIntegrable.2.2.2.2 F hF hFc x).1
  have hIG := (G3_locallyIntegrable.2.2.2.2 G hG hGc x).1
  simp only [newton3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h : (fun y ↦ G3 (x - y) * (a * F y + b * G y)) =
      fun y ↦ a * (G3 (x - y) * F y) + b * (G3 (x - y) * G y) := by grind
  rw [h, integral_add (hIF.const_mul a) (hIG.const_mul b), integral_const_mul, integral_const_mul]

/-- The components of a smooth compactly supported field are smooth and compactly supported. -/
private theorem s_pot_0_auxL2 (ξ : R3 → R3) (hξ : ContDiff ℝ ∞ ξ)
    (hc : HasCompactSupport ξ) (i : Fin 3) :
    ContDiff ℝ ∞ (fun y ↦ ξ y i) ∧ HasCompactSupport (fun y ↦ ξ y i) :=
  ⟨contDiff_euclidean.1 hξ i, hc.comp_left (g := fun v : R3 ↦ v i) rfl⟩

/-- The vector potential of a smooth compactly supported vorticity is differentiable. -/
private theorem s_pot_0_auxL3 (hP : PotentialTheoryR3) (ξ : R3 → R3) (hξ : ContDiff ℝ ∞ ξ)
    (hc : HasCompactSupport ξ) : Differentiable ℝ (vecPot ξ) := by
  unfold vecPot
  refine Differentiable.fun_sum fun i _ ↦ ?_
  have h := (hP.newtonian _ (s_pot_0_auxL2 ξ hξ hc i).1 (s_pot_0_auxL2 ξ hξ hc i).2).1
  exact (h.differentiable (by simp)).neg.smul_const (e3 i)

/-- The vector potential is linear on smooth compactly supported vorticities. -/
private theorem s_pot_0_auxL4 (ξ η : R3 → R3) (hξ : ContDiff ℝ ∞ ξ) (hξc : HasCompactSupport ξ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (a b : ℝ) :
    vecPot (a • ξ + b • η) = a • vecPot ξ + b • vecPot η := by
  funext x
  simp only [vecPot, Pi.add_apply, Pi.smul_apply]
  have hcomp : ∀ i : Fin 3, (fun y ↦ (a • ξ y + b • η y) i) = a • (fun y ↦ ξ y i) +
      b • (fun y ↦ η y i) := by
    intro i; funext y; simp
  simp only [hcomp, fun i ↦
      s_pot_0_auxL1 _ _ (s_pot_0_auxL2 ξ hξ hξc i).1.continuous (s_pot_0_auxL2 ξ hξ hξc i).2
    (s_pot_0_auxL2 η hη hηc i).1.continuous (s_pot_0_auxL2 η hη hηc i).2 a b,
      Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, neg_add, Finset.smul_sum, add_smul, Finset.sum_add_distrib, smul_smul,
      neg_mul_eq_mul_neg]

/-- Partial derivatives of components are linear on differentiable fields. -/
private theorem s_pot_0_auxL5 (U V : R3 → R3) (hU : Differentiable ℝ U)
    (hV : Differentiable ℝ V) (a b : ℝ)
    (i j : Fin 3) (x : R3) :
    pd3 i (fun y ↦ (a • U + b • V) y j) x = a * pd3 i (fun y ↦ U y j) x +
      b * pd3 i (fun y ↦ V y j) x := by
  have hUj : Differentiable ℝ (fun y ↦ U y j) := differentiable_euclidean.1 hU j
  have hVj : Differentiable ℝ (fun y ↦ V y j) := differentiable_euclidean.1 hV j
  have hfun : (fun y ↦ (a • U + b • V) y j) = fun y ↦ a * U y j + b * V y j := by rfl
  have hd : HasFDerivAt (fun y ↦ a * U y j + b * V y j)
      (a • fderiv ℝ (fun y ↦ U y j) x + b • fderiv ℝ (fun y ↦ V y j) x) x :=
    ((hUj x).hasFDerivAt.const_mul a).add ((hVj x).hasFDerivAt.const_mul b)
  rw [pd3, pd3, pd3, hfun, hd.fderiv]
  simp

/-- The curl is linear on differentiable fields. -/
private theorem s_pot_0_auxL6 (U V : R3 → R3) (hU : Differentiable ℝ U)
    (hV : Differentiable ℝ V) (a b : ℝ)
    (x : R3) : curl3 (a • U + b • V) x = a • curl3 U x + b • curl3 V x := by
  simp only [curl3, s_pot_0_auxL5 U V hU hV a b]
  simp only [smul_add, smul_smul, add_smul, sub_smul, smul_sub]
  abel

/-- `Kaxi` is linear on admissible sources. -/
theorem kaxi_linear (hP : PotentialTheoryR3) (r₀ z₀ : ℝ) (hr₀ : 0 < r₀) (f g : R2 → ℝ) (a b : ℝ)
    (hf : AdmSrc r₀ f) (hg : AdmSrc r₀ g) :
    Kaxi r₀ z₀ (a • f + b • g) = a • Kaxi r₀ z₀ f + b • Kaxi r₀ z₀ g := by
  obtain ⟨-, -, hA, hAc, -⟩ := lift_contDiff_adm r₀ z₀ hr₀ f hf
  obtain ⟨-, -, hB, hBc, -⟩ := lift_contDiff_adm r₀ z₀ hr₀ g hg
  have hlift : liftAzim r₀ z₀ (a • f + b • g) = a • liftAzim r₀ z₀ f + b • liftAzim r₀ z₀ g := by
    funext y
    simp only [liftAzim, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, smul_smul]
  have hBS : ∀ y, biotSavart3 (liftAzim r₀ z₀ (a • f + b • g)) y =
      a • biotSavart3 (liftAzim r₀ z₀ f) y + b • biotSavart3 (liftAzim r₀ z₀ g) y := by
    intro y
    rw [biotSavart3, biotSavart3, biotSavart3, hlift, s_pot_0_auxL4 _ _ hA hAc hB hBc a b,
      s_pot_0_auxL6 _ _ (s_pot_0_auxL3 hP _ hA hAc) (s_pot_0_auxL3 hP _ hB hBc) a b]
  funext x
  simp only [Kaxi, hBS, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    add_smul, smul_add, smul_smul]
  abel

/-- For an admissible source the azimuthal lift is smooth, compactly supported and divergence-free,
and `Kaxi f` is smooth on the half-plane. -/
theorem kaxi_smooth (hP : PotentialTheoryR3) (r₀ z₀ : ℝ) (hr₀ : 0 < r₀) (f : R2 → ℝ)
    (hf : AdmSrc r₀ f) :
    ContDiff ℝ ∞ (liftAzim r₀ z₀ f) ∧ HasCompactSupport (liftAzim r₀ z₀ f) ∧
    (∀ x, div3 (liftAzim r₀ z₀ f) x = 0) ∧ ContDiffOn ℝ ∞ (Kaxi r₀ z₀ f) (halfPlane r₀) := by
  obtain ⟨-, -, hA, hAc, -, -, -, -, hdiv⟩ := lift_contDiff_adm r₀ z₀ hr₀ f hf
  refine ⟨hA, hAc, hdiv, ?_⟩
  have hBS : ContDiff ℝ ∞ (biotSavart3 (liftAzim r₀ z₀ f)) :=
    (biotSavart3_contDiff hP (liftAzim r₀ z₀ f) hA hAc).2
  have hE : ContDiff ℝ ∞ (embed0 r₀ z₀) := (embed0_facts r₀ z₀).1
  have hcomp : ContDiff ℝ ∞ (fun x ↦ biotSavart3 (liftAzim r₀ z₀ f) (embed0 r₀ z₀ x)) := hBS.comp hE
  have h2 : ContDiff ℝ ∞ (fun x ↦ biotSavart3 (liftAzim r₀ z₀ f) (embed0 r₀ z₀ x) 2) :=
    (contDiff_euclidean.mp hcomp) 2
  have h0 : ContDiff ℝ ∞ (fun x ↦ biotSavart3 (liftAzim r₀ z₀ f) (embed0 r₀ z₀ x) 0) :=
    (contDiff_euclidean.mp hcomp) 0
  have hK : ContDiff ℝ ∞ (Kaxi r₀ z₀ f) := by
    unfold Kaxi
    exact (h2.smul contDiff_const).add (h0.smul contDiff_const)
  exact hK.contDiffOn

/-- For sources supported in the disc of radius `R₀ < r₀`, each `C^j` norm of `Kaxi f` on the
half-plane is bounded by a constant times the `C^j` norm of `f`. -/
theorem kaxi_cbound (hP : PotentialTheoryR3) (r₀ z₀ R₀ : ℝ) (hr₀ : 0 < r₀) (hR : R₀ < r₀) (j : ℕ) :
    ∃ C : ℝ≥0, ∀ f : R2 → ℝ, IsSmoothSupportedIn (closedBall (0 : R2) R₀) f → ∀ i : Fin 2,
      Analysis.cnormOn (halfPlane r₀) j (fun x ↦ Kaxi r₀ z₀ f x i) ≤ C * cnorm j f := by
  set R₁ : ℝ := max R₀ (r₀ / 2)
  have hR₁lt : R₁ < r₀ := max_lt hR (by linarith)
  have hsub : closedBall (0 : R2) R₀ ⊆ closedBall (0 : R2) R₁ :=
    Metric.closedBall_subset_closedBall (le_max_left _ _)
  set ρ : ℝ := |z₀| + r₀ + 2 * R₁
  have hρ : 0 < ρ := by positivity
  obtain ⟨C₁, hC₁⟩ := biotSavart3_cnorm hP ρ hρ j
  obtain ⟨C₂, hC₂⟩ := cnorm_lift r₀ z₀ R₁ hR₁lt j
  refine ⟨C₁ * C₂, fun f hf i ↦ ?_⟩
  have hf1 : IsSmoothSupportedIn (closedBall (0 : R2) R₁) f := ⟨hf.1, hf.2.1, hf.2.2.trans hsub⟩
  obtain ⟨-, -, hA, hAc, -, -⟩ := lift_contDiff r₀ z₀ R₁ hR₁lt f hf1
  obtain ⟨-, -, hAsupp, -, -, -, htor⟩ := lift_support r₀ z₀ R₁ hR₁lt f hf1.2.2
  set ξ : R3 → R3 := liftAzim r₀ z₀ f
  have hBS : ContDiff ℝ ∞ (biotSavart3 ξ) := (biotSavart3_contDiff hP ξ hA hAc).2
  set σ : Fin 3 := if i = 0 then 2 else 0 with hσ
  have hKi : (fun x ↦ Kaxi r₀ z₀ f x i) = fun x ↦ biotSavart3 ξ (embed0 r₀ z₀ x) σ := by
    funext x
    fin_cases i <;>
      simp [Kaxi, σ, ξ, e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hg : ContDiff ℝ ∞ (fun y ↦ biotSavart3 ξ y σ) := (contDiff_euclidean.mp hBS) σ
  have h1 : Analysis.cnormOn (halfPlane r₀) j (fun x ↦ Kaxi r₀ z₀ f x i) ≤
      cnorm3 j (fun y ↦ biotSavart3 ξ y σ) := by
    rw [hKi]
    exact (embed0_facts r₀ z₀).2.2.2.2 (fun y ↦ biotSavart3 ξ y σ) (halfPlane r₀) j hg
  have h2 : cnorm3 j (fun y ↦ biotSavart3 ξ y σ) ≤ (C₁ : ℝ≥0∞) * ⨆ k : Fin 3,
      cnorm3 j (fun x ↦ ξ x k) :=
    hC₁ ξ hA (hAsupp.trans htor) σ
  have h3 : (⨆ k : Fin 3, cnorm3 j (fun x ↦ ξ x k)) ≤ (C₂ : ℝ≥0∞) * cnorm j f :=
    iSup_le (fun k ↦ (hC₂ f hf1).2.1 k)
  have h4 : (C₁ : ℝ≥0∞) * (⨆ k : Fin 3, cnorm3 j (fun x ↦ ξ x k)) ≤
      (C₁ : ℝ≥0∞) * ((C₂ : ℝ≥0∞) * cnorm j f) := by
    gcongr
  have h5 : (C₁ : ℝ≥0∞) * ((C₂ : ℝ≥0∞) * cnorm j f) = ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * cnorm j f := by cas
  exact h5 ▸ (h1.trans (h2.trans h4))

/-- A smooth compactly supported function equal to `1 / r` on the disc of radius `R₁`. -/
private theorem s_pot_3_auxw (r₀ R₁ R₂ : ℝ) (h1 : 0 < R₁) (h12 : R₁ < R₂) (h2 : R₂ < r₀) :
    ∃ χ : R2 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∀ y ∈ closedBall (0 : R2) R₁, χ y = (rr r₀ y)⁻¹ := by
  let Φ : ContDiffBump (0 : R2) := ⟨R₁, R₂, h1, h12⟩
  refine ⟨fun y ↦ Φ y * (rr r₀ y)⁻¹, ?_, ?_, ?_⟩
  · have hc1 : ContDiff ℝ ∞ (fun y : R2 ↦ rr r₀ y) := by
      unfold rr
      exact contDiff_const.add ((contDiff_euclidean (𝕜 := ℝ)).mp contDiff_id 1)
    refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hy : 0 < rr r₀ y
    · exact Φ.contDiffAt.mul (hc1.contDiffAt.inv hy.ne')
    · have hy' : y ∉ tsupport (Φ : R2 → ℝ) := by
        rw [Φ.tsupport_eq]
        intro hm
        rw [mem_closedBall_zero_iff] at hm
        have hc := abs_apply_le_norm y 1
        have hab := abs_le.mp (hc.trans hm)
        apply hy
        change 0 < r₀ + y 1
        have : R₂ = Φ.rOut := rfl
        linarith [hab.1]
      have hev : (fun y ↦ Φ y * (rr r₀ y)⁻¹) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy'] with z hz
        simp [hz]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact Φ.hasCompactSupport.mul_right
  · intro y hy
    have : Φ y = 1 := Φ.one_of_mem_closedBall hy
    simp [this]

/-- The same `C^j` bound for `Kaxi (h / r)` in terms of the `C^j` norm of `h`. -/
private theorem kaxi_cbound_div (hP : PotentialTheoryR3) (r₀ z₀ R₀ : ℝ) (hr₀ : 0 < r₀)
    (hR : R₀ < r₀) (j : ℕ) :
    ∃ C : ℝ≥0, ∀ h : R2 → ℝ, IsSmoothSupportedIn (closedBall (0 : R2) R₀) h → ∀ i : Fin 2,
      Analysis.cnormOn (halfPlane r₀) j (fun x ↦ Kaxi r₀ z₀ (fun y ↦ h y / rr r₀ y) x i) ≤
        C * cnorm j h := by
  obtain ⟨C, hC⟩ := kaxi_cbound hP r₀ z₀ R₀ hr₀ hR j
  have ha : max R₀ 0 < r₀ := max_lt hR hr₀
  have ha0 : 0 ≤ max R₀ 0 := le_max_right _ _
  obtain ⟨χ, hχs, hχc, hχv⟩ :=
    s_pot_3_auxw r₀ ((max R₀ 0 + r₀) / 2) (((max R₀ 0 + r₀) / 2 + r₀) / 2)
    (by linarith) (by linarith) (by linarith)
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hχtop : Analysis.cnorm j χ ≠ ⊤ := (Analysis.cnorm_lt_top (hχs.of_le (hle j)) hχc).ne
  have hK0 : 0 ≤ 2 ^ j * Analysis.cn j χ := by have := Analysis.cn_nonneg j χ; positivity
  refine ⟨C * (2 ^ j * Analysis.cn j χ).toNNReal, fun h hh i ↦ ?_⟩
  obtain ⟨hhs, hhc, hht⟩ := hh
  have hfeq : (fun y ↦ h y / rr r₀ y) = fun y ↦ χ y * h y := by
    funext y
    by_cases hy : y ∈ closedBall (0 : R2) ((max R₀ 0 + r₀) / 2)
    · rw [hχv y hy, div_eq_mul_inv, mul_comm]
    · have hy' : y ∉ tsupport h := fun hm ↦
          hy (closedBall_subset_closedBall (by linarith [le_max_left R₀ 0]) (hht hm))
      rw [image_eq_zero_of_notMem_tsupport hy']
      simp
  have hf : IsSmoothSupportedIn (closedBall (0 : R2) R₀) (fun y ↦ χ y * h y) :=
    ⟨hχs.mul hhs, hhc.mul_left, tsupport_mul_subset_right.trans hht⟩
  rw [hfeq]
  refine (hC _ hf i).trans ?_
  have hhtop : Analysis.cnorm j h ≠ ⊤ := (Analysis.cnorm_lt_top (hhs.of_le (hle j)) hhc).ne
  have hptop : Analysis.cnorm j (fun y ↦ χ y * h y) ≠ ⊤ :=
    (Analysis.cnorm_lt_top ((hχs.mul hhs).of_le (hle j)) hhc.mul_left).ne
  have hprod : cnorm j (fun y ↦ χ y * h y) ≤ ENNReal.ofReal (2 ^ j * Analysis.cn j χ) *
      cnorm j h := by
    rw [BoussinesqBlowup.cnorm_eq_cm24, BoussinesqBlowup.cnorm_eq_cm24]
    have hmul := Analysis.cn_mul_le (hχs.of_le (hle j)) (hhs.of_le (hle j)) hχtop hhtop
    calc Analysis.cnorm j (fun y ↦ χ y * h y) =
          ENNReal.ofReal (Analysis.cn j (fun y ↦ χ y * h y)) :=
          (ENNReal.ofReal_toReal hptop).symm
      _ ≤ ENNReal.ofReal (2 ^ j * Analysis.cn j χ * Analysis.cn j h) :=
        ENNReal.ofReal_le_ofReal hmul
      _ = ENNReal.ofReal (2 ^ j * Analysis.cn j χ) * Analysis.cnorm j h := by
          rw [ENNReal.ofReal_mul hK0]
          change _ * ENNReal.ofReal (Analysis.cnorm j h).toReal = _
          rw [ENNReal.ofReal_toReal hhtop]
  calc (C : ℝ≥0∞) * cnorm j (fun y ↦ χ y * h y)
      ≤ C * (ENNReal.ofReal (2 ^ j * Analysis.cn j χ) * cnorm j h) := by gcongr
    _ = ((C * (2 ^ j * Analysis.cn j χ).toNNReal : ℝ≥0) : ℝ≥0∞) * cnorm j h := by
        rw [ENNReal.coe_mul, mul_assoc]; rfl

/-- For sources supported in the disc of radius `R₀ < r₀`, `|f| ≤ M` gives `|Kaxi f| ≤ C M` on the
half-plane. -/
theorem kaxi_sup (hP : PotentialTheoryR3) (r₀ z₀ R₀ : ℝ) (hr₀ : 0 < r₀) (hR : R₀ < r₀) :
    ∃ C : ℝ, ∀ f : R2 → ℝ, IsSmoothSupportedIn (closedBall (0 : R2) R₀) f →
      ∀ M : ℝ, (∀ y, |f y| ≤ M) → ∀ x ∈ halfPlane r₀, ‖Kaxi r₀ z₀ f x‖ ≤ C * M := by
  set R₁ : ℝ := max R₀ (r₀ / 2)
  have hR₁lt : R₁ < r₀ := max_lt hR (by linarith)
  have hsub : closedBall (0 : R2) R₀ ⊆ closedBall (0 : R2) R₁ :=
    Metric.closedBall_subset_closedBall (le_max_left _ _)
  set ρ : ℝ := |z₀| + r₀ + 2 * R₁
  obtain ⟨C, hC0, hC⟩ := biotSavart3_decay hP ρ
  refine ⟨2 * C, fun f hf M hM x _ ↦ ?_⟩
  have hf1 : IsSmoothSupportedIn (closedBall (0 : R2) R₁) f := ⟨hf.1, hf.2.1, hf.2.2.trans hsub⟩
  obtain ⟨-, -, hA, -, -, -⟩ := lift_contDiff r₀ z₀ R₁ hR₁lt f hf1
  obtain ⟨-, -, hAsupp, -, -, -, htor⟩ := lift_support r₀ z₀ R₁ hR₁lt f hf1.2.2
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hbound : ∀ y, ‖liftAzim r₀ z₀ f y‖ ≤ M := by
    intro y
    unfold liftAzim
    rw [norm_smul]
    have h1 : ‖ePhi y‖ ≤ 1 := by
      by_cases hy : y ∈ offAxis
      · exact le_of_eq ((frame_orthonormal y).1 hy).2.1
      · rw [((frame_orthonormal y).2.1 hy).2.2.2, norm_zero]; exact zero_le_one
    calc ‖f (merid r₀ z₀ y)‖ * ‖ePhi y‖ ≤ M * 1 :=
          mul_le_mul (by simpa [Real.norm_eq_abs] using hM _) h1 (norm_nonneg _) hM0
      _ = M := mul_one M
  have hdec := (hC (liftAzim r₀ z₀ f) hA (hAsupp.trans htor) M hbound).1 (embed0 r₀ z₀ x)
  have hle : ‖biotSavart3 (liftAzim r₀ z₀ f) (embed0 r₀ z₀ x)‖ ≤ C * M := by
    refine hdec.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ (1 + ‖embed0 r₀ z₀ x‖) ^ 2 := by nlinarith [norm_nonneg (embed0 r₀ z₀ x)]
    nlinarith [mul_nonneg hC0 hM0]
  set v : R3 := biotSavart3 (liftAzim r₀ z₀ f) (embed0 r₀ z₀ x)
  have h2 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 2
  have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have he : ∀ i : Fin 2, ‖e i‖ = 1 := fun i ↦ by simp [e]
  change ‖v 2 • e 0 + v 0 • e 1‖ ≤ 2 * C * M
  calc ‖v 2 • e 0 + v 0 • e 1‖ ≤ ‖v 2 • e 0‖ + ‖v 0 • e 1‖ := norm_add_le _ _
    _ = |v 2| + |v 0| := by
        rw [norm_smul, norm_smul, he, he, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖v‖ + ‖v‖ := add_le_add h2 h0
    _ ≤ 2 * C * M := by linarith

/-- The velocity of a smooth stream function has vorticity `-(1/r) Lop Ψ` and divergence `-v_r / r`,
and is differentiable where `r ≠ 0`. -/
private theorem s_pot_4_auxR_stream (r₀ : ℝ) {Ψ : R2 → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (m : R2)
    (hm : rr r₀ m ≠ 0) :
    curl2 (streamVel r₀ Ψ) m = -((rr r₀ m)⁻¹ * Lop r₀ Ψ m) ∧
    div2 (streamVel r₀ Ψ) m + streamVel r₀ Ψ m 1 / rr r₀ m = 0 ∧
    DifferentiableAt ℝ (streamVel r₀ Ψ) m := by
  obtain ⟨hgd, hg0, hg1⟩ := s_pot_7_aux_rr_inv r₀ m hm
  have hd : ∀ i : Fin 2, Differentiable ℝ (pd i Ψ) := fun i ↦
    (contDiff_top_partialDeriv (i := i) hΨ).differentiable (by simp)
  have hv0 : (fun y ↦ streamVel r₀ Ψ y 0) = fun y ↦ (rr r₀ y)⁻¹ * pd 1 Ψ y := by
    funext y; simp [streamVel, perpGrad, e]
  have hv1 : (fun y ↦ streamVel r₀ Ψ y 1) = fun y ↦ -((rr r₀ y)⁻¹ * pd 0 Ψ y) := by
    funext y; simp [streamVel, perpGrad, e]
  have hcomm := lerayQ_ker_auxPdComm Ψ hΨ 0 1 m
  refine ⟨?_, ?_, ?_⟩
  · simp only [curl2]
    rw [hv1, hv0, pd_neg, pd_mul hgd (hd 0 m),
      pd_mul hgd (hd 1 m), hg0, hg1]
    simp only [Lop]
    have : ((rr r₀ m) ^ 2)⁻¹ = (rr r₀ m)⁻¹ * (rr r₀ m)⁻¹ := by rw [sq, mul_inv]
    rw [this]; ring
  · simp only [div2]
    rw [hv1, hv0, pd_neg, pd_mul hgd (hd 0 m),
      pd_mul hgd (hd 1 m), hg0, hg1, hcomm]
    simp only [streamVel, perpGrad]
    simp [e, div_eq_mul_inv, sq]
    ring
  · have hp : DifferentiableAt ℝ (perpGrad Ψ) m := by
      have h0 := (hd 0 m)
      have h1 := (hd 1 m)
      change DifferentiableAt ℝ (fun x ↦ -(pd 1 Ψ x) • e 0 + (pd 0 Ψ x) • e 1) m
      exact (h1.neg.smul_const _).add (h0.smul_const _)
    change DifferentiableAt ℝ (fun x ↦ -((rr r₀ x)⁻¹) • perpGrad Ψ x) m
    exact hgd.neg.smul hp

/-- A field that vanishes near `x` has zero curl and divergence at `x`. -/
private theorem s_pot_4_auxR_loc0 (u : R3 → R3) (x : R3) (h : u =ᶠ[𝓝 x] 0) :
    curl3 u x = 0 ∧ div3 u x = 0 := by
  have hk : ∀ k : Fin 3, (fun y ↦ u y k) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    fun k ↦ h.mono fun y hy ↦ by simp [hy]
  have hp : ∀ i k : Fin 3, pd3 i (fun y ↦ u y k) x = 0 := by
    intro i k
    simp only [pd3, (hk k).fderiv_eq, fderiv_const_apply, zero_apply]
  constructor
  · simp [curl3, hp]
  · simp [div3, hp]

/-- The distance to the axis of the meridional point of `y` is `cylR y`. -/
private theorem s_pot_4_auxR_rr_merid (r₀ z₀ : ℝ) (y : R3) : rr r₀ (merid r₀ z₀ y) = cylR y := by
  simp [rr, merid, e]

/-- Representation: for an admissible stream function `Ψ`, `Kaxi` applied to `-Lop Ψ / r` is the
velocity of `Ψ`, by `bs_of_curl` applied to the lift of that velocity. -/
theorem kaxi_rep (hP : PotentialTheoryR3) (r₀ z₀ : ℝ) (hr₀ : 0 < r₀) (Ψ : R2 → ℝ)
    (hΨ : AdmSrc r₀ Ψ) :
    ∀ x ∈ halfPlane r₀,
      Kaxi r₀ z₀ (fun y ↦ -((rr r₀ y)⁻¹ * Lop r₀ Ψ y)) x = streamVel r₀ Ψ x := by
  intro x hx
  set f : R2 → ℝ := fun y ↦ -((rr r₀ y)⁻¹ * Lop r₀ Ψ y) with hf
  set v : R2 → R2 := streamVel r₀ Ψ
  have hΨs : ContDiff ℝ ∞ Ψ := hΨ.1
  have h0adm : ∀ i : Fin 2, AdmSrc r₀ (fun y ↦ (0 : R2 → R2) y i) := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · simpa using contDiff_const (c := (0 : ℝ))
    · exact (HasCompactSupport.zero : HasCompactSupport (0 : R2 → ℝ))
    · intro y hy
      simp [tsupport] at hy
  have hvadm : ∀ i : Fin 2, AdmSrc r₀ (fun y ↦ v y i) :=
    (liftPol_contDiff_adm r₀ z₀ hr₀ 0 h0adm).2.2.2 Ψ hΨ
  obtain ⟨hwC, hwc, ⟨δ, hδ, hwδ⟩, -⟩ := liftPol_contDiff_adm r₀ z₀ hr₀ v hvadm
  set w : R3 → R3 := liftPol r₀ z₀ v with hw
  have hax : ∀ y : R3, ¬ 0 < cylR y → w =ᶠ[𝓝 y] 0 := by
    intro y hy
    have hopen : IsOpen {z : R3 | cylR z < δ} := isOpen_lt s_cyl_3_aux_cylR_cont continuous_const
    have hmem : y ∈ {z : R3 | cylR z < δ} := by grind
    exact Filter.eventually_of_mem (hopen.mem_nhds hmem) fun z hz ↦ by simpa using hwδ z hz
  have hdiv : ∀ y, div3 w y = 0 := by
    intro y
    by_cases hy : 0 < cylR y
    · have hm : rr r₀ (merid r₀ z₀ y) ≠ 0 := by rw [s_pot_4_auxR_rr_merid]; exact hy.ne'
      obtain ⟨-, hdiv2, hvd⟩ := s_pot_4_auxR_stream r₀ hΨs (merid r₀ z₀ y) hm
      have h := (div3_lift r₀ z₀ v 0 y hy hvd (differentiableAt_const _)).1
      have hsw : (fun y ↦ liftPol r₀ z₀ v y + liftSwirl r₀ z₀ 0 y) = w := by
        funext z; simp [hw, (lift_zero r₀ z₀).2.1]
      rw [hsw] at h
      rw [h, ← s_pot_4_auxR_rr_merid r₀ z₀ y]
      exact hdiv2
    · exact (s_pot_4_auxR_loc0 w y (hax y hy)).2
  have hcurl : curl3 w = liftAzim r₀ z₀ f := by
    funext y
    by_cases hy : 0 < cylR y
    · have hm : rr r₀ (merid r₀ z₀ y) ≠ 0 := by rw [s_pot_4_auxR_rr_merid]; exact hy.ne'
      obtain ⟨hcurl2, -, hvd⟩ := s_pot_4_auxR_stream r₀ hΨs (merid r₀ z₀ y) hm
      have h := curl3_lift r₀ z₀ v 0 y hy hvd (differentiableAt_const _)
      have hsw : (fun y ↦ liftPol r₀ z₀ v y + liftSwirl r₀ z₀ 0 y) = w := by
        funext z; simp [hw, (lift_zero r₀ z₀).2.1]
      rw [hsw] at h
      have hpd0 : ∀ i : Fin 2, pd i (0 : R2 → ℝ) (merid r₀ z₀ y) = 0 := by
        intro i; simp [pd]
      rw [h, hpd0, hpd0, hcurl2]
      simp [liftAzim, hf]
    · have hc0 : cylR y = 0 := le_antisymm (not_lt.mp hy) (Real.sqrt_nonneg _)
      rw [(s_pot_4_auxR_loc0 w y (hax y hy)).1]
      simp [liftAzim, hf, s_pot_4_auxR_rr_merid, hc0]
  have hcs : HasCompactSupport (curl3 w) := by
    refine HasCompactSupport.intro hwc fun y hy ↦ ?_
    exact (s_pot_4_auxR_loc0 w y (notMem_tsupport_iff_eventuallyEq.mp hy)).1
  have hL2 : MemLp w 2 volume := hwC.continuous.memLp_of_hasCompactSupport hwc
  have hrep := bs_of_curl hP w hwC hL2 hdiv hcs
  rw [hcurl] at hrep
  obtain ⟨-, -, hmer, heR, -⟩ := (embed0_facts r₀ z₀).2.2.1 x hx
  have hwX : w (embed0 r₀ z₀ x) = (v x 1) • e3 0 + (v x 0) • e3 2 := by
    simp only [hw, liftPol, hmer, heR, eZ]
  change (biotSavart3 (liftAzim r₀ z₀ f) (embed0 r₀ z₀ x) 2) • e 0
      + (biotSavart3 (liftAzim r₀ z₀ f) (embed0 r₀ z₀ x) 0) • e 1 = v x
  rw [← hrep (embed0 r₀ z₀ x), hwX]
  ext i
  fin_cases i <;> simp [e3, e]

/-- Each component of the curl is a difference of two partial derivatives of components. -/
private theorem s_pot_12_aux_curl (j : Fin 3) : ∃ a b a' b' : Fin 3, ∀ (u : R3 → R3) (x : R3),
    curl3 u x j = pd3 a (fun y ↦ u y b) x - pd3 a' (fun y ↦ u y b') x := by
  fin_cases j
  · exact ⟨1, 2, 2, 1, fun u x ↦ by simp [curl3, e3]⟩
  · exact ⟨2, 0, 0, 2, fun u x ↦ by simp [curl3, e3]⟩
  · exact ⟨0, 1, 1, 0, fun u x ↦ by simp [curl3, e3]⟩

/-- The components of `Kaxi` in terms of the Biot–Savart velocity. -/
private theorem s_pot_12_aux_Kaxi (r₀ z₀ : ℝ) (f : R2 → ℝ) (x : R2) (i : Fin 2) :
    Kaxi r₀ z₀ f x i = biotSavart3 (liftAzim r₀ z₀ f) (embed0 r₀ z₀ x) 2 * e 0 i
      + biotSavart3 (liftAzim r₀ z₀ f) (embed0 r₀ z₀ x) 0 * e 1 i := by rfl

/-- The components of the azimuthal lift. -/
private theorem s_pot_12_aux_liftAzim_apply (r₀ z₀ : ℝ) (f : R2 → ℝ) (w : R3) (b : Fin 3) :
    liftAzim r₀ z₀ f w b = f (merid r₀ z₀ w) * ePhi w b := by rfl

/-- Translating the variable in a convolution with `gradG3`. -/
private theorem s_pot_12_aux_transl (F : R3 → ℝ) (a : Fin 3) (x : R3) :
    ∫ y, gradG3 (x - y) a * F y = ∫ y, gradG3 y a * F (x - y) := by
  have h := MeasureTheory.integral_sub_left_eq_self (fun y ↦ gradG3 y a * F (x - y)) volume x
  simp only [sub_sub_cancel] at h
  exact h

/-- `embed0` is smooth. -/
private theorem s_pot_12_aux_embed0_contDiff (r₀ z₀ : ℝ) : ContDiff ℝ ∞ (embed0 r₀ z₀) := by
  have h0 : ContDiff ℝ ∞ (fun x : R2 ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : R2 ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  change ContDiff ℝ ∞ (fun x : R2 ↦ (r₀ + x 1) • e3 0 + (z₀ + x 0) • e3 2)
  exact ((contDiff_const.add h1).smul contDiff_const).add
      ((contDiff_const.add h0).smul contDiff_const)

/-- `[0, T)` is a neighbourhood of each of its points within `[0, ∞)`. -/
private theorem s_pot_12_aux_Ico_mem_nhdsWithin (T t : ℝ) (ht : t ∈ Ico 0 T) :
    Ico 0 T ∈ 𝓝[Ici (0 : ℝ)] t := by
  have h : Ici (0 : ℝ) ∩ Iio T ∈ 𝓝[Ici (0 : ℝ)] t :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2))
  simpa [Set.Ici_inter_Iio] using h

/-- The time derivative of a function smooth on the slab is the slab derivative in direction
`(1, 0)`. -/
private theorem s_pot_12_aux_hasDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ)
    (F : ℝ → E → ℝ) (hF : ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ F z.1 z.2) (Ico 0 T ×ˢ univ))
    (t : ℝ) (ht : t ∈ Ico 0 T) (y : E) :
    HasDerivWithinAt (fun τ ↦ F τ y)
      (fderivWithin ℝ (fun z : ℝ × E ↦ F z.1 z.2) (Ico 0 T ×ˢ univ) (t, y) (1, 0)) (Ici 0) t := by
  have hd : HasFDerivWithinAt (fun z : ℝ × E ↦ F z.1 z.2)
      (fderivWithin ℝ (fun z : ℝ × E ↦ F z.1 z.2) (Ico 0 T ×ˢ univ) (t, y))
        (Ico 0 T ×ˢ univ) (t, y) :=
    (hF.differentiableOn (by simp) (t, y) (mk_mem_prod ht (mem_univ y))).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun τ : ℝ ↦ ((τ, y) : ℝ × E))
      (ContinuousLinearMap.inl ℝ ℝ E) (Ico 0 T) t :=
    (hasFDerivAt_prodMk_left t y).hasFDerivWithinAt
  have h3 := (hd.comp t h2 (fun τ hτ ↦ mk_mem_prod hτ (mem_univ y))).hasDerivWithinAt
  have h4 : HasDerivWithinAt (fun τ ↦ F τ y)
      (fderivWithin ℝ (fun z : ℝ × E ↦ F z.1 z.2) (Ico 0 T ×ˢ univ) (t, y) (1, 0)) (Ico 0 T) t := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply] using h3
  exact h4.mono_of_mem_nhdsWithin (s_pot_12_aux_Ico_mem_nhdsWithin T t ht)

/-- The one-sided time derivative equals the slab derivative in direction `(1, 0)`. -/
private theorem s_pot_12_aux_derivWithin_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ℝ)
    (F : ℝ → E → ℝ) (hF : ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ F z.1 z.2) (Ico 0 T ×ˢ univ))
    (t : ℝ) (ht : t ∈ Ico 0 T) (y : E) :
    derivWithin (fun τ ↦ F τ y) (Ici 0) t
      = fderivWithin ℝ (fun z : ℝ × E ↦ F z.1 z.2) (Ico 0 T ×ˢ univ) (t, y) (1, 0) :=
  (s_pot_12_aux_hasDeriv T F hF t ht y).derivWithin (uniqueDiffOn_Ici 0 t ht.1)

/-- The time derivative at a fixed time of a function smooth on the slab is smooth in space. -/
private theorem s_pot_12_aux_deriv_smooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ℝ)
    (F : ℝ → E → ℝ) (hF : ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ F z.1 z.2) (Ico 0 T ×ˢ univ))
    (t : ℝ) (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (fun y ↦ derivWithin (fun τ ↦ F τ y) (Ici 0) t) := by
  have hU : UniqueDiffOn ℝ (Ico 0 T ×ˢ (univ : Set E)) :=
    (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  have hD : ContDiffOn ℝ ∞
      (fun z ↦ fderivWithin ℝ (fun z : ℝ × E ↦ F z.1 z.2) (Ico 0 T ×ˢ univ) z ((1 : ℝ), (0 : E)))
      (Ico 0 T ×ˢ univ) :=
    ((contDiffOn_infty_iff_fderivWithin hU).1 hF).2.clm_apply contDiffOn_const
  have h := hD.comp_contDiff (contDiff_prodMk_right t) (fun y ↦ mk_mem_prod ht (mem_univ y))
  have he : (fun y ↦ derivWithin (fun τ ↦ F τ y) (Ici 0) t)
      = (fun z ↦ fderivWithin ℝ (fun z : ℝ × E ↦ F z.1 z.2) (Ico 0 T ×ˢ univ) z ((1 : ℝ), (0 : E)))
        ∘ (fun y : E ↦ (t, y)) := by
    funext y
    simp only [Function.comp_apply]
    exact s_pot_12_aux_derivWithin_eq T F hF t ht y
  rw [he]
  exact h

/-- A vorticity family smooth on `[0, T) × R2` and supported in a fixed disc gives smooth sources
supported in that disc, together with its time derivative. -/
private theorem s_pot_12_aux_src (T R₀ : ℝ) (Om : ℝ → R2 → ℝ)
    (hOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Ico 0 T ×ˢ univ))
    (hsupp : ∀ t ∈ Ico 0 T, tsupport (Om t) ⊆ closedBall (0 : R2) R₀) (t : ℝ) (ht : t ∈ Ico 0 T) :
    IsSmoothSupportedIn (closedBall (0 : R2) R₀) (Om t) ∧
    IsSmoothSupportedIn (closedBall (0 : R2) R₀) (fun y ↦ pdt Om t y) := by
  have hcpt : ∀ g : R2 → ℝ, tsupport g ⊆ closedBall (0 : R2) R₀ → HasCompactSupport g :=
    fun g hg ↦ (isCompact_closedBall (0 : R2) R₀).of_isClosed_subset (isClosed_tsupport g) hg
  refine ⟨⟨BoussinesqBlowup.contDiff_time_slice (g := Om) hOm ht, hcpt _ (hsupp t ht),
    hsupp t ht⟩, ?_⟩
  have hts : tsupport (fun y ↦ pdt Om t y) ⊆ closedBall (0 : R2) R₀ := by
    refine closure_minimal ?_ isClosed_closedBall
    intro y hy
    by_contra hyR
    have hzero : ∀ s ∈ Ico 0 T, Om s y = 0 := fun s hs ↦
      Function.notMem_support.mp (fun h ↦ hyR (hsupp s hs (subset_tsupport _ h)))
    have hev : (fun τ ↦ Om τ y) =ᶠ[𝓝[Ici 0] t] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (s_pot_12_aux_Ico_mem_nhdsWithin T t ht) (fun s hs ↦ hzero s hs)
    have hp : pdt Om t y = 0 := by
      unfold pdt
      rw [hev.derivWithin_eq (hzero t ht), derivWithin_fun_const]
      rfl
    exact hy hp
  exact ⟨s_pot_12_aux_deriv_smooth T Om hOm t ht, hcpt _ hts, hts⟩

/-- Each component of the azimuthal lift of such a source is smooth with compact support in the
solid torus. -/
private theorem s_pot_12_aux_lift (r₀ z₀ R₀ : ℝ) (hR : R₀ < r₀) (G : R2 → ℝ)
    (hG : IsSmoothSupportedIn (closedBall (0 : R2) R₀) G) (b : Fin 3) :
    ContDiff ℝ ∞ (fun w ↦ liftAzim r₀ z₀ G w b) ∧ HasCompactSupport (fun w ↦ liftAzim r₀ z₀ G w b) ∧
    tsupport (fun w ↦ liftAzim r₀ z₀ G w b) ⊆ solidTorus r₀ z₀ R₀ := by
  have hL := lift_contDiff r₀ z₀ R₀ hR G hG
  have hS := lift_support r₀ z₀ R₀ hR G hG.2.2
  have hsub : Function.support (fun w ↦ liftAzim r₀ z₀ G w b) ⊆
      Function.support (liftAzim r₀ z₀ G) := by
    intro w hw h0
    exact hw (by simp [h0])
  exact ⟨contDiff_euclidean.1 hL.2.2.1 b, hL.2.2.2.1.mono hsub, (closure_mono hsub).trans hS.2.2.1⟩

/-- A partial derivative of the vector potential of an azimuthal lift is a convolution with
`gradG3`. -/
private theorem s_pot_12_aux_pd3_vecPot (hP : PotentialTheoryR3) (r₀ z₀ R₀ : ℝ) (hR : R₀ < r₀)
    (G : R2 → ℝ) (hG : IsSmoothSupportedIn (closedBall (0 : R2) R₀) G) (a b : Fin 3) (x : R3) :
    pd3 a (fun y ↦ vecPot (liftAzim r₀ z₀ G) y b) x =
      -(∫ y, gradG3 y a * liftAzim r₀ z₀ G (x - y) b) := by
  rw [s_pot_2_aux_vecPot]
  have hF := s_pot_12_aux_lift r₀ z₀ R₀ hR G hG b
  have h4 := (hP.newtonian _ hF.1 hF.2.1).2.2.2 a x
  unfold pd3 at h4 ⊢
  rw [fderiv_fun_neg, neg_apply, h4, s_pot_12_aux_transl]

/-- The components of the lifted family are smooth in `(t, x)`, supported in the solid torus, and
their time derivative is the lift of the time derivative. -/
private theorem s_pot_12_aux_zeta (r₀ z₀ T R₀ : ℝ) (hR : R₀ < r₀) (Om : ℝ → R2 → ℝ)
    (hOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Ico 0 T ×ˢ univ))
    (hsupp : ∀ t ∈ Ico 0 T, tsupport (Om t) ⊆ closedBall (0 : R2) R₀) (b : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ liftAzim r₀ z₀ (Om z.1) z.2 b) (Ico 0 T ×ˢ univ) ∧
    (∀ t ∈ Ico 0 T, tsupport (fun w ↦ liftAzim r₀ z₀ (Om t) w b) ⊆ solidTorus r₀ z₀ R₀) ∧
    (∀ t ∈ Ico 0 T, ∀ w, pdt3 (fun τ w' ↦ liftAzim r₀ z₀ (Om τ) w' b) t w
        = liftAzim r₀ z₀ (fun y ↦ pdt Om t y) w b) := by
  refine ⟨?_, fun t ht ↦ (s_pot_12_aux_lift r₀ z₀ R₀ hR (Om t)
    (s_pot_12_aux_src T R₀ Om hOm hsupp t ht).1 b).2.2, ?_⟩
  · have h := (lift_contDiffOn_param r₀ z₀ R₀ T hR Om hOm hsupp).2.1
    have := ((EuclideanSpace.proj b).contDiff (n := ∞) (𝕜 := ℝ)).comp_contDiffOn h
    simpa [Function.comp_def] using this
  · intro t ht w
    unfold pdt3
    simp only [s_pot_12_aux_liftAzim_apply]
    rw [((s_pot_12_aux_hasDeriv T Om hOm t ht (merid r₀ z₀ w)).mul_const (ePhi w b)).derivWithin
      (uniqueDiffOn_Ici 0 t ht.1)]
    unfold pdt
    rw [s_pot_12_aux_derivWithin_eq T Om hOm t ht]

/-- Each component of `gradG3` is locally integrable. -/
private theorem s_pot_12_aux_gradG3_li (a : Fin 3) :
    LocallyIntegrable (fun y ↦ gradG3 y a) volume := by
  have h := G3_locallyIntegrable.2.1
  refine h.mono ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
  · exact (EuclideanSpace.proj a).continuous.comp_aestronglyMeasurable h.aestronglyMeasurable
  · simpa using PiLp.norm_apply_le (gradG3 y) a

/-- First partials of the vector potential of a lifted family are smooth in `(t, x)`, with time
derivative the same partial for the lifted time derivative. -/
private theorem s_pot_12_aux_core (hP : PotentialTheoryR3) (r₀ z₀ T R₀ : ℝ) (hR : R₀ < r₀)
    (Om : ℝ → R2 → ℝ) (hOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Ico 0 T ×ˢ univ))
    (hsupp : ∀ t ∈ Ico 0 T, tsupport (Om t) ⊆ closedBall (0 : R2) R₀) (a b : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ pd3 a (fun y ↦ vecPot (liftAzim r₀ z₀ (Om z.1)) y b) z.2)
      (Ico 0 T ×ˢ univ) ∧
    ∀ t ∈ Ico 0 T, ∀ x, HasDerivWithinAt (fun τ ↦
      pd3 a (fun y ↦ vecPot (liftAzim r₀ z₀ (Om τ)) y b) x)
      (pd3 a (fun y ↦ vecPot (liftAzim r₀ z₀ (fun w ↦ pdt Om t w)) y b) x) (Ici 0) t := by
  obtain ⟨hζ, hζs, hζt⟩ := s_pot_12_aux_zeta r₀ z₀ T R₀ hR Om hOm hsupp b
  have hS := (lift_support r₀ z₀ R₀ hR (fun _ ↦ (0 : ℝ)) (by simp)).2.2.2.2.2.1
  obtain ⟨hI, hIt⟩ := paramKernel3_contDiffOn (fun y ↦ gradG3 y a) (s_pot_12_aux_gradG3_li a) T
    (solidTorus r₀ z₀ R₀) hS (fun τ w ↦ liftAzim r₀ z₀ (Om τ) w b) hζ hζs
  have hpt : ∀ t ∈ Ico 0 T, ∀ x, pd3 a (fun y ↦ vecPot (liftAzim r₀ z₀ (Om t)) y b) x
      = -(∫ y, gradG3 y a * liftAzim r₀ z₀ (Om t) (x - y) b) := fun t ht x ↦
    s_pot_12_aux_pd3_vecPot hP r₀ z₀ R₀ hR (Om t) (s_pot_12_aux_src T R₀ Om hOm hsupp t ht).1 a b x
  refine ⟨hI.neg.congr (fun z hz ↦ hpt z.1 hz.1 z.2), fun t ht x ↦ ?_⟩
  have hD : HasDerivWithinAt (fun τ ↦ ∫ y, gradG3 y a * liftAzim r₀ z₀ (Om τ) (x - y) b)
      (pdt3 (fun τ x' ↦ ∫ y, gradG3 y a * liftAzim r₀ z₀ (Om τ) (x' - y) b) t x) (Ici 0) t :=
    (s_pot_12_aux_hasDeriv T (fun τ x' ↦ ∫ y, gradG3 y a * liftAzim r₀ z₀ (Om τ) (x' - y) b)
      hI t ht x).differentiableWithinAt.hasDerivWithinAt
  rw [hIt t ht x] at hD
  have hrhs : pd3 a (fun y ↦ vecPot (liftAzim r₀ z₀ (fun w ↦ pdt Om t w)) y b) x
      = -(∫ y, gradG3 y a * pdt3 (fun τ w' ↦ liftAzim r₀ z₀ (Om τ) w' b) t (x - y)) := by
    rw [s_pot_12_aux_pd3_vecPot hP r₀ z₀ R₀ hR _ (s_pot_12_aux_src T R₀ Om hOm hsupp t ht).2 a b x]
    simp only [hζt t ht]
  rw [hrhs]
  refine hD.neg.congr_of_eventuallyEq ?_ (hpt t ht x)
  exact Filter.eventually_of_mem (s_pot_12_aux_Ico_mem_nhdsWithin T t ht) (fun s hs ↦ hpt s hs x)

/-- For a vorticity family smooth on `[0, T) × R2` and supported in a fixed disc of radius
`R₀ < r₀`, the Biot–Savart velocity of its lift and `Kaxi` are smooth in `(t, x)` and commute with
the time derivative. -/
theorem kaxi_param (hP : PotentialTheoryR3) (r₀ z₀ T R₀ : ℝ) (hR : R₀ < r₀) (Om : ℝ → R2 → ℝ)
    (hOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Ico 0 T ×ˢ univ))
    (hsupp : ∀ t ∈ Ico 0 T, tsupport (Om t) ⊆ closedBall (0 : R2) R₀) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ biotSavart3 (liftAzim r₀ z₀ (Om z.1)) z.2) (Ico 0 T ×ˢ univ) ∧
    (∀ t ∈ Ico 0 T, ∀ x, ∀ j : Fin 3, pdt3 (fun τ y ↦ biotSavart3 (liftAzim r₀ z₀ (Om τ)) y j) t x
        = biotSavart3 (liftAzim r₀ z₀ (fun y ↦ pdt Om t y)) x j) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Kaxi r₀ z₀ (Om z.1) z.2) (Ico 0 T ×ˢ halfPlane r₀) ∧
    (∀ t ∈ Ico 0 T, ∀ x ∈ halfPlane r₀, ∀ i : Fin 2,
        pdt (fun τ y ↦ Kaxi r₀ z₀ (Om τ) y i) t x = Kaxi r₀ z₀ (fun y ↦ pdt Om t y) x i) := by
  have hBS : ∀ j : Fin 3,
      ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ biotSavart3 (liftAzim r₀ z₀ (Om z.1)) z.2 j)
        (Ico 0 T ×ˢ univ) ∧
      ∀ t ∈ Ico 0 T, ∀ x, HasDerivWithinAt (fun τ ↦ biotSavart3 (liftAzim r₀ z₀ (Om τ)) x j)
        (biotSavart3 (liftAzim r₀ z₀ (fun w ↦ pdt Om t w)) x j) (Ici 0) t := by
    intro j
    obtain ⟨a, b, a', b', hj⟩ := s_pot_12_aux_curl j
    obtain ⟨h1, h1t⟩ := s_pot_12_aux_core hP r₀ z₀ T R₀ hR Om hOm hsupp a b
    obtain ⟨h2, h2t⟩ := s_pot_12_aux_core hP r₀ z₀ T R₀ hR Om hOm hsupp a' b'
    unfold biotSavart3
    simp only [hj]
    exact ⟨h1.sub h2, fun t ht x ↦ (h1t t ht x).sub (h2t t ht x)⟩
  have hA : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ biotSavart3 (liftAzim r₀ z₀ (Om z.1)) z.2)
      (Ico 0 T ×ˢ univ) :=
    contDiffOn_euclidean.2 (fun j ↦ (hBS j).1)
  refine ⟨hA, ?_, ?_, ?_⟩
  · intro t ht x j
    unfold pdt3
    exact ((hBS j).2 t ht x).derivWithin (uniqueDiffOn_Ici 0 t ht.1)
  · have hemb : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, embed0 r₀ z₀ z.2) : ℝ × R3)) :=
      contDiff_fst.prodMk ((s_pot_12_aux_embed0_contDiff r₀ z₀).comp contDiff_snd)
    have hc := hA.comp (hemb.contDiffOn (s := Ico 0 T ×ˢ halfPlane r₀))
      (by intro z hz; exact mk_mem_prod hz.1 (mem_univ _))
    have hcj : ∀ j : Fin 3, ContDiffOn ℝ ∞
        (fun z : ℝ × R2 ↦ biotSavart3 (liftAzim r₀ z₀ (Om z.1)) (embed0 r₀ z₀ z.2) j)
          (Ico 0 T ×ˢ halfPlane r₀) :=
      fun j ↦ by fun_prop
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      (biotSavart3 (liftAzim r₀ z₀ (Om z.1)) (embed0 r₀ z₀ z.2) 2) • e 0
        + (biotSavart3 (liftAzim r₀ z₀ (Om z.1)) (embed0 r₀ z₀ z.2) 0) •
          e 1) (Ico 0 T ×ˢ halfPlane r₀)
    exact ((hcj 2).smul contDiffOn_const).add ((hcj 0).smul contDiffOn_const)
  · intro t ht x _ i
    unfold pdt
    simp only [s_pot_12_aux_Kaxi]
    exact ((((hBS 2).2 t ht (embed0 r₀ z₀ x)).mul_const (e 0 i)).add
      (((hBS 0).2 t ht (embed0 r₀ z₀ x)).mul_const (e 1 i))).derivWithin (uniqueDiffOn_Ici 0 t ht.1)

/-- `Kaxi r₀ z₀` satisfies the velocity law interface `KaxiFacts`. -/
theorem kaxiFacts (hP : PotentialTheoryR3) (r₀ z₀ : ℝ) (hr₀ : 0 < r₀) :
    KaxiFacts r₀ (Kaxi r₀ z₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g a b hf hg
    exact kaxi_linear hP r₀ z₀ hr₀ f g a b hf hg
  · intro f hf
    exact (kaxi_smooth hP r₀ z₀ hr₀ f hf).2.2.2
  · intro f hf
    exact ⟨stokesStream r₀ z₀ f, (kaxi_trace hP r₀ z₀ hr₀ f hf).2.2.1,
        (kaxi_trace hP r₀ z₀ hr₀ f hf).2.1,
      (kaxi_trace hP r₀ z₀ hr₀ f hf).2.2.2⟩
  · intro R₀ hR j
    exact kaxi_cbound hP r₀ z₀ R₀ hr₀ hR j
  · intro R₀ hR j
    exact kaxi_cbound_div hP r₀ z₀ R₀ hr₀ hR j
  · intro Ψ hΨ
    exact kaxi_rep hP r₀ z₀ hr₀ Ψ hΨ
  · intro R₀ hR
    exact kaxi_sup hP r₀ z₀ R₀ hr₀ hR
  · intro T R₀ hR Om hOm hsupp
    exact ⟨(kaxi_param hP r₀ z₀ T R₀ hR Om hOm hsupp).2.2.1,
      (kaxi_param hP r₀ z₀ T R₀ hR Om hOm hsupp).2.2.2⟩

end Ring3D
end EulerBlowup
