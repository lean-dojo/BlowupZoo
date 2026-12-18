/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.MixedBounds
import Mathlib.Analysis.Calculus.TangentCone.Prod

import BoussinesqBlowup.Main
import EulerBlowup.Ring
import BoussinesqBlowup.Hypotheses
import BoussinesqBlowup.CurlInversion.Basic
import EulerBlowup.Geometry.Merid
public import EulerBlowup.SolutionConstruction.DesignOutput
import EulerBlowup.Ring3D.Cyl
public import EulerBlowup.Ring3D.Potential
import EulerBlowup.Ring3D.Force
import EulerBlowup.Ring3D.Lit3.PotentialTheory3
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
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
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.TotallySplit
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
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The designed flow in space

We assemble the flow of the Euler theorem from a ring design `D` for the law `Kaxi r₀ 0`. The
velocity `uR3` is the Biot–Savart velocity of the lifted vorticity plus the lifted swirl, and the
force `fR3` is the poloidal lift of a meridional pair `(F₁, F₂)` (`PolPair`, built by
`polPair_exists`) plus the swirl lift of the swirl residual.

`uR3_facts` and `uR3_data` give smoothness, incompressibility, finite energy, axisymmetry and the
initial ring of rotation. `euler_residual_curl_free` shows that the force minus the acceleration is
curl-free, and `designed_classical3` takes its potential as the pressure to get a classical Euler
solution. `designed_force3`, `designed_bounded3` and `designed_lipschitz3` give the force, bound and
Lipschitz class clauses of the ring statement.

## How it works

The design fields live on the meridional half-plane, and the flow in space is their rotation about
the axis. Whatever the design fails to satisfy in the ring equations becomes the force. The swirl
residual, divided by `r`, is its azimuthal part. The vorticity residual has zero moment
(`resOm_moment`), so it is the planar curl of a compactly supported pair, and that pair is the
meridional part. The force stays smooth up to `T`: the design output makes both residuals smooth
forces on the half-plane, `polPair_exists` does the same for the pair, all are supported in discs
away from the axis, and `smoothForce_lift` lifts such forces to smooth forces in space. The
leftover of the momentum equation is then curl-free, since the two parts of the force match the
swirl and the vorticity equations (`euler_residual_curl_free`), and the Poincaré lemma
`gradient_of_curl_free3_param` gives the pressure as its potential.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring3D

/-- The velocity in space of a ring design: the Biot–Savart velocity of the lifted vorticity `ω e_φ`
plus the lifted swirl `(Γ / r) e_φ`. -/
@[expose] def uR3 {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0)) (t : ℝ) (x : R3) : R3 :=
  uDes r₀ 0 (D.Gam t) (D.om t) x

/-- The force in space: the poloidal lift of `F₂ e_r + F₁ e_z` plus the swirl lift of the swirl
residual `resGam`. -/
@[expose]
def fR3 {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0)) (F₁ F₂ : ℝ × R2 → ℝ) (t : ℝ) (x : R3) : R3 :=
  liftPol r₀ 0 (fun y ↦ (F₁ (t, y)) • e 0 + (F₂ (t, y)) • e 1) x
    + liftSwirl r₀ 0 (fun y ↦ resGam (Kaxi r₀ 0) D.Gam D.om t y) x

/-- A meridional force pair for the design at radius `R`: two smooth forces supported in the disc of
radius `2R` whose planar curl is the vorticity residual, with `R₀ < R` and `2R < r₀`. -/
structure PolPair {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0)) (R : ℝ)
    (F₁ F₂ : ℝ × R2 → ℝ) : Prop where
  /-- The pair radius exceeds the core radius. -/
  R_gt : D.R₀ < R
  /-- Twice the pair radius is below the ring radius. -/
  R_lt : 2 * R < r₀
  /-- The axial component is a smooth force. -/
  force₁ : SmoothForce D.T F₁
  /-- The radial component is a smooth force. -/
  force₂ : SmoothForce D.T F₂
  /-- Both components are supported in the disc of radius `2R` at every time. -/
  supp : ∀ t ∈ Ico 0 D.T, tsupport (fun y ↦ F₁ (t, y)) ⊆ closedBall (0 : R2) (2 * R) ∧
    tsupport (fun y ↦ F₂ (t, y)) ⊆ closedBall (0 : R2) (2 * R)
  /-- The planar curl of `F₁ e₀ + F₂ e₁` is the vorticity residual `resOm`. -/
  curl_eq : ∀ t ∈ Ico 0 D.T, ∀ x,
    curl2 (fun y ↦ (F₁ (t, y)) • e 0 + (F₂ (t, y)) • e 1) x = resOm r₀ (Kaxi r₀ 0) D.Gam D.om t x

/-- Every ring design has a meridional force pair at radius `R = (R₀ + r₀ / 2) / 2`, halfway between
the core radius and half the ring radius. Built by `force_recovery_param` from the moment condition
`resOm_moment`. -/
theorem polPair_exists {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0)) :
    ∃ F₁ F₂, PolPair D ((D.R₀ + r₀ / 2) / 2) F₁ F₂ := by
  have hR₀lt := D.R₀_lt
  have hR₀pos := D.R₀_pos
  have hRgt : D.R₀ < (D.R₀ + r₀ / 2) / 2 := by linarith
  have hRlt : 2 * ((D.R₀ + r₀ / 2) / 2) < r₀ := by linarith
  have hK := kaxiFacts Lit3.potential_theory_R3 r₀ 0 D.r₀_pos
  obtain ⟨F₁, F₂, hF₁, hF₂, hsupp, hcurl⟩ :=
    force_recovery_param ((D.R₀ + r₀ / 2) / 2) D.R₀ D.T hR₀pos hRgt
      (fun z : ℝ × R2 ↦ resOm r₀ (Kaxi r₀ 0) D.Gam D.om z.1 z.2) D.force_om
      (fun t ht ↦ (res_support D t ht).2) (fun t ht ↦ resOm_moment hK D t ht)
  exact ⟨F₁, F₂, ⟨hRgt, hRlt, hF₁, hF₂, hsupp, hcurl⟩⟩

/-- The divergence in `R^3` is additive on fields differentiable at the point. -/
private theorem s_asm_2_aux_div3_add (u v : R3 → R3) (x : R3) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) : div3 (fun y ↦ u y + v y) x = div3 u x + div3 v x := by
  unfold div3 pd3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hu' : DifferentiableAt ℝ (fun y ↦ u y i) x := differentiableAt_euclidean.mp hu i
  have hv' : DifferentiableAt ℝ (fun y ↦ v y i) x := differentiableAt_euclidean.mp hv i
  have hfun : (fun y ↦ (u y + v y) i) = (fun y ↦ u y i) + fun y ↦ v y i := by rfl
  rw [hfun, fderiv_add hu' hv']
  rfl

/-- The divergence vanishes outside the support. -/
private theorem s_asm_2_aux_div3_notMem (u : R3 → R3) (x : R3) (hx : x ∉ tsupport u) :
    div3 u x = 0 := by
  unfold div3 pd3
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : (fun y ↦ u y i) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun y hy ↦ by simp [hy]
  rw [h0.fderiv_eq]
  simp

/-- The sum of two axisymmetric fields is axisymmetric. -/
private theorem s_asm_2_aux_axi_add (u v : R3 → R3) (hu : Axisymmetric u) (hv : Axisymmetric v) :
    Axisymmetric (fun x ↦ u x + v x) := by
  intro φ x
  have hlin := (rotZ_frame 0 0 φ x).2.2.2.2.2 1 1 (u x) (v x)
  simp only [one_smul] at hlin
  change u (rotZ φ x) + v (rotZ φ x) = rotZ φ (u x + v x)
  rw [hu, hv, hlin]

/-- The designed velocity is smooth in `(t, x)` on `[0, T) × R^3`, and at each time smooth,
divergence-free, square integrable and axisymmetric. -/
theorem uR3_facts {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ uR3 D z.1 z.2) (Ico 0 D.T ×ˢ univ) ∧
    ∀ t ∈ Ico 0 D.T, ContDiff ℝ ∞ (uR3 D t) ∧ (∀ x, div3 (uR3 D t) x = 0) ∧
    MemLp (uR3 D t) 2 volume ∧
      Axisymmetric (uR3 D t) := by
  have hP : PotentialTheoryR3 := Lit3.potential_theory_R3
  have hR : D.R₀ < r₀ := by linarith [D.R₀_lt, D.R₀_pos]
  refine ⟨?_, ?_⟩
  · have hjBS := (kaxi_param hP r₀ 0 D.T D.R₀ hR D.om D.smooth_om D.supp_om).1
    have hjSw := (lift_contDiffOn_param r₀ 0 D.R₀ D.T hR D.Gam D.smooth_Gam D.supp_Gam).2.2
    change ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦
      biotSavart3 (liftAzim r₀ 0 (D.om z.1)) z.2 +
        liftSwirl r₀ 0 (D.Gam z.1) z.2) (Ico 0 D.T ×ˢ univ)
    exact hjBS.add hjSw
  · intro t ht
    have hom : IsSmoothSupportedIn (closedBall (0 : R2) D.R₀) (D.om t) :=
      ⟨BoussinesqBlowup.contDiff_time_slice (g := D.om) D.smooth_om ht,
        (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (D.supp_om t ht),
          D.supp_om t ht⟩
    have hGam : IsSmoothSupportedIn (closedBall (0 : R2) D.R₀) (D.Gam t) :=
      ⟨BoussinesqBlowup.contDiff_time_slice (g := D.Gam) D.smooth_Gam ht,
        (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (D.supp_Gam t ht),
          D.supp_Gam t ht⟩
    obtain ⟨-, -, hA, hAc, -, -⟩ := lift_contDiff r₀ 0 D.R₀ hR (D.om t) hom
    obtain ⟨-, -, -, -, hS, hSc⟩ := lift_contDiff r₀ 0 D.R₀ hR (D.Gam t) hGam
    obtain ⟨-, -, -, -, -, -, -, -, hdivA⟩ :=
      lift_contDiff_adm r₀ 0 D.r₀_pos (D.om t) (admSrc_of_supportedIn hR _ hom)
    have hBS := (biotSavart3_contDiff hP _ hA hAc).2
    have hBSdiv := (biotSavart3_div_curl hP _ hA hAc hdivA).1
    have hBSL2 := biotSavart3_memLp hP _ hA hAc
    have hBSax :=
      (biotSavart3_axisymmetric hP _ hA hAc (axisymmetric_lifts r₀ 0 (D.om t) (D.om t) 0).1).2
    have hSwax := (axisymmetric_lifts r₀ 0 (D.Gam t) (D.Gam t) 0).2.1
    have hu : uR3 D t = fun x ↦ biotSavart3 (liftAzim r₀ 0 (D.om t)) x +
        liftSwirl r₀ 0 (D.Gam t) x := rfl
    rw [hu]
    refine ⟨hBS.add hS, ?_, hBSL2.add (hS.continuous.memLp_of_hasCompactSupport hSc),
      s_asm_2_aux_axi_add _ _ hBSax hSwax⟩
    intro x
    rw [s_asm_2_aux_div3_add _ _ x (hBS.differentiable (by simp)).differentiableAt
      (hS.differentiable (by simp)).differentiableAt, hBSdiv x, zero_add]
    by_cases hx : x ∈ offAxis
    · exact (div3_lift r₀ 0 (fun _ ↦ 0) (D.Gam t) x hx (differentiableAt_const _)
        (hGam.1.differentiable (by simp)).differentiableAt).2
    · obtain ⟨-, -, -, hsw, hoff, -, -⟩ := lift_support r₀ 0 D.R₀ hR (D.Gam t) (D.supp_Gam t ht)
      exact s_asm_2_aux_div3_notMem _ x fun h ↦ hx (hoff (hsw h))

/-- The Biot–Savart velocity of the zero vorticity is zero. -/
private theorem s_asm_1_aux_bs_zero : biotSavart3 (fun _ : R3 ↦ (0 : R3)) = 0 := by
  have hV : vecPot (fun _ : R3 ↦ (0 : R3)) = fun _ ↦ 0 := by
    funext x
    simp [vecPot, newton3]
  funext x
  unfold biotSavart3
  rw [hV]
  simp [curl3, pd3]

/-- The initial velocity is the lifted initial swirl, a pure rotation about the axis. It is smooth,
compactly supported, vanishes where `r < r₀ / 2`, and has nonzero angular momentum somewhere. -/
theorem uR3_data {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0)) :
    uR3 D 0 = liftSwirl r₀ 0 (D.Gam 0) ∧ ContDiff ℝ ∞ (uR3 D 0) ∧ HasCompactSupport (uR3 D 0) ∧
    (∀ x, cylR x < r₀ / 2 → uR3 D 0 x = 0) ∧ (∃ x, angMom (uR3 D 0) x ≠ 0) := by
  have h0T : (0 : ℝ) ∈ Ico 0 D.T := ⟨le_refl 0, D.T_pos⟩
  have hom0 : D.om 0 = 0 := funext D.rest
  have hEq : uR3 D 0 = liftSwirl r₀ 0 (D.Gam 0) := by
    funext x
    change biotSavart3 (liftAzim r₀ 0 (D.om 0)) x + liftSwirl r₀ 0 (D.Gam 0) x = _
    rw [hom0, (lift_zero r₀ 0).2.2.1]
    have := congrFun s_asm_1_aux_bs_zero x
    simp only [Pi.zero_def] at this ⊢
    rw [this, zero_add]
  have hR₀lt : D.R₀ < r₀ := by linarith [D.R₀_lt, D.R₀_pos]
  have hGam0 : ContDiff ℝ ∞ (D.Gam 0) :=
    D.smooth_Gam.comp_contDiff (contDiff_prodMk_right (0 : ℝ)) (fun x ↦ ⟨h0T, mem_univ _⟩)
  have hsupp0 : tsupport (D.Gam 0) ⊆ closedBall (0 : R2) D.R₀ := D.supp_Gam 0 h0T
  have hcs : HasCompactSupport (D.Gam 0) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) D.R₀)
      ((subset_tsupport _).trans hsupp0)
  have hL := lift_contDiff r₀ 0 D.R₀ hR₀lt (D.Gam 0) ⟨hGam0, hcs, hsupp0⟩
  have hS := lift_support r₀ 0 D.R₀ hR₀lt (D.Gam 0) hsupp0
  refine ⟨hEq, ?_, ?_, ?_, ?_⟩
  · rw [hEq]; exact hL.2.2.2.2.1
  · rw [hEq]; exact hL.2.2.2.2.2
  · intro x hx
    rw [hEq]
    have hx' : cylR x < r₀ - D.R₀ := by linarith [D.R₀_lt]
    exact ((hS.1 x hx').2.2)
  · obtain ⟨y, hy, hne⟩ := D.swirl
    obtain ⟨_, hoff, hmer, _, _⟩ := (embed0_facts r₀ 0).2.2.1 y hy
    refine ⟨embed0 r₀ 0 y, ?_⟩
    rw [hEq, (angMom_lift r₀ 0 0 (D.Gam 0) (embed0 r₀ 0 y) hoff).2, hmer]
    exact hne

/-- A function smooth on `S × X` is smooth in the second variable at each `t ∈ S`. -/
private theorem s_cyl_k_aux_slice {X F' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (S : Set ℝ) (G : ℝ × X → F') (hG : ContDiffOn ℝ ∞ G (S ×ˢ univ))
    (t : ℝ) (ht : t ∈ S) :
    ContDiff ℝ ∞ (fun x ↦ G (t, x)) := by
  have := hG.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun (y : X) (_ : y ∈ univ) ↦ (⟨ht, mem_univ _⟩ : (t, y) ∈ S ×ˢ univ))
  exact contDiffOn_univ.1 this

/-- The slab `[0, T) × X` has unique derivatives. -/
private theorem s_cyl_k_aux_uniq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : ℝ) :
    UniqueDiffOn ℝ (Ico 0 T ×ˢ (univ : Set X)) :=
  (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ

/-- For `G` smooth on the slab `[0, T) × X`, the time derivative is the derivative within the slab
in the direction `(1, 0)` and is again smooth on the slab. -/
private theorem s_cyl_k_aux_pdt_slab {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : ℝ)
    (G : ℝ × X → ℝ) (hG : ContDiffOn ℝ ∞ G (Ico 0 T ×ˢ univ)) :
    (∀ z ∈ Ico 0 T ×ˢ (univ : Set X), derivWithin (fun τ ↦ G (τ, z.2)) (Ici 0) z.1
        = fderivWithin ℝ G (Ico 0 T ×ˢ univ) z ((1 : ℝ), (0 : X))) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × X ↦ derivWithin (fun τ ↦ G (τ, z.2)) (Ici 0) z.1)
      (Ico 0 T ×ˢ univ) := by
  have hU := s_cyl_k_aux_uniq (X := X) T
  have key : ∀ z ∈ Ico 0 T ×ˢ (univ : Set X), derivWithin (fun τ ↦ G (τ, z.2)) (Ici 0) z.1
      = fderivWithin ℝ G (Ico 0 T ×ˢ univ) z ((1 : ℝ), (0 : X)) := by
    rintro ⟨t, y⟩ ⟨ht, -⟩
    have hmaps : MapsTo (fun s : ℝ ↦ ((s, y) : ℝ × X)) (Ico 0 T) (Ico 0 T ×ˢ univ) :=
      fun s hs ↦ ⟨hs, mem_univ _⟩
    have hd : HasFDerivWithinAt G (fderivWithin ℝ G (Ico 0 T ×ˢ univ) (t, y))
        (Ico 0 T ×ˢ univ) (t, y) :=
      (hG.differentiableOn (by simp) (t, y) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
    have hι : HasDerivWithinAt (fun s : ℝ ↦ ((s, y) : ℝ × X)) ((1 : ℝ), (0 : X)) (Ico 0 T) t :=
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).hasDerivWithinAt
    have hcomp := hd.comp_hasDerivWithinAt t hι hmaps
    have e1 : derivWithin (fun τ ↦ G (τ, y)) (Ici 0) t =
        derivWithin (fun τ ↦ G (τ, y)) (Ico 0 T) t := by
      apply derivWithin_congr_set
      filter_upwards [Iio_mem_nhds ht.2] with s hs
      show s ∈ Ici 0 ↔ s ∈ Ico 0 T
      exact ⟨fun h ↦ ⟨h, hs⟩, fun h ↦ h.1⟩
    change derivWithin (fun τ ↦ G (τ, y)) (Ici 0) t = _
    rw [e1]
    exact hcomp.derivWithin (uniqueDiffOn_Ico 0 T t ht)
  refine ⟨key, ?_⟩
  have hD : ContDiffOn ℝ ∞ (fun z : ℝ × X ↦ fderivWithin ℝ G (Ico 0 T ×ˢ univ) z ((1 : ℝ), (0 : X)))
      (Ico 0 T ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : X))).contDiff.comp_contDiffOn
      (hG.fderivWithin hU (by norm_cast))
  exact hD.congr fun z hz ↦ key z hz

/-- For `G` smooth on the slab `[0, T) × R^3`, the spatial partial derivative `∂_k` is the
derivative within the slab in the direction `(0, e_k)` and is again smooth on the slab. -/
private theorem s_cyl_k_aux_pd_slab (T : ℝ) (G : ℝ × R3 → ℝ)
    (hG : ContDiffOn ℝ ∞ G (Ico 0 T ×ˢ univ)) (k : Fin 3) :
    (∀ z ∈ Ico 0 T ×ˢ (univ : Set R3), pd3 k (fun y ↦ G (z.1, y)) z.2
        = fderivWithin ℝ G (Ico 0 T ×ˢ univ) z ((0 : ℝ), e3 k)) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ pd3 k (fun y ↦ G (z.1, y)) z.2) (Ico 0 T ×ˢ univ) := by
  have hU := s_cyl_k_aux_uniq (X := R3) T
  have key : ∀ z ∈ Ico 0 T ×ˢ (univ : Set R3), pd3 k (fun y ↦ G (z.1, y)) z.2
      = fderivWithin ℝ G (Ico 0 T ×ˢ univ) z ((0 : ℝ), e3 k) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    have hd : HasFDerivWithinAt G (fderivWithin ℝ G (Ico 0 T ×ˢ univ) (t, x))
        (Ico 0 T ×ˢ univ) (t, x) :=
      (hG.differentiableOn (by simp) (t, x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun y : R3 ↦ ((t, y) : ℝ × R3))
        (ContinuousLinearMap.inr ℝ ℝ R3) univ x :=
      (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
    have hmt : MapsTo (fun y : R3 ↦ ((t, y) : ℝ × R3)) univ (Ico 0 T ×ˢ univ) :=
      fun y _ ↦ ⟨ht, mem_univ _⟩
    have h3 : HasFDerivAt (fun y : R3 ↦ G (t, y))
        ((fderivWithin ℝ G (Ico 0 T ×ˢ univ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ R3)) x :=
      (hd.comp x h2 hmt).hasFDerivAt_of_univ
    change fderiv ℝ (fun y ↦ G (t, y)) x (e3 k) = _
    rw [h3.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  refine ⟨key, ?_⟩
  have hD : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ fderivWithin ℝ G (Ico 0 T ×ˢ univ) z ((0 : ℝ), e3 k))
      (Ico 0 T ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), e3 k)).contDiff.comp_contDiffOn
      (hG.fderivWithin hU (by norm_cast))
  exact hD.congr fun z hz ↦ key z hz

/-- The meridional point of `x` has distance to the axis `cylR x`, height `x 2` and radial offset
`cylR x - r₀`, and lies in the half-plane when `x` is off the axis. -/
private theorem s_cyl_k_aux_merid_mem (r₀ : ℝ) (x : R3) :
    rr r₀ (merid r₀ 0 x) = cylR x ∧ merid r₀ 0 x 0 = x 2 ∧ merid r₀ 0 x 1 = cylR x - r₀ ∧
      (x ∈ offAxis → merid r₀ 0 x ∈ halfPlane r₀) := by
  have h0 : merid r₀ 0 x 0 = x 2 := by simp [merid, e]
  have h1 : merid r₀ 0 x 1 = cylR x - r₀ := by simp [merid, e]
  refine ⟨?_, h0, h1, fun hx ↦ ?_⟩
  · rw [rr, h1]; ring
  · change -r₀ < merid r₀ 0 x 1
    rw [h1]
    have : 0 < cylR x := hx
    linarith

/-- Fields that agree near `x` have the same curl and the same advection terms at `x`. -/
private theorem s_cyl_k_aux_congr3 {f g : R3 → R3} {x : R3} (h : f =ᶠ[𝓝 x] g) :
    curl3 f x = curl3 g x ∧ ∀ j : Fin 3, advect3 f (fun y ↦ f y j) x =
      advect3 g (fun y ↦ g y j) x := by
  have hc : ∀ j : Fin 3, (fun y ↦ f y j) =ᶠ[𝓝 x] (fun y ↦ g y j) := fun j ↦
    h.mono fun y hy ↦ by simp only [hy]
  have hp : ∀ (k j : Fin 3), pd3 k (fun y ↦ f y j) x = pd3 k (fun y ↦ g y j) x := by
    intro k j; unfold pd3; rw [(hc j).fderiv_eq]
  refine ⟨?_, fun j ↦ ?_⟩
  · unfold curl3; simp only [hp]
  · unfold advect3; simp only [hp, h.self_of_nhds]

/-- A vorticity smooth on `[0, T) × R2` and supported in the disc of radius `R₀ < r₀` is, together
with its time derivative, smooth, supported in that disc and admissible at each time. -/
private theorem s_cyl_k_aux_adm (r₀ R₀ T : ℝ) (hR : R₀ < r₀) (Om : ℝ → R2 → ℝ)
    (hOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Ico 0 T ×ˢ univ))
    (hsupp : ∀ t ∈ Ico 0 T, tsupport (Om t) ⊆ closedBall (0 : R2) R₀) (t : ℝ) (ht : t ∈ Ico 0 T) :
    IsSmoothSupportedIn (closedBall (0 : R2) R₀) (Om t) ∧ AdmSrc r₀ (Om t) ∧
    IsSmoothSupportedIn (closedBall (0 : R2) R₀) (fun y ↦ pdt Om t y) ∧
    AdmSrc r₀ (fun y ↦ pdt Om t y) := by
  have h1 : IsSmoothSupportedIn (closedBall (0 : R2) R₀) (Om t) := by
    refine ⟨s_cyl_k_aux_slice (Ico 0 T) (fun z : ℝ × R2 ↦ Om z.1 z.2) hOm t ht, ?_, hsupp t ht⟩
    exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) R₀)
        (isClosed_tsupport _) (hsupp t ht)
  have hsm : ContDiff ℝ ∞ (fun y ↦ pdt Om t y) :=
    s_cyl_k_aux_slice (Ico 0 T) _ (s_cyl_k_aux_pdt_slab T (fun z : ℝ × R2 ↦ Om z.1 z.2) hOm).2 t ht
  have hzero : ∀ y, y ∉ closedBall (0 : R2) R₀ → pdt Om t y = 0 := by
    intro y hy
    have hz : ∀ τ ∈ Ico 0 T, Om τ y = 0 := fun τ hτ ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (hsupp τ hτ h)
    have hmem : Ico 0 T ∈ 𝓝[Ici 0] t := by
      have := inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds ht.2)
      rwa [Ici_inter_Iio] at this
    have hev : (fun τ ↦ Om τ y) =ᶠ[𝓝[Ici 0] t] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem hmem fun τ hτ ↦ hz τ hτ
    unfold pdt
    rw [hev.derivWithin_eq (hz t ht)]
    simp
  have h3 : IsSmoothSupportedIn (closedBall (0 : R2) R₀) (fun y ↦ pdt Om t y) := by
    have hsub : tsupport (fun y ↦ pdt Om t y) ⊆ closedBall (0 : R2) R₀ :=
      closure_minimal (fun y hy ↦ by_contra fun h ↦ hy (hzero y h)) isClosed_closedBall
    exact ⟨hsm, IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) R₀)
        (isClosed_tsupport _) hsub, hsub⟩
  exact ⟨h1, admSrc_of_supportedIn hR _ h1, h3, admSrc_of_supportedIn hR _ h3⟩

/-- The time derivative in `R^3` is additive on fields smooth on the slab. -/
private theorem s_cyl_k_aux_pdt3_add (T : ℝ) (A B : ℝ → R3 → ℝ)
    (hA : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ A z.1 z.2) (Ico 0 T ×ˢ univ))
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ B z.1 z.2) (Ico 0 T ×ˢ univ)) (t : ℝ)
    (ht : t ∈ Ico 0 T) (x : R3) :
    pdt3 (fun τ y ↦ A τ y + B τ y) t x = pdt3 A t x + pdt3 B t x := by
  have hmem : Ico 0 T ∈ 𝓝[Ici 0] t := by
    have := inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds ht.2)
    rwa [Ici_inter_Iio] at this
  have hdw : ∀ (G : ℝ → R3 → ℝ), ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ G z.1 z.2) (Ico 0 T ×ˢ univ) →
      DifferentiableWithinAt ℝ (fun τ ↦ G τ x) (Ici 0) t := by
    intro G hG
    have hsl : ContDiffOn ℝ ∞ (fun τ ↦ G τ x) (Ico 0 T) :=
      hG.comp (contDiffOn_id.prodMk contDiffOn_const) (fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
    exact ((hsl.differentiableOn (by simp)) t ht).mono_of_mem_nhdsWithin hmem
  unfold pdt3
  exact derivWithin_fun_add (hdw A hA) (hdw B hB)

/-- Sum, difference and product rules for planar partial derivatives at a point of
differentiability. -/
private theorem s_cyl_k_aux_pd_add {f g : R2 → ℝ} {x : R2} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x)
    (i : Fin 2) : pd i (fun y ↦ f y + g y) x = pd i f x + pd i g x ∧ pd i (fun y ↦ f y - g y) x =
      pd i f x - pd i g x ∧
      pd i (fun y ↦ f y * g y) x = pd i f x * g x + f x * pd i g x := by
  refine ⟨?_, ?_, ?_⟩
  · unfold pd; rw [fderiv_fun_add hf hg]; rfl
  · unfold pd; rw [fderiv_fun_sub hf hg]; rfl
  · unfold pd; rw [fderiv_fun_mul hf hg]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- A component of a planar field smooth at `x` is smooth and differentiable at `x`, and so are its
partial derivatives. -/
private theorem s_cyl_k_aux_comp_at {u : R2 → R2} {x : R2} (hu : ContDiffAt ℝ ∞ u x) (i k : Fin 2) :
    ContDiffAt ℝ ∞ (fun y ↦ u y i) x ∧ DifferentiableAt ℝ (fun y ↦ u y i) x ∧
      DifferentiableAt ℝ (pd k (fun y ↦ u y i)) x := by
  have hc : ContDiffAt ℝ ∞ (fun y ↦ u y i) x := contDiffAt_euclidean.1 hu i
  refine ⟨hc, hc.differentiableAt (by simp), ?_⟩
  have h2 : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ (fun y ↦ u y i) y (e k)) x :=
    (hc.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiffAt_const
  exact h2.differentiableAt (by simp)

/-- The planar curl of the acceleration term:
`curl2 ((u · ∇) u) = u · ∇ (curl2 u) + (div2 u) curl2 u`. -/
private theorem s_cyl_k_aux_curl_advect (u : R2 → R2) (x : R2) (hu : ContDiffAt ℝ ∞ u x) :
    curl2 (fun y ↦ (advect u (fun z ↦ u z 0) y) • e 0 + (advect u (fun z ↦ u z 1) y) • e 1) x
      = advect u (curl2 u) x + div2 u x * curl2 u x := by
  obtain ⟨hc0, hd0, -⟩ := s_cyl_k_aux_comp_at hu 0 0
  obtain ⟨hc1, hd1, -⟩ := s_cyl_k_aux_comp_at hu 1 0
  have hpdd : ∀ i k : Fin 2, DifferentiableAt ℝ (pd k (fun y ↦ u y i)) x :=
    fun i k ↦ (s_cyl_k_aux_comp_at hu i k).2.2
  have hm : ∀ i k : Fin 2, DifferentiableAt ℝ (fun y ↦ u y k * pd k (fun z ↦ u z i) y) x :=
    fun i k ↦ (s_cyl_k_aux_comp_at hu k 0).2.1.mul (hpdd i k)
  have hL : curl2 (fun y ↦ (advect u (fun z ↦ u z 0) y) • e 0 +
      (advect u (fun z ↦ u z 1) y) • e 1) x
      = pd 0 (fun y ↦ u y 0 * pd 0 (fun z ↦ u z 1) y + u y 1 * pd 1 (fun z ↦ u z 1) y) x
        - pd 1 (fun y ↦ u y 0 * pd 0 (fun z ↦ u z 0) y + u y 1 * pd 1 (fun z ↦ u z 0) y) x := by
    unfold curl2 advect; simp [e]
  rw [hL, (s_cyl_k_aux_pd_add (hm 1 0) (hm 1 1) 0).1, (s_cyl_k_aux_pd_add (hm 0 0) (hm 0 1) 1).1,
    (s_cyl_k_aux_pd_add hd0 (hpdd 1 0) 0).2.2, (s_cyl_k_aux_pd_add hd1 (hpdd 1 1) 0).2.2,
    (s_cyl_k_aux_pd_add hd0 (hpdd 0 0) 1).2.2, (s_cyl_k_aux_pd_add hd1 (hpdd 0 1) 1).2.2]
  have hsub : ∀ i : Fin 2, pd i (curl2 u) x = pd i (pd 0 (fun y ↦ u y 1)) x -
      pd i (pd 1 (fun y ↦ u y 0)) x :=
    fun i ↦ (s_cyl_k_aux_pd_add (hpdd 1 0) (hpdd 0 1) i).2.1
  have hadv : advect u (curl2 u) x = u x 0 * pd 0 (curl2 u) x + u x 1 * pd 1 (curl2 u) x := rfl
  have hdiv : div2 u x = pd 0 (fun y ↦ u y 0) x + pd 1 (fun y ↦ u y 1) x := rfl
  have hcx : curl2 u x = pd 0 (fun y ↦ u y 1) x - pd 1 (fun y ↦ u y 0) x := rfl
  rw [hadv, hsub 0, hsub 1, hdiv, hcx, s_cyl_k_aux_pd_comm _ x hc1 0 1,
      s_cyl_k_aux_pd_comm _ x hc0 1 0]
  ring

/-- On the half-plane `r⁻³` is differentiable and does not depend on the height. -/
private theorem s_cyl_k_aux_pd0_rr (r₀ : ℝ) (x : R2) (hx : x ∈ halfPlane r₀) :
    DifferentiableAt ℝ (fun y : R2 ↦ (rr r₀ y)⁻¹ ^ 3) x ∧
    pd 0 (fun y : R2 ↦ (rr r₀ y)⁻¹ ^ 3) x = 0 := by
  have hne : r₀ + x 1 ≠ 0 := by have : -r₀ < x 1 := hx; intro h; linarith
  have hproj : HasFDerivAt (fun y : R2 ↦ y 1) (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt
  have hh : DifferentiableAt ℝ (fun s : ℝ ↦ (r₀ + s)⁻¹ ^ 3) (x 1) :=
    (((differentiableAt_const r₀).add differentiableAt_id).inv hne).pow 3
  have hcomp0 : HasFDerivAt ((fun s : ℝ ↦ (r₀ + s)⁻¹ ^ 3) ∘ (fun y : R2 ↦ y 1))
      ((fderiv ℝ (fun s : ℝ ↦ (r₀ + s)⁻¹ ^ 3) (x 1)).comp
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) x :=
    hh.hasFDerivAt.comp x hproj
  have hcomp : HasFDerivAt (fun y : R2 ↦ (rr r₀ y)⁻¹ ^ 3)
      ((fderiv ℝ (fun s : ℝ ↦ (r₀ + s)⁻¹ ^ 3) (x 1)).comp
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) x :=
    hcomp0
  refine ⟨hcomp.differentiableAt, ?_⟩
  unfold pd
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have : (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (e 0) = 0 := by simp [e]
  rw [this, map_zero]

/-- The Euler leftover `E = f - (∂_t u + (u · ∇) u)` of the designed flow is smooth on
`[0, T) × R^3` and curl-free at every time. Off the axis this is the planar identity `curl2 W = 0`
for its meridional part, which holds because the force pair inverts the curl of `resOm`, and
continuity extends it to the axis. -/
theorem euler_residual_curl_free {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0))
    {R : ℝ} {F₁ F₂ : ℝ × R2 → ℝ} (hF : PolPair D R F₁ F₂) :
    let E : ℝ → R3 → R3 := fun t x ↦ fR3 D F₁ F₂ t x
      - ((∑ i : Fin 3, (pdt3 (fun τ y ↦ uR3 D τ y i) t x) • e3 i)
          + ∑ i : Fin 3, (advect3 (uR3 D t) (fun y ↦ uR3 D t y i) x) • e3 i)
    ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ E z.1 z.2) (Ico 0 D.T ×ˢ univ) ∧
      ∀ t ∈ Ico 0 D.T, ∀ x, curl3 (E t) x = 0 := by
  intro E
  have hP : PotentialTheoryR3 := Lit3.potential_theory_R3
  have hr₀ : 0 < r₀ := D.r₀_pos
  have hR0 : D.R₀ < r₀ := by linarith [D.R₀_lt, D.R₀_pos]
  have h2R0 : 0 < 2 * R := by linarith [hF.R_gt, D.R₀_pos]
  have hKP := kaxi_param hP r₀ 0 D.T D.R₀ hR0 D.om D.smooth_om D.supp_om
  have hLP := lift_contDiffOn_param r₀ 0 D.R₀ D.T hR0 D.Gam D.smooth_Gam D.supp_Gam
  have hU : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ uR3 D z.1 z.2) (Ico 0 D.T ×ˢ univ) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ biotSavart3 (liftAzim r₀ 0 (D.om z.1)) z.2 +
        liftSwirl r₀ 0 (D.Gam z.1) z.2) _
    exact hKP.1.add hLP.2.2
  have hUi : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ uR3 D z.1 z.2 i) (Ico 0 D.T ×ˢ univ) :=
    fun i ↦ contDiffOn_euclidean.1 hU i
  have hSF := smoothForce_lift r₀ 0 (2 * R) D.T hF.R_lt F₁ F₂ hF.force₁ hF.force₂
    (fun t ht ↦ (hF.supp t ht).1) (fun t ht ↦ (hF.supp t ht).2)
  have hSG := smoothForce_lift r₀ 0 D.R₀ D.T hR0 _ _ D.force_Gam D.force_Gam
    (fun t ht ↦ (res_support D t ht).1) (fun t ht ↦ (res_support D t ht).1)
  have hf_sm : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ fR3 D F₁ F₂ z.1 z.2) (Ico 0 D.T ×ˢ univ) := by
    refine contDiffOn_euclidean.2 fun j ↦ ?_
    simp only [fR3, PiLp.add_apply]
    exact (hSF.2.2 j).smooth.add (hSG.2.1 j).smooth
  have hPv_sm : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦
      ∑ i : Fin 3, (pdt3 (fun τ y ↦ uR3 D τ y i) z.1 z.2) • e3 i)
      (Ico 0 D.T ×ˢ univ) := by
    refine ContDiffOn.sum fun i _ ↦ ?_
    exact (s_cyl_k_aux_pdt_slab D.T (fun z : ℝ × R3 ↦ uR3 D z.1 z.2 i) (hUi i)).2.smul
        contDiffOn_const
  have hAv_sm : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦
      ∑ i : Fin 3, (advect3 (uR3 D z.1) (fun y ↦ uR3 D z.1 y i) z.2) • e3 i)
      (Ico 0 D.T ×ˢ univ) := by
    refine ContDiffOn.sum fun i _ ↦ ?_
    have h : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ advect3 (uR3 D z.1) (fun y ↦ uR3 D z.1 y i) z.2)
        (Ico 0 D.T ×ˢ univ) := by
      unfold advect3
      exact ContDiffOn.sum fun k _ ↦
        (hUi k).mul (s_cyl_k_aux_pd_slab D.T (fun z : ℝ × R3 ↦ uR3 D z.1 z.2 i) (hUi i) k).2
    exact h.smul contDiffOn_const
  have hE_sm : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ E z.1 z.2) (Ico 0 D.T ×ˢ univ) :=
    hf_sm.sub (hPv_sm.add hAv_sm)
  refine ⟨hE_sm, ?_⟩
  intro t ht
  have hK : KaxiFacts r₀ (Kaxi r₀ 0) := kaxiFacts hP r₀ 0 hr₀
  obtain ⟨_, hωA, _, hω'A⟩ := s_cyl_k_aux_adm r₀ D.R₀ D.T hR0 D.om D.smooth_om D.supp_om t ht
  obtain ⟨hΓS, _, -, -⟩ := s_cyl_k_aux_adm r₀ D.R₀ D.T hR0 D.Gam D.smooth_Gam D.supp_Gam t ht
  have hHo := s_cyl_4_aux_ce_open r₀
  have hOff : IsOpen offAxis := cylR_contDiffOn.1
  have hvS : ContDiffOn ℝ ∞ (Kaxi r₀ 0 (D.om t)) (halfPlane r₀) := hK.smooth _ hωA
  have hv'S : ContDiffOn ℝ ∞ (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) (halfPlane r₀) := hK.smooth _ hω'A
  have hΓd : Differentiable ℝ (D.Gam t) := hΓS.1.differentiable (by simp)
  have hF1 : ContDiff ℝ ∞ (fun y ↦ F₁ (t, y)) :=
    s_cyl_k_aux_slice (Ico 0 D.T) F₁ hF.force₁.smooth t ht
  have hF2 : ContDiff ℝ ∞ (fun y ↦ F₂ (t, y)) :=
    s_cyl_k_aux_slice (Ico 0 D.T) F₂ hF.force₂.smooth t ht
  have hUeq : ∀ y ∈ offAxis, uR3 D t y = liftPol r₀ 0 (Kaxi r₀ 0 (D.om t)) y +
      liftSwirl r₀ 0 (D.Gam t) y := by
    intro y hy
    change biotSavart3 (liftAzim r₀ 0 (D.om t)) y + liftSwirl r₀ 0 (D.Gam t) y = _
    rw [(kaxi_trace hP r₀ 0 hr₀ _ hωA).1 y hy]
  have hUev : ∀ y ∈ offAxis, uR3 D t =ᶠ[𝓝 y] fun z ↦
      liftPol r₀ 0 (Kaxi r₀ 0 (D.om t)) z + liftSwirl r₀ 0 (D.Gam t) z := fun y hy ↦
    Filter.eventually_of_mem (hOff.mem_nhds hy) fun z hz ↦ hUeq z hz
  have hPt : ∀ y ∈ offAxis, ∀ j : Fin 3, pdt3 (fun τ z ↦ uR3 D τ z j) t y
      = liftPol r₀ 0 (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) y j + pdt D.Gam t (merid r₀ 0 y) /
        cylR y * ePhi y j := by
    intro y hy j
    have hA : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ biotSavart3 (liftAzim r₀ 0 (D.om z.1)) z.2 j)
        (Ico 0 D.T ×ˢ univ) :=
      contDiffOn_euclidean.1 hKP.1 j
    have hB : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ liftSwirl r₀ 0 (D.Gam z.1) z.2 j)
        (Ico 0 D.T ×ˢ univ) :=
      contDiffOn_euclidean.1 hLP.2.2 j
    change pdt3 (fun τ z ↦ (biotSavart3 (liftAzim r₀ 0 (D.om τ)) z +
        liftSwirl r₀ 0 (D.Gam τ) z) j) t y = _
    simp only [PiLp.add_apply]
    rw [s_cyl_k_aux_pdt3_add D.T (fun τ z ↦ biotSavart3 (liftAzim r₀ 0 (D.om τ)) z j)
        (fun τ z ↦ liftSwirl r₀ 0 (D.Gam τ) z j) hA hB t ht y,
      hKP.2.1 t ht y j, (pdt3_lift r₀ 0 D.Gam (fun _ _ ↦ 0) t y).2.1 j,
        (kaxi_trace hP r₀ 0 hr₀ _ hω'A).1 y hy]
  have hAd : ∀ y ∈ offAxis, ∀ j : Fin 3, advect3 (uR3 D t) (fun z ↦ uR3 D t z j) y
      = ((advect (Kaxi r₀ 0 (D.om t)) (fun m ↦ (Kaxi r₀ 0 (D.om t)) m 1) (merid r₀ 0 y) -
        (D.Gam t (merid r₀ 0 y)) ^ 2 / (cylR y) ^ 3) • eR y
          + (advect (Kaxi r₀ 0 (D.om t)) (D.Gam t) (merid r₀ 0 y) / cylR y) • ePhi y
          + (advect (Kaxi r₀ 0 (D.om t)) (fun m ↦ (Kaxi r₀ 0 (D.om t)) m 0) (merid r₀ 0 y)) •
            eZ) j := by
    intro y hy j
    have hm := (s_cyl_k_aux_merid_mem r₀ y).2.2.2 hy
    have hvd : DifferentiableAt ℝ (Kaxi r₀ 0 (D.om t)) (merid r₀ 0 y) :=
      (hvS.contDiffAt (hHo.mem_nhds hm)).differentiableAt (by simp)
    rw [(s_cyl_k_aux_congr3 (hUev y hy)).2 j]
    have h := advect3_lift r₀ 0 (Kaxi r₀ 0 (D.om t)) (D.Gam t) y hy hvd (hΓd _) j
    exact h
  obtain ⟨W, hW⟩ : ∃ W : R2 → R2, W = fun m ↦
      (F₁ (t, m) - (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) m 0 - advect (Kaxi r₀ 0 (D.om t)) (fun n ↦
        (Kaxi r₀ 0 (D.om t)) n 0) m) • e 0
        + (F₂ (t, m) - (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) m 1 - advect (Kaxi r₀ 0 (D.om t)) (fun n ↦
          (Kaxi r₀ 0 (D.om t)) n 1) m + (rr r₀ m)⁻¹ ^ 3 * (D.Gam t m) ^ 2) • e 1 := ⟨_, rfl⟩
  have hW0 : ∀ m, W m 0 = F₁ (t, m) - (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) m 0 -
      advect (Kaxi r₀ 0 (D.om t)) (fun n ↦ (Kaxi r₀ 0 (D.om t)) n 0) m := by
    intro m; rw [hW]; simp [e]
  have hW1 : ∀ m, W m 1 = F₂ (t, m) - (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) m 1 -
      advect (Kaxi r₀ 0 (D.om t)) (fun n ↦ (Kaxi r₀ 0 (D.om t)) n 1) m +
      (rr r₀ m)⁻¹ ^ 3 * (D.Gam t m) ^ 2 := by
    intro m; rw [hW]; simp [e]
  have hEeq : ∀ y ∈ offAxis, E t y = liftPol r₀ 0 W y + liftSwirl r₀ 0 (fun _ ↦ (0 : ℝ)) y := by
    intro y hy
    obtain ⟨hrr, _, _, -⟩ := s_cyl_k_aux_merid_mem r₀ y
    ext j
    simp only [E, PiLp.sub_apply, PiLp.add_apply, sum_smul_e3_apply, hPt y hy j, hAd y hy j]
    simp only [fR3, liftPol, liftSwirl, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hW0, hW1,
      (e_comb_apply _ _).1, (e_comb_apply _ _).2, resGam, hrr]
    ring
  have hcurlW : ∀ m ∈ halfPlane r₀, DifferentiableAt ℝ W m ∧ curl2 W m = 0 := by
    intro m hm
    have hvAt : ContDiffAt ℝ ∞ (Kaxi r₀ 0 (D.om t)) m := hvS.contDiffAt (hHo.mem_nhds hm)
    have hv'At : ContDiffAt ℝ ∞ (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) m :=
      hv'S.contDiffAt (hHo.mem_nhds hm)
    have hF1d : DifferentiableAt ℝ (fun n ↦ F₁ (t, n)) m := (hF1.differentiable (by simp)) m
    have hF2d : DifferentiableAt ℝ (fun n ↦ F₂ (t, n)) m := (hF2.differentiable (by simp)) m
    have hv'd : ∀ i, DifferentiableAt ℝ (fun n ↦ (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) n i) m :=
      fun i ↦ (s_cyl_k_aux_comp_at hv'At i 0).2.1
    have hvd : ∀ i, DifferentiableAt ℝ (fun n ↦ (Kaxi r₀ 0 (D.om t)) n i) m :=
      fun i ↦ (s_cyl_k_aux_comp_at hvAt i 0).2.1
    have hpvd : ∀ i k, DifferentiableAt ℝ (pd k (fun n ↦ (Kaxi r₀ 0 (D.om t)) n i)) m :=
      fun i k ↦ (s_cyl_k_aux_comp_at hvAt i k).2.2
    have hAd' : ∀ i, DifferentiableAt ℝ
        (advect (Kaxi r₀ 0 (D.om t)) (fun n ↦ (Kaxi r₀ 0 (D.om t)) n i)) m := fun i ↦ by
      have h : DifferentiableAt ℝ (fun y ↦
          (Kaxi r₀ 0 (D.om t)) y 0 * pd 0 (fun n ↦ (Kaxi r₀ 0 (D.om t)) n i) y +
          (Kaxi r₀ 0 (D.om t)) y 1 * pd 1 (fun n ↦ (Kaxi r₀ 0 (D.om t)) n i) y) m :=
        ((hvd 0).mul (hpvd i 0)).add ((hvd 1).mul (hpvd i 1))
      exact h
    obtain ⟨hCd0, hC0⟩ := s_cyl_k_aux_pd0_rr r₀ m hm
    have hG2d : DifferentiableAt ℝ (fun n ↦ (D.Gam t n) ^ 2) m := (hΓd m).pow 2
    have hCd : DifferentiableAt ℝ (fun n ↦ (rr r₀ n)⁻¹ ^ 3 * (D.Gam t n) ^ 2) m := hCd0.mul hG2d
    have ha : DifferentiableAt ℝ (fun n ↦ F₁ (t, n) - (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) n 0) m :=
      hF1d.sub (hv'd 0)
    have ha' : DifferentiableAt ℝ (fun n ↦ F₁ (t, n) - (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) n 0 -
        advect (Kaxi r₀ 0 (D.om t)) (fun k ↦ (Kaxi r₀ 0 (D.om t)) k 0) n) m := ha.sub (hAd' 0)
    have hb : DifferentiableAt ℝ (fun n ↦ F₂ (t, n) - (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) n 1) m :=
      hF2d.sub (hv'd 1)
    have hb' : DifferentiableAt ℝ (fun n ↦ F₂ (t, n) - (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) n 1 -
        advect (Kaxi r₀ 0 (D.om t)) (fun k ↦ (Kaxi r₀ 0 (D.om t)) k 1) n) m := hb.sub (hAd' 1)
    have hb'' : DifferentiableAt ℝ (fun n ↦ F₂ (t, n) - (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) n 1 -
        advect (Kaxi r₀ 0 (D.om t)) (fun k ↦ (Kaxi r₀ 0 (D.om t)) k 1) n
        + (rr r₀ n)⁻¹ ^ 3 * (D.Gam t n) ^ 2) m := hb'.add hCd
    have hWd : DifferentiableAt ℝ W m := by
      rw [hW]; exact (ha'.smul_const _).add (hb''.smul_const _)
    refine ⟨hWd, ?_⟩
    have hWf0 : (fun n ↦ W n 0) = fun n ↦ F₁ (t, n) - (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) n 0 -
        advect (Kaxi r₀ 0 (D.om t)) (fun k ↦ (Kaxi r₀ 0 (D.om t)) k 0) n := funext hW0
    have hWf1 : (fun n ↦ W n 1) = fun n ↦ F₂ (t, n) - (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) n 1 -
        advect (Kaxi r₀ 0 (D.om t)) (fun k ↦ (Kaxi r₀ 0 (D.om t)) k 1) n
        + (rr r₀ n)⁻¹ ^ 3 * (D.Gam t n) ^ 2 := funext hW1
    unfold curl2
    rw [hWf0, hWf1]
    rw [(s_cyl_k_aux_pd_add hb' hCd 0).1, (s_cyl_k_aux_pd_add hb (hAd' 1) 0).2.1,
      (s_cyl_k_aux_pd_add hF2d (hv'd 1) 0).2.1, (s_cyl_k_aux_pd_add ha (hAd' 0) 1).2.1,
      (s_cyl_k_aux_pd_add hF1d (hv'd 0) 1).2.1, (s_cyl_k_aux_pd_add hCd0 hG2d 0).2.2, hC0]
    have hcF : pd 0 (fun n ↦ F₂ (t, n)) m - pd 1 (fun n ↦ F₁ (t, n)) m =
        resOm r₀ (Kaxi r₀ 0) D.Gam D.om t m := by
      have h := hF.curl_eq t ht m
      unfold curl2 at h
      simpa [e] using h
    have hcv' : pd 0 (fun n ↦ (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) n 1) m -
        pd 1 (fun n ↦ (Kaxi r₀ 0 (fun y ↦ pdt D.om t y)) n 0) m = pdt D.om t m :=
      hK.curl_eq _ hω'A m hm
    have hceq : curl2 (Kaxi r₀ 0 (D.om t)) =ᶠ[𝓝 m] D.om t :=
      Filter.eventually_of_mem (hHo.mem_nhds hm) fun n hn ↦ hK.curl_eq _ hωA n hn
    have hadv_c : advect (Kaxi r₀ 0 (D.om t)) (curl2 (Kaxi r₀ 0 (D.om t))) m =
        advect (Kaxi r₀ 0 (D.om t)) (D.om t) m := by
      unfold advect; rw [pd_congr_nhds hceq 0, pd_congr_nhds hceq 1]
    have hcA : pd 0 (advect (Kaxi r₀ 0 (D.om t)) (fun n ↦ (Kaxi r₀ 0 (D.om t)) n 1)) m -
        pd 1 (advect (Kaxi r₀ 0 (D.om t)) (fun n ↦ (Kaxi r₀ 0 (D.om t)) n 0)) m
        = advect (Kaxi r₀ 0 (D.om t)) (D.om t) m +
          (-((Kaxi r₀ 0 (D.om t)) m 1) / rr r₀ m) * D.om t m := by
      have h := s_cyl_k_aux_curl_advect (Kaxi r₀ 0 (D.om t)) m hvAt
      rw [hadv_c, hK.curl_eq _ hωA m hm, hK.div_eq _ hωA m hm] at h
      unfold curl2 at h
      simpa [e] using h
    have hres : resOm r₀ (Kaxi r₀ 0) D.Gam D.om t m =
        pdt D.om t m + advect (Kaxi r₀ 0 (D.om t)) (D.om t) m
        - ((Kaxi r₀ 0 (D.om t)) m 1 / rr r₀ m) * D.om t m -
          (rr r₀ m)⁻¹ ^ 3 * pd 0 (fun y ↦ (D.Gam t y) ^ 2) m := rfl
    have hdiv : -((Kaxi r₀ 0 (D.om t)) m 1) / rr r₀ m * D.om t m =
        -(((Kaxi r₀ 0 (D.om t)) m 1 / rr r₀ m) * D.om t m) := by ring
    linarith [hcF, hcv', hcA, hres, hdiv]
  have hoff : ∀ y ∈ offAxis, curl3 (E t) y = 0 := by
    intro y hy
    have hm := (s_cyl_k_aux_merid_mem r₀ y).2.2.2 hy
    have hev : E t =ᶠ[𝓝 y] fun z ↦ liftPol r₀ 0 W z + liftSwirl r₀ 0 (fun _ ↦ (0 : ℝ)) z :=
      Filter.eventually_of_mem (hOff.mem_nhds hy) fun z hz ↦ hEeq z hz
    rw [(s_cyl_k_aux_congr3 hev).1,
      curl3_lift r₀ 0 W (fun _ ↦ (0 : ℝ)) y hy (hcurlW _ hm).1 (differentiableAt_const _),
        (hcurlW _ hm).2]
    have hz : ∀ i, pd i (fun _ : R2 ↦ (0 : ℝ)) (merid r₀ 0 y) = 0 := fun i ↦ by simp [pd]
    rw [hz 0, hz 1]
    simp
  have hEt : ContDiff ℝ ∞ (E t) :=
    s_cyl_k_aux_slice (Ico 0 D.T) (fun z : ℝ × R3 ↦ E z.1 z.2) hE_sm t ht
  have hpd : ∀ k j : Fin 3, Continuous (fun x ↦ pd3 k (fun y ↦ E t y j) x) := by
    intro k j
    have hj : ContDiff ℝ ∞ (fun y ↦ E t y j) := contDiff_euclidean.1 hEt j
    change Continuous (fun x ↦ fderiv ℝ (fun y ↦ E t y j) x (e3 k))
    exact (hj.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcont : Continuous (curl3 (E t)) := by
    unfold curl3
    exact ((((hpd 1 2).sub (hpd 2 1)).smul continuous_const).add
      (((hpd 2 0).sub (hpd 0 2)).smul continuous_const)).add (((hpd 0 1).sub (hpd 1 0)).smul
        continuous_const)
  have hdense : Dense offAxis := by
    intro x
    by_cases hx : x ∈ offAxis
    · exact subset_closure hx
    rw [mem_closure_iff_seq_limit]
    have hx0 : x 0 = 0 ∧ x 1 = 0 := by
      have h : ¬ 0 < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := hx
      have h2 : x 0 ^ 2 + x 1 ^ 2 ≤ 0 := by
        by_contra h3; push Not at h3; exact h (Real.sqrt_pos.2 h3)
      have hs0 : x 0 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hs1 : x 1 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact ⟨by simpa using hs0, by simpa using hs1⟩
    refine ⟨fun n ↦ x + (1 / ((n : ℝ) + 1)) • e3 0, fun n ↦ ?_, ?_⟩
    · change 0 < Real.sqrt ((x + (1 / ((n : ℝ) + 1)) • e3 0) 0 ^ 2 +
          (x + (1 / ((n : ℝ) + 1)) • e3 0) 1 ^ 2)
      have e0 : (x + (1 / ((n : ℝ) + 1)) • e3 0) 0 = 1 / ((n : ℝ) + 1) := by simp [e3, hx0.1]
      have e1 : (x + (1 / ((n : ℝ) + 1)) • e3 0) 1 = 0 := by simp [e3, hx0.2]
      rw [e0, e1]
      apply Real.sqrt_pos.2
      positivity
    · have h1 : Tendsto (fun n : ℕ ↦ x + (1 / ((n : ℝ) + 1)) • e3 0) atTop
          (𝓝 (x + (0 : ℝ) • e3 0)) :=
        tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const _)
      simpa using h1
  have hzero := Continuous.ext_on hdense hcont continuous_const (fun y hy ↦ hoff y hy)
  intro x
  exact congrFun hzero x

/-- With a meridional force pair, the designed velocity, the force `fR3` and a pressure form a
classical Euler solution on `[0, T)`. -/
theorem designed_classical3 {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0))
    {R : ℝ} {F₁ F₂ : ℝ × R2 → ℝ} (hF : PolPair D R F₁ F₂) :
    ∃ p : ℝ → R3 → ℝ, ClassicalEuler D.T (uR3 D) (fR3 D F₁ F₂) p := by
  obtain ⟨hEs, hEc⟩ := euler_residual_curl_free D hF
  have hSo : (interior (Ico 0 D.T)).Nonempty := by
    rw [interior_Ico]; exact nonempty_Ioo.mpr D.T_pos
  obtain ⟨p, hp, hgrad⟩ := gradient_of_curl_free3_param (Ico 0 D.T) (convex_Ico 0 D.T) hSo _ hEs hEc
  have hU := uR3_facts D
  refine ⟨p, ⟨hU.1, hp, fun t ht ↦ (hU.2 t ht).2.1, fun t ht ↦ (hU.2 t ht).2.2.1, ?_⟩⟩
  intro t ht x i
  have h := hgrad t ht x i
  simp only [PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, e3,
    PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at h
  linarith

/-- The sum of two smooth forces is a smooth force. -/
private theorem s_asm_5_aux_smoothForce_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ}
    {F G : ℝ × E → ℝ} (hF : SmoothForce T F) (hG : SmoothForce T G) :
    SmoothForce T (fun z ↦ F z + G z) := by
  refine ⟨hF.smooth.add hG.smooth, ?_, ?_⟩
  · obtain ⟨R1, h1⟩ := hF.support
    obtain ⟨R2, h2⟩ := hG.support
    refine ⟨max R1 R2, fun t ht x hx ↦ ?_⟩
    rw [h1 t ht x ((le_max_left _ _).trans_lt hx),
        h2 t ht x ((le_max_right _ _).trans_lt hx), add_zero]
  · intro k
    obtain ⟨M1, h1⟩ := hF.bounded k
    obtain ⟨M2, h2⟩ := hG.bounded k
    refine ⟨M1 + M2, fun z hz ↦ ?_⟩
    have hu : UniqueDiffOn ℝ (Ico 0 T ×ˢ (univ : Set E)) :=
      (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
    rw [show (fun z ↦ F z + G z) = F + G from rfl,
      iteratedFDerivWithin_add_apply ((hF.smooth z hz).of_le (mod_cast le_top))
        ((hG.smooth z hz).of_le (mod_cast le_top)) hu hz]
    exact (norm_add_le _ _).trans (add_le_add (h1 z hz) (h2 z hz))

/-- Each component of `fR3` is a smooth force, the force is axisymmetric, and it vanishes near the
axis, where `r < δ` for some `δ > 0`. -/
theorem designed_force3 {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0))
    {R : ℝ} {F₁ F₂ : ℝ × R2 → ℝ} (hF : PolPair D R F₁ F₂) :
    (∀ i : Fin 3, SmoothForce D.T (fun z : ℝ × R3 ↦ fR3 D F₁ F₂ z.1 z.2 i)) ∧
    (∀ t ∈ Ico 0 D.T, Axisymmetric (fR3 D F₁ F₂ t)) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico 0 D.T, ∀ x, cylR x < δ → fR3 D F₁ F₂ t x = 0) := by
  have hRpos : 0 < R := D.R₀_pos.trans hF.R_gt
  have hR₀r : D.R₀ < r₀ := by linarith [D.R₀_lt, D.R₀_pos]
  have hP1 := smoothForce_lift r₀ 0 (2 * R) D.T hF.R_lt F₁ F₂ hF.force₁ hF.force₂
    (fun t ht ↦ (hF.supp t ht).1) (fun t ht ↦ (hF.supp t ht).2)
  have hP2 := smoothForce_lift r₀ 0 D.R₀ D.T hR₀r
    (fun z : ℝ × R2 ↦ resGam (Kaxi r₀ 0) D.Gam D.om z.1 z.2)
      (fun z : ℝ × R2 ↦ resGam (Kaxi r₀ 0) D.Gam D.om z.1 z.2)
    D.force_Gam D.force_Gam (fun t ht ↦ (res_support D t ht).1) (fun t ht ↦ (res_support D t ht).1)
  refine ⟨fun i ↦ ?_, fun t _ ↦ ?_, ⟨r₀ - 2 * R, by linarith [hF.R_lt], fun t ht x hx ↦ ?_⟩⟩
  · have h := s_asm_5_aux_smoothForce_add (hP1.2.2 i) (hP2.2.1 i)
    simpa [fR3] using h
  · have h := (axisymmetric_lifts r₀ 0 (fun _ ↦ (0 : ℝ)) (fun y ↦ resGam (Kaxi r₀ 0) D.Gam D.om t y)
      (fun y ↦ (F₁ (t, y)) • e 0 + (F₂ (t, y)) • e 1)).2.2.2
    exact h
  · have hx1 : cylR x < r₀ - D.R₀ := by linarith [hF.R_gt]
    have hF1 := ((lift_support r₀ 0 (2 * R) hF.R_lt (fun y ↦ F₁ (t, y)) (hF.supp t ht).1).1 x hx).1
    have hF2 := ((lift_support r₀ 0 (2 * R) hF.R_lt (fun y ↦ F₂ (t, y)) (hF.supp t ht).2).1 x hx).1
    have hG := ((lift_support r₀ 0 D.R₀ hR₀r (fun y ↦ resGam (Kaxi r₀ 0) D.Gam D.om t y)
      (res_support D t ht).1).1 x hx1).2.2
    simp only [liftFun] at hF1 hF2
    simp only [fR3, hG, add_zero, liftPol, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hF1, hF2]
    simp [e]

/-- At each time the design's vorticity is an admissible source. -/
theorem s_asm_5_aux_adm {r₀ : ℝ} {K : (R2 → ℝ) → (R2 → R2)} (D : RingDesignOutput r₀ K)
    (t : ℝ) (ht : t ∈ Ico 0 D.T) : AdmSrc r₀ (D.om t) := by
  have hR : D.R₀ < r₀ := by linarith [D.R₀_lt, D.R₀_pos]
  exact admSrc_of_supportedIn hR _
    ⟨D.smooth_om.comp_contDiff (contDiff_prodMk_right t) (fun x ↦ ⟨ht, mem_univ x⟩),
      (isCompact_closedBall (0 : R2) D.R₀).of_isClosed_subset (isClosed_tsupport _)
        (D.supp_om t ht),
      D.supp_om t ht⟩

/-- One constant `M` bounds the change of angular momentum from time 0, the axial velocity, and the
radial velocity times `r`, at all times and points. -/
theorem designed_bounded3 {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0)) :
    ∃ M : ℝ, ∀ τ ∈ Ico 0 D.T, ∀ x : R3,
      |angMom (uR3 D τ) x - angMom (uR3 D 0) x| ≤ M ∧ |uR3 D τ x 2| ≤ M ∧
      |x 0 * uR3 D τ x 0 + x 1 * uR3 D τ x 1| ≤ M * cylR x := by
  obtain ⟨MΓ, hMΓ⟩ := D.Gam_bdd
  obtain ⟨Mv, hMv⟩ := D.vel_bdd
  have h0T : (0 : ℝ) ∈ Ico 0 D.T := ⟨le_rfl, D.T_pos⟩
  have hMΓ0 : 0 ≤ MΓ := by have h := hMΓ 0 h0T 0; simpa using h
  have hvi : ∀ t ∈ Ico 0 D.T, ∀ y ∈ halfPlane r₀, ∀ i : Fin 2, |Kaxi r₀ 0 (D.om t) y i| ≤ Mv := by
    intro t ht y hy i
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans (hMv t ht y hy)
  have hrep : ∀ t ∈ Ico 0 D.T, ∀ x ∈ offAxis,
      uR3 D t x = liftPol r₀ 0 (Kaxi r₀ 0 (D.om t)) x + liftSwirl r₀ 0 (D.Gam t) x := by
    intro t ht x hx
    have h := (kaxi_trace Lit3.potential_theory_R3 r₀ 0 D.r₀_pos (D.om t)
      (s_asm_5_aux_adm D t ht)).1 x hx
    change biotSavart3 (liftAzim r₀ 0 (D.om t)) x + liftSwirl r₀ 0 (D.Gam t) x = _
    rw [h]
  have hhp : ∀ x ∈ offAxis, merid r₀ 0 x ∈ halfPlane r₀ := by
    intro x hx
    have hx' : 0 < cylR x := hx
    change -r₀ < merid r₀ 0 x 1
    simp [merid, e]
    linarith
  have hoff : ∀ t ∈ Ico 0 D.T, ∀ x ∈ offAxis,
      angMom (uR3 D t) x = D.Gam t (merid r₀ 0 x) ∧
      uR3 D t x 2 = Kaxi r₀ 0 (D.om t) (merid r₀ 0 x) 0 ∧
      x 0 * uR3 D t x 0 + x 1 * uR3 D t x 1 = Kaxi r₀ 0 (D.om t) (merid r₀ 0 x) 1 * cylR x := by
    intro t ht x hx
    obtain ⟨-, -, -, -, -, -, hR2, hP2, hRr, hPr, -⟩ := (frame_orthonormal x).1 hx
    have hZ : eZ = e3 2 := (frame_orthonormal x).2.2
    have hZ0 : eZ 0 = 0 := by rw [hZ]; simp [e3]
    have hZ1 : eZ 1 = 0 := by rw [hZ]; simp [e3]
    have hZ2 : eZ 2 = 1 := by rw [hZ]; simp [e3]
    refine ⟨?_, ?_, ?_⟩
    · have h := (angMom_lift r₀ 0 (Kaxi r₀ 0 (D.om t)) (D.Gam t) x hx).1
      simp only [angMom] at h ⊢
      rw [hrep t ht x hx]
      exact h
    · rw [hrep t ht x hx]
      simp only [liftPol, liftSwirl, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hR2, hP2, hZ2]
      ring
    · rw [hrep t ht x hx]
      simp only [liftPol, liftSwirl, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hZ0, hZ1]
      linear_combination (Kaxi r₀ 0 (D.om t) (merid r₀ 0 x) 1) * hRr
        + (D.Gam t (merid r₀ 0 x) / cylR x) * hPr
  refine ⟨max MΓ Mv, fun τ hτ x ↦ ?_⟩
  by_cases hx : x ∈ offAxis
  · obtain ⟨ha, hb, hc⟩ := hoff τ hτ x hx
    obtain ⟨ha0, -, -⟩ := hoff 0 h0T x hx
    have hxp : 0 < cylR x := hx
    refine ⟨?_, ?_, ?_⟩
    · rw [ha, ha0]; exact (hMΓ τ hτ _).trans (le_max_left _ _)
    · rw [hb]; exact (hvi τ hτ _ (hhp x hx) 0).trans (le_max_right _ _)
    · rw [hc, abs_mul, abs_of_pos hxp]
      exact mul_le_mul_of_nonneg_right ((hvi τ hτ _ (hhp x hx) 1).trans (le_max_right _ _)) hxp.le
  · obtain ⟨h0, h1, -, -⟩ := (frame_orthonormal x).2.1 hx
    have hr0 : cylR x = 0 := le_antisymm (not_lt.mp hx) (Real.sqrt_nonneg _)
    refine ⟨?_, ?_, ?_⟩
    · simp only [angMom, h0, h1, zero_mul, sub_zero, abs_zero]
      exact hMΓ0.trans (le_max_left _ _)
    · have hcu : Continuous (uR3 D τ) := ((uR3_facts D).2 τ hτ).1.continuous
      have hcont : Continuous (fun z : R3 ↦ |uR3 D τ z 2|) := by fun_prop
      have hclosed : IsClosed {z : R3 | |uR3 D τ z 2| ≤ Mv} := isClosed_le hcont continuous_const
      have hseq : Tendsto (fun n : ℕ ↦ x + (1 / ((n : ℝ) + 1)) • e3 0) atTop (𝓝 x) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (e3 0)
        simpa using tendsto_const_nhds.add h
      have hmem : x ∈ {z : R3 | |uR3 D τ z 2| ≤ Mv} := by
        refine hclosed.mem_of_tendsto hseq (Eventually.of_forall fun n ↦ ?_)
        have hy : x + (1 / ((n : ℝ) + 1)) • e3 0 ∈ offAxis := by
          change 0 < cylR (x + (1 / ((n : ℝ) + 1)) • e3 0)
          unfold cylR
          simp only [PiLp.add_apply, PiLp.smul_apply, e3, PiLp.single_apply, smul_eq_mul, h0, h1]
          norm_num
          positivity
        obtain ⟨-, hb', -⟩ := hoff τ hτ _ hy
        change |uR3 D τ (x + (1 / ((n : ℝ) + 1)) • e3 0) 2| ≤ Mv
        rw [hb']
        exact hvi τ hτ _ (hhp _ hy) 0
      exact (le_trans hmem (le_max_right _ _))
    · rw [h0, h1, hr0]; simp

/-- A function continuous on an open set times a continuous function supported inside it is
continuous. -/
private theorem s_asm_6_aux_cmul {U : Set (ℝ × R3)} (hU : IsOpen U) (f g : ℝ × R3 → ℝ)
    (hf : ContinuousOn f U) (hg : Continuous g) (hgs : tsupport g ⊆ U) :
    Continuous (fun z ↦ f z * g z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ U
  · exact ((hf z hz).continuousAt (hU.mem_nhds hz)).mul hg.continuousAt
  · have hz' : z ∉ tsupport g := fun h ↦ hz (hgs h)
    have h0 : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz'
    have h1 : (fun _ : ℝ × R3 ↦ (0 : ℝ)) =ᶠ[𝓝 z] fun w ↦ f w * g w := by
      filter_upwards [h0] with w hw
      simp [hw]
    exact continuousAt_const.congr h1

/-- A function continuous on an open set times a continuous, compactly supported function supported
inside it is integrable. -/
private theorem s_asm_6_aux_integrable {U : Set (ℝ × R3)} (hU : IsOpen U) (f g : ℝ × R3 → ℝ)
    (hf : ContinuousOn f U) (hg : Continuous g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ U) :
    Integrable (fun z ↦ f z * g z) := by
  refine (s_asm_6_aux_cmul hU f g hf hg hgs).integrable_of_hasCompactSupport ?_
  exact (hgc.mul_left : HasCompactSupport (f * g))

/-- At a positive time the time derivative is the joint derivative in the direction `(1, 0)`. -/
private theorem s_asm_6_aux_pdt (g : ℝ → R3 → ℝ) (t : ℝ) (x : R3) (ht : 0 < t)
    (hg : DifferentiableAt ℝ (fun z : ℝ × R3 ↦ g z.1 z.2) (t, x)) :
    pdt3 g t x = fderiv ℝ (fun z : ℝ × R3 ↦ g z.1 z.2) (t, x) ((1 : ℝ), (0 : R3)) := by
  have hc : HasDerivAt (fun τ : ℝ ↦ ((τ, x) : ℝ × R3)) ((1 : ℝ), (0 : R3)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h := hg.hasFDerivAt.comp_hasDerivAt t hc
  have h' : HasDerivAt (fun τ ↦ g τ x)
      (fderiv ℝ (fun z : ℝ × R3 ↦ g z.1 z.2) (t, x) ((1 : ℝ), (0 : R3))) t := h
  unfold pdt3
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht), h'.deriv]

/-- The spatial partial derivative `∂_j` is the joint derivative in the direction `(0, e_j)`. -/
private theorem s_asm_6_aux_pdx (g : ℝ → R3 → ℝ) (t : ℝ) (x : R3) (j : Fin 3)
    (hg : DifferentiableAt ℝ (fun z : ℝ × R3 ↦ g z.1 z.2) (t, x)) :
    pd3 j (g t) x = fderiv ℝ (fun z : ℝ × R3 ↦ g z.1 z.2) (t, x) ((0 : ℝ), e3 j) := by
  have hc : HasFDerivAt (fun y : R3 ↦ ((t, y) : ℝ × R3)) (ContinuousLinearMap.inr ℝ ℝ R3) x :=
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have h := hg.hasFDerivAt.comp x hc
  have h' : HasFDerivAt (g t) ((fderiv ℝ (fun z : ℝ × R3 ↦ g z.1 z.2) (t, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ R3)) x := h
  unfold pd3
  rw [h'.fderiv]
  rfl

/-- For a smooth test function, the time and space partial derivatives are joint derivatives in the
coordinate directions. -/
private theorem s_asm_6_aux_test (φ : ℝ × R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (t : ℝ)
    (x : R3) (j : Fin 3) :
    deriv (fun τ ↦ φ (τ, x)) t = fderiv ℝ φ (t, x) ((1 : ℝ), (0 : R3)) ∧
    pd3 j (fun y ↦ φ (t, y)) x = fderiv ℝ φ (t, x) ((0 : ℝ), e3 j) := by
  have hd := (hφ.differentiable (by norm_cast)).differentiableAt.hasFDerivAt (x := (t, x))
  exact ⟨(hd.comp_hasDerivAt t (hasFDerivAt_prodMk_left t x).hasDerivAt).deriv,
    DFunLike.congr_fun (hd.comp x (hasFDerivAt_prodMk_right t x)).fderiv (e3 j)⟩

/-- If `h` vanishes wherever `g` does, the support of `h` lies in that of `g`, and `h` has compact
support when `g` has. -/
private theorem s_asm_6_aux_supp {E' F' : Type*} [Zero E'] [Zero F']
    (g : ℝ × R3 → E') (h : ℝ × R3 → F') (h0 : ∀ z, g z = 0 → h z = 0) :
    tsupport h ⊆ tsupport g ∧ (HasCompactSupport g → HasCompactSupport h) := by
  have hs : Function.support h ⊆ Function.support g := fun z hz hg ↦ hz (h0 z hg)
  exact ⟨closure_mono hs, fun hc ↦ hc.mono hs⟩

/-- A smooth classical solution satisfies the weak Euler identity against every smooth, compactly
supported, divergence-free test field on `(0, T') × R^3`. The pressure term integrates away. -/
private theorem s_asm_6_aux_weak (Tst T' : ℝ) (hT' : T' ≤ Tst)
    (p : ℝ → R3 → ℝ) (u f : ℝ → R3 → R3)
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ u z.1 z.2) (Ico 0 Tst ×ˢ univ))
    (hp : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ p z.1 z.2) (Ico 0 Tst ×ˢ univ))
    (hdiv : ∀ t ∈ Ico 0 Tst, ∀ x, div3 (u t) x = 0)
    (hequ : ∀ t ∈ Ico 0 Tst, ∀ x, ∀ i : Fin 3,
      pdt3 (fun τ y ↦ (u τ y) i) t x + advect3 (u t) (fun y ↦ (u t y) i) x +
        pd3 i (p t) x = (f t x) i)
    (φ : ℝ × R3 → R3) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo 0 T' ×ˢ univ)
    (hφdiv : ∀ z : ℝ × R3, div3 (fun y ↦ φ (z.1, y)) z.2 = 0) :
    ∫ z : ℝ × R3, ∑ i : Fin 3,
      ( (u z.1 z.2) i * deriv (fun τ ↦ (φ (τ, z.2)) i) z.1
        + ∑ j : Fin 3, (u z.1 z.2) i * (u z.1 z.2) j * pd3 j (fun y ↦ (φ (z.1, y)) i) z.2
        + (f z.1 z.2) i * (φ z) i ) = 0 := by
  have hHaar : (volume : Measure (ℝ × R3)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set U : Set (ℝ × R3) := Ioo 0 Tst ×ˢ univ
  have hUo : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hUS : U ⊆ Ico 0 Tst ×ˢ univ := prod_mono Ioo_subset_Ico_self subset_rfl
  set ui : Fin 3 → ℝ × R3 → ℝ := fun i z ↦ u z.1 z.2 i with huidef
  set φi : Fin 3 → ℝ × R3 → ℝ := fun i z ↦ φ z i with hφidef
  set P : ℝ × R3 → ℝ := fun z ↦ p z.1 z.2
  set fi : Fin 3 → ℝ × R3 → ℝ := fun i z ↦ f z.1 z.2 i with hfidef
  set v0 : ℝ × R3 := ((1 : ℝ), (0 : R3))
  set vx : Fin 3 → ℝ × R3 := fun j ↦ ((0 : ℝ), e3 j)
  have hφi_sm : ∀ i, ContDiff ℝ ∞ (φi i) := fun i ↦ contDiff_euclidean.1 hφ i
  have hφi_d : ∀ i, Differentiable ℝ (φi i) := fun i ↦ (hφi_sm i).differentiable (by norm_cast)
  have hui_sm : ∀ i, ContDiffOn ℝ ∞ (ui i) U := fun i ↦ (contDiffOn_euclidean.1 hu i).mono hUS
  have hui_d : ∀ i, DifferentiableOn ℝ (ui i) U :=
    fun i ↦ (hui_sm i).differentiableOn (by norm_cast)
  have hui_c : ∀ i, ContinuousOn (ui i) U := fun i ↦ (hui_sm i).continuousOn
  have hP_sm : ContDiffOn ℝ ∞ P U := hp.mono hUS
  have hP_d : DifferentiableOn ℝ P U := hP_sm.differentiableOn (by norm_cast)
  have hDui_c : ∀ i (w : ℝ × R3), ContinuousOn (fun z ↦ fderiv ℝ (ui i) z w) U := fun i w ↦
    ((hui_sm i).continuousOn_fderiv_of_isOpen hUo (by norm_cast)).clm_apply continuousOn_const
  have hDP_c : ∀ (w : ℝ × R3), ContinuousOn (fun z ↦ fderiv ℝ P z w) U := fun w ↦
    (hP_sm.continuousOn_fderiv_of_isOpen hUo (by norm_cast)).clm_apply continuousOn_const
  have hφU : tsupport φ ⊆ U := hφs.trans (prod_mono (Ioo_subset_Ioo le_rfl hT') subset_rfl)
  have hφi_s : ∀ i, tsupport (φi i) ⊆ U ∧ HasCompactSupport (φi i) := fun i ↦ by
    have h := s_asm_6_aux_supp φ (φi i) (fun z hz ↦ by simp [hφidef, hz])
    exact ⟨h.1.trans hφU, h.2 hφc⟩
  have hDφi : ∀ i (w : ℝ × R3), Continuous (fun z ↦ fderiv ℝ (φi i) z w) ∧
      tsupport (fun z ↦ fderiv ℝ (φi i) z w) ⊆ U ∧
      HasCompactSupport (fun z ↦ fderiv ℝ (φi i) z w) := by
    intro i w
    have hc : Continuous (fun z ↦ fderiv ℝ (φi i) z w) :=
      ((hφi_sm i).continuous_fderiv (by norm_cast)).clm_apply continuous_const
    have h := s_asm_6_aux_supp (fderiv ℝ (φi i)) (fun z ↦ fderiv ℝ (φi i) z w)
      (fun z hz ↦ by simp [hz])
    have h2 : tsupport (fun z ↦ fderiv ℝ (φi i) z w) ⊆ tsupport (φi i) :=
      tsupport_fderiv_apply_subset ℝ w
    exact ⟨hc, h2.trans (hφi_s i).1, h.2 ((hφi_s i).2.fderiv ℝ)⟩
  have hin : ∀ i z, φi i z ≠ 0 → z ∈ U := fun i z hz ↦ (hφi_s i).1 (subset_tsupport _ hz)
  have hpdt_eq : ∀ i, (fun z : ℝ × R3 ↦ pdt3 (fun τ y ↦ u τ y i) z.1 z.2 * φi i z) =
      fun z ↦ fderiv ℝ (ui i) z v0 * φi i z := by
    intro i; funext z
    by_cases hz : φi i z = 0
    · simp [hz]
    · have hzU := hin i z hz
      have hd : DifferentiableAt ℝ (ui i) z := (hui_d i).differentiableAt (hUo.mem_nhds hzU)
      rw [s_asm_6_aux_pdt (fun τ y ↦ u τ y i) z.1 z.2 hzU.1.1 hd]
  have hadv_pt : ∀ i (z : ℝ × R3), φi i z ≠ 0 → advect3 (u z.1) (fun y ↦ u z.1 y i) z.2 =
      ∑ j : Fin 3, ui j z * fderiv ℝ (ui i) z (vx j) := by
    intro i z hz
    have hzU := hin i z hz
    have hd : DifferentiableAt ℝ (ui i) z := (hui_d i).differentiableAt (hUo.mem_nhds hzU)
    simp only [advect3, huidef]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [s_asm_6_aux_pdx (fun τ y ↦ u τ y i) z.1 z.2 j hd]
  have hadv_eq : ∀ i, (fun z : ℝ × R3 ↦ advect3 (u z.1) (fun y ↦ u z.1 y i) z.2 * φi i z) =
      fun z ↦ (∑ j : Fin 3, ui j z * fderiv ℝ (ui i) z (vx j)) * φi i z := by grind
  have hp_eq : ∀ i, (fun z : ℝ × R3 ↦ pd3 i (p z.1) z.2 * φi i z) = fun z ↦
      fderiv ℝ P z (vx i) * φi i z := by
    intro i; funext z
    by_cases hz : φi i z = 0
    · simp [hz]
    · have hzU := hin i z hz
      have hd : DifferentiableAt ℝ P z := hP_d.differentiableAt (hUo.mem_nhds hzU)
      rw [s_asm_6_aux_pdx p z.1 z.2 i hd]
  have hIpdt : ∀ i, Integrable (fun z : ℝ × R3 ↦ pdt3 (fun τ y ↦ u τ y i) z.1 z.2 * φi i z) :=
    fun i ↦ by
    rw [hpdt_eq i]
    exact s_asm_6_aux_integrable hUo _ _ (hDui_c i v0) (hφi_sm i).continuous (hφi_s i).2 (hφi_s i).1
  have hIadvj : ∀ i j, Integrable (fun z : ℝ × R3 ↦ (ui j z * fderiv ℝ (ui i) z (vx j)) * φi i z) :=
    fun i j ↦
    s_asm_6_aux_integrable hUo _ _ ((hui_c j).mul (hDui_c i (vx j))) (hφi_sm i).continuous
      (hφi_s i).2 (hφi_s i).1
  have hIadv : ∀ i, Integrable (fun z : ℝ × R3 ↦
      advect3 (u z.1) (fun y ↦ u z.1 y i) z.2 * φi i z) := fun i ↦ by
    rw [hadv_eq i]
    have : (fun z ↦ (∑ j : Fin 3, ui j z * fderiv ℝ (ui i) z (vx j)) * φi i z) =
        fun z ↦ ∑ j : Fin 3, (ui j z * fderiv ℝ (ui i) z (vx j)) * φi i z := by
      funext z; rw [Finset.sum_mul]
    rw [this]
    exact integrable_finsetSum _ fun j _ ↦ hIadvj i j
  have hIp : ∀ i, Integrable (fun z : ℝ × R3 ↦ pd3 i (p z.1) z.2 * φi i z) := fun i ↦ by
    rw [hp_eq i]
    exact s_asm_6_aux_integrable hUo _ _ (hDP_c (vx i)) (hφi_sm i).continuous
        (hφi_s i).2 (hφi_s i).1
  have hIt : ∀ i, Integrable (fun z ↦ ui i z * fderiv ℝ (φi i) z v0) := fun i ↦
    s_asm_6_aux_integrable hUo _ _ (hui_c i) (hDφi i v0).1 (hDφi i v0).2.2 (hDφi i v0).2.1
  have hIuu : ∀ i j, Integrable (fun z ↦ ui i z * ui j z * fderiv ℝ (φi i) z (vx j)) := fun i j ↦
    s_asm_6_aux_integrable hUo _ _ ((hui_c i).mul (hui_c j)) (hDφi i (vx j)).1 (hDφi i (vx j)).2.2
      (hDφi i (vx j)).2.1
  have hIdu : ∀ i j, Integrable (fun z ↦ ui i z * (fderiv ℝ (ui j) z (vx j) * φi i z)) :=
    fun i j ↦ by
    have : (fun z ↦ ui i z * (fderiv ℝ (ui j) z (vx j) * φi i z)) =
        fun z ↦ (ui i z * fderiv ℝ (ui j) z (vx j)) * φi i z := by funext z; ring
    rw [this]
    exact s_asm_6_aux_integrable hUo _ _ ((hui_c i).mul (hDui_c j (vx j))) (hφi_sm i).continuous
      (hφi_s i).2 (hφi_s i).1
  have hf_eq : ∀ i, (fun z ↦ fi i z * φi i z) = fun z : ℝ × R3 ↦
      pdt3 (fun τ y ↦ u τ y i) z.1 z.2 * φi i z + advect3 (u z.1) (fun y ↦ u z.1 y i) z.2 * φi i z +
        pd3 i (p z.1) z.2 * φi i z := by
    intro i; funext z
    by_cases hz : φi i z = 0
    · simp [hz]
    · have hzU := hin i z hz
      have heq := hequ z.1 (hUS hzU).1 z.2 i
      simp only [hfidef]
      rw [← heq]; ring
  have hIf : ∀ i, Integrable (fun z ↦ fi i z * φi i z) := fun i ↦ by
    rw [hf_eq i]; exact ((hIpdt i).add (hIadv i)).add (hIp i)
  have hA : ∀ i, ∫ z, pdt3 (fun τ y ↦ u τ y i) z.1 z.2 * φi i z = - ∫ z,
      ui i z * fderiv ℝ (φi i) z v0 := by
    intro i
    rw [hpdt_eq i]
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v0)
      (f := ui i) (g := φi i)
      (s_asm_6_aux_integrable hUo _ _ (hDui_c i v0) (hφi_sm i).continuous (hφi_s i).2 (hφi_s i).1)
      (hIt i)
      (s_asm_6_aux_integrable hUo _ _ (hui_c i) (hφi_sm i).continuous (hφi_s i).2 (hφi_s i).1)
      (fun z hz ↦ (hui_d i).differentiableAt (hUo.mem_nhds ((hφi_s i).1 hz)))
      (fun z _ ↦ hφi_d i z)
    linarith
  have hBj : ∀ i j, ∫ z, (ui j z * fderiv ℝ (ui i) z (vx j)) * φi i z =
      - ∫ z, ui i z * (fderiv ℝ (ui j) z (vx j) * φi i z + ui j z * fderiv ℝ (φi i) z (vx j)) := by
    intro i j
    set g : ℝ × R3 → ℝ := fun z ↦ ui j z * φi i z with hgdef
    have hg := fun z w ↦ Kit.fderiv_mul_of_tsupport_subset hUo (ui j) (φi i) (hui_d j) (hφi_d i)
        (hφi_s i).1 z w
    have h1 : (fun z : ℝ × R3 ↦ (ui j z * fderiv ℝ (ui i) z (vx j)) * φi i z) =
        fun z ↦ fderiv ℝ (ui i) z (vx j) * g z := by
      funext z; simp only [hgdef]; ring
    have h2 :
        (fun z ↦ ui i z * (fderiv ℝ (ui j) z (vx j) * φi i z + ui j z * fderiv ℝ (φi i) z (vx j))) =
        fun z ↦ ui i z * fderiv ℝ g z (vx j) := by
      funext z; rw [(hg z (vx j)).2]
    rw [h1, h2]
    have hgs : tsupport g ⊆ U ∧ HasCompactSupport g := by
      have h := s_asm_6_aux_supp (φi i) g (fun z hz ↦ by simp [hgdef, hz])
      exact ⟨h.1.trans (hφi_s i).1, h.2 (hφi_s i).2⟩
    have hI1 : Integrable (fun z ↦ fderiv ℝ (ui i) z (vx j) * g z) := by
      have : (fun z ↦ fderiv ℝ (ui i) z (vx j) * g z) = fun z ↦
          (ui j z * fderiv ℝ (ui i) z (vx j)) * φi i z := by
        funext z; simp only [hgdef]; ring
      rw [this]; exact hIadvj i j
    have hI2 : Integrable (fun z ↦ ui i z * fderiv ℝ g z (vx j)) := by
      have : (fun z ↦ ui i z * fderiv ℝ g z (vx j)) =
          fun z ↦ ui i z * (fderiv ℝ (ui j) z (vx j) * φi i z) +
            ui i z * ui j z * fderiv ℝ (φi i) z (vx j) := by
        funext z; rw [(hg z (vx j)).2]; ring
      rw [this]
      exact (hIdu i j).add (hIuu i j)
    have hI3 : Integrable (fun z ↦ ui i z * g z) := by
      have : (fun z ↦ ui i z * g z) = fun z ↦ (ui i z * ui j z) * φi i z := by
        funext z; simp only [hgdef]; ring
      rw [this]
      exact s_asm_6_aux_integrable hUo _ _ ((hui_c i).mul (hui_c j)) (hφi_sm i).continuous
        (hφi_s i).2 (hφi_s i).1
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := vx j)
      (f := ui i) (g := g) hI1 hI2 hI3
      (fun z hz ↦ (hui_d i).differentiableAt (hUo.mem_nhds (hgs.1 hz)))
      (fun z _ ↦ (hg z (vx j)).1)
    linarith
  have hdivz : ∀ i z, ∑ j : Fin 3, ui i z * (fderiv ℝ (ui j) z (vx j) * φi i z) = 0 := by
    intro i z
    by_cases hz : φi i z = 0
    · simp [hz]
    · have hzU := hin i z hz
      have hd : ∀ j, DifferentiableAt ℝ (ui j) z :=
        fun j ↦ (hui_d j).differentiableAt (hUo.mem_nhds hzU)
      have h0 := hdiv z.1 (hUS hzU).1 z.2
      simp only [div3] at h0
      have h0' : ∑ j : Fin 3, fderiv ℝ (ui j) z (vx j) = 0 := by
        rw [← h0]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [s_asm_6_aux_pdx (fun τ y ↦ u τ y j) z.1 z.2 j (hd j)]
      have : ∑ j : Fin 3, ui i z * (fderiv ℝ (ui j) z (vx j) * φi i z) =
          ui i z * φi i z * ∑ j : Fin 3, fderiv ℝ (ui j) z (vx j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [this, h0', mul_zero]
  have hB : ∀ i, ∫ z, advect3 (u z.1) (fun y ↦ u z.1 y i) z.2 * φi i z =
      - ∫ z, ∑ j : Fin 3, ui i z * ui j z * fderiv ℝ (φi i) z (vx j) := by
    intro i
    rw [hadv_eq i]
    have e0 : (fun z ↦ (∑ j : Fin 3, ui j z * fderiv ℝ (ui i) z (vx j)) * φi i z) =
        fun z ↦ ∑ j : Fin 3, (ui j z * fderiv ℝ (ui i) z (vx j)) * φi i z := by
      funext z; rw [Finset.sum_mul]
    rw [e0, integral_finsetSum _ (fun j _ ↦ hIadvj i j)]
    rw [Finset.sum_congr rfl fun j _ ↦ hBj i j]
    have e1 : ∀ j : Fin 3, ∫ z,
        ui i z * (fderiv ℝ (ui j) z (vx j) * φi i z + ui j z * fderiv ℝ (φi i) z (vx j)) =
        (∫ z, ui i z * (fderiv ℝ (ui j) z (vx j) * φi i z)) + ∫ z,
          ui i z * ui j z * fderiv ℝ (φi i) z (vx j) := by
      intro j
      rw [← integral_add (hIdu i j) (hIuu i j)]
      congr 1; funext z; ring
    simp only [e1, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    rw [← integral_finsetSum _ (fun j _ ↦ hIdu i j), ← integral_finsetSum _ (fun j _ ↦ hIuu i j)]
    simp only [hdivz, integral_zero, zero_add]
  have hC : ∑ i : Fin 3, ∫ z, pd3 i (p z.1) z.2 * φi i z = 0 := by
    have hi : ∀ i : Fin 3, ∫ z, pd3 i (p z.1) z.2 * φi i z = - ∫ z,
        P z * fderiv ℝ (φi i) z (vx i) := by
      intro i
      rw [hp_eq i]
      have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := vx i)
        (f := P) (g := φi i)
        (s_asm_6_aux_integrable hUo _ _ (hDP_c (vx i)) (hφi_sm i).continuous
          (hφi_s i).2 (hφi_s i).1)
        (s_asm_6_aux_integrable hUo _ _ hP_sm.continuousOn (hDφi i (vx i)).1 (hDφi i (vx i)).2.2
          (hDφi i (vx i)).2.1)
        (s_asm_6_aux_integrable hUo _ _ hP_sm.continuousOn (hφi_sm i).continuous
          (hφi_s i).2 (hφi_s i).1)
        (fun z hz ↦ hP_d.differentiableAt (hUo.mem_nhds ((hφi_s i).1 hz)))
        (fun z _ ↦ hφi_d i z)
      linarith
    have hI : ∀ i : Fin 3, Integrable (fun z ↦ P z * fderiv ℝ (φi i) z (vx i)) := fun i ↦
      s_asm_6_aux_integrable hUo _ _ hP_sm.continuousOn (hDφi i (vx i)).1 (hDφi i (vx i)).2.2
        (hDφi i (vx i)).2.1
    have hdz : ∀ z, ∑ i : Fin 3, P z * fderiv ℝ (φi i) z (vx i) = 0 := by
      intro z
      have h0 := hφdiv z
      simp only [div3] at h0
      rw [← Finset.mul_sum]
      have : ∑ i : Fin 3, fderiv ℝ (φi i) z (vx i) = 0 := by
        rw [← h0]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(s_asm_6_aux_test (φi i) (hφi_sm i) z.1 z.2 i).2]
      rw [this, mul_zero]
    simp only [hi, Finset.sum_neg_distrib]
    rw [← integral_finsetSum _ (fun i _ ↦ hI i)]
    simp only [hdz, integral_zero, neg_zero]
  have hsumI : ∀ i, (∫ z, pdt3 (fun τ y ↦ u τ y i) z.1 z.2 * φi i z) +
      (∫ z, advect3 (u z.1) (fun y ↦ u z.1 y i) z.2 * φi i z) + (∫ z, pd3 i (p z.1) z.2 * φi i z) =
      ∫ z, fi i z * φi i z := by
    intro i
    have h12 : Integrable (fun z : ℝ × R3 ↦ pdt3 (fun τ y ↦ u τ y i) z.1 z.2 * φi i z +
        advect3 (u z.1) (fun y ↦ u z.1 y i) z.2 * φi i z) := (hIpdt i).add (hIadv i)
    rw [hf_eq i, integral_add h12 (hIp i), integral_add (hIpdt i) (hIadv i)]
  have hF : ∀ i, ∫ z, (ui i z * fderiv ℝ (φi i) z v0 + ∑ j : Fin 3,
      ui i z * ui j z * fderiv ℝ (φi i) z (vx j) +
      fi i z * φi i z) = ∫ z, pd3 i (p z.1) z.2 * φi i z := by
    intro i
    have hIs : Integrable (fun z ↦ ∑ j : Fin 3, ui i z * ui j z * fderiv ℝ (φi i) z (vx j)) :=
      integrable_finsetSum _ fun j _ ↦ hIuu i j
    have h12 : Integrable (fun z ↦ ui i z * fderiv ℝ (φi i) z v0 +
        ∑ j : Fin 3, ui i z * ui j z * fderiv ℝ (φi i) z (vx j)) := (hIt i).add hIs
    rw [integral_add h12 (hIf i), integral_add (hIt i) hIs]
    linarith [hA i, hB i, hsumI i]
  have ht1 : ∀ i (z : ℝ × R3), deriv (fun τ ↦ (φ (τ, z.2)) i) z.1 = fderiv ℝ (φi i) z v0 :=
    fun i z ↦
    (s_asm_6_aux_test (φi i) (hφi_sm i) z.1 z.2 0).1
  have ht2 : ∀ i j (z : ℝ × R3), pd3 j (fun y ↦ (φ (z.1, y)) i) z.2 = fderiv ℝ (φi i) z (vx j) :=
    fun i j z ↦
    (s_asm_6_aux_test (φi i) (hφi_sm i) z.1 z.2 j).2
  have hint_eq : (fun z : ℝ × R3 ↦ ∑ i : Fin 3,
      ( (u z.1 z.2) i * deriv (fun τ ↦ (φ (τ, z.2)) i) z.1
        + ∑ j : Fin 3, (u z.1 z.2) i * (u z.1 z.2) j * pd3 j (fun y ↦ (φ (z.1, y)) i) z.2
        + (f z.1 z.2) i * (φ z) i )) =
      fun z ↦ ∑ i : Fin 3, (ui i z * fderiv ℝ (φi i) z v0 +
        ∑ j : Fin 3, ui i z * ui j z * fderiv ℝ (φi i) z (vx j) + fi i z * φi i z) := by cas
  have hFint : ∀ i, Integrable (fun z ↦ ui i z * fderiv ℝ (φi i) z v0 +
      ∑ j : Fin 3, ui i z * ui j z * fderiv ℝ (φi i) z (vx j) + fi i z * φi i z) := fun i ↦
    ((hIt i).add (integrable_finsetSum _ fun j _ ↦ hIuu i j)).add (hIf i)
  rw [hint_eq, integral_finsetSum _ (fun i _ ↦ hFint i)]
  simp only [hF]
  exact hC

/-- A field smooth on `[a, b] × R^3` and supported in a fixed ball has a uniform bound on its values
and its spatial derivative. -/
private theorem s_asm_6_aux_unif (a b ρ : ℝ) (hab : a < b) (H : ℝ → R3 → R3)
    (hH : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ H z.1 z.2) (Icc a b ×ˢ univ))
    (hρ : ∀ t ∈ Icc a b, tsupport (H t) ⊆ closedBall (0 : R3) ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, (∀ x, ‖H t x‖ ≤ M) ∧ (∀ x, ‖fderiv ℝ (H t) x‖ ≤ M) := by
  set S : Set (ℝ × R3) := Icc a b ×ˢ univ
  have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hK : IsCompact (Icc a b ×ˢ closedBall (0 : R3) ρ) :=
    isCompact_Icc.prod (isCompact_closedBall 0 ρ)
  have hKS : Icc a b ×ˢ closedBall (0 : R3) ρ ⊆ S := prod_mono subset_rfl (subset_univ _)
  have hc0 : ContinuousOn (fun z : ℝ × R3 ↦ H z.1 z.2) (Icc a b ×ˢ closedBall (0 : R3) ρ) :=
    hH.continuousOn.mono hKS
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hc0
  have hc1 : ContinuousOn (fun z ↦ fderivWithin ℝ (fun z : ℝ × R3 ↦ H z.1 z.2) S z)
      (Icc a b ×ˢ closedBall (0 : R3) ρ) :=
    (hH.continuousOn_fderivWithin hSu (by norm_cast)).mono hKS
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hc1
  have hslice : ∀ t ∈ Icc a b, ∀ x, HasFDerivAt (H t)
      ((fderivWithin ℝ (fun z : ℝ × R3 ↦ H z.1 z.2) S (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ R3)) x := by
    intro t ht x
    have hd : DifferentiableWithinAt ℝ (fun z : ℝ × R3 ↦ H z.1 z.2) S (t, x) :=
      (hH (t, x) ⟨ht, mem_univ _⟩).differentiableWithinAt (by norm_cast)
    have h2 : HasFDerivWithinAt (fun y : R3 ↦ ((t, y) : ℝ × R3))
        (ContinuousLinearMap.inr ℝ ℝ R3) univ x :=
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
    have h3 := hd.hasFDerivWithinAt.comp x h2 (fun y _ ↦ ⟨ht, mem_univ _⟩)
    exact hasFDerivWithinAt_univ.1 h3
  refine ⟨max (max M₀ M₁) 0, le_max_right _ _, fun t ht ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · by_cases hx : x ∈ closedBall (0 : R3) ρ
    · exact (hM₀ (t, x) ⟨ht, hx⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    · have h0 : H t x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hρ t ht h))
      rw [h0, norm_zero]; exact le_max_right _ _
  · by_cases hx : x ∈ closedBall (0 : R3) ρ
    · rw [(hslice t ht x).fderiv]
      have hL := hM₁ (t, x) ⟨ht, hx⟩
      refine (ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hL) fun v ↦ ?_).trans
        ((le_max_right _ _).trans (le_max_left _ _))
      rw [ContinuousLinearMap.comp_apply]
      refine ((fderivWithin ℝ (fun z : ℝ × R3 ↦ H z.1 z.2) S (t, x)).le_opNorm _).trans ?_
      have hv : ‖(ContinuousLinearMap.inr ℝ ℝ R3) v‖ ≤ ‖v‖ := by norm_num
      exact mul_le_mul hL hv (norm_nonneg _) ((norm_nonneg _).trans hL)
    · have hx' : x ∉ tsupport (H t) := fun h ↦ hx (hρ t ht h)
      rw [fderiv_of_notMem_tsupport ℝ hx', norm_zero]; exact le_max_right _ _

/-- Fields bounded by `A / (1 + |x|)^2` have `L²` norms bounded by one finite constant. -/
private theorem s_asm_6_aux_decayL2 (A : ℝ) : ∃ B : ℝ≥0∞, B < ⊤ ∧
    ∀ g : R3 → R3, AEStronglyMeasurable g volume → (∀ x, ‖g x‖ ≤ A / (1 + ‖x‖) ^ 2) →
      eLpNorm g 2 volume ≤ B := by
  set b : R3 → ℝ := fun x ↦ A / (1 + ‖x‖) ^ 2 with hbdef
  have hbc : Continuous b := by
    refine continuous_const.div (by fun_prop) fun x ↦ ?_
    have : 0 < 1 + ‖x‖ := by positivity
    positivity
  have hsq : Integrable (fun x : R3 ↦ (b x) ^ 2) volume := by
    have h4 : (Module.finrank ℝ R3 : ℝ) < 4 := by norm_num
    have hI := (integrable_one_add_norm (E := R3) (μ := volume) h4).const_mul (A ^ 2)
    refine hI.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpos : 0 < 1 + ‖x‖ := by positivity
    simp only [hbdef]
    rw [div_pow, ← pow_mul, Real.rpow_neg hpos.le, show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
    rw [div_eq_mul_inv]
  have hmem : MemLp b 2 volume := (memLp_two_iff_integrable_sq hbc.aestronglyMeasurable).2 hsq
  exact ⟨eLpNorm b 2 volume, hmem.eLpNorm_lt_top, fun g hgm hg ↦ eLpNorm_mono_real hgm hg⟩

/-- The designed flow lies in the Lipschitz class `InLipschitzClass3` on `[0, T']` for every
`0 < T' < T`. -/
theorem designed_lipschitz3 {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0))
    {F₁ F₂ : ℝ × R2 → ℝ} (p : ℝ → R3 → ℝ)
    (hsol : ClassicalEuler D.T (uR3 D) (fR3 D F₁ F₂) p) :
    ∀ T' < D.T, 0 < T' → InLipschitzClass3 T' (uR3 D) (fR3 D F₁ F₂) := by
  intro T' hT'lt hT'pos
  have hP : PotentialTheoryR3 := Lit3.potential_theory_R3
  have hU := uR3_facts D
  have hR : D.R₀ < r₀ := by linarith [D.R₀_lt, D.R₀_pos]
  have hIcc : Icc 0 T' ⊆ Ico 0 D.T := Icc_subset_Ico_right hT'lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ContDiffOn ℝ 1 (fun z : ℝ × R3 ↦ uR3 D z.1 z.2) (Icc 0 T' ×ˢ univ) :=
      (hU.1.mono (prod_mono hIcc subset_rfl)).of_le (by norm_cast)
    exact h1.locallyLipschitzOn ((convex_Icc 0 T').prod convex_univ)
  · set ρ : ℝ := |(0 : ℝ)| + r₀ + 2 * D.R₀
    set ξ : ℝ → R3 → R3 := fun t ↦ liftAzim r₀ 0 (D.om t)
    set s : ℝ → R3 → R3 := fun t ↦ liftSwirl r₀ 0 (D.Gam t)
    have hu_eq : ∀ t, uR3 D t = biotSavart3 (ξ t) + s t := fun t ↦ by rfl
    have hLSom := fun t (ht : t ∈ Ico 0 D.T) ↦ lift_support r₀ 0 D.R₀ hR (D.om t) (D.supp_om t ht)
    have hLSGam := fun t (ht : t ∈ Ico 0 D.T) ↦
        lift_support r₀ 0 D.R₀ hR (D.Gam t) (D.supp_Gam t ht)
    have hξsupp : ∀ t ∈ Ico 0 D.T, tsupport (ξ t) ⊆ closedBall (0 : R3) ρ := fun t ht ↦
      (hLSom t ht).2.2.1.trans (hLSom t ht).2.2.2.2.2.2
    have hssupp : ∀ t ∈ Ico 0 D.T, tsupport (s t) ⊆ closedBall (0 : R3) ρ := fun t ht ↦
      (hLSGam t ht).2.2.2.1.trans (hLSGam t ht).2.2.2.2.2.2
    have hISS : ∀ (G : ℝ → R2 → ℝ),
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Ico 0 D.T ×ˢ univ) →
        (∀ t ∈ Ico 0 D.T, tsupport (G t) ⊆ closedBall (0 : R2) D.R₀) →
        ∀ t ∈ Ico 0 D.T, IsSmoothSupportedIn (closedBall (0 : R2) D.R₀) (G t) := by
      intro G hG hs t ht
      refine ⟨hG.comp_contDiff (contDiff_const.prodMk contDiff_id)
          (fun y ↦ ⟨ht, mem_univ y⟩), ?_, hs t ht⟩
      exact (isCompact_closedBall (0 : R2) D.R₀).of_isClosed_subset (isClosed_tsupport _) (hs t ht)
    have hξsm : ∀ t ∈ Ico 0 D.T, ContDiff ℝ ∞ (ξ t) ∧ HasCompactSupport (ξ t) := fun t ht ↦
      ⟨(lift_contDiff r₀ 0 D.R₀ hR (D.om t) (hISS D.om D.smooth_om D.supp_om t ht)).2.2.1,
        (lift_contDiff r₀ 0 D.R₀ hR (D.om t) (hISS D.om D.smooth_om D.supp_om t ht)).2.2.2.1⟩
    have hssm : ∀ t ∈ Ico 0 D.T, ContDiff ℝ ∞ (s t) ∧ HasCompactSupport (s t) := fun t ht ↦
      ⟨(lift_contDiff r₀ 0 D.R₀ hR (D.Gam t) (hISS D.Gam D.smooth_Gam D.supp_Gam t ht)).2.2.2.2.1,
        (lift_contDiff r₀ 0 D.R₀ hR (D.Gam t) (hISS D.Gam D.smooth_Gam D.supp_Gam t ht)).2.2.2.2.2⟩
    have hξj : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ ξ z.1 z.2) (Icc 0 T' ×ˢ univ) :=
      (lift_contDiffOn_param r₀ 0 D.R₀ D.T hR D.om D.smooth_om D.supp_om).2.1.mono
        (prod_mono hIcc subset_rfl)
    have hsj : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ s z.1 z.2) (Icc 0 T' ×ˢ univ) :=
      (lift_contDiffOn_param r₀ 0 D.R₀ D.T hR D.Gam D.smooth_Gam D.supp_Gam).2.2.mono
        (prod_mono hIcc subset_rfl)
    obtain ⟨Mξ, hMξ0, hMξ⟩ := s_asm_6_aux_unif 0 T' ρ hT'pos ξ hξj (fun t ht ↦ hξsupp t (hIcc ht))
    obtain ⟨Ms, hMs0, hMs⟩ := s_asm_6_aux_unif 0 T' ρ hT'pos s hsj (fun t ht ↦ hssupp t (hIcc ht))
    obtain ⟨C, hC0, hC⟩ := biotSavart3_decay hP ρ
    have hBS : ∀ t ∈ Icc 0 T', (∀ x, ‖biotSavart3 (ξ t) x‖ ≤ C * Mξ / (1 + ‖x‖) ^ 2) ∧
        ∀ x, ‖fderiv ℝ (biotSavart3 (ξ t)) x‖ ≤ C * Mξ / (1 + ‖x‖) ^ 3 := by
      intro t ht
      have h := hC (ξ t) (hξsm t (hIcc ht)).1 (hξsupp t (hIcc ht)) Mξ (hMξ t ht).1
      exact ⟨h.1, h.2 (hMξ t ht).2⟩
    obtain ⟨B, hBtop, hB⟩ := s_asm_6_aux_decayL2 (C * Mξ)
    set Vs : ℝ≥0∞ :=
      ENNReal.ofReal (Ms * (volume (Metric.closedBall (0 : R3) ρ)).toReal ^ (1 / (2 : ℝ)))
    refine ⟨max (C * Mξ + Ms) (B + Vs).toReal, fun t ht ↦ ⟨(hU.2 t (hIcc ht)).2.2.1, ?_, ?_⟩⟩
    · have hm1 : AEStronglyMeasurable (biotSavart3 (ξ t)) volume :=
        ((biotSavart3_contDiff hP (ξ t) (hξsm t (hIcc ht)).1
          (hξsm t (hIcc ht)).2).2.continuous).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (s t) volume :=
        (hssm t (hIcc ht)).1.continuous.aestronglyMeasurable
      have h1 : eLpNorm (biotSavart3 (ξ t)) 2 volume ≤ B := hB _ hm1 (hBS t ht).1
      have h2 : eLpNorm (s t) 2 volume ≤ Vs :=
        Kit.eLpNorm_two_le_of_norm_le (s t) Ms ρ hMs0 (hMs t ht).1
        (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hssupp t (hIcc ht) h))) hm2
      have hadd : eLpNorm (uR3 D t) 2 volume ≤ B + Vs := by
        rw [hu_eq t]
        exact (eLpNorm_add_le (by norm_num)).trans (add_le_add h1 h2)
      have hne : B + Vs ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hBtop.ne, ENNReal.ofReal_ne_top⟩
      exact (ENNReal.toReal_mono hne hadd).trans (le_max_right _ _)
    · intro x
      have hd1 : DifferentiableAt ℝ (biotSavart3 (ξ t)) x :=
        ((biotSavart3_contDiff hP (ξ t) (hξsm t (hIcc ht)).1 (hξsm t (hIcc ht)).2).2.differentiable
          (by norm_cast)).differentiableAt
      have hd2 : DifferentiableAt ℝ (s t) x :=
        ((hssm t (hIcc ht)).1.differentiable (by norm_cast)).differentiableAt
      rw [hu_eq t, fderiv_add hd1 hd2]
      have hx1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg x])
      calc ‖fderiv ℝ (biotSavart3 (ξ t)) x + fderiv ℝ (s t) x‖
          ≤ ‖fderiv ℝ (biotSavart3 (ξ t)) x‖ + ‖fderiv ℝ (s t) x‖ := norm_add_le _ _
        _ ≤ C * Mξ / (1 + ‖x‖) ^ 3 + Ms := add_le_add ((hBS t ht).2 x) ((hMs t ht).2 x)
        _ ≤ C * Mξ + Ms := by
            gcongr
            exact div_le_self (by positivity) hx1
        _ ≤ max (C * Mξ + Ms) (B + Vs).toReal := le_max_left _ _
  · intro t ht
    exact Filter.Eventually.of_forall ((hU.2 t (hIcc ht)).2.1)
  · intro φ hφ hφc hφs hφdiv
    exact s_asm_6_aux_weak D.T T' hT'lt.le p (uR3 D) (fR3 D F₁ F₂) hsol.smoothu
        hsol.smoothp hsol.divFree
      hsol.equ φ hφ hφc hφs hφdiv

end Ring3D
end EulerBlowup
