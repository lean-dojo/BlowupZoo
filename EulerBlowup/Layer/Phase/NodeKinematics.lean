/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic

public import EulerBlowup.Layer.Velocity.Packet
public import BoussinesqBlowup.Layer.TimeRates.Core.RecipeRows
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Calculus.TangentCone.Prod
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Node backgrounds and the kinematics of a ring layer

We define `NodeBackground`, a planar background read from a moving node `xc`, with the radius `rc`
of the node, the stretching rate `mu`, the effective buoyancy `kappaC = 2 Γ_c / r_c³`, the pumping
coefficient `gz` and the accumulated stretching `imu`, and `NodeBackground.WellFormed`, the
regularity a background must have. `NodeRecipeKin` records the kinematics of a ring layer: a
transported polynomial phase, the linear flow of the background, the two amplitude coefficients and
the propagator `Rhat` of the ring amplitude law given by `ampGenRing`. Under `KinBoundsHypRing` the
phase vanishes at the node (`X_apply_zero`), its wave vector is transported by the background
(`hasDerivWithinAt_xiN`) and its Taylor coefficients grow at most polynomially
(`exists_hnorm_Xt_homog_le`). Book chapter 14, "A wave on the ring" and "The reduced ring field",
and chapter 15, "Layers around a moving node", describe these objects.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring

namespace Layer

/-- A background read from a moving node: a planar `Layer.Background` (window, steering angle,
velocity, swirl and vorticity as functions of the offset from the node) together with the path `xc`
of the node. -/
structure NodeBackground (g : RingGeom) extends Layer.Background where
  /-- The path of the node the background is read from. -/
  xc : ℝ → R2

namespace NodeBackground

variable {g : RingGeom} (B : NodeBackground g)

/-- Distance of the node to the symmetry axis at time `t`. -/
@[expose] def rc (t : ℝ) : ℝ := g.rc B.xc t
/-- Stretching rate `μ = ṙ_c / r_c` of the node. -/
@[expose] def mu (t : ℝ) : ℝ := g.mu B.xc t
/-- Swirl of the background at the node. -/
@[expose] def GamC (t : ℝ) : ℝ := B.Th t 0
/-- Vorticity of the background at the node. -/
@[expose] def OmC (t : ℝ) : ℝ := B.Om t 0
/-- Effective buoyancy `κ_C = 2 Γ_c / r_c³` at the node. -/
@[expose] def kappaC (t : ℝ) : ℝ := 2 * B.GamC t / B.rc t ^ 3
/-- Gradient of the background vorticity at the node. -/
@[expose] def H (t : ℝ) : R2 := (pd 0 (B.Om t) 0) • e 0 + (pd 1 (B.Om t) 0) • e 1
/-- Pumping coefficient `g_z = 2 ∂_z Γ / r_c³`, from the axial slope of the swirl at the node. -/
@[expose] def gz (t : ℝ) : ℝ := 2 * (B.G t 0) / B.rc t ^ 3
/-- Accumulated stretching `∫_{tIn}^t μ`, which equals `log (r_c(t) / r_c(tIn))`. -/
@[expose] def imu (t : ℝ) : ℝ := ∫ s in B.tIn..t, B.mu s

/-- For a field jointly smooth on `[a, b] × V` with `V` open, each time slice has the spatial part
of the joint derivative as its derivative, and the spatial derivative is jointly smooth on
`[a, b] × V`. -/
theorem _root_.EulerBlowup.Kit.fderiv_slice_contDiffOn_open {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : ℝ → X → F) (a b : ℝ) (hab : a < b) (V : Set X) (hV : IsOpen V)
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × X ↦ g z.1 z.2) (Icc a b ×ˢ V)) :
    (∀ t ∈ Icc a b, ∀ x ∈ V, HasFDerivAt (g t)
        ((fderivWithin ℝ (fun z : ℝ × X ↦ g z.1 z.2) (Icc a b ×ˢ V) (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ X)) x) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × X ↦ fderiv ℝ (g z.1) z.2) (Icc a b ×ˢ V) := by
  set G : ℝ × X → F := fun z ↦ g z.1 z.2
  set S : Set (ℝ × X) := Icc a b ×ˢ V
  have h1 : ∀ t ∈ Icc a b, ∀ x ∈ V,
      HasFDerivAt (g t) ((fderivWithin ℝ G S (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ X)) x := by
    intro t ht x hx
    have hd : HasFDerivWithinAt G (fderivWithin ℝ G S (t, x)) S (t, x) :=
      (hg.differentiableOn (by simp) (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun y : X ↦ ((t, y) : ℝ × X))
        (ContinuousLinearMap.inr ℝ ℝ X) V x :=
      (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
    have hmt : MapsTo (fun y : X ↦ ((t, y) : ℝ × X)) V S := fun y hy ↦ ⟨ht, hy⟩
    exact (hd.comp x h2 hmt).hasFDerivAt (hV.mem_nhds hx)
  refine ⟨h1, ?_⟩
  have hU : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod hV.uniqueDiffOn
  have hD : ContDiffOn ℝ ∞ (fun z ↦
      (fderivWithin ℝ G S z).comp (ContinuousLinearMap.inr ℝ ℝ X)) S :=
    ((contDiffOn_infty_iff_fderivWithin hU).1 hg).2.clm_comp contDiffOn_const
  refine hD.congr ?_
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  exact (h1 t ht x hx).fderiv

/-- Regularity of a node background on its window `[tIn, τ]`: the window is nondegenerate, velocity
and swirl are jointly smooth where `r > 0`, the steering angle and the node path are smooth, the
node stays admissible, the vorticity is the curl of the velocity, the velocity vanishes at the node
and its divergence there is `-μ`. -/
structure WellFormed : Prop where
  /-- The window has positive length. -/
  tIn_lt : B.tIn < B.τ
  /-- The velocity is jointly smooth in time and offset wherever the distance to the axis is
  positive. -/
  smoothU : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
    {z | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}
  /-- The swirl is jointly smooth in the same region. -/
  smoothTh : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Th z.1 z.2)
    {z | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}
  /-- The steering angle is smooth on the window. -/
  smoothψ : ContDiffOn ℝ ∞ B.ψ (Icc B.tIn B.τ)
  /-- The node path is smooth on the window. -/
  smoothxc : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ)
  /-- The node stays within `R₀ / 2` of the core centre. -/
  node_ok : ∀ t ∈ Icc B.tIn B.τ, g.NodeOK (B.xc t)
  /-- The vorticity is the planar curl of the velocity where `r > 0`. -/
  Om_eq : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ halfPlaneN g (B.xc t), B.Om t x = curl2 (B.U t) x
  /-- The node is a stagnation point of the background velocity. -/
  restU : ∀ t ∈ Icc B.tIn B.τ, B.U t 0 = 0
  /-- The velocity gradient at the node has trace `-μ`, the ring form of incompressibility. -/
  trD : ∀ t ∈ Icc B.tIn B.τ, div2 (B.U t) 0 = -B.mu t

end NodeBackground

namespace NodeBackground

open PDE

variable {g : RingGeom} {B : NodeBackground g}

/-- The half-plane `x 1 > -3 r₀ / 4` is open. -/
theorem WellFormed.isOpen_slab34 (g : RingGeom) : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
  have hc : Continuous (fun x : R2 ↦ x 1) := by fun_prop
  exact isOpen_lt continuous_const hc

/-- The node offset 0 lies in the half-plane `x 1 > -3 r₀ / 4`. -/
theorem WellFormed.zero_mem_slab34 (g : RingGeom) : (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
  change -(3 * g.r₀ / 4) < (0 : R2) 1
  have h0 : (0 : R2) 1 = 0 := rfl
  rw [h0]; linarith [g.r₀_pos]

/-- For a well-formed background the slab of the window times the half-plane `x 1 > -3 r₀ / 4` lies
where `r > 0` at every time. -/
private theorem WellFormed.slab_subset (hB : B.WellFormed) :
    Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  refine ⟨ht, ?_⟩
  have hN : ‖B.xc t‖ ≤ g.R₀ / 2 := hB.node_ok t ht
  have h1 : |(B.xc t) 1| ≤ ‖B.xc t‖ := by
    have := PiLp.norm_apply_le (B.xc t) 1
    simpa [Real.norm_eq_abs] using this
  have hR := g.R₀_le
  have hr := g.r₀_pos
  have hx' : -(3 * g.r₀ / 4) < x 1 := hx
  change 0 < g.radN (B.xc t) x
  unfold RingGeom.radN RingGeom.rad Ring3D.rr
  have hadd : (B.xc t + x) 1 = (B.xc t) 1 + x 1 := rfl
  rw [hadd]
  have h2 := (abs_le.mp (h1.trans hN)).1
  linarith

/-- The background velocity is jointly smooth on that slab. -/
theorem WellFormed.smoothU_slab (hB : B.WellFormed) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
  hB.smoothU.mono (WellFormed.slab_subset hB)

/-- The background swirl is jointly smooth on that slab. -/
theorem WellFormed.smoothTh_slab (hB : B.WellFormed) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Th z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
  hB.smoothTh.mono (WellFormed.slab_subset hB)

/-- The background velocity is differentiable at the node at every time of the window. -/
theorem WellFormed.differentiableAt_U_zero (hB : B.WellFormed) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    DifferentiableAt ℝ (B.U t) 0 :=
  ((EulerBlowup.Kit.fderiv_slice_contDiffOn_open B.U B.tIn B.τ hB.tIn_lt _
    (WellFormed.isOpen_slab34 g)
    (WellFormed.smoothU_slab hB)).1 t ht 0 (WellFormed.zero_mem_slab34 g)).differentiableAt

/-- The velocity gradient `D` at the node is continuous on the window. -/
theorem WellFormed.continuousOn_D (hB : B.WellFormed) :
    ContinuousOn (fun t ↦ B.D t) (Icc B.tIn B.τ) := by
  have h :=
    (EulerBlowup.Kit.fderiv_slice_contDiffOn_open B.U B.tIn B.τ hB.tIn_lt _
      (WellFormed.isOpen_slab34 g)
    (WellFormed.smoothU_slab hB)).2.continuousOn
  have hmaps : MapsTo (fun t : ℝ ↦ (t, (0 : R2))) (Icc B.tIn B.τ)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
        fun t ht ↦ ⟨ht, WellFormed.zero_mem_slab34 g⟩
  exact h.comp (continuousOn_id.prodMk continuousOn_const) hmaps

/-- Iterated spatial partial derivatives of a jointly smooth field on `S × V` are jointly smooth. -/
private theorem WellFormed.iterPartial_slab {S : Set ℝ} (hS : UniqueDiffOn ℝ S) {V : Set R2}
    (hV : IsOpen V) :
    ∀ (w : List (Fin 2)) (F : ℝ × R2 → ℝ), ContDiffOn ℝ ∞ F (S ×ˢ V) →
      ContDiffOn ℝ ∞ (fun q : ℝ × R2 ↦ iteratedPartialDeriv w (fun y ↦ F (q.1, y)) q.2) (S ×ˢ V)
  | [], _, hF => hF
  | i :: w, F, hF => by
      have hU : UniqueDiffOn ℝ (S ×ˢ V) := hS.prod hV.uniqueDiffOn
      have ih : ContDiffOn ℝ ∞ (fun q : ℝ × R2 ↦
          iteratedPartialDeriv w (fun y ↦ F (q.1, y)) q.2) (S ×ˢ V) :=
        WellFormed.iterPartial_slab hS hV w F hF
      have hG' := ((contDiffOn_infty_iff_fderivWithin hU).1 ih).2
      have hGa : ContDiffOn ℝ ∞ (fun q : ℝ × R2 ↦
          fderivWithin ℝ (fun q : ℝ × R2 ↦ iteratedPartialDeriv w (fun y ↦ F (q.1, y)) q.2)
            (S ×ˢ V) q ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))) (S ×ˢ V) :=
        hG'.clm_apply contDiffOn_const
      refine hGa.congr ?_
      rintro ⟨t, x⟩ hq
      have ht : t ∈ S := (mem_prod.1 hq).1
      have hx : x ∈ V := (mem_prod.1 hq).2
      set G : ℝ × R2 → ℝ := fun q ↦ iteratedPartialDeriv w (fun y ↦ F (q.1, y)) q.2
      have hd : DifferentiableWithinAt ℝ G (S ×ˢ V) (t, x) :=
        (ih.differentiableOn (by simp)) (t, x) hq
      have hmaps : MapsTo (fun y : R2 ↦ (t, y)) V (S ×ˢ V) := fun y hy ↦ ⟨ht, hy⟩
      have h :=
        hd.hasFDerivWithinAt.comp x
            ((hasFDerivAt_prodMk_right t x).hasFDerivWithinAt (s := V)) hmaps
      have h2 : HasFDerivAt (fun y ↦ G (t, y))
          ((fderivWithin ℝ G (S ×ˢ V) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ R2)) x :=
        h.hasFDerivAt (hV.mem_nhds hx)
      change iteratedPartialDeriv (i :: w) (fun y ↦ F (t, y)) x =
          fderivWithin ℝ G (S ×ˢ V) (t, x) (0, EuclideanSpace.single i (1 : ℝ))
      change ∂[i] (fun y ↦ G (t, y)) x = _
      unfold PDE.partialDeriv
      rw [h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

/-- The jets of every order of the background velocity at the node are continuous in time. -/
theorem WellFormed.jetsContinuousOn (hB : B.WellFormed) (k : ℕ) :
    Analysis.JetsContinuousOn k B.U (Icc B.tIn B.τ) := by
  intro m p q _
  have hS : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hB.tIn_lt
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 m)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m).contDiff.comp_contDiffOn
      (WellFormed.smoothU_slab hB)).congr
      (fun z _ ↦ rfl)
  have h := (WellFormed.iterPartial_slab hS (WellFormed.isOpen_slab34 g)
    (List.replicate p (0 : Fin 2) ++ List.replicate q (1 : Fin 2)) _ hF).continuousOn
  have hmaps : MapsTo (fun t : ℝ ↦ (t, (0 : R2))) (Icc B.tIn B.τ)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
        fun t ht ↦ ⟨ht, WellFormed.zero_mem_slab34 g⟩
  exact h.comp (continuousOn_id.prodMk continuousOn_const) hmaps

end NodeBackground

/-- Generator of the ring amplitude law: the planar `Layer.ampGen σa σb` plus `μ` on the second
entry, so that `Θ' = σ a ŵ` and `ŵ' = σ b Θ + μ ŵ`. -/
@[expose] def ampGenRing (σa σb μ : ℝ) : R2 →L[ℝ] R2 :=
  Layer.ampGen σa σb + (EuclideanSpace.proj (1 : Fin 2)).smulRight (μ • e 1)

/-- Kinematics of a ring layer on a node background: a polynomial phase `Xt` of degree `M`
transported by the background, the linear flow `Phi` of the velocity gradient at the node, the
amplitude coefficients `ad` and `bd`, and the propagator `Rhat` of the ring amplitude generator
`ampGenRing`. -/
structure NodeRecipeKin (κ : ℝ) (M : ℕ) {g : RingGeom} (B : NodeBackground g) where
  /-- The polynomial phase at each time. -/
  Xt : ℝ → Analysis.Poly M
  /-- The linear flow of the background velocity gradient at the node. -/
  Phi : ℝ → ℝ → (R2 →L[ℝ] R2)
  /-- First amplitude coefficient, the planar `a`. -/
  ad : ℝ → ℝ
  /-- Second amplitude coefficient, the planar `b` scaled by the relative buoyancy at the node. -/
  bd : ℝ → ℝ
  /-- Propagator of the ring amplitude law. -/
  Rhat : ℝ → ℝ → (R2 →L[ℝ] R2)
  /-- The phase is transported by the background. -/
  phase : Layer.IsTransportedPhase B.toBackground M Xt
  /-- `Phi` is the propagator of the velocity gradient `D` on the window. -/
  flow : Layer.IsLinPropagator (fun t ↦ B.D t) (Icc B.tIn B.τ) Phi
  /-- `Rhat` is the propagator of `ampGenRing` with coefficients `σ ad`, `σ bd` and `μ`. -/
  prop : Layer.IsLinPropagator (fun t ↦ ampGenRing (B.sigma κ * ad t) (B.sigma κ * bd t) (B.mu t))
    (Icc B.tIn B.τ) Rhat

namespace NodeRecipeKin

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ M B)

/-- The phase function at time `t`, the polynomial `Xt t` evaluated at the offset. -/
@[expose] def X (t : ℝ) (x : R2) : ℝ := Analysis.Poly.eval (R.Xt t) x
/-- Normalised wave vector, the gradient of the phase at the node. -/
@[expose] def xiN (t : ℝ) : R2 := Layer.xiN R.Xt t
/-- Planar coefficient `a` computed from the phase and the background. -/
@[expose] def a0 (t : ℝ) : ℝ := Layer.aCoef B.toBackground R.Xt t
/-- Planar coefficient `b` computed from the phase. -/
@[expose] def b0 (t : ℝ) : ℝ := Layer.bCoef R.Xt t
/-- The first amplitude coefficient of the recipe. -/
@[expose] def a (t : ℝ) : ℝ := R.ad t
/-- The second amplitude coefficient of the recipe. -/
@[expose] def b (t : ℝ) : ℝ := R.bd t
/-- The linear flow from time `t` back to time `s` applied to `x`. -/
@[expose] def backLabel (t s : ℝ) (x : R2) : R2 := R.Phi s t x
/-- Growth of the swirl amplitude since the start of the stage, the first entry of `Rhat` applied to
`e 0`. -/
@[expose] def growth (t : ℝ) : ℝ := R.Rhat t B.tIn (e 0) 0
/-- Scaled vorticity amplitude, the second entry of `Rhat` applied to `e 0`. -/
@[expose] def whatD (t : ℝ) : ℝ := R.Rhat t B.tIn (e 0) 1
/-- Transport remainder of the phase: the advection of `X` by the truncated background velocity
minus its Taylor polynomial of degree `M`. -/
@[expose] def RX (t : ℝ) (x : R2) : ℝ :=
  advect (B.PMU M t) (R.X t) x - Analysis.taylorTrunc M (advect (B.PMU M t) (R.X t)) x
/-- Swirl amplitude of the layer: weight times seed times growth. -/
@[expose] def Theta (w : ℝ → ℝ) (thetaSeed : ℝ) (t : ℝ) : ℝ := w t * thetaSeed * R.growth t
/-- Vorticity amplitude of the layer: `ν` times weight, seed and `whatD`. -/
@[expose] def Omega (N : ℝ) (w : ℝ → ℝ) (thetaSeed : ℝ) (t : ℝ) : ℝ :=
  B.nu κ N * (w t * thetaSeed * R.whatD t)
/-- Wave vector `N ξ_N` of the layer. -/
@[expose] def xi (N : ℝ) (t : ℝ) : R2 := N • R.xiN t
/-- Size `|Θ| |ξ|` of the swirl gradient carried by the layer. -/
@[expose]
def Agrad (N : ℝ) (w : ℝ → ℝ) (thetaSeed : ℝ) (t : ℝ) : ℝ := |R.Theta w thetaSeed t| * ‖R.xi N t‖
/-- Conjugated coefficient `a e^{I}`, with `I` the accumulated stretching. -/
@[expose] def ac (t : ℝ) : ℝ := R.ad t * Real.exp (B.imu t)
/-- Conjugated coefficient `b e^{-I}`. -/
@[expose] def bc (t : ℝ) : ℝ := R.bd t * Real.exp (-B.imu t)
/-- Conjugated vorticity amplitude `e^{-I} ŵ`. -/
@[expose] def whatDc (t : ℝ) : ℝ := Real.exp (-B.imu t) * R.whatD t
/-- Conjugated propagator: `Rhat t s` with its second entry multiplied by `e^{I(s)}` on the way in
and `e^{-I(t)}` on the way out, which removes the `μ ŵ` term. -/
@[expose] def Rtil (t s : ℝ) : R2 →L[ℝ] R2 :=
  ((EuclideanSpace.proj (0 : Fin 2)).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (Real.exp (-B.imu t) • e 1)).comp
    ((R.Rhat t s).comp
      ((EuclideanSpace.proj (0 : Fin 2)).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2)).smulRight (Real.exp (B.imu s) • e 1)))

end NodeRecipeKin

/-- Hypotheses of Lemma 4.3 on the ring: a well-formed background, linear flow bounded by `γ ≥ 1`,
velocity jets of orders 2 to `M` at the node bounded by `P ≥ 1`, and a window of length at most `T`.
-/
structure KinBoundsHypRing {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (γ P T : ℝ) : Prop where
  /-- The background is well formed. -/
  wf : B.WellFormed
  /-- The linear flow between any two times of the window has norm at most `γ`. -/
  deform : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, ‖R.Phi t s‖ ≤ γ
  /-- `γ` is at least 1. -/
  one_le_γ : 1 ≤ γ
  /-- Homogeneous parts of orders 2 to `M` of the velocity at the node are at most `P`. -/
  gauge : ∀ t ∈ Icc B.tIn B.τ, ∀ i : ℕ, 2 ≤ i → i ≤ M → Layer.hnormV i (B.U t) ≤ P
  /-- Velocity jets of orders 2 to `M` at the node are at most `P`. -/
  gaugeJet : ∀ t ∈ Icc B.tIn B.τ, ∀ (m : Fin 2) (p q : ℕ), 2 ≤ p + q → p + q ≤ M →
    |Analysis.vjet (B.U t) m p q| ≤ P
  /-- `P` is at least 1. -/
  one_le_P : 1 ≤ P
  /-- The window has length at most `T`. -/
  era : B.τ - B.tIn ≤ T

/-- Lemma 4.3 on the ring: the transported phase vanishes at the node at every time of the window.
-/
theorem X_apply_zero {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (hB : B.WellFormed) :
    ∀ t ∈ Icc B.tIn B.τ, R.X t 0 = 0 := by
  intro t ht
  have ht0 : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hB.tIn_lt.le⟩
  have hdat : R.Xt B.tIn = Analysis.jet M (Analysis.linForm B.seedDir) := R.phase.datum
  have h := Analysis.LA5_d_zero M M B.U B.tIn B.τ B.tIn ht0 hB.restU R.Xt R.phase.solves
    (Analysis.linForm B.seedDir) hdat (by simp [Analysis.linForm]) t ht
  unfold NodeRecipeKin.X
  rw [Layer.timeRows_X_node_aux_eval0 (R.Xt t)
      ⟨((0 : Fin (M + 1)), (0 : Fin (M + 1))), by simp⟩ (by simp)]
  simpa [Analysis.Poly.coeff] using h

/-- At the start of the window the normalised wave vector is the seed direction of the background.
-/
theorem xiN_tIn_eq_seedDir {g : RingGeom} (B : NodeBackground g) (M : ℕ) (hM : 1 ≤ M)
    (Xt : ℝ → Analysis.Poly M) (hX : Layer.IsTransportedPhase B.toBackground M Xt) :
    Layer.xiN Xt B.tIn = B.seedDir := by
  exact BoussinesqBlowup.Layer.xiN_tIn_eq_seedDir B.toBackground M hM Xt hX

/-- The normalised wave vector is transported by the background: `ξ' = -(D t)^T ξ`. -/
theorem hasDerivWithinAt_xiN {g : RingGeom} (B : NodeBackground g) (hB : B.WellFormed)
    (M : ℕ) (hM : 1 ≤ M)
    (Xt : ℝ → Analysis.Poly M) (hX : Layer.IsTransportedPhase B.toBackground M Xt) :
    ∀ t ∈ Icc B.tIn B.τ, HasDerivWithinAt (fun s ↦ Layer.xiN Xt s)
      (-(ContinuousLinearMap.adjoint (B.D t) (Layer.xiN Xt t))) (Icc B.tIn B.τ) t := by
  intro t ht
  have hd : DifferentiableAt ℝ (B.U t) 0 :=
    (NodeBackground.WellFormed.differentiableAt_U_zero hB t ht)
  have h := Analysis.LA6_linVec M M hM hM B.U (Icc B.tIn B.τ) hB.restU Xt hX.solves t ht
  rw [Layer.linField_jacobianAtZero_eq_neg_adjoint B.toBackground t hd] at h
  exact h

/-- The Jacobian of the velocity at the node, entry by entry, is the gradient `D t` applied to the
basis vectors. -/
private theorem jacobianAtZero_U_eq {g : RingGeom} (B : NodeBackground g) (hB : B.WellFormed)
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (i j : Fin 2) : Analysis.jacobianAtZero (B.U t) i j =
      (B.D t (e j)) i := by
  have hd : DifferentiableAt ℝ (B.U t) 0 :=
    (NodeBackground.WellFormed.differentiableAt_U_zero hB t ht)
  have hcomp : (fun y ↦ B.U t y i) = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) ∘ (B.U t) := rfl
  unfold Analysis.jacobianAtZero PDE.partialDeriv Layer.Background.D
  rw [hcomp, fderiv_comp _ (ContinuousLinearMap.differentiableAt _) hd, ContinuousLinearMap.fderiv]
  rfl

/-- The matrix of the linear flow `Phi` is a fundamental solution of the Jacobian at the node. -/
private theorem isFundamental_phi_matrix {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (hB : B.WellFormed) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    Analysis.IsFundamental (fun s ↦ Analysis.jacobianAtZero (B.U s)) t
      (fun s ↦ Matrix.of fun i j : Fin 2 ↦ R.Phi s t (e j) i) (uIcc t B.tIn) := by
  have hI : uIcc t B.tIn = Icc B.tIn t := by rw [Set.uIcc_comm]; exact Set.uIcc_of_le ht.1
  have hsub : Icc B.tIn t ⊆ Icc B.tIn B.τ := Icc_subset_Icc_right ht.2
  constructor
  · ext i j
    dsimp only
    rw [Matrix.of_apply, R.flow.init t ht]
    fin_cases i <;> fin_cases j <;> simp [e]
  · intro s hs i j
    rw [hI] at hs ⊢
    have hs' : s ∈ Icc B.tIn B.τ := hsub hs
    have hd := ((R.flow.eqn t ht s hs').mono hsub).clm_apply
      (hasDerivWithinAt_const s (Icc B.tIn t) (e j))
    simp only [ContinuousLinearMap.comp_apply, map_zero, add_zero] at hd
    have hdi := (Analysis.hasDerivWithinAt_euclidean.mp hd) i
    simp only [Matrix.of_apply]
    convert hdi using 1
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, jacobianAtZero_U_eq B hB s hs']
    have hv := BoussinesqBlowup.eq_smul_e_add_smul_e (R.Phi s t (e j))
    conv_rhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    simp [PiLp.add_apply, PiLp.smul_apply]
    ring

/-- Under the Lemma 4.3 hypotheses the matrices of `Phi s t` and `Phi t s` are inverse to each other
and both have entries at most `γ`. -/
private theorem abs_phi_matrix_le {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (γ P T : ℝ) (h : KinBoundsHypRing R γ P T) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ) :
    ∀ s ∈ uIcc t B.tIn, (Matrix.of fun i j : Fin 2 ↦ R.Phi s t (e j) i) *
        (Matrix.of fun i j : Fin 2 ↦ R.Phi t s (e j) i) = 1 ∧
      ∀ i j : Fin 2,
      |(Matrix.of fun i j : Fin 2 ↦ R.Phi s t (e j) i) i j| ≤ γ ∧
      |(Matrix.of fun i j : Fin 2 ↦ R.Phi s t (e j) i)⁻¹ i j| ≤ γ := by
  have hB := h.wf
  have hI : uIcc t B.tIn = Icc B.tIn t := by rw [Set.uIcc_comm]; exact Set.uIcc_of_le ht.1
  have hsub : Icc B.tIn t ⊆ Icc B.tIn B.τ := Icc_subset_Icc_right ht.2
  intro s hs
  rw [hI] at hs
  have hs' : s ∈ Icc B.tIn B.τ := hsub hs
  have hmul : (Matrix.of fun i j : Fin 2 ↦ R.Phi s t (e j) i) *
      (Matrix.of fun i j : Fin 2 ↦ R.Phi t s (e j) i) = 1 := by
    have hc := Layer.linPropagator_inv (fun t ↦ B.D t) B.tIn B.τ
        (NodeBackground.WellFormed.continuousOn_D hB) R.Phi
      R.flow t ht s hs'
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply]
    have hv := BoussinesqBlowup.eq_smul_e_add_smul_e (R.Phi t s (e b))
    have h2 : R.Phi s t (R.Phi t s (e b)) = e b := by
      have := congrArg (fun (L : R2 →L[ℝ] R2) ↦ L (e b)) hc
      simpa using this
    have h3 := congrArg (fun v : R2 ↦ v a) h2
    simp only at h3
    rw [hv, map_add, map_smul, map_smul] at h3
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h3
    calc _ = ((R.Phi t s) (e b)) 0 * ((R.Phi s t) (e 0)) a +
          ((R.Phi t s) (e b)) 1 * ((R.Phi s t) (e 1)) a := by ring
      _ = (e b) a := h3
      _ = (1 : Matrix (Fin 2) (Fin 2) ℝ) a b := by
          fin_cases a <;> fin_cases b <;> simp [e]
  have hinv : (Matrix.of fun i j : Fin 2 ↦ R.Phi s t (e j) i)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ R.Phi t s (e j) i := Matrix.inv_eq_right_inv hmul
  refine ⟨hmul, fun i j ↦ ?_⟩
  rw [hinv]
  simp only [Matrix.of_apply]
  exact ⟨(Layer.abs_apply_e_le_opNorm _ i j).trans (h.deform t ht s hs'),
    (Layer.abs_apply_e_le_opNorm _ i j).trans (h.deform s hs' t ht)⟩

/-- The conjugated velocity field `Analysis.wField` has vanishing first-order part. -/
private theorem p1Vanishes_wField (k : ℕ) (hk : 1 ≤ k) (u : ℝ → R2 → R2)
    (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (J : Set ℝ) :
      Analysis.P1Vanishes (Analysis.wField k u Φ) J := by
  intro s _ m p q hpq
  have hT : ∀ (k' : ℕ) (n : Fin 2), ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ Analysis.taylorTrunc k' (fun y ↦ u s y n) (Analysis.linMap (Φ s) x)) :=
    fun k' n ↦ Analysis.LA9_i_auxT k' _ _
  have hsm : ∀ m n : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
      (Φ s)⁻¹ m n * Analysis.taylorTrunc k (fun y ↦ u s y n) (Analysis.linMap (Φ s) x) +
        (-(Φ s)⁻¹ m n) * Analysis.taylorTrunc 1 (fun y ↦ u s y n) (Analysis.linMap (Φ s) x)) :=
    fun m n ↦ (contDiff_const.mul (hT k n)).add (contDiff_const.mul (hT 1 n))
  unfold Analysis.vjet
  rw [Analysis.LA9_i_auxW, Analysis.mixedPartial_finset_sum _ _ (fun n _ ↦ hsm m n)]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [Analysis.LA9_i_auxL _ _ _ _ _ _ (hT k n) (hT 1 n), Analysis.LA9_i_auxM k,
      Analysis.LA9_i_auxM 1,
    min_eq_left (by omega : p + q ≤ k), min_eq_left (by omega : p + q ≤ 1)]
  ring

/-- Jets of order `p + q ≥ 2` of the conjugated velocity field are at most an explicit factorial
constant times `M ^ (p + q + 1) U`, given bounds `M` on the conjugating matrices and `U` on the jets
of the velocity. -/
private theorem abs_vjet_wField_le (k : ℕ) (u : ℝ → R2 → R2)
    (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ)
    (M U : ℝ) (hM : 0 ≤ M) (hU : 0 ≤ U) (hΦM : ∀ i j : Fin 2, |Φ s i j| ≤ M ∧ |(Φ s)⁻¹ i j| ≤ M)
    (m : Fin 2) (p q : ℕ) (h2 : 2 ≤ p + q) (hk : p + q ≤ k)
    (hu : ∀ (n : Fin 2) (i j : ℕ), i + j = p + q → |Analysis.vjet (u s) n i j| ≤ U) :
    |Analysis.vjet (Analysis.wField k u Φ s) m p q| ≤
      2 * (((((p + q) : ℕ) : ℝ) + 1) ^ 3 * 2 ^ (p + q) * (Nat.factorial (p + q) : ℝ)) * M ^
        (p + q + 1) * U := by
  have hT : ∀ (k' : ℕ) (n : Fin 2), ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ Analysis.taylorTrunc k' (fun y ↦ u s y n) (Analysis.linMap (Φ s) x)) :=
    fun k' n ↦ Analysis.LA9_i_auxT k' _ _
  have hvj : Analysis.vjet (Analysis.wField k u Φ s) m p q = ∑ n : Fin 2,
      ((Φ s)⁻¹ m n * Analysis.mixedPartial p q (fun x ↦
        Analysis.taylorTrunc k (fun y ↦ u s y n) (Analysis.linMap (Φ s) x)) 0 +
        (-(Φ s)⁻¹ m n) * Analysis.mixedPartial p q (fun x ↦
          Analysis.taylorTrunc 1 (fun y ↦ u s y n) (Analysis.linMap (Φ s) x)) 0) := by
    unfold Analysis.vjet
    rw [Analysis.LA9_i_auxW, Analysis.mixedPartial_finset_sum _ _ (fun n _ ↦
      (contDiff_const.mul (hT k n)).add (contDiff_const.mul (hT 1 n)))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Analysis.LA9_i_auxL _ _ _ _ _ _ (hT k n) (hT 1 n)]
  have hcoef : ∀ (n : Fin 2) (i j : ℕ), i + j = p + q →
      |(Analysis.jet k (fun y ↦ u s y n)).coeff i j| ≤ U := by
    intro n i j hij
    rw [Analysis.Poly.coeff, dite_eq_left (by omega)]
    exact hu n i j hij
  rw [hvj]
  have hv1 : ∀ n : Fin 2,
      Analysis.mixedPartial p q (fun x ↦
        Analysis.taylorTrunc 1 (fun y ↦ u s y n) (Analysis.linMap (Φ s) x)) 0 = 0 := by
    intro n; rw [← Analysis.D3_1_eval_jet]; exact Analysis.LA9_iv_auxV _ _ p q (by omega)
  have hbk : ∀ n : Fin 2,
      |Analysis.mixedPartial p q (fun x ↦
          Analysis.taylorTrunc k (fun y ↦ u s y n) (Analysis.linMap (Φ s) x)) 0| ≤
        (((p + q : ℕ) : ℝ) + 1) ^ 3 * 2 ^ (p + q) * (Nat.factorial (p + q) : ℝ) * M ^
          (p + q) * U := by
    intro n
    rw [← Analysis.D3_1_eval_jet]
    exact Analysis.LA9_iv_auxB (Analysis.jet k (fun y ↦ u s y n)) (Φ s) M U hM hU
        (fun i j ↦ (hΦM i j).1) p q
      (p + q) rfl (hcoef n)
  simp only [hv1, mul_zero, add_zero, Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul (hΦM m 0).2 (hbk 0) (abs_nonneg _) hM)
    (mul_le_mul (hΦM m 1).2 (hbk 1) (abs_nonneg _) hM)).trans (le_of_eq ?_)
  push_cast
  ring

/-- Conjugating a truncated transport solution by a fundamental matrix gives a truncated transport
solution for the conjugated field. -/
private theorem solvesTrunc_wField_conjJet (k l : ℕ) (hk : 1 ≤ k) (u : ℝ → R2 → R2) (t T : ℝ)
    (h0 : ∀ s ∈ uIcc t T, u s 0 = 0)
    (G : ℝ → Analysis.Poly l) (hG : Analysis.SolvesTrunc k l u (uIcc t T) G)
    (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hΦ : Analysis.IsFundamental (fun s ↦ Analysis.jacobianAtZero (u s)) T Φ (uIcc t T))
    (hdet : ∀ s ∈ uIcc t T, Matrix.det (Φ s) ≠ 0) :
    Analysis.SolvesTrunc k l (Analysis.wField k u Φ) (uIcc t T) (Analysis.conjJet l G Φ) := by
  have hT : T ∈ uIcc t T := right_mem_uIcc
  have htop : ∀ n : ℕ, ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by norm_num
  have he' : ∀ (P : Analysis.Poly l) (y : R2), Analysis.Poly.eval P y = ∑ ij : Analysis.Idx l,
      (P ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
      Analysis.monom ij.val.1 ij.val.2 y := by
    intro P y; unfold Analysis.Poly.eval Analysis.monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmon : ∀ (Am : Matrix (Fin 2) (Fin 2) ℝ) (i j : ℕ) (x : R2),
      Analysis.monom i j (Analysis.linMap Am x) =
      (Am 0 0 * x 0 + Am 0 1 * x 1) ^ i * (Am 1 0 * x 0 + Am 1 1 * x 1) ^ j := by
    intro Am i j x; simp [Analysis.monom, Analysis.linMap]
  have hexp : ∀ (r : ℝ) (x : R2), (G r).eval (Analysis.linMap (Φ r) x) =
      ∑ ij : Analysis.Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1),
        ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
        ((G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
          (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
          (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) *
        Analysis.monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) x := by
    intro r x
    rw [he' (G r)]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [hmon, add_pow, add_pow, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Analysis.monom]; ring
  have hF : ∀ r : ℝ, Analysis.conjJet l G Φ r =
      ∑ ij : Analysis.Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1),
        ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
        ((G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
          (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
          (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) •
        Analysis.jet l (Analysis.monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b))) := by
    intro r
    unfold Analysis.conjJet
    rw [show (fun x ↦ (G r).eval (Analysis.linMap (Φ r) x)) = fun x ↦
        ∑ ij : Analysis.Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1),
        ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
        ((G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
          (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
          (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) *
        Analysis.monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) x
      from funext (hexp r)]
    exact Analysis.jet_sum_monom l Finset.univ (fun ij : Analysis.Idx l ↦
        Finset.range ((ij.val.1 : ℕ) + 1))
      (fun ij : Analysis.Idx l ↦ Finset.range ((ij.val.2 : ℕ) + 1)) (fun (ij : Analysis.Idx l) a b ↦
        (G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
        (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ)))
      (fun (_ : Analysis.Idx l) a b ↦ a + b) (fun (ij : Analysis.Idx l) a b ↦
        (ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b))
  intro s hs
  by_cases htT : t = T
  · subst htT
    exact HasFDerivWithinAt.of_subsingleton (by rw [uIcc_self]; exact Set.subsingleton_singleton)
  have hud : UniqueDiffWithinAt ℝ (uIcc t T) s := uniqueDiffOn_Icc (min_lt_max.mpr htT) s hs
  have hdetne : (Φ s).det ≠ 0 := hdet s hs
  have hGd : ∀ ij : Analysis.Idx l,
      HasDerivWithinAt (fun r ↦ G r ij) (Analysis.truncField k l u s (G s) ij)
      (uIcc t T) s :=
    fun ij ↦ hasDerivWithinAt_pi.mp (hG s hs) ij
  have hΦd := hΦ.2 s hs
  have hE : ∀ (ij : Analysis.Idx l) (a b : ℕ), ∃ E' : ℝ,
      HasDerivWithinAt (fun r ↦
        (G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
        (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) E'
      (uIcc t T) s :=
    fun ij a b ↦ ⟨_, (((hGd ij).div_const _).fun_mul ((((hΦd 0 0).fun_pow _).fun_mul
      ((hΦd 0 1).fun_pow _)).mul_const _)).fun_mul ((((hΦd 1 0).fun_pow _).fun_mul
      ((hΦd 1 1).fun_pow _)).mul_const _)⟩
  have hEd : ∀ (ij : Analysis.Idx l) (a b : ℕ),
      HasDerivWithinAt (fun r ↦
        (G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
        (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ)))
      (derivWithin (fun r ↦
        (G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
        (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) (uIcc t T)
        s)
        (uIcc t T) s :=
    fun ij a b ↦ (hE ij a b).choose_spec.differentiableWithinAt.hasDerivWithinAt
  have hsum : HasDerivWithinAt (fun r ↦ ∑ ij : Analysis.Idx l,
      ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1),
      ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
      ((G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
        (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) •
      Analysis.jet l (Analysis.monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b))))
      (∑ ij : Analysis.Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1),
        ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
        (derivWithin (fun r ↦
          (G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
          (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
          (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) (uIcc t T)
        s) • Analysis.jet l (Analysis.monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b))))
        (uIcc t T) s :=
    HasDerivWithinAt.fun_sum fun ij _ ↦ HasDerivWithinAt.fun_sum fun a _ ↦
      HasDerivWithinAt.fun_sum fun b _ ↦ (hEd ij a b).smul_const _
  have hderF := hsum.congr_of_mem (fun r _ ↦ hF r) hs
  have hpt : ∀ x : R2, HasDerivWithinAt (fun r ↦ (G r).eval (Analysis.linMap (Φ r) x))
      (∑ ij : Analysis.Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1),
        ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
        (derivWithin (fun r ↦
          (G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
          (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
          (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) (uIcc t T)
        s) * Analysis.monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) x)
        (uIcc t T) s := by
    intro x
    have hsx : HasDerivWithinAt (fun r ↦ ∑ ij : Analysis.Idx l,
        ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1),
        ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
        ((G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
          (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
          (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) *
        Analysis.monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) x)
        (∑ ij : Analysis.Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1),
          ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
          (derivWithin (fun r ↦
            (G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
            (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ)))
          (uIcc t T) s) * Analysis.monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) x)
          (uIcc t T) s :=
      HasDerivWithinAt.fun_sum fun ij _ ↦ HasDerivWithinAt.fun_sum fun a _ ↦
        HasDerivWithinAt.fun_sum fun b _ ↦ (hEd ij a b).mul_const _
    exact hsx.congr_of_mem (fun r _ ↦ hexp r x) hs
  have hD : (fun x : R2 ↦ ∑ ij : Analysis.Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1),
      ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
      (derivWithin (fun r ↦
        (G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
        (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) (uIcc t T)
      s) * Analysis.monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) x) = fun x ↦
      -(Analysis.Poly.eval (Analysis.jet l
        (Analysis.advect (Analysis.taylorTruncVec k (u s)) (G s).eval))
        (Analysis.linMap (Φ s) x)) +
        Analysis.advect (Analysis.taylorTruncVec 1 (u s)) (G s).eval (Analysis.linMap (Φ s) x) :=
    funext fun x ↦ UniqueDiffWithinAt.eq_deriv _ hud (hpt x)
      (Analysis.hasDerivWithinAt_eval_linMap k l u t T h0 G hG Φ hΦ s hs x)
  obtain ⟨Hk, hAk⟩ : ∃ H : Analysis.Poly (k + l), Analysis.Poly.eval H =
      Analysis.advect (Analysis.taylorTruncVec k (u s)) (G s).eval :=
    ⟨_, by rw [Analysis.D3_1_eval_jet, Analysis.taylorTrunc_advect_poly]⟩
  obtain ⟨H1, hA1⟩ : ∃ H : Analysis.Poly (1 + l), Analysis.Poly.eval H =
      Analysis.advect (Analysis.taylorTruncVec 1 (u s)) (G s).eval :=
    ⟨_, by rw [Analysis.D3_1_eval_jet, Analysis.taylorTrunc_advect_poly]⟩
  have hC1 : ContDiff ℝ 1 (G s).eval := by
    rw [show (G s).eval = fun y ↦
        ∑ ij : Analysis.Idx l,
          (G s ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        Analysis.monom ij.val.1 ij.val.2 y from funext (he' (G s))]
    exact (ContDiff.sum fun _ _ ↦ Analysis.const_mul_monom_contDiff _ _ _).of_le (htop 1)
  have hsmk : ContDiff ℝ l (fun x ↦
      Analysis.taylorTrunc l (Analysis.Poly.eval Hk) (Analysis.linMap (Φ s) x)) := by
    rw [← Analysis.D3_1_eval_jet]; exact (Analysis.contDiff_eval_linMap _ _).of_le (htop l)
  have hsmk' : ContDiff ℝ l (fun x ↦ Analysis.Poly.eval Hk (Analysis.linMap (Φ s) x)) :=
    (Analysis.contDiff_eval_linMap _ _).of_le (htop l)
  have hsm1 : ContDiff ℝ l (fun x ↦ Analysis.Poly.eval H1 (Analysis.linMap (Φ s) x)) :=
    (Analysis.contDiff_eval_linMap _ _).of_le (htop l)
  have hptw : ∀ x : R2, -1 * Analysis.Poly.eval Hk (Analysis.linMap (Φ s) x) +
      1 * Analysis.Poly.eval H1 (Analysis.linMap (Φ s) x) =
      -1 * Analysis.advect (Analysis.wField k u Φ s) (fun y ↦
        (G s).eval (Analysis.linMap (Φ s) y)) x := by
    intro x
    rw [hAk, hA1]
    have hb := Analysis.advect_linMap_eq (G s).eval hC1 (fun z ↦
        Analysis.taylorTruncVec k (u s) z - Analysis.taylorTruncVec 1 (u s) z) (Φ s) hdetne x
    have hw : Analysis.advect (Analysis.wField k u Φ s) (fun y ↦
        (G s).eval (Analysis.linMap (Φ s) y)) x =
        Analysis.advect (fun y ↦ Analysis.linMap (Φ s)⁻¹
          ((fun z ↦ Analysis.taylorTruncVec k (u s) z - Analysis.taylorTruncVec 1 (u s) z)
            (Analysis.linMap (Φ s) y)))
          (fun y ↦ (G s).eval (Analysis.linMap (Φ s) y)) x := rfl
    rw [hw, ← hb]
    simp only [Analysis.advect, WithLp.ofLp_sub, Pi.sub_apply]
    ring
  have hJD : Analysis.jet l (fun x : R2 ↦
      -(Analysis.Poly.eval (Analysis.jet l
        (Analysis.advect (Analysis.taylorTruncVec k (u s)) (G s).eval))
        (Analysis.linMap (Φ s) x)) +
        Analysis.advect (Analysis.taylorTruncVec 1 (u s)) (G s).eval (Analysis.linMap (Φ s) x)) =
      -(Analysis.jet l (Analysis.advect (Analysis.wField k u Φ s) (fun y ↦
        (G s).eval (Analysis.linMap (Φ s) y)))) := by
    rw [← hAk, ← hA1, Analysis.D3_1_eval_jet]
    have e1 :
        (fun x : R2 ↦ -(Analysis.taylorTrunc l (Analysis.Poly.eval Hk) (Analysis.linMap (Φ s) x)) +
        Analysis.Poly.eval H1 (Analysis.linMap (Φ s) x)) =
        fun x ↦ -1 * Analysis.taylorTrunc l (Analysis.Poly.eval Hk) (Analysis.linMap (Φ s) x) +
          1 * Analysis.Poly.eval H1 (Analysis.linMap (Φ s) x) := by
      norm_num
    rw [e1, Analysis.D3_1_linear l _ _ hsmk hsm1, Analysis.jet_taylorTrunc_comp_linMap,
        ← Analysis.D3_1_linear l _ _ hsmk' hsm1,
      show (fun x ↦ -1 * Analysis.Poly.eval Hk (Analysis.linMap (Φ s) x) +
        1 * Analysis.Poly.eval H1 (Analysis.linMap (Φ s) x)) =
        fun x ↦ -1 * Analysis.advect (Analysis.wField k u Φ s) (fun y ↦
          (G s).eval (Analysis.linMap (Φ s) y))
          x from funext hptw,
      Analysis.jet_const_mul, neg_one_smul]
  have hTsm' : ∀ (k' : ℕ) (n : Fin 2), ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ Analysis.taylorTrunc k' (fun y ↦ u s y n) (Analysis.linMap (Φ s) x)) := by
    intro k' n; rw [← Analysis.D3_1_eval_jet]; exact Analysis.contDiff_eval_linMap _ _
  have hTsm : ∀ (k' : ℕ) (n : Fin 2),
      ContDiff ℝ k (fun x ↦ Analysis.taylorTrunc k' (fun y ↦ u s y n) (Analysis.linMap (Φ s) x)) :=
    fun k' n ↦ (hTsm' k' n).of_le (htop k)
  have hWm : ∀ m : Fin 2, (fun x ↦ Analysis.wField k u Φ s x m) = fun x ↦ ∑ n : Fin 2,
      ((Φ s)⁻¹ m n * Analysis.taylorTrunc k (fun y ↦ u s y n) (Analysis.linMap (Φ s) x) +
        (-(Φ s)⁻¹ m n) * Analysis.taylorTrunc 1 (fun y ↦ u s y n) (Analysis.linMap (Φ s) x)) := by
    intro m; funext x
    fin_cases m <;> simp [Analysis.wField, Analysis.linMap,
        Analysis.taylorTruncVec, Fin.sum_univ_two] <;> ring
  have hPkW : ∀ m : Fin 2, Analysis.taylorTrunc k (fun x ↦ Analysis.wField k u Φ s x m) = fun x ↦
      Analysis.wField k u Φ s x m := by
    intro m
    rw [hWm m, Analysis.LA8_aux1 k Finset.univ
      (fun n x ↦ (Φ s)⁻¹ m n * Analysis.taylorTrunc k (fun y ↦ u s y n) (Analysis.linMap (Φ s) x) +
        (-(Φ s)⁻¹ m n) * Analysis.taylorTrunc 1 (fun y ↦ u s y n) (Analysis.linMap (Φ s) x))
      (fun n _ ↦ (contDiff_const.mul (hTsm' k n)).add (contDiff_const.mul (hTsm' 1 n)))]
    funext x
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Analysis.taylorTrunc_linear k _ _ (hTsm k n) (hTsm 1 n),
        Analysis.taylorTrunc_taylorTrunc_comp_linMap, Analysis.taylorTrunc_taylorTrunc_comp_linMap,
        min_self, min_eq_right hk]
  have hPkWvec : Analysis.taylorTruncVec k (Analysis.wField k u Φ s) = Analysis.wField k u Φ s := by
    funext x; ext m
    fin_cases m
    · change Analysis.taylorTrunc k (fun y ↦ Analysis.wField k u Φ s y 0) x =
          Analysis.wField k u Φ s x 0
      rw [hPkW 0]
    · change Analysis.taylorTrunc k (fun y ↦ Analysis.wField k u Φ s y 1) x =
          Analysis.wField k u Φ s x 1
      rw [hPkW 1]
  have hevalF : Analysis.Poly.eval (Analysis.conjJet l G Φ s) =
      (fun y ↦ (G s).eval (Analysis.linMap (Φ s) y)) := by
    unfold Analysis.conjJet
    rw [Analysis.D3_1_eval_jet, Analysis.LA8]
    funext y
    rw [← Analysis.D3_1_eval_jet l (Analysis.Poly.eval (G s)), Analysis.D3_1_jet_eval]
  refine hderF.congr_deriv ?_
  calc ∑ ij : Analysis.Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1),
        ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
        (derivWithin (fun r ↦
          (G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
          (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
          (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) (uIcc t T)
        s) • Analysis.jet l (Analysis.monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)))
      = Analysis.jet l (fun x : R2 ↦ ∑ ij : Analysis.Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1),
        ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
        (derivWithin (fun r ↦
          (G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
          (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
          (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) (uIcc t T)
        s) * Analysis.monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) x) :=
        (Analysis.jet_sum_monom l Finset.univ (fun ij : Analysis.Idx l ↦
          Finset.range ((ij.val.1 : ℕ) + 1))
          (fun ij : Analysis.Idx l ↦ Finset.range ((ij.val.2 : ℕ) + 1))
            (fun (ij : Analysis.Idx l) a b ↦
            derivWithin (fun r ↦
              (G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
              (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
              (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) *
                ((ij.val.2 : ℕ).choose b : ℝ))) (uIcc t T) s)
          (fun (_ : Analysis.Idx l) a b ↦ a + b) (fun (ij : Analysis.Idx l) a b ↦
            (ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b))).symm
    _ = Analysis.jet l (fun x : R2 ↦
        -(Analysis.Poly.eval (Analysis.jet l
          (Analysis.advect (Analysis.taylorTruncVec k (u s)) (G s).eval))
          (Analysis.linMap (Φ s) x)) +
        Analysis.advect (Analysis.taylorTruncVec 1 (u s)) (G s).eval
          (Analysis.linMap (Φ s) x)) := by rw [hD]
    _ = -(Analysis.jet l (Analysis.advect (Analysis.wField k u Φ s) (fun y ↦
        (G s).eval (Analysis.linMap (Φ s) y)))) := hJD
    _ = Analysis.truncField k l (Analysis.wField k u Φ) s (Analysis.conjJet l G Φ s) := by
      rw [Analysis.D3_2_equiv, hPkWvec, hevalF]

/-- Induction step of the coefficient bound: from bounds on the coefficients of orders up to `n₀` it
bounds those of order `n₀ + 1` by `Dn1 M ^ (3 n₀ + 1) (1 + |T - s|) ^ n₀ max 1 U ^ n₀`. -/
private theorem abs_coeff_succ_le (k l : ℕ) (v : ℝ → R2 → R2) (t T : ℝ) (Wc Dn Dn1 M U : ℝ) (n₀ : ℕ)
    (hn₀ : 1 ≤ n₀) (hn₀l : n₀ + 1 ≤ l) (hM : 1 ≤ M) (hWc : 0 ≤ Wc) (hDn : 0 ≤ Dn)
    (hv0 : ∀ s ∈ uIcc t T, ∀ (m : Fin 2) (a b : ℕ), a + b ≤ 1 → Analysis.truncJet k (v s) m a b = 0)
    (hvb : ∀ s ∈ uIcc t T, ∀ (m : Fin 2) (a b : ℕ), 2 ≤ a + b → a + b ≤ n₀ + 1 →
      |Analysis.truncJet k (v s) m a b| ≤ Wc * M ^ (a + b + 1) * max 1 U)
    (F : ℝ → Analysis.Poly l) (hF : Analysis.SolvesTrunc k l v (uIcc t T) F) (θ : R2)
          (hdat : F T = Analysis.jet l (Analysis.linForm θ))
    (ih : ∀ s ∈ uIcc t T, ∀ i j : ℕ, 1 ≤ i + j → i + j ≤ n₀ →
      |(F s).coeff i j| ≤ Dn * M ^ (3 * (i + j) - 2) * (1 + |T - s|) ^ (i + j - 1) *
          max 1 U ^ (i + j - 1))
    (hstep : 2 ^ (n₀ + 2) * ((n₀ : ℝ) + 2) ^ 2 * Wc * Dn ≤ Dn1) :
    ∀ s ∈ uIcc t T, ∀ i j : ℕ, i + j = n₀ + 1 →
      |(F s).coeff i j| ≤ Dn1 * M ^ (3 * n₀ + 1) * (1 + |T - s|) ^ n₀ * max 1 U ^ n₀ := by
  obtain ⟨n, rfl⟩ : ∃ n, n₀ = n + 1 := ⟨n₀ - 1, by omega⟩
  have hDn1 : 0 ≤ Dn1 := le_trans (by positivity) hstep
  have hA : ∀ s ∈ uIcc t T, ∀ i j : ℕ, i + j = n + 1 + 1 →
      |(Analysis.truncField k l v s (F s)).coeff i j| ≤ 2 * ((↑(n + 1) : ℝ) + 2) ^ 2 * 2 ^ (n + 2) *
          Wc * Dn * M ^ (3 * (n + 1) + 1) * (1 + |T - s|) ^ n * max 1 U ^ (n + 1) := by
    intro s hs i j hij
    have hM1 : (1 : ℝ) ≤ max 1 U := le_max_left _ _
    have hP1' : (1 : ℝ) ≤ (1 + |T - s|) := by linarith [abs_nonneg (T - s)]
    have hB0 : (0 : ℝ) ≤ 2 ^ (n + 2) * Wc * Dn * M ^ (3 * (n + 1) + 1) * (1 + |T - s|) ^ n *
        max 1 U ^ (n + 1) := by positivity
    have key : ∀ (m : Fin 2) (a b p q : ℕ), a ∈ Finset.range (i + 1) → b ∈ Finset.range (j + 1) →
        p + q + (a + b) = n + 3 →
        |Analysis.truncJet k (v s) m a b *
            ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
          (F s).coeff p q / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))| ≤
            2 ^ (n + 2) * Wc * Dn * M ^ (3 * (n + 1) + 1) * (1 + |T - s|) ^ n *
            max 1 U ^ (n + 1) := by
      intro m a b p q ha hb hpq
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      by_cases hab : a + b ≤ 1
      · rw [hv0 s hs m a b hab, zero_mul, zero_mul, zero_div, abs_zero]; exact hB0
      have hpq1 : 1 ≤ p + q := by omega
      have hpqn : p + q ≤ n + 1 := by omega
      have htJ : |Analysis.truncJet k (v s) m a b| ≤ Wc * M ^ (a + b + 1) * max 1 U :=
        hvb s hs m a b (by omega) (by omega)
      have hg := ih s hs p q hpq1 hpqn
      have hratio :
          ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) /
          ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b)) =
            (i.choose a : ℝ) * (j.choose b : ℝ) := by
        rw [← Analysis.factorial_div_eq_choose i a (by omega),
            ← Analysis.factorial_div_eq_choose j b (by omega)]
        field_simp
      have hch : (i.choose a : ℝ) * (j.choose b : ℝ) ≤ 2 ^ (n + 2) := by
        have h1 : (i.choose a : ℝ) ≤ 2 ^ i := by exact_mod_cast Nat.choose_le_two_pow i a
        have h2 : (j.choose b : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow j b
        calc (i.choose a : ℝ) * (j.choose b : ℝ) ≤ 2 ^ i * 2 ^ j :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 2 ^ (n + 2) := by rw [← pow_add, show i + j = n + 2 by omega]
      have hMpow : M ^ (a + b + 1) * M ^ (3 * (p + q) - 2) ≤ M ^ (3 * (n + 1) + 1) := by
        rw [← pow_add]; exact pow_le_pow_right₀ hM (by omega)
      have hPpow : (1 + |T - s|) ^ (p + q - 1) ≤ (1 + |T - s|) ^ n :=
        pow_le_pow_right₀ hP1' (by omega)
      have hMUpow : max 1 U * max 1 U ^ (p + q - 1) ≤ max 1 U ^ (n + 1) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hM1 (by omega)
      rw [show ∀ x y z w : ℝ, x * y * z / w = x * z * (y / w) from fun x y z w ↦ by ring, hratio]
      simp only [abs_mul, Nat.abs_cast]
      calc _ ≤ (Wc * M ^ (a + b + 1) * max 1 U) *
            (Dn * M ^ (3 * (p + q) - 2) * (1 + |T - s|) ^ (p + q - 1) * max 1 U ^ (p + q - 1)) * 2 ^
              (n + 2) :=
            mul_le_mul (mul_le_mul htJ hg (abs_nonneg _) (by positivity)) hch (by positivity)
              (by positivity)
        _ = 2 ^ (n + 2) * Wc * Dn * (M ^ (a + b + 1) * M ^ (3 * (p + q) - 2)) *
            (1 + |T - s|) ^ (p + q - 1) *
            (max 1 U * max 1 U ^ (p + q - 1)) := by ring
        _ ≤ 2 ^ (n + 2) * Wc * Dn * M ^ (3 * (n + 1) + 1) * (1 + |T - s|) ^ n * max 1 U ^ (n + 1) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hMpow (by positivity)) hPpow
              (by positivity) (by positivity)) hMUpow (by positivity) (by positivity)
    have key1 : ∀ a ∈ Finset.range (i + 1), ∀ b ∈ Finset.range (j + 1),
        |Analysis.truncJet k (v s) 0 a b *
            ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
          (F s).coeff (i - a + 1) (j - b) / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))| ≤
            2 ^ (n + 2) * Wc * Dn * M ^ (3 * (n + 1) + 1) * (1 + |T - s|) ^ n * max 1 U ^ (n + 1) :=
      fun a ha b hb ↦ key 0 a b _ _ ha hb
        (by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
    have key2 : ∀ a ∈ Finset.range (i + 1), ∀ b ∈ Finset.range (j + 1),
        |Analysis.truncJet k (v s) 1 a b *
            ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
          (F s).coeff (i - a) (j - b + 1) / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))| ≤
            2 ^ (n + 2) * Wc * Dn * M ^ (3 * (n + 1) + 1) * (1 + |T - s|) ^ n * max 1 U ^ (n + 1) :=
      fun a ha b hb ↦ key 1 a b _ _ ha hb
        (by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
    have hcnt : ((i : ℝ) + 1) * ((j : ℝ) + 1) ≤ ((↑(n + 1) : ℝ) + 2) ^ 2 := by
      have h : (i + 1) * (j + 1) ≤ (n + 1 + 2) ^ 2 := by nlinarith [hij]
      exact_mod_cast h
    have hl' : i + j ≤ l := by omega
    rw [Analysis.Poly.coeff, dite_eq_left hl']
    simp only [Analysis.truncField, Analysis.Poly.ofFn]
    rw [← neg_add', abs_neg]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (Analysis.abs_sum_range_sum_range_le i j _ _ key1)
        (Analysis.abs_sum_range_sum_range_le i j _ _ key2)).trans ?_
    have h2 := mul_le_mul_of_nonneg_right hcnt hB0
    have e : 2 * ((↑(n + 1) : ℝ) + 2) ^ 2 * 2 ^ (n + 2) * Wc * Dn * M ^ (3 * (n + 1) + 1) *
        (1 + |T - s|) ^ n * max 1 U ^ (n + 1) =
        2 * (((↑(n + 1) : ℝ) + 2) ^ 2 *
          (2 ^ (n + 2) * Wc * Dn * M ^ (3 * (n + 1) + 1) * (1 + |T - s|) ^
            n * max 1 U ^ (n + 1))) := by ring
    rw [e]; linarith
  intro s hs i j hij
  have hl' : i + j ≤ l := by omega
  set idx : Analysis.Idx l := ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hl'⟩
  have hco : ∀ P : Analysis.Poly l, P.coeff i j = P idx := by
    intro P; rw [Analysis.Poly.coeff, dite_eq_left hl']
  have hsub : uIcc s T ⊆ uIcc t T := uIcc_subset_uIcc hs right_mem_uIcc
  have hder : ∀ r ∈ uIcc s T,
      HasDerivWithinAt (fun r ↦ F r idx) (Analysis.truncField k l v r (F r) idx) (uIcc s T) r :=
    fun r hr ↦ (hasDerivWithinAt_pi.mp (hF r (hsub hr)) idx).mono hsub
  have hbound : ∀ r ∈ uIcc s T, ‖Analysis.truncField k l v r (F r) idx‖ ≤
      2 * ((↑(n + 1) : ℝ) + 2) ^ 2 * 2 ^ (n + 2) * Wc * Dn * M ^ (3 * (n + 1) + 1) * (1 + |T - s|) ^
      n * max 1 U ^ (n + 1) := by
    intro r hr
    rw [Real.norm_eq_abs, ← hco (Analysis.truncField k l v r (F r))]
    refine (hA r (hsub hr) i j hij).trans ?_
    have hrs : |T - r| ≤ |T - s| := abs_sub_right_of_mem_uIcc hr
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_uIcc s T)
    right_mem_uIcc left_mem_uIcc
  have hT0 : F T idx = 0 := by
    rw [← hco (F T), hdat, Analysis.jet_linForm, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [hT0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm s T] at hmv
  rw [hco]
  have hTs : |T - s| ≤ (1 + |T - s|) := by linarith [abs_nonneg (T - s)]
  calc |F s idx| ≤ 2 * ((↑(n + 1) : ℝ) + 2) ^ 2 * 2 ^ (n + 2) * Wc * Dn * M ^ (3 * (n + 1) + 1) *
        (1 + |T - s|) ^ n * max 1 U ^ (n + 1) * |T - s| := hmv
    _ = (2 ^ (n + 1 + 2) * ((↑(n + 1) : ℝ) + 2) ^ 2 * Wc * Dn) *
          (M ^ (3 * (n + 1) + 1) * max 1 U ^ (n + 1) * (1 + |T - s|) ^ n * |T - s|) := by ring
    _ ≤ Dn1 * (M ^ (3 * (n + 1) + 1) * max 1 U ^ (n + 1) * (1 + |T - s|) ^ n * (1 + |T - s|)) :=
        mul_le_mul hstep (mul_le_mul_of_nonneg_left hTs (by positivity)) (by positivity) hDn1
    _ = Dn1 * M ^ (3 * (n + 1) + 1) * (1 + |T - s|) ^ (n + 1) * max 1 U ^ (n + 1) := by ring

/-- Coefficient bound for conjugated jets: if the final jet is linear with bounded slope, every
coefficient of order `i + j` is at most
`C (i + j) M ^ (3 (i + j) - 2) (1 + |T - s|) ^ (i + j - 1) max 1 U ^ (i + j - 1)`. -/
private theorem exists_conjJet_coeff_le : ∃ C : ℕ → ℝ, (∀ n, 1 ≤ C n) ∧ ∀ (k l : ℕ), 1 ≤ k → 1 ≤ l →
    ∀ (u : ℝ → R2 → R2) (t T : ℝ), (∀ s ∈ uIcc t T, u s 0 = 0) →
    ∀ (U : ℝ), 0 ≤ U →
    (∀ s ∈ uIcc t T, ∀ (n : Fin 2) (i j : ℕ), 2 ≤ i + j → i + j ≤ k →
      |Analysis.vjet (u s) n i j| ≤ U) →
    ∀ (G : ℝ → Analysis.Poly l), Analysis.SolvesTrunc k l u (uIcc t T) G →
    ∀ (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      Analysis.IsFundamental (fun s ↦ Analysis.jacobianAtZero (u s)) t Φ (uIcc t T) →
    (∀ s ∈ uIcc t T, Matrix.det (Φ s) ≠ 0) →
    ∀ (M : ℝ), 1 ≤ M → (∀ s ∈ uIcc t T, ∀ i j : Fin 2, |Φ s i j| ≤ M ∧ |(Φ s)⁻¹ i j| ≤ M) →
    ∀ (θ : R2), |θ 0| ≤ 4 * M ∧ |θ 1| ≤ 4 * M → Analysis.conjJet l G Φ T =
      Analysis.jet l (Analysis.linForm θ) →
    ∀ s ∈ uIcc t T, ∀ i j : ℕ, 1 ≤ i + j → i + j ≤ l →
      |(Analysis.conjJet l G Φ s).coeff i j| ≤
        C (i + j) * M ^ (3 * (i + j) - 2) * (1 + |T - s|) ^ (i + j - 1) * max 1 U ^
          (i + j - 1) := by
  set Cw : ℕ → ℝ := fun d ↦ 2 * ((((d : ℕ) : ℝ) + 1) ^ 3 * 2 ^ d * (Nat.factorial d : ℝ)) with hCw
  set B : ℕ → ℝ := fun n ↦ 2 ^ (n + 2) * ((n : ℝ) + 2) ^ 2 *
      (1 + ∑ m ∈ Finset.range (n + 1), Cw m) with hB
  have hCw0 : ∀ d, 0 ≤ Cw d := fun d ↦ by positivity
  have hW0 : ∀ n : ℕ, 0 ≤ ∑ m ∈ Finset.range (n + 1), Cw m :=
    fun n ↦ Finset.sum_nonneg fun m _ ↦ hCw0 m
  have hWge : ∀ n d : ℕ, d ≤ n → Cw d ≤ ∑ m ∈ Finset.range (n + 1), Cw m := fun n d h ↦
    Finset.single_le_sum (f := Cw) (fun m _ ↦ hCw0 m) (Finset.mem_range.mpr (by omega))
  have hWmono : ∀ n n' : ℕ, n ≤ n' → ∑ m ∈ Finset.range (n + 1), Cw m ≤
      ∑ m ∈ Finset.range (n' + 1), Cw m :=
    fun n n' h ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun m _ _ ↦ hCw0 m)
  have hB1 : ∀ n : ℕ, 1 ≤ B n := by
    intro n
    have h1 : (1 : ℝ) ≤ 2 ^ (n + 2) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h3 : (1 : ℝ) ≤ 1 + ∑ m ∈ Finset.range (n + 1), Cw m := by linarith [hW0 n]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hB4 : 4 ≤ B 1 := by norm_num
  have hBmono : ∀ n n' : ℕ, n ≤ n' → B n ≤ B n' := by
    intro n n' h
    have h1 : (2 : ℝ) ^ (n + 2) ≤ 2 ^ (n' + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : ((n : ℝ) + 2) ^ 2 ≤ ((n' : ℝ) + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (by have h' : (n : ℝ) ≤ n' := (by exact_mod_cast h); linarith) 2
    have h3 : 1 + ∑ m ∈ Finset.range (n + 1), Cw m ≤ 1 + ∑ m ∈ Finset.range (n' + 1), Cw m := by
      grind
    exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by linarith [hW0 n])
      (by positivity)
  have hCmono : ∀ m n : ℕ, m ≤ n → B m ^ m ≤ B n ^ n := fun m n hmn ↦
    (pow_le_pow_left₀ (le_trans zero_le_one (hB1 m)) (hBmono m n hmn) m).trans
      (pow_le_pow_right₀ (hB1 n) hmn)
  refine ⟨fun n ↦ B n ^ n, fun n ↦ one_le_pow₀ (hB1 n), ?_⟩
  intro k l hk hl u t T h0 U hU0 hu G hG Φ hΦ hdet M hM1 hMM θ hθ hdat s₀ hs₀ i₀ j₀ h1₀ hl₀
  dsimp only
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  have hI : uIcc T t = uIcc t T := Set.uIcc_comm T t
  have hFw : Analysis.SolvesTrunc k l (Analysis.wField k u Φ) (uIcc t T)
      (Analysis.conjJet l G Φ) := by
    have h := solvesTrunc_wField_conjJet k l hk u T t (by rw [hI]; exact h0) G
        (by rw [hI]; exact hG) Φ
      (by rw [hI]; exact hΦ) (by rw [hI]; exact hdet)
    rw [hI] at h
    exact h
  have hP1w : Analysis.P1Vanishes (Analysis.wField k u Φ) (uIcc t T) :=
    p1Vanishes_wField k hk u Φ _
  have hv0 : ∀ s ∈ uIcc t T, ∀ (m : Fin 2) (a b : ℕ), a + b ≤ 1 →
      Analysis.truncJet k (Analysis.wField k u Φ s) m a b = 0 := by
    intro s hs m a b hab
    unfold Analysis.truncJet
    split_ifs
    · exact hP1w s hs m a b hab
    · rfl
  have hvb : ∀ (N : ℕ), ∀ s ∈ uIcc t T, ∀ (m : Fin 2) (a b : ℕ), 2 ≤ a + b → a + b ≤ N →
      |Analysis.truncJet k (Analysis.wField k u Φ s) m a b| ≤
          (∑ m ∈ Finset.range (N + 1), Cw m) * M ^
          (a + b + 1) * max 1 U := by
    intro N s hs m a b h2 hN
    have hnn : (0 : ℝ) ≤ (∑ m ∈ Finset.range (N + 1), Cw m) * M ^ (a + b + 1) * max 1 U := by
      positivity
    unfold Analysis.truncJet
    split_ifs with habk
    · calc |Analysis.vjet (Analysis.wField k u Φ s) m a b| ≤ Cw (a + b) * M ^ (a + b + 1) * U :=
            abs_vjet_wField_le k u Φ s M U hM0 hU0 (hMM s hs) m a b h2 habk
              (fun n i j hij ↦ hu s hs n i j (by omega) (by omega))
        _ ≤ (∑ m ∈ Finset.range (N + 1), Cw m) * M ^ (a + b + 1) * max 1 U :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hWge N (a + b) hN) (by positivity))
              (le_max_right _ _) hU0 (by have := hW0 N; positivity)
    · rw [abs_zero]; exact hnn
  have main : ∀ n : ℕ, 1 ≤ n → n ≤ l → ∀ s ∈ uIcc t T, ∀ i j : ℕ, 1 ≤ i + j → i + j ≤ n →
      |(Analysis.conjJet l G Φ s).coeff i j| ≤
        B (i + j) ^ (i + j) * M ^ (3 * (i + j) - 2) * (1 + |T - s|) ^ (i + j - 1) * max 1 U ^
          (i + j - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
        intro hl1 s hs i j h1 h2
        obtain ⟨h10, h01⟩ := Analysis.linearCoeff_eq_of_p1Vanishes k l hl1 (Analysis.wField k u Φ) t
            T hP1w (Analysis.conjJet l G Φ)
            hFw θ hdat s hs
        have hBM : 4 * M ≤ B 1 * M := by nlinarith [mul_nonneg (sub_nonneg.mpr hB4) hM0]
        rcases (show (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [h10]
          have h' : |θ 0| ≤ B 1 * M := hθ.1.trans hBM
          simpa using h'
        · rw [h01]
          have h' : |θ 1| ≤ B 1 * M := hθ.2.trans hBM
          simpa using h'
    | succ n hn ih =>
        intro hl1 s hs i j h1 h2
        rcases (show i + j ≤ n ∨ i + j = n + 1 by omega) with h | h
        · exact ih (by omega) s hs i j h1 h
        · have ih' : ∀ s ∈ uIcc t T, ∀ i j : ℕ, 1 ≤ i + j → i + j ≤ n →
              |(Analysis.conjJet l G Φ s).coeff i j| ≤ B n ^ n * M ^ (3 * (i + j) - 2) *
                (1 + |T - s|) ^ (i + j - 1) * max 1 U ^ (i + j - 1) := by
            intro s hs i j h1 h2
            refine (ih (by omega) s hs i j h1 h2).trans ?_
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (hCmono _ _ h2) (by positivity)
          have hstep : 2 ^ (n + 2) * ((n : ℝ) + 2) ^ 2 *
              (∑ m ∈ Finset.range ((n + 1) + 1), Cw m) * B n ^ n ≤
              B (n + 1) ^ (n + 1) := by
            rw [show B (n + 1) ^ (n + 1) = B (n + 1) * B (n + 1) ^ n from pow_succ' _ _]
            have hfac : 2 ^ (n + 2) * ((n : ℝ) + 2) ^ 2 * (∑ m ∈ Finset.range ((n + 1) + 1), Cw m) ≤
                B (n + 1) := by
              have h1 : (2 : ℝ) ^ (n + 2) ≤ 2 ^ (n + 1 + 2) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have h2 : ((n : ℝ) + 2) ^ 2 ≤ ((↑(n + 1) : ℝ) + 2) ^ 2 :=
                pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2
              have h3 : ∑ m ∈ Finset.range ((n + 1) + 1), Cw m ≤
                  1 + ∑ m ∈ Finset.range ((n + 1) + 1), Cw m := by
                norm_num
              exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (hW0 _)
                  (by positivity)
            exact mul_le_mul hfac (pow_le_pow_left₀ (le_trans zero_le_one (hB1 n))
                (hBmono n (n + 1) (by omega)) n)
              (by positivity) (le_trans zero_le_one (hB1 _))
          have hres := abs_coeff_succ_le k l (Analysis.wField k u Φ) t T
              (∑ m ∈ Finset.range ((n + 1) + 1), Cw m)
            (B n ^ n) (B (n + 1) ^ (n + 1)) M U n hn hl1 hM1 (hW0 _) (by positivity)
              hv0 (hvb (n + 1))
            (Analysis.conjJet l G Φ) hFw θ hdat ih' hstep s hs i j h
          rw [h]
          have e3 : 3 * (n + 1) - 2 = 3 * n + 1 := by omega
          rw [e3, show n + 1 - 1 = n by omega]
          exact hres
  exact main l hl le_rfl s₀ hs₀ i₀ j₀ h1₀ hl₀

/-- A coefficient of degree zero of a polynomial is its value at the origin. -/
private theorem coeff_zero_eq_poly_eval_zero {M : ℕ} (G : Analysis.Poly M) (ij : Analysis.Idx M)
    (h : (ij.val.1 : ℕ) + ij.val.2 = 0) : G ij = Analysis.Poly.eval G 0 := by
  unfold Analysis.Poly.eval
  rw [Finset.sum_eq_single ij]
  · have h1 : (ij.val.1 : ℕ) = 0 := by omega
    have h2 : (ij.val.2 : ℕ) = 0 := by omega
    simp [h1, h2]
  · intro ab _ hne
    have hne' : (ab.val.1 : ℕ) ≠ 0 ∨ (ab.val.2 : ℕ) ≠ 0 := by grind
    rcases hne' with ha | hb
    · simp [zero_pow ha]
    · simp [zero_pow hb]
  · intro hnot; exact absurd (Finset.mem_univ ij) hnot

/-- The jet of a linear form composed with a linear map is the linear form of the transposed vector.
-/
private theorem jet_linForm_comp_linMap (M : ℕ) (hM : 1 ≤ M) (θ : R2)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Analysis.jet M (fun x ↦ Analysis.Poly.eval (Analysis.jet M (Analysis.linForm θ))
      (Analysis.linMap A x)) =
      Analysis.jet M (Analysis.linForm
        (!₂[θ 0 * A 0 0 + θ 1 * A 1 0, θ 0 * A 0 1 + θ 1 * A 1 1])) := by
  have htop : ((M : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hlin : Analysis.taylorTrunc M (Analysis.linForm θ) = Analysis.linForm θ := by
    have h : Analysis.linForm θ = fun x ↦
        θ 0 * Analysis.monom 1 0 x + θ 1 * Analysis.monom 0 1 x := by
      funext x; simp [Analysis.linForm, Analysis.monom]
    rw [h, Analysis.taylorTrunc_linear M _ _ ((Analysis.monom_contDiff 1 0).of_le htop)
        ((Analysis.monom_contDiff 0 1).of_le htop)]
    have h1 := Analysis.LA8_aux2 M 1 0 1
    have h2 := Analysis.LA8_aux2 M 0 1 1
    simp only [one_mul] at h1 h2
    funext x
    rw [show Analysis.taylorTrunc M (Analysis.monom 1 0) =
        Analysis.taylorTrunc M (fun y ↦ Analysis.monom 1 0 y) from rfl, h1,
      show Analysis.taylorTrunc M (Analysis.monom 0 1) =
        Analysis.taylorTrunc M (fun y ↦ Analysis.monom 0 1 y) from rfl, h2]
    simp only [ite_eq_left (show 1 + 0 ≤ M by omega)]
  rw [Analysis.D3_1_eval_jet, hlin]
  congr 1
  funext x
  simp [Analysis.linForm, Analysis.linMap]
  ring

/-- Coefficient bound for the transported phase on the ring: each coefficient of degree `n ≥ 1` is
at most `Cg n γ ^ (3 n - 2) (1 + |t - tIn|) ^ (n - 1) max 1 P ^ (n - 1)`. -/
private theorem exists_abs_Xt_coeff_le (M : ℕ) : ∃ Cg : ℕ → ℝ, (∀ n, 1 ≤ Cg n) ∧
    ∀ (κ : ℝ) (g : RingGeom) (B : NodeBackground g) (R : NodeRecipeKin κ M B) (γ P T : ℝ),
      KinBoundsHypRing R γ P T →
    ∀ t ∈ Icc B.tIn B.τ, ∀ ij : Analysis.Idx M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 →
      |(R.Xt t) ij| ≤ Cg (ij.val.1 + ij.val.2) * γ ^ (3 * ((ij.val.1 : ℕ) + ij.val.2) - 2) *
        (1 + |B.tIn - t|) ^ ((ij.val.1 : ℕ) + ij.val.2 - 1) * max 1 P ^
          ((ij.val.1 : ℕ) + ij.val.2 - 1) := by
  obtain ⟨Cg, hCg1, hCg⟩ := exists_conjJet_coeff_le
  refine ⟨Cg, hCg1, ?_⟩
  intro κ g B R γ P T hL t ht ij h1
  have hB := hL.wf
  have hP1 := hL.one_le_P
  have hγ1 := hL.one_le_γ
  have hM1 : 1 ≤ M := le_trans h1 ij.property
  have hI : uIcc t B.tIn = Icc B.tIn t := by rw [Set.uIcc_comm]; exact Set.uIcc_of_le ht.1
  have hsub : uIcc t B.tIn ⊆ Icc B.tIn B.τ := by rw [hI]; exact Icc_subset_Icc_right ht.2
  set Φt : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of fun i j : Fin 2 ↦ R.Phi s t (e j) i
  have h0 : ∀ s ∈ uIcc t B.tIn, B.U s 0 = 0 := fun s hs ↦ hB.restU s (hsub hs)
  have hu : ∀ s ∈ uIcc t B.tIn, ∀ (n : Fin 2) (i j : ℕ), 2 ≤ i + j → i + j ≤ M →
      |Analysis.vjet (B.U s) n i j| ≤ P := fun s hs n i j h2 hM ↦
          hL.gaugeJet s (hsub hs) n i j h2 hM
  have hG : Analysis.SolvesTrunc M M B.U (uIcc t B.tIn) R.Xt :=
    fun s hs ↦ (R.phase.solves s (hsub hs)).mono hsub
  have hΦ : Analysis.IsFundamental (fun s ↦ Analysis.jacobianAtZero (B.U s)) t Φt (uIcc t B.tIn) :=
    isFundamental_phi_matrix R hB t ht
  have hMM' := abs_phi_matrix_le R γ P T hL t ht
  have hdet : ∀ s ∈ uIcc t B.tIn, Matrix.det (Φt s) ≠ 0 := by
    intro s hs hz
    have := congrArg Matrix.det (hMM' s hs).1
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hMM : ∀ s ∈ uIcc t B.tIn, ∀ i j : Fin 2, |Φt s i j| ≤ γ ∧ |(Φt s)⁻¹ i j| ≤ γ :=
    fun s hs ↦ (hMM' s hs).2
  set θ : R2 := B.seedDir
  have hθ : |θ 0| ≤ 2 ∧ |θ 1| ≤ 2 := B.abs_seedDir_le
  have hdat : R.Xt B.tIn = Analysis.jet M (Analysis.linForm θ) := R.phase.datum
  set θ' : R2 := !₂[θ 0 * Φt B.tIn 0 0 + θ 1 * Φt B.tIn 1 0,
      θ 0 * Φt B.tIn 0 1 + θ 1 * Φt B.tIn 1 1]
    with hθ'
  have hdat' : Analysis.conjJet M R.Xt Φt B.tIn = Analysis.jet M (Analysis.linForm θ') := by
    unfold Analysis.conjJet
    rw [hdat, hθ']
    exact jet_linForm_comp_linMap M hM1 θ (Φt B.tIn)
  have hθ' : |θ' 0| ≤ 4 * γ ∧ |θ' 1| ≤ 4 * γ := by
    have hb := hMM B.tIn right_mem_uIcc
    have e0 : θ' 0 = θ 0 * Φt B.tIn 0 0 + θ 1 * Φt B.tIn 1 0 := by simp [hθ']
    have e1 : θ' 1 = θ 0 * Φt B.tIn 0 1 + θ 1 * Φt B.tIn 1 1 := by simp [hθ']
    constructor
    · rw [e0]
      calc |θ 0 * Φt B.tIn 0 0 + θ 1 * Φt B.tIn 1 0|
          ≤ |θ 0| * |Φt B.tIn 0 0| + |θ 1| * |Φt B.tIn 1 0| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ 2 * γ + 2 * γ := add_le_add (mul_le_mul hθ.1 (hb 0 0).1 (abs_nonneg _) (by norm_num))
            (mul_le_mul hθ.2 (hb 1 0).1 (abs_nonneg _) (by norm_num))
        _ = 4 * γ := by ring
    · rw [e1]
      calc |θ 0 * Φt B.tIn 0 1 + θ 1 * Φt B.tIn 1 1|
          ≤ |θ 0| * |Φt B.tIn 0 1| + |θ 1| * |Φt B.tIn 1 1| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ 2 * γ + 2 * γ := add_le_add (mul_le_mul hθ.1 (hb 0 1).1 (abs_nonneg _) (by norm_num))
            (mul_le_mul hθ.2 (hb 1 1).1 (abs_nonneg _) (by norm_num))
        _ = 4 * γ := by ring
  have hmain := hCg M M hM1 hM1 B.U t B.tIn h0 P (by linarith) hu R.Xt hG Φt hΦ hdet
      γ hγ1 hMM θ' hθ'
    hdat' t left_mem_uIcc ij.val.1 ij.val.2 h1 ij.property
  have hid : Analysis.conjJet M R.Xt Φt t = R.Xt t := by
    unfold Analysis.conjJet
    have h1 : ∀ x : R2, Analysis.linMap (Φt t) x = x := by
      intro x; rw [hΦ.1]; ext i; fin_cases i <;> simp [Analysis.linMap]
    simp only [h1]
    exact Analysis.D3_1_jet_eval M (R.Xt t)
  have hc : (R.Xt t) ij = (R.Xt t).coeff ij.val.1 ij.val.2 := by
    obtain ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij'⟩ := ij
    simp [Analysis.Poly.coeff, hij']
  rw [hc, ← hid]
  exact hmain

/-- Lemma 4.3 on the ring, the coefficient bound: the homogeneous part of degree `k ≤ M` of the
phase has norm at most `C k γ ^ (k ^ 2) (1 + T) ^ k P ^ k`. -/
theorem exists_hnorm_Xt_homog_le : ∀ M : ℕ, ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (κ : ℝ) (g : RingGeom) (B : NodeBackground g) (R : NodeRecipeKin κ M B) (γ P T : ℝ),
      KinBoundsHypRing R γ P T →
    ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ M,
      Layer.hnorm ((R.Xt t).homog k) ≤ C k * γ ^ (k ^ 2) * (1 + T) ^ k * P ^ k := by
  intro M
  obtain ⟨Cg, hCg1, hCg⟩ := exists_abs_Xt_coeff_le M
  refine ⟨fun k ↦ ((M : ℝ) + 1) ^ 2 * Cg k, fun k ↦ by
    have := hCg1 k; positivity, ?_⟩
  intro κ g B R γ P T hL t ht k _
  dsimp only
  have hB := hL.wf
  have hγ1 := hL.one_le_γ
  have hP1 := hL.one_le_P
  have hT0 : 0 ≤ T := by linarith [hL.era, hB.tIn_lt]
  have hCk0 : 0 ≤ Cg k := le_trans zero_le_one (hCg1 k)
  set Bd : ℝ := Cg k * γ ^ (k ^ 2) * (1 + T) ^ k * P ^ k with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  have hgoal : Layer.hnorm ((R.Xt t).homog k) ≤ ((M : ℝ) + 1) ^ 2 * Bd := by
    refine Layer.hnorm_le_of_abs_coeff_le _ Bd hBd0 ?_
    intro ij
    unfold Analysis.Poly.homog
    split_ifs with hij
    swap
    · simpa using hBd0
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · rw [hk0] at hij
      rw [coeff_zero_eq_poly_eval_zero (R.Xt t) ij hij]
      have hz : Analysis.Poly.eval (R.Xt t) 0 = 0 := X_apply_zero R hB t ht
      rw [hz, abs_zero]
      exact hBd0
    have hmain := hCg κ g B R γ P T hL t ht ij (by omega)
    rw [hij] at hmain
    refine hmain.trans ?_
    have hmax : max 1 P = P := max_eq_right hP1
    have hts : |B.tIn - t| ≤ T := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2, hL.era]
    have h2 : γ ^ (3 * k - 2) ≤ γ ^ (k ^ 2) :=
      pow_le_pow_right₀ hγ1 (Layer.three_mul_sub_two_le_sq k)
    have h3 : (1 + |B.tIn - t|) ^ (k - 1) ≤ (1 + T) ^ k :=
      (pow_le_pow_left₀ (by positivity) (by linarith) (k - 1)).trans
        (pow_le_pow_right₀ (by linarith) (Nat.sub_le k 1))
    have h4 : max 1 P ^ (k - 1) ≤ P ^ k := by
      rw [hmax]; exact pow_le_pow_right₀ hP1 (Nat.sub_le k 1)
    calc Cg k * γ ^ (3 * k - 2) * (1 + |B.tIn - t|) ^ (k - 1) * max 1 P ^ (k - 1)
        ≤ Cg k * γ ^ (k ^ 2) * (1 + T) ^ k * P ^ k := by
          have : 0 ≤ γ ^ (3 * k - 2) := by positivity
          have : 0 ≤ (1 + |B.tIn - t|) ^ (k - 1) := by positivity
          have : 0 ≤ max 1 P ^ (k - 1) := by positivity
          gcongr
      _ = Bd := by rw [hBd]
  calc Layer.hnorm ((R.Xt t).homog k) ≤ ((M : ℝ) + 1) ^ 2 * Bd := hgoal
    _ = ((M : ℝ) + 1) ^ 2 * Cg k * γ ^ (k ^ 2) * (1 + T) ^ k * P ^ k := by rw [hBd]; ring

end Layer
end Ring
end EulerBlowup
