/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.ConstMul
import BoussinesqBlowup.Analysis.DiffToolkit
import EulerBlowup.Layer.Products
import EulerBlowup.Layer.Velocity.Bounds
import PDE.FDeriv.PartialDeriv.Support.Iterated

import EulerBlowup.Geometry.Objects
import EulerBlowup.Geometry.Merid
public import EulerBlowup.Layer.Recipe.GamUpTo
import EulerBlowup.Layer.Recipe.Tables
import BoussinesqBlowup.Layer.Force.InsertionLeak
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The velocity norm and the force of the last piece

We define the ring velocity norm `velCnormRing` and prove its triangle inequality
(`velCnormRing_add`) and Lemma 4.8 (h) on the ring: the force that the last piece leaves, `Ftilde`
at level `M`, is at most `N ^ (-1)` in the norm of the layer (`cnorm_last_error_le_ring`). We also
prove lemmas that Lemma 4.8 (d) uses.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE

variable {g : RingGeom}

/-- The velocity norm of a ring layer: the `C^m` norm of a velocity field on the half-plane `r > 0`
of offsets from the node. -/
@[expose] def velCnormRing (g : RingGeom) (xc : R2) (m : ℕ) (v : R2 → R2) : ℝ≥0∞ :=
  cnormVOn (halfPlaneN g xc) m v

/-- The velocity form of a vorticity force: the velocity law recentred at the node applied to it. -/
@[expose]
def velFormRing (Kop : (R2 → ℝ) → R2 → R2) (xc : R2) (Fω : R2 → ℝ) : R2 → R2 := KN Kop xc Fω

/-- The half-plane `r > 0` of offsets from a node is open. -/
theorem velCnormRing_add_s_pot_9_aux_open (g : RingGeom) (xc : R2) : IsOpen (halfPlaneN g xc) := by
  have hc : Continuous (fun x : R2 ↦ g.radN xc x) := by
    unfold RingGeom.radN RingGeom.rad Ring3D.rr
    fun_prop
  exact isOpen_lt continuous_const hc

/-- Triangle inequality for the ring velocity norm of fields smooth on the half-plane `r > 0`. -/
theorem velCnormRing_add (g : RingGeom) (xc : R2) (m : ℕ) (v w : R2 → R2)
    (hv : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ v x i) (halfPlaneN g xc))
    (hw : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ w x i) (halfPlaneN g xc)) :
    velCnormRing g xc m (fun x ↦ v x + w x) ≤ velCnormRing g xc m v + velCnormRing g xc m w := by
  have hS := velCnormRing_add_s_pot_9_aux_open g xc
  have hcomp : ∀ i : Fin 2, Analysis.cnormOn (halfPlaneN g xc) m (fun x ↦ (v x + w x) i) ≤
      Analysis.cnormOn (halfPlaneN g xc) m (fun x ↦ v x i) +
        Analysis.cnormOn (halfPlaneN g xc) m (fun x ↦ w x i) := by
    intro i
    have heq := BoussinesqBlowup.Evolution.cnormOn_add_le_aux_eq hS (hv i) (hw i)
    have e0 : (fun x ↦ (v x + w x) i) = fun x ↦ v x i + w x i := by rfl
    rw [e0]
    unfold Analysis.cnormOn
    refine iSup₂_le fun u hu ↦ iSup₂_le fun x hx ↦ ?_
    rw [heq u hx]
    calc (‖iteratedPartialDeriv u (fun x ↦ v x i) x +
        iteratedPartialDeriv u (fun x ↦ w x i) x‖₊ : ℝ≥0∞)
        ≤ (‖iteratedPartialDeriv u (fun x ↦ v x i) x‖₊ : ℝ≥0∞) +
          ‖iteratedPartialDeriv u (fun x ↦ w x i) x‖₊ := by
          exact_mod_cast nnnorm_add_le _ _
      _ ≤ _ := add_le_add
          (le_iSup₂_of_le u hu (le_iSup₂_of_le
            (f := fun y (_ : y ∈ halfPlaneN g xc) ↦
              (‖iteratedPartialDeriv u (fun x ↦ v x i) y‖₊ : ℝ≥0∞))
            x hx le_rfl))
          (le_iSup₂_of_le u hu (le_iSup₂_of_le
            (f := fun y (_ : y ∈ halfPlaneN g xc) ↦
              (‖iteratedPartialDeriv u (fun x ↦ w x i) y‖₊ : ℝ≥0∞))
            x hx le_rfl))
  unfold velCnormRing cnormVOn
  refine max_le ?_ ?_
  · exact (hcomp 0).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (hcomp 1).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- The velocity law is bounded in the ring velocity norm on sources supported in the disc of radius
`2 R₀`: `velCnormRing (KN K Q) ≤ C ‖Q‖_{C^m}` uniformly over admissible nodes. -/
theorem exists_velCnormRing_KN_le {g : RingGeom} {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (m : ℕ) : ∃ C : ℝ≥0, ∀ xc : R2, g.NodeOK xc → ∀ Q : R2 → ℝ,
      ContDiff ℝ ∞ Q → HasCompactSupport Q → tsupport Q ⊆ Metric.closedBall 0 (2 * g.R₀) →
      velCnormRing g xc m (KN Kop xc Q) ≤ C * Analysis.cnorm m Q := by
  have hR₁ : 3 * g.R₀ < g.r₀ := by have := g.R₀_le; have := g.r₀_pos; linarith
  obtain ⟨C, hC⟩ := hK.cbound (3 * g.R₀) hR₁ m
  refine ⟨C, fun xc hxc Q hQ _ hQs ↦ ?_⟩
  have hsub : tsupport (fun y ↦ Q (y - xc)) ⊆ Metric.closedBall xc (2 * g.R₀) := by
    have h1 : Function.support (fun y ↦ Q (y - xc)) ⊆ (fun y ↦ y - xc) ⁻¹' tsupport Q :=
      fun y hy ↦ subset_tsupport Q hy
    have h2 : IsClosed ((fun y : R2 ↦ y - xc) ⁻¹' tsupport Q) :=
      (isClosed_tsupport Q).preimage (by fun_prop)
    intro y hy
    have hy'' := hQs ((closure_minimal h1 h2) hy)
    rw [Metric.mem_closedBall, dist_eq_norm] at hy'' ⊢
    simpa using hy''
  have hsub2 : tsupport (fun y ↦ Q (y - xc)) ⊆ Metric.closedBall 0 (3 * g.R₀) := by
    intro y hy
    have h1 := hsub hy
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    rw [Metric.mem_closedBall, dist_zero_right]
    have h2 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    have := norm_add_le (y - xc) xc
    simp only [sub_add_cancel] at this
    have := g.R₀_pos
    linarith
  have hQ' : IsSmoothSupportedIn (Metric.closedBall (0 : R2) (3 * g.R₀)) (fun y ↦ Q (y - xc)) :=
    ⟨hQ.comp (contDiff_id.sub contDiff_const),
     IsCompact.of_isClosed_subset (isCompact_closedBall xc (2 * g.R₀))
       (isClosed_tsupport _) hsub, hsub2⟩
  have hmaps : ∀ x ∈ halfPlaneN g xc, xc + x ∈ Ring3D.halfPlane g.r₀ :=
    fun x hx ↦ ((isOpen_halfPlaneN_and_mem_iff g xc).2 x).mp hx
  have hcomp : ∀ i : Fin 2, Analysis.cnormOn (halfPlaneN g xc) m (fun x ↦ KN Kop xc Q x i) ≤
      C * Analysis.cnorm m Q := by
    intro i
    have h1 : Analysis.cnormOn (halfPlaneN g xc) m (fun x ↦ KN Kop xc Q x i)
        ≤ Analysis.cnormOn (Ring3D.halfPlane g.r₀) m (fun y ↦ Kop (fun z ↦ Q (z - xc)) y i) :=
      cnormOn_comp_const_add_le xc hmaps m (fun y ↦ Kop (fun z ↦ Q (z - xc)) y i)
    have h2 := hC (fun y ↦ Q (y - xc)) hQ' i
    rw [BoussinesqBlowup.cnorm, Analysis.cnormOn_univ] at h2
    have h3 : Analysis.cnorm m (fun y ↦ Q (y - xc)) ≤ Analysis.cnorm m Q := by
      have e : (fun y ↦ Q (y - xc)) = fun y ↦ Q (-xc + y) := by cas
      rw [e, ← Analysis.cnormOn_univ, ← Analysis.cnormOn_univ]
      exact cnormOn_comp_const_add_le (-xc) (fun _ _ ↦ Set.mem_univ _) m Q
    calc Analysis.cnormOn (halfPlaneN g xc) m (fun x ↦ KN Kop xc Q x i)
        ≤ Analysis.cnormOn (Ring3D.halfPlane g.r₀) m (fun y ↦ Kop (fun z ↦ Q (z - xc)) y i) := h1
      _ ≤ C * Analysis.cnorm m (fun y ↦ Q (y - xc)) := h2
      _ ≤ C * Analysis.cnorm m Q := by gcongr
  unfold velCnormRing cnormVOn
  exact max_le (hcomp 0) (hcomp 1)

/-- The same bound for sources supported in the core disc of radius `R₀`. -/
theorem vM_ring_s_cyl_4_aux_p9_KN_cbound {g : RingGeom} {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (m : ℕ) : ∃ C : ℝ≥0, ∀ xc : R2, g.NodeOK xc → ∀ Q : R2 → ℝ,
      ContDiff ℝ ∞ Q → HasCompactSupport Q → tsupport Q ⊆ Metric.closedBall 0 g.R₀ →
      velCnormRing g xc m (KN Kop xc Q) ≤ C * Analysis.cnorm m Q := by
  obtain ⟨C, hC⟩ := exists_velCnormRing_KN_le hK m
  exact ⟨C, fun xc hxc Q hQ hQc hQs ↦ hC xc hxc Q hQ hQc
    (hQs.trans (Metric.closedBall_subset_closedBall (by linarith [g.R₀_pos])))⟩

/-- The recipe hypotheses are monotone in the gauge exponent `Cg`. -/
theorem targets_ring_s_cyl_8_aux_recipeMono (p : Layer.LayerParams) {κ : ℝ} {rg : RingGeom}
    {B : NodeBackground rg}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ) {Cg Cg' : ℝ} (hle : Cg ≤ Cg')
    (h : RecipeHyp p R K Nprev Cg) : RecipeHyp p R K Nprev Cg' := by
  have hlog1 : 1 ≤ Real.log p.N := h.gauge.one_le_log_N
  have hg : p.gauge Cg ≤ p.gauge Cg' := Real.rpow_le_rpow_of_exponent_le hlog1 hle
  have hG := h.gauge
  refine ⟨h.wf, h.phase, h.deform, h.stretch, h.taylorU, h.taylorTh, h.taylorOm, h.propagator,
      h.eraLength, h.coefSmooth,
    h.imu_le, h.exact, h.growth_pos, ?_, ⟨h.r0_gauge.1.trans hg, h.r0_gauge.2.trans hg⟩, fun t ht ↦
      (h.mu_gauge t ht).trans hg⟩
  have hginv : (p.gauge Cg')⁻¹ ≤ (p.gauge Cg)⁻¹ :=
    inv_anti₀ (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one K.P_one) hG.P) hg
  exact ⟨hG.N_ge, hG.psi0_le, hG.CR'.trans hg, hG.P.trans hg, hG.Tera.trans hg, hG.CX.trans hg,
      hG.gammaStar.trans hg,
    hG.psi0_pos, ⟨hG.Aflat.1, hG.Aflat.2.trans hg⟩,
      ⟨hG.kappa.1, hG.kappa.2.1.trans hg, hginv.trans hG.kappa.2.2⟩,
    ⟨hG.Nprev.1, hG.Nprev.2.trans hg⟩⟩

/-- A function that vanishes near `x` has all iterated partial derivatives zero at `x`. -/
theorem iteratedPartialDeriv_eq_zero_of_eventuallyEq {f : R2 → ℝ} {x : R2} (h : f =ᶠ[𝓝 x] 0)
    (w : List (Fin 2)) : iteratedPartialDeriv w f x = 0 := by
  have h' : f =ᶠ[𝓝 x] (fun _ : R2 ↦ (0 : ℝ)) := h
  rw [(Filter.EventuallyEq.iteratedPartialDeriv h' w).eq_of_nhds, Analysis.iterPartial_zero w]

/-- The product of a function `C^n` on an open set with a `C^n` function supported in it is `C^n` on
the plane. -/
theorem contDiff_mul_of_contDiffOn_tsupport_subset {U : Set R2} (hU : IsOpen U)
    {n : WithTop ℕ∞} {f g : R2 → ℝ}
    (hf : ContDiffOn ℝ n f U) (hg : ContDiff ℝ n g) (hsupp : tsupport g ⊆ U) :
    ContDiff ℝ n (fun x ↦ f x * g x) := by
  refine contDiff_iff_contDiffAt.2 (fun x ↦ ?_)
  by_cases hx : x ∈ U
  · exact (hf.contDiffAt (hU.mem_nhds hx)).mul hg.contDiffAt
  · have h0 : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun h ↦ hx (hsupp h))
    have h1 : (fun y ↦ f y * g y) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
      h0.mono (fun y hy ↦ by simp only [hy, Pi.zero_apply, mul_zero])
    exact contDiffAt_const.congr_of_eventuallyEq h1

/-- Local Leibniz bound: if the derivatives of `f` and `g` of order at most `n` are bounded by `A`
and `B` on `S`, those of `f g` are bounded by `2 ^ n A B` there. -/
theorem abs_iteratedPartialDeriv_mul_le_on {U S : Set R2} (hU : IsOpen U) (hSU : S ⊆ U)
    (n : ℕ) (f g : R2 → ℝ)
    (A B : ℝ) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hA : ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ S, |iteratedPartialDeriv v f y| ≤ A)
    (hB : ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ S, |iteratedPartialDeriv v g y| ≤ B) :
    ∀ w : List (Fin 2), w.length ≤ n → ∀ x ∈ S, |iteratedPartialDeriv w (fun y ↦ f y * g y) x| ≤
      2 ^ n * A * B := by
  intro w hw x hxS
  have hx : x ∈ U := hSU hxS
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  let χ : ContDiffBump x := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hχs : ContDiff ℝ ∞ (χ : R2 → ℝ) := χ.contDiff
  have hχt : tsupport (χ : R2 → ℝ) ⊆ U := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hεU
  have hft : ContDiff ℝ ∞ (fun y ↦ f y * χ y) :=
    contDiff_mul_of_contDiffOn_tsupport_subset hU hf hχs hχt
  have hgt : ContDiff ℝ ∞ (fun y ↦ g y * χ y) :=
    contDiff_mul_of_contDiffOn_tsupport_subset hU hg hχs hχt
  have hloc : ∀ h : R2 → ℝ, ∀ y ∈ Metric.ball x (ε / 4), (fun y ↦ h y * χ y) =ᶠ[𝓝 y] h := by
    intro h y hy
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), mul_one]
  have hx4 : x ∈ Metric.ball x (ε / 4) := Metric.mem_ball_self (by positivity)
  have hA' : ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ ({x} : Set R2),
      |iteratedPartialDeriv v (fun y ↦ f y * χ y) y| ≤ A := by
    intro v hv y hy
    rw [Set.mem_singleton_iff.1 hy,
        (Filter.EventuallyEq.iteratedPartialDeriv (hloc f x hx4) v).eq_of_nhds]
    exact hA v hv x hxS
  have hB' : ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ ({x} : Set R2),
      |iteratedPartialDeriv v (fun y ↦ g y * χ y) y| ≤ B := by
    intro v hv y hy
    rw [Set.mem_singleton_iff.1 hy,
        (Filter.EventuallyEq.iteratedPartialDeriv (hloc g x hx4) v).eq_of_nhds]
    exact hB v hv x hxS
  have hprod := Layer.abs_iteratedPartialDeriv_mul_le ({x} : Set R2) n (fun y ↦ f y * χ y)
      (fun y ↦ g y * χ y)
    A B hft hgt hA' hB' w hw x (Set.mem_singleton x)
  have heq : (fun y ↦ (fun y ↦ f y * χ y) y * (fun y ↦ g y * χ y) y) =ᶠ[𝓝 x]
      (fun y ↦ f y * g y) := by
    filter_upwards [hloc f x hx4, hloc g x hx4] with z hz1 hz2
    simp only [hz1, hz2]
  rw [← (Filter.EventuallyEq.iteratedPartialDeriv heq w).eq_of_nhds]
  exact hprod

/-- Advection `u · ∇g` of a smooth compactly supported `g` by a field smooth on an open set
containing its support: smooth, supported in the support of `g`, with `C^n` norm at most
`2 2 ^ n A B` from bounds `A` on `u` and `B` on `‖g‖_{C^{n + 1}}`. -/
private theorem lemma48_d_ring_s_for_3_aux_advectLoc {U : Set R2} (hU : IsOpen U) (n : ℕ)
    (u : R2 → R2) (g : R2 → ℝ)
    (A B : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hu : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ u x i) U) (hg : ContDiff ℝ ∞ g)
    (hgU : tsupport g ⊆ U)
    (huA : ∀ i : Fin 2, Analysis.cnormOn U n (fun x ↦ u x i) ≤ ENNReal.ofReal A)
    (hgB : Analysis.cnorm (n + 1) g ≤ ENNReal.ofReal B) :
    ContDiff ℝ ∞ (advect u g) ∧ tsupport (advect u g) ⊆ tsupport g ∧
      Analysis.cnorm n (advect u g) ≤ ENNReal.ofReal (2 * (2 ^ n * A * B)) := by
  have hpd : ∀ i : Fin 2, pd i g = iteratedPartialDeriv [i] g := by
    intro i; rfl
  have hpd_sm : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i g) := by
    intro i; rw [hpd i]; exact contDiff_top_iteratedPartialDeriv hg [i]
  have hpd_ts : ∀ i : Fin 2, tsupport (pd i g) ⊆ tsupport g := by
    intro i; rw [hpd i]; exact tsupport_iteratedPartialDeriv_subset [i] _
  have hpd_bd : ∀ i : Fin 2, ∀ v : List (Fin 2), v.length ≤ n → ∀ y,
      |iteratedPartialDeriv v (pd i g) y| ≤ B := by
    intro i v hv y
    rw [hpd i, ← Analysis.iterPartial_append]
    exact Analysis.abs_iterPartial_le_of_cnorm_le hB0 hgB (v ++ [i]) (by simp; omega) y
  have hu_bd : ∀ i : Fin 2, ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ U,
      |iteratedPartialDeriv v (fun x ↦ u x i) y| ≤ A := fun i v hv y hy ↦
    Evolution.abs_iterPartial_le_of_cnormOn hA0 (huA i) v hv y hy
  have hsm_i : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ u x i * pd i g x) := fun i ↦
    contDiff_mul_of_contDiffOn_tsupport_subset hU (hu i) (hpd_sm i) ((hpd_ts i).trans hgU)
  have hprod : ∀ i : Fin 2, ∀ w : List (Fin 2), w.length ≤ n → ∀ y,
      |iteratedPartialDeriv w (fun x ↦ u x i * pd i g x) y| ≤ 2 ^ n * A * B := by
    intro i w hw y
    by_cases hy : y ∈ tsupport (pd i g)
    · exact abs_iteratedPartialDeriv_mul_le_on hU subset_rfl n (fun x ↦ u x i) (pd i g) A B (hu i)
          (hpd_sm i).contDiffOn
        (hu_bd i) (fun v hv y _ ↦ hpd_bd i v hv y) w hw y (hgU (hpd_ts i hy))
    · have h0 : (fun x ↦ u x i * pd i g x) =ᶠ[𝓝 y] 0 := by
        have := notMem_tsupport_iff_eventuallyEq.1 hy
        exact this.mono fun z hz ↦ by simp only [hz, Pi.zero_apply, mul_zero]
      rw [iteratedPartialDeriv_eq_zero_of_eventuallyEq h0 w, abs_zero]; positivity
  have hadv : advect u g = fun x ↦ u x 0 * pd 0 g x + u x 1 * pd 1 g x := by funext x; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hadv]; exact (hsm_i 0).add (hsm_i 1)
  · apply Layer.tsupport_subset_tsupport_of_eq_zero
    intro y hy
    have h0 : ∀ i : Fin 2, pd i g y = 0 := fun i ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (hpd_ts i h)
    simp [advect, h0]
  · refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
    rw [hadv, Analysis.iterPartial_add ((hsm_i 0).of_le (by exact_mod_cast le_top))
      ((hsm_i 1).of_le (by exact_mod_cast le_top)) w hw]
    calc |iteratedPartialDeriv w (fun x ↦ u x 0 * pd 0 g x) y +
          iteratedPartialDeriv w (fun x ↦ u x 1 * pd 1 g x) y|
        ≤ |iteratedPartialDeriv w (fun x ↦ u x 0 * pd 0 g x) y| +
          |iteratedPartialDeriv w (fun x ↦ u x 1 * pd 1 g x) y| :=
          abs_add_le _ _
      _ ≤ 2 ^ n * A * B + 2 ^ n * A * B := add_le_add (hprod 0 w hw y) (hprod 1 w hw y)
      _ = 2 * (2 ^ n * A * B) := by ring

/-- The swirl leak core: advection of a smooth swirl `tg` by a velocity `D` with ring velocity norm
at most `Ub` has `C^m` norm at most `2 2 ^ m Ub T`. -/
private theorem lemma48_d_ring_s_for_3_aux_coreG (g : RingGeom) (xc : R2) (m : ℕ)
    (D : R2 → R2) (Ub : ℝ)
    (hUb : 0 ≤ Ub) (hD : ContDiffOn ℝ ∞ D (halfPlaneN g xc))
    (hDb : velCnormRing g xc m D ≤ ENNReal.ofReal Ub)
    (tg : R2 → ℝ) (T : ℝ) (hT : 0 ≤ T) (htg : ContDiff ℝ ∞ tg)
    (htgU : tsupport tg ⊆ halfPlaneN g xc)
    (htgT : Analysis.cnorm (m + 1) tg ≤ ENNReal.ofReal T) :
    ContDiff ℝ ∞ (advect D tg) ∧ tsupport (advect D tg) ⊆ tsupport tg ∧
      Analysis.cnorm m (advect D tg) ≤ ENNReal.ofReal (2 * (2 ^ m * Ub * T)) := by
  have hU := velCnormRing_add_s_pot_9_aux_open g xc
  have hu : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ D x i) (halfPlaneN g xc) := fun i ↦
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hD
  have huA : ∀ i : Fin 2, Analysis.cnormOn (halfPlaneN g xc) m (fun x ↦ D x i) ≤
      ENNReal.ofReal Ub := by
    intro i
    refine le_trans ?_ hDb
    unfold velCnormRing cnormVOn
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact lemma48_d_ring_s_for_3_aux_advectLoc hU m D tg Ub T hUb hT hu htg htgU huA htgT

/-- The vorticity leak core: the velocity form of `D · ∇tg - q tg` has ring velocity norm at most
`CK (2 2 ^ m Ub T + 2 ^ m Aq T)`. -/
private theorem lemma48_d_ring_s_for_3_aux_coreS (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (xc : R2) (m : ℕ)
    (CK : ℝ≥0) (hKN : ∀ Q : R2 → ℝ, ContDiff ℝ ∞ Q → HasCompactSupport Q →
      tsupport Q ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) → velCnormRing g xc m (KN Kop xc Q) ≤
        CK * Analysis.cnorm m Q)
    (D : R2 → R2) (Ub : ℝ) (hUb : 0 ≤ Ub) (hD : ContDiffOn ℝ ∞ D (halfPlaneN g xc))
    (hDb : velCnormRing g xc m D ≤ ENNReal.ofReal Ub)
    {U S : Set R2} (hU : IsOpen U) (hSU : S ⊆ U) (q : R2 → ℝ) (Aq : ℝ) (hAq : 0 ≤ Aq)
    (hq : ContDiffOn ℝ ∞ q U)
    (hqA : Analysis.cnormOn S m q ≤ ENNReal.ofReal Aq)
    (tg : R2 → ℝ) (T : ℝ) (hT : 0 ≤ T) (htg : ContDiff ℝ ∞ tg)
    (htgU : tsupport tg ⊆ halfPlaneN g xc)
    (htgU' : tsupport tg ⊆ S) (htgR : tsupport tg ⊆ Metric.closedBall (0 : R2) (2 * g.R₀))
    (htgT : Analysis.cnorm (m + 1) tg ≤ ENNReal.ofReal T) :
    velCnormRing g xc m (velFormRing Kop xc (fun x ↦ advect D tg x - q x * tg x)) ≤
      ENNReal.ofReal (CK * (2 * (2 ^ m * Ub * T) + 2 ^ m * Aq * T)) := by
  obtain ⟨hsm, hts, hbd⟩ :=
    lemma48_d_ring_s_for_3_aux_coreG g xc m D Ub hUb hD hDb tg T hT htg htgU htgT
  have hsmq : ContDiff ℝ ∞ (fun x ↦ q x * tg x) :=
    contDiff_mul_of_contDiffOn_tsupport_subset hU hq htg (htgU'.trans hSU)
  have hTm : Analysis.cnorm m tg ≤ ENNReal.ofReal T := by
    refine le_trans ?_ htgT
    unfold Analysis.cnorm
    exact iSup₂_le fun w hw ↦ le_iSup₂_of_le w (hw.trans (Nat.le_succ m)) le_rfl
  have hbdq : ∀ w : List (Fin 2), w.length ≤ m →
      ∀ y, |iteratedPartialDeriv w (fun x ↦ q x * tg x) y| ≤ 2 ^ m * Aq * T := by
    intro w hw y
    by_cases hy : y ∈ tsupport tg
    · exact abs_iteratedPartialDeriv_mul_le_on hU hSU m q tg Aq T hq htg.contDiffOn
        (fun v hv z hz ↦ Evolution.abs_iterPartial_le_of_cnormOn hAq hqA v hv z hz)
        (fun v hv z _ ↦ Analysis.abs_iterPartial_le_of_cnorm_le hT hTm v hv z) w hw y (htgU' hy)
    · have h0 : (fun x ↦ q x * tg x) =ᶠ[𝓝 y] 0 :=
        (notMem_tsupport_iff_eventuallyEq.1 hy).mono fun z hz ↦ by
          simp only [hz, Pi.zero_apply, mul_zero]
      rw [iteratedPartialDeriv_eq_zero_of_eventuallyEq h0 w, abs_zero]; positivity
  have hsmd : ContDiff ℝ ∞ (fun x ↦ advect D tg x - q x * tg x) := hsm.sub hsmq
  have htsd : tsupport (fun x ↦ advect D tg x - q x * tg x) ⊆ tsupport tg := by
    apply Layer.tsupport_subset_tsupport_of_eq_zero
    intro y hy
    have h1 : advect D tg y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hts h)
    have h2 : tg y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [h1, h2]
  have hbdd : Analysis.cnorm m (fun x ↦ advect D tg x - q x * tg x) ≤
      ENNReal.ofReal (2 * (2 ^ m * Ub * T) + 2 ^ m * Aq * T) := by
    refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
    have e1 : (fun x ↦ advect D tg x - q x * tg x) = fun x ↦
        advect D tg x + (-1) * (q x * tg x) := by
      grind
    rw [e1, Analysis.iterPartial_add (hsm.of_le (by exact_mod_cast le_top))
      ((contDiff_const.mul hsmq).of_le (by exact_mod_cast le_top)) w hw,
        Analysis.iterPartial_const_mul]
    have ha := Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) hbd w hw y
    have hb := hbdq w hw y
    calc |iteratedPartialDeriv w (advect D tg) y +
          -1 * iteratedPartialDeriv w (fun x ↦ q x * tg x) y|
        ≤ |iteratedPartialDeriv w (advect D tg) y| +
          |(-1) * iteratedPartialDeriv w (fun x ↦ q x * tg x) y| := abs_add_le _ _
      _ ≤ 2 * (2 ^ m * Ub * T) + 2 ^ m * Aq * T := by
        rw [abs_mul, abs_neg, abs_one, one_mul]; exact add_le_add ha hb
  have hcs : HasCompactSupport (fun x ↦ advect D tg x - q x * tg x) :=
    (isCompact_closedBall (0 : R2) (2 * g.R₀)).of_isClosed_subset (isClosed_tsupport _)
      (htsd.trans htgR)
  have h := hKN _ hsmd hcs (htsd.trans htgR)
  refine h.trans ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg CK), ENNReal.ofReal_coe_nnreal]
  gcongr

/-- The stretching coefficient `D_r / r` of a velocity with ring velocity norm at most `Ub` is
smooth on the half-plane `r > 0` with `C^m` norm on the disc of radius `2 R₀` at most `2 ^ m Ub W`.
-/
theorem exists_cnormOn_stretch_coef_le (g : RingGeom) (m : ℕ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (xc : R2), g.NodeOK xc → ∀ (D : R2 → R2) (Ub : ℝ), 0 ≤ Ub →
      ContDiffOn ℝ ∞ D (halfPlaneN g xc) → velCnormRing g xc m D ≤ ENNReal.ofReal Ub →
      ContDiffOn ℝ ∞ (fun x ↦ D x 1 / g.radN xc x) (halfPlaneN g xc) ∧
      Analysis.cnormOn (Metric.closedBall (0 : R2) (2 * g.R₀)) m (fun x ↦ D x 1 / g.radN xc x) ≤
        ENNReal.ofReal (2 ^ m * Ub * W) := by
  classical
  choose C hC0 hC using fun k ↦ radN_weight_bounds_wide k
  refine ⟨∑ k ∈ Finset.range (m + 1), C k * g.r₀ ^ ((-1 : ℤ) - (k : ℤ)), Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hC0 k) (zpow_pos g.r₀_pos _).le, ?_⟩
  intro xc hxc D Ub hUb hD hDb
  set W := ∑ k ∈ Finset.range (m + 1), C k * g.r₀ ^ ((-1 : ℤ) - (k : ℤ))
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hC0 k) (zpow_pos g.r₀_pos _).le
  have hU := velCnormRing_add_s_pot_9_aux_open g xc
  have hrad : ∀ x ∈ halfPlaneN g xc, g.radN xc x ≠ 0 := fun x hx ↦ ne_of_gt hx
  have hradS : ContDiff ℝ ∞ (fun x ↦ g.radN xc x) := by
    change ContDiff ℝ ∞ fun x : R2 ↦ g.r₀ + (xc + x) 1
    exact contDiff_const.add ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp
      (contDiff_const.add contDiff_id))
  have hinv : ContDiffOn ℝ ∞ (fun x ↦ (g.radN xc x)⁻¹) (halfPlaneN g xc) :=
    hradS.contDiffOn.inv hrad
  have hD1 : ContDiffOn ℝ ∞ (fun x ↦ D x 1) (halfPlaneN g xc) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hD
  have hq : ContDiffOn ℝ ∞ (fun x ↦ D x 1 / g.radN xc x) (halfPlaneN g xc) :=
    hD1.div hradS.contDiffOn hrad
  refine ⟨hq, ?_⟩
  have hballU : Metric.ball (0 : R2) (3 * g.R₀) ⊆ halfPlaneN g xc := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h1 : |(xc + x) 1| ≤ ‖xc + x‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (xc + x) 1
    have h2 : ‖xc + x‖ ≤ g.R₀ / 2 + 3 * g.R₀ := (norm_add_le _ _).trans (add_le_add hxc hx.le)
    have h3 := g.R₀_le
    have h4 := g.r₀_pos
    change 0 < g.r₀ + (xc + x) 1
    have := neg_abs_le ((xc + x) 1)
    linarith
  have hA : ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (3 * g.R₀),
      |iteratedPartialDeriv v (fun x ↦ D x 1) y| ≤ Ub := by
    intro v hv y hy
    have hb : Analysis.cnormOn (halfPlaneN g xc) m (fun x ↦ D x 1) ≤ ENNReal.ofReal Ub := by
      refine le_trans ?_ hDb
      unfold velCnormRing cnormVOn; exact le_max_right _ _
    exact Evolution.abs_iterPartial_le_of_cnormOn hUb hb v hv y (hballU hy)
  have hB : ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (3 * g.R₀),
      |iteratedPartialDeriv v (fun x ↦ (g.radN xc x)⁻¹) y| ≤ W := by
    intro v hv y hy
    have hfun : (fun x ↦ (g.radN xc x)⁻¹) = fun x ↦ g.radN xc x ^ (-1 : ℤ) := by norm_num
    rw [hfun]
    have h1 := hC v.length g xc hxc (-1) (Or.inr (Or.inl rfl)) v rfl y hy
    refine h1.trans ?_
    have hmem : v.length ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    exact Finset.single_le_sum (f := fun k ↦ C k * g.r₀ ^ ((-1 : ℤ) - (k : ℤ)))
      (fun k _ ↦ mul_nonneg (hC0 k) (zpow_pos g.r₀_pos _).le) hmem
  have hopen : ∀ w : List (Fin 2), w.length ≤ m → ∀ x ∈ Metric.ball (0 : R2) (3 * g.R₀),
      |iteratedPartialDeriv w (fun x ↦ D x 1 / g.radN xc x) x| ≤ 2 ^ m * Ub * W := by
    have hdiv : (fun x ↦ D x 1 / g.radN xc x) = fun x ↦ D x 1 * (g.radN xc x)⁻¹ := by rfl
    rw [hdiv]
    exact abs_iteratedPartialDeriv_mul_le_on hU hballU m _ _ Ub W hD1 hinv hA hB
  refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ hopen w hw x ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [Metric.mem_ball, dist_zero_right]
  linarith [g.R₀_pos]

/-- Final arithmetic of the swirl leak: with the tail bound on the velocity error, the advection
term is at most an explicit product, and that product is at most `N ^ (-2)` under the absorption
condition. -/
theorem swirl_leak_arith (rg : RingGeom) (xc : R2) (mβ Mβ ed : ℕ) (Cd : ℝ)
    (hCd0 : 0 ≤ Cd)
    (D : R2 → R2) (hD : ContDiffOn ℝ ∞ D (halfPlaneN rg xc)) (N βr γ CX G0 Lr : ℝ)
    (hN : 1 ≤ N) (hG0 : 0 ≤ G0)
    (hLr0 : 0 ≤ Lr)
    (hDb : velCnormRing rg xc mβ D ≤ ENNReal.ofReal (4 * (Lr + 1) *
      (Cd * (γ + CX) ^ ed * (G0 * (2 * N * (Lr + 1)) ^ mβ * (N ^ (2 * βr) / N) ^ (Mβ + 1)))))
    (g : R2 → ℝ) (Tg : ℝ) (hg : ContDiff ℝ ∞ g) (hTg0 : 0 ≤ Tg)
    (hgb : Analysis.cnorm (mβ + 1) g ≤ ENNReal.ofReal Tg)
    (hgU : tsupport g ⊆ halfPlaneN rg xc)
    (G Γ C₀ T' Lc ν ϑ Cg : ℝ) (hβ0 : 0 < βr) (hβ : βr ≤ 1 / 80) (hm0 : (mβ : ℝ) ≤ 1 / (8 * βr))
    (hM : 1 / βr ^ 2 ≤ (Mβ : ℝ) + 1) (hG1 : 1 ≤ G) (hΓ1 : 1 ≤ Γ)
    (hΓG : Γ ≤ G ^ max Cg 0) (hC₀ : 1 ≤ C₀)
    (hT' : 1 ≤ T') (hLc : 0 ≤ Lc) (hγ0 : 0 ≤ γ) (hγΓ : γ ≤ Γ) (hCX0 : 0 ≤ CX) (hCXΓ : CX ≤ Γ)
    (hLr : Lr + 1 ≤ 2 ^ (Mβ + 1)) (hν : ν ≤ N * Γ) (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ ≤ 2 * N ^ (-1 + βr))
    (hG0le : G0 ≤ ν * Lc * (C₀ * G ^ C₀) * ϑ) (hTgle : Tg ≤ T' * G ^ T' * N ^ (βr + mβ + 1))
    (Kω : ℝ) (hKω : 1 ≤ Kω)
    (habs : (Kω * (2 * 2 ^ mβ * 4 * 2 ^ (Mβ + 1) * Cd * 2 ^ ed * Lc * C₀ * 2 *
      (2 * 2 ^ (Mβ + 1)) ^ mβ * T')) *
        G ^ (max Cg 0 * ((ed + 1 : ℕ) : ℝ) + (C₀ + T')) * N ^ (-3 : ℝ) ≤ N ^ (-(2 : ℝ))) :
    ContDiff ℝ ∞ (advect D g) ∧ tsupport (advect D g) ⊆ tsupport g ∧
    Analysis.cnorm mβ (advect D g) ≤ ENNReal.ofReal (2 * (2 ^ mβ * (4 * (Lr + 1) *
      (Cd * (γ + CX) ^ ed * (G0 * (2 * N * (Lr + 1)) ^ mβ *
        (N ^ (2 * βr) / N) ^ (Mβ + 1)))) * Tg)) ∧
    Kω * (2 * (2 ^ mβ * (4 * (Lr + 1) *
      (Cd * (γ + CX) ^ ed * (G0 * (2 * N * (Lr + 1)) ^ mβ * (N ^ (2 * βr) / N) ^ (Mβ + 1)))) *
        Tg)) ≤ N ^ (-(2 : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hUb0 : 0 ≤ 4 * (Lr + 1) *
      (Cd * (γ + CX) ^ ed * (G0 * (2 * N * (Lr + 1)) ^ mβ * (N ^ (2 * βr) / N) ^ (Mβ + 1))) := by
    positivity
  obtain ⟨hsm, hts, hbd⟩ :=
    lemma48_d_ring_s_for_3_aux_coreG rg xc mβ D _ hUb0 hD hDb g Tg hTg0 hg hgU hgb
  refine ⟨hsm, hts, hbd, ?_⟩
  have h1 := Layer.leak_term_arith βr hβ0 hβ mβ Mβ ed hm0 hM N G Γ Cd C₀ T' γ CX Lr G0
      (N ^ (2 * βr)) Tg
    ν ϑ Lc hN hG1 hΓ1 hCd0 hC₀ hT' hLc hγ0 hγΓ hCX0 hCXΓ hLr0 hLr hν hϑ0 hϑ hG0 hG0le rfl hTg0 hTgle
  have hA0 : 0 ≤ 2 * 2 ^ mβ * 4 * 2 ^ (Mβ + 1) * Cd * 2 ^ ed * Lc * C₀ * 2 *
      (2 * 2 ^ (Mβ + 1)) ^ mβ * T' := by
    positivity
  have hK0 : 0 ≤ Kω := by linarith
  have h2 : Kω * (2 * (2 ^ mβ * (4 * (Lr + 1) *
      (Cd * (γ + CX) ^ ed * (G0 * (2 * N * (Lr + 1)) ^ mβ *
        (N ^ (2 * βr) / N) ^ (Mβ + 1)))) * Tg)) ≤
      (Kω * (2 * 2 ^ mβ * 4 * 2 ^ (Mβ + 1) * Cd * 2 ^ ed * Lc * C₀ * 2 *
        (2 * 2 ^ (Mβ + 1)) ^ mβ * T')) *
        (Γ ^ (ed + 1) * G ^ (C₀ + T')) * N ^ (-3 : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 hK0
    simpa only [mul_assoc] using this
  exact Layer.le_rpow_neg_two_of_absorb _ _ Γ G Cg (C₀ + T') N (ed + 1) (mul_nonneg hK0 hA0)
      (by linarith) hΓG
      hG1 hN0 h2 habs

/-- Final arithmetic of the vorticity leak: under the absorption condition the velocity form of the
leak has ring velocity norm at most `N ^ (-2)`. -/
theorem vorticity_leak_arith (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (xc : R2) (mβ Mβ ed : ℕ)
    (Cd : ℝ) (hCd0 : 0 ≤ Cd) (CK : ℝ≥0)
    (hKN : ∀ Q : R2 → ℝ, ContDiff ℝ ∞ Q → HasCompactSupport Q →
      tsupport Q ⊆ Metric.closedBall (0 : R2) (2 * rg.R₀) → velCnormRing rg xc mβ (KN Kop xc Q) ≤
        CK * Analysis.cnorm mβ Q)
    (W : ℝ) (hW0 : 0 ≤ W)
    (D : R2 → R2) (hD : ContDiffOn ℝ ∞ D (halfPlaneN rg xc)) (N βr γ CX G0 Lr : ℝ)
    (hN : 1 ≤ N) (hG0 : 0 ≤ G0)
    (hLr0 : 0 ≤ Lr)
    (hDb : velCnormRing rg xc mβ D ≤ ENNReal.ofReal (4 * (Lr + 1) *
      (Cd * (γ + CX) ^ ed * (G0 * (2 * N * (Lr + 1)) ^ mβ * (N ^ (2 * βr) / N) ^ (Mβ + 1)))))
    (q : R2 → ℝ) (hq : ContDiffOn ℝ ∞ q (halfPlaneN rg xc))
    (hqA : Analysis.cnormOn (Metric.closedBall (0 : R2) (2 * rg.R₀)) mβ q ≤
      ENNReal.ofReal (2 ^ mβ * (4 * (Lr + 1) *
      (Cd * (γ + CX) ^ ed * (G0 * (2 * N * (Lr + 1)) ^ mβ * (N ^ (2 * βr) / N) ^ (Mβ + 1)))) * W))
    (hballU : Metric.closedBall (0 : R2) (2 * rg.R₀) ⊆ halfPlaneN rg xc)
    (g : R2 → ℝ) (Tg : ℝ) (hg : ContDiff ℝ ∞ g) (hTg0 : 0 ≤ Tg)
    (hgb : Analysis.cnorm (mβ + 1) g ≤ ENNReal.ofReal Tg)
    (hgR : tsupport g ⊆ Metric.closedBall (0 : R2) (2 * rg.R₀))
    (G Γ C₀ T' Lc ν ϑ Cg : ℝ) (hβ0 : 0 < βr) (hβ : βr ≤ 1 / 80) (hm0 : (mβ : ℝ) ≤ 1 / (8 * βr))
    (hM : 1 / βr ^ 2 ≤ (Mβ : ℝ) + 1) (hG1 : 1 ≤ G) (hΓ1 : 1 ≤ Γ)
    (hΓG : Γ ≤ G ^ max Cg 0) (hC₀ : 1 ≤ C₀)
    (hT' : 1 ≤ T') (hLc : 0 ≤ Lc) (hγ0 : 0 ≤ γ) (hγΓ : γ ≤ Γ) (hCX0 : 0 ≤ CX) (hCXΓ : CX ≤ Γ)
    (hLr : Lr + 1 ≤ 2 ^ (Mβ + 1)) (hν : ν ≤ N * Γ) (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ ≤ 2 * N ^ (-1 + βr))
    (hG0le : G0 ≤ ν * Lc * (C₀ * G ^ C₀) * ϑ) (hTgle : Tg ≤ T' * G ^ T' * N ^ (βr + mβ + 1))
    (habs : (((CK : ℝ) * (1 + 2 ^ mβ * W) + 1) *
        (2 * 2 ^ mβ * 4 * 2 ^ (Mβ + 1) * Cd * 2 ^ ed * Lc * C₀ * 2 *
          (2 * 2 ^ (Mβ + 1)) ^ mβ * T')) *
        G ^ (max Cg 0 * ((ed + 1 : ℕ) : ℝ) + (C₀ + T')) * N ^ (-3 : ℝ) ≤ N ^ (-(2 : ℝ))) :
    velCnormRing rg xc mβ (velFormRing Kop xc (fun x ↦ advect D g x - q x * g x)) ≤
      ENNReal.ofReal (N ^ (-(2 : ℝ))) := by
  set Ub :=
    4 * (Lr + 1) * (Cd * (γ + CX) ^ ed *
        (G0 * (2 * N * (Lr + 1)) ^ mβ * (N ^ (2 * βr) / N) ^ (Mβ + 1)))
    with hUbdef
  have hUb0 : 0 ≤ Ub := by positivity
  have hK1 : 1 ≤ (CK : ℝ) * (1 + 2 ^ mβ * W) + 1 := by cas
  obtain ⟨-, -, -, hfin⟩ :=
    swirl_leak_arith rg xc mβ Mβ ed Cd hCd0 D hD N βr γ CX G0 Lr hN hG0
    hLr0 hDb g Tg hg hTg0 hgb (hgR.trans hballU) G Γ C₀ T' Lc ν ϑ Cg hβ0 hβ hm0 hM hG1 hΓ1 hΓG hC₀
      hT' hLc hγ0 hγΓ hCX0
    hCXΓ hLr hν hϑ0 hϑ hG0le hTgle _ hK1 habs
  have hS := lemma48_d_ring_s_for_3_aux_coreS rg Kop xc mβ CK hKN D Ub hUb0 hD hDb
      (velCnormRing_add_s_pot_9_aux_open rg xc)
    hballU q (2 ^ mβ * Ub * W) (by positivity) hq hqA g Tg hTg0 hg (hgR.trans hballU) hgR hgR hgb
  refine hS.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hfin))
  have hX0 : 0 ≤ 2 * (2 ^ mβ * Ub * Tg) := by positivity
  have hCK0 : 0 ≤ (CK : ℝ) := NNReal.coe_nonneg CK
  have e1 : (CK : ℝ) * (2 * (2 ^ mβ * Ub * Tg) + 2 ^ mβ * (2 ^ mβ * Ub * W) * Tg) =
      (CK : ℝ) * (1 + 2 ^ mβ * W / 2) * (2 * (2 ^ mβ * Ub * Tg)) := by ring
  rw [e1]
  have h2 : (CK : ℝ) * (1 + 2 ^ mβ * W / 2) ≤ (CK : ℝ) * (1 + 2 ^ mβ * W) + 1 := by
    have : (CK : ℝ) * (1 + 2 ^ mβ * W / 2) ≤ (CK : ℝ) * (1 + 2 ^ mβ * W) :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) mβ]) hCK0
    linarith
  exact mul_le_mul_of_nonneg_right h2 hX0

/-- A function `C^n` on an open set containing its support is `C^n` everywhere. -/
theorem contDiff_of_contDiffOn_tsupport_ring {U : Set R2} (hU : IsOpen U)
    {n : WithTop ℕ∞} {f : R2 → ℝ}
    (hf : ContDiffOn ℝ n f U) (hsupp : tsupport f ⊆ U) : ContDiff ℝ n f := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hx)
  · have h0 : f =ᶠ[𝓝 x] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hsupp h)
    exact (contDiffAt_const.congr_of_eventuallyEq h0 : ContDiffAt ℝ n f x)

/-- The half-plane `x 1 > -3 r₀ / 4` lies in the half-plane `r > 0` of offsets from an admissible
node. -/
theorem halfPlane_subset_halfPlaneN {g : RingGeom} {xc : R2} (hxc : g.NodeOK xc) :
    Ring3D.halfPlane (3 * g.r₀ / 4) ⊆ halfPlaneN g xc := by
  intro x hx
  rw [(isOpen_halfPlaneN_and_mem_iff g xc).2 x]
  have h1 : |xc 1| ≤ ‖xc‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le xc 1
  have h2 : ‖xc‖ ≤ g.R₀ / 2 := hxc
  have h3 := g.R₀_le
  have hr := g.r₀_pos
  have hx' : -(3 * g.r₀ / 4) < x 1 := hx
  change -g.r₀ < (xc + x) 1
  rw [PiLp.add_apply]
  have := neg_abs_le (xc 1); linarith

/-- A time slice of the swirl of a well-formed background supported in the half-plane
`x 1 > -3 r₀ / 4` is smooth on the plane. -/
theorem contDiff_Th_slice {g : RingGeom} {B : NodeBackground g} (hB : B.WellFormed) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ) (hsupp : tsupport (B.Th t) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4)) :
      ContDiff ℝ ∞ (B.Th t) := by
  have hHPo : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hsub : Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    fun z hz ↦ ⟨hz.1, halfPlane_subset_halfPlaneN (hB.node_ok z.1 hz.1) hz.2⟩
  have hslab : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Th z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact hB.smoothTh.mono hsub
  have hsl : ContDiffOn ℝ ∞ (B.Th t) (Ring3D.halfPlane (3 * g.r₀ / 4)) :=
    hslab.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨ht, hy⟩)
  exact contDiff_of_contDiffOn_tsupport_ring hHPo hsl hsupp

/-- A time slice of the vorticity of a well-formed background supported in that half-plane is smooth
on the plane. -/
theorem contDiff_Om_slice {g : RingGeom} {B : NodeBackground g} (hB : B.WellFormed) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ) (hsupp : tsupport (B.Om t) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4)) :
      ContDiff ℝ ∞ (B.Om t) := by
  have hHPo : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hsub : Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    fun z hz ↦ ⟨hz.1, halfPlane_subset_halfPlaneN (hB.node_ok z.1 hz.1) hz.2⟩
  have hslab : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact hB.smoothU.mono hsub
  have hU : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun y ↦ B.U t y i)
      (Ring3D.halfPlane (3 * g.r₀ / 4)) := fun i ↦
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hslab.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨ht, hy⟩))
  have hpd : ∀ (i j : Fin 2),
      ContDiffOn ℝ ∞ (pd j (fun y ↦ B.U t y i)) (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    intro i j
    have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (fun y ↦ B.U t y i)) (Ring3D.halfPlane (3 * g.r₀ / 4)) :=
      ((hU i).fderivWithin hHPo.uniqueDiffOn (by norm_cast)).congr fun x hx ↦
        (fderivWithin_of_isOpen hHPo hx).symm
    exact ((ContinuousLinearMap.apply ℝ ℝ (e j)).contDiff.comp_contDiffOn h1).congr fun x _ ↦ rfl
  have h2 : ContDiffOn ℝ ∞ (fun x ↦
      pd 0 (fun y ↦ B.U t y 1) x + (-1 : ℝ) * pd 1 (fun y ↦ B.U t y 0) x)
      (Ring3D.halfPlane (3 * g.r₀ / 4)) := (hpd 1 0).add (contDiffOn_const.mul (hpd 0 1))
  have hcurl : ContDiffOn ℝ ∞ (B.Om t) (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    refine h2.congr fun x hx ↦ ?_
    have hxN : x ∈ halfPlaneN g (B.xc t) := halfPlane_subset_halfPlaneN (hB.node_ok t ht) hx
    have hOm : B.Om t x = curl2 (B.U t) x := by
      exact hB.Om_eq t ht x hxN
    rw [hOm]; simp [curl2]; ring
  exact contDiff_of_contDiffOn_tsupport_ring hHPo hcurl hsupp

/-- Exponent arithmetic for Lemma 4.8 (h): with `m0 = ⌊1 / (8 β)⌋ - 10` and `M = ⌈1 / β²⌉`,
`m0 + 1 + β - β (M - 1) - 3 β / 2 ≤ -2`. -/
theorem m0_add_one_add_beta_sub_le (β : ℝ) (hβ0 : 0 < β) (hβ80 : β ≤ 1 / 80) (m0 M : ℕ)
    (hm0 : m0 = Nat.floor (1 / (8 * β)) - 10) (hM : M = Nat.ceil (1 / β ^ 2)) :
    (m0 : ℝ) + 1 + β - β * ((M : ℝ) - 1) - 3 * β / 2 ≤ -2 := by
  have h1 : (m0 : ℝ) ≤ 1 / (8 * β) := by
    have : (m0 : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by rw [hm0]; exact_mod_cast Nat.sub_le _ _
    exact this.trans (Nat.floor_le (by positivity))
  have h2 : 1 / β ^ 2 ≤ (M : ℝ) := by rw [hM]; exact Nat.le_ceil _
  have h3 : 1 / β ≤ β * M := by
    have : β * (1 / β ^ 2) = 1 / β := by field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 1 / (8 * β) + 1 + 3 * β - 1 / β ≤ -2 := by
    have hβ1 : 1 / β = 8 * (1 / (8 * β)) := by field_simp
    have h80 : (10 : ℝ) ≤ 1 / (8 * β) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  nlinarith

/-- The swirl part of the force left by the last piece `M` has `C^{m0}` norm at most
`A (log N) ^ a N ^ (-2)`. -/
private theorem lemma48_h_ring_s_unq_4_aux_theta (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr A a : ℝ, 0 ≤ A ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) t) ≤
          ENNReal.ofReal (A * Real.log p.N ^ a * p.N ^ (-2 : ℝ)) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  have hM1 : 1 ≤ Mβ := by cas
  set j : ℕ := Mβ + 1 with hjdef
  obtain ⟨N₁, h47⟩ := srcBound_recipe_ring g Pr β Cg hCg
  have hsm := piece_smooth_ring Pr β Cg
  obtain ⟨C45, hC45, e45, h45⟩ := exists_cnorm_mul_sin_cos_phase_le_ring g k
  have h47k : ∀ i : ℕ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → N₁ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → Mβ ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt (pieces Pr p R Nprev) p κ B R C Mβ i t ∧
        SrcBoundAt (recipeH Pr p R Nprev) p κ B R C Mβ i t := fun i ↦ h47 i Mβ hM1
  choose Cenv hCenv using h47k
  set Cs : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), |Cenv i|
  have hCs1 : 1 ≤ Cs := by
    have : 0 ≤ ∑ i ∈ Finset.range (k + 1), |Cenv i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hCs0 : 0 ≤ Cs := by linarith
  have hCi : ∀ i ≤ k, |Cenv i| ≤ Cs := by
    intro i hi
    have : |Cenv i| ≤ ∑ i ∈ Finset.range (k + 1), |Cenv i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (Cenv i)) (Finset.mem_range.mpr (by omega))
    linarith
  set A : ℝ := ((2 : ℝ) ^ j + 1) * 2 * (C45 * 2 ^ e45 * (((k : ℝ) + 1) * (Cs * 64 * 2 ^ (j * k))))
    with hAdef
  have hA0 : 0 ≤ A := by positivity
  refine ⟨N₁, A, Cg * e45 + Cs + Cg, hA0, ?_⟩
  intro p hp hN κ B R K Nprev hRH hA t ht
  have hN₁ : N₁ ≤ p.N := hN
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hPH := hRH.phase t ht
  obtain ⟨hsuppAll, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hRH t ht
  have hFt : Ftilde Pr p R Nprev p.M = Ftilde Pr p R Nprev Mβ := congrArg (Ftilde Pr p R Nprev) hM
  obtain ⟨-, -, hLft, -, -, -, hz, -⟩ := piece_bands_ring Pr p R Nprev Mβ hM1
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hRH.gauge.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hRH.gauge.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hβ2 : p.β ≤ 1 / 2 := by linarith [p.β_le]
  have hγ0 : 0 ≤ p.gammaStar := by linarith [hPH.one_le_γ]
  obtain ⟨hσ0, hσg⟩ := sigma_le_gauge p R K Nprev Cg hCg hRH
  obtain ⟨hgr0, hgr⟩ := hA t ht
  set E : ℝ := B.sigma κ * envScale p R Mβ t * p.N ^ (-(3 * p.β / 2)) with hEdef
  have henv0 : 0 ≤ envScale p R Mβ t := by
    unfold envScale
    have : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    positivity
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  set Sc : ℝ := 64 * p.N ^ (-1 + p.β) * p.N ^ (-(p.β * ((Mβ : ℝ) - 1))) * p.N ^
      (-(3 * p.β / 2)) with hSc
  have hE : E ≤ Real.log p.N ^ Cg * Sc := by
    rw [hEdef, hSc]
    unfold envScale
    have h1 : R.growth t * p.thetaSeed ≤ 64 * p.N ^ (-1 + p.β) :=
      hgr.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hNpos.le _))
    have h2 : B.sigma κ ≤ Real.log p.N ^ Cg := hσg
    have h3 : 0 ≤ p.N ^ (-(p.β * ((Mβ : ℝ) - 1))) * p.N ^ (-(3 * p.β / 2)) := by positivity
    calc B.sigma κ * (R.growth t * p.thetaSeed * p.N ^ (-(p.β * ((Mβ : ℝ) - 1)))) * p.N ^
          (-(3 * p.β / 2))
        = B.sigma κ * (R.growth t * p.thetaSeed) *
          (p.N ^ (-(p.β * ((Mβ : ℝ) - 1))) * p.N ^ (-(3 * p.β / 2))) := by
          linarith
      _ ≤ Real.log p.N ^ Cg * (64 * p.N ^ (-1 + p.β)) *
          (p.N ^ (-(p.β * ((Mβ : ℝ) - 1))) * p.N ^ (-(3 * p.β / 2))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h2 h1 (mul_nonneg hgr0 (by positivity))
            (Real.rpow_nonneg hlog0 _)) h3
      _ = _ := by ring
  set P := Ftilde Pr p R Nprev Mβ
  have hgs : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.th.g l q t) := fun l q ↦
    (hsm p hp R K Nprev hRH Mβ hM1 t ht l q).2.2.1.1
  have hgsupp : ∀ (l : ℕ) (q : Fin 2),
      tsupport (P.th.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := fun l q ↦
    (hsuppAll Mβ hM1 l q).2.2.1.trans hseed
  have hgenv : ∀ i ≤ k, ∀ (l : ℕ) (q : Fin 2),
      Analysis.cn i (P.th.g l q t) ≤ Cs * Real.log p.N ^ Cs * E * p.N ^ (2 * p.β * i) := by
    intro i hi l q
    have h' := ((hCenv i p hp hN₁ R K Nprev hRH hA (le_of_eq hM.symm) t ht).2 l q).1
    have hneg : Analysis.cnorm i ((recipeH Pr p R Nprev Mβ).th.g l q t) =
        Analysis.cnorm i (P.th.g l q t) := by
      change Analysis.cnorm i (fun x ↦ -((Ftilde Pr p R Nprev Mβ).th.g l q t x)) = _
      have hc := Analysis.cnorm_const_mul (-1) i ((Ftilde Pr p R Nprev Mβ).th.g l q t)
      simp only [neg_one_mul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at hc
      exact hc
    rw [hneg] at h'
    have h : Analysis.cnorm i (P.th.g l q t) ≤
        ENNReal.ofReal (Cenv i * Real.log p.N ^ Cenv i * E * Layer.lamPow p i) := by
      refine h'.trans (le_of_eq ?_)
      rw [hEdef]; ring_nf
    have hrhs0 : 0 ≤ Cs * Real.log p.N ^ Cs * E * p.N ^ (2 * p.β * i) := by positivity
    have hCC : Cenv i * Real.log p.N ^ Cenv i ≤ Cs * Real.log p.N ^ Cs := by
      rcases le_or_gt (Cenv i) 0 with hc | _
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _))
          (by positivity)
      · have h1 : Cenv i ≤ Cs := le_trans (le_abs_self _) (hCi i hi)
        exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h1)
          (Real.rpow_nonneg hlog0 _) hCs0
    have hle : Cenv i * Real.log p.N ^ Cenv i * E * Layer.lamPow p i ≤
        Cs * Real.log p.N ^ Cs * E * p.N ^ (2 * p.β * i) := by
      unfold Layer.lamPow
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hE0)
        (Real.rpow_nonneg hNpos.le _)
    by_cases htop : Analysis.cnorm i (P.th.g l q t) = ⊤
    · have : ENNReal.ofReal (Cenv i * Real.log p.N ^ Cenv i * E * Layer.lamPow p i) = ⊤ :=
        eq_top_iff.mpr (htop ▸ h)
      exact absurd this ENNReal.ofReal_ne_top
    · unfold Analysis.cn
      exact ENNReal.toReal_le_of_le_ofReal hrhs0 (h.trans (ENNReal.ofReal_le_ofReal hle))
  set T : ℝ := C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
      (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * E * (2 ^ (j * k) * p.N ^ (k : ℝ)))) with hT
  have hT0 : 0 ≤ T := by positivity
  have hXs : ContDiff ℝ ∞ (R.X t) := src_rows_smooth_ring_aux_X R t
  have hstep3 : Analysis.cnorm k (Layer.Pres2.realTh R.X p.N P t) ≤
      ENNReal.ofReal (((P.th.L : ℝ) + 1) * (2 * T)) := by
    refine (Layer.cnorm_trig_modeSum_le_of_modes (fun l q ↦ P.th.g l q t) hT0 hXs
      (fun l hl ϑ g hg hs ↦ h45 (R.X t) p.M p.gammaStar K.CX _ hPH p.N hN1 l hl ϑ g hg hs) hgs
      (fun l _ q ↦ hgsupp l q) (fun q ↦ hz q t) fun l hl1 hlP q ↦ ?_).1
    have hlL : l ≤ 2 ^ j := by rw [hjdef]; omega
    have hsum : ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i) ≤
        ((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * E * (2 ^ (j * k) * p.N ^ (k : ℝ))) := by
      have heach : ∀ i ∈ Finset.range (k + 1),
          Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i) ≤
            Cs * Real.log p.N ^ Cs * E * (2 ^ (j * k) * p.N ^ (k : ℝ)) := by
        intro i hi
        have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
        exact Layer.cn_mul_pow_le_of_cn_le p.N p.β k i j l _ _ hN1 hβ2 hik hlL
          (by positivity) (hgenv i hik l q)
      calc ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i)
          ≤ ∑ i ∈ Finset.range (k + 1),
              Cs * Real.log p.N ^ Cs * E * (2 ^ (j * k) * p.N ^ (k : ℝ)) :=
            Finset.sum_le_sum heach
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hgauge := Layer.piece_size_th_aux_gauge (Real.log p.N) Cg p.gammaStar K.CX e45 hlog0 hγ0
      K.CX_pos.le hRH.gauge.gammaStar hRH.gauge.CX
    have hs0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Analysis.cn_nonneg _ _) (by positivity)
    calc C45 * (p.gammaStar + K.CX) ^ e45 *
          ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i)
        ≤ C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
            (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * E * (2 ^ (j * k) * p.N ^ (k : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hgauge hC45) hsum hs0 (by positivity)
      _ = T := rfl
  rw [hFt, hm0]
  refine hstep3.trans (ENNReal.ofReal_le_ofReal ?_)
  have hL : (P.th.L : ℝ) + 1 ≤ (2 : ℝ) ^ j + 1 := by
    have : (P.th.L : ℝ) ≤ (2 : ℝ) ^ j := by rw [hjdef]; exact_mod_cast hLft
    linarith
  have hexpo := m0_add_one_add_beta_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  have hNk : Sc * p.N ^ (k : ℝ) ≤ 64 * p.N ^ (-2 : ℝ) := by
    rw [hSc, mul_assoc, mul_assoc, mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
        ← Real.rpow_add hNpos]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by norm_num)
    rw [hp]; linarith [hexpo, hβ0]
  have hEN : E * (2 ^ (j * k) * p.N ^ (k : ℝ)) ≤
      Real.log p.N ^ Cg * (2 ^ (j * k)) * (64 * p.N ^ (-2 : ℝ)) := by
    calc E * (2 ^ (j * k) * p.N ^ (k : ℝ)) ≤
          (Real.log p.N ^ Cg * Sc) * (2 ^ (j * k) * p.N ^ (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
      _ = Real.log p.N ^ Cg * 2 ^ (j * k) * (Sc * p.N ^ (k : ℝ)) := by ring
      _ ≤ Real.log p.N ^ Cg * 2 ^ (j * k) * (64 * p.N ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hNk (by positivity)
  have hlogs : Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs * Real.log p.N ^ Cg =
      Real.log p.N ^ (Cg * e45 + Cs + Cg) := by cas
  have hTle : T ≤ C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
      (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs *
        (Real.log p.N ^ Cg * 2 ^ (j * k) * (64 * p.N ^ (-2 : ℝ))))) := by
    rw [hT]
    have : Cs * Real.log p.N ^ Cs * E * (2 ^ (j * k) * p.N ^ (k : ℝ)) ≤
        Cs * Real.log p.N ^ Cs * (Real.log p.N ^ Cg * 2 ^ (j * k) * (64 * p.N ^ (-2 : ℝ))) := by
      rw [mul_assoc (Cs * Real.log p.N ^ Cs)]
      exact mul_le_mul_of_nonneg_left hEN (by positivity)
    gcongr
  calc ((P.th.L : ℝ) + 1) * (2 * T) ≤ ((2 : ℝ) ^ j + 1) * (2 * T) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
    _ ≤ ((2 : ℝ) ^ j + 1) * (2 * (C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
          (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs *
            (Real.log p.N ^ Cg * 2 ^ (j * k) * (64 * p.N ^ (-2 : ℝ))))))) := by
        gcongr
    _ = A * Real.log p.N ^ (Cg * ↑e45 + Cs + Cg) * p.N ^ (-2 : ℝ) := by rw [← hlogs, hAdef]; ring

/-- The velocity form of the vorticity part of the force left by the last piece has ring velocity
norm at most `A (log N) ^ a N ^ (-2)`. -/
private theorem lemma48_h_ring_s_unq_4_aux_omega (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr A a : ℝ, 0 ≤ A ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        velCnormRing g (B.xc t) p.m0
          (velFormRing Kop (B.xc t) (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) t)) ≤
          ENNReal.ofReal (A * Real.log p.N ^ a * p.N ^ (-2 : ℝ)) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  have hM1 : 1 ≤ Mβ := by cas
  set j : ℕ := Mβ + 1 with hjdef
  obtain ⟨N₁, h47⟩ := srcBound_recipe_ring g Pr β Cg hCg
  have hsm := piece_smooth_ring Pr β Cg
  obtain ⟨C45, hC45, e45, h45⟩ := exists_cnorm_mul_sin_cos_phase_le_ring g k
  obtain ⟨CK, hCK⟩ := vM_ring_s_cyl_4_aux_p9_KN_cbound hK k
  have h47k : ∀ i : ℕ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → N₁ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → Mβ ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt (pieces Pr p R Nprev) p κ B R C Mβ i t ∧
        SrcBoundAt (recipeH Pr p R Nprev) p κ B R C Mβ i t := fun i ↦ h47 i Mβ hM1
  choose Cenv hCenv using h47k
  set Cs : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), |Cenv i|
  have hCs1 : 1 ≤ Cs := by
    have : 0 ≤ ∑ i ∈ Finset.range (k + 1), |Cenv i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hCs0 : 0 ≤ Cs := by linarith
  have hCi : ∀ i ≤ k, |Cenv i| ≤ Cs := by
    intro i hi
    have : |Cenv i| ≤ ∑ i ∈ Finset.range (k + 1), |Cenv i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (Cenv i)) (Finset.mem_range.mpr (by omega))
    linarith
  set A : ℝ :=
    (CK : ℝ) * (((2 : ℝ) ^ j + 1) * 2 *
        (C45 * 2 ^ e45 * (((k : ℝ) + 1) * (Cs * 2 ^ j * 64 * 2 ^ (j * k)))))
    with hAdef
  have hA0 : 0 ≤ A := by positivity
  refine ⟨N₁, A, Cg * e45 + Cs + Cg + Cg, hA0, ?_⟩
  intro p hp hN κ B R K Nprev hRH hA t ht
  have hN₁ : N₁ ≤ p.N := hN
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hPH := hRH.phase t ht
  obtain ⟨hsuppAll, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hRH t ht
  have hFt : Ftilde Pr p R Nprev p.M = Ftilde Pr p R Nprev Mβ := congrArg (Ftilde Pr p R Nprev) hM
  obtain ⟨-, -, -, hLfo, -, -, -, hz⟩ := piece_bands_ring Pr p R Nprev Mβ hM1
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hRH.gauge.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hRH.gauge.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hβ2 : p.β ≤ 1 / 2 := by linarith [p.β_le]
  have hγ0 : 0 ≤ p.gammaStar := by linarith [hPH.one_le_γ]
  obtain ⟨hσ0, hσg⟩ := sigma_le_gauge p R K Nprev Cg hCg hRH
  obtain ⟨hν0, hνg⟩ := Layer.piece_size_om_aux_nu p B.toBackground K Nprev Cg hRH.gauge
  obtain ⟨hgr0, hgr⟩ := hA t ht
  set E : ℝ := B.sigma κ * envScale p R Mβ t * p.N ^ (-(3 * p.β / 2)) with hEdef
  have henv0 : 0 ≤ envScale p R Mβ t := by
    unfold envScale
    have : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    positivity
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  set Sc : ℝ := 64 * p.N ^ (-1 + p.β) * p.N ^ (-(p.β * ((Mβ : ℝ) - 1))) * p.N ^
      (-(3 * p.β / 2)) with hSc
  have hE : E ≤ Real.log p.N ^ Cg * Sc := by
    rw [hEdef, hSc]
    unfold envScale
    have h1 : R.growth t * p.thetaSeed ≤ 64 * p.N ^ (-1 + p.β) :=
      hgr.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hNpos.le _))
    have h2 : B.sigma κ ≤ Real.log p.N ^ Cg := hσg
    have h3 : 0 ≤ p.N ^ (-(p.β * ((Mβ : ℝ) - 1))) * p.N ^ (-(3 * p.β / 2)) := by positivity
    calc B.sigma κ * (R.growth t * p.thetaSeed * p.N ^ (-(p.β * ((Mβ : ℝ) - 1)))) * p.N ^
          (-(3 * p.β / 2))
        = B.sigma κ * (R.growth t * p.thetaSeed) *
          (p.N ^ (-(p.β * ((Mβ : ℝ) - 1))) * p.N ^ (-(3 * p.β / 2))) := by
          linarith
      _ ≤ Real.log p.N ^ Cg * (64 * p.N ^ (-1 + p.β)) *
          (p.N ^ (-(p.β * ((Mβ : ℝ) - 1))) * p.N ^ (-(3 * p.β / 2))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h2 h1 (mul_nonneg hgr0 (by positivity))
            (Real.rpow_nonneg hlog0 _)) h3
      _ = _ := by ring
  set V : ℝ := B.nu κ p.N * (2 : ℝ) ^ j with hVdef
  have hVle : V ≤ p.N * Real.log p.N ^ Cg * 2 ^ j := by
    rw [hVdef]
    have : B.nu κ p.N ≤ p.N * Real.log p.N ^ Cg := hνg
    exact mul_le_mul_of_nonneg_right this (by positivity)
  set P := Ftilde Pr p R Nprev Mβ
  have hgs : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.om.g l q t) := fun l q ↦
    (hsm p hp R K Nprev hRH Mβ hM1 t ht l q).2.2.2.1
  have hgsupp : ∀ (l : ℕ) (q : Fin 2),
      tsupport (P.om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := fun l q ↦
    (hsuppAll Mβ hM1 l q).2.2.2.trans hseed
  have hgenv : ∀ i ≤ k, ∀ (l : ℕ), l ≤ 2 ^ j → ∀ (q : Fin 2),
      Analysis.cn i (P.om.g l q t) ≤ Cs * Real.log p.N ^ Cs * (V * E) * p.N ^ (2 * p.β * i) := by
    intro i hi l hl q
    have h' := ((hCenv i p hp hN₁ R K Nprev hRH hA (le_of_eq hM.symm) t ht).2 l q).2
    have hneg : Analysis.cnorm i ((recipeH Pr p R Nprev Mβ).om.g l q t) =
        Analysis.cnorm i (P.om.g l q t) := by
      change Analysis.cnorm i (fun x ↦ -((Ftilde Pr p R Nprev Mβ).om.g l q t x)) = _
      have hc := Analysis.cnorm_const_mul (-1) i ((Ftilde Pr p R Nprev Mβ).om.g l q t)
      simp only [neg_one_mul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at hc
      exact hc
    rw [hneg] at h'
    have h : Analysis.cnorm i (P.om.g l q t) ≤
        ENNReal.ofReal ((B.nu κ p.N * l) *
          (Cenv i * Real.log p.N ^ Cenv i * E * Layer.lamPow p i)) := by
      refine h'.trans (le_of_eq ?_)
      rw [hEdef]; ring_nf
    have hrhs0 : 0 ≤ Cs * Real.log p.N ^ Cs * (V * E) * p.N ^ (2 * p.β * i) := by positivity
    have hCC : Cenv i * Real.log p.N ^ Cenv i ≤ Cs * Real.log p.N ^ Cs := by
      rcases le_or_gt (Cenv i) 0 with hc | _
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _))
          (by positivity)
      · have h1 : Cenv i ≤ Cs := le_trans (le_abs_self _) (hCi i hi)
        exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h1)
          (Real.rpow_nonneg hlog0 _) hCs0
    have hnl : B.nu κ p.N * l ≤ V := by
      rw [hVdef]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hν0
    have hle : (B.nu κ p.N * l) * (Cenv i * Real.log p.N ^ Cenv i * E * Layer.lamPow p i) ≤
        Cs * Real.log p.N ^ Cs * (V * E) * p.N ^ (2 * p.β * i) := by
      unfold Layer.lamPow
      rcases le_or_gt (Cenv i * Real.log p.N ^ Cenv i) 0 with hc | _
      · have : (B.nu κ p.N * l) *
            (Cenv i * Real.log p.N ^ Cenv i * E * p.N ^ (2 * p.β * (i : ℝ))) ≤ 0 := by
          have h1 : Cenv i * Real.log p.N ^ Cenv i * E * p.N ^ (2 * p.β * (i : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc hE0)
              (Real.rpow_nonneg hNpos.le _)
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hν0 (Nat.cast_nonneg l)) h1
        exact this.trans hrhs0
      · calc (B.nu κ p.N * l) * (Cenv i * Real.log p.N ^ Cenv i * E * p.N ^ (2 * p.β * (i : ℝ)))
            = (Cenv i * Real.log p.N ^ Cenv i) * ((B.nu κ p.N * l) * E) * p.N ^
              (2 * p.β * (i : ℝ)) := by ring
          _ ≤ (Cs * Real.log p.N ^ Cs) * (V * E) * p.N ^ (2 * p.β * (i : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hCC (mul_le_mul_of_nonneg_right hnl hE0)
              (mul_nonneg (mul_nonneg hν0 (Nat.cast_nonneg l)) hE0) (by positivity))
                (Real.rpow_nonneg hNpos.le _)
    by_cases htop : Analysis.cnorm i (P.om.g l q t) = ⊤
    · have :
          ENNReal.ofReal ((B.nu κ p.N * l) *
            (Cenv i * Real.log p.N ^ Cenv i * E * Layer.lamPow p i)) = ⊤ :=
        eq_top_iff.mpr (htop ▸ h)
      exact absurd this ENNReal.ofReal_ne_top
    · unfold Analysis.cn
      exact ENNReal.toReal_le_of_le_ofReal hrhs0 (h.trans (ENNReal.ofReal_le_ofReal hle))
  set T : ℝ := C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
      (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * (V * E) * (2 ^ (j * k) * p.N ^ (k : ℝ)))) with hT
  have hT0 : 0 ≤ T := by positivity
  have hphase : ∀ (l : ℕ) (q : Fin 2) (x : R2),
      Layer.Pres2.phase R.X p.N l q t x = Layer.phaseΦ p.N l (R.X t) (Analysis.slotPhase q) x := by
    intro l q x; simp only [Layer.Pres2.phase, Layer.phaseΦ, Layer.phiL]; ring
  have hfun : ∀ (l : ℕ) (q : Fin 2),
      (fun x ↦ P.om.g l q t x * Real.cos (Layer.Pres2.phase R.X p.N l q t x)) =
        fun x ↦ P.om.g l q t x * Real.cos
          (Layer.phaseΦ p.N l (R.X t) (Analysis.slotPhase q) x) := by
    intro l q; funext x; rw [hphase]
  have hsm_term : ∀ (l : ℕ) (q : Fin 2),
      ContDiff ℝ ∞ (fun x ↦ P.om.g l q t x * Real.cos (Layer.Pres2.phase R.X p.N l q t x)) := by
    intro l q
    rw [hfun]
    exact (hgs l q).mul (contDiff_sin_cos_phase_ring _ _ _ _ _ _ hPH p.N l _).2
  have hXs : ContDiff ℝ ∞ (R.X t) := src_rows_smooth_ring_aux_X R t
  have hstep3 : Analysis.cnorm k (Layer.Pres2.realOm R.X p.N P t) ≤
      ENNReal.ofReal (((P.om.L : ℝ) + 1) * (2 * T)) := by
    refine (Layer.cnorm_trig_modeSum_le_of_modes (fun l q ↦ P.om.g l q t) hT0 hXs
      (fun l hl ϑ g hg hs ↦ h45 (R.X t) p.M p.gammaStar K.CX _ hPH p.N hN1 l hl ϑ g hg hs) hgs
      (fun l _ q ↦ hgsupp l q) (fun q ↦ hz q t) fun l hl1 hlP q ↦ ?_).2
    have hlL : l ≤ 2 ^ j := by rw [hjdef]; omega
    have hsum : ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.om.g l q t) * (p.N * l) ^ (k - i) ≤
        ((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * (V * E) * (2 ^ (j * k) * p.N ^ (k : ℝ))) := by
      have heach : ∀ i ∈ Finset.range (k + 1),
          Analysis.cn i (P.om.g l q t) * (p.N * l) ^ (k - i) ≤
            Cs * Real.log p.N ^ Cs * (V * E) * (2 ^ (j * k) * p.N ^ (k : ℝ)) := by
        intro i hi
        have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
        exact Layer.cn_mul_pow_le_of_cn_le p.N p.β k i j l _ _ hN1 hβ2 hik hlL
          (by positivity) (hgenv i hik l hlL q)
      calc ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.om.g l q t) * (p.N * l) ^ (k - i)
          ≤ ∑ i ∈ Finset.range (k + 1),
              Cs * Real.log p.N ^ Cs * (V * E) * (2 ^ (j * k) * p.N ^ (k : ℝ)) :=
            Finset.sum_le_sum heach
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hgauge := Layer.piece_size_th_aux_gauge (Real.log p.N) Cg p.gammaStar K.CX e45 hlog0 hγ0
      K.CX_pos.le hRH.gauge.gammaStar hRH.gauge.CX
    have hs0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.om.g l q t) * (p.N * l) ^ (k - i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Analysis.cn_nonneg _ _) (by positivity)
    calc C45 * (p.gammaStar + K.CX) ^ e45 *
          ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.om.g l q t) * (p.N * l) ^ (k - i)
        ≤ C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
            (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * (V * E) * (2 ^ (j * k) * p.N ^ (k : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hgauge hC45) hsum hs0 (by positivity)
      _ = T := rfl
  have hreal_smooth : ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N P t) := by
    unfold Layer.Pres2.realOm
    exact ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦ hsm_term l q
  have hℓR : p.gammaStar * p.ell ≤ g.R₀ := by
    have h1 := hPH.ℓ'_le
    have h2 : ell0Ring g p.gammaStar K.CX ≤ g.R₀ / 2 := by
      unfold ell0Ring; exact (min_le_right _ _).trans (min_le_left _ _)
    have := g.R₀_pos
    linarith
  have hreal_tsupp : tsupport (Layer.Pres2.realOm R.X p.N P t) ⊆
      Metric.closedBall (0 : R2) g.R₀ := by
    have hsub : Function.support (Layer.Pres2.realOm R.X p.N P t) ⊆
        Metric.closedBall (0 : R2) (p.gammaStar * p.ell) := by
      intro x hx
      by_contra hxb
      apply hx
      have hzero : ∀ (l : ℕ) (q : Fin 2), P.om.g l q t x = 0 := by
        intro l q
        have hxn : x ∉ tsupport (P.om.g l q t) := fun h' ↦
          hxb (Metric.ball_subset_closedBall (hgsupp l q h'))
        exact image_eq_zero_of_notMem_tsupport hxn
      unfold Layer.Pres2.realOm
      exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by rw [hzero l q, zero_mul]
    refine (closure_minimal hsub Metric.isClosed_closedBall).trans ?_
    exact Metric.closedBall_subset_closedBall hℓR
  have hreal_cpt : HasCompactSupport (Layer.Pres2.realOm R.X p.N P t) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) g.R₀)
      (isClosed_tsupport _) hreal_tsupp
  have hxc : g.NodeOK (B.xc t) := hRH.wf.node_ok t ht
  rw [hFt, hm0]
  have hKN : velCnormRing g (B.xc t) k (velFormRing Kop (B.xc t) (Layer.Pres2.realOm R.X p.N P t)) ≤
      (CK : ℝ≥0∞) * Analysis.cnorm k (Layer.Pres2.realOm R.X p.N P t) :=
    hCK (B.xc t) hxc _ hreal_smooth hreal_cpt
      (hreal_tsupp.trans (Metric.closedBall_subset_closedBall (by linarith [g.R₀_pos])))
  refine hKN.trans ?_
  refine (mul_le_mul_right hstep3 _).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg CK)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hL : (P.om.L : ℝ) + 1 ≤ (2 : ℝ) ^ j + 1 := by
    have : (P.om.L : ℝ) ≤ (2 : ℝ) ^ j := by rw [hjdef]; exact_mod_cast hLfo
    linarith
  have hexpo := m0_add_one_add_beta_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  have hNk : p.N * Sc * p.N ^ (k : ℝ) ≤ 64 * p.N ^ (-2 : ℝ) := by
    have e1 : p.N * Sc * p.N ^ (k : ℝ) =
        64 * (p.N ^ (1 : ℝ) * p.N ^ (-1 + p.β) * p.N ^ (-(p.β * ((Mβ : ℝ) - 1))) *
        p.N ^ (-(3 * p.β / 2)) * p.N ^ (k : ℝ)) := by rw [hSc, Real.rpow_one]; ring
    rw [e1, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
        ← Real.rpow_add hNpos]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by norm_num)
    rw [hp]; linarith [hexpo, hβ0]
  have hVE : V * E * (2 ^ (j * k) * p.N ^ (k : ℝ)) ≤
      Real.log p.N ^ Cg * Real.log p.N ^ Cg * 2 ^ j * 2 ^ (j * k) * (64 * p.N ^ (-2 : ℝ)) := by
    calc V * E * (2 ^ (j * k) * p.N ^ (k : ℝ))
        ≤ (p.N * Real.log p.N ^ Cg * 2 ^ j) * (Real.log p.N ^ Cg * Sc) *
          (2 ^ (j * k) * p.N ^ (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hVle hE hE0 (by positivity)) (by positivity)
      _ = Real.log p.N ^ Cg * Real.log p.N ^ Cg * 2 ^ j * 2 ^ (j * k) *
          (p.N * Sc * p.N ^ (k : ℝ)) := by ring
      _ ≤ Real.log p.N ^ Cg * Real.log p.N ^ Cg * 2 ^ j * 2 ^ (j * k) * (64 * p.N ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hNk (by positivity)
  have hlogs : Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs *
      (Real.log p.N ^ Cg * Real.log p.N ^ Cg) =
      Real.log p.N ^ (Cg * e45 + Cs + Cg + Cg) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    congr 1; ring
  have hTle : T ≤ C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
      (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs *
        (Real.log p.N ^ Cg * Real.log p.N ^ Cg * 2 ^ j * 2 ^ (j * k) *
          (64 * p.N ^ (-2 : ℝ))))) := by
    rw [hT]
    have : Cs * Real.log p.N ^ Cs * (V * E) * (2 ^ (j * k) * p.N ^ (k : ℝ)) ≤
        Cs * Real.log p.N ^ Cs * (Real.log p.N ^ Cg * Real.log p.N ^ Cg * 2 ^ j * 2 ^ (j * k) *
          (64 * p.N ^ (-2 : ℝ))) := by
      rw [mul_assoc (Cs * Real.log p.N ^ Cs)]
      exact mul_le_mul_of_nonneg_left hVE (by positivity)
    gcongr
  calc (CK : ℝ) * (((P.om.L : ℝ) + 1) * (2 * T)) ≤
        (CK : ℝ) * (((2 : ℝ) ^ j + 1) * (2 * T)) := by gcongr
    _ ≤ (CK : ℝ) * (((2 : ℝ) ^ j + 1) * (2 * (C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
          (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs *
            (Real.log p.N ^ Cg * Real.log p.N ^ Cg * 2 ^ j * 2 ^ (j * k) *
              (64 * p.N ^ (-2 : ℝ)))))))) := by
        gcongr
    _ = A * Real.log p.N ^ (Cg * ↑e45 + Cs + Cg + Cg) * p.N ^ (-2 : ℝ) := by
      rw [← hlogs, hAdef]; ring

/-- Lemma 4.8 (h) on the ring: past a threshold in `N`, the force left by the last piece `M` has
swirl `C^{m0}` norm plus velocity-form norm at most `N⁻¹` at every time of the stage. -/
theorem cnorm_last_error_le_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) t) +
            velCnormRing g (B.xc t) p.m0
              (velFormRing Kop (B.xc t) (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) t)) ≤
          ENNReal.ofReal (p.N ^ (-(1 : ℝ))) := by
  obtain ⟨Nθ, Aθ, aθ, hAθ0, hθ⟩ := lemma48_h_ring_s_unq_4_aux_theta g Pr β Cg hCg
  obtain ⟨Nω, Aω, aω, hAω0, hω⟩ := lemma48_h_ring_s_unq_4_aux_omega g Kop hK Pr β Cg hCg
  obtain ⟨N₁, hN₁⟩ := Layer.polylog_absorb (Aθ + Aω) (max aθ aω) 1 one_pos
  refine ⟨max (max Nθ Nω) N₁, ?_⟩
  intro p hp hN κ B R K Nprev hRH hA t ht
  have hNθ : Nθ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNω : Nω ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1' := hN₁ p.N (le_trans (le_max_right _ _) hN)
  have h1 := hθ p hp hNθ R K Nprev hRH hA t ht
  have h2 := hω p hp hNω R K Nprev hRH hA t ht
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := hRH.gauge.one_le_log_N
  have hl1 : Real.log p.N ^ aθ ≤ Real.log p.N ^ (max aθ aω) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
  have hl2 : Real.log p.N ^ aω ≤ Real.log p.N ^ (max aθ aω) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
  have hQ0 : 0 ≤ p.N ^ (-2 : ℝ) := by positivity
  have hθ0 : 0 ≤ Aθ * Real.log p.N ^ aθ * p.N ^ (-2 : ℝ) := by positivity
  have hω0 : 0 ≤ Aω * Real.log p.N ^ aω * p.N ^ (-2 : ℝ) := by positivity
  have hsum : Aθ * Real.log p.N ^ aθ * p.N ^ (-2 : ℝ) + Aω * Real.log p.N ^ aω * p.N ^ (-2 : ℝ) ≤
      p.N ^ (-1 : ℝ) := by
    calc Aθ * Real.log p.N ^ aθ * p.N ^ (-2 : ℝ) + Aω * Real.log p.N ^ aω * p.N ^ (-2 : ℝ)
        ≤ Aθ * Real.log p.N ^ (max aθ aω) * p.N ^ (-2 : ℝ) +
            Aω * Real.log p.N ^ (max aθ aω) * p.N ^ (-2 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl1 hAθ0) hQ0)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2 hAω0) hQ0)
      _ = ((Aθ + Aω) * Real.log p.N ^ (max aθ aω)) * p.N ^ (-2 : ℝ) := by ring
      _ ≤ p.N ^ (1 : ℝ) * p.N ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hN1' hQ0
      _ = p.N ^ (-1 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  calc Analysis.cnorm p.m0 (Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) t) +
        velCnormRing g (B.xc t) p.m0
          (velFormRing Kop (B.xc t) (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) t))
      ≤ ENNReal.ofReal (Aθ * Real.log p.N ^ aθ * p.N ^ (-2 : ℝ)) +
          ENNReal.ofReal (Aω * Real.log p.N ^ aω * p.N ^ (-2 : ℝ)) := add_le_add h1 h2
    _ = ENNReal.ofReal (Aθ * Real.log p.N ^ aθ * p.N ^ (-2 : ℝ) +
          Aω * Real.log p.N ^ aω * p.N ^ (-2 : ℝ)) := (ENNReal.ofReal_add hθ0 hω0).symm
    _ ≤ ENNReal.ofReal (p.N ^ (-1 : ℝ)) := ENNReal.ofReal_le_ofReal hsum

end EulerBlowup.Ring.Layer
