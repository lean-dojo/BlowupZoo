/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.TimeRates.JointSmooth.Layer
import PDE.DistributionTheory.TestFunction.IntegrationByParts
import PDE.FDeriv.PartialDeriv.Support

import EulerBlowup.Geometry.Objects
public import EulerBlowup.Tower.TheoremK
public import EulerBlowup.Evolution.PDE.Interface
public import EulerBlowup.Geometry.Ledger
import BoussinesqBlowup.SolutionConstruction.ForceSum
import EulerBlowup.Geometry.Merid
import CAS.CEGA
public import EulerBlowup.Layer.TimeRates.Fields
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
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
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The designed fields of the ring tower and their force

We define the designed swirl `Designed.Gam`, vorticity `Designed.om` and velocity `Designed.vel` of
a ring tower, the background and steering fields plus every planar layer switched on at its
insertion time, and the residuals `Designed.FGam` and `Designed.Fom` they leave in the swirl and
vorticity equations, with `Designed.fphi = FGam / r` the azimuthal force. `layerRes_frame`
identifies each layer residual with the force of the ring layer recipe at its node, and
`om_moment_zero` and `Fom_moment_zero` show that the designed vorticity and the vorticity force have
integral zero. `node_near_ring` keeps the centre within `10^-7 r₀` of the middle of the core,
`Tstar_finite` gives a finite blowup time, and `gamma_near_base` bounds the swirl change.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring

namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring.Tower

namespace Designed

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : Tower.TowerData g κc Pr)

/-- The swirl of layer `m`: its planar temperature layer at the offset from the centre, after
insertion. -/
@[expose]
def GamL (m : ℕ) (t : ℝ) (y : R2) : ℝ := if T.pl.tIn m ≤ t then T.pl.θL m t (y - T.xc t) else 0
/-- The vorticity of layer `m` after insertion. -/
@[expose]
def omL (m : ℕ) (t : ℝ) (y : R2) : ℝ := if T.pl.tIn m ≤ t then T.pl.omL m t (y - T.xc t) else 0
/-- The velocity of layer `m` after insertion. -/
@[expose]
def vL (m : ℕ) (t : ℝ) (y : R2) : R2 := if T.pl.tIn m ≤ t then T.pl.uL m t (y - T.xc t) else 0

/-- The designed swirl: the background swirl plus all layer swirls. -/
@[expose] def Gam (t : ℝ) (y : R2) : ℝ := T.GamBar y + ∑' m, GamL T m t y
/-- The designed vorticity: the steering vorticity plus all layer vorticities. -/
@[expose] def om (t : ℝ) (y : R2) : ℝ := T.omSt t y + ∑' m, omL T m t y
/-- The designed velocity: the steering velocity plus all layer velocities. -/
@[expose] def vel (t : ℝ) (y : R2) : R2 := T.vSt t y + ∑' m, vL T m t y
/-- The swirl residual `∂_t Γ + v · ∇Γ`. -/
@[expose] def FGam (t : ℝ) (y : R2) : ℝ := pdt (Gam T) t y + advect (vel T t) (Gam T t) y
/-- The azimuthal force `FGam / r`. -/
@[expose] def fphi (t : ℝ) (y : R2) : ℝ := FGam T t y / g.rad y
/-- The vorticity residual `∂_t ω + v · ∇ω - (v_r / r) ω - r⁻³ ∂_z (Γ²)`. -/
@[expose] def Fom (t : ℝ) (y : R2) : ℝ :=
  pdt (om T) t y + advect (vel T t) (om T t) y - (vel T t y) 1 / g.rad y * om T t y -
    torque g (Gam T t) y
/-- The steering part of the azimuthal force: the stirrer transporting the background swirl, over
`r`. -/
@[expose] def fSteerPhi (t : ℝ) (y : R2) : ℝ := advect (T.vSt t) T.GamBar y / g.rad y
/-- The steering part of the vorticity force. -/
@[expose] def rSt (t : ℝ) (y : R2) : ℝ := Tower.rSteer g T.GamBar T.vSt T.omSt t y

end Designed

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- Every time before the blowup time lies in some stage interval `I n` before `t_(n+1)`. -/
theorem layerRes_frame_stage_aux (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (τ : ℝ) (hτ : τ ∈ Ico 0 T.pl.Tstar) :
    ∃ n : ℕ, τ ∈ T.pl.I n ∧ τ < T.pl.t (n + 1) := by
  have hex : ∃ k : ℕ, τ < T.pl.t k := by
    by_cases hb : BddAbove (Set.range T.pl.t)
    · exact (lt_ciSup_iff hb).1 hτ.2
    · exfalso
      have h0 : T.pl.Tstar = 0 := Real.iSup_of_not_bddAbove hb
      have := hτ.2; rw [h0] at this; linarith [hτ.1]
  classical
  let k := Nat.find hex
  have hk : τ < T.pl.t k := Nat.find_spec hex
  have ht0 : T.pl.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero
  have hk1 : k ≠ 0 := by grind
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk1
  have hmin : ¬ τ < T.pl.t n := Nat.find_min hex (by omega)
  refine ⟨n, ⟨not_lt.1 hmin, ?_⟩, ?_⟩
  · have : τ < T.pl.t (n + 1) := by simpa [k, hn] using hk
    exact this.le
  · simpa [k, hn] using hk

/-- The node background of layer `m` read at horizon `H` and at time `s` agree at `s`. -/
private theorem layerRes_frame_bg_aux (T : Tower.TowerData g κc Pr) (m : ℕ) (s H : ℝ)
    (htin : T.pl.tIn m < s) (hsH : s < H)
    (h0 : 0 ≤ T.pl.tIn m) (hnode : DifferentiableAt ℝ (T.node m) s) :
    Layer.BgAgreeRing (T.nbg m H) (T.nbg m s) s := by
  have hv : ∀ s' ∈ Icc (T.pl.tIn m) s,
      derivWithin (T.node m) (Icc (T.pl.tIn m) H) s' =
        derivWithin (T.node m) (Icc (T.pl.tIn m) s) s' := by
    intro s' hs'
    rcases lt_or_eq_of_le hs'.2 with hlt | heq
    · apply derivWithin_congr_set
      filter_upwards [Iio_mem_nhds hlt] with τ hτ
      simp only [eq_iff_iff, mem_Iio] at hτ ⊢
      exact ⟨fun h ↦ ⟨h.1, hτ.le⟩, fun h ↦ ⟨h.1, h.2.trans hsH.le⟩⟩
    · subst heq
      rw [hnode.derivWithin (uniqueDiffOn_Icc (htin.trans hsH) s' ⟨htin.le, hsH.le⟩),
        hnode.derivWithin (uniqueDiffOn_Icc htin s' ⟨htin.le, le_rfl⟩)]
  have hcl : ∀ τ, τ ≤ s → max (min τ H) (T.pl.tIn m) = max (min τ s) (T.pl.tIn m) := by grind
  have hclv : ∀ τ, τ ≤ s → max (min τ s) (T.pl.tIn m) ∈ Icc (T.pl.tIn m) s := by grind
  have hxc : ∀ τ, τ ≤ s → (T.nbg m H).xc τ = (T.nbg m s).xc τ := by
    intro τ hτ
    change T.node m (max (min τ H) (T.pl.tIn m)) + (τ - max (min τ H) (T.pl.tIn m)) •
        derivWithin (T.node m) (Icc (T.pl.tIn m) H) (max (min τ H) (T.pl.tIn m)) =
      T.node m (max (min τ s) (T.pl.tIn m)) + (τ - max (min τ s) (T.pl.tIn m)) •
        derivWithin (T.node m) (Icc (T.pl.tIn m) s) (max (min τ s) (T.pl.tIn m))
    rw [hcl τ hτ, hv _ (hclv τ hτ)]
  refine ⟨rfl, rfl, rfl, fun s' hs' ↦ ?_⟩
  have hs'1 : T.pl.tIn m ≤ s' := hs'.1
  have hs's : s' ≤ s := hs'.2
  have hmin1 : min s' H = s' := min_eq_left (hs's.trans hsH.le)
  have hmin2 : min s' s = s' := min_eq_left hs's
  have hcl2 : max (min s' s) (T.pl.tIn m) = s' := by rw [hmin2, max_eq_left hs'1]
  have hmax : max s' (T.pl.tIn m) = s' := max_eq_left hs'1
  refine ⟨?_, ?_, ?_, hxc s' hs's, ?_⟩
  · funext x
    change T.GamFlat m (min s' H) (T.nodeRel m (max (min s' H) (T.pl.tIn m)) + x) =
      T.GamFlat m (min s' s) (T.nodeRel m (max (min s' s) (T.pl.tIn m)) + x)
    rw [hmin1, hmin2, hmax]
  · funext x
    change T.Vlt m (min s' H) (T.nodeRel m (max (min s' H) (T.pl.tIn m)) + x) -
        derivWithin (T.node m) (Icc (T.pl.tIn m) H) (max (min s' H) (T.pl.tIn m)) =
      T.Vlt m (min s' s) (T.nodeRel m (max (min s' s) (T.pl.tIn m)) + x) -
        derivWithin (T.node m) (Icc (T.pl.tIn m) s) (max (min s' s) (T.pl.tIn m))
    rw [hmin1, hmin2, hmax, hv s' hs']
  · funext x
    change T.Wlt m (min s' H) (T.nodeRel m (max (min s' H) (T.pl.tIn m)) + x) =
      T.Wlt m (min s' s) (T.nodeRel m (max (min s' s) (T.pl.tIn m)) + x)
    rw [hmin1, hmin2, hmax]
  · rcases lt_or_eq_of_le hs's with hlt | heq
    · unfold nodeVel
      apply Filter.EventuallyEq.derivWithin_eq_of_nhds
      filter_upwards [Iio_mem_nhds hlt] with τ hτ
      exact hxc τ hτ.le
    · subst heq
      have hsp : 0 < s' := lt_of_le_of_lt h0 htin
      have hd : deriv (T.node m) s' = derivWithin (T.node m) (Icc (T.pl.tIn m) s') s' :=
        (hnode.derivWithin (uniqueDiffOn_Icc htin s' ⟨htin.le, le_rfl⟩)).symm
      have hH : (T.nbg m H).xc =ᶠ[𝓝 s'] T.node m := by
        filter_upwards [Ioo_mem_nhds htin hsH] with τ hτ
        change T.node m (max (min τ H) (T.pl.tIn m)) + (τ - max (min τ H) (T.pl.tIn m)) •
            derivWithin (T.node m) (Icc (T.pl.tIn m) H) (max (min τ H) (T.pl.tIn m)) = T.node m τ
        rw [min_eq_left hτ.2.le, max_eq_left hτ.1.le, sub_self, zero_smul, add_zero]
      have h1 : HasDerivAt (T.nbg m H).xc (deriv (T.node m) s') s' :=
        (hnode.hasDerivAt).congr_of_eventuallyEq hH
      have hL : HasDerivWithinAt (T.nbg m s').xc (deriv (T.node m) s') (Iic s') s' := by
        refine (hnode.hasDerivAt.hasDerivWithinAt).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin,
              mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htin)] with τ hτ hτ'
          change T.node m (max (min τ s') (T.pl.tIn m)) + (τ - max (min τ s') (T.pl.tIn m)) •
              derivWithin (T.node m) (Icc (T.pl.tIn m) s') (max (min τ s') (T.pl.tIn m)) =
                T.node m τ
          rw [min_eq_left (show τ ≤ s' from hτ), max_eq_left (le_of_lt hτ'),
              sub_self, zero_smul, add_zero]
        · change T.node m (max (min s' s') (T.pl.tIn m)) + (s' - max (min s' s') (T.pl.tIn m)) •
              derivWithin (T.node m) (Icc (T.pl.tIn m) s') (max (min s' s') (T.pl.tIn m)) =
                T.node m s'
          rw [min_self, max_eq_left htin.le, sub_self, zero_smul, add_zero]
      have hRt : HasDerivWithinAt (T.nbg m s').xc (deriv (T.node m) s') (Ici s') s' := by
        have haff : HasDerivWithinAt (fun τ ↦ T.node m s' + (τ - s') • deriv (T.node m) s')
            (deriv (T.node m) s') (Ici s') s' := by
          have := ((hasDerivAt_id s').sub_const s').smul_const (deriv (T.node m) s')
          simpa using (this.const_add (T.node m s')).hasDerivWithinAt
        refine haff.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with τ hτ
          change T.node m (max (min τ s') (T.pl.tIn m)) + (τ - max (min τ s') (T.pl.tIn m)) •
              derivWithin (T.node m) (Icc (T.pl.tIn m) s') (max (min τ s') (T.pl.tIn m)) = _
          rw [min_eq_right (show s' ≤ τ from hτ), max_eq_left htin.le, ← hd]
        · change T.node m (max (min s' s') (T.pl.tIn m)) + (s' - max (min s' s') (T.pl.tIn m)) •
              derivWithin (T.node m) (Icc (T.pl.tIn m) s') (max (min s' s') (T.pl.tIn m)) = _
          rw [min_self, max_eq_left htin.le]; simp
      have h2 : HasDerivAt (T.nbg m s').xc (deriv (T.node m) s') s' := by
        have := hL.union hRt
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
      unfold nodeVel
      rw [h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s' hsp.le),
        h2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s' hsp.le)]

/-- The residuals of each layer of the ring tower are the forces `FlayerGam`, `FlayerOm` of the ring
layer recipe, read at the offset from the layer's node. -/
theorem layerRes_frame (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (hs : s ∈ Ico 0 T.pl.Tstar) (hms : T.pl.tIn m ≤ s)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s)) (hR : T.IsKinOnRing m s R)
    (hOmW : ∀ τ' : ℝ, ∀ t ∈ Icc (T.pl.tIn m) τ', ∀ x : R2, T.node m t + x ∈ g.halfPlane →
      (T.nbg m τ').Om t x = T.Wlt m t (T.nodeRel m t + x)) :
    ∀ t ∈ Ioc (T.pl.tIn m) s, ∀ y ∈ g.halfPlane,
      Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m t y =
        Layer.FlayerGam K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t (y - T.node m t) ∧
      Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T) (Designed.GamL T)
        (Designed.omL T) m t y =
        Layer.FlayerOm K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t (y - T.node m t) := by
  intro t ht y hy
  have hRm := (hT.state m hm).1
  have ht0 : T.pl.t 0 = 0 := hRm.t_zero
  have htin0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1)
    rw [← ht0]; exact hRm.t_mono.monotoneOn (by simp) (by simp) (by omega)
  have htpos : 0 < t := lt_of_le_of_lt htin0 ht.1
  obtain ⟨n, hnI, hnlt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT s hs
  obtain ⟨H, hsH, hst, hsz⟩ : ∃ H, s < H ∧ T.StagePDEAtRing Cr m H ∧
      T.StageSizesAtRing K hK χ₀ hχ Cr m H := by
    by_cases hmn : m ≤ n
    · refine ⟨(s + T.pl.t (n + 1)) / 2, by linarith, ?_⟩
      have hI : (s + T.pl.t (n + 1)) / 2 ∈ T.pl.I n := ⟨by linarith [hnI.1], by linarith⟩
      obtain ⟨-, -, hst, -, hsz⟩ := hT.older n (by omega) _ hI m hm hmn
      exact ⟨hst, hsz⟩
    · have hmono : T.pl.t (n + 1) ≤
          T.pl.t m := hRm.t_mono.monotoneOn (by simp; omega) (by simp) (by omega)
      have hmono2 : T.pl.t m ≤ T.pl.t (m + 1) :=
        (hT.state (m + 1) (by omega)).1.t_mono.monotoneOn (by simp) (by simp) (by omega)
      obtain ⟨-, -, hst, -, hsz⟩ := hT.older m hm (T.pl.t m) ⟨le_rfl, hmono2⟩ m hm le_rfl
      exact ⟨T.pl.t m, by linarith, hst, hsz⟩
  have htH : t < H := lt_of_le_of_lt ht.2 hsH
  obtain ⟨Rb, hRbkin, hA2, Kc, hH2, -, -⟩ := hst
  obtain ⟨Ra, hRakin, tv, hout, -, -, hθ, hω, hu, _⟩ := hsz
  have hc12 := Tower.layerR_congr_of_isKinOnRing K T m H (T.pl.N (m - 1)) χ₀ Ra Rb hRakin hRbkin
  obtain ⟨hβpos, _, -⟩ := hRm.beta_dyadic m m hm le_rfl le_rfl
  have hNm : T.pl.N m = (T.pl.P m).N := by simp [Tower.TowerData.N]; omega
  have hthrR : Layer.NthrRatesRing g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β)
      (hCr0 _ hβpos).le χ₀ hχ ≤
      (T.pl.P m).N :=
    ((hNrateR _ hβpos).trans (hT.thresholds m hm)).trans (le_of_eq hNm)
  have hJspec :=
    Classical.choose_spec (Layer.layer_jointSmooth_ring g K hK Pr (T.pl.P m).β
        (Cr (T.pl.P m).β) χ₀ hχ)
  have hNJ :
      Classical.choose (Layer.layer_jointSmooth_ring g K hK Pr (T.pl.P m).β
        (Cr (T.pl.P m).β) χ₀ hχ) ≤
      (T.pl.P m).N := by
    refine le_trans ?_ hthrR
    unfold Layer.NthrRatesRing
    exact le_max_right (α := ℝ) _ _
  obtain ⟨hjG2, hjO2, -, -⟩ := hJspec (T.pl.P m) rfl hNJ Rb Kc (T.pl.N (m - 1)) hH2 hA2
  have hjG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1)) z.1 z.2) (Icc (T.pl.tIn m) H ×ˢ univ) :=
    hjG2.congr fun z hz ↦ (hc12 z.1 hz.1 z.2).1
  have hjO : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Layer.omegaLayerR Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀ z.1 z.2) (Icc
        (T.pl.tIn m) H ×ˢ univ) :=
    hjO2.congr fun z hz ↦ (hc12 z.1 hz.1 z.2).2.1
  have hnodeC : ContDiffOn ℝ ∞ (T.node m) (Icc (T.pl.tIn m) H) := by
    refine hH2.wf.smoothxc.congr fun τ hτ ↦ ?_
    have hτ' : T.pl.tIn m ≤ τ ∧ τ ≤ H := hτ
    change T.node m τ = T.node m (max (min τ H) (T.pl.tIn m)) + (τ - max (min τ H) (T.pl.tIn m)) •
      derivWithin (T.node m) (Icc (T.pl.tIn m) H) (max (min τ H) (T.pl.tIn m))
    rw [min_eq_left hτ'.2, max_eq_left hτ'.1]; simp
  have hnodeD : DifferentiableAt ℝ (T.node m) t :=
    (hnodeC.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds ht.1 htH)
  set vn : R2 := deriv (T.node m) t
  have hvn_w : derivWithin (T.node m) (Icc (T.pl.tIn m) H) t = vn :=
    hnodeD.derivWithin (uniqueDiffOn_Icc (ht.1.trans htH) t ⟨ht.1.le, htH.le⟩)
  have hnodeDs : DifferentiableAt ℝ (T.node m) s :=
    (hnodeC.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds (ht.1.trans_le ht.2) hsH)
  obtain ⟨Ras, hRas, hXt, hPhi, hRhat, had, hbd⟩ :=
    Tower.isKinOnRing_restrict T m H s ⟨hms, hsH.le⟩ (ht.1.trans_le ht.2)
    (fun u hu ↦ (hnodeC.differentiableOn (by simp)) u hu) Ra hRakin
  have hbg : Layer.BgAgreeRing (T.nbg m H) (T.nbg m s) s :=
    layerRes_frame_bg_aux T m s H (ht.1.trans_le ht.2) hsH htin0 hnodeDs
  have hkin : Layer.KinAgreeRing Ra Ras s := by
    refine ⟨fun u _ ↦ ?_, fun u _ u' _ ↦ ?_⟩
    · simp [hXt, had, hbd]
    · simp [hPhi, hRhat]
  have hcausal := Layer.layer_causal_congr K Pr (T.pl.P m) Ra Ras (T.pl.N (m - 1)) χ₀
      s hbg hkin hms t
      ⟨ht.1.le, ht.2⟩
  have hcs := Tower.layerR_congr_of_isKinOnRing K T m s (T.pl.N (m - 1)) χ₀ Ras R hRas hR t
      ⟨ht.1.le, ht.2⟩
  have hFG : Layer.FlayerGam K Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀ t =
      Layer.FlayerGam K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t := by
    rw [hcausal.2.2.2.2.2.1]; funext x; exact (hcs x).2.2.2.1
  have hFO : Layer.FlayerOm K Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀ t =
      Layer.FlayerOm K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t := by
    rw [hcausal.2.2.2.2.2.2]; funext x; exact (hcs x).2.2.2.2.1
  set x : R2 := y - T.node m t with hx
  have hmemt : t ∈ Icc (T.pl.tIn m) H := ⟨ht.1.le, htH.le⟩
  have hnoderel : ∀ y' : R2, y' - T.xc t - T.nodeRel m t = y' - T.node m t := by
    intro y'; unfold Tower.TowerData.nodeRel; abel
  have htin_le : ∀ i, i < m + 1 → T.pl.tIn i ≤ t := by
    intro i hi
    refine le_trans ?_ ht.1.le
    change T.pl.t (i - 1) ≤ T.pl.t (m - 1)
    exact hRm.t_mono.monotoneOn (by simp; omega) (by simp) (by omega)
  have hGamL : Designed.GamL T m t = fun y' ↦
      (Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) t (y' - T.node m t) := by
    funext y'; simp only [Designed.GamL, ite_eq_left (htin_le m (by omega)), hθ t hmemt, hnoderel]
  have homL : Designed.omL T m t = fun y' ↦
      (Layer.omegaLayerR Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) t (y' - T.node m t) := by
    funext y'; simp only [Designed.omL, ite_eq_left (htin_le m (by omega)), hω t hmemt, hnoderel]
  have hvL : ∀ y' : R2, Designed.vL T m t y' =
      (Layer.vLayer K Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) t (y' - T.node m t) := by
    intro y'; simp only [Designed.vL, ite_eq_left (htin_le m (by omega)), hu t hmemt, hnoderel]
  have hclt : max (min t H) (T.pl.tIn m) = t := by rw [min_eq_left htH.le, max_eq_left ht.1.le]
  have hBTh : ∀ y' : R2, (T.nbg m H).Th t (y' - T.node m t) =
      Tower.gammaLt T.GamBar (Designed.GamL T) m t y' := by
    intro y'
    change T.GamFlat m (min t H) (T.nodeRel m (max (min t H) (T.pl.tIn m)) + (y' - T.node m t)) = _
    rw [hclt, min_eq_left htH.le]
    unfold Tower.TowerData.GamFlat Tower.TowerData.GamBarS Tower.gammaLt Tower.TowerData.nodeRel
    have e1 : T.xc t + (T.node m t - T.xc t + (y' - T.node m t)) = y' := by abel
    have e2 : T.node m t - T.xc t + (y' - T.node m t) = y' - T.xc t := by abel
    rw [e1, e2]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Designed.GamL, ite_eq_left (htin_le i (by simp at hi; omega))]
  have hBOm : ∀ y' ∈ g.halfPlane, (T.nbg m H).Om t (y' - T.node m t) =
      Tower.omegaLt T.omSt (Designed.omL T) m t y' := by
    intro y' hy'
    have hW := hOmW H t hmemt (y' - T.node m t) (by rw [add_sub_cancel]; exact hy')
    rw [hW]
    unfold Tower.TowerData.Wlt Tower.TowerData.omStS Tower.omegaLt Tower.TowerData.nodeRel
    have e1 : T.xc t + (T.node m t - T.xc t + (y' - T.node m t)) = y' := by abel
    have e2 : T.node m t - T.xc t + (y' - T.node m t) = y' - T.xc t := by abel
    rw [e1, e2]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Designed.omL, ite_eq_left (htin_le i (by simp at hi; omega))]
  have hBU : ∀ y' : R2, (T.nbg m H).U t (y' - T.node m t) +
      (Layer.vLayer K Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) t (y' - T.node m t) + vn =
      Tower.velLt T.vSt (Designed.vL T) (m + 1) t y' := by
    intro y'
    change T.Vlt m (min t H) (T.nodeRel m (max (min t H) (T.pl.tIn m)) + (y' - T.node m t)) -
        derivWithin (T.node m) (Icc (T.pl.tIn m) H) (max (min t H) (T.pl.tIn m)) +
          (Layer.vLayer K Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) t (y' - T.node m t) + vn = _
    rw [hclt, min_eq_left htH.le, hvn_w]
    unfold Tower.TowerData.Vlt Tower.TowerData.vStS Tower.velLt Tower.TowerData.nodeRel
    have e1 : T.xc t + (T.node m t - T.xc t + (y' - T.node m t)) = y' := by abel
    have e2 : T.node m t - T.xc t + (y' - T.node m t) = y' - T.xc t := by abel
    rw [e1, e2, Finset.sum_range_succ, ← hvL y']
    have : ∑ i ∈ Finset.range m, T.pl.uL i t (y' - T.xc t) = ∑ i ∈ Finset.range m,
        Designed.vL T i t y' := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Designed.vL, ite_eq_left (htin_le i (by simp at hi; omega))]
    rw [this]; abel
  have hBxc : (T.nbg m H).xc t = T.node m t := by
    change T.node m (max (min t H) (T.pl.tIn m)) + (t - max (min t H) (T.pl.tIn m)) •
      derivWithin (T.node m) (Icc (T.pl.tIn m) H) (max (min t H) (T.pl.tIn m)) = T.node m t
    rw [hclt]; simp
  have hy' : 0 < g.rad y := by
    have : -g.r₀ < y 1 := hy
    change 0 < g.r₀ + y 1; linarith
  have hxhp : x ∈ Layer.halfPlaneN g ((T.nbg m H).xc t) := by
    change 0 < g.rad ((T.nbg m H).xc t + x)
    rw [hBxc, hx, add_sub_cancel]; exact hy'
  obtain ⟨hsolG, hsolO⟩ := hout.solves t hmemt x hxhp
  have hnhds : Icc (T.pl.tIn m) H ∈ 𝓝 t := Icc_mem_nhds ht.1 htH
  have hsolG' := hsolG.hasDerivAt hnhds
  have hsolO' := hsolO.hasDerivAt hnhds
  have hmem2 : Icc (T.pl.tIn m) H ×ˢ (univ : Set R2) ∈ 𝓝 (t, x) := prod_mem_nhds hnhds univ_mem
  have hGd : DifferentiableAt ℝ (fun z : ℝ × R2 ↦
      (Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) z.1 z.2) (t, x) :=
    (hjG.differentiableOn (by simp)).differentiableAt hmem2
  have hOd : DifferentiableAt ℝ (fun z : ℝ × R2 ↦
      (Layer.omegaLayerR Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) z.1 z.2) (t, x) :=
    (hjO.differentiableOn (by simp)).differentiableAt hmem2
  set LG := fderiv ℝ (fun z : ℝ × R2 ↦
      (Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) z.1 z.2) (t, x)
  set LO := fderiv ℝ (fun z : ℝ × R2 ↦
      (Layer.omegaLayerR Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) z.1 z.2) (t, x)
  have hι1 : HasDerivAt (fun τ : ℝ ↦ (τ, x)) ((1 : ℝ), (0 : R2)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hιn : HasDerivAt (fun τ : ℝ ↦ (τ, y - T.node m τ)) ((1 : ℝ), -vn) t := by
    have := (hasDerivAt_id t).prodMk ((hasDerivAt_const t y).sub hnodeD.hasDerivAt)
    simpa using this
  have hι2 : HasFDerivAt (fun x' : R2 ↦ (t, x'))
      ((0 : R2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ R2)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hGt : HasDerivAt (fun τ ↦ (Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) τ x)
      (LG ((1 : ℝ), (0 : R2))) t := by
    have h := hGd.hasFDerivAt.comp_hasDerivAt t hι1; exact h
  have hOt : HasDerivAt (fun τ ↦ (Layer.omegaLayerR Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) τ x)
      (LO ((1 : ℝ), (0 : R2))) t := by
    have h := hOd.hasFDerivAt.comp_hasDerivAt t hι1; exact h
  have hGt_eq := hsolG'.unique hGt
  have hOt_eq := hsolO'.unique hOt
  have hGx : HasFDerivAt ((Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) t)
      (LG.comp ((0 : R2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ R2))) x :=
    hGd.hasFDerivAt.comp x hι2
  have hOx : HasFDerivAt ((Layer.omegaLayerR Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) t)
      (LO.comp ((0 : R2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ R2))) x :=
    hOd.hasFDerivAt.comp x hι2
  have hpdG : ∀ i, pd i ((Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) t) x =
      LG ((0 : ℝ), e i) := by
    intro i; simp only [pd, hGx.fderiv]; simp
  have hpdO : ∀ i, pd i ((Layer.omegaLayerR Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) t) x =
      LO ((0 : ℝ), e i) := by
    intro i; simp only [pd, hOx.fderiv]; simp
  have hφG : HasDerivAt (fun τ ↦
      (Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) τ (y - T.node m τ))
      (LG ((1 : ℝ), -vn)) t := by
    have h := hGd.hasFDerivAt.comp_hasDerivAt t hιn; exact h
  have hφO : HasDerivAt (fun τ ↦
      (Layer.omegaLayerR Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) τ (y - T.node m τ))
      (LO ((1 : ℝ), -vn)) t := by
    have h := hOd.hasFDerivAt.comp_hasDerivAt t hιn; exact h
  have hvn_dec : vn = vn 0 • e 0 + vn 1 • e 1 := by
    ext i; fin_cases i <;> simp [e]
  have hsplit : ∀ (L : ℝ × R2 →L[ℝ] ℝ), L ((1 : ℝ), -vn) =
      L ((1 : ℝ), (0 : R2)) - (vn 0 * L ((0 : ℝ), e 0) + vn 1 * L ((0 : ℝ), e 1)) := by
    intro L
    have e1 : ((1 : ℝ), -vn) = ((1 : ℝ), (0 : R2)) -
        (vn 0 • ((0 : ℝ), e 0) + vn 1 • ((0 : ℝ), e 1)) := by
      conv_lhs => rw [hvn_dec]
      ext <;> simp
    rw [e1, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hIci : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds htpos
  have hevG : (fun τ ↦ Designed.GamL T m τ y) =ᶠ[𝓝 t] fun τ ↦
      (Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) τ (y - T.node m τ) := by
    filter_upwards [Ioo_mem_nhds ht.1 htH] with τ hτ
    simp only [Designed.GamL, ite_eq_left hτ.1.le, hθ τ ⟨hτ.1.le, hτ.2.le⟩]
    show (Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) τ (y - T.xc τ - T.nodeRel m τ) = _
    unfold Tower.TowerData.nodeRel; congr 1; abel
  have hevO : (fun τ ↦ Designed.omL T m τ y) =ᶠ[𝓝 t] fun τ ↦
      (Layer.omegaLayerR Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) τ (y - T.node m τ) := by
    filter_upwards [Ioo_mem_nhds ht.1 htH] with τ hτ
    simp only [Designed.omL, ite_eq_left hτ.1.le, hω τ ⟨hτ.1.le, hτ.2.le⟩]
    show (Layer.omegaLayerR Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) τ (y - T.xc τ - T.nodeRel m τ) = _
    unfold Tower.TowerData.nodeRel; congr 1; abel
  have hpdtG : pdt (Designed.GamL T m) t y = LG ((1 : ℝ), -vn) := by
    unfold pdt; rw [derivWithin_of_mem_nhds hIci, hevG.deriv_eq, hφG.deriv]
  have hpdtO : pdt (Designed.omL T m) t y = LO ((1 : ℝ), -vn) := by
    unfold pdt; rw [derivWithin_of_mem_nhds hIci, hevO.deriv_eq, hφO.deriv]
  have htrans : ∀ (f : R2 → ℝ), DifferentiableAt ℝ f x →
      ∀ i, pd i (fun y' ↦ f (y' - T.node m t)) y = pd i f x := by
    intro f hf i
    have h := hf.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const (T.node m t))
    have h2 : HasFDerivAt (fun y' ↦ f (y' - T.node m t))
        ((fderiv ℝ f x).comp (ContinuousLinearMap.id ℝ R2)) y := h
    simp only [pd, h2.fderiv]; simp
  have hHno : IsOpen (Layer.halfPlaneN g ((T.nbg m H).xc t)) := by
    have hc : Continuous fun x' : R2 ↦ g.radN ((T.nbg m H).xc t) x' := by
      unfold RingGeom.radN
      change Continuous fun x' : R2 ↦ g.r₀ + ((T.nbg m H).xc t + x') 1
      fun_prop
    exact isOpen_lt continuous_const hc
  have hHn_nhds : Layer.halfPlaneN g ((T.nbg m H).xc t) ∈ 𝓝 x := hHno.mem_nhds hxhp
  have hsliceTh : ContDiffOn ℝ ∞ ((T.nbg m H).Th t) (Layer.halfPlaneN g ((T.nbg m H).xc t)) := by
    exact hH2.wf.smoothTh.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x' hx' ↦ ⟨hmemt, hx'⟩)
  have hThd : DifferentiableAt ℝ ((T.nbg m H).Th t) x :=
    (hsliceTh.differentiableOn (by simp) x hxhp).differentiableAt hHn_nhds
  have hpdGamL : ∀ i, pd i (Designed.GamL T m t) y =
      pd i ((Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) t) x := fun i ↦ by
    rw [hGamL]; exact htrans ((Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) t)
        hGx.differentiableAt i
  have hpdomL : ∀ i, pd i (Designed.omL T m t) y =
      pd i ((Layer.omegaLayerR Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) t) x := fun i ↦ by
    rw [homL]; exact htrans ((Layer.omegaLayerR Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) t)
        hOx.differentiableAt i
  have hgammaLt : Tower.gammaLt T.GamBar (Designed.GamL T) m t = fun y' ↦
      (T.nbg m H).Th t (y' - T.node m t) :=
    funext fun y' ↦ (hBTh y').symm
  have hpdTh : ∀ i, pd i (Tower.gammaLt T.GamBar (Designed.GamL T) m t) y =
      pd i ((T.nbg m H).Th t) x := fun i ↦ by
    rw [hgammaLt]; exact htrans ((T.nbg m H).Th t) hThd i
  have hW : ∀ i, Tower.velLt T.vSt (Designed.vL T) (m + 1) t y i = (T.nbg m H).U t x i +
      (Layer.vLayer K Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) t x i + vn i := by
    intro i; rw [← hBU y, ← hx]; simp
  have hvLx : Designed.vL T m t y = (Layer.vLayer K Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) t x := by
    rw [hvL y, ← hx]
  constructor
  · rw [← hFG]
    unfold Tower.fGamma
    rw [hpdtG, hsplit LG, ← hGt_eq]
    simp only [advect, hpdGamL, hpdTh, hW, hvLx, hpdG]
    simp only [PiLp.add_apply]
    ring
  · rw [← hFO]
    have hBxc_ev : (T.nbg m H).xc =ᶠ[𝓝 t] T.node m := by
      filter_upwards [Ioo_mem_nhds ht.1 htH] with τ hτ
      change T.node m (max (min τ H) (T.pl.tIn m)) + (τ - max (min τ H) (T.pl.tIn m)) •
          derivWithin (T.node m) (Icc (T.pl.tIn m) H) (max (min τ H) (T.pl.tIn m)) = T.node m τ
      rw [min_eq_left hτ.2.le, max_eq_left hτ.1.le]; simp
    have hnv : nodeVel (T.nbg m H).xc t = vn := by
      unfold nodeVel; rw [derivWithin_of_mem_nhds hIci, hBxc_ev.deriv_eq]
    have hradN : g.radN ((T.nbg m H).xc t) x = g.rad y := by
      unfold RingGeom.radN; rw [hBxc, hx, add_sub_cancel]
    have hsliceU : ContDiffOn ℝ ∞ ((T.nbg m H).U t) (Layer.halfPlaneN g ((T.nbg m H).xc t)) := by
      exact hH2.wf.smoothU.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (fun x' hx' ↦ ⟨hmemt, hx'⟩)
    have hOmEq : (T.nbg m H).Om t =ᶠ[𝓝 x] fun x' ↦ curl2 ((T.nbg m H).U t) x' := by
      exact Filter.mem_of_superset hHn_nhds (fun x' hx' ↦ hH2.wf.Om_eq t hmemt x' hx')
    have hUi : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x' ↦ (T.nbg m H).U t x' i)
        (Layer.halfPlaneN g ((T.nbg m H).xc t)) :=
      fun i ↦ (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hsliceU
    have hp : ∀ i j, ContDiffOn ℝ ∞ (fun x' ↦ pd j (fun y ↦ (T.nbg m H).U t y i) x')
        (Layer.halfPlaneN g ((T.nbg m H).xc t)) :=
      fun i j ↦ ((hUi i).fderiv_of_isOpen hHno (by simp)).clm_apply contDiffOn_const
    have hcurl : ContDiffOn ℝ ∞ (fun x' ↦ curl2 ((T.nbg m H).U t) x')
        (Layer.halfPlaneN g ((T.nbg m H).xc t)) :=
      (hp 1 0).sub (hp 0 1)
    have hOmd : DifferentiableAt ℝ ((T.nbg m H).Om t) x :=
      hOmEq.differentiableAt_iff.2
        ((hcurl.differentiableOn (by simp) x hxhp).differentiableAt hHn_nhds)
    have hhpo : IsOpen g.halfPlane := isOpen_lt continuous_const (by fun_prop)
    have homegaLt : Tower.omegaLt T.omSt (Designed.omL T) m t =ᶠ[𝓝 y] fun y' ↦
        (T.nbg m H).Om t (y' - T.node m t) := by
      filter_upwards [hhpo.mem_nhds hy] with y' hy'
      exact (hBOm y' hy').symm
    have hpdOm : ∀ i, pd i (Tower.omegaLt T.omSt (Designed.omL T) m t) y =
        pd i ((T.nbg m H).Om t) x :=
      fun i ↦ by
      have h1 : pd i (Tower.omegaLt T.omSt (Designed.omL T) m t) y =
          pd i (fun y' ↦ (T.nbg m H).Om t (y' - T.node m t)) y := by
        simp only [pd, homegaLt.fderiv_eq]
      rw [h1]; exact htrans ((T.nbg m H).Om t) hOmd i
    have homLy : Designed.omL T m t y =
        (Layer.omegaLayerR Pr (T.pl.P m) Ra (T.pl.N (m - 1)) χ₀) t x := by rw [homL]
    have homegaLty : Tower.omegaLt T.omSt (Designed.omL T) m t y = (T.nbg m H).Om t x := by
      rw [← hBOm y hy]
    have hGtd : DifferentiableAt ℝ ((Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) t) x :=
      hGx.differentiableAt
    have hd1 : DifferentiableAt ℝ (fun x' ↦
        ((T.nbg m H).Th t x' + (Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) t x') ^ 2) x :=
      (hThd.add hGtd).pow 2
    have hd2 : DifferentiableAt ℝ (fun x' ↦ (T.nbg m H).Th t x' ^ 2) x := hThd.pow 2
    have hd3 : DifferentiableAt ℝ (fun x' ↦
        2 * (T.nbg m H).Th t x' * (Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) t x' +
        (Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) t x' ^ 2) x :=
      ((hThd.const_mul 2).mul hGtd).add (hGtd.pow 2)
    have htorque : Layer.torqueFrame g ((T.nbg m H).xc t) (fun x' ↦
        (T.nbg m H).Th t x' + (Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) t x') x -
        Layer.torqueFrame g ((T.nbg m H).xc t) ((T.nbg m H).Th t) x =
        (g.rad y)⁻¹ ^ 3 * pd 0 (fun y' ↦ 2 * Tower.gammaLt T.GamBar (Designed.GamL T) m t y' *
          Designed.GamL T m t y' + Designed.GamL T m t y' ^ 2) y := by
      have e1 : (fun y' ↦ 2 * Tower.gammaLt T.GamBar (Designed.GamL T) m t y' *
          Designed.GamL T m t y' +
          Designed.GamL T m t y' ^ 2) =
          fun y' ↦
            (fun x' ↦ 2 * (T.nbg m H).Th t x' * (Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) t
              x' + (Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) t x' ^ 2)
            (y' - T.node m t) := by
        funext y'; simp only [hgammaLt, hGamL]
      rw [e1, htrans _ hd3 0]
      unfold Layer.torqueFrame
      rw [hradN, ← mul_sub]
      congr 1
      simp only [pd]
      rw [← sub_apply, ← fderiv_sub hd1 hd2]
      have e2 :
          ((fun x' ↦
            ((T.nbg m H).Th t x' + (Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) t x') ^
            2) - fun x' ↦ (T.nbg m H).Th t x' ^ 2) =
          fun x' ↦ 2 * (T.nbg m H).Th t x' *
            (Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) t x' +
            (Layer.gamLayer Pr (T.pl.P m) Ra (T.pl.N (m - 1))) t x' ^ 2 := by
        funext x'; simp only [Pi.sub_apply]; ring
      rw [e2]
    unfold Tower.fOmega
    rw [hpdtO, hsplit LO, ← hOt_eq, htorque]
    simp only [advect, hpdomL, hpdOm, hW, hvLx, hpdO, Layer.stretchFrame, hnv,
        hradN, homLy, homegaLty]
    simp only [PiLp.add_apply]
    have hr : g.rad y ≠ 0 := ne_of_gt hy'
    field_simp
    ring

/-- The vorticity `-(1/r) L Ψ` of a stream function supported in a disc inside the half-plane is
integrable with integral zero. -/
private theorem om_moment_zero_base_aux (g : RingGeom) (Ψ : R2 → ℝ) (ρ : ℝ) (hρ : ρ < g.r₀)
    (hΨ : ContDiff ℝ ∞ Ψ) (hsupp : tsupport Ψ ⊆ Metric.closedBall (0 : R2) ρ) :
    Integrable (fun y ↦ -(g.rad y)⁻¹ * opL g Ψ y) ∧ ∫ y, -(g.rad y)⁻¹ * opL g Ψ y = 0 := by
  set U : Set R2 := {y | 0 < g.rad y}
  have hradc : Continuous g.rad := by
    change Continuous fun y : R2 ↦ g.r₀ + y 1
    fun_prop
  have hUo : IsOpen U := isOpen_lt continuous_const hradc
  have hsub : Metric.closedBall (0 : R2) ρ ⊆ U := by
    intro y hy
    have h1 : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    change 0 < g.r₀ + y 1
    have := (abs_le.mp (h1.trans hy)).1; linarith
  have hΨU : tsupport Ψ ⊆ U := hsupp.trans hsub
  have hΨc : HasCompactSupport Ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) ρ)
      (subset_tsupport _ |>.trans hsupp)
  have hpd : ∀ i, ContDiff ℝ ∞ (pd i Ψ) := fun i ↦
    (hΨ.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
  have hpdc : ∀ i, HasCompactSupport (pd i Ψ) := fun i ↦ HasCompactSupport.partialDeriv hΨc i
  have hrad : ContDiff ℝ ∞ g.rad := by
    change ContDiff ℝ ∞ fun y : R2 ↦ g.r₀ + y 1
    fun_prop
  have hinvU : ContDiffOn ℝ ∞ (fun y ↦ (g.rad y)⁻¹) U := hrad.contDiffOn.inv fun y hy ↦ ne_of_gt hy
  set G : Fin 2 → R2 → ℝ := fun i y ↦ (g.rad y)⁻¹ * pd i Ψ y
  have hGs : ∀ i, tsupport (G i) ⊆ tsupport Ψ := fun i ↦
    (tsupport_mul_subset_right (f := fun y ↦ (g.rad y)⁻¹) (g := pd i Ψ)).trans
      (PDE.tsupport_partialDeriv_subset (f := Ψ) i)
  have hGd : ∀ i, ContDiff ℝ ∞ (G i) := fun i ↦
    Layer.contDiff_of_contDiffOn_tsupport_ring hUo (hinvU.mul (hpd i).contDiffOn)
      ((hGs i).trans hΨU)
  have hGc : ∀ i, HasCompactSupport (G i) := fun i ↦ (hpdc i).mul_left
  have hpt : ∀ y, -(g.rad y)⁻¹ * opL g Ψ y = -(pd 0 (G 0) y + pd 1 (G 1) y) := by
    intro y
    by_cases hy : y ∈ tsupport Ψ
    · have hne : g.rad y ≠ 0 := ne_of_gt (hΨU hy)
      have hradD : HasFDerivAt g.rad (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) y := by
        have h :=
          ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt (x := y)).const_add g.r₀
        exact h
      have hinvD : HasFDerivAt (fun y ↦ (g.rad y)⁻¹)
          ((-(g.rad y ^ 2)⁻¹) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) y :=
        (hasDerivAt_inv hne).comp_hasFDerivAt y hradD
      have hGD : ∀ i, HasFDerivAt (G i)
          ((g.rad y)⁻¹ • fderiv ℝ (pd i Ψ) y + (pd i Ψ y) • ((-(g.rad y ^ 2)⁻¹) •
            (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ))) y := fun i ↦
        hinvD.mul ((hpd i).differentiable (by simp) y).hasFDerivAt
      have hG0 : pd 0 (G 0) y = (g.rad y)⁻¹ * pd 0 (pd 0 Ψ) y := by
        change fderiv ℝ (G 0) y (e 0) = _
        rw [(hGD 0).fderiv]
        simp [pd, e]
      have hG1 : pd 1 (G 1) y = (g.rad y)⁻¹ * pd 1 (pd 1 Ψ) y + pd 1 Ψ y * (-(g.rad y ^ 2)⁻¹) := by
        change fderiv ℝ (G 1) y (e 1) = _
        rw [(hGD 1).fderiv]
        simp [pd, e]
      rw [hG0, hG1]
      simp only [opL, Ring3D.Lop]
      have : (g.rad y ^ 2)⁻¹ = (g.rad y)⁻¹ * (g.rad y)⁻¹ := by rw [sq, mul_inv]
      rw [this]
      change -(Ring3D.rr g.r₀ y)⁻¹ *
          (pd 1 (pd 1 Ψ) y - (Ring3D.rr g.r₀ y)⁻¹ * pd 1 Ψ y + pd 0 (pd 0 Ψ) y) = _
      ring
    · have h0 : ∀ (f : R2 → ℝ) (j : Fin 2), tsupport f ⊆ tsupport Ψ → pd j f y = 0 := fun f j hf ↦
        PDE.partialDeriv_eq_zero_of_notMem_tsupport j (fun h ↦ hy (hf h))
      rw [h0 (G 0) 0 (hGs 0), h0 (G 1) 1 (hGs 1)]
      simp only [opL, Ring3D.Lop]
      rw [h0 (pd 1 Ψ) 1 (PDE.tsupport_partialDeriv_subset (f := Ψ) 1), h0 Ψ 1 subset_rfl,
        h0 (pd 0 Ψ) 0 (PDE.tsupport_partialDeriv_subset (f := Ψ) 0)]
      simp
  have hfun : (fun y ↦ -(g.rad y)⁻¹ * opL g Ψ y) = fun y ↦
      -(pd 0 (G 0) y + pd 1 (G 1) y) := funext hpt
  have hpG : ∀ i j, Continuous (pd j (G i)) ∧ HasCompactSupport (pd j (G i)) := fun i j ↦
    ⟨(((hGd i).fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const).continuous,
      (HasCompactSupport.partialDeriv (hGc i) j)⟩
  have hint : ∀ i j, Integrable (pd j (G i)) :=
    fun i j ↦ (hpG i j).1.integrable_of_hasCompactSupport (hpG i j).2
  rw [hfun]
  refine ⟨((hint 0 0).add (hint 1 1)).neg, ?_⟩
  have h0 : ∫ y, pd 0 (G 0) y = 0 :=
    PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport 0
        ((hGd 0).of_le (by norm_cast)) (hGc 0)
  have h1 : ∫ y, pd 1 (G 1) y = 0 :=
    PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport 1
        ((hGd 1).of_le (by norm_cast)) (hGc 1)
  rw [integral_neg, integral_add (hint 0 0) (hint 1 1), h0, h1]
  simp

/-- For each layer and time there is a later time where the stage sizes hold. -/
private theorem om_moment_zero_sizes_aux (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m)
    (t : ℝ) (ht : t ∈ Ico 0 T.pl.Tstar) :
    ∃ s, t ≤ s ∧ T.StageSizesAtRing K hK χ₀ hχ Cr m s := by
  obtain ⟨n, hnI, hnlt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT t ht
  by_cases hmn : m ≤ n
  · obtain ⟨-, -, -, -, hsz⟩ := hT.older n (by omega) t hnI m hm hmn
    exact ⟨t, le_rfl, hsz⟩
  · have hmono : T.pl.t (n + 1) ≤ T.pl.t m :=
      (hT.state m hm).1.t_mono.monotoneOn (by simp; omega) (by simp) (by omega)
    exact ⟨T.pl.t m, by linarith, hT.child m hm⟩

/-- A smooth path starting at 0 stays within the integral of its speed. -/
theorem om_moment_zero_ftc_aux (xc : ℝ → R2) (tk τ : ℝ) (h0 : 0 ≤ τ) (hτ : τ < tk)
    (hs : ContDiffOn ℝ ∞ xc (Icc 0 tk)) (hz : xc 0 = 0) :
    ‖xc τ‖ ≤ ∫ u in (0 : ℝ)..τ, ‖derivWithin xc (Ici 0) u‖ := by
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) tk) := uniqueDiffOn_Icc (by linarith)
  have hcont : ContinuousOn xc (Icc 0 τ) := hs.continuousOn.mono (Icc_subset_Icc_right hτ.le)
  have hd1 : ContinuousOn (derivWithin xc (Icc 0 tk)) (Icc 0 tk) :=
    hs.continuousOn_derivWithin hU (by simp)
  have heq : ∀ x ∈ Icc (0 : ℝ) τ, derivWithin xc (Ici 0) x = derivWithin xc (Icc 0 tk) x := by
    intro x hx
    apply derivWithin_congr_set
    have hn : Iio tk ∈ 𝓝 x := Iio_mem_nhds (lt_of_le_of_lt hx.2 hτ)
    filter_upwards [hn] with y hy
    simp only [eq_iff_iff, mem_Iio] at hy ⊢
    exact ⟨fun h ↦ ⟨h, le_of_lt hy⟩, fun h ↦ h.1⟩
  have hcont' : ContinuousOn (derivWithin xc (Ici 0)) (Icc 0 τ) :=
    (hd1.mono (Icc_subset_Icc_right hτ.le)).congr (fun x hx ↦ heq x hx)
  have hint : IntervalIntegrable (derivWithin xc (Ici 0)) volume 0 τ :=
    hcont'.intervalIntegrable_of_Icc h0
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) τ, HasDerivWithinAt xc (derivWithin xc (Ici 0) x) (Ioi x) x := by
    intro x hx
    have hxI : Icc 0 tk ∈ 𝓝 x := Icc_mem_nhds hx.1 (lt_trans hx.2 hτ)
    have hdiff : DifferentiableAt ℝ xc x := (hs.differentiableOn (by simp)).differentiableAt hxI
    have h1 : derivWithin xc (Ici 0) x = deriv xc x :=
      hdiff.derivWithin (uniqueDiffOn_Ici 0 x (le_of_lt hx.1))
    rw [h1]; exact hdiff.hasDerivAt.hasDerivWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h0 hcont hderiv hint
  rw [hz, sub_zero] at hftc
  rw [← hftc]
  exact intervalIntegral.norm_integral_le_integral_norm h0

/-- The centre starts at 0, stays within `10^-7 r₀` of the middle of the core, remains an allowed
node, and its distance to the axis is between 0 and `r₀ (1 + 10^-7)`. -/
theorem node_near_ring (NStar Cr Cg : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    T.xc 0 = 0 ∧ ∀ τ ∈ Ico 0 T.pl.Tstar, ‖T.xc τ‖ ≤ 1e-7 * g.r₀ ∧ g.NodeOK (T.xc τ) ∧
      g.rc T.xc τ ≤ g.r₀ * (1 + 1e-7) ∧ 0 < g.rc T.xc τ := by
  have hR : T.StateRed Cg 1 := (hT.state 1 le_rfl).1
  refine ⟨hR.xc_zero, fun τ hτ ↦ ?_⟩
  obtain ⟨n, hnI, hnlt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT τ hτ
  have hRn : T.StateRed Cg (n + 1) := (hT.state (n + 1) (by omega)).1
  have hsm : ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (n + 1))) := hRn.xc_smooth
  have hxc_le : ‖T.xc τ‖ ≤ T.dTot 0 τ := by
    have h := om_moment_zero_ftc_aux T.xc (T.pl.t (n + 1)) τ hτ.1 hnlt hsm hR.xc_zero
    unfold EulerBlowup.Ring.Tower.TowerData.dTot EulerBlowup.Ring.Tower.TowerData.xcDot nodeVel
    exact h
  have hd := hT.dtot n τ hnI
  obtain ⟨hβpos, hβle, -⟩ := hR.beta_dyadic 1 1 le_rfl le_rfl le_rfl
  have hN1 : T.pl.N 1 = (T.pl.P 1).N := by simp [Tower.TowerData.N]
  have hNpos : 0 < T.pl.N 1 := by rw [hN1]; exact Real.exp_pos _
  have hNR := (hNring _ hβpos hβle).trans (hT.thresholds 1 le_rfl)
  obtain ⟨-, hAbs⟩ := Tower.nstarRing_spec thr4 Cg Kc (T.pl.P 1).β (T.pl.N 1) hβpos hβle
      (hCg _ hβpos) hNR
  have h9 := hAbs.abs9_dtot
  have h14 := hAbs.abs14
  have h0R := hAbs.abs0R
  have hP : T.gaugeL Cg 1 = Tower.gaugeP (Cg (T.pl.P 1).β) (T.pl.N 1) := by rfl
  have hbL : T.betaL 1 = (T.pl.P 1).β := rfl
  rw [hP, hbL] at hd
  have hlog1β : 0 ≤ Real.log (1 / (T.pl.P 1).β) :=
    Real.log_nonneg (by rw [le_div_iff₀ hβpos]; linarith)
  have hlogN : (6400 : ℝ) ≤ Real.log (T.pl.N 1) := by nlinarith
  have hN1e10 : (1e10 : ℝ) ≤ T.pl.N 1 := by
    by_contra hneg
    push Not at hneg
    have h1 : Real.log (T.pl.N 1) < Real.log 1e10 := Real.log_lt_log hNpos hneg
    have h2 : Real.log (1e10 : ℝ) ≤ 90 := by cega
    linarith
  have hN1' : (1 : ℝ) ≤ T.pl.N 1 := by linarith
  have hPnn : 0 ≤ Tower.gaugeP (Cg (T.pl.P 1).β) (T.pl.N 1) := by
    unfold Tower.gaugeP; exact Real.rpow_nonneg (Real.log_nonneg hN1') _
  have hd' : 0 ≤ T.dTot 0 τ ∧
      T.dTot 0 τ ≤ T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * Tower.gaugeP (Cg (T.pl.P 1).β) (T.pl.N 1) :=
    ⟨(norm_nonneg _).trans hxc_le, hd⟩
  have hbook := Tower.dTot_booked (T.dTot 0 τ) g.r₀ 1e5 (T.pl.N 1) (T.pl.P 1).β
    (Tower.gaugeP (Cg (T.pl.P 1).β) (T.pl.N 1)) g.r₀_pos le_rfl (by norm_num; linarith)
    (by rw [← hKc.1]; exact h9) hd'
  have hdr : T.dTot 0 τ ≤ 1e-7 * g.r₀ := by
    have := hbook.1.trans hbook.2
    rwa [div_le_iff₀ g.r₀_pos] at this
  have hxc : ‖T.xc τ‖ ≤ 1e-7 * g.r₀ := hxc_le.trans hdr
  have hNodeOK : g.NodeOK (T.xc τ) := by
    unfold RingGeom.NodeOK
    have h1 : T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * Tower.gaugeP (Cg (T.pl.P 1).β) (T.pl.N 1) ≤
        Tower.gammaStarGauge (Cg (T.pl.P 1).β) (T.pl.N 1) * T.pl.N 1 ^ (-(2 * (T.pl.P 1).β)) := by
      unfold Tower.gammaStarGauge
      have hexp : T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) ≤ T.pl.N 1 ^ (-(2 * (T.pl.P 1).β)) :=
        Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
      nlinarith
    have h2 : Tower.ell0Ring Kc.R₀ (Tower.gaugeP (Cg (T.pl.P 1).β) (T.pl.N 1)) ≤ Kc.R₀ / 2 :=
      min_le_left _ _
    rw [← hKc.2]
    linarith [hd'.2]
  have hcoord : |T.xc τ 1| ≤ ‖T.xc τ‖ := by
    have := PiLp.norm_apply_le (T.xc τ) 1; simpa using this
  have hrc : g.rc T.xc τ = g.r₀ + T.xc τ 1 := by rfl
  refine ⟨hxc, hNodeOK, ?_, ?_⟩
  · rw [hrc]; have := (abs_le.mp hcoord).2; linarith
  · rw [hrc]; have := (abs_le.mp hcoord).1; have := g.r₀_pos; nlinarith

/-- The centre stays within `10^-7 r₀` of the middle of the core. -/
theorem om_moment_zero_xc_aux (NStar Cr Cg : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    ∀ τ ∈ Ico 0 T.pl.Tstar, ‖T.xc τ‖ ≤ 1e-7 * g.r₀ :=
  fun τ hτ ↦ ((node_near_ring NStar Cr Cg thr4 Kc hKc hNring hCg T hT).2 τ hτ).1

/-- Every layer vorticity, the steering vorticity and the designed vorticity have integral zero at
every time before the blowup time. -/
theorem om_moment_zero (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    ∀ t ∈ Ico 0 T.pl.Tstar,
      (∀ m, ∫ y, Designed.omL T m t y = 0) ∧ (∫ y, T.omSt t y) = 0 ∧
      (∫ y, Designed.om T t y) = 0 := by
  intro t ht
  have ht0 : T.pl.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero
  have hχc : HasCompactSupport χ₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) (g.R₀ / 2))
      ((subset_tsupport _).trans (hχ.supp.trans Metric.ball_subset_closedBall))
  have hpos : ∀ m, 1 ≤ m → T.pl.tIn m ≤ t →
      Integrable (Designed.omL T m t) ∧ ∫ y, Designed.omL T m t y = 0 := by
    intro m hm htin
    obtain ⟨s, hts, hsz⟩ := om_moment_zero_sizes_aux NStar Cr Cg K hK χ₀ hχ η T hT m hm t ht
    obtain ⟨R, _, tv, hout, -, -, -, hω, -, hsm⟩ := hsz
    have hmem : t ∈ Icc (T.pl.tIn m) s := ⟨htin, hts⟩
    set w : R2 → ℝ := Layer.omegaLayerR Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t with hwdef
    have hfun : Designed.omL T m t = fun y ↦ w (y - (T.xc t + T.nodeRel m t)) := by
      funext y
      simp only [Designed.omL, ite_eq_left htin, hω t hmem, hwdef, sub_add_eq_sub_sub]
    have hωc : Continuous w := (hsm t hmem).2.1.continuous
    have hωK : HasCompactSupport w :=
      HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall (0 : R2) _).union hχc.isCompact)
        ((subset_tsupport _).trans (hout.supp_om t hmem))
    have hωi : Integrable w := hωc.integrable_of_hasCompactSupport hωK
    rw [hfun]
    exact ⟨hωi.comp_sub_right _, by rw [integral_sub_right_eq_self w, hout.meanZero t hmem]⟩
  have hbase : Integrable (Designed.omL T 0 t) ∧ ∫ y, Designed.omL T 0 t y = 0 := by
    have htin0 : T.pl.tIn 0 ≤ t := by
      change T.pl.t (0 - 1) ≤ t; simp [ht0, ht.1]
    obtain ⟨-, -, hω0⟩ := hT.base.layer0 t ht.1
    set Ψ0 : R2 → ℝ := fun y ↦ T.pl.Om0 t / T.pl.base.N0 ^ 2 * g.r₀ *
      Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 t) (y - T.xc t) + T.basePhaseOff t)) *
        Pr.f (b.ell0⁻¹ • y)
    have hfun : Designed.omL T 0 t = fun y ↦ -(g.rad y)⁻¹ * opL g Ψ0 y := by cas
    have hΨs : ContDiff ℝ ∞ Ψ0 := by
      have hf : ContDiff ℝ ∞ Pr.f := Pr.hf.smooth.smooth
      have h1 : ContDiff ℝ ∞ (fun y : R2 ↦ Pr.f (b.ell0⁻¹ • y)) :=
        hf.comp (contDiff_id.const_smul b.ell0⁻¹)
      have h2 : ContDiff ℝ ∞ (fun y : R2 ↦
          inner ℝ (T.pl.xiN 0 t) (y - T.xc t) + T.basePhaseOff t) :=
        (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).add contDiff_const
      have h3 : ContDiff ℝ ∞ (fun y : R2 ↦
          Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 t) (y - T.xc t) + T.basePhaseOff t))) :=
        Real.contDiff_cos.comp (contDiff_const.mul h2)
      exact (contDiff_const.mul h3).mul h1
    have hΨsupp : tsupport Ψ0 ⊆ Metric.closedBall (0 : R2) b.ell0 := by
      refine (tsupport_mul_subset_right (f := fun y ↦ T.pl.Om0 t / T.pl.base.N0 ^ 2 * g.r₀ *
        Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 t) (y - T.xc t) + T.basePhaseOff t)))
        (g := fun y ↦ Pr.f (b.ell0⁻¹ • y))).trans ?_
      refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
      have hy' : b.ell0⁻¹ • y ∈ tsupport Pr.f :=
        subset_tsupport _ (by simpa [Function.mem_support] using hy)
      have hb := Pr.hf.smooth.support_subset hy'
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 b.ell0_pos)] at hb
      rw [Metric.mem_closedBall, dist_zero_right]
      have := b.ell0_pos
      rw [inv_mul_lt_iff₀ this] at hb
      linarith
    have hρ : b.ell0 < g.r₀ := by linarith [b.ell0_le, g.R₀_le, g.r₀_pos, g.R₀_pos]
    rw [hfun]
    exact om_moment_zero_base_aux g Ψ0 b.ell0 hρ hΨs hΨsupp
  have hlayer : ∀ m, Integrable (Designed.omL T m t) ∧ ∫ y, Designed.omL T m t y = 0 := by
    intro m
    by_cases htin : T.pl.tIn m ≤ t
    · rcases Nat.eq_zero_or_pos m with h0 | hm
      · subst h0; exact hbase
      · exact hpos m hm htin
    · have : Designed.omL T m t = fun _ ↦ 0 := by funext y; simp [Designed.omL, htin]
      rw [this]; simp
  obtain ⟨n, _, hnlt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT t ht
  have hst : T.omSt t = vorPhi (ReducedSystem.vSt g η T.xc T.pl.ψ t) ∧
      ReducedSystem.SteerCutoff η := by
    obtain ⟨h12, hrun⟩ := hT.run (n + 1) (by omega)
    have hs : T.SteerAlongRun η (T.pl.t (n + 1 + 1)) := hrun.steering
    obtain ⟨hη, hs2⟩ := hs
    have hmono : T.pl.t (n + 1) ≤ T.pl.t (n + 1 + 1) :=
      (hT.state (n + 2) (by omega)).1.t_mono.monotoneOn (by simp) (by simp) (by omega)
    obtain ⟨-, hom, -⟩ := hs2 t ⟨ht.1, hnlt.le.trans hmono⟩
    exact ⟨hom, hη⟩
  have hxc : ‖T.xc t‖ ≤ g.r₀ / 2 := by
    have h := om_moment_zero_xc_aux NStar Cr Cg thr4 Kc hKc hNring hCg T hT t ht
    linarith [g.r₀_pos]
  obtain ⟨⟨hvC, hv0, -, -⟩, -⟩ := ReducedSystem.vSt_localized_divFree g η hst.2 T.xc T.pl.ψ t hxc
  set v := ReducedSystem.vSt g η T.xc T.pl.ψ t
  have hvi : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y ↦ v y i) := fun i ↦
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp hvC
  have hvic : ∀ i : Fin 2, HasCompactSupport (fun y ↦ v y i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (T.xc t) g.R₀) (fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra h
      exact hy (by simp [hv0 y (not_le.mp h).le]))
  have hpvi : ∀ i j, Integrable (pd j (fun y ↦ v y i)) := fun i j ↦
    ((((hvi i).fderiv_right (m := ∞) (by norm_cast)).clm_apply
      contDiff_const).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.partialDeriv (hvic i) j)
  have hstfun : T.omSt t = fun y ↦ pd 0 (fun z ↦ v z 1) y - pd 1 (fun z ↦ v z 0) y := by
    rw [hst.1]; funext y; rfl
  have hsti : Integrable (T.omSt t) := by rw [hstfun]; exact (hpvi 1 0).sub (hpvi 0 1)
  have hst0 : ∫ y, T.omSt t y = 0 := by
    have h0 : ∫ y, pd 0 (fun z ↦ v z 1) y = 0 :=
      PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport 0
          ((hvi 1).of_le (by norm_cast)) (hvic 1)
    have h1 : ∫ y, pd 1 (fun z ↦ v z 0) y = 0 :=
      PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport 1
          ((hvi 0).of_le (by norm_cast)) (hvic 0)
    rw [hstfun, integral_sub (hpvi 1 0) (hpvi 0 1), h0, h1, sub_zero]
  have hcut : ∀ m, n + 2 ≤ m → Designed.omL T m t = fun _ ↦ 0 := by
    intro m hm
    have hmono : T.pl.t (n + 1) ≤ T.pl.t (m - 1) :=
      (hT.state (m - 1) (by omega)).1.t_mono.monotoneOn (by simp; omega) (by simp) (by omega)
    have : ¬ T.pl.tIn m ≤ t := by
      change ¬ T.pl.t (m - 1) ≤ t; push Not; exact lt_of_lt_of_le hnlt hmono
    funext y; simp [Designed.omL, this]
  have homfun : Designed.om T t = fun y ↦ T.omSt t y + ∑ m ∈ Finset.range (n + 2),
      Designed.omL T m t y := by
    funext y
    simp only [Designed.om]
    congr 1
    refine tsum_eq_sum (fun m hm ↦ ?_)
    have hm' : n + 2 ≤ m := by simpa [Finset.mem_range, not_lt] using hm
    rw [hcut m hm']
  refine ⟨fun m ↦ (hlayer m).2, hst0, ?_⟩
  rw [homfun, integral_add hsti (integrable_finsetSum _ fun m _ ↦ (hlayer m).1), hst0,
    integral_finsetSum _ (fun m _ ↦ (hlayer m).1)]
  simp [fun m ↦ (hlayer m).2]

/-- If the designed vorticity has integral zero and the designed velocity is the velocity law of it,
the vorticity force has integral zero at every time. -/
theorem Fom_moment_zero (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.om T z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.Gam T z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.vel T z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ g.halfPlane))
    (hsupp : ∀ t ∈ Ico 0 T.pl.Tstar, tsupport (Designed.om T t) ⊆
      Metric.closedBall 0 (g.R₀ + 1e-7 * g.r₀) ∧
      tsupport (Designed.Gam T t - T.GamBar) ⊆ Metric.closedBall 0 (g.R₀ + 1e-7 * g.r₀))
    (hmom : ∀ t ∈ Ico 0 T.pl.Tstar, ∫ y, Designed.om T t y = 0)
    (hvel : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y ∈ g.halfPlane, Designed.vel T t y = K (Designed.om T t) y) :
    ∀ t ∈ Ico 0 T.pl.Tstar, ∫ y, Designed.Fom T t y = 0 := by
  intro t ht
  set Kset : Set R2 := Metric.closedBall (0 : R2) (g.R₀ + 1e-7 * g.r₀) with hKset
  have hKc : IsCompact Kset := isCompact_closedBall _ _
  have hKsub : Kset ⊆ g.halfPlane := by
    intro y hy
    rw [hKset, Metric.mem_closedBall, dist_zero_right] at hy
    have h1 : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
    change -g.r₀ < y 1
    have := (abs_le.mp (h1.trans hy)).1
    nlinarith [g.R₀_le, g.r₀_pos, g.R₀_pos]
  have hslice : ∀ (F : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) →
      ∀ s ∈ Ico 0 T.pl.Tstar, ContDiff ℝ ∞ (F s) := by
    intro F hF s hs
    exact hF.comp_contDiff (contDiff_const.prodMk contDiff_id) fun y ↦ ⟨hs, mem_univ _⟩
  have hadm : ∀ s ∈ Ico 0 T.pl.Tstar, Ring3D.AdmSrc g.r₀ (Designed.om T s) := fun s hs ↦
    ⟨hslice _ hsm.1 s hs,
      HasCompactSupport.of_support_subset_isCompact hKc ((subset_tsupport _).trans (hsupp s hs).1),
      (hsupp s hs).1.trans hKsub⟩
  have hstream : ∀ s : ℝ, ∃ Ψ : R2 → ℝ, s ∈ Ico 0 T.pl.Tstar →
      ContDiffOn ℝ ∞ Ψ g.halfPlane ∧ ∀ x ∈ g.halfPlane, K (Designed.om T s) x =
        Ring3D.streamVel g.r₀ Ψ x := by
    intro s
    by_cases hs : s ∈ Ico 0 T.pl.Tstar
    · obtain ⟨Ψ, h1, h2, -⟩ := hK.stream (Designed.om T s) (hadm s hs)
      exact ⟨Ψ, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hs⟩
  choose Ψ hΨ using hstream
  have hGB : tsupport T.GamBar ⊆ Kset := by
    rw [hT.base.GamBar_eq]
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [hKset, Metric.mem_closedBall, dist_zero_right]
    by_contra h
    apply hx
    change b.Gbar0 * b.η ‖x‖ = 0
    rw [b.η_zero ‖x‖ (by nlinarith [g.r₀_pos]), mul_zero]
  have hΓ : ∀ s ∈ Ico 0 T.pl.Tstar, ContDiff ℝ 1 (Designed.Gam T s) ∧
      HasCompactSupport (Designed.Gam T s) ∧
      tsupport (Designed.Gam T s) ⊆ g.halfPlane := by
    intro s hs
    have hts : tsupport (Designed.Gam T s) ⊆ Kset := by
      have e : Designed.Gam T s = (Designed.Gam T s - T.GamBar) + T.GamBar :=
        (sub_add_cancel _ _).symm
      rw [e]
      exact (tsupport_add _ _).trans (union_subset (hsupp s hs).2 hGB)
    exact ⟨(hslice _ hsm.2.1 s hs).of_le (by norm_cast),
      HasCompactSupport.of_support_subset_isCompact hKc ((subset_tsupport _).trans hts),
        hts.trans hKsub⟩
  have hres := Layer.moment_zero g T.pl.Tstar (Designed.Gam T) (Designed.om T) Ψ Kset hKc hKsub
    (hsm.1.of_le (by norm_cast)) (fun s hs ↦ (hsupp s hs).1) (fun s hs ↦
      ((hΨ s hs).1).of_le (by norm_cast))
    hΓ hmom t ht
  have heq : Designed.Fom T t = Layer.omResidual g (Designed.Gam T) (Designed.om T) Ψ t := by
    funext x
    by_cases hx : x ∈ g.halfPlane
    · have hv : Designed.vel T t x = vOfPsi g (Ψ t) x := by cas
      simp only [Designed.Fom, Layer.omResidual, advect, hv]
    · have hx' : x ∉ tsupport (Designed.om T t) := fun h ↦ hx (hKsub ((hsupp t ht).1 h))
      have h0 : Designed.om T t x = 0 := image_eq_zero_of_notMem_tsupport hx'
      have hz : Designed.om T t =ᶠ[𝓝 x] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hx'
      have hp : ∀ i, pd i (Designed.om T t) x = 0 := fun i ↦ by simp [pd, hz.fderiv_eq]
      simp only [Designed.Fom, Layer.omResidual, advect, h0, hp, mul_zero, add_zero, sub_zero]
  rw [heq]
  exact hres

/-- For large `N` the ring size constants satisfy `C (log N)^C ≤ N^(1/8)` for all orders up to
`m0`. -/
theorem nthrSizeRing_eventually (g : RingGeom) (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ K) (Pr : Profiles)
    (Cg : ℝ → ℝ) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (β : ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ k ≤ Tower.m0β β,
      Tower.CszRingOf g K hK Pr β (Cg β) χ₀ hχ k * Real.log N ^ Tower.CszRingOf g K hK
        Pr β (Cg β) χ₀ hχ
        k ≤ N ^ (1 / 8 : ℝ) := by
  classical
  have h := fun k : ℕ ↦ Layer.polylog_absorb (Tower.CszRingOf g K hK Pr β (Cg β) χ₀ hχ k)
    (Tower.CszRingOf g K hK Pr β (Cg β) χ₀ hχ k) (1 / 8 : ℝ) (by norm_num)
  choose N0 hN0 using h
  refine ⟨∑ k ∈ Finset.range (Tower.m0β β + 1), |N0 k|, fun N hN k hk ↦ hN0 k N ?_⟩
  exact le_trans ((le_abs_self _).trans (Finset.single_le_sum (fun i _ ↦ abs_nonneg (N0 i))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))) hN

/-- A frequency threshold beyond which `nthrSizeRing_eventually` holds. -/
def NthrSizeRing (g : RingGeom) (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K)
    (Pr : Profiles)
    (Cg : ℝ → ℝ) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (β : ℝ) : ℝ :=
  Classical.choose (nthrSizeRing_eventually g K hK Pr Cg χ₀ hχ β)

/-- The size bound beyond `NthrSizeRing`. -/
private theorem nthrSizeRing_spec (g : RingGeom) (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ K) (Pr : Profiles)
    (Cg : ℝ → ℝ) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (β : ℝ) :
    ∀ N : ℝ, NthrSizeRing g K hK Pr Cg χ₀ hχ β ≤ N → ∀ k ≤ Tower.m0β β,
      Tower.CszRingOf g K hK Pr β (Cg β) χ₀ hχ k * Real.log N ^ Tower.CszRingOf g K hK
        Pr β (Cg β) χ₀ hχ
        k ≤ N ^ (1 / 8 : ℝ) :=
  Classical.choose_spec (nthrSizeRing_eventually g K hK Pr Cg χ₀ hχ β)

/-- For large `N` the ring shear constant satisfies `C (log N)^C P² ≤ 10^-5 N^β`. -/
theorem nthrShRing_eventually (g : RingGeom) (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K)
    (Pr : Profiles)
    (Cg : ℝ → ℝ) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (β : ℝ) (hβ : 0 < β) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      Tower.CshRingOf g K hK Pr β (Cg β) χ₀ hχ * Real.log N ^ Tower.CshRingOf g K hK Pr
        β (Cg β) χ₀ hχ *
        Tower.gaugeP (Cg β) N ^ 2 ≤ 1e-5 * N ^ β := by
  have E :=
    Tower.absExplicit_eventually_evt_aux (Tower.CshRingOf g K hK Pr β (Cg β) χ₀ hχ + 2 * Cg β) β
    (1e5 * |Tower.CshRingOf g K hK Pr β (Cg β) χ₀ hχ| + 1) hβ (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (E.and (Filter.eventually_ge_atTop (3 : ℝ)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨h1, hN3⟩ := hN₀ N hN
  set Csh := Tower.CshRingOf g K hK Pr β (Cg β) χ₀ hχ
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hX : Real.log N ^ Csh * Tower.gaugeP (Cg β) N ^ 2 = Real.log N ^ (Csh + 2 * Cg β) := by
    unfold Tower.gaugeP
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog.le, ← Real.rpow_add hlog]
    congr 1; push_cast; ring
  have hX0 : 0 ≤ Real.log N ^ (Csh + 2 * Cg β) := Real.rpow_nonneg hlog.le _
  calc Csh * Real.log N ^ Csh * Tower.gaugeP (Cg β) N ^ 2 =
        Csh * Real.log N ^ (Csh + 2 * Cg β) := by
        grind
    _ ≤ |Csh| * Real.log N ^ (Csh + 2 * Cg β) := mul_le_mul_of_nonneg_right (le_abs_self _) hX0
    _ ≤ 1e-5 * N ^ β := by nlinarith [h1, hX0, abs_nonneg Csh, mul_nonneg (abs_nonneg Csh) hX0]

/-- A frequency threshold beyond which `nthrShRing_eventually` holds. -/
def NthrShRing (g : RingGeom) (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K)
    (Pr : Profiles)
    (Cg : ℝ → ℝ) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (β : ℝ) : ℝ :=
  if hβ : 0 < β then Classical.choose (nthrShRing_eventually g K hK Pr Cg χ₀ hχ β hβ) else 0

/-- The shear bound beyond `NthrShRing`. -/
theorem nthrShRing_spec (g : RingGeom) (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K)
    (Pr : Profiles)
    (Cg : ℝ → ℝ) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (β : ℝ) (hβ : 0 < β) :
    ∀ N : ℝ, NthrShRing g K hK Pr Cg χ₀ hχ β ≤ N →
      Tower.CshRingOf g K hK Pr β (Cg β) χ₀ hχ * Real.log N ^ Tower.CshRingOf g K hK Pr
        β (Cg β) χ₀ hχ *
        Tower.gaugeP (Cg β) N ^ 2 ≤ 1e-5 * N ^ β := by
  intro N hN
  have h := Classical.choose_spec (nthrShRing_eventually g K hK Pr Cg χ₀ hχ β hβ)
  unfold NthrShRing at hN
  rw [dite_eq_left hβ] at hN
  exact h N hN

/-- The stage times of a ring tower are bounded, all below `Tstar`, and converge to `Tstar`. -/
theorem Tstar_finite (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    BddAbove (Set.range T.pl.t) ∧ (∀ k, T.pl.t k < T.pl.Tstar) ∧
    Tendsto T.pl.t atTop (𝓝 T.pl.Tstar) := by
  have hred : ∀ k, 1 ≤ k → T.StateRed Cg k := fun k hk ↦ (hT.state k hk).1
  have hg := SolutionConstruction.Tstar_le_gap_aux NStar T.pl hT.toCore
  have hsm : StrictMono T.pl.t := fun a b hab ↦
    (hred (b + 1) (by omega)).t_mono (show a ≤ b + 1 by omega) (show b ≤ b + 1 by omega) hab
  have hmono : Monotone T.pl.t := hsm.monotone
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, d = fun n ↦ T.pl.t (n + 1) - T.pl.t n := ⟨_, rfl⟩
  have hd0 : ∀ n, 0 ≤ d n := fun n ↦ by
    rw [hd]; exact sub_nonneg.mpr (hmono (Nat.le_succ n))
  have hdle : ∀ n, 2 ≤ n → d n ≤ 1.2 * T.pl.frakA (n - 1) ^ (-(1 / 2 : ℝ)) := fun n hn ↦ by
    rw [hd]; exact (hT.length n (by omega)).trans
        (SolutionConstruction.Tstar_le_varsigma_aux T.pl hg n hn)
  obtain ⟨hsum, htail⟩ := Tower.Schedule.tail_time_le T.pl.frakA T.pl.rho hg d hd0 hdle
  have htel : ∀ m, ∑ j ∈ Finset.range m, d (j + 2) = T.pl.t (m + 2) - T.pl.t 2 := by
    intro m
    induction m with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ, ih, hd]
      simp only
      rw [show i + 1 + 2 = i + 2 + 1 by omega]
      ring
  have hbound : ∀ k, T.pl.t k ≤ T.pl.t 2 + 0.06 := by
    intro k
    rcases le_or_gt k 2 with hk | hk
    · linarith [hmono hk]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have hpart : ∑ j ∈ Finset.range m, d (j + 2) ≤ ∑' j, d (j + 2) :=
        Summable.sum_le_tsum (Finset.range m) (fun j _ ↦ hd0 _) hsum
      rw [htel] at hpart
      linarith
  have hbdd : BddAbove (Set.range T.pl.t) := ⟨T.pl.t 2 + 0.06, by rintro _ ⟨k, rfl⟩; exact hbound k⟩
  unfold Tower.TowerData.Tstar
  refine ⟨hbdd, fun k ↦ ?_, tendsto_atTop_ciSup hmono hbdd⟩
  exact (hsm (Nat.lt_succ_self k)).trans_le (le_ciSup hbdd (k + 1))

/-- The explicit ring thresholds force `N ≥ 10^10`. -/
private theorem gamma_near_base_large_aux {β C N : ℝ} {Kc : Tower.ThrConsts}
    (h : Tower.AbsExplicitRing β C N Kc)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 80) (hN : 0 < N) : (1e10 : ℝ) ≤ N := by
  have h14 := h.abs14
  have hlog1β : 0 ≤ Real.log (1 / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  have hlogN : (6400 : ℝ) ≤ Real.log N := by nlinarith
  by_contra hneg
  push Not at hneg
  have h1 : Real.log N < Real.log 1e10 := Real.log_lt_log hN hneg
  have h2 : Real.log (1e10 : ℝ) ≤ 90 := by cega
  linarith

/-- The parameters of each layer: `0 < β ≤ 1/80`, `N ≥ 10^10`, `N_j² ≤ N_(j+1)` and the explicit
ring threshold. -/
theorem gamma_near_base_layer_aux (NStar Cr Cg : ℝ → ℝ) (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (j : ℕ) (hj : 1 ≤ j) :
    0 < (T.pl.P j).β ∧ (T.pl.P j).β ≤ 1 / 80 ∧ 0 < T.pl.N j ∧ (1e10 : ℝ) ≤ T.pl.N j ∧
    T.pl.N j ^ 2 ≤ T.pl.N (j + 1) ∧ (T.pl.P j).N = T.pl.N j ∧
    Tower.AbsExplicitRing (T.pl.P j).β (Cg (T.pl.P j).β) (T.pl.N j) Kc := by
  obtain ⟨hβpos, hβle, -⟩ := (hT.state j hj).1.beta_dyadic j j hj le_rfl le_rfl
  have hNj : T.pl.N j = (T.pl.P j).N := by simp [Tower.TowerData.N, show j ≠ 0 by omega]
  have hNj1 : T.pl.N (j + 1) = (T.pl.P (j + 1)).N := by simp [Tower.TowerData.N]
  have hNpos : 0 < T.pl.N j := by rw [hNj]; exact Real.exp_pos _
  have hNpos' : 0 < T.pl.N (j + 1) := by rw [hNj1]; exact Real.exp_pos _
  obtain ⟨-, hAbs⟩ := Tower.nstarRing_spec thr4 Cg Kc _ _ hβpos hβle (hCg _ hβpos)
    ((hNring _ hβpos hβle).trans (hT.thresholds j hj))
  have hg := ((hT.state (j + 1) (by omega)).1.S7_gauge j hj le_rfl).2.2.2
  have hsq : T.pl.N j ^ 2 ≤ T.pl.N (j + 1) := by
    have h1 := Real.exp_le_exp.2 hg
    rwa [Real.exp_log hNpos', show 2 * Real.log (T.pl.N j) = Real.log (T.pl.N j ^ 2) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)] at h1
  exact ⟨hβpos, hβle, hNpos, gamma_near_base_large_aux hAbs hβpos hβle hNpos, hsq, hNj.symm, hAbs⟩

/-- The frequencies grow fast enough that `N_m^(-1/4)` decays at least geometrically with ratio
`1/2`. -/
private theorem gamma_near_base_geom_aux (NStar Cr Cg : ℝ → ℝ) (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (n0 : ℕ) :
    ∀ m : ℕ, T.pl.N (n0 + 1 + m) ^ (-(1 / 4 : ℝ)) ≤
      T.pl.N (n0 + 1) ^ (-(1 / 4 : ℝ)) * (1 / 2 : ℝ) ^ m := by
  obtain ⟨-, -, hN0pos, -, -, -, -⟩ :=
    gamma_near_base_layer_aux NStar Cr Cg thr4 Kc hNring hCg T hT (n0 + 1) (by omega)
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨-, -, hNpos, hN10, hsq, -, -⟩ :=
      gamma_near_base_layer_aux NStar Cr Cg thr4 Kc hNring hCg T hT (n0 + 1 + m) (by omega)
    have h1 : T.pl.N (n0 + 1 + (m + 1)) ^ (-(1 / 4 : ℝ)) ≤
        (T.pl.N (n0 + 1 + m) ^ 2) ^ (-(1 / 4 : ℝ)) := by
      rw [show n0 + 1 + (m + 1) = n0 + 1 + m + 1 by omega]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by norm_num)
    have h2 : (T.pl.N (n0 + 1 + m) ^ 2) ^ (-(1 / 4 : ℝ)) =
        T.pl.N (n0 + 1 + m) ^ (-(1 / 4 : ℝ)) * T.pl.N (n0 + 1 + m) ^ (-(1 / 4 : ℝ)) := by cas
    have h3 : T.pl.N (n0 + 1 + m) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
      have h16 : (16 : ℝ) ≤ T.pl.N (n0 + 1 + m) := by linarith
      have h164 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by norm_num
      have h4 : (2 : ℝ) ≤ T.pl.N (n0 + 1 + m) ^ ((1 : ℝ) / 4) := by
        rw [← h164]; exact Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
      rw [show (-(1 / 4 : ℝ)) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hNpos.le]
      exact (inv_anti₀ (by norm_num) h4).trans (by norm_num)
    have hA0 : 0 ≤ T.pl.N (n0 + 1 + m) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hNpos.le _
    calc T.pl.N (n0 + 1 + (m + 1)) ^ (-(1 / 4 : ℝ))
        ≤ T.pl.N (n0 + 1 + m) ^ (-(1 / 4 : ℝ)) * T.pl.N (n0 + 1 + m) ^ (-(1 / 4 : ℝ)) := by
          rw [← h2]; exact h1
      _ ≤ (T.pl.N (n0 + 1) ^ (-(1 / 4 : ℝ)) * (1 / 2 : ℝ) ^ m) * (1 / 2) :=
          mul_le_mul ih h3 hA0 (mul_nonneg (Real.rpow_nonneg hN0pos.le _) (by positivity))
      _ = T.pl.N (n0 + 1) ^ (-(1 / 4 : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) := by ring

/-- After insertion the swirl of layer `m` is at most `N_m^(1/8)` times its parked amplitude. -/
private theorem gamma_near_base_sup_aux (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNsize : ∀ β : ℝ, 0 < β → NthrSizeRing g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m) :
    ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t → ∀ x,
      |T.pl.θL m t x| ≤ T.pl.N m ^ (1 / 8 : ℝ) * (T.pl.P m).thetaPark := by
  intro t ht htin x
  obtain ⟨hβpos, _, hNpos, _, -, hPN, -⟩ :=
    gamma_near_base_layer_aux NStar Cr Cg thr4 Kc hNring hCg T hT m hm
  have hroom := nthrSizeRing_spec g K hK Pr Cr χ₀ hχ (T.pl.P m).β (T.pl.N m)
    ((hNsize _ hβpos).trans (hT.thresholds m hm)) 0 (Nat.zero_le _)
  have hΘ : 0 ≤ (T.pl.P m).thetaPark := by
    unfold Layer.LayerParams.thetaPark; exact Real.rpow_nonneg (by rw [hPN]; exact hNpos.le) _
  have key : ∀ s, t ≤ s → T.StageSizesAtRing K hK χ₀ hχ Cr m s →
      |T.pl.θL m t x| ≤ T.pl.N m ^ (1 / 8 : ℝ) * (T.pl.P m).thetaPark := by
    intro s hts hsz
    obtain ⟨R, _, tv, hout, -, -, hθ, -, -, -⟩ := hsz
    have hmem : t ∈ Icc (T.pl.tIn m) s := ⟨htin, hts⟩
    have hsize := hout.size_gam 0 t hmem
    rw [hθ t hmem x]
    have hr' : Tower.CszRingOf g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ 0 *
        Real.log (T.pl.P m).N ^ Tower.CszRingOf g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ 0 *
        (T.pl.P m).thetaPark * (T.pl.P m).N ^ ((0 : ℕ) : ℝ) ≤
          T.pl.N m ^ (1 / 8 : ℝ) * (T.pl.P m).thetaPark := by
      cas
    have h := Analysis.abs_iterPartial_le_of_cnorm_le (by positivity)
        (hsize.trans (ENNReal.ofReal_le_ofReal hr'))
      [] le_rfl (x - T.nodeRel m t)
    exact h
  obtain ⟨n, hnI, hnlt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT t ht
  by_cases hmn : m ≤ n
  · obtain ⟨-, -, -, -, hsz⟩ := hT.older n (by omega) t hnI m hm hmn
    exact key t le_rfl hsz
  · have hmono : T.pl.t (n + 1) ≤ T.pl.t m :=
      (hT.state m hm).1.t_mono.monotoneOn (by simp; omega) (by simp) (by omega)
    have hsz : T.StageSizesAtRing K hK χ₀ hχ Cr m (T.pl.t m) := hT.child m hm
    exact key (T.pl.t m) (by linarith) hsz

/-- The designed swirl stays within a fixed distance `M` of its initial value. -/
theorem gamma_near_base (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNsize : ∀ β : ℝ, 0 < β → NthrSizeRing g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    ∃ M : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y, |Designed.Gam T t y - Designed.Gam T 0 y| ≤ M := by
  set S : ℕ → ℝ := fun m ↦ if m =
      0 then |T.pl.base.Theta0| else T.pl.N m ^ (1 / 8 : ℝ) * (T.pl.P m).thetaPark
    with hSdef
  have hgeom := gamma_near_base_geom_aux NStar Cr Cg thr4 Kc hNring hCg T hT 0
  obtain ⟨-, -, _, -, -, -, -⟩ :=
    gamma_near_base_layer_aux NStar Cr Cg thr4 Kc hNring hCg T hT 1 le_rfl
  have hSle : ∀ j : ℕ, S (j + 1) ≤ T.pl.N (0 + 1) ^ (-(1 / 4 : ℝ)) * (1 / 2 : ℝ) ^ j := by
    intro j
    obtain ⟨hβpos, hβle, hNpos, hN10, -, hPN, -⟩ :=
      gamma_near_base_layer_aux NStar Cr Cg thr4 Kc hNring hCg T hT (j + 1) (by omega)
    have hN1 : (1 : ℝ) ≤ T.pl.N (j + 1) := by linarith
    have h1 : S (j + 1) ≤ T.pl.N (j + 1) ^ (-(1 / 4 : ℝ)) := by
      simp only [hSdef, Nat.succ_ne_zero, ite_false]
      unfold Layer.LayerParams.thetaPark
      rw [hPN, ← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 := hgeom j
    rw [show 0 + 1 + j = j + 1 by omega] at h2
    exact h1.trans h2
  have hS0 : ∀ m, 0 ≤ S m := by
    intro m
    simp only [hSdef]
    split_ifs with h
    · exact abs_nonneg _
    · obtain ⟨-, -, hNpos, -, -, hPN, -⟩ :=
        gamma_near_base_layer_aux NStar Cr Cg thr4 Kc hNring hCg T hT m (by omega)
      unfold Layer.LayerParams.thetaPark
      rw [hPN]; positivity
  have hSsum : Summable S := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun j ↦ hS0 (j + 1)) hSle
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have hbd : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y m, |Designed.GamL T m t y| ≤ S m := by
    intro t ht y m
    unfold Designed.GamL
    split_ifs with hin
    · rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        simp only [hSdef, ite_true]
        obtain ⟨hθ0, -, -⟩ := hT.base.layer0 t ht.1
        rw [hθ0 y]
        have hf := (Pr.hf.range (b.ell0⁻¹ • y))
        have hsin := Real.abs_sin_le_one (T.pl.base.N0 *
          (inner ℝ (T.pl.xiN 0 t) (y - T.xc t) + T.basePhaseOff t))
        rw [abs_mul, abs_mul, abs_of_nonneg hf.1]
        calc |T.pl.base.Theta0| *
              |Real.sin (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 t) (y - T.xc t) + T.basePhaseOff t))| *
              Pr.f (b.ell0⁻¹ • y) ≤ |T.pl.base.Theta0| * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsin (abs_nonneg _)) hf.2 hf.1 (by positivity)
          _ = |T.pl.base.Theta0| := by ring
      · simp only [hSdef, show m ≠ 0 by omega, ite_false]
        exact gamma_near_base_sup_aux NStar Cr Cg K hK χ₀ hχ η hNsize thr4 Kc hNring hCg T hT m
            hpos t ht hin _
    · rw [abs_zero]; exact hS0 m
  obtain ⟨-, htlt, -⟩ := Tstar_finite NStar Cr Cg T hT
  have ht0 : T.pl.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero
  have h0mem : (0 : ℝ) ∈ Ico 0 T.pl.Tstar := ⟨le_rfl, by simpa [ht0] using htlt 0⟩
  refine ⟨∑' m, S m + ∑' m, S m, fun t ht y ↦ ?_⟩
  have e : Designed.Gam T t y - Designed.Gam T 0 y =
      (∑' m, Designed.GamL T m t y) - ∑' m, Designed.GamL T m 0 y := by cas
  rw [e]
  have h1 : ‖∑' m, Designed.GamL T m t y‖ ≤ ∑' m, S m :=
    tsum_of_norm_bounded hSsum.hasSum fun m ↦ by rw [Real.norm_eq_abs]; exact hbd t ht y m
  have h2 : ‖∑' m, Designed.GamL T m 0 y‖ ≤ ∑' m, S m :=
    tsum_of_norm_bounded hSsum.hasSum fun m ↦ by rw [Real.norm_eq_abs]; exact hbd 0 h0mem y m
  rw [Real.norm_eq_abs] at h1 h2
  exact (abs_sub _ _).trans (add_le_add h1 h2)

end SolutionConstruction
end Ring
end EulerBlowup
