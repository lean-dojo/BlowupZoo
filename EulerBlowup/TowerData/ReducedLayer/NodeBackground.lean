/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Steering.Flow
public import EulerBlowup.Layer.Stage.NodeVorticity
public import EulerBlowup.TowerData.RunClass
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The node background and the inputs of Theorem R

We build the node background `nbg` of a layer from the tower data and the condition `IsKinOnRing`
that a recipe has the kinematics of the tower. Towers that agree through a stage have the same node
backgrounds (`nbg_transport`), and two recipes with the tower kinematics give the same layer, with
the same fields, forces, next rate and shear amplitude (`layerR_congr_of_isKinOnRing`). We also
define the steering condition `SteerAlongRun`, the window evaluations `WindowsEvalRing`, the
stretching budget `DmuR` and the inputs `RInputsRing` of the ring Theorem R.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

namespace TowerData

variable {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (T : Tower.TowerData g κc Pr)

/-- Node background of layer `m` up to time `τ'`: its point is node `m`, its swirl is `GamFlat m`,
its vorticity the steering plus the older vorticity layers, and its velocity `Vlt m` minus the
velocity of the node, all read at offsets from node `m`. -/
@[expose] def nbg (m : ℕ) (τ' : ℝ) : Layer.NodeBackground g :=
  let cl : ℝ → ℝ := fun t ↦ max (min t τ') (T.pl.tIn m)
  let v : ℝ → R2 := fun t ↦ derivWithin (T.node m) (Icc (T.pl.tIn m) τ') (cl t)
  { tIn := T.pl.tIn m, τ := τ', ψ := fun t ↦ T.pl.ψ (min t τ'),
    U := fun t x ↦ T.Vlt m (min t τ') (T.nodeRel m (cl t) + x) - v t,
    Th := fun t x ↦ T.GamFlat m (min t τ') (T.nodeRel m (cl t) + x),
    Om := fun t x ↦ T.Wlt m (min t τ') (T.nodeRel m (cl t) + x), frame := T.pl.frameAt m,
    Xin := Tower.TowerData.entryXOf m, hXin := by unfold Tower.TowerData.entryXOf; split <;> simp,
    xc := fun t ↦ T.node m (cl t) + (t - cl t) • v t }

/-- A recipe `R` on the node background of layer `m` has the kinematics of the tower up to `τ'`: its
phase, kinematic propagator, conjugated amplitude propagator and normalised wave vector are those of
the tower's layer `m`, and its site coefficients are exact. -/
structure IsKinOnRing (m : ℕ) (τ' : ℝ) (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ')) :
    Prop where
  /-- The recipe phase is the phase of layer `m`. -/
  X_eq : ∀ t' ∈ Icc (T.pl.tIn m) τ', ∀ x, R.X t' x = T.pl.X m t' x
  /-- The recipe propagator is the kinematic propagator of layer `m`. -/
  Phi_eq : ∀ s ∈ Icc (T.pl.tIn m) τ', ∀ t' ∈ Icc (T.pl.tIn m) τ', R.Phi t' s = T.pl.Phi m t' s
  /-- The conjugated amplitude propagator of the recipe is the amplitude propagator of layer `m`. -/
  Rtil_eq : ∀ s ∈ Icc (T.pl.tIn m) τ', ∀ t' ∈ Icc (T.pl.tIn m) τ', R.Rtil t' s = T.pl.Rhat m t' s
  /-- The normalised wave vectors agree. -/
  xiN_eq : ∀ t' ∈ Icc (T.pl.tIn m) τ', T.pl.xiN m t' = R.xiN t'
  /-- The site coefficients of the recipe are exact. -/
  exact : Layer.ExactSiteCoeffs (T.pl.P m) R

/-- The steering fields of the tower up to `τ` are the ring steering flow of the cutoff `η`: the
velocity is `ReducedSystem.vSt` around the moving centre with angle `ψ`, the vorticity is its curl,
supported within `R₀` of the centre. -/
@[expose] def SteerAlongRun (η : ℝ → ℝ) (τ : ℝ) : Prop :=
  ReducedSystem.SteerCutoff η ∧
  ∀ t ∈ Icc 0 τ, T.vSt t = ReducedSystem.vSt g η T.xc T.pl.ψ t ∧
    T.omSt t = vorPhi (ReducedSystem.vSt g η T.xc T.pl.ψ t) ∧
    tsupport (T.omSt t) ⊆ Metric.closedBall (T.xc t) g.R₀

/-- Extending a function with one-sided derivatives on `[a, b]` by its tangent lines outside gives a
function with a two-sided derivative at every point of `[a, b]`. -/
theorem nbg_mu_eq_aux_clampExt (f f' : ℝ → R2) (a b : ℝ) (hab : a < b)
    (hf : ∀ u ∈ Icc a b, HasDerivWithinAt f (f' u) (Icc a b) u) :
    ∀ t ∈ Icc a b, HasDerivAt
      (fun s ↦ f (max (min s b) a) + (s - max (min s b) a) •
        derivWithin f (Icc a b) (max (min s b) a)) (f' t) t := by
  intro t ht
  set g : ℝ → R2 := fun s ↦
      f (max (min s b) a) + (s - max (min s b) a) • derivWithin f (Icc a b) (max (min s b) a)
    with hg
  have hcl : ∀ s ∈ Icc a b, max (min s b) a = s := fun s hs ↦ by
    rw [min_eq_left hs.2, max_eq_left hs.1]
  have hgf : ∀ s ∈ Icc a b, g s = f s := fun s hs ↦ by
    simp only [hg, hcl s hs, sub_self, zero_smul, add_zero]
  have hdW : ∀ u ∈ Icc a b, derivWithin f (Icc a b) u = f' u := fun u hu ↦
    (hf u hu).derivWithin (uniqueDiffOn_Icc hab u hu)
  have hIcc : HasDerivWithinAt g (f' t) (Icc a b) t :=
    (hf t ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hgf s hs) (hgf t ht)
  have hleft : ∀ s, s ≤ a → g s = f a + (s - a) • f' a := fun s hs ↦ by grind
  have hright : ∀ s, b ≤ s → g s = f b + (s - b) • f' b := fun s hs ↦ by grind
  have haff : ∀ (p : ℝ) (w y : R2) (S : Set ℝ) (x : ℝ),
      HasDerivWithinAt (fun s ↦ y + (s - p) • w) w S x := by
    intro p w y S x
    have h :=
      ((hasDerivAt_const x y).add (((hasDerivAt_id x).sub (hasDerivAt_const x p)).smul_const w))
    simp only [zero_add, sub_zero, one_smul] at h
    exact h.hasDerivWithinAt
  rcases eq_or_lt_of_le ht.1 with hta | hta
  · subst hta
    have h1 : HasDerivWithinAt g (f' a) (Ici a) a :=
      hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)
    have h2 : HasDerivWithinAt g (f' a) (Iic a) a :=
      (haff a (f' a) (f a) (Iic a) a).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hleft s hs)
          (by rw [hleft a le_rfl])
    have h := h2.union h1
    rw [Iic_union_Ici] at h
    exact hasDerivWithinAt_univ.mp h
  rcases eq_or_lt_of_le ht.2 with htb | htb
  · subst htb
    have h1 : HasDerivWithinAt g (f' t) (Iic t) t :=
      hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hta)
    have h2 : HasDerivWithinAt g (f' t) (Ici t) t :=
      (haff t (f' t) (f t) (Ici t) t).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hright s hs)
          (by rw [hright t le_rfl])
    have h := h1.union h2
    rw [Iic_union_Ici] at h
    exact hasDerivWithinAt_univ.mp h
  · exact hIcc.hasDerivAt (Icc_mem_nhds hta htb)

end TowerData

/-- Towers that agree through stage `k` have the same node backgrounds for the layers `m ≤ k` at
times `s ≤ t_k`. -/
theorem nbg_transport {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (T T' : Tower.TowerData g κc Pr)
    (k : ℕ) (h : T.AgreesUpTo T' k)
    (hmono : ∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) (m : ℕ) (hm : m ≤ k) (s : ℝ) (hs : s ≤ T.pl.t k) :
    T'.nbg m s = T.nbg m s := by
  have htInle : T.pl.tIn m ≤ T.pl.t k := by
    unfold Tower.TowerData.tIn; exact hmono (m - 1) (by omega)
  have hmin : ∀ t, min t s ≤ T.pl.t k := fun t ↦ (min_le_right _ _).trans hs
  have hcl : ∀ t, max (min t s) (T.pl.tIn m) ≤ T.pl.t k := fun t ↦ max_le (hmin t) htInle
  have htIn' : T'.pl.tIn m = T.pl.tIn m := by
    unfold Tower.TowerData.tIn; exact (h.pl.times (m - 1) (by omega)).1
  have hψ : ∀ t, T'.pl.ψ (min t s) = T.pl.ψ (min t s) := fun t ↦ h.pl.control _ (hmin t)
  have hrel : ∀ u, u ≤ T.pl.t k → T'.nodeRel m u = T.nodeRel m u := by
    intro u hu; unfold Tower.TowerData.nodeRel; rw [h.nodes m hm u hu, h.site u hu]
  have hfields : ∀ i, i < m → ∀ u, u ≤ T.pl.t k →
      T'.pl.θL i u = T.pl.θL i u ∧ T'.pl.omL i u = T.pl.omL i u ∧ T'.pl.uL i u = T.pl.uL i u := by
    intro i hi u hu
    have hf := h.pl.fields i (by omega) u hu
    exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
  have hVlt : ∀ u, u ≤ T.pl.t k → T'.Vlt m u = T.Vlt m u := by
    intro u hu; funext x
    unfold Tower.TowerData.Vlt Tower.TowerData.vStS
    rw [(h.steer _ hu).1, h.site _ hu]
    congr 1
    exact Finset.sum_congr rfl (fun i hi ↦ by rw [(hfields i (Finset.mem_range.1 hi) _ hu).2.2])
  have hGam : ∀ u, u ≤ T.pl.t k → T'.GamFlat m u = T.GamFlat m u := by
    intro u hu; funext x
    unfold Tower.TowerData.GamFlat Tower.TowerData.GamBarS
    rw [h.gamBar, h.site _ hu]
    congr 1
    exact Finset.sum_congr rfl (fun i hi ↦ by rw [(hfields i (Finset.mem_range.1 hi) _ hu).1])
  have hW : ∀ u, u ≤ T.pl.t k → T'.Wlt m u = T.Wlt m u := by
    intro u hu; funext x
    unfold Tower.TowerData.Wlt Tower.TowerData.omStS
    rw [(h.steer _ hu).2, h.site _ hu]
    congr 1
    exact Finset.sum_congr rfl (fun i hi ↦ by rw [(hfields i (Finset.mem_range.1 hi) _ hu).2.1])
  have hVlt' : ∀ t, T'.Vlt m (min t s) = T.Vlt m (min t s) := fun t ↦ hVlt _ (hmin t)
  have hGam' : ∀ t, T'.GamFlat m (min t s) = T.GamFlat m (min t s) := fun t ↦ hGam _ (hmin t)
  have hW' : ∀ t, T'.Wlt m (min t s) = T.Wlt m (min t s) := fun t ↦ hW _ (hmin t)
  have hrel' : ∀ t, T'.nodeRel m (max (min t s) (T.pl.tIn m)) =
      T.nodeRel m (max (min t s) (T.pl.tIn m)) :=
    fun t ↦ hrel _ (hcl t)
  have hnode' : ∀ t, T'.node m (max (min t s) (T.pl.tIn m)) =
      T.node m (max (min t s) (T.pl.tIn m)) :=
    fun t ↦ h.nodes m hm _ (hcl t)
  have hv' : ∀ t, derivWithin (T'.node m) (Icc (T.pl.tIn m) s) (max (min t s) (T.pl.tIn m)) =
      derivWithin (T.node m) (Icc (T.pl.tIn m) s) (max (min t s) (T.pl.tIn m)) := by
    intro t
    apply derivWithin_congr
    · intro u hu; exact h.nodes m hm u (hu.2.trans hs)
    · exact h.nodes m hm _ (hcl t)
  have hframe : T'.pl.frameAt m = T.pl.frameAt m := by
    unfold Tower.TowerData.frameAt
    by_cases hm1 : m ≤ 1
    · simp [hm1]
    · rw [ite_eq_right hm1, ite_eq_right hm1, htIn']
      have hX : T'.pl.X (m - 1) (T.pl.tIn m) = T.pl.X (m - 1) (T.pl.tIn m) :=
        (h.pl.fields (m - 1) (by omega) _ htInle).2.2.2
      rw [hX]
  simp only [Tower.TowerData.nbg, htIn', hψ, hVlt', hGam', hW', hrel', hnode', hv', hframe]

/-- A recipe with the tower kinematics up to `τ` gives one with the same jets, propagators and
coefficients on the node background up to any other time `t₁`. -/
theorem isKinOnRing_restrict {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (m : ℕ) (τ t₁ : ℝ)
    (ht₁ : t₁ ∈ Icc (T.pl.tIn m) τ) (hlt : T.pl.tIn m < t₁)
    (hreg : ∀ u ∈ Icc (T.pl.tIn m) τ, DifferentiableWithinAt ℝ (T.node m) (Icc (T.pl.tIn m) τ) u)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ)) (hR : T.IsKinOnRing m τ R) :
    ∃ R' : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t₁), T.IsKinOnRing m t₁ R' ∧
      R'.Xt = R.Xt ∧ R'.Phi = R.Phi ∧ R'.Rhat = R.Rhat ∧ R'.ad = R.ad ∧ R'.bd = R.bd := by
  have hτ1 : T.pl.tIn m ≤ t₁ := ht₁.1
  have hltτ : T.pl.tIn m < τ := hlt.trans_le ht₁.2
  have hsub : Icc (T.nbg m t₁).tIn (T.nbg m t₁).τ ⊆ Icc (T.nbg m τ).tIn (T.nbg m τ).τ :=
    Icc_subset_Icc le_rfl ht₁.2
  have hsub' : ∀ t ∈ Icc (T.nbg m t₁).tIn (T.nbg m t₁).τ, t ∈ Icc (T.pl.tIn m) t₁ := fun t ht ↦ ht
  set v : ℝ → R2 := fun u ↦ derivWithin (T.node m) (Icc (T.pl.tIn m) τ) u
  have hder : ∀ u ∈ Icc (T.pl.tIn m) τ, HasDerivWithinAt (T.node m) (v u) (Icc (T.pl.tIn m) τ) u :=
    fun u hu ↦ (hreg u hu).hasDerivWithinAt
  have hder1 : ∀ u ∈ Icc (T.pl.tIn m) t₁,
      HasDerivWithinAt (T.node m) (v u) (Icc (T.pl.tIn m) t₁) u :=
    fun u hu ↦ (hder u ⟨hu.1, hu.2.trans ht₁.2⟩).mono (Icc_subset_Icc le_rfl ht₁.2)
  have hv : ∀ u ∈ Icc (T.pl.tIn m) t₁, derivWithin (T.node m) (Icc (T.pl.tIn m) t₁) u = v u :=
    fun u hu ↦ (hder1 u hu).derivWithin (uniqueDiffOn_Icc hlt u hu)
  have hU : ∀ t ∈ Icc (T.pl.tIn m) t₁, (T.nbg m t₁).U t = (T.nbg m τ).U t := by
    intro t ht; funext x
    change T.Vlt m (min t t₁) (T.nodeRel m (max (min t t₁) (T.pl.tIn m)) + x) -
        derivWithin (T.node m) (Icc (T.pl.tIn m) t₁) (max (min t t₁) (T.pl.tIn m)) =
      T.Vlt m (min t τ) (T.nodeRel m (max (min t τ) (T.pl.tIn m)) + x) -
        derivWithin (T.node m) (Icc (T.pl.tIn m) τ) (max (min t τ) (T.pl.tIn m))
    rw [min_eq_left ht.2, min_eq_left (ht.2.trans ht₁.2), max_eq_left ht.1, hv t ht]
  have hTh : ∀ t ∈ Icc (T.pl.tIn m) t₁, (T.nbg m t₁).Th t = (T.nbg m τ).Th t := by
    intro t ht; funext x
    change T.GamFlat m (min t t₁) (T.nodeRel m (max (min t t₁) (T.pl.tIn m)) + x) =
      T.GamFlat m (min t τ) (T.nodeRel m (max (min t τ) (T.pl.tIn m)) + x)
    rw [min_eq_left ht.2, min_eq_left (ht.2.trans ht₁.2)]
  have hxc : ∀ t ∈ Icc (T.pl.tIn m) t₁, (T.nbg m t₁).xc t = (T.nbg m τ).xc t := by
    intro t ht
    change T.node m (max (min t t₁) (T.pl.tIn m)) + (t - max (min t t₁) (T.pl.tIn m)) •
        derivWithin (T.node m) (Icc (T.pl.tIn m) t₁) (max (min t t₁) (T.pl.tIn m)) =
      T.node m (max (min t τ) (T.pl.tIn m)) + (t - max (min t τ) (T.pl.tIn m)) •
        derivWithin (T.node m) (Icc (T.pl.tIn m) τ) (max (min t τ) (T.pl.tIn m))
    rw [min_eq_left ht.2, min_eq_left (ht.2.trans ht₁.2), max_eq_left ht.1, sub_self,
        zero_smul, zero_smul]
  have hd1 : ∀ t ∈ Icc (T.pl.tIn m) t₁, HasDerivAt (T.nbg m t₁).xc (v t) t := fun t ht ↦
    TowerData.nbg_mu_eq_aux_clampExt (T.node m) v (T.pl.tIn m) t₁ hlt hder1 t ht
  have hdτ : ∀ t ∈ Icc (T.pl.tIn m) t₁, HasDerivAt (T.nbg m τ).xc (v t) t := fun t ht ↦
    TowerData.nbg_mu_eq_aux_clampExt (T.node m) v (T.pl.tIn m) τ hltτ hder t
      ⟨ht.1, ht.2.trans ht₁.2⟩
  have hvel : ∀ t ∈ Icc (T.pl.tIn m) t₁, nodeVel (T.nbg m t₁).xc t = nodeVel (T.nbg m τ).xc t := by
    intro t ht
    unfold nodeVel
    by_cases h0 : t ∈ Ici (0 : ℝ)
    · rw [(hd1 t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t h0),
        (hdτ t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t h0)]
    · have hcl : t ∉ closure (Ici (0 : ℝ)) := by rwa [closure_Ici]
      rw [derivWithin_zero_of_notMem_closure hcl, derivWithin_zero_of_notMem_closure hcl]
  have hμ : ∀ t ∈ Icc (T.pl.tIn m) t₁, (T.nbg m t₁).mu t = (T.nbg m τ).mu t := by
    intro t ht
    change (nodeVel (T.nbg m t₁).xc t) 1 / g.rc (T.nbg m t₁).xc t =
        (nodeVel (T.nbg m τ).xc t) 1 / g.rc (T.nbg m τ).xc t
    unfold RingGeom.rc
    rw [hvel t ht, hxc t ht]
  have hG : ∀ t ∈ Icc (T.pl.tIn m) t₁, (T.nbg m t₁).G t = (T.nbg m τ).G t := fun t ht ↦ by
    unfold Layer.Background.G; rw [hTh t ht]
  have hD : ∀ t ∈ Icc (T.pl.tIn m) t₁, (T.nbg m t₁).D t = (T.nbg m τ).D t := fun t ht ↦ by
    unfold Layer.Background.D; rw [hU t ht]
  have hA : (T.nbg m t₁).Aflat = (T.nbg m τ).Aflat := by
    change ‖(T.nbg m t₁).G (T.pl.tIn m)‖ = ‖(T.nbg m τ).G (T.pl.tIn m)‖
    rw [hG _ ⟨le_rfl, hτ1⟩]
  have hσ : (T.nbg m t₁).sigma κc = (T.nbg m τ).sigma κc := by
    unfold Layer.Background.sigma; rw [hA]
  have hkap : ∀ t ∈ Icc (T.pl.tIn m) t₁, (T.nbg m t₁).kappaC t = (T.nbg m τ).kappaC t :=
    fun t ht ↦ by
    unfold Layer.NodeBackground.kappaC Layer.NodeBackground.GamC Layer.NodeBackground.rc RingGeom.rc
    rw [hTh t ht, hxc t ht]
  have hseed : (T.nbg m t₁).seedDir = (T.nbg m τ).seedDir := by rfl
  have hfield : ∀ t ∈ Icc (T.pl.tIn m) t₁,
      Analysis.truncField (T.pl.P m).M (T.pl.P m).M (T.nbg m t₁).U t =
        Analysis.truncField (T.pl.P m).M (T.pl.P m).M (T.nbg m τ).U t := by
    intro t ht
    funext G
    simp only [Analysis.truncField, hU t ht]
  refine ⟨⟨R.Xt, R.Phi, R.ad, R.bd, R.Rhat, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  · intro t ht
    rw [hfield t (hsub' t ht)]
    exact (R.phase.solves t (hsub ht)).mono hsub
  · change R.Xt (T.pl.tIn m) = Analysis.jet (T.pl.P m).M (Analysis.linForm (T.nbg m t₁).seedDir)
    rw [hseed]
    exact R.phase.datum
  · intro s hs
    exact R.flow.init s (hsub hs)
  · intro s hs t ht
    have h := (R.flow.eqn s (hsub hs) t (hsub ht)).mono hsub
    simp only at h ⊢
    rw [hD t (hsub' t ht)]
    exact h
  · intro s hs
    exact R.prop.init s (hsub hs)
  · intro s hs t ht
    have h := (R.prop.eqn s (hsub hs) t (hsub ht)).mono hsub
    simp only at h ⊢
    rw [hσ, hμ t (hsub' t ht)]
    exact h
  · intro t' ht' x
    exact hR.X_eq t' (hsub ht') x
  · intro s hs t' ht'
    exact hR.Phi_eq s (hsub hs) t' (hsub ht')
  · intro s hs t' ht'
    have himu : ∀ u ∈ Icc (T.pl.tIn m) t₁, (T.nbg m t₁).imu u = (T.nbg m τ).imu u := by
      intro u hu
      change (∫ x in (T.pl.tIn m)..u, (T.nbg m t₁).mu x) = ∫ x in (T.pl.tIn m)..u, (T.nbg m τ).mu x
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hu.1] at hx
      exact hμ x ⟨hx.1, hx.2.trans hu.2⟩
    have h := hR.Rtil_eq s (hsub hs) t' (hsub ht')
    change Layer.NodeRecipeKin.Rtil _ t' s = _
    unfold Layer.NodeRecipeKin.Rtil at h ⊢
    simp only at h ⊢
    rw [himu t' ht', himu s hs]
    exact h
  · intro t' ht'
    exact hR.xiN_eq t' (hsub ht')
  · intro t ht
    obtain ⟨h1, h2⟩ := hR.exact t (hsub ht)
    refine ⟨?_, ?_⟩
    · have e1 : Layer.aCoef (T.nbg m t₁).toBackground R.Xt t =
          Layer.aCoef (T.nbg m τ).toBackground R.Xt t := by
        unfold Layer.aCoef; rw [hG t (hsub' t ht), hA]
      change R.ad t = Layer.aCoef (T.nbg m t₁).toBackground R.Xt t
      rw [e1]; exact h1
    · change κc * R.bd t = (T.nbg m t₁).kappaC t * Layer.bCoef R.Xt t
      rw [hkap t (hsub' t ht)]; exact h2

/-- The velocity presentations `vMpres` of two phases that agree on `J`, built from presentations
with the same coefficients on `J`, have the same coefficients on `J`. -/
private theorem layerR_congr_of_isKinOnRing_aux_vMpres (J : Set ℝ) (g' : RingGeom)
    (xc : ℝ → R2) (M : ℕ)
    (X X' : ℝ → R2 → ℝ) (N : ℝ) (m : Fin 2)
    (P P' : Analysis.Pres) (hX : ∀ t ∈ J, X' t = X t) (hL : P.L = P'.L)
    (hg : ∀ t ∈ J, ∀ l q, P.g l q t = P'.g l q t) :
    (Layer.vMpres g' xc M X N P m).L = (Layer.vMpres g' xc M X' N P' m).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.vMpres g' xc M X N P m).g l q t =
          (Layer.vMpres g' xc M X' N P' m).g l q t :=
  ⟨by simp only [Layer.vMpres]; exact hL, fun t ht l s ↦ by
    funext x; simp only [Layer.vMpres, hg t ht, hX t ht]⟩

/-- The vorticity presentations `wMpres` of two phases and wave vectors that agree on `J` have the
same coefficients on `J`. -/
private theorem layerR_congr_of_isKinOnRing_aux_wMpres (J : Set ℝ) (g' : RingGeom)
    (xc : ℝ → R2) (M : ℕ)
    (X X' : ℝ → R2 → ℝ) (N : ℝ) (ξ ξ' : ℝ → R2) (m : Fin 2)
    (P P' : Analysis.Pres) (hX : ∀ t ∈ J, X' t = X t) (hξ : ∀ t ∈ J, ξ' t = ξ t) (hL : P.L = P'.L)
    (hg : ∀ t ∈ J, ∀ l q, P.g l q t = P'.g l q t) :
    (Layer.wMpres g' xc M X N ξ P m).L = (Layer.wMpres g' xc M X' N ξ' P' m).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.wMpres g' xc M X N ξ P m).g l q t =
          (Layer.wMpres g' xc M X' N ξ' P' m).g l q t := by
  unfold Layer.wMpres
  have hv := layerR_congr_of_isKinOnRing_aux_vMpres J g' xc M X X' N m P P' hX hL hg
  have hf := Tower.layer_congr_of_isKinOn_aux_uFrPres J ξ ξ' m P P' hξ hL hg
  have hn := Tower.layer_congr_of_isKinOn_auxC_neg J _ _ hf.1 hf.2
  exact Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ hv.1 hv.2 hn.1 hn.2

/-- The forcing presentations `Ft` of two recipes with the same phase on `J`, from presentations
with the same coefficients, have the same coefficients on `J`. -/
private theorem layerR_congr_of_isKinOnRing_aux_Ft {κ : ℝ} {M : ℕ} {g' : RingGeom}
    {B : Layer.NodeBackground g'} (J : Set ℝ)
    (R R' : Layer.NodeRecipeKin κ M B) (N : ℝ) (Z Z' : ℕ → Layer.Pres2) (j : ℕ)
    (hX : ∀ t ∈ J, R'.X t = R.X t)
    (hxi : ∀ t ∈ J, R'.xi N t = R.xi N t)
    (hZ : ∀ i, (((Z i).th.L = (Z' i).th.L ∧ ∀ t ∈ J, ∀ l q, (Z i).th.g l q t = (Z' i).th.g l q t) ∧
      ((Z i).om.L = (Z' i).om.L ∧ ∀ t ∈ J, ∀ l q, (Z i).om.g l q t = (Z' i).om.g l q t))) :
    (((Layer.Def46r.Ft B R N Z j).th.L = (Layer.Def46r.Ft B R' N Z' j).th.L ∧
      ∀ t ∈ J, ∀ l q, (Layer.Def46r.Ft B R N Z j).th.g l q t =
      (Layer.Def46r.Ft B R' N Z' j).th.g l q t) ∧
      ((Layer.Def46r.Ft B R N Z j).om.L = (Layer.Def46r.Ft B R' N Z' j).om.L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.Ft B R N Z j).om.g l q t =
        (Layer.Def46r.Ft B R' N Z' j).om.g l q t)) := by
  have hsum := Tower.sumTo_congr_on J Z Z' hZ
  have hvM : ∀ (P P' : Analysis.Pres), P.L = P'.L →
      (∀ t ∈ J, ∀ l q, P.g l q t = P'.g l q t) → ∀ m : Fin 2,
      (Layer.vMpres g' B.xc M R.X N P m).L = (Layer.vMpres g' B.xc M R'.X N P' m).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.vMpres g' B.xc M R.X N P m).g l q t =
          (Layer.vMpres g' B.xc M R'.X N P' m).g l q t := by
    intro P P' hL hg m; exact layerR_congr_of_isKinOnRing_aux_vMpres J g' B.xc M R.X R'.X N
        m P P' hX hL hg
  have hwM : ∀ (P P' : Analysis.Pres), P.L = P'.L →
      (∀ t ∈ J, ∀ l q, P.g l q t = P'.g l q t) → ∀ m : Fin 2,
      (Layer.wMpres g' B.xc M R.X N (R.xi N) P m).L =
        (Layer.wMpres g' B.xc M R'.X N (R'.xi N) P' m).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.wMpres g' B.xc M R.X N (R.xi N) P m).g l q t =
          (Layer.wMpres g' B.xc M R'.X N (R'.xi N) P' m).g l q t := by
    intro P P' hL hg m; exact layerR_congr_of_isKinOnRing_aux_wMpres J g' B.xc M R.X R'.X N (R.xi N)
        (R'.xi N) m P P' hX hxi hL hg
  have hpG : ∀ (P P' : Analysis.Pres), P.L = P'.L →
      (∀ t ∈ J, ∀ l q, P.g l q t = P'.g l q t) → ∀ i : Fin 2,
      (Layer.presGrad R.X N i P).L = (Layer.presGrad R'.X N i P').L ∧
        ∀ t ∈ J, ∀ l q, (Layer.presGrad R.X N i P).g l q t =
          (Layer.presGrad R'.X N i P').g l q t := by
    intro P P' hL hg i; exact Tower.layer_congr_of_isKinOn_aux_presGrad J R.X R'.X N i P P' hX hL hg
  have huF : ∀ (P P' : Analysis.Pres), P.L = P'.L →
      (∀ t ∈ J, ∀ l q, P.g l q t = P'.g l q t) → ∀ m : Fin 2,
      (Layer.uFrPres (R.xi N) P m).L = (Layer.uFrPres (R'.xi N) P' m).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.uFrPres (R.xi N) P m).g l q t =
          (Layer.uFrPres (R'.xi N) P' m).g l q t := by
    intro P P' hL hg m; exact Tower.layer_congr_of_isKinOn_aux_uFrPres J (R.xi N) (R'.xi N)
        m P P' hxi hL hg
  obtain ⟨⟨hjL, hjg⟩, ⟨hjLo, hjgo⟩⟩ := hZ j
  have hsj := hsum j
  have hsp := hsum (j - 1)
  have hrf : ∀ (a : ℝ → R2 → ℝ), ∀ t ∈ J, a t = a t := fun _ _ _ ↦ rfl
  have h_FtG_quad : (Layer.Def46r.FtG_quad B R N Z j).L = (Layer.Def46r.FtG_quad B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtG_quad B R N Z j).g l q t =
          (Layer.Def46r.FtG_quad B R' N Z' j).g l q t := by
    unfold Layer.Def46r.FtG_quad Layer.Def46r.quadG
    have d1 := Tower.layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (hvM _ _ hjLo hjgo m).1)
        (fun m ↦ (hvM _ _ hjLo hjgo m).2)
      (fun m ↦ (hpG _ _ hsj.1.1 hsj.1.2 m).1) (fun m ↦ (hpG _ _ hsj.1.1 hsj.1.2 m).2)
    have d2 := Tower.layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦
        (hvM _ _ hsp.2.1 hsp.2.2 m).1)
        (fun m ↦ (hvM _ _ hsp.2.1 hsp.2.2 m).2)
      (fun m ↦ (hpG _ _ hjL hjg m).1) (fun m ↦ (hpG _ _ hjL hjg m).2)
    have d := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ d1.1 d1.2 d2.1 d2.2
    exact Tower.layer_congr_of_isKinOn_auxC_Ppos J _ _ d.1 d.2
  have h_FtG_taylor : (Layer.Def46r.FtG_taylor B R N Z j).L =
      (Layer.Def46r.FtG_taylor B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtG_taylor B R N Z j).g l q t =
          (Layer.Def46r.FtG_taylor B R' N Z' j).g l q t := by
    unfold Layer.Def46r.FtG_taylor
    have s0 := Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _ (hrf fun t x ↦
        pd 0 (B.PMTh M t) x - pd 0 (B.PMTh 1 t) x) _ _
      (hvM _ _ hjLo hjgo 0).1 (hvM _ _ hjLo hjgo 0).2
    have s1 := Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _ (hrf fun t x ↦
        pd 1 (B.PMTh M t) x - pd 1 (B.PMTh 1 t) x) _ _
      (hvM _ _ hjLo hjgo 1).1 (hvM _ _ hjLo hjgo 1).2
    exact Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ s0.1 s0.2 s1.1 s1.2
  have h_FtG_frozen : (Layer.Def46r.FtG_frozen B R N Z j).L =
      (Layer.Def46r.FtG_frozen B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtG_frozen B R N Z j).g l q t =
          (Layer.Def46r.FtG_frozen B R' N Z' j).g l q t := by
    unfold Layer.Def46r.FtG_frozen
    have s0 := Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _ (hrf fun t _ ↦ B.G t 0) _ _
        (hwM _ _ hjLo hjgo 0).1 (hwM _ _ hjLo hjgo 0).2
    have s1 := Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _ (hrf fun t _ ↦ B.G t 1) _ _
        (hwM _ _ hjLo hjgo 1).1 (hwM _ _ hjLo hjgo 1).2
    exact Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ s0.1 s0.2 s1.1 s1.2
  have h_FtG_transport : (Layer.Def46r.FtG_transport B R N Z j).L =
      (Layer.Def46r.FtG_transport B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtG_transport B R N Z j).g l q t =
          (Layer.Def46r.FtG_transport B R' N Z' j).g l q t := by
    unfold Layer.Def46r.FtG_transport
    have g0 := Tower.layer_congr_of_isKinOn_auxC_presGradCoeff J 0 _ _ hjL hjg
    have g1 := Tower.layer_congr_of_isKinOn_auxC_presGradCoeff J 1 _ _ hjL hjg
    have s0 := Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _ (hrf fun t x ↦
        B.PMU M t x 0 - B.PMU 1 t x 0) _ _ g0.1 g0.2
    have s1 := Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _ (hrf fun t x ↦
        B.PMU M t x 1 - B.PMU 1 t x 1) _ _ g1.1 g1.2
    exact Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ s0.1 s0.2 s1.1 s1.2
  have h_FtG : (Layer.Def46r.FtG B R N Z j).L = (Layer.Def46r.FtG B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtG B R N Z j).g l q t =
          (Layer.Def46r.FtG B R' N Z' j).g l q t := by
    unfold Layer.Def46r.FtG
    have a1 := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ h_FtG_quad.1 h_FtG_quad.2
        h_FtG_taylor.1 h_FtG_taylor.2
    have a2 := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ a1.1 a1.2
        h_FtG_frozen.1 h_FtG_frozen.2
    exact Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ a2.1 a2.2 h_FtG_transport.1
        h_FtG_transport.2
  have hjo := Tower.layer_congr_of_isKinOn_auxC_omToTrig J _ _ hjLo hjgo
  have hso := Tower.layer_congr_of_isKinOn_auxC_omToTrig J _ _ hsj.2.1 hsj.2.2
  have h_FtO_quad : (Layer.Def46r.FtO_quad B R N Z j).L = (Layer.Def46r.FtO_quad B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtO_quad B R N Z j).g l q t =
          (Layer.Def46r.FtO_quad B R' N Z' j).g l q t := by
    unfold Layer.Def46r.FtO_quad Layer.Def46r.quadO
    have d1 := Tower.layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (hvM _ _ hjLo hjgo m).1)
        (fun m ↦ (hvM _ _ hjLo hjgo m).2)
      (fun m ↦ (hpG _ _ hso.1 hso.2 m).1) (fun m ↦ (hpG _ _ hso.1 hso.2 m).2)
    have d2 := Tower.layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦
        (hvM _ _ hsp.2.1 hsp.2.2 m).1)
        (fun m ↦ (hvM _ _ hsp.2.1 hsp.2.2 m).2)
      (fun m ↦ (hpG _ _ hjo.1 hjo.2 m).1) (fun m ↦ (hpG _ _ hjo.1 hjo.2 m).2)
    have d := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ d1.1 d1.2 d2.1 d2.2
    exact Tower.layer_congr_of_isKinOn_auxC_Ppos J _ _ d.1 d.2
  have h_FtO_stretchQuad : (Layer.Def46r.FtO_stretchQuad B R N Z j).L =
      (Layer.Def46r.FtO_stretchQuad B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtO_stretchQuad B R N Z j).g l q t =
          (Layer.Def46r.FtO_stretchQuad B R' N Z' j).g l q t := by
    unfold Layer.Def46r.FtO_stretchQuad Layer.Def46r.stretchQuadO
    have m1 := Tower.layer_congr_of_isKinOn_auxC_mul J _ _ _ _ (hvM _ _ hjLo hjgo 1).1
        (hvM _ _ hjLo hjgo 1).2 hso.1 hso.2
    have m2 := Tower.layer_congr_of_isKinOn_auxC_mul J _ _ _ _ (hvM _ _ hsp.2.1 hsp.2.2 1).1
        (hvM _ _ hsp.2.1 hsp.2.2 1).2 hjo.1 hjo.2
    have a := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ m1.1 m1.2 m2.1 m2.2
    have s := Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _
        (hrf fun t x ↦ -B.PMinvR M t x) _ _ a.1 a.2
    exact Tower.layer_congr_of_isKinOn_auxC_Ppos J _ _ s.1 s.2
  have h_FtO_Hline : (Layer.Def46r.FtO_Hline B R N Z j).L = (Layer.Def46r.FtO_Hline B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtO_Hline B R N Z j).g l q t =
          (Layer.Def46r.FtO_Hline B R' N Z' j).g l q t := by
    unfold Layer.Def46r.FtO_Hline
    have s0 := Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _ (hrf fun t _ ↦ B.H t 0) _ _
        (huF _ _ hjLo hjgo 0).1 (huF _ _ hjLo hjgo 0).2
    have s1 := Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _ (hrf fun t _ ↦ B.H t 1) _ _
        (huF _ _ hjLo hjgo 1).1 (huF _ _ hjLo hjgo 1).2
    have s2 := Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _
        (hrf fun t _ ↦ -(B.OmC t / B.rc t)) _ _
      (huF _ _ hjLo hjgo 1).1 (huF _ _ hjLo hjgo 1).2
    have a := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ s0.1 s0.2 s1.1 s1.2
    exact Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ a.1 a.2 s2.1 s2.2
  have h_FtO_advectBg : (Layer.Def46r.FtO_advectBg B R N Z j).L =
      (Layer.Def46r.FtO_advectBg B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtO_advectBg B R N Z j).g l q t =
          (Layer.Def46r.FtO_advectBg B R' N Z' j).g l q t := by
    unfold Layer.Def46r.FtO_advectBg
    have s0 := Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _
        (hrf fun t x ↦ pd 0 (B.PMOm M t) x) _ _
      (hvM _ _ hjLo hjgo 0).1 (hvM _ _ hjLo hjgo 0).2
    have s1 := Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _
        (hrf fun t x ↦ pd 1 (B.PMOm M t) x) _ _
      (hvM _ _ hjLo hjgo 1).1 (hvM _ _ hjLo hjgo 1).2
    have s2 := Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _
        (hrf fun t x ↦ -B.PMOmOverR M t x) _ _
      (hvM _ _ hjLo hjgo 1).1 (hvM _ _ hjLo hjgo 1).2
    have a := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ s0.1 s0.2 s1.1 s1.2
    exact Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ a.1 a.2 s2.1 s2.2
  have h_FtO_advTaylor : (Layer.Def46r.FtO_advTaylor B R N Z j).L =
      (Layer.Def46r.FtO_advTaylor B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtO_advTaylor B R N Z j).g l q t =
          (Layer.Def46r.FtO_advTaylor B R' N Z' j).g l q t := by
    unfold Layer.Def46r.FtO_advTaylor
    have n := Tower.layer_congr_of_isKinOn_auxC_neg J _ _ h_FtO_Hline.1 h_FtO_Hline.2
    exact Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ h_FtO_advectBg.1 h_FtO_advectBg.2 n.1 n.2
  have h_FtO_transport : (Layer.Def46r.FtO_transport B R N Z j).L =
      (Layer.Def46r.FtO_transport B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtO_transport B R N Z j).g l q t =
          (Layer.Def46r.FtO_transport B R' N Z' j).g l q t := by
    unfold Layer.Def46r.FtO_transport
    have g0 := Tower.layer_congr_of_isKinOn_auxC_presGradCoeff J 0 _ _ hjo.1 hjo.2
    have g1 := Tower.layer_congr_of_isKinOn_auxC_presGradCoeff J 1 _ _ hjo.1 hjo.2
    have s0 := Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _ (hrf fun t x ↦
        B.PMU M t x 0 - B.PMU 1 t x 0) _ _ g0.1 g0.2
    have s1 := Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _ (hrf fun t x ↦
        B.PMU M t x 1 - B.PMU 1 t x 1) _ _ g1.1 g1.2
    exact Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ s0.1 s0.2 s1.1 s1.2
  have h_FtO_stretchV : (Layer.Def46r.FtO_stretchV B R N Z j).L =
      (Layer.Def46r.FtO_stretchV B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtO_stretchV B R N Z j).g l q t =
          (Layer.Def46r.FtO_stretchV B R' N Z' j).g l q t := by
    unfold Layer.Def46r.FtO_stretchV
    exact Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _ (hrf _) _ _ hjo.1 hjo.2
  have h_FtO_torqueJet : (Layer.Def46r.FtO_torqueJet B R N Z j).L =
      (Layer.Def46r.FtO_torqueJet B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtO_torqueJet B R N Z j).g l q t =
          (Layer.Def46r.FtO_torqueJet B R' N Z' j).g l q t := by
    exact ⟨by simp [Layer.Def46r.FtO_torqueJet, hjL], fun t ht l s ↦ by
      funext x; simp [Layer.Def46r.FtO_torqueJet, hjg t ht, hX t ht]⟩
  have h_FtO_torqueCurv : (Layer.Def46r.FtO_torqueCurv B R N Z j).L =
      (Layer.Def46r.FtO_torqueCurv B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtO_torqueCurv B R N Z j).g l q t =
          (Layer.Def46r.FtO_torqueCurv B R' N Z' j).g l q t := by
    exact ⟨by simp [Layer.Def46r.FtO_torqueCurv, hjL], fun t ht l s ↦ by
      funext x; simp [Layer.Def46r.FtO_torqueCurv, hjg t ht, hX t ht]⟩
  have h_FtO_torqueEnv : (Layer.Def46r.FtO_torqueEnv B R N Z j).L =
      (Layer.Def46r.FtO_torqueEnv B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtO_torqueEnv B R N Z j).g l q t =
          (Layer.Def46r.FtO_torqueEnv B R' N Z' j).g l q t := by
    exact ⟨by simp [Layer.Def46r.FtO_torqueEnv, hjL], fun t ht l s ↦ by
      funext x; simp [Layer.Def46r.FtO_torqueEnv, hjg t ht]⟩
  have h_FtO_gzNodal : (Layer.Def46r.FtO_gzNodal B R N Z j).L =
      (Layer.Def46r.FtO_gzNodal B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtO_gzNodal B R N Z j).g l q t =
          (Layer.Def46r.FtO_gzNodal B R' N Z' j).g l q t := by
    unfold Layer.Def46r.FtO_gzNodal
    exact Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _ (hrf _) _ _ hjL hjg
  have h_FtO_gzTaylor : (Layer.Def46r.FtO_gzTaylor B R N Z j).L =
      (Layer.Def46r.FtO_gzTaylor B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtO_gzTaylor B R N Z j).g l q t =
          (Layer.Def46r.FtO_gzTaylor B R' N Z' j).g l q t := by
    unfold Layer.Def46r.FtO_gzTaylor
    exact Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _ (hrf _) _ _ hjL hjg
  have h_FtO_bilinear : (Layer.Def46r.FtO_bilinear B R N Z j).L =
      (Layer.Def46r.FtO_bilinear B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtO_bilinear B R N Z j).g l q t =
          (Layer.Def46r.FtO_bilinear B R' N Z' j).g l q t := by
    unfold Layer.Def46r.FtO_bilinear
    have a := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ hsp.1.1 hsp.1.2 hsj.1.1 hsj.1.2
    have m := Tower.layer_congr_of_isKinOn_auxC_mul J _ _ _ _ hjL hjg a.1 a.2
    have p := hpG _ _ m.1 m.2 0
    have s := Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _
        (hrf fun t x ↦ -B.PMinvR3 M t x) _ _ p.1 p.2
    exact Tower.layer_congr_of_isKinOn_auxC_Ppos J _ _ s.1 s.2
  have h_FtOTrig : (Layer.Def46r.FtOTrig B R N Z j).L = (Layer.Def46r.FtOTrig B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.FtOTrig B R N Z j).g l q t =
          (Layer.Def46r.FtOTrig B R' N Z' j).g l q t := by
    unfold Layer.Def46r.FtOTrig
    have a1 := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ h_FtO_quad.1 h_FtO_quad.2
        h_FtO_stretchQuad.1 h_FtO_stretchQuad.2
    have a2 := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ a1.1 a1.2 h_FtO_Hline.1 h_FtO_Hline.2
    have a3 := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ a2.1 a2.2 h_FtO_advTaylor.1
        h_FtO_advTaylor.2
    have a4 := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ a3.1 a3.2 h_FtO_transport.1
        h_FtO_transport.2
    have a5 := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ a4.1 a4.2 h_FtO_stretchV.1
        h_FtO_stretchV.2
    have a6 := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ a5.1 a5.2 h_FtO_torqueJet.1
        h_FtO_torqueJet.2
    have a7 := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ a6.1 a6.2 h_FtO_torqueCurv.1
        h_FtO_torqueCurv.2
    have a8 := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ a7.1 a7.2 h_FtO_torqueEnv.1
        h_FtO_torqueEnv.2
    have a9 := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ a8.1 a8.2 h_FtO_gzNodal.1
        h_FtO_gzNodal.2
    have a10 := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ a9.1 a9.2 h_FtO_gzTaylor.1
        h_FtO_gzTaylor.2
    exact Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ a10.1 a10.2 h_FtO_bilinear.1
        h_FtO_bilinear.2
  have hOm := Tower.layer_congr_of_isKinOn_auxC_trigToOm J _ _ h_FtOTrig.1 h_FtOTrig.2
  unfold Layer.Def46r.Ft
  exact ⟨h_FtG, hOm⟩

/-- The solution operator of the layer equation gives the same coefficients on `J` for two recipes
and two data that agree there. -/
private theorem layerR_congr_of_isKinOnRing_aux_solOp {κ : ℝ} {M : ℕ} {g' : RingGeom}
    {B : Layer.NodeBackground g'} (J : Set ℝ)
    (R R' : Layer.NodeRecipeKin κ M B) (N : ℝ)
    (hPhi : ∀ s ∈ J, ∀ t ∈ J, R'.Phi t s = R.Phi t s)
    (hRhat : ∀ s ∈ J, ∀ t ∈ J, R'.Rhat t s = R.Rhat t s)
    (H H' : Layer.Pres2) (s : ℝ) (hs : s ∈ J)
    (hH : (H.th.L = H'.th.L ∧ ∀ t ∈ J, ∀ l q, H.th.g l q t = H'.th.g l q t) ∧
      (H.om.L = H'.om.L ∧ ∀ t ∈ J, ∀ l q, H.om.g l q t = H'.om.g l q t)) :
    (((Layer.solOp R N s H).th.L = (Layer.solOp R' N s H').th.L ∧
      ∀ t ∈ J, ∀ l q, (Layer.solOp R N s H).th.g l q t = (Layer.solOp R' N s H').th.g l q t) ∧
      ((Layer.solOp R N s H).om.L = (Layer.solOp R' N s H').om.L ∧
        ∀ t ∈ J, ∀ l q, (Layer.solOp R N s H).om.g l q t =
          (Layer.solOp R' N s H').om.g l q t)) := by
  obtain ⟨⟨hL, hg⟩, ⟨hLo, hgo⟩⟩ := hH
  refine ⟨⟨by simp [Layer.solOp, hL, hLo], fun t ht l q ↦ ?_⟩,
      ⟨by simp [Layer.solOp, hL, hLo], fun t ht l q ↦ ?_⟩⟩ <;>
  · funext x
    simp [Layer.solOp, Layer.solOpPair, Analysis.Pres.coef, Layer.NodeRecipeKin.backLabel,
        hPhi t ht s hs,
        hRhat s hs t ht, hL,
      hLo, hg s hs, hgo s hs]

/-- The Duhamel term of two recipes with the same amplitude propagator, from data that agree, has
the same coefficients on the window. -/
private theorem layerR_congr_of_isKinOnRing_aux_duhamel {κ : ℝ} {M : ℕ} {g' : RingGeom}
    {B : Layer.NodeBackground g'} (t₁ : ℝ)
    (R R' : Layer.NodeRecipeKin κ M B) (N : ℝ)
    (hPhi : ∀ s ∈ Icc B.tIn t₁, ∀ t ∈ Icc B.tIn t₁, R'.Phi t s = R.Phi t s)
    (hRhat : ∀ s ∈ Icc B.tIn t₁, ∀ t ∈ Icc B.tIn t₁, R'.Rhat t s = R.Rhat t s) (H H' : Layer.Pres2)
    (hH : (H.th.L = H'.th.L ∧ ∀ t ∈ Icc B.tIn t₁, ∀ l q, H.th.g l q t = H'.th.g l q t) ∧
      (H.om.L = H'.om.L ∧ ∀ t ∈ Icc B.tIn t₁, ∀ l q, H.om.g l q t = H'.om.g l q t)) :
    (((Layer.duhamel R N H).th.L = (Layer.duhamel R' N H').th.L ∧ ∀ t ∈ Icc B.tIn t₁, ∀ l q,
      (Layer.duhamel R N H).th.g l q t = (Layer.duhamel R' N H').th.g l q t) ∧
      ((Layer.duhamel R N H).om.L = (Layer.duhamel R' N H').om.L ∧ ∀ t ∈ Icc B.tIn t₁, ∀ l q,
        (Layer.duhamel R N H).om.g l q t = (Layer.duhamel R' N H').om.g l q t)) := by
  have hsol : ∀ s ∈ Icc B.tIn t₁, ∀ t ∈ Icc B.tIn t₁, ∀ l q,
      (Layer.solOp R N s H).th.g l q t = (Layer.solOp R' N s H').th.g l q t ∧
      (Layer.solOp R N s H).om.g l q t = (Layer.solOp R' N s H').om.g l q t := fun s hs t ht l q ↦
    ⟨(layerR_congr_of_isKinOnRing_aux_solOp (Icc B.tIn t₁) R R' N hPhi hRhat H H' s hs hH).1.2
      t ht l q,
      (layerR_congr_of_isKinOnRing_aux_solOp (Icc B.tIn t₁) R R' N hPhi hRhat H H' s hs hH).2.2
        t ht l q⟩
  refine ⟨⟨by simp [Layer.duhamel, hH.1.1, hH.2.1], fun t ht l q ↦ ?_⟩,
    ⟨by simp [Layer.duhamel, hH.1.1, hH.2.1], fun t ht l q ↦ ?_⟩⟩
  · funext x
    change (∫ s in B.tIn..t, (Layer.solOp R N s H).th.g l q t x) = ∫ s in B.tIn..t,
        (Layer.solOp R' N s H').th.g l q t x
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact congrFun (hsol s ⟨hs.1, hs.2.trans ht.2⟩ t ht l q).1 x
  · funext x
    change (∫ s in B.tIn..t, (Layer.solOp R N s H).om.g l q t x) = ∫ s in B.tIn..t,
        (Layer.solOp R' N s H').om.g l q t x
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact congrFun (hsol s ⟨hs.1, hs.2.trans ht.2⟩ t ht l q).2 x

/-- Two recipes with the same phase jets and amplitude propagator on the window produce the same
layer pieces. -/
private theorem layerR_congr_of_isKinOnRing_aux_pieces {κ : ℝ} (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {g' : RingGeom} {B : Layer.NodeBackground g'} (t₁ : ℝ)
    (R R' : Layer.NodeRecipeKin κ p.M B) (hXt : ∀ t ∈ Icc B.tIn t₁, R'.Xt t = R.Xt t)
    (hPhi : ∀ s ∈ Icc B.tIn t₁, ∀ t ∈ Icc B.tIn t₁, R'.Phi t s = R.Phi t s)
    (hRhat : ∀ s ∈ Icc B.tIn t₁, ∀ t ∈ Icc B.tIn t₁, R'.Rhat t s = R.Rhat t s) (Nprev : ℝ) :
    ∀ j i, (((Layer.pieceFam Pr p R Nprev j i).th.L = (Layer.pieceFam Pr p R' Nprev j i).th.L ∧
      ∀ t ∈ Icc B.tIn t₁, ∀ l q, (Layer.pieceFam Pr p R Nprev j i).th.g l q t =
      (Layer.pieceFam Pr p R' Nprev j i).th.g l q t) ∧
      ((Layer.pieceFam Pr p R Nprev j i).om.L = (Layer.pieceFam Pr p R' Nprev j i).om.L ∧
        ∀ t ∈ Icc B.tIn t₁, ∀ l q, (Layer.pieceFam Pr p R Nprev j i).om.g l q t =
        (Layer.pieceFam Pr p R' Nprev j i).om.g l q t)) := by
  have hX : ∀ t ∈ Icc B.tIn t₁, R'.X t = R.X t := fun t ht ↦ by
    funext x; unfold Layer.NodeRecipeKin.X; rw [hXt t ht]
  have hxi : ∀ N, ∀ t ∈ Icc B.tIn t₁, R'.xi N t = R.xi N t := fun N t ht ↦ by
    unfold Layer.NodeRecipeKin.xi Layer.NodeRecipeKin.xiN Layer.xiN; rw [hXt t ht]
  have hzero :
      (((Layer.Pres2.zero).th.L = (Layer.Pres2.zero).th.L ∧ ∀ t ∈ Icc B.tIn t₁, ∀ l q,
        (Layer.Pres2.zero).th.g l q t = (Layer.Pres2.zero).th.g l q t) ∧
      ((Layer.Pres2.zero).om.L = (Layer.Pres2.zero).om.L ∧ ∀ t ∈ Icc B.tIn t₁, ∀ l q,
        (Layer.Pres2.zero).om.g l q t = (Layer.Pres2.zero).om.g l q t)) :=
    ⟨⟨rfl, fun _ _ _ _ ↦ rfl⟩, ⟨rfl, fun _ _ _ _ ↦ rfl⟩⟩
  intro j
  induction j with
  | zero => intro _; exact hzero
  | succ j ih =>
    intro i
    simp only [Layer.pieceFam]
    split_ifs with h1 h2 h3
    · exact ih i
    · subst h3
      by_cases ht₁ : B.tIn ≤ t₁
      · have hseed :
            (((Layer.seedMode Pr p).th.L = (Layer.seedMode Pr p).th.L ∧ ∀ t ∈ Icc B.tIn t₁, ∀ l q,
              (Layer.seedMode Pr p).th.g l q t = (Layer.seedMode Pr p).th.g l q t) ∧
      ((Layer.seedMode Pr p).om.L = (Layer.seedMode Pr p).om.L ∧ ∀ t ∈ Icc B.tIn t₁, ∀ l q,
            (Layer.seedMode Pr p).om.g l q t = (Layer.seedMode Pr p).om.g l q t)) :=
          ⟨⟨rfl, fun _ _ _ _ ↦ rfl⟩, ⟨rfl, fun _ _ _ _ ↦ rfl⟩⟩
        have hs := layerR_congr_of_isKinOnRing_aux_solOp (Icc B.tIn t₁) R R' p.N hPhi hRhat _ _
            B.tIn ⟨le_rfl, ht₁⟩ hseed
        have hramp : ∀ t ∈ Icc B.tIn t₁, (fun _ : R2 ↦ Layer.ramp Pr B Nprev t) = fun _ : R2 ↦
            Layer.ramp Pr B Nprev t :=
          fun _ _ ↦ rfl
        unfold Layer.mainPiece Layer.Pres2.smulTime
        exact ⟨Tower.layer_congr_of_isKinOn_auxC_smulFun (Icc B.tIn t₁) _ _ hramp _ _ hs.1.1
            (fun t ht l q ↦ hs.1.2 t ht l q),
          Tower.layer_congr_of_isKinOn_auxC_smulFun (Icc B.tIn t₁) _ _ hramp _ _ hs.2.1
            (fun t ht l q ↦ hs.2.2 t ht l q)⟩
      · have hem : ∀ t, t ∉ Icc B.tIn t₁ := fun t ht ↦ ht₁ (ht.1.trans ht.2)
        refine ⟨⟨?_, fun t ht ↦ (hem t ht).elim⟩, ⟨?_, fun t ht ↦ (hem t ht).elim⟩⟩ <;>
          simp [Layer.mainPiece, Layer.Pres2.smulTime, Analysis.Pres.smulFun, Layer.solOp]
    · have hF := layerR_congr_of_isKinOnRing_aux_Ft (Icc B.tIn t₁) R R' p.N _ _ j hX (hxi p.N) ih
      have hnegF :
          (((Layer.Pres2.neg (Layer.Def46r.Ft B R p.N (Layer.pieceFam Pr p R Nprev j) j)).th.L =
          (Layer.Pres2.neg (Layer.Def46r.Ft B R' p.N (Layer.pieceFam Pr p R' Nprev j) j)).th.L ∧
          ∀ t ∈ Icc B.tIn t₁, ∀ l q,
          (Layer.Pres2.neg (Layer.Def46r.Ft B R p.N (Layer.pieceFam Pr p R Nprev j) j)).th.g l q t =
          (Layer.Pres2.neg (Layer.Def46r.Ft B R' p.N (Layer.pieceFam Pr p R' Nprev j) j)).th.g
            l q t) ∧
      ((Layer.Pres2.neg (Layer.Def46r.Ft B R p.N (Layer.pieceFam Pr p R Nprev j) j)).om.L =
          (Layer.Pres2.neg (Layer.Def46r.Ft B R' p.N (Layer.pieceFam Pr p R' Nprev j) j)).om.L ∧
          ∀ t ∈ Icc B.tIn t₁, ∀ l q,
          (Layer.Pres2.neg (Layer.Def46r.Ft B R p.N (Layer.pieceFam Pr p R Nprev j) j)).om.g l q t =
          (Layer.Pres2.neg (Layer.Def46r.Ft B R' p.N (Layer.pieceFam Pr p R' Nprev j) j)).om.g l q
          t)) := by
        unfold Layer.Pres2.neg
        exact ⟨Tower.layer_congr_of_isKinOn_auxC_neg _ _ _ hF.1.1 hF.1.2,
            Tower.layer_congr_of_isKinOn_auxC_neg _ _ _ hF.2.1 hF.2.2⟩
      unfold Layer.Def46r.nextPiece
      exact layerR_congr_of_isKinOnRing_aux_duhamel t₁ R R' p.N hPhi hRhat _ _ hnegF
    · exact hzero

/-- The velocity function of a presentation is the same for two recipes with the same phase at
`t`. -/
private theorem layerR_congr_of_isKinOnRing_aux_fvMfun {κ : ℝ} {M : ℕ} {g' : RingGeom}
    {B : Layer.NodeBackground g'} (R R' : Layer.NodeRecipeKin κ M B) (N : ℝ)
    (P P' : Analysis.Pres) (t : ℝ) (hX : R'.X t = R.X t) (hL : P.L = P'.L)
    (hg : ∀ l q, P.g l q t = P'.g l q t) :
    Layer.Def46r.vMfun B R N P t = Layer.Def46r.vMfun B R' N P' t := by
  funext x
  unfold Layer.Def46r.vMfun
  rw [hL, hX]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hg l q]

/-- The forcing functions `FgG`, `FgO` of two recipes with the same phase and agreeing presentations
coincide on `J`. -/
private theorem layerR_congr_of_isKinOnRing_aux_fFg {κ : ℝ} {M : ℕ} {g' : RingGeom}
    {B : Layer.NodeBackground g'} (Kop : (R2 → ℝ) → R2 → R2) (J : Set ℝ)
    (R R' : Layer.NodeRecipeKin κ M B) (N : ℝ) (Z Z' : ℕ → Layer.Pres2) (j : ℕ)
    (hX : ∀ t ∈ J, R'.X t = R.X t)
    (hZ : ∀ i, (((Z i).th.L = (Z' i).th.L ∧ ∀ t ∈ J, ∀ l q, (Z i).th.g l q t = (Z' i).th.g l q t) ∧
      ((Z i).om.L = (Z' i).om.L ∧ ∀ t ∈ J, ∀ l q, (Z i).om.g l q t = (Z' i).om.g l q t))) :
    ∀ t ∈ J, ∀ x, Layer.Def46r.FgG B Kop R N Z j t x = Layer.Def46r.FgG B Kop R' N Z' j t x ∧
      Layer.Def46r.FgO B Kop R N Z j t x = Layer.Def46r.FgO B Kop R' N Z' j t x := by
  intro t ht x
  have hS := Tower.sumTo_congr_on J Z Z' hZ
  obtain ⟨⟨hjL, hjg⟩, ⟨hjLo, hjgo⟩⟩ := hZ j
  obtain ⟨⟨hsL, hsg⟩, ⟨hsLo, hsgo⟩⟩ := hS j
  obtain ⟨⟨hpL, hpg⟩, ⟨hpLo, hpgo⟩⟩ := hS (j - 1)
  have hXt : R'.X t = R.X t := hX t ht
  have hvEx : ∀ (P P' : Layer.Pres2), P.om.L = P'.om.L → (∀ l q, P.om.g l q t = P'.om.g l q t) →
      Layer.Def46r.vEx B Kop R N P t = Layer.Def46r.vEx B Kop R' N P' t := fun P P' hL hg ↦ by
    unfold Layer.Def46r.vEx; rw [Tower.layer_congr_of_isKinOn_aux_frealOm R.X
        R'.X N P P' t hXt hL hg]
  have hvMf : ∀ (P P' : Layer.Pres2), P.om.L = P'.om.L → (∀ l q, P.om.g l q t = P'.om.g l q t) →
      Layer.Def46r.vMf B R N P t = Layer.Def46r.vMf B R' N P' t := fun P P' hL hg ↦ by
    unfold Layer.Def46r.vMf; exact layerR_congr_of_isKinOnRing_aux_fvMfun R R' N P.om
        P'.om t hXt hL hg
  have hEj := hvEx (Z j) (Z' j) hjLo (hjgo t ht)
  have hMj := hvMf (Z j) (Z' j) hjLo (hjgo t ht)
  have hEp := hvEx _ _ hpLo (hpgo t ht)
  have hMp := hvMf _ _ hpLo (hpgo t ht)
  have hTj := Tower.layer_congr_of_isKinOn_aux_frealTh R.X R'.X N (Z j) (Z' j) t hXt hjL (hjg t ht)
  have hTs := Tower.layer_congr_of_isKinOn_aux_frealTh R.X R'.X N _ _ t hXt hsL (hsg t ht)
  have hTp := Tower.layer_congr_of_isKinOn_aux_frealTh R.X R'.X N _ _ t hXt hpL (hpg t ht)
  have hOj := Tower.layer_congr_of_isKinOn_aux_frealOm R.X R'.X N (Z j) (Z' j) t hXt
      hjLo (hjgo t ht)
  have hOs := Tower.layer_congr_of_isKinOn_aux_frealOm R.X R'.X N _ _ t hXt hsLo (hsgo t ht)
  have hRX : R'.RX t = R.RX t := by funext y; unfold Layer.NodeRecipeKin.RX; rw [hXt]
  have hvM : ∀ (P P' : Analysis.Pres), P.L = P'.L →
      (∀ t ∈ J, ∀ l q, P.g l q t = P'.g l q t) → ∀ m : Fin 2,
      (Layer.vMpres g' B.xc M R.X N P m).L = (Layer.vMpres g' B.xc M R'.X N P' m).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.vMpres g' B.xc M R.X N P m).g l q t =
          (Layer.vMpres g' B.xc M R'.X N P' m).g l q t :=
    fun P P' hL hg m ↦ layerR_congr_of_isKinOnRing_aux_vMpres J g' B.xc M R.X R'.X N m P P' hX hL hg
  have hpG : ∀ (P P' : Analysis.Pres), P.L = P'.L →
      (∀ t ∈ J, ∀ l q, P.g l q t = P'.g l q t) → ∀ i : Fin 2,
      (Layer.presGrad R.X N i P).L = (Layer.presGrad R'.X N i P').L ∧
        ∀ t ∈ J, ∀ l q, (Layer.presGrad R.X N i P).g l q t = (Layer.presGrad R'.X N i P').g l q t :=
    fun P P' hL hg i ↦ Tower.layer_congr_of_isKinOn_aux_presGrad J R.X R'.X N i P P' hX hL hg
  have hoS := Tower.layer_congr_of_isKinOn_auxC_omToTrig J _ _ hsLo hsgo
  have hoj := Tower.layer_congr_of_isKinOn_auxC_omToTrig J _ _ hjLo hjgo
  have hqG : (Layer.Def46r.quadG B R N Z j).L = (Layer.Def46r.quadG B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.quadG B R N Z j).g l q t =
          (Layer.Def46r.quadG B R' N Z' j).g l q t := by
    unfold Layer.Def46r.quadG
    have d1 := Tower.layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (hvM _ _ hjLo hjgo m).1)
        (fun m ↦ (hvM _ _ hjLo hjgo m).2)
      (fun m ↦ (hpG _ _ hsL hsg m).1) (fun m ↦ (hpG _ _ hsL hsg m).2)
    have d2 := Tower.layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (hvM _ _ hpLo hpgo m).1)
        (fun m ↦ (hvM _ _ hpLo hpgo m).2)
      (fun m ↦ (hpG _ _ hjL hjg m).1) (fun m ↦ (hpG _ _ hjL hjg m).2)
    exact Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ d1.1 d1.2 d2.1 d2.2
  have hqO : (Layer.Def46r.quadO B R N Z j).L = (Layer.Def46r.quadO B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.quadO B R N Z j).g l q t =
          (Layer.Def46r.quadO B R' N Z' j).g l q t := by
    unfold Layer.Def46r.quadO
    have d1 := Tower.layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (hvM _ _ hjLo hjgo m).1)
        (fun m ↦ (hvM _ _ hjLo hjgo m).2)
      (fun m ↦ (hpG _ _ hoS.1 hoS.2 m).1) (fun m ↦ (hpG _ _ hoS.1 hoS.2 m).2)
    have d2 := Tower.layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (hvM _ _ hpLo hpgo m).1)
        (fun m ↦ (hvM _ _ hpLo hpgo m).2)
      (fun m ↦ (hpG _ _ hoj.1 hoj.2 m).1) (fun m ↦ (hpG _ _ hoj.1 hoj.2 m).2)
    exact Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ d1.1 d1.2 d2.1 d2.2
  have hsq : (Layer.Def46r.stretchQuadO B R N Z j).L = (Layer.Def46r.stretchQuadO B R' N Z' j).L ∧
        ∀ t ∈ J, ∀ l q, (Layer.Def46r.stretchQuadO B R N Z j).g l q t =
          (Layer.Def46r.stretchQuadO B R' N Z' j).g l q t := by
    unfold Layer.Def46r.stretchQuadO
    have m1 := Tower.layer_congr_of_isKinOn_auxC_mul J _ _ _ _ (hvM _ _ hjLo hjgo 1).1
        (hvM _ _ hjLo hjgo 1).2 hoS.1 hoS.2
    have m2 := Tower.layer_congr_of_isKinOn_auxC_mul J _ _ _ _ (hvM _ _ hpLo hpgo 1).1
        (hvM _ _ hpLo hpgo 1).2 hoj.1 hoj.2
    have a := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ m1.1 m1.2 m2.1 m2.2
    exact Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _ (fun _ _ ↦ rfl) _ _ a.1 a.2
  have hbl :
      (Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 M t x)
        (Layer.presGrad R.X N 0 (Analysis.Pres.mul (Z j).th
          (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th)))).L =
      (Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 M t x)
        (Layer.presGrad R'.X N 0 (Analysis.Pres.mul (Z' j).th
          (Analysis.Pres.add (sumTo Z' (j - 1)).th (sumTo Z' j).th)))).L ∧
        ∀ t ∈ J, ∀ l q,
          (Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 M t x)
            (Layer.presGrad R.X N 0 (Analysis.Pres.mul (Z j).th
              (Analysis.Pres.add (sumTo Z (j - 1)).th
                (sumTo Z j).th)))).g l q t =
          (Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 M t x)
            (Layer.presGrad R'.X N 0 (Analysis.Pres.mul (Z' j).th
              (Analysis.Pres.add (sumTo Z' (j - 1)).th
                (sumTo Z' j).th)))).g l
          q t := by
    have a := Tower.layer_congr_of_isKinOn_auxC_add J _ _ _ _ hpL hpg hsL hsg
    have m := Tower.layer_congr_of_isKinOn_auxC_mul J _ _ _ _ hjL hjg a.1 a.2
    have p := hpG _ _ m.1 m.2 0
    exact Tower.layer_congr_of_isKinOn_auxC_smulFun J _ _ (fun _ _ ↦ rfl) _ _ p.1 p.2
  constructor
  · have e1 : Layer.Def46r.FgG_quad B R N Z j t x = Layer.Def46r.FgG_quad B R' N Z' j t x := by
      unfold Layer.Def46r.FgG_quad Analysis.Pres.P0; exact congrFun (hqG.2 t ht 0 1) x
    have e2 : Layer.Def46r.FgG_leakSelf B Kop R N Z j t x =
        Layer.Def46r.FgG_leakSelf B Kop R' N Z' j t x := by
      unfold Layer.Def46r.FgG_leakSelf; rw [hEj, hMj, hTs]
    have e3 : Layer.Def46r.FgG_leakOlder B Kop R N Z j t x =
        Layer.Def46r.FgG_leakOlder B Kop R' N Z' j t x := by
      unfold Layer.Def46r.FgG_leakOlder; rw [hEp, hMp, hTj]
    have e4 : Layer.Def46r.FgG_brace B Kop R N Z j t x =
        Layer.Def46r.FgG_brace B Kop R' N Z' j t x := by
      unfold Layer.Def46r.FgG_brace; rw [hEj, hMj]
    have e5 : Layer.Def46r.FgG_transport B R N Z j t x =
        Layer.Def46r.FgG_transport B R' N Z' j t x := by
      unfold Layer.Def46r.FgG_transport; rw [hTj]
    have e6 : Layer.Def46r.FgG_RX B R N Z j t x = Layer.Def46r.FgG_RX B R' N Z' j t x := by
      unfold Layer.Def46r.FgG_RX Layer.Pres2.phase; rw [hjL, hRX, hXt]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hjg t ht l q]
    unfold Layer.Def46r.FgG; rw [e1, e2, e3, e4, e5, e6]
  · have e1 : Layer.Def46r.FgO_quad B R N Z j t x = Layer.Def46r.FgO_quad B R' N Z' j t x := by
      unfold Layer.Def46r.FgO_quad Analysis.Pres.P0; rw [congrFun (hqO.2 t ht 0 1) x,
          congrFun (hsq.2 t ht 0 1) x]
    have e2 : Layer.Def46r.FgO_bilinearZero B R N Z j t x =
        Layer.Def46r.FgO_bilinearZero B R' N Z' j t x := by
      unfold Layer.Def46r.FgO_bilinearZero Analysis.Pres.P0; exact congrFun (hbl.2 t ht 0 1) x
    have e3 : Layer.Def46r.FgO_leakSelf B Kop R N Z j t x =
        Layer.Def46r.FgO_leakSelf B Kop R' N Z' j t x := by
      unfold Layer.Def46r.FgO_leakSelf; rw [hEj, hMj, hOs]
    have e4 : Layer.Def46r.FgO_leakOlder B Kop R N Z j t x =
        Layer.Def46r.FgO_leakOlder B Kop R' N Z' j t x := by
      unfold Layer.Def46r.FgO_leakOlder; rw [hEp, hMp, hOj]
    have e5 : Layer.Def46r.FgO_brace B Kop R N Z j t x =
        Layer.Def46r.FgO_brace B Kop R' N Z' j t x := by
      unfold Layer.Def46r.FgO_brace; rw [hEj, hMj]
    have e6 : Layer.Def46r.FgO_transport B R N Z j t x =
        Layer.Def46r.FgO_transport B R' N Z' j t x := by
      unfold Layer.Def46r.FgO_transport; rw [hOj]
    have e7 : Layer.Def46r.FgO_torqueRem B R N Z j t x =
        Layer.Def46r.FgO_torqueRem B R' N Z' j t x := by
      unfold Layer.Def46r.FgO_torqueRem; rw [hTj, hTp, hTs]
    have e8 : Layer.Def46r.FgO_stretchRem B R N Z j t x =
        Layer.Def46r.FgO_stretchRem B R' N Z' j t x := by
      unfold Layer.Def46r.FgO_stretchRem; rw [hMj, hMp, hOs, hOj]
    have e9 : Layer.Def46r.FgO_RX B R N Z j t x = Layer.Def46r.FgO_RX B R' N Z' j t x := by
      unfold Layer.Def46r.FgO_RX Layer.Pres2.phase; rw [hjLo, hRX, hXt]
      congr 1
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hjgo t ht l q]
    unfold Layer.Def46r.FgO; rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]

/-- Two recipes with the same phase jets and amplitude propagator produce the same swirl layer,
vorticity pieces, corrector coefficient, vorticity layer and velocity layer on the window. -/
private theorem layerR_congr_of_isKinOnRing_aux_fields {κ : ℝ} (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {g' : RingGeom}
    {B : Layer.NodeBackground g'} (t₁ : ℝ) (χ₀ : R2 → ℝ)
    (R R' : Layer.NodeRecipeKin κ p.M B) (hXt : ∀ t ∈ Icc B.tIn t₁, R'.Xt t = R.Xt t)
    (hPhi : ∀ s ∈ Icc B.tIn t₁, ∀ t ∈ Icc B.tIn t₁, R'.Phi t s = R.Phi t s)
    (hRhat : ∀ s ∈ Icc B.tIn t₁, ∀ t ∈ Icc B.tIn t₁, R'.Rhat t s = R.Rhat t s) (Nprev : ℝ) :
    ∀ t ∈ Icc B.tIn t₁,
      (∀ x, Layer.gamLayer Pr p R Nprev t x = Layer.gamLayer Pr p R' Nprev t x) ∧
      Layer.omegaPiecesR Pr p R Nprev t = Layer.omegaPiecesR Pr p R' Nprev t ∧
      Layer.corrCoeffN Pr p R Nprev t = Layer.corrCoeffN Pr p R' Nprev t ∧
      Layer.omegaLayerR Pr p R Nprev χ₀ t = Layer.omegaLayerR Pr p R' Nprev χ₀ t ∧
      Layer.vLayer Kop Pr p R Nprev χ₀ t = Layer.vLayer Kop Pr p R' Nprev χ₀ t := by
  have hX : ∀ t ∈ Icc B.tIn t₁, R'.X t = R.X t := fun t ht ↦ by
    funext x; unfold Layer.NodeRecipeKin.X; rw [hXt t ht]
  have hP := layerR_congr_of_isKinOnRing_aux_pieces Pr p t₁ R R' hXt hPhi hRhat Nprev
  intro t ht
  have hθ : ∀ x, Layer.gamLayer Pr p R Nprev t x = Layer.gamLayer Pr p R' Nprev t x := by
    intro x
    unfold Layer.gamLayer Layer.gamUpTo Layer.piece
    exact Finset.sum_congr rfl fun j _ ↦
      congrFun (Tower.layer_congr_of_isKinOn_aux_frealTh R.X R'.X p.N _ _ t (hX t ht)
        (hP (j + 1) (j + 1)).1.1
        ((hP (j + 1) (j + 1)).1.2 t ht)) x
  have hω : Layer.omegaPiecesR Pr p R Nprev t = Layer.omegaPiecesR Pr p R' Nprev t := by
    funext x
    unfold Layer.omegaPiecesR Layer.omUpTo Layer.piece
    exact Finset.sum_congr rfl fun j _ ↦
      congrFun (Tower.layer_congr_of_isKinOn_aux_frealOm R.X R'.X p.N _ _ t (hX t ht)
        (hP (j + 1) (j + 1)).2.1
        ((hP (j + 1) (j + 1)).2.2 t ht)) x
  have hcR : Layer.corrCoeffR (Layer.omegaPiecesR Pr p R Nprev) t =
      Layer.corrCoeffR (Layer.omegaPiecesR Pr p R' Nprev) t := by
    unfold Layer.corrCoeffR; rw [hω]
  have hc : Layer.corrCoeffN Pr p R Nprev t = Layer.corrCoeffN Pr p R' Nprev t := by cas
  have hωL : Layer.omegaLayerR Pr p R Nprev χ₀ t = Layer.omegaLayerR Pr p R' Nprev χ₀ t := by
    funext x; unfold Layer.omegaLayerR Layer.omegaCorrected; rw [hcR, hω]
  refine ⟨hθ, hω, hc, hωL, ?_⟩
  unfold Layer.vLayer
  rw [hωL]

/-- Two recipes with the same phase jets and amplitude propagator produce the same layer forces. -/
private theorem layerR_congr_of_isKinOnRing_aux_forces {κ : ℝ} (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {g' : RingGeom}
    {B : Layer.NodeBackground g'} (χ₀ : R2 → ℝ)
    (R R' : Layer.NodeRecipeKin κ p.M B) (hXt : ∀ t ∈ Icc B.tIn B.τ, R'.Xt t = R.Xt t)
    (hPhi : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, R'.Phi t s = R.Phi t s)
    (hRhat : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, R'.Rhat t s = R.Rhat t s) (Nprev : ℝ) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ x,
      Layer.FlayerGam Kop Pr p R Nprev χ₀ t x = Layer.FlayerGam Kop Pr p R' Nprev χ₀ t x ∧
      Layer.FlayerOm Kop Pr p R Nprev χ₀ t x = Layer.FlayerOm Kop Pr p R' Nprev χ₀ t x := by
  intro t ht x
  have hX : ∀ t ∈ Icc B.tIn B.τ, R'.X t = R.X t := fun t ht ↦ funext fun y ↦ by
    change Analysis.Poly.eval (R'.Xt t) y = Analysis.Poly.eval (R.Xt t) y; rw [hXt t ht]
  have hxi : ∀ t ∈ Icc B.tIn B.τ, R'.xi p.N t = R.xi p.N t := fun t ht ↦ by
    unfold Layer.NodeRecipeKin.xi Layer.NodeRecipeKin.xiN Layer.xiN; rw [hXt t ht]
  have hP := layerR_congr_of_isKinOnRing_aux_pieces Pr p B.τ R R' hXt hPhi hRhat Nprev
  obtain ⟨hθ, hωp, hc, _, hu⟩ :=
    layerR_congr_of_isKinOnRing_aux_fields Kop Pr p B.τ χ₀ R R' hXt hPhi hRhat Nprev t ht
  have hFg : ∀ j, Layer.FgoodG Kop Pr p R Nprev j t x = Layer.FgoodG Kop Pr p R' Nprev j t x ∧
      Layer.FgoodO Kop Pr p R Nprev j t x = Layer.FgoodO Kop Pr p R' Nprev j t x := by
    intro j
    by_cases hj : j = 0
    · have hseed :
          (((Layer.seedMode Pr p).th.L = (Layer.seedMode Pr p).th.L ∧ ∀ t ∈ Icc B.tIn B.τ, ∀ l q,
            (Layer.seedMode Pr p).th.g l q t = (Layer.seedMode Pr p).th.g l q t) ∧
      ((Layer.seedMode Pr p).om.L = (Layer.seedMode Pr p).om.L ∧ ∀ t ∈ Icc B.tIn B.τ, ∀ l q,
          (Layer.seedMode Pr p).om.g l q t = (Layer.seedMode Pr p).om.g l q t)) :=
        ⟨⟨rfl, fun _ _ _ _ ↦ rfl⟩, ⟨rfl, fun _ _ _ _ ↦ rfl⟩⟩
      have hsol := layerR_congr_of_isKinOnRing_aux_solOp (Icc B.tIn B.τ) R R' p.N hPhi hRhat
          (Layer.seedMode Pr p) (Layer.seedMode Pr p) B.tIn
        ⟨le_rfl, ht.1.trans ht.2⟩ hseed
      have hins :
          (((Layer.insertionForce Pr p R Nprev).th.L = (Layer.insertionForce Pr p R' Nprev).th.L ∧
            ∀ t ∈ Icc B.tIn B.τ, ∀ l q, (Layer.insertionForce Pr p R Nprev).th.g l q t =
            (Layer.insertionForce Pr p R' Nprev).th.g l q t) ∧
      ((Layer.insertionForce Pr p R Nprev).om.L = (Layer.insertionForce Pr p R' Nprev).om.L ∧
          ∀ t ∈ Icc B.tIn B.τ, ∀ l q, (Layer.insertionForce Pr p R Nprev).om.g l q t =
          (Layer.insertionForce Pr p R' Nprev).om.g l q t)) := by
        unfold Layer.insertionForce Layer.Pres2.smulTime
        exact ⟨Tower.layer_congr_of_isKinOn_auxC_smulFun (Icc B.tIn B.τ) _ _ (fun _ _ ↦ rfl) _ _
            hsol.1.1 hsol.1.2,
          Tower.layer_congr_of_isKinOn_auxC_smulFun (Icc B.tIn B.τ) _ _ (fun _ _ ↦ rfl) _ _
            hsol.2.1 hsol.2.2⟩
      subst hj
      unfold Layer.FgoodG Layer.FgoodO
      simp only [ite_true]
      exact ⟨congrFun (Tower.layer_congr_of_isKinOn_aux_frealTh R.X R'.X p.N _ _ t (hX t ht)
          hins.1.1 (hins.1.2 t ht)) x,
        congrFun (Tower.layer_congr_of_isKinOn_aux_frealOm R.X R'.X p.N _ _ t (hX t ht)
          hins.2.1 (hins.2.2 t ht)) x⟩
    · unfold Layer.FgoodG Layer.FgoodO
      simp only [ite_eq_right hj]
      exact layerR_congr_of_isKinOnRing_aux_fFg Kop (Icc B.tIn B.τ) R R' p.N
          (Layer.pieceFam Pr p R Nprev j) (Layer.pieceFam Pr p R' Nprev j) j hX
        (hP j) t ht x
  have hFt : ∀ j, Layer.Pres2.realTh R.X p.N (Layer.Ftilde Pr p R Nprev j) t =
      Layer.Pres2.realTh R'.X p.N (Layer.Ftilde Pr p R' Nprev j) t ∧
      Layer.Pres2.realOm R.X p.N (Layer.Ftilde Pr p R Nprev j) t =
        Layer.Pres2.realOm R'.X p.N (Layer.Ftilde Pr p R' Nprev j) t := by
    intro j
    have h := layerR_congr_of_isKinOnRing_aux_Ft (Icc B.tIn B.τ) R R' p.N
        (Layer.pieceFam Pr p R Nprev j) (Layer.pieceFam Pr p R' Nprev j) j hX hxi (hP j)
    unfold Layer.Ftilde
    exact ⟨Tower.layer_congr_of_isKinOn_aux_frealTh R.X R'.X p.N _ _ t (hX t ht) h.1.1 (h.1.2 t ht),
      Tower.layer_congr_of_isKinOn_aux_frealOm R.X R'.X p.N _ _ t (hX t ht) h.2.1 (h.2.2 t ht)⟩
  have hTh : Layer.forceGamThrough Kop Pr p R Nprev p.M t x =
      Layer.forceGamThrough Kop Pr p R' Nprev p.M t x := by
    unfold Layer.forceGamThrough
    rw [(hFt p.M).1, Finset.sum_congr rfl (fun j _ ↦ (hFg j).1)]
  have hOm : Layer.forceOmThrough Kop Pr p R Nprev p.M t x =
      Layer.forceOmThrough Kop Pr p R' Nprev p.M t x := by
    unfold Layer.forceOmThrough
    rw [(hFt p.M).2, Finset.sum_congr rfl (fun j _ ↦ (hFg j).2)]
  have hθf : (fun y ↦ B.Th t y + Layer.gamLayer Pr p R Nprev t y) = fun y ↦
      B.Th t y + Layer.gamLayer Pr p R' Nprev t y :=
    funext fun y ↦ by rw [hθ y]
  have hωf : (fun y ↦ B.Om t y + Layer.omegaPiecesR Pr p R Nprev t y) =
      fun y ↦ B.Om t y + Layer.omegaPiecesR Pr p R' Nprev t y := by rw [hωp]
  have huf : (fun y ↦ B.U t y + Layer.vLayer Kop Pr p R Nprev χ₀ t y) =
      fun y ↦ B.U t y + Layer.vLayer Kop Pr p R' Nprev χ₀ t y := by rw [hu]
  have hcEra : EqOn (Layer.corrCoeffN Pr p R Nprev) (Layer.corrCoeffN Pr p R' Nprev)
      (Icc B.tIn t) :=
    fun s hs ↦
    (layerR_congr_of_isKinOnRing_aux_fields Kop Pr p B.τ χ₀ R R' hXt hPhi hRhat Nprev s
      ⟨hs.1, hs.2.trans ht.2⟩).2.2.1
  have hcG : Layer.corrResGam Kop Pr p R Nprev χ₀ t x =
      Layer.corrResGam Kop Pr p R' Nprev χ₀ t x := by
    unfold Layer.corrResGam; rw [hc, hθf]
  have hcO : Layer.corrResOm Kop Pr p R Nprev χ₀ t x =
      Layer.corrResOm Kop Pr p R' Nprev χ₀ t x := by
    unfold Layer.corrResOm
    rw [derivWithin_congr hcEra (hcEra ⟨ht.1, le_rfl⟩), hc, huf, hωf, hωp]
  exact ⟨by unfold Layer.FlayerGam; rw [hTh, hcG], by unfold Layer.FlayerOm; rw [hOm, hcO]⟩

/-- Equal conjugated propagators `R̃` give equal amplitude propagators `R̂`. -/
theorem layerR_congr_of_isKinOnRing_aux_Rhat {κ : ℝ} {M : ℕ} {g' : RingGeom}
    {B : Layer.NodeBackground g'} (R R' : Layer.NodeRecipeKin κ M B)
    (t s : ℝ) (h : R'.Rtil t s = R.Rtil t s) : R'.Rhat t s = R.Rhat t s := by
  apply ContinuousLinearMap.ext
  intro w
  have key := congrArg (fun L : R2 →L[ℝ] R2 ↦ L ((w 0) • e 0 + (Real.exp (-B.imu s) * w 1) • e 1)) h
  simp only [Layer.NodeRecipeKin.Rtil, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.smulRight_apply] at key
  have hv : (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ)
      ((w 0) • e 0 + (Real.exp (-B.imu s) * w 1) • e 1) • e 0 +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)
        ((w 0) • e 0 + (Real.exp (-B.imu s) * w 1) • e 1) •
        (Real.exp (B.imu s) • e 1) = w := by
    ext i
    fin_cases i
    · simp [e]
    · simp only [Fin.isValue, e, PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply,
          PiLp.single_eq_same, smul_eq_mul, mul_one, ne_eq, zero_ne_one, not_false_eq_true,
          PiLp.single_eq_of_ne, mul_zero, add_zero, one_ne_zero, zero_add, Fin.mk_one]
      rw [mul_right_comm, ← Real.exp_add]
      simp
  rw [hv] at key
  ext i
  fin_cases i
  · have h0 := congrArg (fun u : R2 ↦ u 0) key
    simpa [e] using h0
  · have h1 := congrArg (fun u : R2 ↦ u 1) key
    simpa [e, Real.exp_ne_zero] using h1

/-- Two recipes with the same phase jets and amplitude propagator give the same next rate `σ` and
the same shear amplitude `Ω`. -/
private theorem layerR_congr_of_isKinOnRing_aux_readings {κ : ℝ} {M : ℕ} {g' : RingGeom}
    {B : Layer.NodeBackground g'} (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R R' : Layer.NodeRecipeKin κ M B) (hXt : ∀ t ∈ Icc B.tIn B.τ, R'.Xt t = R.Xt t)
    (hRhat : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, R'.Rhat t s = R.Rhat t s) (Nprev : ℝ) :
    ∀ t ∈ Icc B.tIn B.τ,
      Layer.sigmaNext κ Pr p R Nprev t = Layer.sigmaNext κ Pr p R' Nprev t ∧
      R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t =
        R'.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t := by
  intro t ht
  have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, ht.1.trans ht.2⟩
  have hR := hRhat B.tIn htIn t ht
  constructor
  · unfold Layer.sigmaNext Layer.NodeRecipeKin.Agrad Layer.NodeRecipeKin.Theta
        Layer.NodeRecipeKin.growth
      Layer.NodeRecipeKin.xi Layer.NodeRecipeKin.xiN Layer.xiN
    rw [hR, hXt t ht]
  · unfold Layer.NodeRecipeKin.Omega Layer.NodeRecipeKin.whatD
    rw [hR]

/-- Two recipes with the tower kinematics give the same layer: the same swirl, vorticity, velocity
and forces, the same next rate and the same shear amplitude. -/
theorem layerR_congr_of_isKinOnRing {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (K : KOp)
    (T : Tower.TowerData g κc Pr) (m : ℕ)
    (τ Nprev : ℝ) (χ₀ : R2 → ℝ) (R R' : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ))
    (hR : T.IsKinOnRing m τ R) (hR' : T.IsKinOnRing m τ R') :
    ∀ t' ∈ Icc (T.pl.tIn m) τ, ∀ x,
      Layer.gamLayer Pr (T.pl.P m) R Nprev t' x = Layer.gamLayer Pr (T.pl.P m) R' Nprev t' x ∧
      Layer.omegaLayerR Pr (T.pl.P m) R Nprev χ₀ t' x =
        Layer.omegaLayerR Pr (T.pl.P m) R' Nprev χ₀ t' x ∧
      Layer.vLayer K Pr (T.pl.P m) R Nprev χ₀ t' x = Layer.vLayer K Pr (T.pl.P m) R' Nprev χ₀ t' x ∧
      Layer.FlayerGam K Pr (T.pl.P m) R Nprev χ₀ t' x =
        Layer.FlayerGam K Pr (T.pl.P m) R' Nprev χ₀ t' x ∧
      Layer.FlayerOm K Pr (T.pl.P m) R Nprev χ₀ t' x =
        Layer.FlayerOm K Pr (T.pl.P m) R' Nprev χ₀ t' x ∧
      (∀ T₁ ∈ Icc (T.pl.tIn m) τ, Layer.sigmaNext κc Pr (T.pl.P m) R Nprev T₁ =
        Layer.sigmaNext κc Pr (T.pl.P m) R' Nprev T₁) ∧
      R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ) Nprev) (T.pl.P m).thetaSeed t' =
        R'.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ) Nprev) (T.pl.P m).thetaSeed t' := by
  have hXt : ∀ t ∈ Icc (T.nbg m τ).tIn (T.nbg m τ).τ, R'.Xt t = R.Xt t := by
    intro t ht
    have hev : R'.X t = R.X t := by
      funext x; rw [hR'.X_eq t ht x, hR.X_eq t ht x]
    have h1 := Analysis.D3_1_jet_eval _ (R.Xt t)
    have h2 := Analysis.D3_1_jet_eval _ (R'.Xt t)
    have hX1 : Analysis.Poly.eval (R.Xt t) = R.X t := rfl
    have hX2 : Analysis.Poly.eval (R'.Xt t) = R'.X t := rfl
    rw [← h2, ← h1, hX1, hX2, hev]
  have hPhi : ∀ s ∈ Icc (T.nbg m τ).tIn (T.nbg m τ).τ, ∀ t ∈ Icc (T.nbg m τ).tIn (T.nbg m τ).τ,
      R'.Phi t s = R.Phi t s := fun s hs t ht ↦ by rw [hR'.Phi_eq s hs t ht, hR.Phi_eq s hs t ht]
  have hRhat : ∀ s ∈ Icc (T.nbg m τ).tIn (T.nbg m τ).τ, ∀ t ∈ Icc (T.nbg m τ).tIn (T.nbg m τ).τ,
      R'.Rhat t s = R.Rhat t s := fun s hs t ht ↦
    layerR_congr_of_isKinOnRing_aux_Rhat R R' t s
      (by rw [hR'.Rtil_eq s hs t ht, hR.Rtil_eq s hs t ht])
  intro t' ht' x
  obtain ⟨hθ, -, -, hω, hu⟩ :=
    layerR_congr_of_isKinOnRing_aux_fields K Pr (T.pl.P m) τ χ₀ R R' hXt hPhi hRhat Nprev t' ht'
  obtain ⟨hFθ, hFω⟩ := layerR_congr_of_isKinOnRing_aux_forces K Pr (T.pl.P m) χ₀ R R' hXt hPhi
      hRhat Nprev t' ht' x
  have hrd := layerR_congr_of_isKinOnRing_aux_readings Pr (T.pl.P m) R R' hXt hRhat Nprev
  exact ⟨hθ x, congrFun hω x, congrFun hu x, hFθ, hFω, fun T₁ hT₁ ↦ (hrd T₁ hT₁).1, (hrd t' ht').2⟩

/-- Window evaluations of a planar tower at time `s` in stage `k`, the ring version: clocks below
`2.42 + 0.003(1 + 1.1·10⁻⁵) + 10⁻⁷`, angle, gap and ratio bounds, the propagators `Φ` at most
`(7.3 + 6.7/ψ₀)(1 + 10⁻⁷)`, the wave vectors at most `6.46(1 + 10⁻⁷) N/ψ₀`, and shears at most
`(2.42 + 0.0031 + 10⁻⁷) σ`. -/
structure WindowsEvalRing {κ : ℝ} {Pr : Layer.Profiles} (Cg : ℝ → ℝ)
    (T : BoussinesqBlowup.Tower.TowerData κ Pr) (k : ℕ)
    (s : ℝ) : Prop where
  /-- For each `m + 1 ≤ k`, the clock of layer `m` at `s` is at least its value at `t_{m+1}` and
  at most `2.42 + 0.003 (1 + 1.1·10⁻⁵) + 10⁻⁷`. -/
  clock : ∀ m, m + 1 ≤ k → T.clock m (T.t (m + 1)) ≤ T.clock m s ∧
    T.clock m s ≤ 2.42 + 0.003 * (1 + 1.1e-5) + 1e-7
  /-- For each `m + 1 ≤ k`, the gap `δ_m(s)` is at least
  `(0.175 exp(-(0.008 (1 + 1.1·10⁻⁵) + 10⁻⁷)) - 10⁻⁴) ψ₀(m + 1)` and at most
  `(0.311 + 10⁻⁴) ψ₀(m + 1)`. -/
  angle : ∀ m, m + 1 ≤ k →
    (0.175 * Real.exp (-(0.008 * (1 + 1.1e-5) + 1e-7)) - 1e-4) * T.psi0 (m + 1) ≤ T.delta m s ∧
      T.delta m s ≤ (0.311 + 1e-4) * T.psi0 (m + 1)
  /-- For each `m + 1 ≤ k`, the tilt `tauTilt m s` is positive and at most
  `(0.3118 + 10⁻⁴) ψ₀(m + 1)`. -/
  tilt : ∀ m, m + 1 ≤ k → 0 < T.tauTilt m s ∧ T.tauTilt m s ≤ (0.3118 + 1e-4) * T.psi0 (m + 1)
  /-- For each `m ≤ k` with `t_m ≤ s`,
  `exp(-(6.7·10⁻⁷ + 5·10⁻⁸)) ≤ A_grad/A_flat ≤ exp(0.008 (1 + 1.1·10⁻⁵) + 10⁻⁶ + 10⁻⁷)`. -/
  grad : ∀ m, m ≤ k → T.t m ≤ s →
    Real.exp (-(6.7e-7 + 5e-8)) ≤ T.Agrad m s / T.Aflat m ∧
      T.Agrad m s / T.Aflat m ≤ Real.exp (0.008 * (1 + 1.1e-5) + 1e-6 + 1e-7)
  /-- For each `m ≤ k` with `t_m ≤ s`, `Θ_m(t_m) ≠ 0` and `|Θ_m(s)|` is within a factor
  `exp(±(10⁻⁸ (1 + 1.1·10⁻⁵) + N_m⁻¹ P_m))` of `|Θ_m(t_m)|`, with `P_m = gaugeJ Cg m` and without
  the term `N_m⁻¹ P_m` for `m = 0`. -/
  amp : ∀ m, m ≤ k → T.t m ≤ s →
    Real.exp (-(1e-8 * (1 + 1.1e-5) + (if m = 0 then 0 else T.N m ^ (-(1 : ℝ)) * T.gaugeJ Cg m))) ≤
        |T.Theta m s| / |T.Theta m (T.t m)| ∧
      |T.Theta m s| / |T.Theta m (T.t m)| ≤
        Real.exp (1e-8 * (1 + 1.1e-5) + (if m = 0 then 0 else T.N m ^ (-(1 : ℝ)) * T.gaugeJ Cg m)) ∧
      T.Theta m (T.t m) ≠ 0
  /-- For each `m + 2 ≤ k`, `δ_m(s) / δ_{m+1}(s) ≥ 0.493 ρ_{m+1}^(1/3)`. -/
  ratio : ∀ m, m + 2 ≤ k → 0.493 * T.rho (m + 1) ^ (1 / 3 : ℝ) ≤ T.delta m s / T.delta (m + 1) s
  /-- For each `1 ≤ m ≤ k`, `‖Φ_m(u, v)‖ ≤ (7.3 + 6.7/ψ₀(m)) (1 + 10⁻⁷)` for
  `u, v ∈ [tIn_m, s]`. -/
  deform : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.tIn m) s, ∀ v ∈ Icc (T.tIn m) s,
    ‖T.Phi m u v‖ ≤ (7.3 + 6.7 / T.psi0 m) * (1 + 1e-7)
  /-- For each `1 ≤ m ≤ k`, `‖ξ_m(s)‖ ≤ 6.46 (1 + 10⁻⁷) N_m / ψ₀(m)`. -/
  stretch : ∀ m, 1 ≤ m → m ≤ k → ‖T.xi m s‖ ≤ 6.46 * (1 + 1e-7) * T.N m / T.psi0 m
  /-- For each `m + 1 ≤ k`, `|Ω_m(s)| ≤ (2.42 + 0.0031 + 10⁻⁷) σ` with `σ = sigmaS2 m`. -/
  shear : ∀ m, m + 1 ≤ k → |T.Omega m s| ≤ (2.42 + 0.0031 + 1e-7) * T.sigmaS2 m

/-- Budget for the stretching of the node background of layer `m`: `50 N₁^(-2+2β₁) P₁² (log N₁)²`
for the first layer, and for `m ≥ 2` a multiple of `σ_{m-1} + P_{m-1}` times the node offset scale
`N_{m-1}^(-2+2β) P_{m-1}²`. -/
@[expose] def DmuR {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (m : ℕ)
    (_t : ℝ) : ℝ :=
  if m ≤ 1 then 50 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 ^ 2 * Real.log (T.pl.N 1) ^ 2
  else (2.4 / T.pl.sigmaFlat (m - 2)) * (60 / g.r₀) *
        (T.pl.sigmaFlat (m - 1) + T.gaugeL Cg (m - 1)) *
    T.pl.N (m - 1) ^ (-2 + 2 * T.betaL (m - 1)) * T.gaugeL Cg (m - 1) ^ 2

/-- Inputs of the ring Theorem R at time `t` of stage `k + 1`: the run facts, records and bounds
that the reduced layer analysis reads, including the stretching budgets `DmuR`, the class facts of
the planar tower, and the planar stage conditions before `t` and at parking.

In the field docs, `N_m = T.pl.N m`, `β_m` is the exponent of layer `m` of `T`,
`P_m = T.gaugeL Cg m` and `t_m = T.pl.t m`. -/
structure RInputsRing {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (pde : PDEIface g κc Pr)
    (K : (R2 → ℝ) → R2 → R2)
    (T₀ T : Tower.TowerData g κc Pr)
    (b : RingBaseParams g) (Kth : ThrConsts) (k : ℕ) (c : Tower.ControlMember Tower.flatScheme)
    (βnext Λnext aPrevNext t : ℝ) (Cg Cε : ℝ → ℝ)
    (C : ℕ → ℝ) (εring : ℝ) : Prop where
  /-- The stage index is at least `1`. -/
  hk : 1 ≤ k
  /-- `T` continues `T₀` by a partial stage `k + 1` up to `t`, with control member `c` and the next
  layer's exponent `βnext`, log-gain `Λnext` and tilt number `aPrevNext`. -/
  run : T₀.IsPartialRun pde K T k c βnext Λnext aPrevNext t
  /-- If the manoeuvre of stage `k + 1` starts by `t`, then `aPrevNext = frakAman k`. -/
  aman : T.pl.manStart (k + 1) ≤ t → aPrevNext = T.pl.frakAman k
  /-- The base conditions `BaseOKRing` for `Cg` and `b`. -/
  base : T.BaseOKRing Cg b
  /-- The ring state, reduced and PDE, holds through stage `k`. -/
  state : T.State pde Cg k
  /-- Each layer `1 ≤ m ≤ k` has the propagator bound `H1m` with constant `C m` up to its stage time
  `t_m`. -/
  H1own : ∀ m, 1 ≤ m → m ≤ k → T.pl.H1m m (C m) (T.pl.t m)
  /-- The stage PDE facts `StagePDE` hold on `[t_k, t)`. -/
  pdeRec : ∀ s ∈ Ico (T.pl.t k) t, Tower.StagePDE pde Cg T k s
  /-- The node backgrounds of the layers `1 ≤ m ≤ k` at `t` are well formed with `Aflat ≥ 1`. -/
  wfAt : ∀ m, 1 ≤ m → m ≤ k → (T.nbg m t).WellFormed ∧ 1 ≤ (T.nbg m t).Aflat
  /-- On `[t_k, t]`, each layer `1 ≤ m ≤ k` has a node recipe with the kinematics of the tower
  (`IsKinOnRing`), the dressing bounds `DressHyp` with error `εring`, and coefficients `ad`, `bd`
  continuous from its insertion. -/
  kin : ∀ u ∈ Icc (T.pl.t k) t, ∀ m, 1 ≤ m → m ≤ k →
    ∃ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m u), T.IsKinOnRing m u R ∧
    Layer.DressHyp R εring ∧
      ContinuousOn R.ad (Icc (T.pl.tIn m) u) ∧ ContinuousOn R.bd (Icc (T.pl.tIn m) u)
  /-- `0 ≤ εring ≤ 10⁻⁵`. -/
  εring_le : 0 ≤ εring ∧ εring ≤ 1e-5
  /-- Every layer `i ≤ k` has the ring site jet bounds with errors `epsJRing Cε` on `[t_i, t]`. -/
  jets : ∀ i, i ≤ k → ∀ s ∈ Icc (T.pl.t i) t, SiteJetBoundsRing T (T.epsJRing Cε) i s
  /-- Every layer `1 ≤ i ≤ k` has the node bounds `Lnode` on `[t_i, t]`. -/
  Lnode : ∀ i, 1 ≤ i → i ≤ k → T.Lnode Cg i (T.pl.t i) t
  /-- The base layer has the node bounds `Lnode0` on `[t_0, t]`. -/
  Lnode0 : T.Lnode0 Cg (T.pl.t 0) t
  /-- Every layer `1 ≤ i ≤ k` has the background jet bounds `Ljets` on `[t_i, t]`. -/
  Ljets : ∀ i, 1 ≤ i → i ≤ k → T.Ljets Cg i (T.pl.t i) t
  /-- The base background has the jet bounds `LjetsBase` on `[0, t]`. -/
  Ljets0 : T.LjetsBase Cg 0 t
  /-- The jet errors `epsJ Cε` satisfy the budget `Abs10UpTo` for the scheduled tilt sizes of `T₀`.
  -/
  abs : Tower.Abs10UpTo (k + 1) (T.pl.epsJ Cε) (fun j ↦ Real.exp (-0.05) * T₀.pl.psi0Sched j)
  /-- Every layer `1 ≤ m ≤ k` satisfies the explicit threshold bounds `AbsExplicitRing` for the
  constants `Kth`. -/
  thr : ∀ m, 1 ≤ m → m ≤ k → AbsExplicitRing (T.pl.P m).β (Cg (T.pl.P m).β) (T.pl.N m) Kth
  /-- `r₀⁻¹`, `r₀` and the base swirl level `Gbar0` are at most `log N 1`. -/
  r0_small : g.r₀⁻¹ ≤ Real.log (T.pl.N 1) ∧ g.r₀ ≤ Real.log (T.pl.N 1) ∧
    b.Gbar0 ≤ Real.log (T.pl.N 1)
  /-- The stretching bound `muBar` is at most `7·10⁻⁹` on `[t_k, t]`. -/
  muBar : ∀ u ∈ Icc (T.pl.t k) t, T.muBar u ≤ 7e-9

  /-- The ring jet error of the base layer is in `[0, 10⁻¹⁰]` and at most
  `2.7·10⁻⁴ (e^(-0.05) psi0Sched 1)²`, with the schedule of `T₀`. -/
  eps0 : 0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
    T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T₀.pl.psi0Sched 1) ^ 2
  /-- On `[tIn m, t]`, node `m` of each layer `1 ≤ m ≤ k` is within `N_m^(-2+2β_m) P_m` of the
  centre. -/
  nodeOff : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.tIn m) t,
    ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m
  /-- On `[tIn m, t]`, for each layer `1 ≤ m ≤ k`, the swirl `GamFlat m` and the velocity `Vlt m`
  are twice differentiable along the segment from the centre to node `m`, with second derivative at
  most `P_m`. -/
  hess : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.tIn m) t, ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel m u),
    (DifferentiableAt ℝ (T.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.GamFlat m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.GamFlat m u)) x‖ ≤ T.gaugeL Cg m) ∧
    (DifferentiableAt ℝ (T.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.Vlt m u)) x‖ ≤ T.gaugeL Cg m)
  /-- On `[tIn m, t_k]`, the wave vector of each layer `1 ≤ m ≤ k` has
  `2^(-1/2) N_m ≤ ‖ξ_m‖ ≤ 6.5 N_m / psi0 m`. -/
  stretch : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.tIn m) (T.pl.t k),
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T.pl.N m ≤ ‖T.pl.xi m u‖ ∧
    ‖T.pl.xi m u‖ ≤ 6.5 * T.pl.N m / T.pl.psi0 m
  /-- On `[tIn m, t]`, for each layer `2 ≤ m ≤ k`, the velocity `Vlt (m - 1)` is twice
  differentiable along the segment from node `m - 1` to node `m` with second derivative at most
  `P_{m-1}`, and the velocity `uL (m - 1)` is twice differentiable along the segment from the centre
  to node `m` with second derivative at most `P_m`. -/
  hessPar : ∀ m, 2 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.tIn m) t,
    (∀ x ∈ segment ℝ (T.nodeRel (m - 1) u) (T.nodeRel m u),
      DifferentiableAt ℝ (T.Vlt (m - 1) u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt (m - 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.Vlt (m - 1) u)) x‖ ≤ T.gaugeL Cg (m - 1)) ∧
    (∀ x ∈ segment ℝ (0 : R2) (T.nodeRel m u),
      DifferentiableAt ℝ (T.pl.uL (m - 1) u) x ∧
      DifferentiableAt ℝ (fderiv ℝ (T.pl.uL (m - 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.pl.uL (m - 1) u)) x‖ ≤ T.gaugeL Cg m)
  /-- On `[tIn m, t]`, for each layer `2 ≤ m ≤ k`, nodes `m - 1` and `m` are within
  `N_{m-1}^(-2+2β_{m-1}) P_{m-1}` of each other. -/
  sepOff : ∀ m, 2 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.tIn m) t,
    ‖T.sepVec (m - 1) u‖ ≤ T.pl.N (m - 1) ^ (-2 + 2 * T.betaL (m - 1)) * T.gaugeL Cg (m - 1)
  /-- The linearised H2 budgets of the ring layers at `t`, with the stretching budgets `DmuR`, are
  at most `2·10⁻³`: for layer `1` when `1 ≤ k`, and for every layer `2 ≤ m ≤ k`. -/
  linH2R :
    (1 ≤ k →
      ((t - T.pl.tIn 1) * (T.epsJRing Cε 0 * T.pl.sigmaFlat 0 +
          T.gaugeL Cg 1 * (T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * T.gaugeL Cg 1)) + DmuR Cg T 1 t) *
        (2 + 3 * ((t - T.pl.tIn 1) * (1 + 6.7 * T.pl.sigmaFlat 0 + T.gaugeL Cg 1 ^ 2 * T.pl.N 1 ^
          (-2 + 2 * (T.pl.P 1).β)) + 1e-7)) ≤ 2e-3) ∧
    ∀ m, 2 ≤ m → m ≤ k →
    ((t - T.pl.tIn m) * (T.epsJRing Cε (m - 1) * T.pl.sigmaFlat (m - 1) +
        (max (T.gaugeL Cg (m - 1)) 0 *
          (T.pl.N (m - 1) ^ (-2 + 2 * T.betaL (m - 1)) * max (T.gaugeL Cg (m - 1)) 0) +
          T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m))) + DmuR Cg T m t) *
      (2 + 3 * ((t - T.pl.tIn m) *
        (1 + 6.7 * T.pl.sigmaFlat (m - 1) + T.gaugeL Cg m ^ 2 * T.pl.N m ^
          (-2 + 2 * (T.pl.P m).β)) + 1e-7)) ≤ 2e-3
  /-- The stretching rates `μ` of the node backgrounds at `t` are within their budgets:
  `∫_{tIn 1}^t |μ_1| ≤ 2 DmuR 1 t` when `1 ≤ k`, and `∫_{tIn m}^t |μ_m - μ_{m-1}| ≤ 2 DmuR m t` for
  `2 ≤ m ≤ k`. -/
  muDiffR : (1 ≤ k → (∫ u in T.pl.tIn 1..t, |(T.nbg 1 t).mu u|) ≤ 2 * DmuR Cg T 1 t) ∧
    ∀ m, 2 ≤ m → m ≤ k → (∫ u in T.pl.tIn m..t, |(T.nbg m t).mu u - (T.nbg (m - 1) t).mu u|) ≤
      2 * DmuR Cg T m t
  /-- `P_m² N_m^(-2+2β_m) (t - tIn m) ≤ 10⁻⁵` for every layer `1 ≤ m ≤ k`. -/
  offH2 : ∀ m, 1 ≤ m → m ≤ k →
    T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * (t - T.pl.tIn m) ≤ 1e-5
  /-- `P_1² N_1^(-2+2β_1) (t - t_1) ≤ 5·10⁻⁸ psi0 1` when `1 ≤ k`, and
  `(P_m² N_m^(-2+2β_m) + P_{m+1}² N_{m+1}^(-2+2β_{m+1})) (t - t_{m+1}) ≤ 5·10⁻⁸ psi0 (m + 1)` for
  `1 ≤ m`, `m + 1 ≤ k`. -/
  offAng :
    (1 ≤ k → T.gaugeL Cg 1 ^ 2 * T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) *
      (t - T.pl.t 1) ≤ 5e-8 * T.pl.psi0 1) ∧
    ∀ m, 1 ≤ m → m + 1 ≤ k →
    (T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) +
      T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β)) * (t -
        T.pl.t (m + 1)) ≤ 5e-8 * T.pl.psi0 (m + 1)
  /-- Every node `m ≤ k + 1` inserted by `t` is `C¹` on `[tIn m, t]`. -/
  nodeC1 : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ t → ContDiffOn ℝ 1 (T.node m) (Icc (T.pl.tIn m) t)
  /-- On `[0, t]`, the steering velocity seen from the centre has derivative `ψ' • Jop` at `0`. -/
  steerJet : ∀ u ∈ Icc 0 t, HasFDerivAt (T.vStS u) ((deriv T.pl.ψ u) • Tower.Jop) 0
  /-- For every layer `1 ≤ m ≤ k`, with `a = P_m² N_m^(-2+2β_m)`: `a (t - t_m) ≤ 5·10⁻⁸`,
  `a (3.3 sigmaFlat m / (e^(-10⁻⁶) Aflat m)) (t - t_m) ≤ 10⁻⁹` and `a ≤ 10⁻⁸`. -/
  offSmall : ∀ m, 1 ≤ m → m ≤ k →
    T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) * (t - T.pl.t m) ≤ 5e-8 ∧
    T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) *
        (3.3 * T.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m)) * (t - T.pl.t m) ≤ 1e-9 ∧
    T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) ≤ 1e-8
  /-- On `[0, t]`, the background swirl `GamBar` has zero derivative at the centre and at every node
  `m ≤ k + 1` inserted by then. -/
  core : ∀ u ∈ Icc 0 t, HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u) ∧
    ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ u → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.node m u)
  /-- The linearised H2 budget holds for the older layers. -/
  linH2 : ∀ m, 2 ≤ m → m ≤ k →
    T.pl.epsJ Cε (m - 1) * T.pl.sigmaFlat (m - 1) *
        (Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.pl.varsigma j) *
      (2 + 3 * (Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.pl.varsigma j) *
        (1 + 6.7 * T.pl.sigmaFlat (m - 1))) ≤ 2e-3
  /-- The class facts of the planar tower hold up to `t`. -/
  cls : TowerEstimates.TowerData.ClassFacts T.pl k t
  /-- The stage condition holds on `[t_k, t)`. -/
  weak : ∀ s ∈ Ico (T.pl.t k) t, Tower.StageCond T₀.pl T.pl k s
  /-- The stage condition holds at the parking time `t_k`. -/
  park : Tower.StageCond T₀.pl T.pl k (T.pl.t k)

end Tower
end EulerBlowup.Ring
