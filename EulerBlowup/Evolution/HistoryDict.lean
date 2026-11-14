/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Evolution.StageLaws.Laws
import EulerBlowup.Evolution.RecipeRegR.RecipeOps
import CAS.CEGA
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
# The dictionary between the ring tower and the tower state

We match the recorded ring tower `T'` with the fields that the tower system rebuilds from a history
of its state. `runKin` and `runBgR` are the kinematic data and the ring background of layer `m` read
off the recorded tower, with the propagators conjugated by the diagonal map of the conjugation
factor (`runConjDiag`). `RunRealised` says that the layer fields of the recorded tower are the
recipe applied to these data.

`history_fields` proves by induction on the layers that the fields `fieldOf` built from the history
are the recorded layer fields, shifted to their nodes, and `history_coeffs` does the same for the
dressing coefficients. `runRealised_of_realisedAtRing` turns the realisation hypothesis of the tower
into `RunRealised`. This is the ring form of the planar `history_fields` of the tower chapter.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer

variable {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2) (Pr : Profiles) {κc : ℝ}
    (ops : RingRecipeOps g Pr κc)

/-- The diagonal map `diag(1, c)` with `c` the conjugation factor of layer `m` at time `u`. -/
def runConjDiag (T' : Tower.TowerData g κc Pr) (m : ℕ) (u : ℝ) : R2 →L[ℝ] R2 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (e 0) + (EuclideanSpace.proj (1 : Fin 2)).smulRight
    (T'.conjFactor m u • e 1)

/-- The inverse diagonal map `diag(1, 1/c)`. -/
def runConjDiagInv (T' : Tower.TowerData g κc Pr) (m : ℕ) (u : ℝ) : R2 →L[ℝ] R2 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (e 0) + (EuclideanSpace.proj (1 : Fin 2)).smulRight
    ((T'.conjFactor m u)⁻¹ • e 1)

/-- The kinematic data of layer `m` read off the recorded tower: the jet of its phase, its
propagator `Phi`, and `Rhat` conjugated by the diagonal maps. -/
def runKin (T' : Tower.TowerData g κc Pr) (m : ℕ) : Evolution.KinData (T'.pl.P m).M :=
  ⟨fun s ↦ Analysis.jet (T'.pl.P m).M (T'.pl.X m s), T'.pl.Phi m,
    fun t s ↦ (runConjDiag Pr T' m t).comp ((T'.pl.Rhat m t s).comp (runConjDiagInv Pr T' m s))⟩

/-- The ring background of layer `m` read off the recorded tower: the flow of the older layers seen
from node `m`, with the node path and its velocity. -/
@[expose] def runBgR (T' : Tower.TowerData g κc Pr) (m : ℕ) (horizon : ℝ) : BgR g :=
  { tIn := T'.pl.tIn m, τ := horizon, ψ := T'.pl.ψ,
    U := fun s x ↦ T'.Vlt m s (x + T'.nodeRel m s) - T'.Vlt m s (T'.nodeRel m s),
    Th := fun s x ↦ T'.GamFlat m s (x + T'.nodeRel m s),
    Om := fun s x ↦ T'.Wlt m s (x + T'.nodeRel m s),
    frame := T'.pl.frameAt m, Xin := Tower.TowerData.entryXOf m,
    hXin := by unfold Tower.TowerData.entryXOf; split <;> simp,
    xc := T'.node m, xcdot := fun s ↦ T'.Vlt m s (T'.nodeRel m s) }

/-- Layer `m` of the recorded tower is realised by the recipe `ops` on `runBgR` and `runKin` up to
time `t₀`. -/
structure RunRealised (T' : Tower.TowerData g κc Pr) (m : ℕ) (t₀ horizon : ℝ) : Prop where
  /-- The recorded layer swirl, seen from the node, is the recipe swirl. -/
  Gam : ∀ t' ∈ Icc (T'.pl.tIn m) t₀, ∀ x, T'.pl.θL m t' (x + T'.nodeRel m t') =
    ops.Gam (T'.pl.P m) (runBgR Pr T' m horizon) (runKin Pr T' m) (T'.pl.N (m - 1)) t' x
  /-- The recorded layer vorticity, seen from the node, is the recipe vorticity. -/
  om : ∀ t' ∈ Icc (T'.pl.tIn m) t₀, ∀ x, T'.pl.omL m t' (x + T'.nodeRel m t') =
    ops.om (T'.pl.P m) (runBgR Pr T' m horizon) (runKin Pr T' m) (T'.pl.N (m - 1)) t' x
  /-- The recorded layer velocity is the velocity law applied to the recipe vorticity at the
  node. -/
  v : ∀ t' ∈ Icc (T'.pl.tIn m) t₀, ∀ x, T'.pl.uL m t' (x + T'.nodeRel m t') =
    KN Kop (T'.node m t') (ops.om (T'.pl.P m) (runBgR Pr T' m horizon) (runKin Pr T' m)
      (T'.pl.N (m - 1)) t') x
  /-- For every node recipe that the tower uses on the ring, the recipe dressing coefficients are
  those of the recorded data. -/
  coeffs : ∀ R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m t₀), T'.IsKinOnRing m t₀ R →
    ∀ t' ∈ Icc (T'.pl.tIn m) t₀,
      ops.ad (T'.pl.P m) (runBgR Pr T' m horizon) (runKin Pr T' m) t' = R.ad t' ∧
      ops.bd (T'.pl.P m) (runBgR Pr T' m horizon) (runKin Pr T' m) t' = R.bd t'

/-- The base layer built from the history is the recorded base layer, shifted to node 0. -/
theorem baseLF_eq_base (T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (Cg : ℝ → ℝ)
    (hB' : T'.BaseOKRing Cg b) (Z : ℝ → E F) (υ : ℝ → ℝ) (hbase : F.base = T'.pl.base)
    (hrb : F.rbase = b)
    (s : ℝ) (hs : 0 ≤ s) (hψ : (Z s).1 = T'.pl.ψ s) (hOm0 : (Z s).2.1 = T'.pl.Om0 s)
    (hc0 : (Z s).2.2.1 = T'.basePhaseOff s)
    (hxc : (Z s).2.2.2.1 = T'.xc s)
    (hx0 : (Z s).2.2.2.2.1 ⟨0, by omega⟩ = T'.node 0 s) :
    ((fieldOf F Kop Pr κc ops Z υ 0).Gam s = fun x ↦ T'.pl.θL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf F Kop Pr κc ops Z υ 0).om s = fun x ↦ T'.pl.omL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf F Kop Pr κc ops Z υ 0).v s = fun x ↦ T'.pl.uL 0 s (x + T'.nodeRel 0 s)) := by
  obtain ⟨hθ, hu, hω⟩ := hB'.layer0 s hs
  beta_reduce at hθ hu hω
  have hf0 : fieldOf F Kop Pr κc ops Z υ 0 = baseLF F Pr Z := by rfl
  rw [hf0]
  have hxi : T'.pl.xiN 0 s = frameE2 (T'.pl.ψ s) := by simp [Tower.TowerData.xiN]
  have e1 : ∀ x : R2, x + T'.nodeRel 0 s = T'.node 0 s + x - T'.xc s := by
    intro x; unfold Tower.TowerData.nodeRel; abel
  have hPsi : (fun y ↦ F.rbase.Psi0 F.base Pr.f (Om0Of F Z s)
        (fun y ↦ inner ℝ (frameE2 (ψOf F Z s)) (y - xcOf F Z s) + cOf F Z s) y) =
      fun y ↦ T'.pl.Om0 s / T'.pl.base.N0 ^ 2 * g.r₀ *
        Real.cos (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s) (y - T'.xc s) + T'.basePhaseOff s)) *
          Pr.f (b.ell0⁻¹ • y) := by
    funext y
    simp only [Tower.RingBaseParams.Psi0, ψOf, Om0Of, cOf, xcOf, hψ, hOm0, hc0,
        hxc, hbase, hrb, hxi]
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · rw [e1 x, hθ (T'.node 0 s + x)]
    simp only [baseLF, ψOf, cOf, xcOf, nodeOf, hψ, hc0, hxc, hx0, hbase, hrb, hxi]
  · rw [e1 x, hω (T'.node 0 s + x)]
    simp only [baseLF, nodeOf, hx0]
    rw [hPsi]
  · rw [e1 x, hu (T'.node 0 s + x)]
    simp only [baseLF, nodeOf, hx0]
    rw [hPsi]

/-- Unfolds `fieldOf` and `bg` at layer `n + 1`: the recipe on the background made of the older
layers, read at node `n + 1`. -/
theorem history_fields_succ_aux (Z : ℝ → E F) (υ : ℝ → ℝ) (n : ℕ) (hn : n < F.k + 1) :
    fieldOf F Kop Pr κc ops Z υ (n + 1) =
      ⟨ops.Gam (F.P (n + 1)) (bg F Kop Pr κc ops Z υ (n + 1)) (kinOf F Z ⟨n, hn⟩) (F.Nof n),
       ops.om (F.P (n + 1)) (bg F Kop Pr κc ops Z υ (n + 1)) (kinOf F Z ⟨n, hn⟩) (F.Nof n),
       fun s x ↦ KN Kop (nodeN F Z (n + 1) s)
         (ops.om (F.P (n + 1)) (bg F Kop Pr κc ops Z υ (n + 1))
           (kinOf F Z ⟨n, hn⟩) (F.Nof n) s) x⟩ ∧
    (∀ s x, (bg F Kop Pr κc ops Z υ (n + 1)).Th s x =
      F.rbase.GamBar (nodeN F Z (n + 1) s + x) +
        ∑ i ∈ Finset.range (n + 1),
          (fieldOf F Kop Pr κc ops Z υ i).Gam s (nodeN F Z (n + 1) s + x - nodeN F Z i s)) ∧
    (∀ s x, (bg F Kop Pr κc ops Z υ (n + 1)).U s x =
      (vStAt F Z υ s (nodeN F Z (n + 1) s + x) +
          ∑ i ∈ Finset.range (n + 1),
            (fieldOf F Kop Pr κc ops Z υ i).v s (nodeN F Z (n + 1) s + x - nodeN F Z i s)) -
        (vStAt F Z υ s (nodeN F Z (n + 1) s) +
          ∑ i ∈ Finset.range (n + 1),
            (fieldOf F Kop Pr κc ops Z υ i).v s (nodeN F Z (n + 1) s - nodeN F Z i s))) ∧
    (∀ s x, (bg F Kop Pr κc ops Z υ (n + 1)).Om s x =
      omStAt F Z υ s (nodeN F Z (n + 1) s + x) +
        ∑ i ∈ Finset.range (n + 1),
          (fieldOf F Kop Pr κc ops Z υ i).om s (nodeN F Z (n + 1) s + x - nodeN F Z i s)) ∧
    (∀ s, (bg F Kop Pr κc ops Z υ (n + 1)).xc s = nodeN F Z (n + 1) s) ∧
    (∀ s, (bg F Kop Pr κc ops Z υ (n + 1)).xcdot s = vStAt F Z υ s (nodeN F Z (n + 1) s) +
        ∑ i ∈ Finset.range (n + 1),
          (fieldOf F Kop Pr κc ops Z υ i).v s (nodeN F Z (n + 1) s - nodeN F Z i s)) ∧
    (bg F Kop Pr κc ops Z υ (n + 1)).tIn = F.tIn (n + 1) ∧ (bg F Kop Pr κc ops Z υ (n + 1)).frame =
      F.frame (n + 1) ∧
    (bg F Kop Pr κc ops Z υ (n + 1)).Xin = Tower.TowerData.entryXOf (n + 1) := by
  have hlt : n + 1 - 1 < F.k + 1 := by omega
  have hsumG : ∀ s (y : ℕ → R2), ∑ i : Fin (n + 1),
      (fieldsUpTo F Kop Pr κc ops Z υ (n + 1) i).Gam s (y i.val) =
      ∑ i ∈ Finset.range (n + 1), (fieldOf F Kop Pr κc ops Z υ i).Gam s (y i) := by
    intro s y
    simp only [fieldsUpTo_apply]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ (fieldOf F Kop Pr κc ops Z υ i).Gam s (y i)) (n + 1)
  have hsumO : ∀ s (y : ℕ → R2), ∑ i : Fin (n + 1),
      (fieldsUpTo F Kop Pr κc ops Z υ (n + 1) i).om s (y i.val) =
      ∑ i ∈ Finset.range (n + 1), (fieldOf F Kop Pr κc ops Z υ i).om s (y i) := by
    intro s y
    simp only [fieldsUpTo_apply]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ (fieldOf F Kop Pr κc ops Z υ i).om s (y i)) (n + 1)
  have hsumV : ∀ s (y : ℕ → R2), ∑ i : Fin (n + 1),
      (fieldsUpTo F Kop Pr κc ops Z υ (n + 1) i).v s (y i.val) =
      ∑ i ∈ Finset.range (n + 1), (fieldOf F Kop Pr κc ops Z υ i).v s (y i) := by
    intro s y
    simp only [fieldsUpTo_apply]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ (fieldOf F Kop Pr κc ops Z υ i).v s (y i)) (n + 1)
  refine ⟨?_, fun s x ↦ ?_, fun s x ↦ ?_, fun s x ↦ ?_, fun s ↦ rfl, fun s ↦ ?_, rfl, rfl, rfl⟩
  · change layerLF F Kop Pr κc ops Z υ (n + 1) (fieldsUpTo F Kop Pr κc ops Z υ (n + 1)) = _
    unfold layerLF
    rw [ite_eq_right (Nat.succ_ne_zero n), dite_eq_left hlt]
    rfl
  · change F.rbase.GamBar (nodeN F Z (n + 1) s + x) +
        ∑ i : Fin (n + 1), (fieldsUpTo F Kop Pr κc ops Z υ (n + 1) i).Gam s (nodeN F Z (n + 1) s +
          x - nodeN F Z i.val s) = _
    rw [hsumG s (fun j ↦ nodeN F Z (n + 1) s + x - nodeN F Z j s)]
  · change (vStAt F Z υ s (nodeN F Z (n + 1) s + x) +
          ∑ i : Fin (n + 1), (fieldsUpTo F Kop Pr κc ops Z υ (n + 1) i).v s (nodeN F Z (n + 1) s +
            x - nodeN F Z i.val s)) -
        (vStAt F Z υ s (nodeN F Z (n + 1) s) +
          ∑ i : Fin (n + 1), (fieldsUpTo F Kop Pr κc ops Z υ (n + 1) i).v s
            (nodeN F Z (n + 1) s - nodeN F Z i.val s)) = _
    rw [hsumV s (fun j ↦ nodeN F Z (n + 1) s + x - nodeN F Z j s),
        hsumV s (fun j ↦ nodeN F Z (n + 1) s - nodeN F Z j s)]
  · change omStAt F Z υ s (nodeN F Z (n + 1) s + x) +
        ∑ i : Fin (n + 1), (fieldsUpTo F Kop Pr κc ops Z υ (n + 1) i).om s (nodeN F Z (n + 1) s +
          x - nodeN F Z i.val s) = _
    rw [hsumO s (fun j ↦ nodeN F Z (n + 1) s + x - nodeN F Z j s)]
  · change vStAt F Z υ s (nodeN F Z (n + 1) s) +
        ∑ i : Fin (n + 1), (fieldsUpTo F Kop Pr κc ops Z υ (n + 1) i).v s
          (nodeN F Z (n + 1) s - nodeN F Z i.val s) = _
    rw [hsumV s (fun j ↦ nodeN F Z (n + 1) s - nodeN F Z j s)]

/-- The recipe gives the same fields for the explicit kinematic data and for `runKin`, after the
cast of the layer parameters. -/
private theorem history_fields_cast_aux (T' : Tower.TowerData g κc Pr) (m : ℕ) (p : LayerParams)
    (hp : p = T'.pl.P m)
    (B : BgR g) (N t : ℝ) :
    ops.Gam p B ⟨fun s ↦ Analysis.jet p.M (T'.pl.X m s), T'.pl.Phi m,
        fun t s ↦ (runConjDiag Pr T' m t).comp
          ((T'.pl.Rhat m t s).comp (runConjDiagInv Pr T' m s))⟩ N t =
      ops.Gam (T'.pl.P m) B (runKin Pr T' m) N t ∧
    ops.om p B ⟨fun s ↦ Analysis.jet p.M (T'.pl.X m s), T'.pl.Phi m,
        fun t s ↦ (runConjDiag Pr T' m t).comp
          ((T'.pl.Rhat m t s).comp (runConjDiagInv Pr T' m s))⟩ N t =
      ops.om (T'.pl.P m) B (runKin Pr T' m) N t := by
  subst hp
  exact ⟨rfl, rfl⟩

/-- The history dictionary: if the history `h` follows the recorded tower up to `t₀` (same ψ, base
phase, centre, nodes and phase data), then for every layer up to `L` the background and the fields
that the tower system builds from `h` are those of the recorded tower. -/
theorem history_fields (T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (t₀ : ℝ) (h : ℝ → E F)
    (υh : ℝ → ℝ) (L : ℕ) (hL : L ≤ F.k + 1)
    (hbase : F.base = T'.pl.base) (hrb : F.rbase = b) (hGam : T'.GamBar = b.GamBar)
    (hP : ∀ m, 1 ≤ m → m ≤ L → F.P m = T'.pl.P m)
    (htIn : ∀ m, m ≤ L → F.tIn m = T'.pl.tIn m)
    (hfr : ∀ m, 1 ≤ m → m ≤ L → F.frame m = T'.pl.frameAt m)
    (ht0 : 0 ≤ F.tIn 1) (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n)
    (hle : ∀ m, m ≤ L → F.tIn m ≤ t₀)
    (hnode : ∀ (j : Fin (F.k + 2)), j.val ≤ L → ∀ s ∈ Icc 0 t₀, (h s).2.2.2.2.1 j =
      T'.node j.val (max s (F.tIn j.val)))
    (hXt : ∀ (i : Fin (F.k + 1)), i.val + 1 ≤ L → ∀ s ∈ Icc 0 t₀,
      ((h s).2.2.2.2.2 i).1 = Analysis.jet (F.P (i.val + 1)).M
        (T'.pl.X (i.val + 1) (max s (F.tIn (i.val + 1)))))
    (hY : ∀ (i : Fin (F.k + 1)), i.val + 1 ≤ L → ∀ s ∈ Icc 0 t₀,
      ((h s).2.2.2.2.2 i).2.1 =
        T'.pl.Phi (i.val + 1) (max s (F.tIn (i.val + 1))) (F.tIn (i.val + 1)))
    (hYR : ∀ (i : Fin (F.k + 1)), i.val + 1 ≤ L → ∀ s ∈ Icc 0 t₀,
      ((h s).2.2.2.2.2 i).2.2 =
        T'.pl.Rhat (i.val + 1) (max s (F.tIn (i.val + 1))) (F.tIn (i.val + 1)))
    (hvSt : ∀ s ∈ Icc 0 t₀, ∀ y, T'.vSt s y = vStAt F h υh s y ∧ T'.omSt s y = omStAt F h υh s y)
    (hbase0 : ∀ s ∈ Icc 0 t₀, ((fieldOf F Kop Pr κc ops h υh 0).Gam s = fun x ↦
      T'.pl.θL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf F Kop Pr κc ops h υh 0).om s = fun x ↦ T'.pl.omL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf F Kop Pr κc ops h υh 0).v s = fun x ↦ T'.pl.uL 0 s (x + T'.nodeRel 0 s)))
    (hreal : ∀ m, 1 ≤ m → m ≤ L → RunRealised Kop Pr ops T' m t₀ F.horizon)
    (hcocy : ∀ m, 1 ≤ m → m ≤ L → ∀ s ∈ Icc (T'.pl.tIn m) t₀, ∀ t' ∈ Icc (T'.pl.tIn m) t₀,
      IsUnit (T'.pl.Phi m s (T'.pl.tIn m)) ∧
      T'.pl.Phi m t' s = (T'.pl.Phi m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Phi m s (T'.pl.tIn m))) ∧
      IsUnit (T'.pl.Rhat m s (T'.pl.tIn m)) ∧
      T'.pl.Rhat m t' s = (T'.pl.Rhat m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Rhat m s (T'.pl.tIn m)))) :
    ∀ n, n + 1 ≤ L →
      (∀ s ∈ Icc (F.tIn (n + 1)) t₀,
        (bg F Kop Pr κc ops h υh (n + 1)).U s = (runBgR Pr T' (n + 1) F.horizon).U s ∧
        (bg F Kop Pr κc ops h υh (n + 1)).Th s = (runBgR Pr T' (n + 1) F.horizon).Th s ∧
        (bg F Kop Pr κc ops h υh (n + 1)).Om s = (runBgR Pr T' (n + 1) F.horizon).Om s ∧
        (bg F Kop Pr κc ops h υh (n + 1)).xc s = T'.node (n + 1) s ∧
        (bg F Kop Pr κc ops h υh (n + 1)).xcdot s = (runBgR Pr T' (n + 1) F.horizon).xcdot s) ∧
      (∀ s ∈ Icc (F.tIn (n + 1)) t₀,
        ((fieldOf F Kop Pr κc ops h υh (n + 1)).Gam s = fun x ↦
          T'.pl.θL (n + 1) s (x + T'.nodeRel (n + 1) s)) ∧
        ((fieldOf F Kop Pr κc ops h υh (n + 1)).om s = fun x ↦
          T'.pl.omL (n + 1) s (x + T'.nodeRel (n + 1) s)) ∧
        ((fieldOf F Kop Pr κc ops h υh (n + 1)).v s = fun x ↦
          T'.pl.uL (n + 1) s (x + T'.nodeRel (n + 1) s))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  have hn' : n < F.k + 1 := by omega
  have hFN := history_fields_succ_aux F Kop Pr ops h υh n hn'
  obtain ⟨hf1, hTh, hU, hOm, hxcb, hxcd, htInb, hfrb, hXinb⟩ := hFN
  have hfields : ∀ i, i < n + 1 → ∀ s ∈ Icc (F.tIn (n + 1)) t₀,
      ((fieldOf F Kop Pr κc ops h υh i).Gam s = fun x ↦ T'.pl.θL i s (x + T'.nodeRel i s)) ∧
      ((fieldOf F Kop Pr κc ops h υh i).om s = fun x ↦ T'.pl.omL i s (x + T'.nodeRel i s)) ∧
      ((fieldOf F Kop Pr κc ops h υh i).v s = fun x ↦ T'.pl.uL i s (x + T'.nodeRel i s)) := by
    intro i hi s hs
    have hs0 : 0 ≤ s := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs.1)
    rcases i with _ | j
    · exact hbase0 s ⟨hs0, hs.2⟩
    · exact (ih j (by omega) (by omega)).2 s ⟨(hmono (j + 1) (n + 1) (by omega)).trans hs.1, hs.2⟩
  have hnodes : ∀ j, j ≤ n + 1 → ∀ s ∈ Icc (F.tIn (n + 1)) t₀, nodeN F h j s = T'.node j s := by
    intro j hj s hs
    have hs0 : 0 ≤ s := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs.1)
    have hj' : j < F.k + 2 := by omega
    unfold nodeN
    rw [dite_eq_left hj']
    unfold nodeOf
    rw [hnode ⟨j, hj'⟩ (by change j ≤ L; omega) s ⟨hs0, hs.2⟩]
    change T'.node j (max s (F.tIn j)) = T'.node j s
    rw [max_eq_left ((hmono j (n + 1) hj).trans hs.1)]
  have hbg : ∀ s ∈ Icc (F.tIn (n + 1)) t₀,
      (bg F Kop Pr κc ops h υh (n + 1)).U s = (runBgR Pr T' (n + 1) F.horizon).U s ∧
      (bg F Kop Pr κc ops h υh (n + 1)).Th s = (runBgR Pr T' (n + 1) F.horizon).Th s ∧
      (bg F Kop Pr κc ops h υh (n + 1)).Om s = (runBgR Pr T' (n + 1) F.horizon).Om s ∧
      (bg F Kop Pr κc ops h υh (n + 1)).xc s = T'.node (n + 1) s ∧
      (bg F Kop Pr κc ops h υh (n + 1)).xcdot s = (runBgR Pr T' (n + 1) F.horizon).xcdot s := by
    intro s hs
    have hs0 : 0 ≤ s := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs.1)
    have hN := hnodes (n + 1) le_rfl s hs
    have hvS : ∀ y, vStAt F h υh s y = T'.vSt s y := fun y ↦ ((hvSt s ⟨hs0, hs.2⟩ y).1).symm
    have hoS : ∀ y, omStAt F h υh s y = T'.omSt s y := fun y ↦ ((hvSt s ⟨hs0, hs.2⟩ y).2).symm
    have hsumΓ : ∀ z : R2, ∑ i ∈ Finset.range (n + 1),
        (fieldOf F Kop Pr κc ops h υh i).Gam s (T'.node (n + 1) s + z - nodeN F h i s) =
        ∑ i ∈ Finset.range (n + 1), T'.pl.θL i s (z + T'.nodeRel (n + 1) s) := by
      intro z
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [(hfields i hi' s hs).1, hnodes i (by omega) s hs]
      change T'.pl.θL i s (T'.node (n + 1) s + z - T'.node i s + T'.nodeRel i s) = _
      congr 1
      unfold Tower.TowerData.nodeRel
      abel
    have hsumω : ∀ z : R2, ∑ i ∈ Finset.range (n + 1),
        (fieldOf F Kop Pr κc ops h υh i).om s (T'.node (n + 1) s + z - nodeN F h i s) =
        ∑ i ∈ Finset.range (n + 1), T'.pl.omL i s (z + T'.nodeRel (n + 1) s) := by
      intro z
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [(hfields i hi' s hs).2.1, hnodes i (by omega) s hs]
      change T'.pl.omL i s (T'.node (n + 1) s + z - T'.node i s + T'.nodeRel i s) = _
      congr 1
      unfold Tower.TowerData.nodeRel
      abel
    have hsumv : ∀ z : R2, ∑ i ∈ Finset.range (n + 1),
        (fieldOf F Kop Pr κc ops h υh i).v s (T'.node (n + 1) s + z - nodeN F h i s) =
        ∑ i ∈ Finset.range (n + 1), T'.pl.uL i s (z + T'.nodeRel (n + 1) s) := by
      intro z
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [(hfields i hi' s hs).2.2, hnodes i (by omega) s hs]
      change T'.pl.uL i s (T'.node (n + 1) s + z - T'.node i s + T'.nodeRel i s) = _
      congr 1
      unfold Tower.TowerData.nodeRel
      abel
    have hsumv0 : ∑ i ∈ Finset.range (n + 1),
        (fieldOf F Kop Pr κc ops h υh i).v s (T'.node (n + 1) s - nodeN F h i s) =
        ∑ i ∈ Finset.range (n + 1), T'.pl.uL i s (T'.nodeRel (n + 1) s) := by
      have := hsumv 0
      simp only [add_zero, zero_add] at this
      exact this
    have hcen : ∀ z : R2, T'.xc s + (z + T'.nodeRel (n + 1) s) = T'.node (n + 1) s + z := by
      intro z; unfold Tower.TowerData.nodeRel; abel
    have hcen0 : T'.xc s + T'.nodeRel (n + 1) s = T'.node (n + 1) s := by
      unfold Tower.TowerData.nodeRel; abel
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · funext x
      rw [hU s x, hN, hvS, hvS, hsumv, hsumv0]
      change _ = T'.Vlt (n + 1) s (x + T'.nodeRel (n + 1) s) -
          T'.Vlt (n + 1) s (T'.nodeRel (n + 1) s)
      unfold Tower.TowerData.Vlt Tower.TowerData.vStS
      rw [hcen, hcen0]
    · funext x
      rw [hTh s x, hN, hsumΓ]
      change _ = T'.GamFlat (n + 1) s (x + T'.nodeRel (n + 1) s)
      unfold Tower.TowerData.GamFlat Tower.TowerData.GamBarS
      rw [hcen, hGam, hrb]
    · funext x
      rw [hOm s x, hN, hoS, hsumω]
      change _ = T'.Wlt (n + 1) s (x + T'.nodeRel (n + 1) s)
      unfold Tower.TowerData.Wlt Tower.TowerData.omStS
      rw [hcen]
    · rw [hxcb s, hN]
    · rw [hxcd s, hN, hvS, hsumv0]
      change _ = T'.Vlt (n + 1) s (T'.nodeRel (n + 1) s)
      unfold Tower.TowerData.Vlt Tower.TowerData.vStS
      rw [hcen0]
  refine ⟨hbg, fun s hs ↦ ?_⟩
  have htn : F.tIn (n + 1) = T'.pl.tIn (n + 1) := htIn (n + 1) hn
  have hp : F.P (n + 1) = T'.pl.P (n + 1) := hP (n + 1) (by omega) hn
  have hNof : F.Nof n = T'.pl.N (n + 1 - 1) := by
    rw [Nat.add_sub_cancel]
    unfold Frame.Nof Tower.TowerData.N
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, ite_eq_left h0, hbase]
    · rw [ite_eq_right h0, ite_eq_right h0, hP n (by omega) (by omega)]
  set D₂ : BoussinesqBlowup.Evolution.KinData (F.P (n + 1)).M :=
    ⟨fun s ↦ Analysis.jet (F.P (n + 1)).M (T'.pl.X (n + 1) s), T'.pl.Phi (n + 1),
      fun t s ↦ (runConjDiag Pr T' (n + 1) t).comp
        ((T'.pl.Rhat (n + 1) t s).comp (runConjDiagInv Pr T' (n + 1) s))⟩ with hD₂
  have hagree : DataAgreeR (bg F Kop Pr κc ops h υh (n + 1)) (runBgR Pr T' (n + 1) F.horizon)
      (kinOf F h ⟨n, hn'⟩) D₂ s := by
    refine ⟨⟨?_, ?_, ?_, fun s' hs' ↦ ?_⟩,
        ⟨fun s' hs' ↦ ?_, fun s' hs' s'' hs'' ↦ ?_⟩, fun s' hs' ↦ ?_⟩
    · rw [htInb]; exact htn
    · rw [hfrb]; exact hfr (n + 1) (by omega) hn
    · rw [hXinb]; rfl
    · rw [htInb] at hs'
      have hs'I : s' ∈ Icc (F.tIn (n + 1)) t₀ := ⟨hs'.1, hs'.2.trans hs.2⟩
      obtain ⟨h1, h2, h3, -, -⟩ := hbg s' hs'I
      exact ⟨h2, h1, h3⟩
    · rw [htInb] at hs'
      have hs'0 : 0 ≤ s' := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs'.1)
      change XtOf F h ⟨n, hn'⟩ s' = Analysis.jet (F.P (n + 1)).M (T'.pl.X (n + 1) s')
      unfold XtOf
      rw [hXt ⟨n, hn'⟩ hn s' ⟨hs'0, hs'.2.trans hs.2⟩]
      change Analysis.jet (F.P (n + 1)).M (T'.pl.X (n + 1) (max s' (F.tIn (n + 1)))) = _
      rw [max_eq_left hs'.1]
    · rw [htInb] at hs' hs''
      have hs'0 : 0 ≤ s' := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs'.1)
      have hs''0 : 0 ≤ s'' := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs''.1)
      have hs'I : s' ∈ Icc (T'.pl.tIn (n + 1)) t₀ := ⟨htn ▸ hs'.1, hs'.2.trans hs.2⟩
      have hs''I : s'' ∈ Icc (T'.pl.tIn (n + 1)) t₀ := ⟨htn ▸ hs''.1, hs''.2.trans hs.2⟩
      have hc := hcocy (n + 1) (by omega) hn s'' hs''I s' hs'I
      constructor
      · change (YOf F h ⟨n, hn'⟩ s').comp (Ring.inverse (YOf F h ⟨n, hn'⟩ s'')) =
            T'.pl.Phi (n + 1) s' s''
        unfold YOf
        rw [hY ⟨n, hn'⟩ hn s' ⟨hs'0, hs'.2.trans hs.2⟩,
            hY ⟨n, hn'⟩ hn s'' ⟨hs''0, hs''.2.trans hs.2⟩]
        change (T'.pl.Phi (n + 1) (max s' (F.tIn (n + 1))) (F.tIn (n + 1))).comp
            (Ring.inverse (T'.pl.Phi (n + 1) (max s'' (F.tIn (n + 1))) (F.tIn (n + 1)))) = _
        rw [max_eq_left hs'.1, max_eq_left hs''.1, htn]
        exact hc.2.1.symm
      · have hmid : (YROf F h ⟨n, hn'⟩ s').comp (Ring.inverse (YROf F h ⟨n, hn'⟩ s'')) =
            T'.pl.Rhat (n + 1) s' s'' := by
          unfold YROf
          rw [hYR ⟨n, hn'⟩ hn s' ⟨hs'0, hs'.2.trans hs.2⟩,
              hYR ⟨n, hn'⟩ hn s'' ⟨hs''0, hs''.2.trans hs.2⟩]
          change (T'.pl.Rhat (n + 1) (max s' (F.tIn (n + 1))) (F.tIn (n + 1))).comp
              (Ring.inverse (T'.pl.Rhat (n + 1) (max s'' (F.tIn (n + 1))) (F.tIn (n + 1)))) = _
          rw [max_eq_left hs'.1, max_eq_left hs''.1, htn]
          exact hc.2.2.2.symm
        have hcf : ∀ u ∈ Icc (F.tIn (n + 1)) t₀, conjFactor F h (n + 1) u =
            T'.conjFactor (n + 1) u := by
          intro u hu
          unfold conjFactor Tower.TowerData.conjFactor
          rw [hnodes (n + 1) le_rfl u hu,
              hnodes (n + 1) le_rfl (F.tIn (n + 1)) ⟨le_rfl, hle (n + 1) hn⟩, htn]
        have hD1 : conjDiag F h (n + 1) s' = runConjDiag Pr T' (n + 1) s' := by
          unfold conjDiag runConjDiag; rw [hcf s' ⟨hs'.1, hs'.2.trans hs.2⟩]
        have hD2 : conjDiagInv F h (n + 1) s'' = runConjDiagInv Pr T' (n + 1) s'' := by
          unfold conjDiagInv runConjDiagInv; rw [hcf s'' ⟨hs''.1, hs''.2.trans hs.2⟩]
        change (conjDiag F h (n + 1) s').comp
            (((YROf F h ⟨n, hn'⟩ s').comp (Ring.inverse (YROf F h ⟨n, hn'⟩ s''))).comp
              (conjDiagInv F h (n + 1) s'')) =
          (runConjDiag Pr T' (n + 1) s').comp
            ((T'.pl.Rhat (n + 1) s' s'').comp (runConjDiagInv Pr T' (n + 1) s''))
        rw [hmid, hD1, hD2]
    · rw [htInb] at hs'
      have hs'I : s' ∈ Icc (F.tIn (n + 1)) t₀ := ⟨hs'.1, hs'.2.trans hs.2⟩
      obtain ⟨-, -, -, h4, h5⟩ := hbg s' hs'I
      exact ⟨h4, h5⟩
  have htIn_le : (bg F Kop Pr κc ops h υh (n + 1)).tIn ≤ s := by rw [htInb]; exact hs.1
  have htIn_eq : (bg F Kop Pr κc ops h υh (n + 1)).tIn = (runBgR Pr T' (n + 1) F.horizon).tIn := by
    cas
  obtain ⟨cG, cO, -, -⟩ := ops.causal (F.P (n + 1)) _ _ (kinOf F h ⟨n, hn'⟩) D₂ (F.Nof n) s
      htIn_eq htIn_le hagree
  obtain ⟨dG, dO⟩ := history_fields_cast_aux Pr ops T' (n + 1) (F.P (n + 1)) hp
      (runBgR Pr T' (n + 1) F.horizon)
    (F.Nof n) s
  have hreal' := hreal (n + 1) (by omega) hn
  have hsI : s ∈ Icc (T'.pl.tIn (n + 1)) t₀ := ⟨htn ▸ hs.1, hs.2⟩
  have hN1 := hnodes (n + 1) le_rfl s hs
  have hGam_eq : ops.Gam (F.P (n + 1)) (bg F Kop Pr κc ops h υh (n + 1))
      (kinOf F h ⟨n, hn'⟩) (F.Nof n) s =
      fun x ↦ T'.pl.θL (n + 1) s (x + T'.nodeRel (n + 1) s) := by
    rw [cG, hD₂, dG, hNof]
    funext x
    exact (hreal'.Gam s hsI x).symm
  have hom_eq : ops.om (F.P (n + 1)) (bg F Kop Pr κc ops h υh (n + 1))
      (kinOf F h ⟨n, hn'⟩) (F.Nof n) s =
      fun x ↦ T'.pl.omL (n + 1) s (x + T'.nodeRel (n + 1) s) := by
    rw [cO, hD₂, dO, hNof]
    funext x
    exact (hreal'.om s hsI x).symm
  rw [hf1]
  refine ⟨hGam_eq, hom_eq, ?_⟩
  funext x
  change KN Kop (nodeN F h (n + 1) s)
      (ops.om (F.P (n + 1)) (bg F Kop Pr κc ops h υh (n + 1))
        (kinOf F h ⟨n, hn'⟩) (F.Nof n) s) x = _
  rw [hN1, cO, hD₂, dO, hNof]
  exact (hreal'.v s hsI x).symm

/-- The dressing coefficients `adOf` and `bdOf` agree for the explicit data and for `runKin`. -/
private theorem history_coeffs_aux_cast (T' : Tower.TowerData g κc Pr) (m M : ℕ)
    (hM : M = (T'.pl.P m).M)
    (B : BgR g) (t : ℝ) :
    Raw.adOf B (⟨fun s ↦ Analysis.jet M (T'.pl.X m s), T'.pl.Phi m,
        fun t s ↦ (runConjDiag Pr T' m t).comp
          ((T'.pl.Rhat m t s).comp (runConjDiagInv Pr T' m s))⟩ : BoussinesqBlowup.Evolution.KinData
            M) t =
      Raw.adOf B (runKin Pr T' m) t ∧
    Raw.bdOf B κc (⟨fun s ↦ Analysis.jet M (T'.pl.X m s), T'.pl.Phi m,
        fun t s ↦ (runConjDiag Pr T' m t).comp
          ((T'.pl.Rhat m t s).comp (runConjDiagInv Pr T' m s))⟩ : BoussinesqBlowup.Evolution.KinData
            M) t =
      Raw.bdOf B κc (runKin Pr T' m) t := by
  subst hM
  exact ⟨rfl, rfl⟩

/-- The dressing coefficients of the layers built from the history are those of the node recipes
that the recorded tower uses. -/
theorem history_coeffs (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (t₀ : ℝ)
    (h : ℝ → E F)
    (υh : ℝ → ℝ) (L : ℕ) (hL : L ≤ F.k + 1)
    (hbase : F.base = T'.pl.base) (hrb : F.rbase = b) (hGam : T'.GamBar = b.GamBar)
    (hP : ∀ m, 1 ≤ m → m + 1 ≤ L → F.P m = T'.pl.P m)
    (hPM : ∀ m, 1 ≤ m → m ≤ L → (F.P m).M = (T'.pl.P m).M)
    (htIn : ∀ m, m ≤ L → F.tIn m = T'.pl.tIn m)
    (hfr : ∀ m, 1 ≤ m → m ≤ L → F.frame m = T'.pl.frameAt m)
    (ht0 : 0 ≤ F.tIn 1) (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n)
    (hle : ∀ m, m ≤ L → F.tIn m ≤ t₀)
    (hnode : ∀ (j : Fin (F.k + 2)), j.val ≤ L → ∀ s ∈ Icc 0 t₀, (h s).2.2.2.2.1 j =
      T'.node j.val (max s (F.tIn j.val)))
    (hXt : ∀ (i : Fin (F.k + 1)), i.val + 1 ≤ L → ∀ s ∈ Icc 0 t₀,
      ((h s).2.2.2.2.2 i).1 = Analysis.jet (F.P (i.val + 1)).M
        (T'.pl.X (i.val + 1) (max s (F.tIn (i.val + 1)))))
    (hY : ∀ (i : Fin (F.k + 1)), i.val + 1 ≤ L → ∀ s ∈ Icc 0 t₀,
      ((h s).2.2.2.2.2 i).2.1 =
        T'.pl.Phi (i.val + 1) (max s (F.tIn (i.val + 1))) (F.tIn (i.val + 1)))
    (hYR : ∀ (i : Fin (F.k + 1)), i.val + 1 ≤ L → ∀ s ∈ Icc 0 t₀,
      ((h s).2.2.2.2.2 i).2.2 =
        T'.pl.Rhat (i.val + 1) (max s (F.tIn (i.val + 1))) (F.tIn (i.val + 1)))
    (hvSt : ∀ s ∈ Icc 0 t₀, ∀ y, T'.vSt s y = vStAt F h υh s y ∧ T'.omSt s y = omStAt F h υh s y)
    (hbase0 : ∀ s ∈ Icc 0 t₀, ((fieldOf F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) h υh 0).Gam s =
      fun x ↦ T'.pl.θL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) h υh 0).om s = fun x ↦
        T'.pl.omL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) h υh 0).v s = fun x ↦
        T'.pl.uL 0 s (x + T'.nodeRel 0 s)))
    (hreal : ∀ m, 1 ≤ m → m ≤ L → RunRealised Kop Pr (recipeOps g Pr κc χ₀ hχ) T' m t₀ F.horizon)
    (hcocy : ∀ m, 1 ≤ m → m ≤ L → ∀ s ∈ Icc (T'.pl.tIn m) t₀, ∀ t' ∈ Icc (T'.pl.tIn m) t₀,
      IsUnit (T'.pl.Phi m s (T'.pl.tIn m)) ∧
      T'.pl.Phi m t' s = (T'.pl.Phi m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Phi m s (T'.pl.tIn m))) ∧
      IsUnit (T'.pl.Rhat m s (T'.pl.tIn m)) ∧
      T'.pl.Rhat m t' s = (T'.pl.Rhat m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Rhat m s (T'.pl.tIn m)))) :
    ∀ n (hn : n + 1 ≤ L), ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (n + 1)).M (T'.nbg (n + 1) t₀),
      T'.IsKinOnRing (n + 1) t₀ R →
      ∀ s ∈ Icc (F.tIn (n + 1)) t₀,
        (recipeOps g Pr κc χ₀ hχ).ad (F.P (n + 1))
          (bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) h υh (n + 1)) (kinOf F h ⟨n, by omega⟩) s =
          R.ad s ∧
        (recipeOps g Pr κc χ₀ hχ).bd (F.P (n + 1))
          (bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) h υh (n + 1)) (kinOf F h ⟨n, by omega⟩) s =
          R.bd s := by
  set ops := recipeOps g Pr κc χ₀ hχ
  intro n hn R hR s hs
  have hn' : n < F.k + 1 := by omega
  obtain ⟨-, hTh, hU, hOm, hxcb, hxcd, htInb, hfrb, hXinb⟩ :=
    history_fields_succ_aux F Kop Pr ops h υh n hn'
  have hHF := history_fields F Kop Pr ops T' b t₀ h υh n (by omega) hbase hrb hGam
      (fun m h1 hm ↦ hP m h1 (by omega))
    (fun m hm ↦ htIn m (by omega)) (fun m h1 hm ↦ hfr m h1 (by omega)) ht0 hmono
      (fun m hm ↦ hle m (by omega))
    (fun j hj ↦ hnode j (by omega)) (fun i hi ↦ hXt i (by omega)) (fun i hi ↦ hY i (by omega))
      (fun i hi ↦ hYR i (by omega)) hvSt
    hbase0 (fun m h1 hm ↦ hreal m h1 (by omega)) (fun m h1 hm ↦ hcocy m h1 (by omega))
  have hfields : ∀ i, i < n + 1 → ∀ s ∈ Icc (F.tIn (n + 1)) t₀,
      ((fieldOf F Kop Pr κc ops h υh i).Gam s = fun x ↦ T'.pl.θL i s (x + T'.nodeRel i s)) ∧
      ((fieldOf F Kop Pr κc ops h υh i).om s = fun x ↦ T'.pl.omL i s (x + T'.nodeRel i s)) ∧
      ((fieldOf F Kop Pr κc ops h υh i).v s = fun x ↦ T'.pl.uL i s (x + T'.nodeRel i s)) := by
    intro i hi s hs
    have hs0 : 0 ≤ s := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs.1)
    rcases i with _ | j
    · exact hbase0 s ⟨hs0, hs.2⟩
    · exact (hHF j (by omega)).2 s ⟨(hmono (j + 1) (n + 1) (by omega)).trans hs.1, hs.2⟩
  have hnodes : ∀ j, j ≤ n + 1 → ∀ s ∈ Icc (F.tIn (n + 1)) t₀, nodeN F h j s = T'.node j s := by
    intro j hj s hs
    have hs0 : 0 ≤ s := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs.1)
    have hj' : j < F.k + 2 := by omega
    unfold nodeN
    rw [dite_eq_left hj']
    unfold nodeOf
    rw [hnode ⟨j, hj'⟩ (by change j ≤ L; omega) s ⟨hs0, hs.2⟩]
    change T'.node j (max s (F.tIn j)) = T'.node j s
    rw [max_eq_left ((hmono j (n + 1) hj).trans hs.1)]
  have hbg : ∀ s ∈ Icc (F.tIn (n + 1)) t₀,
      (bg F Kop Pr κc ops h υh (n + 1)).U s = (runBgR Pr T' (n + 1) F.horizon).U s ∧
      (bg F Kop Pr κc ops h υh (n + 1)).Th s = (runBgR Pr T' (n + 1) F.horizon).Th s ∧
      (bg F Kop Pr κc ops h υh (n + 1)).Om s = (runBgR Pr T' (n + 1) F.horizon).Om s ∧
      (bg F Kop Pr κc ops h υh (n + 1)).xc s = T'.node (n + 1) s ∧
      (bg F Kop Pr κc ops h υh (n + 1)).xcdot s = (runBgR Pr T' (n + 1) F.horizon).xcdot s := by
    intro s hs
    have hs0 : 0 ≤ s := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs.1)
    have hN := hnodes (n + 1) le_rfl s hs
    have hvS : ∀ y, vStAt F h υh s y = T'.vSt s y := fun y ↦ ((hvSt s ⟨hs0, hs.2⟩ y).1).symm
    have hoS : ∀ y, omStAt F h υh s y = T'.omSt s y := fun y ↦ ((hvSt s ⟨hs0, hs.2⟩ y).2).symm
    have hsumΓ : ∀ z : R2, ∑ i ∈ Finset.range (n + 1),
        (fieldOf F Kop Pr κc ops h υh i).Gam s (T'.node (n + 1) s + z - nodeN F h i s) =
        ∑ i ∈ Finset.range (n + 1), T'.pl.θL i s (z + T'.nodeRel (n + 1) s) := by
      intro z
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [(hfields i hi' s hs).1, hnodes i (by omega) s hs]
      change T'.pl.θL i s (T'.node (n + 1) s + z - T'.node i s + T'.nodeRel i s) = _
      congr 1
      unfold Tower.TowerData.nodeRel
      abel
    have hsumω : ∀ z : R2, ∑ i ∈ Finset.range (n + 1),
        (fieldOf F Kop Pr κc ops h υh i).om s (T'.node (n + 1) s + z - nodeN F h i s) =
        ∑ i ∈ Finset.range (n + 1), T'.pl.omL i s (z + T'.nodeRel (n + 1) s) := by
      intro z
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [(hfields i hi' s hs).2.1, hnodes i (by omega) s hs]
      change T'.pl.omL i s (T'.node (n + 1) s + z - T'.node i s + T'.nodeRel i s) = _
      congr 1
      unfold Tower.TowerData.nodeRel
      abel
    have hsumv : ∀ z : R2, ∑ i ∈ Finset.range (n + 1),
        (fieldOf F Kop Pr κc ops h υh i).v s (T'.node (n + 1) s + z - nodeN F h i s) =
        ∑ i ∈ Finset.range (n + 1), T'.pl.uL i s (z + T'.nodeRel (n + 1) s) := by
      intro z
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [(hfields i hi' s hs).2.2, hnodes i (by omega) s hs]
      change T'.pl.uL i s (T'.node (n + 1) s + z - T'.node i s + T'.nodeRel i s) = _
      congr 1
      unfold Tower.TowerData.nodeRel
      abel
    have hsumv0 : ∑ i ∈ Finset.range (n + 1),
        (fieldOf F Kop Pr κc ops h υh i).v s (T'.node (n + 1) s - nodeN F h i s) =
        ∑ i ∈ Finset.range (n + 1), T'.pl.uL i s (T'.nodeRel (n + 1) s) := by
      have := hsumv 0
      simp only [add_zero, zero_add] at this
      exact this
    have hcen : ∀ z : R2, T'.xc s + (z + T'.nodeRel (n + 1) s) = T'.node (n + 1) s + z := by
      intro z; unfold Tower.TowerData.nodeRel; abel
    have hcen0 : T'.xc s + T'.nodeRel (n + 1) s = T'.node (n + 1) s := by
      unfold Tower.TowerData.nodeRel; abel
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · funext x
      rw [hU s x, hN, hvS, hvS, hsumv, hsumv0]
      change _ = T'.Vlt (n + 1) s (x + T'.nodeRel (n + 1) s) -
          T'.Vlt (n + 1) s (T'.nodeRel (n + 1) s)
      unfold Tower.TowerData.Vlt Tower.TowerData.vStS
      rw [hcen, hcen0]
    · funext x
      rw [hTh s x, hN, hsumΓ]
      change _ = T'.GamFlat (n + 1) s (x + T'.nodeRel (n + 1) s)
      unfold Tower.TowerData.GamFlat Tower.TowerData.GamBarS
      rw [hcen, hGam, hrb]
    · funext x
      rw [hOm s x, hN, hoS, hsumω]
      change _ = T'.Wlt (n + 1) s (x + T'.nodeRel (n + 1) s)
      unfold Tower.TowerData.Wlt Tower.TowerData.omStS
      rw [hcen]
    · rw [hxcb s, hN]
    · rw [hxcd s, hN, hvS, hsumv0]
      change _ = T'.Vlt (n + 1) s (T'.nodeRel (n + 1) s)
      unfold Tower.TowerData.Vlt Tower.TowerData.vStS
      rw [hcen0]
  have htn : F.tIn (n + 1) = T'.pl.tIn (n + 1) := htIn (n + 1) hn
  set D₂ : BoussinesqBlowup.Evolution.KinData (F.P (n + 1)).M :=
    ⟨fun s ↦ Analysis.jet (F.P (n + 1)).M (T'.pl.X (n + 1) s), T'.pl.Phi (n + 1),
      fun t s ↦ (runConjDiag Pr T' (n + 1) t).comp
        ((T'.pl.Rhat (n + 1) t s).comp (runConjDiagInv Pr T' (n + 1) s))⟩ with hD₂
  have hagree : DataAgreeR (bg F Kop Pr κc ops h υh (n + 1)) (runBgR Pr T' (n + 1) F.horizon)
      (kinOf F h ⟨n, hn'⟩) D₂ s := by
    refine ⟨⟨?_, ?_, ?_, fun s' hs' ↦ ?_⟩,
        ⟨fun s' hs' ↦ ?_, fun s' hs' s'' hs'' ↦ ?_⟩, fun s' hs' ↦ ?_⟩
    · rw [htInb]; exact htn
    · rw [hfrb]; exact hfr (n + 1) (by omega) hn
    · rw [hXinb]; rfl
    · rw [htInb] at hs'
      have hs'I : s' ∈ Icc (F.tIn (n + 1)) t₀ := ⟨hs'.1, hs'.2.trans hs.2⟩
      obtain ⟨h1, h2, h3, -, -⟩ := hbg s' hs'I
      exact ⟨h2, h1, h3⟩
    · rw [htInb] at hs'
      have hs'0 : 0 ≤ s' := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs'.1)
      change XtOf F h ⟨n, hn'⟩ s' = Analysis.jet (F.P (n + 1)).M (T'.pl.X (n + 1) s')
      unfold XtOf
      rw [hXt ⟨n, hn'⟩ hn s' ⟨hs'0, hs'.2.trans hs.2⟩]
      change Analysis.jet (F.P (n + 1)).M (T'.pl.X (n + 1) (max s' (F.tIn (n + 1)))) = _
      rw [max_eq_left hs'.1]
    · rw [htInb] at hs' hs''
      have hs'0 : 0 ≤ s' := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs'.1)
      have hs''0 : 0 ≤ s'' := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs''.1)
      have hs'I : s' ∈ Icc (T'.pl.tIn (n + 1)) t₀ := ⟨htn ▸ hs'.1, hs'.2.trans hs.2⟩
      have hs''I : s'' ∈ Icc (T'.pl.tIn (n + 1)) t₀ := ⟨htn ▸ hs''.1, hs''.2.trans hs.2⟩
      have hc := hcocy (n + 1) (by omega) hn s'' hs''I s' hs'I
      constructor
      · change (YOf F h ⟨n, hn'⟩ s').comp (Ring.inverse (YOf F h ⟨n, hn'⟩ s'')) =
            T'.pl.Phi (n + 1) s' s''
        unfold YOf
        rw [hY ⟨n, hn'⟩ hn s' ⟨hs'0, hs'.2.trans hs.2⟩,
            hY ⟨n, hn'⟩ hn s'' ⟨hs''0, hs''.2.trans hs.2⟩]
        change (T'.pl.Phi (n + 1) (max s' (F.tIn (n + 1))) (F.tIn (n + 1))).comp
            (Ring.inverse (T'.pl.Phi (n + 1) (max s'' (F.tIn (n + 1))) (F.tIn (n + 1)))) = _
        rw [max_eq_left hs'.1, max_eq_left hs''.1, htn]
        exact hc.2.1.symm
      · have hmid : (YROf F h ⟨n, hn'⟩ s').comp (Ring.inverse (YROf F h ⟨n, hn'⟩ s'')) =
            T'.pl.Rhat (n + 1) s' s'' := by
          unfold YROf
          rw [hYR ⟨n, hn'⟩ hn s' ⟨hs'0, hs'.2.trans hs.2⟩,
              hYR ⟨n, hn'⟩ hn s'' ⟨hs''0, hs''.2.trans hs.2⟩]
          change (T'.pl.Rhat (n + 1) (max s' (F.tIn (n + 1))) (F.tIn (n + 1))).comp
              (Ring.inverse (T'.pl.Rhat (n + 1) (max s'' (F.tIn (n + 1))) (F.tIn (n + 1)))) = _
          rw [max_eq_left hs'.1, max_eq_left hs''.1, htn]
          exact hc.2.2.2.symm
        have hcf : ∀ u ∈ Icc (F.tIn (n + 1)) t₀, conjFactor F h (n + 1) u =
            T'.conjFactor (n + 1) u := by
          intro u hu
          unfold conjFactor Tower.TowerData.conjFactor
          rw [hnodes (n + 1) le_rfl u hu,
              hnodes (n + 1) le_rfl (F.tIn (n + 1)) ⟨le_rfl, hle (n + 1) hn⟩, htn]
        have hD1 : conjDiag F h (n + 1) s' = runConjDiag Pr T' (n + 1) s' := by
          unfold conjDiag runConjDiag; rw [hcf s' ⟨hs'.1, hs'.2.trans hs.2⟩]
        have hD2 : conjDiagInv F h (n + 1) s'' = runConjDiagInv Pr T' (n + 1) s'' := by
          unfold conjDiagInv runConjDiagInv; rw [hcf s'' ⟨hs''.1, hs''.2.trans hs.2⟩]
        change (conjDiag F h (n + 1) s').comp
            (((YROf F h ⟨n, hn'⟩ s').comp (Ring.inverse (YROf F h ⟨n, hn'⟩ s''))).comp
              (conjDiagInv F h (n + 1) s'')) =
          (runConjDiag Pr T' (n + 1) s').comp
            ((T'.pl.Rhat (n + 1) s' s'').comp (runConjDiagInv Pr T' (n + 1) s''))
        rw [hmid, hD1, hD2]
    · rw [htInb] at hs'
      have hs'I : s' ∈ Icc (F.tIn (n + 1)) t₀ := ⟨hs'.1, hs'.2.trans hs.2⟩
      obtain ⟨-, -, -, h4, h5⟩ := hbg s' hs'I
      exact ⟨h4, h5⟩
  have htIn_le : (bg F Kop Pr κc ops h υh (n + 1)).tIn ≤ s := by rw [htInb]; exact hs.1
  have htIn_eq : (bg F Kop Pr κc ops h υh (n + 1)).tIn = (runBgR Pr T' (n + 1) F.horizon).tIn := by
    cas
  obtain ⟨-, -, cA, cB⟩ := ops.causal (F.P (n + 1)) _ _ (kinOf F h ⟨n, hn'⟩) D₂ (F.Nof n) s
      htIn_eq htIn_le hagree
  have hsI : s ∈ Icc (T'.pl.tIn (n + 1)) t₀ := ⟨htn ▸ hs.1, hs.2⟩
  have hco := (hreal (n + 1) (by omega) hn).coeffs R hR s hsI
  obtain ⟨eA, eB⟩ := history_coeffs_aux_cast Pr T' (n + 1) (F.P (n + 1)).M
      (hPM (n + 1) (by omega) hn)
    (runBgR Pr T' (n + 1) F.horizon) s
  rw [cA, cB]
  change Raw.adOf (runBgR Pr T' (n + 1) F.horizon) D₂ s = R.ad s ∧
      Raw.bdOf (runBgR Pr T' (n + 1) F.horizon) κc D₂ s = R.bd s
  rw [hD₂, eA, eB]
  exact hco

/-- The swirl, vorticity and velocity of a node recipe are the raw layer fields of its data. -/
theorem runRealised_of_realisedAtRing_aux_kd (Kop : (R2 → ℝ) → R2 → R2) (Pr : Profiles)
    (p : LayerParams)
    (χ₀ : R2 → ℝ) {κ : ℝ} {g : RingGeom} {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B)
    (Nprev t : ℝ) :
    Layer.gamLayer Pr p R Nprev t = Raw.GamLayer Pr p (BgR.ofNode B) κ R.kd Nprev t ∧
    Layer.omegaLayerR Pr p R Nprev χ₀ t = Raw.omLayer Pr p χ₀ (BgR.ofNode B) κ R.kd Nprev t ∧
    Layer.vLayer Kop Pr p R Nprev χ₀ t =
      KN Kop (B.xc t) (Raw.omLayer Pr p χ₀ (BgR.ofNode B) κ R.kd Nprev t) := by
  have hX : R.kd.X = R.X := rfl
  have hp0 : Raw.piece Pr p (BgR.ofNode B) κ R.kd Nprev 0 = Layer.Pres2.zero := rfl
  have hz : ∀ (X : ℝ → R2 → ℝ) (N t : ℝ) (x : R2),
      Layer.Pres2.realTh X N Layer.Pres2.zero t x = 0 ∧
      Layer.Pres2.realOm X N Layer.Pres2.zero t x = 0 :=
        fun X N t x ↦ by
    constructor <;> simp [Layer.Pres2.realTh, Layer.Pres2.realOm,
        Layer.Pres2.zero, Analysis.Pres.zero]
  have hG : Layer.gamLayer Pr p R Nprev t = Raw.GamLayer Pr p (BgR.ofNode B) κ R.kd Nprev t := by
    funext x
    unfold Layer.gamLayer Layer.gamUpTo Raw.GamLayer
    rw [Finset.sum_range_succ', hp0, (hz _ _ _ _).1, add_zero, hX]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(piece_Ftilde_kd Kop Pr p R Nprev (j + 1)).1]
  have hO : Layer.omegaPiecesR Pr p R Nprev t =
      Raw.omPieces Pr p (BgR.ofNode B) κ R.kd Nprev t := by
    funext x
    unfold Layer.omegaPiecesR Layer.omUpTo Raw.omPieces
    rw [Finset.sum_range_succ', hp0, (hz _ _ _ _).2, add_zero, hX]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(piece_Ftilde_kd Kop Pr p R Nprev (j + 1)).1]
  have hom : Layer.omegaLayerR Pr p R Nprev χ₀ t =
      Raw.omLayer Pr p χ₀ (BgR.ofNode B) κ R.kd Nprev t := by
    funext x
    unfold Layer.omegaLayerR Layer.omegaCorrected Layer.corrCoeffR Raw.omLayer Raw.corrCoeff
    rw [hO]
  refine ⟨hG, hom, ?_⟩
  unfold Layer.vLayer Layer.velFormRing; rw [hom]

/-- `diag(1, a) ∘ diag(1, b)` is the identity when `a b = 1`. -/
private theorem runRealised_of_realisedAtRing_aux_diag (a b : ℝ) (hab : a * b = 1) :
    ((EuclideanSpace.proj (0 : Fin 2)).smulRight (e 0) + (EuclideanSpace.proj (1 : Fin 2)).smulRight
      (a • e 1) : R2 →L[ℝ] R2).comp
      ((EuclideanSpace.proj (0 : Fin 2)).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2)).smulRight (b • e 1)) =
      ContinuousLinearMap.id ℝ R2 := by
  ext x i
  fin_cases i <;> simp only [Fin.isValue, e, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.add_comp, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, map_smul, PiLp.single_eq_same, one_smul,
      ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, zero_smul, smul_zero, add_zero,
      zero_ne_one, zero_add, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one,
      mul_zero, ContinuousLinearMap.id_apply, Fin.mk_one]
  rw [mul_comm b a, hab, mul_one]

/-- During the era of layer `m`, the node background follows the recorded node, its velocity is the
recorded node velocity, and `exp (imu)` is the ratio of the distances to the axis now and at
birth. -/
private theorem runRealised_of_realisedAtRing_aux_era {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : Tower.TowerData g κc Pr) (m : ℕ)
    (t₀ : ℝ) (h0 : 0 ≤ T'.pl.tIn m) (hlt : T'.pl.tIn m < t₀)
    (hNK : ∀ s ∈ Icc (T'.pl.tIn m) t₀,
      HasDerivWithinAt (T'.node m) (T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₀) s)
    (hrad : ∀ s ∈ Icc (T'.pl.tIn m) t₀, 0 < g.rad (T'.node m s))
    (hvcont : ContinuousOn (fun s ↦ T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₀)) :
    ∀ u ∈ Icc (T'.pl.tIn m) t₀, (T'.nbg m t₀).xc u = T'.node m u ∧ nodeVel (T'.nbg m t₀).xc u =
      T'.Vlt m u (T'.nodeRel m u) ∧
      Real.exp ((T'.nbg m t₀).imu u) = g.rad (T'.node m u) / g.rad (T'.node m (T'.pl.tIn m)) := by
  set a := T'.pl.tIn m
  have hcl : ∀ s ∈ Icc a t₀, max (min s t₀) a = s := fun s hs ↦ by
    rw [min_eq_left hs.2, max_eq_left hs.1]
  have hxc : ∀ s ∈ Icc a t₀, (T'.nbg m t₀).xc s = T'.node m s := fun s hs ↦ by
    change T'.node m (max (min s t₀) a) + (s - max (min s t₀) a) •
        derivWithin (T'.node m) (Icc a t₀)
        (max (min s t₀) a) = _
    rw [hcl s hs, sub_self, zero_smul, add_zero]
  have hnv : ∀ s ∈ Icc a t₀, nodeVel (T'.nbg m t₀).xc s = T'.Vlt m s (T'.nodeRel m s) :=
    fun s hs ↦ by
    have hd := Tower.TowerData.nbg_mu_eq_aux_clampExt (T'.node m) (fun u ↦
        T'.Vlt m u (T'.nodeRel m u)) a t₀ hlt hNK s hs
    change derivWithin (fun s' ↦ T'.node m (max (min s' t₀) a) + (s' - max (min s' t₀) a) •
      derivWithin (T'.node m) (Icc a t₀) (max (min s' t₀) a)) (Ici 0) s = _
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s (Set.mem_Ici.2 (h0.trans hs.1)))
  have hmuEq : ∀ u ∈ Icc a t₀, (T'.nbg m t₀).mu u =
      (T'.Vlt m u (T'.nodeRel m u)) 1 / g.rad (T'.node m u) := fun u hu ↦ by
    change (nodeVel (T'.nbg m t₀).xc u) 1 / g.rad ((T'.nbg m t₀).xc u) = _
    rw [hnv u hu, hxc u hu]
  have hnodec : ContinuousOn (T'.node m) (Icc a t₀) := fun u hu ↦ (hNK u hu).continuousWithinAt
  have hradc : ContinuousOn (fun u ↦ g.rad (T'.node m u)) (Icc a t₀) := by
    change ContinuousOn (fun u ↦ g.r₀ + (T'.node m u) 1) _
    exact continuousOn_const.add
        (((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous).comp_continuousOn hnodec)
  have hμc : ContinuousOn (T'.nbg m t₀).mu (Icc a t₀) := by
    refine ContinuousOn.congr (f := fun u ↦
        (T'.Vlt m u (T'.nodeRel m u)) 1 / g.rad (T'.node m u)) ?_ hmuEq
    exact ((((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous).comp_continuousOn
        hvcont).div hradc
      fun u hu ↦ (hrad u hu).ne')
  have himu := fun u (_ : u ∈ Icc a t₀) ↦ Layer.Rtil_prop_aux_imu (T'.nbg m t₀) hμc u
  have hlogEq : ∀ u ∈ Icc a t₀, (T'.nbg m t₀).imu u =
      Real.log (g.rad (T'.node m u)) - Real.log (g.rad (T'.node m a)) := by
    have hg : ∀ u ∈ Icc a t₀,
        HasDerivWithinAt (fun u ↦ Real.log (g.rad (T'.node m u)) - Real.log (g.rad (T'.node m a)))
        ((T'.Vlt m u (T'.nodeRel m u)) 1 / g.rad (T'.node m u)) (Icc a t₀) u := by
      intro u hu
      have hr : HasDerivWithinAt (fun u ↦ g.rad (T'.node m u)) ((T'.Vlt m u (T'.nodeRel m u)) 1)
          (Icc a t₀) u := by
        have h1 :=
          ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt u
              (hNK u hu))
        exact (h1.const_add g.r₀).congr (fun s _ ↦ rfl) rfl
      exact (hr.log (hrad u hu).ne').sub_const _
    have hIci : ∀ u ∈ Ico a t₀, Icc a t₀ ∈ 𝓝[Ici u] u := fun u hu ↦
      mem_nhdsWithin.2 ⟨Iio t₀, isOpen_Iio, hu.2, fun s hs ↦ ⟨hu.1.trans hs.2, le_of_lt hs.1⟩⟩
    have hfc : ContinuousOn (T'.nbg m t₀).imu (Icc a t₀) :=
      fun u hu ↦ (himu u hu).continuousWithinAt
    have hgc : ContinuousOn (fun u ↦
        Real.log (g.rad (T'.node m u)) - Real.log (g.rad (T'.node m a))) (Icc a t₀) :=
      fun u hu ↦ (hg u hu).continuousWithinAt
    refine eq_of_has_deriv_right_eq (fun u hu ↦ ?_) (fun u hu ↦
        (hg u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin (hIci u hu)) hfc hgc ?_
    · have h := (himu u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin (hIci u hu)
      rw [hmuEq u ⟨hu.1, hu.2.le⟩] at h; exact h
    · change (∫ s in (T'.nbg m t₀).toBackground.tIn..a, (T'.nbg m t₀).mu s) = _
      rw [sub_self, show (T'.nbg m t₀).toBackground.tIn = a from rfl,
          intervalIntegral.integral_same]
  intro u hu
  refine ⟨hxc u hu, hnv u hu, ?_⟩
  rw [hlogEq u hu, Real.exp_sub, Real.exp_log (hrad u hu), Real.exp_log (hrad _ ⟨le_rfl, hlt.le⟩)]

/-- A node recipe layer vanishes at its entry time. -/
private theorem runRealised_of_realisedAtRing_aux_vanish (Pr : Profiles)
    (p : LayerParams) (χ₀ : R2 → ℝ)
    {κ : ℝ} {g : RingGeom}
    {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B) (Nprev : ℝ) :
    Layer.gamLayer Pr p R Nprev B.tIn = 0 ∧ Layer.omegaLayerR Pr p R Nprev χ₀ B.tIn = 0 := by
  have hP := Layer.layer_vanishes_at_insertion_ring_s_cyl_8_aux_pieces Pr p R Nprev
  have h1 : Layer.gamLayer Pr p R Nprev B.tIn = 0 := by
    funext x
    change (∑ j ∈ Finset.range p.M,
        Layer.Pres2.realTh R.X p.N (Layer.piece Pr p R Nprev (j + 1)) B.tIn x) = 0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    unfold Layer.Pres2.realTh
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    rw [(hP (j + 1) l q x).1, zero_mul]
  have h2 : Layer.omegaPiecesR Pr p R Nprev B.tIn = 0 := by
    funext x
    change (∑ j ∈ Finset.range p.M,
        Layer.Pres2.realOm R.X p.N (Layer.piece Pr p R Nprev (j + 1)) B.tIn x) = 0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    unfold Layer.Pres2.realOm
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    rw [(hP (j + 1) l q x).2, zero_mul]
  have h3 : Layer.corrCoeffR (Layer.omegaPiecesR Pr p R Nprev) B.tIn = 0 := by
    change -(∫ x, Layer.omegaPiecesR Pr p R Nprev B.tIn x) = 0
    rw [h2]; simp
  refine ⟨h1, ?_⟩
  funext x
  change Layer.omegaPiecesR Pr p R Nprev B.tIn x +
      Layer.corrCoeffR (Layer.omegaPiecesR Pr p R Nprev)
      B.tIn * χ₀ x = 0
  rw [h2, h3]; simp

/-- From the base and node kinematics of the tower: `κc > 0`, the nodes stay off the axis, and the
node velocity is continuous on the era. -/
theorem runRealised_of_realisedAtRing_aux_inputs (Cg : ℝ → ℝ) (b : Tower.RingBaseParams g)
    (T' : Tower.TowerData g κc Pr)
    (hB : T'.BaseOKRing Cg b) (k : ℕ) (τ : ℝ) (hNK : T'.NodeKinematics k τ) (m : ℕ) (hm : m ≤ k + 1)
    (t₀ : ℝ) (ht : t₀ ≤ τ)
    (hok : ∀ s ∈ Icc (T'.pl.tIn m) t₀, g.NodeOK (T'.node m s)) :
    0 < κc ∧ (∀ s ∈ Icc (T'.pl.tIn m) t₀, 0 < g.rad (T'.node m s)) ∧
      ContinuousOn (fun s ↦ T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₀) := by
  refine ⟨?_, fun s hs ↦ ?_, (hNK.nodes_cont m hm).mono (Icc_subset_Icc le_rfl ht)⟩
  · rw [hB.kapC_eq]
    change 0 < kappa0 g b.Gbar0
    unfold kappa0
    exact div_pos (mul_pos two_pos b.Gbar0_pos) (pow_pos g.r₀_pos 3)
  · have hx := hok s hs
    have h1 : |T'.node m s 1| ≤ ‖T'.node m s‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T'.node m s) 1
    have h2 := g.R₀_le
    have h3 := g.r₀_pos
    unfold RingGeom.NodeOK at hx
    change 0 < g.r₀ + T'.node m s 1
    have := neg_abs_le (T'.node m s 1)
    linarith

/-- The same inputs from a regular run, together with `0 ≤ tIn m`. -/
theorem runRealised_of_realisedAtRing_aux_inputs_reg (Cg : ℝ → ℝ) (b : Tower.RingBaseParams g)
    (T' : Tower.TowerData g κc Pr)
    (hB : T'.BaseOKRing Cg b) (k : ℕ) (τ t₁ : ℝ) (hNK : T'.NodeKinematics k τ)
    (hreg : T'.RunRegular k t₁)
    (m : ℕ) (hm : m ≤ k + 1) (t₀ : ℝ) (ht : t₀ ≤ τ) (ht₁ : t₀ ≤ t₁) :
    0 < κc ∧ 0 ≤ T'.pl.tIn m ∧ (∀ s ∈ Icc (T'.pl.tIn m) t₀, 0 < g.rad (T'.node m s)) ∧
      ContinuousOn (fun s ↦ T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₀) := by
  obtain ⟨h1, h2, h3⟩ := runRealised_of_realisedAtRing_aux_inputs Pr Cg b T' hB k τ hNK m hm t₀ ht
    fun s hs ↦ hreg.nodesOK m hm s ⟨hs.1, hs.2.trans ht₁⟩
  exact ⟨h1, hreg.tIn_nonneg m hm, h2, h3⟩

/-- If the tower realises layer `m` on the ring up to `t₀`, the layer is realised by the recipe on
the run data (`RunRealised`), and the node background agrees with `runBgR` on the era. -/
theorem runRealised_of_realisedAtRing (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T' : Tower.TowerData g κc Pr)
    (m : ℕ) (t₀ horizon : ℝ) (hera : T'.pl.tIn m ≤ t₀) (hτ : t₀ ≤ horizon)
    (hNK : ∀ s ∈ Icc (T'.pl.tIn m) t₀,
      HasDerivWithinAt (T'.node m) (T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₀) s)
    (hκ : 0 < κc) (h0 : 0 ≤ T'.pl.tIn m)
    (hrad : ∀ s ∈ Icc (T'.pl.tIn m) t₀, 0 < g.rad (T'.node m s))
    (hvcont : ContinuousOn (fun s ↦ T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₀))
    (hR : T'.RealisedAtRing Kop χ₀ m t₀) :
    RunRealised Kop Pr (recipeOps g Pr κc χ₀ hχ) T' m t₀ horizon ∧
    (∀ t' ∈ Icc (T'.pl.tIn m) t₀,
      (T'.pl.tIn m < t₀ → (T'.nbg m t₀).U t' = (runBgR Pr T' m horizon).U t') ∧
      (T'.nbg m t₀).Th t' = (runBgR Pr T' m horizon).Th t' ∧ (T'.nbg m t₀).Om t' =
        (runBgR Pr T' m horizon).Om t') := by
  classical
  obtain ⟨R, hKR, hθ, hom, hu, -, -, -⟩ := hR
  have hcl : ∀ s ∈ Icc (T'.pl.tIn m) t₀, max (min s t₀) (T'.pl.tIn m) = s := fun s hs ↦ by grind
  have hxc : ∀ s ∈ Icc (T'.pl.tIn m) t₀, (T'.nbg m t₀).xc s = T'.node m s := fun s hs ↦ by
    change T'.node m (max (min s t₀) (T'.pl.tIn m)) + (s - max (min s t₀) (T'.pl.tIn m)) • _ = _
    rw [hcl s hs, sub_self, zero_smul, add_zero]
  have hTh : ∀ s ∈ Icc (T'.pl.tIn m) t₀, (T'.nbg m t₀).Th s = (runBgR Pr T' m horizon).Th s :=
    fun s hs ↦ by
    funext x
    change T'.GamFlat m (min s t₀) (T'.nodeRel m (max (min s t₀) (T'.pl.tIn m)) + x) =
        T'.GamFlat m s (x + T'.nodeRel m s)
    rw [hcl s hs, min_eq_left hs.2, add_comm]
  have hOm : ∀ s ∈ Icc (T'.pl.tIn m) t₀, (T'.nbg m t₀).Om s = (runBgR Pr T' m horizon).Om s :=
    fun s hs ↦ by
    funext x
    change T'.Wlt m (min s t₀) (T'.nodeRel m (max (min s t₀) (T'.pl.tIn m)) + x) =
        T'.Wlt m s (x + T'.nodeRel m s)
    rw [hcl s hs, min_eq_left hs.2, add_comm]
  have hXt : ∀ (R' : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m t₀)), T'.IsKinOnRing m t₀ R' →
      ∀ s ∈ Icc (T'.pl.tIn m) t₀, R'.Xt s = Analysis.jet (T'.pl.P m).M (T'.pl.X m s) :=
        fun R' hKR' s hs ↦ by
    have hXe : T'.pl.X m s = Analysis.Poly.eval (R'.Xt s) := by
      funext x; exact (hKR'.X_eq s hs x).symm
    rw [hXe]; exact (Analysis.D3_1_jet_eval (T'.pl.P m).M (R'.Xt s)).symm
  have hkd := fun t ↦ runRealised_of_realisedAtRing_aux_kd Kop Pr (T'.pl.P m) χ₀ R
      (T'.pl.N (m - 1)) t
  have hcoefW : ∀ (R' : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m t₀)),
      T'.IsKinOnRing m t₀ R' →
      ∀ t ∈ Icc (T'.pl.tIn m) t₀, Raw.adOf (BgR.ofNode (T'.nbg m t₀)) R'.kd t = R'.ad t ∧
        Raw.bdOf (BgR.ofNode (T'.nbg m t₀)) κc R'.kd t = R'.bd t := by
    intro R' hKR' t ht
    obtain ⟨hea, heb⟩ := hKR'.exact t ht
    refine ⟨hea.symm, ?_⟩
    change Layer.bCoef R'.Xt t * ((T'.nbg m t₀).kappaC t / κc) = R'.bd t
    have h' : R'.bd t = (T'.nbg m t₀).kappaC t * Layer.bCoef R'.Xt t / κc := by
      rw [eq_div_iff hκ.ne', mul_comm]; exact heb
    rw [h']; ring
  rcases eq_or_lt_of_le hera with hdeg | hlt
  · subst hdeg
    have hmem : T'.pl.tIn m ∈ Icc (T'.pl.tIn m) (T'.pl.tIn m) := ⟨le_rfl, le_rfl⟩
    have hsing : ∀ t' ∈ Icc (T'.pl.tIn m) (T'.pl.tIn m), t' = T'.pl.tIn m :=
      fun t' ht' ↦ le_antisymm ht'.2 ht'.1
    obtain ⟨hg0, hom0⟩ := runRealised_of_realisedAtRing_aux_vanish Pr (T'.pl.P m) χ₀ R
        (T'.pl.N (m - 1))
    change Layer.gamLayer Pr (T'.pl.P m) R (T'.pl.N (m - 1)) (T'.pl.tIn m) = 0 at hg0
    change Layer.omegaLayerR Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ (T'.pl.tIn m) = 0 at hom0
    have hcf1 : T'.conjFactor m (T'.pl.tIn m) = 1 := by
      unfold Tower.TowerData.conjFactor; exact div_self (hrad _ hmem).ne'
    have hPhi_aa : T'.pl.Phi m (T'.pl.tIn m) (T'.pl.tIn m) = ContinuousLinearMap.id ℝ R2 := by
      rw [← hKR.Phi_eq _ hmem _ hmem]; exact R.flow.init _ hmem
    have himu0 : (T'.nbg m (T'.pl.tIn m)).imu (T'.pl.tIn m) = 0 := intervalIntegral.integral_same
    have hRhat_aa : T'.pl.Rhat m (T'.pl.tIn m) (T'.pl.tIn m) = ContinuousLinearMap.id ℝ R2 := by
      rw [← hKR.Rtil_eq _ hmem _ hmem]
      unfold Layer.NodeRecipeKin.Rtil
      rw [R.prop.init _ hmem, ContinuousLinearMap.id_comp, himu0, neg_zero,
        runRealised_of_realisedAtRing_aux_diag _ _ (by rw [Real.exp_zero, mul_one])]
    have hRhatK_aa : (runKin Pr T' m).Rhat (T'.pl.tIn m) (T'.pl.tIn m) =
        ContinuousLinearMap.id ℝ R2 := by
      change (runConjDiag Pr T' m (T'.pl.tIn m)).comp
          ((T'.pl.Rhat m (T'.pl.tIn m) (T'.pl.tIn m)).comp
        (runConjDiagInv Pr T' m (T'.pl.tIn m))) = _
      rw [hRhat_aa, ContinuousLinearMap.id_comp]
      unfold runConjDiag runConjDiagInv
      rw [hcf1, inv_one]; exact runRealised_of_realisedAtRing_aux_diag _ _ (by norm_num)
    let Bs : Layer.NodeBackground g :=
      ⟨{ (runBgR Pr T' m horizon).toBackground with τ := T'.pl.tIn m },
        fun t ↦ T'.node m (T'.pl.tIn m) + (t - T'.pl.tIn m) • T'.Vlt m (T'.pl.tIn m)
          (T'.nodeRel m (T'.pl.tIn m))⟩
    have hsub : (Icc Bs.tIn Bs.τ).Subsingleton := by
      change (Icc (T'.pl.tIn m) (T'.pl.tIn m)).Subsingleton; rw [Icc_self];
          exact subsingleton_singleton
    have hsingB : ∀ s ∈ Icc Bs.tIn Bs.τ, s = T'.pl.tIn m := fun s hs ↦ le_antisymm hs.2 hs.1
    have hdatum : (runKin Pr T' m).Xt (T'.pl.tIn m) =
        Layer.phaseDatum Bs.toBackground (T'.pl.P m).M := by
      change Analysis.jet (T'.pl.P m).M (T'.pl.X m (T'.pl.tIn m)) = _
      have hd := R.phase.datum
      change R.Xt (T'.pl.tIn m) = _ at hd
      rw [← hXt R hKR _ hmem, hd]; rfl
    let Rs : Layer.NodeRecipeKin κc (T'.pl.P m).M Bs :=
      ⟨(runKin Pr T' m).Xt, (runKin Pr T' m).Phi, R.ad, R.bd, (runKin Pr T' m).Rhat,
        ⟨fun t _ ↦
          BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _ hsub t,
            hdatum⟩,
        ⟨fun s hs ↦ by rw [hsingB s hs]; exact hPhi_aa, fun s _ t _ ↦
          BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _ hsub t⟩,
        ⟨fun s hs ↦ by rw [hsingB s hs]; exact hRhatK_aa, fun s _ t _ ↦
          BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _ hsub t⟩⟩
    have hv₀ : nodeVel Bs.xc (T'.pl.tIn m) =
        T'.Vlt m (T'.pl.tIn m) (T'.nodeRel m (T'.pl.tIn m)) := by
      have h : HasDerivAt Bs.xc (T'.Vlt m (T'.pl.tIn m) (T'.nodeRel m (T'.pl.tIn m)))
          (T'.pl.tIn m) := by
        have := ((hasDerivAt_id (T'.pl.tIn m)).sub_const (T'.pl.tIn m)).smul_const
          (T'.Vlt m (T'.pl.tIn m) (T'.nodeRel m (T'.pl.tIn m)))
        have h2 := this.const_add (T'.node m (T'.pl.tIn m))
        simp only [id, one_smul] at h2
        change HasDerivAt (fun t ↦ T'.node m (T'.pl.tIn m) + (t - T'.pl.tIn m) •
            T'.Vlt m (T'.pl.tIn m) (T'.nodeRel m (T'.pl.tIn m)))
          (T'.Vlt m (T'.pl.tIn m) (T'.nodeRel m (T'.pl.tIn m))) (T'.pl.tIn m)
        exact h2
      exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 _ (Set.mem_Ici.2 h0))
    have hDA : DataAgreeR (runBgR Pr T' m horizon) (BgR.ofNode Bs) (runKin Pr T' m) Rs.kd
        (T'.pl.tIn m) := by
      refine ⟨⟨rfl, rfl, rfl, fun s _ ↦ ⟨rfl, rfl, rfl⟩⟩,
          ⟨fun s _ ↦ rfl, fun s _ s' _ ↦ ⟨rfl, rfl⟩⟩, fun s hs ↦ ?_⟩
      have hs' : s = T'.pl.tIn m := le_antisymm hs.2 hs.1
      subst hs'
      refine ⟨?_, ?_⟩
      · change T'.node m (T'.pl.tIn m) = T'.node m (T'.pl.tIn m) + (T'.pl.tIn m - T'.pl.tIn m) • _
        rw [sub_self, zero_smul, add_zero]
      · change T'.Vlt m (T'.pl.tIn m) (T'.nodeRel m (T'.pl.tIn m)) = nodeVel Bs.xc (T'.pl.tIn m)
        rw [hv₀]
    have hC0 := raw_causal g Pr κc χ₀ (T'.pl.P m) (runBgR Pr T' m horizon) (BgR.ofNode Bs)
        (runKin Pr T' m) Rs.kd
      (T'.pl.N (m - 1)) (T'.pl.tIn m) rfl le_rfl hDA
    have hkds := runRealised_of_realisedAtRing_aux_kd Kop Pr (T'.pl.P m) χ₀ Rs
        (T'.pl.N (m - 1)) (T'.pl.tIn m)
    obtain ⟨hg0s, hom0s⟩ := runRealised_of_realisedAtRing_aux_vanish Pr (T'.pl.P m) χ₀ Rs
        (T'.pl.N (m - 1))
    change Layer.gamLayer Pr (T'.pl.P m) Rs (T'.pl.N (m - 1)) (T'.pl.tIn m) = 0 at hg0s
    change Layer.omegaLayerR Pr (T'.pl.P m) Rs (T'.pl.N (m - 1)) χ₀ (T'.pl.tIn m) = 0 at hom0s
    have hG0 : Raw.GamLayer Pr (T'.pl.P m) (runBgR Pr T' m horizon) κc (runKin Pr T' m)
        (T'.pl.N (m - 1)) (T'.pl.tIn m) = 0 := by
      rw [hC0.1]; exact hkds.1.symm.trans hg0s
    have hO0 : Raw.omLayer Pr (T'.pl.P m) χ₀ (runBgR Pr T' m horizon) κc (runKin Pr T' m)
        (T'.pl.N (m - 1)) (T'.pl.tIn m) = 0 := by
      rw [hC0.2.1]; exact hkds.2.1.symm.trans hom0s
    refine ⟨⟨fun t' ht' x ↦ ?_, fun t' ht' x ↦ ?_, fun t' ht' x ↦ ?_, fun R' hKR' t' ht' ↦ ?_⟩,
      fun t' ht' ↦ ⟨fun h ↦ absurd h (lt_irrefl _), hTh t' ht', hOm t' ht'⟩⟩
    · obtain rfl := hsing t' ht'
      have h1 := hθ _ hmem (x + T'.nodeRel m (T'.pl.tIn m))
      rw [add_sub_cancel_right] at h1
      rw [h1]
      change Layer.gamLayer Pr (T'.pl.P m) R (T'.pl.N (m - 1)) (T'.pl.tIn m) x =
        Raw.GamLayer Pr (T'.pl.P m) (runBgR Pr T' m horizon) κc (runKin Pr T' m) (T'.pl.N (m - 1))
          (T'.pl.tIn m) x
      rw [hG0, hg0]
    · obtain rfl := hsing t' ht'
      have h1 := hom _ hmem (x + T'.nodeRel m (T'.pl.tIn m))
      rw [add_sub_cancel_right] at h1
      rw [h1]
      change Layer.omegaLayerR Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ (T'.pl.tIn m) x =
        Raw.omLayer Pr (T'.pl.P m) χ₀ (runBgR Pr T' m horizon) κc (runKin Pr T' m) (T'.pl.N (m - 1))
          (T'.pl.tIn m) x
      rw [hO0, hom0]
    · obtain rfl := hsing t' ht'
      have h1 := hu _ hmem (x + T'.nodeRel m (T'.pl.tIn m))
      rw [add_sub_cancel_right] at h1
      rw [h1, (hkd _).2.2, hxc _ hmem]
      change KN Kop (T'.node m (T'.pl.tIn m))
          (Raw.omLayer Pr (T'.pl.P m) χ₀ (BgR.ofNode (T'.nbg m (T'.pl.tIn m))) κc R.kd
            (T'.pl.N (m - 1)) (T'.pl.tIn m)) x =
        KN Kop (T'.node m (T'.pl.tIn m))
          (Raw.omLayer Pr (T'.pl.P m) χ₀ (runBgR Pr T' m horizon) κc (runKin Pr T' m)
            (T'.pl.N (m - 1)) (T'.pl.tIn m)) x
      rw [hO0, ← (hkd _).2.1, hom0]
    · obtain rfl := hsing t' ht'
      obtain ⟨ha, hb⟩ := hcoefW R' hKR' _ hmem
      have hXR : (runKin Pr T' m).Xt (T'.pl.tIn m) = R'.Xt (T'.pl.tIn m) :=
        (hXt R' hKR' _ hmem).symm
      have hTha : (runBgR Pr T' m horizon).toBackground.Th (T'.pl.tIn m) =
          (T'.nbg m (T'.pl.tIn m)).toBackground.Th (T'.pl.tIn m) := (hTh _ hmem).symm
      have hGa : (runBgR Pr T' m horizon).toBackground.G (T'.pl.tIn m) =
          (T'.nbg m (T'.pl.tIn m)).toBackground.G (T'.pl.tIn m) := by
        unfold Layer.Background.G; rw [hTha]
      have hAf : (runBgR Pr T' m horizon).toBackground.Aflat =
          (T'.nbg m (T'.pl.tIn m)).toBackground.Aflat := by
        change ‖(runBgR Pr T' m horizon).toBackground.G (T'.pl.tIn m)‖ =
            ‖(T'.nbg m (T'.pl.tIn m)).toBackground.G (T'.pl.tIn m)‖
        rw [hGa]
      have hkap : (runBgR Pr T' m horizon).kappaC (T'.pl.tIn m) =
          (BgR.ofNode (T'.nbg m (T'.pl.tIn m))).kappaC (T'.pl.tIn m) := by
        change 2 * (runBgR Pr T' m horizon).toBackground.Th (T'.pl.tIn m) 0 /
            g.rad ((runBgR Pr T' m horizon).xc (T'.pl.tIn m)) ^ 3 =
          2 * (T'.nbg m (T'.pl.tIn m)).toBackground.Th (T'.pl.tIn m) 0 /
            g.rad ((T'.nbg m (T'.pl.tIn m)).xc (T'.pl.tIn m)) ^ 3
        rw [hTha, hxc _ hmem]; rfl
      constructor
      · rw [← ha]
        change Layer.aCoef (runBgR Pr T' m horizon).toBackground (runKin Pr T' m).Xt (T'.pl.tIn m) =
          Layer.aCoef (T'.nbg m (T'.pl.tIn m)).toBackground R'.Xt (T'.pl.tIn m)
        unfold Layer.aCoef Layer.xiN; rw [hXR, hGa, hAf]
      · rw [← hb]
        change Layer.bCoef (runKin Pr T' m).Xt (T'.pl.tIn m) *
            ((runBgR Pr T' m horizon).kappaC (T'.pl.tIn m) / κc) =
          Layer.bCoef R'.Xt (T'.pl.tIn m) *
            ((BgR.ofNode (T'.nbg m (T'.pl.tIn m))).kappaC (T'.pl.tIn m) / κc)
        unfold Layer.bCoef Layer.xiN; rw [hXR, hkap]
  · have hera' := runRealised_of_realisedAtRing_aux_era T' m t₀ h0 hlt hNK hrad hvcont
    have hU : ∀ s ∈ Icc (T'.pl.tIn m) t₀, (T'.nbg m t₀).U s = (runBgR Pr T' m horizon).U s :=
      fun s hs ↦ by
      funext x
      change T'.Vlt m (min s t₀) (T'.nodeRel m (max (min s t₀) (T'.pl.tIn m)) + x) -
          derivWithin (T'.node m) (Icc (T'.pl.tIn m) t₀) (max (min s t₀) (T'.pl.tIn m)) =
        T'.Vlt m s (x + T'.nodeRel m s) - T'.Vlt m s (T'.nodeRel m s)
      rw [hcl s hs, min_eq_left hs.2, add_comm, (hNK s hs).derivWithin (uniqueDiffOn_Icc hlt s hs)]
    have hcf : ∀ u ∈ Icc (T'.pl.tIn m) t₀, T'.conjFactor m u = Real.exp ((T'.nbg m t₀).imu u) :=
      fun u hu ↦ by
      unfold Tower.TowerData.conjFactor; rw [(hera' u hu).2.2]
    have hRhat : ∀ (R' : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m t₀)),
        T'.IsKinOnRing m t₀ R' →
        ∀ s ∈ Icc (T'.pl.tIn m) t₀, ∀ s' ∈ Icc (T'.pl.tIn m) t₀, R'.Rhat s s' =
          (runKin Pr T' m).Rhat s s' := by
      intro R' hKR' s hs s' hs'
      have hRt := hKR'.Rtil_eq s' hs' s hs
      change R'.Rhat s s' = (runConjDiag Pr T' m s).comp
          ((T'.pl.Rhat m s s').comp (runConjDiagInv Pr T' m s'))
      rw [← hRt]
      unfold Layer.NodeRecipeKin.Rtil runConjDiag runConjDiagInv
      rw [hcf s hs, hcf s' hs']
      simp only [ContinuousLinearMap.comp_assoc]
      rw [runRealised_of_realisedAtRing_aux_diag _ _ (mul_inv_cancel₀ (Real.exp_pos _).ne'),
          ContinuousLinearMap.comp_id,
        ← ContinuousLinearMap.comp_assoc,
        runRealised_of_realisedAtRing_aux_diag _ _
          (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]),
        ContinuousLinearMap.id_comp]
    have hDA : ∀ (R' : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m t₀)), T'.IsKinOnRing m t₀ R' →
        ∀ t ∈ Icc (T'.pl.tIn m) t₀, DataAgreeR (BgR.ofNode (T'.nbg m t₀)) (runBgR Pr T' m horizon)
          R'.kd (runKin Pr T' m) t := by
      intro R' hKR' t ht
      have hsub : ∀ s, s ∈ Icc (T'.pl.tIn m) t → s ∈ Icc (T'.pl.tIn m) t₀ :=
        fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
      refine ⟨⟨rfl, rfl, rfl, fun s hs ↦ ⟨hTh s (hsub s hs), hU s (hsub s hs), hOm s (hsub s hs)⟩⟩,
        ⟨fun s hs ↦ hXt R' hKR' s (hsub s hs), fun s hs s' hs' ↦
          ⟨hKR'.Phi_eq s' (hsub s' hs') s (hsub s hs),
            hRhat R' hKR' s (hsub s hs) s' (hsub s' hs')⟩⟩,
        fun s hs ↦ ⟨hxc s (hsub s hs), (hera' s (hsub s hs)).2.1⟩⟩
    have hC :=
      fun (R' : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m t₀)) (hKR' : T'.IsKinOnRing m t₀ R')
        (t : ℝ) (ht : t ∈ Icc (T'.pl.tIn m) t₀) ↦
      raw_causal g Pr κc χ₀ (T'.pl.P m) (BgR.ofNode (T'.nbg m t₀)) (runBgR Pr T' m horizon) R'.kd
        (runKin Pr T' m)
        (T'.pl.N (m - 1)) t rfl ht.1 (hDA R' hKR' t ht)
    refine ⟨⟨fun t' ht' x ↦ ?_, fun t' ht' x ↦ ?_, fun t' ht' x ↦ ?_, fun R' hKR' t' ht' ↦ ?_⟩,
      fun t' ht' ↦ ⟨fun _ ↦ hU t' ht', hTh t' ht', hOm t' ht'⟩⟩
    · have h1 := hθ t' ht' (x + T'.nodeRel m t')
      rw [add_sub_cancel_right] at h1
      rw [h1, (hkd t').1, (hC R hKR t' ht').1]; rfl
    · have h1 := hom t' ht' (x + T'.nodeRel m t')
      rw [add_sub_cancel_right] at h1
      rw [h1, (hkd t').2.1, (hC R hKR t' ht').2.1]; rfl
    · have h1 := hu t' ht' (x + T'.nodeRel m t')
      rw [add_sub_cancel_right] at h1
      rw [h1, (hkd t').2.2, hxc t' ht', (hC R hKR t' ht').2.1]; rfl
    · have hc := hC R' hKR' t' ht'
      obtain ⟨ha, hb⟩ := hcoefW R' hKR' t' ht'
      exact ⟨by rw [← ha]; exact hc.2.2.1.symm, by rw [← hb]; exact hc.2.2.2.symm⟩

/-- The components of `historyOf`: ψ, the base vorticity amplitude, the base phase offset, the
centre, the nodes, and the phase jets and propagators of each layer, read off the recorded tower. -/
theorem historyOf_reads_fields (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ)
    (pn : LayerParams) (horizon s : ℝ) :
    (historyOf T T' b k pn horizon s).1 = T'.pl.ψ s ∧
    (historyOf T T' b k pn horizon s).2.1 = T'.pl.Om0 s ∧
    (historyOf T T' b k pn horizon s).2.2.1 = T'.basePhaseOff s ∧
    (historyOf T T' b k pn horizon s).2.2.2.1 = T'.xc s ∧
    (∀ j : Fin (k + 2), (historyOf T T' b k pn horizon s).2.2.2.2.1 j =
      T'.node j.val (max s (T.pl.tIn j.val))) ∧
    (∀ i : Fin (k + 1), i.val + 1 ≤ k →
      ((historyOf T T' b k pn horizon s).2.2.2.2.2 i).1 =
          Analysis.jet ((if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).M)
            (T'.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1)))) ∧
      ((historyOf T T' b k pn horizon s).2.2.2.2.2 i).2.1 =
          T'.pl.Phi (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) ∧
      ((historyOf T T' b k pn horizon s).2.2.2.2.2 i).2.2 =
          T'.pl.Rhat (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1))) := by
  exact ⟨rfl, rfl, rfl, rfl, fun j ↦ rfl, fun i _ ↦ ⟨rfl, rfl, rfl⟩⟩

end Evolution
end Ring
end EulerBlowup
