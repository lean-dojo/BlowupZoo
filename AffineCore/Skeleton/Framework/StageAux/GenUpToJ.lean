/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong

public import AffineCore.Skeleton.Framework.StageAux.GenUpToA
import AffineCore.Framework.ODE.ZeroExtend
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
import Mathlib.Topology.Sheaves.Init

/-!
# Lemma S (J) across a generic stage

Part (J) of Lemma S is the smoothness of the skeleton: the flow maps, their inverses, the covectors,
tilts and amplitudes are `C^∞` on their windows, `psidot`, `Dbelow` and `Gbelow` are `C^∞`, and the
amplitude of each new layer hits `N^{β - 1}` first at `tA` with positive speed. `J_continue` extends
its induction form `JunctionRegularityUpTo` across stage `n + 2`. The stage trajectory is smooth on
its window (`stage_facts`), the readout pieces of consecutive stages glue (`glue2`, `glue3`,
`layers_continue`), and the ramped terms of `Dbelow` and `Gbelow` are smooth because each ramp is
smooth and flat before its planting time (`ramp_smooth_flat`, `term_smooth`, `readings_terms`).
-/

public section

noncomputable section

open Set

open scoped ContDiff

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenUpToJ

/-- A function `C^∞` on `[c, T₀)`, on `[a, b]` around `T₀` and on `[T₀, T₁)` is `C^∞` on
`[c, T₁)`. -/
private theorem glue3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    {c a b T₀ T₁ : ℝ} (ha : a < T₀) (hb : T₀ < b)
    (hH : ContDiffOn ℝ ∞ f (Ico c T₀)) (hJ : ContDiffOn ℝ ∞ f (Icc a b))
    (hS : ContDiffOn ℝ ∞ f (Ico T₀ T₁)) : ContDiffOn ℝ ∞ f (Ico c T₁) := by
  intro x hx
  have hxT1 : x < T₁ := hx.2
  rcases lt_or_ge x T₀ with hlt | hge
  · have hxH : x ∈ Ico c T₀ := ⟨hx.1, hlt⟩
    refine (hH x hxH).mono_of_mem_nhdsWithin ?_
    refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)) fun y hy ↦ ?_
    exact ⟨hy.1.1, hy.2⟩
  · rcases lt_or_ge x b with hxb | hxb
    · refine (hJ x ⟨(ha.trans_le hge).le, hxb.le⟩).mono_of_mem_nhdsWithin ?_
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioo_mem_nhds (ha.trans_le hge) hxb))
        fun y hy ↦ ⟨hy.2.1.le, hy.2.2.le⟩
    · have hxT : T₀ < x := hb.trans_le hxb
      refine (hS x ⟨hxT.le, hxT1⟩).mono_of_mem_nhdsWithin ?_
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hxT))
        fun y hy ↦ ⟨le_of_lt hy.2, hy.1.2⟩

/-- From the stage conclusions and the stage index on the window, the readout `M`, `Minv`, `Θ`, `Ω`,
`ζ` and the other layer fields of every layer are `C^∞` on the window of stage `m`. -/
private theorem stage_facts (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    {D : Protocol.StageSetup.StageRunData m} (hP : P.Admissible)
    (hN : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0)
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m) D)
    (h0 : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m)
    (hidx : ∀ t ∈ Ico (Protocol.Readout.tIn
      (Protocol.protocolData W.CS P N1 k) m)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (m + 1)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m) :
    ContDiffOn ℝ ∞ (Protocol.readout W P N1 k).psidot
      (Ico (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) ∧
    ∀ i : Fin (m + 1),
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).M (i.val + 1))
        (Ico (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Minv (i.val + 1))
        (Ico (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Theta (i.val + 1))
        (Ico (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Omega (i.val + 1))
        (Ico (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).zeta (i.val + 1))
        (Ico (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) := by
  have hpf := ReadoutAlong.profileFacts_protocolData (CS := W.CS) hP N1 k
  have hth := ReadoutAlong.thresholds_protocolData W.CS P N1 k
  have hNm : ∀ i : Fin (m + 1),
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P.Nlay i ≠ 0 := by
    intro i; rw [ReadoutAlong.stageSetup_P_Nlay]; exact hN _ (Nat.succ_le_succ (Nat.zero_le _))
  obtain ⟨etIn, -, -, etB, -, etraj, eP⟩ :=
    Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) m
  have hsol := traj_solves hC
  have hf :=
    Regularity.contDiffOn_field
        (P := (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P)
        (th := (Protocol.protocolData W.CS P N1 k).th)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).clock
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).frozenAt
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).lam
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) hth
      hpf.eta_smooth hpf.eta2_smooth hNm
  have hx : ContDiffOn ℝ ∞ ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).traj
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) :=
    hsol.contDiffOn (hf.mono fun p hp ↦ Regularity.mem_W.2 hp.2)
  have hsub : Ico (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) ⊆
      Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :=
    Ico_subset_Icc_self
  have hgraph : ContDiffOn ℝ ∞ (fun t ↦
      (t, (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t))
      (Ico (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) :=
    contDiffOn_id.prodMk (hx.mono hsub)
  have hmaps : MapsTo (fun t ↦
      (t, (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t))
      (Ico (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
      (Regularity.W (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P
        (Protocol.protocolData W.CS P N1 k).th) :=
    fun t ht ↦ Regularity.mem_W.2 (hsol.mem t (hsub ht))
  have hidx' :
      ∀ t ∈ Ico (Protocol.Readout.stageSetup
        (Protocol.protocolData W.CS P N1 k) m).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m := fun t ht ↦
    hidx t ⟨by rw [etIn]; exact ht.1, by rw [Protocol.tIn_succ, etB]; exact ht.2⟩
  have hH0 :
      ∀ t ∈ Ico (Protocol.Readout.stageSetup
        (Protocol.protocolData W.CS P N1 k) m).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (Protocol.protocolData W.CS P N1 k).H0.tin ≤ t := fun t ht ↦
    h0.trans (by rw [etIn]; exact ht.1)
  refine ⟨?_, fun i ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · refine (contDiff_fst.comp_contDiffOn (hf.comp hgraph hmaps)).congr (fun t ht ↦ ?_)
    rw [Bridge.readout_psidot_eq W P N1 k (hH0 t ht) (hidx' t ht), etraj]
    rfl
  · exact ((Regularity.contDiff_M i).comp_contDiffOn hgraph).congr
      (fun t ht ↦ by rw [← etraj]; exact Bridge.readout_M_eq W P N1 k (hidx' t ht) i)
  · have hM : ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).M (i.val + 1))
        (Ico (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) :=
      ((Regularity.contDiff_M i).comp_contDiffOn hgraph).congr
        (fun t ht ↦ by rw [← etraj]; exact Bridge.readout_M_eq W P N1 k (hidx' t ht) i)
    have hdet :
        ∀ t ∈ Ico (Protocol.Readout.stageSetup
          (Protocol.protocolData W.CS P N1 k) m).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
        Mat2.det ((Protocol.readout W P N1 k).M (i.val + 1) t) ≠ 0 := by
      intro t ht
      rw [Bridge.readout_M_eq W P N1 k (hidx' t ht) i, etraj]
      exact Regularity.det_ne hth (hmaps ht) i
    exact JunctionInstance.contDiffOn_transpose (JunctionInstance.contDiffOn_cotrans_curve hM hdet)
  · exact ((Regularity.contDiff_Theta i).comp_contDiffOn hgraph).congr
      (fun t ht ↦ by rw [← etraj]; exact Bridge.readout_Theta_eq W P N1 k (hidx' t ht) i)
  · exact ((Regularity.contDiff_Omega i).comp_contDiffOn hgraph).congr
      (fun t ht ↦ by rw [← etraj]; exact Bridge.readout_Omega_eq W P N1 k (hidx' t ht) i)
  · exact ((Regularity.contDiffOn_zeta hth i).comp hgraph hmaps).congr
      (fun t ht ↦ by rw [← etraj, ← eP]; exact Bridge.readout_zeta_eq W P N1 k (hidx' t ht) i)

/-- A function `C^∞` on `[a, b]` and on `[T₀, T₁)` with `T₀ < b` is `C^∞` on `(a, T₁)`. -/
private theorem glue2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    {a b T₀ T₁ : ℝ} (hb : T₀ < b)
    (hJ : ContDiffOn ℝ ∞ f (Icc a b)) (hS : ContDiffOn ℝ ∞ f (Ico T₀ T₁)) :
    ContDiffOn ℝ ∞ f (Ioo a T₁) := by
  intro x hx
  have hxT1 : x < T₁ := hx.2
  rcases lt_or_ge x b with hxb | hxb
  · refine (hJ x ⟨hx.1.le, hxb.le⟩).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioo_mem_nhds hx.1 hxb))
      fun y hy ↦ ⟨hy.2.1.le, hy.2.2.le⟩
  · have hxT : T₀ < x := hb.trans_le hxb
    refine (hS x ⟨hxT.le, hxT1⟩).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hxT))
      fun y hy ↦ ⟨le_of_lt hy.2, hy.1.2⟩

/-- The smoothness of the layer fields and of `psidot` extends to `tB (n + 2)`, and `ψ` is `C^∞` on
an interval around the new planting time up to `tB (n + 2)`. -/
private theorem layers_continue (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    {D : Protocol.StageSetup.StageRunData (n + 1)} (hP : P.Admissible)
    (hN : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0)
    (hND : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hlamMax : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax)
      (hta : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hΓ : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam)
    (hΛ : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam)
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)) D)
    (hΓ2 : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam)
    (hΛ2 : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Lam)
    (h0n : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
    (hidxL : ∀ t ∈ Ico (Protocol.Readout.tIn
      (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n)
    (hidxR : ∀ t ∈ Ico (Protocol.Readout.tIn
      (Protocol.protocolData W.CS P N1 k) (n + 1))
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 2)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n + 1)
    (hchain : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n + 2 → (Protocol.readout W P N1 k).tIn i <
      (Protocol.readout W P N1 k).tIn j)
    (hz2 : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 →
      ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2)),
        ((Protocol.readout W P N1 k).zeta j t) 1 ≠ 0)
    (hJ : StageAnalysis.JunctionRegularityUpTo P N1 k (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tIn (n + 2))) :
    (∀ j : ℕ, 1 ≤ j → j ≤ n + 2 →
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).M j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Minv j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).zeta j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).phi j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Theta j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Omega j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2)))) ∧
    ContDiffOn ℝ ∞ (Protocol.readout W P N1 k).psidot
      (Ico 0 ((Protocol.readout W P N1 k).tB (n + 2))) ∧
    ∃ a : ℝ, (Protocol.readout W P N1 k).tIn (n + 1) < a ∧
    a < (Protocol.readout W P N1 k).tIn (n + 2) ∧
      ContDiffOn ℝ ∞ (Protocol.readout W P N1 k).psi
        (Ioo a ((Protocol.readout W P N1 k).tB (n + 2))) := by
  obtain ⟨hA, hB, -, -⟩ := hJ
  obtain ⟨a, b, h1a, hab, hbb, _, hψJ, hψdJ, -, -, hlayJ⟩ :=
    JunctionInstance.readout_smooth_across W P N1 k n hP hN hND hlamMax hta hΓ hΛ hC hΓ2 hΛ2
      h0n hidxL hidxR
  have h0n1 : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) := by
    rw [Protocol.tIn_succ]
    refine h0n.trans ?_
    obtain ⟨etIn, -, -, etB, -, -, -⟩ := Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n
    rw [etIn, etB]
    have hbl : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.blendLen =
        1 := ReadoutDict.inputs_blendLen W P N1 k n
    have ht1 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th =
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
        1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam := by
      rfl
    have := one_div_pos.2 hΓ
    linarith
  obtain ⟨hψdS, hlayS⟩ := stage_facts W P N1 k (n + 1) hP hN hC h0n1 hidxR
  obtain ⟨hxψ, hwin, -⟩ := GenUpToA.stage_psi_facts W P N1 k (n + 1) hP hN hC h0n1 hidxR
  have hψS : ContDiffOn ℝ ∞ (Protocol.readout W P N1 k).psi
      (Ico (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) :=
    (hxψ.mono Ico_subset_Icc_self).congr hwin
  have eT0 : (Protocol.readout W P N1 k).tIn (n + 2) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin :=
    Bridge.readout_tIn_succ W P N1 k (n + 1)
  have eT1 : (Protocol.readout W P N1 k).tB (n + 2) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    Bridge.readout_tB_succ W P N1 k (n + 1)
  have eTn : (Protocol.readout W P N1 k).tIn (n + 1) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin :=
    Bridge.readout_tIn_succ W P N1 k n
  have haT : a < (Protocol.readout W P N1 k).tIn (n + 2) := by rw [eT0]; exact hab
  have hPBold : ∀ j : ℕ, j ≤ n + 1 →
      StageAnalysis.PlantedBefore (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tIn (n + 2)) j :=
    fun j hj i hi1 hij ↦ hchain i (n + 2) hi1 (by omega) le_rfl
  have hlayers : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 →
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).M j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Minv j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).zeta j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Theta j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Omega j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) := by
    intro j hj hjn
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
    rw [eT1]
    rcases Nat.lt_or_ge (i + 1) (n + 2) with hold | hnew
    · obtain ⟨hM, hMinv, hζ, -, hΘ, hΩ⟩ := hA (i + 1) hj (hPBold (i + 1) (by omega))
      have hiL : i < n + 1 := by omega
      obtain ⟨jM, jMinv, jΘ, jΩ, jζ⟩ := hlayJ ⟨i, hiL⟩
      obtain ⟨sM, sMinv, sΘ, sΩ, sζ⟩ := hlayS ⟨i, by omega⟩
      rw [eT0] at hM hMinv hζ hΘ hΩ
      exact ⟨glue3 hab hbb hM jM sM, glue3 hab hbb hMinv jMinv sMinv,
        glue3 hab hbb hζ jζ sζ, glue3 hab hbb hΘ jΘ sΘ, glue3 hab hbb hΩ jΩ sΩ⟩
    · have hi : i = n + 1 := by omega
      subst hi
      obtain ⟨sM, sMinv, sΘ, sΩ, sζ⟩ := hlayS ⟨n + 1, by omega⟩
      rw [eT0]
      exact ⟨sM, sMinv, sζ, sΘ, sΩ⟩
  refine ⟨fun j hj hjn ↦ ?_, ?_, ?_⟩
  · obtain ⟨hM, hMinv, hζ, hΘ, hΩ⟩ := hlayers j hj hjn
    exact ⟨hM, hMinv, hζ, JunctionInstance.readout_phi_smooth W P N1 k j hζ (hz2 j hj hjn), hΘ, hΩ⟩
  · have hB' := hB
    rw [eT0] at hB'
    rw [eT1]
    exact glue3 hab hbb hB' hψdJ hψdS
  · refine ⟨a, ?_, haT, ?_⟩
    · rw [eTn]
      have hbl : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.blendLen =
          1 := ReadoutDict.inputs_blendLen W P N1 k n
      have ht1 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th =
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
          1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam := by
        rfl
      have := one_div_pos.2 hΓ
      linarith
    · rw [eT1]; exact glue2 hbb hψJ hψS

/-- For an admissible design the ramp of layer `j` is `C^∞` and vanishes up to its planting time. -/
private theorem ramp_smooth_flat (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (hP : P.Admissible)
    {j : ℕ} (hj : 1 ≤ j) (hΓ : 0 ≤ (Protocol.readout W P N1 k).Gam P N1 k j) :
    ContDiff ℝ ∞ ((Protocol.readout W P N1 k).ramp P N1 k j) ∧
    ∀ t ∈ Iic ((Protocol.readout W P N1 k).tIn j),
    (Protocol.readout W P N1 k).ramp P N1 k j t = 0 := by
  have hj0 : j ≠ 0 := by omega
  have hdef : (Protocol.readout W P N1 k).ramp P N1 k j = fun t ↦
      P.eta ((Protocol.readout W P N1 k).Gam P N1 k j *
        (t - (Protocol.readout W P N1 k).tIn j)) := by
    funext t; unfold SkeletonReadout.ramp; rw [ite_eq_right hj0]
  rw [hdef]
  refine ⟨hP.eta_smooth.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const))), fun t ht ↦ ?_⟩
  exact hP.eta_zero _ (mul_nonpos_of_nonneg_of_nonpos hΓ (by linarith [mem_Iic.1 ht]))

/-- A ramped term `ramp_j • g` with `g` smooth after the planting time of `j` is `C^∞` on
`(0, T)`. -/
private theorem term_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (hP : P.Admissible)
    {j : ℕ} (hj : 1 ≤ j) (hΓ : 0 ≤ (Protocol.readout W P N1 k).Gam P N1 k j) {T : ℝ} {g : ℝ → F}
    (hg : ContDiffOn ℝ ∞ g (Ico ((Protocol.readout W P N1 k).tIn j) T)) :
    ContDiffOn ℝ ∞ (fun t ↦ (Protocol.readout W P N1 k).ramp P N1 k j t • g t) (Ioo 0 T) := by
  obtain ⟨hw, hflat⟩ := ramp_smooth_flat W P N1 k hP hj hΓ
  intro x hx
  set T' : ℝ := (x + T) / 2 with hT'
  have hxT' : x < T' := by rw [hT']; linarith [hx.2]
  have hT'T : T' < T := by rw [hT']; linarith [hx.2]
  have h := ODE.contDiffOn_smul_of_flat ((Protocol.readout W P N1 k).tIn j) T' g
      ((Protocol.readout W P N1 k).ramp P N1 k j)
    (hg.mono fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hT'T⟩) hw hflat
  exact (h x hxT'.le).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hxT')) fun y hy ↦
      mem_Iic.2 (le_of_lt hy.2))

/-- The ramped terms of `Dbelow` and `Gbelow` of every layer `j ≤ n + 1` are `C^∞` on
`(0, tB (n + 2))`. -/
private theorem readings_terms (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (hP : P.Admissible) {a : ℝ} (haT : a < (Protocol.readout W P N1 k).tIn (n + 2))
    (hlay : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 →
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).M j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Minv j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).zeta j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).phi j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Theta j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) ∧
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Omega j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))))
    (hψ : ContDiffOn ℝ ∞ (Protocol.readout W P N1 k).psi
      (Ioo a ((Protocol.readout W P N1 k).tB (n + 2))))
    (hz2 : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 →
      ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2)),
        ((Protocol.readout W P N1 k).zeta j t) 1 ≠ 0)
    (hGam : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → 0 ≤ (Protocol.readout W P N1 k).Gam P N1 k j)
    (hG1 : ContDiffOn ℝ ∞ (fun t ↦ (Protocol.readout W P N1 k).Gbelow P N1 k 1 t)
      (Ioo 0 ((Protocol.readout W P N1 k).tIn (n + 2)))) :
    (∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → ContDiffOn ℝ ∞
      (fun t ↦
        ((Protocol.readout W P N1 k).ramp P N1 k j t * (Protocol.readout W P N1 k).Omega j t) •
        Mat2.outer (Mat2.perp ((Protocol.readout W P N1 k).ehat j t))
        ((Protocol.readout W P N1 k).ehat j t))
      (Ioo 0 ((Protocol.readout W P N1 k).tB (n + 2)))) ∧
    (∀ j : ℕ, j ≤ n + 1 → ContDiffOn ℝ ∞
      (fun t ↦
        ((Protocol.readout W P N1 k).ramp P N1 k j t * (Protocol.readout W P N1 k).Aamp P N1 j t) •
        (Protocol.readout W P N1 k).ehat j t)
      (Ioo 0 ((Protocol.readout W P N1 k).tB (n + 2)))) := by
  have hehat : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 →
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).ehat j)
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) := by
    intro j hj hjn
    have hj0 : j ≠ 0 := by omega
    have hdef : (Protocol.readout W P N1 k).ehat j = fun t ↦
        Mat2.unitAt ((Protocol.readout W P N1 k).phi j t) := by
      funext t; unfold SkeletonReadout.ehat; rw [ite_eq_right hj0]
    rw [hdef]
    exact Mat2.contDiff_unitAt.comp_contDiffOn (hlay j hj (by omega)).2.2.2.1
  have hzne : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 →
      ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2)),
        (Protocol.readout W P N1 k).zeta j t ≠ 0 :=
    fun j hj hjn t ht h ↦ hz2 j hj hjn t ht (by rw [h]; rfl)
  refine ⟨fun j hj hjn ↦ ?_, fun j hjn ↦ ?_⟩
  · have he := hehat j hj hjn
    have ho : ContDiffOn ℝ ∞ (fun t ↦
        Mat2.outer (Mat2.perp ((Protocol.readout W P N1 k).ehat j t))
        ((Protocol.readout W P N1 k).ehat j t))
        (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) :=
          he.mat2_perp.mat2_outer he
    have hg := (hlay j hj (by omega)).2.2.2.2.2.smul ho
    exact (term_smooth W P N1 k hP hj (hGam j hj hjn) hg).congr (fun t _ ↦ by rw [mul_smul]; rfl)
  · rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      have hG1' : ContDiffOn ℝ ∞ (fun t ↦
          ((Protocol.readout W P N1 k).ramp P N1 k 0 t *
            (Protocol.readout W P N1 k).Aamp P N1 0 t) • (Protocol.readout W P N1 k).ehat 0 t)
          (Ioo 0 ((Protocol.readout W P N1 k).tIn (n + 2))) := by
        refine (hG1.neg).congr (fun t _ ↦ ?_)
        change _ = - (Protocol.readout W P N1 k).Gbelow P N1 k 1 t
        unfold SkeletonReadout.Gbelow
        rw [Finset.sum_range_one, neg_neg]
      have hright : ContDiffOn ℝ ∞ (fun t ↦
          ((Protocol.readout W P N1 k).ramp P N1 k 0 t *
            (Protocol.readout W P N1 k).Aamp P N1 0 t) • (Protocol.readout W P N1 k).ehat 0 t)
          (Ioo a ((Protocol.readout W P N1 k).tB (n + 2))) := by
        refine ((Mat2.contDiff_unitAt.comp_contDiffOn hψ.neg).const_smul ((1 : ℝ) * P.A0)).congr
          (fun t _ ↦ ?_)
        unfold SkeletonReadout.ramp SkeletonReadout.Aamp SkeletonReadout.ehat
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
        rfl
      intro x hx
      rcases lt_or_ge x ((Protocol.readout W P N1 k).tIn (n + 2)) with hlt | hge
      · refine (hG1' x ⟨hx.1, hlt⟩).mono_of_mem_nhdsWithin ?_
        refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)) fun y hy ↦ ?_
        exact ⟨hy.1.1, hy.2⟩
      · have hax : a < x := haT.trans_le hge
        refine (hright x ⟨hax, hx.2⟩).mono_of_mem_nhdsWithin ?_
        exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hax)) fun y hy ↦
            ⟨hy.2, hy.1.2⟩
    · have hj0 : j ≠ 0 := by omega
      obtain ⟨-, -, hζ, -, hΘ, -⟩ := hlay j hpos (by omega)
      have hA : ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Aamp P N1 j)
          (Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2))) := by
        have hdef : (Protocol.readout W P N1 k).Aamp P N1 j = fun t ↦
            N P N1 j * ‖(Protocol.readout W P N1 k).zeta j t‖ *
            -(Protocol.readout W P N1 k).Theta j t := by
          funext t; unfold SkeletonReadout.Aamp SkeletonReadout.Pamp; rw [ite_eq_right hj0]
        rw [hdef]
        exact (contDiffOn_const.mul (hζ.norm ℝ (hzne j hpos (by omega)))).mul hΘ.neg
      have hg := hA.smul (hehat j hpos hjn)
      exact (term_smooth W P N1 k hP hpos (hGam j hpos hjn) hg).congr
          (fun t _ ↦ by rw [mul_smul]; rfl)

/-- Extends `JunctionRegularityUpTo` from `tIn (n + 2)` to `tB (n + 2)`, given the stage
conclusions, the stage index and the hit of the target with positive speed. -/
theorem J_continue (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    {D : Protocol.StageSetup.StageRunData (n + 1)} (hP : P.Admissible)
    (hN : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0)
    (hND : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hlamMax : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax)
      (hta : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hΓ : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam)
    (hΛ : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam)
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)) D)
    (hΓ2 : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam)
    (hΛ2 : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Lam)
    (h0n : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
    (hidxL : ∀ t ∈ Ico (Protocol.Readout.tIn
      (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n)
    (hidxR : ∀ t ∈ Ico (Protocol.Readout.tIn
      (Protocol.protocolData W.CS P N1 k) (n + 1))
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 2)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n + 1)
    (hchain : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n + 2 → (Protocol.readout W P N1 k).tIn i <
      (Protocol.readout W P N1 k).tIn j)
    (hz2 : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 →
      ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB (n + 2)),
        ((Protocol.readout W P N1 k).zeta j t) 1 ≠ 0)
    (hGam : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → 0 ≤ (Protocol.readout W P N1 k).Gam P N1 k j)
    (htA : ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 → (Protocol.readout W P N1 k).tA m <
      (Protocol.readout W P N1 k).tIn (n + 2))
    (hhit : (∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn (n + 2)) ((Protocol.readout W P N1 k).tA
      (n + 2)), (Protocol.readout W P N1 k).Pamp (n + 2) t < N P N1 (n + 2) ^ (-1 + beta)) ∧
      (Protocol.readout W P N1 k).Pamp (n + 2) ((Protocol.readout W P N1 k).tA (n + 2)) =
        N P N1 (n + 2) ^ (-1 + beta) ∧
      ∃ d : ℝ, 0 < d ∧ HasDerivAt ((Protocol.readout W P N1 k).Pamp (n + 2)) d
        ((Protocol.readout W P N1 k).tA (n + 2)))
    (hJ : StageAnalysis.JunctionRegularityUpTo P N1 k (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tIn (n + 2))) :
    StageAnalysis.JunctionRegularityUpTo P N1 k (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tB (n + 2)) := by
  obtain ⟨hlay, hpsidot, a, _, haT, hψ⟩ :=
    layers_continue W P N1 k n hP hN hND hlamMax hta hΓ hΛ hC hΓ2 hΛ2 h0n hidxL hidxR hchain hz2 hJ
  obtain ⟨-, -, hCD, hD⟩ := hJ
  have hPBold : ∀ j : ℕ, j ≤ n + 1 →
      StageAnalysis.PlantedBefore (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tIn (n + 2)) j :=
    fun j hj i hi1 hij ↦ hchain i (n + 2) hi1 (by omega) le_rfl
  obtain ⟨htermD, htermG⟩ := readings_terms W P N1 k n hP haT hlay hψ hz2 hGam
    (hCD 1 le_rfl (hPBold 1 (by omega))).2
  have hPBnew : ∀ j : ℕ, 1 ≤ j →
      StageAnalysis.PlantedBefore (Protocol.readout W P N1 k)
          ((Protocol.readout W P N1 k).tB (n + 2)) j →
      j ≤ n + 2 := by
    intro j _ hpb
    by_contra h
    have h3 := hpb (n + 3) (by omega) (by omega)
    rw [Bridge.readout_tIn_succ W P N1 k (n + 2), Protocol.tIn_succ,
        ← Bridge.readout_tB_succ W P N1 k (n + 1)] at h3
    exact lt_irrefl _ h3
  have hGsub : Ioo 0 ((Protocol.readout W P N1 k).tB (n + 2)) ⊆
      Ico 0 ((Protocol.readout W P N1 k).tB (n + 2)) :=
    fun t ht ↦ ⟨ht.1.le, ht.2⟩
  refine ⟨fun j hj hpb ↦ hlay j hj (hPBnew j hj hpb), hpsidot, fun m hm hpb ↦ ?_, fun m hm hpb ↦ ?_⟩
  · have hmn := hPBnew m hm hpb
    refine ⟨?_, ?_⟩
    · unfold SkeletonReadout.Dbelow
      refine ((hpsidot.mono hGsub).smul contDiffOn_const).add (ContDiffOn.sum fun j hj' ↦ ?_)
      rw [Finset.mem_Ico] at hj'
      exact htermD j hj'.1 (by omega)
    · unfold SkeletonReadout.Gbelow
      refine (ContDiffOn.sum fun j hj' ↦ ?_).neg
      rw [Finset.mem_range] at hj'
      exact htermG j (by omega)
  · have hmn := hPBnew m hm hpb
    rcases Nat.lt_or_ge m (n + 2) with hold | hnew
    · obtain ⟨h1, h2, d, hd, hder⟩ := hD m hm (hPBold m (by omega))
      refine ⟨h1, h2, d, hd, ?_⟩
      have hA0 := htA m hm (by omega)
      refine hder.mono_of_mem_nhdsWithin ?_
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hA0)) fun y hy ↦ ?_
      exact ⟨hy.1.1, hy.2⟩
    · have hm2 : m = n + 2 := by omega
      subst hm2
      obtain ⟨h1, h2, d, hd, hder⟩ := hhit
      exact ⟨h1, h2, d, hd, hder.hasDerivWithinAt⟩

end GenUpToJ
end StageAux
end Skeleton
end AffineCore
