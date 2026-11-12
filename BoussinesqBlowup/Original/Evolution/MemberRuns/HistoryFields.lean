/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Evolution.StageLaws.StageLaw
import CAS.CEGA
import BoussinesqBlowup.Original.Layer.Regularity.RawCongr
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The tower field on the history of a stage run

Defines what it means for the history `historyOf T T' k βnext Tera` of a partial run `T'` of stage
`k` to solve the tower equation before and after the crossing (`SolvesStagePre`,
`SolvesStagePost`), with the crossing slope `CrossSlope`. `run_solvesStage_aux_fields` shows that
every layer `m ≤ k + 1` of the run agrees with layer `m` of the tower field computed from its
history, in temperature, vorticity and velocity. `run_solvesStage_aux_ode` gives the history the
derivative `G(t, Z)` wherever the stirrer angle moves with the rate of the steering law, and
`run_solvesStage_aux_windowLawIcc` identifies the true strain rate with minus the stirrer rate of
the window law `lawW`.
-/

public section

noncomputable section
open Real Set Filter Topology Metric
open scoped ContDiff

namespace BoussinesqBlowup
namespace Evolution
namespace Tower

open Layer PDE

/-- `σv` is the left derivative at the slow time `sv` of the over-tilt of child `k`, the slope with
which the over-tilt reaches the crossing. -/
@[expose]
def CrossSlope {κ : ℝ} {Pr : Profiles} (T' : Tower.TowerData κ Pr) (k : ℕ) (sv σv : ℝ) : Prop :=
  HasDerivWithinAt (fun s ↦
    overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s))) σv (Iic sv) sv

/-- The history of a partial run of stage `k` before the crossing. It is continuous on `[0, t₁]`,
stays in the region, solves the tower equation with the window law until the manoeuvre starts, and
solves it with the open loop law from the manoeuvre start up to any time `tEnd` before which the
over-tilt stays below `1`. -/
structure SolvesStagePre {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ) (Γ : StepConsts k) : Prop where
  /-- The history is continuous on `[0, t₁]`. -/
  cont : ContinuousOn (historyOf T T' k βnext Γ.box.Tera) (Icc 0 t₁)
  /-- The history stays in the region on `[0, t₁]`. -/
  mem : ∀ s ∈ Icc 0 t₁, historyOf T T' k βnext Γ.box.Tera s ∈
    Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀
  /-- Between `T.t k` and the manoeuvre start the history solves the tower equation with `lawW`. -/
  window : ∀ t ∈ Ioo (T.t k) (min t₁ (T'.manStart (k + 1))),
    HasDerivAt (historyOf T T' k βnext Γ.box.Tera)
      (G (frameOf T k βnext Γ.box.Tera) κ Pr (lawW (frameOf T k βnext Γ.box.Tera)) t
        (historyOf T T' k βnext Γ.box.Tera)) t
  /-- After the manoeuvre starts, the history solves the tower equation with the open loop law
  `lawO` on any interval along which the over-tilt has stayed below `1`. -/
  openLoop : ∀ (sv σv tEnd : ℝ), T'.manStart (k + 1) ≤ tEnd → tEnd ≤ t₁ →
    (∀ s ∈ Ico 0 (T'.slow k tEnd),
      overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) < 1) →
    ∀ t ∈ Ioo (T'.manStart (k + 1)) tEnd,
      HasDerivAt (historyOf T T' k βnext Γ.box.Tera)
        (G (frameOf T k βnext Γ.box.Tera) κ Pr
          (lawO (frameOf T k βnext Γ.box.Tera)
            (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor)) t
          (historyOf T T' k βnext Γ.box.Tera)) t

/-- The history of a partial run of stage `k` after the crossing at slow time `sv`. It solves the
tower equation with the over-tilt law `lawV` while the hump of length `c.D` lasts, and with the hold
law `lawH` from the end of the hump to `t₁`. -/
structure SolvesStagePost {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ) (Γ : StepConsts k) : Prop where
  /-- During the hump `(ofSlow sv, ofSlow (sv + c.D))` the history solves the tower equation with
  `lawV`. -/
  overTilt : ∀ (sv σv : ℝ), T'.manStart (k + 1) ≤ t₁ → Crossed T' k sv → CrossSlope T' k sv σv →
    ∀ t ∈ Ioo (T'.ofSlow k sv) (min t₁ (T'.ofSlow k (sv + c.D))),
      HasDerivAt (historyOf T T' k βnext Γ.box.Tera)
        (G (frameOf T k βnext Γ.box.Tera) κ Pr
          (lawV (frameOf T k βnext Γ.box.Tera)
            (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor)) t
          (historyOf T T' k βnext Γ.box.Tera)) t
  /-- After the hump the history solves the tower equation with the hold law `lawH`. -/
  hold : ∀ (sv σv : ℝ), T'.manStart (k + 1) ≤ t₁ → Crossed T' k sv → CrossSlope T' k sv σv →
    ∀ t ∈ Ioo (T'.ofSlow k (sv + c.D)) t₁,
      HasDerivAt (historyOf T T' k βnext Γ.box.Tera)
        (G (frameOf T k βnext Γ.box.Tera) κ Pr
          (lawH (frameOf T k βnext Γ.box.Tera)
            (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor)) t
          (historyOf T T' k βnext Γ.box.Tera)) t

/-- The base vorticity of a tower obeys `Ω₀' = κ A₀ sin ψ` at every `s ∈ (0, b)` when the stirrer
angle is continuous on `[0, b]`. -/
theorem run_solvesStage_aux_Om0 {κ : ℝ} {Pr : Profiles} (T' : Tower.TowerData κ Pr) (b s : ℝ)
    (hψ : ContinuousOn T'.ψ (Icc 0 b)) (hs : s ∈ Ioo 0 b) :
    HasDerivAt T'.Om0 (κ * T'.base.A0 * Real.sin (T'.ψ s)) s := by
  unfold Tower.TowerData.Om0
  have hc : ContinuousOn (fun τ ↦ Real.sin (T'.ψ τ)) (Icc 0 b) :=
    Real.continuous_sin.comp_continuousOn hψ
  have h := intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hs)
    ((hc.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hs))
  exact h.const_mul _

/-- Transporting kinematic data along an equality of layer parameters changes neither its Jacobian,
its propagator nor the evaluation of its phases. -/
private theorem run_solvesStage_aux_castKD (p p' : LayerParams) (hp : p = p') (D : KinData p.M) :
    (hp ▸ D).Phi = D.Phi ∧ (hp ▸ D).Rhat = D.Rhat ∧
    ∀ s, Analysis.Poly.eval ((hp ▸ D).Xt s) = Analysis.Poly.eval (D.Xt s) := by grind

/-- The raw temperature, vorticity and velocity of a layer are unchanged when the kinematic data is
transported along an equality of layer parameters. -/
private theorem run_solvesStage_aux_castP {Pr : Profiles} {κ : ℝ} {B : Background} {Nprev : ℝ}
    (p p' : LayerParams)
    (hp : p = p') (D : KinData p.M) :
    Raw.thetaLayer Pr p' B κ (hp ▸ D) Nprev = Raw.thetaLayer Pr p B κ D Nprev ∧
    Raw.omegaLayer Pr p' B κ (hp ▸ D) Nprev = Raw.omegaLayer Pr p B κ D Nprev ∧
    Raw.uLayer Pr p' B κ (hp ▸ D) Nprev = Raw.uLayer Pr p B κ D Nprev := by grind

/-- The base layer of the run `T'` is the base layer of the tower field on its history, in
temperature, vorticity and velocity, at all times `s ≥ 0`. -/
private theorem run_solvesStage_aux_base {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext Tera : ℝ)
    (hB : T'.BaseOK) (hbase : T'.base = T.base) (s : ℝ) (hs : 0 ≤ s) :
    T'.θL 0 s = (baseLF (frameOf T k βnext Tera) Pr (historyOf T T' k βnext Tera)).th s ∧
    T'.omL 0 s = (baseLF (frameOf T k βnext Tera) Pr (historyOf T T' k βnext Tera)).om s ∧
    T'.uL 0 s = (baseLF (frameOf T k βnext Tera) Pr (historyOf T T' k βnext Tera)).u s := by
  have hxi : T'.xi 0 s = T.base.N0 • frameE2 (T'.ψ s) := by
    simp [Tower.TowerData.xi, Tower.TowerData.N, Tower.TowerData.xiN, hbase]
  have hu : T'.uL 0 s = fun x ↦ perpGrad (fun y ↦ -(T'.Om0 s / T.base.N0 ^ 2) *
      Real.cos (inner ℝ (T.base.N0 • frameE2 (T'.ψ s)) y) * Pr.χ0 (Tower.rot (-(T'.ψ s)) y)) x := by
    funext x
    rw [hB.u0 s hs x]
    change perpGrad (fun y ↦ T'.basePsi s y) x = _
    simp only [Tower.TowerData.basePsi, hxi, hbase]
  refine ⟨?_, ?_, ?_⟩
  · funext x
    rw [hB.theta0 s hs x, hxi]
    change _ = T.base.Theta0 * Real.sin (inner ℝ (T.base.N0 • frameE2 (T'.ψ s)) x) *
        Pr.χ0 (Tower.rot (-(T'.ψ s)) x)
    rw [hbase]
  · funext x
    rw [hB.om0 s hs x, hu]
    rfl
  · rw [hu]; rfl

/-- Layer `n' + 1` of the run `T'` is layer `n' + 1` of the tower field on its history, in
temperature, vorticity and velocity. This is the inductive step of `run_solvesStage_aux_fields`. -/
private theorem run_solvesStage_aux_layer {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext Tera : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ R γ cc : ℝ)
    (r₀ : Fin (k + 1) → ℝ)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁)
    (hFOK : FrameOK (frameOf T k βnext Tera) κ Tera R γ cc r₀) (ht₁ : t₁ ≤ Tera) (htk : 0 ≤ T.t k)
    (hcont : ContinuousOn (historyOf T T' k βnext Tera) (Icc 0 t₁))
    (hmem : ∀ s ∈ Icc 0 t₁, historyOf T T' k βnext Tera s ∈
      Region (frameOf T k βnext Tera) R γ cc r₀)
    (hH : HistOK (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) t₁ R)
    (n' : ℕ) (hmk : n' + 1 ≤ k)
    (IH : ∀ i < n' + 1, ∀ s ∈ Icc (T.tIn i) t₁,
      T'.θL i s = (fieldOf (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) i).th s ∧
      T'.omL i s = (fieldOf (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) i).om s ∧
      T'.uL i s = (fieldOf (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) i).u s) :
    ∀ s ∈ Icc (T.tIn (n' + 1)) t₁,
      T'.θL (n' + 1) s =
        (fieldOf (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) (n' + 1)).th s ∧
      T'.omL (n' + 1) s =
        (fieldOf (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) (n' + 1)).om s ∧
      T'.uL (n' + 1) s =
        (fieldOf (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) (n' + 1)).u s := by
  set F : Frame := frameOf T k βnext Tera
  set Z : ℝ → E F := historyOf T T' k βnext Tera
  obtain ⟨hA, -, -, htk1, -, -, -, -, -, -, -, hkin, -, hlayers⟩ := hrun
  have hn1 : n' < k + 1 := by omega
  set i : Fin (F.k + 1) := ⟨n', hn1⟩ with hidef
  have hPm : T'.P (n' + 1) = T.P (n' + 1) := (hA.params (n' + 1) hmk).1
  have hFP : ∀ j, j ≤ k → F.P j = T.P j := fun j hj ↦ by
    change Pnorm T k βnext j = T.P j
    simp [Pnorm, hj]
  have hp : T'.P (n' + 1) = F.P (n' + 1) := hPm.trans (hFP (n' + 1) hmk).symm
  have htIn : T'.tIn (n' + 1) = T.tIn (n' + 1) := by
    change T'.t (n' + 1 - 1) = T.t (n' + 1 - 1); exact (hA.times (n' + 1 - 1) (by omega)).1
  have hFtIn : ∀ j, j ≤ k + 1 → F.tIn j = T.tIn j := fun j hj ↦ by
    change T.tIn (min j (k + 1)) = T.tIn j; rw [min_eq_left hj]
  have hFt : F.tIn (n' + 1) = T.tIn (n' + 1) := hFtIn (n' + 1) (by omega)
  have htInle : T.tIn (n' + 1) ≤ T.t k := by
    have := hFOK.tIn_mono (n' + 1) (k + 1) (by omega)
    rw [hFt, hFtIn (k + 1) le_rfl] at this
    exact this
  have hbase : T'.base = T.base := hA.base
  have hN : T'.N n' = F.Nof n' := by
    rcases Nat.eq_zero_or_pos n' with hz | hz
    · subst hz; change (if (0 : ℕ) = 0 then T'.base.N0 else (T'.P 0).N) =
          (if (0 : ℕ) = 0 then T.base.N0 else (F.P 0).N)
      simp [hbase]
    · have hne : n' ≠ 0 := by omega
      change (if n' = 0 then T'.base.N0 else (T'.P n').N) =
          (if n' = 0 then F.base.N0 else (F.P n').N)
      rw [ite_eq_right hne, ite_eq_right hne, (hA.params n' (by omega)).1, hFP n' (by omega)]
  have hframe : T'.frameAt (n' + 1) = F.frame (n' + 1) := by
    have := congrArg Background.frame
      (Tower.bg_eq_of_agrees T T' k hA (n' + 1) (by omega) htInle (T.t k) le_rfl)
    change T'.frameAt (n' + 1) = T.frameAt (min (n' + 1) (k + 1))
    rw [min_eq_left (by omega)]; exact this
  obtain ⟨Rk, hKin, hreal⟩ := hlayers (n' + 1) (by omega) (by omega)
  obtain ⟨-, -, hcyc⟩ := hkin (n' + 1) (by omega) (by omega)
  have h0t₁ : 0 ≤ t₁ := htk.trans htk1
  have hadm : Kit.VolterraAdm 0 t₁ t₁ Z (Region F R γ cc r₀) Z :=
    ⟨fun _ _ ↦ rfl, hcont, fun s hs ↦ hmem s ⟨h0t₁.trans hs.1, hs.2⟩⟩
  obtain ⟨Rb, -, hreg⟩ := tower_layers_reg F κ Pr Tera R γ cc r₀ hFOK
  obtain ⟨-, -, -, hslices, -, -⟩ := hreg t₁ t₁ Z Z h0t₁ le_rfl ht₁ hcont hmem hH hadm
  have hFt₁ : F.tIn (n' + 1) ≤ t₁ := by rw [hFt]; exact htInle.trans htk1
  set cl : ℝ → ℝ := fun s ↦ max (F.tIn (n' + 1)) (min s t₁)
  have hclI : ∀ s, cl s ∈ Icc (F.tIn (n' + 1)) t₁ := fun s ↦
    ⟨le_max_left _ _, max_le hFt₁ (min_le_right _ _)⟩
  have hcl_id : ∀ s ∈ Icc (F.tIn (n' + 1)) t₁, cl s = s := fun s hs ↦ by
    change max (F.tIn (n' + 1)) (min s t₁) = s; rw [min_eq_left hs.2, max_eq_right hs.1]
  set Bn : Background := ⟨F.tIn (n' + 1), t₁, fun _ ↦ 0, fun s ↦ (bg0 F κ Pr Z (n' + 1)).U (cl s),
    fun s ↦ (bg0 F κ Pr Z (n' + 1)).Th (cl s), fun s ↦ (bg0 F κ Pr Z (n' + 1)).Om (cl s),
      F.frame (n' + 1),
    Tower.TowerData.entryXOf (n' + 1), by unfold Tower.TowerData.entryXOf; split <;> simp⟩
  set a : ℝ → ℝ := fun s ↦ deriv T'.ψ (min s t₁)
  set Bs : Background := ⟨F.tIn (n' + 1), t₁, fun _ ↦ 0, fun s x ↦ Bn.U s x + a s • perpGrad Pr.H x,
    Bn.Th, fun s x ↦ Bn.Om s x + a s * lap Pr.H x, F.frame (n' + 1),
    Tower.TowerData.entryXOf (n' + 1), by unfold Tower.TowerData.entryXOf; split <;> simp⟩
  have hsm : ∀ s, ContDiff ℝ ∞ (Bn.U s) ∧ ContDiff ℝ ∞ (Bn.Om s) := fun s ↦ by
    obtain ⟨-, hU, hOm⟩ := hslices i (cl s) (hclI s)
    exact ⟨contDiff_euclidean.2 hU, hOm⟩
  obtain ⟨eZ, -, hThZ, hUZ, hOmZ⟩ := fieldOf_succ F κ Pr Z n' hn1
  have holder : ∀ s ∈ Icc (T.tIn (n' + 1)) t₁, ∀ x,
      T'.Thlt (n' + 1) s x = (bg0 F κ Pr Z (n' + 1)).Th s x ∧
      (∑ j ∈ Finset.range (n' + 1), T'.uL j s x) = (bg0 F κ Pr Z (n' + 1)).U s x ∧
      (∑ j ∈ Finset.range (n' + 1), T'.omL j s x) = (bg0 F κ Pr Z (n' + 1)).Om s x := by
    intro s hs x
    have hj : ∀ j ∈ Finset.range (n' + 1), s ∈ Icc (T.tIn j) t₁ := fun j hj ↦ by
      have hj' := Finset.mem_range.1 hj
      have := hFOK.tIn_mono j (n' + 1) hj'.le
      rw [hFtIn j (by omega), hFt] at this
      exact ⟨this.trans hs.1, hs.2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hThZ]; exact Finset.sum_congr rfl fun j hjm ↦ by
       rw [(IH j (Finset.mem_range.1 hjm) s (hj j hjm)).1]
    · rw [hUZ]; exact Finset.sum_congr rfl fun j hjm ↦ by
       rw [(IH j (Finset.mem_range.1 hjm) s (hj j hjm)).2.2]
    · rw [hOmZ]; exact Finset.sum_congr rfl fun j hjm ↦ by
       rw [(IH j (Finset.mem_range.1 hjm) s (hj j hjm)).2.1]
  have hBg1 : BgAgree (T'.bg (n' + 1) t₁) Bs t₁ := by
    refine ⟨htIn.trans hFt.symm, hframe, rfl, fun s hs ↦ ?_⟩
    have hs' : s ∈ Icc (T.tIn (n' + 1)) t₁ := by rw [← htIn]; exact hs
    have hsF : s ∈ Icc (F.tIn (n' + 1)) t₁ := by rw [hFt]; exact hs'
    have hmin : min s t₁ = s := min_eq_left hs.2
    refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_, funext fun x ↦ ?_⟩
    · change T'.Thlt (n' + 1) (min s t₁) x = (bg0 F κ Pr Z (n' + 1)).Th (cl s) x
      rw [hmin, hcl_id s hsF]; exact (holder s hs' x).1
    · change T'.Ult (n' + 1) (min s t₁) x = (bg0 F κ Pr Z (n' + 1)).U (cl s) x +
          deriv T'.ψ (min s t₁) • perpGrad Pr.H x
      rw [hmin, hcl_id s hsF, ← (holder s hs' x).2.1]
      change deriv T'.ψ s • perpGrad Pr.H x + ∑ j ∈ Finset.range (n' + 1), T'.uL j s x = _
      rw [add_comm]
    · change T'.Omlt (n' + 1) (min s t₁) x = (bg0 F κ Pr Z (n' + 1)).Om (cl s) x +
          deriv T'.ψ (min s t₁) * lap Pr.H x
      rw [hmin, hcl_id s hsF, ← (holder s hs' x).2.2]
      change deriv T'.ψ s * lap Pr.H x + ∑ j ∈ Finset.range (n' + 1), T'.omL j s x = _
      rw [add_comm]
  have hKin1 : KinAgree (T'.bg (n' + 1) t₁).tIn Rk.kd Rk.kd t₁ :=
    ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩⟩
  have htle1 : (T'.bg (n' + 1) t₁).tIn ≤ t₁ := by
    change T'.tIn (n' + 1) ≤ t₁; rw [htIn]; exact htInle.trans htk1
  have cong1 := raw_fields_congr Pr (T'.P (n' + 1)) κ (T'.N n') (T'.bg (n' + 1) t₁) Bs Rk.kd Rk.kd
      t₁ hBg1 hKin1 htle1
  have hinv := (steering_invisible Pr (T'.P (n' + 1)) κ (T'.N n') Bn Bs Rk.kd a rfl (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsm).2
  set Dn : KinData (F.P (n' + 1)).M := hp ▸ Rk.kd
  obtain ⟨cθ, cω, cu⟩ := run_solvesStage_aux_castP (Pr := Pr) (κ := κ) (B := Bn) (Nprev := T'.N n')
    (T'.P (n' + 1)) (F.P (n' + 1)) hp Rk.kd
  obtain ⟨cPhi, cRhat, cEval⟩ := run_solvesStage_aux_castKD (T'.P (n' + 1)) (F.P (n' + 1)) hp Rk.kd
  have hBg2 : BgAgree Bn (bg0 F κ Pr Z (n' + 1)) t₁ := by
    refine ⟨show F.tIn (n' + 1) = F.tIn (n' + 1) from rfl, show F.frame (n' + 1) =
        F.frame (n' + 1) from rfl,
      show Tower.TowerData.entryXOf (n' + 1) =
        Tower.TowerData.entryXOf (n' + 1) from rfl, fun s hs ↦ ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · change (bg0 F κ Pr Z (n' + 1)).Th (cl s) = _; rw [hcl_id s hs]
    · change (bg0 F κ Pr Z (n' + 1)).U (cl s) = _; rw [hcl_id s hs]
    · change (bg0 F κ Pr Z (n' + 1)).Om (cl s) = _; rw [hcl_id s hs]
  have hKin2 : KinAgree (F.tIn (n' + 1)) Dn (kinOf F Z i) t₁ := by
    refine ⟨fun s hs ↦ ?_, fun s hs s' hs' ↦ ⟨?_, ?_⟩⟩
    · have hsT : s ∈ Icc (T'.tIn (n' + 1)) t₁ := by rw [htIn, ← hFt]; exact hs
      have hmax : max s (T.tIn (n' + 1)) = s := max_eq_left (by rw [← hFt]; exact hs.1)
      have hX : T'.X (n' + 1) s = Analysis.Poly.eval (Dn.Xt s) := by
        rw [cEval s]; funext x; exact (hKin.X_eq s hsT x).symm
      change Dn.Xt s = Analysis.jet (F.P (n' + 1)).M (T'.X (n' + 1) (max s (T.tIn (n' + 1))))
      rw [hmax, hX, Analysis.D3_1_jet_eval]
    · have hsT : s ∈ Icc (T'.tIn (n' + 1)) t₁ := by rw [htIn, ← hFt]; exact hs
      have hsT' : s' ∈ Icc (T'.tIn (n' + 1)) t₁ := by rw [htIn, ← hFt]; exact hs'
      have hmax : max s (T.tIn (n' + 1)) = s := max_eq_left (by rw [← hFt]; exact hs.1)
      have hmax' : max s' (T.tIn (n' + 1)) = s' := max_eq_left (by rw [← hFt]; exact hs'.1)
      change Dn.Phi s s' = (T'.Phi (n' + 1) (max s (T.tIn (n' + 1))) (T.tIn (n' + 1))).comp
        (Ring.inverse (T'.Phi (n' + 1) (max s' (T.tIn (n' + 1))) (T.tIn (n' + 1))))
      rw [hmax, hmax', cPhi, ← htIn]
      change Rk.Phi s s' = _
      rw [hKin.Phi_eq s' hsT' s hsT]
      exact ((hcyc s' hsT' s hsT).2.1)
    · have hsT : s ∈ Icc (T'.tIn (n' + 1)) t₁ := by rw [htIn, ← hFt]; exact hs
      have hsT' : s' ∈ Icc (T'.tIn (n' + 1)) t₁ := by rw [htIn, ← hFt]; exact hs'
      have hmax : max s (T.tIn (n' + 1)) = s := max_eq_left (by rw [← hFt]; exact hs.1)
      have hmax' : max s' (T.tIn (n' + 1)) = s' := max_eq_left (by rw [← hFt]; exact hs'.1)
      change Dn.Rhat s s' = (T'.Rhat (n' + 1) (max s (T.tIn (n' + 1))) (T.tIn (n' + 1))).comp
        (Ring.inverse (T'.Rhat (n' + 1) (max s' (T.tIn (n' + 1))) (T.tIn (n' + 1))))
      rw [hmax, hmax', cRhat, ← htIn]
      change Rk.Rhat s s' = _
      rw [hKin.Rhat_eq s' hsT' s hsT]
      exact ((hcyc s' hsT' s hsT).2.2.2)
  have cong2 := raw_fields_congr Pr (F.P (n' + 1)) κ (T'.N n') Bn (bg0 F κ Pr Z (n' + 1)) Dn
      (kinOf F Z i) t₁ hBg2
    hKin2 hFt₁
  intro s hs
  have hsT : s ∈ Icc (T'.tIn (n' + 1)) t₁ := by rw [htIn]; exact hs
  have hsB : s ∈ Icc (T'.bg (n' + 1) t₁).tIn t₁ := hsT
  have hsF : s ∈ Icc (F.tIn (n' + 1)) t₁ := by rw [hFt]; exact hs
  obtain ⟨c1θ, -, -, c1ω, c1u⟩ := cong1 s hsB
  obtain ⟨iθ, -, -, iω, iu⟩ := hinv s
  obtain ⟨c2θ, -, -, c2ω, c2u⟩ := cong2 s hsF
  rw [eZ]
  refine ⟨?_, ?_, ?_⟩
  · funext x
    rw [(hreal s hsT x).1, thetaLayer_kd]
    change Raw.thetaLayer Pr (T'.P (n' + 1)) (T'.bg (n' + 1) t₁) κ Rk.kd (T'.N n') s x =
      Raw.thetaLayer Pr (F.P (n' + 1)) (bg0 F κ Pr Z (n' + 1)) κ (kinOf F Z i) (F.Nof n') s x
    rw [c1θ, ← iθ, ← cθ, c2θ, hN]
  · funext x
    rw [(hreal s hsT x).2.1, omegaLayer_kd]
    change Raw.omegaLayer Pr (T'.P (n' + 1)) (T'.bg (n' + 1) t₁) κ Rk.kd (T'.N n') s x =
      Raw.omegaLayer Pr (F.P (n' + 1)) (bg0 F κ Pr Z (n' + 1)) κ (kinOf F Z i) (F.Nof n') s x
    rw [c1ω, ← iω, ← cω, c2ω, hN]
  · funext x
    rw [(hreal s hsT x).2.2]
    change Layer.uLayer Pr (T'.P (n' + 1)) Rk (T'.N n') s x =
      Raw.uLayer Pr (F.P (n' + 1)) (bg0 F κ Pr Z (n' + 1)) κ (kinOf F Z i) (F.Nof n') s x
    rw [uLayer_kd, c1u, ← iu, ← cu, c2u, hN]

/-- Transporting a polynomial along `M = M'` changes neither its linear part nor its evaluation. -/
theorem run_solvesStage_aux_castLinVec {M M' : ℕ} (h : M = M') (P : Analysis.Poly M) :
    Analysis.Poly.linVec (h ▸ P) = Analysis.Poly.linVec P ∧ Analysis.Poly.eval (h ▸ P) =
      Analysis.Poly.eval P := by
  grind

/-- A solution of the truncated phase equation of degree `M` stays a solution after transport along
`M = M'`. -/
theorem run_solvesStage_aux_castSolves {M M' : ℕ} (h : M = M') (u : ℝ → R2 → R2) (J : Set ℝ)
    (Xt : ℝ → Analysis.Poly M) (hX : Analysis.SolvesTrunc M M u J Xt) :
    Analysis.SolvesTrunc M' M' u J (fun t ↦ h ▸ Xt t) := by
  subst h; exact hX

/-- For layers up to `k + 1`, the run `T'` uses the same truncation degree as the normalised
parameters `Pnorm T k βnext`. -/
theorem run_solvesStage_aux_M {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr)
    (k : ℕ) (βnext : ℝ)
    (hA : T.AgreesUpTo T' k) (hβ : (T'.P (k + 1)).β = βnext) (m : ℕ) (hm : m ≤ k + 1) :
    (T'.P m).M = (Pnorm T k βnext m).M := by
  by_cases hmk : m ≤ k
  · rw [(hA.params m hmk).1]; unfold Pnorm; rw [ite_eq_left hmk]
  · have hm' : m = k + 1 := by omega
    subst hm'
    unfold Pnorm; rw [ite_eq_right hmk]
    have hb := (T'.P (k + 1)).β_pos; have hb' := (T'.P (k + 1)).β_le
    rw [hβ] at hb hb'
    unfold pNorm; rw [dite_eq_left ⟨hb, hb'⟩]
    change Nat.ceil (1 / (T'.P (k + 1)).β ^ 2) = Nat.ceil (1 / βnext ^ 2)
    rw [hβ]

/-- Every layer `m ≤ k + 1` of the run `T'` agrees with layer `m` of the tower field computed from
its history, in temperature, vorticity and velocity. -/
theorem run_solvesStage_aux_fields {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext Tera : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ R γ cc : ℝ)
    (r₀ : Fin (k + 1) → ℝ)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁) (hB : T'.BaseOK)
    (hFOK : FrameOK (frameOf T k βnext Tera) κ Tera R γ cc r₀) (ht₁ : t₁ ≤ Tera) (htk : 0 ≤ T.t k)
    (hcont : ContinuousOn (historyOf T T' k βnext Tera) (Icc 0 t₁))
    (hmem : ∀ s ∈ Icc 0 t₁, historyOf T T' k βnext Tera s ∈
      Region (frameOf T k βnext Tera) R γ cc r₀)
    (hH : HistOK (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) t₁ R) :
    ∀ m, m ≤ k → ∀ s ∈ Icc (T.tIn m) t₁,
      T'.θL m s = (fieldOf (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) m).th s ∧
      T'.omL m s = (fieldOf (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) m).om s ∧
      T'.uL m s = (fieldOf (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) m).u s := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm s hs
  rcases m with _ | n'
  · have hA := hrun.1
    have ht0 : T.tIn 0 = 0 := by
      change T.t (0 - 1) = 0; rw [show (0 : ℕ) - 1 = 0 from rfl, ← (hA.times 0 (Nat.zero_le _)).1];
          exact hB.t_zero
    rw [(fieldOf_succ (frameOf T k βnext Tera) κ Pr
        (historyOf T T' k βnext Tera) 0 (Nat.succ_pos _)).2.1]
    exact run_solvesStage_aux_base T T' k βnext Tera hB hA.base s (by rw [ht0] at hs; exact hs.1)
  · exact run_solvesStage_aux_layer T T' k βnext Tera c t₁ R γ cc r₀ hrun hFOK ht₁ htk
        hcont hmem hH n' hm
      (fun i hi ↦ ih i hi (by omega)) s hs

/-- At an interior time `s` after `T.t k`, if the stirrer angle of the run moves with the rate that
the steering law `φ` gives, then the whole history has derivative `G` with law `φ` at `s`. -/
theorem run_solvesStage_aux_ode {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext Tera : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ R γ cc : ℝ)
    (r₀ : Fin (k + 1) → ℝ)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁) (hB : T'.BaseOK)
    (hFOK : FrameOK (frameOf T k βnext Tera) κ Tera R γ cc r₀) (ht₁ : t₁ ≤ Tera) (htk : 0 ≤ T.t k)
    (hcont : ContinuousOn (historyOf T T' k βnext Tera) (Icc 0 t₁))
    (hmem : ∀ s ∈ Icc 0 t₁, historyOf T T' k βnext Tera s ∈
      Region (frameOf T k βnext Tera) R γ cc r₀)
    (hH : HistOK (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) t₁ R)
    (hψc : ContinuousOn T'.ψ (Icc 0 t₁))
    (φ : SteeringLaw (frameOf T k βnext Tera)) (s : ℝ) (hs : s ∈ Ioo (T.t k) t₁)
    (hψ : HasDerivAt T'.ψ (Fψ (frameOf T k βnext Tera) κ Pr φ (historyOf T T' k βnext Tera) s) s) :
    HasDerivAt (historyOf T T' k βnext Tera)
      (G (frameOf T k βnext Tera) κ Pr φ s (historyOf T T' k βnext Tera)) s := by
  set Z : ℝ → E (frameOf T k βnext Tera) := historyOf T T' k βnext Tera
  have fields := run_solvesStage_aux_fields T T' k βnext Tera c t₁ R γ cc r₀ hrun hB hFOK ht₁
      htk hcont hmem hH
  obtain ⟨hA, hβ, -, _, -, -, -, -, -, -, -, hkin, -, hlayers⟩ := hrun
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T k βnext Tera).tIn j = T.tIn j := fun j hj ↦ by
    change T.tIn (min j (k + 1)) = T.tIn j; rw [min_eq_left hj]
  have htInk : ∀ j, j ≤ k + 1 → T.tIn j ≤ T.t k := fun j hj ↦ by
    have := hFOK.tIn_mono j (k + 1) hj
    rw [hFtIn j hj, hFtIn (k + 1) le_rfl] at this
    exact this
  have hOm : HasDerivAt T'.Om0 (κ * (frameOf T k βnext Tera).base.A0 * Real.sin (T'.ψ s)) s := by
    rw [show (frameOf T k βnext Tera).base = T'.base from hA.base.symm]
    exact run_solvesStage_aux_Om0 T' t₁ s hψc ⟨htk.trans_lt hs.1, hs.2⟩
  have hlayer : ∀ i : Fin ((frameOf T k βnext Tera).k + 1),
      HasDerivAt (fun s' ↦ (Z s').2.2 i) ((G (frameOf T k βnext Tera) κ Pr φ s Z).2.2 i) s := by
    intro i
    have hik : i.val < k + 1 := i.isLt
    have him : i.val + 1 ≤ k + 1 := by omega
    have hM : (T'.P (i.val + 1)).M = ((frameOf T k βnext Tera).P (i.val + 1)).M :=
      run_solvesStage_aux_M T T' k βnext hA hβ _ him
    obtain ⟨Rk, hKin, -⟩ := hlayers (i.val + 1) (by omega) him
    obtain ⟨-, -, _⟩ := hkin (i.val + 1) (by omega) him
    have htIn : T'.tIn (i.val + 1) = T.tIn (i.val + 1) := by
      change T'.t (i.val + 1 - 1) = T.t (i.val + 1 - 1)
      exact (hA.times (i.val + 1 - 1) (by omega)).1
    have hFt : (frameOf T k βnext Tera).tIn (i.val + 1) = T.tIn (i.val + 1) := hFtIn _ him
    have htks : T.tIn (i.val + 1) < s := (htInk _ him).trans_lt hs.1
    have hsera : s ∈ Icc (T'.tIn (i.val + 1)) t₁ := ⟨by rw [htIn]; exact htks.le, hs.2.le⟩
    have htin_era : T'.tIn (i.val + 1) ∈ Icc (T'.tIn (i.val + 1)) t₁ :=
      ⟨le_rfl, by rw [htIn]; exact htks.le.trans hs.2.le⟩
    have hnhds : Icc (T'.tIn (i.val + 1)) t₁ ∈ 𝓝 s := Icc_mem_nhds (by rw [htIn]; exact htks) hs.2
    have hnear : ∀ᶠ s' in 𝓝 s, s' ∈ Ioo (T.tIn (i.val + 1)) t₁ := Ioo_mem_nhds htks hs.2
    have holder : ∀ s' ∈ Icc (T.tIn (i.val + 1)) t₁, ∀ x,
        T'.Thlt (i.val + 1) s' x = (bg0 (frameOf T k βnext Tera) κ Pr Z (i.val + 1)).Th s' x ∧
        (∑ j ∈ Finset.range (i.val + 1), T'.uL j s' x) =
          (bg0 (frameOf T k βnext Tera) κ Pr Z (i.val + 1)).U s' x := by
      intro s' hs' x
      obtain ⟨-, -, hThZ, hUZ, -⟩ := fieldOf_succ (frameOf T k βnext Tera) κ Pr Z i.val i.isLt
      have hj : ∀ j ∈ Finset.range (i.val + 1), s' ∈ Icc (T.tIn j) t₁ := fun j hj ↦ by
        have hj' := Finset.mem_range.1 hj
        have := hFOK.tIn_mono j (i.val + 1) hj'.le
        rw [hFtIn j (by omega), hFt] at this
        exact ⟨this.trans hs'.1, hs'.2⟩
      refine ⟨?_, ?_⟩
      · rw [hThZ]
        exact Finset.sum_congr rfl fun j hjm ↦ by
          rw [(fields j (by have := Finset.mem_range.1 hjm; omega) s' (hj j hjm)).1]
      · rw [hUZ]
        exact Finset.sum_congr rfl fun j hjm ↦ by
          rw [(fields j (by have := Finset.mem_range.1 hjm; omega) s' (hj j hjm)).2.2]
    have hU : (T'.bg (i.val + 1) t₁).U s =
        Ufull (frameOf T k βnext Tera) κ Pr φ Z (i.val + 1) s := by
      funext x
      change T'.Ult (i.val + 1) (min s t₁) x = Fψ (frameOf T k βnext Tera) κ Pr φ Z s •
          perpGrad Pr.H x + (bg0 (frameOf T k βnext Tera) κ Pr Z (i.val + 1)).U s x
      rw [min_eq_left hs.2.le, ← (holder s ⟨htks.le, hs.2.le⟩ x).2, ← hψ.deriv]
      rfl
    have hXeq : ∀ s' ∈ Icc (T.tIn (i.val + 1)) t₁, XtOf (frameOf T k βnext Tera) Z i s' =
        hM ▸ Rk.Xt s' := by
      intro s' hs'
      have hsT : s' ∈ Icc (T'.tIn (i.val + 1)) t₁ := by rw [htIn]; exact hs'
      have hev : Analysis.Poly.eval (hM ▸ Rk.Xt s') = T'.X (i.val + 1) s' := by
        rw [(run_solvesStage_aux_castLinVec hM (Rk.Xt s')).2]; funext x; exact hKin.X_eq s' hsT x
      change Analysis.jet ((frameOf T k βnext Tera).P (i.val + 1)).M
          (T'.X (i.val + 1) (max s' (T.tIn (i.val + 1)))) = _
      rw [max_eq_left hs'.1, ← hev, Analysis.D3_1_jet_eval]
    have hX : HasDerivAt (fun s' ↦ XtOf (frameOf T k βnext Tera) Z i s')
        (Analysis.truncField ((frameOf T k βnext Tera).P (i.val + 1)).M
          ((frameOf T k βnext Tera).P (i.val + 1)).M
          (Ufull (frameOf T k βnext Tera) κ Pr φ Z (i.val + 1)) s
          (XtOf (frameOf T k βnext Tera) Z i s)) s := by
      have h1 :=
        ((run_solvesStage_aux_castSolves hM _ _ Rk.Xt Rk.phase.solves) s hsera).hasDerivAt hnhds
      rw [hXeq s ⟨htks.le, hs.2.le⟩]
      have hval : Analysis.truncField ((frameOf T k βnext Tera).P (i.val + 1)).M
          ((frameOf T k βnext Tera).P (i.val + 1)).M (T'.bg (i.val + 1) t₁).U s (hM ▸ Rk.Xt s) =
          Analysis.truncField ((frameOf T k βnext Tera).P (i.val + 1)).M
            ((frameOf T k βnext Tera).P (i.val + 1)).M
            (Ufull (frameOf T k βnext Tera) κ Pr φ Z (i.val + 1)) s (hM ▸ Rk.Xt s) := by
        unfold Analysis.truncField; rw [hU]
      rw [← hval]
      exact h1.congr_of_eventuallyEq (hnear.mono fun s' hs' ↦ hXeq s' ⟨hs'.1.le, hs'.2.le⟩)
    have hY : HasDerivAt (fun s' ↦ YOf (frameOf T k βnext Tera) Z i s')
        ((fderiv ℝ (Ufull (frameOf T k βnext Tera) κ Pr φ Z (i.val + 1) s) 0).comp
          (YOf (frameOf T k βnext Tera) Z i s)) s := by
      have h1 := (Rk.flow.eqn (T'.tIn (i.val + 1)) htin_era s hsera).hasDerivAt hnhds
      have hYeq : ∀ s' ∈ Icc (T.tIn (i.val + 1)) t₁, YOf (frameOf T k βnext Tera) Z i s' =
          Rk.Phi s' (T'.tIn (i.val + 1)) := by
        intro s' hs'
        have hsT : s' ∈ Icc (T'.tIn (i.val + 1)) t₁ := by rw [htIn]; exact hs'
        change T'.Phi (i.val + 1) (max s' (T.tIn (i.val + 1))) (T.tIn (i.val + 1)) = _
        rw [max_eq_left hs'.1, ← htIn, hKin.Phi_eq _ htin_era s' hsT]
      rw [hYeq s ⟨htks.le, hs.2.le⟩]
      have hval : ((T'.bg (i.val + 1) t₁).D s).comp (Rk.Phi s (T'.tIn (i.val + 1))) =
          (fderiv ℝ (Ufull (frameOf T k βnext Tera) κ Pr φ Z (i.val + 1) s) 0).comp
            (Rk.Phi s (T'.tIn (i.val + 1))) := by
        unfold Layer.Background.D; rw [hU]
      rw [← hval]
      exact h1.congr_of_eventuallyEq (hnear.mono fun s' hs' ↦ hYeq s' ⟨hs'.1.le, hs'.2.le⟩)
    have hYR : HasDerivAt (fun s' ↦ YROf (frameOf T k βnext Tera) Z i s')
        (((bg0 (frameOf T k βnext Tera) κ Pr Z (i.val + 1)).sigma κ •
          ampGen (aCoef (bg0 (frameOf T k βnext Tera) κ Pr Z (i.val + 1))
            (XtOf (frameOf T k βnext Tera) Z i) s)
            (bCoef (XtOf (frameOf T k βnext Tera) Z i) s)).comp (YROf (frameOf T k βnext Tera)
            Z i s)) s := by
      have h1 := (Rk.prop.eqn (T'.tIn (i.val + 1)) htin_era s hsera).hasDerivAt hnhds
      have hYeq : ∀ s' ∈ Icc (T.tIn (i.val + 1)) t₁, YROf (frameOf T k βnext Tera) Z i s' =
          Rk.Rhat s' (T'.tIn (i.val + 1)) := by
        intro s' hs'
        have hsT : s' ∈ Icc (T'.tIn (i.val + 1)) t₁ := by rw [htIn]; exact hs'
        change T'.Rhat (i.val + 1) (max s' (T.tIn (i.val + 1))) (T.tIn (i.val + 1)) = _
        rw [max_eq_left hs'.1, ← htIn, hKin.Rhat_eq _ htin_era s' hsT]
      rw [hYeq s ⟨htks.le, hs.2.le⟩]
      have hThs : ∀ s' ∈ Icc (T.tIn (i.val + 1)) t₁, (T'.bg (i.val + 1) t₁).Th s' =
          (bg0 (frameOf T k βnext Tera) κ Pr Z (i.val + 1)).Th s' :=
        fun s' hs' ↦ funext fun x ↦ by
          change T'.Thlt (i.val + 1) (min s' t₁) x =
              _; rw [min_eq_left hs'.2]; exact (holder s' hs' x).1
      have hG : ∀ s' ∈ Icc (T.tIn (i.val + 1)) t₁, (T'.bg (i.val + 1) t₁).G s' =
          (bg0 (frameOf T k βnext Tera) κ Pr Z (i.val + 1)).G s' :=
        fun s' hs' ↦ by unfold Layer.Background.G; rw [hThs s' hs']
      have hAf : (T'.bg (i.val + 1) t₁).Aflat =
          (bg0 (frameOf T k βnext Tera) κ Pr Z (i.val + 1)).Aflat := by
        change ‖(T'.bg (i.val + 1) t₁).G (T'.tIn (i.val + 1))‖ =
            ‖(bg0 (frameOf T k βnext Tera) κ Pr Z (i.val + 1)).G
            ((frameOf T k βnext Tera).tIn (i.val + 1))‖
        rw [htIn, hFt, hG _ ⟨le_rfl, htks.le.trans hs.2.le⟩]
      have hxi : Layer.xiN Rk.Xt s = Layer.xiN (XtOf (frameOf T k βnext Tera) Z i) s := by
        change Analysis.Poly.linVec (Rk.Xt s) =
            Analysis.Poly.linVec (XtOf (frameOf T k βnext Tera) Z i s)
        rw [hXeq s ⟨htks.le, hs.2.le⟩, (run_solvesStage_aux_castLinVec hM (Rk.Xt s)).1]
      have hval :
          ((T'.bg (i.val + 1) t₁).sigma κ •
            ampGen (aCoef (T'.bg (i.val + 1) t₁) Rk.Xt s) (bCoef Rk.Xt s)).comp
          (Rk.Rhat s (T'.tIn (i.val + 1))) =
          ((bg0 (frameOf T k βnext Tera) κ Pr Z (i.val + 1)).sigma κ •
            ampGen (aCoef (bg0 (frameOf T k βnext Tera) κ Pr Z (i.val + 1))
              (XtOf (frameOf T k βnext Tera) Z i) s)
              (bCoef (XtOf (frameOf T k βnext Tera) Z i) s)).comp
          (Rk.Rhat s (T'.tIn (i.val + 1))) := by
        unfold Layer.Background.sigma Layer.aCoef Layer.bCoef
        rw [hAf, hxi, hG s ⟨htks.le, hs.2.le⟩]
      rw [← hval]
      exact h1.congr_of_eventuallyEq (hnear.mono fun s' hs' ↦ hYeq s' ⟨hs'.1.le, hs'.2.le⟩)
    exact hX.prodMk (hY.prodMk hYR)
  exact hψ.prodMk (hOm.prodMk (hasDerivAt_pi.2 hlayer))

/-- On `[T.t k, t₁]` the true strain rate of the run is minus the stirrer rate that the window law
gives, `-(Strue k t) = Fψ (lawW) t`. -/
theorem run_solvesStage_aux_windowLawIcc {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr)
    (k : ℕ) (βnext Tera : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ R γ cc : ℝ)
    (r₀ : Fin (k + 1) → ℝ)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁) (hB : T'.BaseOK)
    (hFOK : FrameOK (frameOf T k βnext Tera) κ Tera R γ cc r₀) (ht₁ : t₁ ≤ Tera) (htk : 0 ≤ T.t k)
    (hcont : ContinuousOn (historyOf T T' k βnext Tera) (Icc 0 t₁))
    (hmem : ∀ s ∈ Icc 0 t₁, historyOf T T' k βnext Tera s ∈
      Region (frameOf T k βnext Tera) R γ cc r₀)
    (hH : HistOK (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) t₁ R)
    (t : ℝ) (ht : t ∈ Icc (T.t k) t₁) :
    -(T'.Strue k t) = Fψ (frameOf T k βnext Tera) κ Pr (lawW (frameOf T k βnext Tera))
      (historyOf T T' k βnext Tera) t := by
  set Z : ℝ → E (frameOf T k βnext Tera) := historyOf T T' k βnext Tera
  have fields := run_solvesStage_aux_fields T T' k βnext Tera c t₁ R γ cc r₀ hrun hB hFOK ht₁
      htk hcont hmem hH
  have htk1 : T.t k ≤ t₁ := hrun.2.2.2.1
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T k βnext Tera).tIn j = T.tIn j := fun j hj ↦ by
    change T.tIn (min j (k + 1)) = T.tIn j; rw [min_eq_left hj]
  have htInk : ∀ j, j ≤ k + 1 → T.tIn j ≤ T.t k := fun j hj ↦ by
    have := hFOK.tIn_mono j (k + 1) hj
    rw [hFtIn j hj, hFtIn (k + 1) le_rfl] at this
    exact this
  set Mx : ℕ := (Finset.range (k + 2)).sup (fun m ↦ ((frameOf T k βnext Tera).P m).M) + 1
  obtain ⟨Cr, -, hCr⟩ := tower_layers_reg_aux_main (frameOf T k βnext Tera) κ Pr Tera R γ
      cc r₀ hFOK Mx (k + 1)
  have h0t₁ : 0 ≤ t₁ := htk.trans htk1
  have hadm : Kit.VolterraAdm 0 t₁ t₁ Z (Region (frameOf T k βnext Tera) R γ cc r₀) Z :=
    ⟨fun _ _ ↦ rfl, hcont, fun s hs ↦ hmem s ⟨h0t₁.trans hs.1, hs.2⟩⟩
  have facts := hCr t₁ t₁ Z Z h0t₁ le_rfl ht₁ hcont hmem hH hadm
  have hdiff : ∀ i < k, DifferentiableAt ℝ ((fieldOf (frameOf T k βnext Tera) κ Pr Z i).u t) 0 := by
    intro i hi
    have hsm := (facts i (by omega) (by change i ≤ k; omega)).2.2.1
    have htI : t ∈ Icc ((frameOf T k βnext Tera).tIn i) t₁ := by
      rw [hFtIn i (by omega)]; exact ⟨(htInk i (by omega)).trans ht.1, ht.2⟩
    exact ((contDiff_euclidean.2 fun q ↦ contDiffOn_univ.1 ((hsm q).smooth t htI)).differentiable
      (by simp)).differentiableAt
  have hcore := steeringProfile_core_jets Pr
  have hVd : HasFDerivAt (perpGrad Pr.H) (fderiv ℝ (perpGrad Pr.H) 0) 0 := by
    have hVc : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ perpGrad Pr.H x q) := by
      intro q; fin_cases q
      · rw [show (fun x ↦ perpGrad Pr.H x ((fun i ↦ i) ⟨0, by norm_num⟩)) =
            fun x ↦ (-1 : ℝ) * ∂[1] Pr.H x from funext fun x ↦ tower_layers_lip_aux_perp0 _ x]
        exact contDiff_const.mul (contDiff_top_iteratedPartialDeriv Pr.hH.smooth [1])
      · rw [show (fun x ↦ perpGrad Pr.H x ((fun i ↦ i) ⟨1, by norm_num⟩)) =
            fun x ↦ ∂[0] Pr.H x from funext fun x ↦ tower_layers_lip_aux_perp1 _ x]
        exact contDiff_top_iteratedPartialDeriv Pr.hH.smooth [0]
    exact (((contDiff_euclidean.2 hVc).differentiable (by simp)).differentiableAt).hasFDerivAt
  have hUlt : T'.Ult k t = deriv T'.ψ t • perpGrad Pr.H +
      ∑ i ∈ Finset.range k, (fieldOf (frameOf T k βnext Tera) κ Pr Z i).u t := by
    funext x
    rw [Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
    change deriv T'.ψ t • perpGrad Pr.H x + ∑ i ∈ Finset.range k, T'.uL i t x = _
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      have hi' := Finset.mem_range.1 hi
      rw [(fields i hi'.le t ⟨(htInk i (by omega)).trans ht.1, ht.2⟩).2.2]
  have hD : T'.Dlt k t = deriv T'.ψ t • fderiv ℝ (perpGrad Pr.H) 0 +
      ∑ i ∈ Finset.range k, fderiv ℝ ((fieldOf (frameOf T k βnext Tera) κ Pr Z i).u t) 0 := by
    change fderiv ℝ (fun x ↦ T'.Ult k (min t t) x) 0 = _
    rw [min_self, show (fun x ↦ T'.Ult k t x) = T'.Ult k t from rfl, hUlt]
    exact ((hVd.const_smul (deriv T'.ψ t)).add
      (HasFDerivAt.sum fun i hi ↦ (hdiff i (Finset.mem_range.1 hi)).hasFDerivAt)).fderiv
  have hsum : sumOlder (frameOf T k βnext Tera) (siteGrads (frameOf T k βnext Tera) κ Pr Z t) =
      ∑ i ∈ Finset.range k, fderiv ℝ ((fieldOf (frameOf T k βnext Tera) κ Pr Z i).u t) 0 :=
    local_step_repack_core_aux_sumOlder _ _ (fun i ↦
      fderiv ℝ ((fieldOf (frameOf T k βnext Tera) κ Pr Z i).u t) 0)
      (fun _ _ ↦ rfl)
  obtain ⟨-, hpar, -, -⟩ := historyOf_reads T T' k βnext Tera t
    (by change T.t (k + 1 - 1) ≤ t; rw [Nat.add_sub_cancel]; exact ht.1)
      ((htInk k (by omega)).trans ht.1)
  change -(T'.Strue k t) = lawW (frameOf T k βnext Tera) t (Z t)
      (siteGrads (frameOf T k βnext Tera) κ Pr Z t)
  unfold lawW lawWdir Tower.TowerData.Strue
  rw [hpar, hsum, hD, neg_div, neg_neg]
  congr 2
  rw [add_apply, smul_apply, hcore.2.1,
    sum_apply]
  abel

end Tower
end Evolution
end BoussinesqBlowup
