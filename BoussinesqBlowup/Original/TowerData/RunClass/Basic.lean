/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.ReducedSystem.LandingWindows
public import BoussinesqBlowup.Original.TowerData.State
public import BoussinesqBlowup.Original.Layer.Stage.StageProposition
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
import Mathlib.Topology.Sheaves.Init

/-!
# Stage runs and their records

What it means for a tower `T'` to be a run of stage `k` of a tower `T`. A `ControlScheme` fixes the
admissible hump lengths and the shape of the manoeuvre, and `flatScheme` is the scheme of the
construction, with hump lengths `D ∈ [0.2, 1.60]`. `IsStageRun` lists the facts of a complete run:
agreement with `T` up to `t k`, the window law before the manoeuvre, the excursion of the
manoeuvre, smoothness and the kinematic recipe of every layer. `IsPartialRun` is the same up to a
time `t₁`, and `landingFn` is the child's `whatD` at the end of the run, as a function of `D`.

The records the bootstrap of Theorem H carries are defined here too: `StageCond`, `StageDrive`,
`StagePDE`, `StageSizes`, `StageJets` and their conjunction `StageRecords`. Agreement of towers
(`AgreesUpTo`, `RunsAgreeUpTo`) keeps the backgrounds and the built layers
(`bg_eq_of_agrees`, `childBuiltAt_transport`), and agreement of presentations on an interval
passes through their sums, products and `omToTrig`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer ReducedSystem

/-- A family of manoeuvres indexed by a hump length: the predicate `IsExcursion ψ0 D pe C SD` that
says what the excursion of the stirrer with hump length `D` is, and the range `[u0, Dhi]` of hump
lengths. -/
structure ControlScheme where
  /-- The excursion predicate `IsExcursion ψ₀ D pe C SD`: the stirrer excursion `pe` and the child
  coefficient `C` along the slow clock make an admissible manoeuvre of tilt size `ψ₀` and hump
  length `D` that ends at slow time `SD`. -/
  IsExcursion : ℝ → ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → Prop
  /-- The largest hump length. -/
  Dhi : ℝ
  /-- The smallest hump length. -/
  u0 : ℝ
  /-- The largest hump length is `1.60`. -/
  Dhi_eq : Dhi = 1.60
  /-- The smallest hump length is `0.2`. -/
  u0_eq : u0 = 0.2

/-- A hump length `D` of a control scheme, with `u0 ≤ D ≤ Dhi`. -/
structure ControlMember (S : ControlScheme) where
  /-- The hump length. -/
  D : ℝ
  /-- The hump length is at least the smallest one. -/
  lo : S.u0 ≤ D
  /-- The hump length is at most the largest one. -/
  le : D ≤ S.Dhi

namespace ControlMember

/-- Every hump length of a scheme is positive. -/
theorem pos {S : ControlScheme} (c : ControlMember S) : 0 < c.D := by
  have h := c.lo
  rw [S.u0_eq] at h
  linarith
end ControlMember

/-- The control scheme of the construction: the over-tilt rises below `1` until the crossing at slow
time `sv`, then the excursion follows the realised flat over-tilt control with hump length `D`, and
the manoeuvre ends at slow time `sv + D`, with `D ∈ [0.2, 1.60]`. -/
@[expose] def flatScheme : ControlScheme where
  IsExcursion ψ₀ D pe C SD :=
    ∃ sv σv : ℝ, 0 < sv ∧
      (∀ s ∈ Ico 0 sv, overTilt ψ₀ (flatControl s) (C s) < 1) ∧
      overTilt ψ₀ (flatControl sv) (C sv) = 1 ∧
      HasDerivWithinAt (fun s ↦ overTilt ψ₀ (flatControl s) (C s)) σv (Iic sv) sv ∧
      (∀ s, 0 ≤ s → pe s = ψ₀ * flatRealizedControl ψ₀ σv D sv C s) ∧ SD = sv + D
  Dhi := 1.60
  u0 := 0.2
  Dhi_eq := rfl
  u0_eq := rfl

namespace TowerData

variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)

/-- The rotation rate of the unit wave vector of layer `k` caused by its background velocity
gradient without the stirrer. The window law `ψ' = -Strue k` holds that wave vector still. -/
@[expose] def Strue (k : ℕ) (t' : ℝ) : ℝ :=
  -(inner ℝ (T.xiN k t') ((T.Dlt k t') (perp (T.xiN k t')) -
    deriv T.ψ t' • perp (perp (T.xiN k t')))) / ‖T.xiN k t'‖ ^ 2

/-- The scheduled tilt `steerSched j · frakA (j - 1)^(-1/3)` of the manoeuvre that builds layer `j`.
-/
@[expose] def psi0Sched (j : ℕ) : ℝ := T.steerSched j * T.frakA (j - 1) ^ (-(1 / 3 : ℝ))

/-- The child tilt `C = psi0 (k + 1) ⟨ξ_{k+1}, ξ̂_k⟩ / ⟨ξ_{k+1}^⊥, ξ̂_k⟩`, the first number of the
reduced state. -/
@[expose] def childC (k : ℕ) (t' : ℝ) : ℝ :=
  T.psi0 (k + 1) * inner ℝ (T.xiN (k + 1) t') ((‖T.xiN k t'‖)⁻¹ • T.xiN k t') /
    inner ℝ (perp (T.xiN (k + 1) t')) ((‖T.xiN k t'‖)⁻¹ • T.xiN k t')

/-- Slow time of stage `k`, `varpi (t - manStart (k + 1))` with the slow rate taken at the start of
the manoeuvre. -/
@[expose] def slow (k : ℕ) (t' : ℝ) : ℝ :=
  T.psi0 (k + 1) * Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))) * (t' - T.manStart (k + 1))

/-- The slow rate `psi0 (k + 1) sqrt (κ Agrad k (manStart (k + 1)))` of stage `k`. -/
@[expose] def varpiS (k : ℕ) : ℝ := T.psi0 (k + 1) * Real.sqrt (κ * T.Agrad k (T.manStart (k + 1)))

/-- The time `manStart (k + 1) + s / varpiS k` at slow time `s` of stage `k`. -/
@[expose] def ofSlow (k : ℕ) (s : ℝ) : ℝ := T.manStart (k + 1) + s / T.varpiS k

/-- The size constants of the layer estimate `exists_stageOutput`, chosen by `Classical.choose`. -/
@[expose] def _root_.BoussinesqBlowup.Tower.CszOf (Pr : Profiles) (β C : ℝ) : ℕ → ℝ :=
  Classical.choose (Classical.choose_spec (Layer.exists_stageOutput Pr β C))

/-- The shear constant of the layer estimate `exists_stageOutput`, chosen by `Classical.choose`. -/
@[expose] def _root_.BoussinesqBlowup.Tower.CshOf (Pr : Profiles) (β C : ℝ) : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Layer.exists_stageOutput Pr β C)))

/-- Layer `m` is built at its parking time: every recipe matching its kinematics yields the stage
output of chapter 07 with the constants `CszOf` and `CshOf`. -/
@[expose] def ChildBuiltAt (Cg : ℝ → ℝ) (m : ℕ) : Prop :=
  ∀ R : RecipeKin κ (T.P m).M (T.bg m (T.t m)), T.IsKinOn m (T.t m) R →
    ∃ tv : ℝ, Layer.StageOutput Pr (T.P m) (T.bg m (T.t m)) R (T.N (m - 1)) tv (T.t m)
      (CszOf Pr (T.P m).β (Cg (T.P m).β)) (CshOf Pr (T.P m).β (Cg (T.P m).β))

/-- The force of layer `m` is small up to `t`: for every matching recipe, each good force piece and
the final error have `C^m0` norms with velocity at most `N^(-1/2)`. -/
@[expose] def ForceOKAt (m : ℕ) (t' : ℝ) : Prop :=
  ∀ R : RecipeKin κ (T.P m).M (T.bg m t'), T.IsKinOn m t' R → ∀ t ∈ Icc (T.tIn m) t',
    (∀ j ≤ (T.P m).M,
      Analysis.cnorm (T.P m).m0 (Layer.FgoodTh Pr (T.P m) R (T.N (m - 1)) j t) +
          Layer.velCnorm (T.P m).m0 (biotSavart (Layer.FgoodOm Pr (T.P m) R (T.N (m - 1)) j t)) ≤
        ENNReal.ofReal ((T.P m).N ^ (-(1 / 2 : ℝ)))) ∧
    Analysis.cnorm (T.P m).m0 (Layer.Pres2.realTh R.X (T.P m).N
      (Layer.Ftilde Pr (T.P m) R (T.N (m - 1)) (T.P m).M) t) +
        Layer.velCnorm (T.P m).m0
          (biotSavart (Layer.Pres2.realOm R.X (T.P m).N
            (Layer.Ftilde Pr (T.P m) R (T.N (m - 1)) (T.P m).M) t)) ≤
      ENNReal.ofReal ((T.P m).N ^ (-(1 : ℝ)))

end TowerData

namespace TowerData

variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)

/-- The positive level factor `λ_k` that converts the child's `whatD` into the fourth reduced number
`V`. -/
@[expose] def levelScale (k : ℕ) : ℝ :=
  Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))) /
    (Real.sqrt (κ * T.Aflat4 (k + 1)) *
      inner ℝ (perp (T.xiN (k + 1) (T.manStart (k + 1))))
        ((‖T.xiN k (T.manStart (k + 1))‖)⁻¹ • T.xiN k (T.manStart (k + 1))))

/-- The component `⟨ξ_{k+1}^⊥, ξ̂_k⟩` of the child's unit frequency wave vector across the parent's
unit wave vector. -/
@[expose] def khat (k : ℕ) (u : ℝ) : ℝ :=
  inner ℝ (perp (T.xiN (k + 1) u)) ((‖T.xiN k u‖)⁻¹ • T.xiN k u)

/-- The reduced state of stage `k` at slow time `s`: the child tilt `C`, the change of the parent's
vorticity in units of its rate `Φ`, the child's growth `Θ` and `V = psi0 λ_k whatD` (equation (9.7)
of the book). -/
@[expose] def zOf (k : ℕ) (s : ℝ) : St :=
  ![T.childC k (T.ofSlow k s),
    (T.Omega k (T.ofSlow k s) - T.Omega k (T.manStart (k + 1))) /
      Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))),
    T.growth (k + 1) (T.ofSlow k s),
    T.psi0 (k + 1) * T.levelScale k * T.whatD (k + 1) (T.ofSlow k s)]

end TowerData

/-- Every member of the family `run` is dressed: its tilt is at most `1/800`, and its reduced state
is the trajectory of a flat manoeuvre with the same hump length, starting from a box point, for a
`C^1` dressing in the realised Big box at `k = 1` and in the realised Small box for `k ≥ 2`. -/
@[expose] def RunDressed {κ : ℝ} {Pr : Profiles} (_T : TowerData κ Pr) (k : ℕ)
    (run : ControlMember flatScheme → TowerData κ Pr) : Prop :=
  ∀ c : ControlMember flatScheme, (run c).psi0 (k + 1) ≤ 1 / 800 ∧
    ∃ c₀ Θ₀ w : ℝ, IsBoxPoint ((run c).psi0 (k + 1)) c₀ Θ₀ w ∧
    ∃ d : Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧ (2 ≤ k → d.InRealizedSmallBox) ∧
      ∃ M : FlatManoeuvre ((run c).psi0 (k + 1)) c₀ Θ₀ w d, M.D = c.D ∧
        ∀ s ∈ Icc 0 M.SD, M.traj s = (run c).zOf k s

namespace TowerData
variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)

/-- The scaled gradient size `κ Agrad n` of layer `n` at the start of the next manoeuvre. -/
@[expose] def frakAman (n : ℕ) : ℝ := κ * T.Agrad n (T.manStart (n + 1))
end TowerData

namespace TowerData

variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)

/-- `T'` agrees with `T` up to stage `k`: the same base, parameters, times and stirrer up to `t k`,
and the same layers, phases and propagators at every time up to `t k`. -/
structure AgreesUpTo (T' : TowerData κ Pr) (k : ℕ) : Prop where
  /-- The base is the same. -/
  base : T'.base = T.base
  /-- The layer parameters up to `k` and the selected hump lengths before `k` are the same. -/
  params : ∀ m, m ≤ k → T'.P m = T.P m ∧ (m < k → T'.Dsel m = T.Dsel m)
  /-- The parking times and manoeuvre starts up to `k` are the same. -/
  times : ∀ m, m ≤ k → T'.t m = T.t m ∧ T'.manStart m = T.manStart m
  /-- The stirrer angle is the same up to `t k`. -/
  control : ∀ t' ≤ T.t k, T'.ψ t' = T.ψ t'
  /-- The stirrer rate at `t k` is the same. -/
  control_deriv : deriv T'.ψ (T.t k) = deriv T.ψ (T.t k)
  /-- The layer fields and phases up to `k` are the same up to `t k`. -/
  fields : ∀ m, m ≤ k → ∀ t' ≤ T.t k,
    T'.θL m t' = T.θL m t' ∧ T'.omL m t' = T.omL m t' ∧ T'.uL m t' = T.uL m t' ∧
    T'.X m t' = T.X m t'
  /-- The flows and amplitude propagators up to `k` are the same up to `t k`. -/
  kin : ∀ m, m ≤ k → ∀ s ≤ T.t k, ∀ t' ≤ T.t k, T'.Phi m t' s = T.Phi m t' s ∧
    T'.Rhat m t' s = T.Rhat m t' s

end TowerData

/-- Towers that agree up to stage `k` have the same backgrounds for every layer `m ≤ k + 1` that has
entered by `t k`, frozen at any time up to `t k`. -/
theorem bg_eq_of_agrees {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (h : T.AgreesUpTo T' k) (m : ℕ) (hm : m ≤ k + 1) (htIn : T.tIn m ≤ T.t k) (τ' : ℝ)
    (hτ : τ' ≤ T.t k) :
    T'.bg m τ' = T.bg m τ' := by
  have hder : ∀ s, s ≤ T.t k → deriv T'.ψ s = deriv T.ψ s := by
    intro s hs
    rcases eq_or_lt_of_le hs with h' | h'
    · rw [h']; exact h.control_deriv
    · apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Iio_mem_nhds h'] with u hu
      exact h.control u (le_of_lt hu)
  have htIn' : T'.tIn m = T.tIn m := by
    unfold TowerData.tIn
    exact (h.times (m - 1) (by omega)).1
  have hmin : ∀ t, min t τ' ≤ T.t k := fun t ↦ (min_le_right _ _).trans hτ
  have hψ : (fun t ↦ T'.ψ (min t τ')) = fun t ↦ T.ψ (min t τ') :=
    funext fun t ↦ h.control _ (hmin t)
  have hfields : ∀ i, i < m → ∀ s, s ≤ T.t k →
      T'.θL i s = T.θL i s ∧ T'.omL i s = T.omL i s ∧ T'.uL i s = T.uL i s := by
    intro i hi s hs
    have hf := h.fields i (by omega) s hs
    exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
  have hU : (fun t ↦ T'.Ult m (min t τ')) = fun t ↦ T.Ult m (min t τ') := by
    funext t; funext x
    unfold TowerData.Ult TowerData.uSt
    rw [hder _ (hmin t)]
    congr 1
    exact Finset.sum_congr rfl (fun i hi ↦ by
      rw [(hfields i (Finset.mem_range.1 hi) _ (hmin t)).2.2])
  have hTh : (fun t ↦ T'.Thlt m (min t τ')) = fun t ↦ T.Thlt m (min t τ') := by
    funext t; funext x
    unfold TowerData.Thlt
    exact Finset.sum_congr rfl (fun i hi ↦ by rw [(hfields i (Finset.mem_range.1 hi) _ (hmin t)).1])
  have hOm : (fun t ↦ T'.Omlt m (min t τ')) = fun t ↦ T.Omlt m (min t τ') := by
    funext t; funext x
    unfold TowerData.Omlt TowerData.omSt
    rw [hder _ (hmin t)]
    congr 1
    exact Finset.sum_congr rfl (fun i hi ↦ by
      rw [(hfields i (Finset.mem_range.1 hi) _ (hmin t)).2.1])
  have hframe : T'.frameAt m = T.frameAt m := by
    unfold TowerData.frameAt
    by_cases hm1 : m ≤ 1
    · simp [hm1]
    · rw [ite_eq_right hm1, ite_eq_right hm1, htIn']
      have hX : T'.X (m - 1) (T.tIn m) = T.X (m - 1) (T.tIn m) :=
        (h.fields (m - 1) (by omega) _ htIn).2.2.2
      rw [hX]
  unfold TowerData.bg
  rw [htIn', hψ, hU, hTh, hOm, hframe]

/-- `ChildBuiltAt` restated for any recipe whose parameters, background and kinematics equal those
of layer `m`, the rewriting step of `childBuiltAt_transport`. -/
private theorem childBuiltAt_transport_aux {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (m : ℕ)
    (hb : T.ChildBuiltAt Cg m) (p' : LayerParams) (B' : Background) (τ : ℝ)
    (hp : p' = T.P m) (hτ : τ = T.t m) (hB : B' = T.bg m τ) (R' : RecipeKin κ p'.M B')
    (hX : ∀ t' ∈ Icc (T.tIn m) τ, ∀ x, R'.X t' x = T.X m t' x)
    (hPhi : ∀ s ∈ Icc (T.tIn m) τ, ∀ t' ∈ Icc (T.tIn m) τ, R'.Phi t' s = T.Phi m t' s)
    (hRhat : ∀ s ∈ Icc (T.tIn m) τ, ∀ t' ∈ Icc (T.tIn m) τ, R'.Rhat t' s = T.Rhat m t' s) :
    ∃ tv : ℝ, StageOutput Pr p' B' R' (T.N (m - 1)) tv τ (CszOf Pr p'.β (Cg p'.β))
      (CshOf Pr p'.β (Cg p'.β)) := by
  subst hp; subst hτ; subst hB
  exact hb R' ⟨hX, hPhi, hRhat⟩

/-- A layer `m ≤ k` built in `T` is built in every tower that agrees with `T` up to stage `k`. -/
theorem childBuiltAt_transport {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ) (T T' : TowerData κ Pr) (k : ℕ)
    (h : T.AgreesUpTo T' k) (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ k) (hmono : ∀ i, i ≤ k → T.t i ≤ T.t k)
    (hb : T.ChildBuiltAt Cg m) :
    T'.ChildBuiltAt Cg m := by
  have hP : T'.P m = T.P m := (h.params m hm).1
  have ht : T'.t m = T.t m := (h.times m hm).1
  have htm : T.t m ≤ T.t k := hmono m hm
  have htIn : T.tIn m ≤ T.t k := hmono (m - 1) (by omega)
  have htIn' : T'.tIn m = T.tIn m := by unfold TowerData.tIn; exact (h.times (m - 1) (by omega)).1
  have hbg : T'.bg m (T'.t m) = T.bg m (T'.t m) := by
    rw [ht]; exact bg_eq_of_agrees T T' k h m (by omega) htIn (T.t m) htm
  have hN : T'.N (m - 1) = T.N (m - 1) := by
    unfold TowerData.N
    rcases Nat.eq_zero_or_pos (m - 1) with h0 | h0
    · simp [h0, h.base]
    · rw [ite_eq_right h0.ne', ite_eq_right h0.ne', (h.params (m - 1) (by omega)).1]
  intro R' hR'
  rw [hN]
  refine childBuiltAt_transport_aux Cg T m hb (T'.P m) (T'.bg m (T'.t m)) (T'.t m) hP ht
      hbg R' ?_ ?_ ?_
  · intro t' ht' x
    rw [hR'.X_eq t' ⟨htIn' ▸ ht'.1, ht'.2⟩ x]
    exact congrFun (h.fields m hm t' (ht'.2.trans (ht ▸ htm))).2.2.2 x
  · intro s hs t' ht'
    rw [hR'.Phi_eq s ⟨htIn' ▸ hs.1, hs.2⟩ t' ⟨htIn' ▸ ht'.1, ht'.2⟩]
    exact (h.kin m hm s (hs.2.trans (ht ▸ htm)) t' (ht'.2.trans (ht ▸ htm))).1
  · intro s hs t' ht'
    rw [hR'.Rhat_eq s ⟨htIn' ▸ hs.1, hs.2⟩ t' ⟨htIn' ▸ ht'.1, ht'.2⟩]
    exact (h.kin m hm s (hs.2.trans (ht ▸ htm)) t' (ht'.2.trans (ht ▸ htm))).2

namespace TowerData

variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)

/-- `T'` is a run of stage `k` of `T` with hump length `c.D` and child parameter `βnext`: it agrees
with `T` up to `t k`, follows the window law until the manoeuvre starts, then the excursion of the
scheme, has a smooth stirrer, continuous invertible propagators and a matching recipe for every
layer up to `k + 1`, and its layers are the layers of those recipes. -/
structure IsStageRun (S : ControlScheme) (T' : TowerData κ Pr) (k : ℕ) (c : ControlMember S)
    (βnext : ℝ) : Prop where
  /-- The run agrees with `T` up to stage `k`. -/
  agrees : T.AgreesUpTo T' k
  /-- The manoeuvre starts strictly inside the stage. -/
  tD_gt : T.t k < T'.manStart (k + 1) ∧ T'.manStart (k + 1) < T'.t (k + 1)
  /-- The child has the given `β`. -/
  beta : (T'.P (k + 1)).β = βnext
  /-- The selected hump length is that of the member. -/
  dsel : T'.Dsel k = c.D
  /-- The child's steering constant and amplitude unit follow the schedule. -/
  sched : (T'.P (k + 1)).steer = T.steerSched (k + 1) ∧ (T'.P (k + 1)).aPrev = T'.frakAman k
  /-- The child's gain is the logarithm of its growth at the end of the stage. -/
  lam : (T'.P (k + 1)).Λ = Real.log (T'.growth (k + 1) (T'.t (k + 1)))
  /-- During the window the stirrer turns at minus the true strain. -/
  window_law : ∀ t' ∈ Icc (T.t k) (T'.manStart (k + 1)),
    HasDerivWithinAt T'.ψ (-(T'.Strue k t')) (Icc (T.t k) (T'.manStart (k + 1))) t'
  /-- The window has positive length. -/
  win_pos : T.t k < T'.manStart (k + 1)
  /-- The child coefficient enters the window at minus the entry value. -/
  slope_in : T'.childC k (T.t k) = -(TowerData.entryXOf (k + 1) * T'.psi0 (k + 1))
  /-- During the window the child coefficient stays below the entry value. -/
  slope_first : 1 ≤ k → ∀ t' ∈ Ico (T.t k) (T'.manStart (k + 1)),
    T'.childC k t' < TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)
  /-- At the manoeuvre start the child coefficient is at the entry value. -/
  slope_out : T'.childC k (T'.manStart (k + 1)) = TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)
  /-- During the manoeuvre the stirrer follows an excursion of the scheme around a reference angle
  driven by the strain. -/
  manoeuvre : ∃ ψref : ℝ → ℝ, ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
    (∀ t' ∈ Icc (T'.manStart (k + 1)) (T'.t (k + 1)),
      HasDerivWithinAt ψref (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) (T'.t (k + 1))) t') ∧
    S.IsExcursion (T'.psi0 (k + 1)) c.D (fun s ↦ T'.ψ (T'.ofSlow k s) - ψref (T'.ofSlow k s))
      (fun s ↦ T'.childC k (T'.ofSlow k s)) (T'.slow k (T'.t (k + 1)))
  /-- The stirrer angle is smooth up to the end of the stage. -/
  smooth : ContDiffOn ℝ ∞ T'.ψ (Icc 0 (T'.t (k + 1)))
  /-- The stirrer angle is differentiable at both ends of the stage, with the window law at the
  start. -/
  smooth_ends : DifferentiableAt ℝ T'.ψ (T.t k) ∧ DifferentiableAt ℝ T'.ψ (T'.t (k + 1)) ∧
    deriv T'.ψ (T.t k) = -(T'.Strue k (T.t k))
  /-- The flows and amplitude propagators are continuous and satisfy the cocycle law. -/
  kin_cont : ∀ m, 1 ≤ m → m ≤ k + 1 →
    ContinuousOn (fun p : ℝ × ℝ ↦ T'.Phi m p.1 p.2)
      (Icc (T'.tIn m) (T'.t (k + 1)) ×ˢ Icc (T'.tIn m) (T'.t (k + 1))) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ T'.Rhat m p.1 p.2)
      (Icc (T'.tIn m) (T'.t (k + 1)) ×ˢ Icc (T'.tIn m) (T'.t (k + 1))) ∧
    (∀ s ∈ Icc (T'.tIn m) (T'.t (k + 1)), ∀ t' ∈ Icc (T'.tIn m) (T'.t (k + 1)),
      IsUnit (T'.Phi m s (T'.tIn m)) ∧
      T'.Phi m t' s = (T'.Phi m t' (T'.tIn m)).comp (Ring.inverse (T'.Phi m s (T'.tIn m))) ∧
      IsUnit (T'.Rhat m s (T'.tIn m)) ∧
      T'.Rhat m t' s = (T'.Rhat m t' (T'.tIn m)).comp (Ring.inverse (T'.Rhat m s (T'.tIn m))))
  /-- Every layer up to `k + 1` has a kinematic recipe. -/
  kin : ∀ m, 1 ≤ m → m ≤ k + 1 →
    ∃ R : RecipeKin κ (T'.P m).M (T'.bg m (T'.t (k + 1))), T'.IsKinOn m (T'.t (k + 1)) R
  /-- Every layer up to `k + 1` is the recipe layer of each of its kinematic recipes. -/
  realised : ∀ m, 1 ≤ m → m ≤ k + 1 →
    ∀ R : RecipeKin κ (T'.P m).M (T'.bg m (T'.t (k + 1))), T'.IsKinOn m (T'.t (k + 1)) R →
      ∀ t' ∈ Icc (T'.tIn m) (T'.t (k + 1)), ∀ x,
        T'.θL m t' x = Layer.thetaLayer Pr (T'.P m) R (T'.N (m - 1)) t' x ∧
        T'.omL m t' x = Layer.omegaLayer Pr (T'.P m) R (T'.N (m - 1)) t' x ∧
        T'.uL m t' x = Layer.uLayer Pr (T'.P m) R (T'.N (m - 1)) t' x

/-- The landing function of a family of runs: the child's `whatD` at the end of the run with hump
length `D`, and `0` outside `[u0, Dhi]` (equation (9.6) of the book). -/
@[expose]
def landingFn (S : ControlScheme) (k : ℕ) (run : ControlMember S → TowerData κ Pr) (D : ℝ) : ℝ :=
  if h : S.u0 ≤ D ∧ D ≤ S.Dhi then
    (run ⟨D, h.1, h.2⟩).whatD (k + 1) ((run ⟨D, h.1, h.2⟩).t (k + 1))
  else 0

end TowerData

namespace TowerData

variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)

/-- The gauge `log (N i) ^ Cg β_i` of layer `i`. -/
@[expose] def gaugeJ (Cg : ℝ → ℝ) (i : ℕ) : ℝ := Real.log (T.N i) ^ Cg (T.P i).β

/-- The error size `N i^(-3 β_i / 2) gaugeJ i` of the site jets of layer `i`, and `0` for the base.
-/
@[expose] def epsJ (Cg : ℝ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else T.N i ^ (-(3 * (T.P i).β / 2)) * T.gaugeJ Cg i

end TowerData

/-- The error sizes up to `kmax` vanish at the base, are at most `2.7e-4 ψ0 (j + 1)^2`, and their
sum divided by `1.84` is at most `1e-8`. -/
@[expose] def Abs10UpTo (kmax : ℕ) (eps ψ₀ : ℕ → ℝ) : Prop :=
  eps 0 = 0 ∧ (∀ j, j + 1 ≤ kmax → 0 ≤ eps j ∧ eps j ≤ 2.7e-4 * ψ₀ (j + 1) ^ 2) ∧
    (∑ j ∈ Finset.range kmax, eps j) / 1.84 ≤ 1e-8

namespace TowerData
variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
/-- The scheduled form of `Abs10UpTo`: each `epsJ j` is at most
`2.7e-4 (e^(-0.05) psi0Sched (j + 1))^2` and at most `1e-8 · 2^(-(j + 1))`. -/
@[expose] def Abs10Sched (Cε : ℝ → ℝ) (kmax : ℕ) : Prop :=
  (∀ j, j + 1 ≤ kmax → 0 ≤ T.epsJ Cε j ∧
    T.epsJ Cε j ≤ 2.7e-4 * (Real.exp (-0.05) * T.psi0Sched (j + 1)) ^ 2) ∧
  (∀ j, j + 1 ≤ kmax → T.epsJ Cε j ≤ 1e-8 * (2 : ℝ) ^ (-((j : ℝ) + 1)))
end TowerData

/-- The scheduled bounds `Abs10Sched` imply `Abs10UpTo` for the scaled scheduled tilts. -/
theorem abs10UpTo_of_sched {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (Cε : ℝ → ℝ) (kmax : ℕ)
    (h : T.Abs10Sched Cε kmax) :
    Abs10UpTo kmax (T.epsJ Cε) (fun j ↦ Real.exp (-0.05) * T.psi0Sched j) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp [TowerData.epsJ], fun j hj ↦ h1 j hj, ?_⟩
  have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (2 : ℝ) ^ (-((j : ℝ) + 1)) ≤ 1 := by
    intro n
    have hterm : ∀ j : ℕ, (2 : ℝ) ^ (-((j : ℝ) + 1)) = (1 / 2) * (1 / 2 : ℝ) ^ j := by
      intro j
      rw [Real.rpow_neg (by norm_num), show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast,
        pow_succ, mul_inv, one_div, inv_pow, mul_comm]
    simp_rw [hterm]
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) n]
    have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    have : (1 / 2 : ℝ) * (((1 / 2) ^ n - 1) / (1 / 2 - 1)) = 1 - (1 / 2) ^ n := by ring
    rw [this]; linarith
  have hsum : ∑ j ∈ Finset.range kmax, T.epsJ Cε j ≤ 1e-8 := by
    calc ∑ j ∈ Finset.range kmax, T.epsJ Cε j ≤ ∑ j ∈ Finset.range kmax,
          1e-8 * (2 : ℝ) ^ (-((j : ℝ) + 1)) :=
          Finset.sum_le_sum fun j hj ↦ h2 j (by have := Finset.mem_range.1 hj; omega)
      _ = 1e-8 * ∑ j ∈ Finset.range kmax, (2 : ℝ) ^ (-((j : ℝ) + 1)) := by rw [Finset.mul_sum]
      _ ≤ 1e-8 * 1 := mul_le_mul_of_nonneg_left (hgeom kmax) (by norm_num)
      _ = 1e-8 := mul_one _
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- The site jets of layer `i` at time `t`: at the origin its temperature gradient is
`Theta i · xi i` and its velocity gradient is the shear `Omega i ξ̂ ⊗ ξ̂^⊥`, each up to `eps i`
times its size, and the temperature, the velocity and the vorticity gradient vanish there. -/
structure SiteJetBounds {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (eps : ℕ → ℝ) (i' : ℕ)
    (t' : ℝ) : Prop where
  /-- The temperature of layer `i'` is differentiable at the origin. -/
  diffθ : DifferentiableAt ℝ (T.θL i' t') 0
  /-- The velocity of layer `i'` is differentiable at the origin. -/
  diffu : DifferentiableAt ℝ (T.uL i' t') 0
  /-- The temperature gradient at the origin is `Θ ξ` up to `eps Agrad`. -/
  theta : ‖((pd 0 (T.θL i' t') 0) • e 0 + (pd 1 (T.θL i' t') 0) • e 1) -
    T.Theta i' t' • T.xi i' t'‖ ≤
    eps i' * T.Agrad i' t'
  /-- The velocity gradient at the origin is the shear `Ω (ξ̂ · x) ξ̂^⊥` up to `eps σ`. -/
  vel : ‖fderiv ℝ (T.uL i' t') 0 -
      (T.Omega i' t') • ContinuousLinearMap.smulRight (innerSL ℝ (‖T.xi i' t'‖⁻¹ • T.xi i' t'))
        (perp (‖T.xi i' t'‖⁻¹ • T.xi i' t'))‖ ≤ eps i' * T.sigmaFlat i'
  /-- The temperature and velocity vanish at the origin, and so does the vorticity gradient. -/
  zeros : T.θL i' t' 0 = 0 ∧ T.uL i' t' 0 = 0 ∧ fderiv ℝ (T.omL i' t') 0 = 0

/-- The lever cross bound of layer `k`: the velocity gradient of the layer, sheared along its unit
wave vector and read against it, is at most `eps k sigmaFlat k N k^(-1/2)`. -/
@[expose]
def TowerData.LeverCross {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (eps : ℕ → ℝ) (k : ℕ)
    (t' : ℝ) : Prop :=
  |inner ℝ (‖T.xi k t'‖⁻¹ • T.xi k t')
      ((fderiv ℝ (T.uL k t') 0) (perp (‖T.xi k t'‖⁻¹ • T.xi k t')))| ≤
    eps k * T.sigmaFlat k * T.N k ^ (-(1 / 2 : ℝ))

/-- `T'` is a run of stage `k` of `T` up to the time `t₁`: the clauses of `IsStageRun` restricted to
`[t k, t₁]`. -/
@[expose] def IsPartialRun {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ) :
    Prop :=
  T.AgreesUpTo T' k ∧ (T'.P (k + 1)).β = βnext ∧
  (T'.P (k + 1)).steer = T.steerSched (k + 1) ∧ T.t k ≤ t₁ ∧ T.t k < T'.manStart (k + 1) ∧
  T'.childC k (T.t k) = -(TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) ∧
  (1 ≤ k → ∀ t' ∈ Icc (T.t k) t₁, t' < T'.manStart (k + 1) →
    T'.childC k t' < TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) ∧
  (T'.manStart (k + 1) ≤ t₁ → T'.childC k (T'.manStart (k + 1)) =
    TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) ∧
  (∀ t' ∈ Icc (T.t k) (min t₁ (T'.manStart (k + 1))),
    HasDerivWithinAt T'.ψ (-(T'.Strue k t')) (Icc (T.t k) (min t₁ (T'.manStart (k + 1)))) t') ∧
  ContDiffOn ℝ ∞ T'.ψ (Icc 0 t₁) ∧
  (DifferentiableAt ℝ T'.ψ (T.t k) ∧ DifferentiableAt ℝ T'.ψ t₁ ∧ deriv T'.ψ (T.t k) =
    -(T'.Strue k (T.t k))) ∧
  (∀ m, 1 ≤ m → m ≤ k + 1 →
    ContinuousOn (fun p : ℝ × ℝ ↦ T'.Phi m p.1 p.2) (Icc (T'.tIn m) t₁ ×ˢ Icc (T'.tIn m) t₁) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ T'.Rhat m p.1 p.2) (Icc (T'.tIn m) t₁ ×ˢ Icc (T'.tIn m) t₁) ∧
    (∀ s ∈ Icc (T'.tIn m) t₁, ∀ t' ∈ Icc (T'.tIn m) t₁,
      IsUnit (T'.Phi m s (T'.tIn m)) ∧
      T'.Phi m t' s = (T'.Phi m t' (T'.tIn m)).comp (Ring.inverse (T'.Phi m s (T'.tIn m))) ∧
      IsUnit (T'.Rhat m s (T'.tIn m)) ∧
      T'.Rhat m t' s = (T'.Rhat m t' (T'.tIn m)).comp (Ring.inverse (T'.Rhat m s (T'.tIn m))))) ∧
  (T'.manStart (k + 1) ≤ t₁ → (T'.P (k + 1)).aPrev = T'.frakAman k ∧
    ∃ ψref pe C : ℝ → ℝ, ∃ SD : ℝ, ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) t₁) t') ∧
      flatScheme.IsExcursion (T'.psi0 (k + 1)) c.D pe C SD ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁, C (T'.slow k t') = T'.childC k t' ∧
        T'.ψ t' = ψref t' + pe (T'.slow k t'))) ∧
  (∀ m, 1 ≤ m → m ≤ k + 1 → ∃ R : RecipeKin κ (T'.P m).M (T'.bg m t₁), T'.IsKinOn m t₁ R ∧
    ∀ t' ∈ Icc (T'.tIn m) t₁, ∀ x,
      T'.θL m t' x = Layer.thetaLayer Pr (T'.P m) R (T'.N (m - 1)) t' x ∧
      T'.omL m t' x = Layer.omegaLayer Pr (T'.P m) R (T'.N (m - 1)) t' x ∧
      T'.uL m t' x = Layer.uLayer Pr (T'.P m) R (T'.N (m - 1)) t' x)

namespace TowerData
variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)

/-- Stage `k - 1` of `T` is a landed run of itself that extends a little past `t k` with a smooth
stirrer following the window law. -/
@[expose] def SelfRun (k : ℕ) : Prop :=
  ∃ c : ControlMember flatScheme, T.IsStageRun flatScheme T (k - 1) c (T.P k).β ∧
    TowerData.landingFn flatScheme (k - 1) (fun _ ↦ T) c.D = 0 ∧
    ∃ ε > 0, IsPartialRun T T (k - 1) c (T.P k).β (T.t k + ε) ∧
      ContDiffOn ℝ ∞ T.ψ (Icc 0 (T.t k + ε)) ∧
      ∀ t' ∈ Icc (T.t k) (T.t k + ε),
        HasDerivWithinAt T.ψ (-(T.Strue k t')) (Icc (T.t k) (T.t k + ε)) t'
end TowerData

/-- The stage conditions of a run at time `s`: the windows of the landed layers, the layer bounds,
the abandoned tilts, the parent's vorticity above `-1e-6 sigmaFlat`, its gradient size in
`[e^(-1e-6), e^0.123] Aflat` and the bound on the stirrer angle. -/
@[expose] def StageCond {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ) (s : ℝ) : Prop :=
  (∀ m, m + 2 ≤ k → T'.WindowsB m (T'.tIn m) s) ∧
    (∀ m, m + 1 = k → T'.WindowsBcore m (T'.tIn m) s) ∧
  (∀ m, 1 ≤ m → m ≤ k → T'.IntervalL m (T'.tIn m) s ∧
    (m + 1 ≤ k → T'.Abandoned m (T.t (m + 1)) s)) ∧
  (∀ u ∈ Icc (T.t k) s, -(1e-6 * T.sigmaFlat k) ≤ T'.Omega k u) ∧
  (∀ u ∈ Icc (T.t k) s,
    Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad k u / T'.Aflat k ∧ T'.Agrad k u / T'.Aflat k ≤
      Real.exp 0.123) ∧
  (∀ u ∈ Icc (T.t k) s, |T'.ψ u| ≤ 1 / 4 + ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.psi0Sched j)

/-- The partial differential equation records at time `s`: every built layer has a matching recipe
satisfying the stage hypotheses of chapter 07, and its force is small (`ForceOKAt`). -/
@[expose]
def StagePDE {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ) (T' : TowerData κ Pr) (k : ℕ) (s : ℝ) : Prop :=
  ∀ m, 1 ≤ m → m ≤ k →
    (∃ R : RecipeKin κ (T'.P m).M (T'.bg m s), T'.IsKinOn m s R ∧ Layer.AmpBound (T'.P m) R ∧
      ∃ K : S4Const, S4Hyp R (T'.P m) K ∧
      GaugeHyp κ (T'.P m) (T'.bg m s) K (T'.N (m - 1)) (Cg (T'.P m).β) ∧
        Layer.S4GlobalHyp (T'.bg m s) (T'.P m) K) ∧
    T'.ForceOKAt m s

/-- The size records at time `s`: every built layer satisfies the stage output of chapter 07 for
every matching recipe. -/
@[expose]
def StageSizes {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ) (T' : TowerData κ Pr) (k : ℕ) (s : ℝ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ k → ∀ R : RecipeKin κ (T'.P i).M (T'.bg i s), T'.IsKinOn i s R →
    ∃ tv : ℝ, Layer.StageOutput Pr (T'.P i) (T'.bg i s) R (T'.N (i - 1)) tv (T'.t i)
      (CszOf Pr (T'.P i).β (Cg (T'.P i).β)) (CshOf Pr (T'.P i).β (Cg (T'.P i).β))

/-- The jet records at time `s`: every layer up to `k` has site jet bounds with error sizes `epsJ`.
-/
@[expose]
def StageJets {κ : ℝ} {Pr : Profiles} (Cε : ℝ → ℝ) (T' : TowerData κ Pr) (k : ℕ) (s : ℝ) : Prop :=
  ∀ i, i ≤ k → SiteJetBounds T' (T'.epsJ Cε) i s

/-- The drive records at time `s`: before the manoeuvre the time is within
`1.09 / sigmaFlat (k - 1)` of `t k`, the crossing comes by slow time `2.1` and is followed by
`C ≥ psi0 / tan psi0`, the child tilt `C` stays in `[-1, 7]` during the manoeuvre and below `3/5` up
to slow time `1`, the manoeuvre starts at least `0.7 / sigmaFlat (k - 1)` after `t k`, and the
stirrer turns at speed at most `1/2`. -/
@[expose] def StageDrive {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ) (s : ℝ) : Prop :=
  (1 ≤ k → s < T'.manStart (k + 1) → s ≤ T.t k + 1.09 / T.sigmaFlat (k - 1)) ∧
  (T'.manStart (k + 1) ≤ s →
    (∀ s' ∈ Icc 0 (T'.slow k s),
      overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) < 1) →
    T'.slow k s ≤ 2.1) ∧
  (T'.manStart (k + 1) ≤ s →
    (∃ s' ∈ Icc 0 (T'.slow k s),
      overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) = 1) →
    T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) ≤ T'.childC k s) ∧
  0 < inner ℝ (perp (T'.xiN (k + 1) s)) (T'.xiN k s) ∧
  (T'.manStart (k + 1) ≤ s → T'.childC k s ≤ 7) ∧
  (1 ≤ k → T'.manStart (k + 1) ≤ s → T.t k + 0.7 / T.sigmaFlat (k - 1) ≤ T'.manStart (k + 1)) ∧
  (∀ u ∈ Icc (T.t k) s, (u < T'.manStart (k + 1) →
    -(TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) ≤ T'.childC k u) ∧
    (T'.manStart (k + 1) ≤ u → -1 ≤ T'.childC k u)) ∧
  (∀ u ∈ Icc (T.t k) s, T'.manStart (k + 1) ≤ u → T'.slow k u ≤ 1 → T'.childC k u ≤ 3 / 5) ∧
  (∀ u ∈ Icc (T.t k) s, |deriv T'.ψ u| ≤ 1 / 2)

/-- The records of a run at time `s`, the conjunction of `StageCond`, `StageDrive`, `StagePDE`,
`StageSizes` and `StageJets`. -/
@[expose] def StageRecords {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ) (T T' : TowerData κ Pr) (k : ℕ)
    (s : ℝ) : Prop :=
  StageCond T T' k s ∧ StageDrive T T' k s ∧ StagePDE Cg T' k s ∧ StageSizes Cg T' k s ∧
    StageJets Cε T' k s

/-- Two towers agree up to time `τ` through layer `k + 1`: the same stirrer, layers, phases and
propagators, and the same start of the next manoeuvre once it has happened. -/
@[expose]
def RunsAgreeUpTo {κ : ℝ} {Pr : Profiles} (T₁ T₂ : TowerData κ Pr) (k : ℕ) (τ : ℝ) : Prop :=
  (∀ t' ≤ τ, T₁.ψ t' = T₂.ψ t') ∧
  (∀ m, m ≤ k → ∀ t' ∈ Icc (T₁.tIn m) τ, ∀ x,
    T₁.θL m t' x = T₂.θL m t' x ∧ T₁.omL m t' x = T₂.omL m t' x ∧ T₁.uL m t' x = T₂.uL m t' x) ∧
  (∀ m, 1 ≤ m → m ≤ k + 1 → ∀ t' ∈ Icc (T₁.tIn m) τ, (∀ x, T₁.X m t' x = T₂.X m t' x) ∧
    ∀ s ∈ Icc (T₁.tIn m) τ, T₁.Phi m t' s = T₂.Phi m t' s ∧ T₁.Rhat m t' s = T₂.Rhat m t' s) ∧
  (T₁.manStart (k + 1) ≤ τ ∨ T₂.manStart (k + 1) ≤ τ → T₁.manStart (k + 1) = T₂.manStart (k + 1))

/-- Agreement of two towers up to `τ` is symmetric when their insertion times agree. -/
theorem RunsAgreeUpTo.symm_of_tIn {κ : ℝ} {Pr : Profiles} {T₁ T₂ : TowerData κ Pr} {k : ℕ} {τ : ℝ}
    (htIn : ∀ m, m ≤ k + 1 → T₁.tIn m = T₂.tIn m) (hag : RunsAgreeUpTo T₂ T₁ k τ) :
      RunsAgreeUpTo T₁ T₂ k τ := by
  obtain ⟨hψ, hf, hX, hms⟩ := hag
  refine ⟨fun t' ht' ↦ (hψ t' ht').symm, fun m hm t' ht' x ↦ ?_, fun m hm1 hm2 t' ht' ↦
      ⟨fun x ↦ ?_, fun s hs ↦ ?_⟩,
    fun h ↦ (hms h.symm).symm⟩
  · rw [htIn m (by omega)] at ht'
    obtain ⟨a, b', c'⟩ := hf m hm t' ht' x
    exact ⟨a.symm, b'.symm, c'.symm⟩
  · rw [htIn m hm2] at ht'
    exact ((hX m hm1 hm2 t' ht').1 x).symm
  · rw [htIn m hm2] at ht' hs
    obtain ⟨a, b'⟩ := (hX m hm1 hm2 t' ht').2 s hs
    exact ⟨a.symm, b'.symm⟩

/-- A recipe matching layer `m` up to `τ` restricts to a recipe matching it up to any `t₁ ≤ τ`, with
the same phase and propagators. -/
theorem isKinOn_restrict {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (m : ℕ) (τ t₁ : ℝ)
    (ht₁ : t₁ ∈ Icc (T'.tIn m) τ) (R : RecipeKin κ (T'.P m).M (T'.bg m τ)) (hR : T'.IsKinOn m τ R) :
    ∃ R' : RecipeKin κ (T'.P m).M (T'.bg m t₁), T'.IsKinOn m t₁ R' ∧
      R'.Xt = R.Xt ∧ R'.Phi = R.Phi ∧ R'.Rhat = R.Rhat := by
  have hU : ∀ t ∈ Icc (T'.bg m τ).tIn (T'.bg m t₁).τ, (T'.bg m t₁).U t = (T'.bg m τ).U t := by
    intro t ht
    change T'.Ult m (min t t₁) = T'.Ult m (min t τ)
    have ht' : t ≤ t₁ := ht.2
    rw [min_eq_left ht', min_eq_left (ht'.trans ht₁.2)]
  have hTh : ∀ t ∈ Icc (T'.bg m τ).tIn (T'.bg m t₁).τ, (T'.bg m t₁).Th t = (T'.bg m τ).Th t := by
    intro t ht
    change T'.Thlt m (min t t₁) = T'.Thlt m (min t τ)
    have ht' : t ≤ t₁ := ht.2
    rw [min_eq_left ht', min_eq_left (ht'.trans ht₁.2)]
  obtain ⟨R', hXt, hPhi, hRhat⟩ :=
    recipeKin_restrict (T'.bg m τ) (T'.bg m t₁) rfl ht₁ rfl rfl hU hTh R
  refine ⟨R', ⟨?_, ?_, ?_⟩, hXt, hPhi, hRhat⟩
  · intro t' ht' x
    have hX : R'.X t' x = R.X t' x := by unfold RecipeKin.X; rw [hXt]
    rw [hX]
    exact hR.X_eq t' ⟨ht'.1, ht'.2.trans ht₁.2⟩ x
  · intro s hs t' ht'
    rw [hPhi]
    exact hR.Phi_eq s ⟨hs.1, hs.2.trans ht₁.2⟩ t' ⟨ht'.1, ht'.2.trans ht₁.2⟩
  · intro s hs t' ht'
    rw [hRhat]
    exact hR.Rhat_eq s ⟨hs.1, hs.2.trans ht₁.2⟩ t' ⟨ht'.1, ht'.2.trans ht₁.2⟩

/-- Sums of presentations with the same index sets and coefficients on `J` have the same index sets
and coefficients on `J`. -/
theorem layer_congr_of_isKinOn_auxC_add (J : Set ℝ) (P P' Q Q' : Analysis.Pres) (hL : P.L = P'.L)
    (hg : ∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) (hLQ : Q.L = Q'.L)
    (hgQ : ∀ t ∈ J, ∀ l s, Q.g l s t = Q'.g l s t) :
    (Analysis.Pres.add P Q).L = (Analysis.Pres.add P' Q').L ∧
      ∀ t ∈ J, ∀ l s, (Analysis.Pres.add P Q).g l s t = (Analysis.Pres.add P' Q').g l s t :=
  ⟨by simp [Analysis.Pres.add, hL, hLQ], fun t ht l s ↦ by
    funext x; simp [Analysis.Pres.add, Analysis.Pres.coef, hL, hLQ, hg t ht, hgQ t ht]⟩

/-- Negation of a presentation preserves agreement of index sets and coefficients on `J`. -/
theorem layer_congr_of_isKinOn_auxC_neg (J : Set ℝ) (P P' : Analysis.Pres) (hL : P.L = P'.L)
    (hg : ∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) :
    (Analysis.Pres.neg P).L = (Analysis.Pres.neg P').L ∧
      ∀ t ∈ J, ∀ l s, (Analysis.Pres.neg P).g l s t = (Analysis.Pres.neg P').g l s t :=
  ⟨by simp [Analysis.Pres.neg, hL], fun t ht l s ↦ by funext x; simp [Analysis.Pres.neg, hg t ht]⟩

/-- The positive frequency part of a presentation preserves agreement on `J`. -/
theorem layer_congr_of_isKinOn_auxC_Ppos (J : Set ℝ) (P P' : Analysis.Pres) (hL : P.L = P'.L)
    (hg : ∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) :
    (Analysis.Pres.Ppos P).L = (Analysis.Pres.Ppos P').L ∧
      ∀ t ∈ J, ∀ l s, (Analysis.Pres.Ppos P).g l s t = (Analysis.Pres.Ppos P').g l s t :=
  ⟨by simp [Analysis.Pres.Ppos, hL], fun t ht l s ↦ by funext x; simp [Analysis.Pres.Ppos, hg t ht]⟩

/-- Multiplication by functions that agree on `J` preserves agreement of presentations on `J`. -/
theorem layer_congr_of_isKinOn_auxC_smulFun (J : Set ℝ) (a a' : ℝ → R2 → ℝ)
    (ha : ∀ t ∈ J, a t = a' t) (P P' : Analysis.Pres)
    (hL : P.L = P'.L) (hg : ∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) :
    (Analysis.Pres.smulFun a P).L = (Analysis.Pres.smulFun a' P').L ∧
      ∀ t ∈ J, ∀ l s, (Analysis.Pres.smulFun a P).g l s t = (Analysis.Pres.smulFun a' P').g l s t :=
  ⟨by simp [Analysis.Pres.smulFun, hL], fun t ht l s ↦ by
    funext x; simp [Analysis.Pres.smulFun, hg t ht, ha t ht]⟩

/-- Products of presentations that agree on `J` agree on `J`. -/
theorem layer_congr_of_isKinOn_auxC_mul (J : Set ℝ) (P P' Q Q' : Analysis.Pres) (hL : P.L = P'.L)
    (hg : ∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) (hLQ : Q.L = Q'.L)
    (hgQ : ∀ t ∈ J, ∀ l s, Q.g l s t = Q'.g l s t) :
    (Analysis.Pres.mul P Q).L = (Analysis.Pres.mul P' Q').L ∧
      ∀ t ∈ J, ∀ l s, (Analysis.Pres.mul P Q).g l s t = (Analysis.Pres.mul P' Q').g l s t :=
  ⟨by simp [Analysis.Pres.mul, hL, hLQ], fun t ht l s ↦ by
    funext x; simp only [Analysis.Pres.mul, hL, hLQ, hg t ht, hgQ t ht]⟩

/-- Dot products of vector presentations that agree on `J` agree on `J`. -/
theorem layer_congr_of_isKinOn_auxC_dot (J : Set ℝ) (U U' V V' : Fin 2 → Analysis.Pres)
    (hL : ∀ m, (U m).L = (U' m).L)
    (hg : ∀ m, ∀ t ∈ J, ∀ l s, (U m).g l s t = (U' m).g l s t) (hLV : ∀ m, (V m).L = (V' m).L)
    (hgV : ∀ m, ∀ t ∈ J, ∀ l s, (V m).g l s t = (V' m).g l s t) :
    (Analysis.Pres.dot U V).L = (Analysis.Pres.dot U' V').L ∧
      ∀ t ∈ J, ∀ l s, (Analysis.Pres.dot U V).g l s t = (Analysis.Pres.dot U' V').g l s t := by
  unfold Analysis.Pres.dot
  have h0 := layer_congr_of_isKinOn_auxC_mul J _ _ _ _ (hL 0) (hg 0) (hLV 0) (hgV 0)
  have h1 := layer_congr_of_isKinOn_auxC_mul J _ _ _ _ (hL 1) (hg 1) (hLV 1) (hgV 1)
  exact layer_congr_of_isKinOn_auxC_add J _ _ _ _ h0.1 h0.2 h1.1 h1.2

/-- `omToTrig` preserves agreement of presentations on `J`. -/
theorem layer_congr_of_isKinOn_auxC_omToTrig (J : Set ℝ) (P P' : Analysis.Pres) (hL : P.L = P'.L)
    (hg : ∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) :
    (omToTrig P).L = (omToTrig P').L ∧ ∀ t ∈ J, ∀ l s, (omToTrig P).g l s t =
      (omToTrig P').g l s t :=
  ⟨by simp [omToTrig, hL], fun t ht l s ↦ by funext x; simp [omToTrig, hg t ht]⟩

/-- `trigToOm` preserves agreement of presentations on `J`. -/
theorem layer_congr_of_isKinOn_auxC_trigToOm (J : Set ℝ) (P P' : Analysis.Pres) (hL : P.L = P'.L)
    (hg : ∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) :
    (trigToOm P).L = (trigToOm P').L ∧ ∀ t ∈ J, ∀ l s, (trigToOm P).g l s t =
      (trigToOm P').g l s t :=
  ⟨by simp [trigToOm, hL], fun t ht l s ↦ by funext x; simp [trigToOm, hg t ht]⟩

/-- `presGradCoeff` preserves agreement of presentations on `J`. -/
theorem layer_congr_of_isKinOn_auxC_presGradCoeff (J : Set ℝ) (i : Fin 2) (P P' : Analysis.Pres)
    (hL : P.L = P'.L)
    (hg : ∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) :
    (presGradCoeff i P).L = (presGradCoeff i P').L ∧
      ∀ t ∈ J, ∀ l s, (presGradCoeff i P).g l s t = (presGradCoeff i P').g l s t :=
  ⟨by simp [presGradCoeff, hL], fun t ht l s ↦ by funext x; simp [presGradCoeff, hg t ht]⟩

end Tower
end BoussinesqBlowup
