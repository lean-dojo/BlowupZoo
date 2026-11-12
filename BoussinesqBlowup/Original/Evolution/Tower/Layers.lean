/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Layer.Regularity.KinematicsLip

public import BoussinesqBlowup.Original.Layer.Regularity.RecipeReg
import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegPieces
import BoussinesqBlowup.Original.Layer.Regularity.RawCongr
public import BoussinesqBlowup.Original.TowerData.Base
public import BoussinesqBlowup.Kit.Volterra
import BoussinesqBlowup.Original.TowerEstimates.Reduced
import PDE.FDeriv.PartialDeriv
import PDE.Analysis.Normed.PiLp.CompareExp
import PDE.FDeriv.PartialDeriv.Energy
import CAS.CEGA
import BoussinesqBlowup.Original.Lit.PotentialTheory
import Mathlib.Algebra.Order.Archimedean.Real.Hom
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
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The tower state and its layers

The tower of chapter 08. A `Frame` fixes what does not move during a stage, and the state `E F`
holds the stirrer angle, the base vorticity and, for every layer, its phase polynomial, its
transport Jacobian and its amplitude propagator. From a path of states, `fieldOf` rebuilds every
layer by the recipe on the background `bg0` of the layers below it, `Ufull` adds the stirrer, and
`G` is the right side of the tower equation, equations (8.4) and (8.5) of the book.
`tower_layers_reg` bounds the backgrounds, their jets and the site gradients along admissible paths
(`Region`, `FrameOK`, `HistOK`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution
namespace Tower

open Layer PDE

/-- What does not move during a stage: the index `k` of the parent, the layer parameters, the base
parameters, the entry times, the frame angles and a time horizon. -/
structure Frame where
  /-- The index of the parent. The frame carries layers `1` to `k + 1`. -/
  k : ℕ
  /-- The parameters of each layer. -/
  P : ℕ → LayerParams
  /-- The base parameters. -/
  base : Tower.BaseParams
  /-- The entry time of each layer. -/
  tIn : ℕ → ℝ
  /-- The frame angle of each layer's background. -/
  frame : ℕ → ℝ
  /-- The time horizon of the frame. -/
  horizon : ℝ

/-- The frequency of layer `m` in the frame, `N0` for the base. -/
@[expose] def Frame.Nof (F : Frame) (m : ℕ) : ℝ := if m = 0 then F.base.N0 else (F.P m).N

/-- The state of the tower: the stirrer angle, the base vorticity, and for each layer `1` to `k + 1`
its phase polynomial, transport Jacobian and amplitude propagator. -/
abbrev E (F : Frame) : Type :=
  ℝ × ℝ × ((i : Fin (F.k + 1)) → Analysis.Poly (F.P (i.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2))

variable (F : Frame) (κ : ℝ) (Pr : Profiles)

/-- The stirrer angle of a path of states. -/
@[expose] def ψOf (Z : ℝ → E F) (s : ℝ) : ℝ := (Z s).1
/-- The base vorticity of a path of states. -/
@[expose] def Om0Of (Z : ℝ → E F) (s : ℝ) : ℝ := (Z s).2.1
/-- The phase polynomial of layer `i + 1` along a path. -/
@[expose] def XtOf (Z : ℝ → E F) (i : Fin (F.k + 1)) (s : ℝ) : Analysis.Poly (F.P (i.val + 1)).M :=
  ((Z s).2.2 i).1
/-- The one-time transport Jacobian of layer `i + 1` along a path. -/
@[expose] def YOf (Z : ℝ → E F) (i : Fin (F.k + 1)) (s : ℝ) : R2 →L[ℝ] R2 := ((Z s).2.2 i).2.1
/-- The one-time amplitude propagator of layer `i + 1` along a path. -/
@[expose] def YROf (Z : ℝ → E F) (i : Fin (F.k + 1)) (s : ℝ) : R2 →L[ℝ] R2 := ((Z s).2.2 i).2.2

/-- The kinematic data of layer `i + 1` rebuilt from a path: its phase, and the two-time propagators
`Y (s) Y (t)⁻¹` and `Ŷ (t) Ŷ (s)⁻¹` (equation (8.1) of the book). -/
@[expose] def kinOf (Z : ℝ → E F) (i : Fin (F.k + 1)) : KinData (F.P (i.val + 1)).M :=
  ⟨XtOf F Z i, fun s t ↦ (YOf F Z i s).comp (Ring.inverse (YOf F Z i t)),
    fun t s ↦ (YROf F Z i t).comp (Ring.inverse (YROf F Z i s))⟩

/-- A layer as fields on the plane: temperature, vorticity and velocity. -/
structure LayerFields where
  /-- The temperature. -/
  th : ℝ → R2 → ℝ
  /-- The vorticity. -/
  om : ℝ → R2 → ℝ
  /-- The velocity. -/
  u : ℝ → R2 → R2

/-- The base layer computed from the stirrer angle and the base vorticity of a path: the cut off
plane wave of frequency `N0` turned by `ψ`, with its stream function scaled by `Om0` (equation
(8.2)). -/
@[expose] def baseLF (Z : ℝ → E F) : LayerFields :=
  let xi0 : ℝ → R2 := fun s ↦ F.base.N0 • frameE2 (ψOf F Z s)
  let bpsi : ℝ → R2 → ℝ := fun s x ↦
    -(Om0Of F Z s / F.base.N0 ^ 2) * Real.cos (inner ℝ (xi0 s) x) *
      Pr.χ0 (Tower.rot (-(ψOf F Z s)) x)
  ⟨fun s x ↦ F.base.Theta0 * Real.sin (inner ℝ (xi0 s) x) * Pr.χ0 (Tower.rot (-(ψOf F Z s)) x),
    fun s x ↦ curl2 (perpGrad (bpsi s)) x, fun s x ↦ perpGrad (bpsi s) x⟩

/-- The background of layer `n` made from the fields of layers `0` to `n - 1`, without the stirrer.
-/
@[expose] def bgFrom (n : ℕ) (fs : Fin n → LayerFields) : Background :=
  ⟨F.tIn n, F.horizon, fun _ ↦ 0, fun s x ↦ ∑ i, (fs i).u s x, fun s x ↦ ∑ i, (fs i).th s x,
    fun s x ↦ ∑ i, (fs i).om s x, F.frame n, Tower.TowerData.entryXOf n,
    by unfold Tower.TowerData.entryXOf; split <;> simp⟩

/-- Layer `n` computed from a path and the fields below it: the base for `n = 0`, and otherwise the
raw recipe layer of the block `n - 1` on the background `bgFrom`. -/
@[expose] def layerLF (Z : ℝ → E F) (n : ℕ) (fs : Fin n → LayerFields) : LayerFields :=
  if n = 0 then baseLF F Pr Z
  else if h : n - 1 < F.k + 1 then
    ⟨Raw.thetaLayer Pr (F.P ((⟨n - 1, h⟩ : Fin (F.k + 1)).val + 1)) (bgFrom F n fs) κ
        (kinOf F Z ⟨n - 1, h⟩) (F.Nof (n - 1)),
     Raw.omegaLayer Pr (F.P ((⟨n - 1, h⟩ : Fin (F.k + 1)).val + 1)) (bgFrom F n fs) κ
        (kinOf F Z ⟨n - 1, h⟩) (F.Nof (n - 1)),
     Raw.uLayer Pr (F.P ((⟨n - 1, h⟩ : Fin (F.k + 1)).val + 1)) (bgFrom F n fs) κ
        (kinOf F Z ⟨n - 1, h⟩) (F.Nof (n - 1))⟩
  else ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩

/-- The fields of layers `0` to `n - 1` computed recursively from a path. -/
@[expose] def fieldsUpTo (Z : ℝ → E F) : (n : ℕ) → (Fin n → LayerFields)
  | 0 => Fin.elim0
  | n + 1 =>
      fun i ↦ if h : i.val < n then
       fieldsUpTo Z n ⟨i.val, h⟩ else layerLF F κ Pr Z n (fieldsUpTo Z n)

/-- Layer `n` computed from a path. -/
@[expose]
def fieldOf (Z : ℝ → E F) (n : ℕ) : LayerFields := layerLF F κ Pr Z n (fieldsUpTo F κ Pr Z n)

/-- The background of layer `n` computed from a path, the sum of layers `0` to `n - 1` without the
stirrer. -/
@[expose] def bg0 (Z : ℝ → E F) (n : ℕ) : Background := bgFrom F n (fieldsUpTo F κ Pr Z n)

/-- The site gradients of a path at time `t`, the velocity gradients at the origin of layers `0` to
`k`. -/
@[expose] def siteGrads (Z : ℝ → E F) (t : ℝ) : Fin (F.k + 1) → (R2 →L[ℝ] R2) :=
  fun i ↦ fderiv ℝ ((fieldOf F κ Pr Z i.val).u t) 0

/-- A steering law, a stirring rate as a function of the time, the state and the site gradients. -/
abbrev SteeringLaw (F : Frame) : Type := ℝ → E F → (Fin (F.k + 1) → (R2 →L[ℝ] R2)) → ℝ

/-- The stirring rate that a law gives along a path. -/
@[expose] def Fψ (φ : SteeringLaw F) (Z : ℝ → E F) (t : ℝ) : ℝ := φ t (Z t) (siteGrads F κ Pr Z t)

/-- The velocity that transports layer `n`: the stirrer `ψ' ∇^⊥H` plus the background velocity
(equation (8.3) of the book). -/
@[expose] def Ufull (φ : SteeringLaw F) (Z : ℝ → E F) (n : ℕ) (s : ℝ) (x : R2) : R2 :=
  Fψ F κ Pr φ Z s • perpGrad Pr.H x + (bg0 F κ Pr Z n).U s x

/-- The right side of the tower equation: the steering rate, the torque `κ A0 sin ψ` on the base,
and for each layer truncated transport of its phase, the linear flow of its Jacobian and the
amplitude system of its propagator (equations (8.4) and (8.5)). -/
@[expose] def G (φ : SteeringLaw F) (t : ℝ) (Z : ℝ → E F) : E F :=
  (Fψ F κ Pr φ Z t, κ * F.base.A0 * Real.sin (ψOf F Z t),
    fun i ↦
      (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M (Ufull F κ Pr φ Z (i.val + 1))
      t (XtOf F Z i t),
      (fderiv ℝ (Ufull F κ Pr φ Z (i.val + 1) t) 0).comp (YOf F Z i t),
      ((bg0 F κ Pr Z (i.val + 1)).sigma κ •
          ampGen (aCoef (bg0 F κ Pr Z (i.val + 1)) (XtOf F Z i) t) (bCoef (XtOf F Z i) t)).comp
            (YROf F Z i t)))

/-- The recursive fields are the fields `fieldOf`. -/
theorem fieldsUpTo_apply (Z : ℝ → E F) (n : ℕ) (i : Fin n) :
    fieldsUpTo F κ Pr Z n i = fieldOf F κ Pr Z i.val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [fieldsUpTo]
    split_ifs with h
    · exact ih ⟨i.val, h⟩
    · have hi : i.val = n := by omega
      rw [hi]; rfl

/-- Layer `n + 1` is the raw recipe layer of its block on `bg0 (n + 1)`, and that background is the
sum of layers `0` to `n` in temperature, velocity and vorticity. -/
theorem fieldOf_succ (Z : ℝ → E F) (n : ℕ) (hn : n < F.k + 1) :
    fieldOf F κ Pr Z (n + 1) =
      ⟨Raw.thetaLayer Pr (F.P (n + 1)) (bg0 F κ Pr Z (n + 1)) κ (kinOf F Z ⟨n, hn⟩) (F.Nof n),
       Raw.omegaLayer Pr (F.P (n + 1)) (bg0 F κ Pr Z (n + 1)) κ (kinOf F Z ⟨n, hn⟩) (F.Nof n),
       Raw.uLayer Pr (F.P (n + 1)) (bg0 F κ Pr Z (n + 1)) κ (kinOf F Z ⟨n, hn⟩) (F.Nof n)⟩ ∧
    fieldOf F κ Pr Z 0 = baseLF F Pr Z ∧
    (∀ s x, (bg0 F κ Pr Z (n + 1)).Th s x = ∑ i ∈ Finset.range (n + 1),
      (fieldOf F κ Pr Z i).th s x) ∧
    (∀ s x, (bg0 F κ Pr Z (n + 1)).U s x = ∑ i ∈ Finset.range (n + 1), (fieldOf F κ Pr Z i).u s x) ∧
    (∀ s x, (bg0 F κ Pr Z (n + 1)).Om s x = ∑ i ∈ Finset.range (n + 1),
      (fieldOf F κ Pr Z i).om s x) := by
  have hlt : n + 1 - 1 < F.k + 1 := by omega
  refine ⟨?_, ?_, fun s x ↦ ?_, fun s x ↦ ?_, fun s x ↦ ?_⟩
  · change layerLF F κ Pr Z (n + 1) (fieldsUpTo F κ Pr Z (n + 1)) = _
    unfold layerLF
    rw [ite_eq_right (Nat.succ_ne_zero n), dite_eq_left hlt]
    rfl
  · change layerLF F κ Pr Z 0 (fieldsUpTo F κ Pr Z 0) = _
    unfold layerLF
    rw [ite_eq_left rfl]
  · change ∑ i : Fin (n + 1), (fieldsUpTo F κ Pr Z (n + 1) i).th s x = _
    simp only [fieldsUpTo_apply]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ (fieldOf F κ Pr Z i).th s x) (n + 1)
  · change ∑ i : Fin (n + 1), (fieldsUpTo F κ Pr Z (n + 1) i).u s x = _
    simp only [fieldsUpTo_apply]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ (fieldOf F κ Pr Z i).u s x) (n + 1)
  · change ∑ i : Fin (n + 1), (fieldsUpTo F κ Pr Z (n + 1) i).om s x = _
    simp only [fieldsUpTo_apply]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ (fieldOf F κ Pr Z i).om s x) (n + 1)

/-- On the disc of radius `2` the stirrer profile has `∇^⊥H (x) = x^⊥` and `ΔH = 2`, so its jets at
the origin are linear and constant. -/
theorem steeringProfile_core_jets :
    (∀ x ∈ ball (0 : R2) 2, perpGrad Pr.H x = perp x ∧ lap Pr.H x = 2) ∧
    (∀ v : R2, fderiv ℝ (perpGrad Pr.H) 0 v = perp v) ∧
    (∀ (i : Fin 2) (a b : ℕ), a + b ≠ 1 →
      Analysis.mixedPartial a b (fun x ↦ perpGrad Pr.H x i) 0 = 0) ∧
    (∀ (a b : ℕ), a + b ≠ 0 → Analysis.mixedPartial a b (fun x ↦ lap Pr.H x) 0 = 0) := by
  obtain ⟨-, -, hcore, hj⟩ := steering_invisible_aux_jets Pr
  have h0 : (0 : R2) ∈ ball (0 : R2) 2 := mem_ball_self (by norm_num)
  obtain ⟨Lp, hLp⟩ : ∃ Lp : R2 →L[ℝ] R2, Lp =
      -((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0)) +
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1) := ⟨_, rfl⟩
  have hLapply : ∀ x : R2, Lp x = perp x := fun x ↦ by
    rw [hLp]; simp [perp]
  have hL : (fun x : R2 ↦ perp x) = fun x ↦ Lp x := funext fun x ↦ (hLapply x).symm
  have hperp : HasFDerivAt (fun x : R2 ↦ perp x) Lp 0 := by rw [hL]; exact Lp.hasFDerivAt
  have hev : (fun x ↦ perpGrad Pr.H x) =ᶠ[𝓝 0] fun x ↦ perp x :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0) fun y hy ↦ (hcore y hy).1
  refine ⟨hcore, fun v ↦ ?_, hj⟩
  rw [show perpGrad Pr.H = fun x ↦ perpGrad Pr.H x from rfl, hev.fderiv_eq, hperp.fderiv]
  exact hLapply v

/-- The Jacobian bound `sqrt (r₀ / (2 ℓ))` that keeps the envelope disc of layer `i + 1` inside the
disc of radius `r₀ / 2`. -/
@[expose] def γL (r₀ : Fin (F.k + 1) → ℝ) (i : Fin (F.k + 1)) : ℝ :=
  Real.sqrt (r₀ i / (2 * (F.P (i.val + 1)).ell))

/-- The region of states on which the tower field is controlled: bounded stirrer angle, base
vorticity and phases, invertible Jacobians and propagators with bounded inverses, Jacobians below
`γL`, phase gradients of squared length at least `c` on discs of radius `r₀`, and wave vectors of
length at least `c`. -/
@[expose] def Region (R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ) : Set (E F) :=
  {z | |z.1| ≤ R ∧ |z.2.1| ≤ R ∧ ∀ i : Fin (F.k + 1),
    ‖(z.2.2 i).1‖ ≤ R ∧ IsUnit (z.2.2 i).2.1 ∧ ‖(z.2.2 i).2.1‖ ≤ γ ∧
    ‖Ring.inverse (z.2.2 i).2.1‖ ≤ γ ∧
    IsUnit (z.2.2 i).2.2 ∧ ‖(z.2.2 i).2.2‖ ≤ R ∧ ‖Ring.inverse (z.2.2 i).2.2‖ ≤ R ∧
    (i.val + 1 ≤ F.k → ∀ x ∈ ball (0 : R2) (r₀ i), c ≤ gradSq (Analysis.Poly.eval (z.2.2 i).1) x) ∧
    c ≤ ‖Analysis.Poly.linVec (z.2.2 i).1‖ ∧
    ‖(z.2.2 i).2.1‖ ≤ γL F r₀ i ∧ ‖Ring.inverse (z.2.2 i).2.1‖ ≤ γL F r₀ i}

/-- The regularity of a steering law on the region times a ball of site gradients: continuous,
bounded by `Mφ` and `Lφ`-Lipschitz. -/
structure LawReg (φ : SteeringLaw F) (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (RJ Lφ Mφ : ℝ) : Prop where
  /-- Continuity on the region. -/
  cont : ContinuousOn (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦ φ w.1 w.2.1 w.2.2)
    (Icc 0 T ×ˢ Region F R γ c r₀ ×ˢ closedBall 0 RJ)
  /-- The bound `Mφ`. -/
  bound : ∀ t ∈ Icc 0 T, ∀ z ∈ Region F R γ c r₀,
    ∀ J ∈ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ,
    |φ t z J| ≤ Mφ
  /-- The Lipschitz constant `Lφ`. -/
  lip : ∀ t ∈ Icc 0 T, ∀ z ∈ Region F R γ c r₀, ∀ z' ∈ Region F R γ c r₀,
    ∀ J ∈ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ,
        ∀ J' ∈ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ,
    |φ t z J - φ t z' J'| ≤ Lφ * (‖z - z'‖ + ‖J - J'‖)

/-- The checks on the constants of a frame: entry times in `[0, T]` and increasing, positive `κ`,
`c`, radii and base frequency, and `1 ≤ γL ≤ γ`. -/
structure FrameOK (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ) : Prop where
  /-- The entry times lie in `[0, T]`. -/
  tIn_mem : ∀ m, m ≤ F.k + 1 → F.tIn m ∈ Icc 0 T
  /-- The entry times are increasing. -/
  tIn_mono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n
  /-- The buoyancy constant is positive. -/
  κ_pos : 0 < κ
  /-- The bound `R` is nonnegative. -/
  R_nonneg : 0 ≤ R
  /-- The flow bound `γ` is at least `1`. -/
  γ_one : 1 ≤ γ
  /-- The nondegeneracy constant `c` is positive. -/
  c_pos : 0 < c
  /-- The ball radii are positive. -/
  radii : ∀ i : Fin (F.k + 1), 0 < r₀ i
  /-- Each Jacobian bound `γL` is at least `1`. -/
  γL_one : ∀ i : Fin (F.k + 1), 1 ≤ γL F r₀ i
  /-- Each Jacobian bound `γL` is at most `γ`. -/
  γL_le : ∀ i : Fin (F.k + 1), γL F r₀ i ≤ γ
  /-- The base frequency is positive. -/
  N0_pos : 0 < F.base.N0

/-- A history is admissible: every layer has entered by `t₀`, and every flat value lies in `[1, R]`.
-/
structure HistOK (h : ℝ → E F) (t₀ R : ℝ) : Prop where
  /-- Every layer has entered by `t₀`. -/
  tIn_le : ∀ n, n ≤ F.k + 1 → F.tIn n ≤ t₀
  /-- Every flat value lies in `[1, R]`. -/
  Aflat : ∀ n, 1 ≤ n → n ≤ F.k + 1 → 1 ≤ (bg0 F κ Pr h n).Aflat ∧ (bg0 F κ Pr h n).Aflat ≤ R

/-- The regularity data stay valid with a larger bound `R`. -/
theorem tower_layers_reg_aux_regMono {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M} {τ R R' γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (hR : R ≤ R') :
    RegData Pr p κ B D τ R' γ c r₀ where
  tIn_le := h.tIn_le
  κ_pos := h.κ_pos
  Aflat := h.Aflat
  R_nonneg := h.R_nonneg.trans hR
  γ_one := h.γ_one
  c_pos := h.c_pos
  radii := h.radii
  Xt_cont := h.Xt_cont
  Xt_bd := fun t ht ↦ (h.Xt_bd t ht).trans hR
  Phi_cont := h.Phi_cont
  Phi_bd := h.Phi_bd
  Phi_id := h.Phi_id
  Phi_cocycle := h.Phi_cocycle
  Rhat_cont := h.Rhat_cont
  Rhat_bd := fun s hs t ht ↦ (h.Rhat_bd s hs t ht).trans hR
  nondeg := h.nondeg
  xiN_bd := h.xiN_bd
  jTh_cont := h.jTh_cont
  jU_cont := h.jU_cont
  jOm_cont := h.jOm_cont
  jets_bd := fun t ht a b hab ↦
    ⟨(h.jets_bd t ht a b hab).1.trans hR, fun i ↦ ((h.jets_bd t ht a b hab).2.1 i).trans hR,
      (h.jets_bd t ht a b hab).2.2.trans hR⟩

/-- Two-time propagators rebuilt from a continuous invertible family are continuous, bounded by
`γ^2`, and satisfy the cocycle law. -/
theorem tower_layers_reg_aux_kin (Y : ℝ → (R2 →L[ℝ] R2)) (I : Set ℝ) (γ : ℝ) (hY : ContinuousOn Y I)
    (hU : ∀ t ∈ I, IsUnit (Y t)) (hb : ∀ t ∈ I, ‖Y t‖ ≤ γ)
    (hbi : ∀ t ∈ I, ‖Ring.inverse (Y t)‖ ≤ γ) :
    ContinuousOn (fun z : ℝ × ℝ ↦ (Y z.1).comp (Ring.inverse (Y z.2))) (I ×ˢ I) ∧
    (∀ s ∈ I, ∀ t ∈ I, ‖(Y s).comp (Ring.inverse (Y t))‖ ≤ γ * γ) ∧
    (∀ t ∈ I, (Y t).comp (Ring.inverse (Y t)) = ContinuousLinearMap.id ℝ R2) ∧
    (∀ s ∈ I, ∀ t ∈ I, ∀ u ∈ I,
      ((Y s).comp (Ring.inverse (Y t))).comp ((Y t).comp (Ring.inverse (Y u))) =
      (Y s).comp (Ring.inverse (Y u))) := by
  refine ⟨?_, fun s hs t ht ↦ ?_, fun t ht ↦ ?_, fun s _ t ht u _ ↦ ?_⟩
  · have h1 : ContinuousOn (fun z : ℝ × ℝ ↦ Y z.1) (I ×ˢ I) := hY.comp continuousOn_fst
        fun z hz ↦ hz.1
    have h2 : ContinuousOn (fun z : ℝ × ℝ ↦ Ring.inverse (Y z.2)) (I ×ˢ I) :=
      inverse_continuousOn.comp (hY.comp continuousOn_snd fun z hz ↦ hz.2) fun z hz ↦ hU z.2 hz.2
    exact h1.clm_comp h2
  · have hγ : 0 ≤ γ := (norm_nonneg _).trans (hb t ht)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hb s hs) (hbi t ht) (norm_nonneg _) hγ)
  · rw [← ContinuousLinearMap.mul_def, Ring.mul_inverse_cancel _ (hU t ht)]; rfl
  · rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def, mul_assoc, ← mul_assoc (Ring.inverse (Y t)),
        Ring.inverse_mul_cancel _ (hU t ht),
      one_mul]

/-- A coordinate of a finite sum of vectors. -/
theorem tower_layers_reg_aux_sumApply (s : Finset ℕ) (v : ℕ → R2) (q : Fin 2) :
    (∑ i ∈ s, v i) q = ∑ i ∈ s, v i q := by norm_num

/-- The jets at the origin of a finite sum of smooth families are continuous in time and bounded by
the number of terms times the bound. -/
private theorem tower_layers_reg_aux_jets {n Mx : ℕ} (I : Set ℝ) (f : ℕ → ℝ → R2 → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ i < n, SmoothFam I univ (f i))
    (hb : ∀ i < n, ∀ t ∈ I, Analysis.cnorm Mx (f i t) ≤ ENNReal.ofReal C)
    (a b : ℕ) (hab : a + b ≤ Mx) :
    ContinuousOn (fun t ↦ Analysis.mixedPartial a b (fun x ↦ ∑ i ∈ Finset.range n, f i t x) 0) I ∧
    ∀ t ∈ I, |Analysis.mixedPartial a b (fun x ↦ ∑ i ∈ Finset.range n, f i t x) 0| ≤ n * C := by
  have hS : SmoothFam I univ (fun t x ↦ ∑ i ∈ Finset.range n, f i t x) :=
    smoothFam_sum isOpen_univ _ (fun i ↦ f i) fun i hi ↦ hf i (Finset.mem_range.1 hi)
  refine ⟨hS.continuousOn_eval (List.replicate a 0 ++ List.replicate b 1)
      (mem_univ 0), fun t ht ↦ ?_⟩
  have hsum : Analysis.cnorm Mx (fun x ↦ ∑ i ∈ Finset.range n, f i t x) ≤
      ENNReal.ofReal (n * C) := by
    rw [← Analysis.cnormOn_univ]
    have := cnormOn_sum_le isOpen_univ (Finset.range n) (fun i ↦ f i t)
      (fun i hi ↦ (hf i (Finset.mem_range.1 hi)).smooth t ht) (fun _ ↦ C) (fun _ _ ↦ hC)
      (fun i hi ↦ by rw [Analysis.cnormOn_univ]; exact hb i (Finset.mem_range.1 hi) t ht)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
  exact Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) hsum _ (by simp; omega) 0

/-- `⟨N e₂'(a), x⟩` in coordinates. -/
theorem tower_layers_reg_aux_innerFrame (N a : ℝ) (x : R2) :
    inner ℝ (N • frameE2 a) x = N * (-Real.sin a * x 0 + Real.cos a * x 1) := by
  simp [frameE2, e, inner_smul_left, inner_add_left, EuclideanSpace.inner_single_left]
  ring

/-- The base profile is a smooth family in the angle and amplitude, vanishing outside the support of
the cutoff. -/
theorem tower_layers_reg_aux_baseFam (N : ℝ) (A : ℝ × ℝ → ℝ) (hA : Continuous A) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (ρ : ℝ) (hρ : tsupport Pr.χ0 ⊆ closedBall (0 : R2) ρ) :
    SmoothFam (univ : Set (ℝ × ℝ)) univ
      (fun p x ↦ A p * φ (inner ℝ (N • frameE2 p.1) x) * Pr.χ0 (Tower.rot (-p.1) x)) ∧
    ∀ (p : ℝ × ℝ) (x : R2), ρ < ‖x‖ →
    A p * φ (inner ℝ (N • frameE2 p.1) x) * Pr.χ0 (Tower.rot (-p.1) x) = 0 := by
  constructor
  · set u : Fin 2 → ℝ × ℝ → R2 → ℝ := ![fun p x ↦ Real.cos (-p.1) * x 0 - Real.sin (-p.1) * x 1,
      fun p x ↦ Real.sin (-p.1) * x 0 + Real.cos (-p.1) * x 1] with hu
    have hc : ∀ (g : ℝ → ℝ), Continuous g → SmoothFam (univ : Set (ℝ × ℝ))
        (univ : Set R2) (fun p _ ↦ g p.1) :=
      fun g hg ↦ smoothFam_const univ ((hg.comp continuous_fst).continuousOn)
    have hu0 : SmoothFam univ univ (u 0) := by
      simp only [hu, Matrix.cons_val_zero]
      exact smoothFam_sub isOpen_univ
        (smoothFam_mul isOpen_univ (hc _ (Real.continuous_cos.comp continuous_neg))
          (smoothFam_coord _ _ 0))
        (smoothFam_mul isOpen_univ (hc _ (Real.continuous_sin.comp continuous_neg))
          (smoothFam_coord _ _ 1))
    have hu1 : SmoothFam univ univ (u 1) := by
      simp only [hu, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact smoothFam_add isOpen_univ
        (smoothFam_mul isOpen_univ (hc _ (Real.continuous_sin.comp continuous_neg))
          (smoothFam_coord _ _ 0))
        (smoothFam_mul isOpen_univ (hc _ (Real.continuous_cos.comp continuous_neg))
          (smoothFam_coord _ _ 1))
    have hFχ : ContDiffOn ℝ ∞ (fun y : Fin 2 → ℝ ↦ Pr.χ0 (y 0 • e 0 + y 1 • e 1)) univ :=
      (Pr.hχ.smooth.comp (((contDiff_apply ℝ (fun _ ↦ ℝ) 0).smul contDiff_const).add
        ((contDiff_apply ℝ (fun _ ↦ ℝ) 1).smul contDiff_const))).contDiffOn
    have hχfam : SmoothFam (univ : Set (ℝ × ℝ)) univ (fun p x ↦ Pr.χ0 (Tower.rot (-p.1) x)) := by
      have key := smoothFam_localOp (fun y : Fin 2 → ℝ ↦ Pr.χ0 (y 0 • e 0 + y 1 • e 1))
          isOpen_univ hFχ
        isOpen_univ u (fun i ↦ by fin_cases i <;> assumption) (fun _ _ _ _ ↦ mem_univ _)
      refine (show (fun (p : ℝ × ℝ) (x : R2) ↦ Pr.χ0 (Tower.rot (-p.1) x)) =
        fun p x ↦ Pr.χ0 ((fun i ↦ u i p x) 0 • e 0 + (fun i ↦ u i p x) 1 • e 1) from ?_) ▸ key
      funext p x
      simp only [hu, Matrix.cons_val_zero, Matrix.cons_val_one]
      rfl
    have hinner : SmoothFam (univ : Set (ℝ × ℝ)) univ (fun p x ↦
        φ (inner ℝ (N • frameE2 p.1) x)) := by
      have h1 : SmoothFam (univ : Set (ℝ × ℝ)) univ (fun p x ↦
          N * (-Real.sin p.1 * x 0 + Real.cos p.1 * x 1)) :=
        smoothFam_mul isOpen_univ (smoothFam_const univ continuousOn_const)
          (smoothFam_add isOpen_univ
            (smoothFam_mul isOpen_univ (hc _ Real.continuous_sin.neg) (smoothFam_coord _ _ 0))
            (smoothFam_mul isOpen_univ (hc _ Real.continuous_cos) (smoothFam_coord _ _ 1)))
      have h2 := smoothFam_comp_smooth isOpen_univ h1 hφ
      refine (show (fun (p : ℝ × ℝ) (x : R2) ↦ φ (inner ℝ (N • frameE2 p.1) x)) =
        fun p x ↦ φ (N * (-Real.sin p.1 * x 0 + Real.cos p.1 * x 1)) from ?_) ▸ h2
      funext p x
      rw [tower_layers_reg_aux_innerFrame]
    exact smoothFam_mul isOpen_univ
      (smoothFam_mul isOpen_univ (smoothFam_const univ hA.continuousOn) hinner) hχfam
  · intro p x hx
    have hn : Tower.rot (-p.1) x ∉ tsupport Pr.χ0 := fun h ↦ by
      have := hρ h
      rw [mem_closedBall, dist_zero_right,
          TowerEstimates.TowerData.siteJets_base_aux_norm_rot] at this
      linarith
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]

/-- The base profile has bounded `C^m` norms for bounded angle and amplitude. -/
theorem tower_layers_reg_aux_baseBound (N : ℝ) (A : ℝ × ℝ → ℝ) (hA : Continuous A) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (R : ℝ) (m : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ p ∈ Icc (-R) R ×ˢ Icc (-R) R,
      Analysis.cnorm m (fun x ↦
        A p * φ (inner ℝ (N • frameE2 p.1) x) * Pr.χ0 (Tower.rot (-p.1) x)) ≤
        ENNReal.ofReal b := by
  obtain ⟨ρ, hρ⟩ := Pr.hχ.compact.isBounded.subset_closedBall (0 : R2)
  obtain ⟨hfam, hvan⟩ := tower_layers_reg_aux_baseFam Pr N A hA φ hφ ρ hρ
  have hcl : IsCompact (closure (ball (0 : R2) (ρ + 1))) :=
    (isCompact_closedBall 0 (ρ + 1)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  obtain ⟨b, hb0, hb⟩ :=
    (hfam.mono (subset_univ (Icc (-R) R ×ˢ Icc (-R) R)) subset_rfl).exists_cnormOn_le
    (isCompact_Icc.prod isCompact_Icc) hcl (subset_univ _) m
  refine ⟨b, hb0, fun p hp ↦ ?_⟩
  rw [cnorm_eq_cnormOn_ball_of_vanish (lt_add_one ρ) (hvan p) m]
  exact hb p hp

/-- The velocity gradient of a stream function at the origin is at most `4` times its `C^2` norm. -/
private theorem tower_layers_reg_aux_perpGrad_fderiv (ψ : R2 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (b : ℝ) (hb : 0 ≤ b)
    (h2 : Analysis.cnorm 2 ψ ≤ ENNReal.ofReal b) : ‖fderiv ℝ (perpGrad ψ) 0‖ ≤ 4 * b := by
  have hd : ∀ j : Fin 2, DifferentiableAt ℝ (∂[j] ψ) 0 := fun j ↦
    ((contDiff_top_iteratedPartialDeriv hψ [j]).differentiable (by simp)).differentiableAt
  have hder : HasFDerivAt (perpGrad ψ)
      ((-fderiv ℝ (∂[1] ψ) 0).smulRight (e 0) +
        (fderiv ℝ (∂[0] ψ) 0).smulRight (e 1)) 0 :=
    ((hd 1).hasFDerivAt.neg.smul_const (e 0)).add ((hd 0).hasFDerivAt.smul_const (e 1))
  have hij : ∀ i j : Fin 2, |fderiv ℝ (∂[j] ψ) 0 (e i)| ≤ b := fun i j ↦
    Analysis.abs_iterPartial_le_of_cnorm_le hb h2 [i, j] (by simp) 0
  have hD : ∀ j : Fin 2, ‖fderiv ℝ (∂[j] ψ) 0‖ ≤ b + b := fun j ↦
    (BoussinesqBlowup.norm_le_abs_apply_e_add _).trans (add_le_add (hij 0 j) (hij 1 j))
  have he : ∀ i : Fin 2, ‖e i‖ = 1 := fun i ↦ by simp [e]
  rw [hder.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply,
      ContinuousLinearMap.norm_smulRight_apply, norm_neg, he, he]
  linarith [hD 0, hD 1]

/-- Bounds on the base layer's fields and velocity gradient along paths with bounded stirrer angle
and base vorticity. -/
private theorem tower_layers_reg_aux_base (R : ℝ) (Mx : ℕ) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (T' : ℝ) (Z : ℝ → E F), ContinuousOn Z (Icc 0 T') →
      (∀ s ∈ Icc 0 T', |(Z s).1| ≤ R ∧ |(Z s).2.1| ≤ R) →
      SmoothFam (Icc 0 T') univ (baseLF F Pr Z).th ∧ SmoothFam (Icc 0 T') univ (baseLF F Pr Z).om ∧
      (∀ q : Fin 2, SmoothFam (Icc 0 T') univ (fun t x ↦ (baseLF F Pr Z).u t x q)) ∧
      ∀ t ∈ Icc 0 T', Analysis.cnorm Mx ((baseLF F Pr Z).th t) ≤ ENNReal.ofReal Cb ∧
        Analysis.cnorm Mx ((baseLF F Pr Z).om t) ≤ ENNReal.ofReal Cb ∧
        (∀ q : Fin 2, Analysis.cnorm Mx (fun x ↦ (baseLF F Pr Z).u t x q) ≤ ENNReal.ofReal Cb) ∧
        ‖fderiv ℝ ((baseLF F Pr Z).u t) 0‖ ≤ Cb := by
  obtain ⟨bθ, hbθ0, hbθ⟩ := tower_layers_reg_aux_baseBound Pr F.base.N0 (fun _ ↦ F.base.Theta0)
    continuous_const Real.sin Real.contDiff_sin R Mx
  obtain ⟨bψ, hbψ0, hbψ⟩ :=
    tower_layers_reg_aux_baseBound Pr F.base.N0 (fun p ↦ -(p.2 / F.base.N0 ^ 2))
    (by fun_prop) Real.cos Real.contDiff_cos R (Mx + 2)
  obtain ⟨ρ, hρ⟩ := Pr.hχ.compact.isBounded.subset_closedBall (0 : R2)
  have hfθ :=
    (tower_layers_reg_aux_baseFam Pr F.base.N0 (fun _ ↦ F.base.Theta0) continuous_const Real.sin
    Real.contDiff_sin ρ hρ).1
  have hfψ :=
    (tower_layers_reg_aux_baseFam Pr F.base.N0 (fun p ↦ -(p.2 / F.base.N0 ^ 2)) (by fun_prop)
    Real.cos Real.contDiff_cos ρ hρ).1
  have hpg0 : ∀ (g : R2 → ℝ) (x : R2), perpGrad g x 0 = (-1 : ℝ) * ∂[1] g x := fun g x ↦ by
    have : perpGrad g x 0 = -(pd 1 g x) := by simp [perpGrad, e]
    rw [this, neg_one_mul]; rfl
  have hpg1 : ∀ (g : R2 → ℝ) (x : R2), perpGrad g x 1 = ∂[0] g x := fun g x ↦ by
    have : perpGrad g x 1 = pd 0 g x := by simp [perpGrad, e]
    exact this
  have hcurl : ∀ (g : R2 → ℝ) (x : R2), curl2 (perpGrad g) x =
      ∂[0] (∂[0] g) x + ∂[1] (∂[1] g) x := by
    intro g x
    have h0 : (fun y ↦ perpGrad g y 0) = fun y ↦ -(∂[1] g y) := by grind
    have h1 : (fun y ↦ perpGrad g y 1) = ∂[0] g := by funext y; exact hpg1 g y
    change pd 0 (fun y ↦ perpGrad g y 1) x - pd 1 (fun y ↦ perpGrad g y 0) x = _
    rw [h0, h1]
    change ∂[0] (∂[0] g) x - fderiv ℝ (-(∂[1] g)) x (e 1) = _
    rw [fderiv_neg, neg_apply, sub_neg_eq_add]
    rfl
  refine ⟨max bθ (4 * bψ), le_max_of_le_left hbθ0, fun T' Z hZ hR ↦ ?_⟩
  have h4 : bψ ≤ max bθ (4 * bψ) := le_max_of_le_right (by linarith)
  set πZ : ℝ → ℝ × ℝ := fun s ↦ ((Z s).1, (Z s).2.1)
  have hπc : ContinuousOn πZ (Icc 0 T') :=
    (continuous_fst.comp_continuousOn hZ).prodMk
      (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hZ))
  have hπm : ∀ s ∈ Icc 0 T', πZ s ∈ Icc (-R) R ×ˢ Icc (-R) R := fun s hs ↦
    ⟨abs_le.1 (hR s hs).1, abs_le.1 (hR s hs).2⟩
  set ψf : ℝ → R2 → ℝ := fun s x ↦ -((Z s).2.1 / F.base.N0 ^ 2) *
    Real.cos (inner ℝ (F.base.N0 • frameE2 (Z s).1) x) * Pr.χ0 (Tower.rot (-(Z s).1) x)
  have hth : (baseLF F Pr Z).th = fun s x ↦
      F.base.Theta0 * Real.sin (inner ℝ (F.base.N0 • frameE2 (Z s).1) x) *
        Pr.χ0 (Tower.rot (-(Z s).1) x) := rfl
  have hu : (baseLF F Pr Z).u = fun s x ↦ perpGrad (ψf s) x := rfl
  have hom : (baseLF F Pr Z).om = fun s x ↦ curl2 (perpGrad (ψf s)) x := rfl
  have hthF : SmoothFam (Icc 0 T') univ (baseLF F Pr Z).th := by
    rw [hth]; exact hfθ.comp_param πZ hπc (mapsTo_univ _ _)
  have hψF : SmoothFam (Icc 0 T') univ ψf := hfψ.comp_param πZ hπc (mapsTo_univ _ _)
  have hu0 : (fun t x ↦ (baseLF F Pr Z).u t x 0) = fun t x ↦ (-1 : ℝ) * ∂[1] (ψf t) x := by grind
  have hu1 : (fun t x ↦ (baseLF F Pr Z).u t x 1) = fun t x ↦ ∂[0] (ψf t) x := by grind
  have hom' : (baseLF F Pr Z).om = fun t x ↦
      ∂[0] (∂[0] (ψf t)) x + ∂[1] (∂[1] (ψf t)) x := by grind
  refine ⟨hthF, ?_, ?_, fun t ht ↦ ?_⟩
  · rw [hom']
    exact smoothFam_add isOpen_univ
        (smoothFam_localOp_aux_pd isOpen_univ (smoothFam_localOp_aux_pd isOpen_univ hψF 0) 0)
      (smoothFam_localOp_aux_pd isOpen_univ (smoothFam_localOp_aux_pd isOpen_univ hψF 1) 1)
  · intro q
    fin_cases q
    · rw [show (fun t x ↦ (baseLF F Pr Z).u t x ((fun i ↦ i) ⟨0, by norm_num⟩)) = _ from hu0]
      exact smoothFam_mul isOpen_univ (smoothFam_const univ continuousOn_const)
        (smoothFam_localOp_aux_pd isOpen_univ hψF 1)
    · rw [show (fun t x ↦ (baseLF F Pr Z).u t x ((fun i ↦ i) ⟨1, by norm_num⟩)) = _ from hu1]
      exact smoothFam_localOp_aux_pd isOpen_univ hψF 0
  · have hψs : ContDiff ℝ ∞ (ψf t) := contDiffOn_univ.1 (hψF.smooth t ht)
    have hψb : Analysis.cnorm (Mx + 2) (ψf t) ≤ ENNReal.ofReal bψ := hbψ (πZ t) (hπm t ht)
    have hψb' : ∀ n, n ≤ Mx + 2 → Analysis.cnormOn univ n (ψf t) ≤ ENNReal.ofReal bψ :=
      fun n hn ↦ by
      rw [← Analysis.cnormOn_univ] at hψb; exact (cnormOn_mono_order hn _).trans hψb
    have hpd1 : ∀ j : Fin 2, Analysis.cnormOn univ Mx (∂[j] (ψf t)) ≤ ENNReal.ofReal bψ := fun j ↦
      (cnormOn_partialDeriv_le Mx _ j).trans (hψb' (Mx + 1) (by omega))
    have hpd2 : ∀ i j : Fin 2, Analysis.cnormOn univ Mx (∂[i] (∂[j] (ψf t))) ≤
        ENNReal.ofReal bψ := fun i j ↦
      (cnormOn_partialDeriv_le Mx _ i).trans
        ((cnormOn_partialDeriv_le (Mx + 1) _ j).trans (hψb' (Mx + 2) le_rfl))
    have hmax : ENNReal.ofReal bψ ≤ ENNReal.ofReal (max bθ (4 * bψ)) := ENNReal.ofReal_le_ofReal h4
    refine ⟨(hbθ (πZ t) (hπm t ht)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)), ?_, ?_, ?_⟩
    · rw [hom', ← Analysis.cnormOn_univ]
      refine (cnormOn_add_le isOpen_univ (contDiff_top_iteratedPartialDeriv hψs [0, 0]).contDiffOn
        (contDiff_top_iteratedPartialDeriv hψs [1, 1]).contDiffOn hbψ0 hbψ0 (hpd2 0 0)
          (hpd2 1 1)).trans
        (ENNReal.ofReal_le_ofReal (le_max_of_le_right (by linarith)))
    · intro q
      fin_cases q
      · have e0 : (fun x ↦ (baseLF F Pr Z).u t x ((fun i ↦ i) ⟨0, by norm_num⟩)) =
            fun x ↦ (-1 : ℝ) * ∂[1] (ψf t) x := by funext x; rw [hu]; exact hpg0 _ _
        rw [e0, ← Analysis.cnormOn_univ]
        refine (cnormOn_const_mul_le (-1 : ℝ) (hpd1 1)).trans ?_
        rw [abs_neg, abs_one, one_mul]; exact hmax
      · have e1 : (fun x ↦ (baseLF F Pr Z).u t x ((fun i ↦ i) ⟨1, by norm_num⟩)) =
            fun x ↦ ∂[0] (ψf t) x := by funext x; rw [hu]; exact hpg1 _ _
        rw [e1, ← Analysis.cnormOn_univ]; exact (hpd1 0).trans hmax
    · rw [hu]
      have h2 : Analysis.cnorm 2 (ψf t) ≤ ENNReal.ofReal bψ := by
        rw [← Analysis.cnormOn_univ]; exact hψb' 2 (by omega)
      exact (tower_layers_reg_aux_perpGrad_fderiv (ψf t) hψs bψ hbψ0 h2).trans (le_max_right _ _)

/-- The base layer at time `s` depends only on the state at `s`. -/
private theorem tower_layers_reg_aux_congr0 (h Z : ℝ → E F) (s : ℝ) (hs : Z s = h s) :
    (baseLF F Pr Z).th s = (baseLF F Pr h).th s ∧ (baseLF F Pr Z).om s = (baseLF F Pr h).om s ∧
      (baseLF F Pr Z).u s = (baseLF F Pr h).u s := by
  refine ⟨?_, ?_, ?_⟩
  · change (fun x ↦ F.base.Theta0 * Real.sin (inner ℝ (F.base.N0 • frameE2 (Z s).1) x) *
        Pr.χ0 (Tower.rot (-(Z s).1) x)) =
      fun x ↦ F.base.Theta0 * Real.sin (inner ℝ (F.base.N0 • frameE2 (h s).1) x) *
        Pr.χ0 (Tower.rot (-(h s).1) x)
    rw [hs]
  · change (fun x ↦ curl2 (perpGrad (fun y ↦ -((Z s).2.1 / F.base.N0 ^ 2) *
        Real.cos (inner ℝ (F.base.N0 • frameE2 (Z s).1) y) * Pr.χ0 (Tower.rot (-(Z s).1) y))) x) =
      fun x ↦ curl2 (perpGrad (fun y ↦ -((h s).2.1 / F.base.N0 ^ 2) *
        Real.cos (inner ℝ (F.base.N0 • frameE2 (h s).1) y) * Pr.χ0 (Tower.rot (-(h s).1) y))) x
    rw [hs]
  · change (fun x ↦ perpGrad (fun y ↦ -((Z s).2.1 / F.base.N0 ^ 2) *
        Real.cos (inner ℝ (F.base.N0 • frameE2 (Z s).1) y) * Pr.χ0 (Tower.rot (-(Z s).1) y)) x) =
      fun x ↦ perpGrad (fun y ↦ -((h s).2.1 / F.base.N0 ^ 2) *
        Real.cos (inner ℝ (F.base.N0 • frameE2 (h s).1) y) * Pr.χ0 (Tower.rot (-(h s).1) y)) x
    rw [hs]

/-- Every layer computed from a path that equals the history up to `t₀` is the history's layer up to
`t₀`. -/
theorem tower_layers_reg_aux_congr (t₀ : ℝ) (h Z : ℝ → E F) (hZh : ∀ s ∈ Icc 0 t₀, Z s = h s)
    (htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m) (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n)
    (hle : ∀ n, n ≤ F.k + 1 → F.tIn n ≤ t₀) :
    ∀ n, n ≤ F.k + 1 → ∀ s ∈ Icc (F.tIn n) t₀,
      (fieldOf F κ Pr Z n).th s = (fieldOf F κ Pr h n).th s ∧ (fieldOf F κ Pr Z n).om s =
        (fieldOf F κ Pr h n).om s ∧
      (fieldOf F κ Pr Z n).u s = (fieldOf F κ Pr h n).u s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn s hs
  rcases n with _ | n
  · have hs0 : s ∈ Icc 0 t₀ := ⟨(htIn0 0 (Nat.zero_le _)).trans hs.1, hs.2⟩
    rw [(fieldOf_succ F κ Pr Z 0 (Nat.succ_pos _)).2.1,
        (fieldOf_succ F κ Pr h 0 (Nat.succ_pos _)).2.1]
    exact tower_layers_reg_aux_congr0 F Pr h Z s (hZh s hs0)
  · have hn' : n < F.k + 1 := by omega
    obtain ⟨eZ, -, hThZ, hUZ, hOmZ⟩ := fieldOf_succ F κ Pr Z n hn'
    obtain ⟨eh, -, hThh, hUh, hOmh⟩ := fieldOf_succ F κ Pr h n hn'
    have hagree : ∀ s' ∈ Icc (F.tIn (n + 1)) t₀, ∀ i ∈ Finset.range (n + 1),
        (fieldOf F κ Pr Z i).th s' = (fieldOf F κ Pr h i).th s' ∧
        (fieldOf F κ Pr Z i).om s' = (fieldOf F κ Pr h i).om s' ∧
        (fieldOf F κ Pr Z i).u s' = (fieldOf F κ Pr h i).u s' := fun s' hs' i hi ↦ by
      have hi' := Finset.mem_range.1 hi
      exact ih i hi' (by omega) s' ⟨(hmono i (n + 1) hi'.le).trans hs'.1, hs'.2⟩
    have hB : BgAgree (bg0 F κ Pr Z (n + 1)) (bg0 F κ Pr h (n + 1)) t₀ := by
      refine ⟨show F.tIn (n + 1) = F.tIn (n + 1) from rfl, show F.frame (n + 1) =
          F.frame (n + 1) from rfl,
        show Tower.TowerData.entryXOf (n + 1) = Tower.TowerData.entryXOf (n + 1) from rfl,
        fun s' hs' ↦ ⟨funext fun x ↦ ?_, funext fun x ↦ ?_, funext fun x ↦ ?_⟩⟩
      · rw [hThZ, hThh]; exact Finset.sum_congr rfl fun i hi ↦ by rw [(hagree s' hs' i hi).1]
      · rw [hUZ, hUh]; exact Finset.sum_congr rfl fun i hi ↦ by rw [(hagree s' hs' i hi).2.2]
      · rw [hOmZ, hOmh]; exact Finset.sum_congr rfl fun i hi ↦ by rw [(hagree s' hs' i hi).2.1]
    have h0 : ∀ s' ∈ Icc (F.tIn (n + 1)) t₀, s' ∈ Icc 0 t₀ := fun s' hs' ↦
      ⟨(htIn0 (n + 1) hn).trans hs'.1, hs'.2⟩
    have hD : KinAgree (F.tIn (n + 1)) (kinOf F Z ⟨n, hn'⟩) (kinOf F h ⟨n, hn'⟩) t₀ := by
      refine ⟨fun s' hs' ↦ ?_, fun s' hs' s'' hs'' ↦ ⟨?_, ?_⟩⟩
      · change ((Z s').2.2 ⟨n, hn'⟩).1 = ((h s').2.2 ⟨n, hn'⟩).1
        rw [hZh s' (h0 s' hs')]
      · change (YOf F Z ⟨n, hn'⟩ s').comp (Ring.inverse (YOf F Z ⟨n, hn'⟩ s'')) =
          (YOf F h ⟨n, hn'⟩ s').comp (Ring.inverse (YOf F h ⟨n, hn'⟩ s''))
        simp only [YOf, hZh s' (h0 s' hs'), hZh s'' (h0 s'' hs'')]
      · change (YROf F Z ⟨n, hn'⟩ s').comp (Ring.inverse (YROf F Z ⟨n, hn'⟩ s'')) =
          (YROf F h ⟨n, hn'⟩ s').comp (Ring.inverse (YROf F h ⟨n, hn'⟩ s''))
        simp only [YROf, hZh s' (h0 s' hs'), hZh s'' (h0 s'' hs'')]
    have key := raw_fields_congr Pr (F.P (n + 1)) κ (F.Nof n) _ _ _ _ t₀ hB hD (hle (n + 1) hn) s hs
    rw [eZ, eh]
    exact ⟨key.1, key.2.2.2.1, key.2.2.2.2⟩

/-- The jets of a background at the origin are continuous and bounded by the number of layers times
the bound on each layer. -/
private theorem tower_layers_reg_aux_bgJets (Z : ℝ → E F) (T' C : ℝ) (hC : 0 ≤ C) (Mx n' : ℕ)
    (hn' : n' < F.k + 1)
    (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n) (hM : (F.P (n' + 1)).M ≤ Mx)
    (hf : ∀ i < n' + 1, SmoothFam (Icc (F.tIn i) T') univ (fieldOf F κ Pr Z i).th ∧
      SmoothFam (Icc (F.tIn i) T') univ (fieldOf F κ Pr Z i).om ∧
      (∀ q : Fin 2, SmoothFam (Icc (F.tIn i) T') univ (fun t x ↦ (fieldOf F κ Pr Z i).u t x q)) ∧
      ∀ t ∈ Icc (F.tIn i) T', Analysis.cnorm Mx ((fieldOf F κ Pr Z i).th t) ≤ ENNReal.ofReal C ∧
        Analysis.cnorm Mx ((fieldOf F κ Pr Z i).om t) ≤ ENNReal.ofReal C ∧
        ∀ q : Fin 2, Analysis.cnorm Mx (fun x ↦ (fieldOf F κ Pr Z i).u t x q) ≤ ENNReal.ofReal C) :
    ∀ a b : ℕ, a + b ≤ (F.P (n' + 1)).M →
      ContinuousOn (fun t ↦ (bg0 F κ Pr Z (n' + 1)).jTh a b t) (Icc (F.tIn (n' + 1)) T') ∧
      (∀ q : Fin 2, ContinuousOn (fun t ↦ (bg0 F κ Pr Z (n' + 1)).jU q a b t)
        (Icc (F.tIn (n' + 1)) T')) ∧
      ContinuousOn (fun t ↦ (bg0 F κ Pr Z (n' + 1)).jOm a b t) (Icc (F.tIn (n' + 1)) T') ∧
      ∀ t ∈ Icc (F.tIn (n' + 1)) T', |(bg0 F κ Pr Z (n' + 1)).jTh a b t| ≤ (n' + 1 : ℕ) * C ∧
        (∀ q : Fin 2, |(bg0 F κ Pr Z (n' + 1)).jU q a b t| ≤ (n' + 1 : ℕ) * C) ∧
        |(bg0 F κ Pr Z (n' + 1)).jOm a b t| ≤ (n' + 1 : ℕ) * C := by
  intro a b hab
  obtain ⟨-, -, hTh, hU, hOm⟩ := fieldOf_succ F κ Pr Z n' hn'
  have hI : ∀ i < n' + 1, Icc (F.tIn (n' + 1)) T' ⊆ Icc (F.tIn i) T' := fun i hi ↦
    Icc_subset_Icc_left (hmono i (n' + 1) hi.le)
  have hab' : a + b ≤ Mx := hab.trans hM
  have eTh : ∀ t, (bg0 F κ Pr Z (n' + 1)).jTh a b t =
      Analysis.mixedPartial a b (fun x ↦ ∑ i ∈ Finset.range (n' + 1),
        (fieldOf F κ Pr Z i).th t x) 0 :=
        fun t ↦ by
    unfold Layer.Background.jTh; congr 1; funext x; exact hTh t x
  have eOm : ∀ t, (bg0 F κ Pr Z (n' + 1)).jOm a b t =
      Analysis.mixedPartial a b (fun x ↦ ∑ i ∈ Finset.range (n' + 1),
        (fieldOf F κ Pr Z i).om t x) 0 :=
        fun t ↦ by
    unfold Layer.Background.jOm; congr 1; funext x; exact hOm t x
  have eU : ∀ (q : Fin 2) t, (bg0 F κ Pr Z (n' + 1)).jU q a b t =
      Analysis.mixedPartial a b (fun x ↦ ∑ i ∈ Finset.range (n' + 1),
        (fieldOf F κ Pr Z i).u t x q) 0 :=
        fun q t ↦ by
    unfold Layer.Background.jU; congr 1; funext x
    show (bg0 F κ Pr Z (n' + 1)).U t x q = _
    rw [hU t x]; exact tower_layers_reg_aux_sumApply _ _ q
  obtain ⟨cTh, bTh⟩ := tower_layers_reg_aux_jets (Icc (F.tIn (n' + 1)) T') (fun i ↦
      (fieldOf F κ Pr Z i).th) C hC
    (fun i hi ↦ (hf i hi).1.mono (hI i hi) subset_rfl) (fun i hi t ht ↦
      ((hf i hi).2.2.2 t (hI i hi ht)).1) a b hab'
  obtain ⟨cOm, bOm⟩ := tower_layers_reg_aux_jets (Icc (F.tIn (n' + 1)) T') (fun i ↦
      (fieldOf F κ Pr Z i).om) C hC
    (fun i hi ↦ (hf i hi).2.1.mono (hI i hi) subset_rfl) (fun i hi t ht ↦
      ((hf i hi).2.2.2 t (hI i hi ht)).2.1)
    a b hab'
  have hUq := fun q : Fin 2 ↦ tower_layers_reg_aux_jets (Icc (F.tIn (n' + 1)) T')
    (fun i t x ↦ (fieldOf F κ Pr Z i).u t x q) C hC (fun i hi ↦
      ((hf i hi).2.2.1 q).mono (hI i hi) subset_rfl)
    (fun i hi t ht ↦ ((hf i hi).2.2.2 t (hI i hi ht)).2.2 q) a b hab'
  refine ⟨cTh.congr fun t _ ↦ eTh t, fun q ↦ (hUq q).1.congr fun t _ ↦
      eU q t, cOm.congr fun t _ ↦ eOm t,
    fun t ht ↦ ⟨?_, fun q ↦ ?_, ?_⟩⟩
  · rw [eTh t]; exact bTh t ht
  · rw [eU q t]; exact (hUq q).2 t ht
  · rw [eOm t]; exact bOm t ht

/-- A background's flat value is read at its entry time, so it is the same for every path that
equals the history there. -/
theorem tower_layers_reg_aux_Aflat (t₀ : ℝ) (h Z : ℝ → E F) (hZh : ∀ s ∈ Icc 0 t₀, Z s = h s)
    (htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m) (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n)
    (hle : ∀ n, n ≤ F.k + 1 → F.tIn n ≤ t₀) (n' : ℕ) (hn1 : n' < F.k + 1) :
    (bg0 F κ Pr Z (n' + 1)).Aflat = (bg0 F κ Pr h (n' + 1)).Aflat := by
  have hcongr := tower_layers_reg_aux_congr F κ Pr t₀ h Z hZh htIn0 hmono hle
  obtain ⟨-, -, hThZ, -, -⟩ := fieldOf_succ F κ Pr Z n' hn1
  obtain ⟨-, -, hThh, -, -⟩ := fieldOf_succ F κ Pr h n' hn1
  have hTh0 : (bg0 F κ Pr Z (n' + 1)).Th (F.tIn (n' + 1)) =
      (bg0 F κ Pr h (n' + 1)).Th (F.tIn (n' + 1)) := by
    funext x
    rw [hThZ, hThh]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    rw [(hcongr i (by omega) _ ⟨hmono i (n' + 1) hi'.le, hle (n' + 1) (by omega)⟩).1]
  change ‖(bg0 F κ Pr Z (n' + 1)).G (F.tIn (n' + 1))‖ = ‖(bg0 F κ Pr h (n' + 1)).G (F.tIn (n' + 1))‖
  unfold Layer.Background.G
  rw [hTh0]

/-- The background velocity and vorticity are smooth in space at each time. -/
private theorem tower_layers_reg_aux_slices (Z : ℝ → E F) (T' : ℝ) (n' : ℕ) (hn' : n' < F.k + 1)
    (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n)
    (hf : ∀ i < n' + 1, SmoothFam (Icc (F.tIn i) T') univ (fieldOf F κ Pr Z i).th ∧
      SmoothFam (Icc (F.tIn i) T') univ (fieldOf F κ Pr Z i).om ∧
      (∀ q : Fin 2, SmoothFam (Icc (F.tIn i) T') univ (fun t x ↦ (fieldOf F κ Pr Z i).u t x q))) :
    ∀ t ∈ Icc (F.tIn (n' + 1)) T',
      ContDiff ℝ ∞ ((bg0 F κ Pr Z (n' + 1)).Th t) ∧
      (∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ (bg0 F κ Pr Z (n' + 1)).U t x q)) ∧
      ContDiff ℝ ∞ ((bg0 F κ Pr Z (n' + 1)).Om t) := by
  intro t ht
  obtain ⟨-, -, hTh, hU, hOm⟩ := fieldOf_succ F κ Pr Z n' hn'
  have hti : ∀ i ∈ Finset.range (n' + 1), t ∈ Icc (F.tIn i) T' := fun i hi ↦
    ⟨(hmono i (n' + 1) (Finset.mem_range.1 hi).le).trans ht.1, ht.2⟩
  have sm : ∀ i ∈ Finset.range (n' + 1), ∀ (g : ℝ → R2 → ℝ), SmoothFam (Icc (F.tIn i) T') univ g →
      ContDiff ℝ ∞ (g t) := fun i hi g hg ↦ contDiffOn_univ.1 (hg.smooth t (hti i hi))
  refine ⟨?_, fun q ↦ ?_, ?_⟩
  · rw [show (bg0 F κ Pr Z (n' + 1)).Th t = fun x ↦ ∑ i ∈ Finset.range (n' + 1),
        (fieldOf F κ Pr Z i).th t x
      from funext (hTh t)]
    exact ContDiff.sum fun i hi ↦ sm i hi _ (hf i (Finset.mem_range.1 hi)).1
  · have e1 : (fun x ↦ (bg0 F κ Pr Z (n' + 1)).U t x q) =
        fun x ↦ ∑ i ∈ Finset.range (n' + 1), (fieldOf F κ Pr Z i).u t x q := by cas
    rw [e1]
    exact ContDiff.sum fun i hi ↦
      sm i hi (fun t x ↦ (fieldOf F κ Pr Z i).u t x q) ((hf i (Finset.mem_range.1 hi)).2.2 q)
  · rw [show (bg0 F κ Pr Z (n' + 1)).Om t = fun x ↦ ∑ i ∈ Finset.range (n' + 1),
        (fieldOf F κ Pr Z i).om t x
      from funext (hOm t)]
    exact ContDiff.sum fun i hi ↦ sm i hi _ (hf i (Finset.mem_range.1 hi)).2.1

/-- The velocity gradient at the origin of a smooth family is continuous in time. -/
private theorem tower_layers_reg_aux_fderivCont {I : Set ℝ} (v : ℝ → R2 → R2)
    (hv : ∀ q : Fin 2, SmoothFam I univ (fun t x ↦ v t x q)) :
    ContinuousOn (fun t ↦ fderiv ℝ (v t) 0) I := by
  have hdiff : ∀ t ∈ I, DifferentiableAt ℝ (v t) 0 := fun t ht ↦
    ((contDiff_euclidean.2 fun q ↦
      contDiffOn_univ.1 ((hv q).smooth t ht)).differentiable (by simp)).differentiableAt
  have hentry : ∀ t ∈ I, ∀ j q : Fin 2, fderiv ℝ (v t) 0 (e j) q =
      iteratedPartialDeriv [j] (fun x ↦ v t x q) 0 := by
    intro t ht j q
    have hc :=
      ((EuclideanSpace.proj (𝕜 := ℝ) q).hasFDerivAt.comp (0 : R2) (hdiff t ht).hasFDerivAt).fderiv
    change _ = fderiv ℝ (fun x ↦ v t x q) 0 (e j)
    have e1 : (fun x ↦ v t x q) = (EuclideanSpace.proj q) ∘ v t := rfl
    rw [e1, hc]; rfl
  refine continuousOn_clm_apply.2 fun y ↦ ?_
  have hv2 : ∀ w : R2, w = (w 0) • e 0 + (w 1) • e 1 := fun w ↦ by ext i; fin_cases i <;> simp [e]
  have hexp : ∀ t ∈ I, fderiv ℝ (v t) 0 y =
      ∑ j : Fin 2, ∑ q : Fin 2, (y j * iteratedPartialDeriv [j] (fun x ↦ v t x q) 0) • e q := by
    intro t ht
    conv_lhs => rw [hv2 y]
    rw [map_add, map_smul, map_smul, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [hv2 (fderiv ℝ (v t) 0 (e 0)), hv2 (fderiv ℝ (v t) 0 (e 1))]
    simp only [hentry t ht, smul_add, smul_smul]
  refine ContinuousOn.congr ?_ hexp
  refine continuousOn_finsetSum _ fun j _ ↦ continuousOn_finsetSum _ fun q _ ↦ ?_
  exact (continuousOn_const.mul ((hv q).continuousOn_eval [j] (mem_univ 0))).smul continuousOn_const

/-- The regularity facts of a layer stay valid with a larger constant. -/
private theorem tower_layers_reg_aux_factsMono (Z : ℝ → E F) (T' C C' c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ) (Mx m : ℕ)
    (hCC' : C ≤ C')
    (h : (SmoothFam (Icc (F.tIn m) T') univ (fieldOf F κ Pr Z m).th ∧
        SmoothFam (Icc (F.tIn m) T') univ (fieldOf F κ Pr Z m).om ∧
        (∀ q : Fin 2, SmoothFam (Icc (F.tIn m) T') univ (fun t x ↦ (fieldOf F κ Pr Z m).u t x q)) ∧
        (∀ t ∈ Icc (F.tIn m) T', Analysis.cnorm Mx ((fieldOf F κ Pr Z m).th t) ≤ ENNReal.ofReal C ∧
          Analysis.cnorm Mx ((fieldOf F κ Pr Z m).om t) ≤ ENNReal.ofReal C ∧
          (∀ q : Fin 2, Analysis.cnorm Mx (fun x ↦
            (fieldOf F κ Pr Z m).u t x q) ≤ ENNReal.ofReal C) ∧
          ‖fderiv ℝ ((fieldOf F κ Pr Z m).u t) 0‖ ≤ C) ∧
        (∀ i : Fin (F.k + 1), i.val + 1 = m →
          RegData Pr (F.P (i.val + 1)) κ (bg0 F κ Pr Z (i.val + 1)) (kinOf F Z i) T' C
            (γL F r₀ i ^ 2) c (r₀ i)))) :
    (SmoothFam (Icc (F.tIn m) T') univ (fieldOf F κ Pr Z m).th ∧
        SmoothFam (Icc (F.tIn m) T') univ (fieldOf F κ Pr Z m).om ∧
        (∀ q : Fin 2, SmoothFam (Icc (F.tIn m) T') univ (fun t x ↦ (fieldOf F κ Pr Z m).u t x q)) ∧
        (∀ t ∈ Icc (F.tIn m) T', Analysis.cnorm Mx ((fieldOf F κ Pr Z m).th t) ≤ ENNReal.ofReal C' ∧
          Analysis.cnorm Mx ((fieldOf F κ Pr Z m).om t) ≤ ENNReal.ofReal C' ∧
          (∀ q : Fin 2, Analysis.cnorm Mx (fun x ↦
            (fieldOf F κ Pr Z m).u t x q) ≤ ENNReal.ofReal C') ∧
          ‖fderiv ℝ ((fieldOf F κ Pr Z m).u t) 0‖ ≤ C') ∧
        (∀ i : Fin (F.k + 1), i.val + 1 = m →
          RegData Pr (F.P (i.val + 1)) κ (bg0 F κ Pr Z (i.val + 1)) (kinOf F Z i) T' C'
            (γL F r₀ i ^ 2) c (r₀ i))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hE : ENNReal.ofReal C ≤ ENNReal.ofReal C' := ENNReal.ofReal_le_ofReal hCC'
  exact ⟨h1, h2, h3, fun t ht ↦
      ⟨(h4 t ht).1.trans hE, (h4 t ht).2.1.trans hE, fun q ↦ ((h4 t ht).2.2.1 q).trans hE,
    (h4 t ht).2.2.2.trans hCC'⟩, fun i hi ↦ tower_layers_reg_aux_regMono (h5 i hi) hCC'⟩

/-- The induction behind `tower_layers_reg`, for an order `Mx ≥ 1` above every layer order. -/
private theorem tower_layers_reg_aux_order (T R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κ T R γ c r₀) (Mx : ℕ) (hMx : ∀ m, m ≤ F.k + 1 → (F.P m).M ≤ Mx)
    (hMx1 : 1 ≤ Mx) :
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t₀ T' : ℝ) (h Z : ℝ → E F), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) → HistOK F κ Pr h t₀ R →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
      ∀ m, m < n → m ≤ F.k →
        (SmoothFam (Icc (F.tIn m) T') univ (fieldOf F κ Pr Z m).th ∧
        SmoothFam (Icc (F.tIn m) T') univ (fieldOf F κ Pr Z m).om ∧
        (∀ q : Fin 2, SmoothFam (Icc (F.tIn m) T') univ (fun t x ↦ (fieldOf F κ Pr Z m).u t x q)) ∧
        (∀ t ∈ Icc (F.tIn m) T', Analysis.cnorm Mx ((fieldOf F κ Pr Z m).th t) ≤ ENNReal.ofReal C ∧
          Analysis.cnorm Mx ((fieldOf F κ Pr Z m).om t) ≤ ENNReal.ofReal C ∧
          (∀ q : Fin 2, Analysis.cnorm Mx (fun x ↦
            (fieldOf F κ Pr Z m).u t x q) ≤ ENNReal.ofReal C) ∧
          ‖fderiv ℝ ((fieldOf F κ Pr Z m).u t) 0‖ ≤ C) ∧
        (∀ i : Fin (F.k + 1), i.val + 1 = m →
          RegData Pr (F.P (i.val + 1)) κ (bg0 F κ Pr Z (i.val + 1)) (kinOf F Z i) T' C
            (γL F r₀ i ^ 2) c (r₀ i))) := by
  have hP := Lit.potential_theory_R2
  intro n
  induction n with
  | zero => exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ m hm _ ↦ absurd hm (Nat.not_lt_zero m)⟩
  | succ n ih =>
    obtain ⟨Cn, hCn0, hCn⟩ := ih
    by_cases hnk : n ≤ F.k
    swap
    · exact ⟨Cn, hCn0, fun t₀ T' h Z h0 h1 h2 hh hhR hH hadm m hm hmk ↦
        hCn t₀ T' h Z h0 h1 h2 hh hhR hH hadm m (by omega) hmk⟩
    have hpath : ∀ (t₀ T' : ℝ) (h Z : ℝ → E F), 0 ≤ t₀ → t₀ ≤ T' →
        (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) →
        Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
        ∀ s ∈ Icc 0 T', |(Z s).1| ≤ R ∧ |(Z s).2.1| ≤ R ∧ ∀ i : Fin (F.k + 1),
        ‖((Z s).2.2 i).1‖ ≤ R ∧ IsUnit ((Z s).2.2 i).2.1 ∧ ‖((Z s).2.2 i).2.1‖ ≤ γ ∧
        ‖Ring.inverse ((Z s).2.2 i).2.1‖ ≤ γ ∧
        IsUnit ((Z s).2.2 i).2.2 ∧ ‖((Z s).2.2 i).2.2‖ ≤ R ∧ ‖Ring.inverse ((Z s).2.2 i).2.2‖ ≤ R ∧
        (i.val + 1 ≤ F.k → ∀ x ∈ ball (0 : R2) (r₀ i), c ≤
          gradSq (Analysis.Poly.eval ((Z s).2.2 i).1) x) ∧
        c ≤ ‖Analysis.Poly.linVec ((Z s).2.2 i).1‖ ∧
        ‖((Z s).2.2 i).2.1‖ ≤ γL F r₀ i ∧ ‖Ring.inverse ((Z s).2.2 i).2.1‖ ≤ γL F r₀ i := by
      intro t₀ T' h Z _ _ hhR hadm s hs
      by_cases hst : s ≤ t₀
      · rw [hadm.hist s ⟨hs.1, hst⟩]; exact hhR s ⟨hs.1, hst⟩
      · exact hadm.mem s ⟨le_of_not_ge hst, hs.2⟩
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · obtain ⟨Cb, _, hCb⟩ := tower_layers_reg_aux_base F Pr R Mx
      refine ⟨max Cn Cb, le_max_of_le_left hCn0, fun t₀ T' h Z h0 h1 _ _ hhR _ hadm m hm hmk ↦ ?_⟩
      obtain rfl : m = 0 := by omega
      have hreg := hpath t₀ T' h Z h0 h1 hhR hadm
      obtain ⟨s1, s2, s3, s4⟩ := hCb T' Z hadm.cont (fun s hs ↦ ⟨(hreg s hs).1, (hreg s hs).2.1⟩)
      have hsub : Icc (F.tIn 0) T' ⊆ Icc 0 T' :=
        Icc_subset_Icc_left (hF.tIn_mem 0 (Nat.zero_le _)).1
      have e0 : fieldOf F κ Pr Z 0 = baseLF F Pr Z := (fieldOf_succ F κ Pr Z 0 (Nat.succ_pos _)).2.1
      have hE : ENNReal.ofReal Cb ≤ ENNReal.ofReal (max Cn Cb) :=
        ENNReal.ofReal_le_ofReal (le_max_right _ _)
      rw [e0]
      exact ⟨s1.mono hsub subset_rfl, s2.mono hsub subset_rfl, fun q ↦ (s3 q).mono hsub subset_rfl,
        fun t ht ↦ ⟨(s4 t (hsub ht)).1.trans hE, (s4 t (hsub ht)).2.1.trans hE,
          fun q ↦ ((s4 t (hsub ht)).2.2.1 q).trans hE,
            (s4 t (hsub ht)).2.2.2.trans (le_max_right _ _)⟩,
        fun i hi ↦ absurd hi (Nat.succ_ne_zero _)⟩
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hn1 : n' < F.k + 1 := by omega
      set Rn : ℝ := max (max R (R ^ 2)) ((n' + 1 : ℕ) * Cn)
      have hRn0 : 0 ≤ Rn := le_max_of_le_left (le_max_of_le_left hF.R_nonneg)
      obtain ⟨Cθ, _, hCθ⟩ :=
        reg_thetaLayer_size Pr (F.P (n' + 1)) κ (F.Nof n') T Rn (γL F r₀ ⟨n', hn1⟩ ^ 2) c
          (r₀ ⟨n', hn1⟩) Mx
      obtain ⟨Cω, Lω, hCω0, -, hCω, -⟩ :=
        reg_omegaLayer Pr (F.P (n' + 1)) κ (F.Nof n') T Rn (γL F r₀ ⟨n', hn1⟩ ^ 2) c
          (r₀ ⟨n', hn1⟩) Mx
      obtain ⟨Cu, Lu, _, -, hCu, -⟩ :=
        reg_uLayer Pr (F.P (n' + 1)) κ (F.Nof n') T Rn (γL F r₀ ⟨n', hn1⟩ ^ 2) c
          (r₀ ⟨n', hn1⟩) Mx
      obtain ⟨ρχ, hρχ⟩ := Pr.hχc.compact.isBounded.subset_closedBall (0 : R2)
      set ρn : ℝ := max (max (γL F r₀ ⟨n', hn1⟩ ^ 2 * (F.P (n' + 1)).ell) ρχ) 0 + 1
      have hρn0 : 0 < ρn := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (le_max_right _ _))
      have hsubρ : closedBall (0 : R2) (γL F r₀ ⟨n', hn1⟩ ^ 2 * (F.P (n' + 1)).ell) ∪
          tsupport Pr.χc ⊆ ball (0 : R2) ρn :=
        union_subset
          (closedBall_subset_ball (lt_of_le_of_lt
            ((le_max_left _ _).trans (le_max_left _ _)) (lt_add_one _)))
          (hρχ.trans (closedBall_subset_ball
            (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (lt_add_one _))))
      obtain ⟨Cbs, hCbs⟩ := biotSavart_fderiv_bounded hP ρn hρn0
      set C' : ℝ := max (max Cn Rn) (max (max Cθ Cω) (max Cu (Cbs * Cω)))
      have hCnC' : Cn ≤ C' := (le_max_left _ _).trans (le_max_left _ _)
      have hRnC' : Rn ≤ C' := (le_max_right _ _).trans (le_max_left _ _)
      have hθC' : Cθ ≤ C' := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hωC' : Cω ≤ C' := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      have huC' : Cu ≤ C' := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hbC' : Cbs * Cω ≤ C' :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      refine ⟨C', hCn0.trans hCnC', fun t₀ T' h Z h0 h1 h2 hh hhR hH hadm m hm hmk ↦ ?_⟩
      have IH := hCn t₀ T' h Z h0 h1 h2 hh hhR hH hadm
      rcases (Nat.lt_succ_iff.1 hm).lt_or_eq with hlt | rfl
      · exact tower_layers_reg_aux_factsMono F κ Pr Z T' Cn C' c r₀ Mx m hCnC' (IH m hlt hmk)
      have hreg := hpath t₀ T' h Z h0 h1 hhR hadm
      have hZc : ContinuousOn Z (Icc 0 T') := hadm.cont
      have htIn0 : 0 ≤ F.tIn (n' + 1) := (hF.tIn_mem (n' + 1) (by omega)).1
      have htInt₀ : F.tIn (n' + 1) ≤ t₀ := hH.tIn_le (n' + 1) (by omega)
      have hI : Icc (F.tIn (n' + 1)) T' ⊆ Icc 0 T' := Icc_subset_Icc_left htIn0
      have hT : T' - (bg0 F κ Pr Z (n' + 1)).tIn ≤ T := by change T' - F.tIn (n' + 1) ≤ T; linarith
      obtain ⟨eZ, -, hThZ, -, -⟩ := fieldOf_succ F κ Pr Z n' hn1
      have hjets := tower_layers_reg_aux_bgJets F κ Pr Z T' Cn hCn0 Mx n' hn1 hF.tIn_mono
          (hMx (n' + 1) (by omega))
        (fun i hi ↦ ⟨(IH i hi (by omega)).1, (IH i hi (by omega)).2.1, (IH i hi (by omega)).2.2.1,
          fun t ht ↦ ⟨((IH i hi (by omega)).2.2.2.1 t ht).1,
            ((IH i hi (by omega)).2.2.2.1 t ht).2.1,
            ((IH i hi (by omega)).2.2.2.1 t ht).2.2.1⟩⟩)
      have hXc : Continuous (fun z : E F ↦ (z.2.2 ⟨n', hn1⟩).1) :=
        ((continuous_apply _).comp (continuous_snd.comp continuous_snd)).fst
      have hYc : Continuous (fun z : E F ↦ (z.2.2 ⟨n', hn1⟩).2.1) :=
        ((continuous_apply _).comp (continuous_snd.comp continuous_snd)).snd.fst
      have hYRc : Continuous (fun z : E F ↦ (z.2.2 ⟨n', hn1⟩).2.2) :=
        ((continuous_apply _).comp (continuous_snd.comp continuous_snd)).snd.snd
      have hRI : ∀ s ∈ Icc (F.tIn (n' + 1)) T', |(Z s).1| ≤ R ∧ |(Z s).2.1| ≤ R ∧
          ∀ i : Fin (F.k + 1),
        ‖((Z s).2.2 i).1‖ ≤ R ∧ IsUnit ((Z s).2.2 i).2.1 ∧ ‖((Z s).2.2 i).2.1‖ ≤ γ ∧
          ‖Ring.inverse ((Z s).2.2 i).2.1‖ ≤ γ ∧
        IsUnit ((Z s).2.2 i).2.2 ∧ ‖((Z s).2.2 i).2.2‖ ≤ R ∧ ‖Ring.inverse ((Z s).2.2 i).2.2‖ ≤ R ∧
        (i.val + 1 ≤ F.k → ∀ x ∈ ball (0 : R2) (r₀ i), c ≤
          gradSq (Analysis.Poly.eval ((Z s).2.2 i).1) x) ∧
        c ≤ ‖Analysis.Poly.linVec ((Z s).2.2 i).1‖ ∧
        ‖((Z s).2.2 i).2.1‖ ≤ γL F r₀ i ∧ ‖Ring.inverse ((Z s).2.2 i).2.1‖ ≤ γL F r₀ i :=
          fun s hs ↦ hreg s (hI hs)
      obtain ⟨Φc, Φb, Φid, Φco⟩ :=
        tower_layers_reg_aux_kin (YOf F Z ⟨n', hn1⟩) (Icc (F.tIn (n' + 1)) T') (γL F r₀ ⟨n', hn1⟩)
        (hYc.comp_continuousOn (hZc.mono hI)) (fun t ht ↦ ((hRI t ht).2.2 ⟨n', hn1⟩).2.1)
        (fun t ht ↦ ((hRI t ht).2.2 ⟨n', hn1⟩).2.2.2.2.2.2.2.2.2.1) (fun t ht ↦
          ((hRI t ht).2.2 ⟨n', hn1⟩).2.2.2.2.2.2.2.2.2.2)
      obtain ⟨Rc, Rb', -, -⟩ :=
        tower_layers_reg_aux_kin (YROf F Z ⟨n', hn1⟩) (Icc (F.tIn (n' + 1)) T') R
        (hYRc.comp_continuousOn (hZc.mono hI)) (fun t ht ↦ ((hRI t ht).2.2 ⟨n', hn1⟩).2.2.2.2.1)
        (fun t ht ↦ ((hRI t ht).2.2 ⟨n', hn1⟩).2.2.2.2.2.1) (fun t ht ↦
          ((hRI t ht).2.2 ⟨n', hn1⟩).2.2.2.2.2.2.1)
      have hcongr := tower_layers_reg_aux_congr F κ Pr t₀ h Z hadm.hist
          (fun m hm ↦ (hF.tIn_mem m hm).1)
        hF.tIn_mono hH.tIn_le
      have hAf : (bg0 F κ Pr Z (n' + 1)).Aflat = (bg0 F κ Pr h (n' + 1)).Aflat := by
        obtain ⟨-, -, hThh, -, -⟩ := fieldOf_succ F κ Pr h n' hn1
        have hTh0 : (bg0 F κ Pr Z (n' + 1)).Th (F.tIn (n' + 1)) =
            (bg0 F κ Pr h (n' + 1)).Th (F.tIn (n' + 1)) := by
          funext x
          rw [hThZ, hThh]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := Finset.mem_range.1 hi
          rw [(hcongr i (by omega) _ ⟨hF.tIn_mono i (n' + 1) hi'.le, htInt₀⟩).1]
        change ‖(bg0 F κ Pr Z (n' + 1)).G (F.tIn (n' + 1))‖ =
            ‖(bg0 F κ Pr h (n' + 1)).G (F.tIn (n' + 1))‖
        unfold Layer.Background.G
        rw [hTh0]
      have hReg : RegData Pr (F.P (n' + 1)) κ (bg0 F κ Pr Z (n' + 1)) (kinOf F Z ⟨n', hn1⟩) T' Rn
          (γL F r₀ ⟨n', hn1⟩ ^ 2) c
          (r₀ ⟨n', hn1⟩) :=
        { tIn_le := htInt₀.trans h1
          κ_pos := hF.κ_pos
          Aflat := by rw [hAf]; exact (hH.Aflat (n' + 1) (by omega) (by omega)).1
          R_nonneg := hRn0
          γ_one := by nlinarith [hF.γL_one ⟨n', hn1⟩]
          c_pos := hF.c_pos
          radii := by
            have hℓ : 0 < (F.P (n' + 1)).ell := by
              unfold LayerParams.ell LayerParams.N; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
            have hr := hF.radii ⟨n', hn1⟩
            change γL F r₀ ⟨n', hn1⟩ ^ 2 * (F.P (n' + 1)).ell < r₀ ⟨n', hn1⟩
            unfold γL
            rw [Real.sq_sqrt (by positivity)]
            have : r₀ ⟨n', hn1⟩ / (2 * (F.P (↑(⟨n', hn1⟩ : Fin (F.k + 1)) + 1)).ell) *
                (F.P (n' + 1)).ell =
                r₀ ⟨n', hn1⟩ / 2 := by cas
            rw [this]; linarith
          Xt_cont := hXc.comp_continuousOn (hZc.mono hI)
          Xt_bd := fun t ht ↦ (((hRI t ht).2.2 ⟨n', hn1⟩).1).trans
              ((le_max_left _ _).trans (le_max_left _ _))
          Phi_cont := Φc
          Phi_bd := fun s hs t ht ↦ by rw [sq]; exact Φb s hs t ht
          Phi_id := Φid
          Phi_cocycle := Φco
          Rhat_cont := Rc
          Rhat_bd := fun s hs t ht ↦ (Rb' s hs t ht).trans
            (by rw [← sq]; exact (le_max_right _ _).trans (le_max_left _ _))
          nondeg := fun t ht x hx ↦ ((hRI t ht).2.2 ⟨n', hn1⟩).2.2.2.2.2.2.2.1 hmk x hx
          xiN_bd := fun t ht ↦ ((hRI t ht).2.2 ⟨n', hn1⟩).2.2.2.2.2.2.2.2.1
          jTh_cont := fun a b hab ↦ (hjets a b hab).1
          jU_cont := fun q a b hab ↦ (hjets a b hab).2.1 q
          jOm_cont := fun a b hab ↦ (hjets a b hab).2.2.1
          jets_bd := fun t ht a b hab ↦ ⟨((hjets a b hab).2.2.2 t ht).1.trans (le_max_right _ _),
            fun q ↦ (((hjets a b hab).2.2.2 t ht).2.1 q).trans (le_max_right _ _),
            ((hjets a b hab).2.2.2 t ht).2.2.trans (le_max_right _ _)⟩ }
      obtain ⟨hθF, -⟩ := reg_thetaLayer_pkg hReg (F.Nof n')
      obtain ⟨hωF, hωr⟩ := hCω _ _ T' hT hReg
      have huF := hCu _ _ T' hT hReg
      have hE : ∀ {x : ℝ}, x ≤ C' → ENNReal.ofReal x ≤ ENNReal.ofReal C' :=
        fun hx ↦ ENNReal.ofReal_le_ofReal hx
      rw [eZ]
      refine ⟨hθF, hωF, fun q ↦ (huF q).1, fun t ht ↦ ⟨(hCθ _ _ T' hT hReg t ht).trans (hE hθC'),
        (hωr t ht).2.trans (hE hωC'), fun q ↦ ((huF q).2 t ht).trans (hE huC'), ?_⟩, fun i hi ↦ ?_⟩
      · change ‖fderiv ℝ (biotSavart (Raw.omegaLayer Pr (F.P (n' + 1)) (bg0 F κ Pr Z (n' + 1)) κ
          (kinOf F Z ⟨n', hn1⟩) (F.Nof n') t)) 0‖ ≤ C'
        have hsm :
            ContDiff ℝ ∞ (Raw.omegaLayer Pr (F.P (n' + 1)) (bg0 F κ Pr Z (n' + 1)) κ
              (kinOf F Z ⟨n', hn1⟩)
            (F.Nof n') t) := contDiffOn_univ.1 (hωF.smooth t ht)
        refine (hCbs _ hsm ((hωr t ht).1.trans hsubρ) Cω (fun y i ↦ ?_) 0).trans hbC'
        exact Analysis.abs_iterPartial_le_of_cnorm_le hCω0 (hωr t ht).2 [i] (by simpa using hMx1) y
      · have : i = ⟨n', hn1⟩ := Fin.ext (by simpa using hi)
        subst this
        exact tower_layers_reg_aux_regMono hReg hRnC'


/-- The induction behind `tower_layers_reg`: for every layer `n` a constant bounds its fields and
gives the regularity data of its block along admissible paths. The `C^Mx` bounds come from the
bounds at an order above `Mx`, `1` and every layer order, since the `C^j` norm grows with `j`. -/
theorem tower_layers_reg_aux_main (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κ T R γ c r₀) (Mx : ℕ) :
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t₀ T' : ℝ) (h Z : ℝ → E F), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) → HistOK F κ Pr h t₀ R →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
      ∀ m, m < n → m ≤ F.k →
        (SmoothFam (Icc (F.tIn m) T') univ (fieldOf F κ Pr Z m).th ∧
        SmoothFam (Icc (F.tIn m) T') univ (fieldOf F κ Pr Z m).om ∧
        (∀ q : Fin 2, SmoothFam (Icc (F.tIn m) T') univ (fun t x ↦ (fieldOf F κ Pr Z m).u t x q)) ∧
        (∀ t ∈ Icc (F.tIn m) T', Analysis.cnorm Mx ((fieldOf F κ Pr Z m).th t) ≤ ENNReal.ofReal C ∧
          Analysis.cnorm Mx ((fieldOf F κ Pr Z m).om t) ≤ ENNReal.ofReal C ∧
          (∀ q : Fin 2, Analysis.cnorm Mx (fun x ↦
            (fieldOf F κ Pr Z m).u t x q) ≤ ENNReal.ofReal C) ∧
          ‖fderiv ℝ ((fieldOf F κ Pr Z m).u t) 0‖ ≤ C) ∧
        (∀ i : Fin (F.k + 1), i.val + 1 = m →
          RegData Pr (F.P (i.val + 1)) κ (bg0 F κ Pr Z (i.val + 1)) (kinOf F Z i) T' C
            (γL F r₀ i ^ 2) c (r₀ i))) := by
  intro n
  have hMx' : ∀ m, m ≤ F.k + 1 →
      (F.P m).M ≤ Mx + (Finset.range (F.k + 2)).sup (fun m ↦ (F.P m).M) + 1 := fun m hm ↦
    ((Finset.le_sup (f := fun m ↦ (F.P m).M) (Finset.mem_range.2 (by omega))).trans
      (Nat.le_add_left _ _)).trans (Nat.le_succ _)
  have hmono : ∀ g, Analysis.cnorm Mx g ≤
      Analysis.cnorm (Mx + (Finset.range (F.k + 2)).sup (fun m ↦ (F.P m).M) + 1) g := fun g ↦ by
    unfold Analysis.cnorm
    exact iSup₂_le fun w hw ↦ le_iSup₂_of_le w (by omega) le_rfl
  obtain ⟨C, hC0, hC⟩ := tower_layers_reg_aux_order F κ Pr T R γ c r₀ hF _ hMx'
    (Nat.le_add_left 1 _) n
  refine ⟨C, hC0, fun t₀ T' h Z h0 h1 h2 hh hhR hH hadm m hm hmk ↦ ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hC t₀ T' h Z h0 h1 h2 hh hhR hH hadm m hm hmk
  exact ⟨a1, a2, a3, fun t ht ↦ ⟨(hmono _).trans (a4 t ht).1, (hmono _).trans (a4 t ht).2.1,
    fun q ↦ (hmono _).trans ((a4 t ht).2.2.1 q), (a4 t ht).2.2.2⟩, a5⟩

/-- Along admissible paths every background, its Taylor coefficients at the origin and the site
gradients are bounded by a constant of the frame, the flat values agree with the history's, and the
site gradients are continuous. -/
theorem tower_layers_reg (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κ T R γ c r₀) :
    ∃ Rb : ℝ, 0 ≤ Rb ∧ ∀ (t₀ T' : ℝ) (h Z : ℝ → E F), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) → HistOK F κ Pr h t₀ R →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
      (∀ i : Fin (F.k + 1), i.val + 1 ≤ F.k →
        RegData Pr (F.P (i.val + 1)) κ (bg0 F κ Pr Z (i.val + 1)) (kinOf F Z i) T' Rb
          (γL F r₀ i ^ 2) c (r₀ i)) ∧
      (∀ i : Fin (F.k + 1), ∀ a b : ℕ, a + b ≤ (F.P (i.val + 1)).M →
        ContinuousOn (fun t ↦ (bg0 F κ Pr Z (i.val + 1)).jTh a b t) (Icc (F.tIn (i.val + 1)) T') ∧
        (∀ q : Fin 2, ContinuousOn (fun t ↦ (bg0 F κ Pr Z (i.val + 1)).jU q a b t)
          (Icc (F.tIn (i.val + 1)) T')) ∧
        ContinuousOn (fun t ↦ (bg0 F κ Pr Z (i.val + 1)).jOm a b t) (Icc (F.tIn (i.val + 1)) T') ∧
        ∀ t ∈ Icc (F.tIn (i.val + 1)) T', |(bg0 F κ Pr Z (i.val + 1)).jTh a b t| ≤ Rb ∧
          (∀ q : Fin 2, |(bg0 F κ Pr Z (i.val + 1)).jU q a b t| ≤ Rb) ∧
          |(bg0 F κ Pr Z (i.val + 1)).jOm a b t| ≤ Rb) ∧
      (∀ i : Fin (F.k + 1), ∀ t ∈ Icc t₀ T', ‖siteGrads F κ Pr Z t i‖ ≤ Rb) ∧
      (∀ i : Fin (F.k + 1), ∀ t ∈ Icc (F.tIn (i.val + 1)) T',
        ContDiff ℝ ∞ ((bg0 F κ Pr Z (i.val + 1)).Th t) ∧
        (∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ (bg0 F κ Pr Z (i.val + 1)).U t x q)) ∧
        ContDiff ℝ ∞ ((bg0 F κ Pr Z (i.val + 1)).Om t)) ∧
      (∀ i : Fin (F.k + 1), (bg0 F κ Pr Z (i.val + 1)).Aflat = (bg0 F κ Pr h (i.val + 1)).Aflat) ∧
      (∀ i : Fin (F.k + 1), ContinuousOn (fun t ↦ siteGrads F κ Pr Z t i) (Icc t₀ T')) := by
  set Mx : ℕ := (Finset.range (F.k + 2)).sup (fun m ↦ (F.P m).M) + 1
  have hMx : ∀ m, m ≤ F.k + 1 → (F.P m).M ≤ Mx := fun m hm ↦
    (Finset.le_sup (f := fun m ↦ (F.P m).M) (Finset.mem_range.2 (by omega))).trans (Nat.le_succ _)
  obtain ⟨C, hC0, hC⟩ := tower_layers_reg_aux_main F κ Pr T R γ c r₀ hF Mx (F.k + 1)
  refine ⟨max C ((F.k + 1 : ℕ) * C), le_max_of_le_left hC0,
      fun t₀ T' h Z h0 h1 h2 hh hhR hH hadm ↦ ?_⟩
  have facts := hC t₀ T' h Z h0 h1 h2 hh hhR hH hadm
  refine ⟨fun i hi ↦ ?_, fun i a b hab ↦ ?_, fun i t ht ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact tower_layers_reg_aux_regMono ((facts (i.val + 1) (by omega) hi).2.2.2.2 i rfl)
        (le_max_left _ _)
  · have hj := tower_layers_reg_aux_bgJets F κ Pr Z T' C hC0 Mx i.val i.isLt hF.tIn_mono
        (hMx (i.val + 1) (by omega))
      (fun j hj ↦ ⟨(facts j (by omega) (by omega)).1, (facts j (by omega) (by omega)).2.1,
        (facts j (by omega) (by omega)).2.2.1,
        fun t ht ↦ ⟨((facts j (by omega) (by omega)).2.2.2.1 t ht).1,
          ((facts j (by omega) (by omega)).2.2.2.1 t ht).2.1,
            ((facts j (by omega) (by omega)).2.2.2.1 t ht).2.2.1⟩⟩)
      a b hab
    have hle : ((i.val + 1 : ℕ) : ℝ) * C ≤ max C ((F.k + 1 : ℕ) * C) :=
      le_max_of_le_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : i.val + 1 ≤ F.k + 1)) hC0)
    exact ⟨hj.1, hj.2.1, hj.2.2.1, fun t ht ↦
        ⟨(hj.2.2.2 t ht).1.trans hle, fun q ↦ ((hj.2.2.2 t ht).2.1 q).trans hle,
      (hj.2.2.2 t ht).2.2.trans hle⟩⟩
  · exact ((facts i.val i.isLt (by omega)).2.2.2.1 t
        ⟨(hH.tIn_le i.val (by omega)).trans ht.1, ht.2⟩).2.2.2.trans
      (le_max_left _ _)
  · exact tower_layers_reg_aux_slices F κ Pr Z T' i.val i.isLt hF.tIn_mono
      (fun j hj ↦ ⟨(facts j (by omega) (by omega)).1, (facts j (by omega) (by omega)).2.1,
        (facts j (by omega) (by omega)).2.2.1⟩)
  · exact tower_layers_reg_aux_Aflat F κ Pr t₀ h Z hadm.hist
        (fun m hm ↦ (hF.tIn_mem m hm).1) hF.tIn_mono
      hH.tIn_le i.val i.isLt
  · exact tower_layers_reg_aux_fderivCont (fun t ↦ (fieldOf F κ Pr Z i.val).u t)
      (fun q ↦ ((facts i.val i.isLt (by omega)).2.2.1 q).mono
        (Icc_subset_Icc_left (hH.tIn_le i.val (by omega))) subset_rfl)

/-- A matrix norm is at most the sum of its entries. -/
theorem tower_layers_lip_aux_opNorm2 (L : R2 →L[ℝ] R2) :
    ‖L‖ ≤ ∑ j : Fin 2, ∑ q : Fin 2, |L (e j) q| :=
  L.norm_le_sum_norm_apply_single.trans (Finset.sum_le_sum fun j _ ↦
    PiLp.norm_le_sum_norm (L (e j)))

/-- Close `C^1` norms give close velocity gradients at the origin. -/
theorem tower_layers_lip_aux_fderivDiff (v w : R2 → R2)
    (hv : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ v x q))
    (hw : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ w x q)) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ q : Fin 2, Analysis.cnorm 1 (fun x ↦ v x q - w x q) ≤ ENNReal.ofReal d) :
    ‖fderiv ℝ v 0 - fderiv ℝ w 0‖ ≤ 4 * d := by
  have hvd : Differentiable ℝ v := (contDiff_euclidean.2 hv).differentiable (by simp)
  have hwd : Differentiable ℝ w := (contDiff_euclidean.2 hw).differentiable (by simp)
  have hsub : fderiv ℝ v 0 - fderiv ℝ w 0 = fderiv ℝ (fun x ↦ v x - w x) 0 :=
    (fderiv_sub (hvd 0) (hwd 0)).symm
  have hent : ∀ j q : Fin 2, (fderiv ℝ (fun x ↦ v x - w x) 0) (e j) q =
      iteratedPartialDeriv [j] (fun x ↦ v x q - w x q) 0 := by
    intro j q
    have hd0 : DifferentiableAt ℝ (fun x ↦ v x - w x) 0 := (hvd 0).sub (hwd 0)
    have hc := ((EuclideanSpace.proj (𝕜 := ℝ) q).hasFDerivAt.comp (0 : R2) hd0.hasFDerivAt).fderiv
    change _ = fderiv ℝ (fun x ↦ v x q - w x q) 0 (e j)
    have e1 : (fun x ↦ v x q - w x q) = (EuclideanSpace.proj q) ∘ (fun x ↦ v x - w x) := by rfl
    rw [e1, hc]; rfl
  rw [hsub]
  refine (tower_layers_lip_aux_opNorm2 _).trans ?_
  have hb : ∀ j q : Fin 2, |(fderiv ℝ (fun x ↦ v x - w x) 0) (e j) q| ≤ d := fun j q ↦ by
    rw [hent]; exact Analysis.abs_iterPartial_le_of_cnorm_le hd (h q) [j] (by simp) 0
  calc ∑ j : Fin 2, ∑ q : Fin 2, |(fderiv ℝ (fun x ↦ v x - w x) 0) (e j) q|
      ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, d := Finset.sum_le_sum fun j _ ↦
        Finset.sum_le_sum fun q _ ↦ hb j q
    _ = 4 * d := by simp; ring

/-- Two-time propagators rebuilt from close invertible families are close, up to `γ^3 + γ`. -/
theorem tower_layers_lip_aux_kinLip (Y₁ Y₂ : ℝ → (R2 →L[ℝ] R2)) (I : Set ℝ) (γ C : ℝ)
    (hU₁ : ∀ t ∈ I, IsUnit (Y₁ t)) (hU₂ : ∀ t ∈ I, IsUnit (Y₂ t))
    (hb₁ : ∀ t ∈ I, ‖Y₁ t‖ ≤ γ) (hbi₁ : ∀ t ∈ I, ‖Ring.inverse (Y₁ t)‖ ≤ γ)
    (hbi₂ : ∀ t ∈ I, ‖Ring.inverse (Y₂ t)‖ ≤ γ) (hC : ∀ t ∈ I, ‖Y₁ t - Y₂ t‖ ≤ C) :
    ∀ s ∈ I, ∀ t ∈ I, ‖(Y₁ s).comp (Ring.inverse (Y₁ t)) - (Y₂ s).comp (Ring.inverse (Y₂ t))‖ ≤
      (γ ^ 3 + γ) * C := by
  intro s hs t ht
  have hγ : 0 ≤ γ := (norm_nonneg _).trans (hb₁ s hs)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC s hs)
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
  refine (comp_sub_comp_le _ _ _ _).trans ?_
  have h1 : ‖Ring.inverse (Y₁ t) - Ring.inverse (Y₂ t)‖ ≤ γ ^ 2 * C :=
    (inverse_sub_le _ _ γ (hU₁ t ht) (hU₂ t ht) (hbi₁ t ht) (hbi₂ t ht)).trans
      (mul_le_mul_of_nonneg_left (hC t ht) (sq_nonneg _))
  calc ‖Y₁ s‖ * ‖Ring.inverse (Y₁ t) - Ring.inverse (Y₂ t)‖ + ‖Y₁ s - Y₂ s‖ * ‖Ring.inverse (Y₂ t)‖
      ≤ γ * (γ ^ 2 * C) + C * γ := by
        gcongr
        · exact hb₁ s hs
        · exact hC s hs
        · exact hbi₂ t ht
    _ = (γ ^ 3 + γ) * C := by ring

/-- Each component of a state difference is at most its norm. -/
theorem tower_layers_lip_aux_comp (z z' : E F) (i : Fin (F.k + 1)) :
    |z.1 - z'.1| ≤ ‖z - z'‖ ∧ |z.2.1 - z'.2.1| ≤ ‖z - z'‖ ∧
        ‖(z.2.2 i).1 - (z'.2.2 i).1‖ ≤ ‖z - z'‖ ∧
    ‖(z.2.2 i).2.1 - (z'.2.2 i).2.1‖ ≤ ‖z - z'‖ ∧ ‖(z.2.2 i).2.2 - (z'.2.2 i).2.2‖ ≤ ‖z - z'‖ := by
  have h1 : |z.1 - z'.1| ≤ ‖z - z'‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le (z - z')
  have h2 : ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := norm_snd_le (z - z')
  have h21 : |z.2.1 - z'.2.1| ≤ ‖z - z'‖ := by
    rw [← Real.norm_eq_abs]; exact (norm_fst_le (z.2 - z'.2)).trans h2
  have h22 : ‖z.2.2 - z'.2.2‖ ≤ ‖z - z'‖ := (norm_snd_le (z.2 - z'.2)).trans h2
  have h22i : ‖z.2.2 i - z'.2.2 i‖ ≤ ‖z - z'‖ := (norm_le_pi_norm (z.2.2 - z'.2.2) i).trans h22
  exact ⟨h1, h21, (norm_fst_le (z.2.2 i - z'.2.2 i)).trans h22i,
    ((norm_fst_le _).trans (norm_snd_le (z.2.2 i - z'.2.2 i))).trans h22i,
    ((norm_snd_le _).trans (norm_snd_le (z.2.2 i - z'.2.2 i))).trans h22i⟩

/-- The first coordinate of `∇^⊥g`. -/
theorem tower_layers_lip_aux_perp0 (g : R2 → ℝ) (x : R2) :
    perpGrad g x 0 = (-1 : ℝ) * ∂[1] g x := by
  have : perpGrad g x 0 = -(pd 1 g x) := by simp [perpGrad, e]
  rw [this, neg_one_mul]; rfl

/-- The second coordinate of `∇^⊥g`. -/
theorem tower_layers_lip_aux_perp1 (g : R2 → ℝ) (x : R2) : perpGrad g x 1 = ∂[0] g x := by
  have : perpGrad g x 1 = pd 0 g x := by simp [perpGrad, e]
  exact this

/-- `curl ∇^⊥g = Δg`. -/
theorem tower_layers_lip_aux_curl (g : R2 → ℝ) (x : R2) : curl2 (perpGrad g) x =
    ∂[0] (∂[0] g) x + ∂[1] (∂[1] g) x := by
  have h0 : (fun y ↦ perpGrad g y 0) = fun y ↦ -(∂[1] g y) := by
    funext y; rw [tower_layers_lip_aux_perp0]; ring
  have h1 : (fun y ↦ perpGrad g y 1) = ∂[0] g := by funext y; exact tower_layers_lip_aux_perp1 g y
  change pd 0 (fun y ↦ perpGrad g y 1) x - pd 1 (fun y ↦ perpGrad g y 0) x = _
  rw [h0, h1]
  change ∂[0] (∂[0] g) x - fderiv ℝ (-(∂[1] g)) x (e 1) = _
  rw [fderiv_neg, neg_apply, sub_neg_eq_add]
  rfl

/-- The base profile is Lipschitz in the angle and amplitude in every `C^m` norm. -/
theorem tower_layers_lip_aux_baseLip (N : ℝ) (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (R : ℝ) (m : ℕ) :
    ∃ Lb : ℝ, 0 ≤ Lb ∧ ∀ p ∈ Icc (-R) R ×ˢ Icc (-R) R, ∀ p' ∈ Icc (-R) R ×ˢ Icc (-R) R,
      Analysis.cnorm m (fun x ↦
        A p.2 * φ (inner ℝ (N • frameE2 p.1) x) * Pr.χ0 (Tower.rot (-p.1) x) -
        A p'.2 * φ (inner ℝ (N • frameE2 p'.1) x) * Pr.χ0 (Tower.rot (-p'.1) x)) ≤
        ENNReal.ofReal (Lb * ‖p - p'‖) := by
  obtain ⟨ρ, hρ⟩ := Pr.hχ.compact.isBounded.subset_closedBall (0 : R2)
  have hvan :=
    (tower_layers_reg_aux_baseFam Pr N (fun p : ℝ × ℝ ↦ A p.2) (hA.continuous.comp continuous_snd)
    φ hφ ρ hρ).2
  set F5 : (Fin 5 → ℝ) → ℝ := fun y ↦ A (y 4) * φ (N * (-y 2 * y 0 + y 3 * y 1)) *
    Pr.χ0 ((y 3 * y 0 + y 2 * y 1) • e 0 + (-y 2 * y 0 + y 3 * y 1) • e 1) with hF5
  have hχs := Pr.hχ.smooth
  have hF5s : ContDiff ℝ ∞ F5 := by fun_prop
  set Rk : ℝ := max (ρ + 1) (max R 1)
  set K : Set (Fin 5 → ℝ) := Set.pi univ (fun _ ↦ Icc (-Rk) Rk) with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKx : Convex ℝ K := convex_pi fun _ _ ↦ convex_Icc _ _
  have hcl : IsCompact (closure (ball (0 : R2) (ρ + 1))) :=
    (isCompact_closedBall 0 (ρ + 1)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  obtain ⟨b0, _, hb0⟩ := (smoothFam_coord (univ : Set Unit) (univ : Set R2) 0).exists_cnormOn_le
    isCompact_univ hcl (subset_univ _) m
  obtain ⟨b1, _, hb1⟩ := (smoothFam_coord (univ : Set Unit) (univ : Set R2) 1).exists_cnormOn_le
    isCompact_univ hcl (subset_univ _) m
  set Rin : ℝ := max (max b0 b1) Rk
  obtain ⟨B, L, _, hL, hloc⟩ :=
    localOp_bound F5 isOpen_univ hKc hKx (subset_univ K) hF5s.contDiffOn m Rin
  refine ⟨L, hL, fun p hp p' hp' ↦ ?_⟩
  set S : Set R2 := ball (0 : R2) (ρ + 1)
  set uOf : ℝ × ℝ → Fin 5 → R2 → ℝ := fun p ↦
    ![fun x ↦ x 0, fun x ↦ x 1, fun _ ↦ Real.sin p.1, fun _ ↦ Real.cos p.1, fun _ ↦ p.2] with huOf
  have hu_eval : ∀ (pp : ℝ × ℝ) (x : R2), F5 (fun i ↦ uOf pp i x) =
      A pp.2 * φ (inner ℝ (N • frameE2 pp.1) x) * Pr.χ0 (Tower.rot (-pp.1) x) := by
    intro pp x
    have hrot : Tower.rot (-pp.1) x = (Real.cos pp.1 * x 0 + Real.sin pp.1 * x 1) • e 0 +
        (-Real.sin pp.1 * x 0 + Real.cos pp.1 * x 1) • e 1 := by
      simp only [Tower.rot, Real.cos_neg, Real.sin_neg]
      congr 1; (congr 1; ring)
    rw [hrot, tower_layers_reg_aux_innerFrame]
    simp only [hF5, huOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsmooth : ∀ (pp : ℝ × ℝ) (i : Fin 5), ContDiffOn ℝ ∞ (uOf pp i) S := by
    intro pp i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
    all_goals exact contDiffOn_const
  have hRk1 : 1 ≤ Rk := (le_max_right _ _).trans (le_max_right _ _)
  have hRkR : R ≤ Rk := (le_max_left _ _).trans (le_max_right _ _)
  have hmemK : ∀ pp ∈ Icc (-R) R ×ˢ Icc (-R) R, ∀ x ∈ S, (fun i ↦ uOf pp i x) ∈ K := by
    intro pp hpp x hx
    rw [hK, Set.mem_univ_pi]
    have hxi : ∀ i : Fin 2, |x i| ≤ Rk := fun i ↦ by
      have h1 := PiLp.norm_apply_le x i
      rw [mem_ball, dist_zero_right] at hx
      have : ‖x i‖ = |x i| := Real.norm_eq_abs _
      linarith [le_max_left (ρ + 1) (max R 1)]
    intro i
    fin_cases i
    · exact abs_le.1 (hxi 0)
    · exact abs_le.1 (hxi 1)
    · exact abs_le.1 ((Real.abs_sin_le_one _).trans hRk1)
    · exact abs_le.1 ((Real.abs_cos_le_one _).trans hRk1)
    · exact ⟨(neg_le_neg hRkR).trans hpp.2.1, hpp.2.2.trans hRkR⟩
  have hsize : ∀ pp ∈ Icc (-R) R ×ˢ Icc (-R) R, ∀ i : Fin 5, Analysis.cnormOn S m (uOf pp i) ≤
      ENNReal.ofReal Rin := by
    intro pp hpp i
    have hc : ∀ c : ℝ, |c| ≤ Rk → Analysis.cnormOn S m (fun _ : R2 ↦ c) ≤ ENNReal.ofReal Rin :=
      fun c hc ↦
      (cnormOn_const_le S m c).trans (ENNReal.ofReal_le_ofReal (hc.trans (le_max_right _ _)))
    fin_cases i
    · exact (hb0 () (mem_univ _)).trans
          (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_left _ _)))
    · exact (hb1 () (mem_univ _)).trans
          (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_left _ _)))
    · exact hc _ ((Real.abs_sin_le_one _).trans hRk1)
    · exact hc _ ((Real.abs_cos_le_one _).trans hRk1)
    · exact hc _ ((abs_le.2 ⟨hpp.2.1, hpp.2.2⟩).trans hRkR)
  have hd : ∀ i : Fin 5, Analysis.cnormOn S m (fun x ↦ uOf p i x - uOf p' i x) ≤
      ENNReal.ofReal ‖p - p'‖ := by
    have hc : ∀ c c' : ℝ, |c - c'| ≤ ‖p - p'‖ →
        Analysis.cnormOn S m (fun _ : R2 ↦ c - c') ≤ ENNReal.ofReal ‖p - p'‖ := fun c c' hc ↦
      (cnormOn_const_le S m (c - c')).trans (ENNReal.ofReal_le_ofReal hc)
    have hp1 : |p.1 - p'.1| ≤ ‖p - p'‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le (p - p')
    have hp2 : |p.2 - p'.2| ≤ ‖p - p'‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le (p - p')
    intro i
    fin_cases i
    · refine le_of_eq_of_le ?_ (hc 0 0 (by simp)); congr 1; funext x; simp [huOf]
    · refine le_of_eq_of_le ?_ (hc 0 0 (by simp)); congr 1; funext x; simp [huOf]
    · exact hc _ _ ((Real.abs_sin_sub_sin_le _ _).trans hp1)
    · exact hc _ _ ((Real.abs_cos_sub_cos_le _ _).trans hp1)
    · exact hc _ _ hp2
  have key :=
    (hloc S isOpen_ball (uOf p) (uOf p') (hsmooth p) (hsmooth p') (hmemK p hp) (hmemK p' hp')
    (hsize p hp) (hsize p' hp')).2 ‖p - p'‖ (norm_nonneg _) hd
  have heq : (fun x ↦ F5 (fun i ↦ uOf p i x) - F5 (fun i ↦ uOf p' i x)) = fun x ↦
      A p.2 * φ (inner ℝ (N • frameE2 p.1) x) * Pr.χ0 (Tower.rot (-p.1) x) -
        A p'.2 * φ (inner ℝ (N • frameE2 p'.1) x) * Pr.χ0 (Tower.rot (-p'.1) x) := by
    funext x; rw [hu_eval, hu_eval]
  rw [heq] at key
  rw [cnorm_eq_cnormOn_ball_of_vanish (lt_add_one ρ) (fun x hx ↦ by cas) m]
  exact key

end Tower
end Evolution
end BoussinesqBlowup
