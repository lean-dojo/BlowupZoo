/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import EulerBlowup.Evolution.Tower.Frame

/-!
# The tower layers built from a state path

We build the layers of the tower from a state path: the base layer `baseLF`, the backgrounds
`bgFrom` and `bg`, the layer fields `layerLF` and `fieldsUpTo`, the flows `UltAt` and `UltAtW` and
the site and node gradients `siteGrads`, `nodeGrads`. The wave vector of a layer solves `ξ' = -Dᵀ ξ`
with `D` the full velocity gradient `Dfull` at its node (`xi_transport`). We also define the region
`Region` of states and the conditions `FrameOK` and `HistOK` on the frame and the history, and show
that the base layer and the stirrer are smooth families with `C^Mx` bounds along paths.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer BoussinesqBlowup.Evolution PDE

/-- The frequency of layer `m`: the base frequency `N0` for `m = 0`, the layer parameter `N`
otherwise. -/
@[expose]
def Frame.Nof {g : RingGeom} (F : Frame g) (m : ℕ) : ℝ := if m = 0 then F.base.N0 else (F.P m).N

variable {g : RingGeom} (F : Frame g)

/-- The fields of one layer: swirl, vorticity and velocity, each a function of time and offset. -/
structure LFr where
  /-- The layer swirl. -/
  Gam : ℝ → R2 → ℝ
  /-- The layer vorticity. -/
  om : ℝ → R2 → ℝ
  /-- The layer velocity. -/
  v : ℝ → R2 → R2

variable (Kop : (R2 → ℝ) → R2 → R2) (Pr : Profiles) (κc : ℝ) (ops : RingRecipeOps g Pr κc)

/-- The base layer read from a state path: the swirl `Θ₀ sin(N₀ X₀) f`, its stream function and the
resulting ring velocity and vorticity, around node 0. -/
@[expose] def baseLF (Z : ℝ → E F) : LFr :=
  let F0 : R2 → ℝ := fun y ↦ Pr.f (F.rbase.ell0⁻¹ • y)
  let X0 : ℝ → R2 → ℝ := fun s y ↦ inner ℝ (frameE2 (ψOf F Z s)) (y - xcOf F Z s) + cOf F Z s
  let Psi : ℝ → R2 → ℝ := fun s y ↦ F.rbase.Psi0 F.base Pr.f (Om0Of F Z s) (X0 s) y
  let x0 : ℝ → R2 := fun s ↦ nodeOf F Z ⟨0, by omega⟩ s
  ⟨fun s x ↦ F.base.Theta0 * Real.sin (F.base.N0 * X0 s (x0 s + x)) * F0 (x0 s + x),
    fun s x ↦ -(g.rad (x0 s + x))⁻¹ * opL g (Psi s) (x0 s + x),
    fun s x ↦ vOfPsi g (Psi s) (x0 s + x)⟩

/-- The flow of the first `n` layers at a point: the stirrer velocity plus the layer velocities,
each read at its own node. -/
@[expose] def UltAt (Z : ℝ → E F) (υ : ℝ → ℝ) (n : ℕ) (fs : Fin n → LFr) (s : ℝ) (y : R2) : R2 :=
  vStAt F Z υ s y + ∑ i : Fin n, (fs i).v s (y - nodeN F Z i.val s)

/-- The same flow with each layer velocity multiplied by its centre weight. -/
@[expose] def UltAtW (cw : ℕ → ℝ → ℝ) (Z : ℝ → E F) (υ : ℝ → ℝ) (n : ℕ) (fs : Fin n → LFr) (s : ℝ)
    (y : R2) : R2 :=
  vStAt F Z υ s y + ∑ i : Fin n, cw i.val s • (fs i).v s (y - nodeN F Z i.val s)

/-- The velocity of node `n`: the flow of the older layers at the node. -/
@[expose] def nodeVelOf (Z : ℝ → E F) (υ : ℝ → ℝ) (n : ℕ) (fs : Fin n → LFr) (s : ℝ) : R2 :=
  UltAt F Z υ n fs s (nodeN F Z n s)

/-- The ring background of layer `n` built from the fields of the older layers: base swirl plus
older swirls, stirrer vorticity plus older vorticities, and the flow seen from node `n`. -/
@[expose] def bgFrom (Z : ℝ → E F) (υ : ℝ → ℝ) (n : ℕ) (fs : Fin n → LFr) : BgR g :=
  { tIn := F.tIn n, τ := F.horizon, ψ := ψOf F Z,
    U := fun s x ↦ UltAt F Z υ n fs s (nodeN F Z n s + x) - nodeVelOf F Z υ n fs s,
    Th := fun s x ↦ F.rbase.GamBar (nodeN F Z n s + x) + ∑ i : Fin n,
        (fs i).Gam s (nodeN F Z n s + x - nodeN F Z i.val s),
    Om := fun s x ↦ omStAt F Z υ s (nodeN F Z n s + x) + ∑ i : Fin n,
        (fs i).om s (nodeN F Z n s + x - nodeN F Z i.val s),
    frame := F.frame n, Xin := Tower.TowerData.entryXOf n,
    hXin := by unfold Tower.TowerData.entryXOf; split <;> simp,
    xc := nodeN F Z n, xcdot := nodeVelOf F Z υ n fs }

/-- The fields of layer `n` from the recipe on its background and kinematic data, with the velocity
from the velocity law at the node. -/
@[expose] def layerLF (Z : ℝ → E F) (υ : ℝ → ℝ) (n : ℕ) (fs : Fin n → LFr) : LFr :=
  if n = 0 then baseLF F Pr Z
  else if h : n - 1 < F.k + 1 then
    let p := F.P ((⟨n - 1, h⟩ : Fin (F.k + 1)).val + 1)
    let B := bgFrom F Z υ n fs
    let D := kinOf F Z ⟨n - 1, h⟩
    ⟨ops.Gam p B D (F.Nof (n - 1)), ops.om p B D (F.Nof (n - 1)),
      fun s x ↦ KN Kop (nodeN F Z n s) (ops.om p B D (F.Nof (n - 1)) s) x⟩
  else ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩

/-- The fields of the first `n` layers, built recursively. -/
@[expose] def fieldsUpTo (Z : ℝ → E F) (υ : ℝ → ℝ) : (n : ℕ) → (Fin n → LFr)
  | 0 => Fin.elim0
  | n + 1 =>
      fun i ↦ if h : i.val < n then
       fieldsUpTo Z υ n ⟨i.val, h⟩ else layerLF F Kop Pr κc ops Z υ n (fieldsUpTo Z υ n)

/-- The fields of layer `n`. -/
@[expose] def fieldOf (Z : ℝ → E F) (υ : ℝ → ℝ) (n : ℕ) : LFr :=
  layerLF F Kop Pr κc ops Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n)

/-- The background of layer `n`. -/
@[expose] def bg (Z : ℝ → E F) (υ : ℝ → ℝ) (n : ℕ) : BgR g :=
  bgFrom F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n)

/-- The site gradients: the velocity gradient of each layer at the centre. -/
@[expose] def siteGrads (Z : ℝ → E F) (υ : ℝ → ℝ) (t : ℝ) : Fin (F.k + 1) → (R2 →L[ℝ] R2) :=
  fun i ↦ fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ i.val).v t) (xcOf F Z t - nodeN F Z i.val t)

/-- The node gradients: the gradient of the flow of the layers up to `i` at node `i + 1`. -/
@[expose] def nodeGrads (Z : ℝ → E F) (υ : ℝ → ℝ) (t : ℝ) : Fin (F.k + 1) → (R2 →L[ℝ] R2) :=
  fun i ↦ ∑ m : Fin (i.val + 1),
    fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m.val).v t) (nodeN F Z (i.val + 1) t - nodeN F Z m.val t)

/-- Each entry of `fieldsUpTo` is `fieldOf`. -/
theorem fieldsUpTo_apply (Z : ℝ → E F) (υ : ℝ → ℝ) (n : ℕ) (i : Fin n) :
    fieldsUpTo F Kop Pr κc ops Z υ n i = fieldOf F Kop Pr κc ops Z υ i.val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [fieldsUpTo]
    split_ifs with h
    · exact ih ⟨i.val, h⟩
    · have hi : i.val = n := by omega
      rw [hi]; rfl

/-- The background velocity of every layer vanishes at its node. -/
private theorem node_frame_rest (Z : ℝ → E F) (υ : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    (bg F Kop Pr κc ops Z υ n).U s 0 = 0 := by
  change UltAt F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) s (nodeN F Z n s + 0) -
      nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) s = 0
  rw [add_zero]
  exact sub_self _

/-- The full velocity gradient at node `i + 1`, the derivative of its background velocity at 0. -/
@[expose] def Dfull (Z : ℝ → E F) (υ : ℝ → ℝ) (t : ℝ) (i : Fin (F.k + 1)) : R2 →L[ℝ] R2 :=
  fderiv ℝ ((bg F Kop Pr κc ops Z υ (i.val + 1)).U t) 0

/-- The components of the adjoint of a linear map of the plane. -/
private theorem xi_transport_aux_adjoint (D : R2 →L[ℝ] R2) (ξ : R2) (a : Fin 2) :
    (ContinuousLinearMap.adjoint D ξ) a = ∑ m : Fin 2, (D (e a)) m * ξ m := by
  have h := ContinuousLinearMap.adjoint_inner_left D (e a) ξ
  have h1 : inner ℝ (ContinuousLinearMap.adjoint D ξ) (e a) =
      (ContinuousLinearMap.adjoint D ξ) a := by
    simp [e, EuclideanSpace.inner_single_right]
  rw [h1] at h
  rw [h]
  simp [PiLp.inner_apply, mul_comm]

/-- The Jacobian at 0 of the jet machinery is the derivative at 0. -/
private theorem xi_transport_aux_jac {u : R2 → R2} (hu : DifferentiableAt ℝ u 0) (m a : Fin 2) :
    Analysis.jacobianAtZero u m a = (fderiv ℝ u 0 (e a)) m := by
  change fderiv ℝ (fun y ↦ u y m) 0 (EuclideanSpace.single a 1) = _
  have hc : (fun y ↦ u y m) = (EuclideanSpace.proj m : R2 →L[ℝ] ℝ) ∘ u := rfl
  rw [hc, fderiv_comp 0 (EuclideanSpace.proj m : R2 →L[ℝ] ℝ).differentiableAt hu,
      (EuclideanSpace.proj m : R2 →L[ℝ] ℝ).fderiv]
  rfl

/-- The wave vector of a layer solves `ξ' = -Dᵀ ξ` with `D` the full velocity gradient at its
node. -/
theorem xi_transport (Z : ℝ → E F) (υ : ℝ → ℝ) (i : Fin (F.k + 1)) (a b t : ℝ)
    (hX : HasDerivWithinAt (XtOf F Z i)
      (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
        (bg F Kop Pr κc ops Z υ (i.val + 1)).U t (XtOf F Z i t))
      (Icc a b) t)
    (hU : DifferentiableAt ℝ ((bg F Kop Pr κc ops Z υ (i.val + 1)).U t) 0) :
    HasDerivWithinAt (xiOf F Z i)
      (-(ContinuousLinearMap.adjoint (Dfull F Kop Pr κc ops Z υ t i) (xiOf F Z i t)))
      (Icc a b) t := by
  set M := (F.P (i.val + 1)).M
  set u : ℝ → R2 → R2 := (bg F Kop Pr κc ops Z υ (i.val + 1)).U
  set G : ℝ → Analysis.Poly M := XtOf F Z i
  have h0 : u t 0 = 0 := node_frame_rest F Kop Pr κc ops Z υ (i.val + 1) t
  have hud : DifferentiableAt ℝ (u t) 0 := hU
  have heq : -(ContinuousLinearMap.adjoint (Dfull F Kop Pr κc ops Z υ t i) (xiOf F Z i t)) =
      Analysis.linField (Analysis.jacobianAtZero (u t)) (xiOf F Z i t) := by
    ext c
    rw [PiLp.neg_apply, xi_transport_aux_adjoint, Fin.sum_univ_two]
    unfold Dfull
    rw [← xi_transport_aux_jac hud, ← xi_transport_aux_jac hud]
    fin_cases c <;> simp [Analysis.linField]
  rw [heq]
  change HasDerivWithinAt (fun s ↦ (G s).linVec)
      (Analysis.linField (Analysis.jacobianAtZero (u t)) (G t).linVec) (Icc a b) t
  by_cases hM : 1 ≤ M
  · have hu0 : ∀ m : Fin 2, Analysis.truncJet M (u t) m 0 0 = 0 := by
      intro m; simp [Analysis.truncJet, Analysis.vjet, Analysis.mixedPartial,
          iteratedPartialDeriv_word, h0]
    have hu10 : ∀ m : Fin 2, Analysis.truncJet M (u t) m 1 0 = Analysis.vjet (u t) m 1 0 := by
      intro m; simp [Analysis.truncJet, hM]
    have hu01 : ∀ m : Fin 2, Analysis.truncJet M (u t) m 0 1 = Analysis.vjet (u t) m 0 1 := by
      intro m; simp [Analysis.truncJet, hM]
    set i10 : Analysis.Idx M := ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), show 1 + 0 ≤ M by omega⟩ with hi10
    set i01 : Analysis.Idx M := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), show 0 + 1 ≤ M by omega⟩ with hi01
    have hc10 : ∀ P : Analysis.Poly M, P.coeff 1 0 = P i10 := by
      intro P; rw [Analysis.Poly.coeff, dite_eq_left (show 1 + 0 ≤ M by omega)]
    have hc01 : ∀ P : Analysis.Poly M, P.coeff 0 1 = P i01 := by
      intro P; rw [Analysis.Poly.coeff, dite_eq_left (show 0 + 1 ≤ M by omega)]
    have hd10 := hasDerivWithinAt_pi.mp hX i10
    have hd01 := hasDerivWithinAt_pi.mp hX i01
    have h10 : HasDerivWithinAt (fun s ↦ (G s).coeff 1 0)
        (-(Analysis.vjet (u t) 0 1 0 * (G t).coeff 1 0 +
          Analysis.vjet (u t) 1 1 0 * (G t).coeff 0 1))
          (Icc a b) t := by
      have hf : (fun s ↦ (G s).coeff 1 0) = fun s ↦ G s i10 := funext fun s ↦ hc10 _
      have hv : -(Analysis.vjet (u t) 0 1 0 * (G t).coeff 1 0 +
          Analysis.vjet (u t) 1 1 0 * (G t).coeff 0 1)
          = Analysis.truncField M M u t (G t) i10 := by
        simp [Analysis.truncField, Analysis.Poly.ofFn, hi10, Finset.sum_range_succ, hu0, hu10]; ring
      rw [hf, hv]; exact hd10
    have h01 : HasDerivWithinAt (fun s ↦ (G s).coeff 0 1)
        (-(Analysis.vjet (u t) 0 0 1 * (G t).coeff 1 0 +
          Analysis.vjet (u t) 1 0 1 * (G t).coeff 0 1))
          (Icc a b) t := by
      have hf : (fun s ↦ (G s).coeff 0 1) = fun s ↦ G s i01 := funext fun s ↦ hc01 _
      have hv : -(Analysis.vjet (u t) 0 0 1 * (G t).coeff 1 0 +
          Analysis.vjet (u t) 1 0 1 * (G t).coeff 0 1)
          = Analysis.truncField M M u t (G t) i01 := by
        simp [Analysis.truncField, Analysis.Poly.ofFn, hi01, Finset.sum_range_succ, hu0, hu01]; ring
      rw [hf, hv]; exact hd01
    rw [Analysis.hasDerivWithinAt_euclidean]
    intro c
    fin_cases c
    · simpa [Analysis.Poly.linVec, Analysis.linField, Analysis.jacobianAtZero, Analysis.vjet,
          Analysis.mixedPartial,
          iteratedPartialDeriv_word] using h10
    · simpa [Analysis.Poly.linVec, Analysis.linField, Analysis.jacobianAtZero, Analysis.vjet,
          Analysis.mixedPartial,
          iteratedPartialDeriv_word] using h01
  · have hz : ∀ P : Analysis.Poly M, P.linVec = 0 := by
      intro P
      have h1 : P.coeff 1 0 = 0 := by rw [Analysis.Poly.coeff, dite_eq_right (by omega)]
      have h2 : P.coeff 0 1 = 0 := by rw [Analysis.Poly.coeff, dite_eq_right (by omega)]
      ext c; fin_cases c <;> simp [Analysis.Poly.linVec, h1, h2]
    have hf : (fun s ↦ (G s).linVec) = fun _ ↦ (0 : R2) := funext fun s ↦ hz _
    rw [hf, hz]
    have hl0 : Analysis.linField (Analysis.jacobianAtZero (u t)) (0 : R2) = 0 := by
      ext c; fin_cases c <;> simp [Analysis.linField]
    rw [hl0]
    exact hasDerivWithinAt_const _ _ _

/-- The Jacobian bound `sqrt (r₀ / (2 ℓ))` of layer `i + 1`, which keeps the envelope inside the
disc of radius `r₀ / 2`. -/
@[expose] def γL (r₀ : Fin (F.k + 1) → ℝ) (i : Fin (F.k + 1)) : ℝ :=
  Real.sqrt (r₀ i / (2 * (F.P (i.val + 1)).ell))

/-- The region of states where the tower field is controlled: sizes at most `R`, invertible
Jacobians and propagators with bounds, phase gradients at least `c` on the discs of radius `r₀`, and
allowed centre and nodes. -/
@[expose] def Region (R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ) : Set (E F) :=
  {z | |z.1| ≤ R ∧ |z.2.1| ≤ R ∧ |z.2.2.1| ≤ R ∧ g.NodeOK z.2.2.2.1 ∧
    (∀ j : Fin (F.k + 2), g.NodeOK (z.2.2.2.2.1 j)) ∧
    ∀ i : Fin (F.k + 1),
      ‖(z.2.2.2.2.2 i).1‖ ≤ R ∧ IsUnit (z.2.2.2.2.2 i).2.1 ∧ ‖(z.2.2.2.2.2 i).2.1‖ ≤ γ ∧
      ‖Ring.inverse (z.2.2.2.2.2 i).2.1‖ ≤ γ ∧
      IsUnit (z.2.2.2.2.2 i).2.2 ∧ ‖(z.2.2.2.2.2 i).2.2‖ ≤ R ∧
      ‖Ring.inverse (z.2.2.2.2.2 i).2.2‖ ≤ R ∧
      (∀ x ∈ Metric.ball (0 : R2) (r₀ i), c ≤ gradSq (Analysis.Poly.eval (z.2.2.2.2.2 i).1) x) ∧
      c ≤ ‖Analysis.Poly.linVec (z.2.2.2.2.2 i).1‖ ∧
      ‖(z.2.2.2.2.2 i).2.1‖ ≤ γL F r₀ i ∧ ‖Ring.inverse (z.2.2.2.2.2 i).2.1‖ ≤ γL F r₀ i}

/-- The checks on a frame and its constants: ordered entry times in `[0, T]`, positive constants,
`1 ≤ γL ≤ γ`, and layer and base supports inside the core. -/
structure FrameOK (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ) : Prop where
  /-- Entry times lie in `[0, T]`. -/
  tIn_mem : ∀ m, m ≤ F.k + 1 → F.tIn m ∈ Icc 0 T
  /-- Entry times are ordered. -/
  tIn_mono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n
  /-- The buoyancy `κc` is positive. -/
  κ_pos : 0 < κc
  /-- `R ≥ 0`. -/
  R_nonneg : 0 ≤ R
  /-- `γ ≥ 1`. -/
  γ_one : 1 ≤ γ
  /-- `c > 0`. -/
  c_pos : 0 < c
  /-- The radii are positive. -/
  radii : ∀ i : Fin (F.k + 1), 0 < r₀ i
  /-- Each `γL` is at least 1. -/
  γL_one : ∀ i : Fin (F.k + 1), 1 ≤ γL F r₀ i
  /-- Each `γL` is at most `γ`. -/
  γL_le : ∀ i : Fin (F.k + 1), γL F r₀ i ≤ γ
  /-- The base frequency is positive. -/
  N0_pos : 0 < F.base.N0
  /-- Each layer envelope, stretched by `γL`, fits in the disc of radius `R₀ / 2`. -/
  layer_supp : ∀ i : Fin (F.k + 1), γL F r₀ i * (F.P (i.val + 1)).ell ≤ g.R₀ / 2
  /-- Each radius is at most `R₀`. -/
  r₀_le : ∀ i : Fin (F.k + 1), r₀ i ≤ g.R₀
  /-- The base envelope radius is at most `R₀ / 4`. -/
  base_supp : F.rbase.ell0 ≤ g.R₀ / 4

/-- A history fit for the tower field: all layers entered by `t₀`, flat values between 1 and `R`,
and a continuous rate bounded by `R`. -/
structure HistOK (h : ℝ → E F) (υh : ℝ → ℝ) (t₀ R : ℝ) : Prop where
  /-- Every layer has entered by `t₀`. -/
  tIn_le : ∀ n, n ≤ F.k + 1 → F.tIn n ≤ t₀
  /-- Each layer background has flat value between 1 and `R`. -/
  Aflat : ∀ n, 1 ≤ n → n ≤ F.k + 1 →
    1 ≤ (bg F Kop Pr κc ops h υh n).toBackground.Aflat ∧
    (bg F Kop Pr κc ops h υh n).toBackground.Aflat ≤ R
  /-- The history rate is continuous. -/
  rate_cont : ContinuousOn υh (Icc 0 t₀)
  /-- The history rate is bounded by `R`. -/
  rate_bd : ∀ s ∈ Icc 0 t₀, |υh s| ≤ R

/-- `⟨e₂(a), x⟩ = -sin a x₀ + cos a x₁`. -/
private theorem tower_layers_reg_aux_innerFrame1 (a : ℝ) (x : R2) :
    inner ℝ (frameE2 a) x = -Real.sin a * x 0 + Real.cos a * x 1 := by
  have := Evolution.Tower.tower_layers_reg_aux_innerFrame 1 a x
  rw [one_smul, one_mul] at this
  exact this

/-- A function vanishing outside a ball has zero partials outside it. -/
private theorem tower_layers_reg_aux_pd_zero {φ : R2 → ℝ} {ρ : ℝ}
    (h : ∀ x, ρ < ‖x‖ → φ x = 0) (j : Fin 2) :
    ∀ x, ρ < ‖x‖ → ∂[j] φ x = 0 := by
  intro x hx
  refine image_eq_zero_of_notMem_tsupport fun h' ↦ ?_
  have := Evolution.tsupport_subset_of_vanish h ((tsupport_iteratedPartialDeriv_subset [j] _) h')
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

/-- The base phase `⟨e₂(θ₁), y - x_c⟩ + c` is a smooth family in all its parameters. -/
private theorem tower_layers_reg_aux_X0fam (P : Set (ℝ × ℝ × ℝ × R2)) {S : Set R2} (hS : IsOpen S) :
    Evolution.SmoothFamN ⊤ P S (fun θ y ↦ inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) := by
  have hc : ∀ (φ : ℝ × ℝ × ℝ × R2 → ℝ), ContDiff ℝ ∞ φ →
      Evolution.SmoothFamN ⊤ P S (fun θ _ ↦ φ θ) := fun φ hφ ↦
    Evolution.smoothFamN_const S hφ.contDiffOn
  have h0 : Evolution.SmoothFamN ⊤ P S (fun _ x ↦ x 0) :=
    Evolution.smoothFamN_fixed P S (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1 : Evolution.SmoothFamN ⊤ P S (fun _ x ↦ x 1) :=
    Evolution.smoothFamN_fixed P S (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have hxc : ∀ i : Fin 2, ContDiff ℝ ∞ (fun θ : ℝ × ℝ × ℝ × R2 ↦ θ.2.2.2 i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hsin : ContDiff ℝ ∞ (fun θ : ℝ × ℝ × ℝ × R2 ↦ -Real.sin θ.1) :=
    (Real.contDiff_sin.comp contDiff_fst).neg
  have hcos : ContDiff ℝ ∞ (fun θ : ℝ × ℝ × ℝ × R2 ↦ Real.cos θ.1) :=
    Real.contDiff_cos.comp contDiff_fst
  have hc0 : ContDiff ℝ ∞ (fun θ : ℝ × ℝ × ℝ × R2 ↦ θ.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h := Evolution.smoothFamN_add hS (Evolution.smoothFamN_add hS
    (Evolution.smoothFamN_mul hS (hc _ hsin) (Evolution.smoothFamN_sub hS h0 (hc _ (hxc 0))))
    (Evolution.smoothFamN_mul hS (hc _ hcos) (Evolution.smoothFamN_sub hS h1 (hc _ (hxc 1)))))
      (hc _ hc0)
  refine (show (fun (θ : ℝ × ℝ × ℝ × R2) (y : R2) ↦ inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) =
    fun θ y ↦ -Real.sin θ.1 * (y 0 - θ.2.2.2 0) + Real.cos θ.1 * (y 1 - θ.2.2.2 1) +
      θ.2.2.1 from ?_) ▸ h
  funext θ y
  rw [tower_layers_reg_aux_innerFrame1, PiLp.sub_apply, PiLp.sub_apply]

/-- The base envelope `f(y / ℓ₀)` is smooth and vanishes outside the disc of radius `ℓ₀`. -/
private theorem tower_layers_reg_aux_F0 :
    ContDiff ℝ ∞ (fun y : R2 ↦ Pr.f (F.rbase.ell0⁻¹ • y)) ∧ ∀ y : R2, F.rbase.ell0 ≤ ‖y‖ →
    Pr.f (F.rbase.ell0⁻¹ • y) = 0 := by
  refine ⟨Pr.hf.smooth.smooth.comp (contDiff_id.const_smul _), fun y hy ↦ ?_⟩
  have hℓ := F.rbase.ell0_pos
  refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
  have := Pr.hf.smooth.support_subset h
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hℓ)] at this
  rw [inv_mul_lt_iff₀ hℓ, mul_one] at this
  linarith

/-- The base stream function is a smooth family supported in the disc of radius `ℓ₀`. -/
private theorem tower_layers_reg_aux_rbPsiY (P : Set (ℝ × ℝ × ℝ × R2)) :
    Evolution.SmoothFamN ⊤ P univ (fun θ y ↦
      F.rbase.Psi0 F.base Pr.f θ.2.1 (fun y ↦ inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) y) ∧
    ∀ (θ : ℝ × ℝ × ℝ × R2) (y : R2), F.rbase.ell0 < ‖y‖ →
      F.rbase.Psi0 F.base Pr.f θ.2.1 (fun y ↦
        inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) y = 0 := by
  obtain ⟨hF0, hF0z⟩ := tower_layers_reg_aux_F0 F Pr
  constructor
  · have hA : Evolution.SmoothFamN ⊤ P univ (fun θ _ ↦ θ.2.1 / F.base.N0 ^ 2 * g.r₀) :=
      Evolution.smoothFamN_const univ
        (((contDiff_fst.comp contDiff_snd).div_const _).mul contDiff_const).contDiffOn
    have hcos := Evolution.smoothFamN_comp_smooth isOpen_univ
      (Evolution.smoothFamN_mul isOpen_univ
        (Evolution.smoothFamN_const univ (contDiffOn_const (c := F.base.N0)))
        (tower_layers_reg_aux_X0fam P isOpen_univ))
      Real.contDiff_cos
    have h := Evolution.smoothFamN_mul isOpen_univ (Evolution.smoothFamN_mul isOpen_univ hA hcos)
        (Evolution.smoothFamN_fixed P univ hF0)
    exact h
  · intro θ y hy
    unfold Tower.RingBaseParams.Psi0
    rw [hF0z y hy.le, mul_zero]

/-- The base swirl is a smooth family supported in the disc of radius `ℓ₀`. -/
theorem tower_layers_reg_aux_rbGamY (P : Set (ℝ × ℝ × ℝ × R2)) :
    Evolution.SmoothFamN ⊤ P univ (fun θ y ↦
      F.base.Theta0 * Real.sin (F.base.N0 * (inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1)) *
        Pr.f (F.rbase.ell0⁻¹ • y)) ∧
    ∀ (θ : ℝ × ℝ × ℝ × R2) (y : R2), F.rbase.ell0 < ‖y‖ →
      F.base.Theta0 * Real.sin (F.base.N0 * (inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1)) *
        Pr.f (F.rbase.ell0⁻¹ • y) = 0 := by
  obtain ⟨hF0, hF0z⟩ := tower_layers_reg_aux_F0 F Pr
  constructor
  · have hsin := Evolution.smoothFamN_comp_smooth isOpen_univ
      (Evolution.smoothFamN_mul isOpen_univ
        (Evolution.smoothFamN_const univ (contDiffOn_const (c := F.base.N0)))
        (tower_layers_reg_aux_X0fam P isOpen_univ))
      Real.contDiff_sin
    exact Evolution.smoothFamN_mul isOpen_univ
        (Evolution.smoothFamN_mul isOpen_univ
          (Evolution.smoothFamN_const univ (contDiffOn_const (c := F.base.Theta0))) hsin)
      (Evolution.smoothFamN_fixed P univ hF0)
  · intro θ y hy
    rw [hF0z y hy.le, mul_zero]

/-- `1 / r` is smooth on the disc of radius `r₀ / 2`. -/
private theorem tower_layers_reg_aux_rbW (P : Set (ℝ × ℝ × ℝ × R2)) :
    Evolution.SmoothFamN ⊤ P (Metric.ball (0 : R2) (g.r₀ / 2)) (fun _ y ↦ (g.rad y)⁻¹) := by
  have hden : Evolution.SmoothFamN ⊤ P (Metric.ball (0 : R2) (g.r₀ / 2)) (fun _ y ↦ g.rad y) := by
    have : ContDiff ℝ ∞ (fun y : R2 ↦ g.rad y) := by
      change ContDiff ℝ ∞ (fun y : R2 ↦ g.r₀ + y 1)
      exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
    exact Evolution.smoothFamN_fixed _ _ this
  have hne : ∀ θ ∈ P, ∀ y ∈ Metric.ball (0 : R2) (g.r₀ / 2), g.rad y ≠ 0 := by
    intro θ _ y hy
    have h2 : |y 1| ≤ ‖y‖ := abs_apply_le_norm _ 1
    rw [Metric.mem_ball, dist_zero_right] at hy
    have := (abs_le.mp h2).1
    change g.r₀ + y 1 ≠ 0
    linarith [g.r₀_pos]
  have h := Evolution.smoothFamN_div Metric.isOpen_ball
      (Evolution.smoothFamN_const _ contDiffOn_const) hden hne
      (f := fun _ _ ↦ (1 : ℝ))
  refine (show (fun (_ : ℝ × ℝ × ℝ × R2) (y : R2) ↦ (g.rad y)⁻¹) = fun _ y ↦
      (1 : ℝ) / g.rad y from ?_) ▸ h
  funext _ y; rw [one_div]

/-- The base ring velocity is a smooth family supported in the disc of radius `ℓ₀`. -/
theorem tower_layers_reg_aux_rbVY (q : Fin 2) :
    Evolution.SmoothFamN ⊤ (univ : Set (ℝ × ℝ × ℝ × R2)) univ (fun θ y ↦
      vOfPsi g (fun y ↦ F.rbase.Psi0 F.base Pr.f θ.2.1 (fun y ↦
        inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) y) y q) ∧
    ∀ (θ : ℝ × ℝ × ℝ × R2) (y : R2), F.rbase.ell0 < ‖y‖ →
      vOfPsi g (fun y ↦ F.rbase.Psi0 F.base Pr.f θ.2.1 (fun y ↦
        inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) y) y q = 0 := by
  set Ψ : (ℝ × ℝ × ℝ × R2) → R2 → ℝ := fun θ y ↦
    F.rbase.Psi0 F.base Pr.f θ.2.1 (fun y ↦ inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) y
  obtain ⟨hΨfam, hΨz⟩ := tower_layers_reg_aux_rbPsiY F Pr (g := g) (univ : Set (ℝ × ℝ × ℝ × R2))
  have hpdz : ∀ θ (j : Fin 2) y, F.rbase.ell0 < ‖y‖ → ∂[j] (Ψ θ) y = 0 := fun θ j ↦
    tower_layers_reg_aux_pd_zero (hΨz θ) j
  have hpg0 : ∀ (ψ : R2 → ℝ) (x : R2), perpGrad ψ x 0 = -∂[1] ψ x := fun ψ x ↦ by
    have : perpGrad ψ x 0 = -(pd 1 ψ x) := by simp [perpGrad, e]
    rw [this]; rfl
  have hpg1 : ∀ (ψ : R2 → ℝ) (x : R2), perpGrad ψ x 1 = ∂[0] ψ x := fun ψ x ↦ by
    have : perpGrad ψ x 1 = pd 0 ψ x := by simp [perpGrad, e]
    exact this
  have hcomp : ∀ (θ : ℝ × ℝ × ℝ × R2) (y : R2), vOfPsi g (Ψ θ) y q =
      (g.rad y)⁻¹ * (if q = 0 then ∂[1] (Ψ θ) y else -∂[0] (Ψ θ) y) := by
    intro θ y
    change (-((Ring3D.rr g.r₀ y)⁻¹) • perpGrad (Ψ θ) y) q = _
    rw [PiLp.smul_apply, smul_eq_mul]
    fin_cases q
    · simp [hpg0]
    · simp [hpg1]
  have hz : ∀ (θ : ℝ × ℝ × ℝ × R2) (y : R2), F.rbase.ell0 < ‖y‖ → vOfPsi g (Ψ θ) y q = 0 := by
    intro θ y hy; rw [hcomp]; split_ifs <;> simp [hpdz θ _ y hy]
  refine ⟨?_, hz⟩
  have hρ : F.rbase.ell0 < g.r₀ / 2 := by
    linarith [F.rbase.ell0_le, g.R₀_le, g.r₀_pos, F.rbase.ell0_pos]
  refine Evolution.smoothFamN_univ_of_vanish hρ ?_ (fun θ _ y hy ↦ hz θ y hy)
  rw [show (fun θ y ↦ vOfPsi g (Ψ θ) y q) = fun θ y ↦
      (g.rad y)⁻¹ * (if q = 0 then ∂[1] (Ψ θ) y else -∂[0] (Ψ θ) y) from
    funext fun θ ↦ funext fun y ↦ hcomp θ y]
  have hin : Evolution.SmoothFamN ⊤ (univ : Set (ℝ × ℝ × ℝ × R2)) (Metric.ball (0 : R2) (g.r₀ / 2))
      (fun θ y ↦ if q = 0 then ∂[1] (Ψ θ) y else -∂[0] (Ψ θ) y) := by
    split_ifs
    · exact (smoothFamN_localOp_aux_pd isOpen_univ hΨfam 1).mono subset_rfl (Set.subset_univ _)
    · have h0 := (smoothFamN_localOp_aux_pd isOpen_univ hΨfam 0).mono (subset_rfl)
          (Set.subset_univ (Metric.ball (0 : R2) (g.r₀ / 2)))
      have :=
        Evolution.smoothFamN_mul Metric.isOpen_ball
            (Evolution.smoothFamN_const _ (contDiffOn_const (c := (-1 : ℝ)))) h0
      refine (show (fun (θ : ℝ × ℝ × ℝ × R2) (y : R2) ↦ -∂[0] (Ψ θ) y) =
        fun θ y ↦ (-1 : ℝ) * ∂[0] (Ψ θ) y from ?_) ▸ this
      funext θ y; ring
  exact Evolution.smoothFamN_mul Metric.isOpen_ball (tower_layers_reg_aux_rbW (g := g) _) hin

/-- The base ring vorticity is a smooth family supported in the disc of radius `ℓ₀`. -/
theorem tower_layers_reg_aux_rbOmY :
    Evolution.SmoothFamN ⊤ (univ : Set (ℝ × ℝ × ℝ × R2)) univ (fun θ y ↦
      -(g.rad y)⁻¹ * opL g (fun y ↦
        F.rbase.Psi0 F.base Pr.f θ.2.1 (fun y ↦
          inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) y) y) ∧
    ∀ (θ : ℝ × ℝ × ℝ × R2) (y : R2), F.rbase.ell0 < ‖y‖ →
      -(g.rad y)⁻¹ * opL g (fun y ↦
        F.rbase.Psi0 F.base Pr.f θ.2.1 (fun y ↦ inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) y)
        y = 0 := by
  set Ψ : (ℝ × ℝ × ℝ × R2) → R2 → ℝ := fun θ y ↦
    F.rbase.Psi0 F.base Pr.f θ.2.1 (fun y ↦ inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) y
  obtain ⟨hΨfam, hΨz⟩ := tower_layers_reg_aux_rbPsiY F Pr (g := g) (univ : Set (ℝ × ℝ × ℝ × R2))
  have hpdz : ∀ θ (j : Fin 2) y, F.rbase.ell0 < ‖y‖ → ∂[j] (Ψ θ) y = 0 := fun θ j ↦
    tower_layers_reg_aux_pd_zero (hΨz θ) j
  have hpdz2 : ∀ θ (i j : Fin 2) y, F.rbase.ell0 < ‖y‖ → ∂[i] (∂[j] (Ψ θ)) y = 0 := fun θ i j ↦
    tower_layers_reg_aux_pd_zero (hpdz θ j) i
  have hL : ∀ (θ : ℝ × ℝ × ℝ × R2) (y : R2), -(g.rad y)⁻¹ * opL g (Ψ θ) y =
      -(g.rad y)⁻¹ * (∂[1] (∂[1] (Ψ θ)) y - (g.rad y)⁻¹ * ∂[1] (Ψ θ) y +
        ∂[0] (∂[0] (Ψ θ)) y) := fun θ y ↦ rfl
  have hz : ∀ (θ : ℝ × ℝ × ℝ × R2) (y : R2), F.rbase.ell0 < ‖y‖ →
      -(g.rad y)⁻¹ * opL g (Ψ θ) y = 0 := by
    intro θ y hy; rw [hL, hpdz θ 1 y hy, hpdz2 θ 1 1 y hy, hpdz2 θ 0 0 y hy]; ring
  refine ⟨?_, hz⟩
  have hρ : F.rbase.ell0 < g.r₀ / 2 := by
    linarith [F.rbase.ell0_le, g.R₀_le, g.r₀_pos, F.rbase.ell0_pos]
  refine Evolution.smoothFamN_univ_of_vanish hρ ?_ (fun θ _ y hy ↦ hz θ y hy)
  rw [show (fun θ y ↦ -(g.rad y)⁻¹ * opL g (Ψ θ) y) = fun θ y ↦
      -(g.rad y)⁻¹ * (∂[1] (∂[1] (Ψ θ)) y -
      (g.rad y)⁻¹ * ∂[1] (Ψ θ) y + ∂[0] (∂[0] (Ψ θ)) y) from
    funext fun θ ↦ funext fun y ↦ hL θ y]
  have hW := tower_layers_reg_aux_rbW (g := g) (univ : Set (ℝ × ℝ × ℝ × R2))
  have hb : Set.univ ⊆ (univ : Set (ℝ × ℝ × ℝ × R2)) := subset_rfl
  have hsub : Metric.ball (0 : R2) (g.r₀ / 2) ⊆ univ := Set.subset_univ _
  have hd1 := (smoothFamN_localOp_aux_pd isOpen_univ hΨfam 1).mono hb hsub
  have hd11 :=
    (smoothFamN_localOp_aux_pd isOpen_univ
        (smoothFamN_localOp_aux_pd isOpen_univ hΨfam 1) 1).mono hb hsub
  have hd00 :=
    (smoothFamN_localOp_aux_pd isOpen_univ
        (smoothFamN_localOp_aux_pd isOpen_univ hΨfam 0) 0).mono hb hsub
  have hneg : Evolution.SmoothFamN ⊤ (univ : Set (ℝ × ℝ × ℝ × R2)) (Metric.ball (0 : R2) (g.r₀ / 2))
      (fun _ y ↦ -(g.rad y)⁻¹) := by
    have :=
      Evolution.smoothFamN_mul Metric.isOpen_ball
          (Evolution.smoothFamN_const _ (contDiffOn_const (c := (-1 : ℝ)))) hW
    refine (show (fun (_ : ℝ × ℝ × ℝ × R2) (y : R2) ↦ -(g.rad y)⁻¹) = fun _ y ↦
        (-1 : ℝ) * (g.rad y)⁻¹ from ?_) ▸ this
    funext _ y; ring
  exact Evolution.smoothFamN_mul Metric.isOpen_ball hneg
    (Evolution.smoothFamN_add Metric.isOpen_ball
      (Evolution.smoothFamN_sub Metric.isOpen_ball hd11
        (Evolution.smoothFamN_mul Metric.isOpen_ball hW hd1)) hd00)

/-- Iterated partials commute with translation. -/
theorem tower_layers_reg_aux_iter_translate (φ : R2 → ℝ) (c : R2) :
    ∀ w : List (Fin 2), iteratedPartialDeriv w (fun x ↦ φ (x + c)) = fun x ↦
      iteratedPartialDeriv w φ (x + c)
  | [] => rfl
  | a :: w => by
    change ∂[a] (iteratedPartialDeriv w fun x ↦ φ (x + c)) = _
    rw [tower_layers_reg_aux_iter_translate φ c w]
    funext x
    change fderiv ℝ (fun x ↦ iteratedPartialDeriv w φ (x + c)) x (EuclideanSpace.single a (1 : ℝ)) =
      fderiv ℝ (iteratedPartialDeriv w φ) (x + c) (EuclideanSpace.single a (1 : ℝ))
    rw [fderiv_comp_add_right]

/-- Translating a smooth family by a continuous path gives a smooth family. -/
theorem tower_layers_reg_aux_famTranslate {α : Type*} [TopologicalSpace α] {P : Set α}
    {f : α → R2 → ℝ}
    (hf : Evolution.SmoothFam P univ f) {c : α → R2} (hc : ContinuousOn c P) :
    Evolution.SmoothFam P univ (fun p x ↦ f p (x + c p)) := by
  refine ⟨fun p hp ↦
      ((contDiffOn_univ.1 (hf.smooth p hp)).comp (contDiff_id.add contDiff_const)).contDiffOn,
      fun w ↦ ?_⟩
  have : (fun q : α × R2 ↦ iteratedPartialDeriv w (fun x ↦ f q.1 (x + c q.1)) q.2) =
      fun q ↦ iteratedPartialDeriv w (f q.1) (q.2 + c q.1) := by
    funext q; rw [tower_layers_reg_aux_iter_translate]
  rw [this]
  have hg : ContinuousOn (fun q : α × R2 ↦ (q.1, q.2 + c q.1)) (P ×ˢ univ) :=
    continuousOn_fst.prodMk (continuousOn_snd.add (hc.comp continuousOn_fst fun q hq ↦ hq.1))
  exact (hf.joint w).comp hg (fun q hq ↦ ⟨hq.1, Set.mem_univ _⟩)

/-- The same on subsets. -/
theorem tower_layers_reg_aux_famTranslateOn {α : Type*} [TopologicalSpace α] {P : Set α}
    {H S' : Set R2}
    {f : α → R2 → ℝ} (hf : Evolution.SmoothFam P H f) {c : α → R2} (hc : ContinuousOn c P)
    (hin : ∀ p ∈ P, ∀ x ∈ S', x + c p ∈ H) :
    Evolution.SmoothFam P S' (fun p x ↦ f p (x + c p)) := by
  refine ⟨fun p hp ↦ (hf.smooth p hp).comp (contDiff_id.add contDiff_const).contDiffOn
      (fun x hx ↦ hin p hp x hx),
    fun w ↦ ?_⟩
  have : (fun q : α × R2 ↦ iteratedPartialDeriv w (fun x ↦ f q.1 (x + c q.1)) q.2) =
      fun q ↦ iteratedPartialDeriv w (f q.1) (q.2 + c q.1) := by
    funext q; rw [tower_layers_reg_aux_iter_translate]
  rw [this]
  have hg : ContinuousOn (fun q : α × R2 ↦ (q.1, q.2 + c q.1)) (P ×ˢ S') :=
    continuousOn_fst.prodMk (continuousOn_snd.add (hc.comp continuousOn_fst fun q hq ↦ hq.1))
  exact (hf.joint w).comp hg (fun q hq ↦ ⟨hq.1, hin q.1 hq.1 q.2 hq.2⟩)

/-- A function `η(|y|)` with `η` smooth and constant near 0 is smooth. -/
private theorem tower_layers_reg_aux_radial {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) {δ : ℝ} (hδ : 0 < δ)
    (h1 : ∀ s, s ≤ δ → η s = η 0) : ContDiff ℝ ∞ (fun y : R2 ↦ η ‖y‖) := by
  refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
  by_cases hy : y = 0
  · subst hy
    have hev : (fun y : R2 ↦ η ‖y‖) =ᶠ[𝓝 (0 : R2)] fun _ ↦ η 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : R2) hδ] with y hy
      exact h1 ‖y‖ (le_of_lt (mem_ball_zero_iff.mp hy))
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact hη.contDiffAt.comp y (contDiffAt_norm ℝ hy)

/-- The steering profile `η(|y|) |y|² / 2` and the base swirl are smooth, and the profile vanishes
outside the core. -/
theorem tower_layers_reg_aux_steerProf :
    ContDiff ℝ ∞ (fun y : R2 ↦ F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2) ∧
    ContDiff ℝ ∞ (fun y : R2 ↦ F.rbase.GamBar y) ∧
    ∀ y : R2, g.R₀ < ‖y‖ → F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2 = 0 := by
  have hR := g.R₀_pos
  have hηn : ContDiff ℝ ∞ (fun y : R2 ↦ F.rbase.η ‖y‖) :=
    tower_layers_reg_aux_radial F.rbase.η_smooth (half_pos hR) fun s hs ↦ by
      rw [F.rbase.η_one s hs, F.rbase.η_one 0 (by positivity)]
  have hsq : ContDiff ℝ ∞ (fun y : R2 ↦ ‖y‖ ^ 2) := (contDiff_norm_sq ℝ).comp contDiff_id
  refine ⟨(hηn.mul hsq).div_const _, ?_, fun y hy ↦ ?_⟩
  · change ContDiff ℝ ∞ (fun y : R2 ↦ F.rbase.Gbar0 * F.rbase.η ‖y‖)
    exact contDiff_const.mul hηn
  · rw [F.rbase.η_zero ‖y‖ hy.le, zero_mul, zero_div]

/-- A `C^n` bound on `H` bounds the translate on any set mapped into `H`. -/
theorem tower_layers_reg_aux_cnormOn_translate {H S : Set R2} {φ : R2 → ℝ} {n : ℕ}
    {b : ℝ} (hb : 0 ≤ b)
    (hφ : Analysis.cnormOn H n φ ≤ ENNReal.ofReal b) {c : R2} (hS : ∀ x ∈ S, x + c ∈ H) :
    Analysis.cnormOn S n (fun x ↦ φ (x + c)) ≤ ENNReal.ofReal b := by
  refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
  rw [tower_layers_reg_aux_iter_translate]
  exact Evolution.abs_iterPartial_le_of_cnormOn hb hφ w hw _ (hS x hx)

/-- Translation does not change `C^n` bounds. -/
theorem tower_layers_reg_aux_cnorm_translate {φ : R2 → ℝ} {n : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hφ : Analysis.cnorm n φ ≤ ENNReal.ofReal b) (c : R2) : Analysis.cnorm n (fun x ↦ φ (x + c)) ≤
      ENNReal.ofReal b := by
  rw [← Analysis.cnormOn_univ] at hφ ⊢
  exact tower_layers_reg_aux_cnormOn_translate hb hφ (fun _ _ ↦ Set.mem_univ _)

/-- The base layer is bounded in `C^Mx` along paths with bounded base data. -/
theorem tower_layers_reg_aux_rbase (R : ℝ) (Mx : ℕ) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (T' : ℝ) (Z : ℝ → E F), ContinuousOn Z (Icc 0 T') →
      (∀ s ∈ Icc 0 T', |ψOf F Z s| ≤ R ∧ |Om0Of F Z s| ≤ R ∧ |cOf F Z s| ≤ R ∧
        g.NodeOK (xcOf F Z s) ∧
        g.NodeOK (nodeOf F Z ⟨0, by omega⟩ s)) →
      Evolution.SmoothFam (Icc 0 T') univ (baseLF F Pr Z).Gam ∧
      Evolution.SmoothFam (Icc 0 T') univ (baseLF F Pr Z).om ∧
      (∀ q : Fin 2, Evolution.SmoothFam (Icc 0 T') univ (fun t y ↦
        (baseLF F Pr Z).v t (y - nodeOf F Z ⟨0, by omega⟩ t) q)) ∧
      ∀ t ∈ Icc 0 T',
        Analysis.cnorm Mx ((baseLF F Pr Z).Gam t) ≤ ENNReal.ofReal Cb ∧
        Analysis.cnorm Mx ((baseLF F Pr Z).om t) ≤ ENNReal.ofReal Cb ∧
        ∀ q : Fin 2, Analysis.cnorm Mx (fun y ↦
          (baseLF F Pr Z).v t (y - nodeOf F Z ⟨0, by omega⟩ t) q) ≤ ENNReal.ofReal Cb := by
  set K : Set (ℝ × ℝ × ℝ × R2) :=
    Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-R) R ×ˢ Metric.closedBall (0 : R2) (g.R₀ / 2)
  have hKc : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _)))
  obtain ⟨hGf, hGz⟩ := tower_layers_reg_aux_rbGamY F Pr (g := g) K
  obtain ⟨hOf', hOz⟩ := tower_layers_reg_aux_rbOmY F Pr (g := g)
  have hOf := hOf'.mono (Set.subset_univ K) subset_rfl
  have hVf := fun q ↦ (tower_layers_reg_aux_rbVY F Pr (g := g) q).1.mono
      (Set.subset_univ K) subset_rfl
  have hVz := fun q ↦ (tower_layers_reg_aux_rbVY F Pr (g := g) q).2
  have hρ1 : F.rbase.ell0 < F.rbase.ell0 + 1 := lt_add_one _
  have hcl : IsCompact (closure (Metric.ball (0 : R2) (F.rbase.ell0 + 1))) :=
    (isCompact_closedBall 0 (F.rbase.ell0 + 1)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  obtain ⟨bG, hbG0, hbG⟩ := hGf.smoothFam.exists_cnormOn_le hKc hcl (Set.subset_univ _) Mx
  obtain ⟨bO, _, hbO⟩ := hOf.smoothFam.exists_cnormOn_le hKc hcl (Set.subset_univ _) Mx
  obtain ⟨b0, _, hb0⟩ := (hVf 0).smoothFam.exists_cnormOn_le hKc hcl (Set.subset_univ _) Mx
  obtain ⟨b1, _, hb1⟩ := (hVf 1).smoothFam.exists_cnormOn_le hKc hcl (Set.subset_univ _) Mx
  refine ⟨max (max bG bO) (max b0 b1),
      le_max_of_le_left (le_max_of_le_left hbG0), fun T' Z hZ hR ↦ ?_⟩
  set θZ : ℝ → ℝ × ℝ × ℝ × R2 := fun s ↦ (ψOf F Z s, Om0Of F Z s, cOf F Z s, xcOf F Z s)
  set x0 : ℝ → R2 := fun s ↦ nodeOf F Z ⟨0, by omega⟩ s
  have hθc : ContinuousOn θZ (Icc 0 T') := by
    refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ ?_))
    · exact continuous_fst.comp_continuousOn hZ
    · exact (continuous_fst.comp continuous_snd).comp_continuousOn hZ
    · exact (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hZ
    · exact (continuous_fst.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).comp_continuousOn hZ
  have hx0c : ContinuousOn x0 (Icc 0 T') :=
    ((continuous_apply _).comp
      (continuous_fst.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))).comp_continuousOn hZ
  have hθK : Set.MapsTo θZ (Icc 0 T') K := by
    intro s hs
    obtain ⟨h1, h2, h3, h4, -⟩ := hR s hs
    exact ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3,
        by rw [Metric.mem_closedBall, dist_zero_right]; exact h4⟩
  have eG : (baseLF F Pr Z).Gam = fun s x ↦ (fun θ y ↦
      F.base.Theta0 * Real.sin (F.base.N0 * (inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1)) *
        Pr.f (F.rbase.ell0⁻¹ • y)) (θZ s) (x + x0 s) := by
    funext s x
    change F.base.Theta0 * Real.sin
        (F.base.N0 * (inner ℝ (frameE2 (ψOf F Z s))
          (nodeOf F Z ⟨0, by omega⟩ s + x - xcOf F Z s) + cOf F Z s)) *
      Pr.f (F.rbase.ell0⁻¹ • (nodeOf F Z ⟨0, by omega⟩ s + x)) = _
    rw [add_comm (nodeOf F Z ⟨0, by omega⟩ s) x]
  have eO : (baseLF F Pr Z).om = fun s x ↦ (fun θ y ↦
      -(g.rad y)⁻¹ * opL g (fun y ↦
        F.rbase.Psi0 F.base Pr.f θ.2.1 (fun y ↦ inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) y) y)
        (θZ s) (x + x0 s) := by
    funext s x
    change -(g.rad (nodeOf F Z ⟨0, by omega⟩ s + x))⁻¹ * opL g (fun y ↦
        F.rbase.Psi0 F.base Pr.f (Om0Of F Z s)
      (fun y ↦ inner ℝ (frameE2 (ψOf F Z s)) (y - xcOf F Z s) + cOf F Z s) y) (nodeOf F Z
        ⟨0, by omega⟩ s + x) = _
    rw [add_comm (nodeOf F Z ⟨0, by omega⟩ s) x]
  have eV : ∀ q : Fin 2, (fun s y ↦ (baseLF F Pr Z).v s (y - nodeOf F Z ⟨0, by omega⟩ s) q) =
      fun s y ↦ (fun θ y ↦
      vOfPsi g (fun y ↦ F.rbase.Psi0 F.base Pr.f θ.2.1 (fun y ↦
        inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) y) y q) (θZ s) y := by
    intro q; funext s y
    change vOfPsi g (fun y ↦ F.rbase.Psi0 F.base Pr.f (Om0Of F Z s) (fun y ↦
        inner ℝ (frameE2 (ψOf F Z s)) (y - xcOf F Z s) + cOf F Z s) y)
      (nodeOf F Z ⟨0, by omega⟩ s + (y - nodeOf F Z ⟨0, by omega⟩ s)) q = _
    rw [add_sub_cancel]
  have hGs := (hGf.smoothFam.comp_param θZ hθc hθK)
  have hOs := (hOf.smoothFam.comp_param θZ hθc hθK)
  refine ⟨?_, ?_, fun q ↦ ?_, fun t ht ↦ ?_⟩
  · rw [eG]; exact tower_layers_reg_aux_famTranslate hGs hx0c
  · rw [eO]; exact tower_layers_reg_aux_famTranslate hOs hx0c
  · rw [eV q]; exact (hVf q).smoothFam.comp_param θZ hθc hθK
  have hθt := hθK ht
  refine ⟨?_, ?_, fun q ↦ ?_⟩
  · have hb :
        Analysis.cnorm Mx ((fun θ y ↦
          F.base.Theta0 * Real.sin (F.base.N0 * (inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1)) *
        Pr.f (F.rbase.ell0⁻¹ • y)) (θZ t)) ≤ ENNReal.ofReal (max (max bG bO) (max b0 b1)) := by
      rw [Evolution.cnorm_eq_cnormOn_ball_of_vanish hρ1 (hGz (θZ t)) Mx]
      exact (hbG _ hθt).trans (ENNReal.ofReal_le_ofReal (le_max_of_le_left (le_max_left _ _)))
    have :=
      tower_layers_reg_aux_cnorm_translate (le_max_of_le_left (le_max_of_le_left hbG0)) hb (x0 t)
    rw [eG]; exact this
  · have hb :
        Analysis.cnorm Mx ((fun θ y ↦ -(g.rad y)⁻¹ * opL g (fun y ↦ F.rbase.Psi0 F.base Pr.f θ.2.1
        (fun y ↦ inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) y) y) (θZ t)) ≤
          ENNReal.ofReal (max (max bG bO) (max b0 b1)) := by
      rw [Evolution.cnorm_eq_cnormOn_ball_of_vanish hρ1 (hOz (θZ t)) Mx]
      exact (hbO _ hθt).trans (ENNReal.ofReal_le_ofReal (le_max_of_le_left (le_max_right _ _)))
    have :=
      tower_layers_reg_aux_cnorm_translate (le_max_of_le_left (le_max_of_le_left hbG0)) hb (x0 t)
    rw [eO]; exact this
  · rw [show (fun y ↦ (baseLF F Pr Z).v t (y - nodeOf F Z ⟨0, by omega⟩ t) q) =
      (fun s y ↦ (baseLF F Pr Z).v s (y - nodeOf F Z ⟨0, by omega⟩ s) q) t from rfl, eV q]
    simp only
    rw [Evolution.cnorm_eq_cnormOn_ball_of_vanish hρ1 (hVz q (θZ t)) Mx]
    fin_cases q
    · exact (hb0 _ hθt).trans (ENNReal.ofReal_le_ofReal (le_max_of_le_right (le_max_left _ _)))
    · exact (hb1 _ hθt).trans (ENNReal.ofReal_le_ofReal (le_max_of_le_right (le_max_right _ _)))

/-- The stirrer velocity is a smooth family in rate and centre distance, vanishing outside the
core. -/
theorem tower_layers_reg_aux_stV (q : Fin 2) :
    Evolution.SmoothFamN ⊤ {θ : ℝ × ℝ | g.r₀ / 2 < θ.2} univ (fun θ x ↦ (vSt F θ.1 θ.2 x) q) ∧
    ∀ (θ : ℝ × ℝ) (x : R2), g.R₀ < ‖x‖ → (vSt F θ.1 θ.2 x) q = 0 := by
  set P1 : Set (ℝ × ℝ) := {θ | g.r₀ / 2 < θ.2}
  obtain ⟨hprof, -, _⟩ := tower_layers_reg_aux_steerProf F (g := g)
  set Φ : (ℝ × ℝ) → R2 → ℝ := fun θ y ↦ -(θ.1 * θ.2 * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2) with hΦ
  have hΦfam : Evolution.SmoothFamN ⊤ P1 univ Φ := by
    have hc : ContDiff ℝ ∞ (fun θ : ℝ × ℝ ↦ -(θ.1 * θ.2)) := (contDiff_fst.mul contDiff_snd).neg
    have h := Evolution.smoothFamN_mul isOpen_univ (Evolution.smoothFamN_const univ hc.contDiffOn)
        (Evolution.smoothFamN_fixed P1 univ hprof)
    refine (show Φ = fun θ y ↦ -(θ.1 * θ.2) * (F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2) from ?_) ▸ h
    funext θ y; simp only [hΦ]; ring
  have hΦz : ∀ (θ : ℝ × ℝ) (x : R2), g.R₀ < ‖x‖ → Φ θ x = 0 := by grind
  have hpdz : ∀ (θ : ℝ × ℝ) (j : Fin 2) (x : R2), g.R₀ < ‖x‖ → ∂[j] (Φ θ) x = 0 := fun θ j ↦
    tower_layers_reg_aux_pd_zero (hΦz θ) j
  have hpg0 : ∀ (ψ : R2 → ℝ) (x : R2), perpGrad ψ x 0 = -∂[1] ψ x := fun ψ x ↦ by
    have : perpGrad ψ x 0 = -(pd 1 ψ x) := by simp [perpGrad, e]
    rw [this]; rfl
  have hpg1 : ∀ (ψ : R2 → ℝ) (x : R2), perpGrad ψ x 1 = ∂[0] ψ x := fun ψ x ↦ by
    have : perpGrad ψ x 1 = pd 0 ψ x := by simp [perpGrad, e]
    exact this
  have hcomp : ∀ (θ : ℝ × ℝ) (x : R2), (vSt F θ.1 θ.2 x) q =
      (θ.2 + x 1)⁻¹ * (if q = 0 then ∂[1] (Φ θ) x else -∂[0] (Φ θ) x) := by
    intro θ x
    change (-((θ.2 + x 1)⁻¹ • perpGrad (Φ θ) x)) q = _
    rw [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases q
    · simp [hpg0]
    · simp [hpg1]
  have hz : ∀ (θ : ℝ × ℝ) (x : R2), g.R₀ < ‖x‖ → (vSt F θ.1 θ.2 x) q = 0 := by
    intro θ x hx; rw [hcomp]; split_ifs <;> simp [hpdz θ _ x hx]
  refine ⟨?_, hz⟩
  have hρ : g.R₀ < g.r₀ / 2 := by linarith [g.R₀_le, g.r₀_pos]
  refine Evolution.smoothFamN_univ_of_vanish hρ ?_ (fun θ _ x hx ↦ hz θ x hx)
  rw [show (fun θ x ↦ (vSt F θ.1 θ.2 x) q) = fun θ x ↦
      (θ.2 + x 1)⁻¹ * (if q = 0 then ∂[1] (Φ θ) x else -∂[0] (Φ θ) x) from
    funext fun θ ↦ funext fun x ↦ hcomp θ x]
  have hW : Evolution.SmoothFamN ⊤ P1 (Metric.ball (0 : R2) (g.r₀ / 2))
      (fun θ x ↦ (θ.2 + x 1)⁻¹) := by
    have hden : Evolution.SmoothFamN ⊤ P1 (Metric.ball (0 : R2) (g.r₀ / 2)) (fun θ x ↦ θ.2 + x 1) :=
      Evolution.smoothFamN_add Metric.isOpen_ball
        (Evolution.smoothFamN_const _ contDiff_snd.contDiffOn)
        (Evolution.smoothFamN_fixed _ _ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff)
    have hne : ∀ θ ∈ P1, ∀ x ∈ Metric.ball (0 : R2) (g.r₀ / 2), θ.2 + x 1 ≠ 0 := by
      intro θ hθ x hx
      have h2 : |x 1| ≤ ‖x‖ := abs_apply_le_norm _ 1
      have hθ' : g.r₀ / 2 < θ.2 := hθ
      rw [Metric.mem_ball, dist_zero_right] at hx
      have := (abs_le.mp h2).1
      linarith
    have h := Evolution.smoothFamN_div Metric.isOpen_ball
        (Evolution.smoothFamN_const _ contDiffOn_const) hden hne
        (f := fun _ _ ↦ (1 : ℝ))
    refine (show (fun (θ : ℝ × ℝ) (x : R2) ↦ (θ.2 + x 1)⁻¹) = fun θ x ↦
        (1 : ℝ) / (θ.2 + x 1) from ?_) ▸ h
    funext θ x; rw [one_div]
  have hin : Evolution.SmoothFamN ⊤ P1 (Metric.ball (0 : R2) (g.r₀ / 2))
      (fun θ x ↦ if q = 0 then ∂[1] (Φ θ) x else -∂[0] (Φ θ) x) := by
    split_ifs
    · exact (smoothFamN_localOp_aux_pd isOpen_univ hΦfam 1).mono subset_rfl (Set.subset_univ _)
    · have h0 := (smoothFamN_localOp_aux_pd isOpen_univ hΦfam 0).mono (subset_rfl)
          (Set.subset_univ (Metric.ball (0 : R2) (g.r₀ / 2)))
      have :=
        Evolution.smoothFamN_mul Metric.isOpen_ball
            (Evolution.smoothFamN_const _ (contDiffOn_const (c := (-1 : ℝ)))) h0
      refine (show (fun (θ : ℝ × ℝ) (x : R2) ↦ -∂[0] (Φ θ) x) =
        fun θ x ↦ (-1 : ℝ) * ∂[0] (Φ θ) x from ?_) ▸ this
      funext θ x; ring
  exact Evolution.smoothFamN_mul Metric.isOpen_ball hW hin

/-- The stirrer vorticity is a smooth family, vanishing outside the core. -/
theorem tower_layers_reg_aux_stOm :
    Evolution.SmoothFamN ⊤ {θ : ℝ × ℝ | g.r₀ / 2 < θ.2} univ (fun θ x ↦ omSt F θ.1 θ.2 x) ∧
    ∀ (θ : ℝ × ℝ) (x : R2), g.R₀ < ‖x‖ → omSt F θ.1 θ.2 x = 0 := by
  obtain ⟨h0, hz0⟩ := tower_layers_reg_aux_stV F (g := g) 0
  obtain ⟨h1, hz1⟩ := tower_layers_reg_aux_stV F (g := g) 1
  have hfun : (fun (θ : ℝ × ℝ) (x : R2) ↦ omSt F θ.1 θ.2 x) =
      fun θ x ↦ ∂[0] (fun y ↦ vSt F θ.1 θ.2 y 1) x - ∂[1] (fun y ↦ vSt F θ.1 θ.2 y 0) x := rfl
  rw [hfun]
  refine ⟨Evolution.smoothFamN_sub isOpen_univ (smoothFamN_localOp_aux_pd isOpen_univ h1 0)
      (smoothFamN_localOp_aux_pd isOpen_univ h0 1),
    fun θ x hx ↦ ?_⟩
  change ∂[0] (fun y ↦ vSt F θ.1 θ.2 y 1) x - ∂[1] (fun y ↦ vSt F θ.1 θ.2 y 0) x = 0
  rw [tower_layers_reg_aux_pd_zero (hz1 θ) 0 x hx,
      tower_layers_reg_aux_pd_zero (hz0 θ) 1 x hx, sub_zero]

/-- Partials of a smooth family along a continuous path are continuous. -/
theorem tower_layers_reg_aux_evalPath {I : Set ℝ} {H : Set R2} {f : ℝ → R2 → ℝ}
    (hf : Evolution.SmoothFam I H f)
    {x : ℝ → R2} (hx : ContinuousOn x I) (hxH : ∀ t ∈ I, x t ∈ H) (w : List (Fin 2)) :
    ContinuousOn (fun t ↦ iteratedPartialDeriv w (f t) (x t)) I :=
  (hf.joint w).comp (continuousOn_id.prodMk hx) fun t ht ↦ ⟨ht, hxH t ht⟩

/-- The derivative along a path is continuous and bounded by `4 b` when the first partials are
bounded by `b`. -/
theorem tower_layers_reg_aux_fderivPath {I : Set ℝ} {H : Set R2} (hH : IsOpen H)
    (v : ℝ → R2 → R2)
    (hv : ∀ q : Fin 2, Evolution.SmoothFam I H (fun t y ↦ v t y q)) {x : ℝ → R2}
    (hx : ContinuousOn x I)
    (hxH : ∀ t ∈ I, x t ∈ H) :
    ContinuousOn (fun t ↦ fderiv ℝ (v t) (x t)) I ∧
    ∀ t ∈ I, ∀ b : ℝ, (∀ q j : Fin 2, |iteratedPartialDeriv [j] (fun y ↦ v t y q) (x t)| ≤ b) →
      ‖fderiv ℝ (v t) (x t)‖ ≤ 4 * b := by
  have hdiff : ∀ t ∈ I, DifferentiableAt ℝ (v t) (x t) := fun t ht ↦
    ((contDiffOn_euclidean.2 fun q ↦ (hv q).smooth t ht).contDiffAt
      (hH.mem_nhds (hxH t ht))).differentiableAt (by simp)
  have hentry : ∀ t ∈ I, ∀ j q : Fin 2, fderiv ℝ (v t) (x t) (e j) q =
      iteratedPartialDeriv [j] (fun y ↦ v t y q) (x t) := by
    intro t ht j q
    have hc :=
      ((EuclideanSpace.proj (𝕜 := ℝ) q).hasFDerivAt.comp (x t) (hdiff t ht).hasFDerivAt).fderiv
    change _ = fderiv ℝ (fun y ↦ v t y q) (x t) (e j)
    have e1 : (fun y ↦ v t y q) = (EuclideanSpace.proj q) ∘ v t := rfl
    rw [e1, hc]; rfl
  have hv2 : ∀ w : R2, w = (w 0) • e 0 + (w 1) • e 1 := fun w ↦ by ext i; fin_cases i <;> simp [e]
  constructor
  · refine continuousOn_clm_apply.2 fun y ↦ ?_
    have hexp : ∀ t ∈ I, fderiv ℝ (v t) (x t) y =
        ∑ j : Fin 2, ∑ q : Fin 2,
          (y j * iteratedPartialDeriv [j] (fun y ↦ v t y q) (x t)) • e q := by
      intro t ht
      conv_lhs => rw [hv2 y]
      rw [map_add, map_smul, map_smul, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      rw [hv2 (fderiv ℝ (v t) (x t) (e 0)), hv2 (fderiv ℝ (v t) (x t) (e 1))]
      simp only [hentry t ht, smul_add, smul_smul]
    refine ContinuousOn.congr ?_ hexp
    refine continuousOn_finsetSum _ fun j _ ↦ continuousOn_finsetSum _ fun q _ ↦ ?_
    exact (continuousOn_const.mul (tower_layers_reg_aux_evalPath (hv q) hx hxH [j])).smul
        continuousOn_const
  · intro t ht b hb
    have hcol : ∀ j : Fin 2, ‖fderiv ℝ (v t) (x t) (e j)‖ ≤ 2 * b := by
      intro j
      rw [hv2 (fderiv ℝ (v t) (x t) (e j))]
      refine (BoussinesqBlowup.norm_smul_e_add_smul_e_le _ _).trans ?_
      rw [hentry t ht j 0, hentry t ht j 1]
      linarith [hb 0 j, hb 1 j]
    refine (Layer.opNorm_le_norm_apply_e_add _).trans ?_
    linarith [hcol 0, hcol 1]

/-- Layer 0 is the base layer. -/
theorem tower_layers_reg_aux_fieldOf_zero (Z : ℝ → E F) (υ : ℝ → ℝ) :
    fieldOf F Kop Pr κc ops Z υ 0 = baseLF F Pr Z := by rfl

/-- Layer `n + 1` is the recipe on its background and data. -/
theorem tower_layers_reg_aux_fieldOf_succ (Z : ℝ → E F) (υ : ℝ → ℝ) (n : ℕ) (hn : n < F.k + 1) :
    fieldOf F Kop Pr κc ops Z υ (n + 1) =
      ⟨ops.Gam (F.P (n + 1)) (bg F Kop Pr κc ops Z υ (n + 1)) (kinOf F Z ⟨n, hn⟩) (F.Nof n),
       ops.om (F.P (n + 1)) (bg F Kop Pr κc ops Z υ (n + 1)) (kinOf F Z ⟨n, hn⟩) (F.Nof n),
       fun s x ↦ KN Kop (nodeN F Z (n + 1) s)
         (ops.om (F.P (n + 1)) (bg F Kop Pr κc ops Z υ (n + 1)) (kinOf F Z ⟨n, hn⟩) (F.Nof n) s)
           x⟩ := by
  have hlt : n + 1 - 1 < F.k + 1 := by omega
  change layerLF F Kop Pr κc ops Z υ (n + 1) (fieldsUpTo F Kop Pr κc ops Z υ (n + 1)) = _
  unfold layerLF
  rw [ite_eq_right (Nat.succ_ne_zero n), dite_eq_left hlt]
  rfl

end Evolution
end Ring
end EulerBlowup
