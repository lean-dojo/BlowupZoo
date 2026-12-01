/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.Protocol
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.ContDiff.WithLp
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
# Smoothness of the stage fields

We show that the stage fields are smooth on the open set `Uopen` of admissible states, where every
flow map has determinant above `detLo`, every covector is longer than `lenLo` and the covectors of
the two newest layers have vertical component above `z2Lo`. The matrix operations (`cotrans`,
`unitVec`, `perp`, `outer`, `comp`) are smooth where defined, so are the readings `zeta`, `ehat`,
`Gbelow`, `Dbelow`, `acoef`, `bcoef` and the feedback, and hence `fieldWith`, the growth and hold
fields, the control and the full stage field (`contDiffOn_field`).

In `Protocol.StageSetup` we show that the stage field is affine in the kick strength with the smooth
coefficient `slopeField` (`fieldAt_affine`, `affine_fieldAt`), and that it agrees with the growth
field before `ta` and with the field without kick before `t1`. These are the smoothness, affinity
and agreement leaves of the stage schema, derived from `RegularInputs`.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff
open BoussinesqBlowup

namespace AffineCore

namespace Mat2

/-- The matrix with entries `a, b, c, d` sends `v` to `v 0 (a e0 + c e1) + v 1 (b e0 + d e1)`. -/
private theorem ofEntries_apply_eq (a b c d : ℝ) (v : R2) :
    ofEntries a b c d v = (v 0) • (a • e 0 + c • e 1) + (v 1) • (b • e 0 + d • e 1) := by rfl

/-- Each entry of a 2 by 2 matrix is a smooth function of the matrix. -/
@[fun_prop]
theorem contDiff_entry (a b : Fin 2) : ContDiff ℝ ∞ (fun M : Mat2 ↦ entry M a b) := by
  unfold entry
  fun_prop

/-- The determinant is smooth. -/
@[fun_prop]
private theorem contDiff_det : ContDiff ℝ ∞ (fun M : Mat2 ↦ det M) := by
  unfold det
  fun_prop

/-- The transposed adjugate, applied to a vector, is smooth in the matrix and the vector. -/
@[fun_prop]
private theorem contDiff_adjT :
    ContDiff ℝ ∞ (fun q : Mat2 × R2 ↦
      ofEntries (entry q.1 1 1) (-(entry q.1 1 0)) (-(entry q.1 0 1)) (entry q.1 0 0) q.2) := by
  simp only [ofEntries_apply_eq]
  fun_prop

/-- The inverse transpose `cotrans M v = M^{-T} v` is smooth where `det M ≠ 0`. -/
private theorem contDiffOn_cotrans :
    ContDiffOn ℝ ∞ (fun q : Mat2 × R2 ↦ cotrans q.1 q.2) {q | det q.1 ≠ 0} := by
  unfold cotrans
  simp only [FunLike.coe_smul, Pi.smul_apply]
  have h1 : ContDiffOn ℝ ∞ (fun q : Mat2 × R2 ↦ (det q.1)⁻¹) {q | det q.1 ≠ 0} :=
    ((contDiff_det.comp contDiff_fst).contDiffOn).inv (fun q hq ↦ hq)
  exact h1.smul contDiff_adjT.contDiffOn

/-- The rotation `perp` by a quarter turn is smooth. -/
@[fun_prop]
theorem contDiff_perp : ContDiff ℝ ∞ (fun v : R2 ↦ perp v) := by
  unfold perp
  fun_prop

/-- Normalisation `v / ‖v‖` is smooth away from `0`. -/
theorem contDiffOn_unitVec : ContDiffOn ℝ ∞ (fun v : R2 ↦ unitVec v) {v | v ≠ 0} := by
  unfold unitVec
  have h1 : ContDiffOn ℝ ∞ (fun v : R2 ↦ ‖v‖) {v | v ≠ 0} :=
    (contDiffOn_id (𝕜 := ℝ)).norm ℝ (fun v hv ↦ hv)
  have h2 : ContDiffOn ℝ ∞ (fun v : R2 ↦ 1 / ‖v‖) {v | v ≠ 0} :=
    contDiffOn_const.div h1 (fun v hv ↦ norm_ne_zero_iff.2 hv)
  exact h2.smul contDiffOn_id

/-- The unit vector `unitAt φ` is smooth in the angle. -/
@[fun_prop]
theorem contDiff_unitAt : ContDiff ℝ ∞ (fun φ : ℝ ↦ unitAt φ) := by
  unfold unitAt
  fun_prop

/-- The outer product of two vectors is smooth. -/
@[fun_prop]
theorem contDiff_outer : ContDiff ℝ ∞ (fun q : R2 × R2 ↦ outer q.1 q.2) := by
  unfold outer
  exact ((innerSL ℝ).contDiff.comp contDiff_snd).smulRight contDiff_fst

/-- The determinant is continuous. -/
theorem continuous_det : Continuous (fun M : Mat2 ↦ det M) := contDiff_det.continuous

/-- The inverse transpose is continuous where `det M ≠ 0`. -/
theorem continuousOn_cotrans :
    ContinuousOn (fun q : Mat2 × R2 ↦ cotrans q.1 q.2) {q | det q.1 ≠ 0} :=
  contDiffOn_cotrans.continuousOn

end Mat2

end AffineCore

section Compositional

/-- Composition rule: `perp ∘ f` is smooth where `f` is. -/
theorem ContDiffOn.mat2_perp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {f : X → R2} (hf : ContDiffOn ℝ ∞ f s) :
      ContDiffOn ℝ ∞ (fun x ↦ AffineCore.Mat2.perp (f x)) s := by
  fun_prop

/-- Composition rule: the outer product of two smooth maps is smooth. -/
theorem ContDiffOn.mat2_outer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {f g : X → R2} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x ↦ AffineCore.Mat2.outer (f x) (g x)) s := by fun_prop

/-- Composition rule: the normalisation of a smooth nowhere zero map is smooth. -/
theorem ContDiffOn.mat2_unitVec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {f : X → R2} (hf : ContDiffOn ℝ ∞ f s) (h0 : ∀ x ∈ s, f x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x ↦ AffineCore.Mat2.unitVec (f x)) s := by
  have h := AffineCore.Mat2.contDiffOn_unitVec.comp hf (fun x hx ↦ h0 x hx)
  simp only [Function.comp_def] at h
  exact h

/-- Composition rule: `cotrans (f x) (g x)` is smooth where `f` and `g` are and `det (f x) ≠ 0`. -/
theorem ContDiffOn.mat2_cotrans {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {f : X → AffineCore.Mat2} {g : X → R2} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (h0 : ∀ x ∈ s, AffineCore.Mat2.det (f x) ≠ 0) :
      ContDiffOn ℝ ∞ (fun x ↦ AffineCore.Mat2.cotrans (f x) (g x)) s := by
  have h := AffineCore.Mat2.contDiffOn_cotrans.comp (hf.prodMk hg) (fun x hx ↦ h0 x hx)
  simp only [Function.comp_def] at h
  exact h

/-- Composition rule: each coordinate of a smooth map to `R2` is smooth. -/
theorem ContDiffOn.r2_coord {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {f : X → R2} (hf : ContDiffOn ℝ ∞ f s) (a : Fin 2) : ContDiffOn ℝ ∞ (fun x ↦ (f x) a) s := by
  fun_prop

/-- Composition rule: the product of two smooth matrix-valued maps is smooth. -/
private theorem ContDiffOn.mat2_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {f g : X → AffineCore.Mat2} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x ↦ (f x).comp (g x)) s :=
  hf.clm_comp hg

end Compositional

namespace AffineCore

namespace StageField.Thresholds

/-- The three thresholds of the admissible set are nonnegative. -/
structure Nonneg (th : StageField.Thresholds) : Prop where
  /-- The determinant threshold is nonnegative. -/
  det : 0 ≤ th.detLo
  /-- The covector length threshold is nonnegative. -/
  len : 0 ≤ th.lenLo
  /-- The vertical component threshold is nonnegative. -/
  z2 : 0 ≤ th.z2Lo

end StageField.Thresholds

namespace Regularity

/-- The domain of the stage fields in time and state: all times and the admissible states. -/
@[expose] def W {m : ℕ} (P : Planting m) (th : StageField.Thresholds) : Set (ℝ × StageState m) :=
  (univ : Set ℝ) ×ˢ StageField.Uopen th P

/-- A time and state lie in `W` exactly when the state is admissible. -/
theorem mem_W {m : ℕ} {P : Planting m} {th : StageField.Thresholds} {p : ℝ × StageState m} :
    p ∈ W P th ↔ p.2 ∈ StageField.Uopen th P := by
  simp [W]

/-- With nonnegative thresholds, every flow map of an admissible state is invertible. -/
theorem det_ne {m : ℕ} {P : Planting m} {th : StageField.Thresholds} (hth : th.Nonneg)
    {p : ℝ × StageState m} (hp : p ∈ W P th) (i : Fin m) :
    Mat2.det (p.2.M i) ≠ 0 := by
  have := ((mem_W.1 hp) i).1
  exact (hth.det.trans_lt this).ne'

/-- With nonnegative thresholds, every covector of an admissible state is nonzero. -/
theorem zeta_ne {m : ℕ} {P : Planting m} {th : StageField.Thresholds} (hth : th.Nonneg)
    {p : ℝ × StageState m} (hp : p ∈ W P th) (i : Fin m) :
    Readings.zeta P p.2 i ≠ 0 := by
  have := ((mem_W.1 hp) i).2.1
  exact norm_pos_iff.1 (hth.len.trans_lt this)

/-- With nonnegative thresholds, the covectors of the two newest layers of an admissible state have
nonzero vertical component. -/
private theorem zeta2_ne {m : ℕ} {P : Planting m} {th : StageField.Thresholds} (hth : th.Nonneg)
    {p : ℝ × StageState m} (hp : p ∈ W P th) (i : Fin m)
    (hi : m ≤ i.val + 2) : (Readings.zeta P p.2 i) 1 ≠ 0 := by
  have := ((mem_W.1 hp) i).2.2 hi
  exact (hth.z2.trans_lt this).ne'

/-- The angle coordinate of the state is smooth. -/
@[fun_prop]
theorem contDiff_psi {m : ℕ} : ContDiff ℝ ∞ (fun p : ℝ × StageState m ↦ p.2.psi) := by
  unfold StageState.psi; fun_prop

/-- The flow map of each layer is a smooth coordinate of the state. -/
@[fun_prop]
theorem contDiff_M {m : ℕ} (i : Fin m) : ContDiff ℝ ∞ (fun p : ℝ × StageState m ↦ p.2.M i) := by
  unfold StageState.M Layer.M; fun_prop

/-- The temperature amplitude of each layer is a smooth coordinate of the state. -/
@[fun_prop]
theorem contDiff_Theta {m : ℕ} (i : Fin m) :
    ContDiff ℝ ∞ (fun p : ℝ × StageState m ↦ p.2.Theta i) := by
  unfold StageState.Theta Layer.Theta; fun_prop

/-- The vorticity amplitude of each layer is a smooth coordinate of the state. -/
@[fun_prop]
theorem contDiff_Omega {m : ℕ} (i : Fin m) :
    ContDiff ℝ ∞ (fun p : ℝ × StageState m ↦ p.2.Omega i) := by
  unfold StageState.Omega Layer.Omega; fun_prop

/-- The covector of each layer is smooth on `W`. -/
theorem contDiffOn_zeta {m : ℕ} {P : Planting m} {th : StageField.Thresholds}
    (hth : th.Nonneg) (i : Fin m) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ Readings.zeta P p.2 i) (W P th) := by
  unfold Readings.zeta
  exact (contDiff_M i).contDiffOn.mat2_cotrans contDiffOn_const (fun p hp ↦ det_ne hth hp i)

/-- The length of each covector is smooth on `W`. -/
private theorem contDiffOn_zetaNorm {m : ℕ} {P : Planting m} {th : StageField.Thresholds}
    (hth : th.Nonneg) (i : Fin m) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ ‖Readings.zeta P p.2 i‖) (W P th) :=
  (contDiffOn_zeta hth i).norm ℝ (fun _ hp ↦ zeta_ne hth hp i)

/-- Each coordinate of each covector is smooth on `W`. -/
private theorem contDiffOn_zetaCoord {m : ℕ} {P : Planting m} {th : StageField.Thresholds}
    (hth : th.Nonneg) (i : Fin m) (a : Fin 2) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ (Readings.zeta P p.2 i) a) (W P th) := by
  exact (contDiffOn_zeta hth i).r2_coord a

/-- The unit covector of each layer is smooth on `W`. -/
private theorem contDiffOn_ehat {m : ℕ} {P : Planting m} {th : StageField.Thresholds}
    (hth : th.Nonneg) (i : Fin m) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ Readings.ehat P p.2 i) (W P th) := by
  unfold Readings.ehat
  exact (contDiffOn_zeta hth i).mat2_unitVec (fun p hp ↦ zeta_ne hth hp i)

/-- Each coordinate of each unit covector is smooth on `W`. -/
theorem contDiffOn_ehatCoord {m : ℕ} {P : Planting m} {th : StageField.Thresholds} (hth : th.Nonneg)
    (i : Fin m) (a : Fin 2) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ (Readings.ehat P p.2 i) a) (W P th) := by
  exact (contDiffOn_ehat hth i).r2_coord a

/-- For a smooth `eta`, the time ramp of each layer is smooth. -/
private theorem contDiff_ramp {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} (hη : ContDiff ℝ ∞ eta)
    (i : Fin m) :
    ContDiff ℝ ∞ (fun p : ℝ × StageState m ↦ Readings.ramp eta P p.1 i) := by
  unfold Readings.ramp
  exact hη.comp (by fun_prop)

/-- The direction of the base gradient is smooth in the state. -/
private theorem contDiff_baseDir {m : ℕ} :
    ContDiff ℝ ∞ (fun p : ℝ × StageState m ↦ Readings.baseDir p.2) := by
  have : (fun p : ℝ × StageState m ↦ Readings.baseDir p.2) = fun p ↦ Mat2.unitAt (-(p.2.psi)) := by
    funext p; exact Readings.baseDir_eq p.2
  rw [this]
  fun_prop

/-- The gradient `Gbelow` below each layer is smooth on `W`. -/
private theorem contDiffOn_Gbelow {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {th : StageField.Thresholds} (hth : th.Nonneg) (hη : ContDiff ℝ ∞ eta) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ Readings.Gbelow eta P p.1 p.2 j) (W P th) := by
  unfold Readings.Gbelow
  refine ContDiffOn.add ((contDiff_baseDir (m := m)).const_smul P.A0).neg.contDiffOn ?_
  refine ContDiffOn.sum (fun i _ ↦ ?_)
  by_cases h : i.val + 1 < j
  · simp only [ite_eq_left h]
    exact (((contDiff_ramp hη i).mul (contDiff_Theta i)).mul contDiff_const).contDiffOn.smul
      (contDiffOn_zeta hth i)
  · simp only [ite_eq_right h]
    exact contDiffOn_const

/-- For a smooth stirring rate `u`, the strain `Dbelow` below each layer is smooth on `W`. -/
private theorem contDiffOn_Dbelow {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {th : StageField.Thresholds} (hth : th.Nonneg) (hη : ContDiff ℝ ∞ eta) (j : ℕ)
    {u : ℝ × StageState m → ℝ} (hu : ContDiffOn ℝ ∞ u (W P th)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ Readings.Dbelow eta P p.1 p.2 (u p) j) (W P th) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ (u p) • (Mat2.rotGen : Mat2)) (W P th) :=
    hu.smul contDiffOn_const
  have hterm : ∀ i : Fin m, ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦
      (Readings.ramp eta P p.1 i * p.2.Omega i) •
        Mat2.outer (Mat2.perp (Readings.ehat P p.2 i)) (Readings.ehat P p.2 i)) (W P th) := by
    intro i
    have h2 := contDiffOn_ehat (P := P) hth i
    exact (((contDiff_ramp hη i).mul (contDiff_Omega i)).contDiffOn).smul
        (h2.mat2_perp.mat2_outer h2)
  have h4 : ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ ∑ i : Fin m,
      if i.val + 1 < j then (Readings.ramp eta P p.1 i * p.2.Omega i) •
        Mat2.outer (Mat2.perp (Readings.ehat P p.2 i)) (Readings.ehat P p.2 i) else
          0) (W P th) := by
    refine ContDiffOn.sum (fun i _ ↦ ?_)
    by_cases h : i.val + 1 < j
    · simp only [ite_eq_left h]; exact hterm i
    · simp only [ite_eq_right h]; exact contDiffOn_const
  exact h1.add h4

/-- For nonzero frequencies, the coefficient `acoef` of each layer is smooth on `W`. -/
theorem contDiffOn_acoef {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {th : StageField.Thresholds}
    (hth : th.Nonneg) (hη : ContDiff ℝ ∞ eta) (hN : ∀ i, P.Nlay i ≠ 0) (i : Fin m) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ Readings.acoef eta P p.1 p.2 i) (W P th) := by
  unfold Readings.acoef
  refine ContDiffOn.div ?_ ?_ ?_
  · exact ((Mat2.contDiff_perp.comp_contDiffOn (contDiffOn_zeta hth i)).inner ℝ
      (contDiffOn_Gbelow hth hη (i.val + 1))).neg
  · exact contDiffOn_const.mul ((contDiffOn_zetaNorm hth i).pow 2)
  · intro p hp
    exact mul_ne_zero (hN i) (pow_ne_zero 2 (norm_ne_zero_iff.2 (zeta_ne hth hp i)))

/-- The coefficient `bcoef` of each layer is smooth on `W`. -/
theorem contDiffOn_bcoef {m : ℕ} {P : Planting m} {th : StageField.Thresholds}
    (hth : th.Nonneg) (i : Fin m) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ Readings.bcoef P p.2 i) (W P th) := by
  unfold Readings.bcoef
  exact contDiffOn_const.mul (contDiffOn_zetaCoord hth i 0)

/-- The feedback rate of each of the two newest layers is smooth on `W`. -/
private theorem contDiffOn_feedbackIdx {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {th : StageField.Thresholds}
    (hth : th.Nonneg) (hη : ContDiff ℝ ∞ eta) (i : Fin m) (hi : m ≤ i.val + 2) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ Readings.feedbackIdx eta P p.1 p.2 i) (W P th) := by
  unfold Readings.feedbackIdx
  refine ContDiffOn.div ?_ (contDiffOn_zetaCoord hth i 1) (fun p hp ↦ zeta2_ne hth hp i hi)
  refine ContDiffOn.neg (ContDiffOn.sum (fun k _ ↦ ?_))
  by_cases h : k < i
  · simp only [ite_eq_left h]
    exact ((((contDiff_ramp hη k).mul (contDiff_Omega k)).contDiffOn).mul
        (contDiffOn_ehatCoord hth k 0)).mul
      ((Mat2.contDiff_perp.comp_contDiffOn (contDiffOn_ehat hth k)).inner ℝ (contDiffOn_zeta hth i))
  · simp only [ite_eq_right h]
    exact contDiffOn_const

/-- The feedback indexed by `j ≥ m - 1` is smooth on `W`. -/
theorem contDiffOn_feedback {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {th : StageField.Thresholds}
    (hth : th.Nonneg) (hη : ContDiff ℝ ∞ eta) (j : ℕ) (hj : m ≤ j + 1) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ Readings.feedback eta P p.1 p.2 j) (W P th) := by
  unfold Readings.feedback
  by_cases h : 0 < j ∧ j ≤ m
  · simp only [dite_eq_left h]
    exact contDiffOn_feedbackIdx hth hη _ (by simp; omega)
  · simp only [dite_eq_right h]
    exact contDiffOn_const

/-- The vertical component of the newest covector is smooth on `W`. -/
private theorem contDiffOn_topZeta2 {m : ℕ} {P : Planting m} {th : StageField.Thresholds}
    (hth : th.Nonneg) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ StageField.topZeta2 P p.2) (W P th) := by
  unfold StageField.topZeta2
  by_cases h : 0 < m
  · simp only [dite_eq_left h]
    exact contDiffOn_zetaCoord hth _ 1
  · simp only [dite_eq_right h]
    exact contDiffOn_const

/-- The vertical component of the newest covector is nonzero on `W`. -/
private theorem topZeta2_ne {m : ℕ} {P : Planting m} {th : StageField.Thresholds} (hth : th.Nonneg)
    {p : ℝ × StageState m} (hp : p ∈ W P th) :
    StageField.topZeta2 P p.2 ≠ 0 := by
  unfold StageField.topZeta2
  by_cases h : 0 < m
  · simp only [dite_eq_left h]
    exact zeta2_ne hth hp _ (by simp; omega)
  · simp only [dite_eq_right h]
    exact one_ne_zero

/-- With nonnegative thresholds, the set of admissible states is open. -/
theorem isOpen_Uopen {m : ℕ} {P : Planting m} {th : StageField.Thresholds} (hth : th.Nonneg) :
    IsOpen (StageField.Uopen th P) := by
  have hdet : ∀ i : Fin m, IsOpen {x : StageState m | th.detLo < Mat2.det (x.M i)} := fun i ↦
    isOpen_lt continuous_const (Mat2.continuous_det.comp (StageState.continuous_M i))
  have hV : ∀ i : Fin m, IsOpen {x : StageState m | Mat2.det (x.M i) ≠ 0} := fun i ↦
    isOpen_ne_fun (Mat2.continuous_det.comp (StageState.continuous_M i)) continuous_const
  have hzc : ∀ i : Fin m, ContinuousOn (fun x : StageState m ↦ Readings.zeta P x i)
      {x | Mat2.det (x.M i) ≠ 0} := by
    intro i
    unfold Readings.zeta
    have h := Mat2.continuousOn_cotrans.comp (s := {x : StageState m | Mat2.det (x.M i) ≠ 0})
      ((StageState.continuous_M i).prodMk (continuous_const (y := P.p i))).continuousOn
      (fun x hx ↦ hx)
    simp only [Function.comp_def] at h
    exact h
  have hlen : ∀ i : Fin m, IsOpen
      {x : StageState m | Mat2.det (x.M i) ≠ 0 ∧ th.lenLo < ‖Readings.zeta P x i‖} := by
    intro i
    have h := (hzc i).norm.isOpen_inter_preimage (t := Ioi th.lenLo) (hV i) isOpen_Ioi
    have hEq : {x : StageState m | Mat2.det (x.M i) ≠ 0 ∧ th.lenLo < ‖Readings.zeta P x i‖} =
        {x | Mat2.det (x.M i) ≠ 0} ∩ (fun x ↦ ‖Readings.zeta P x i‖) ⁻¹' Ioi th.lenLo := by rfl
    rw [hEq]; exact h
  have hz2 : ∀ i : Fin m, IsOpen
      {x : StageState m | Mat2.det (x.M i) ≠ 0 ∧ th.z2Lo < (Readings.zeta P x i) 1} := by
    intro i
    have hc : ContinuousOn (fun x : StageState m ↦ (Readings.zeta P x i) 1)
        {x | Mat2.det (x.M i) ≠ 0} :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous.comp_continuousOn (hzc i)
    have h := hc.isOpen_inter_preimage (t := Ioi th.z2Lo) (hV i) isOpen_Ioi
    have hEq : {x : StageState m | Mat2.det (x.M i) ≠ 0 ∧ th.z2Lo < (Readings.zeta P x i) 1} =
        {x | Mat2.det (x.M i) ≠ 0} ∩ (fun x ↦ (Readings.zeta P x i) 1) ⁻¹' Ioi th.z2Lo := by rfl
    rw [hEq]; exact h
  have hEq : StageField.Uopen th P = ⋂ i : Fin m,
      ({x : StageState m | th.detLo < Mat2.det (x.M i)} ∩
        {x | Mat2.det (x.M i) ≠ 0 ∧ th.lenLo < ‖Readings.zeta P x i‖} ∩
        (if m ≤
          i.val +
          2 then {x | Mat2.det (x.M i) ≠ 0 ∧ th.z2Lo < (Readings.zeta P x i) 1} else univ)) := by
    ext x
    simp only [StageField.Uopen, mem_ofPred_eq, mem_iInter, mem_inter_iff]
    constructor
    · intro h i
      obtain ⟨h1, h2, h3⟩ := h i
      have hne : Mat2.det (x.M i) ≠ 0 := (hth.det.trans_lt h1).ne'
      refine ⟨⟨h1, hne, h2⟩, ?_⟩
      by_cases hi : m ≤ i.val + 2
      · rw [ite_eq_left hi]; exact ⟨hne, h3 hi⟩
      · rw [ite_eq_right hi]; exact mem_univ _
    · intro h i
      obtain ⟨⟨h1, _, h2⟩, h3⟩ := h i
      refine ⟨h1, h2, fun hi ↦ ?_⟩
      rw [ite_eq_left hi] at h3
      exact h3.2
  rw [hEq]
  refine isOpen_iInter_of_finite (fun i ↦ ?_)
  refine ((hdet i).inter (hlen i)).inter ?_
  by_cases hi : m ≤ i.val + 2
  · rw [ite_eq_left hi]; exact hz2 i
  · rw [ite_eq_right hi]; exact isOpen_univ

/-- For a smooth `eta`, the blend weight `omega1` is smooth in time. -/
private theorem contDiff_omega1 (pr : SteerProfiles) (c : StageClock) (F : StageFrozen)
    (hη : ContDiff ℝ ∞ pr.eta) :
    ContDiff ℝ ∞ (StageField.omega1 pr c F) := by
  unfold StageField.omega1
  exact contDiff_const.sub (hη.comp (by fun_prop))

/-- For smooth profiles, the prescribed horizontal covector `Zsteer` is smooth in time. -/
theorem contDiff_Zsteer (pr : SteerProfiles) (c : StageClock) (F : StageFrozen)
    (hη : ContDiff ℝ ∞ pr.eta)
    (hη2 : ContDiff ℝ ∞ pr.eta2) : ContDiff ℝ ∞ (StageField.Zsteer pr c F) := by
  unfold StageField.Zsteer
  exact (contDiff_const.mul (contDiff_const.sub (hη.comp (by fun_prop)))).sub
    (contDiff_const.mul (hη2.comp (by fun_prop)))

/-- For smooth profiles, the prescribed rate `Zdot` is smooth in time. -/
private theorem contDiff_Zdot (pr : SteerProfiles) (c : StageClock) (F : StageFrozen)
    (hη : ContDiff ℝ ∞ pr.eta)
    (hη2 : ContDiff ℝ ∞ pr.eta2) : ContDiff ℝ ∞ (StageField.Zdot pr c F) := by
  unfold StageField.Zdot
  exact (contDiff_infty_iff_deriv.1 (contDiff_Zsteer pr c F hη hη2)).2

/-- For a smooth control `u`, the stage vector field `fieldWith` is smooth on `W`. -/
private theorem contDiffOn_fieldWith {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {th : StageField.Thresholds} (hth : th.Nonneg) (hη : ContDiff ℝ ∞ eta) (hN : ∀ i, P.Nlay i ≠ 0)
    {u : ℝ → StageState m → ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ u p.1 p.2) (W P th)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ StageField.fieldWith eta P u p.1 p.2) (W P th) := by
  unfold StageField.fieldWith StageState.mk Layer.mk
  refine hu.prodMk ?_
  refine contDiffOn_pi.2 (fun i ↦ ?_)
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_)
  · exact (contDiffOn_Dbelow hth hη (i.val + 1) hu).mat2_comp (contDiff_M i).contDiffOn
  · exact (contDiffOn_acoef hth hη hN i).mul (contDiff_Omega i).contDiffOn
  · exact (contDiffOn_bcoef hth i).mul (contDiff_Theta i).contDiffOn

/-- The growth field is smooth on `W`. -/
private theorem contDiffOn_growthField {m : ℕ} {pr : SteerProfiles} {P : Planting m}
    {th : StageField.Thresholds}
    (hth : th.Nonneg) (hη : ContDiff ℝ ∞ pr.eta) (hN : ∀ i, P.Nlay i ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ StageField.growthField pr P p.1 p.2) (W P th) := by
  unfold StageField.growthField StageField.growthControl
  exact contDiffOn_fieldWith hth hη hN (contDiffOn_feedback hth hη (m - 1) (by omega))

/-- The hold field is smooth on `W`. -/
theorem contDiffOn_holdField {m : ℕ} {pr : SteerProfiles} {P : Planting m}
    {th : StageField.Thresholds}
    (hth : th.Nonneg) (hη : ContDiff ℝ ∞ pr.eta) (hN : ∀ i, P.Nlay i ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ StageField.holdField pr P p.1 p.2) (W P th) := by
  unfold StageField.holdField StageField.holdControl
  exact contDiffOn_fieldWith hth hη hN (contDiffOn_feedback hth hη m (by omega))

/-- For smooth profiles, the steering control is smooth on `W`. -/
theorem contDiffOn_control {m : ℕ} {pr : SteerProfiles} {P : Planting m}
    {th : StageField.Thresholds}
    (c : StageClock) (F : StageFrozen)
    (hth : th.Nonneg) (hη : ContDiff ℝ ∞ pr.eta) (hη2 : ContDiff ℝ ∞ pr.eta2) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ StageField.control pr P c F p.1 p.2) (W P th) := by
  unfold StageField.control
  refine ContDiffOn.sub (ContDiffOn.add (contDiffOn_feedback hth hη m (by omega)) ?_) ?_
  · refine ContDiffOn.mul ((contDiff_omega1 pr c F hη).comp contDiff_fst).contDiffOn ?_
    exact (contDiffOn_feedback hth hη (m - 1) (by omega)).sub
        (contDiffOn_feedback hth hη m (by omega))
  · exact ContDiffOn.div ((contDiff_Zdot pr c F hη hη2).comp contDiff_fst).contDiffOn
      (contDiffOn_topZeta2 hth) (fun p hp ↦ topZeta2_ne hth hp)

/-- For smooth profiles and nonzero frequencies, the full stage field is smooth on `W`. -/
theorem contDiffOn_field {m : ℕ} {pr : SteerProfiles} {P : Planting m} {th : StageField.Thresholds}
    (c : StageClock) (F : StageFrozen)
    (hth : th.Nonneg) (hη : ContDiff ℝ ∞ pr.eta) (hη2 : ContDiff ℝ ∞ pr.eta2)
    (hN : ∀ i, P.Nlay i ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState m ↦ StageField.field pr P c F p.1 p.2) (W P th) := by
  unfold StageField.field
  exact contDiffOn_fieldWith hth hη hN (contDiffOn_control c F hth hη hη2)

/-- What the protocol uses about the steer profiles: `eta` and `eta2` are smooth, `eta` vanishes on
`(-∞, 0]` and `eta2` vanishes on `(-∞, δ]` for some `δ > 0`. -/
structure ProfileFacts (pr : SteerProfiles) : Prop where
  /-- The step `eta` is smooth. -/
  eta_smooth : ContDiff ℝ ∞ pr.eta
  /-- The kick bump `eta2` is smooth. -/
  eta2_smooth : ContDiff ℝ ∞ pr.eta2
  /-- The step `eta` vanishes on `(-∞, 0]`. -/
  eta_left : ∀ y : ℝ, y ≤ 0 → pr.eta y = 0
  /-- The kick bump `eta2` vanishes on `(-∞, δ]` for some `δ > 0`. -/
  eta2_left : ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, y ≤ δ → pr.eta2 y = 0

/-- A function differentiable at `a` and constant on `(-∞, a]` has zero derivative at `a`. -/
private theorem deriv_eq_zero_of_const_left {f : ℝ → ℝ} {a c : ℝ} (hf : DifferentiableAt ℝ f a)
    (hc : ∀ y : ℝ, y ≤ a → f y = c) : deriv f a = 0 := by
  have hU : UniqueDiffWithinAt ℝ (Iic a) a := uniqueDiffWithinAt_Iic a
  have h1 : HasDerivWithinAt f (deriv f a) (Iic a) a := hf.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 0 (Iic a) a := by
    have hconst : HasDerivWithinAt (fun _ : ℝ ↦ c) 0 (Iic a) a := hasDerivWithinAt_const a (Iic a) c
    exact hconst.congr (fun y hy ↦ hc y hy) (hc a le_rfl)
  rw [← h1.derivWithin hU, h2.derivWithin hU]

/-- Before the hit time the blend weight `omega1` is `1`. -/
private theorem omega1_eq_one {pr : SteerProfiles} (hpr : ProfileFacts pr) {c : StageClock}
    (hΓ : 0 ≤ c.Gam)
    {F : StageFrozen} {t : ℝ} (ht : t ≤ F.ta) : StageField.omega1 pr c F t = 1 := by
  unfold StageField.omega1
  rw [hpr.eta_left _ (mul_nonpos_of_nonneg_of_nonpos hΓ (by linarith)), sub_zero]

/-- Before `t1` the prescribed horizontal covector is the frozen value `z1`. -/
theorem Zsteer_eq_z1 {pr : SteerProfiles} (hpr : ProfileFacts pr) {c : StageClock} (hΓ : 0 ≤ c.Gam)
    (hΛ : 0 ≤ c.Lam) {F : StageFrozen} {t : ℝ} (ht : t ≤ F.t1) :
      StageField.Zsteer pr c F t = F.z1 := by
  obtain ⟨δ, hδ, h2⟩ := hpr.eta2_left
  unfold StageField.Zsteer
  have hA : c.Gam * (t - F.t1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hΓ (by linarith)
  have hB : c.Lam * (c.Gam * (t - F.t1) - 1) ≤ δ := by nlinarith
  rw [hpr.eta_left _ hA, h2 _ hB]
  ring

/-- Before `t1` the prescribed rate `Zdot` vanishes. -/
theorem Zdot_eq_zero {pr : SteerProfiles} (hpr : ProfileFacts pr) {c : StageClock} (hΓ : 0 ≤ c.Gam)
    (hΛ : 0 ≤ c.Lam) {F : StageFrozen} {t : ℝ} (ht : t ≤ F.t1) : StageField.Zdot pr c F t = 0 := by
  unfold StageField.Zdot
  have hdiff : DifferentiableAt ℝ (StageField.Zsteer pr c F) t :=
    ((contDiff_Zsteer pr c F hpr.eta_smooth hpr.eta2_smooth).differentiable
      (by simp)).differentiableAt
  exact deriv_eq_zero_of_const_left hdiff (fun y hy ↦ Zsteer_eq_z1 hpr hΓ hΛ (hy.trans ht))

/-- Before the hit time the steering control is the growth control. -/
theorem control_eq_growthControl {m : ℕ} {pr : SteerProfiles} (hpr : ProfileFacts pr)
    {P : Planting m}
    {c : StageClock} (hΓ : 0 ≤ c.Gam) (hΛ : 0 ≤ c.Lam) {F : StageFrozen} (hF : F.ta ≤ F.t1) {t : ℝ}
    (ht : t ≤ F.ta) (x : StageState m) :
    StageField.control pr P c F t x = StageField.growthControl pr P t x := by
  unfold StageField.control StageField.growthControl
  rw [omega1_eq_one hpr hΓ ht, Zdot_eq_zero hpr hΓ hΛ (ht.trans hF)]
  ring

/-- Before `t1` the control depends on the frozen data only through `ta` and `t1`. -/
private theorem control_eq_of_le_t1 {m : ℕ} {pr : SteerProfiles} (hpr : ProfileFacts pr)
    {P : Planting m}
    {c : StageClock} (hΓ : 0 ≤ c.Gam) (hΛ : 0 ≤ c.Lam) {F G : StageFrozen} (hta : F.ta = G.ta)
    (ht1 : F.t1 = G.t1)
    {t : ℝ} (ht : t ≤ F.t1) (x : StageState m) :
    StageField.control pr P c F t x = StageField.control pr P c G t x := by
  unfold StageField.control
  rw [Zdot_eq_zero hpr hΓ hΛ ht, Zdot_eq_zero hpr hΓ hΛ (ht1 ▸ ht)]
  unfold StageField.omega1
  rw [hta]

/-- The stage field at a point depends on the control only through its value there. -/
theorem fieldWith_congr {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) {u u' : ℝ → StageState m → ℝ} {t : ℝ}
    {x : StageState m} (h : u t x = u' t x) :
    StageField.fieldWith eta P u t x = StageField.fieldWith eta P u' t x := by
  unfold StageField.fieldWith
  rw [h]

/-- Before the hit time the stage field is the growth field. -/
private theorem field_eq_growthField {m : ℕ} {pr : SteerProfiles} (hpr : ProfileFacts pr)
    {P : Planting m}
    {c : StageClock} (hΓ : 0 ≤ c.Gam) (hΛ : 0 ≤ c.Lam) {F : StageFrozen} (hF : F.ta ≤ F.t1) {t : ℝ}
    (ht : t ≤ F.ta) (x : StageState m) :
    StageField.field pr P c F t x = StageField.growthField pr P t x := by
  unfold StageField.field StageField.growthField
  exact fieldWith_congr pr.eta P (control_eq_growthControl hpr hΓ hΛ hF ht x)

/-- Before `t1` the stage field depends on the frozen data only through `ta` and `t1`. -/
private theorem field_eq_of_le_t1 {m : ℕ} {pr : SteerProfiles} (hpr : ProfileFacts pr)
    {P : Planting m}
    {c : StageClock} (hΓ : 0 ≤ c.Gam) (hΛ : 0 ≤ c.Lam) {F G : StageFrozen} (hta : F.ta = G.ta)
    (ht1 : F.t1 = G.t1) {t : ℝ} (ht : t ≤ F.t1) (x : StageState m) :
    StageField.field pr P c F t x = StageField.field pr P c G t x := by
  unfold StageField.field
  exact fieldWith_congr pr.eta P (control_eq_of_le_t1 hpr hΓ hΛ hta ht1 ht x)

/-- The derivative of the prescribed horizontal covector: the turning term `-z1 Gam eta'` minus the
kick term `lam chi1 Lam Gam eta2'`. -/
theorem hasDerivAt_Zsteer {pr : SteerProfiles} (hpr : ProfileFacts pr) (c : StageClock)
    (F : StageFrozen) (t : ℝ) :
    HasDerivAt (StageField.Zsteer pr c F)
      (-(F.z1 * (deriv pr.eta (c.Gam * (t - F.t1)) * c.Gam)) -
        F.lam * F.chi1 *
          (deriv pr.eta2 (c.Lam * (c.Gam * (t - F.t1) - 1)) * (c.Lam * c.Gam))) t := by
  unfold StageField.Zsteer
  have hg1 : HasDerivAt (fun s : ℝ ↦ c.Gam * (s - F.t1)) c.Gam t := by cas
  have hg2 : HasDerivAt (fun s : ℝ ↦ c.Lam * (c.Gam * (s - F.t1) - 1)) (c.Lam * c.Gam) t := by cas
  have hη : HasDerivAt pr.eta (deriv pr.eta (c.Gam * (t - F.t1))) (c.Gam * (t - F.t1)) :=
    ((hpr.eta_smooth.differentiable (by simp)).differentiableAt).hasDerivAt
  have hη2 : HasDerivAt pr.eta2 (deriv pr.eta2 (c.Lam * (c.Gam * (t - F.t1) - 1)))
      (c.Lam * (c.Gam * (t - F.t1) - 1)) :=
    ((hpr.eta2_smooth.differentiable (by simp)).differentiableAt).hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ ↦ pr.eta (c.Gam * (s - F.t1)))
      (deriv pr.eta (c.Gam * (t - F.t1)) * c.Gam) t :=
    hη.comp t hg1
  have h2 : HasDerivAt (fun s : ℝ ↦ pr.eta2 (c.Lam * (c.Gam * (s - F.t1) - 1)))
      (deriv pr.eta2 (c.Lam * (c.Gam * (t - F.t1) - 1)) * (c.Lam * c.Gam)) t := hη2.comp t hg2
  have h3 := ((h1.const_sub 1).const_mul F.z1).sub (h2.const_mul (F.lam * F.chi1))
  exact h3.congr_deriv (by ring)

/-- `Zdot` is the derivative of `Zsteer` computed in `hasDerivAt_Zsteer`. -/
theorem Zdot_eq {pr : SteerProfiles} (hpr : ProfileFacts pr) (c : StageClock)
    (F : StageFrozen) (t : ℝ) :
    StageField.Zdot pr c F t =
      -(F.z1 * (deriv pr.eta (c.Gam * (t - F.t1)) * c.Gam)) -
        F.lam * F.chi1 * (deriv pr.eta2 (c.Lam * (c.Gam * (t - F.t1) - 1)) * (c.Lam * c.Gam)) := by
  unfold StageField.Zdot
  exact (hasDerivAt_Zsteer hpr c F t).deriv

/-- Adding `b` to the stirring rate adds `b` times the rotation generator to the strain below. -/
private theorem Dbelow_add {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m)
    (a b : ℝ) (j : ℕ) :
    Readings.Dbelow eta P t x (a + b) j = Readings.Dbelow eta P t x a j + b • Mat2.rotGen := by
  unfold Readings.Dbelow
  have h : (a + b) • (Mat2.rotGen : Mat2) = a • Mat2.rotGen + b • Mat2.rotGen := by
    ext v
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, add_smul]
  rw [h]
  abel

end Regularity

namespace Protocol
namespace StageSetup

/-- The coefficient of the kick strength in the steering control: `chi1` times the rate of the kick
bump `eta2` on the clock. -/
def slopeCoeff (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ}
    (S : StageSetup m) (t : ℝ) : ℝ :=
  S.chi1 pr th * (deriv pr.eta2 (S.inp.Lam * (S.inp.Gam * (t - S.t1 pr th) - 1)) *
    (S.inp.Lam * S.inp.Gam))

/-- The coefficient of the kick strength in the stage field: the angle moves at rate
`slopeCoeff / (ζ_top)_1` and each flow map at that rate times the rotation generator. -/
def slopeField (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) (t : ℝ)
    (x : StageState (m + 1)) : StageState (m + 1) :=
  StageState.mk (S.slopeCoeff pr th t / StageField.topZeta2 S.P x)
    (fun i ↦ Layer.mk ((S.slopeCoeff pr th t / StageField.topZeta2 S.P x) •
      (Mat2.rotGen.comp (x.M i))) 0 0)

/-- The steering control is affine in the kick strength `l`, with slope `slopeCoeff / (ζ_top)_1`. -/
private theorem control_fieldAt_eq {pr : SteerProfiles} (hpr : Regularity.ProfileFacts pr)
    (th : StageField.Thresholds)
    {m : ℕ} (S : StageSetup m) (l t : ℝ) (x : StageState (m + 1)) :
    StageField.control pr S.P (S.clock) (S.frozenAt pr th l) t x =
      StageField.control pr S.P (S.clock) (S.frozenAt pr th 0) t x +
        l * (S.slopeCoeff pr th t / StageField.topZeta2 S.P x) := by
  unfold StageField.control
  rw [Regularity.Zdot_eq hpr, Regularity.Zdot_eq hpr]
  simp only [frozenAt, frozenWith, clock, slopeCoeff, StageField.omega1]
  ring

/-- The stage field is affine in the kick strength, with coefficient `slopeField`. -/
private theorem fieldAt_affine {pr : SteerProfiles} (hpr : Regularity.ProfileFacts pr)
    (th : StageField.Thresholds)
    {m : ℕ} (S : StageSetup m) (l t : ℝ) (x : StageState (m + 1)) :
    S.fieldAt pr th l t x = S.fieldAt pr th 0 t x + l • S.slopeField pr th t x := by
  unfold fieldAt StageField.field StageField.fieldWith slopeField StageState.mk Layer.mk
  rw [control_fieldAt_eq hpr th S l t x]
  set u0 := StageField.control pr S.P S.clock (S.frozenAt pr th 0) t x
  set k := S.slopeCoeff pr th t / StageField.topZeta2 S.P x
  refine Prod.ext ?_ ?_
  · simp [smul_eq_mul]
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    refine Prod.ext ?_ rfl
    rw [Regularity.Dbelow_add, ContinuousLinearMap.add_comp,
        ContinuousLinearMap.smul_comp, smul_smul]

/-- The inputs of a stage that make its fields regular: the profile facts, nonnegative thresholds,
nonzero frequencies, nonnegative rates `Gam` and `Lam`, and a nonnegative blend length. -/
structure RegularInputs (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ}
    (S : StageSetup m) : Prop where
  /-- The steer profiles satisfy `ProfileFacts`. -/
  profiles : Regularity.ProfileFacts pr
  /-- The thresholds are nonnegative. -/
  thresholds : th.Nonneg
  /-- Every layer frequency is nonzero. -/
  freq : ∀ i, S.P.Nlay i ≠ 0
  /-- The growth rate is nonnegative. -/
  Gam_nonneg : 0 ≤ S.inp.Gam
  /-- The steering rate is nonnegative. -/
  Lam_nonneg : 0 ≤ S.inp.Lam
  /-- The blend has nonnegative length. -/
  blend_nonneg : 0 ≤ S.inp.blendLen / S.inp.Gam

/-- `W` is the product of the time line with the admissible states of the stage. -/
private theorem W_eq (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) :
    Regularity.W S.P th = (univ : Set ℝ) ×ˢ S.U th := rfl

/-- The admissible states of a stage with regular inputs form an open set. -/
theorem isOpen_U {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    (H : RegularInputs pr th S) : IsOpen (S.U th) :=
  Regularity.isOpen_Uopen H.thresholds

/-- The growth field of a stage with regular inputs is `C^1` on its domain. -/
theorem smooth_growthField {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m}
    (H : RegularInputs pr th S) :
    ContDiffOn ℝ 1 (fun p : ℝ × StageState (m + 1) ↦ StageField.growthField pr S.P p.1 p.2)
      ((univ : Set ℝ) ×ˢ S.U th) := by
  rw [← W_eq]
  exact (Regularity.contDiffOn_growthField H.thresholds H.profiles.eta_smooth H.freq).of_le
      (by simp)

/-- The field without kick is `C^1` on its domain. -/
theorem smooth_preField {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    (H : RegularInputs pr th S) :
    ContDiffOn ℝ 1 (fun p : ℝ × StageState (m + 1) ↦ S.preField pr th p.1 p.2)
      ((univ : Set ℝ) ×ˢ S.U th) := by
  rw [← W_eq]
  unfold preField
  exact (Regularity.contDiffOn_field _ _ H.thresholds H.profiles.eta_smooth
      H.profiles.eta2_smooth H.freq).of_le
    (by simp)

/-- For every kick strength the stage field is `C^1` on its domain. -/
theorem smooth_fieldAt {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    (H : RegularInputs pr th S) (l : ℝ) :
    ContDiffOn ℝ 1 (fun p : ℝ × StageState (m + 1) ↦ S.fieldAt pr th l p.1 p.2)
      ((univ : Set ℝ) ×ˢ S.U th) := by
  rw [← W_eq]
  unfold fieldAt
  exact (Regularity.contDiffOn_field _ _ H.thresholds H.profiles.eta_smooth
      H.profiles.eta2_smooth H.freq).of_le
    (by simp)

/-- The kick coefficient `slopeField` is `C^1` on its domain. -/
private theorem smooth_slopeField {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m}
    (H : RegularInputs pr th S) :
    ContDiffOn ℝ 1 (fun p : ℝ × StageState (m + 1) ↦ S.slopeField pr th p.1 p.2)
      ((univ : Set ℝ) ×ˢ S.U th) := by
  rw [← W_eq]
  have hc : ContDiff ℝ ∞ (fun p : ℝ × StageState (m + 1) ↦ S.slopeCoeff pr th p.1) := by
    unfold slopeCoeff
    have hd : ContDiff ℝ ∞ (deriv pr.eta2) := (contDiff_infty_iff_deriv.1 H.profiles.eta2_smooth).2
    exact contDiff_const.mul ((hd.comp (by fun_prop)).mul contDiff_const)
  have hk : ContDiffOn ℝ ∞ (fun p : ℝ × StageState (m + 1) ↦
      S.slopeCoeff pr th p.1 / StageField.topZeta2 S.P p.2)
      (Regularity.W S.P th) :=
    hc.contDiffOn.div (Regularity.contDiffOn_topZeta2 H.thresholds) (fun p hp ↦
      Regularity.topZeta2_ne H.thresholds hp)
  unfold slopeField StageState.mk Layer.mk
  refine (hk.prodMk ?_).of_le (by simp)
  refine contDiffOn_pi.2 (fun i ↦ ?_)
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk contDiffOn_const contDiffOn_const)
  exact hk.smul (contDiffOn_const.mat2_comp (Regularity.contDiff_M i).contDiffOn)

/-- The affinity leaf of the stage schema: the stage field is affine in the kick strength with a
`C^1` coefficient. -/
theorem affine_fieldAt {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    (H : RegularInputs pr th S) :
    ∃ f1 : ℝ → StageState (m + 1) → StageState (m + 1),
      ContDiffOn ℝ 1 (fun p : ℝ × StageState (m + 1) ↦ f1 p.1 p.2) ((univ : Set ℝ) ×ˢ S.U th) ∧
      ∀ l t x, S.fieldAt pr th l t x = S.fieldAt pr th 0 t x + l • f1 t x :=
  ⟨S.slopeField pr th, smooth_slopeField H, fun l t x ↦ fieldAt_affine H.profiles th S l t x⟩

/-- For regular inputs the hit time comes no later than the end of the blend. -/
theorem ta_le_t1_of {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    (H : RegularInputs pr th S) : S.ta pr th ≤ S.t1 pr th := by
  change S.ta pr th ≤ S.ta pr th + S.inp.blendLen / S.inp.Gam
  linarith [H.blend_nonneg]

/-- Before the hit time the stage field at any kick strength is the growth field. -/
theorem agree_growth_of {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    (H : RegularInputs pr th S) (l t : ℝ) (x : StageState (m + 1)) (ht : t ≤ S.ta pr th) :
    S.fieldAt pr th l t x = StageField.growthField pr S.P t x := by
  unfold fieldAt
  exact Regularity.field_eq_growthField H.profiles (c := S.clock) H.Gam_nonneg H.Lam_nonneg
    (F := S.frozenAt pr th l) (ta_le_t1_of H) ht x

/-- Before `t1` the stage field at any kick strength is the field without kick. -/
theorem agree_free_of {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    (H : RegularInputs pr th S) (l t : ℝ) (x : StageState (m + 1)) (ht : t ≤ S.t1 pr th) :
    S.fieldAt pr th l t x = S.preField pr th t x := by
  unfold fieldAt preField
  exact Regularity.field_eq_of_le_t1 H.profiles (c := S.clock) H.Gam_nonneg H.Lam_nonneg
    (F := S.frozenAt pr th l) (G := S.frozenWith pr th 0 0 0) rfl rfl ht x

end StageSetup
end Protocol

end AffineCore
