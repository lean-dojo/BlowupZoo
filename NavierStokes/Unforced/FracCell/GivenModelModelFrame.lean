/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.GivenModelDefs
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis
public import NavierStokes.Unforced.FracCert.DefsLemmas

/-!
# Model fields on a mesh in cylindrical coordinates: measurable, bounded, mirror symmetric

## Motivation

The fractional cell system gives its model fields cell by cell: on each box of a mesh in the
half plane `(r, |z|)` a field is a polynomial in `(r, |z|)` times harmonics in the angle. The
cell certificate asks that these fields are measurable, bounded on the region of the mesh and
compatible with the reflection `z ↦ -z`. This module proves these facts for all polynomial
data. It serves the analogue with fractional dissipation (question `unforced`), in the step
from the cell system to the cell certificate, for the clauses on the given model data.

## The idea

A point `y` has cylindrical coordinates `r = cylRadius y`, `θ = cylAngle y`, `z = cylHeight y`
and the orthonormal frame `e_r(θ), e_θ(θ), e_z` (`frameUnit`). `cartOfFrame θ w` is the vector
`Σ_a w_a e_a(θ)`, and `cartOpOfFrame θ M` is the operator with matrix `M` in the frame. A
scalar datum is `harmonicValue m P y = Re Σ_β c_β P_β(r, |z|) e^{i β m θ}` with `c_0 = 1` and
`c_β = 2` otherwise. `vectorOf` has the frame components `σ_a(y)` times such values, where the
sign `σ_a` is `-1` for the axial component at `z < 0`; `pseudoOf` has the opposite parity, and
`tensorOf`, `pseudoTensorOf` are the same for operators. The harmonic value is a continuous
function of `(r, |z|, θ)` and the angle is measurable, so the fields are strongly measurable.
On the solid of a box the three coordinates stay in a compact set, so the fields are bounded.
The mirror `y ↦ (y₀, y₁, -y₂)` keeps `r` and `θ`, changes the sign of `z` and multiplies the
frame vectors by `(1, 1, -1)`. For `z ≠ 0` this gives
`vectorOf m P (mirror y) = mirror (vectorOf m P y)`, and the same with a minus sign for
`pseudoOf`. A field on the whole mesh is `M.piecewise f = Σ_K 1_{piece K} f_K`, where the
pieces are the solids of the boxes made disjoint. Measurability, bounds and the mirror rule
pass to it.

## Main results

* **general lemma** `Breakdown.FracInternal.GivenModelModelFrame.frameUnit_coord`: the frame is
  orthonormal: `Σ_i e_a(θ)_i e_b(θ)_i` is `1` if `a = b` and `0` otherwise.
* **general lemma** `Breakdown.FracInternal.GivenModelModelFrame.cartOp_symm`,
  `Breakdown.FracInternal.GivenModelModelFrame.cartOp_trace`: a symmetric matrix `M` gives a
  symmetric operator `cartOpOfFrame θ M`, and the trace of the operator is `Σ_a M a a`.
* **all** `Breakdown.FracInternal.GivenModelModelFrame.vectorOf_sm`,
  `Breakdown.FracInternal.GivenModelModelFrame.pseudoOf_sm`,
  `Breakdown.FracInternal.GivenModelModelFrame.tensorOf_sm`,
  `Breakdown.FracInternal.GivenModelModelFrame.pseudoTensorOf_sm`: for every order `m` and
  all polynomial data, the four kinds of field are strongly measurable.
* **all** `Breakdown.FracInternal.GivenModelModelFrame.vectorOf_bd`,
  `Breakdown.FracInternal.GivenModelModelFrame.pseudoOf_bd`,
  `Breakdown.FracInternal.GivenModelModelFrame.tensorOf_bd`,
  `Breakdown.FracInternal.GivenModelModelFrame.pseudoTensorOf_bd`: each field is bounded on
  the solid of every box.
* **all** `Breakdown.FracInternal.GivenModelModelFrame.vectorOf_mirror`,
  `Breakdown.FracInternal.GivenModelModelFrame.pseudoOf_mirror`: for `cylHeight y ≠ 0`,
  `vectorOf m P (mirror y) = mirror (vectorOf m P y)` and
  `pseudoOf m P (mirror y) = -mirror (pseudoOf m P y)`.
* **all** `Breakdown.FracInternal.GivenModelModelFrame.tensorOf_mirror`,
  `Breakdown.FracInternal.GivenModelModelFrame.pseudoTensorOf_mirror`: for `cylHeight y ≠ 0`,
  `tensorOf m P (mirror y) u = mirror (tensorOf m P y (mirror u))`, and the same with a minus
  sign for `pseudoTensorOf`.
* **general lemma** `Breakdown.FracInternal.GivenModelModelFrame.piecewise_sm`,
  `Breakdown.FracInternal.GivenModelModelFrame.piecewise_bd`,
  `Breakdown.FracInternal.GivenModelModelFrame.piecewise_out`: `M.piecewise f` is strongly
  measurable if every `f K` is, bounded if every `f K` is bounded on the solid of its box,
  and zero outside the region of the mesh.
* **general lemma** `Breakdown.FracInternal.GivenModelModelFrame.piecewise_mirror_vec`,
  `Breakdown.FracInternal.GivenModelModelFrame.piecewise_mirror_op`,
  `Breakdown.FracInternal.GivenModelModelFrame.mem_region_mirror`,
  `Breakdown.FracInternal.GivenModelModelFrame.region_meas`: a mirror rule that holds on
  every piece holds for the piecewise field; the region of a mesh is measurable and invariant
  under the mirror.

The module has 74 public declarations and no private one. The others are steps of these:
continuity and measurability of the coordinates, norms of the frame maps, and the action of
the mirror on the frame.

## Relations

The definitions are in `NavierStokes.Unforced.FracCell.StatementDefs`, imported through
`NavierStokes.Unforced.FracCell.GivenModelDefs`. The results are used by
`NavierStokes.Unforced.FracCell.GivenModelModelModes`, by
`NavierStokes.Unforced.FracCell.GivenModelModel` for `Breakdown.CellCert.GivenModel.model_clauses`,
by `NavierStokes.Unforced.FracCell.SystemBridgeSumWeights`, and by
`NavierStokes.Unforced.FracCell.FinalChain` for the mirror rules of the model fields.

## What stays open

Nothing: the lemmas hold for all polynomial data as stated. The mirror rules are stated off
the plane `z = 0`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.FracInternal.GivenModelModelFrame

open CellCert CellCert.GivenModel CellCert.CellAnalysis SteadyCert

theorem frameUnit_coord (θ : ℝ) (a b : Fin 3) :
    ∑ i : Fin 3, frameUnit θ a i * frameUnit θ b i = if a = b then 1 else 0 := by
  have h := Real.cos_sq_add_sin_sq θ
  fin_cases a <;> fin_cases b <;>
    simp [frameUnit, radialUnit, angularUnit, axialUnit, Fin.sum_univ_three] <;> nlinarith [h]

theorem cartOp_apply (θ : ℝ) (M : Fin 3 → Fin 3 → ℝ) (u : Space) :
    cartOpOfFrame θ M u = ∑ a : Fin 3, ∑ b : Fin 3, (M a b * inner ℝ (frameUnit θ b) u) • frameUnit θ a := by
  simp [cartOpOfFrame, ContinuousLinearMap.smulRight_apply, smul_smul]

theorem cartOp_symm (θ : ℝ) (M : Fin 3 → Fin 3 → ℝ) (hM : ∀ a b, M a b = M b a) (u w : Space) :
    inner ℝ (cartOpOfFrame θ M u) w = inner ℝ u (cartOpOfFrame θ M w) := by
  simp only [cartOp_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hM b a, real_inner_comm (frameUnit θ a) u]
  ring

theorem entry_eq (A : Space →L[ℝ] Space) (i : Fin 3) : entry A i i = inner ℝ (A (unitVector i)) (unitVector i) := by
  simp [entry, unitVector, EuclideanSpace.inner_single_right]

theorem cartOp_trace (θ : ℝ) (M : Fin 3 → Fin 3 → ℝ) :
    ∑ i : Fin 3, entry (cartOpOfFrame θ M) i i = ∑ a : Fin 3, M a a := by
  simp only [entry_eq, cartOp_apply, sum_inner, real_inner_smul_left]
  simp only [unitVector, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, frameUnit_coord]
  simp

theorem cartOp_cont : Continuous fun q : ℝ × (Fin 3 → Fin 3 → ℝ) => cartOpOfFrame q.1 q.2 := by
  unfold cartOpOfFrame
  have h := CellCert.CellAnalysis.frameUnit_cont
  fun_prop

theorem cart_cont : Continuous fun q : ℝ × (Fin 3 → ℝ) => cartOfFrame q.1 q.2 := by
  unfold cartOfFrame
  have h := CellCert.CellAnalysis.frameUnit_cont
  fun_prop

end Breakdown.FracInternal.GivenModelModelFrame

namespace Breakdown.FracInternal.GivenModelModelFrame

open CellCert CellCert.GivenModel CellCert.CellAnalysis SteadyCert

def harmonicAt (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → CellPoly d) (r z θ : ℝ) : ℝ :=
  (∑ β : Fin (J + 1), (((if (β : ℕ) = 0 then (1 : ℝ) else 2) : ℝ) : ℂ) * evalPoly (P β) r z *
    Complex.exp ((azimuth m (β : ℤ) * θ : ℝ) * Complex.I)).re

theorem harmonicValue_eq (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → CellPoly d) (y : Space) :
    harmonicValue m P y = harmonicAt m P (cylRadius y) |cylHeight y| (cylAngle y) := rfl

theorem harmonicAt_cont (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → CellPoly d) :
    Continuous fun q : ℝ × ℝ × ℝ => harmonicAt m P q.1 q.2.1 q.2.2 := by
  unfold harmonicAt evalPoly
  fun_prop

theorem harmonicValue_bound (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → CellPoly d) (R Z : ℝ) :
    ∃ C : ℝ, ∀ y, cylRadius y ≤ R → |cylHeight y| ≤ Z → |harmonicValue m P y| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).prod ((isCompact_Icc (a := (0 : ℝ)) (b := Z)).prod
    (isCompact_Icc (a := -Real.pi) (b := Real.pi))) |>.exists_bound_of_continuousOn (harmonicAt_cont m P).continuousOn
  refine ⟨C, fun y hr hz => ?_⟩
  have := hC (cylRadius y, |cylHeight y|, cylAngle y)
    ⟨⟨Real.sqrt_nonneg _, hr⟩, ⟨abs_nonneg _, hz⟩, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩
  simpa [harmonicValue_eq, Real.norm_eq_abs] using this

theorem pseudoSign_meas (a : Fin 3) : Measurable fun y => pseudoSign y a := by
  unfold pseudoSign
  exact Measurable.ite (measurableSet_lt CellCert.CellAnalysis.cylHeight_cont.measurable measurable_const) (CellCert.GivenModel.vectorSign_meas a).neg
    measurable_const

theorem vectorSign_abs (y : Space) (a : Fin 3) : |vectorSign y a| = 1 := by
  unfold vectorSign
  split_ifs <;> simp

theorem pseudoSign_abs (y : Space) (a : Fin 3) : |pseudoSign y a| = 1 := by
  unfold pseudoSign
  split_ifs <;> simp [vectorSign_abs]

theorem cart_norm (θ : ℝ) (w : Fin 3 → ℝ) : ‖cartOfFrame θ w‖ ≤ ∑ a, |w a| := by
  unfold cartOfFrame
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, CellCert.CellAnalysis.frameUnit_norm, mul_one, Real.norm_eq_abs]

end Breakdown.FracInternal.GivenModelModelFrame

namespace Breakdown.FracInternal.GivenModelModelFrame

open CellCert CellCert.GivenModel CellCert.CellAnalysis SteadyCert

theorem cart_sm (σ : Space → Fin 3 → ℝ) (hσ : ∀ a, Measurable fun y => σ y a) (h : Fin 3 → Space → ℝ)
    (hh : ∀ a, Measurable (h a)) :
    StronglyMeasurable fun y => cartOfFrame (cylAngle y) (fun a => σ y a * h a y) := by
  have hm : Measurable fun y => (cylAngle y, fun a => σ y a * h a y) :=
    CellCert.CellAnalysis.cylAngle_meas.prodMk (Measurable.of_eval fun a => (hσ a).mul (hh a))
  exact cart_cont.comp_stronglyMeasurable hm.stronglyMeasurable

theorem cartOp_sm0 (F : Space → Fin 3 → Fin 3 → ℝ) (hF : Measurable F) :
    StronglyMeasurable fun y => cartOpOfFrame (cylAngle y) (F y) := by
  have hs : StronglyMeasurable fun y => (cylAngle y, F y) := (CellCert.CellAnalysis.cylAngle_meas.prodMk hF).stronglyMeasurable
  have h := cartOp_cont.comp_stronglyMeasurable hs
  exact h

theorem cartOp_sm (σ : Space → Fin 3 → Fin 3 → ℝ) (hσ : ∀ a b, Measurable fun y => σ y a b)
    (h : Fin 3 → Fin 3 → Space → ℝ) (hh : ∀ a b, Measurable (h a b)) :
    StronglyMeasurable fun y => cartOpOfFrame (cylAngle y) (fun a b => σ y a b * h a b y) := by
  have hF : Measurable fun y => fun a b => σ y a b * h a b y :=
    measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => (hσ a b).mul (hh a b)
  exact cartOp_sm0 _ hF

theorem cart_bound (σ : Space → Fin 3 → ℝ) (hσ : ∀ y a, |σ y a| ≤ 1) (h : Fin 3 → Space → ℝ) (S : Set Space)
    (hb : ∀ a, ∃ C, ∀ y ∈ S, |h a y| ≤ C) :
    ∃ C, ∀ y ∈ S, ‖cartOfFrame (cylAngle y) (fun a => σ y a * h a y)‖ ≤ C := by
  choose C hC using hb
  refine ⟨∑ a, C a, fun y hy => (cart_norm _ _).trans (Finset.sum_le_sum fun a _ => ?_)⟩
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hσ y a)).trans (hC a y hy)

theorem cartOp_bound (σ : Space → Fin 3 → Fin 3 → ℝ) (hσ : ∀ y a b, |σ y a b| ≤ 1) (h : Fin 3 → Fin 3 → Space → ℝ)
    (S : Set Space) (hb : ∀ a b, ∃ C, ∀ y ∈ S, |h a b y| ≤ C) :
    ∃ C, ∀ y ∈ S, ‖cartOpOfFrame (cylAngle y) (fun a b => σ y a b * h a b y)‖ ≤ C := by
  choose C hC using hb
  refine ⟨∑ a, ∑ b, C a b, fun y hy => (CellCert.CellAnalysis.cartOp_norm _ _).trans (Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum fun b _ => ?_)⟩
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hσ y a b)).trans (hC a b y hy)

theorem harmonic_solid (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → CellPoly d) (K : CellBox) :
    ∃ C, ∀ y ∈ K.solid, |harmonicValue m P y| ≤ C := by
  obtain ⟨C, hC⟩ := harmonicValue_bound m P K.r₂ K.z₂
  exact ⟨C, fun y hy => hC y hy.2.1 hy.2.2.2⟩

theorem vectorOf_sm (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → CellPoly d) : StronglyMeasurable (vectorOf m P) :=
  cart_sm _ CellCert.GivenModel.vectorSign_meas _ fun _a => CellCert.GivenModel.harmonicValue_meas m _

theorem pseudoOf_sm (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → CellPoly d) : StronglyMeasurable (pseudoOf m P) :=
  cart_sm _ pseudoSign_meas _ fun _a => CellCert.GivenModel.harmonicValue_meas m _

theorem tensorOf_sm (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → Fin 3 → CellPoly d) :
    StronglyMeasurable (tensorOf m P) :=
  cartOp_sm (fun y a b => vectorSign y a * vectorSign y b) (fun a b => (CellCert.GivenModel.vectorSign_meas a).mul (CellCert.GivenModel.vectorSign_meas b))
    _ fun _a _b => CellCert.GivenModel.harmonicValue_meas m _

theorem pseudoTensorOf_sm (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → Fin 3 → CellPoly d) :
    StronglyMeasurable (pseudoTensorOf m P) :=
  cartOp_sm (fun y a b => pseudoSign y a * vectorSign y b) (fun a b => (pseudoSign_meas a).mul (CellCert.GivenModel.vectorSign_meas b))
    _ fun _a _b => CellCert.GivenModel.harmonicValue_meas m _

theorem vectorOf_bd (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → CellPoly d) (K : CellBox) :
    ∃ C, ∀ y ∈ K.solid, ‖vectorOf m P y‖ ≤ C :=
  cart_bound _ (fun y a => (vectorSign_abs y a).le) _ _ fun _a => harmonic_solid m _ K

theorem pseudoOf_bd (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → CellPoly d) (K : CellBox) :
    ∃ C, ∀ y ∈ K.solid, ‖pseudoOf m P y‖ ≤ C :=
  cart_bound _ (fun y a => (pseudoSign_abs y a).le) _ _ fun _a => harmonic_solid m _ K

theorem tensorOf_bd (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → Fin 3 → CellPoly d) (K : CellBox) :
    ∃ C, ∀ y ∈ K.solid, ‖tensorOf m P y‖ ≤ C :=
  cartOp_bound (fun y a b => vectorSign y a * vectorSign y b)
    (fun y a b => by rw [abs_mul, vectorSign_abs, vectorSign_abs, one_mul]) _ _ fun a b => harmonic_solid m _ K

theorem pseudoTensorOf_bd (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → Fin 3 → CellPoly d) (K : CellBox) :
    ∃ C, ∀ y ∈ K.solid, ‖pseudoTensorOf m P y‖ ≤ C :=
  cartOp_bound (fun y a b => pseudoSign y a * vectorSign y b)
    (fun y a b => by rw [abs_mul, pseudoSign_abs, vectorSign_abs, one_mul]) _ _ fun a b => harmonic_solid m _ K

theorem region_meas (M : CellMesh) : MeasurableSet M.region := MeasurableSet.iUnion fun _K => CellCert.CellAnalysis.solid_meas _

theorem solid_sub (M : CellMesh) (K : Fin M.cellCount) : (M.box K).solid ⊆ M.region :=
  Set.subset_iUnion (fun K => (M.box K).solid) K

theorem piecewise_out {E : Type*} [AddCommMonoid E] (M : CellMesh) (f : Fin M.cellCount → Space → E) {y : Space}
    (hy : y ∉ M.region) : M.piecewise f y = 0 := by
  unfold CellMesh.piecewise
  exact Finset.sum_eq_zero fun K _ => Set.indicator_of_notMem (fun h => hy (solid_sub M K (CellCert.GivenModel.piece_sub M K h))) _

theorem piecewise_sm {E : Type*} [NormedAddCommGroup E] (M : CellMesh) (f : Fin M.cellCount → Space → E)
    (hf : ∀ K, StronglyMeasurable (f K)) : StronglyMeasurable (M.piecewise f) := by
  unfold CellMesh.piecewise
  exact Finset.stronglyMeasurable_fun_sum _ fun K _ => (hf K).indicator (CellCert.GivenModel.piece_meas M K)

theorem piecewise_bd {E : Type*} [NormedAddCommGroup E] (M : CellMesh) (f : Fin M.cellCount → Space → E)
    (hf : ∀ K, ∃ C, ∀ y ∈ (M.box K).solid, ‖f K y‖ ≤ C) : ∃ C, ∀ y, ‖M.piecewise f y‖ ≤ C := by
  choose C hC using hf
  refine ⟨∑ K, max (C K) 0, fun y => ?_⟩
  unfold CellMesh.piecewise
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun K _ => ?_)
  by_cases h : y ∈ M.piece K
  · rw [Set.indicator_of_mem h]
    exact (hC K y (CellCert.GivenModel.piece_sub M K h)).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact le_max_right _ _

theorem piecewise_induct {E : Type*} [AddCommMonoid E] (M : CellMesh) (f : Fin M.cellCount → Space → E)
    (p : E → Prop) (h0 : p 0) (hadd : ∀ a b, p a → p b → p (a + b)) (y : Space)
    (hf : ∀ K, y ∈ M.piece K → p (f K y)) : p (M.piecewise f y) := by
  unfold CellMesh.piecewise
  refine Finset.sum_induction _ p hadd h0 fun K _ => ?_
  by_cases h : y ∈ M.piece K
  · rw [Set.indicator_of_mem h]
    exact hf K h
  · rw [Set.indicator_of_notMem h]
    exact h0

end Breakdown.FracInternal.GivenModelModelFrame

namespace Breakdown.FracInternal.GivenModelModelFrame

open CellCert CellCert.GivenModel CellCert.CellAnalysis SteadyCert

def zSign (a : Fin 3) : ℝ := if a = 2 then -1 else 1

def mirrorLin : Space →ₗ[ℝ] Space where
  toFun := mirror
  map_add' u w := by
    ext i
    fin_cases i <;> simp [mirror]; ring
  map_smul' s u := by
    ext i
    fin_cases i <;> simp [mirror]

theorem mirrorLin_apply (y : Space) : mirrorLin y = mirror y := rfl

theorem frame_mirror (θ : ℝ) (a : Fin 3) : mirror (frameUnit θ a) = zSign a • frameUnit θ a := by
  fin_cases a <;> ext i <;> fin_cases i <;> simp [mirror, frameUnit, radialUnit, angularUnit, axialUnit, zSign]

theorem cart_congr (θ : ℝ) {w w' : Fin 3 → ℝ} (h : ∀ a, w a = w' a) : cartOfFrame θ w = cartOfFrame θ w' := by
  rw [show w = w' from funext h]

theorem cartOp_congr (θ : ℝ) {M M' : Fin 3 → Fin 3 → ℝ} (h : ∀ a b, M a b = M' a b) (u : Space) :
    cartOpOfFrame θ M u = cartOpOfFrame θ M' u := by
  rw [show M = M' from funext fun a => funext fun b => h a b]

theorem cart_mirror (θ : ℝ) (w : Fin 3 → ℝ) :
    mirror (cartOfFrame θ w) = cartOfFrame θ (fun a => zSign a * w a) := by
  rw [← mirrorLin_apply]
  unfold cartOfFrame
  simp only [map_sum, map_smul, mirrorLin_apply, frame_mirror, smul_smul]
  exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]

theorem cart_smul (s θ : ℝ) (w : Fin 3 → ℝ) : s • cartOfFrame θ w = cartOfFrame θ (fun a => s * w a) := by
  simp [cartOfFrame, Finset.smul_sum, smul_smul]

theorem cartOp_mirror (θ : ℝ) (M : Fin 3 → Fin 3 → ℝ) (u : Space) :
    mirror (cartOpOfFrame θ M (mirror u)) = cartOpOfFrame θ (fun a b => zSign a * zSign b * M a b) u := by
  rw [cartOp_apply, cartOp_apply, ← mirrorLin_apply]
  simp only [map_sum, map_smul, mirrorLin_apply, frame_mirror, SteadyCert.inner_mirror_right, real_inner_smul_left, smul_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  ring

theorem cartOp_smul (s θ : ℝ) (M : Fin 3 → Fin 3 → ℝ) (u : Space) :
    s • cartOpOfFrame θ M u = cartOpOfFrame θ (fun a b => s * M a b) u := by
  rw [cartOp_apply, cartOp_apply]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  ring

theorem vectorSign_mirror {y : Space} (hy : cylHeight y ≠ 0) (a : Fin 3) :
    vectorSign (mirror y) a = zSign a * vectorSign y a := by
  unfold vectorSign zSign
  rw [CellCert.CellAnalysis.cylHeight_mirror]
  rcases lt_or_gt_of_ne hy with h | h
  · have h' : ¬ (-cylHeight y < 0) := by linarith
    fin_cases a <;> simp [h, h']
  · have h' : -cylHeight y < 0 := by linarith
    have h'' : ¬ (cylHeight y < 0) := by linarith
    fin_cases a <;> simp [h', h'']

theorem pseudoSign_mirror {y : Space} (hy : cylHeight y ≠ 0) (a : Fin 3) :
    pseudoSign (mirror y) a = -(zSign a * pseudoSign y a) := by
  unfold pseudoSign vectorSign zSign
  rw [CellCert.CellAnalysis.cylHeight_mirror]
  rcases lt_or_gt_of_ne hy with h | h
  · have h' : ¬ (-cylHeight y < 0) := by linarith
    fin_cases a <;> simp [h, h']
  · have h' : -cylHeight y < 0 := by linarith
    have h'' : ¬ (cylHeight y < 0) := by linarith
    fin_cases a <;> simp [h', h'']

theorem harmonic_mirror (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → CellPoly d) (y : Space) :
    harmonicValue m P (mirror y) = harmonicValue m P y := by
  rw [harmonicValue_eq, harmonicValue_eq, CellCert.CellAnalysis.cylRadius_mirror, CellCert.CellAnalysis.cylHeight_mirror, abs_neg, CellCert.CellAnalysis.cylAngle_mirror]

theorem vectorOf_mirror (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → CellPoly d) {y : Space} (hy : cylHeight y ≠ 0) :
    vectorOf m P (mirror y) = (1 : ℝ) • mirror (vectorOf m P y) := by
  unfold vectorOf
  rw [cart_mirror, cart_smul, CellCert.CellAnalysis.cylAngle_mirror]
  apply cart_congr
  intro a
  rw [vectorSign_mirror hy, harmonic_mirror]
  ring

theorem pseudoOf_mirror (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → CellPoly d) {y : Space} (hy : cylHeight y ≠ 0) :
    pseudoOf m P (mirror y) = (-1 : ℝ) • mirror (pseudoOf m P y) := by
  unfold pseudoOf
  rw [cart_mirror, cart_smul, CellCert.CellAnalysis.cylAngle_mirror]
  apply cart_congr
  intro a
  rw [pseudoSign_mirror hy, harmonic_mirror]
  ring

theorem tensorOf_mirror (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → Fin 3 → CellPoly d) {y : Space}
    (hy : cylHeight y ≠ 0) (u : Space) :
    tensorOf m P (mirror y) u = (1 : ℝ) • mirror (tensorOf m P y (mirror u)) := by
  unfold tensorOf
  rw [cartOp_mirror, cartOp_smul, CellCert.CellAnalysis.cylAngle_mirror]
  apply cartOp_congr
  intro a b
  rw [vectorSign_mirror hy, vectorSign_mirror hy, harmonic_mirror]
  ring

theorem pseudoTensorOf_mirror (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → Fin 3 → CellPoly d) {y : Space}
    (hy : cylHeight y ≠ 0) (u : Space) :
    pseudoTensorOf m P (mirror y) u = (-1 : ℝ) • mirror (pseudoTensorOf m P y (mirror u)) := by
  unfold pseudoTensorOf
  rw [cartOp_mirror, cartOp_smul, CellCert.CellAnalysis.cylAngle_mirror]
  apply cartOp_congr
  intro a b
  rw [pseudoSign_mirror hy, vectorSign_mirror hy, harmonic_mirror]
  ring

theorem mem_region_mirror (M : CellMesh) (y : Space) : mirror y ∈ M.region ↔ y ∈ M.region := by
  simp only [CellMesh.region, CellBox.solid, Set.mem_iUnion, Set.mem_ofPred_eq, CellCert.CellAnalysis.cylRadius_mirror, CellCert.CellAnalysis.cylHeight_mirror,
    abs_neg]

theorem piecewise_mirror_vec (M : CellMesh) (f g : Fin M.cellCount → Space → Space) (s : ℝ) (y : Space)
    (hf : ∀ K, y ∈ M.piece K → f K (mirror y) = s • mirror (g K y)) :
    M.piecewise f (mirror y) = s • mirror (M.piecewise g y) := by
  unfold CellMesh.piecewise
  rw [SteadyCert.mirror_fsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  have e := CellCert.GivenModel.piece_iff M K (CellCert.CellAnalysis.cylRadius_mirror y) (by rw [CellCert.CellAnalysis.cylHeight_mirror, abs_neg])
  by_cases h : y ∈ M.piece K
  · rw [Set.indicator_of_mem (e.2 h), Set.indicator_of_mem h, hf K h]
  · rw [Set.indicator_of_notMem (fun h' => h (e.1 h')), Set.indicator_of_notMem h, SteadyCert.mirror_zero, smul_zero]

theorem piecewise_mirror_op (M : CellMesh) (f g : Fin M.cellCount → Space → (Space →L[ℝ] Space)) (s : ℝ)
    (y : Space) (hf : ∀ K, y ∈ M.piece K → ∀ u, f K (mirror y) u = s • mirror (g K y (mirror u))) (u : Space) :
    M.piecewise f (mirror y) u = s • mirror (M.piecewise g y (mirror u)) := by
  unfold CellMesh.piecewise
  rw [sum_apply, sum_apply, SteadyCert.mirror_fsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  have e := CellCert.GivenModel.piece_iff M K (CellCert.CellAnalysis.cylRadius_mirror y) (by rw [CellCert.CellAnalysis.cylHeight_mirror, abs_neg])
  by_cases h : y ∈ M.piece K
  · rw [Set.indicator_of_mem (e.2 h), Set.indicator_of_mem h, hf K h]
  · rw [Set.indicator_of_notMem (fun h' => h (e.1 h')), Set.indicator_of_notMem h, zero_apply,
      zero_apply, SteadyCert.mirror_zero, smul_zero]

end Breakdown.FracInternal.GivenModelModelFrame
