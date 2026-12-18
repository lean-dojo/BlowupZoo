/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Torus.Averages
public import NavierStokes.Torus
public import NavierStokes.Analysis.Calculus.ODE.Joint

/-!
# Slot solves on a common torus

Section 6.3 represents the fields of overlapping bands on one common torus `H`, related to a
band torus by a power `J_g^Δ` of the cat map (6.2), (6.18). Each copy of a label rectangle has
native coordinates, and the source of the forced linear equation is evaluated along the copy
path of (6.21) through these coordinates. The unique solve with zero initial data commutes
with deck translations, so the cut-off sum of copies descends to the common torus, as in the
proof of Proposition 7.2. Only periodicity on the coarsest torus is used. The last part bounds
the covering changes and sets up the projected tangent equation of Proposition 7.2.

## Main definitions

* `coverPower`: the covering change `J_g^d` across `d` band levels.
* `Geometry`: the native basis, center and gap of a level, with its `coordinates`, `point` and
  copy `path`.
* `LinearData`: the coefficients and forcing map of a forced linear equation along the copy
  path.
* `LinearData.anchoredSolve`, `LinearData.copySolve`: the Volterra solution with zero entry data
  and its value at the current slot coordinate.
* `TangentData`, `TangentData.linearData`: the projected tangent equation of Proposition 7.2.

## Main results

* `LinearData.copySolve_deck`: for a periodic source the copy solve is invariant under deck
  translations.
* `LinearData.copySolve_zero_of_source_zero`: the copy solve vanishes when the source vanishes
  along the path.
* `finite_copy_cutoffs`: on a bounded set only finitely many copy cutoffs are nonzero.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.3: equations (6.18) and (6.21), and the descent to the common torus in the proof of
  Proposition 7.2.
-/

public section

noncomputable section

namespace NavierStokes.CommonCoverSolve

open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators InnerProductSpace
open TorusInverse

/-- The cat map `J_g = [[3, 1], [1, 5]]` of (6.2) as a linear equivalence of the plane. -/
noncomputable def coverEquiv : Plane ≃L[ℝ] Plane :=
  TorusAverages.slotChart (3, 1) (1, 5) (by norm_num)

/-- The linear equivalence is the slot cover map. -/
theorem coverEquiv_apply (Y : Plane) : coverEquiv Y = SlotGeometry.cover Y := by
  rw [coverEquiv, TorusAverages.slotChart_apply, SlotGeometry.cover_apply]
  ext <;> simp [mul_comm]

/-- The power `J_g^d`, the covering change across `d` band levels. -/
noncomputable def coverPower : ℕ → Plane ≃L[ℝ] Plane
  | 0 => ContinuousLinearEquiv.refl ℝ Plane
  | d + 1 => (coverPower d).trans coverEquiv

/-- The covering power is the `d`-th power of the cover map. -/
theorem coverPower_apply (d : ℕ) (Y : Plane) :
    coverPower d Y = (SlotGeometry.cover ^ d) Y := by
  induction d with
  | zero => rfl
  | succ d ih =>
      change coverEquiv (coverPower d Y) = _
      rw [coverEquiv_apply, ih, pow_succ', _root_.mul_apply_eq_comp]

/-- The action `k ↦ J_g k` of the cover on lattice indices. -/
noncomputable def indexMap (k : Frequency) : Frequency :=
  (3 * k.1 + k.2, k.1 + 5 * k.2)

/-- The action of `J_g^d` on lattice indices. -/
noncomputable def coverIndex (d : ℕ) (k : Frequency) : Frequency := indexMap^[d] k

/-- The covering power maps lattice points to lattice points. -/
theorem coverPower_lattice (d : ℕ) (k : Frequency) :
    coverPower d (TorusAverages.latticePoint k) =
      TorusAverages.latticePoint (coverIndex d k) := by
  induction d with
  | zero => rfl
  | succ d ih =>
      change coverEquiv (coverPower d (TorusAverages.latticePoint k)) = _
      rw [ih, coverEquiv_apply, SlotGeometry.cover_apply]
      simp only [coverIndex, Function.iterate_succ_apply']
      ext <;> simp [TorusAverages.latticePoint, indexMap]

/-- Fixed geometry for a level whose gap above the common coarsest level is
`gap`. The columns of `basis` are the native radial and transverse vectors. -/
structure Geometry where
  /-- The number of band levels above the common coarsest level. -/
  gap : ℕ
  /-- The native basis, with columns the radial and transverse vectors. -/
  basis : Plane ≃L[ℝ] Plane
  /-- The center of the native rectangle. -/
  center : Plane

namespace Geometry

variable (g : Geometry)

/-- The native coordinates of `Y` in copy `k`: `B⁻¹(J_g^gap Y - center - k)`. -/
@[expose] noncomputable def coordinates (k : Frequency) (Y : Plane) : Plane :=
  g.basis.symm (coverPower g.gap Y - g.center - TorusAverages.latticePoint k)

/-- The point with native coordinates `z` in copy `k`. -/
noncomputable def point (k : Frequency) (z : Plane) : Plane :=
  (coverPower g.gap).symm (g.center + TorusAverages.latticePoint k + g.basis z)

/-- Native coordinates invert the point map. -/
theorem coordinates_point (k : Frequency) (z : Plane) :
    g.coordinates k (g.point k z) = z := by
  unfold coordinates point
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have h : g.center + TorusAverages.latticePoint k + g.basis z - g.center -
      TorusAverages.latticePoint k = g.basis z := by abel
  rw [h, ContinuousLinearEquiv.symm_apply_apply]

/-- The point map inverts native coordinates. -/
theorem point_coordinates (k : Frequency) (Y : Plane) :
    g.point k (g.coordinates k Y) = Y := by
  unfold point coordinates
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have h : g.center + TorusAverages.latticePoint k +
      (coverPower g.gap Y - g.center - TorusAverages.latticePoint k) = coverPower g.gap Y := by abel
  rw [h, ContinuousLinearEquiv.symm_apply_apply]

/-- The point map is affine in the native coordinates. -/
theorem point_add (k : Frequency) (z h : Plane) :
    g.point k (z + h) = g.point k z + (coverPower g.gap).symm (g.basis h) := by
  simp only [point, map_add, add_assoc]

/-- The copy path: keep the first native coordinate of `Y` and set the second to `η`. -/
noncomputable def path (k : Frequency) (Y : Plane) (eta : ℝ) : Plane :=
  g.point k ((g.coordinates k Y).1, eta)

/-- The native coordinates along the copy path. -/
theorem coordinates_path (k : Frequency) (Y : Plane) (eta : ℝ) :
    g.coordinates k (g.path k Y eta) = ((g.coordinates k Y).1, eta) :=
  g.coordinates_point k _

/-- The copy path at the current native time returns `Y`. -/
theorem path_current (k : Frequency) (Y : Plane) :
    g.path k Y (g.coordinates k Y).2 = Y :=
  g.point_coordinates k Y

/-- The copy-path formula (6.21) in the common coarsest coordinates, where the final native
basis vector is `v_t`. -/
theorem path_eq_shift (k : Frequency) (Y : Plane) (eta : ℝ) :
    g.path k Y eta = Y + (coverPower g.gap).symm
      ((eta - (g.coordinates k Y).2) • g.basis (0, 1)) := by
  let z := g.coordinates k Y
  have hz : (z.1, eta) = z + (eta - z.2) • (0, 1) := by
    ext <;> simp [z]
  change g.point k (z.1, eta) = _
  rw [hz, g.point_add, map_smul]
  rw [g.point_coordinates]

/-- A deck translation of the covering index translates the point by a lattice vector. -/
private theorem point_deck (k n : Frequency) (z : Plane) :
    g.point (k + coverIndex g.gap n) z = g.point k z + TorusAverages.latticePoint n := by
  have h : g.center + TorusAverages.latticePoint (k + coverIndex g.gap n) + g.basis z =
      (g.center + TorusAverages.latticePoint k + g.basis z) +
        coverPower g.gap (TorusAverages.latticePoint n) := by
    rw [TorusAverages.latticePoint_add, coverPower_lattice]
    abel
  unfold point
  rw [h, map_add, ContinuousLinearEquiv.symm_apply_apply]

/-- Native coordinates are invariant under simultaneous deck translation of index and point. -/
theorem coordinates_deck (k n : Frequency) (Y : Plane) :
    g.coordinates (k + coverIndex g.gap n) (Y + TorusAverages.latticePoint n) =
      g.coordinates k Y := by
  have h : g.point (k + coverIndex g.gap n) (g.coordinates k Y) =
      Y + TorusAverages.latticePoint n := by
    rw [g.point_deck, g.point_coordinates]
  rw [← h, g.coordinates_point]

/-- Native coordinates are smooth. -/
theorem coordinates_contDiff (k : Frequency) : ContDiff ℝ ∞ (g.coordinates k) :=
  g.basis.symm.contDiff.comp
    (((coverPower g.gap).contDiff.sub contDiff_const).sub contDiff_const)

/-- The point map is smooth. -/
private theorem point_contDiff (k : Frequency) : ContDiff ℝ ∞ (g.point k) :=
  (coverPower g.gap).symm.contDiff.comp (contDiff_const.add g.basis.contDiff)

/-- The copy path is jointly smooth in the point and the time. -/
theorem path_contDiff (k : Frequency) :
    ContDiff ℝ ∞ (fun z : Plane × ℝ ↦ g.path k z.1 z.2) :=
  (g.point_contDiff k).comp
    (((g.coordinates_contDiff k).comp contDiff_fst).fst.prodMk contDiff_snd)

end Geometry

/-! ## Forced linear equations on the copy paths -/

/-- Native coefficients and a native linear conversion of an ambient source, which is a
function on the common coarsest coordinates. The tangent-frame projection may therefore depend
on the native slot. -/
structure LinearData (P V E : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The linear coefficient of the equation. -/
  coefficient : P × Plane → E →L[ℝ] E
  /-- The operator applied to the source. -/
  forcingMap : P × Plane → V →L[ℝ] E
  /-- The source on the common coarsest coordinates. -/
  source : P × Plane → V

/-- Periodicity of `f(p, ·)` on the coarsest torus. -/
def PeriodicAt {P V : Type} (f : P × Plane → V) (p : P) : Prop :=
  ∀ Y : Plane, ∀ n : Frequency,
    f (p, Y + TorusAverages.latticePoint n) = f (p, Y)

section Paths

variable {P V E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LinearData

variable (d : LinearData P V E) (g : Geometry)

/-- The coefficient at the native coordinates of the copy path. -/
@[expose] noncomputable def coefficientAlong (k : Frequency) (w : (P × Plane) × ℝ) : E →L[ℝ] E :=
  d.coefficient (w.1.1, ((g.coordinates k w.1.2).1, w.2))

/-- The forcing: the forcing map at native coordinates applied to the source on the copy path. -/
@[expose] noncomputable def forcingAlong (k : Frequency) (w : (P × Plane) × ℝ) : E :=
  d.forcingMap (w.1.1, ((g.coordinates k w.1.2).1, w.2))
    (d.source (w.1.1, g.path k w.1.2 w.2))

end LinearData

/-- Compact path families agree when their slices agree on the interval. The two families may
have different parameter spaces. -/
theorem pathFamily_congr_slice {Q Q' W : Type}
    [NormedAddCommGroup W] {a b : ℝ} (F : Q × ℝ → W) (G : Q' × ℝ → W) (p : Q) (q : Q')
    (h : ∀ t : Icc a b, F (p, t) = G (q, t)) :
    CompactSmoothFamily.family (Icc a b) F p = CompactSmoothFamily.family (Icc a b) G q := by
  have heq : (fun t : Icc a b ↦ F (p, t)) = fun t : Icc a b ↦ G (q, t) :=
    funext h
  unfold CompactSmoothFamily.family
  rw [heq]

namespace LinearData

variable [CompleteSpace E] {a b : ℝ}
variable (d : LinearData P V E) (g : Geometry) (hab : a ≤ b)

/-- The coefficient path of copy `k` on `[a, b]`. -/
@[expose] noncomputable def coefficientPath (k : Frequency) (p : P × Plane) :
    ParametricODE.Coefficient a b E := CompactSmoothFamily.family (Icc a b)
      (d.coefficientAlong g k) p

/-- The forcing path of copy `k` on `[a, b]`. -/
@[expose] noncomputable def forcingPath (k : Frequency) (p : P × Plane) :
    ParametricODE.Curve a b E := CompactSmoothFamily.family (Icc a b) (d.forcingAlong g k) p

/-- The Volterra solution, with zero entry data, evaluated along the
copy path anchored at the current common coordinate. -/
@[expose] noncomputable def anchoredSolve (k : Frequency) (p : P × Plane) (s : ℝ) : E :=
  ParametricODE.solutionExtension hab (d.coefficientPath g k p) 0 (d.forcingPath g k p) s

/-- Value of the constructed solution at the current native slot coordinate. -/
@[expose] noncomputable def copySolve (k : Frequency) (p : P × Plane) : E :=
  d.anchoredSolve g hab k p (g.coordinates k p.2).2

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- For a periodic source, the copy solve is invariant under deck translations. -/
theorem copySolve_deck (k n : Frequency) (p : P) (hp : PeriodicAt d.source p) (Y : Plane) :
    d.copySolve g hab (k + coverIndex g.gap n) (p, Y + TorusAverages.latticePoint n) =
      d.copySolve g hab k (p, Y) := by
  let Y' := Y + TorusAverages.latticePoint n
  have hA : d.coefficientPath (a := a) (b := b) g (k + coverIndex g.gap n) (p, Y') =
      d.coefficientPath g k (p, Y) :=
    pathFamily_congr_slice _ _ _ _ fun s ↦ by simp only [coefficientAlong, Y', g.coordinates_deck]
  have hF : d.forcingPath (a := a) (b := b) g (k + coverIndex g.gap n) (p, Y') =
      d.forcingPath g k (p, Y) := pathFamily_congr_slice _ _ _ _ fun s ↦ by
    simp only [forcingAlong, Y', g.coordinates_deck, Geometry.path, g.point_deck, hp _ n]
  unfold copySolve anchoredSolve
  rw [g.coordinates_deck, hA, hF]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Along the path, the copy solve is the anchored solve. -/
theorem copySolve_path (k : Frequency) (p : P) (Y : Plane) (s : ℝ) :
    d.copySolve g hab k (p, g.path k Y s) = d.anchoredSolve g hab k (p, Y) s := by
  have hA : d.coefficientPath (a := a) (b := b) g k (p, g.path k Y s) =
      d.coefficientPath g k (p, Y) :=
    pathFamily_congr_slice _ _ _ _ fun t ↦ by simp only [coefficientAlong, g.coordinates_path]
  have hF : d.forcingPath (a := a) (b := b) g k (p, g.path k Y s) =
      d.forcingPath g k (p, Y) := pathFamily_congr_slice _ _ _ _ fun t ↦ by
    simp only [forcingAlong, Geometry.path, g.coordinates_point]
  unfold copySolve anchoredSolve
  rw [g.coordinates_path, hA, hF]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The anchored solve has zero initial data. -/
theorem anchoredSolve_initial (k : Frequency) (p : P × Plane) :
    d.anchoredSolve g hab k p a = 0 := by
  simp [anchoredSolve, ParametricODE.solutionExtension]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The copy solve vanishes when the source vanishes along the path. -/
theorem copySolve_zero_of_source_zero (k : Frequency) (p : P) (Y : Plane)
    (hf : ∀ s ∈ Icc a b, d.source (p, g.path k Y s) = 0) :
    d.copySolve g hab k (p, Y) = 0 := by
  have hF : d.forcingPath (a := a) (b := b) g k (p, Y) = 0 := by
    rw [forcingPath, pathFamily_congr_slice _ (fun _ : (P × Plane) × ℝ ↦ (0 : E)) _ (p, Y)
      fun s ↦ by simp only [forcingAlong, hf s s.property, map_zero]]
    ext t
    rw [CompactSmoothFamily.family_apply (Icc a b) _ _ continuous_const]
    rfl
  have hsol : ParametricODE.solution hab (d.coefficientPath g k (p, Y)) 0 0 = 0 := by
    simp [ParametricODE.solution, ParametricODE.source]
  have happ :
      ParametricODE.applyCoefficient (d.coefficientPath (a := a) (b := b) g k (p, Y)) 0 = 0 := by
    ext t
    simp [ParametricODE.applyCoefficient]
  simp [copySolve, anchoredSolve, hF, ParametricODE.solutionExtension, hsol, happ,
    ParametricODE.extend]

end LinearData

namespace Geometry

/-- The path argument is smooth. -/
theorem pathArgument_contDiff (g : Geometry) (k : Frequency) :
    ContDiff ℝ ∞ (fun w : (P × Plane) × ℝ ↦ (w.1.1, g.path k w.1.2 w.2)) := by
  have hp : ContDiff ℝ ∞ (fun w : (P × Plane) × ℝ ↦ w.1.1) := contDiff_fst.fst
  have ht : ContDiff ℝ ∞ (fun w : (P × Plane) × ℝ ↦ ((g.coordinates k w.1.2).1, w.2)) :=
    ((g.coordinates_contDiff k).comp contDiff_fst.snd).fst.prodMk contDiff_snd
  exact hp.prodMk ((g.point_contDiff k).comp ht)

end Geometry

/-! ## Localization and the common-torus field -/

namespace Geometry

/-- On a bounded set only finitely many copy cutoffs are nonzero. -/
theorem finite_copy_cutoffs (g : Geometry) {κ : Plane → ℝ}
    (hκ : HasCompactSupport κ) (R : ℝ) :
    ∃ s : Finset Frequency, ∀ Y : Plane, ‖Y‖ ≤ R →
      ∀ k : Frequency, k ∉ s → κ (g.coordinates k Y) = 0 := by
  classical
  obtain ⟨s, hs⟩ := TorusAverages.finite_translates_on_ball
    (TorusAverages.nativeField_hasCompactSupport g.basis g.center hκ) ((6 : ℝ) ^ g.gap * R)
  refine ⟨s.image Neg.neg, ?_⟩
  intro Y hY k hk
  have hneg : TorusAverages.latticePoint (-k) = -TorusAverages.latticePoint k := by
    ext <;> simp [TorusAverages.latticePoint]
  have ht : κ (g.coordinates k Y) = TorusAverages.nativeField g.basis g.center κ
      (TorusAverages.latticePoint (-k) + coverPower g.gap Y) := by
    unfold coordinates TorusAverages.nativeField
    rw [hneg]
    congr 2
    abel
  rw [ht]
  apply hs _ ((coverPower_apply g.gap Y ▸ SlotGeometry.norm_cover_pow_le g.gap Y).trans
    (mul_le_mul_of_nonneg_left hY (by positivity))) (-k)
  intro hneg
  exact hk (Finset.mem_image.mpr ⟨-k, hneg, neg_neg k⟩)

end Geometry

end Paths

/-! ## Bounded covering gaps and derivative costs -/

/-- A bound for the covering powers and their inverses up to gap `D`. -/
noncomputable def coveringBound (D : ℕ) : ℝ :=
  1 + ∑ d ∈ Finset.range (D + 1),
    (‖(coverPower d : Plane →L[ℝ] Plane)‖ + ‖((coverPower d).symm : Plane →L[ℝ] Plane)‖)

/-- The covering bound is positive. -/
theorem coveringBound_pos (D : ℕ) : 0 < coveringBound D := by cas

private theorem norm_add_norm_le_coveringBound {d D : ℕ} (hd : d ≤ D) :
    ‖(coverPower d : Plane →L[ℝ] Plane)‖ + ‖((coverPower d).symm : Plane →L[ℝ] Plane)‖ ≤
      coveringBound D :=
  (Finset.single_le_sum (f := fun i ↦ ‖(coverPower i : Plane →L[ℝ] Plane)‖ +
      ‖((coverPower i).symm : Plane →L[ℝ] Plane)‖) (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).trans (le_add_of_nonneg_left zero_le_one)

/-- Covering powers up to gap `D` are bounded by the covering bound. -/
theorem coveringNorm_le_bound {d D : ℕ} (hd : d ≤ D) :
    ‖(coverPower d : Plane →L[ℝ] Plane)‖ ≤ coveringBound D :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (norm_add_norm_le_coveringBound hd)

/-- Inverse covering powers up to gap `D` are bounded by the covering bound. -/
theorem inverseCoveringNorm_le_bound {d D : ℕ} (hd : d ≤ D) :
    ‖((coverPower d).symm : Plane →L[ℝ] Plane)‖ ≤ coveringBound D :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (norm_add_norm_le_coveringBound hd)

namespace Geometry

variable (g : Geometry)

/-- The linear part of the native coordinates. -/
noncomputable def coordinateLinear : Plane →L[ℝ] Plane :=
  (g.basis.symm : Plane →L[ℝ] Plane).comp (coverPower g.gap : Plane →L[ℝ] Plane)

/-- The linear part of the point map. -/
noncomputable def pointLinear : Plane →L[ℝ] Plane :=
  ((coverPower g.gap).symm : Plane →L[ℝ] Plane).comp (g.basis : Plane →L[ℝ] Plane)

/-- Native coordinates are affine. -/
theorem coordinates_eq_affine (k : Frequency) (Y : Plane) :
    g.coordinates k Y = g.coordinates k 0 + g.coordinateLinear Y := by
  simp only [coordinates, coordinateLinear, ContinuousLinearMap.comp_apply, map_sub, map_zero]
  simp only [ContinuousLinearEquiv.coe_coe]
  abel

/-- The linear part of the native coordinates is bounded through the covering bound. -/
theorem norm_coordinateLinear_le {D : ℕ} (hd : g.gap ≤ D) :
    ‖g.coordinateLinear‖ ≤ ‖(g.basis.symm : Plane →L[ℝ] Plane)‖ * coveringBound D :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (coveringNorm_le_bound hd) (norm_nonneg _))

/-- The linear part of the point map is bounded through the covering bound. -/
theorem norm_pointLinear_le {D : ℕ} (hd : g.gap ≤ D) :
    ‖g.pointLinear‖ ≤ coveringBound D * ‖(g.basis : Plane →L[ℝ] Plane)‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (inverseCoveringNorm_le_bound hd) (norm_nonneg _))

end Geometry

/-! ## Concrete projected tangent equation -/

/-- The operator `-proj_{n⊥}`, minus the projection orthogonal to `n`. -/
@[expose] noncomputable def negativeTangentProjection {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (n : H) : H →L[ℝ] H :=
  -(ContinuousLinearMap.id ℝ H - (innerSL ℝ n).smulRight ((⟪n, n⟫_ℝ)⁻¹ • n))

/-- Evaluation of the negative tangent projection. -/
theorem negativeTangentProjection_apply {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (n x : H) :
    negativeTangentProjection n x = -TangentProjection.tangentProj n x := by
  simp only [negativeTangentProjection, _root_.neg_apply,
    _root_.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul,
    TangentProjection.tangentProj, div_eq_mul_inv]

/-- All quantities in the projected tangent equation, before solving.
The native normal and its slot derivative are explicit input fields. -/
structure TangentData (P H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- The native normal `n_Φ`. -/
  normal : P × Plane → H
  /-- The slot derivative of the normal. -/
  normalDot : P × Plane → H
  /-- The linear action `A_Φ`. -/
  action : P × Plane → H →L[ℝ] H
  /-- The damping coefficient. -/
  damping : P × Plane → ℝ
  /-- The source `f`. -/
  source : P × Plane → H

namespace TangentData

variable {P H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (t : TangentData P H) (g : Geometry) {a b : ℝ} (hab : a ≤ b)

/-- The forced linear equation of the projected tangent equation. -/
@[expose] noncomputable def linearData : LinearData P H H where
  coefficient z := TangentODE.projectedOperator (t.normal z) (t.normalDot z)
    (t.action z) (t.damping z)
  forcingMap z := negativeTangentProjection (t.normal z)
  source := t.source

end TangentData

end NavierStokes.CommonCoverSolve
