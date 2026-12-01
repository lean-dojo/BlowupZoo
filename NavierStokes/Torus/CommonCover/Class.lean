/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus.CommonCover.Solve
import NavierStokes.Torus.Coordinates.GraphBounds
import NavierStokes.Profiles.Similarity.Homogeneity
import CAS.CEGA

/-!
# Uniform stripped jets on a common cover

Section 6.3 evaluates the source of the copy solve along the path `H_w` of (6.21) on the
common torus, and (6.22) records that `H ↦ H_w` is affine with `D_H H_w = I - v_t λ_t` and
`D_H v = O(S_*)`. The two argument maps here include the integration time as a variable.
Their affine derivatives, the native time scale `c_i`, and adjacent-band changes give
estimates whose constants are fixed before the band, copy, and source, as Proposition 7.2
requires. No native periodicity of the source is used.

## Main definitions

* `sourceArgument`, `currentArgument`: the affine argument maps of the source and of the
  current slot.
* `argumentCost`, `bandArgumentCost`: the common bound for their linear parts, and a
  band-independent bound for it.
* `bandGeometry`: the common-cover geometry of a band.
* `sourceStrip`: the strip whose weights depend only on the slow parameter.

## Main results

* `norm_sourceLinear_le`, `norm_currentLinear_le`: the linear parts are bounded by the argument
  cost.
* `bandGeometry_argumentCost_le`: the argument cost of band `n` is at most
  `bandArgumentCost * S_n`.
* `norm_affine_jet_le_on`: jets of `f (c + L x)` are bounded by jets of `f` times `‖L‖^j`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.3: equations (6.21) and (6.22).
-/

namespace NavierStokes.CommonCoverClass

noncomputable section

open Set Function
open scoped ContDiff BigOperators Topology
open TorusInverse

/-- Short name for the geometry of a common-cover solve. -/
abbrev CCS := CommonCoverSolve.Geometry

section Arguments

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Joint slow/common-coordinate/integration-time space. -/
abbrev Joint (P : Type) := (P × Plane) × ℝ

/-- The source argument `(p, Y_s)`, the source evaluated along the copy path at time `s`. -/
noncomputable def sourceArgument (g : CCS) (k : Frequency) (w : Joint P) : P × Plane :=
  (w.1.1, g.path k w.1.2 w.2)

/-- The linear part of the source argument. -/
noncomputable def sourceLinear (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (g : CCS) : Joint P →L[ℝ] P × Plane :=
  ((ContinuousLinearMap.fst ℝ P Plane).comp (ContinuousLinearMap.fst ℝ (P × Plane) ℝ)).prod
    (g.pointLinear.comp (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (g.coordinateLinear.comp ((ContinuousLinearMap.snd ℝ P Plane).comp
        (ContinuousLinearMap.fst ℝ (P × Plane) ℝ)))).prod
      (ContinuousLinearMap.snd ℝ (P × Plane) ℝ)))

/-- Evaluation of the linear part of the source argument. -/
@[simp] private theorem sourceLinear_apply (g : CCS) (w : Joint P) :
    sourceLinear P g w =
      (w.1.1, g.pointLinear ((g.coordinateLinear w.1.2).1, w.2)) := rfl

/-- The source argument is affine. -/
theorem sourceArgument_affine (g : CCS) (k : Frequency) (w : Joint P) :
    sourceArgument g k w = sourceArgument g k 0 + sourceLinear P g w := by
  have ha : ((g.coordinates k w.1.2).1, w.2) =
      ((g.coordinates k 0).1, 0) + ((g.coordinateLinear w.1.2).1, w.2) := by
    rw [g.coordinates_eq_affine k w.1.2]
    ext <;> simp
  simp only [sourceArgument, CommonCoverSolve.Geometry.path, ha, g.point_add,
    sourceLinear_apply, CommonCoverSolve.Geometry.pointLinear,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  ext <;> simp

/-- The source argument is smooth. -/
theorem sourceArgument_smooth (g : CCS) (k : Frequency) :
    ContDiff ℝ ∞ (sourceArgument (P := P) g k) := by
  rw [funext (sourceArgument_affine g k)]
  exact contDiff_const.add (sourceLinear P g).contDiff

/-- One common affine cost for both maps. Its value is independent of the
copy index and of the slow parameter space. -/
noncomputable def argumentCost (g : CCS) : ℝ :=
  1 + ‖g.coordinateLinear‖ + ‖g.pointLinear‖ * (1 + ‖g.coordinateLinear‖)

/-- The argument cost is at least one. -/
theorem one_le_argumentCost (g : CCS) : 1 ≤ argumentCost g := by
  unfold argumentCost
  have h : 0 ≤ ‖g.pointLinear‖ * (1 + ‖g.coordinateLinear‖) := by positivity
  linarith [norm_nonneg g.coordinateLinear]

/-- The linear part of the source argument is bounded by the argument cost. -/
theorem norm_sourceLinear_le (g : CCS) : ‖sourceLinear P g‖ ≤ argumentCost g := by
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (one_le_argumentCost g))
  intro w
  rw [sourceLinear_apply, Prod.norm_def]
  have hcoord : ‖(g.coordinateLinear w.1.2).1‖ ≤ ‖g.coordinateLinear‖ * ‖w‖ :=
    (norm_fst_le _).trans ((g.coordinateLinear.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_snd_le w.1).trans (norm_fst_le w)) (norm_nonneg _)))
  have hpair : ‖((g.coordinateLinear w.1.2).1, w.2)‖ ≤
      (1 + ‖g.coordinateLinear‖) * ‖w‖ := by
    rw [Prod.norm_def]
    apply max_le
    · exact hcoord.trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg g.coordinateLinear])
        (norm_nonneg _))
    · exact (norm_snd_le w).trans
        (le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg g.coordinateLinear]))
  have h1 : ‖w‖ ≤ argumentCost g * ‖w‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_argumentCost g)
  apply max_le ((norm_fst_le w.1).trans ((norm_fst_le w).trans h1))
  calc
    _ ≤ ‖g.pointLinear‖ * ‖((g.coordinateLinear w.1.2).1, w.2)‖ := g.pointLinear.le_opNorm _
    _ ≤ ‖g.pointLinear‖ * ((1 + ‖g.coordinateLinear‖) * ‖w‖) :=
      mul_le_mul_of_nonneg_left hpair (norm_nonneg _)
    _ ≤ argumentCost g * ‖w‖ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      unfold argumentCost
      linarith [norm_nonneg g.coordinateLinear]

end Arguments

section BandGeometry

/-- The fixed native basis has columns `v_r, v_t`; only the second column is
multiplied by the time coefficient. -/
noncomputable def scaledBasis (B : Plane ≃L[ℝ] Plane) (ci : ℝ) (hci : ci ≠ 0) :
    Plane ≃L[ℝ] Plane := (TorusAverages.transverseChart ci hci).trans B

/-- Evaluation of the scaled basis. -/
theorem scaledBasis_apply (B : Plane ≃L[ℝ] Plane) (ci : ℝ) (hci : ci ≠ 0) (z : Plane) :
    scaledBasis B ci hci z = B (z.1, ci * z.2) := by
  change B (TorusAverages.transverseChart ci hci z) = _
  rw [TorusAverages.transverseChart_apply]

/-- The scaled basis sends the time direction to `c_i` times the second column. -/
theorem scaledBasis_transverse (B : Plane ≃L[ℝ] Plane) (ci : ℝ) (hci : ci ≠ 0) :
    scaledBasis B ci hci (0, 1) = ci • B (0, 1) := by
  rw [scaledBasis_apply, ← map_smul]
  congr 1
  ext <;> simp

/-- The inverse transverse chart has norm at most `1 + |c_i⁻¹|`. -/
theorem norm_inverse_transverseChart_le (ci : ℝ) (hci : ci ≠ 0) :
    ‖((TorusAverages.transverseChart ci hci).symm : Plane →L[ℝ] Plane)‖ ≤ 1 + |ci⁻¹| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [ContinuousLinearEquiv.coe_coe, TorusAverages.transverseChart_symm_apply, Prod.norm_def]
  apply max_le
  · exact (norm_fst_le z).trans
      (le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg (ci⁻¹)]))
  · rw [div_eq_mul_inv, norm_mul, Real.norm_eq_abs (ci⁻¹), mul_comm]
    exact (mul_le_mul_of_nonneg_left (norm_snd_le z) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by linarith : |ci⁻¹| ≤ 1 + |ci⁻¹|) (norm_nonneg _))

/-- The scaled basis is bounded by the native basis when `|c_i| ≤ 1`. -/
private theorem norm_scaledBasis_le (B : Plane ≃L[ℝ] Plane) {ci : ℝ}
    (hci : ci ≠ 0) (habs : |ci| ≤ 1) :
    ‖(scaledBasis B ci hci : Plane →L[ℝ] Plane)‖ ≤ ‖(B : Plane →L[ℝ] Plane)‖ := by
  change ‖(B : Plane →L[ℝ] Plane).comp
    (TorusAverages.transverseChart ci hci : Plane →L[ℝ] Plane)‖ ≤ _
  have hT : ‖(TorusAverages.transverseChart ci hci : Plane →L[ℝ] Plane)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [ContinuousLinearEquiv.coe_coe, TorusAverages.transverseChart_apply, one_mul,
      Prod.norm_def]
    refine max_le (norm_fst_le z) ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right habs (norm_nonneg z.2)).trans (by simpa using norm_snd_le z)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    simpa using mul_le_mul_of_nonneg_left hT (norm_nonneg B.toContinuousLinearMap))

/-- The inverse scaled basis is bounded by `(1 + |c_i⁻¹|) ‖B⁻¹‖`. -/
private theorem norm_inverse_scaledBasis_le (B : Plane ≃L[ℝ] Plane) (ci : ℝ) (hci : ci ≠ 0) :
    ‖((scaledBasis B ci hci).symm : Plane →L[ℝ] Plane)‖ ≤
      (1 + |ci⁻¹|) * ‖(B.symm : Plane →L[ℝ] Plane)‖ := by
  change ‖((TorusAverages.transverseChart ci hci).symm : Plane →L[ℝ] Plane).comp
    (B.symm : Plane →L[ℝ] Plane)‖ ≤ _
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_inverse_transverseChart_le ci hci) (norm_nonneg _))

/-- The common-cover geometry of band `n` with covering gap `gap`, the native basis scaled by the
time coefficient `c_n`. -/
noncomputable def bandGeometry (B : Plane ≃L[ℝ] Plane) (h : ℝ) (n gap : ℕ)
    (center : Plane) : CCS where
  gap := gap
  basis := scaledBasis B (ChartScales.timeCoefficient h n) (ChartScales.timeCoefficient_pos h n).ne'
  center := center

/-- A band-independent bound for the covering and basis norms that enter the argument cost. -/
noncomputable def geometryCost (B : Plane ≃L[ℝ] Plane) (D : ℕ) : ℝ :=
  1 + CommonCoverSolve.coveringBound D * ‖(B : Plane →L[ℝ] Plane)‖ +
    (1 + ChartScales.Tg) * ‖(B.symm : Plane →L[ℝ] Plane)‖ * CommonCoverSolve.coveringBound D

/-- The geometry cost is at least one. -/
private theorem geometryCost_one_le (B : Plane ≃L[ℝ] Plane) (D : ℕ) : 1 ≤ geometryCost B D := by
  have h1 : 0 ≤ CommonCoverSolve.coveringBound D * ‖(B : Plane →L[ℝ] Plane)‖ :=
    mul_nonneg (CommonCoverSolve.coveringBound_pos D).le (norm_nonneg _)
  have h2 : 0 ≤ (1 + ChartScales.Tg) * ‖(B.symm : Plane →L[ℝ] Plane)‖ *
      CommonCoverSolve.coveringBound D := by
    exact mul_nonneg (mul_nonneg (by linarith [ChartScales.Tg_pos]) (norm_nonneg _))
      (CommonCoverSolve.coveringBound_pos D).le
  unfold geometryCost
  linarith

/-- A bound for the argument cost of every band, depending on the fixed native basis and the
covering-gap budget and chosen before the band, center, copy, or source. -/
noncomputable def bandArgumentCost (B : Plane ≃L[ℝ] Plane) (D : ℕ) : ℝ :=
  (1 + geometryCost B D) ^ 2

/-- The band argument cost is at least one. -/
theorem bandArgumentCost_one_le (B : Plane ≃L[ℝ] Plane) (D : ℕ) : 1 ≤ bandArgumentCost B D := by
  have h := geometryCost_one_le B D
  unfold bandArgumentCost
  nlinarith

/-- For `n ≥ 4` and gaps at most `D`, the argument cost of a band is at most the band argument cost
times `S_n`. -/
theorem bandGeometry_argumentCost_le (B : Plane ≃L[ℝ] Plane) {h : ℝ} (hh : 0 ≤ h)
    {n gap D : ℕ} (hn : 4 ≤ n) (hd : gap ≤ D) (center : Plane) :
    argumentCost (bandGeometry B h n gap center) ≤ bandArgumentCost B D * ChartScales.S n := by
  let g := bandGeometry B h n gap center
  have hS : 1 ≤ ChartScales.S n := PhysicalGraphBounds.S_ge_one (by omega)
  have hS0 : 0 < ChartScales.S n := zero_lt_one.trans_le hS
  have hci : |ChartScales.timeCoefficient h n| ≤ 1 := by
    rw [abs_of_pos (ChartScales.timeCoefficient_pos h n)]
    exact (ChartScales.timeCoefficient_bounds h hh hn).2.trans
      ((div_le_one hS0).mpr hS)
  have hinv : 1 + |(ChartScales.timeCoefficient h n)⁻¹| ≤
      (1 + ChartScales.Tg) * ChartScales.S n := by
    rw [abs_of_pos (inv_pos.mpr (ChartScales.timeCoefficient_pos h n))]
    have hb := ChartScales.timeCoefficient_inv_upper h hh hn
    nlinarith
  have hb : ‖(g.basis : Plane →L[ℝ] Plane)‖ ≤ ‖(B : Plane →L[ℝ] Plane)‖ :=
    norm_scaledBasis_le B _ hci
  have hbi : ‖(g.basis.symm : Plane →L[ℝ] Plane)‖ ≤
      ((1 + ChartScales.Tg) * ChartScales.S n) * ‖(B.symm : Plane →L[ℝ] Plane)‖ :=
    (norm_inverse_scaledBasis_le B _ _).trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
  have hC0 : 0 ≤ CommonCoverSolve.coveringBound D := (CommonCoverSolve.coveringBound_pos D).le
  have hK0 : 0 ≤ geometryCost B D := zero_le_one.trans (geometryCost_one_le B D)
  have hT : 0 ≤ (1 + ChartScales.Tg) * ‖(B.symm : Plane →L[ℝ] Plane)‖ *
      CommonCoverSolve.coveringBound D :=
    mul_nonneg (mul_nonneg (by linarith [ChartScales.Tg_pos]) (norm_nonneg _)) hC0
  have hBC := mul_nonneg hC0 (norm_nonneg (B : Plane →L[ℝ] Plane))
  have hcoeff : (1 + ChartScales.Tg) * ‖(B.symm : Plane →L[ℝ] Plane)‖ *
      CommonCoverSolve.coveringBound D ≤ geometryCost B D := by cas
  have hpoint : ‖g.pointLinear‖ ≤ geometryCost B D :=
    ((g.norm_pointLinear_le hd).trans (mul_le_mul_of_nonneg_left hb hC0)).trans
      (by unfold geometryCost; linarith)
  have hcoord : ‖g.coordinateLinear‖ ≤ geometryCost B D * ChartScales.S n := by
    refine (g.norm_coordinateLinear_le hd).trans ?_
    calc
      _ ≤ (((1 + ChartScales.Tg) * ChartScales.S n) * ‖(B.symm : Plane →L[ℝ] Plane)‖) *
          CommonCoverSolve.coveringBound D := mul_le_mul_of_nonneg_right hbi hC0
      _ = ((1 + ChartScales.Tg) * ‖(B.symm : Plane →L[ℝ] Plane)‖ *
          CommonCoverSolve.coveringBound D) * ChartScales.S n := by ring
      _ ≤ geometryCost B D * ChartScales.S n := mul_le_mul_of_nonneg_right hcoeff hS0.le
  change 1 + ‖g.coordinateLinear‖ + ‖g.pointLinear‖ * (1 + ‖g.coordinateLinear‖) ≤ _
  calc
    _ ≤ 1 + geometryCost B D * ChartScales.S n +
        geometryCost B D * (1 + geometryCost B D * ChartScales.S n) := by
      exact add_le_add (add_le_add_right hcoord _) (mul_le_mul hpoint (add_le_add_right hcoord _)
        (by positivity) hK0)
    _ ≤ bandArgumentCost B D * ChartScales.S n := by
      unfold bandArgumentCost
      nlinarith [mul_nonneg hK0 (sub_nonneg.mpr hS)]

end BandGeometry

section CurrentEvaluation

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The current argument: the joint argument with the current slot time reinserted after
solving the joint equation. -/
noncomputable def currentArgument (g : CCS) (k : Frequency) (p : P × Plane) : Joint P :=
  (p, (g.coordinates k p.2).2)

/-- The linear part of the current argument. -/
noncomputable def currentLinear (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (g : CCS) : P × Plane →L[ℝ] Joint P :=
  (ContinuousLinearMap.id ℝ (P × Plane)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (g.coordinateLinear.comp (ContinuousLinearMap.snd ℝ P Plane)))

/-- Evaluation of the linear part of the current argument. -/
@[simp] private theorem currentLinear_apply (g : CCS) (p : P × Plane) :
    currentLinear P g p = (p, (g.coordinateLinear p.2).2) := rfl

/-- The current argument is affine. -/
theorem currentArgument_affine (g : CCS) (k : Frequency) (p : P × Plane) :
    currentArgument g k p = currentArgument g k 0 + currentLinear P g p := by
  simp only [currentArgument, g.coordinates_eq_affine k p.2, currentLinear_apply]
  ext <;> simp

/-- The linear part of the current argument is bounded by the argument cost. -/
theorem norm_currentLinear_le (g : CCS) : ‖currentLinear P g‖ ≤ argumentCost g := by
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (one_le_argumentCost g))
  intro p
  rw [currentLinear_apply, Prod.norm_def]
  refine max_le (le_mul_of_one_le_left (norm_nonneg _) (one_le_argumentCost g)) ?_
  have hc : ‖g.coordinateLinear‖ ≤ argumentCost g := by
    unfold argumentCost
    have hp : 0 ≤ ‖g.pointLinear‖ * (1 + ‖g.coordinateLinear‖) := by positivity
    linarith
  exact (norm_snd_le (g.coordinateLinear p.2)).trans ((g.coordinateLinear.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))))

end CurrentEvaluation

section ClassTransport

variable {X Y V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On an open set, jets of `f(c + Lx)` are bounded by jets of `f` times `‖L‖^j`. -/
theorem norm_affine_jet_le_on {f : Y → V} {U : Set Y} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (L : X →L[ℝ] Y) (c : Y) {x : X}
    (hx : c + L x ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun z ↦ f (c + L z)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (c + L x)‖ * ‖L‖ ^ j := by
  have hU' : IsOpen ((fun y : Y ↦ c + y) ⁻¹' U) :=
    hU.preimage (continuous_const.add continuous_id)
  have hf' : ContDiffOn ℝ ∞ (fun y ↦ f (c + y)) ((fun y : Y ↦ c + y) ⁻¹' U) :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hy ↦ hy)
  have hb := JetBounds.norm_jet_comp_linear hU' hf' L hx j
  simpa only [Function.comp_def, iteratedFDeriv_comp_add_left] using hb

/-- The pullback of a strip along a linear parameter projection. Its weights are the base
weights. -/
noncomputable def parameterStrip (s : WeightedClasses.StripData Y) (L : X →L[ℝ] Y) :
    WeightedClasses.StripData X where
  domain := L ⁻¹' s.domain
  isOpen_domain := s.isOpen_domain.preimage L.continuous
  epsilon := s.epsilon
  epsilon_pos := s.epsilon_pos
  epsilon_le_one := s.epsilon_le_one
  slow := s.slow
  one_le_slow := s.one_le_slow
  delta x := s.delta (L x)
  delta_pos _ hx := s.delta_pos _ hx
  zeta x := s.zeta (L x)
  zeta_smooth := s.zeta_smooth.comp L.contDiff.contDiffOn (fun _ hx ↦ hx)
  zeta_nonneg _ hx := s.zeta_nonneg _ hx

/-- The strip on `P × Plane` whose weights depend only on the slow parameter. -/
noncomputable def sourceStrip {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (s : WeightedClasses.StripData P) : WeightedClasses.StripData (P × Plane) :=
  parameterStrip s (ContinuousLinearMap.fst ℝ P Plane)

end ClassTransport

end

end NavierStokes.CommonCoverClass
