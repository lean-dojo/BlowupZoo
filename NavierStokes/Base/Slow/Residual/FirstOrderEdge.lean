/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Terminal.EdgeFactor
import Core.Calculus.IteratedDeriv
import NavierStokes.Torus.Coordinates.GraphBounds

/-!
# The first slow-order stress at the terminal edge

In the `n = 1` case of Step 5 in the proof of Lemma 5.2 (Section 5.2), the only exterior source at
order one is the axial viscosity term `-∂zz u_θ,0` of the angular equation, with `u_θ,0 = K f_o` on
the terminal collar. Its stress is the backward radial integral with weight `R²`. In the coefficient
chart `(η, δ)`, both endpoints `η = ±1` included, the source factors as `e^(-4/δ²) δ^(-6)` times a
smooth factor, and Lemma A.9 turns this into the stress factorization `e^(-4/δ²) δ^(-3)` times a
smooth factor.

## Main results

* `stressX_weighted_jets`: the weighted jet bound (5.13) for `n = 1` near the outer edge.
* `physicalSource_scaled`, `physicalSource_radial_scaled`: the physical source is a power of
  `q` times the profile source.
* `stressX_eq_radialStress`: the chart stress is the radial stress at `R = √(2X)`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 5.2, Step 5: the bound (5.22) and (5.13) for `n = 1`.
-/

open NavierStokes.SimilarityProfile (PhysicalPoint)

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff
open scoped BigOperators
open NavierStokes.OutgoingTail NavierStokes.TerminalStress
open NavierStokes.TerminalEdgeFactor

namespace NavierStokes.SlowFirstOrderEdge

/-- The coefficient `b_z` of `∂_y f_o` in `∂zz(K f_o)` (Step 5 of Lemma 5.2), with
`profileChi` in the role of `a_z`. -/
noncomputable def beta (d : TailData) (η : ℝ) : ℝ :=
  (2 * CoordinateAlgebra.D d.h * η * profileChi d η -
    (1 - η ^ 2) * deriv (profileChi d) η) / profileL d η

/-- The smooth factor left in `∂_y² f_o` after removing `e^(-4/x²) x^(-6)`. -/
noncomputable def taperSecondFactor (d : TailData) (x : ℝ) : ℝ :=
  -8 * taperSlopeFactor d x + 3 * x ^ 2 * taperSlopeFactor d x -
    x ^ 3 * deriv (taperSlopeFactor d) x

/-- The second derivative of the taper at `3 - x` is `e^(-4/x²) x^(-6)` times
`taperSecondFactor`, including at `x = 0` where both sides vanish. -/
private theorem taperSecond_factorization (d : TailData) (x : ℝ) :
    deriv (tailShapeDeriv d) (3 - x) =
      (FlatCutoff.edge 4 x / x ^ 6) * taperSecondFactor d x := by
  let W : ℝ → ℝ := fun u ↦ FlatCutoff.edge 4 u / u ^ 3
  have hW : ContDiff ℝ ∞ W := FlatCutoff.edge_div_pow_contDiff (by norm_num) 3
  have hL := ((tailShapeDeriv_contDiff d).differentiable (by simp) (3 - x)).hasDerivAt.comp x
    ((hasDerivAt_id x).const_sub 3)
  have hR := ((hW.differentiable (by simp) x).hasDerivAt).mul
    ((taperSlopeFactor_contDiff d).differentiable (by simp) x).hasDerivAt
  have he : (fun u ↦ tailShapeDeriv d (3 - u)) = fun u ↦ W u * taperSlopeFactor d u :=
    funext (tailShapeDeriv_factorization d)
  change HasDerivAt (fun u ↦ tailShapeDeriv d (3 - u))
    (deriv (tailShapeDeriv d) (3 - x) * -1) x at hL
  rw [he] at hL
  have hh := hL.unique hR
  simp only [mul_neg_one] at hh
  by_cases hx : x = 0
  · subst x
    have hz : deriv W 0 = 0 := by
      apply norm_eq_zero.mp
      have ht := congrArg norm (EdgeWeightJets.edge_div_pow_iteratedFDeriv_zero
        (by norm_num : (0 : ℝ) < 4) 3 1)
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one,
        norm_zero] using ht
    have hW0 : W 0 = 0 := by simp [W]
    simp only [hz, hW0, zero_mul, add_zero] at hh
    simp only [FlatCutoff.edge_zero, zero_pow (by norm_num : 6 ≠ 0), div_zero, zero_mul]
    linarith
  · have hdW := ((FlatPrimitive.edge_hasDerivAt (by norm_num : (0 : ℝ) < 4) x).div
      ((hasDerivAt_id x).pow 3) (pow_ne_zero 3 hx)).deriv
    change deriv W x = _ at hdW
    have hdW' : deriv W x = (8 * FlatCutoff.edge 4 x -
        3 * x ^ 2 * FlatCutoff.edge 4 x) / x ^ 6 := by cas
    rw [hdW'] at hh
    calc
      _ = -((8 * FlatCutoff.edge 4 x - 3 * x ^ 2 * FlatCutoff.edge 4 x) / x ^ 6 *
          taperSlopeFactor d x + (FlatCutoff.edge 4 x / x ^ 3) *
            deriv (taperSlopeFactor d) x) := by dsimp only [W] at hh; linarith
      _ = _ := by unfold taperSecondFactor; field_simp [hx] ; ring

/-- The normalized negative axial-viscosity source, before radial integration. -/
noncomputable def profileSource (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  -profileCarrier C d y0 y *
    (profileChi d y.1 ^ 2 * deriv (tailShapeDeriv d) (3 - y.2) +
      beta d y.1 * tailShapeDeriv d (3 - y.2))

/-- The smooth factor of `profileSource` after removing `e^(-4/x²) x^(-6)`. -/
noncomputable def sourceFactor (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  -profileCarrier C d y0 y *
    (profileChi d y.1 ^ 2 * taperSecondFactor d y.2 +
      beta d y.1 * y.2 ^ 3 * taperSlopeFactor d y.2)

/-- `sourceFactor` is smooth in `(η, x)`. -/
private theorem sourceFactor_contDiff (C : ℝ) (d : TailData) (y0 : ℝ) :
    ContDiff ℝ ∞ (sourceFactor C d y0) :=
  (profileCarrier_contDiff C d y0).neg.mul
    (((((profileChi_contDiff d).comp contDiff_fst).pow 2).mul
      ((((contDiff_const.mul (taperSlopeFactor_contDiff d)).add
        ((contDiff_const.mul (contDiff_id.pow 2)).mul (taperSlopeFactor_contDiff d))).sub
        ((contDiff_id.pow 3).mul
          (contDiff_infty_iff_deriv.mp (taperSlopeFactor_contDiff d)).2)).comp contDiff_snd)).add
      (((((((contDiff_const.mul contDiff_id).mul (profileChi_contDiff d)).sub
        ((contDiff_const.sub (contDiff_id.pow 2)).mul
          (contDiff_infty_iff_deriv.mp (profileChi_contDiff d)).2)).div
        (profileL_contDiff d) (fun η ↦ (profileL_pos d η).ne')).comp contDiff_fst).mul
          (contDiff_snd.pow 3)).mul
        ((taperSlopeFactor_contDiff d).comp contDiff_snd)))

/-- The source is `e^(-4/x²) x^(-6)` times the smooth `sourceFactor`. -/
private theorem profileSource_factorization (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) :
    profileSource C d y0 y = (FlatCutoff.edge 4 y.2 / y.2 ^ 6) * sourceFactor C d y0 y := by
  rw [profileSource, taperSecond_factorization, tailShapeDeriv_factorization]
  unfold sourceFactor
  by_cases hx : y.2 = 0
  · simp [hx]
  · field_simp [hx]

/-- The coefficient fed to the flat primitive of Lemma A.9: `sourceFactor` times the radial
weight `R³/2` from the change of variables `R ↦ x`. -/
noncomputable def primitiveCoefficient (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : ℝ × ℝ) : ℝ :=
  (profileRadius y0 y.2 ^ 3 / 2) * sourceFactor C d y0 y

/-- `primitiveCoefficient` is smooth. -/
private theorem primitiveCoefficient_contDiff (C : ℝ) (d : TailData) (y0 : ℝ) :
    ContDiff ℝ ∞ (primitiveCoefficient C d y0) :=
  (((profileRadius_contDiff y0).comp contDiff_snd).pow 3).div_const 2 |>.mul
    (sourceFactor_contDiff C d y0)

/-- The source in the positive normalized radial variable `R=√(2X)`. -/
noncomputable def radialSource (C : ℝ) (d : TailData) (y0 η R : ℝ) : ℝ :=
  profileSource C d y0 (η, edgeCoordinate (profileRadius y0 0) R)

/-- The backward radial primitive with weight `R²`, with the stress sign convention. -/
noncomputable def radialStress (C : ℝ) (d : TailData) (y0 η R : ℝ) : ℝ :=
  backwardStress (radialSource C d y0 η) R

/-- The stress in the chart `(η, x)`, with `x` the log distance to the outer edge. -/
noncomputable def profileStress (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  radialStress C d y0 y.1 (profileRadius y0 y.2)

/-- The smooth factor of `profileStress` after removing `e^(-4/x²) x^(-3)`. -/
noncomputable def stressFactor (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  ParametricFlatFactor.factor 4 6 (primitiveCoefficient C d y0) y / profileRadius y0 y.2 ^ 2

/-- `stressFactor` is smooth. -/
private theorem stressFactor_contDiff (C : ℝ) (d : TailData) (y0 : ℝ) :
    ContDiff ℝ ∞ (stressFactor C d y0) :=
  (ParametricFlatFactor.factor_contDiff (by norm_num : (0 : ℝ) < 4) 6
    (primitiveCoefficient_contDiff C d y0)).div
    (((profileRadius_contDiff y0).comp contDiff_snd).pow 2)
    (fun y ↦ (pow_pos (profileRadius_pos y0 y.2) 2).ne')

/-- The profile radius is exponential in the edge coordinate. -/
theorem profileRadius_eq (y0 x : ℝ) :
    profileRadius y0 x = profileRadius y0 0 * Real.exp (-x / 2) := by
  simp [profileRadius]

/-- `profileRadius` inverts `edgeCoordinate` on positive radii. -/
private theorem profileRadius_edgeCoordinate (y0 : ℝ) {R : ℝ} (hR : 0 < R) :
    profileRadius y0 (edgeCoordinate (profileRadius y0 0) R) = R := by
  rw [profileRadius_eq]
  have he : -edgeCoordinate (profileRadius y0 0) R / 2 =
      Real.log (R / profileRadius y0 0) := by unfold edgeCoordinate; ring
  rw [he, Real.exp_log (div_pos hR (profileRadius_pos y0 0))]
  field_simp [(profileRadius_pos y0 0).ne']

/-- `edgeCoordinate` inverts `profileRadius`. -/
private theorem edgeCoordinate_profileRadius (y0 x : ℝ) :
    edgeCoordinate (profileRadius y0 0) (profileRadius y0 x) = x := by
  rw [profileRadius_eq y0 x]
  unfold edgeCoordinate
  rw [mul_div_cancel_left₀ _ (profileRadius_pos y0 0).ne', Real.log_exp]
  ring

/-- The weighted source `R² r(R)` is the flat density of Lemma A.9 with coefficient
`primitiveCoefficient`. -/
private theorem radialSource_weight (C : ℝ) (d : TailData) (y0 η : ℝ) {R : ℝ} (hR : 0 < R) :
    R ^ 2 * radialSource C d y0 η R =
      radialFlatDensity 4 6 (fun x ↦ primitiveCoefficient C d y0 (η, x))
        (profileRadius y0 0) R := by
  rw [radialSource, profileSource_factorization]
  simp only [radialFlatDensity, FlatPrimitive.integrand, primitiveCoefficient,
    profileRadius_edgeCoordinate y0 hR]
  by_cases hx : edgeCoordinate (profileRadius y0 0) R = 0
  · simp [hx]
  · field_simp [hR.ne', hx]

/-- The backward stress equals the flat primitive of Lemma A.9 divided by `R²`. -/
private theorem radialStress_eq_primitive (C : ℝ) (d : TailData) (y0 η : ℝ)
    {R : ℝ} (hR : 0 < R) :
    radialStress C d y0 η R =
      ParametricFlatFactor.primitive 4 6 (primitiveCoefficient C d y0)
        (η, edgeCoordinate (profileRadius y0 0) R) / R ^ 2 := by
  unfold radialStress backwardStress
  congr 1
  unfold ParametricFlatFactor.primitive
  rw [← radialFlatDensity_integral (by norm_num : (0 : ℝ) < 4)
    (profileRadius_pos y0 0) hR 6
    (((primitiveCoefficient_contDiff C d y0).prod_right_slice η).continuous)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  exact radialSource_weight C d y0 η (hR.trans hu)

/-- The stress is `e^(-4/x²) x^(-3)` times the smooth `stressFactor`: backward integration
gains three powers of the log distance. -/
theorem profileStress_factorization (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) :
    profileStress C d y0 y = (FlatCutoff.edge 4 y.2 / y.2 ^ 3) * stressFactor C d y0 y := by
  rw [profileStress, radialStress_eq_primitive C d y0 y.1 (profileRadius_pos y0 y.2),
    edgeCoordinate_profileRadius, ParametricFlatFactor.primitive_eq_scale_mul_factor]
  unfold FlatPrimitive.scale stressFactor
  by_cases hx : y.2 = 0
  · simp [hx]
  · field_simp [hx, (profileRadius_pos y0 y.2).ne']

/-- `profileStress` is smooth, including across the outer edge `x = 0`. -/
private theorem profileStress_contDiff (C : ℝ) (d : TailData) (y0 : ℝ) :
    ContDiff ℝ ∞ (profileStress C d y0) := by
  rw [funext (profileStress_factorization C d y0)]
  exact EdgeWeightJets.weighted_contDiff (by norm_num) 3 (stressFactor_contDiff C d y0)

/-- All full joint derivative tensors, uniformly including both parameter endpoints. -/
private theorem profileStress_jets (C : ℝ) (d : TailData) (y0 : ℝ) (n : ℕ)
    {b : ℝ} (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ i ≤ n, ∀ η ∈ Icc (-1 : ℝ) 1,
      ∀ x : ℝ, 0 < x → x ≤ b →
        ‖iteratedFDeriv ℝ i (profileStress C d y0) (η, x)‖ ≤
          M * FlatCutoff.edge 4 x / x ^ N := by
  rw [funext (profileStress_factorization C d y0)]
  exact EdgeWeightJets.edge_mul_iteratedFDeriv_bound (by norm_num) 3
    (stressFactor_contDiff C d y0) isCompact_Icc n hb

/-! ## The `(X,η)` profile coordinates -/

/-- The chart `(X, η) ↦ (η, y0 + 3 - log X)` from profile coordinates to the edge chart. -/
noncomputable def xChart (y0 : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.2, y0 + 3 - Real.log w.1)

/-- The first-order stress in profile coordinates `(X, η)`. -/
noncomputable def stressX (C : ℝ) (d : TailData) (y0 : ℝ) (w : ℝ × ℝ) : ℝ :=
  profileStress C d y0 (xChart y0 w)

/-- `xChart` is smooth on `X > 0`. -/
private theorem xChart_contDiffOn (y0 : ℝ) :
    ContDiffOn ℝ ∞ (xChart y0) {w : ℝ × ℝ | 0 < w.1} := by
  intro w hw
  exact (contDiffAt_snd.prodMk (contDiffAt_const.sub
    (contDiffAt_fst.log (show w.1 ≠ 0 from ne_of_gt hw)))).contDiffWithinAt

/-- `stressX` is smooth on `X > 0`. -/
theorem stressX_contDiffOn (C : ℝ) (d : TailData) (y0 : ℝ) :
    ContDiffOn ℝ ∞ (stressX C d y0) {w : ℝ × ℝ | 0 < w.1} :=
  (profileStress_contDiff C d y0).comp_contDiffOn (xChart_contDiffOn y0)

/-- Jets of `stressX` on the outer collar are bounded by `e^(-4/δ²) δ^(-N)`, `δ` the log
distance to the outer edge; this is the first estimate chain behind (5.22). -/
private theorem stressX_jets (C : ℝ) (d : TailData) (y0 : ℝ) (n : ℕ)
    {b : ℝ} (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ X ∈ Ico (Real.exp (y0 + 3 - b)) (Real.exp (y0 + 3)),
      ∀ η ∈ Icc (-1 : ℝ) 1,
        ‖iteratedFDeriv ℝ n (stressX C d y0) (X, η)‖ ≤
          M * FlatCutoff.edge 4 (y0 + 3 - Real.log X) / (y0 + 3 - Real.log X) ^ N := by
  let K := Icc (Real.exp (y0 + 3 - b)) (Real.exp (y0 + 3)) ×ˢ Icc (-1 : ℝ) 1
  have hS : IsOpen {w : ℝ × ℝ | 0 < w.1} := isOpen_lt continuous_const continuous_fst
  have hKS : K ⊆ {w : ℝ × ℝ | 0 < w.1} := fun w hw ↦
    (Real.exp_pos _).trans_le hw.1.1
  obtain ⟨D, hD, hchart⟩ := JetBounds.compact_jet_bound hS (xChart_contDiffOn y0)
    (isCompact_Icc.prod isCompact_Icc) hKS n
  obtain ⟨A, hA, N, hprof⟩ := profileStress_jets C d y0 n hb
  refine ⟨(n.factorial : ℝ) * A * D ^ n, by positivity, N, ?_⟩
  intro X hX η hη
  have hXp : 0 < X := (Real.exp_pos _).trans_le hX.1
  have hl := Real.log_le_log (Real.exp_pos (y0 + 3 - b)) hX.1
  have hu := Real.log_lt_log hXp hX.2
  rw [Real.log_exp] at hl hu
  have hδ : 0 < y0 + 3 - Real.log X := by linarith
  have hδb : y0 + 3 - Real.log X ≤ b := by linarith
  have hc := norm_iteratedFDerivWithin_comp_le (profileStress_contDiff C d y0).contDiffOn
    (xChart_contDiffOn y0) (Core.natCast_le_infty n) uniqueDiffOn_univ hS.uniqueDiffOn
    (mapsTo_univ _ _) (show (X, η) ∈ {w : ℝ × ℝ | 0 < w.1} from hXp)
    (C := A * FlatCutoff.edge 4 (y0 + 3 - Real.log X) / (y0 + 3 - Real.log X) ^ N)
    (D := D)
    (by
      intro i hi
      rw [iteratedFDerivWithin_univ]
      exact hprof i hi η hη _ hδ hδb)
    (by
      intro i hi hin
      rw [iteratedFDerivWithin_of_isOpen i hS hXp]
      exact (hchart i hin (X, η) ⟨⟨hX.1, hX.2.le⟩, hη⟩).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hD hi))
  rw [iteratedFDerivWithin_of_isOpen n hS hXp] at hc
  change ‖iteratedFDeriv ℝ n (stressX C d y0) (X, η)‖ ≤ _ at hc
  convert! hc using 1
  ring

/-- The two logarithmic Gaussian factors of the weight `ζ` in (5.13). -/
noncomputable def zeta (cL a y0 X : ℝ) : ℝ :=
  FlatCutoff.edge cL (Real.log (X / a)) * FlatCutoff.edge 4 (y0 + 3 - Real.log X)

/-- The distance `δ(X)` of (5.13): the least of one and the two log distances to the edges. -/
noncomputable def edgeDistance (a y0 X : ℝ) : ℝ :=
  min 1 (min (Real.log (X / a)) (y0 + 3 - Real.log X))

/-- `stressX` vanishes beyond the outer edge `X = e^(y0+3)`. -/
theorem stressX_zero_outside (C : ℝ) (d : TailData) (y0 : ℝ)
    {X : ℝ} (hX : Real.exp (y0 + 3) ≤ X) (η : ℝ) : stressX C d y0 (X, η) = 0 := by
  have hl := Real.log_le_log (Real.exp_pos (y0 + 3)) hX
  rw [Real.log_exp] at hl
  rw [stressX, profileStress_factorization, FlatCutoff.edge_of_nonpos 4
    (by dsimp [xChart]; linarith),
    zero_div, zero_mul]

/-- The weighted jet bound (5.13) for `n = 1` on the outer collar, with `δ` the least of one and the
two log distances. The only geometric condition is that the closed outer collar avoids the inner
edge. -/
theorem stressX_weighted_jets (C : ℝ) (d : TailData) (y0 : ℝ) (n : ℕ)
    {b a cL : ℝ} (hb : 0 < b) (ha : 0 < a) (hcL : 0 < cL)
    (hcollar : a < Real.exp (y0 + 3 - b)) :
    ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ X ∈ Ico (Real.exp (y0 + 3 - b)) (Real.exp (y0 + 3)),
      ∀ η ∈ Icc (-1 : ℝ) 1,
        ‖iteratedFDeriv ℝ n (stressX C d y0) (X, η)‖ ≤
          M * zeta cL a y0 X / edgeDistance a y0 X ^ N := by
  let l := Real.log (Real.exp (y0 + 3 - b) / a)
  have hl : 0 < l := Real.log_pos ((one_lt_div ha).mpr hcollar)
  let e := FlatCutoff.edge cL l
  have he : 0 < e := FlatCutoff.edge_pos cL hl
  obtain ⟨A, hA, N, hbnd⟩ := stressX_jets C d y0 n hb
  refine ⟨A / e, div_pos hA he, N, ?_⟩
  intro X hX η hη
  have hXp : 0 < X := (Real.exp_pos _).trans_le hX.1
  have hlog : l ≤ Real.log (X / a) :=
    Real.log_le_log (div_pos (Real.exp_pos _) ha) (div_le_div_of_nonneg_right hX.1 ha.le)
  have hi : 0 < Real.log (X / a) := hl.trans_le hlog
  have hu := Real.log_lt_log hXp hX.2
  rw [Real.log_exp] at hu
  have ho : 0 < y0 + 3 - Real.log X := by linarith
  have hd : 0 < edgeDistance a y0 X := lt_min zero_lt_one (lt_min hi ho)
  have hdo : edgeDistance a y0 X ≤ y0 + 3 - Real.log X :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hinner : e ≤ FlatCutoff.edge cL (Real.log (X / a)) := FlatCutoff.edge_mono hcL.le hlog
  have hw : A * FlatCutoff.edge 4 (y0 + 3 - Real.log X) ≤ (A / e) * zeta cL a y0 X := by
    unfold zeta
    have hm : A ≤ (A / e) * FlatCutoff.edge cL (Real.log (X / a)) := by
      calc
        A = (A / e) * e := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hinner (div_nonneg hA.le he.le)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hm
      (FlatCutoff.edge_nonneg 4 (y0 + 3 - Real.log X))
  calc
    _ ≤ A * FlatCutoff.edge 4 (y0 + 3 - Real.log X) / (y0 + 3 - Real.log X) ^ N :=
      hbnd X hX η hη
    _ ≤ ((A / e) * zeta cL a y0 X) / (y0 + 3 - Real.log X) ^ N :=
      div_le_div_of_nonneg_right hw (pow_nonneg ho.le N)
    _ ≤ _ := div_le_div_of_nonneg_left
      (mul_nonneg (div_nonneg hA.le he.le)
        (mul_nonneg (FlatCutoff.edge_nonneg _ _) (FlatCutoff.edge_nonneg _ _)))
      (pow_pos hd N) (pow_le_pow_left₀ hd.le hdo N)

/-! ## Axial derivatives in physical coordinates -/

open SimilarityProfile

/-- The physical logarithmic scale derivative `q^(-D) χ(η)`. -/
noncomputable def physicalChi (d : TailData) (p : PhysicalPoint) : ℝ :=
  q d.h p ^ (-CoordinateAlgebra.D d.h) * profileChi d (eta d.h p)

/-- `physicalChi` agrees with the axial derivative of `log X`. -/
private theorem physicalChi_eq_logScale (d : TailData) {p : PhysicalPoint} (ht : p.1 < 1) :
    physicalChi d p = TerminalPressure.logScaleDerivative d.h p := by
  rw [TerminalPressure.logScaleDerivative_eq (q_pos d.h_pos d.h_lt_half ht)]
  unfold physicalChi profileChi
  rw [profileL_eq d (eta_sq_lt_one d.h_pos d.h_lt_half ht).le,
    Real.rpow_neg (q_pos d.h_pos d.h_lt_half ht).le]
  ring

/-- The axial derivative of `physicalChi` is `-q^(-2D) beta(η)`. -/
private theorem physicalChi_hasDerivAt_z (d : TailData) {p : PhysicalPoint} (ht : p.1 < 1) :
    HasDerivAt (fun z ↦ physicalChi d (p.1, (p.2.1, z)))
      (-(q d.h p ^ (-2 * CoordinateAlgebra.D d.h) * beta d (eta d.h p))) p.2.2 := by
  have hq := q_pos d.h_pos d.h_lt_half ht
  have hχ := ((profileChi_contDiff d).differentiable (by simp) (eta d.h p)).hasDerivAt.comp p.2.2
    (eta_hasDerivAt_z d.h_pos d.h_lt_half ht)
  have hm := ((q_hasDerivAt_z d.h_pos d.h_lt_half ht).rpow_const
    (p := -CoordinateAlgebra.D d.h) (Or.inl hq.ne')).mul hχ
  apply hm.congr_deriv
  have he := CoordinateAlgebra.axial_chain_coefficient hq (-CoordinateAlgebra.D d.h)
    d.h (eta d.h p) 0 (profileChi d (eta d.h p)) 0 (deriv (profileChi d) (eta d.h p))
  simp only [zero_mul, zero_add] at he
  calc
    _ = q d.h p ^ (-CoordinateAlgebra.D d.h - CoordinateAlgebra.D d.h) *
        CoordinateAlgebra.axialCoeff (-CoordinateAlgebra.D d.h) d.h (eta d.h p)
          0 (profileChi d (eta d.h p)) 0 (deriv (profileChi d) (eta d.h p)) := by grind
    _ = _ := by
      rw [show -CoordinateAlgebra.D d.h - CoordinateAlgebra.D d.h =
        -2 * CoordinateAlgebra.D d.h by ring]
      unfold CoordinateAlgebra.axialCoeff beta CoordinateAlgebra.d
      rw [profileL_eq d (eta_sq_lt_one d.h_pos d.h_lt_half ht).le]
      ring

/-- The terminal multiplier `f_o` in physical coordinates. -/
noncomputable def physicalTaper (d : TailData) (y0 : ℝ) (p : PhysicalPoint) : ℝ :=
  tailShape d (Real.log (X d.h p) - y0)

/-- The second axial derivative of the terminal multiplier,
`q^(-2D)(a_z² ∂_yy f_o + b_z ∂_y f_o)`. -/
private theorem physicalTaper_second_z (d : TailData) (y0 : ℝ) {p : PhysicalPoint}
    (ht : p.1 < 1) (hs : 0 < p.2.1) :
    deriv (deriv (fun z ↦ physicalTaper d y0 (p.1, (p.2.1, z)))) p.2.2 =
      q d.h p ^ (-2 * CoordinateAlgebra.D d.h) *
        (profileChi d (eta d.h p) ^ 2 * deriv (tailShapeDeriv d) (Real.log (X d.h p) - y0) +
          beta d (eta d.h p) * tailShapeDeriv d (Real.log (X d.h p) - y0)) := by
  have he : deriv (fun z ↦ physicalTaper d y0 (p.1, (p.2.1, z))) =
      fun z ↦ -physicalChi d (p.1, (p.2.1, z)) *
        tailShapeDeriv d (Real.log (X d.h (p.1, (p.2.1, z))) - y0) := by
    funext z
    refine (((tailShape_hasDerivAt d _).comp z ((TerminalPressure.logX_hasDerivAt_z
      (p := (p.1, (p.2.1, z))) d.h_pos d.h_lt_half ht hs).sub_const y0)).congr_deriv ?_).deriv
    rw [physicalChi_eq_logScale d (p := (p.1, (p.2.1, z))) ht]
    ring
  rw [he]
  have hh := ((tailShapeDeriv_contDiff d).differentiable (by simp)
    (Real.log (X d.h p) - y0)).hasDerivAt.comp p.2.2
      ((TerminalPressure.logX_hasDerivAt_z d.h_pos d.h_lt_half ht hs).sub_const y0)
  have hd := (physicalChi_hasDerivAt_z d ht).fun_neg.fun_mul hh
  simp only [Function.comp_def, Prod.eta] at hd
  rw [hd.deriv, ← physicalChi_eq_logScale d ht]
  have hsq : physicalChi d p ^ 2 = q d.h p ^ (-2 * CoordinateAlgebra.D d.h) *
      profileChi d (eta d.h p) ^ 2 := by
    unfold physicalChi
    rw [mul_pow, pow_two (q d.h p ^ _), ← Real.rpow_add (q_pos d.h_pos d.h_lt_half ht)]
    rw [show -CoordinateAlgebra.D d.h + -CoordinateAlgebra.D d.h =
      -2 * CoordinateAlgebra.D d.h by ring]
  calc
    _ = q d.h p ^ (-2 * CoordinateAlgebra.D d.h) * beta d (eta d.h p) *
        tailShapeDeriv d (Real.log (X d.h p) - y0) +
        physicalChi d p ^ 2 * deriv (tailShapeDeriv d) (Real.log (X d.h p) - y0) := by ring
    _ = _ := by rw [hsq]; ring

/-- The profile variable `S` recovers `X` through `xChart`. -/
private theorem profileS_xChart (y0 : ℝ) {w : ℝ × ℝ} (hX : 0 < w.1) :
    profileS y0 (xChart y0 w).2 = w.1 := by
  unfold profileS xChart
  rw [show y0 + 3 - (y0 + 3 - Real.log w.1) = Real.log w.1 by ring, Real.exp_log hX]

/-- The physical heat field `K` is `q^(-A)` times the profile carrier in the chart. -/
private theorem physicalHeat_eq_profileCarrier (C : ℝ) (d : TailData) (y0 : ℝ)
    {p : PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    physicalHeat C (1 + d.h) p =
      q d.h p ^ (-CoordinateAlgebra.A d.h) *
        profileCarrier C d y0 (xChart y0 (inner d.h p)) := by
  have hq := q_pos d.h_pos d.h_lt_half ht
  have hX : 0 < X d.h p := div_pos hs hq
  have hS := profileS_xChart y0 (w := SimilarityProfile.inner d.h p) hX
  have hZ : profileZ y0 (xChart y0 (inner d.h p)) = 2 * (1 - p.1) / p.2.1 := by
    unfold profileZ
    rw [hS]
    exact PhysicalHeatCoordinates.heat_argument d.h_pos d.h_lt_half ht hs
  have hz : 0 ≤ profileZ y0 (xChart y0 (inner d.h p)) := by
    rw [hZ]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.le)) hs.le
  have ha : RadialHeatProfile.spatialExponent (1 + d.h) = -CoordinateAlgebra.A d.h := by
    unfold RadialHeatProfile.spatialExponent CoordinateAlgebra.A
    ring
  rw [profileCarrier, HeatProfileExtension.extension_eq_profile _ hz, hZ, hS, ha]
  unfold physicalHeat RadialHeatProfile.spatialProfile
  rw [ha]
  have hp : q d.h p ^ (-CoordinateAlgebra.A d.h) *
      X d.h p ^ (-CoordinateAlgebra.A d.h) = p.2.1 ^ (-CoordinateAlgebra.A d.h) := by
    unfold X
    rw [Real.div_rpow hs.le hq.le]
    field_simp [(Real.rpow_pos_of_pos hq (-CoordinateAlgebra.A d.h)).ne']
  calc
    _ = C * (p.2.1 ^ (-CoordinateAlgebra.A d.h) *
        RadialHeatProfile.profile (1 + d.h) (2 * (1 - p.1) / p.2.1)) := rfl
    _ = _ := by rw [← hp]; dsimp only [SimilarityProfile.inner]; ring

/-- The physical angular velocity `K f_o` on the terminal collar. -/
noncomputable def physicalAngular (C : ℝ) (d : TailData) (y0 : ℝ) (p : PhysicalPoint) : ℝ :=
  physicalHeat C (1 + d.h) p * physicalTaper d y0 p

/-- The source `-∂zz(K f_o)`, defined as a second axial derivative of `physicalAngular`. -/
noncomputable def physicalSource (C : ℝ) (d : TailData) (y0 : ℝ) (p : PhysicalPoint) : ℝ :=
  -deriv (deriv (fun z ↦ physicalAngular C d y0 (p.1, (p.2.1, z)))) p.2.2

/-- The residual order is `q^(-A-1+2h)`, before one radial integration. -/
theorem physicalSource_scaled (C : ℝ) (d : TailData) (y0 : ℝ) {p : PhysicalPoint}
    (ht : p.1 < 1) (hs : 0 < p.2.1) :
    physicalSource C d y0 p =
      q d.h p ^ (-CoordinateAlgebra.A d.h - 1 + 2 * d.h) *
        profileSource C d y0 (xChart y0 (inner d.h p)) := by
  change -deriv (deriv (fun z ↦ physicalHeat C (1 + d.h) p *
    physicalTaper d y0 (p.1, (p.2.1, z)))) p.2.2 = _
  rw [deriv_const_mul_field', deriv_const_mul_field, physicalTaper_second_z d y0 ht hs,
    physicalHeat_eq_profileCarrier C d y0 ht hs]
  have he : -CoordinateAlgebra.A d.h - 1 + 2 * d.h =
      -CoordinateAlgebra.A d.h + (-2 * CoordinateAlgebra.D d.h) := by
    unfold CoordinateAlgebra.D
    ring
  rw [he, Real.rpow_add (q_pos d.h_pos d.h_lt_half ht)]
  simp only [profileSource, xChart, SimilarityProfile.inner]
  rw [show 3 - (y0 + 3 - Real.log (X d.h p)) = Real.log (X d.h p) - y0 by ring]
  ring

/-- Through `xChart`, the profile radius is `√(2X)`. -/
private theorem profileRadius_xChart (y0 : ℝ) {w : ℝ × ℝ} (hX : 0 < w.1) :
    profileRadius y0 (xChart y0 w).2 = Real.sqrt (2 * w.1) := by
  have hh := profileRadius_square y0 (xChart y0 w).2
  rw [profileS_xChart y0 hX] at hh
  have hs := Real.sq_sqrt (show 0 ≤ 2 * w.1 by positivity)
  nlinarith [profileRadius_pos y0 (xChart y0 w).2, Real.sqrt_nonneg (2 * w.1)]

/-- The edge coordinate of radius `R` is `y0 + 3 - log(R²/2)`. -/
private theorem edgeCoordinate_eq_log (y0 : ℝ) {R : ℝ} (hR : 0 < R) :
    edgeCoordinate (profileRadius y0 0) R = y0 + 3 - Real.log (R ^ 2 / 2) := by
  have hX : 0 < R ^ 2 / 2 := by positivity
  have hr := profileRadius_xChart y0 (w := (R ^ 2 / 2, (0 : ℝ))) hX
  have hs : Real.sqrt (2 * (R ^ 2 / 2)) = R := by cas
  rw [hs] at hr
  calc
    _ = edgeCoordinate (profileRadius y0 0)
        (profileRadius y0 (xChart y0 (R ^ 2 / 2, (0 : ℝ))).2) := by rw [hr]
    _ = _ := edgeCoordinate_profileRadius y0 _

/-- `stressX` at `(X, η)` is the radial stress at `R = √(2X)`. -/
theorem stressX_eq_radialStress (C : ℝ) (d : TailData) (y0 : ℝ)
    {w : ℝ × ℝ} (hX : 0 < w.1) :
    stressX C d y0 w = radialStress C d y0 w.2 (Real.sqrt (2 * w.1)) := by
  unfold stressX profileStress
  rw [profileRadius_xChart y0 hX]
  rfl

/-- The similarity scale `q` on the axis, as a function of `(t, z)`. -/
noncomputable def physicalScale (d : TailData) (t z : ℝ) : ℝ := q d.h (t, (0, z))
/-- The similarity variable `η` on the axis, as a function of `(t, z)`. -/
noncomputable def physicalEta (d : TailData) (t z : ℝ) : ℝ := eta d.h (t, (0, z))

/-- The physical source at radius `r` is `q^(-A-1+2h)` times the radial profile source at `r/√q`. -/
theorem physicalSource_radial_scaled (C : ℝ) (d : TailData) (y0 : ℝ)
    {t r z : ℝ} (ht : t < 1) (hr : 0 < r) :
    physicalSource C d y0 (radiusPoint t r z) =
      physicalScale d t z ^ (-CoordinateAlgebra.A d.h - 1 + 2 * d.h) *
        radialSource C d y0 (physicalEta d t z) (r / Real.sqrt (physicalScale d t z)) := by
  rw [physicalSource_scaled C d y0 ht (by dsimp [radiusPoint]; positivity)]
  unfold radialSource
  have hQ : 0 < physicalScale d t z := q_pos d.h_pos d.h_lt_half ht
  rw [edgeCoordinate_eq_log y0 (div_pos hr (Real.sqrt_pos.mpr hQ)), div_pow, Real.sq_sqrt hQ.le,
    div_right_comm]
  rfl

end NavierStokes.SlowFirstOrderEdge
