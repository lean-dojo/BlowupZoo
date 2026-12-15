module

public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.ShearMoments
public import Upstream.PDEAtlas.Analysis.Integration.PrimitiveMajorant

/-!
# Unsigned Hessian moments on a segment of a rectangular face

## Motivation
When does one difference of primitive values pay for a moving part of a face?

## The idea
Freeze the nonzero normal coordinate. The affine primitives already give the first
two moments; multiplying the kernel by the squared radius reduces the third to a
logarithm or an arctangent. The absolute mass is an endpoint difference only after
excluding the possible sign changes of the kernel and the monomial.

## Main results
* `hasDerivAt_faceMomentPrimitive` (all): degrees zero through two at either signed offset.
* `faceSignCell_of_mesh_or_tail` (all): the middle mesh cells and both outer tails.
* `abs_integral_le_faceMoments` (all): one enclosed segment of a physical trace.

## Relations
Uses `hasDerivAt_strainInner`, `hasDerivAt_shearInner` and
`PDE.Analysis.abs_integral_le_sum_primitive_sub`.

## What stays open
The application must enclose the coefficients and use the correct face for each corner.
-/

@[expose] public noncomputable section

open Set MeasureTheory PotentialTheory.Planar
namespace IncompressibleFlow.SharpHolder

/-- Tangential primitives for `hessianKernel 0 entry`, with the normal coordinate held fixed. -/
def faceMomentPrimitive (entry : Fin 2) (degree : Fin 3) (normal tangent : ℝ) : ℝ :=
  if entry = 0 then
    ![shearInner 1 0 0 tangent normal, shearInner 0 1 0 tangent normal,
      tangent / 2 - normal * Real.arctan (tangent / normal) -
        normal ^ 2 * shearInner 1 0 0 tangent normal] degree
  else
    ![strainPrimitive normal tangent, strainInner 0 1 0 tangent normal,
      normal / 2 * Real.log (tangent ^ 2 + normal ^ 2) -
        normal ^ 2 * strainPrimitive normal tangent] degree

/-- The same formulas apply on the negative face: no choice of arctangent branch
depends on the moving tangential coordinate. -/
theorem hasDerivAt_faceMomentPrimitive (entry : Fin 2) (degree : Fin 3) {b : ℝ}
    (hb : b ≠ 0) (a : ℝ) : HasDerivAt (faceMomentPrimitive entry degree b)
      (a ^ (degree : ℕ) * hessianKernel 0 entry !₂[a, b]) a := by
  have hp : 0 < a ^ 2 + b ^ 2 := by positivity
  fin_cases entry <;> fin_cases degree
  · change HasDerivAt (fun t ↦ shearInner 1 0 0 t b) (a ^ 0 * shearDensity a b) a
    simpa using (hasDerivAt_shearInner 1 0 0 (a := a) hb)
  · change HasDerivAt (fun t ↦ shearInner 0 1 0 t b) (a ^ 1 * shearDensity a b) a
    simpa [mul_comm] using
      (hasDerivAt_shearInner 0 1 0 (a := a) hb)
  · change HasDerivAt _ (a ^ 2 * shearDensity a b) a
    have ha := (hasDerivAt_arctan_div_const (c := b) a).const_mul b
    have hs := (hasDerivAt_shearInner 1 0 0 (a := a) hb).const_mul (b ^ 2)
    refine ((((hasDerivAt_id' a).div_const 2).sub ha).sub hs).congr_deriv ?_
    rw [shearDensity_eq]; field_simp [add_comm (b ^ 2) (a ^ 2)]; ring
  · change HasDerivAt (strainPrimitive b) (a ^ 0 * strainDensity a b) a
    simpa using hasDerivAt_strainPrimitive hb a
  · change HasDerivAt (fun t ↦ strainInner 0 1 0 t b) (a ^ 1 * strainDensity a b) a
    simpa [mul_comm] using
      (hasDerivAt_strainInner 0 1 0 (u := a) hb)
  · change HasDerivAt _ (a ^ 2 * strainDensity a b) a
    have hd : HasDerivAt (fun t ↦ t ^ 2 + b ^ 2) (2 * a) a := by
      simpa using (hasDerivAt_pow 2 a).add_const (b ^ 2)
    refine (((hd.log hp.ne').const_mul (b / 2)).sub
      ((hasDerivAt_strainPrimitive hb a).const_mul (b ^ 2))).congr_deriv ?_
    rw [strainDensity_eq]; field_simp; ring

/-- A mesh-aligned normal offset places all possible sign changes at mesh vertices.
Beyond either outer vertex, the tail may have arbitrary length. -/
theorem faceSignCell_of_mesh_or_tail {h lo hi : ℝ} (hh : 0 < h) (offset : ℤ)
    (cell : (∃ index : ℤ, index * h ≤ lo ∧ hi ≤ (index + 1 : ℝ) * h) ∨
      hi ≤ -|(offset : ℝ) * h| ∨ |(offset : ℝ) * h| ≤ lo) :
    ∀ t ∈ Ioo lo hi, t ≠ 0 ∧ t ≠ (offset : ℝ) * h ∧ t ≠ -((offset : ℝ) * h) := by
  intro t ht
  rcases cell with ⟨index, hl, hr⟩ | hr | hl
  · have miss (vertex : ℤ) : t ≠ (vertex : ℝ) * h := by
      rintro rfl
      have h₁ := (mul_lt_mul_iff_left₀ hh).mp (hl.trans_lt ht.1)
      have h₂ := (mul_lt_mul_iff_left₀ hh).mp (ht.2.trans_le hr)
      have h₃ : index < vertex := by exact_mod_cast h₁
      have h₄ : vertex < index + 1 := by exact_mod_cast h₂
      omega
    exact ⟨by simpa using miss 0, miss offset, by simpa using miss (-offset)⟩
  · have hlt := ht.2.trans_le hr
    exact ⟨ne_of_lt (by linarith [abs_nonneg ((offset : ℝ) * h)]),
      ne_of_lt (hlt.trans_le (neg_abs_le _)), ne_of_lt (hlt.trans_le (neg_le_neg (le_abs_self _)))⟩
  · have hlt := hl.trans_lt ht.1
    exact ⟨ne_of_gt ((abs_nonneg _).trans_lt hlt), ne_of_gt ((le_abs_self _).trans_lt hlt),
      ne_of_gt ((neg_le_abs _).trans_lt hlt)⟩

/-- A polynomial envelope for a trace is needed only on its physical segment.
Each degree is charged the endpoint price on the same enclosing sign cell. -/
theorem abs_integral_le_faceMoments (entry : Fin 2) {b lo left right hi : ℝ}
    (hb : b ≠ 0) (hlo : lo ≤ left) (ordered : left ≤ right) (hhi : right ≤ hi)
    (away : ∀ t ∈ Ioo lo hi, t ≠ 0 ∧ t ≠ b ∧ t ≠ -b)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume left right)
    (weight : Fin 3 → ℝ) (hw : ∀ j, 0 ≤ weight j)
    (bound : ∀ t ∈ Icc left right, |g t| ≤
      ∑ j, weight j * |t ^ (j : ℕ) * hessianKernel 0 entry !₂[t, b]|) :
    |∫ t in left..right, g t| ≤ ∑ j, weight j *
      |faceMomentPrimitive entry j b hi - faceMomentPrimitive entry j b lo| := by
  apply PDE.Analysis.abs_integral_le_sum_primitive_sub hlo ordered hhi hg hw _
    (fun j t _ ↦ hasDerivAt_faceMomentPrimitive entry j hb t) _ bound
  · intro j
    fin_cases entry
    · change ContinuousOn (fun t ↦ t ^ (j : ℕ) * shearDensity t b) _
      simp_rw [shearDensity_eq]
      fun_prop (disch := intros; positivity)
    · exact ((continuous_id.pow _).mul (continuous_strainDensity_left hb)).continuousOn
  · intro j t ht
    obtain ⟨ht0, htpos, htneg⟩ := away t ht
    apply mul_ne_zero (pow_ne_zero _ ht0)
    have hp : 0 < t ^ 2 + b ^ 2 := by positivity
    fin_cases entry
    · change shearDensity t b ≠ 0
      rw [shearDensity_eq, sq_sub_sq]
      exact div_ne_zero (mul_ne_zero (by intro hz; apply htneg; linarith)
        (sub_ne_zero.mpr htpos)) (by positivity)
    · change strainDensity t b ≠ 0
      rw [strainDensity_eq]
      exact div_ne_zero (mul_ne_zero ht0 hb) (by positivity)

end IncompressibleFlow.SharpHolder
