module

public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# The support function of a box intersected with a diagonal strip

## Motivation
How large is a linear form of two signed quantities with individual bounds and a bound on the sum?

## The idea
Clip the three redundant radii. The polygon is a sum of three symmetric segments in the two
coordinate directions and the difference direction. Their signs can be chosen independently.

## Main results
* `isGreatest_boxStrip` (all): an explicit maximum for the absolute linear form.

## Relations
`boxStripSupport_scale` gives the common scaling law for the transport ratios in (D.17).

## What stays open
Pointwise maximizers need not arise from one velocity field.
-/

@[expose] public section

namespace PDE.Analysis

/-- The support function for `|r| ≤ R`, `|s| ≤ T`, `|r+s| ≤ S` in direction `(A,B)`. -/
noncomputable def boxStripSupport (R T S A B : ℝ) : ℝ :=
  let X := min R (T + S)
  let Y := min T (R + S)
  let Z := min S (R + T)
  (X - Y + Z) / 2 * |A| + (Y - X + Z) / 2 * |B| + (X + Y - Z) / 2 * |A-B|

/-- The two bounds with a common offset amount to a single strip on the sum. -/
theorem exists_ratio_offset_iff {r s P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (∃ c : ℝ, |r-c| ≤ P ∧ |s+c| ≤ Q) ↔ |r+s| ≤ P+Q := by
  simp only [abs_le]
  constructor
  · rintro ⟨c, hc, hd⟩; constructor <;> linarith
  · intro h; refine ⟨max (r-P) (-s-Q), ?_⟩; grind

private theorem bounded_generators {r s u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hr : |r| ≤ u + w) (hs : |s| ≤ v + w) (hz : |r + s| ≤ u + v) :
    ∃ k, |k| ≤ w ∧ |r-k| ≤ u ∧ |s+k| ≤ v := by
  simp only [abs_le] at *
  refine ⟨max (-w) (max (r-u) (-s-v)), ?_⟩
  grind

private noncomputable def signedRadius (a r : ℝ) : ℝ := if 0 ≤ a then r else -r

private theorem signedRadius_spec (a r : ℝ) (hr : 0 ≤ r) :
    |signedRadius a r| ≤ r ∧ signedRadius a r * a = r * |a| := by
  by_cases h : 0 ≤ a
  · simp [signedRadius, h, abs_of_nonneg h, abs_of_nonneg hr]
  · simp [signedRadius, h, abs_of_neg (lt_of_not_ge h), abs_of_nonneg hr]

/-- This table is the *attained* maximum of the combined expression, not the sum of the two
separate maxima. Its three segment contributions have simultaneous sign witnesses. -/
theorem isGreatest_boxStrip {R T S : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) (hS : 0 ≤ S) (A B : ℝ) :
    IsGreatest {z | ∃ r s : ℝ, |r| ≤ R ∧ |s| ≤ T ∧ |r+s| ≤ S ∧ z = |r*A+s*B|}
      (boxStripSupport R T S A B) := by
  let X := min R (T+S)
  let Y := min T (R+S)
  let Z := min S (R+T)
  let u := (X-Y+Z)/2
  let v := (Y-X+Z)/2
  let w := (X+Y-Z)/2
  have ht : 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w := by
    dsimp [u, v, w, X, Y, Z]; simp only [min_def]; split_ifs <;> exact ⟨by linarith,
      by linarith, by linarith⟩
  obtain ⟨hu,hv,hw⟩ := ht
  have ex : u+w = X := by dsimp [u,w]; ring
  have ey : v+w = Y := by dsimp [v,w]; ring
  have ez : u+v = Z := by dsimp [u,v]; ring
  change IsGreatest _ (u*|A| + v*|B| + w*|A-B|)
  constructor
  · obtain ⟨hp,ep⟩ := signedRadius_spec A u hu
    obtain ⟨hq,eq⟩ := signedRadius_spec B v hv
    obtain ⟨hk,ek⟩ := signedRadius_spec (A-B) w hw
    let p := signedRadius A u
    let q := signedRadius B v
    let k := signedRadius (A-B) w
    refine ⟨p+k,q-k,
      (abs_add_le ..).trans ((add_le_add hp hk).trans (ex.le.trans (min_le_left ..))),
      (abs_sub ..).trans ((add_le_add hq hk).trans (ey.le.trans (min_le_left ..))), ?_, ?_⟩
    · rw [show p+k+(q-k) = p+q by ring]
      exact (abs_add_le ..).trans ((add_le_add hp hq).trans (ez.le.trans (min_le_left ..)))
    · rw [show (p+k)*A+(q-k)*B = p*A+q*B+k*(A-B) by ring]
      change _ = |signedRadius A u*A+signedRadius B v*B+signedRadius (A-B) w*(A-B)|
      rw [ep, eq, ek, abs_of_nonneg (by positivity : 0 ≤ u*|A|+v*|B|+w*|A-B|)]
  · rintro z ⟨r,s,hr,hs,hz,rfl⟩
    have hx : |r| ≤ X := le_min hr (by grind [abs_le.mp hs, abs_le.mp hz, abs_le])
    have hy : |s| ≤ Y := le_min hs (by grind [abs_le.mp hr, abs_le.mp hz, abs_le])
    obtain ⟨k,hk,hp,hq⟩ := bounded_generators hu hv hw (ex ▸ hx) (ey ▸ hy)
      (ez ▸ le_min hz ((abs_add_le ..).trans (add_le_add hr hs)))
    rw [show r*A+s*B = (r-k)*A+(s+k)*B+k*(A-B) by ring]
    refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
    simp only [abs_mul]; gcongr

/-- Dropping the strip gives the componentwise box estimate. -/
theorem boxStripSupport_le_box {R T S : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) (hS : 0 ≤ S) (A B : ℝ) :
    boxStripSupport R T S A B ≤ R * |A| + T * |B| := by
  obtain ⟨r, s, hr, hs, _, he⟩ := (isGreatest_boxStrip hR hT hS A B).1
  rw [he]
  exact (abs_add_le ..).trans (by simp only [abs_mul]; gcongr)

/-- Splitting into sum and difference before taking absolute values cannot improve this bound. -/
theorem boxStripSupport_le_split {R T S : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) (hS : 0 ≤ S) (A B : ℝ) :
    boxStripSupport R T S A B ≤ S * |A + B| / 2 + (R + T) * |A - B| / 2 := by
  obtain ⟨r, s, hr, hs, hz, he⟩ := (isGreatest_boxStrip hR hT hS A B).1
  rw [he, show r*A+s*B = (r+s)*(A+B)/2+(r-s)*(A-B)/2 by ring]
  apply (abs_add_le ..).trans
  simp only [abs_div, abs_mul, abs_two]
  have hd := (abs_sub r s).trans (add_le_add hr hs)
  gcongr

/-- Scaling the three radii together scales the support function. -/
theorem boxStripSupport_scale {d : ℝ} (hd : 0 ≤ d) (R T S A B : ℝ) :
    boxStripSupport (d*R) (d*T) (d*S) A B = d * boxStripSupport R T S A B := by
  simp only [boxStripSupport, ← mul_add, ← mul_min_of_nonneg _ _ hd]
  ring

end PDE.Analysis
