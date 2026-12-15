module

public import BoussinesqBlowup.Boundary.Stability.ModeIntegrals
public import BoussinesqBlowup.Boundary.Stability.HolderLinear
public import PDE.Analysis.Scalar.LogPowerOptimization

/-!
# The two same-cell prices of the vorticity strain flow

## Motivation
When may the directional jet check use the smaller of its direct and factored prices?

## The idea
Divide the physical jet by its energy once. Interpolate the weighted field using twice its
height and its horizontal slope. Independently split off the squared radius at each endpoint
and price the product increment in either order. Undo the normalization after taking the minimum.

## Main results
* `strainFlowTerm_vorticity_pairPrice_le` (all): both prices bound the same physical increment.

## Relations
Uses `FrozenProfile.abs_mul_sub_mul_le_min` and `PDE.Analysis.min_div_sqrt_mul_sqrt_le`.
This supplies the strain-flow input of the directional vorticity forcing comparison.

## What stays open
The exact-weight height, slope and factor enclosures on the physical mesh.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- The direct height and slope and both factored-product estimates price one weighted strain
flow. Only after the minimum is formed does the physical increment regain its energy factor. -/
theorem strainFlowTerm_vorticity_pairPrice_le (modes : PerturbationState) (x z : ℝ^2)
    (hx : x ≠ 0) (hz : z ≠ 0) {energy width height slope qf qb fx fz bx bz : ℝ}
    (he : 0 < energy) (hh : 0 ≤ height) (hl : 0 ≤ slope) (hq : 0 ≤ qf)
    (hdx : 0 < |(x - z) 0|) (hw : |(x - z) 0| ≤ width) :
    let mode := (strainFlowTerm modes).omega
    let weight := holderWeight 0
    let field := fun p ↦ mode p / energy * weight p
    let f := fun p : ℝ^2 ↦ mode p / energy / ‖p‖ ^ 2
    let b := fun p : ℝ^2 ↦ ‖p‖ ^ 2 * weight p
    let d := √|(x - z) 0|
    |field x| ≤ height → |field z| ≤ height → |field x - field z| ≤ slope * |(x - z) 0| →
    |f x - f z| ≤ qf * d → |b x - b z| ≤ qb * d →
    |f x| ≤ fx → |f z| ≤ fz → |b x| ≤ bx → |b z| ≤ bz →
    |(mode x * weight x - mode z * weight z) * holderGap 0 (x - z)| ≤
      min (min (slope * √width) (√(2 * height * slope)))
        (min (qf * bx + qb * fz) (qf * bz + qb * fx)) * energy := by
  intro mode weight field f b d hhx hhz hlip hf hb hfx hfz hbx hbz
  have hd : 0 < d := Real.sqrt_pos.2 hdx
  have hd2 : d * d = |(x - z) 0| := Real.mul_self_sqrt hdx.le
  have h1 : |field x - field z| / d ≤ slope * d := by
    apply (div_le_iff₀ hd).2
    rwa [mul_assoc, hd2]
  have h2 : |field x - field z| / d ≤ 2 * height / d := by
    apply div_le_div_of_nonneg_right _ hd.le
    exact (abs_sub _ _).trans ((add_le_add hhx hhz).trans_eq (by ring))
  have prod := FrozenProfile.abs_mul_sub_mul_le_min hf hb hfx hfz hd.le
  have ident (p : ℝ^2) (hp : p ≠ 0) : f p * b p = field p := by
    dsimp only [f, b, field]; field_simp [norm_ne_zero_iff.mpr hp]
  rw [ident x hx, ident z hz] at prod
  have hcost := (div_le_iff₀ hd).2 prod
  have normed : |field x - field z| / d ≤ _ := le_min
    (le_min (h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw) hl))
      ((le_min h2 h1).trans (PDE.Analysis.min_div_sqrt_mul_sqrt_le (by positivity) hl hdx)))
    (hcost.trans (min_le_min (add_le_add_left (mul_le_mul_of_nonneg_left hbx hq) _)
      (add_le_add_left (mul_le_mul_of_nonneg_left hbz hq) _)))
  have scale (p : ℝ^2) : mode p * weight p = field p * energy := by
    dsimp only [field]; field_simp
  rw [scale x, scale z, ← sub_mul, mul_right_comm, abs_mul, abs_of_pos he]
  apply mul_le_mul_of_nonneg_right _ he.le
  rw [abs_mul, abs_of_nonneg (holderGap_nonneg _ _)]
  apply le_trans _ normed
  apply (le_div_iff₀ hd).2
  rw [mul_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (anisotropicWeight_mul_sqrt_le_one (holderGapCoeff_pos 0) _)

end Boussinesq.BoundaryBlowup
