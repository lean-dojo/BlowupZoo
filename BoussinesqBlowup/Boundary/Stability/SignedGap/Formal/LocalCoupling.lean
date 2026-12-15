module

public import BoussinesqBlowup.Boundary.Stability.HolderLinear

/-!
# The vorticity coupling on a horizontal ordered pair

## Motivation
Which one-direction estimate suffices for the local vorticity forcing in (D.16)?

## The idea
Both normalized gap weights agree horizontally. Apply the partner's energy to its
weighted temperature and a single directional difference bound to the weight ratio.
Keep both product splittings and the direct finite endpoint bound.

## Main results
* `horizontalVorticityCoupling_le`: the three local prices on a genuine horizontal pair (all).
* `FrozenProfile.modifiedVorticityIncrement_le`: the normalized local term
  and both nonlocal products (all).

## Relations
Uses `FrozenProfile.abs_mul_sub_mul_le_min` and `abs_sub_mul_holderWeight_le_div`.
This is the local η term in the physical signed vorticity row.

## What stays open
The interval enclosures of the weight ratio and the other forcing terms are separate checks.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- All component gaps on a nonzero horizontal displacement are the reciprocal square
root of its width, because the normalization is fixed on the horizontal unit vector. -/
theorem holderGap_horizontal (component : Fin 3) {delta : ℝ^2} (nonzero : delta 0 ≠ 0)
    (horizontal : delta 1 = 0) : holderGap component delta = (√|delta 0|)⁻¹ := by
  have ray : delta = |delta 0| • EuclideanSpace.single 0 (delta 0 / |delta 0|) := by
    ext index
    fin_cases index
    · simp; field_simp [(abs_ne_zero.mpr nonzero)]
    · simpa using horizontal
  have unit : abs (delta 0 / |delta 0|) = 1 := by
    rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr nonzero)]
  unfold holderGap
  conv_lhs => rw [ray]
  rw [anisotropicWeight_smul (abs_pos.mpr nonzero),
    anisotropicWeight_single_zero (holderGapCoeff_pos component) unit, mul_one,
    Real.rpow_neg (abs_nonneg _), Real.sqrt_eq_rpow]

/-- The two endpoint splittings and the unoptimized endpoint sum all price the same physical
vorticity forcing. At a horizontal pair the partner gap costs no angular conversion factor. -/
theorem horizontalVorticityCoupling_le (state : PerturbationState) {energy : ℝ} (he : 0 ≤ energy)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : (x - z) 0 ≠ 0)
    (hy : (x - z) 1 = 0) (control : IsHolderPairControlled state energy 0 x z) (price : ℝ) :
    let gap := holderGap 0 (x - z)
    let ratio := fun y ↦ holderWeight 0 y / holderWeight 1 y
    let height := fun y ↦ holderWeight 1 y / decayWeight 1 y * energy
    |ratio x - ratio z| ≤ price * gap⁻¹ →
      gap * |state.eta x * holderWeight 0 x - state.eta z * holderWeight 0 z| ≤
        min (min (energy / holderScale 1 * |ratio x| + price * height z)
                 (energy / holderScale 1 * |ratio z| + price * height x))
          (gap * (|ratio x| * height x + |ratio z| * height z)) := by
  intro gap ratio height hd
  let delta := x - z
  have hne : delta ≠ 0 := fun h ↦ hxz (by change delta 0 = 0; simp [h])
  have hp : 0 < gap := holderGap_pos 0 hne
  have same : holderGap 1 (x-z) = gap :=
    (holderGap_horizontal 1 hxz hy).trans (holderGap_horizontal 0 hxz hy).symm
  let partner := fun y ↦ state.eta y * holderWeight 1 y
  have split (y : ℝ^2) (mem : y ∈ quadrant) :
      state.eta y * holderWeight 0 y = partner y * ratio y := by
    dsimp [partner, ratio]
    field_simp [(holderWeight_pos 1 (ne_zero_of_mem_quadrant mem)).ne']
  have partnerDiff : |partner x - partner z| ≤ energy / holderScale 1 * gap⁻¹ := by
    have bound := abs_sub_mul_holderWeight_le_div he 1 (control.holder 1) hx hz (sub_ne_zero.mp hne)
    rw [same] at bound
    simpa [partner, PerturbationState.component, div_eq_mul_inv, mul_assoc,
      mul_comm, mul_left_comm] using bound
  have endpoint (y : ℝ^2) (mem : y ∈ quadrant) (atEnd : y ∈ ({x,z} : Set (ℝ^2))) :
      |partner y| ≤ height y :=
    abs_mul_holderWeight_le 1 mem (control.sup 1 (Or.inr rfl) y atEnd)
  have bx := endpoint x hx (by simp)
  have bz := endpoint z hz (by simp)
  rw [split x hx, split z hz]
  apply le_min
  · have estimate := FrozenProfile.abs_mul_sub_mul_le_min partnerDiff hd bx bz
      (inv_nonneg.mpr hp.le)
    calc gap * _ ≤ gap * _ := mul_le_mul_of_nonneg_left estimate hp.le
         _ = _ := by rw [mul_comm gap, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
  · apply mul_le_mul_of_nonneg_left _ hp.le
    calc _ ≤ |partner x * ratio x| + |partner z * ratio z| := abs_sub _ _
         _ ≤ _ := by
           rw [abs_mul (partner x) (ratio x), abs_mul (partner z) (ratio z),
             mul_comm |partner x|, mul_comm |partner z|]
           exact add_le_add (mul_le_mul_of_nonneg_left bx (abs_nonneg _))
             (mul_le_mul_of_nonneg_left bz (abs_nonneg _))

/-- The vorticity row of the weighted modified linear operator has just two nonlocal products.
The normalization multiplies each corrected velocity once. For each product use the cheaper of
its endpoint splittings before adding the two prices to the normalized local price. -/
theorem FrozenProfile.modifiedVorticityIncrement_le (P : FrozenProfile) (A : VelocityApproximation)
    (state : PerturbationState) (stream : ℝ^2 → ℝ)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    {gap localPrice : ℝ} (hg : 0 < gap) (du dp : Fin 2 → ℝ) (ub pb : Fin 2 → ℝ^2 → ℝ) :
    let scale := (holderScale 0 : ℝ)
    let component : Fin 2 → VelocityComponent := ![.u, .v]
    let vel := fun i p ↦ scale * P.weightedModifiedRemainder A state.omega stream (component i) p
    let coeff := fun i p ↦ P.nonlocalCoefficient 0 (component i) p
    let weighted := fun p ↦ scale * ((P.modifiedBadTerm A state stream).omega p * holderWeight 0 p)
    let coupling := fun p ↦ scale * (state.eta p * holderWeight 0 p)
    gap * |coupling x - coupling z| ≤ localPrice →
    (∀ i, |vel i x - vel i z| ≤ du i * gap⁻¹) → (∀ i, |coeff i x - coeff i z| ≤ dp i * gap⁻¹) →
    (∀ i, ∀ p ∈ ({x,z} : Set (ℝ^2)), |vel i p| ≤ ub i p) →
    (∀ i, ∀ p ∈ ({x,z} : Set (ℝ^2)), |coeff i p| ≤ pb i p) →
    gap * |weighted x - weighted z| ≤ localPrice +
      ∑ i, min (du i * pb i x + dp i * ub i z) (du i * pb i z + dp i * ub i x) := by
  intro scale component vel coeff weighted coupling hc hdv hdp hsv hsp
  have assemble (p : ℝ^2) (hp : p ∈ quadrant) :
      weighted p = coupling p + ∑ i, vel i p * coeff i p := by
    have hn := ne_zero_of_mem_quadrant hp
    change scale * ((P.modifiedBadTerm A state stream).component 0 p * holderWeight 0 p) = _
    rw [P.modifiedBadTerm_mul_holderWeight A state stream 0 hn]
    have nc (f : VelocityComponent) (hf : f = .ux ∨ f = .uy ∨ f = .vx) :
        P.nonlocalCoefficient 0 f p = 0 := by
      rcases hf with rfl | rfl | rfl <;> simp [nonlocalCoefficient, profileFactor]
    simp [coupling, couplingCoefficient, couplingIndex, PerturbationState.component, nonlocalSum,
      vel, coeff, component, velocityComponents, Fin.sum_univ_five, Fin.sum_univ_two,
      nc .ux (by simp), nc .uy (by simp), nc .vx (by simp)]
    field_simp [(holderWeight_pos 1 hn).ne']
  have prod (i : Fin 2) : gap * |vel i x * coeff i x - vel i z * coeff i z| ≤
      min (du i * pb i x + dp i * ub i z) (du i * pb i z + dp i * ub i x) := by
    have hn : 0 ≤ du i := (mul_nonneg_iff_of_pos_right (inv_pos.mpr hg)).mp
      ((abs_nonneg _).trans (hdv i))
    have step := abs_mul_sub_mul_le_min (hdv i) (hdp i)
      (hsv i x (by simp)) (hsv i z (by simp)) (inv_nonneg.mpr hg.le)
    calc gap * _ ≤ gap * _ := mul_le_mul_of_nonneg_left step hg.le
         _ = _ := by rw [mul_comm gap, mul_assoc, inv_mul_cancel₀ hg.ne', mul_one]
         _ ≤ _ := min_le_min (add_le_add (mul_le_mul_of_nonneg_left (hsp i x (by simp)) hn) le_rfl)
                             (add_le_add (mul_le_mul_of_nonneg_left (hsp i z (by simp)) hn) le_rfl)
  rw [assemble x hx, assemble z hz, add_sub_add_comm, ← Finset.sum_sub_distrib]
  calc gap * _ ≤ gap * (|coupling x - coupling z| +
      ∑ i, |vel i x * coeff i x - vel i z * coeff i z|) :=
         mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
           (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)) hg.le
       _ = _ := by rw [mul_add, Finset.mul_sum]
       _ ≤ _ := add_le_add hc (Finset.sum_le_sum fun i _ ↦ prod i)

end Boussinesq.BoundaryBlowup
