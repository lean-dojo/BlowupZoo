module

public import Upstream.PDEAtlas.CoordinateSystems.Polar.SineOrder
public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.DampingBase
public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.NearPaths

/-!
# The polar-angle candidate at a physical ordered pair

## Motivation
Which damping, state and leg weights can enter the same signed row?

## The idea
Select the endpoint of larger normalized height for the angular candidate. Bound the
coefficient increment at its opposite state, and the rest of the forcing along two paths.
Only then compare the angular and direct prices, possibly obtained at different bases.

## Main results
* `FrozenProfile.signedHolderRow_of_polar_cell` (all): either orientation in height and
  every physical component at an ordered pair of positive abscissas.

## Relations
Uses `PDE.polarSine_le_on_elbow`, `coefficientGap_le_of_leg_weights`,
`holderGap_increment_le_of_two_paths` and `FrozenProfile.signedHolderRow_of_mixedCandidates`.

## What stays open
The physical enclosures of the legs and the common rate are not numerical consequences here.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup.FrozenProfile

/-- Combine the two paths of the physical remainder with the angular and direct coefficient
prices. The angular base sees the larger endpoint sine; the direct base need not coincide. -/
theorem signedHolderRow_of_polar_cell (P : FrozenProfile) (A : VelocityApproximation)
    (j : Fin 3) (U : ℝ^2 → ℝ^2) (W : PerturbationState) (ψ R : ℝ^2 → ℝ)
    {x z lower direction upper : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (right : x 0 ≤ z 0) (direct : Bool) {energy radius rh rv horizontal vertical : ℝ}
    (hE : 0 < energy) (hs : 0 < radius) (stateBound : energy₁ W ≤ ENNReal.ofReal energy)
    (hrh : 0 ≤ rh) (hrv : 0 ≤ rv) (hh : 0 ≤ horizontal) (hv : 0 ≤ vertical)
    (hd : x - z = radius • direction) (hne : lower ≠ 0) (hl : ∀ i, |lower i| ≤ |direction i|)
    (hu : ∀ i, |direction i| ≤ |upper i|) {lo hi constant quadratic uniform : ℝ}
    (hlo : 0 ≤ lo) (hor ver : Bool → ℝ) (hhor : ∀ side, 0 ≤ hor side)
    (hver : ∀ side, 0 ≤ ver side) (endpointPrice : Option ℝ)
    {floor margin movementPrice directPrice : ℝ} :
    let weight := holderWeight j
    let state := fun y ↦ W.component j y * weight y
    let damp := P.dampingCoefficient j weight
    let sine := fun y : ℝ^2 ↦ y 1 / ‖y‖
    let angular := decide (sine z ≤ sine x)
    let atBase := fun base : Bool ↦ if base then x else z
    let p := atBase angular
    let q := atBase (!angular)
    let best := decide (damp x ≤ damp z)
    let corner := !₂[z 0, x 1]
    let gap := holderGap j (x - z)
    let field := fun y ↦ holderWeightTransport j U y * state y + R y * weight y
    let movement := holderGapRate j (x - z)
      (P.numericalTransport x + U x - (P.numericalTransport z + U z))
    let directCost := damp (atBase direct) + holderScale j *
      |(damp x - damp z) * gap * state (atBase (!direct))| / energy
    let rate := min uniform (constant + max (quadratic * lo ^ 2) (quadratic * hi ^ 2))
    let inc := holderScale j * holderGap j lower *
      (rh * horizontal * √|upper 0| + rv * vertical * √|upper 1|)
    let elbow := fun side : Bool ↦ if side then corner else !₂[x 0, z 1]
    let legPrice := fun side ↦ hor side * √|upper 0| + ver side * √|upper 1|
    let path := holderScale j * (holderGap j lower * min (legPrice true) (legPrice false))
    let other := endpointPrice.elim path (min path)
    lo ≤ sine p → sine p ≤ hi → damp p ≤ uniform → damp p ≤ constant + quadratic * sine p ^ 2 →
    weight q / decayWeight j q ≤ rh *
      (if angular then if z 1 ≤ x 1 then √‖z‖ else √(z 0) else √‖x‖) →
    weight q / decayWeight j q ≤ rv * (if angular then √‖z‖ else √‖x‖) →
    ((∀ y : ℝ^2, ((x 0 ≤ y 0 ∧ y 0 ≤ z 0 ∧ y 1 = x 1) ∨
      (y 0 = z 0 ∧ min (x 1) (z 1) ≤ y 1 ∧ y 1 ≤ max (x 1) (z 1))) → sine y ≤ hi) →
      (if angular then √‖corner‖ else √‖x‖) * |damp x - damp corner| ≤
        horizontal * √|(x - z) 0| ∧
      (if angular then √‖z‖ else √‖corner‖) * |damp corner - damp z| ≤
        vertical * √|(x - z) 1|) →
    (∀ side, |(if side then field x - field (elbow side) else field (elbow side) - field z)| ≤
      energy * (hor side * √|(x - z) 0|)) →
    (∀ side, |(if side then field (elbow side) - field z else field x - field (elbow side))| ≤
      energy * (ver side * √|(x - z) 1|)) →
    (∀ cost ∈ endpointPrice, holderScale j * |(field x - field z) * gap| / energy ≤ cost) →
    holderScale j * |(state x - state z) * gap| ≤ energy →
    floor ≤ damp (atBase best) + movement → movement ≤ movementPrice → directCost ≤ directPrice →
    margin ≤ -(movementPrice + min directPrice (rate + inc)) - other →
    P.SignedHolderRow A j best U W ψ R x z energy ((-floor - margin) * energy)
      (margin * energy) := by
  intro weight state damp sine angular atBase p q best corner gap field movement directCost rate inc
    elbow legPrice path other leftBin rightBin hD hQ ratioH ratioV legs forceH forceV raw observed
    floorBound moveBound directBound accepted
  have largest : max (sine x) (sine z) = sine p := by
    by_cases order : sine z ≤ sine x
    · simp [p, atBase, angular, order]
    · simp [p, atBase, angular, order, max_eq_right (le_of_not_ge order)]
  obtain ⟨legH, legV⟩ := legs (by
    intro y loc
    apply le_trans _ (largest.le.trans rightBin)
    apply PDE.polarSine_le_on_elbow hx.1 right hx.2.le hz.2.le
    rcases loc with ⟨first, _, eq⟩ | ⟨eq, low, high⟩
    · exact Or.inl ⟨first, eq⟩
    · exact Or.inr ⟨eq, (le_min hx.2.le hz.2.le).trans low, high⟩)
  have hq : q ∈ quadrant := by cases h : angular <;> simp [q, atBase, h, hx, hz]
  have hwh : weight q / decayWeight j q ≤ rh * (if angular then √‖corner‖ else √‖x‖) := by
    apply ratioH.trans (mul_le_mul_of_nonneg_left _ hrh)
    split <;> try exact le_rfl
    split_ifs with down
    · apply Real.sqrt_le_sqrt
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      exact add_le_add le_rfl (pow_le_pow_left₀ hz.2.le down 2)
    · exact Real.sqrt_le_sqrt ((le_abs_self _).trans (EuclideanSpace.abs_apply_le_norm corner 0))
  have hwv : weight q / decayWeight j q ≤ rv * (if angular then √‖z‖ else √‖corner‖) := by
    apply ratioV.trans (mul_le_mul_of_nonneg_left _ hrv)
    split <;> try exact le_rfl
    apply Real.sqrt_le_sqrt
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    exact add_le_add (pow_le_pow_left₀ hx.1.le right 2) le_rfl
  have increment := coefficientGap_le_of_leg_weights j damp W hq hs hE stateBound hrh hrv hh hv
    hwh hwv legH legV hd hne hl hu
  have damping : damp p ≤ rate := by
    refine le_min hD (hQ.trans (add_le_add le_rfl ?_))
    rcases le_total 0 quadratic with nonneg | nonpos
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hlo.trans leftBin) rightBin 2) nonneg)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hlo leftBin 2) nonpos)
  have paths := holderGap_increment_le_of_two_paths j field hs hE hd hne hl hu hor ver hhor hver
    forceH forceV
  have along : holderScale j * |(field x - field z) * gap| / energy ≤ path := by
    rw [abs_mul, abs_of_nonneg (holderGap_nonneg j _)]
    exact (mul_le_mul_of_nonneg_left paths (holderScale_nonneg j)).trans_eq' (by ring)
  have rest : holderScale j * |(field x - field z) * gap| / energy ≤ other := by
    cases h : endpointPrice with
    | none => simpa only [other, h, Option.elim] using along
    | some cost => simpa only [other, h, Option.elim] using le_min along (raw cost (by simp [h]))
  have signed : holderWeightTransport j U x * state x - holderWeightTransport j U z * state z +
      (R x * weight x - R z * weight z) = field x - field z := by dsimp [field]; ring
  apply P.signedHolderRow_of_mixedCandidates A j U W ψ R x z direct angular hE observed
    floorBound moveBound (signed ▸ rest) directPrice (rate + inc) directBound
  · exact add_le_add damping increment
  · exact accepted

end Boussinesq.BoundaryBlowup.FrozenProfile
