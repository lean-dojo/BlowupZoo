module

public import BoussinesqBlowup.Boundary.Stability.NonlinearTables
public import BoussinesqBlowup.Boundary.Stability.PoissonErrorVelocity

/-!
# Replacing a localized source table by the physical quotient

## Motivation

Does the old localized sufficient test still imply the nonlinear comparison at the same cap?

## The idea

On every coordinate leg the Part II operator estimate bounds the actual fixed-source quotient.
Each rectangular path multiplies those quotients by nonnegative lengths. The gradient envelope
divides by a positive weight; the transport and finite-rank products multiply the increments
by absolute values or by upper bounds on absolute values at the same two endpoints.

## Main results

* `FrozenProfile.Spec.poissonLegPrice_le_local` (construction): the optional local source tables
  price the fixed error on a leg, including a degenerate leg.
* `NonlinearTableBudget.envelopes_mono_legPrice` (all): a larger price on the four legs of an
  observation pair suffices in all three comparisons, without changing the cap.

## Relations

Uses `FrozenProfile.Spec.holderQuotient_remainder_poissonErrorRemainder_le` and the definitions in
`NonlinearTableBudget`. The physical price is the default in `NonlinearTableCertificates`.

## What stays open

There is no numerical claim about any fixed velocity quotient or envelope.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open scoped ENNReal NNReal

/-- Part II's localized operator estimate prices the exact fixed-source quotient. On the diagonal
there is no increment, so only nonnegativity of the price is needed. -/
theorem FrozenProfile.Spec.poissonLegPrice_le_local {P : FrozenProfile} (hP : P.Spec)
    {A : VelocityApproximation} {v : VelocityBudget A} {rb : ResidualBudget}
    {e : PoissonErrorBudget v} (hV : VelocityCertificates A v) (hR : ResidualCertificates P A rb)
    (hE : PoissonErrorCertificates P A v e) (prices : PoissonLocalPairCertificate P v)
    (f : VelocityComponent) (i : Fin 2) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (aligned : x i.rev = z i.rev) : P.poissonLegPrice A f i x z ≤ prices.legPrice f i x z := by
  change HolderSpace.holderQuotient _ _ x z ≤ (prices.legPrice f i x z : ℝ)
  rcases eq_or_ne x z with rfl | hne
  · simp [HolderSpace.holderQuotient]
  have cost := hP.holderQuotient_remainder_poissonErrorRemainder_le hV hR hE prices f i hx hz
    aligned hne
  have clamp (t : ℝ) : ENNReal.ofReal t = ENNReal.ofReal (max t 0) := by
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, ENNReal.ofReal_of_nonpos ht, ENNReal.ofReal_zero]
    · rw [max_eq_left ht]
  simp only [clamp (v.localHolder _ _ _ _ _), clamp (prices.holderRegion _ _ _),
    clamp (v.localHolderSingular _ _ _ _), clamp (prices.holderSingular _ _),
    ← ENNReal.ofReal_mul (le_max_right _ _)] at cost
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (le_max_right _ _) (le_max_right _ _),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (le_max_right _ _) (le_max_right _ _))
      (mul_nonneg (le_max_right _ _) (le_max_right _ _))] at cost
  apply (ENNReal.ofReal_le_ofReal_iff (prices.legPrice f i x z).val_nonneg).mp
  simpa only [HolderSpace.holderQuotient, dist_eq_norm, FrozenProfile.poissonVelocityRemainder,
    PoissonLocalPairCertificate.legPrice] using cost

/-- Replacing all four leg prices by larger ones cannot lower either rectangular path cost. -/
theorem remainderPathBound_mono_legPrice {A : VelocityApproximation} (v : VelocityBudget A)
    {low high : PoissonLegPrice} {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (hle : ∀ f i, ∀ a ∈ quadrant, ∀ c ∈ quadrant, a i.rev = c i.rev → low f i a c ≤ high f i a c)
    (f : VelocityComponent) : remainderPathBound v low f x z ≤ remainderPathBound v high f x z := by
  have hw : !₂[z 0, x 1] ∈ quadrant := ⟨by simpa using hz.1, by simpa using hx.2⟩
  have hv : !₂[x 0, z 1] ∈ quadrant := ⟨by simpa using hx.1, by simpa using hz.2⟩
  have leg (i : Fin 2) {a c : ℝ^2} (ha : a ∈ quadrant) (hc : c ∈ quadrant)
      (h : a i.rev = c i.rev) : remainderQuotientBound v low f i a c ≤
        remainderQuotientBound v high f i a c := by
    unfold remainderQuotientBound
    exact add_le_add le_rfl (show (low f i a c : ℝ) ≤ (high f i a c : ℝ) from hle f i a ha c hc h)
  unfold remainderPathBound
  apply min_le_min <;> apply add_le_add <;> apply mul_le_mul_of_nonneg_right _
    (Real.rpow_nonneg (abs_nonneg _) _)
  · exact leg 0 hx hw (by simp)
  · exact leg 1 hw hz (by simp)
  · exact leg 1 hx hv (by simp)
  · exact leg 0 hv hz (by simp)

/-- In the two product expansions only endpoint magnitudes multiply the increment price. -/
theorem productBound_mono_increment {low high fx fz dg gx gz : ℝ} (h : low ≤ high)
    (hx : 0 ≤ gx) (hz : 0 ≤ gz) : productBound low fx fz dg gx gz ≤
      productBound high fx fz dg gx gz := by
  unfold productBound
  gcongr

/-- Replace only the two mode-stream observation prices; the segment bounds and the separate
strain increment stay unchanged. -/
def NonlinearTableBudget.withModePrices (bn : NonlinearTableBudget)
    (value : VelocityComponent → ℝ^2 → ℝ) (pair : VelocityComponent → ℝ^2 → ℝ^2 → ℝ) :
    NonlinearTableBudget := { bn with finiteVelocity := value, finiteVelocityIncrement := pair }

/-- Each product expansion is monotone in the increment and both endpoint prices of its first
factor, provided the three bounds on the second factor are nonnegative. -/
theorem productBound_mono_first {df df' fx fx' fz fz' dg gx gz : ℝ} (hd : df ≤ df')
    (hx : fx ≤ fx') (hz : fz ≤ fz') (hg : 0 ≤ dg) (hgx : 0 ≤ gx) (hgz : 0 ≤ gz) :
    productBound df fx fz dg gx gz ≤ productBound df' fx' fz' dg gx gz := by
  unfold productBound
  gcongr

/-- The two finite-mode observation prices and the rectangular path price can all grow without
decreasing any of the three final envelopes at the same endpoints. -/
theorem NonlinearTableBudget.envelopes_mono_prices (bn : NonlinearTableBudget)
    {A : VelocityApproximation} (v : VelocityBudget A) (e : PoissonErrorBudget v)
    (P : FrozenProfile) (bf : ForcingBudget) (bw : FiniteRankNonlinearBudget)
    {low high : PoissonLegPrice} (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (value : VelocityComponent → ℝ^2 → ℝ) (pair : VelocityComponent → ℝ^2 → ℝ^2 → ℝ)
    (atX : ∀ f, bn.finiteVelocity f x ≤ value f x) (atZ : ∀ f, bn.finiteVelocity f z ≤ value f z)
    (inc : ∀ f, bn.finiteVelocityIncrement f x z ≤ pair f x z)
    (path : ∀ f, remainderPathBound v low f x z ≤ remainderPathBound v high f x z)
    (state : ∀ q, 0 ≤ stateFactorValue bw j x q ∧ 0 ≤ stateFactorValue bw j z q) :
    let up := bn.withModePrices value pair
    bn.stretchEnvelope v e P bf j x z low ≤ up.stretchEnvelope v e P bf j x z high ∧
    bn.transportEnvelope v e P bf bw j x z low ≤ up.transportEnvelope v e P bf bw j x z high ∧
    bn.finiteRankEnvelope v e P bf bw j x z low ≤ up.finiteRankEnvelope v e P bf bw j x z high := by
  intro up
  have diff (f) : bn.finiteModeIncrement v e f x z ≤ up.finiteModeIncrement v e f x z :=
    add_le_add_right (inc f) _
  have vx (f) : bn.finiteModeValue v e f x ≤ up.finiteModeValue v e f x :=
    add_le_add_right (atX f) _
  have vz (f) : bn.finiteModeValue v e f z ≤ up.finiteModeValue v e f z :=
    add_le_add_right (atZ f) _
  have weighted (k : Fin 3) : bn.weightedGradientIncrement v e low bf k x z ≤
      up.weightedGradientIncrement v e high bf k x z := by
    unfold weightedGradientIncrement
    exact min_le_min le_rfl (add_le_add (path _) (productBound_mono_first (diff _)
      (vx _) (vz _) (abs_nonneg _) (holderWeight_pos 0 (ne_zero_of_mem_quadrant hx)).le
      (holderWeight_pos 0 (ne_zero_of_mem_quadrant hz)).le))
  have unweighted (k : Fin 3) : bn.gradientIncrement v e low bf k x z ≤
      up.gradientIncrement v e high bf k x z := by
    unfold gradientIncrement
    exact min_le_min le_rfl (add_le_add (div_le_div_of_nonneg_right (weighted k)
      (holderWeight_pos 0 (ne_zero_of_mem_quadrant hx)).le) le_rfl)
  have transport : bn.transportRateIncrement v e low bf bw j x z ≤
      up.transportRateIncrement v e high bf bw j x z := by
    unfold transportRateIncrement
    exact min_le_min le_rfl (Finset.sum_le_sum fun _ _ ↦ add_le_add
      (productBound_mono_increment (path _) (abs_nonneg _) (abs_nonneg _))
      (productBound_mono_first (diff _) (vx _) (vz _) (abs_nonneg _) (abs_nonneg _)
        (abs_nonneg _)))
  have factor (q : Fin 4) : bn.velocityFactorIncrement v e low bf bw j x z q ≤
      up.velocityFactorIncrement v e high bf bw j x z q := by
    unfold velocityFactorIncrement
    fin_cases q <;> fin_cases j <;> first | exact le_rfl | exact weighted _
  have hF := fun k ↦ holderFactor_nonneg k x z
  have hV := fun k ↦ holderValue_nonneg k hz
  refine ⟨?_, ?_, ?_⟩
  · unfold stretchEnvelope
    have term := fun a k b ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (unweighted k) (hF a)) (hV b)
    fin_cases j
    · exact le_rfl
    · exact add_le_add (add_le_add le_rfl (term 1 0 1)) (add_le_add le_rfl (term 1 1 2))
    · exact add_le_add (add_le_add le_rfl (term 2 0 2)) (add_le_add le_rfl (term 2 2 1))
  · unfold transportEnvelope
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left transport (hF j)) (hV j))) le_rfl
  · unfold finiteRankEnvelope
    exact mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun q _ ↦
      productBound_mono_increment (factor q) (state q).1 (state q).2) le_rfl) (hF j)

/-- At an observation pair a larger rectangular path price suffices for all three final envelopes.
The only sign information on state tables needed here is nonnegativity of the endpoint factors. -/
theorem NonlinearTableBudget.envelopes_mono_legPrice (bn : NonlinearTableBudget)
    {A : VelocityApproximation} (v : VelocityBudget A) (e : PoissonErrorBudget v)
    (P : FrozenProfile) (bf : ForcingBudget) (bw : FiniteRankNonlinearBudget)
    {low high : PoissonLegPrice} (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (path : ∀ f, remainderPathBound v low f x z ≤ remainderPathBound v high f x z)
    (state : ∀ q, 0 ≤ stateFactorValue bw j x q ∧ 0 ≤ stateFactorValue bw j z q) :
    bn.stretchEnvelope v e P bf j x z low ≤ bn.stretchEnvelope v e P bf j x z high ∧
    bn.transportEnvelope v e P bf bw j x z low ≤ bn.transportEnvelope v e P bf bw j x z high ∧
    bn.finiteRankEnvelope v e P bf bw j x z low ≤ bn.finiteRankEnvelope v e P bf bw j x z high := by
  exact bn.envelopes_mono_prices v e P bf bw j hx hz bn.finiteVelocity bn.finiteVelocityIncrement
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) path state

/-- The localized construction pays all three physical envelopes at the same pair. Endpoint
range prices suffice for the sign checks; none of the three envelope tests is assumed. -/
theorem FrozenProfile.Spec.envelopes_le_of_local_pair_prices {P : FrozenProfile} (hP : P.Spec)
    {A : VelocityApproximation} {v : VelocityBudget A} {rb : ResidualBudget}
    {e : PoissonErrorBudget v} (hV : VelocityCertificates A v) (hR : ResidualCertificates P A rb)
    (hE : PoissonErrorCertificates P A v e) (prices : PoissonLocalPairCertificate P v)
    (bn : NonlinearTableBudget) (bf : ForcingBudget) (bw : FiniteRankNonlinearBudget)
    (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (range : ∀ y ∈ ({x, z} : Set (ℝ^2)), ∀ k, 0 ≤ bw.range k y ∧ ∀ l, 0 ≤ bw.rangeDeriv k l y) :
    bn.stretchEnvelope v e P bf j x z ≤ bn.stretchEnvelope v e P bf j x z prices.legPrice ∧
    bn.transportEnvelope v e P bf bw j x z ≤
      bn.transportEnvelope v e P bf bw j x z prices.legPrice ∧
    bn.finiteRankEnvelope v e P bf bw j x z ≤
      bn.finiteRankEnvelope v e P bf bw j x z prices.legPrice := by
  apply bn.envelopes_mono_legPrice v e P bf bw j hx hz
  · exact remainderPathBound_mono_legPrice v hx hz fun f i a ha c hc h ↦
      hP.poissonLegPrice_le_local hV hR hE prices f i ha hc h
  · exact fun q ↦ ⟨NonlinearTableBudget.stateFactorValue_nonneg bw j hx (range x (by simp)) q,
      NonlinearTableBudget.stateFactorValue_nonneg bw j hz (range z (by simp)) q⟩

end Boussinesq.BoundaryBlowup
