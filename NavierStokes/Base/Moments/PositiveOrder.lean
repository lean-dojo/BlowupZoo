/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Base.Axis.System
public import NavierStokes.Mean

/-!
# Five-row repair at positive slow order

In the moment step of Lemma 5.2 of the paper, at a positive
order `n`, the five total moments of Equations (5.10) and (5.11) must
vanish so that the radially integrated fields have compact support. Only
the order-`n` entries of the histories are changed, so every moment
increment is linear in the two unknown profiles; the pressure row keeps the
known lower-order source `Ω`. On the positive patch, where `U₀ = 0` and `E₀`
is a power background, two localized repairs from `FiveRowRank` solve the
five equations exactly (Step 2 of the proof). The second half proves that
the reconstructed pressure and radial velocity vanish beyond the support
once the moments vanish, and that everything stays smooth in the parameter.

## Main definitions

* `rowDensity`, `moments`: the five densities and total moments.
* `increment`: the change of the order-`n` entry of a history.
* `repairU`, `repairE`: the axial and angular repairs.
* `pressureHistory`, `fluxHistory`: the reconstructed pressure and radial velocity.

## Main results

* `rowDensity_increment`: the moment increments are linear at positive order.
* `moments_repair`: the repairs change the five moments by the debt.
* `pressureHistory_exterior_on`, `fluxHistory_exterior_on`: vanishing beyond
  the support.
* `exists_parameterized_exact_repair`: one smooth family repairs all five rows.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 5.2, Steps 2 and 3: the moments (5.10) and (5.11) and the coefficients
  (5.16).
-/

public section

noncomputable section

open Set Function MeasureTheory
open scoped BigOperators ContDiff

namespace NavierStokes.PositiveOrderMoments

/-- A radial profile `R ↦ f R`. -/
abbrev Profile := ℝ → ℝ
/-- A history of profiles indexed by slow order. -/
abbrev History := ℕ → Profile
/-- The five moments of Equations (5.10) and (5.11) of the paper. -/
abbrev Debt := Fin 5 → ℝ

/-- The order-`n` Cauchy product `∑_{i+j=n} u_i v_j` at radius `R`. -/
noncomputable def cauchy (n : ℕ) (u v : History) (R : ℝ) : ℝ :=
  PositiveAxisSystem.convolution n (fun i j ↦ u i R * v j R)

/-- Add `du` to the order-`n` entry of a history and leave all other orders unchanged. -/
noncomputable def increment (u : History) (n : ℕ) (du : Profile) : History :=
  Function.update u n (fun R ↦ u n R + du R)

/-- The R-pressure equation: Ω is the fixed order-(n-1) source. -/
noncomputable def pressureGradient (n : ℕ) (e : History) (omega : Profile) (R : ℝ) : ℝ :=
  (cauchy n e e R - omega R) / R

/-- The five densities of Equations (5.10) and (5.11), in the order printed there. -/
noncomputable def rowDensity (n : ℕ) (u e : History) (omega : Profile) (R : ℝ) : Debt :=
  ![R * u n R, R ^ 2 * e n R, pressureGradient n e omega R,
    R ^ 2 * cauchy n u e R,
    R * cauchy n u u R - R ^ 2 / 2 * pressureGradient n e omega R]

/-- The integral over the positive half-line `R > 0`. -/
noncomputable def positiveIntegral (f : Profile) : ℝ := ∫ R in Ioi (0 : ℝ), f R

/-- The five total moments `m_{n,1}, ..., m_{n,5}` of Equations (5.10) and (5.11). -/
noncomputable def moments (n : ℕ) (u e : History) (omega : Profile) : Debt :=
  fun i ↦ positiveIntegral (fun R ↦ rowDensity n u e omega R i)

/-- The densities of the five moment increments produced by order-`n` increments `du`, `de` over the
order-zero profiles `u₀`, `e₀`. -/
noncomputable def linearDensity (u₀ e₀ du de : Profile) (R : ℝ) : Debt :=
  ![R * du R, R ^ 2 * de R, 2 * e₀ R * de R / R,
    R ^ 2 * (u₀ R * de R + du R * e₀ R),
    2 * R * u₀ R * du R - R * e₀ R * de R]

/-- There are no quadratic current-order terms when n>0. -/
private theorem rowDensity_increment {n : ℕ} (hn : 0 < n) (u e : History) (omega du de : Profile)
    (R : ℝ) :
    rowDensity n (increment u n du) (increment e n de) omega R =
      rowDensity n u e omega R + linearDensity (u 0) (e 0) du de R := by
  have hlow (u : History) {j : ℕ} (du : Profile) (hj : j < n) : increment u n du j = u j :=
    Function.update_of_ne (Nat.ne_of_lt hj) _ _
  have hcauchy (u v : History) (du dv : Profile) :
      cauchy n (increment u n du) (increment v n dv) R =
        cauchy n u v R + u 0 R * dv R + du R * v 0 R := by
    have hl : PositiveAxisSystem.lowerConvolution n
        (fun i j ↦ increment u n du i R * increment v n dv j R) =
        PositiveAxisSystem.lowerConvolution n (fun i j ↦ u i R * v j R) := by
      apply PositiveAxisSystem.lowerConvolution_congr
      intro i hi j hj
      rw [hlow u du hi, hlow v dv hj]
    unfold cauchy
    rw [PositiveAxisSystem.convolution_split hn, PositiveAxisSystem.convolution_split hn, hl]
    rw [hlow u du hn, hlow v dv hn]
    simp only [increment, Function.update_self]
    ring
  ext i
  fin_cases i <;>
    simp only [rowDensity, pressureGradient, hcauchy, Pi.add_apply] <;>
    simp [linearDensity, increment, Function.update_self, div_eq_mul_inv]
  all_goals try ring1
  by_cases hR : R = 0
  · simp [hR]
  · field_simp
    ring

/-- The linear increment densities on the positive patch, where `U₀ = 0` and `E₀` is the power
background `A R^(-1-2λ)`. -/
noncomputable def weightedDensity (lam A : ℝ) (du de : Profile) (R : ℝ) : Debt :=
  ![R * du R, R ^ 2 * de R, (2 * A) * (R ^ (-2 - 2 * lam) * de R),
    A * (R ^ (1 - 2 * lam) * du R), (-A) * (R ^ (-2 * lam) * de R)]

/-- On the patch `(a, b)`, the linear increment densities reduce to the weighted power densities. -/
private theorem linearDensity_on_patch (lam A a b : ℝ) (ha : 0 < a)
    (u₀ e₀ du de : Profile)
    (hu : ∀ R ∈ Ioo a b, u₀ R = 0)
    (he : ∀ R ∈ Ioo a b, e₀ R = FiveRowRank.background lam A R)
    (hdu : support du ⊆ Ioo a b) (hde : support de ⊆ Ioo a b) (R : ℝ) :
    linearDensity u₀ e₀ du de R = weightedDensity lam A du de R := by
  by_cases hR : R ∈ Ioo a b
  · have hp : 0 < R := ha.trans hR.1
    ext i
    fin_cases i
    · rfl
    · rfl
    · change 2 * e₀ R * de R / R = (2 * A) * (R ^ (-2 - 2 * lam) * de R)
      rw [he R hR, show 2 * FiveRowRank.background lam A R * de R / R =
        (2 * FiveRowRank.background lam A R / R) * de R by ring,
        FiveRowRank.pressure_weight lam A R hp]
      ring
    · change R ^ 2 * (u₀ R * de R + du R * e₀ R) = A * (R ^ (1 - 2 * lam) * du R)
      rw [hu R hR, he R hR, show R ^ 2 * (0 * de R + du R * FiveRowRank.background lam A R) =
        (R ^ 2 * FiveRowRank.background lam A R) * du R by ring,
        FiveRowRank.angular_weight lam A R hp]
      ring
    · change 2 * R * u₀ R * du R - R * e₀ R * de R = (-A) * (R ^ (-2 * lam) * de R)
      have hw := FiveRowRank.axial_weight lam A R hp
      have hw' : R * FiveRowRank.background lam A R = A * R ^ (-2 * lam) := by linarith
      rw [hu R hR, he R hR, hw']
      ring
  · have hd : du R = 0 := by
      by_contra h
      exact hR (hdu h)
    have he' : de R = 0 := by
      by_contra h
      exact hR (hde h)
    simp [linearDensity, weightedDensity, hd, he']

/-- Axial target moments: physical mass and angular transport. -/
noncomputable def axialDebt (A : ℝ) (d : Debt) : Fin 2 → ℝ := ![d 0, d 3 / A]

/-- Angular target moments: angular mass, pressure, and axial transport. -/
noncomputable def angularDebt (A : ℝ) (d : Debt) : Fin 3 → ℝ :=
  ![d 1, d 2 / (2 * A), -(d 4) / A]

/-- The axial increment: the localized repair matching the two axial moments of `axialDebt`. -/
noncomputable def repairU (lam A a b : ℝ) (d : Debt) : Profile :=
  LocalizedMomentRepair.repair (FiveRowRank.axialPowers lam)
    (FiveRowRank.cellLower a b) (FiveRowRank.cellUpper a b) (axialDebt A d)

/-- The angular increment: the localized repair matching the three angular moments of
`angularDebt`. -/
noncomputable def repairE (lam A a b : ℝ) (d : Debt) : Profile :=
  LocalizedMomentRepair.repair (FiveRowRank.angularPowers lam)
    (FiveRowRank.cellLower a b) (FiveRowRank.cellUpper a b) (angularDebt A d)

private theorem repairU_tsupport (lam A a b : ℝ) (d : Debt) (hab : a < b) :
    tsupport (repairU lam A a b d) ⊆ Ioo a b :=
  (LocalizedMomentRepair.repair_tsupport_subset_open _ _ _ _
    (FiveRowRank.cell_lower_lt_upper a b hab)).trans (FiveRowRank.cell_union_subset a b hab)

private theorem repairE_tsupport (lam A a b : ℝ) (d : Debt) (hab : a < b) :
    tsupport (repairE lam A a b d) ⊆ Ioo a b :=
  (LocalizedMomentRepair.repair_tsupport_subset_open _ _ _ _
    (FiveRowRank.cell_lower_lt_upper a b hab)).trans (FiveRowRank.cell_union_subset a b hab)

/-- Exact affine change of all five positive-radius integrals. -/
private theorem moments_repair (lam A a b : ℝ) (d : Debt) {n : ℕ} (hn : 0 < n)
    (u e : History) (omega : Profile) (hlam : 0 < lam) (hA : A ≠ 0)
    (ha : 0 < a) (hab : a < b)
    (hu : ∀ R ∈ Ioo a b, u 0 R = 0)
    (he : ∀ R ∈ Ioo a b, e 0 R = FiveRowRank.background lam A R)
    (hint : ∀ i, IntegrableOn (fun R ↦ rowDensity n u e omega R i) (Ioi 0)) :
    moments n (increment u n (repairU lam A a b d))
      (increment e n (repairE lam A a b d)) omega = moments n u e omega + d := by
  have hdu := subset_closure.trans (repairU_tsupport lam A a b d hab)
  have hde := subset_closure.trans (repairE_tsupport lam A a b d hab)
  have hexact (i : Fin 5) : positiveIntegral
      (fun R ↦ weightedDensity lam A (repairU lam A a b d) (repairE lam A a b d) R i) = d i := by
    have hdu := subset_closure.trans (repairU_tsupport lam A a b d hab)
    have hde := subset_closure.trans (repairE_tsupport lam A a b d hab)
    rw [positiveIntegral, setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro R hR
      replace hR : R ≤ 0 := le_of_not_gt hR
      have hu : repairU lam A a b d R = 0 := by
        by_contra h
        exact (not_lt_of_ge hR) (ha.trans (hdu h).1)
      have he : repairE lam A a b d R = 0 := by
        by_contra h
        exact (not_lt_of_ge hR) (ha.trans (hde h).1)
      fin_cases i <;> simp [weightedDensity, hu, he])]
    have hu : ∀ i, (∫ R, R ^ FiveRowRank.axialPowers lam i * repairU lam A a b d R) =
        axialDebt A d i := LocalizedMomentRepair.repair_exact _ _ _ _
      (FiveRowRank.axialPowers_injective lam hlam) (FiveRowRank.cell_positive a b ha hab)
      (FiveRowRank.cell_lower_lt_upper a b hab) (FiveRowRank.cell_separated a b hab)
    have he : ∀ i, (∫ R, R ^ FiveRowRank.angularPowers lam i * repairE lam A a b d R) =
        angularDebt A d i := LocalizedMomentRepair.repair_exact _ _ _ _
      (FiveRowRank.angularPowers_injective lam hlam) (FiveRowRank.cell_positive a b ha hab)
      (FiveRowRank.cell_lower_lt_upper a b hab) (FiveRowRank.cell_separated a b hab)
    fin_cases i
    · simpa [weightedDensity, FiveRowRank.axialPowers, axialDebt] using hu 0
    · simpa [weightedDensity, FiveRowRank.angularPowers, angularDebt] using he 0
    · change (∫ R, (2 * A) * (R ^ (-2 - 2 * lam) * repairE lam A a b d R)) = d 2
      rw [integral_const_mul]
      have hm : (∫ R, R ^ (-2 - 2 * lam) * repairE lam A a b d R) = d 2 / (2 * A) := by
        simpa [FiveRowRank.angularPowers, angularDebt] using he 1
      rw [hm]
      field_simp
    · change (∫ R, A * (R ^ (1 - 2 * lam) * repairU lam A a b d R)) = d 3
      rw [integral_const_mul]
      have hm : (∫ R, R ^ (1 - 2 * lam) * repairU lam A a b d R) = d 3 / A := by
        simpa [FiveRowRank.axialPowers, axialDebt] using hu 1
      rw [hm]
      field_simp
    · change (∫ R, (-A) * (R ^ (-2 * lam) * repairE lam A a b d R)) = d 4
      rw [integral_const_mul]
      have hm : (∫ R, R ^ (-2 * lam) * repairE lam A a b d R) = -(d 4) / A := he 2
      rw [hm]
      field_simp
  have hint' (i : Fin 5) : Integrable
      (fun R ↦ weightedDensity lam A (repairU lam A a b d) (repairE lam A a b d) R i) := by
    have hU (p : ℝ) : Integrable (fun R ↦ R ^ p * repairU lam A a b d R) :=
      FiveRowRank.integrable_power_mul_of_patch p a b _ ha
        (LocalizedMomentRepair.repair_contDiff _ _ _ _).continuous
        (subset_closure.trans (repairU_tsupport lam A a b d hab))
    have hE (p : ℝ) : Integrable (fun R ↦ R ^ p * repairE lam A a b d R) :=
      FiveRowRank.integrable_power_mul_of_patch p a b _ ha
        (LocalizedMomentRepair.repair_contDiff _ _ _ _).continuous
        (subset_closure.trans (repairE_tsupport lam A a b d hab))
    fin_cases i
    · simpa [weightedDensity] using hU 1
    · simpa [weightedDensity] using hE 2
    · exact (hE (-2 - 2 * lam)).const_mul (2 * A)
    · exact (hU (1 - 2 * lam)).const_mul A
    · exact (hE (-2 * lam)).const_mul (-A)
  ext i
  have hf : (fun R ↦ rowDensity n (increment u n (repairU lam A a b d))
      (increment e n (repairE lam A a b d)) omega R i) =
      (fun R ↦ rowDensity n u e omega R i +
        weightedDensity lam A (repairU lam A a b d) (repairE lam A a b d) R i) := by
    funext R
    rw [rowDensity_increment hn, linearDensity_on_patch lam A a b ha _ _ _ _ hu he hdu hde]
    rfl
  change positiveIntegral _ = positiveIntegral _ + d i
  unfold positiveIntegral
  rw [hf, integral_add (hint i) (hint' i).integrableOn]
  change _ + positiveIntegral _ = _ + d i
  rw [hexact i]

section PhysicalHistories

/-- A profile of the radius and the parameter `η`. -/
abbrev JointProfile := ℝ × ℝ → ℝ
/-- A history of joint profiles indexed by slow order. -/
abbrev JointHistory := ℕ → JointProfile

/-- Freeze the parameter at `eta`. -/
noncomputable def slice (f : JointHistory) (eta : ℝ) : History := fun j R ↦ f j (R, eta)

/-- Compact positive-radius sources identify the primitive with the
positive-radius total integral, without imposing values at negative radii. -/
theorem positiveIntegral_eq_primitive {f : Profile} {B R : ℝ} (hB : 0 ≤ B) (hR : B ≤ R)
    (hf : ∀ t, B ≤ t → f t = 0) : positiveIntegral f = ∫ t in (0 : ℝ)..R, f t := by
  rw [intervalIntegral.integral_of_le (hB.trans hR)]
  apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
  · intro t ht
    exact ht.1
  · intro t ht
    have htR : R < t := by grind
    exact hf t (hR.trans htR.le)

/-- The pressure gradient of `pressureGradient`, evaluated on the slice at the parameter `w.2`. -/
noncomputable def jointPressureGradient (n : ℕ) (e : JointHistory) (omega : JointProfile)
    (w : ℝ × ℝ) : ℝ := pressureGradient n (slice e w.2) (fun R ↦ omega (R, w.2)) w.1

/-- Pressure is recomputed from its radial gradient, with zero axis datum. -/
noncomputable def pressureHistory (n : ℕ) (e : JointHistory)
    (omega : JointProfile) : JointProfile :=
  ProfileHistories.primitive (jointPressureGradient n e omega)

/-- The mass density `R u`. -/
noncomputable def weightedAxial (u : JointProfile) (w : ℝ × ℝ) : ℝ := w.1 * u w

/-- The radial primitive of the mass density `R u`. -/
noncomputable def massHistory (u : JointProfile) : JointProfile :=
  ProfileHistories.primitive (weightedAxial u)

/-- The radial primitive of the parameter derivative of the mass density. -/
noncomputable def parameterMassHistory (u : JointProfile) : JointProfile :=
  ProfileHistories.primitive (ProfileHistories.parameterPartial (weightedAxial u))

/-- The R-coordinate version of Equation (5.2), with both histories given by integrals. -/
noncomputable def fluxHistory (h lam : ℝ) (u : JointProfile) (w : ℝ × ℝ) : ℝ :=
  (w.2 * w.1 ^ 2 * u w - 2 * w.2 * (PositiveAxisSystem.dScale h + lam) * massHistory u w -
    PositiveAxisSystem.edge w.2 * parameterMassHistory u w) / PositiveAxisSystem.ell h w.2

/-- The operator `(2 η p u + d ∂η u - η R ∂R u) / L` in the radial coordinate, with power `p`. -/
noncomputable def radialZ (h power : ℝ) (u : JointProfile) (w : ℝ × ℝ) : ℝ :=
  (2 * w.2 * power * u w + PositiveAxisSystem.edge w.2 * ProfileHistories.parameterPartial u w -
    w.2 * w.1 * ProfileHistories.radialPartial u w) / PositiveAxisSystem.ell h w.2

/-- Open parameter domains retain all radial histories while keeping the
original parameter domain; no extension across its endpoints is needed. -/
noncomputable def parameterDomain (S : Set ℝ) (hS : IsOpen S) : ProfileHistories.RadialDomain where
  carrier := univ ×ˢ S
  isOpen := isOpen_univ.prod hS
  scale_mem := by intro p hp t ht; exact ⟨mem_univ _, hp.2⟩

/-- The pressure reconstruction needs smoothness only on the working
parameter domain. -/
theorem pressureHistory_contDiffOn {S : Set ℝ} (hS : IsOpen S)
    {n : ℕ} {e : JointHistory} {omega : JointProfile}
    (hq : ContDiffOn ℝ ∞ (jointPressureGradient n e omega) (univ ×ˢ S)) :
    ContDiffOn ℝ ∞ (pressureHistory n e omega) (univ ×ˢ S) :=
  ProfileHistories.primitive_smooth (parameterDomain S hS) hq

/-- When the pressure gradient is supported in `R < B` and the moments vanish, the pressure vanishes
for `R ≥ B`. -/
theorem pressureHistory_exterior_on {S : Set ℝ} {n : ℕ}
    {u e : JointHistory} {omega : JointProfile} {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ eta ∈ S, ∀ R, B ≤ R → jointPressureGradient n e omega (R, eta) = 0)
    (hm : ∀ eta ∈ S, moments n (slice u eta) (slice e eta) (fun R ↦ omega (R, eta)) = 0)
    {R eta : ℝ} (hR : B ≤ R) (heta : eta ∈ S) : pressureHistory n e omega (R, eta) = 0 := by
  rw [pressureHistory, ProfileHistories.primitive,
    ← positiveIntegral_eq_primitive hB hR (hs eta heta)]
  exact congrFun (hm eta heta) 2

/-- The parameter derivative commutes with multiplication by the radius. -/
theorem weightedAxial_parameterPartial_on {S : Set ℝ} (hS : IsOpen S)
    {u : JointProfile} (hu : ContDiffOn ℝ ∞ u (univ ×ˢ S))
    {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    ProfileHistories.parameterPartial (weightedAxial u) w =
      w.1 * ProfileHistories.parameterPartial u w := by
  have hd := (ProfileHistories.parameterPartial_hasDerivAt (parameterDomain S hS)
    hu (p := w) ⟨mem_univ _, hw⟩).const_mul w.1
  have he := ProfileHistories.parameterPartial_hasDerivAt (parameterDomain S hS)
    (contDiffOn_fst.mul hu) (p := w) ⟨mem_univ _, hw⟩
  exact he.unique hd

/-- The parameter derivative of the mass primitive is the primitive of the parameter derivative. -/
theorem massHistory_parameterPartial_on {S : Set ℝ} (hS : IsOpen S)
    {u : JointProfile} (hu : ContDiffOn ℝ ∞ u (univ ×ˢ S))
    {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    ProfileHistories.parameterPartial (massHistory u) w = parameterMassHistory u w :=
  ProfileHistories.parameterPartial_primitive (parameterDomain S hS)
    (contDiffOn_fst.mul hu) ⟨mem_univ _, hw⟩

/-- The radial divergence equation holds on an open parameter domain,
without any smooth extension past that domain. -/
theorem fluxHistory_hasDerivAt_on (h lam : ℝ) {S : Set ℝ} (hS : IsOpen S)
    {u : JointProfile} (hu : ContDiffOn ℝ ∞ u (univ ×ˢ S))
    {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    HasDerivAt (fun R ↦ fluxHistory h lam u (R, w.2))
      (-w.1 * radialZ h (-PositiveAxisSystem.a h + lam) u w) w.1 := by
  have huw : ContDiffOn ℝ ∞ (weightedAxial u) (univ ×ˢ S) := contDiffOn_fst.mul hu
  have hdu := ProfileHistories.radialPartial_hasDerivAt (parameterDomain S hS) hu
      (p := w) ⟨mem_univ _, hw⟩
  have hdm := ProfileHistories.primitive_hasDerivAt (parameterDomain S hS)
    huw (p := w) ⟨mem_univ _, hw⟩
  have hdn := ProfileHistories.primitive_hasDerivAt (parameterDomain S hS)
    (ProfileHistories.parameterPartial_smooth (parameterDomain S hS) huw)
    (p := w) ⟨mem_univ _, hw⟩
  have hd := (((((hasDerivAt_id w.1).fun_pow 2).fun_mul hdu).const_mul w.2).sub
    (hdm.const_mul (2 * w.2 * (PositiveAxisSystem.dScale h + lam)))).sub
      (hdn.const_mul (PositiveAxisSystem.edge w.2))
  have he := hd.div_const (PositiveAxisSystem.ell h w.2)
  rw [weightedAxial_parameterPartial_on hS hu hw] at he
  convert! he using 1
  · funext R
    simp [fluxHistory, massHistory, parameterMassHistory, id_eq]
    ring
  · simp only [weightedAxial, radialZ, PositiveAxisSystem.a, PositiveAxisSystem.dScale,
      id_eq, div_eq_mul_inv]
    ring

/-- When `u` is supported in `R < B` and its mass moment vanishes, the radial velocity from
Equation (5.2) vanishes for `R ≥ B`. -/
theorem fluxHistory_exterior_on (h lam : ℝ) {S : Set ℝ} (hS : IsOpen S)
    {u : JointProfile} (hu : ContDiffOn ℝ ∞ u (univ ×ˢ S)) {B : ℝ}
    (hB : 0 ≤ B) (hs : ∀ eta ∈ S, ∀ R, B ≤ R → u (R, eta) = 0)
    (hm : ∀ eta ∈ S, positiveIntegral (fun R ↦ R * u (R, eta)) = 0)
    {R eta : ℝ} (hR : B ≤ R) (heta : eta ∈ S) : fluxHistory h lam u (R, eta) = 0 := by
  have hmass : ∀ z ∈ S, massHistory u (R, z) = 0 := by
    intro z hz
    rw [massHistory, ProfileHistories.primitive,
      ← positiveIntegral_eq_primitive hB hR (fun t ht ↦ by cas)]
    exact hm z hz
  have hp : parameterMassHistory u (R, eta) = 0 := by
    rw [← massHistory_parameterPartial_on hS hu heta]
    have hd := ProfileHistories.parameterPartial_hasDerivAt (parameterDomain S hS)
      (ProfileHistories.primitive_smooth (parameterDomain S hS) (contDiffOn_fst.mul hu))
      (show (R, eta) ∈ univ ×ˢ S from ⟨mem_univ _, heta⟩)
    have he : (fun z ↦ massHistory u (R, z)) =ᶠ[nhds eta] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hS.mem_nhds heta] with z hz using hmass z hz
    exact hd.unique ((hasDerivAt_const eta 0).congr_of_eventuallyEq he)
  simp [fluxHistory, hs eta heta R hR, hmass eta heta, hp]

/-- The five densities of `rowDensity`, evaluated on the slice at the parameter `w.2`. -/
noncomputable def jointRowDensity (n : ℕ) (u e : JointHistory) (omega : JointProfile)
    (w : ℝ × ℝ) : Debt := rowDensity n (slice u w.2) (slice e w.2) (fun R ↦ omega (R, w.2)) w.1

/-- Each of the five row densities is smooth when the histories and the pressure gradient are. -/
theorem jointRowDensity_contDiffOn {S : Set (ℝ × ℝ)} {n : ℕ}
    {u e : JointHistory} {omega : JointProfile}
    (hu : ∀ j, j ≤ n → ContDiffOn ℝ ∞ (u j) S)
    (he : ∀ j, j ≤ n → ContDiffOn ℝ ∞ (e j) S)
    (hq : ContDiffOn ℝ ∞ (jointPressureGradient n e omega) S) (i : Fin 5) :
    ContDiffOn ℝ ∞ (fun w ↦ jointRowDensity n u e omega w i) S := by
  have hc {v : JointHistory} (hv : ∀ j, j ≤ n → ContDiffOn ℝ ∞ (v j) S) :
      ContDiffOn ℝ ∞ (fun w ↦ cauchy n (slice u w.2) (slice v w.2) w.1) S :=
    ContDiffOn.sum fun j hj ↦
      (hu j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).mul (hv (n - j) (Nat.sub_le _ _))
  fin_cases i
  · exact contDiffOn_fst.mul (hu n le_rfl)
  · exact (contDiffOn_fst.pow 2).mul (he n le_rfl)
  · exact hq
  · exact (contDiffOn_fst.pow 2).mul (hc he)
  · exact (contDiffOn_fst.mul (hc hu)).sub
      (((contDiffOn_fst.pow 2).div_const 2).mul hq)

/-- The order-zero angular tail need not be compact: every summand of the
positive-order self-convolution contains a strictly positive index. -/
theorem jointRowDensity_exterior {n : ℕ} (hn : 0 < n) (u e : JointHistory) (omega : JointProfile)
    (w : ℝ × ℝ) (hu : ∀ j, j ≤ n → u j w = 0)
    (he : ∀ j, 0 < j → j ≤ n → e j w = 0) (hw : omega w = 0) :
    jointRowDensity n u e omega w = 0 := by
  have hc (v : History) : cauchy n (slice u w.2) v w.1 = 0 := by
    unfold cauchy PositiveAxisSystem.convolution
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    change u j w * v (n - j) w.1 = 0
    rw [hu j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), zero_mul]
  have hee : cauchy n (slice e w.2) (slice e w.2) w.1 = 0 := by
    unfold cauchy PositiveAxisSystem.convolution
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    change e j w * e (n - j) w = 0
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [Nat.sub_zero, he n hn le_rfl, mul_zero]
    · rw [he j hj0 (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), zero_mul]
  ext i
  fin_cases i <;> simp [jointRowDensity, rowDensity, pressureGradient, hc, hee,
    slice, hu n le_rfl, he n hn le_rfl, hw]

/-- A single explicit smooth family repairs all five rows on the parameter
domain. Its debts are the finite-profile integrals; only order n is
changed, and the known Ω term remains untouched. -/
theorem exists_parameterized_exact_repair (lam a b : ℝ) (hlam : 0 < lam)
    (ha : 0 < a) (hab : a < b) {S : Set ℝ} (hS : IsOpen S)
    {n : ℕ} (hn : 0 < n) (u e : JointHistory) (omega : JointProfile) (A : ℝ → ℝ)
    (hA : ContDiffOn ℝ ∞ A S) (hAn : ∀ eta ∈ S, A eta ≠ 0)
    (hU₀ : ∀ eta ∈ S, ∀ R ∈ Ioo a b, u 0 (R, eta) = 0)
    (hE₀ : ∀ eta ∈ S, ∀ R ∈ Ioo a b, e 0 (R, eta) = FiveRowRank.background lam (A eta) R)
    (hd : ∀ i, ContDiffOn ℝ ∞ (fun w ↦ jointRowDensity n u e omega w i) (univ ×ˢ S))
    {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ eta ∈ S, ∀ R, B ≤ R → jointRowDensity n u e omega (R, eta) = 0) :
    ∃ du de : JointProfile,
      ContDiffOn ℝ ∞ du (univ ×ˢ S) ∧ ContDiffOn ℝ ∞ de (univ ×ˢ S) ∧
      (∀ eta, tsupport (fun R ↦ du (R, eta)) ⊆ Ioo a b) ∧
      (∀ eta, tsupport (fun R ↦ de (R, eta)) ⊆ Ioo a b) ∧
      ∀ eta ∈ S, moments n (increment (slice u eta) n (fun R ↦ du (R, eta)))
        (increment (slice e eta) n (fun R ↦ de (R, eta))) (fun R ↦ omega (R, eta)) = 0 := by
  let debt : ℝ → Debt := fun eta ↦ -moments n (slice u eta) (slice e eta) (fun R ↦ omega (R, eta))
  let du : JointProfile := fun w ↦ repairU lam (A w.2) a b (debt w.2) w.1
  let de : JointProfile := fun w ↦ repairE lam (A w.2) a b (debt w.2) w.1
  have hdebt : ContDiffOn ℝ ∞ debt S := by
    refine (contDiffOn_pi.mpr fun i ↦ ?_).neg
    refine ((ProfileHistories.primitive_smooth (parameterDomain S hS) (hd i)).comp
      ((contDiffOn_const (c := B)).prodMk contDiffOn_id) fun eta heta ↦ ⟨mem_univ _, heta⟩).congr
      fun eta heta ↦ ?_
    exact positiveIntegral_eq_primitive hB le_rfl fun R hR ↦ congrFun (hs eta heta R hR) i
  have hswap : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ (w.2, w.1)) (univ ×ˢ S) :=
    contDiffOn_snd.prodMk contDiffOn_fst
  have hswap_mem : MapsTo (fun w : ℝ × ℝ ↦ (w.2, w.1)) (univ ×ˢ S) (S ×ˢ univ) :=
    fun w hw ↦ ⟨hw.2, mem_univ _⟩
  have hdu : ContDiffOn ℝ ∞ du (univ ×ˢ S) :=
    (FiveRowRank.repair_joint_contDiffOn (E := ℝ) (n := 2)
      (FiveRowRank.axialPowers lam) (FiveRowRank.cellLower a b) (FiveRowRank.cellUpper a b)
      (S := S) (d := fun p ↦ axialDebt (A p) (debt p)) (contDiffOn_pi.mpr fun i ↦ by
        fin_cases i
        exacts [contDiffOn_pi.mp hdebt 0, (contDiffOn_pi.mp hdebt 3).div hA hAn])).comp
      (f := fun w : ℝ × ℝ ↦ (w.2, w.1)) hswap hswap_mem
  have hde : ContDiffOn ℝ ∞ de (univ ×ˢ S) :=
    (FiveRowRank.repair_joint_contDiffOn (E := ℝ) (n := 3)
      (FiveRowRank.angularPowers lam) (FiveRowRank.cellLower a b) (FiveRowRank.cellUpper a b)
      (S := S) (d := fun p ↦ angularDebt (A p) (debt p)) (contDiffOn_pi.mpr fun i ↦ by
        fin_cases i
        exacts [contDiffOn_pi.mp hdebt 1, (contDiffOn_pi.mp hdebt 2).div (contDiffOn_const.mul hA)
          fun p hp ↦ mul_ne_zero two_ne_zero (hAn p hp),
              (contDiffOn_pi.mp hdebt 4).neg.div hA hAn])).comp
      (f := fun w : ℝ × ℝ ↦ (w.2, w.1)) hswap hswap_mem
  refine ⟨du, de, hdu, hde, ?_, ?_, ?_⟩
  · intro eta
    exact repairU_tsupport lam (A eta) a b (debt eta) hab
  · intro eta
    exact repairE_tsupport lam (A eta) a b (debt eta) hab
  · intro eta heta
    have hi (i : Fin 5) : IntegrableOn (fun R ↦ rowDensity n (slice u eta) (slice e eta)
        (fun r ↦ omega (r, eta)) R i) (Ioi 0) := by
      have hf : ContinuousOn (fun R ↦ jointRowDensity n u e omega (R, eta) i) (Icc 0 B) :=
        (hd i).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun R _ ↦ ⟨mem_univ _, heta⟩)
      refine (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self).of_ae_sdiff_eq_zero
        measurableSet_Ioi.nullMeasurableSet (Filter.Eventually.of_forall fun R hR ↦ ?_)
      exact congrFun (hs eta heta R (le_of_not_ge fun h ↦ hR.2 ⟨hR.1, h⟩)) i
    simpa only [du, de, debt, add_neg_cancel] using moments_repair lam (A eta) a b (debt eta) hn
      (slice u eta) (slice e eta) (fun R ↦ omega (R, eta)) hlam (hAn eta heta) ha hab
      (hU₀ eta heta) (hE₀ eta heta) hi

end PhysicalHistories

end NavierStokes.PositiveOrderMoments
