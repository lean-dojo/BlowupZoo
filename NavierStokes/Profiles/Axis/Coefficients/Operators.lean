/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Axis.Coefficients.Space

/-!
# Bounded operators on the compatible natural-axis coefficient space

The operators of Lemma B.1 on the coefficient space `Bρ` are multiplication, radial averaging, the
radial primitive `I`, the parameter primitive `∂η I`, multiplication by `Y`, the regular inverse
`J_r` of (B.5), and the three bilinear inverses behind the mixed estimate (B.6). Each operator is
given by its jets, and the output jets are shown to be compatible, so the operators act on smooth
coefficient functions in the complete space. The numerical bounds come from `AxisWeightEstimates`:
the algebra constant `64` and the weight ratios `80` and `80/ε` of (B.9) and (B.10).

## Main definitions

* `BoundedLinearJetFamily`, `BoundedBilinearJetFamily`: jet data of a bounded linear or bilinear
  operation, turned into operators by `linearLift` and `bilinearLift`.
* `product`: continuous bilinear multiplication of coefficient functions.
* `average`, `primitive`, `regularInverse`, `parameterPrimitive`, `mulY`: the linear operators
  of Lemma B.1.
* `inverseMixed`, `inverseParamProduct`, `inverseDotProduct`: the bilinear inverses
  `J_r ((∂η f) D_Y g)`, `J_r ((∂η f) g)` and `J_r (f D_Y g)`.

## Main results

* `coefficient_product`: the coefficients of a product are the Cauchy convolution.
* `primitive_row_bound`, `inverse_row_bound`, `parameter_primitive_row_bound`: the weight losses
  `80` and `80/ε` of (B.9) and (B.10).
* `differentialFamily_bound`: the mixed estimate behind (B.6).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma B.1 and its proof: multiplication, `J_ν`, radial averaging, `I`, `∂_η I` and multiplication
  by `Y` on `Bρ`, the weight ratios (B.9) and (B.10), and the mixed estimate (B.6).
-/

public section

noncomputable section

namespace NavierStokes.AxisOperators

open Finset Finset.Nat Set
open AxisWeightEstimates AxisCoefficientSpace
open scoped BigOperators Topology BoundedContinuousFunction

private local instance (I : Window) (ε : ℝ) : NormedAddCommGroup (AxisSpace I ε) := inferInstance
private local instance (I : Window) (ε : ℝ) : NormedSpace ℝ (AxisSpace I ε) := inferInstance

/-- Axis coefficient operators carry the canonical operator norm. -/
local instance axisOperatorNormedAddCommGroup (I : Window) (ε : ℝ) :
    NormedAddCommGroup (AxisSpace I ε →L[ℝ] AxisSpace I ε) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := AxisSpace I ε) (F := AxisSpace I ε) (σ₁₂ := RingHom.id ℝ)

/-- The finite Leibniz sum for one parameter derivative order. -/
def leibnizSum (f g : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ kl ∈ antidiagonal m, (m.choose kl.1 : ℝ) * f kl.1 * g kl.2

/-- Pascal's identity is exactly the derivative recurrence for the Leibniz sum. -/
private theorem leibnizSum_succ (f g : ℕ → ℝ) (m : ℕ) :
    leibnizSum f g (m + 1) =
      leibnizSum (fun k ↦ f (k + 1)) g m +
        leibnizSum f (fun l ↦ g (l + 1)) m := by
  have h := sum_antidiagonal_choose_succ_mul (R := ℝ) (fun k l ↦ f k * g l) m
  simp only [← mul_assoc] at h
  unfold leibnizSum
  rw [h, add_comm]
  congr 1
  exact sum_congr rfl fun kl hkl ↦ by
    rw [← Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hkl).symm]

/-- A Leibniz sum of continuous jet families is continuous. -/
private theorem continuousOn_leibnizSum (I : Window) (f g : ℕ → ℝ → ℝ)
    (hf : ∀ k, ContinuousOn (f k) I.interval)
    (hg : ∀ k, ContinuousOn (g k) I.interval) (m : ℕ) :
    ContinuousOn (fun x ↦ leibnizSum (fun k ↦ f k x) (fun k ↦ g k x) m) I.interval := by
  apply continuousOn_finsetSum
  intro kl _
  exact (continuousOn_const.mul (hf kl.1)).mul (hg kl.2)

/-- First derivatives of the finite Leibniz sum reproduce the next jet. -/
private theorem hasDerivWithinAt_leibnizSum (I : Window) (f g : ℕ → ℝ → ℝ)
    (hf : ∀ k x, x ∈ I.interval → HasDerivWithinAt (f k) (f (k + 1) x) I.interval x)
    (hg : ∀ k x, x ∈ I.interval → HasDerivWithinAt (g k) (g (k + 1) x) I.interval x)
    (m : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    HasDerivWithinAt
      (fun y ↦ leibnizSum (fun k ↦ f k y) (fun k ↦ g k y) m)
      (leibnizSum (fun k ↦ f k x) (fun k ↦ g k x) (m + 1)) I.interval x := by
  have h := HasDerivWithinAt.fun_sum (u := antidiagonal m) (fun kl _ ↦
    (((hf kl.1 x hx).const_mul (m.choose kl.1 : ℝ)).fun_mul (hg kl.2 x hx)))
  convert! h using 1
  rw [leibnizSum_succ]
  unfold leibnizSum
  simp only [← Finset.sum_add_distrib]

/-- Compatible input jets, with the indices in coefficient-first order. -/
abbrev inputJet (I : Window) (ε : ℝ) (A : AxisSpace I ε) (n m : ℕ) : ℝ → ℝ :=
  jet I (weight ε) A.val n m

/-- Each input jet is bounded by the norm times its weight. -/
theorem inputJet_bound (I : Window) {ε : ℝ} (hε : 0 < ε) (A : AxisSpace I ε)
    (n m : ℕ) (x : ℝ) :
    |inputJet I ε A n m x| ≤ ‖A‖ * weight ε n m := by
  simpa only [abs_of_pos (weight_pos hε n m), mul_comm] using
    abs_jet_le I (weight ε) A n m x

/-- Product jets are finite radial convolutions of the Leibniz sums. -/
def productFamily (I : Window) (ε : ℝ) (A B : AxisSpace I ε) (n m : ℕ) (x : ℝ) : ℝ :=
  jetProduct (fun i k ↦ inputJet I ε A i k x) (fun j l ↦ inputJet I ε B j l x) n m

/-- The product jet family is continuous in the parameter. -/
theorem productFamily_continuous (I : Window) (ε : ℝ) (A B : AxisSpace I ε) (n m : ℕ) :
    ContinuousOn (productFamily I ε A B n m) I.interval := by
  change ContinuousOn (fun x ↦ ∑ ij ∈ antidiagonal n,
    leibnizSum (fun k ↦ inputJet I ε A ij.1 k x) (fun l ↦ inputJet I ε B ij.2 l x) m) I.interval
  apply continuousOn_finsetSum
  intro ij _
  exact continuousOn_leibnizSum I _ _
    (fun k ↦ (continuous_jet I (weight ε) A.val ij.1 k).continuousOn)
    (fun l ↦ (continuous_jet I (weight ε) B.val ij.2 l).continuousOn) m

/-- Data for a linear operation on compatible coefficient jets. -/
structure BoundedLinearJetFamily (I : Window) (ε : ℝ) where
  /-- The output jet of degree `n` and parameter order `m` at the parameter `x`. -/
  value : AxisSpace I ε → ℕ → ℕ → ℝ → ℝ
  /-- The operator norm bound. -/
  boundConstant : ℝ
  /-- The common operator bound is nonnegative. -/
  bound_nonneg : 0 ≤ boundConstant
  /-- Each coefficient jet is continuous on the parameter interval. -/
  cont : ∀ A n m, ContinuousOn (value A n m) I.interval
  /-- Successive coefficient jets are derivatives within the parameter interval. -/
  deriv : ∀ A n m x, x ∈ I.interval →
    HasDerivWithinAt (value A n m) (value A n (m + 1) x) I.interval x
  /-- Every coefficient jet is additive in the input. -/
  add : ∀ A B n m x, value (A + B) n m x = value A n m x + value B n m x
  /-- Every coefficient jet commutes with real scalar multiplication of the input. -/
  smul : ∀ c A n m x, value (c • A) n m x = c * value A n m x
  /-- Each jet is bounded by the input norm times the stated weighted operator bound. -/
  bound : ∀ A n m x, x ∈ I.interval →
    |value A n m x| ≤ (boundConstant * ‖A‖) * weight ε n m

/-- The element of the axis space defined by a bounded linear jet family. -/
@[expose] def linearValue (I : Window) {ε : ℝ} (hε : 0 < ε)
    (F : BoundedLinearJetFamily I ε) (A : AxisSpace I ε) : AxisSpace I ε :=
  ofJetFamily I (weight ε) (weight_pos hε) (F.value A) (F.cont A) (F.deriv A)
    (F.boundConstant * ‖A‖) (mul_nonneg F.bound_nonneg (norm_nonneg A)) (F.bound A)

/-- The jets of `linearValue` are the values of the family. -/
private theorem jet_linearValue (I : Window) {ε : ℝ} (hε : 0 < ε)
    (F : BoundedLinearJetFamily I ε) (A : AxisSpace I ε) (n m : ℕ)
    {x : ℝ} (hx : x ∈ I.interval) :
    inputJet I ε (linearValue I hε F A) n m x = F.value A n m x := by
  unfold linearValue inputJet
  apply jet_ofJetFamily
  exact hx

/-- The element defined by a bounded linear family has norm at most the family's constant times the
input norm. -/
theorem norm_linearValue_le (I : Window) {ε : ℝ} (hε : 0 < ε)
    (F : BoundedLinearJetFamily I ε) (A : AxisSpace I ε) :
    ‖linearValue I hε F A‖ ≤ F.boundConstant * ‖A‖ := by
  unfold linearValue
  apply norm_ofJetFamily_le

/-- `linearValue` as a linear map. -/
@[expose] def linearValueMap (I : Window) {ε : ℝ} (hε : 0 < ε)
    (F : BoundedLinearJetFamily I ε) : AxisSpace I ε →ₗ[ℝ] AxisSpace I ε where
  toFun := linearValue I hε F
  map_add' A B := coefficient_ext I (weight ε) (fun n m ↦ (weight_pos hε n m).ne') _ _
    fun n x hx ↦ by
    simp only [coefficient, Submodule.coe_add, jet_add, jet_linearValue I hε F _ _ 0 hx, F.add]
  map_smul' c A := coefficient_ext I (weight ε) (fun n m ↦ (weight_pos hε n m).ne') _ _
    fun n x hx ↦ by
      simp only [coefficient, Submodule.coe_smul, jet_smul, jet_linearValue I hε F _ _ 0 hx,
        F.smul, RingHom.id_apply]

/-- `linearValue` as a continuous linear operator. -/
@[expose] def linearLift (I : Window) {ε : ℝ} (hε : 0 < ε)
    (F : BoundedLinearJetFamily I ε) : AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  (linearValueMap I hε F).mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := AxisSpace I ε) (F := AxisSpace I ε) (σ := RingHom.id ℝ) F.boundConstant
    (by exact norm_linearValue_le I hε F)

/-- The jets of `linearLift` are the values of the family. -/
theorem jet_linearLift (I : Window) {ε : ℝ} (hε : 0 < ε)
    (F : BoundedLinearJetFamily I ε) (A : AxisSpace I ε) (n m : ℕ)
    {x : ℝ} (hx : x ∈ I.interval) :
    inputJet I ε (linearLift I hε F A) n m x = F.value A n m x := by
  exact jet_linearValue I hε F A n m hx

/-- The operator norm of `linearLift` is at most the family's constant. -/
private theorem norm_linearLift_le (I : Window) {ε : ℝ} (hε : 0 < ε)
    (F : BoundedLinearJetFamily I ε) : ‖linearLift I hε F‖ ≤ F.boundConstant :=
  LinearMap.mkContinuous_norm_le _ F.bound_nonneg _

/-- Data for a bilinear operation, including its derivative compatibility. -/
structure BoundedBilinearJetFamily (I : Window) (ε : ℝ) where
  /-- The output jet of degree `n` and parameter order `m` at the parameter `x`. -/
  value : AxisSpace I ε → AxisSpace I ε → ℕ → ℕ → ℝ → ℝ
  /-- The bilinear norm bound. -/
  boundConstant : ℝ
  /-- The common bilinear operator bound is nonnegative. -/
  bound_nonneg : 0 ≤ boundConstant
  /-- Each coefficient jet is continuous on the parameter interval. -/
  cont : ∀ A B n m, ContinuousOn (value A B n m) I.interval
  /-- Successive coefficient jets are derivatives within the parameter interval. -/
  deriv : ∀ A B n m x, x ∈ I.interval →
    HasDerivWithinAt (value A B n m) (value A B n (m + 1) x) I.interval x
  /-- Every coefficient jet is additive in its first input. -/
  add_left : ∀ A B C n m x, value (A + B) C n m x = value A C n m x + value B C n m x
  /-- Every coefficient jet commutes with real scaling of its first input. -/
  smul_left : ∀ c A B n m x, value (c • A) B n m x = c * value A B n m x
  /-- Every coefficient jet is additive in its second input. -/
  add_right : ∀ A B C n m x, value A (B + C) n m x = value A B n m x + value A C n m x
  /-- Every coefficient jet commutes with real scaling of its second input. -/
  smul_right : ∀ c A B n m x, value A (c • B) n m x = c * value A B n m x
  /-- Each jet is bounded by both input norms times the weighted bilinear operator bound. -/
  bound : ∀ A B n m x, x ∈ I.interval →
    |value A B n m x| ≤ (boundConstant * ‖A‖ * ‖B‖) * weight ε n m

/-- The element of the axis space defined by a bounded bilinear jet family. -/
@[expose] def bilinearValue (I : Window) {ε : ℝ} (hε : 0 < ε)
    (F : BoundedBilinearJetFamily I ε) (A B : AxisSpace I ε) : AxisSpace I ε :=
  ofJetFamily I (weight ε) (weight_pos hε) (F.value A B) (F.cont A B) (F.deriv A B)
    (F.boundConstant * ‖A‖ * ‖B‖)
    (mul_nonneg (mul_nonneg F.bound_nonneg (norm_nonneg A)) (norm_nonneg B)) (F.bound A B)

/-- The jets of `bilinearValue` are the values of the family. -/
private theorem jet_bilinearValue (I : Window) {ε : ℝ} (hε : 0 < ε)
    (F : BoundedBilinearJetFamily I ε) (A B : AxisSpace I ε) (n m : ℕ)
    {x : ℝ} (hx : x ∈ I.interval) :
    inputJet I ε (bilinearValue I hε F A B) n m x = F.value A B n m x := by
  unfold bilinearValue inputJet
  apply jet_ofJetFamily
  exact hx

/-- The element defined by a bounded bilinear family is bounded by the family's constant times both
input norms. -/
theorem norm_bilinearValue_le (I : Window) {ε : ℝ} (hε : 0 < ε)
    (F : BoundedBilinearJetFamily I ε) (A B : AxisSpace I ε) :
    ‖bilinearValue I hε F A B‖ ≤ F.boundConstant * ‖A‖ * ‖B‖ := by
  unfold bilinearValue
  apply norm_ofJetFamily_le

/-- `bilinearValue` as a bilinear map. -/
@[expose] def bilinearValueMap (I : Window) {ε : ℝ} (hε : 0 < ε)
    (F : BoundedBilinearJetFamily I ε) : AxisSpace I ε →ₗ[ℝ] AxisSpace I ε →ₗ[ℝ] AxisSpace I ε :=
  LinearMap.mk₂ ℝ (bilinearValue I hε F)
    (fun A B C ↦ coefficient_ext I (weight ε) (fun n m ↦ (weight_pos hε n m).ne') _ _
      fun n x hx ↦ by
        simp only [coefficient, Submodule.coe_add, jet_add,
          jet_bilinearValue I hε F _ _ _ 0 hx, F.add_left])
    (fun c A B ↦ coefficient_ext I (weight ε) (fun n m ↦ (weight_pos hε n m).ne') _ _
      fun n x hx ↦ by
        simp only [coefficient, Submodule.coe_smul, jet_smul,
          jet_bilinearValue I hε F _ _ _ 0 hx, F.smul_left])
    (fun A B C ↦ coefficient_ext I (weight ε) (fun n m ↦ (weight_pos hε n m).ne') _ _
      fun n x hx ↦ by
        simp only [coefficient, Submodule.coe_add, jet_add,
          jet_bilinearValue I hε F _ _ _ 0 hx, F.add_right])
    (fun c A B ↦ coefficient_ext I (weight ε) (fun n m ↦ (weight_pos hε n m).ne') _ _
      fun n x hx ↦ by
        simp only [coefficient, Submodule.coe_smul, jet_smul,
          jet_bilinearValue I hε F _ _ _ 0 hx, F.smul_right])

/-- `bilinearValue` as a continuous bilinear operator. -/
@[expose] def bilinearLift (I : Window) {ε : ℝ} (hε : 0 < ε)
    (F : BoundedBilinearJetFamily I ε) :
    AxisSpace I ε →L[ℝ] AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  (bilinearValueMap I hε F).mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := AxisSpace I ε) (F := AxisSpace I ε) (G := AxisSpace I ε)
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) F.boundConstant
    (by exact norm_bilinearValue_le I hε F)

/-- The jets of `bilinearLift` are the values of the family. -/
private theorem jet_bilinearLift (I : Window) {ε : ℝ} (hε : 0 < ε)
    (F : BoundedBilinearJetFamily I ε) (A B : AxisSpace I ε) (n m : ℕ)
    {x : ℝ} (hx : x ∈ I.interval) :
    inputJet I ε (bilinearLift I hε F A B) n m x = F.value A B n m x :=
  jet_bilinearValue I hε F A B n m hx

/-- The bilinear jet family of the product, with the algebra constant `64`. -/
@[expose] def productData (I : Window) {ε : ℝ} (hε : 0 < ε) : BoundedBilinearJetFamily I ε where
  value := productFamily I ε
  boundConstant := 64
  bound_nonneg := by norm_num
  cont := productFamily_continuous I ε
  deriv A B n m x hx := by
    exact HasDerivWithinAt.fun_sum (u := antidiagonal n) fun ij _ ↦
      hasDerivWithinAt_leibnizSum I _ _
        (fun k y hy ↦ hasDerivWithinAt_jet I (weight ε) A ij.1 k hy)
        (fun l y hy ↦ hasDerivWithinAt_jet I (weight ε) B ij.2 l hy) m hx
  add_left := by
    intro A B C n m x
    simp only [productFamily, jetProduct, inputJet, Submodule.coe_add, jet_add,
      add_mul, mul_add, Finset.sum_add_distrib]
  smul_left := by
    intro c A B n m x
    simp only [productFamily, jetProduct, inputJet, Submodule.coe_smul, jet_smul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  add_right := by
    intro A B C n m x
    simp only [productFamily, jetProduct, inputJet, Submodule.coe_add, jet_add, mul_add,
      Finset.sum_add_distrib]
  smul_right := by
    intro c A B n m x
    simp only [productFamily, jetProduct, inputJet, Submodule.coe_smul, jet_smul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  bound A B n m x _ := by
    exact jetProduct_bound hε (norm_nonneg A) (norm_nonneg B) _ _
      (fun i k ↦ inputJet_bound I hε A i k x) (fun j l ↦ inputJet_bound I hε B j l x) n m

/-- Continuous bilinear multiplication of coefficient functions. -/
@[expose] def product (I : Window) {ε : ℝ} (hε : 0 < ε) :
    AxisSpace I ε →L[ℝ] AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  bilinearLift I hε (productData I hε)

/-- The jets of a product are the Leibniz convolution of the input jets. -/
theorem jet_product (I : Window) {ε : ℝ} (hε : 0 < ε) (A B : AxisSpace I ε)
    (n m : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    inputJet I ε (product I hε A B) n m x =
      jetProduct (fun i k ↦ inputJet I ε A i k x) (fun j l ↦ inputJet I ε B j l x) n m :=
  jet_bilinearLift I hε (productData I hε) A B n m hx

/-- The coefficients of a product are the Cauchy convolution of the input coefficients. -/
theorem coefficient_product (I : Window) {ε : ℝ} (hε : 0 < ε) (A B : AxisSpace I ε)
    (n : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    coefficient I (weight ε) (product I hε A B) n x =
      ∑ ij ∈ antidiagonal n,
        coefficient I (weight ε) A ij.1 x * coefficient I (weight ε) B ij.2 x := by
  simpa only [jetProduct, antidiagonal_zero, Finset.sum_singleton, Prod.fst, Prod.snd,
    Nat.choose_zero_right, Nat.cast_one, one_mul, coefficient] using jet_product I hε A B n 0 hx

/-- A scalar multiple of a shifted coefficient/derivative row. `averageData`, `primitiveData`,
`inverseData`, `parameterPrimitiveData` and `multiplyYData` instantiate it with explicit verified
weight bounds. -/
@[expose] def rowData (I : Window) {ε : ℝ} (hε : 0 < ε) (c : ℕ → ℝ) (source : ℕ → ℕ)
    (offset : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hweight : ∀ n m, |c n| * weight ε (source n) (offset + m) ≤ K * weight ε n m) :
    BoundedLinearJetFamily I ε where
  value := fun A n m x ↦ c n * inputJet I ε A (source n) (offset + m) x
  boundConstant := K
  bound_nonneg := hK
  cont := by
    intro A n m
    exact continuousOn_const.mul (continuous_jet I (weight ε) A.val (source n)
      (offset + m)).continuousOn
  deriv := by
    intro A n m x hx
    simpa only [Nat.add_assoc] using
      (hasDerivWithinAt_jet I (weight ε) A (source n) (offset + m) hx).const_mul (c n)
  add := by
    intro A B n m x
    simp only [inputJet, Submodule.coe_add, jet_add, mul_add]
  smul := by
    intro a A n m x
    simp only [inputJet, Submodule.coe_smul, jet_smul]
    ring
  bound := by
    intro A n m x hx
    rw [abs_mul]
    calc
      _ ≤ |c n| * (‖A‖ * weight ε (source n) (offset + m)) :=
        mul_le_mul_of_nonneg_left (inputJet_bound I hε A _ _ x) (abs_nonneg _)
      _ = ‖A‖ * (|c n| * weight ε (source n) (offset + m)) := by ring
      _ ≤ ‖A‖ * (K * weight ε n m) := mul_le_mul_of_nonneg_left (hweight n m) (norm_nonneg A)
      _ = _ := by ring

/-- The degree shift factor `1/n` of the radial primitive, zero in degree zero. -/
@[expose] def primitiveScale : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 / ((n : ℝ) + 1)

/-- The degree shift factor `1/((n)(n - 1 + r))` of the regular inverse `J_r` in (B.5), zero in
degree zero. -/
def inverseScale (r : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 / radialDivisor r n

/-- The degree shift factor of multiplication by `Y`, one except in degree zero. -/
@[expose] def multiplyYScale : ℕ → ℝ
  | 0 => 0
  | _ + 1 => 1

/-- Radial averaging does not increase any weighted row. -/
theorem average_row_bound {ε : ℝ} (hε : 0 < ε) (n m : ℕ) :
    |1 / ((n : ℝ) + 1)| * weight ε n (0 + m) ≤ 1 * weight ε n m := by
  rw [Nat.zero_add, one_mul, abs_of_pos (by positivity : 0 < 1 / ((n : ℝ) + 1))]
  have hden : (1 : ℝ) ≤ n + 1 := by norm_num
  simpa only [one_div, div_eq_mul_inv, one_mul,
    mul_comm] using div_le_self (weight_pos hε n m).le hden

/-- The radial primitive loses at most the factor `80` of (B.9). -/
theorem primitive_row_bound {ε : ℝ} (hε : 0 < ε) (n m : ℕ) :
    |primitiveScale n| * weight ε n.pred (0 + m) ≤ 80 * weight ε n m := by
  cases n with
  | zero =>
      simp only [primitiveScale, abs_zero, zero_mul]
      exact mul_nonneg (by norm_num) (weight_pos hε 0 m).le
  | succ n =>
      simp only [primitiveScale, Nat.pred_succ, Nat.zero_add]
      simpa only [Nat.zero_add, one_mul] using
        (average_row_bound hε n m).trans (by simpa only [one_mul] using weight_radial_shift hε n m)

/-- The regular inverse loses at most the factor `80` of (B.9). -/
theorem inverse_row_bound {ε : ℝ} (hε : 0 < ε) {r : ℕ} (hr : 1 ≤ r) (n m : ℕ) :
    |inverseScale r n| * weight ε n.pred (0 + m) ≤ 80 * weight ε n m := by
  cases n with
  | zero =>
      simp only [inverseScale, abs_zero, zero_mul]
      exact mul_nonneg (by norm_num) (weight_pos hε 0 m).le
  | succ n =>
      rw [inverseScale, Nat.pred_succ, Nat.zero_add,
        abs_of_pos (one_div_pos.mpr (radialDivisor_pos hr n))]
      have hdiv := div_le_self (weight_pos hε n m).le (radialDivisor_ge_one hr n)
      have hsmall : (1 / radialDivisor r n) * weight ε n m ≤ weight ε n m := by grind
      exact hsmall.trans (weight_radial_shift hε n m)

/-- The parameter primitive loses at most the factor `80/ε` of (B.10). -/
theorem parameter_primitive_row_bound {ε : ℝ} (hε : 0 < ε) (n m : ℕ) :
    |primitiveScale n| * weight ε n.pred (1 + m) ≤ (80 / ε) * weight ε n m := by
  cases n with
  | zero =>
      simp only [primitiveScale, abs_zero, zero_mul]
      exact mul_nonneg (by positivity) (weight_pos hε 0 m).le
  | succ n =>
      rw [primitiveScale, Nat.pred_succ, abs_of_pos (by positivity : 0 < 1 / ((n : ℝ) + 1))]
      have hdiv : weight ε n (m + 1) / ((n : ℝ) + 1) ≤ (80 / ε) * weight ε (n + 1) m := by
        apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
        convert! weight_parameter_radial_shift hε n m using 1 ; ring
      simpa only [Nat.add_comm 1 m, one_div, div_eq_mul_inv, one_mul, mul_comm] using hdiv

/-- Multiplication by `Y` loses at most the factor `80` of (B.9). -/
theorem multiplyY_row_bound {ε : ℝ} (hε : 0 < ε) (n m : ℕ) :
    |multiplyYScale n| * weight ε n.pred (0 + m) ≤ 80 * weight ε n m := by
  cases n with
  | zero =>
      simp only [multiplyYScale, abs_zero, zero_mul]
      exact mul_nonneg (by norm_num) (weight_pos hε 0 m).le
  | succ n =>
      simpa only [multiplyYScale, abs_one, one_mul, Nat.pred_succ, Nat.zero_add] using
        weight_radial_shift hε n m

/-- The linear jet family of radial averaging. -/
@[expose] def averageData (I : Window) {ε : ℝ} (hε : 0 < ε) : BoundedLinearJetFamily I ε :=
  rowData I hε (fun n ↦ 1 / ((n : ℝ) + 1)) id 0 1 (by norm_num) (average_row_bound hε)

/-- The linear jet family of the radial primitive. -/
@[expose] def primitiveData (I : Window) {ε : ℝ} (hε : 0 < ε) : BoundedLinearJetFamily I ε :=
  rowData I hε primitiveScale Nat.pred 0 80 (by norm_num) (primitive_row_bound hε)

/-- The linear jet family of the regular inverse `J_r`. -/
@[expose] def inverseData (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r) :
    BoundedLinearJetFamily I ε :=
  rowData I hε (inverseScale r) Nat.pred 0 80 (by norm_num) (inverse_row_bound hε hr)

/-- The linear jet family of the parameter derivative of the radial primitive. -/
@[expose]
def parameterPrimitiveData (I : Window) {ε : ℝ} (hε : 0 < ε) : BoundedLinearJetFamily I ε :=
  rowData I hε primitiveScale Nat.pred 1 (80 / ε) (by positivity) (parameter_primitive_row_bound hε)

/-- The linear jet family of multiplication by `Y`. -/
@[expose] def multiplyYData (I : Window) {ε : ℝ} (hε : 0 < ε) : BoundedLinearJetFamily I ε :=
  rowData I hε multiplyYScale Nat.pred 0 80 (by norm_num) (multiplyY_row_bound hε)

/-- Radial averaging `A_X`, as a bounded operator. -/
@[expose] def average (I : Window) {ε : ℝ} (hε : 0 < ε) : AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  linearLift I hε (averageData I hε)

/-- The radial primitive `I`, as a bounded operator. -/
@[expose] def primitive (I : Window) {ε : ℝ} (hε : 0 < ε) : AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  linearLift I hε (primitiveData I hε)

/-- The regular inverse `J_r` of (B.5), as a bounded operator. -/
@[expose] def regularInverse (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r) :
    AxisSpace I ε →L[ℝ] AxisSpace I ε := linearLift I hε (inverseData I hε r hr)

/-- The operator `∂η I`, as a bounded operator. -/
@[expose]
def parameterPrimitive (I : Window) {ε : ℝ} (hε : 0 < ε) : AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  linearLift I hε (parameterPrimitiveData I hε)

/-- Multiplication by `Y`, as a bounded operator. -/
@[expose] def mulY (I : Window) {ε : ℝ} (hε : 0 < ε) : AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  linearLift I hε (multiplyYData I hε)

/-- Radial averaging has norm at most one. -/
theorem norm_average_le (I : Window) {ε : ℝ} (hε : 0 < ε) : ‖average I hε‖ ≤ 1 :=
  norm_linearLift_le I hε (averageData I hε)

/-- The regular inverse has no degree-zero jets. -/
theorem jet_regularInverse_zero (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r)
    (A : AxisSpace I ε) (m : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    inputJet I ε (regularInverse I hε r hr A) 0 m x = 0 := by
  change inputJet I ε (linearLift I hε (inverseData I hε r hr) A) 0 m x = 0
  rw [jet_linearLift I hε (inverseData I hε r hr) A 0 m hx]
  exact zero_mul _

/-- The degree-`(n + 1)` jets of the regular inverse are the degree-`n` jets divided by the radial
divisor. -/
theorem jet_regularInverse_succ (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r)
    (A : AxisSpace I ε) (n m : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    inputJet I ε (regularInverse I hε r hr A) (n + 1) m x =
      inputJet I ε A n m x / radialDivisor r n := by
  change inputJet I ε (linearLift I hε (inverseData I hε r hr) A) (n + 1) m x = _
  rw [jet_linearLift I hε (inverseData I hε r hr) A (n + 1) m hx]
  simp only [inverseData, rowData, inverseScale, Nat.pred_succ, Nat.zero_add]
  ring

/-- A radial inverse applied to a finite product with a fixed parameter shift
on the first factor and radial multiplier `d` on the second. -/
@[expose] def differentialFamily (I : Window) (ε : ℝ) (r p : ℕ) (d : ℕ → ℝ)
    (A B : AxisSpace I ε) : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, m, x =>
      ∑ ij ∈ antidiagonal n, ∑ kl ∈ antidiagonal m,
        ((d ij.2 / radialDivisor r n) * (m.choose kl.1 : ℝ)) *
          inputJet I ε A ij.1 (p + kl.1) x * inputJet I ε B ij.2 kl.2 x

/-- The recursion of the differential family in degree `n + 1`. -/
private theorem differentialFamily_succ_eq (I : Window) (ε : ℝ) (r p : ℕ) (d : ℕ → ℝ)
    (A B : AxisSpace I ε) (n m : ℕ) (x : ℝ) :
    differentialFamily I ε r p d A B (n + 1) m x =
      ∑ ij ∈ antidiagonal n, (d ij.2 / radialDivisor r n) *
        leibnizSum (fun k ↦ inputJet I ε A ij.1 (p + k) x)
          (fun l ↦ inputJet I ε B ij.2 l x) m := by
  simp only [differentialFamily, leibnizSum, Finset.mul_sum, mul_assoc]

/-- The scalar weight step behind (B.6): a shifted weight with a factor bounded by the divisor is
absorbed. -/
private theorem shifted_kernel_weight_le (D d a b C w w' v : ℝ)
    (hD : 0 < D) (hd : 0 ≤ d) (ha : 0 ≤ a) (_hb : 0 ≤ b) (hC : 0 ≤ C)
    (hw' : 0 ≤ w') (hv : 0 ≤ v) (hshift : w ≤ C * b * w') (hfactor : b * d ≤ D) :
    ((d / D) * a) * w * v ≤ C * (a * w' * v) := by
  have hratio : b * d / D ≤ 1 := (div_le_iff₀ hD).2 (by simpa using hfactor)
  have hcoef : 0 ≤ (d / D) * a := mul_nonneg (div_nonneg hd hD.le) ha
  calc
    _ ≤ ((d / D) * a) * (C * b * w') * v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift hcoef) hv
    _ = (C * (a * w' * v)) * (b * d / D) := by ring
    _ ≤ (C * (a * w' * v)) * 1 :=
      mul_le_mul_of_nonneg_left hratio (mul_nonneg hC (mul_nonneg (mul_nonneg ha hw') hv))
    _ = _ := mul_one _

/-- The mixed estimate is proved with the derivative shift and the radial
inverse together; the separate derivative need not be bounded. -/
theorem differentialFamily_bound (I : Window) {ε : ℝ} (hε : 0 < ε)
    (r p : ℕ) (hr : 1 ≤ r) (d b : ℕ → ℝ) (C : ℝ)
    (hd : ∀ j, 0 ≤ d j) (hb : ∀ i, 0 ≤ b i) (hC : 0 ≤ C)
    (hshift : ∀ i k, weight ε i (p + k) ≤ C * b i * weight ε (i + 1) k)
    (hfactor : ∀ n i j, i + j = n → b i * d j ≤ radialDivisor r n)
    (A B : AxisSpace I ε) (n m : ℕ) (x : ℝ) :
    |differentialFamily I ε r p d A B n m x| ≤
      ((64 * C) * ‖A‖ * ‖B‖) * weight ε n m := by
  cases n with
  | zero =>
      simp only [differentialFamily, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC)
        (norm_nonneg A)) (norm_nonneg B)) (weight_pos hε 0 m).le
  | succ n =>
      have hD := radialDivisor_pos hr n
      have hsum : |differentialFamily I ε r p d A B (n + 1) m x| ≤
          ∑ ij ∈ antidiagonal n, ∑ kl ∈ antidiagonal m,
            (‖A‖ * ‖B‖) * (C * ((m.choose kl.1 : ℝ) *
              weight ε (ij.1 + 1) kl.1 * weight ε ij.2 kl.2)) := by
        apply abs_double_sum_le
        intro ij hij kl _
        have hcoef : 0 ≤ (d ij.2 / radialDivisor r n) * (m.choose kl.1 : ℝ) :=
          mul_nonneg (div_nonneg (hd _) hD.le) (Nat.cast_nonneg _)
        have habs := abs_bilinear_term_le _ _ _ _ _ ‖A‖ ‖B‖ hcoef (norm_nonneg A)
          (weight_pos hε _ _).le
          (inputJet_bound I hε A ij.1 (p + kl.1) x) (inputJet_bound I hε B ij.2 kl.2 x)
        have hw := shifted_kernel_weight_le (radialDivisor r n) (d ij.2)
          (m.choose kl.1 : ℝ) (b ij.1) C (weight ε ij.1 (p + kl.1))
          (weight ε (ij.1 + 1) kl.1) (weight ε ij.2 kl.2) hD (hd ij.2) (Nat.cast_nonneg _)
          (hb ij.1) hC (weight_pos hε (ij.1 + 1) kl.1).le (weight_pos hε ij.2 kl.2).le
          (hshift ij.1 kl.1) (hfactor n ij.1 ij.2 (mem_antidiagonal.mp hij))
        exact habs.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg (norm_nonneg A) (norm_nonneg B)))
      have heq :
          (∑ ij ∈ antidiagonal n, ∑ kl ∈ antidiagonal m,
            (‖A‖ * ‖B‖) * (C * ((m.choose kl.1 : ℝ) *
              weight ε (ij.1 + 1) kl.1 * weight ε ij.2 kl.2))) =
          ((‖A‖ * ‖B‖) * C) * shiftedProductWeightSum ε n m := by
        simp only [shiftedProductWeightSum, Finset.mul_sum, mul_assoc]
      rw [heq] at hsum
      calc
        _ ≤ ((‖A‖ * ‖B‖) * C) * shiftedProductWeightSum ε n m := hsum
        _ ≤ ((‖A‖ * ‖B‖) * C) * (64 * weight ε (n + 1) m) :=
          mul_le_mul_of_nonneg_left (shiftedProductWeightSum_le hε n m)
            (mul_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg B)) hC)
        _ = _ := by ring

/-- The bounded bilinear family of `J_r` applied to a product with `p` parameter derivatives on the
first factor and the radial factor `d` on the second. -/
@[expose] def differentialData (I : Window) {ε : ℝ} (hε : 0 < ε)
    (r p : ℕ) (hr : 1 ≤ r) (d b : ℕ → ℝ) (C : ℝ)
    (hd : ∀ j, 0 ≤ d j) (hb : ∀ i, 0 ≤ b i) (hC : 0 ≤ C)
    (hshift : ∀ i k, weight ε i (p + k) ≤ C * b i * weight ε (i + 1) k)
    (hfactor : ∀ n i j, i + j = n → b i * d j ≤ radialDivisor r n) :
    BoundedBilinearJetFamily I ε where
  value := differentialFamily I ε r p d
  boundConstant := 64 * C
  bound_nonneg := mul_nonneg (by norm_num) hC
  cont A B n m := by
    cases n with
    | zero => exact continuousOn_const
    | succ n =>
        simp_rw [show differentialFamily I ε r p d A B (n + 1) m = _ from
          funext (differentialFamily_succ_eq I ε r p d A B n m)]
        apply continuousOn_finsetSum
        intro ij hij
        apply continuousOn_const.mul
        exact continuousOn_leibnizSum I _ _
          (fun k ↦ (continuous_jet I (weight ε) A.val ij.1 (p + k)).continuousOn)
          (fun l ↦ (continuous_jet I (weight ε) B.val ij.2 l).continuousOn) m
  deriv A B n m x hx := by
    cases n with
    | zero => exact hasDerivWithinAt_const x I.interval 0
    | succ n =>
        have h := HasDerivWithinAt.fun_sum (u := antidiagonal n) (fun ij _ ↦
          (hasDerivWithinAt_leibnizSum I _ _
            (fun k y hy ↦ by
              simpa only [Nat.add_assoc] using
                hasDerivWithinAt_jet I (weight ε) A ij.1 (p + k) hy)
            (fun l y hy ↦ hasDerivWithinAt_jet I (weight ε) B ij.2 l hy) m hx).const_mul
              (d ij.2 / radialDivisor r n))
        convert! h using 1
        · funext y
          exact differentialFamily_succ_eq I ε r p d A B n m y
        · exact differentialFamily_succ_eq I ε r p d A B n (m + 1) x
  add_left := by
    intro A B E n m x
    cases n <;> simp only [differentialFamily, inputJet, Submodule.coe_add, jet_add,
      add_mul, mul_add, Finset.sum_add_distrib, zero_add]
  smul_left := by
    intro c A B n m x
    cases n with
    | zero => simp [differentialFamily]
    | succ n =>
        simp only [differentialFamily, inputJet, Submodule.coe_smul, jet_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  add_right := by
    intro A B E n m x
    cases n <;> simp only [differentialFamily, inputJet, Submodule.coe_add, jet_add, mul_add,
      Finset.sum_add_distrib, zero_add]
  smul_right := by
    intro c A B n m x
    cases n with
    | zero => simp [differentialFamily]
    | succ n =>
        simp only [differentialFamily, inputJet, Submodule.coe_smul, jet_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  bound := fun A B n m x _ ↦
    differentialFamily_bound I hε r p hr d b C hd hb hC hshift hfactor A B n m x

/-- The degree `n + 1` is at most the radial divisor. -/
private theorem radial_index_le_divisor {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (n : ℝ) + 1 ≤ radialDivisor r n := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h : (1 : ℝ) ≤ n + r := by linarith
  simpa only [mul_one, radialDivisor] using
    mul_le_mul_of_nonneg_left h (show 0 ≤ (n : ℝ) + 1 by positivity)

/-- The bilinear jet family of `J_r ((∂η f) D_Y g)`. -/
def inverseMixedData (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r) :
    BoundedBilinearJetFamily I ε :=
  differentialData I hε r 1 hr (fun j ↦ (j : ℝ)) (fun i ↦ (i : ℝ) + 1) (80 / ε)
    (fun j ↦ Nat.cast_nonneg j) (fun i ↦ by positivity) (by positivity)
    (fun i k ↦ by simpa only [Nat.add_comm 1 k] using weight_parameter_radial_shift hε i k)
    (fun n i j hij ↦ mixed_factors_le_divisor hr hij)

/-- The bilinear jet family of `J_r ((∂η f) g)`. -/
@[expose] def inverseParamProductData (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r) :
    BoundedBilinearJetFamily I ε :=
  differentialData I hε r 1 hr (fun _ ↦ 1) (fun i ↦ (i : ℝ) + 1) (80 / ε)
    (fun _ ↦ by norm_num) (fun i ↦ by positivity) (by positivity)
    (fun i k ↦ by simpa only [Nat.add_comm 1 k] using weight_parameter_radial_shift hε i k)
    (by
      intro n i j hij
      have hi : (i : ℝ) + 1 ≤ (n : ℝ) + 1 := by cas
      simpa only [mul_one] using hi.trans (radial_index_le_divisor hr n))

/-- The bilinear jet family of `J_r (f D_Y g)`. -/
@[expose] def inverseDotProductData (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r) :
    BoundedBilinearJetFamily I ε :=
  differentialData I hε r 0 hr (fun j ↦ (j : ℝ)) (fun _ ↦ 1) 80
    (fun j ↦ Nat.cast_nonneg j) (fun _ ↦ by norm_num) (by norm_num)
    (fun i k ↦ by simpa only [Nat.zero_add, mul_one] using weight_radial_shift hε i k)
    (by
      intro n i j hij
      have hj : (j : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (show j ≤ n + 1 by omega)
      simpa only [one_mul] using hj.trans (radial_index_le_divisor hr n))

/-- `J_r ((∂η f) D_Y g)`, formed and estimated without either unbounded
derivative as a standalone operator on the coefficient space. -/
@[expose] def inverseMixed (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r) :
    AxisSpace I ε →L[ℝ] AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  bilinearLift I hε (inverseMixedData I hε r hr)

/-- `J_r ((∂η f) g)` with the parameter derivative on the first argument. -/
@[expose] def inverseParamProduct (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r) :
    AxisSpace I ε →L[ℝ] AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  bilinearLift I hε (inverseParamProductData I hε r hr)

/-- `J_r (f D_Y g)` with the radial dot on the second argument. -/
@[expose] def inverseDotProduct (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r) :
    AxisSpace I ε →L[ℝ] AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  bilinearLift I hε (inverseDotProductData I hε r hr)

/-- The jets of the mixed inverse product are its differential family. -/
theorem jet_inverseMixed (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r)
    (A B : AxisSpace I ε) (n m : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    inputJet I ε (inverseMixed I hε r hr A B) n m x =
      differentialFamily I ε r 1 (fun j ↦ (j : ℝ)) A B n m x :=
  jet_bilinearLift I hε (inverseMixedData I hε r hr) A B n m hx

/-- The jets of the parameter-derivative inverse product are its differential family. -/
theorem jet_inverseParamProduct (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r)
    (A B : AxisSpace I ε) (n m : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    inputJet I ε (inverseParamProduct I hε r hr A B) n m x =
      differentialFamily I ε r 1 (fun _ ↦ 1) A B n m x :=
  jet_bilinearLift I hε (inverseParamProductData I hε r hr) A B n m hx

/-- The jets of the dot inverse product are its differential family. -/
theorem jet_inverseDotProduct (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r)
    (A B : AxisSpace I ε) (n m : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    inputJet I ε (inverseDotProduct I hε r hr A B) n m x =
      differentialFamily I ε r 0 (fun j ↦ (j : ℝ)) A B n m x :=
  jet_bilinearLift I hε (inverseDotProductData I hε r hr) A B n m hx

end NavierStokes.AxisOperators

end
