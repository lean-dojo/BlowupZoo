/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Operator.FiniteRankDeterminantBounds
public import PDE.Fluid.NavierStokes.Selfsimilar.WeightedRepresenters
public import PDE.Numerics.Certificates.DeterminantSign
public import PDE.Analysis.Normed.YoungSplit

/-!
# The determinant route on a weighted energy space: reduction to Gram enclosures

On the weighted copy `E = T.weighted c` of the closed span of a dilation test space, with
the energy norm `‖h‖² = ‖∇h‖² + c ‖h‖²`, take finitely many fields `φ j ∈ E` and square-integrable
dual fields `g i`, and let `F i = T.weightedPairing hc (massField (g i))` be the `L²` pairings
`h ↦ ∫ g i · h`. Then `ℓ = coordinateMap F` and `Φ = reconstruction φ` are the coordinate map
and the reconstruction of the finite-rank determinant criterion
`PDE.Analysis.Operator.exists_kernel_of_det_neg`, and its three numerical hypotheses reduce to
enclosures of finitely many integrals and to finite matrix checks:

* `tG_le`: `‖h + Φ ℓ h‖ ≤ t_G ‖h‖` from entrywise enclosures of the energy Gram matrix
  `⟪φ a, φ b⟫` and of the dual Gram matrix `∫ g a · g b`, and a certificate
  `g B - B A B ⪰ 0` for the enclosure bounds `B` and `A`, with `1 + √(g / c) ≤ t_G`;
* the residual bound: `‖L Φ ℓ h - ℓ† ℓ h‖ ≤ δ ‖h‖` when the weak operator applied to each field is
  the `L²` pairing with a square-integrable strong residual `S j` (with any pressure gradient,
  which pairs to zero with solenoidal fields), from enclosures of `∫ S a · S b`, `∫ g a · S b` and
  `∫ g a · g b` and a certificate `g B - c⁻¹ B A B ⪰ 0` for the residual Gram bound `B`,
  with `√(g / c) ≤ δ` (`residual_le_of_bound`, through the representer `residualRepresenter`);
* `det_neg`: `det (1 + Λ) < 0` for `Λ i j = F i (φ j) = ∫ g i · φ j` from entrywise enclosures of
  `Λ` and a passing `detSignCheck`.

The enclosures of the dual quantities are the ball quadratures of the compensated approximate
eigenfunctions; the energy and residual Gram matrices of the finite-rank fields are exact
quadrature rules in the compactified variables.

`Computation/Determinant/determinant-certificates.py` writes the certificate data and the check
modules from enclosures of the Gram matrices; `energy-kernel-mirror.py` computes the energy node
sums in exact integers and `energy-kernel-modules.py` writes the energy modules.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open scoped ENNReal Sobolev SobolevSpace.WholeSpaceHilbert RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Determinant

open NavierStokes.Selfsimilar NavierStokes.Stationary

variable {n m : ℕ} (T : DilationTestSpace n) {c : ℝ} (hc : 0 < c)

local notation "Mass" => PiLp 2 (fun _ : Fin n ↦ DerivLp n 2 univ)

/-- The coordinate functionals: the `L²` pairings with the dual fields. -/
def coordinate (g : Fin m → ℝ^n → ℝ^n) (hg : ∀ i, MemLp (g i) 2 volume) (i : Fin m) :
    StrongDual ℝ (T.weighted c) :=
  T.weightedPairing hc (massField (g i) (hg i))

/-- The dual coordinate functional is the mass-space inner product with the weighted mass image,
identifying finite-rank coordinates with the represented L² pairing. -/
theorem coordinate_apply (g : Fin m → ℝ^n → ℝ^n) (hg : ∀ i, MemLp (g i) 2 volume) (i : Fin m)
    (h : T.weighted c) :
    coordinate T hc g hg i h = ⟪massField (g i) (hg i), T.weightedMass hc h⟫ :=
  rfl

/-- The matrix `Λ i j = F i (φ j)` of the coordinates of the fields. -/
def coordinateMatrix (g : Fin m → ℝ^n → ℝ^n) (hg : ∀ i, MemLp (g i) 2 volume)
    (φ : Fin m → T.weighted c) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ coordinate T hc g hg i (φ j)

/-- The coordinate matrix is the matrix `ℓ Φ` of the criterion. -/
theorem coordinateMatrix_eq (g : Fin m → ℝ^n → ℝ^n) (hg : ∀ i, MemLp (g i) 2 volume)
    (φ : Fin m → T.weighted c) (i j : Fin m) :
    coordinateMatrix T hc g hg φ i j =
      coordinateMap (coordinate T hc g hg) (reconstruction φ (EuclideanSpace.single j 1)) i := by
  rw [coordinateMap_reconstruction_single]
  rfl

/-- An entrywise enclosure of a Gram matrix within `ε` bounds the quadratic form of the
combinations by the shifted midpoint matrix `G + m ε 1`. -/
theorem norm_sum_smul_sq_le_of_inner {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (y : Fin m → X) {G : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hG : ∀ a b, |⟪y a, y b⟫ - G a b| ≤ ε) (v : Fin m → ℝ) :
    ‖∑ j, v j • y j‖ ^ 2 ≤ ∑ i, ∑ j, (G + ((m : ℝ) * ε) • 1) i j * v i * v j := by
  have h := norm_sum_smul_sq_le_of_inner_sub_le y hG v
  refine h.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]

/-- The dual Gram enclosure gives the hypothesis on the coordinates of the sandwich bound. -/
theorem sq_sum_mul_coordinate_le (g : Fin m → ℝ^n → ℝ^n) (hg : ∀ i, MemLp (g i) 2 volume)
    {Q₀ : Matrix (Fin m) (Fin m) ℝ} {εQ : ℝ}
    (hQ : ∀ a b, |(∫ x, ⟪g a x, g b x⟫) - Q₀ a b| ≤ εQ) (w : Fin m → ℝ) (h : T.weighted c) :
    (∑ i, w i * coordinate T hc g hg i h) ^ 2 ≤
      (∑ i, ∑ j, (Q₀ + ((m : ℝ) * εQ) • 1) i j * w i * w j) * (c⁻¹ * ‖h‖ ^ 2) := by
  refine sq_sum_mul_apply_le_of_represented (T.weightedMass hc) (T.norm_weightedMass_sq_le hc)
    (coordinate T hc g hg) (fun i ↦ massField (g i) (hg i)) (fun _ _ ↦ rfl) ?_ w h
  refine norm_sum_smul_sq_le_of_inner _ fun a b ↦ ?_
  rw [inner_massField_massField]
  exact hQ a b

/-- **Amplification bound.** Enclosures of the energy Gram matrix of the fields and of the dual
Gram matrix, and the sandwich certificate `g B - B A B ⪰ 0` for `B = E₀ + m εE 1` and
`A = Q₀ + m εQ 1`, give `‖h + Φ ℓ h‖ ≤ t_G ‖h‖` for `1 + √(g / c) ≤ t_G`. -/
theorem tG_le (g : Fin m → ℝ^n → ℝ^n) (hg : ∀ i, MemLp (g i) 2 volume)
    (φ : Fin m → T.weighted c) {E₀ Q₀ : Matrix (Fin m) (Fin m) ℝ} {εE εQ gE tG : ℝ}
    (hEsymm : E₀.IsSymm) (hE : ∀ a b, |⟪φ a, φ b⟫ - E₀ a b| ≤ εE)
    (hQ : ∀ a b, |(∫ x, ⟪g a x, g b x⟫) - Q₀ a b| ≤ εQ) (hgE : 0 ≤ gE)
    (hcert : ∀ v : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, (gE * (E₀ + ((m : ℝ) * εE) • 1) i j -
      ((E₀ + ((m : ℝ) * εE) • 1) * (Q₀ + ((m : ℝ) * εQ) • 1) * (E₀ + ((m : ℝ) * εE) • 1)) i j) *
        v i * v j)
    (htG : 1 + √(gE * c⁻¹) ≤ tG) (h : T.weighted c) :
    ‖h + reconstruction φ (coordinateMap (coordinate T hc g hg) h)‖ ≤ tG * ‖h‖ := by
  have hBsymm : (E₀ + ((m : ℝ) * εE) • 1).IsSymm :=
    hEsymm.add ((Matrix.isSymm_one).smul _)
  exact norm_add_reconstruction_le_of_sandwich (coordinate T hc g hg) φ hgE
    (inv_nonneg.mpr hc.le) hBsymm (norm_sum_smul_sq_le_of_inner φ hE)
    (fun w h ↦ sq_sum_mul_coordinate_le T hc g hg hQ w h) hcert htG h

/-- The representers of the residual functionals `L φ j - F j`. -/
def residualRepresenter (g S : Fin m → ℝ^n → ℝ^n) (hg : ∀ i, MemLp (g i) 2 volume)
    (hS : ∀ i, MemLp (S i) 2 volume) (j : Fin m) : Mass :=
  massField (S j) (hS j) - massField (g j) (hg j)

/-- The coordinate hypothesis of the sandwich bound from any quadratic upper bound `A` of the
Gram matrix of the dual fields. -/
theorem sq_sum_mul_coordinate_le_of_bound (g : Fin m → ℝ^n → ℝ^n)
    (hg : ∀ i, MemLp (g i) 2 volume) {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ w : Fin m → ℝ, ‖∑ i, w i • massField (g i) (hg i)‖ ^ 2 ≤
      ∑ i, ∑ j, A i j * w i * w j) (w : Fin m → ℝ) (h : T.weighted c) :
    (∑ i, w i * coordinate T hc g hg i h) ^ 2 ≤
      (∑ i, ∑ j, A i j * w i * w j) * (c⁻¹ * ‖h‖ ^ 2) :=
  sq_sum_mul_apply_le_of_represented (T.weightedMass hc) (T.norm_weightedMass_sq_le hc)
    (coordinate T hc g hg) (fun i ↦ massField (g i) (hg i)) (fun _ _ ↦ rfl) hA w h

/-- The residual bound from quadratic upper bounds: `A` for the dual fields, `B` for the
residual representers, and the certificate `g B - c⁻¹ B A B ⪰ 0`. -/
theorem residual_le_of_bound (D : Submodule ℝ (T.weighted c))
    (L : D →ₗ[ℝ] StrongDual ℝ (T.weighted c)) (g S : Fin m → ℝ^n → ℝ^n)
    (hg : ∀ i, MemLp (g i) 2 volume) (hS : ∀ i, MemLp (S i) 2 volume)
    (φ : Fin m → T.weighted c) (hφ : ∀ j, φ j ∈ D)
    (hstrong : ∀ j x, L ⟨φ j, hφ j⟩ x = ⟪massField (S j) (hS j), T.weightedMass hc x⟫)
    {A B : Matrix (Fin m) (Fin m) ℝ} {gR δ : ℝ}
    (hA : ∀ w : Fin m → ℝ, ‖∑ i, w i • massField (g i) (hg i)‖ ^ 2 ≤
      ∑ i, ∑ j, A i j * w i * w j)
    (hBsymm : B.IsSymm)
    (hB : ∀ v : Fin m → ℝ, ‖∑ j, v j • residualRepresenter g S hg hS j‖ ^ 2 ≤
      ∑ i, ∑ j, B i j * v i * v j) (hgR : 0 ≤ gR)
    (hcert : ∀ v : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, (gR * B i j - c⁻¹ * (B * A * B) i j) * v i * v j)
    (hδ : √(gR * c⁻¹) ≤ δ) (h : T.weighted c) :
    ‖L ⟨reconstruction φ (coordinateMap (coordinate T hc g hg) h), reconstruction_mem hφ _⟩ -
        coordTranspose (coordinateMap (coordinate T hc g hg))
          (coordinateMap (coordinate T hc g hg) h)‖ ≤ δ * ‖h‖ := by
  have hc0 : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hr : ∀ j x, (L ⟨φ j, hφ j⟩ - coordinate T hc g hg j) x =
      ⟪residualRepresenter g S hg hS j, T.weightedMass hc x⟫ := by
    intro j x
    rw [sub_apply, hstrong, coordinate_apply, residualRepresenter, inner_sub_left]
  have hrB : ∀ v : Fin m → ℝ, ‖∑ j, v j • (L ⟨φ j, hφ j⟩ - coordinate T hc g hg j)‖ ^ 2 ≤
      ∑ i, ∑ j, (c⁻¹ • B) i j * v i * v j := by
    intro v
    have h1 := norm_sum_smul_sq_le_of_represented (T.weightedMass hc) hc0
      (T.norm_weightedMass_sq_le hc) _ (residualRepresenter g S hg hS) hr v
    refine h1.trans ((mul_le_mul_of_nonneg_left (hB v) hc0).trans (le_of_eq ?_))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    ring
  have hcert' : ∀ v : Fin m → ℝ, 0 ≤ ∑ i, ∑ j,
      (gR * (c⁻¹ • B) i j - ((c⁻¹ • B) * A * (c⁻¹ • B)) i j) * v i * v j := by
    intro v
    have heq : ∑ i, ∑ j, (gR * (c⁻¹ • B) i j - ((c⁻¹ • B) * A * (c⁻¹ • B)) i j) *
        v i * v j = c⁻¹ * ∑ i, ∑ j, (gR * B i j - c⁻¹ * (B * A * B) i j) * v i * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact mul_nonneg hc0 (hcert v)
  exact norm_reconstruction_sub_coordTranspose_le_of_sandwich D L (coordinate T hc g hg) φ hφ
    (fun j ↦ L ⟨φ j, hφ j⟩ - coordinate T hc g hg j) (fun j ↦ rfl)
    hgR hc0 (hBsymm.smul _) hrB
    (fun w h ↦ sq_sum_mul_coordinate_le_of_bound T hc g hg hA w h) hcert' hδ h

/-- The mass coordinates of a difference of square-integrable fields. -/
theorem massField_sub {f h : ℝ^n → ℝ^n} (hf : MemLp f 2 volume) (hh : MemLp h 2 volume) :
    massField (f - h) (hf.sub hh) = massField f hf - massField h hh := by
  unfold massField
  rw [← WithLp.toLp_sub]
  congr 1

/-- **Determinant sign.** Entrywise enclosures `|F i (φ j) - Λ⁰ i j| ≤ ε` and a passing
`detSignCheck` for the numerators of `1 + Λ⁰` give `det (1 + Λ) < 0`. -/
theorem det_neg (g : Fin m → ℝ^n → ℝ^n) (hg : ∀ i, MemLp (g i) 2 volume)
    (φ : Fin m → T.weighted c) {X₀ L U P : Fin m → Fin m → ℤ} {a b c' : ℕ} {f p ε : ℚ}
    (hcheck : CAS.Numerics.detSignCheck X₀ L U P a b c' f p ε = true)
    (hΛ : ∀ i j, |coordinate T hc g hg i (φ j) + (if i = j then 1 else 0) -
      (X₀ i j : ℝ) / 2 ^ a| ≤ ε) :
    (1 + coordinateMatrix T hc g hg φ).det < 0 := by
  refine CAS.Numerics.det_neg_of_detSignCheck hcheck _ fun i j ↦ ?_
  have h := hΛ i j
  simp only [Matrix.add_apply, Matrix.one_apply, coordinateMatrix, Matrix.of_apply]
  rwa [add_comm]

end NavierStokes.Nonuniqueness.Determinant
