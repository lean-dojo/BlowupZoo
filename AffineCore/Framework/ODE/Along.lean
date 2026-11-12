/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.StageField
public import AffineCore.Framework.ODE.Linear
import AffineCore.Framework.ODE.Propagator
import AffineCore.Framework.ODE.Stage1Basics
public import AffineCore.Statement.Protocol.ODEDefs
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Derivatives of the readings along a stage solution

Along any solution of the stage field `StageField.fieldWith`, the readings of each layer obey the
plane wave laws of book chapter 17 (17.2). The angle has rate `u`, the flow map `M_i' = D M_i` with
`D` the strain below, `Θ_i' = a_i Ω_i`, `Ω_i' = b_i Θ_i`, and the covector `ζ_i = M_i⁻ᵀ p_i` obeys
`ζ_i' = -Dᵀ ζ_i` (`Along.hasDerivAt_zeta`, quoted in the book). From these follow the rates of the
derived readings: the log amplitude, the slope `Ω / Θ` (a Riccati equation), the log length `rho` of
the covector and the tilt `arcsin (ê_i 0)` (`Along.hasDerivAt_tilt`).

The rates rest on 2×2 matrix identities (entries, traces, transposes, the inverse transpose
`cotrans` and its derivative) and on the structure of the strain below, `Dbelow`: it is trace free,
the newest layer's shear does not move its own covector, and its quadratic forms are sums over the
older layers. Each rate is stated twice, pointwise in namespace `Along.Pointwise` from a derivative
of the state, and in `Along` for a solution on an open interval. Along a solution the readings are
continuous as long as the flow maps stay invertible and the covectors nonzero, the determinant of
every flow map is constant (`Along.det_M_const`), and so is the wedge of consecutive covectors
(`Along.wedge_consecutive_const`). Under the growth control the horizontal component of the
covector just below the newest one is constant (`Along.growth_zeta1_below_top_const`).
-/

public section

noncomputable section

open Set Filter Topology
open BoussinesqBlowup BoussinesqBlowup.Tower

namespace AffineCore

namespace Mat2

/-- Entries of a product of 2×2 matrices. -/
theorem entry_comp (D M : Mat2) (i k : Fin 2) :
    entry (D.comp M) i k = entry D i 0 * entry M 0 k + entry D i 1 * entry M 1 k := by
  change D (M (e k)) i = _
  rw [apply_coord D (M (e k)) i]; rfl

/-- Entries of a scalar multiple. -/
theorem entry_smul (c : ℝ) (A : Mat2) (i k : Fin 2) : entry (c • A) i k = c * entry A i k := by rfl

/-- Entries of a finite sum of matrices. -/
theorem entry_sum {ι : Type*} (s : Finset ι) (A : ι → Mat2) (i k : Fin 2) :
    entry (∑ j ∈ s, A j) i k = ∑ j ∈ s, entry (A j) i k := by
  simp [entry]

/-- The `(i, k)` entry of the outer product `u ⊗ v` is `u i * v k`. -/
theorem entry_outer (u v : R2) (i k : Fin 2) : entry (outer u v) i k = u i * v k := by
  change (outer u v (e k)) i = u i * v k
  rw [outer_apply, PiLp.smul_apply, smul_eq_mul, inner_coord]
  fin_cases k <;> simp [e_apply, mul_comm]

/-- The entries of the rotation generator `rotGen`, the matrix `[[0, -1], [1, 0]]`. -/
theorem entry_rotGen :
    entry rotGen 0 0 = 0 ∧ entry rotGen 0 1 = -1 ∧ entry rotGen 1 0 = 1 ∧ entry rotGen 1 1 = 0 :=
  entry_ofEntries 0 (-1) 1 0

/-- Entries of a matrix chosen by a condition, as used in the sums over earlier layers. -/
private theorem entry_ite (c : Prop) [Decidable c] (A : Mat2) (i k : Fin 2) :
    entry (if c then A else 0) i k = if c then entry A i k else 0 := by
  split_ifs
  · rfl
  · exact Skeleton.StageAux.Stage1Basics.entry_zero i k

/-- The quarter-turn rotation `perp` is linear: `perp (c • v) = c • perp v`. -/
theorem perp_smul (c : ℝ) (v : R2) : perp (c • v) = c • perp v := by
  apply ext_coord
  · rw [(perp_coord _).1, PiLp.smul_apply, PiLp.smul_apply, (perp_coord _).1, smul_eq_mul,
    smul_eq_mul]
    ring
  · rw [(perp_coord _).2, PiLp.smul_apply, PiLp.smul_apply, (perp_coord _).2, smul_eq_mul]

/-- The trace is additive. -/
theorem tr_add (A B : Mat2) : tr (A + B) = tr A + tr B := by
  simp only [tr, add_entry]; ring

/-- The trace commutes with scalars. -/
theorem tr_smul (c : ℝ) (A : Mat2) : tr (c • A) = c * tr A := by
  simp only [tr, entry_smul]; ring

/-- The zero matrix has trace zero. -/
private theorem tr_zero :
    tr (0 : Mat2) = 0 := by simp [tr, Skeleton.StageAux.Stage1Basics.entry_zero]

/-- The trace of a finite sum is the sum of the traces. -/
theorem tr_sum {ι : Type*} (s : Finset ι) (A : ι → Mat2) :
    tr (∑ j ∈ s, A j) = ∑ j ∈ s, tr (A j) := by
  simp only [tr, entry_sum, Finset.sum_add_distrib]

/-- The trace of `u ⊗ v` is `⟨u, v⟩`. -/
private theorem tr_outer (u v : R2) : tr (outer u v) = inner ℝ u v := by
  simp only [tr, entry_outer, inner_coord]

/-- The shear `perp u ⊗ u` is trace free, so each landed layer's strain is incompressible. -/
theorem tr_outer_perp (u : R2) : tr (outer (perp u) u) = 0 := by
  rw [tr_outer, inner_coord, (perp_coord u).1, (perp_coord u).2]; ring

/-- Coordinates of `Dᵀ v` in terms of the entries of `D`. -/
private theorem transpose_apply_coord (D : Mat2) (v : R2) (i : Fin 2) :
    transpose D v i = entry D 0 i * v 0 + entry D 1 i * v 1 := by
  rw [apply_coord, entry_transpose, entry_transpose]

/-- Adjointness of the transpose: `⟨v, Dᵀ w⟩ = ⟨D v, w⟩`. -/
theorem inner_transpose (D : Mat2) (v w : R2) : inner ℝ v (transpose D w) = inner ℝ (D v) w := by
  simp only [transpose, ContinuousLinearMap.adjoint_inner_right]

/-- Coordinates of `cotrans M p`, the inverse transpose of `M` applied to `p`, in terms of the
entries of `M` and its determinant. -/
theorem cotrans_apply_coord (M : Mat2) (p : R2) :
    cotrans M p 0 = (det M)⁻¹ * (entry M 1 1 * p 0 - entry M 1 0 * p 1) ∧
      cotrans M p 1 = (det M)⁻¹ * (-(entry M 0 1) * p 0 + entry M 0 0 * p 1) := by
  obtain ⟨h0, h1⟩ := ofEntries_apply (entry M 1 1) (-(entry M 1 0)) (-(entry M 0 1)) (entry M 0 0) p
  have hc : cotrans M p =
      (det M)⁻¹ • (ofEntries (entry M 1 1) (-(entry M 1 0)) (-(entry M 0 1)) (entry M 0 0) p) :=
    rfl
  rw [hc, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, h0, h1]
  constructor <;> ring

/-- `cotrans M p` written in the basis `e 0`, `e 1`. -/
private theorem cotrans_apply_eq (M : Mat2) (p : R2) :
    cotrans M p = ((det M)⁻¹ * (entry M 1 1 * p 0 - entry M 1 0 * p 1)) • e 0 +
      ((det M)⁻¹ * (-(entry M 0 1) * p 0 + entry M 0 0 * p 1)) • e 1 := by
  obtain ⟨h0, h1⟩ := cotrans_apply_coord M p
  apply ext_coord
  · rw [h0]; simp [e_apply]
  · rw [h1]; simp [e_apply]

/-- Entries of a matrix curve differentiate entrywise. -/
private theorem hasDerivWithinAt_entry {M : ℝ → Mat2} {M' : Mat2} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt M M' s t) (i k : Fin 2) :
    HasDerivWithinAt (fun τ ↦ entry (M τ) i k) (entry M' i k) s t := by
  have hc : HasDerivWithinAt (fun τ ↦ M τ (e k)) (M' (e k)) s t := by
    simpa using h.clm_apply (hasDerivWithinAt_const t s (e k : R2))
  exact ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivWithinAt t hc

/-- Jacobi's formula within a set: if `M' = D M` at `t` then `det M` has derivative
`tr D · det M`. -/
private theorem hasDerivWithinAt_det {M : ℝ → Mat2} {D : Mat2} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt M (D.comp (M t)) s t) :
    HasDerivWithinAt (fun τ ↦ det (M τ)) (tr D * det (M t)) s t := by
  have h00 := hasDerivWithinAt_entry h 0 0
  have h01 := hasDerivWithinAt_entry h 0 1
  have h10 := hasDerivWithinAt_entry h 1 0
  have h11 := hasDerivWithinAt_entry h 1 1
  simp only [entry_comp] at h00 h01 h10 h11
  have hd := (h00.mul h11).sub (h01.mul h10)
  have heq : (fun τ ↦ det (M τ)) =
      fun τ ↦ entry (M τ) 0 0 * entry (M τ) 1 1 - entry (M τ) 0 1 * entry (M τ) 1 0 := rfl
  rw [heq]
  refine hd.congr_deriv ?_
  simp only [det, tr]
  ring

/-- The inverse transpose is transported by the dual flow: if `M' = D M` within `s` and
`det M t ≠ 0`, then `cotrans M p` has derivative `-Dᵀ (cotrans M p)` within `s`. -/
theorem hasDerivWithinAt_cotrans_apply {M : ℝ → Mat2} {D : Mat2} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt M (D.comp (M t)) s t) (hdet : det (M t) ≠ 0) (p : R2) :
    HasDerivWithinAt (fun τ ↦ cotrans (M τ) p) (-(transpose D (cotrans (M t) p))) s t := by
  have h00 := hasDerivWithinAt_entry h 0 0
  have h01 := hasDerivWithinAt_entry h 0 1
  have h10 := hasDerivWithinAt_entry h 1 0
  have h11 := hasDerivWithinAt_entry h 1 1
  simp only [entry_comp] at h00 h01 h10 h11
  have hd := hasDerivWithinAt_det h
  have hdi : HasDerivWithinAt (fun τ ↦ (det (M τ))⁻¹) (-(tr D * det (M t)) / det (M t) ^ 2) s t :=
    hd.inv hdet
  have hc0 : HasDerivWithinAt
      (fun τ ↦ (det (M τ))⁻¹ * (entry (M τ) 1 1 * p 0 - entry (M τ) 1 0 * p 1))
      (-(tr D * det (M t)) / det (M t) ^ 2 * (entry (M t) 1 1 * p 0 - entry (M t) 1 0 * p 1) +
        (det (M t))⁻¹ * ((entry D 1 0 * entry (M t) 0 1 + entry D 1 1 * entry (M t) 1 1) * p 0 -
          (entry D 1 0 * entry (M t) 0 0 + entry D 1 1 * entry (M t) 1 0) * p 1)) s t :=
    hdi.mul ((h11.mul_const (p 0)).sub (h10.mul_const (p 1)))
  have hc1 : HasDerivWithinAt
      (fun τ ↦ (det (M τ))⁻¹ * (-(entry (M τ) 0 1) * p 0 + entry (M τ) 0 0 * p 1))
      (-(tr D * det (M t)) / det (M t) ^ 2 * (-(entry (M t) 0 1) * p 0 + entry (M t) 0 0 * p 1) +
        (det (M t))⁻¹ * (-(entry D 0 0 * entry (M t) 0 1 + entry D 0 1 * entry (M t) 1 1) * p 0 +
          (entry D 0 0 * entry (M t) 0 0 + entry D 0 1 * entry (M t) 1 0) * p 1)) s t :=
    hdi.mul (((h01.neg).mul_const (p 0)).add (h00.mul_const (p 1)))
  have hsum := (hc0.smul_const (e 0 : R2)).add (hc1.smul_const (e 1 : R2))
  have heq : (fun τ ↦ cotrans (M τ) p) = fun τ ↦
      ((det (M τ))⁻¹ * (entry (M τ) 1 1 * p 0 - entry (M τ) 1 0 * p 1)) • (e 0 : R2) +
        ((det (M τ))⁻¹ * (-(entry (M τ) 0 1) * p 0 + entry (M τ) 0 0 * p 1)) • (e 1 : R2) := by
    funext τ; exact cotrans_apply_eq (M τ) p
  rw [heq]
  refine hsum.congr_deriv ?_
  obtain ⟨c0, c1⟩ := cotrans_apply_coord (M t) p
  apply ext_coord
  · rw [PiLp.neg_apply, transpose_apply_coord, c0, c1, PiLp.add_apply, PiLp.smul_apply,
      PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [e_apply, tr]
    simp
    field_simp
    ring
  · rw [PiLp.neg_apply, transpose_apply_coord, c0, c1, PiLp.add_apply, PiLp.smul_apply,
      PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [e_apply, tr]
    simp
    field_simp
    ring

/-- The open-interval form of `hasDerivWithinAt_cotrans_apply`: if `M' = D M` at `t` and
`det M t ≠ 0`, then `(cotrans M p)' = -Dᵀ (cotrans M p)`. -/
theorem hasDerivAt_cotrans_apply {M : ℝ → Mat2} {D : Mat2} {t : ℝ}
    (h : HasDerivAt M (D.comp (M t)) t) (hdet : det (M t) ≠ 0) (p : R2) :
    HasDerivAt (fun s ↦ cotrans (M s) p) (-(transpose D (cotrans (M t) p))) t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_cotrans_apply (s := univ) h.hasDerivWithinAt hdet p)

/-- Transposition is additive. -/
theorem transpose_add (A B : Mat2) : transpose (A + B) = transpose A + transpose B := by
  apply ext_entry; intro i k
  rw [entry_transpose, add_entry, add_entry, entry_transpose, entry_transpose]

/-- Transposition commutes with scalars. -/
theorem transpose_smul (c : ℝ) (A : Mat2) : transpose (c • A) = c • transpose A := by
  apply ext_entry; intro i k
  rw [entry_transpose, entry_smul, entry_smul, entry_transpose]

/-- The transpose of zero is zero. -/
private theorem transpose_zero : transpose (0 : Mat2) = 0 := by
  apply ext_entry; intro i k
  rw [entry_transpose, Skeleton.StageAux.Stage1Basics.entry_zero,
      Skeleton.StageAux.Stage1Basics.entry_zero]

/-- Transposition commutes with finite sums. -/
theorem transpose_sum {ι : Type*} (s : Finset ι) (A : ι → Mat2) :
    transpose (∑ j ∈ s, A j) = ∑ j ∈ s, transpose (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [transpose_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, transpose_add, ih]

/-- `rotGenᵀ v = -perp v`, since the rotation generator is antisymmetric. -/
theorem transpose_rotGen_apply (v : R2) : transpose rotGen v = -perp v := by
  obtain ⟨r00, r01, r10, r11⟩ := entry_rotGen
  obtain ⟨p0, p1⟩ := perp_coord v
  apply ext_coord
  · rw [transpose_apply_coord, r00, r10, PiLp.neg_apply, p0]; ring
  · rw [transpose_apply_coord, r01, r11, PiLp.neg_apply, p1]; ring

/-- `perp v` is orthogonal to `v`. -/
theorem inner_perp_self (v : R2) : inner ℝ (perp v) v = 0 := by
  rw [inner_coord, (perp_coord v).1, (perp_coord v).2]; ring

/-- `v` is orthogonal to `perp v`. -/
theorem inner_self_perp (v : R2) : inner ℝ v (perp v) = 0 := by
  rw [inner_coord, (perp_coord v).1, (perp_coord v).2]; ring

/-- `M ↦ cotrans M p` is continuous on the invertible matrices. -/
theorem continuousOn_cotrans_apply (p : R2) : ContinuousOn (fun M : Mat2 ↦ cotrans M p)
    {M | det M ≠ 0} := by
  have h : (fun M : Mat2 ↦ cotrans M p) = fun M ↦
      ((det M)⁻¹ * (entry M 1 1 * p 0 - entry M 1 0 * p 1)) • (e 0 : R2) +
        ((det M)⁻¹ * (-(entry M 0 1) * p 0 + entry M 0 0 * p 1)) • (e 1 : R2) := by
    funext M; exact cotrans_apply_eq M p
  rw [h]
  have hdet : Continuous (fun M : Mat2 ↦ det M) := by unfold det entry; fun_prop
  have hinv : ContinuousOn (fun M : Mat2 ↦ (det M)⁻¹) {M | det M ≠ 0} :=
    hdet.continuousOn.inv₀ (fun M hM ↦ hM)
  have c00 := (Skeleton.StageAux.Stage1Basics.continuous_entry 0 0).continuousOn
      (s := {M : Mat2 | det M ≠ 0})
  have c01 := (Skeleton.StageAux.Stage1Basics.continuous_entry 0 1).continuousOn
      (s := {M : Mat2 | det M ≠ 0})
  have c10 := (Skeleton.StageAux.Stage1Basics.continuous_entry 1 0).continuousOn
      (s := {M : Mat2 | det M ≠ 0})
  have c11 := (Skeleton.StageAux.Stage1Basics.continuous_entry 1 1).continuousOn
      (s := {M : Mat2 | det M ≠ 0})
  exact ((hinv.mul ((c11.mul continuousOn_const).sub (c10.mul continuousOn_const))).smul
    continuousOn_const).add
    ((hinv.mul ((c01.neg.mul continuousOn_const).add (c00.mul continuousOn_const))).smul
      continuousOn_const)

/-- `perp` is antisymmetric for the inner product: `⟨perp u, v⟩ = -⟨u, perp v⟩`. -/
theorem inner_perp_left (u v : R2) : inner ℝ (perp u) v = -(inner ℝ u (perp v)) := by
  rw [inner_coord, inner_coord, (perp_coord u).1, (perp_coord u).2, (perp_coord v).1,
    (perp_coord v).2]
  ring

/-- `perp` is antisymmetric, written from the other side: `⟨u, perp v⟩ = -⟨perp u, v⟩`. -/
private theorem inner_perp_right (u v : R2) : inner ℝ u (perp v) = -(inner ℝ (perp u) v) := by
  rw [inner_perp_left, neg_neg]

/-- Derivative of the length of a nonvanishing curve in the plane: `‖ξ‖' = ⟨ξ, ξ'⟩ / ‖ξ‖`. -/
theorem hasDerivAt_norm_plane {ξ : ℝ → R2} {ξ' : R2} {t : ℝ} (h : HasDerivAt ξ ξ' t)
    (h0 : ξ t ≠ 0) :
    HasDerivAt (fun s ↦ ‖ξ s‖) (inner ℝ (ξ t) ξ' / ‖ξ t‖) t := by
  have hn : ‖ξ t‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hsq : HasDerivAt (fun s ↦ ‖ξ s‖ ^ 2) _ t := h.norm_sq
  have := hsq.sqrt (pow_ne_zero 2 hn)
  have hfun : (fun s ↦ Real.sqrt (‖ξ s‖ ^ 2)) = fun s ↦ ‖ξ s‖ :=
    funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
  rw [hfun, Real.sqrt_sq (norm_nonneg _)] at this
  refine this.congr_deriv ?_
  field_simp

/-- Derivative of the angle `arcsin (ξ 0 / ‖ξ‖)` of a curve in the upper half plane: it is
`-⟨perp ξ, ξ'⟩ / ‖ξ‖²`. -/
private theorem hasDerivAt_arcsin_unitVec {ξ : ℝ → R2} {ξ' : R2} {t : ℝ} (h : HasDerivAt ξ ξ' t)
    (h1 : 0 < (ξ t) 1) :
    HasDerivAt (fun s ↦ Real.arcsin ((unitVec (ξ s)) 0))
      (-(inner ℝ (perp (ξ t)) ξ') / ‖ξ t‖ ^ 2) t := by
  have hsq := normSq_coord (ξ t)
  have hlt : (ξ t 0) ^ 2 < ‖ξ t‖ ^ 2 := by rw [hsq]; nlinarith [h1]
  have hpos : 0 < ‖ξ t‖ := by
    have : 0 < ‖ξ t‖ ^ 2 := lt_of_le_of_lt (sq_nonneg _) hlt
    nlinarith [norm_nonneg (ξ t), this]
  have hn : ‖ξ t‖ ≠ 0 := hpos.ne'
  have h0 : ξ t ≠ 0 := norm_pos_iff.mp hpos
  have hN := hasDerivAt_norm_plane h h0
  have hu := ((hasDerivAt_const t (1 : ℝ)).div hN hn).mul
      (Skeleton.StageAux.Stage1Basics.hasDerivAt_coord h 0)
  have hu_t : (1 / ‖ξ t‖) * ξ t 0 = ξ t 0 / ‖ξ t‖ := one_div_mul_eq_div _ _
  have hne1 : (1 / ‖ξ t‖) * ξ t 0 ≠ 1 := by
    rw [hu_t]
    intro heq
    rw [div_eq_iff hn, one_mul] at heq
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hne2 : (1 / ‖ξ t‖) * ξ t 0 ≠ -1 := by
    rw [hu_t]
    intro heq
    rw [div_eq_iff hn] at heq
    rw [heq] at hlt
    nlinarith [hlt]
  have hcomp := (Real.hasDerivAt_arcsin hne2 hne1).comp t hu
  have hfun : (fun s ↦ Real.arcsin (unitVec (ξ s) 0)) =
      Real.arcsin ∘ fun s ↦ (1 / ‖ξ s‖) * ξ s 0 := by rfl
  rw [hfun]
  refine hcomp.congr_deriv ?_
  have hroot : Real.sqrt (1 - ((1 / ‖ξ t‖) * ξ t 0) ^ 2) = ξ t 1 / ‖ξ t‖ := by
    have key : 1 - ((1 / ‖ξ t‖) * ξ t 0) ^ 2 = (ξ t 1 / ‖ξ t‖) ^ 2 := by
      field_simp
      linarith [hsq]
    rw [key, Real.sqrt_sq (le_of_lt (div_pos h1 hpos))]
  rw [hroot, inner_coord, inner_coord, (perp_coord (ξ t)).1, (perp_coord (ξ t)).2]
  have h1ne : ξ t 1 ≠ 0 := h1.ne'
  simp only [Pi.div_apply]
  field_simp
  linear_combination (ξ' 0) * hsq

end Mat2

namespace Readings

open Mat2

/-- The strain below layer `j` is trace free: the rigid rotation and every landed shear are. -/
theorem tr_Dbelow {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (psidot : ℝ)
    (j : ℕ) : Mat2.tr (Dbelow eta P t x psidot j) = 0 := by
  unfold Dbelow
  rw [tr_add, tr_smul, tr_rotGen, mul_zero, zero_add, tr_sum]
  refine Finset.sum_eq_zero (fun i _ ↦ ?_)
  split_ifs
  · rw [tr_smul, tr_outer_perp, mul_zero]
  · exact tr_zero

/-- The quadratic form of the strain below: `⟨Dbelow v, v⟩` is the sum over the layers below `j` of
`ramp · Ω_k · ⟨ê_k, v⟩ ⟨perp ê_k, v⟩`. The rotation drops out. -/
theorem inner_Dbelow_self {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m)
    (psidot : ℝ) (j : ℕ) (v : R2) :
    inner ℝ (Dbelow eta P t x psidot j v) v =
      ∑ k : Fin m, if k.val + 1 < j then
        ramp eta P t k * x.Omega k * (inner ℝ (ehat P x k) v * inner ℝ (Mat2.perp
          (ehat P x k)) v) else 0 := by
  unfold Dbelow
  rw [add_apply, inner_add_left, smul_apply, inner_smul_left,
    rotGen_apply, inner_perp_self, mul_zero, zero_add, sum_apply, sum_inner]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  split_ifs
  · rw [smul_apply, inner_smul_left, outer_apply, inner_smul_left]
    simp only [RCLike.conj_to_real]
  · simp

/-- Going one layer up adds that layer's shear: `Dbelow (i + 2)` is `Dbelow (i + 1)` plus
`ramp_i Ω_i (perp ê_i ⊗ ê_i)`. -/
theorem Dbelow_succ {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (psidot : ℝ)
    (i : Fin m) :
    Dbelow eta P t x psidot (i.val + 2) = Dbelow eta P t x psidot (i.val + 1) +
      (ramp eta P t i * x.Omega i) • Mat2.outer (Mat2.perp (ehat P x i)) (ehat P x i) := by
  unfold Dbelow
  rw [add_assoc]
  congr 1
  have hsplit : ∀ k : Fin m,
      (if k.val + 1 < i.val + 2 then (ramp eta P t k * x.Omega k) • Mat2.outer (Mat2.perp
        (ehat P x k)) (ehat P x k)
        else 0) =
      (if k.val + 1 < i.val + 1 then (ramp eta P t k * x.Omega k) • Mat2.outer (Mat2.perp
        (ehat P x k)) (ehat P x k)
        else 0) +
      (if k = i then (ramp eta P t k * x.Omega k) • Mat2.outer (Mat2.perp (ehat P x k))
        (ehat P x k) else 0) := by
    intro k
    by_cases hki : k = i
    · subst hki; simp
    · have hne : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
      by_cases hlt : k.val + 1 < i.val + 1
      · have : k.val + 1 < i.val + 2 := by omega
        simp [hlt, this, hki]
      · have : ¬ (k.val + 1 < i.val + 2) := by omega
        simp [hlt, this, hki]
  rw [Finset.sum_congr rfl (fun k _ ↦ hsplit k), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- The covector `ζ_i` is orthogonal to `perp ê_i`, its own quarter turn. -/
private theorem inner_perp_ehat_zeta {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m) :
    inner ℝ (Mat2.perp (ehat P x i)) (zeta P x i) = 0 := by
  change inner ℝ (Mat2.perp ((1 / ‖zeta P x i‖) • zeta P x i)) (zeta P x i) = 0
  rw [Mat2.perp_smul, inner_smul_left, Mat2.inner_perp_self, mul_zero]

/-- A layer's own shear does not act on its covector:
`Dbelow (i + 2)ᵀ ζ_i = Dbelow (i + 1)ᵀ ζ_i`. -/
private theorem transpose_Dbelow_succ_apply_zeta {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (x : StageState m) (psidot : ℝ) (i : Fin m) :
    Mat2.transpose (Dbelow eta P t x psidot (i.val + 2)) (zeta P x i) =
      Mat2.transpose (Dbelow eta P t x psidot (i.val + 1)) (zeta P x i) := by
  rw [Dbelow_succ, Mat2.transpose_add, Mat2.transpose_smul, transpose_outer_swap,
    add_apply, smul_apply, Mat2.outer_apply,
    inner_perp_ehat_zeta, zero_smul, smul_zero, add_zero]

/-- Horizontal component of `Dbelowᵀ ζ`: the rotation rate times `ζ 1` plus the sum over the layers
below `j` of `ramp · Ω_k · ê_k 0 · ⟨perp ê_k, ζ⟩`. -/
private theorem transpose_Dbelow_apply_zero {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (x : StageState m) (psidot : ℝ) (j : ℕ) (ζ : R2) :
    Mat2.transpose (Dbelow eta P t x psidot j) ζ 0 =
      psidot * ζ 1 + ∑ k : Fin m, if k.val + 1 < j then
        ramp eta P t k * x.Omega k * (ehat P x k 0) *
          inner ℝ (Mat2.perp (ehat P x k)) ζ else 0 := by
  rw [Mat2.transpose_apply_coord]
  simp only [Dbelow, add_entry, Mat2.entry_smul, Mat2.entry_sum, Mat2.entry_ite,
    Mat2.entry_outer, Mat2.entry_rotGen.1, Mat2.entry_rotGen.2.2.1]
  rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
  have key : (∑ k : Fin m, (if k.val + 1 < j then
        ramp eta P t k * x.Omega k * (Mat2.perp (ehat P x k) 0 * ehat P x k 0) else 0) * ζ 0) +
      (∑ k : Fin m, (if k.val + 1 < j then
        ramp eta P t k * x.Omega k * (Mat2.perp (ehat P x k) 1 * ehat P x k 0) else 0) * ζ 1) =
      ∑ k : Fin m, if k.val + 1 < j then
        ramp eta P t k * x.Omega k * (ehat P x k 0) *
          inner ℝ (Mat2.perp (ehat P x k)) ζ else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs
    · rw [inner_coord]
      ring
    · ring
  linear_combination key

/-- The feedback index times the vertical component of `ζ_i` is minus the strain feedback of the
layers below `i` on the horizontal component, the identity behind the growth control. -/
private theorem feedbackIdx_mul_zeta2 {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (x : StageState m)
    (i : Fin m) (hζ2 : zeta P x i 1 ≠ 0) :
    feedbackIdx eta P t x i * zeta P x i 1 =
      -(∑ k : Fin m, if k < i then
        ramp eta P t k * x.Omega k * (ehat P x k 0) * inner ℝ (Mat2.perp (ehat P x k)) (zeta P x i)
        else 0) := by
  unfold feedbackIdx
  field_simp

/-- A nonzero covector `ζ_i = M_i⁻ᵀ p_i` forces `det M_i ≠ 0`, since `cotrans` of a singular matrix
is zero. -/
theorem det_ne_zero_of_zeta_ne_zero {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m)
    (hζ : zeta P x i ≠ 0) : Mat2.det (x.M i) ≠ 0 := by
  intro hdet
  apply hζ
  change ((Mat2.det (x.M i))⁻¹ • Mat2.ofEntries (Mat2.entry (x.M i) 1 1) (-(Mat2.entry (x.M i) 1 0))
    (-(Mat2.entry (x.M i) 0 1)) (Mat2.entry (x.M i) 0 0)) (P.p i) = 0
  simp [hdet]

/-- The quadratic form of the strain below on the rotated vector: `⟨Dbelow (perp v), v⟩` is
`-ψ' ‖v‖²` minus the sum over the layers below `j` of `ramp · Ω_k · ⟨perp ê_k, v⟩²`. -/
private theorem inner_Dbelow_perp_self {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (x : StageState m) (psidot : ℝ) (j : ℕ) (v : R2) :
    inner ℝ (Dbelow eta P t x psidot j (Mat2.perp v)) v =
      -(psidot * ‖v‖ ^ 2) - ∑ k : Fin m, if k.val + 1 < j then
        ramp eta P t k * x.Omega k * inner ℝ (Mat2.perp (ehat P x k)) v ^ 2 else 0 := by
  unfold Dbelow
  rw [add_apply, inner_add_left, smul_apply, inner_smul_left, rotGen_apply, Mat2.perp_perp,
    inner_neg_left, real_inner_self_eq_norm_sq, sum_apply, sum_inner, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  simp only [RCLike.conj_to_real, mul_neg]
  congr 1
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  split_ifs
  · rw [smul_apply, inner_smul_left, outer_apply, inner_smul_left, Mat2.inner_perp_right]
    simp only [RCLike.conj_to_real]
    ring
  · simp

end Readings

namespace Along

open Mat2 Readings StageField

/-- From the transport law for `ζ_i`, the horizontal component has derivative `-u ζ_i 1` minus the
strain feedback of the layers below `i`. -/
private theorem hasDerivAt_zeta1_add_of_transport {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {x : ℝ → StageState m} {t : ℝ} (i : Fin m)
    (hζ : HasDerivAt (fun s ↦ Readings.zeta P (x s) i)
      (-(Mat2.transpose (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1))
        (Readings.zeta P (x t) i))) t) :
    HasDerivAt (fun s ↦ Readings.zeta P (x s) i 0)
      (-(u t (x t) * Readings.zeta P (x t) i 1) -
        ∑ k : Fin m, if k < i then
          Readings.ramp eta P t k * (x t).Omega k * (Readings.ehat P (x t) k 0) *
            inner ℝ (Mat2.perp (Readings.ehat P (x t) k)) (Readings.zeta P (x t) i) else 0) t := by
  have h := Skeleton.StageAux.Stage1Basics.hasDerivAt_coord hζ 0
  refine h.congr_deriv ?_
  rw [PiLp.neg_apply, Readings.transpose_Dbelow_apply_zero]
  have hguard : ∀ k : Fin m, (k.val + 1 < i.val + 1) = (k < i) := by norm_num
  simp only [hguard]
  ring

/-- From the transport law, when `ζ_i 1 ≠ 0`, the horizontal component of `ζ_i` has derivative
`ζ_i 1 (feedbackIdx i - u)`. -/
private theorem hasDerivAt_zeta1_eq_of_transport {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {x : ℝ → StageState m} {t : ℝ} (i : Fin m)
    (hζ : HasDerivAt (fun s ↦ Readings.zeta P (x s) i)
      (-(Mat2.transpose (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1))
        (Readings.zeta P (x t) i))) t)
    (hζ2 : Readings.zeta P (x t) i 1 ≠ 0) :
    HasDerivAt (fun s ↦ Readings.zeta P (x s) i 0)
      (Readings.zeta P (x t) i 1 * (Readings.feedbackIdx eta P t (x t) i - u t (x t))) t := by
  refine (hasDerivAt_zeta1_add_of_transport i hζ).congr_deriv ?_
  have hF := Readings.feedbackIdx_mul_zeta2 eta P t (x t) i hζ2
  rw [mul_sub, mul_comm (Readings.zeta P (x t) i 1) (Readings.feedbackIdx eta P t (x t) i), hF]
  ring

namespace Pointwise

/-- Along the stage field the angle `ψ` moves at the control rate `u`. -/
theorem hasDerivAt_psi {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {x : ℝ → StageState m} {t : ℝ} (hxt : HasDerivAt x (StageField.fieldWith eta P u t (x t)) t) :
    HasDerivAt (fun s ↦ (x s).psi) (u t (x t)) t :=
  StageState.hasDerivAt_psi hxt

/-- Along the stage field each flow map obeys `M_i' = Dbelow (i + 1) M_i`. -/
theorem hasDerivAt_M {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {x : ℝ → StageState m} {t : ℝ} (hxt : HasDerivAt x (StageField.fieldWith eta P u t (x t)) t)
      (i : Fin m) :
    HasDerivAt (fun s ↦ (x s).M i)
      ((Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1)).comp ((x t).M i)) t :=
  StageState.hasDerivAt_M hxt i

/-- Along the stage field `Θ_i' = a_i Ω_i`, with `a_i = acoef`. -/
theorem hasDerivAt_Theta {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {x : ℝ → StageState m} {t : ℝ} (hxt : HasDerivAt x (StageField.fieldWith eta P u t (x t)) t)
      (i : Fin m) :
    HasDerivAt (fun s ↦ (x s).Theta i) (Readings.acoef eta P t (x t) i * (x t).Omega i) t :=
  StageState.hasDerivAt_Theta hxt i

/-- Along the stage field `Ω_i' = b_i Θ_i`, with `b_i = bcoef`. -/
theorem hasDerivAt_Omega {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {x : ℝ → StageState m} {t : ℝ} (hxt : HasDerivAt x (StageField.fieldWith eta P u t (x t)) t)
      (i : Fin m) :
    HasDerivAt (fun s ↦ (x s).Omega i) (Readings.bcoef P (x t) i * (x t).Theta i) t :=
  StageState.hasDerivAt_Omega hxt i

/-- Along the stage field the positive amplitude `Pamp = -Θ_i` has derivative `-a_i Ω_i`. -/
theorem hasDerivAt_Pamp {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {x : ℝ → StageState m} {t : ℝ} (hxt : HasDerivAt x (StageField.fieldWith eta P u t (x t)) t)
    (i : Fin m) :
    HasDerivAt (fun s ↦ Readings.Pamp (x s) i)
      (-(Readings.acoef eta P t (x t) i * (x t).Omega i)) t := by
  change HasDerivAt (fun s ↦ -((x s).Theta i)) _ t
  exact (hasDerivAt_Theta hxt i).neg

/-- While `Θ_i < 0`, the log amplitude `log (-Θ_i)` has derivative `a_i Ω_i / Θ_i`, the growth rate
of the layer. -/
theorem hasDerivAt_logP {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {x : ℝ → StageState m} {t : ℝ} (hxt : HasDerivAt x (StageField.fieldWith eta P u t (x t)) t)
    (i : Fin m) (hΘneg : (x t).Theta i < 0) :
    HasDerivAt (fun s ↦ Real.log (Readings.Pamp (x s) i))
      (Readings.acoef eta P t (x t) i * (x t).Omega i / (x t).Theta i) t := by
  have hpos : 0 < Readings.Pamp (x t) i := by
    change 0 < -((x t).Theta i)
    linarith
  have h := (hasDerivAt_Pamp hxt i).log hpos.ne'
  convert h using 1
  unfold Readings.Pamp
  rw [neg_div_neg_eq]

/-- While `Θ_i ≠ 0`, the slope `Ω_i / Θ_i` solves the Riccati equation `s' = b_i - a_i s²`. -/
theorem hasDerivAt_slope {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {x : ℝ → StageState m} {t : ℝ} (hxt : HasDerivAt x (StageField.fieldWith eta P u t (x t)) t)
    (i : Fin m) (hΘ : (x t).Theta i ≠ 0) :
    HasDerivAt (fun s ↦ Readings.slope (x s) i)
      (Readings.bcoef P (x t) i -
        Readings.acoef eta P t (x t) i * Readings.slope (x t) i ^ 2) t := by
  have hΩ := hasDerivAt_Omega hxt i
  have hΘ' := hasDerivAt_Theta hxt i
  have h := hΩ.div hΘ' hΘ
  have heq : ((fun s ↦ (x s).Omega i) / fun s ↦ (x s).Theta i) =
      fun s ↦ Readings.slope (x s) i := rfl
  rw [heq] at h
  refine h.congr_deriv ?_
  unfold Readings.slope
  field_simp

/-- Along the stage field, where `M_i` is invertible, the covector `ζ_i = M_i⁻ᵀ p_i` obeys the
transport law `ζ_i' = -Dbelow (i + 1)ᵀ ζ_i`. -/
theorem hasDerivAt_zeta {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {x : ℝ → StageState m} {t : ℝ} (hxt : HasDerivAt x (StageField.fieldWith eta P u t (x t)) t)
      (i : Fin m)
    (hdet : Mat2.det ((x t).M i) ≠ 0) :
    HasDerivAt (fun s ↦ Readings.zeta P (x s) i)
      (-(Mat2.transpose (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1)) (Readings.zeta P
        (x t) i))) t :=
  Mat2.hasDerivAt_cotrans_apply (hasDerivAt_M hxt i) hdet (P.p i)

/-- Where `M_i` is invertible, `‖ζ_i‖²` has derivative `-2 ⟨Dbelow ζ_i, ζ_i⟩`. -/
theorem hasDerivAt_normSq_zeta {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {x : ℝ → StageState m} {t : ℝ} (hxt : HasDerivAt x (StageField.fieldWith eta P u t (x t)) t)
      (i : Fin m)
    (hdet : Mat2.det ((x t).M i) ≠ 0) :
    HasDerivAt (fun s ↦ ‖Readings.zeta P (x s) i‖ ^ 2)
      (-2 * inner ℝ (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1) (Readings.zeta P
        (x t) i))
        (Readings.zeta P (x t) i)) t := by
  have h := (hasDerivAt_zeta hxt i hdet).norm_sq
  refine h.congr_deriv ?_
  rw [inner_neg_right, Mat2.inner_transpose]
  ring

/-- Where `ζ_i ≠ 0`, the log length `rho_i = log ‖ζ_i‖` has derivative
`-⟨Dbelow ζ_i, ζ_i⟩ / ‖ζ_i‖²`. -/
theorem hasDerivAt_rho {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {x : ℝ → StageState m} {t : ℝ} (hxt : HasDerivAt x (StageField.fieldWith eta P u t (x t)) t)
      (i : Fin m)
    (hζ : Readings.zeta P (x t) i ≠ 0) :
    HasDerivAt (fun s ↦ Readings.rho P (x s) i)
      (-(inner ℝ (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1) (Readings.zeta P (x t) i))
        (Readings.zeta P (x t) i)) / ‖Readings.zeta P (x t) i‖ ^ 2) t := by
  have hdet : Mat2.det ((x t).M i) ≠ 0 := Readings.det_ne_zero_of_zeta_ne_zero P (x t) i hζ
  have hpos : 0 < ‖Readings.zeta P (x t) i‖ ^ 2 := by positivity
  have hlog := (hasDerivAt_normSq_zeta hxt i hdet).log hpos.ne'
  have heq : (fun s ↦ Readings.rho P (x s) i) = fun s ↦ (1 / 2) * Real.log (‖Readings.zeta P
    (x s) i‖ ^ 2) := by
    funext s
    change Real.log ‖Readings.zeta P (x s) i‖ = _
    rw [Real.log_pow]; ring
  rw [heq]
  refine (hlog.const_mul (1 / 2)).congr_deriv ?_
  ring

/-- The rate of `rho_i` as a sum over the older layers: minus the sum over `k < i` of
`ramp · Ω_k · ⟨ê_k, ê_i⟩ ⟨perp ê_k, ê_i⟩`. -/
theorem hasDerivAt_rho_ehat {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {x : ℝ → StageState m} {t : ℝ} (hxt : HasDerivAt x (StageField.fieldWith eta P u t (x t)) t)
      (i : Fin m)
    (hζ : Readings.zeta P (x t) i ≠ 0) :
    HasDerivAt (fun s ↦ Readings.rho P (x s) i)
      (-(∑ k : Fin m, if k < i then
        Readings.ramp eta P t k * (x t).Omega k *
          (inner ℝ (Readings.ehat P (x t) k) (Readings.ehat P (x t) i) *
            inner ℝ (Mat2.perp (Readings.ehat P (x t) k)) (Readings.ehat P (x t) i))
        else 0)) t := by
  refine (hasDerivAt_rho hxt i hζ).congr_deriv ?_
  rw [Readings.inner_Dbelow_self, neg_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  have hn : ‖Readings.zeta P (x t) i‖ ≠ 0 := norm_ne_zero_iff.2 hζ
  have hguard : (k.val + 1 < i.val + 1) = (k < i) := by norm_num
  simp only [hguard]
  split_ifs
  · have he : Readings.ehat P (x t) i = (1 / ‖Readings.zeta P (x t) i‖) • Readings.zeta P (x t) i
    := rfl
    rw [he, inner_smul_right, inner_smul_right]
    field_simp
  · simp

/-- Where `ζ_i 1 ≠ 0`, the horizontal component of `ζ_i` has derivative
`ζ_i 1 (feedbackIdx i - u)`. -/
theorem hasDerivAt_zeta1_eq {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {x : ℝ → StageState m} {t : ℝ} (hxt : HasDerivAt x (StageField.fieldWith eta P u t (x t)) t)
      (i : Fin m)
    (hζ2 : Readings.zeta P (x t) i 1 ≠ 0) :
    HasDerivAt (fun s ↦ Readings.zeta P (x s) i 0)
      (Readings.zeta P (x t) i 1 * (Readings.feedbackIdx eta P t (x t) i - u t (x t))) t :=
  hasDerivAt_zeta1_eq_of_transport i
    (hasDerivAt_zeta hxt i (Readings.det_ne_zero_of_zeta_ne_zero P (x t) i
      (fun h ↦ hζ2 (by rw [h]; rfl)))) hζ2

/-- The transport law with the layer's own shear included: `ζ_i' = -Dbelow (i + 2)ᵀ ζ_i`. -/
private theorem hasDerivAt_zeta_succ {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ}
    {x : ℝ → StageState m} {t : ℝ} (hxt : HasDerivAt x (StageField.fieldWith eta P u t (x t)) t)
      (i : Fin m)
    (hdet : Mat2.det ((x t).M i) ≠ 0) :
    HasDerivAt (fun s ↦ Readings.zeta P (x s) i)
      (-(Mat2.transpose (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 2)) (Readings.zeta P
        (x t) i))) t := by
  rw [Readings.transpose_Dbelow_succ_apply_zeta]
  exact hasDerivAt_zeta hxt i hdet

end Pointwise

/-- Along a solution on `(a, b)`, the angle `ψ` has derivative `u`. -/
theorem hasDerivAt_psi {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s ↦ (x s).psi) (u t (x t)) t :=
  Pointwise.hasDerivAt_psi (hx.derivAt t ht)

/-- Along a solution on `(a, b)`, each flow map obeys `M_i' = Dbelow (i + 1) M_i`. -/
theorem hasDerivAt_M {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m) :
    HasDerivAt (fun s ↦ (x s).M i)
      ((Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1)).comp ((x t).M i)) t :=
  Pointwise.hasDerivAt_M (hx.derivAt t ht) i

/-- Along a solution on `(a, b)`, `Θ_i' = a_i Ω_i`. -/
theorem hasDerivAt_Theta {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m) :
    HasDerivAt (fun s ↦ (x s).Theta i) (Readings.acoef eta P t (x t) i * (x t).Omega i) t :=
  Pointwise.hasDerivAt_Theta (hx.derivAt t ht) i

/-- Along a solution on `(a, b)`, `Ω_i' = b_i Θ_i`. -/
theorem hasDerivAt_Omega {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m) :
    HasDerivAt (fun s ↦ (x s).Omega i) (Readings.bcoef P (x t) i * (x t).Theta i) t :=
  Pointwise.hasDerivAt_Omega (hx.derivAt t ht) i

/-- Along a solution on `(a, b)`, the positive amplitude `-Θ_i` has derivative `-a_i Ω_i`. -/
theorem hasDerivAt_Pamp {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
    (i : Fin m) :
    HasDerivAt (fun s ↦ Readings.Pamp (x s) i)
      (-(Readings.acoef eta P t (x t) i * (x t).Omega i)) t :=
  Pointwise.hasDerivAt_Pamp (hx.derivAt t ht) i

/-- Along a solution on `(a, b)`, while `Θ_i < 0`, `log (-Θ_i)` has derivative `a_i Ω_i / Θ_i`. -/
theorem hasDerivAt_logP {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
    (i : Fin m) (hΘneg : (x t).Theta i < 0) :
    HasDerivAt (fun s ↦ Real.log (Readings.Pamp (x s) i))
      (Readings.acoef eta P t (x t) i * (x t).Omega i / (x t).Theta i) t :=
  Pointwise.hasDerivAt_logP (hx.derivAt t ht) i hΘneg

/-- Along a solution on `(a, b)`, while `Θ_i ≠ 0`, the slope solves `s' = b_i - a_i s²`. -/
theorem hasDerivAt_slope {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
    (i : Fin m) (hΘ : (x t).Theta i ≠ 0) :
    HasDerivAt (fun s ↦ Readings.slope (x s) i)
      (Readings.bcoef P (x t) i -
        Readings.acoef eta P t (x t) i * Readings.slope (x t) i ^ 2) t :=
  Pointwise.hasDerivAt_slope (hx.derivAt t ht) i hΘ

/-- Transport of the covector along a solution: at every `t ∈ (a, b)` with `M_i` invertible,
`ζ_i' = -Dbelow (i + 1)ᵀ ζ_i`. This is the law `ξ' = -Dᵀ ξ` of book chapter 17 for the stage
equations. -/
theorem hasDerivAt_zeta {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m)
    (hdet : Mat2.det ((x t).M i) ≠ 0) :
    HasDerivAt (fun s ↦ Readings.zeta P (x s) i)
      (-(Mat2.transpose (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1)) (Readings.zeta P
        (x t) i))) t :=
  Pointwise.hasDerivAt_zeta (hx.derivAt t ht) i hdet

/-- Along a solution on `(a, b)`, `‖ζ_i‖²` has derivative `-2 ⟨Dbelow ζ_i, ζ_i⟩`. -/
theorem hasDerivAt_normSq_zeta {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m)
    (hdet : Mat2.det ((x t).M i) ≠ 0) :
    HasDerivAt (fun s ↦ ‖Readings.zeta P (x s) i‖ ^ 2)
      (-2 * inner ℝ (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1) (Readings.zeta P
        (x t) i))
        (Readings.zeta P (x t) i)) t :=
  Pointwise.hasDerivAt_normSq_zeta (hx.derivAt t ht) i hdet

/-- Along a solution on `(a, b)`, where `ζ_i ≠ 0`, `‖ζ_i‖` has derivative
`-⟨Dbelow ζ_i, ζ_i⟩ / ‖ζ_i‖`. -/
theorem hasDerivAt_norm_zeta {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m)
    (hζ : Readings.zeta P (x t) i ≠ 0) :
    HasDerivAt (fun s ↦ ‖Readings.zeta P (x s) i‖)
      (-(inner ℝ (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1) (Readings.zeta P (x t) i))
        (Readings.zeta P (x t) i)) / ‖Readings.zeta P (x t) i‖) t := by
  have hd := Readings.det_ne_zero_of_zeta_ne_zero P (x t) i hζ
  have hn : ‖Readings.zeta P (x t) i‖ ≠ 0 := norm_ne_zero_iff.2 hζ
  have hsq := hasDerivAt_normSq_zeta hx ht i hd
  have h := hsq.sqrt (pow_ne_zero 2 hn)
  have heq : (fun s ↦ Real.sqrt (‖Readings.zeta P (x s) i‖ ^ 2)) =
      fun s ↦ ‖Readings.zeta P (x s) i‖ := by norm_num
  rw [heq] at h
  refine h.congr_deriv ?_
  rw [Real.sqrt_sq (norm_nonneg _)]
  field_simp

/-- Along a solution on `(a, b)`, `rho_i = log ‖ζ_i‖` has derivative
`-⟨Dbelow ζ_i, ζ_i⟩ / ‖ζ_i‖²`. -/
theorem hasDerivAt_rho {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m)
    (hζ : Readings.zeta P (x t) i ≠ 0) :
    HasDerivAt (fun s ↦ Readings.rho P (x s) i)
      (-(inner ℝ (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1) (Readings.zeta P (x t) i))
        (Readings.zeta P (x t) i)) / ‖Readings.zeta P (x t) i‖ ^ 2) t :=
  Pointwise.hasDerivAt_rho (hx.derivAt t ht) i hζ

/-- Along a solution on `(a, b)`, the rate of `rho_i` is minus the sum over `k < i` of
`ramp · Ω_k · ⟨ê_k, ê_i⟩ ⟨perp ê_k, ê_i⟩`. -/
theorem hasDerivAt_rho_ehat {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m)
    (hζ : Readings.zeta P (x t) i ≠ 0) :
    HasDerivAt (fun s ↦ Readings.rho P (x s) i)
      (-(∑ k : Fin m, if k < i then
        Readings.ramp eta P t k * (x t).Omega k *
          (inner ℝ (Readings.ehat P (x t) k) (Readings.ehat P (x t) i) *
            inner ℝ (Mat2.perp (Readings.ehat P (x t) k)) (Readings.ehat P (x t) i))
        else 0)) t :=
  Pointwise.hasDerivAt_rho_ehat (hx.derivAt t ht) i hζ

/-- Along a solution on `(a, b)`, where `ζ_i 1 ≠ 0`, the horizontal component of `ζ_i` has
derivative `ζ_i 1 (feedbackIdx i - u)`. -/
theorem hasDerivAt_zeta1_eq {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m)
    (hζ2 : Readings.zeta P (x t) i 1 ≠ 0) :
    HasDerivAt (fun s ↦ Readings.zeta P (x s) i 0)
      (Readings.zeta P (x t) i 1 * (Readings.feedbackIdx eta P t (x t) i - u t (x t))) t :=
  Pointwise.hasDerivAt_zeta1_eq (hx.derivAt t ht) i hζ2

/-- Along a solution on `(a, b)`, `ζ_i' = -Dbelow (i + 2)ᵀ ζ_i`. -/
private theorem hasDerivAt_zeta_succ {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m)
    (hdet : Mat2.det ((x t).M i) ≠ 0) :
    HasDerivAt (fun s ↦ Readings.zeta P (x s) i)
      (-(Mat2.transpose (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 2)) (Readings.zeta P
        (x t) i))) t :=
  Pointwise.hasDerivAt_zeta_succ (hx.derivAt t ht) i hdet

/-- Along a solution on `[a, b]`, the determinant of every flow map is constant, because the strain
below is trace free. -/
theorem det_M_const {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m) :
    ∀ s ∈ Icc a b, Mat2.det ((x s).M i) = Mat2.det ((x a).M i) :=
  ODE.det_const_of_traceFree ((StageState.continuous_M i).comp_continuousOn hx.cont)
    (fun _ ht ↦ hasDerivAt_M hx ht i) (fun t _ ↦ Readings.tr_Dbelow eta P t (x t) (u t (x t))
      (i.val + 1))

/-- Along a solution, the covector `ζ_i` is continuous on `[a, b]` where `M_i` stays invertible. -/
theorem continuousOn_zeta {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) ≠ 0) :
    ContinuousOn (fun s ↦ Readings.zeta P (x s) i) (Icc a b) := by
  have hM : ContinuousOn (fun s ↦ (x s).M i) (Icc a b) :=
    (StageState.continuous_M i).comp_continuousOn hx.cont
  exact (Mat2.continuousOn_cotrans_apply (P.p i)).comp hM (fun s hs ↦ hdet s hs)

/-- For consecutive layers `i` and `i + 1` with invertible flow maps, the wedge `det2 ζ_i ζ_{i+1}`
is constant along a solution. Both covectors are transported by the strain below `i + 2`, whose
action on `ζ_i` is that of the strain below `i + 1`. -/
theorem wedge_consecutive_const {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i j : Fin m)
      (hij : j.val = i.val + 1)
    (hdeti : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) ≠ 0) (hdetj : ∀ s ∈ Icc a b, Mat2.det
      ((x s).M j) ≠ 0) :
    ∀ s ∈ Icc a b, det2 (Readings.zeta P (x s) i) (Readings.zeta P (x s) j) =
      det2 (Readings.zeta P (x a) i) (Readings.zeta P (x a) j) := by
  refine ODE.wedge_const (D := fun s ↦ Readings.Dbelow eta P s (x s) (u s (x s)) (j.val + 1))
    (continuousOn_zeta hx i hdeti) (continuousOn_zeta hx j hdetj) ?_ ?_ ?_
  · intro s hs
    have h := hasDerivAt_zeta_succ hx hs i (hdeti s (Ioo_subset_Icc_self hs))
    have : i.val + 2 = j.val + 1 := by omega
    rw [this] at h
    exact h
  · intro s hs
    exact hasDerivAt_zeta hx hs j (hdetj s (Ioo_subset_Icc_self hs))
  · intro s _
    exact Readings.tr_Dbelow eta P s (x s) (u s (x s)) (j.val + 1)

namespace Pointwise

/-- Rate of the tilt: where `ζ_i 1 > 0`, the angle `arcsin (ê_i 0)` has derivative `-u - Σ_i`, with
`Σ_i = SigmaIdx` the sum over `k < i` of `ramp · Ω_k · ⟨perp ê_k, ê_i⟩²`. -/
theorem hasDerivAt_tilt {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {x : ℝ → StageState m} {t : ℝ} (hxt : HasDerivAt x (StageField.fieldWith eta P u t (x t)) t)
    (i : Fin m) (hζ2 : 0 < Readings.zeta P (x t) i 1) :
    HasDerivAt (fun s ↦ Real.arcsin (Readings.ehat P (x s) i 0))
      (-(u t (x t)) - Readings.SigmaIdx eta P t (x t) i) t := by
  have hζ : Readings.zeta P (x t) i ≠ 0 := fun h ↦ by rw [h] at hζ2; exact lt_irrefl _ hζ2
  have hdet := Readings.det_ne_zero_of_zeta_ne_zero P (x t) i hζ
  have hn : ‖Readings.zeta P (x t) i‖ ≠ 0 := norm_ne_zero_iff.2 hζ
  have h := Mat2.hasDerivAt_arcsin_unitVec (hasDerivAt_zeta hxt i hdet) hζ2
  refine h.congr_deriv ?_
  rw [inner_neg_right, neg_neg, Mat2.inner_transpose, Readings.inner_Dbelow_perp_self, sub_div,
    neg_div, mul_div_assoc, div_self (pow_ne_zero 2 hn), mul_one, Finset.sum_div]
  unfold Readings.SigmaIdx
  congr 1
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  have hguard : (k.val + 1 < i.val + 1) = (k < i) := by norm_num
  simp only [hguard]
  split_ifs
  · have he : Readings.ehat P (x t) i = (1 / ‖Readings.zeta P (x t) i‖) • Readings.zeta P (x t) i :=
      rfl
    rw [he, inner_smul_right]
    field_simp
  · simp

/-- The relative tilt of two layers moves only through the old shears: the derivative of
`arcsin (ê_j 0) - arcsin (ê_i 0)` is `Σ_i - Σ_j`, with the control `u` cancelling. -/
theorem hasDerivAt_tilt_sub {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {x : ℝ → StageState m} {t : ℝ} (hxt : HasDerivAt x (StageField.fieldWith eta P u t (x t)) t)
    (i j : Fin m) (hζ2i : 0 < Readings.zeta P (x t) i 1) (hζ2j : 0 < Readings.zeta P (x t) j 1) :
    HasDerivAt
      (fun s ↦ Real.arcsin (Readings.ehat P (x s) j 0) - Real.arcsin (Readings.ehat P (x s) i 0))
      (Readings.SigmaIdx eta P t (x t) i - Readings.SigmaIdx eta P t (x t) j) t := by
  refine ((hasDerivAt_tilt hxt j hζ2j).sub (hasDerivAt_tilt hxt i hζ2i)).congr_deriv ?_
  ring

end Pointwise

/-- Along a solution on `(a, b)`, where `ζ_i 1 > 0`, the tilt `arcsin (ê_i 0)` has derivative
`-u - Σ_i`. -/
theorem hasDerivAt_tilt {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
    (i : Fin m) (hζ2 : 0 < Readings.zeta P (x t) i 1) :
    HasDerivAt (fun s ↦ Real.arcsin (Readings.ehat P (x s) i 0))
      (-(u t (x t)) - Readings.SigmaIdx eta P t (x t) i) t :=
  Pointwise.hasDerivAt_tilt (hx.derivAt t ht) i hζ2

/-- Along a solution on `(a, b)`, the relative tilt `arcsin (ê_j 0) - arcsin (ê_i 0)` has derivative
`Σ_i - Σ_j`. -/
theorem hasDerivAt_tilt_sub {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
    (i j : Fin m)
    (hζ2i : 0 < Readings.zeta P (x t) i 1) (hζ2j : 0 < Readings.zeta P (x t) j 1) :
    HasDerivAt
      (fun s ↦ Real.arcsin (Readings.ehat P (x s) j 0) - Real.arcsin (Readings.ehat P (x s) i 0))
      (Readings.SigmaIdx eta P t (x t) i - Readings.SigmaIdx eta P t (x t) j) t :=
  Pointwise.hasDerivAt_tilt_sub (hx.derivAt t ht) i j hζ2i hζ2j

/-- Along a solution, `ψ` is continuous on `[a, b]`. -/
theorem continuousOn_psi {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) :
    ContinuousOn (fun s ↦ (x s).psi) (Icc a b) :=
  StageState.continuous_psi.comp_continuousOn hx.cont

/-- Along a solution, `Θ_i` is continuous on `[a, b]`. -/
theorem continuousOn_Theta {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m) :
    ContinuousOn (fun s ↦ (x s).Theta i) (Icc a b) :=
  (StageState.continuous_Theta i).comp_continuousOn hx.cont

/-- Along a solution, `Ω_i` is continuous on `[a, b]`. -/
theorem continuousOn_Omega {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m) :
    ContinuousOn (fun s ↦ (x s).Omega i) (Icc a b) :=
  (StageState.continuous_Omega i).comp_continuousOn hx.cont

/-- Along a solution, the positive amplitude `-Θ_i` is continuous on `[a, b]`. -/
theorem continuousOn_Pamp {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m) :
    ContinuousOn (fun s ↦ Readings.Pamp (x s) i) (Icc a b) :=
  (continuousOn_Theta hx i).neg

/-- Along a solution, `‖ζ_i‖` is continuous on `[a, b]` where `M_i` stays invertible. -/
theorem continuousOn_norm_zeta {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) ≠ 0) :
    ContinuousOn (fun s ↦ ‖Readings.zeta P (x s) i‖) (Icc a b) :=
  (continuousOn_zeta hx i hdet).norm

/-- Along a solution, `rho_i` is continuous on `[a, b]` where `ζ_i` does not vanish. -/
theorem continuousOn_rho {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hζ : ∀ s ∈ Icc a b, Readings.zeta P (x s) i ≠ 0) :
    ContinuousOn (fun s ↦ Readings.rho P (x s) i) (Icc a b) :=
  (continuousOn_norm_zeta hx i
    (fun s hs ↦ Readings.det_ne_zero_of_zeta_ne_zero P (x s) i (hζ s hs))).log
    (fun s hs ↦ norm_ne_zero_iff.2 (hζ s hs))

/-- Along a solution, the unit covector `ê_i` is continuous on `[a, b]` where `ζ_i` does not
vanish. -/
theorem continuousOn_ehat {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hζ : ∀ s ∈ Icc a b, Readings.zeta P (x s) i ≠ 0) :
    ContinuousOn (fun s ↦ Readings.ehat P (x s) i) (Icc a b) := by
  have hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) ≠ 0 :=
    fun s hs ↦ Readings.det_ne_zero_of_zeta_ne_zero P (x s) i (hζ s hs)
  have hz := continuousOn_zeta hx i hdet
  change ContinuousOn (fun s ↦ (1 / ‖Readings.zeta P (x s) i‖) • Readings.zeta P (x s) i) (Icc a b)
  exact (continuousOn_const.div hz.norm (fun s hs ↦ norm_ne_zero_iff.2 (hζ s hs))).smul hz

/-- Along a solution, each coordinate of `ê_i` is continuous on `[a, b]` where `ζ_i` does not
vanish. -/
theorem continuousOn_ehat_coord {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hζ : ∀ s ∈ Icc a b, Readings.zeta P (x s) i ≠ 0) (k : Fin 2) :
    ContinuousOn (fun s ↦ Readings.ehat P (x s) i k) (Icc a b) :=
  ((EuclideanSpace.proj k : R2 →L[ℝ] ℝ).continuous).comp_continuousOn (continuousOn_ehat hx i hζ)

/-- Along a solution, the tilt `arcsin (ê_i 0)` is continuous on `[a, b]` where `ζ_i` does not
vanish. -/
theorem continuousOn_tilt {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hζ : ∀ s ∈ Icc a b, Readings.zeta P (x s) i ≠ 0) :
    ContinuousOn (fun s ↦ Real.arcsin (Readings.ehat P (x s) i 0)) (Icc a b) :=
  Real.continuous_arcsin.comp_continuousOn (continuousOn_ehat_coord hx i hζ 0)

/-- For `m ≥ 1`, the growth control of a stage with `m + 1` layers is the feedback index of layer
`m - 1`, the layer just below the newest one. -/
theorem growthControl_eq_feedbackIdx {m : ℕ} (pr : SteerProfiles) (P : Planting (m + 1))
    (hm : 1 ≤ m) (t : ℝ) (x : StageState (m + 1)) :
    StageField.growthControl pr P t x = Readings.feedbackIdx pr.eta P t x ⟨m - 1, by omega⟩ := by
  unfold StageField.growthControl Readings.feedback
  have h : 0 < m + 1 - 1 ∧ m + 1 - 1 ≤ m + 1 := by omega
  rw [dite_eq_left h]
  congr 1

/-- During growth, the horizontal component of the covector of layer `m - 1`, just below the newest,
has derivative zero wherever its vertical component does not vanish. The growth control is chosen to
freeze it. -/
private theorem growth_hasDerivAt_zeta1_below_top {m : ℕ} {pr : SteerProfiles}
    {P : Planting (m + 1)} {U : Set (StageState (m + 1))} {a b : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.growthField pr P) U a b x) (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Ioo a b) (hζ2 : Readings.zeta P (x t) ⟨m - 1, by omega⟩ 1 ≠ 0) :
    HasDerivAt (fun s ↦ Readings.zeta P (x s) ⟨m - 1, by omega⟩ 0) 0 t := by
  have h := hasDerivAt_zeta1_eq (u := StageField.growthControl pr P) hx ht ⟨m - 1, by omega⟩ hζ2
  rw [growthControl_eq_feedbackIdx pr P hm, sub_self, mul_zero] at h
  exact h

/-- During growth the horizontal component of the covector just below the newest layer is constant
on `[a, b]`. -/
theorem growth_zeta1_below_top_const {m : ℕ} {pr : SteerProfiles} {P : Planting (m + 1)}
    {U : Set (StageState (m + 1))} {a b : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.growthField pr P) U a b x) (hm : 1 ≤ m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M ⟨m - 1, by omega⟩) ≠ 0)
    (hζ2 : ∀ s ∈ Ioo a b, Readings.zeta P (x s) ⟨m - 1, by omega⟩ 1 ≠ 0) :
    ∀ s ∈ Icc a b,
      Readings.zeta P (x s) ⟨m - 1, by omega⟩ 0 = Readings.zeta P (x a) ⟨m - 1, by omega⟩ 0 := by
  refine ODE.eq_of_hasDerivAt_zero ?_
    (fun s hs ↦ growth_hasDerivAt_zeta1_below_top hx hm hs (hζ2 s hs))
  have hc := continuousOn_zeta hx ⟨m - 1, by omega⟩ hdet
  exact ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous).comp_continuousOn hc

end Along

end AffineCore
