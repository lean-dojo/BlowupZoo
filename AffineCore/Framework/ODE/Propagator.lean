/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Objects
import BoussinesqBlowup.Layer.Strain
public import AffineCore.Framework.ODE.Mat2Bridge
import AffineCore.Framework.ODE.Solution
import AffineCore.Framework.ODE.Linear
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Flow maps of trace-free strains

Norm bounds for the flow map `M` of `M' = D M`, `M (t0) = 1`, with trace-free `D`, the flow map of a
layer. Such an `M` has determinant one, so its inverse transpose `cotrans M` has the same norm as
`M` (`opNorm_cotrans_of_det_one`). If the transported covector `ζ = M⁻ᵀ p` stays in `[ζlo, ζhi]` in
length, then `‖M‖` is bounded by `ζhi (1 + 2 ζlo⁻² ∫ ‖sym D‖) + ζlo⁻¹`
(`triangular_propagator_of_hasDerivAt`). Only the symmetric part of the strain enters, since a
rotation does not stretch.

We also define the symmetric part `Mat2.sym` and prove norm identities for rotations, transposes and
the shear `perp u ⊗ u`. The propagator bound itself comes from the Boussinesq strain estimate
`StrainSetting` through `opNorm_le_of_strainSetting`. Its users include
`StageAnalysis.FlowMapNormBoundStatement.proof`, part (c) of the manuscript's Lemma 4.4.
-/

public section

noncomputable section

open Set Filter Topology MeasureTheory
open BoussinesqBlowup BoussinesqBlowup.Layer BoussinesqBlowup.Tower

namespace AffineCore

namespace Mat2

/-- The symmetric part `(A + Aᵀ) / 2` of a 2×2 matrix. -/
@[expose] def sym (A : Mat2) : Mat2 := (2 : ℝ)⁻¹ • (A + transpose A)

/-- Pointwise form of `sym`: `sym A w = (A w + Aᵀ w) / 2`. -/
theorem sym_apply (A : Mat2) (w : R2) : sym A w = (2 : ℝ)⁻¹ • (A w + transpose A w) := by rfl

/-- `⟨sym A u, v⟩ = (⟨A u, v⟩ + ⟨u, A v⟩) / 2`. -/
private theorem inner_sym_left (A : Mat2) (u v : R2) :
    inner ℝ (sym A u) v = (2 : ℝ)⁻¹ * (inner ℝ (A u) v + inner ℝ u (A v)) := by
  rw [sym_apply, real_inner_smul_left, inner_add_left, transpose,
    ContinuousLinearMap.adjoint_inner_left]

/-- The Boussinesq bilinear form `symPart A u v` is `⟨sym A u, v⟩`. -/
private theorem symPart_eq_inner_sym (A : Mat2) (u v : R2) :
    symPart A u v = inner ℝ (sym A u) v := by
  rw [inner_sym_left, symPart]
  ring

/-- `sym` is additive. -/
theorem sym_add (A B : Mat2) : sym (A + B) = sym A + sym B := by
  simp only [sym, transpose, map_add, smul_add]
  abel

/-- `sym` commutes with scalar multiplication. -/
theorem sym_smul (c : ℝ) (A : Mat2) : sym (c • A) = c • sym A := by
  simp only [sym, transpose, LinearIsometryEquiv.map_smulₛₗ, starRingEnd_apply, star_trivial]
  module

/-- Entries of a sum are sums of entries. -/
theorem add_entry (A B : Mat2) (i k : Fin 2) : entry (A + B) i k = entry A i k + entry B i k := by
  rfl

/-- The rotation generator is antisymmetric: `sym rotGen = 0`, so the rigid rotation of the base
contributes no strain. -/
theorem sym_rotGen : sym rotGen = 0 := by
  have h : rotGen + transpose rotGen = 0 := by
    obtain ⟨h00, h01, h10, h11⟩ := entry_ofEntries (0 : ℝ) (-1) 1 0
    apply ext_entry
    intro i k
    rw [add_entry, entry_transpose]
    have hz : entry (0 : Mat2) i k = 0 := by simp [entry]
    rw [hz]
    unfold rotGen
    fin_cases i <;> fin_cases k
    · change entry (ofEntries 0 (-1) 1 0) 0 0 + entry (ofEntries 0 (-1) 1 0) 0 0 = 0
      rw [h00]; ring
    · change entry (ofEntries 0 (-1) 1 0) 0 1 + entry (ofEntries 0 (-1) 1 0) 1 0 = 0
      rw [h01, h10]; ring
    · change entry (ofEntries 0 (-1) 1 0) 1 0 + entry (ofEntries 0 (-1) 1 0) 0 1 = 0
      rw [h10, h01]; ring
    · change entry (ofEntries 0 (-1) 1 0) 1 1 + entry (ofEntries 0 (-1) 1 0) 1 1 = 0
      rw [h11]; ring
  apply ContinuousLinearMap.ext
  intro w
  rw [sym, smul_apply, h, zero_apply, smul_zero]

/-- The transpose of the outer product `u ⊗ v` is `v ⊗ u`. -/
theorem transpose_outer_swap (u v : R2) : transpose (outer u v) = outer v u := by
  unfold transpose
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [outer_apply, outer_apply, real_inner_smul_left, real_inner_smul_right, real_inner_comm u x]
  ring

/-- For unit vectors `u` and `v`, `|symPart A u v| ≤ ‖sym A‖`. -/
private theorem abs_symPart_le_opNorm_sym (A : Mat2) (u v : R2) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |symPart A u v| ≤ ‖sym A‖ := by
  rw [symPart_eq_inner_sym]
  calc |inner ℝ (sym A u) v| ≤ ‖sym A u‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖sym A‖ * ‖u‖ * ‖v‖ := by
        gcongr
        exact (sym A).le_opNorm u
    _ = ‖sym A‖ := by rw [hu, hv, mul_one, mul_one]

/-- Transposition is continuous on `Mat2`. -/
theorem continuous_transpose : Continuous (fun A : Mat2 ↦ transpose A) := by
  unfold transpose
  exact ContinuousLinearMap.adjoint.continuous

/-- The symmetric part depends continuously on the matrix. -/
theorem continuous_sym : Continuous (fun A : Mat2 ↦ sym A) := by
  unfold sym
  exact (continuous_id.add continuous_transpose).const_smul ((2 : ℝ)⁻¹)

/-- Transposition preserves the operator norm. -/
theorem opNorm_transpose (A : Mat2) : ‖transpose A‖ = ‖A‖ := by
  unfold transpose
  exact ContinuousLinearMap.adjoint.norm_map A

/-- The rotation `perp` by a quarter turn preserves length. -/
theorem norm_perp_eq (v : R2) : ‖perp v‖ = ‖v‖ := by
  rw [perp_eq]
  exact frame2D_facts_aux_norm_perp v

/-- Rotating twice by a quarter turn is `-1`: `perp (perp v) = -v`. -/
theorem perp_perp (v : R2) : perp (perp v) = -v := by
  obtain ⟨p0, p1⟩ := perp_coord (perp v)
  obtain ⟨q0, q1⟩ := perp_coord v
  apply ext_coord
  · rw [p0, q1, PiLp.neg_apply]
  · rw [p1, q0, PiLp.neg_apply]

/-- For `det M = 1`, `M (perp w) = perp (cotrans M w)`: a unimodular map intertwines `perp` with its
inverse transpose. -/
private theorem apply_perp_eq_perp_cotrans (M : Mat2) (h : det M = 1) (w : R2) :
    M (perp w) = perp (cotrans M w) := by
  obtain ⟨p0, p1⟩ := perp_coord w
  obtain ⟨q0, q1⟩ := perp_coord (cotrans M w)
  obtain ⟨c0, c1⟩ :=
    ofEntries_apply (entry M 1 1) (-(entry M 1 0)) (-(entry M 0 1)) (entry M 0 0) w
  have hc : ∀ j : Fin 2, cotrans M w j =
      ofEntries (entry M 1 1) (-(entry M 1 0)) (-(entry M 0 1)) (entry M 0 0) w j := by
    intro j
    simp only [cotrans, h, inv_one, one_smul]
  apply ext_coord
  · rw [apply_coord, p0, p1, q0, hc 1, c1]
    ring
  · rw [apply_coord, p0, p1, q1, hc 0, c0]
    ring

/-- For `det M = 1`, the inverse transpose `cotrans M` has the same operator norm as `M`. -/
theorem opNorm_cotrans_of_det_one (M : Mat2) (h : det M = 1) : ‖cotrans M‖ = ‖M‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    calc ‖cotrans M w‖ = ‖perp (cotrans M w)‖ := (norm_perp_eq _).symm
      _ = ‖M (perp w)‖ := by rw [apply_perp_eq_perp_cotrans M h w]
      _ ≤ ‖M‖ * ‖perp w‖ := M.le_opNorm _
      _ = ‖M‖ * ‖w‖ := by rw [norm_perp_eq]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hx : perp (-(perp x)) = x := by
      obtain ⟨p0, p1⟩ := perp_coord (-(perp x))
      obtain ⟨q0, q1⟩ := perp_coord x
      apply ext_coord
      · rw [p0, PiLp.neg_apply, q1, neg_neg]
      · rw [p1, PiLp.neg_apply, q0, neg_neg]
    calc ‖M x‖ = ‖M (perp (-(perp x)))‖ := by rw [hx]
      _ = ‖perp (cotrans M (-(perp x)))‖ := by rw [apply_perp_eq_perp_cotrans M h]
      _ = ‖cotrans M (-(perp x))‖ := norm_perp_eq _
      _ ≤ ‖cotrans M‖ * ‖-(perp x)‖ := (cotrans M).le_opNorm _
      _ = ‖cotrans M‖ * ‖x‖ := by rw [norm_neg, norm_perp_eq]

/-- For `det M = 1`, `(cotrans M)ᵀ`, the inverse of `M`, has the same operator norm as `M`. -/
private theorem opNorm_transpose_cotrans_of_det_one (M : Mat2) (h : det M = 1) :
    ‖transpose (cotrans M)‖ = ‖M‖ := by
  rw [opNorm_transpose, opNorm_cotrans_of_det_one M h]

/-- For a unit vector `u`, the symmetrised shear `perp u ⊗ u + u ⊗ perp u` is an isometry. -/
private theorem norm_outer_add_transpose_apply (u w : R2) (hu : ‖u‖ = 1) :
    ‖(outer (perp u) u + transpose (outer (perp u) u)) w‖ = ‖w‖ := by
  rw [transpose_outer_swap, add_apply, outer_apply, outer_apply]
  have hS := frame2D_facts_aux_normsq_expand u hu (inner ℝ (Layer.perp u) w) (inner ℝ u w)
  have hw : ‖w‖ ^ 2 = inner ℝ u w ^ 2 + inner ℝ (Layer.perp u) w ^ 2 := by
    conv_lhs => rw [frame2D_facts_aux_expand u w hu]
    exact frame2D_facts_aux_normsq_expand u hu _ _
  rw [perp_eq, add_comm]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [hS, hw]
  ring

/-- For a unit vector `u`, the symmetrised shear `perp u ⊗ u + u ⊗ perp u` has operator norm `1`. -/
private theorem opNorm_sym_outer (u : R2) (hu : ‖u‖ = 1) :
    ‖(Mat2.outer (Mat2.perp u) u + Mat2.transpose (Mat2.outer (Mat2.perp u) u))‖ = 1 := by
  refine ContinuousLinearMap.opNorm_eq_of_bounds zero_le_one (fun w ↦ ?_) (fun N _ hle ↦ ?_)
  · rw [norm_outer_add_transpose_apply u w hu, one_mul]
  · have := hle u
    rw [norm_outer_add_transpose_apply u u hu, hu, mul_one] at this
    exact this

/-- For a unit vector `u`, the symmetric part of the shear `perp u ⊗ u` has norm `1/2`. This is the
strain of a landed layer per unit vorticity. -/
theorem opNorm_sym_outer_half (u : R2) (hu : ‖u‖ = 1) :
    ‖Mat2.sym (Mat2.outer (Mat2.perp u) u)‖ = (2 : ℝ)⁻¹ := by
  rw [sym, norm_smul, opNorm_sym_outer u hu, mul_one, norm_inv, Real.norm_ofNat]

end Mat2

namespace ODE

/-- Two-sided propagator bound from the Boussinesq strain setting: for `s ≤ t` with the dual vector
`ξ` at least `ζlo` in length on `[s, t]`, both `‖Φ t s‖` and `‖Φ s t‖` are at most the larger ratio
of `‖ξ t‖` and `‖ξ s‖` plus `2 ‖ξ s‖ ‖ξ t‖ ζlo⁻² ∫_s^t ‖sym B‖`. -/
private theorem opNorm_le_of_strainSetting {B : ℝ → Mat2} {Φ : ℝ → ℝ → Mat2} {ξ : ℝ → R2}
    {s₀ s₁ : ℝ}
    (h : StrainSetting B Φ ξ s₀ s₁) {s t ζlo : ℝ} (hs : s ∈ Icc s₀ s₁) (ht : t ∈ Icc s₀ s₁)
    (hst : s ≤ t) (hlo : 0 < ζlo) (hlo' : ∀ τ ∈ Icc s t, ζlo ≤ ‖ξ τ‖) :
    ‖Φ t s‖ ≤ max (‖ξ t‖ / ‖ξ s‖) (‖ξ s‖ / ‖ξ t‖) +
        2 * ‖ξ s‖ * ‖ξ t‖ * (ζlo ^ 2)⁻¹ * ∫ τ in s..t, ‖Mat2.sym (B τ)‖ ∧
      ‖Φ s t‖ ≤ max (‖ξ t‖ / ‖ξ s‖) (‖ξ s‖ / ‖ξ t‖) +
        2 * ‖ξ s‖ * ‖ξ t‖ * (ζlo ^ 2)⁻¹ * ∫ τ in s..t, ‖Mat2.sym (B τ)‖ := by
  obtain ⟨h1, h2⟩ := norm_flow_le B Φ ξ s₀ s₁ h s hs t ht hst
  have hGi : (stretchG ξ s t)⁻¹ = ‖ξ s‖ / ‖ξ t‖ := by
    unfold stretchG
    rw [inv_div]
  rw [hGi] at h1 h2
  unfold stretchG at h1 h2
  have hsub : Icc s t ⊆ Icc s₀ s₁ := Icc_subset_Icc hs.1 ht.2
  have hI : |∫ τ in s..t, symPart (B τ) (unitVec (ξ τ)) (Layer.perp (unitVec (ξ τ))) / ‖ξ τ‖ ^ 2| ≤
      (ζlo ^ 2)⁻¹ * ∫ τ in s..t, ‖Mat2.sym (B τ)‖ := by
    have hint : IntervalIntegrable (fun τ ↦ (ζlo ^ 2)⁻¹ * ‖Mat2.sym (B τ)‖) volume s t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hst]
      exact continuousOn_const.mul ((Mat2.continuous_sym.comp_continuousOn (h.cont.mono hsub)).norm)
    have hpt : ∀ τ ∈ Ioc s t,
        ‖symPart (B τ) (unitVec (ξ τ)) (Layer.perp (unitVec (ξ τ))) / ‖ξ τ‖ ^ 2‖ ≤
          (ζlo ^ 2)⁻¹ * ‖Mat2.sym (B τ)‖ := by
      intro τ hτ
      have hτ' : τ ∈ Icc s t := Ioc_subset_Icc_self hτ
      have hne : ξ τ ≠ 0 := h.ne τ (hsub hτ')
      have hu : ‖unitVec (ξ τ)‖ = 1 := frame2D_facts_aux_unit_norm _ hne
      have hup : ‖Layer.perp (unitVec (ξ τ))‖ = 1 := by rw [frame2D_facts_aux_norm_perp, hu]
      have hsp := Mat2.abs_symPart_le_opNorm_sym (B τ) _ _ hu hup
      have hlo2 : ζlo ^ 2 ≤ ‖ξ τ‖ ^ 2 := pow_le_pow_left₀ hlo.le (hlo' τ hτ') 2
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖ξ τ‖), inv_mul_eq_div]
      exact div_le_div₀ (norm_nonneg _) hsp (pow_pos hlo 2) hlo2
    have := intervalIntegral.norm_integral_le_of_norm_le hst (Eventually.of_forall hpt) hint
    rwa [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at this
  have hK : |strainK B ξ s t| ≤ 2 * ‖ξ s‖ * ‖ξ t‖ * (ζlo ^ 2)⁻¹ * ∫ τ in s..t,
      ‖Mat2.sym (B τ)‖ := by
    have h0 : 0 ≤ ‖ξ s‖ * ‖ξ t‖ := by positivity
    have h2 : 0 ≤ 2 * ‖ξ s‖ * ‖ξ t‖ := by positivity
    have habs : |strainK B ξ s t| = 2 * ‖ξ s‖ * ‖ξ t‖ *
        |∫ τ in s..t, symPart (B τ) (unitVec (ξ τ)) (Layer.perp (unitVec (ξ τ))) / ‖ξ τ‖ ^ 2| := by
      unfold strainK
      rw [abs_mul, abs_of_nonpos (by nlinarith)]
      ring
    rw [habs]
    calc 2 * ‖ξ s‖ * ‖ξ t‖ *
          |∫ τ in s..t, symPart (B τ) (unitVec (ξ τ)) (Layer.perp (unitVec (ξ τ))) / ‖ξ τ‖ ^ 2|
        ≤ 2 * ‖ξ s‖ * ‖ξ t‖ * ((ζlo ^ 2)⁻¹ * ∫ τ in s..t, ‖Mat2.sym (B τ)‖) :=
          mul_le_mul_of_nonneg_left hI h2
      _ = 2 * ‖ξ s‖ * ‖ξ t‖ * (ζlo ^ 2)⁻¹ * ∫ τ in s..t, ‖Mat2.sym (B τ)‖ := by ring
  exact ⟨h1.trans (by linarith), h2.trans (by linarith)⟩

/-- `‖A + Aᵀ‖ / 2 = ‖sym A‖`. -/
private theorem norm_add_transpose_div_two (A : Mat2) :
    ‖A + Mat2.transpose A‖ / 2 = ‖Mat2.sym A‖ := by
  rw [Mat2.sym, norm_smul, norm_inv, Real.norm_ofNat, inv_mul_eq_div]

/-- The integral of `‖D + Dᵀ‖ / 2` is the integral of `‖sym D‖`. -/
private theorem integral_norm_sym_eq (D : ℝ → Mat2) (a b : ℝ) :
    ∫ s in a..b, ‖D s + Mat2.transpose (D s)‖ / 2 = ∫ s in a..b, ‖Mat2.sym (D s)‖ := by
  simp_rw [norm_add_transpose_div_two]

/-- Propagator bound for a flow map from the identity: if `M' = D M` within `[t0, t1]` with
trace-free continuous `D`, and `cotrans M p` has length in `[ζlo, ζhi]` for a unit `p`, then `‖M t‖`
and `‖(cotrans M t)ᵀ‖` are at most `ζhi (1 + 2 ζlo⁻² ∫_{t0}^t ‖D + Dᵀ‖ / 2) + ζlo⁻¹`. -/
private theorem triangular_propagator (D : ℝ → Mat2) (M : ℝ → Mat2) (p : R2) (t0 t1 ζlo ζhi : ℝ)
    (hp : ‖p‖ = 1) (htr : ∀ t ∈ Icc t0 t1, Mat2.tr (D t) = 0) (hD : ContinuousOn D (Icc t0 t1))
    (hM : M t0 = ContinuousLinearMap.id ℝ R2 ∧
      ∀ t ∈ Icc t0 t1, HasDerivWithinAt M ((D t).comp (M t)) (Icc t0 t1) t)
    (hζ : ∀ t ∈ Icc t0 t1, ζlo ≤ ‖Mat2.cotrans (M t) p‖ ∧ ‖Mat2.cotrans (M t) p‖ ≤ ζhi)
    (hζlo : 0 < ζlo) :
    ∀ t ∈ Icc t0 t1,
      ‖M t‖ ≤ ζhi * (1 + 2 * ζlo⁻¹ ^ 2 * ∫ s in t0..t, ‖(D s + Mat2.transpose (D s))‖ / 2) + ζlo⁻¹ ∧
      ‖Mat2.transpose (Mat2.cotrans (M t))‖ ≤
        ζhi * (1 + 2 * ζlo⁻¹ ^ 2 * ∫ s in t0..t, ‖(D s + Mat2.transpose (D s))‖ / 2) + ζlo⁻¹ := by
  intro t ht
  obtain ⟨hM0, hMw⟩ := hM
  have hab : t0 ≤ t1 := ht.1.trans ht.2
  have ha : t0 ∈ Icc t0 t1 := left_mem_Icc.2 hab
  have hMc : ContinuousOn M (Icc t0 t1) := fun τ hτ ↦ (hMw τ hτ).continuousWithinAt
  have hMi : ∀ τ ∈ Ioo t0 t1, HasDerivAt M ((D τ).comp (M τ)) τ := fun τ hτ ↦
    (hMw τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  have hdet : ∀ τ ∈ Icc t0 t1, Mat2.det (M τ) = 1 := fun τ hτ ↦ by
    rw [det_const_of_traceFree hMc hMi (fun s hs ↦ htr s (Ioo_subset_Icc_self hs)) τ hτ, hM0,
      Mat2.det_id]
  obtain ⟨Φ, hΦ⟩ := linPropagator_exists D t0 t1 hD
  have hΦM : ∀ τ ∈ Icc t0 t1, Φ τ t0 = M τ :=
    linPropagator_unique_sol_aux D t0 t1 hD (fun τ ↦ Φ τ t0) M t0 ha (hΦ.eqn t0 ha) hMw
      (by rw [hΦ.init t0 ha, hM0])
  have hDt : ContinuousOn (fun s ↦ -(Mat2.transpose (D s))) (Icc t0 t1) :=
    (Mat2.continuous_transpose.comp_continuousOn hD).neg
  obtain ⟨Ψ, hΨ⟩ := linPropagator_exists (fun s ↦ -(Mat2.transpose (D s))) t0 t1 hDt
  set ξ : ℝ → R2 := fun τ ↦ Ψ τ t0 p with hξdef
  have hξw : ∀ τ ∈ Icc t0 t1,
      HasDerivWithinAt ξ (-(Mat2.transpose (D τ) (ξ τ))) (Icc t0 t1) τ := by
    intro τ hτ
    have h1 := (hΨ.eqn t0 ha τ hτ).clm_apply (hasDerivWithinAt_const τ (Icc t0 t1) p)
    simpa [hξdef] using h1
  have hξa : ξ t0 = p := by
    simp [hξdef, hΨ.init t0 ha]
  have hξc : ContinuousOn ξ (Icc t0 t1) := fun τ hτ ↦ (hξw τ hτ).continuousWithinAt
  have hξi : ∀ τ ∈ Ioo t0 t1, HasDerivAt ξ (-(Mat2.transpose (D τ) (ξ τ))) τ := fun τ hτ ↦
    (hξw τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  have hpair : ∀ τ ∈ Icc t0 t1, Mat2.transpose (M τ) (ξ τ) = p := by
    intro τ hτ
    apply ext_inner_right ℝ
    intro w
    rw [Mat2.transpose, ContinuousLinearMap.adjoint_inner_left,
      transpose_apply_transported_const hMc hξc hMi hξi w τ hτ, hξa, hM0,
      ContinuousLinearMap.id_apply]
  have hzeta : ∀ τ ∈ Icc t0 t1, Mat2.cotrans (M τ) p = ξ τ := by
    intro τ hτ
    have hd : Mat2.det (M τ) ≠ 0 := by rw [hdet τ hτ]; exact one_ne_zero
    have h1 := congrArg (fun T : Mat2 ↦ T (ξ τ)) (Mat2.cotrans_comp_transpose (M τ) hd)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_id',
      id_eq] at h1
    rwa [hpair τ hτ] at h1
  have hne : ∀ τ ∈ Icc t0 t1, ξ τ ≠ 0 := by
    intro τ hτ h0
    have h1 := (hζ τ hτ).1
    rw [hzeta τ hτ, h0, norm_zero] at h1
    linarith
  have hS : StrainSetting D Φ ξ t0 t1 :=
    { le := hab
      cont := hD
      traceless := fun τ hτ ↦ by rw [← Mat2.tr_eq_tr2]; exact htr τ hτ
      flow := hΦ
      dual := fun τ hτ ↦ hξw τ hτ
      ne := hne }
  have hlo' : ∀ τ ∈ Icc t0 t, ζlo ≤ ‖ξ τ‖ := fun τ hτ ↦ by
    rw [← hzeta τ ⟨hτ.1, hτ.2.trans ht.2⟩]
    exact (hζ τ ⟨hτ.1, hτ.2.trans ht.2⟩).1
  obtain ⟨hfw, -⟩ := opNorm_le_of_strainSetting hS ha ht ht.1 hζlo hlo'
  rw [hΦM t ht, hξa, hp, div_one, one_div, mul_one] at hfw
  set I := ∫ τ in t0..t, ‖Mat2.sym (D τ)‖
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg ht.1 fun τ _ ↦ norm_nonneg _
  have hxt : ‖ξ t‖ ≤ ζhi := by rw [← hzeta t ht]; exact (hζ t ht).2
  have hlt : ζlo ≤ ‖ξ t‖ := by rw [← hzeta t ht]; exact (hζ t ht).1
  have hinv : ‖ξ t‖⁻¹ ≤ ζlo⁻¹ := inv_anti₀ hζlo hlt
  have hmax : max ‖ξ t‖ ‖ξ t‖⁻¹ ≤ ζhi + ζlo⁻¹ :=
    max_le (by linarith [inv_pos.2 hζlo]) (by linarith [norm_nonneg (ξ t)])
  have hcI : 0 ≤ (ζlo ^ 2)⁻¹ * I := by positivity
  have hK : 2 * ‖ξ t‖ * (ζlo ^ 2)⁻¹ * I ≤ ζhi * (2 * (ζlo ^ 2)⁻¹ * I) := by nlinarith
  have hbound : ‖M t‖ ≤ ζhi * (1 + 2 * ζlo⁻¹ ^ 2 * I) + ζlo⁻¹ := by
    rw [inv_pow]
    linarith
  rw [integral_norm_sym_eq, Mat2.opNorm_transpose_cotrans_of_det_one (M t) (hdet t ht)]
  exact ⟨hbound, hbound⟩

/-- Propagator bound in the form the stage proofs use, from a derivative on the open interval: the
flow map has determinant one, `‖M‖`, `‖(cotrans M)ᵀ‖` and `‖cotrans M‖` agree, and
`‖M t‖ ≤ ζhi (1 + 2 ζlo⁻² ∫_{t0}^t ‖sym D‖) + ζlo⁻¹`. -/
theorem triangular_propagator_of_hasDerivAt {D M : ℝ → Mat2} {p : R2} {t0 t1 ζlo ζhi : ℝ}
    (hlo : 0 < ζlo) (hD : ContinuousOn D (Icc t0 t1)) (htr : ∀ t ∈ Icc t0 t1, Mat2.tr (D t) = 0)
    (hMc : ContinuousOn M (Icc t0 t1)) (hM : ∀ t ∈ Ioo t0 t1, HasDerivAt M ((D t).comp (M t)) t)
    (hM0 : M t0 = ContinuousLinearMap.id ℝ R2) (hp : ‖p‖ = 1)
    (hζ : ∀ t ∈ Icc t0 t1, ζlo ≤ ‖Mat2.cotrans (M t) p‖ ∧ ‖Mat2.cotrans (M t) p‖ ≤ ζhi) :
    ∀ t ∈ Icc t0 t1,
      Mat2.det (M t) = 1 ∧
      ‖M t‖ = ‖Mat2.transpose (Mat2.cotrans (M t))‖ ∧ ‖Mat2.cotrans (M t)‖ = ‖M t‖ ∧
      ‖M t‖ ≤ ζhi * (1 + 2 * (ζlo ^ 2)⁻¹ * ∫ s in t0..t, ‖Mat2.sym (D s)‖) + ζlo⁻¹ := by
  intro t ht
  have hdet : Mat2.det (M t) = 1 := by
    rw [det_const_of_traceFree hMc hM (fun s hs ↦ htr s (Ioo_subset_Icc_self hs)) t ht, hM0,
      Mat2.det_id]
  have hsol : SolvesOn (fun s (N : Mat2) ↦ (D s).comp N) univ t0 t1 M :=
    ⟨hMc, hM, fun _ _ ↦ mem_univ _⟩
  have hfield : ContinuousOn (fun q : ℝ × Mat2 ↦ (D q.1).comp q.2)
      (Icc t0 t1 ×ˢ (univ : Set Mat2)) :=
    (hD.comp continuousOn_fst fun q hq ↦ (mem_prod.1 hq).1).clm_comp continuousOn_snd
  have hMw := hsol.hasDerivWithinAt_Icc hfield
  obtain ⟨h1, -⟩ := triangular_propagator D M p t0 t1 ζlo ζhi hp htr hD ⟨hM0, hMw⟩ hζ hlo t ht
  rw [integral_norm_sym_eq, inv_pow] at h1
  exact ⟨hdet, (Mat2.opNorm_transpose_cotrans_of_det_one (M t) hdet).symm,
    Mat2.opNorm_cotrans_of_det_one (M t) hdet, h1⟩

/-- A solution of `M' = D M` on the open interval, continuous on the closed one with `D` continuous,
has the derivative `D M` within `[t₀, t₁]` at every point, endpoints included. -/
theorem hasDerivWithinAt_frame {D M : ℝ → Mat2} {t₀ t₁ : ℝ} (hD : ContinuousOn D (Icc t₀ t₁))
    (hMc : ContinuousOn M (Icc t₀ t₁)) (hM : ∀ τ ∈ Ioo t₀ t₁, HasDerivAt M ((D τ).comp (M τ)) τ) :
    ∀ τ ∈ Icc t₀ t₁, HasDerivWithinAt M ((D τ).comp (M τ)) (Icc t₀ t₁) τ := by
  have hsol : SolvesOn (fun τ (X : Mat2) ↦ (D τ).comp X) univ t₀ t₁ M :=
    ⟨hMc, hM, fun _ _ ↦ mem_univ _⟩
  have hv : ContinuousOn (fun q : ℝ × Mat2 ↦ (D q.1).comp q.2)
      (Icc t₀ t₁ ×ˢ (univ : Set Mat2)) := by
    have h1 : ContinuousOn (fun q : ℝ × Mat2 ↦ D q.1) (Icc t₀ t₁ ×ˢ (univ : Set Mat2)) :=
      hD.comp continuousOn_fst (fun q hq ↦ hq.1)
    exact h1.clm_comp continuousOn_snd
  exact hsol.hasDerivWithinAt_Icc hv

end ODE

end AffineCore
