/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeJetScaled
public import NavierStokes.Unforced.CertCell.ShapeJetReflect
public import PDE.Analysis.Scalar.Discrete
public import PDE.Analysis.Scalar.Sums

/-!
# Valid scaled jet data give valid jet data

The conditions on the jets of a cell system are stated for the stored, scaled coefficients, and the
theory of shape fields needs them for the plain jet coefficients that the conversion produces. The
main result is `Breakdown.CertCell.GivenShape.scaledJetDataHolds`: for every `S` with
`IsScaledJetData S`, the converted data satisfy `IsGivenJetData` (`ScaledJetDataHolds`). The parity
conditions need scales that are symmetric under the reflection of the mesh (`HasSymmetricScale`).
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` uses it.

## Motivation

The conditions on the jets of a cell system are stated for the stored, scaled
coefficients. The theory of shape fields needs them for the plain jet coefficients that
the conversion produces. This module proves that the conversion keeps every condition
(`ScaledJetDataHolds`). It serves the given field of the cell layer (question `unforced`).

## The idea

The conversion multiplies the coefficient table on both sides by the matrices `convert` of
the two axes. These matrices are real, map node rows to node rows and bubble rows to
bubble rows of the same cell, and do not change the axes; so the join classes, the reality
of the coefficients and the vanishing at the first node are kept. For the parity
conditions the scales must be symmetric under the reflection of the mesh
(`HasSymmetricScale`). Then the matrix satisfies
`convert (reflect e) (reflect e') · sign(e') = sign(e) · convert e e'`: for nodes because
the scale of the mirrored break is the same, for bubbles because the coefficient of `ξ^s`
in `symmetricJacobi α j` vanishes unless `s` and `j` have the same parity. Hence a
coefficient table that is fixed by reflection, with or without conjugation, stays fixed
after conversion.

## Main results

* **all** `Breakdown.CertCell.GivenShape.scaledJetDataHolds`: the proposition
  `ScaledJetDataHolds`. For every `S` with `IsScaledJetData S`, the converted data
  `S.toJets` satisfy `IsGivenJetData`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.scaled_jetClass`,
  `Breakdown.CertCell.GivenShape.Internal.scaled_vanishesAtStart`,
  `Breakdown.CertCell.GivenShape.Internal.scaled_realCoef`: the jet class, the vanishing at
  the first node and the reality of the coefficients pass from `H.coefValues` to `H.toJet`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.scaled_reflectFixed`,
  `Breakdown.CertCell.GivenShape.Internal.scaled_conjReflectFixed`: for a symmetric second
  base axis with symmetric scale, `IsReflectFixed odd` and `IsConjReflectFixed odd` pass
  from `H.coefValues` to `H.toJet`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.scaled_convert_reflect`: for a symmetric
  base axis with symmetric scale and degrees of freedom `e`, `e'` of the axis,
  `convert (reflectDof e) (reflectDof e') * dofSign e' = dofSign e * convert e e'`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.symmetricJacobi_coeff_parity`:
  `(-1)^j` times the coefficient of order `s` of `symmetricJacobi α j` equals `(-1)^s` times
  that coefficient.

There are 6 further public declarations.

## Relations

`Breakdown.CertCell.GivenShape.IsScaledJetData` and the conversion are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`, the statement in
`NavierStokes.Unforced.CertCell.ShapeJetScaled`. The module uses the lemmas on reflected
degrees of freedom of `NavierStokes.Unforced.CertCell.ShapeJetReflect`. The theorem is used
by `NavierStokes.Unforced.CertCell.CellLayerPartProofs`, where it is one field of
`Breakdown.CertCell.GivenShape.ScaledJetParts`.

## What stays open

Nothing: the statement holds for all valid scaled jet data. That the stored data of a cell
system are valid scaled jet data is part of the condition `given_shape`.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (cellCount)

namespace Internal

theorem symmetricJacobi_comp_neg (α j : ℕ) :
    (symmetricJacobi α j).comp (-Polynomial.X) = Polynomial.C ((-1) ^ j) * symmetricJacobi α j := by
  unfold symmetricJacobi
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sum_comp]
  conv_rhs => rw [← Finset.sum_range_reflect]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
  have h1 : i + k + 1 - 1 - i = k := by omega
  have h2 : i + k - i = k := by omega
  have h3 : i + k - k = i := by omega
  rw [h1, h2, h3]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.one_comp, Nat.cast_mul, map_mul, map_pow, map_neg, map_one]
  have e1 : (-Polynomial.X - 1 : Polynomial ℝ) = -(Polynomial.X + 1) := by ring
  have e2 : (-Polynomial.X + 1 : Polynomial ℝ) = -(Polynomial.X - 1) := by ring
  have e3 : (-(Polynomial.X + 1) : Polynomial ℝ) ^ k = (-1) ^ k * (Polynomial.X + 1) ^ k := neg_pow _ _
  have e4 : (-(Polynomial.X - 1) : Polynomial ℝ) ^ i = (-1) ^ i * (Polynomial.X - 1) ^ i := neg_pow _ _
  rw [e1, e2, e3, e4]
  ring

/-- `(-1)^j` times the coefficient of order `s` of `symmetricJacobi α j` equals `(-1)^s` times that
coefficient. -/
theorem symmetricJacobi_coeff_parity (α j s : ℕ) :
    (-1 : ℝ) ^ j * (symmetricJacobi α j).coeff s = (-1) ^ s * (symmetricJacobi α j).coeff s := by
  have h := congrArg (fun p : Polynomial ℝ => p.coeff s) (symmetricJacobi_comp_neg α j)
  simp only [coeff_comp_neg_X_real, Polynomial.coeff_C_mul] at h
  exact h.symm

theorem scaled_convert_conj (A : ScaledJetAxis) (d e : JetDof) :
    starRingEnd ℂ (A.convert d e) = A.convert d e := by
  cases d <;> cases e <;> simp only [ScaledJetAxis.convert] <;> (try split_ifs) <;>
    exact Complex.conj_ofReal _

theorem scale_getD_reflect (A : ScaledJetAxis) (hS : HasSymmetricScale A) (k : ℕ)
    (hk : k ≤ cellCount A.breaks) : A.scale.getD (cellCount A.breaks - k) 1 = A.scale.getD k 1 := by
  obtain ⟨hlen, hrev⟩ := hS
  unfold cellCount at hk ⊢
  rcases Nat.eq_zero_or_pos A.breaks.length with h0 | hpos
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [h0]
  · conv_lhs => rw [← hrev]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse, List.getD_eq_getElem _ _ (by omega)]
    congr 1
    omega

/-- For a scaled jet axis `A` with symmetric base axis and symmetric scale, `A.convert (reflectDof
e) (reflectDof e') * dofSign e' = dofSign e * A.convert e e'`. Here `e`, `e'` are degrees of freedom
of the base axis of `A`, `reflectDof` is that of the base axis, and the hypotheses are
`IsSymmetricAxis` for the base axis and `HasSymmetricScale A`. -/
theorem scaled_convert_reflect (A : ScaledJetAxis) (hB : IsSymmetricAxis A.base) (hS : HasSymmetricScale A)
    (e e' : JetDof) (he : e ∈ A.base.dofs) (he' : e' ∈ A.base.dofs) :
    A.convert (A.base.reflectDof e) (A.base.reflectDof e') * JetAxis.dofSign e' =
      JetAxis.dofSign e * A.convert e e' := by
  have hb : A.base.breaks = A.breaks := rfl
  rw [mem_dofs, hb] at he he'
  unfold IsSymmetricAxis at hB
  rw [hb] at hB
  rcases he with ⟨k, p, hk, hp, rfl⟩ | ⟨i, s, hi, hs, rfl⟩ <;>
    rcases he' with ⟨k', p', hk', hp', rfl⟩ | ⟨i', j, hi', hj, rfl⟩
  · simp only [JetAxis.reflectDof, ScaledJetAxis.convert, JetAxis.dofSign, hb]
    by_cases h : k = k' ∧ p = p'
    · obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, scale_getD_reflect A hS k hk]
      ring
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨by omega, h'.2⟩)]
      simp
  · simp [JetAxis.reflectDof, ScaledJetAxis.convert]
  · simp [JetAxis.reflectDof, ScaledJetAxis.convert]
  · simp only [JetAxis.reflectDof, ScaledJetAxis.convert, JetAxis.dofSign, hb]
    by_cases h : i = i'
    · subst h
      have hlen : i + 1 < A.breaks.length := by unfold cellCount at hi; omega
      have h0 : A.breaks.getD (cellCount A.breaks - 1 - i) 0 = -A.breaks.getD (i + 1) 0 := by
        rw [← getD_length_sub_of_reverse_map_neg A.breaks hB (i + 1) hlen]
        congr 1
        unfold cellCount
        omega
      have h1 : A.breaks.getD (cellCount A.breaks - 1 - i + 1) 0 = -A.breaks.getD i 0 := by
        rw [← getD_length_sub_of_reverse_map_neg A.breaks hB i (by omega)]
        congr 1
        unfold cellCount
        omega
      have hw : A.breaks.getD (cellCount A.breaks - 1 - i + 1) 0 - A.breaks.getD (cellCount A.breaks - 1 - i) 0 =
          A.breaks.getD (i + 1) 0 - A.breaks.getD i 0 := by
        rw [h0, h1]
        ring
      rw [ite_eq_left rfl, ite_eq_left rfl, hw]
      have hpar := symmetricJacobi_coeff_parity (2 * A.depth) j s
      have key : ∀ Y : ℝ, ((Y * (symmetricJacobi (2 * A.depth) j).coeff s : ℝ) : ℂ) * (-1) ^ j =
          (-1) ^ s * ((Y * (symmetricJacobi (2 * A.depth) j).coeff s : ℝ) : ℂ) := by
        intro Y
        have hr : (Y * (symmetricJacobi (2 * A.depth) j).coeff s) * (-1) ^ j =
            (-1) ^ s * (Y * (symmetricJacobi (2 * A.depth) j).coeff s) := by
          linear_combination Y * hpar
        exact_mod_cast hr
      exact key _
    · rw [ite_eq_right h, ite_eq_right (by omega)]
      simp

theorem sum_scaled_convert_reflect (A : ScaledJetAxis) (hB : IsSymmetricAxis A.base) (hS : HasSymmetricScale A)
    (c g : JetDof → ℂ) (τ : ℂ) (hfix : ∀ f ∈ A.base.dofs, c (A.base.reflectDof f) = τ * JetAxis.dofSign f * g f)
    (e : JetDof) (he : e ∈ A.base.dofs) :
    ∑ e' ∈ A.base.dofs, A.convert (A.base.reflectDof e) e' * c e' =
      τ * JetAxis.dofSign e * ∑ e' ∈ A.base.dofs, A.convert e e' * g e' := by
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_nbij' A.base.reflectDof A.base.reflectDof (fun f hf => reflectDof_mem _ _ hf)
    (fun f hf => reflectDof_mem _ _ hf) (fun f hf => reflectDof_reflectDof _ _ hf)
    (fun f hf => reflectDof_reflectDof _ _ hf) (fun f hf => ?_)
  rw [hfix f hf]
  have h := scaled_convert_reflect A hB hS e f he hf
  linear_combination (-(τ * g f)) * h

theorem scaled_toJet_coef (H : ScaledJetSpline) (d e : JetDof) :
    H.toJet.coef d e = ∑ d' ∈ H.tAxis.base.dofs, H.tAxis.convert d d' *
      ∑ e' ∈ H.xAxis.base.dofs, H.xAxis.convert e e' * H.coef d' e' := by
  simp only [ScaledJetSpline.toJet, Finset.mul_sum, mul_assoc]

theorem scaled_jetClass {a b : ℕ} (H : ScaledJetSpline) (h : IsJetClass a b H.coefValues) :
    IsJetClass a b H.toJet :=
  ⟨h.t_axis, h.x_axis, h.t_depth, h.x_depth⟩

theorem scaled_vanishesAtStart (H : ScaledJetSpline) (h : H.coefValues.VanishesAtStart) :
    H.toJet.VanishesAtStart := by
  intro e
  rw [scaled_toJet_coef]
  refine Finset.sum_eq_zero (fun d' _ => ?_)
  by_cases hd : d' = JetDof.node 0 0
  · subst hd
    have h' : ∀ e', H.coef (JetDof.node 0 0) e' = 0 := h
    simp [h']
  · have hc : H.tAxis.convert (JetDof.node 0 0) d' = 0 := by
      cases d' with
      | node k p =>
        simp only [ScaledJetAxis.convert]
        rw [ite_eq_right]
        rintro ⟨rfl, rfl⟩
        exact hd rfl
      | bubble i s => simp [ScaledJetAxis.convert]
    rw [hc, zero_mul]

theorem scaled_realCoef (H : ScaledJetSpline) (h : H.coefValues.HasRealCoef) : H.toJet.HasRealCoef := by
  intro d e
  have h' : ∀ d e, starRingEnd ℂ (H.coef d e) = H.coef d e := h
  rw [scaled_toJet_coef]
  simp only [map_sum, map_mul, scaled_convert_conj, h']

theorem scaled_reflectFixed (H : ScaledJetSpline) (odd : Bool) (hB : IsSymmetricAxis H.xAxis.base)
    (hS : HasSymmetricScale H.xAxis) (h : H.coefValues.IsReflectFixed odd) : H.toJet.IsReflectFixed odd := by
  intro d e he
  have hx : H.toJet.xAxis = H.xAxis.base := rfl
  rw [hx] at he ⊢
  rw [scaled_toJet_coef, scaled_toJet_coef, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d' _ => ?_)
  rw [sum_scaled_convert_reflect H.xAxis hB hS (H.coef d') (H.coef d') _ (fun f hf => h d' f hf) e he]
  ring

theorem scaled_conjReflectFixed (H : ScaledJetSpline) (odd : Bool) (hB : IsSymmetricAxis H.xAxis.base)
    (hS : HasSymmetricScale H.xAxis) (h : H.coefValues.IsConjReflectFixed odd) :
    H.toJet.IsConjReflectFixed odd := by
  intro d e he
  have hx : H.toJet.xAxis = H.xAxis.base := rfl
  rw [hx] at he ⊢
  rw [scaled_toJet_coef, scaled_toJet_coef, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d' _ => ?_)
  simp only [map_mul, map_sum, scaled_convert_conj]
  rw [sum_scaled_convert_reflect H.xAxis hB hS (H.coef d') (fun f => starRingEnd ℂ (H.coef d' f)) _
    (fun f hf => h d' f hf) e he]
  ring

end Internal

open Internal in
/-- Valid scaled jet data give valid jet data after conversion. For every scaled jet data `S` with
`IsScaledJetData S`, the converted data satisfy `IsGivenJetData`. The proof takes each condition
from the stored coefficient tables and carries it through the conversion: the jet classes by
`scaled_jetClass`, the vanishing at the first node by `scaled_vanishesAtStart`, the reality by
`scaled_realCoef`, and the two parity conditions by `scaled_reflectFixed` and
`scaled_conjReflectFixed`, which use the symmetric scales. -/
theorem scaledJetDataHolds : ScaledJetDataHolds := by
  intro S hS
  have hT := hS.valueSets
  exact
    { one_per_orbit := hT.one_per_orbit
      radial_class := fun κ hκ h0 => scaled_jetClass _ (hT.radial_class κ hκ h0)
      polar_class := fun κ hκ h0 => scaled_jetClass _ (hT.polar_class κ hκ h0)
      stream_class := fun κ hκ h0 => scaled_jetClass _ (hT.stream_class κ hκ h0)
      swirl_class := fun κ hκ h0 => scaled_jetClass _ (hT.swirl_class κ hκ h0)
      lowOrder_ge := hT.lowOrder_ge
      highOrder_pos := hT.highOrder_pos
      typeTwo_symmetric := hT.typeTwo_symmetric
      typeTwo_odd := fun κ hκ h0 =>
        ⟨scaled_reflectFixed _ _ (hT.typeTwo_symmetric κ hκ h0).1 (hS.typeTwo_scales κ hκ h0).1
            (hT.typeTwo_odd κ hκ h0).1,
          scaled_reflectFixed _ _ (hT.typeTwo_symmetric κ hκ h0).2 (hS.typeTwo_scales κ hκ h0).2
            (hT.typeTwo_odd κ hκ h0).2⟩
      typeTwo_start := fun κ hκ h0 =>
        ⟨scaled_vanishesAtStart _ (hT.typeTwo_start κ hκ h0).1, scaled_vanishesAtStart _ (hT.typeTwo_start κ hκ h0).2⟩
      self_conj := fun κ hκ h =>
        ⟨scaled_realCoef _ (hT.self_conj κ hκ h).1, scaled_realCoef _ (hT.self_conj κ hκ h).2.1,
          (hT.self_conj κ hκ h).2.2⟩
      self_conj_flip := fun κ hκ h0 h =>
        ⟨(hT.self_conj_flip κ hκ h0 h).1, (hT.self_conj_flip κ hκ h0 h).2.1,
          scaled_conjReflectFixed _ _ (hT.self_conj_flip κ hκ h0 h).1 (hS.self_conj_flip_scales κ hκ h0 h).1
            (hT.self_conj_flip κ hκ h0 h).2.2.1,
          scaled_conjReflectFixed _ _ (hT.self_conj_flip κ hκ h0 h).2.1 (hS.self_conj_flip_scales κ hκ h0 h).2
            (hT.self_conj_flip κ hκ h0 h).2.2.2⟩ }

end GivenShape

end CertCell

end Breakdown
