/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalFieldDefs
public import NavierStokes.Unforced.FracCell.RelTurn
public import NavierStokes.Unforced.FracCell.RelRadialSide
public import NavierStokes.Unforced.FracCell.RelHeightSide
import PDE.Analysis.Scalar.Sums

/-!
# The turn relations and the height side relations of a cell layout for a local field

The turn relations tie the angular column of the gradient to the velocity, and the height side
relations tie the moments on the faces `z = const` to the coefficients.
`Breakdown.CertCell.LocalField.localRelTurn_of` and
`Breakdown.CertCell.LocalField.localRelHeightSide_of` derive these two families of relations of a
cell layout from statements about a local field. The first needs `LocalModeIntegrableStatement` and
`LocalAngularModeStatement`, the second `LocalHeightModeIbpStatement` and
`LocalModeIntegrableStatement`; `NavierStokes.Unforced.CertCell.LocalRelations` supplies them.

## Motivation

Two of the ten families of relations of a cell layout remain: the turn relations, which tie
the angular column of the gradient to the velocity, and the height side relations, which tie
the moments on the faces `z = const` to the coefficients. This module proves them for fields
without the class symmetry. It serves the cell calculus of the cell layer
(question `unforced`).

## The idea

The angular identity gives `r G_{a1}` as `i n m v_a` plus or minus another component of the
mode of `v`. In coefficients the factor `r` becomes a matrix: for `j + 1 ≤ Q` the product
`r P_j(r)` is a combination of the basis polynomials `P_i`, `i ≤ Q`, with coefficients
`∫ w r P_i P_j`, where `w` is the line weight. So the sum of these integrals times the
coefficients of `G_{a1}` equals the coefficient of `r G_{a1}`, which is the turn row applied
to the velocity coefficients. For the height side relation, integrate
`w v_a s(r) φ'(z) + w G_{a2} s(r) φ(z)` over the box for a `φ` that vanishes on both height
faces: the integral is zero. For a general power of `z` the difference from such a `φ` is
affine in `z` and produces the two face moments.

## Main results

* **all** `Breakdown.CertCell.LocalField.localRelTurn_of`: the proposition
  `LocalRelTurnStatement` follows from `LocalModeIntegrableStatement` and
  `LocalAngularModeStatement`.
* **all** `Breakdown.CertCell.LocalField.localRelHeightSide_of`: the proposition
  `LocalRelHeightSideStatement` follows from `LocalHeightModeIbpStatement` and
  `LocalModeIntegrableStatement`.
* **all** `Breakdown.CertCell.LocalField.localHeightParts_of`: the proposition
  `LocalSideHeightPartsStatement` follows from the same two statements: integrability of the
  weighted modes on a cell box and the vanishing integral described above.
* **all** `Breakdown.CertCell.LocalField.Internal.height_side_of_parts`: the height side
  relations from `LocalSideHeightPartsStatement`.

## Relations

The statements are defined in `NavierStokes.Unforced.CertCell.LocalFieldDefs`. The proofs use
the internal lemmas of `NavierStokes.Unforced.FracCell.RelTurn`,
`NavierStokes.Unforced.FracCell.RelRadialSide` and `NavierStokes.Unforced.FracCell.RelHeightSide`.
The turn relations use `Breakdown.CellCert.CellFormula.coef_shift` of the first of them.
`NavierStokes.Unforced.CertCell.LocalRelations` supplies the hypotheses and collects the
results.

## What stays open

The results are implications between statements about a local field. Their hypotheses are
proved in `NavierStokes.Unforced.CertCell.LocalModeWeak` and
`NavierStokes.Unforced.CertCell.LocalModeIntegrable`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CertCell.LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula

open CellCert.CellFormula.RadialSide.Internal in
/-- `LocalModeIntegrableStatement` and `LocalAngularModeStatement` imply `LocalRelTurnStatement`.
The conclusion says: for a cell layout `L` and a locally admissible field `x`, every turn relation
row of `L` vanishes on the true data `L.trueData x`. The hypotheses are the integrability on a cell
box of the modes of `v` and `G` with the line weight, and the angular identity that gives `r G_{a1}`
from the modes of `v`. -/
theorem localRelTurn_of (hI : LocalModeIntegrableStatement) (hA : LocalAngularModeStatement) :
    LocalRelTurnStatement := by
  intro k N c K S B L hL x hx ρ
  obtain ⟨n, a, j, l⟩ := ρ
  have hsec : IsLocalSecondOrderField x.1 x.2.1 x.2.2.1 := hx.1
  have hK : IsCellBox L.box := hL.box_eq ▸ hL.box_valid
  have hB : IsCellBases L.box L.bases := by
    rw [hL.box_eq, hL.bases_eq]
    exact hL.bases_valid
  have hj : (j : ℕ) + 1 ≤ L.degCoef := j.2
  have hj' : (j : ℕ) ∈ Finset.range L.degCoef := Finset.mem_range.mpr j.2
  have hl' : (l : ℕ) < L.degCoef := l.2
  have hl : (l : ℕ) < L.degCoef + 1 := by omega
  simp only [CellLayout.relationRow, Sum.elim_inl, Sum.elim_inr]
  rw [sum_pi_sub_mul, sum_pi_finsetSum_mul, sub_eq_zero]
  simp_rw [sum_pi_smul_mul]
  rw [Finset.sum_congr rfl (fun i hi => by rw [pair_strain L x n a 1 i l hi hl])]
  simp only [CellLayout.radialShift, CellLayout.radialInt]
  have hI' := hI L.order x.1 x.2.1 x.2.2.1 hsec L.box hK n
  have hA' := hA L.order x.1 x.2.1 x.2.2.1 hsec n
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  · rw [Breakdown.CellCert.CellFormula.coef_shift L.box hK L.bases hB L.degCoef j l hj (L.gradModeOf n x 0 1)
      (fun p => ((azimuth L.order n : ℂ) * Complex.I) * L.velMode n x 0 p + (-1) * L.velMode n x 1 p)
      ((hI' 0).2 1) ?_]
    · rw [Breakdown.CellCert.CellFormula.coef_lin L.box L.bases j l _ _ (L.velMode n x 0) (L.velMode n x 1) (hI' 0).1 (hI' 1).1]
      simp only [CellLayout.turnRow, ite_true]
      rw [sum_pi_sub_mul, sum_pi_smul_mul, pair_velocity L x n 0 j l hj' hl', pair_velocity L x n 1 j l hj' hl']
      ring
    · filter_upwards [hA'] with p hp hr
      simp only [CellLayout.velMode, CellLayout.gradModeOf]
      rw [(hp hr).1]
      ring
  · rw [Breakdown.CellCert.CellFormula.coef_shift L.box hK L.bases hB L.degCoef j l hj (L.gradModeOf n x 1 1)
      (fun p => ((azimuth L.order n : ℂ) * Complex.I) * L.velMode n x 1 p + 1 * L.velMode n x 0 p)
      ((hI' 1).2 1) ?_]
    · rw [Breakdown.CellCert.CellFormula.coef_lin L.box L.bases j l _ _ (L.velMode n x 1) (L.velMode n x 0) (hI' 1).1 (hI' 0).1]
      simp only [CellLayout.turnRow, show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
      rw [Breakdown.CellCert.CellFormula.pair_add, sum_pi_smul_mul, pair_velocity L x n 1 j l hj' hl', pair_velocity L x n 0 j l hj' hl']
      simp
    · filter_upwards [hA'] with p hp hr
      simp only [CellLayout.velMode, CellLayout.gradModeOf]
      rw [(hp hr).2.1]
      ring
  · rw [Breakdown.CellCert.CellFormula.coef_shift L.box hK L.bases hB L.degCoef j l hj (L.gradModeOf n x 2 1)
      (fun p => ((azimuth L.order n : ℂ) * Complex.I) * L.velMode n x 2 p + 0 * L.velMode n x 0 p)
      ((hI' 2).2 1) ?_]
    · rw [Breakdown.CellCert.CellFormula.coef_lin L.box L.bases j l _ _ (L.velMode n x 2) (L.velMode n x 0) (hI' 2).1 (hI' 0).1]
      simp only [CellLayout.turnRow, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false]
      rw [sum_pi_smul_mul, pair_velocity L x n 2 j l hj' hl']
      simp
    · filter_upwards [hA'] with p hp hr
      simp only [CellLayout.velMode, CellLayout.gradModeOf]
      rw [(hp hr).2.2]
      ring

open CellCert.CellFormula.RelHeightSideInternal in
/-- `LocalHeightModeIbpStatement` and `LocalModeIntegrableStatement` imply
`LocalSideHeightPartsStatement`. The conclusion says: for a locally admissible field, a layout `L`
with `L.order = c.order` and a valid cell box `K`, the modes `v_a = L.velMode n x a` and
`G_{a2} = L.gradModeOf n x a 2` times the line weight `w` are integrable on the rectangle of `K`.
Moreover `∫_K (w v_a s(r) φ'(z) + w G_{a2} s(r) φ(z)) = 0` for continuous `s` and every `φ` with
continuous derivative `φ'` that vanishes on both height faces. -/
theorem localHeightParts_of (hIbp : LocalHeightModeIbpStatement) (hI : LocalModeIntegrableStatement) :
    LocalSideHeightPartsStatement := by
  intro k N c x hx L hord K hK n a
  have hsec := hx.1
  have hIv := (hI c.order x.1 x.2.1 x.2.2.1 hsec K hK n a).1
  obtain ⟨hIg, hparts⟩ := hIbp c.order n x.1 x.2.1 x.2.2.1 hsec K hK a
  have e1 : (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * L.velMode n x a p) =
      fun p => (K.lineWeight p.1 : ℂ) * modeVec c.order n x.1 p.1 p.2 a := by
    funext p
    simp only [CellLayout.velMode, hord]
  have e2 : (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * L.gradModeOf n x a 2 p) =
      fun p => (K.lineWeight p.1 : ℂ) * gradMode c.order n x.2.1 a 2 p := by
    funext p
    simp only [CellLayout.gradModeOf, hord]
  refine ⟨e1 ▸ hIv, e2 ▸ hIg, ?_⟩
  intro s φ φ' hs hφ' hd h1 h2
  have hdφ : deriv φ = φ' := funext fun z => (hd z).deriv
  have hcd : ContDiff ℝ 1 φ :=
    contDiff_one_iff_deriv.mpr ⟨fun z => (hd z).differentiableAt, hdφ ▸ hφ'⟩
  have e := hparts s φ hs hcd h1 h2
  rw [hdφ] at e
  have i1 : IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * modeVec c.order n x.1 p.1 p.2 a *
      ((s p.1 * φ' p.2 : ℝ) : ℂ)) K.rect :=
    CellCert.CellAnalysis.psi_int hIv (by fun_prop)
  have i2 : IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * gradMode c.order n x.2.1 a 2 p *
      ((s p.1 * φ p.2 : ℝ) : ℂ)) K.rect :=
    CellCert.CellAnalysis.psi_int hIg (by fun_prop)
  simp only [CellLayout.velMode, CellLayout.gradModeOf, hord]
  rw [integral_add i1 i2, e]
  ring

namespace Internal

open CellCert.CellFormula.RelHeightSideInternal in
/-- If `LocalSideHeightPartsStatement` holds, the height side relations of a cell layout hold for a
locally admissible tuple. A relation ties the data of a velocity mode on the two faces `z = const`
to its coefficients and to those of the gradient mode `G_{a2}`, for a power `z^m`. The proof writes
the two face data as strip integrals by `strip_top` and `strip_bottom`, expands `z^m` and its
derivative in the basis polynomials, subtracts from `z^m` the affine function with the same values
at `z₁` and `z₂`, and applies the vanishing integral of `LocalSideHeightPartsStatement` to the
difference. -/
theorem height_side_of_parts (hP : LocalSideHeightPartsStatement) : LocalRelHeightSideStatement := by
  -- Setup: the index `⟨n, a, j, m⟩` of the relation. The hypothesis `hP` gives the integrability
  -- `hFi`, `hGi` and the vanishing integral `hby`.
  intro k N c K S B L hL x hx ρ
  obtain ⟨n, a, j, m⟩ := ρ
  have hK : IsCellBox L.box := by rw [hL.box_eq]; exact hL.box_valid
  have hB : IsCellBases L.box L.bases := by rw [hL.box_eq, hL.bases_eq]; exact hL.bases_valid
  have hQ1 : 1 ≤ L.degCoef := by have := hL.degSide_pos; have := hL.degSide_le; omega
  obtain ⟨hFi, hGi, hby⟩ := hP c x hx L hL.order_eq L.box hK n a
  have hz : L.box.z₁ < L.box.z₂ := hK.z_order.2
  have hh : L.box.z₂ - L.box.z₁ ≠ 0 := sub_ne_zero.mpr hz.ne'
  have hRc : Continuous (L.bases.radialPoly (j : ℕ)) := CellCert.CellAnalysis.radialPoly_continuous _ _
  -- The two face moments of the relation become pairings over `L.box` (`strip_top`,
  -- `strip_bottom`), and the other terms sums of coefficients.
  simp only [CellLayout.relationRow, Sum.elim_inr, Sum.elim_inl, pair_sub, pair_smul, pair_sum]
  rw [CellCert.CellFormula.pair_extra L x n 3 a j (by omega), CellCert.CellFormula.pair_extra L x n 2 a j (by omega), sum_vel L x n a j j.2,
    sum_strain L x n a j (by omega), extra_three, extra_two,
    strip_top L.box hz _ _ _ hRc hFi hGi, strip_bottom L.box hz _ _ _ hRc hFi hGi]
  have hlead := hB.height_leading
  obtain ⟨D, hD⟩ : ∃ D, L.degCoef = D + 1 := ⟨L.degCoef - 1, by omega⟩
  have hm : (m : ℕ) ≤ L.degCoef := Nat.lt_succ_iff.mp m.2
  -- The expansion of `z ^ m` in the height polynomials `L.bases.heightPoly l` sums to `z ^ m`
  -- (`hexpB`), and the same holds for its derivative (`hexpA`).
  have hexpB : ∀ z, ∑ l ∈ Finset.range (L.degCoef + 1),
      L.heightInt (fun z => z ^ (m : ℕ) * L.bases.heightPoly l z) * L.bases.heightPoly l z = z ^ (m : ℕ) :=
    (proj_span L.box L.bases hB L.degCoef _ (pow_mem L.bases hlead m L.degCoef hm)).2
  have hexpA : ∀ z, ∑ l ∈ Finset.range L.degCoef,
      L.heightInt (fun z => deriv (fun z => z ^ (m : ℕ)) z * L.bases.heightPoly l z) * L.bases.heightPoly l z =
        deriv (fun z => z ^ (m : ℕ)) z := by
    intro z
    have hmem : (fun z : ℝ => deriv (fun z : ℝ => z ^ (m : ℕ)) z) ∈
        Submodule.span ℝ {g | ∃ l ≤ D, g = L.bases.heightPoly l} := by
      rw [deriv_pow_eq]
      exact Submodule.smul_mem _ _ (pow_mem L.bases hlead _ D (by omega))
    have := (proj_span L.box L.bases hB D _ hmem).2 z
    have hr : Finset.range L.degCoef = Finset.range (D + 1) := by rw [hD]
    rw [hr]
    exact this
  have hdc : Continuous (fun z : ℝ => deriv (fun z : ℝ => z ^ (m : ℕ)) z) := by
    rw [deriv_pow_eq]
    exact continuous_const.smul (continuous_pow _)
  -- The two sums over `l` are pairings of the weighted modes with `L.bases.radialPoly j` times the
  -- derivative of `z ^ m` (`hA`) and times `z ^ m` (`hBs`).
  have hA : ∑ l ∈ Finset.range L.degCoef,
      ((L.heightInt (fun z => deriv (fun z => z ^ (m : ℕ)) z * L.bases.heightPoly l z) : ℝ) : ℂ) *
        L.bases.coef L.box (L.velMode n x a) j l =
      CellCert.CellAnalysis.rectPairing L.box (fun p => (L.box.lineWeight p.1 : ℂ) * L.velMode n x a p)
        (fun p => L.bases.radialPoly j p.1 * deriv (fun z => z ^ (m : ℕ)) p.2) := by
    refine (Finset.sum_congr rfl (fun l _ => (CellCert.CellAnalysis.rectPairing_smul L.box (fun p => (L.box.lineWeight p.1 : ℂ) * L.velMode n x a p)
      (L.heightInt (fun z => deriv (fun z => z ^ (m : ℕ)) z * L.bases.heightPoly l z))
      (fun p => L.bases.radialPoly j p.1 * L.bases.heightPoly l p.2)).symm)).trans ?_
    rw [← J_sum hFi (Finset.range L.degCoef)
      (fun l p => L.heightInt (fun z => deriv (fun z => z ^ (m : ℕ)) z * L.bases.heightPoly l z) *
        (L.bases.radialPoly j p.1 * L.bases.heightPoly l p.2))
      (fun l => continuous_const.mul ((hRc.comp continuous_fst).mul ((CellCert.CellAnalysis.heightPoly_continuous _ l).comp continuous_snd)))]
    congr 1
    funext p
    rw [← hexpA p.2, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  have hBs : ∑ l ∈ Finset.range (L.degCoef + 1),
      ((L.heightInt (fun z => z ^ (m : ℕ) * L.bases.heightPoly l z) : ℝ) : ℂ) *
        L.bases.coef L.box (L.gradModeOf n x a 2) j l =
      CellCert.CellAnalysis.rectPairing L.box (fun p => (L.box.lineWeight p.1 : ℂ) * L.gradModeOf n x a 2 p)
        (fun p => L.bases.radialPoly j p.1 * p.2 ^ (m : ℕ)) := by
    refine (Finset.sum_congr rfl (fun l _ => (CellCert.CellAnalysis.rectPairing_smul L.box (fun p => (L.box.lineWeight p.1 : ℂ) * L.gradModeOf n x a 2 p)
      (L.heightInt (fun z => z ^ (m : ℕ) * L.bases.heightPoly l z))
      (fun p => L.bases.radialPoly j p.1 * L.bases.heightPoly l p.2)).symm)).trans ?_
    rw [← J_sum hGi (Finset.range (L.degCoef + 1))
      (fun l p => L.heightInt (fun z => z ^ (m : ℕ) * L.bases.heightPoly l z) *
        (L.bases.radialPoly j p.1 * L.bases.heightPoly l p.2))
      (fun l => continuous_const.mul ((hRc.comp continuous_fst).mul ((CellCert.CellAnalysis.heightPoly_continuous _ l).comp continuous_snd)))]
    congr 1
    funext p
    rw [← hexpB p.2, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  rw [hA, hBs]
  -- Subtract from `z ^ m` the affine function with the same values at `L.box.z₁` and `L.box.z₂`.
  -- The difference vanishes at both ends (`hφ1`, `hφ2`).
  have hφd : ∀ z : ℝ, HasDerivAt (fun z : ℝ => z ^ (m : ℕ) -
      ((L.box.z₂ ^ (m : ℕ) - L.box.z₁ ^ (m : ℕ)) / (L.box.z₂ - L.box.z₁) * z +
        (L.box.z₁ ^ (m : ℕ) * L.box.z₂ - L.box.z₂ ^ (m : ℕ) * L.box.z₁) / (L.box.z₂ - L.box.z₁)))
      (deriv (fun z : ℝ => z ^ (m : ℕ)) z - (L.box.z₂ ^ (m : ℕ) - L.box.z₁ ^ (m : ℕ)) / (L.box.z₂ - L.box.z₁)) z := by
    intro z
    rw [(hasDerivAt_pow (m : ℕ) z).deriv]
    have := (hasDerivAt_pow (m : ℕ) z).sub (((hasDerivAt_id' (x := z)).const_mul
      ((L.box.z₂ ^ (m : ℕ) - L.box.z₁ ^ (m : ℕ)) / (L.box.z₂ - L.box.z₁))).add_const
      ((L.box.z₁ ^ (m : ℕ) * L.box.z₂ - L.box.z₂ ^ (m : ℕ) * L.box.z₁) / (L.box.z₂ - L.box.z₁)))
    exact this.congr_deriv (by ring)
  have hφ1 : L.box.z₁ ^ (m : ℕ) -
      ((L.box.z₂ ^ (m : ℕ) - L.box.z₁ ^ (m : ℕ)) / (L.box.z₂ - L.box.z₁) * L.box.z₁ +
        (L.box.z₁ ^ (m : ℕ) * L.box.z₂ - L.box.z₂ ^ (m : ℕ) * L.box.z₁) / (L.box.z₂ - L.box.z₁)) = 0 := by
    field_simp
    ring
  have hφ2 : L.box.z₂ ^ (m : ℕ) -
      ((L.box.z₂ ^ (m : ℕ) - L.box.z₁ ^ (m : ℕ)) / (L.box.z₂ - L.box.z₁) * L.box.z₂ +
        (L.box.z₁ ^ (m : ℕ) * L.box.z₂ - L.box.z₂ ^ (m : ℕ) * L.box.z₁) / (L.box.z₂ - L.box.z₁)) = 0 := by
    field_simp
    ring
  -- The vanishing integral `hby` applies to this difference (`key`), and `key'` states it as a sum
  -- of two pairings that is zero.
  have key := hby (L.bases.radialPoly j) _ _ hRc (hdc.sub continuous_const) hφd hφ1 hφ2
  have key' : CellCert.CellAnalysis.rectPairing L.box (fun p => (L.box.lineWeight p.1 : ℂ) * L.velMode n x a p)
      (fun p => L.bases.radialPoly j p.1 * (deriv (fun z : ℝ => z ^ (m : ℕ)) p.2 -
        (L.box.z₂ ^ (m : ℕ) - L.box.z₁ ^ (m : ℕ)) / (L.box.z₂ - L.box.z₁)))
      + CellCert.CellAnalysis.rectPairing L.box (fun p => (L.box.lineWeight p.1 : ℂ) * L.gradModeOf n x a 2 p)
      (fun p => L.bases.radialPoly j p.1 * (p.2 ^ (m : ℕ) -
        ((L.box.z₂ ^ (m : ℕ) - L.box.z₁ ^ (m : ℕ)) / (L.box.z₂ - L.box.z₁) * p.2 +
          (L.box.z₁ ^ (m : ℕ) * L.box.z₂ - L.box.z₂ ^ (m : ℕ) * L.box.z₁) / (L.box.z₂ - L.box.z₁)))) = 0 := by
    unfold CellCert.CellAnalysis.rectPairing
    rw [← integral_add (CellCert.CellAnalysis.psi_int hFi (by fun_prop)) (CellCert.CellAnalysis.psi_int hGi (by fun_prop))]
    exact key
  -- By linearity in the test function, `lF` and `lG` split the two pairings of `key'` into the
  -- pairings of the relation.
  have lF : CellCert.CellAnalysis.rectPairing L.box (fun p => (L.box.lineWeight p.1 : ℂ) * L.velMode n x a p)
      (fun p => L.bases.radialPoly j p.1 * (deriv (fun z : ℝ => z ^ (m : ℕ)) p.2 -
        (L.box.z₂ ^ (m : ℕ) - L.box.z₁ ^ (m : ℕ)) / (L.box.z₂ - L.box.z₁))) =
      ((1 : ℝ) : ℂ) * CellCert.CellAnalysis.rectPairing L.box (fun p => (L.box.lineWeight p.1 : ℂ) * L.velMode n x a p)
        (fun p => L.bases.radialPoly j p.1 * deriv (fun z => z ^ (m : ℕ)) p.2)
      + ((-(L.box.z₂ ^ (m : ℕ) - L.box.z₁ ^ (m : ℕ)) : ℝ) : ℂ) *
        CellCert.CellAnalysis.rectPairing L.box (fun p => (L.box.lineWeight p.1 : ℂ) * L.velMode n x a p)
          (fun p => L.bases.radialPoly j p.1 / (L.box.z₂ - L.box.z₁)) := by
    rw [← J_lin hFi (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    ring
  have lG : CellCert.CellAnalysis.rectPairing L.box (fun p => (L.box.lineWeight p.1 : ℂ) * L.gradModeOf n x a 2 p)
      (fun p => L.bases.radialPoly j p.1 * (p.2 ^ (m : ℕ) -
        ((L.box.z₂ ^ (m : ℕ) - L.box.z₁ ^ (m : ℕ)) / (L.box.z₂ - L.box.z₁) * p.2 +
          (L.box.z₁ ^ (m : ℕ) * L.box.z₂ - L.box.z₂ ^ (m : ℕ) * L.box.z₁) / (L.box.z₂ - L.box.z₁)))) =
      ((1 : ℝ) : ℂ) * CellCert.CellAnalysis.rectPairing L.box (fun p => (L.box.lineWeight p.1 : ℂ) * L.gradModeOf n x a 2 p)
        (fun p => L.bases.radialPoly j p.1 * p.2 ^ (m : ℕ))
      + ((-(L.box.z₂ ^ (m : ℕ)) : ℝ) : ℂ) * CellCert.CellAnalysis.rectPairing L.box (fun p => (L.box.lineWeight p.1 : ℂ) * L.gradModeOf n x a 2 p)
          (fun p => L.bases.radialPoly j p.1 * (p.2 - L.box.z₁) / (L.box.z₂ - L.box.z₁))
      + ((L.box.z₁ ^ (m : ℕ) : ℝ) : ℂ) * CellCert.CellAnalysis.rectPairing L.box (fun p => (L.box.lineWeight p.1 : ℂ) * L.gradModeOf n x a 2 p)
          (fun p => L.bases.radialPoly j p.1 * (p.2 - L.box.z₂) / (L.box.z₂ - L.box.z₁)) := by
    rw [← J_lin3 hGi (by fun_prop) (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    field_simp
    ring
  -- The relation is a linear combination of `key'`, `lF` and `lG`.
  push_cast at lF lG ⊢
  linear_combination (-1 : ℂ) * key' + lF + lG

end Internal

/-- The height side relations of a cell layout hold for a locally admissible tuple, given two
statements. The hypotheses are `LocalHeightModeIbpStatement` and `LocalModeIntegrableStatement`. The
proof is `height_side_of_parts` applied to `localHeightParts_of hIbp hI`. -/
theorem localRelHeightSide_of (hIbp : LocalHeightModeIbpStatement) (hI : LocalModeIntegrableStatement) :
    LocalRelHeightSideStatement :=
  Internal.height_side_of_parts (localHeightParts_of hIbp hI)

end Breakdown.CertCell.LocalField
