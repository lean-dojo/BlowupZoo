/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.StFormulaProof
public import NavierStokes.Unforced.FracCell.CellDataDefsLemmas
public import PDE.Analysis.Scalar.Sums

/-!
# The low parts of the resolved modes are rebuilt from the augmented vector

## Motivation

The augmented vector of a cell lists the basis coefficients of the low parts of the resolved
modes. The near part and the row pairings of the cell form are defined from the low parts
themselves, as functions on the rectangle. Do the coefficients determine the low parts at
every point? This module proves it. It serves the analogue with fractional dissipation, in
the cell calculus; the cell layer of the unforced equations also reaches it
(question `unforced`).

## The idea

The low part of a mode is its projection on the polynomials of bounded degree, and by its
definition the projection is always a polynomial of that degree, also when no orthogonal
projection exists (then it is zero). A polynomial of degree at most `d ≤ Q` in each variable
is, at every point, the sum of its coefficients in the orthonormal basis times the basis
functions: every monomial is a combination of basis functions, and the coefficient of a
combination is read off by orthonormality. The low coefficient of the field is the basis
coefficient of the low part. In the sum over the low support that defines the rebuilt
field, only the indices with the right mode and components contribute.

## Main results

* **all** `Breakdown.CellCert.CellFormula.synthesis`: the proposition `SynthesisStatement`:
  for a cell box with cell bases, an admissible field, every `ζ`, every resolved mode `n` and
  every point `p` of the rectangle, the low strain of the mode at `p` is the strain rebuilt
  from the augmented vector, and the low velocity is the rebuilt velocity.
* **general lemma** `Breakdown.CellCert.CellFormula.FormulaSynthesis.Internal.expand`: a polynomial
  `P` of degree at most `d ≤ Q` in each variable equals
  `∑_{j, l ≤ Q} B.coef K P j l · ρ_j(r) η_l(z)` at every point.
* **general lemma** `Breakdown.CellCert.CellFormula.FormulaSynthesis.Internal.poly_expand`,
  `Breakdown.CellCert.CellFormula.FormulaSynthesis.Internal.coef_comb`: such a polynomial is
  a combination of basis functions, and the basis coefficient of a combination is its
  coefficient.
* **general lemma** `Breakdown.CellCert.CellFormula.FormulaSynthesis.Internal.basis_orth`: the basis
  functions are orthonormal on the rectangle for the line weight.
* **general lemma** `Breakdown.CellCert.CellFormula.FormulaSynthesis.Internal.collapse_strain`,
  `Breakdown.CellCert.CellFormula.FormulaSynthesis.Internal.collapse_velocity`: the sum over
  the low support with the unit strain or the unit velocity of a resolved mode reduces to a
  double sum over the degrees.

The module has 7 further lemmas on spans, continuity and the exchange of sums.

## Relations

The proposition is defined in `NavierStokes.Unforced.FracCell.StFormulaProof`, the rebuilt
fields and the augmented vector in `NavierStokes.Unforced.FracCell.StatementDefs` and
`NavierStokes.Unforced.FracCell.FormulaDefs`. The result is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`, as a hypothesis of the near identity
and of the row identity; several lemmas are used by `NavierStokes.Unforced.FracCell.ProjCoef`.

The module uses the shared lemma `Breakdown.CellCert.CellAnalysis.proj_mem` of
`NavierStokes.Unforced.FracCell.CellDataDefsLemmas`.

## What stays open

Nothing: the proposition is proved as stated. The proof uses only the cell bases and that
the mode is resolved; the other hypotheses of the statement are not needed for it.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

namespace FormulaSynthesis.Internal

open SteadyCert Assembly CellAnalysis CellAnalysis.CellScalars


/-- For cell bases `B` of a cell box `K`, the basis functions `basisVal B j l` are orthonormal on
the rectangle of `K` for the line weight. That is, `∫ p in K.rect, K.lineWeight p.1 * basisVal B j'
l' p * basisVal B j l p` is `1` if `j' = j` and `l' = l`, and `0` otherwise. -/
theorem basis_orth (K : CellBox) (B : CellBases) (hB : IsCellBases K B) (j' l' j l : ℕ) :
    ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * basisVal B j' l' p * basisVal B j l p =
      if j' = j ∧ l' = l then 1 else 0 := by
  have e1 : ∀ p : ℝ × ℝ, (K.lineWeight p.1 : ℂ) * basisVal B j' l' p * basisVal B j l p =
      (((K.lineWeight p.1 * B.radialPoly j' p.1 * B.radialPoly j p.1) *
        (B.heightPoly l' p.2 * B.heightPoly l p.2) : ℝ) : ℂ) := by
    intro p; unfold basisVal; push_cast; ring
  simp_rw [e1]
  rw [integral_complex_ofReal]
  unfold CellBox.rect
  rw [Measure.volume_eq_prod]
  rw [setIntegral_prod_mul (fun r => K.lineWeight r * B.radialPoly j' r * B.radialPoly j r)
    (fun z => B.heightPoly l' z * B.heightPoly l z)]
  rw [hB.radial_orthonormal j' j, hB.height_orthonormal l' l]
  by_cases h1 : j' = j <;> by_cases h2 : l' = l <;> simp [h1, h2]

theorem poly_expand (K : CellBox) (B : CellBases) (hB : IsCellBases K B) {d Q : ℕ} (hd : d ≤ Q)
    (P : ℝ × ℝ → ℂ) (hP : P ∈ polyFn d d) :
    ∃ e : ℕ → ℕ → ℂ, ∀ p, P p =
      ∑ j ∈ Finset.range (Q + 1), ∑ l ∈ Finset.range (Q + 1), e j l * basisVal B j l p := by
  obtain ⟨c, hc⟩ := hP
  have hR := exists_pow_eq_sum_triangular B.radialCoef (fun j => (hB.radial_leading j).ne') Q
  have hH := exists_pow_eq_sum_triangular B.heightCoef (fun j => (hB.height_leading j).ne') Q
  choose! dR hdR using hR
  choose! dH hdH using hH
  refine ⟨fun j' l' => ∑ j : Fin (d + 1), ∑ l : Fin (d + 1), c j l * (dR j j' : ℂ) * (dH l l' : ℂ), ?_⟩
  intro p
  have hx : ∀ j : Fin (d + 1), (p.1 : ℂ) ^ (j : ℕ) =
      ∑ j' ∈ Finset.range (Q + 1), (dR j j' : ℂ) * (B.radialPoly j' p.1 : ℂ) := by
    intro j
    rw [← Complex.ofReal_pow, hdR j (by omega) p.1]
    simp only [CellBases.radialPoly]
    push_cast
    rfl
  have hy : ∀ l : Fin (d + 1), (p.2 : ℂ) ^ (l : ℕ) =
      ∑ l' ∈ Finset.range (Q + 1), (dH l l' : ℂ) * (B.heightPoly l' p.2 : ℂ) := by
    intro l
    rw [← Complex.ofReal_pow, hdH l (by omega) p.2]
    simp only [CellBases.heightPoly]
    push_cast
    rfl
  rw [hc p]
  have hterm : ∀ j l : Fin (d + 1), c j l * (p.1 : ℂ) ^ (j : ℕ) * (p.2 : ℂ) ^ (l : ℕ) =
      ∑ j' ∈ Finset.range (Q + 1), ∑ l' ∈ Finset.range (Q + 1),
        c j l * (dR j j' : ℂ) * (dH l l' : ℂ) * basisVal B j' l' p := by
    intro j l
    rw [hx j, hy l, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    unfold basisVal
    push_cast
    ring
  simp_rw [hterm]
  rw [sum_sum_comm_sum_sum]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun l' _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

theorem coef_comb (K : CellBox) (B : CellBases) (hB : IsCellBases K B) (Q : ℕ) (e : ℕ → ℕ → ℂ)
    {j l : ℕ} (hj : j ≤ Q) (hl : l ≤ Q) :
    B.coef K (fun p => ∑ j' ∈ Finset.range (Q + 1), ∑ l' ∈ Finset.range (Q + 1), e j' l' * basisVal B j' l' p)
      j l = e j l := by
  unfold CellBases.coef
  have hint : ∀ j' l' : ℕ, IntegrableOn
      (fun p : ℝ × ℝ => e j' l' * ((K.lineWeight p.1 : ℂ) * basisVal B j' l' p * basisVal B j l p)) K.rect := by
    intro j' l'
    refine Continuous.continuousOn ?_ |>.integrableOn_compact (CellAnalysis.rect_compact K)
    exact continuous_const.mul (((Complex.continuous_ofReal.comp
      ((CellAnalysis.lineWeight_cont K).comp continuous_fst)).mul (continuous_basisVal B j' l')).mul
        (continuous_basisVal B j l))
  have e1 : ∀ p : ℝ × ℝ, (K.lineWeight p.1 : ℂ) *
      (∑ j' ∈ Finset.range (Q + 1), ∑ l' ∈ Finset.range (Q + 1), e j' l' * basisVal B j' l' p) *
        ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ) =
      ∑ j' ∈ Finset.range (Q + 1), ∑ l' ∈ Finset.range (Q + 1),
        e j' l' * ((K.lineWeight p.1 : ℂ) * basisVal B j' l' p * basisVal B j l p) := by
    intro p
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l' _ => ?_
    unfold basisVal
    ring
  simp_rw [e1]
  rw [integral_finsetSum _ fun j' _ => integrable_finsetSum _ fun l' _ => hint j' l']
  simp_rw [integral_finsetSum _ fun l' _ => hint _ l', integral_const_mul, basis_orth K B hB]
  simp [ite_and, Finset.mem_range, Nat.lt_succ_iff.2 hj, Nat.lt_succ_iff.2 hl]

theorem expand (K : CellBox) (B : CellBases) (hB : IsCellBases K B) {d Q : ℕ} (hd : d ≤ Q)
    (P : ℝ × ℝ → ℂ) (hP : P ∈ polyFn d d) (p : ℝ × ℝ) :
    P p = ∑ j ∈ Finset.range (Q + 1), ∑ l ∈ Finset.range (Q + 1), B.coef K P j l * basisVal B j l p := by
  obtain ⟨e, he⟩ := poly_expand K B hB hd P hP
  have hPe : P = fun p => ∑ j ∈ Finset.range (Q + 1), ∑ l ∈ Finset.range (Q + 1), e j l * basisVal B j l p :=
    funext he
  rw [he p]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun l hl => ?_
  rw [hPe, coef_comb K B hB Q e (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]

theorem collapse_strain (S : CellScalars) (B : CellBases) (g : LowIndex → ℂ) {n : ℤ} (hn : n ∈ S.resolved)
    (p : ℝ × ℝ) (a b : Fin 3) :
    ∑ i : LowSupp S, g i.1 * unitStrain B i.1 n p a b =
      ∑ j ∈ Finset.range (S.degHigh + 1), ∑ l ∈ Finset.range (S.degHigh + 1),
        g (n, a, Fin.castSucc b, j, l) * basisVal B j l p := by
  rw [Finset.sum_coe_sort (lowSupport S) (fun i => g i * unitStrain B i n p a b)]
  unfold lowSupport
  rw [Finset.sum_product, Finset.sum_eq_single_of_mem n hn]
  · rw [Finset.sum_product, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [Finset.sum_product, Finset.sum_eq_single_of_mem (Fin.castSucc b) (Finset.mem_univ _)]
      · rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        simp [unitStrain, basisVal]
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun y _ => ?_
        have hv : b'.val ≠ b.val := fun h => hb' (Fin.ext (by simp [h]))
        simp [unitStrain, hv]
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [unitStrain, ha']
  · intro n' _ hn'
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [unitStrain, hn']

theorem collapse_velocity (S : CellScalars) (B : CellBases) (g : LowIndex → ℂ) {n : ℤ} (hn : n ∈ S.resolved)
    (p : ℝ × ℝ) (a : Fin 3) :
    ∑ i : LowSupp S, g i.1 * unitVelocity B i.1 n p a =
      ∑ j ∈ Finset.range (S.degHigh + 1), ∑ l ∈ Finset.range (S.degHigh + 1),
        g (n, a, Fin.last 3, j, l) * basisVal B j l p := by
  rw [Finset.sum_coe_sort (lowSupport S) (fun i => g i * unitVelocity B i n p a)]
  unfold lowSupport
  rw [Finset.sum_product, Finset.sum_eq_single_of_mem n hn]
  · rw [Finset.sum_product, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [Finset.sum_product, Finset.sum_eq_single_of_mem (Fin.last 3) (Finset.mem_univ _)]
      · rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        simp [unitVelocity, basisVal]
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun y _ => ?_
        have hv : b'.val ≠ 3 := fun h => hb' (Fin.ext (by simp [h]))
        simp [unitVelocity, hv]
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [unitVelocity, ha']
  · intro n' _ hn'
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [unitVelocity, hn']

end FormulaSynthesis.Internal

open SteadyCert Assembly CellAnalysis CellAnalysis.CellScalars FormulaSynthesis.Internal

theorem synthesis : SynthesisStatement := by
  intro α _ _ k N c _ K S B _ hB x _ ζ n hn p _
  constructor
  · funext a b
    simp only [synthStrain, augVector, Sum.elim_inl]
    rw [collapse_strain S B (lowCoef c K S B x) hn p a b]
    change K.proj S.degHigh S.degHigh (gradMode c.order n x.2.1 a b) p = _
    rw [expand K B hB le_rfl _ (CellAnalysis.proj_mem K _ _ _) p]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    have h3 : (Fin.castSucc b : Fin 4).val < 3 := by simp
    simp only [lowCoef, dite_eq_left h3]
    rfl
  · funext a
    simp only [synthVelocity, augVector, Sum.elim_inl]
    rw [collapse_velocity S B (lowCoef c K S B x) hn p a]
    change K.proj (S.degHigh - 1) (S.degHigh - 1) (fun p => modeVec c.order n x.1 p.1 p.2 a) p = _
    rw [expand K B hB (Nat.sub_le _ 1) _ (CellAnalysis.proj_mem K _ _ _) p]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    have h3 : ¬ (Fin.last 3 : Fin 4).val < 3 := by simp
    simp only [lowCoef, dite_eq_right h3]
    rfl

end CellFormula

end CellCert

end Breakdown
