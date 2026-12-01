/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.StEnergyProof
public import NavierStokes.Unforced.FracCell.CellDataDefsLemmas
public import PDE.Analysis.Scalar.Definitions
public import PDE.Analysis.Scalar.TriangularPolynomials

/-!
# The polynomial projection on a cell is the sum of the basis coefficients

## Motivation

The low part of a mode is its projection on polynomials of bounded degree, for the weight of
the cell. The projection is defined by a choice. The data vector of a field holds the
coefficients of the mode in an orthonormal polynomial basis. Is the projection the sum of
these coefficients times the basis functions? This module proves it almost everywhere on the
rectangle. It serves the analogue with fractional dissipation, in the bound of one cell
(question `unforced`).

## The idea

The basis functions are products `ρ_j(r) η_l(z)` of polynomials of degrees `j` and `l` with
positive leading coefficients, orthonormal for the weight of the cell (`r` for a cell on the
axis, `1` otherwise). Their span up to degree `d` is the space of polynomials of degree at
most `d` in each variable. The sum `P₀` of the coefficients times the basis functions is a
polynomial, and `F - P₀` is orthogonal to that space; this needs only that the weight times
`F` is integrable. The projection is some polynomial `P` with the same property. Then
`P - P₀` is orthogonal to itself, so the integral of the weight times `|P - P₀|²` is zero,
and `P = P₀` almost everywhere on the rectangle.

## Main results

* **general lemma** `Breakdown.CellCert.CellEnergy.lowProj_ae_eq_coefSum`: for a cell box `K` with
  cell bases `B`, a function `F` on the half plane such that the line weight times `F` is
  integrable on the rectangle, and a degree `d`: almost everywhere on the rectangle,
  `K.proj d d F = ∑_{j, l ≤ d} B.coef K F j l · ρ_j(r) η_l(z)`.
* **definition** `Breakdown.CellCert.CellEnergy.EnergyCrossProjInternal.basisSpan`: the
  complex span of the basis functions of degrees at most `d`.
* **general lemma** `Breakdown.CellCert.CellEnergy.EnergyCrossProjInternal.poly_mem`,
  `Breakdown.CellCert.CellEnergy.EnergyCrossProjInternal.span_poly`: this span contains the
  polynomials of degree at most `d` in each variable, and is contained in them.
* **general lemma** `Breakdown.CellCert.CellEnergy.EnergyCrossProjInternal.ortho`: the basis
  functions are orthonormal on the rectangle for the line weight.

The module has 16 further declarations: closure of the polynomial class under sums and
multiples, continuity and measurability.

## Relations

The projection `Breakdown.CellCert.CellAnalysis.CellBox.proj` and the polynomial class
`Breakdown.CellCert.CellAnalysis.polyFn` are defined in
`NavierStokes.Unforced.FracCell.CellDataDefs`, the bases in
`NavierStokes.Unforced.FracCell.StatementDefs`. The lemma is used by
`NavierStokes.Unforced.FracCell.EnergyClass` and `NavierStokes.Unforced.FracCell.EnergyCross`.

The module uses the shared lemmas `PDE.Analysis.pow_mem_span_triPoly_of_pos` of
`PDE.Analysis.Scalar.TriangularPolynomials`.

## What stays open

Nothing: the lemma is proved as stated. The equality is almost everywhere on the rectangle;
`NavierStokes.Unforced.FracCell.EnergyHeightProj` proves equality at every point under a
stronger integrability hypothesis.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellEnergy

open CellAnalysis

namespace EnergyCrossProjInternal

def basisSpan (B : CellBases) (d : ℕ) : Submodule ℂ (ℝ × ℝ → ℂ) :=
  Submodule.span ℂ (Set.range fun jl : Fin (d + 1) × Fin (d + 1) => basisC B jl.1 jl.2)

lemma mono_mem (K : CellBox) (B : CellBases) (hB : IsCellBases K B) (d i m : ℕ) (hi : i ≤ d) (hm : m ≤ d) :
    (fun p : ℝ × ℝ => (p.1 : ℂ) ^ i * (p.2 : ℂ) ^ m) ∈ basisSpan B d := by
  obtain ⟨a, ha⟩ := pow_eq_sum_mul_triPoly_of_pos B.radialCoef hB.radial_leading d i hi
  obtain ⟨b, hb⟩ := pow_eq_sum_mul_triPoly_of_pos B.heightCoef hB.height_leading d m hm
  have heq : (fun p : ℝ × ℝ => (p.1 : ℂ) ^ i * (p.2 : ℂ) ^ m) =
      ∑ j : Fin (d + 1), ∑ l : Fin (d + 1), ((a j * b l : ℝ) : ℂ) • basisC B j l := by
    funext p
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ha p.1, hb p.2]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisC, basisFn, CellBases.radialPoly,
      CellBases.heightPoly, triPoly]
    push_cast
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [heq]
  exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun l _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, l), rfl⟩)

lemma poly_mem (K : CellBox) (B : CellBases) (hB : IsCellBases K B) (d : ℕ) (T : ℝ × ℝ → ℂ)
    (hT : T ∈ polyFn d d) : T ∈ basisSpan B d := by
  obtain ⟨c, hc⟩ := hT
  have heq : T = ∑ i : Fin (d + 1), ∑ m : Fin (d + 1),
      c i m • fun p : ℝ × ℝ => (p.1 : ℂ) ^ (i : ℕ) * (p.2 : ℂ) ^ (m : ℕ) := by
    funext p
    simp only [hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun m _ =>
    Submodule.smul_mem _ _ (mono_mem K B hB d i m (by omega) (by omega))

lemma span_continuous (B : CellBases) (d : ℕ) (T : ℝ × ℝ → ℂ) (hT : T ∈ basisSpan B d) : Continuous T := by
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨jl, rfl⟩ := hx
    exact continuous_basisC B _ _
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact continuous_const.mul hx

lemma ortho (K : CellBox) (B : CellBases) (hB : IsCellBases K B) (j l j' l' : ℕ) :
    ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * basisC B j' l' p * basisC B j l p =
      if j' = j ∧ l' = l then 1 else 0 := by
  have hreal : ∫ p in K.rect, K.lineWeight p.1 * basisFn B j' l' p * basisFn B j l p =
      (∫ r in Set.Icc K.r₁ K.r₂, K.lineWeight r * B.radialPoly j' r * B.radialPoly j r) *
        ∫ z in Set.Icc K.z₁ K.z₂, B.heightPoly l' z * B.heightPoly l z := by
    rw [CellBox.rect, Measure.volume_eq_prod, ← Measure.prod_restrict, ← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [basisFn]
    ring
  have hc : ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * basisC B j' l' p * basisC B j l p =
      ((∫ p in K.rect, K.lineWeight p.1 * basisFn B j' l' p * basisFn B j l p : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [basisC]
    push_cast
    ring
  rw [hc, hreal, hB.radial_orthonormal, hB.height_orthonormal]
  by_cases h1 : j' = j <;> by_cases h2 : l' = l <;> simp [h1, h2]

lemma polyFn_add {d d' : ℕ} {P T : ℝ × ℝ → ℂ} (hP : P ∈ polyFn d d') (hT : T ∈ polyFn d d') :
    P + T ∈ polyFn d d' := by
  obtain ⟨c, hc⟩ := hP
  obtain ⟨e, he⟩ := hT
  exact ⟨fun j l => c j l + e j l, fun p => by
    simp only [Pi.add_apply, hc, he, add_mul, Finset.sum_add_distrib]⟩

lemma polyFn_smul {d d' : ℕ} {P : ℝ × ℝ → ℂ} (a : ℂ) (hP : P ∈ polyFn d d') : a • P ∈ polyFn d d' := by
  obtain ⟨c, hc⟩ := hP
  exact ⟨fun j l => a * c j l, fun p => by
    simp only [Pi.smul_apply, smul_eq_mul, hc, Finset.mul_sum, mul_assoc]⟩

lemma polyFn_sum {d d' : ℕ} {ι : Type} (s : Finset ι) (f : ι → ℝ × ℝ → ℂ) (hf : ∀ i ∈ s, f i ∈ polyFn d d') :
    ∑ i ∈ s, f i ∈ polyFn d d' := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CellAnalysis.polyFn_zero d d'
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact polyFn_add (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma mono_poly (d i m : ℕ) (hi : i ≤ d) (hm : m ≤ d) :
    (fun p : ℝ × ℝ => (p.1 : ℂ) ^ i * (p.2 : ℂ) ^ m) ∈ polyFn d d := by
  refine ⟨fun a b => if (a : ℕ) = i ∧ (b : ℕ) = m then 1 else 0, fun p => ?_⟩
  rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin (d + 1)), Finset.sum_eq_single (⟨m, by omega⟩ : Fin (d + 1))]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ m := fun h => hb (Fin.ext h)
    simp [this]
  · simp
  · intro a _ ha
    have : (a : ℕ) ≠ i := fun h => ha (Fin.ext h)
    simp [this]
  · simp

lemma basisC_poly (B : CellBases) (d j l : ℕ) (hj : j ≤ d) (hl : l ≤ d) : basisC B j l ∈ polyFn d d := by
  have heq : basisC B j l = ∑ i ∈ Finset.range (j + 1), ∑ m ∈ Finset.range (l + 1),
      ((B.radialCoef j i * B.heightCoef l m : ℝ) : ℂ) • fun p : ℝ × ℝ => (p.1 : ℂ) ^ i * (p.2 : ℂ) ^ m := by
    funext p
    simp only [basisC, basisFn, CellBases.radialPoly, CellBases.heightPoly, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [heq]
  refine polyFn_sum _ _ fun i hi => polyFn_sum _ _ fun m hm => polyFn_smul _ (mono_poly d i m ?_ ?_)
  · have := Finset.mem_range.1 hi; omega
  · have := Finset.mem_range.1 hm; omega

lemma span_poly (B : CellBases) (d : ℕ) (T : ℝ × ℝ → ℂ) (hT : T ∈ basisSpan B d) : T ∈ polyFn d d := by
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨jl, rfl⟩ := hx
    exact basisC_poly B d _ _ (by omega) (by omega)
  | zero => exact CellAnalysis.polyFn_zero d d
  | add x y _ _ hx hy => exact polyFn_add hx hy
  | smul a x _ hx => exact polyFn_smul a hx

end EnergyCrossProjInternal

open EnergyCrossProjInternal in
theorem lowProj_ae_eq_coefSum (K : CellBox) (B : CellBases) (_hK : IsCellBox K) (hB : IsCellBases K B)
    (F : ℝ × ℝ → ℂ) (hF : IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * F p) K.rect) (d : ℕ) :
    K.proj d d F =ᵐ[volume.restrict K.rect]
      fun p => ∑ j : Fin (d + 1), ∑ l : Fin (d + 1), B.coef K F j l * ((basisFn B j l p : ℝ) : ℂ) := by
  have hmeas := CellAnalysis.rect_meas K
  have hcomp := CellAnalysis.rect_compact K
  have hw := CellAnalysis.wt_meas K
  have hwc : Continuous (fun p : ℝ × ℝ => ((K.lineWeight p.1 : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hw
  set P₀ : ℝ × ℝ → ℂ := ∑ j : Fin (d + 1), ∑ l : Fin (d + 1), B.coef K F j l • basisC B j l with hP₀
  have hP₀apply : ∀ p, P₀ p =
      ∑ j : Fin (d + 1), ∑ l : Fin (d + 1), B.coef K F j l * ((basisFn B j l p : ℝ) : ℂ) := by
    intro p
    simp only [hP₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisC]
  have hP₀span : P₀ ∈ basisSpan B d :=
    Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, l), rfl⟩)
  have hP₀cont : Continuous P₀ := span_continuous B d P₀ hP₀span
  have hint : ∀ P T : ℝ × ℝ → ℂ, Continuous P → Continuous T →
      IntegrableOn (fun p => ((K.lineWeight p.1 : ℝ) : ℂ) * (F p - P p) * (starRingEnd ℂ) (T p)) K.rect := by
    intro P T hP hT
    have h1 : IntegrableOn (fun p => ((K.lineWeight p.1 : ℝ) : ℂ) * (F p - P p)) K.rect := by
      have h2 : IntegrableOn (fun p : ℝ × ℝ => ((K.lineWeight p.1 : ℝ) : ℂ) * P p) K.rect :=
        (hwc.mul hP).continuousOn.integrableOn_compact hcomp
      refine (hF.sub h2).congr_fun (fun p _ => ?_) hmeas
      simp only [Pi.sub_apply]
      ring
    exact h1.mul_continuousOn (Complex.continuous_conj.comp hT).continuousOn hcomp
  have horth : ∀ T ∈ basisSpan B d, K.pairOn K.lineWeightFn (fun p => F p - P₀ p) T = 0 := by
    intro T hT
    induction hT using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨j, l⟩, rfl⟩ := hx
      dsimp only
      have hβc := continuous_basisC B j l
      unfold CellBox.pairOn
      have hconj : ∀ p, (starRingEnd ℂ) (basisC B j l p) = basisC B j l p := fun p => by simp [basisC]
      simp only [hconj, CellBox.lineWeightFn, mul_sub, sub_mul]
      have hA : IntegrableOn (fun p => ((K.lineWeight p.1 : ℝ) : ℂ) * F p * basisC B j l p) K.rect :=
        hF.mul_continuousOn hβc.continuousOn hcomp
      have hcB : ∀ j' l' : ℕ, Integrable (fun p => ((K.lineWeight p.1 : ℝ) : ℂ) * basisC B j' l' p * basisC B j l p)
          (volume.restrict K.rect) := fun j' l' =>
        ((hwc.mul (continuous_basisC B j' l')).mul hβc).continuousOn.integrableOn_compact hcomp
      have hC : IntegrableOn (fun p => ((K.lineWeight p.1 : ℝ) : ℂ) * P₀ p * basisC B j l p) K.rect :=
        ((hwc.mul hP₀cont).mul hβc).continuousOn.integrableOn_compact hcomp
      rw [integral_sub hA hC]
      have h1 : ∫ p in K.rect, ((K.lineWeight p.1 : ℝ) : ℂ) * F p * basisC B j l p = B.coef K F j l := rfl
      have hexp : (fun p => ((K.lineWeight p.1 : ℝ) : ℂ) * P₀ p * basisC B j l p) = fun p =>
          ∑ j' : Fin (d + 1), ∑ l' : Fin (d + 1),
            B.coef K F j' l' * (((K.lineWeight p.1 : ℝ) : ℂ) * basisC B j' l' p * basisC B j l p) := by
        funext p
        rw [hP₀apply]
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun l' _ => ?_
        simp only [basisC]
        ring
      have hterm : ∀ j' l' : Fin (d + 1), Integrable (fun p => B.coef K F j' l' *
          (((K.lineWeight p.1 : ℝ) : ℂ) * basisC B j' l' p * basisC B j l p)) (volume.restrict K.rect) :=
        fun j' l' => (hcB j' l').const_mul _
      rw [h1, hexp, integral_finsetSum Finset.univ
        (fun j' _ => integrable_finsetSum Finset.univ (fun l' _ => hterm j' l'))]
      have hin : ∀ j' : Fin (d + 1), ∫ p in K.rect, ∑ l' : Fin (d + 1), B.coef K F j' l' *
          (((K.lineWeight p.1 : ℝ) : ℂ) * basisC B j' l' p * basisC B j l p) =
          ∑ l' : Fin (d + 1), B.coef K F j' l' * (if (j' : ℕ) = j ∧ (l' : ℕ) = l then 1 else 0) := fun j' => by
        rw [integral_finsetSum Finset.univ (fun l' _ => hterm j' l')]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [integral_const_mul, ortho K B hB]
      simp only [hin, Fin.val_inj, mul_ite, mul_one, mul_zero, ite_and]
      simp
    | zero => simp [CellBox.pairOn]
    | add x y hxm hym hx hy =>
      have hxc := span_continuous B d x hxm
      have hyc := span_continuous B d y hym
      unfold CellBox.pairOn at hx hy ⊢
      simp only [CellBox.lineWeightFn] at hx hy ⊢
      simp only [Pi.add_apply, map_add, mul_add]
      rw [integral_add (hint P₀ x hP₀cont hxc) (hint P₀ y hP₀cont hyc), hx, hy, add_zero]
    | smul a x hxm hx =>
      unfold CellBox.pairOn at hx ⊢
      simp only [CellBox.lineWeightFn] at hx ⊢
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      have he : ∀ p : ℝ × ℝ, ((K.lineWeight p.1 : ℝ) : ℂ) * (F p - P₀ p) * ((starRingEnd ℂ) a * (starRingEnd ℂ) (x p)) =
          (starRingEnd ℂ) a * (((K.lineWeight p.1 : ℝ) : ℂ) * (F p - P₀ p) * (starRingEnd ℂ) (x p)) :=
        fun p => by ring
      simp only [he, integral_const_mul, hx, mul_zero]
  have hex : ∃ P ∈ polyFn d d, ∀ T ∈ polyFn d d, K.pairOn K.lineWeightFn (fun p => F p - P p) T = 0 :=
    ⟨P₀, span_poly B d P₀ hP₀span, fun T hT => horth T (poly_mem K B hB d T hT)⟩
  have hproj : K.proj d d F = hex.choose := by
    unfold CellBox.proj
    rw [dite_eq_left hex]
  obtain ⟨hPpoly, hPorth⟩ := hex.choose_spec
  set P := hex.choose
  have hPc : Continuous P := CellAnalysis.poly_cont hPpoly
  set Dd : ℝ × ℝ → ℂ := P + (-1 : ℂ) • P₀ with hDd
  have hDapply : ∀ p, Dd p = P p - P₀ p := fun p => by simp only [hDd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hDpoly : Dd ∈ polyFn d d := polyFn_add hPpoly (polyFn_smul (-1) (span_poly B d P₀ hP₀span))
  have hDc : Continuous Dd := CellAnalysis.poly_cont hDpoly
  have e1 := hPorth Dd hDpoly
  have e2 := horth Dd (poly_mem K B hB d Dd hDpoly)
  unfold CellBox.pairOn at e1 e2
  simp only [CellBox.lineWeightFn] at e1 e2
  have hzero : ∫ p in K.rect, (((K.lineWeight p.1 * ‖Dd p‖ ^ 2 : ℝ)) : ℂ) = 0 := by
    have hs := integral_sub (hint P₀ Dd hP₀cont hDc) (hint P Dd hPc hDc)
    rw [e2, e1, sub_zero] at hs
    rw [← hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    have hn : (((K.lineWeight p.1 * ‖Dd p‖ ^ 2 : ℝ)) : ℂ) =
        ((K.lineWeight p.1 : ℝ) : ℂ) * (Dd p * (starRingEnd ℂ) (Dd p)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    simp only
    rw [hn, hDapply]
    ring
  have hreal : ∫ p in K.rect, K.lineWeight p.1 * ‖Dd p‖ ^ 2 = 0 := by
    rw [integral_complex_ofReal] at hzero
    exact_mod_cast hzero
  have hnn : 0 ≤ᵐ[volume.restrict K.rect] fun p => K.lineWeight p.1 * ‖Dd p‖ ^ 2 := by
    refine (ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun p hp => ?_)
    have hr : 0 ≤ K.lineWeight p.1 := by
      unfold CellBox.lineWeight
      split_ifs with h0
      · exact h0 ▸ hp.1.1
      · exact zero_le_one
    exact mul_nonneg hr (sq_nonneg _)
  have hintR : Integrable (fun p => K.lineWeight p.1 * ‖Dd p‖ ^ 2) (volume.restrict K.rect) :=
    (hw.mul (hDc.norm.pow 2)).continuousOn.integrableOn_compact hcomp
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hintR).1 hreal
  have hpos : ∀ᵐ p ∂(volume.restrict K.rect), K.lineWeight p.1 ≠ 0 := by
    by_cases h0 : K.r₁ = 0
    · have hnull : volume (({(0 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        simp
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      refine measure_mono_null (fun p hp => ?_) hnull
      simp only [CellBox.lineWeight, h0, ite_true, ne_eq, not_not, Set.mem_ofPred_eq] at hp
      exact ⟨hp, Set.mem_univ _⟩
    · exact Filter.Eventually.of_forall fun p => by simp [CellBox.lineWeight, h0]
  filter_upwards [hae, hpos] with p h1 h2
  simp only [Pi.zero_apply] at h1
  have h3 : ‖Dd p‖ ^ 2 = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h h2
    · exact h
  have h4 : Dd p = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
    exact norm_eq_zero.1 this
  rw [hproj, ← hP₀apply]
  have := hDapply p
  rw [h4] at this
  exact (sub_eq_zero.1 this.symm)

end Breakdown.CellCert.CellEnergy
