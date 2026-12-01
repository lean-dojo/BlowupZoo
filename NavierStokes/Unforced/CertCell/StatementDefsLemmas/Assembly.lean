/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.StatementDefs
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# Basic lemmas on the definitions of `CertCell/StatementDefs.lean`: namespace `Breakdown.CertCell.Assembly`

A few facts about the definitions of the namespace `Assembly` come up again and again in the proofs
of the assembly modules, and we prove each of them once. For example,
`Breakdown.CertCell.Assembly.gradOf_velOf_cnormSq` says that
`cnormSq (gradOf U) + cnormSq (velOf U) = ∑ j, ‖U j‖ ^ 2` for every `U : Fin 12 → ℂ`. The
definitions are those of `NavierStokes.Unforced.CertCell.StatementDefs`, which has no theorem.
`NavierStokes.Unforced.CertCell.AssemblyPotentialGroupsStage` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelProfiles` are among the modules that use these
lemmas.

## Motivation

Which basic facts about the definitions of `NavierStokes.Unforced.CertCell.StatementDefs` (The
definitions behind a cell system: labels, cell data, entries and the fifteen conditions) do the
proofs of the library use again and again? This module proves each of them once. The statement
module holds its definitions in the order of the statement file and has no lemma of this kind, so
they are collected here (question `unforced`). This part holds the lemmas whose statement is about a
definition of the namespace `Breakdown.CertCell.Assembly`.

## The idea

Each lemma is a short consequence of a definition: it unfolds the definition and closes the goal by
`simp`, `positivity`, `fun_prop` or a measurability argument, or by a computation of a few lines.
The definitions that occur most often in the statements are `Breakdown.CertCell.CellLayerData`,
`Breakdown.CertCell.CellCalculus.CellCalculusEntry`, `Breakdown.CertCell.CellMesh.count`,
`Breakdown.CertCell.CellLayerData.mesh`, `Breakdown.CertCell.Assembly.velOf` and
`Breakdown.CertCell.Assembly.CellVars`.

## Main results

* **general lemma** `Breakdown.CertCell.Assembly.modelTriple_swap`: the form `modelTriple S Gω` is
  symmetric under exchanging the pair `(a, g)` with the pair `(a', g')`:
  `modelTriple S Gω a g a' g' = modelTriple S Gω a' g' a g` (used in 4 modules).
* **general lemma** `Breakdown.CertCell.Assembly.gradOf_velOf_cnormSq`: for `U : Fin 12 → ℂ`,
  `cnormSq (gradOf U) + cnormSq (velOf U) = ∑ j, ‖U j‖ ^ 2`: the nine entries of the gradient part
  and the three entries of the velocity part are the twelve entries of `U` (used in 3 modules).
* **general lemma** `Breakdown.CertCell.Assembly.lowProfile_continuous`: for a cell `K`, a resolved
  label `ι` of `K`, a complex vector `x` on the variables of the cell and an index `j : Fin 12`, the
  entry `p ↦ lowProfile D R K ι x p j` of the low profile is continuous on `ℝ × ℝ` (used in 3
  modules).
* **general lemma** `Breakdown.CertCell.Assembly.rowValue_sum`: for a row entry `W`, a cell `K`, a
  cell variable `d` and a real function `f` on the slaved variables, `W.rowValue K d f` is the sum
  over all slaved variables `a` of `W.rowVec K d a * f a` (used in 3 modules).
* **general lemma** `Breakdown.CertCell.Assembly.sesq12_zero_mat`: the sesquilinear form
  `sesq12 M U U' = ∑ i, ∑ j, conj (U i) * M i j * U' j` on `ℂ¹²` vanishes for the zero matrix:
  `sesq12 0 U U' = 0` for all `U`, `U'` (used in 3 modules).
* **general lemma** `Breakdown.CertCell.Assembly.splitCharge_nonneg`: if `σc`, `cs` and `cv` are
  nonnegative, then
  `splitCharge σc cs cv a g = σc * cnormSq (curlOfGrad g) + cs * cnormSq g + cv * cnormSq a` is
  nonnegative for all `a` and `g` (used in 3 modules).
* **general lemma** `Breakdown.CertCell.Assembly.star_gradOf_single`: for each `i : Fin 12`, the
  gradient part `gradOf` of the `i`-th standard basis vector of `ℂ¹²` is equal to its entrywise
  complex conjugate (used in 3 modules).
* **general lemma** `Breakdown.CertCell.Assembly.star_velOf_single`: for each `i : Fin 12`, the
  velocity part `velOf` of the `i`-th standard basis vector of `ℂ¹²` is equal to its entrywise
  complex conjugate (used in 3 modules).

There are 12 further lemmas of the same kind. Each has its own docstring.

* **general lemma** `Breakdown.CertCell.Assembly.conj_modelTriple_star`, in the last section of the
  file: basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.CertCell.StatementDefs` and
`PDE.Analysis.Scalar.Powers.Basic`. 23 modules of the library use at least one of its lemmas;
those that use the most are `NavierStokes.Unforced.CertCell.AssemblyPotentialGroupsStage`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelProfiles` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpandCoupling`.

## What stays open

Nothing is left unproved. The lemmas are specific to the definitions of the statement module and
have no use outside this library.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown.CertCell.Assembly

section

open MeasureTheory

/-- The sesquilinear form `sesq12 M U U' = ∑ i, ∑ j, conj (U i) * M i j * U' j` on `ℂ¹²` vanishes
for the zero matrix: `sesq12 0 U U' = 0` for all `U`, `U'`. -/
theorem sesq12_zero_mat (U U' : Fin 12 → ℂ) : sesq12 0 U U' = 0 := by
  simp [sesq12]

/-- For each `i : Fin 12`, the gradient part `gradOf` of the `i`-th standard basis vector of `ℂ¹²`
is equal to its entrywise complex conjugate. Its entries are `0` or `1`. -/
theorem star_gradOf_single (i : Fin 12) : star (gradOf (Pi.single i (1 : ℂ))) = gradOf (Pi.single i 1) := by
  funext ab
  simp only [Pi.star_apply, gradOf, Pi.single_apply]
  split_ifs <;> simp

/-- For each `i : Fin 12`, the velocity part `velOf` of the `i`-th standard basis vector of `ℂ¹²`
is equal to its entrywise complex conjugate. Its entries are `0` or `1`. -/
theorem star_velOf_single (i : Fin 12) : star (velOf (Pi.single i (1 : ℂ))) = velOf (Pi.single i 1) := by
  funext a
  simp only [Pi.star_apply, velOf, Pi.single_apply]
  split_ifs <;> simp

/-- The form `modelTriple S Gω` is symmetric under exchanging the pair `(a, g)` with the pair
`(a', g')`: `modelTriple S Gω a g a' g' = modelTriple S Gω a' g' a g`. -/
theorem modelTriple_swap (S Gω : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ)
    (g' : Fin 3 × Fin 3 → ℂ) : modelTriple S Gω a g a' g' = modelTriple S Gω a' g' a g := by
  simp only [modelTriple, add_comm]

/-- For a row entry `W`, a cell `K`, a cell variable `d` and a real function `f` on the slaved
variables, `W.rowValue K d f` is the sum over all slaved variables `a` of
`W.rowVec K d a * f a`. The vector `W.rowVec K d` vanishes outside the row variables
`W.rowVars K d`. -/
theorem rowValue_sum {k : ℕ} {C : Type} {nE : ℕ} {nM : ℕ} {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D} {T : TreeEntry D R}
    [Fintype T.Slaved] (W : RowEntry D R T) (K : Fin D.mesh.count) (d : CellCalculus.CellVar D.mesh K (R.layouts K))
    (f : T.Slaved → ℝ) : W.rowValue K d f = ∑ a, W.rowVec K d a * ((f a : ℝ) : ℂ) := by
  classical
  simp only [RowEntry.rowValue, RowEntry.rowVec, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- For a finite type `α`, `re im : Option α`, a Boolean `conj` and `F : α → ℂ`, the sum
`∑ a, partVec re im conj a * F a` equals `re.elim 0 F + c * im.elim 0 F`, where `c` is
`-Complex.I` if `conj` is true and `Complex.I` otherwise, and `o.elim 0 F` is `F b` for
`o = some b` and `0` for `o = none`. Each indicator of `partVec` selects at most one term. -/
theorem sum_partVec {α : Type} [Fintype α] (re im : Option α) (conj : Bool) (F : α → ℂ) :
    ∑ a, partVec re im conj a * F a
      = re.elim 0 F + (if conj then -Complex.I else Complex.I) * im.elim 0 F := by
  have key : ∀ (o : Option α) (c : ℂ) (dec : ∀ a, Decidable (o = some a)),
      ∑ a, (@ite ℂ (o = some a) (dec a) c 0) * F a = c * o.elim 0 F := by
    intro o c dec
    cases o with
    | none => simp
    | some b =>
      rw [Fintype.sum_eq_single b]
      · rw [ite_eq_left rfl]
        rfl
      · intro x hx
        rw [ite_eq_right (fun h => hx (Option.some_injective _ h).symm), zero_mul]
  simp only [partVec, add_mul, Finset.sum_add_distrib]
  rw [key re 1, key im]
  simp

/-- For `U : Fin 12 → ℂ`, `sumSq (strainOfVec U) = cnormSq (gradOf U)`: both are the sum of the
squared moduli of the nine entries of the gradient part of `U`. -/
theorem sumSq_strainOfVec (U : Fin 12 → ℂ) : CellCert.CellAnalysis.sumSq (strainOfVec U) = cnormSq (gradOf U) := by
  simp only [CellCert.CellAnalysis.sumSq, cnormSq, strainOfVec, Fintype.sum_prod_type]

/-- For `U : Fin 12 → ℂ`, `vecSq (velOf U) = cnormSq (velOf U)`: both are the sum of the squared
moduli of the three entries of the velocity part of `U`. -/
theorem vecSq_velOf (U : Fin 12 → ℂ) : CellCert.CellAnalysis.vecSq (velOf U) = cnormSq (velOf U) := rfl

/-- For a complex `12 × 12` matrix `M`, the form `sesq12 M` at the standard basis vectors
`Pi.single i 1` and `Pi.single j 1` is the entry `M i j`. -/
theorem sesq12_single (M : Matrix (Fin 12) (Fin 12) ℂ) (i j : Fin 12) :
    sesq12 M (Pi.single i 1) (Pi.single j 1) = M i j := by
  simp [sesq12, Pi.single_apply]

/-- The low profile is additive in the vector on the cell variables: for a cell `K`, a resolved
label `ι` of `K`, vectors `x`, `y` and a point `p`,
`lowProfile D R K ι (x + y) p = lowProfile D R K ι x p + lowProfile D R K ι y p`. -/
theorem lowProfile_add {k : ℕ} {C : Type} {nE : ℕ} {nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (x y : CellVars D R K → ℂ) (p : ℝ × ℝ) :
    lowProfile D R K ι (x + y) p = lowProfile D R K ι x p + lowProfile D R K ι y p := by
  funext j
  simp only [lowProfile, CellCert.CellAnalysis.pairVec, lowGrad, lowVel, CellCalculus.lowStrainOf, CellCalculus.lowVelocityOf, restrictData, Pi.add_apply]
  split_ifs <;> simp only [add_mul, Finset.sum_add_distrib]

end

section

open MeasureTheory Matrix

/-- The complex conjugate of `modelTriple S Gω a g a' g'` is `modelTriple` evaluated at the
entrywise complex conjugates of `S`, `Gω`, `a`, `g`, `a'` and `g'`. -/
theorem conj_modelTriple (S Gω : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ)
    (g' : Fin 3 × Fin 3 → ℂ) :
    (starRingEnd ℂ) (modelTriple S Gω a g a' g')
      = modelTriple (fun i j => (starRingEnd ℂ) (S i j)) (fun i j => (starRingEnd ℂ) (Gω i j))
          (fun i => (starRingEnd ℂ) (a i)) (fun ij => (starRingEnd ℂ) (g ij))
          (fun i => (starRingEnd ℂ) (a' i)) (fun ij => (starRingEnd ℂ) (g' ij)) := by
  unfold modelTriple modelBilin curlOfGrad
  simp only [map_div₀, map_add, map_neg, map_sum, map_mul, Complex.conj_ofReal, map_one, map_ofNat]

/-- For a cell `K`, a resolved label `ι` of `K`, a complex vector `x` on the variables of the cell
and an index `j : Fin 12`, the entry `p ↦ lowProfile D R K ι x p j` of the low profile is
continuous on `ℝ × ℝ`. -/
theorem lowProfile_continuous {k : ℕ} {C : Type} {nE : ℕ} {nM : ℕ} {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D} (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (x : CellVars D R K → ℂ) (j : Fin 12) :
    Continuous fun p => lowProfile D R K ι x p j := by
  unfold lowProfile CellCert.CellAnalysis.pairVec lowGrad lowVel CellCalculus.lowStrainOf CellCalculus.lowVelocityOf CellCert.CellEnergy.basisFn CellCert.CellAnalysis.CellBases.radialPoly CellCert.CellAnalysis.CellBases.heightPoly
  split_ifs
  · fun_prop
  · fun_prop

end

section

open MeasureTheory Matrix
open scoped ComplexOrder

/-- If `σc`, `cs` and `cv` are nonnegative, then
`splitCharge σc cs cv a g = σc * cnormSq (curlOfGrad g) + cs * cnormSq g + cv * cnormSq a` is
nonnegative for all `a` and `g`. Each of the three sums of squares is nonnegative. -/
theorem splitCharge_nonneg {σc cs cv : ℝ} (hσ : 0 ≤ σc) (hs : 0 ≤ cs) (hv : 0 ≤ cv) (a : Fin 3 → ℂ)
    (g : Fin 3 × Fin 3 → ℂ) : 0 ≤ splitCharge σc cs cv a g := by
  unfold splitCharge
  have h1 : 0 ≤ Breakdown.cnormSq (Breakdown.curlOfGrad g) := Finset.sum_nonneg (fun _ _ => by positivity)
  have h2 : 0 ≤ Breakdown.cnormSq g := Finset.sum_nonneg (fun _ _ => by positivity)
  have h3 : 0 ≤ Breakdown.cnormSq a := Finset.sum_nonneg (fun _ _ => by positivity)
  have := mul_nonneg hσ h1
  have := mul_nonneg hs h2
  have := mul_nonneg hv h3
  linarith

/-- Under the potential conditions `PotentialConditions D R A P states`, for every cell `K` and
every group `i` of the potential data `P.potential K`, its numbers `groupStrain i`,
`groupKappa i / 2 * groupGrad i * length` and `groupKappa i / 2 * groupGrad i / length` are
nonnegative. By the conditions each factor is nonnegative and `length` is positive. -/
theorem groupCoeffs {k : ℕ} {C : Type} {nE : ℕ} {nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (A : AssemblyEntry D R)
    (P : CouplingEntries D R) {states : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop} (hP : PotentialConditions D R A P states) (K : Fin D.mesh.count)
    (i : Fin (P.potential K).groupCount) :
    0 ≤ (P.potential K).groupStrain i ∧
      0 ≤ (P.potential K).groupKappa i / 2 * (P.potential K).groupGrad i * (P.potential K).length ∧
      0 ≤ (P.potential K).groupKappa i / 2 * (P.potential K).groupGrad i / (P.potential K).length := by
  obtain ⟨-, hσ, hγ⟩ := hP.group_pos K i
  have hκ := nonneg_of_eq_sqrt_or_eq_sqrt (hP.group_kappa K i)
  have hℓ := hP.length_pos K
  exact ⟨hσ, by positivity, by positivity⟩

/-- For `U : Fin 12 → ℂ`, `cnormSq (gradOf U) + cnormSq (velOf U) = ∑ j, ‖U j‖ ^ 2`: the nine
entries of the gradient part and the three entries of the velocity part are the twelve entries
of `U`. -/
theorem gradOf_velOf_cnormSq (U : Fin 12 → ℂ) : cnormSq (gradOf U) + cnormSq (velOf U) = ∑ j, ‖U j‖ ^ 2 := by
  simp only [cnormSq, gradOf, velOf, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  ring

/-- For real `σc`, `cs`, `cv`, the function `U ↦ splitCharge σc cs cv (velOf U) (gradOf U)` is
continuous on `Fin 12 → ℂ`. -/
theorem splitCharge_continuous (σc cs cv : ℝ) :
    Continuous (fun U : Fin 12 → ℂ => splitCharge σc cs cv (velOf U) (gradOf U)) := by
  unfold splitCharge cnormSq curlOfGrad velOf gradOf
  fun_prop

end

open MeasureTheory Matrix in
open scoped ENNReal ComplexOrder in
/-- The form `sesq12 M` is additive in its second vector:
`sesq12 M U (V + V') = sesq12 M U V + sesq12 M U V'`. -/
theorem sesq12_add_right (M : Matrix (Fin 12) (Fin 12) ℂ) (U V V' : Fin 12 → ℂ) :
    sesq12 M U (V + V') = sesq12 M U V + sesq12 M U V' := by
  unfold sesq12
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

open MeasureTheory Set in
open scoped ENNReal in
/-- The velocity part of the vector `pairVec s w` of `ℂ¹²` is `w`: `velOf (pairVec s w) = w`. The
last three entries of `pairVec s w` are the entries of `w`. -/
theorem velOf_pairVec (s : Fin 3 → Fin 3 → ℂ) (w : Fin 3 → ℂ) : velOf (CellCert.CellAnalysis.pairVec s w) = w := by
  funext a
  fin_cases a <;> rfl

open MeasureTheory Matrix in
open scoped ENNReal ComplexOrder in
/-- For a cell `K`, vectors `x`, `y` on the cell variables, a label `ι` in `ℤ × ℤ` and a point `p`,
`lowAt D R K (x + y) ι p = lowAt D R K x ι p + lowAt D R K y ι p`. For a resolved label this
is the additivity of `lowProfile`; otherwise both sides are zero. -/
theorem lowAt_add {k : ℕ} {C : Type} {nE : ℕ} {nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (K : Fin D.mesh.count) (x y : CellVars D R K → ℂ) (ι : ℤ × ℤ) (p : ℝ × ℝ) :
    lowAt D R K (x + y) ι p = lowAt D R K x ι p + lowAt D R K y ι p := by
  unfold lowAt
  split_ifs with h
  · exact lowProfile_add D R K ⟨ι, h⟩ x y p
  · simp

open MeasureTheory Matrix in
open scoped ENNReal ComplexOrder in
/-- For a cell `K`, potential data `P`, a vector `x` on the cell variables, a label `ι` and a point
`p`, `lowAt D R K x ι p` is the sum of `lowAt` at the upper part `upperPart D R K P x` and at
the band part `bandPart D R K P x`. The two parts add up to `x`, and `lowAt` is additive. -/
theorem lowAt_split {k : ℕ} {C : Type} {nE : ℕ} {nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (K : Fin D.mesh.count) (P : PotentialData (CellVars D R K)) (x : CellVars D R K → ℂ)
    (ι : ℤ × ℤ) (p : ℝ × ℝ) :
    lowAt D R K x ι p = lowAt D R K (upperPart D R K P x) ι p + lowAt D R K (bandPart D R K P x) ι p := by
  rw [← lowAt_add]
  congr 1
  unfold upperPart bandPart
  abel

end Breakdown.CertCell.Assembly

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.Assembly

open MeasureTheory in
/-- The complex conjugate of `modelTriple S Gω a g a' g'` is `modelTriple` at the entrywise conjugates
of `S` and `Gω` and at `star a`, `star g`, `star a'`, `star g'`. This is `conj_modelTriple` with the
conjugates of the four vectors written with `star`. -/
theorem conj_modelTriple_star (S Gω : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ)
    (g' : Fin 3 × Fin 3 → ℂ) :
    (starRingEnd ℂ) (modelTriple S Gω a g a' g')
      = modelTriple (fun i j => (starRingEnd ℂ) (S i j)) (fun i j => (starRingEnd ℂ) (Gω i j)) (star a) (star g)
          (star a') (star g') := by
  simp only [modelTriple, modelBilin, curlOfGrad, map_div₀, map_add, map_neg, map_sum, map_mul, Complex.conj_ofReal,
    map_one, map_ofNat, Pi.star_apply, RCLike.star_def]

end Breakdown.CertCell.Assembly
