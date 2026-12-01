/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.MeanStretchModeSum

/-!
# Definitions: means over time and angle, wave sums and Fourier coefficients

We define the mean of a function over a period `[0, 1]` of time and the circle `[0, 2π]` of angles,
the wave sum of a family of mode vectors and the Fourier coefficients of a matrix function. The
structure `Breakdown.CertCell.Assembly.Internal.TorusFacts` states seven facts about them as
propositions, among them the orthogonality of the phases and the product formula.
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelTorusMeanFacts` proves them, and the model
stage, the sharp stage and the row expansion use the definitions.

## Motivation

The model stage passes between the modes of a field and the field at a time and an angle.
The two sides are linked by the mean over a period of time and over the angle. This module
defines the mean, the synthesis of a field from modes and the coefficients of a matrix
function, and states seven facts about them as propositions. It serves the cell layer
(question `unforced`), in the potential stage of the assembly and in the row expansion.

## The idea

The torus is the product of a period `[0, 1]` of time and the circle `[0, 2π]` of angles.
The mean of `f` is `(1/2π) ∫₀¹ ∫₀^{2π} f(τ, φ) dφ dτ`. The wave sum of a finite family of
mode vectors is `∑ labelPhase m ι τ φ * X ι`, the field at time `τ` and angle `φ` with these
modes. The coefficient of a matrix function `M` at a label `α` is the mean of
`conj(labelPhase m α) M`. The seven propositions are: additivity of the mean, for two
functions and for finite sums; monotonicity of the real part; integrability of bounded
measurable functions; the mean of a phase is one at the zero harmonic and zero otherwise,
for harmonics and for labels; and the product formula, which writes the mean of a
sesquilinear form at two wave sums as a double sum of forms with the coefficients.

## Main results

* **definition** `Breakdown.CertCell.Assembly.Internal.torusMean`,
  `Breakdown.CertCell.Assembly.Internal.IsTorusIntegrable`: the mean, and integrability on
  the box of time and angle.
* **definition** `Breakdown.CertCell.Assembly.Internal.waveSum`,
  `Breakdown.CertCell.Assembly.Internal.torusCoef`: the wave sum of a family of mode vectors,
  and the coefficient of a matrix function at a label.
* **definition** `Breakdown.CertCell.Assembly.Internal.TorusProductStatement`: for a matrix
  function with integrable entries, the mean of `pairSesq (M τ φ)` at the wave sums of `X`
  over `S` and of `Y` over `T` is `∑ ι ∈ S, ∑ ι' ∈ T, pairSesq (torusCoef m M (ι - ι'))`
  at `X ι`, `Y ι'`.
* **definition** `Breakdown.CertCell.Assembly.Internal.TorusFacts`: the structure with the
  seven propositions as fields.
* **definition** `Breakdown.CertCell.Assembly.Internal.TorusMeanAddStatement`,
  `Breakdown.CertCell.Assembly.Internal.TorusMeanSumStatement`,
  `Breakdown.CertCell.Assembly.Internal.TorusMeanReMonoStatement`,
  `Breakdown.CertCell.Assembly.Internal.TorusBoundedIntegrableStatement`,
  `Breakdown.CertCell.Assembly.Internal.TorusHarmonicMeanStatement`,
  `Breakdown.CertCell.Assembly.Internal.TorusLabelMeanStatement`: the other six propositions.

The module has only these definitions.

* **general lemma** `Breakdown.CertCell.Assembly.Internal.torusMean_const_mul`,
  `Breakdown.CertCell.Assembly.Internal.torusIntegrable_add`,
  `Breakdown.CertCell.Assembly.Internal.isTorusIntegrable_sum`,
  `Breakdown.CertCell.Assembly.Internal.torusInt_of_cont`,
  `Breakdown.CertCell.Assembly.Internal.long_product_re` and 1 more, in the last section of the
  file: basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.CertCell.MeanStretchModeSum` for the phases and
the measure on the box. The propositions are proved in
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelTorusMeanFacts`. The definitions are
used by the modules of the model stage and of the sharp stage, and by the row expansion
(`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestTorus`).

The module uses the shared lemmas `Breakdown.CellCert.CellEnergy.matrixSesq` of
`NavierStokes.Unforced.FracCell.StatementDefs`.

## What stays open

Apart from the basic lemmas of its last section, the module states propositions and proves nothing.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

open Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation

def torusMean (f : ℝ → ℝ → ℂ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f τ φ

def IsTorusIntegrable (f : ℝ → ℝ → ℂ) : Prop :=
  Integrable (fun z : ℝ × ℝ => f z.1 z.2) boxMeasure

def waveSum (m : ℕ) (S : Finset (ℤ × ℤ)) (X : ℤ × ℤ → Fin 12 → ℂ) (τ φ : ℝ) : Fin 12 → ℂ :=
  fun j => ∑ ι ∈ S, labelPhase m ι τ φ * X ι j

def torusCoef (m : ℕ) (M : ℝ → ℝ → Matrix (Fin 12) (Fin 12) ℂ) (α : ℤ × ℤ) : Matrix (Fin 12) (Fin 12) ℂ :=
  fun i j => torusMean (fun τ φ => (starRingEnd ℂ) (labelPhase m α τ φ) * M τ φ i j)

def TorusMeanAddStatement : Prop :=
  ∀ f g : ℝ → ℝ → ℂ, IsTorusIntegrable f → IsTorusIntegrable g →
    torusMean (fun τ φ => f τ φ + g τ φ) = torusMean f + torusMean g

def TorusMeanSumStatement : Prop :=
  ∀ (S : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℝ → ℝ → ℂ), (∀ s ∈ S, IsTorusIntegrable (f s)) →
    torusMean (fun τ φ => ∑ s ∈ S, f s τ φ) = ∑ s ∈ S, torusMean (f s)

def TorusMeanReMonoStatement : Prop :=
  ∀ f g : ℝ → ℝ → ℂ, IsTorusIntegrable f → IsTorusIntegrable g →
    (∀ τ φ : ℝ, 0 < τ → τ ≤ 1 → 0 < φ → φ ≤ 2 * Real.pi → (f τ φ).re ≤ (g τ φ).re) →
    (torusMean f).re ≤ (torusMean g).re

def TorusBoundedIntegrableStatement : Prop :=
  ∀ f : ℝ → ℝ → ℂ, AEStronglyMeasurable (fun z : ℝ × ℝ => f z.1 z.2) boxMeasure →
    (∃ C : ℝ, ∀ τ φ : ℝ, 0 < τ → τ ≤ 1 → 0 < φ → φ ≤ 2 * Real.pi → ‖f τ φ‖ ≤ C) → IsTorusIntegrable f

def TorusHarmonicMeanStatement : Prop :=
  ∀ β : ℤ × ℤ, torusMean (fun τ φ => phase β τ φ) = if β = 0 then 1 else 0

def TorusLabelMeanStatement : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ α : ℤ × ℤ, torusMean (fun τ φ => (starRingEnd ℂ) (labelPhase m α τ φ)) = if α = 0 then 1 else 0

/-- The proposition that the mean over time and angle of a sesquilinear form at two wave sums is a
double sum of forms with the coefficients of its matrix. Precisely, for a matrix function `M` with
integrable entries (`IsTorusIntegrable`), `torusMean` of `matrixSesq (M τ φ)` at `waveSum m S X τ φ`
and `waveSum m T Y τ φ` is `∑ ι ∈ S, ∑ ι' ∈ T, matrixSesq (torusCoef m M (ι - ι')) (X ι) (Y ι')`. -/
def TorusProductStatement : Prop :=
  ∀ (m : ℕ) (M : ℝ → ℝ → Matrix (Fin 12) (Fin 12) ℂ) (S T : Finset (ℤ × ℤ)) (X Y : ℤ × ℤ → Fin 12 → ℂ),
    (∀ i j, IsTorusIntegrable (fun τ φ => M τ φ i j)) →
    torusMean (fun τ φ => CellCert.CellEnergy.matrixSesq (M τ φ) (waveSum m S X τ φ) (waveSum m T Y τ φ))
      = ∑ ι ∈ S, ∑ ι' ∈ T, CellCert.CellEnergy.matrixSesq (torusCoef m M (ι - ι')) (X ι) (Y ι')

/-- The structure that collects seven propositions about the mean `torusMean` over a period of time
and the angle. They are additivity for two functions and for finite sums, monotonicity of the real
part, integrability of bounded measurable functions, the mean of a phase for harmonics and for
labels, and the product formula. The fields are `add`, `sum`, `re_mono`, `bounded`, `harmonic_mean`,
`label_mean` and `product`. -/
structure TorusFacts : Prop where
  add : TorusMeanAddStatement
  sum : TorusMeanSumStatement
  re_mono : TorusMeanReMonoStatement
  bounded : TorusBoundedIntegrableStatement
  harmonic_mean : TorusHarmonicMeanStatement
  label_mean : TorusLabelMeanStatement
  product : TorusProductStatement

end Internal

end Assembly

end CertCell

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.Assembly.Internal

open Filter Topology Matrix in
open scoped ComplexConjugate in
/-- If `(τ, φ) ↦ f τ φ` is continuous on `ℝ × ℝ`, then `f : ℝ → ℝ → ℂ` is torus integrable
(`IsTorusIntegrable`): integrable on the box `(0, 1] × (0, 2π]`. -/
theorem torusInt_of_cont (f : ℝ → ℝ → ℂ) (hf : Continuous fun z : ℝ × ℝ => f z.1 z.2) :
    IsTorusIntegrable f :=
  Coercive.Internal.ModeRotation.integrable_box_of_continuous hf

section

open MeasureTheory

/-- A finite sum of torus-integrable functions is torus integrable: if `f s` is torus integrable
(`IsTorusIntegrable`) for every `s` in the finite set `S`, then so is
`(τ, φ) ↦ ∑ s ∈ S, f s τ φ`. -/
theorem isTorusIntegrable_sum {σ : Type*} (S : Finset σ) (f : σ → ℝ → ℝ → ℂ) (hf : ∀ s ∈ S, IsTorusIntegrable (f s)) :
    IsTorusIntegrable (fun τ φ => ∑ s ∈ S, f s τ φ) := by
  unfold IsTorusIntegrable
  have := integrable_finsetSum S (fun s hs => hf s hs)
  simpa [Finset.sum_apply] using this

/-- If `f`, `g : ℝ → ℝ → ℂ` are torus integrable (`IsTorusIntegrable`), that is, integrable on the
box `(0, 1] × (0, 2π]`, then so is `(τ, φ) ↦ f τ φ + g τ φ`. -/
theorem torusIntegrable_add {f g : ℝ → ℝ → ℂ} (hf : IsTorusIntegrable f) (hg : IsTorusIntegrable g) :
    IsTorusIntegrable (fun τ φ => f τ φ + g τ φ) := Integrable.add hf hg

/-- For every complex `c` and every `f : ℝ → ℝ → ℂ`,
`torusMean (fun τ φ => c * f τ φ) = c * torusMean f`, where `torusMean f` is `1 / (2 * π)`
times `∫ τ in 0..1, ∫ φ in 0..2 * π, f τ φ`. No integrability is assumed. -/
theorem torusMean_const_mul (c : ℂ) (f : ℝ → ℝ → ℂ) : torusMean (fun τ φ => c * f τ φ) = c * torusMean f := by
  unfold torusMean
  simp only [intervalIntegral.integral_const_mul]
  ring

/-- Assume `TorusFacts` and let every entry of `M : ℝ → ℝ → Matrix (Fin 12) (Fin 12) ℂ` be torus
integrable. Then for finite sets `S`, `T` of labels and families `X`, `Y` of vectors,
`∑ ι ∈ S, ∑ ι' ∈ T, (pairSesq (torusCoef m M (ι - ι')) (X ι) (Y ι')).re` is the real part of
the torus mean of `pairSesq (M τ φ) (waveSum m S X τ φ) (waveSum m T Y τ φ)`. -/
theorem long_product_re (hT : TorusFacts) (m : ℕ) {M : ℝ → ℝ → Matrix (Fin 12) (Fin 12) ℂ}
    (hM : ∀ i j, IsTorusIntegrable (fun τ φ => M τ φ i j)) (S T : Finset (ℤ × ℤ)) (X Y : ℤ × ℤ → Fin 12 → ℂ) :
    ∑ ι ∈ S, ∑ ι' ∈ T, (CellCert.CellEnergy.matrixSesq (torusCoef m M (ι - ι')) (X ι) (Y ι')).re
      = (torusMean (fun τ φ => CellCert.CellEnergy.matrixSesq (M τ φ) (waveSum m S X τ φ) (waveSum m T Y τ φ))).re := by
  rw [hT.product m M S T X Y hM, Complex.re_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Complex.re_sum]

/-- The form `pairSesq M U V = ∑ i, ∑ j, conj (U i) * M i j * V j` on `ℂ¹²` is additive in its
second vector: `pairSesq M U (V + V') = pairSesq M U V + pairSesq M U V'`. -/
theorem pairSesq_add_right (M : Matrix (Fin 12) (Fin 12) ℂ) (U V V' : Fin 12 → ℂ) :
    CellCert.CellEnergy.matrixSesq M U (V + V') = CellCert.CellEnergy.matrixSesq M U V + CellCert.CellEnergy.matrixSesq M U V' := by
  simp only [CellCert.CellEnergy.matrixSesq, Pi.add_apply, mul_add, Finset.sum_add_distrib]

end

end Breakdown.CertCell.Assembly.Internal
