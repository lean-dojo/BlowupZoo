/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.Table

/-!
# Reading the rows of Proposition 4.11

Proposition 4.11 of the manuscript, as `LadderBounds`, holds a table of ladder rows `E1` to `E7`
for the skeleton readout on every stage window `[t_in l, t_b l]`. Each lemma here reads one row off
the table at a given order `n` and stage `l ≥ 1`, with the clock `X = Λ Γ`, in the form Proposition
4.20 consumes. The rows cover the angle gaps, the covector lengths, the landed amplitudes and
vorticities, the tilts by phase, the top pair, the pair angles, the gradient amplitudes and the
stirring angle.
-/

public section

noncomputable section
open Set



namespace AffineCore.TimeRegularity

open SkeletonReadout Ladders

namespace TransferAux

/-- Row E1 of Proposition 4.11 at stage `l`: the angle gaps `ϑ_q` and their ladders. -/
theorem transfer_row_E1 {W : StageWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ}
    (hI : LadderBounds W P B ε N1 k S C) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    RowE1 W C n l (S.tIn l) (S.tB l) (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma
      (S.sTilt P N1 k) S.vartheta :=
  ((hI n).2.2 l hl).1

/-- Row E2 of Proposition 4.11 at stage `l` for the covector lengths `‖ζ_q‖` and their inverses. -/
theorem transfer_row_E2zeta {W : StageWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ}
    (hI : LadderBounds W P B ε N1 k S C) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    RowE2zeta W C n l (S.tIn l) (S.tB l) (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
      S.sigma (S.Gam P N1 k) (fun q t ↦ ‖S.zeta q t‖) :=
  ((hI n).2.2 l hl).2.2.1

/-- Row E3 of Proposition 4.11 at stage `l`: the amplitudes `-Θ_q` of the landed layers. -/
theorem transfer_row_E3 {W : StageWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ}
    (hI : LadderBounds W P B ε N1 k S C) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    RowE3 ε C n l (S.tIn l) (S.tB l) (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
      S.sigma S.tB S.Pamp :=
  ((hI n).2.2 l hl).2.2.2.1

/-- Row E4 of Proposition 4.11 at stage `l`: the vorticities `Ω_p` of the landed layers. -/
theorem transfer_row_E4 {W : StageWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ}
    (hI : LadderBounds W P B ε N1 k S C) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    RowE4 W C n l (S.tIn l) (S.tB l) (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
      S.sigma S.Omega :=
  ((hI n).2.2 l hl).2.2.2.2.1

/-- Row E5 of Proposition 4.11 at stage `l`: the tilts phase by phase. -/
theorem transfer_row_E5 {W : StageWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ}
    (hI : LadderBounds W P B ε N1 k S C) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    RowE5 W P ε C n l S.tIn S.tA S.tOne S.tB (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
      (S.sTilt P N1 k) (S.varpi P N1 k) S.tilt :=
  ((hI n).2.2 l hl).2.2.2.2.2.1

/-- Row E6 of Proposition 4.11 at stage `l`: the top pair `(Θ, Ω̂)` of the newest layer. -/
theorem transfer_row_E6 {W : StageWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ}
    (hI : LadderBounds W P B ε N1 k S C) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    RowE6 W C n l (S.tIn l) (S.tB l) (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Pamp
      (S.Ytop P N1) :=
  ((hI n).2.2 l hl).2.2.2.2.2.2.1

/-- Row E7 of Proposition 4.11 at stage `l` for the angles `θ_{p,k}` between layers. -/
theorem transfer_row_E7theta {W : StageWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ}
    (hI : LadderBounds W P B ε N1 k S C) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    RowE7theta W P ε C n l (S.tIn l) (S.tB l) (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
      S.sigma (S.sTilt P N1 k) S.thetaPair :=
  ((hI n).2.2 l hl).2.2.2.2.2.2.2.1

/-- Row E7 of Proposition 4.11 at stage `l` for the gradient amplitudes `Aamp q`. -/
theorem transfer_row_E7A {W : StageWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ}
    (hI : LadderBounds W P B ε N1 k S C) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    RowE7A W ε C n l (S.tIn l) (S.tB l) (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma
      (S.Gam P N1 k) (S.Aamp P N1) :=
  ((hI n).2.2 l hl).2.2.2.2.2.2.2.2.1

/-- Row E7 of Proposition 4.11 at stage `l` for the stirring angle `ψ`. -/
theorem transfer_row_E7psi {W : StageWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ}
    (hI : LadderBounds W P B ε N1 k S C) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    RowE7psi P C n l (S.tIn l) (S.tB l) (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
      (S.varpi P N1 k) S.psi :=
  ((hI n).2.2 l hl).2.2.2.2.2.2.2.2.2.2

end TransferAux

end AffineCore.TimeRegularity

end
