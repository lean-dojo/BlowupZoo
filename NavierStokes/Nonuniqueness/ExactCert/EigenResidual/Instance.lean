/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddConvRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddQuotRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddSwirlRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddIdentRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Program

/-!
# The conversion tables of the odd layout for 150 angular modes

## Motivation

The row program of the eigenpair residual is stated for any conversion rows `OddTables L`. Which
rows does the certificate of the November eigenpair use?

## The idea

`oddTables` joins the stored rows: the conversion rows in slots of 840 bits, the quotient rows in
slots of 852 bits, the swirl and identity rows in slots of 240 bits. The node rows, the weights and
the bias of the third stage are those of the tables of the profile (`Residual.tables`).

## Main results

* `oddTables` (one example): the tables `OddTables 150`.

## Relations

The (4.65) certificate has `tables : ThetaTables 350 1410` (`ExactCert/Residual/Instance.lean`).
`EigenResidual.RowBounds` uses both.

## What stays open

Nothing is proved here. The facts about the rows that make the program correct are `oddTables_sound`
(`EigenResidual.OddSound`) and `oddTables_fits` (`EigenResidual.OddFits`).

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The conversion tables of the residual certificate of the November eigenpair: 150 odd angular
modes. -/
def oddTables : OddTables 150 where
  wc := 840
  wq := 852
  conv := oddConvRows
  quot := oddQuotRows
  swirl := oddSwirlRows
  ident := oddIdentRows

end NavierStokes.Nonuniqueness.Exact.EigenResidual
