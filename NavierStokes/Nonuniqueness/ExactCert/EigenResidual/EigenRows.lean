/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenRadRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPolRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenSwRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPrRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenA0Rows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenB0Rows

/-!
# The data rows of the November eigenpair

## Motivation

The row program of the eigenpair residual reads the stored eigenfunction as six families of packed
rows. Which are they?

## The idea

The radial coefficients of `up_eig.mat` are split into column 0 (`eigenA0`, 300 rows of one slot)
and the columns `l ≥ 1` (`eigenRad`, 300 rows of 150 slots with slot 0 empty). The polar
coefficients are not read from the file: they are the rounded overwrite of the radial ones by the
divergence relation, `eigenB0` for column 0 and `eigenPol` for the later columns, 301 rows each. The
swirl (`eigenSw`) and the pressure (`eigenPr`) are read as they are. All numbers are numerators on
the grid `2^-120` in biased slots of 224 bits.

## Main results

* `eigenRad`, `eigenPol`, `eigenSw`, `eigenPr`, `eigenA0`, `eigenB0` (one example, the November
  eigenpair): the six families, each in its own module.

## Relations

The words are `Data.Eigenpair` of the November data, read by `Data.word`. The row programs are in
`EigenResidual.EigenDataRows` and `Residual.DataRows`. The (4.65) certificate stores the rows of the
profile the same way (`ExactCert/Residual/RadRows.lean`). `EigenResidual.EigenRows` joins the
families. `EigenResidual.RowBounds` reads the rows.

## What stays open

Nothing is proved here. The checks of the rows against the words are in
`EigenResidual.EigenRadChecks`, `EigenSwChecks`, `EigenPrChecks` and `EigenA0Checks`, the guard of
the polar rows in `EigenPolChecks`, and the equations of the polar rows with the rounded stencils of
the radial rows in `EigenResidual.PolarRowChecks`.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/
