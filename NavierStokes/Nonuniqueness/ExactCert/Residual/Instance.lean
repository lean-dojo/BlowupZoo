/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.ConvRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.QuotRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SwirlRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.IdentRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.CosRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Weights

/-!
# The angular tables for 350 angular modes and 1410 panels

## Motivation

The row program is stated for any tables `ThetaTables L P`. Which tables does the certificate of the
November profile use?

## The idea

`tables` joins the stored rows: the trigonometric literal of mesh 1410, the conversion rows in slots
of 1640 bits, the quotient rows in slots of 1648 bits with the bound `2^1411`, the swirl and
identity rows, the cosine and sine rows of the frequencies below 702, and the weight bounds. The
integer factors of the third stage are at most `2^19` and its bias is `2^272`.

## Main results

* `tables` (one example): the tables `ThetaTables 350 1410`.

## Relations

Level 8's tables are fixed in its program (`Profile/ResidualProgram.lean`): slots of 840 and 856
bits, the bounds `2^618` and `2^17`, the bias `2^272`. `Residual.Sound` proves `tables.Sound` from
the kernel checks of the rows.

## What stays open

Nothing is proved here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- The angular tables of the residual certificate of the November profile: 350 angular modes, 1410
panels in `θ`. -/
def tables : ThetaTables 350 1410 where
  lit := trigTableLiteral1410
  wc := 1640
  wq := 1648
  qb := 2 ^ 1411
  cb := 2 ^ 19
  bias := 2 ^ 272
  conv := convRows
  quot := quotRows
  swirl := swirlRows
  ident := identRows
  cos := cosRows
  sin := sinRows
  weight := weightRow

end NavierStokes.Nonuniqueness.Exact.Residual
