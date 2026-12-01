/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes26
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes27
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 650 to 699

The stored packed pairings of the node `650 + i` (`evNodeLitG13 i`) and the checks of the nodes 650
to 699 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `650 + i`. -/
def evNodeLitG13 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode650
          else
            if i < 2 then
              evNode651
            else
              evNode652
        else
          if i < 4 then
            evNode653
          else
            if i < 5 then
              evNode654
            else
              evNode655
      else
        if i < 9 then
          if i < 7 then
            evNode656
          else
            if i < 8 then
              evNode657
            else
              evNode658
        else
          if i < 10 then
            evNode659
          else
            if i < 11 then
              evNode660
            else
              evNode661
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode662
          else
            if i < 14 then
              evNode663
            else
              evNode664
        else
          if i < 16 then
            evNode665
          else
            if i < 17 then
              evNode666
            else
              evNode667
      else
        if i < 21 then
          if i < 19 then
            evNode668
          else
            if i < 20 then
              evNode669
            else
              evNode670
        else
          if i < 23 then
            if i < 22 then
              evNode671
            else
              evNode672
          else
            if i < 24 then
              evNode673
            else
              evNode674
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode675
          else
            if i < 27 then
              evNode676
            else
              evNode677
        else
          if i < 29 then
            evNode678
          else
            if i < 30 then
              evNode679
            else
              evNode680
      else
        if i < 34 then
          if i < 32 then
            evNode681
          else
            if i < 33 then
              evNode682
            else
              evNode683
        else
          if i < 35 then
            evNode684
          else
            if i < 36 then
              evNode685
            else
              evNode686
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode687
          else
            if i < 39 then
              evNode688
            else
              evNode689
        else
          if i < 41 then
            evNode690
          else
            if i < 42 then
              evNode691
            else
              evNode692
      else
        if i < 46 then
          if i < 44 then
            evNode693
          else
            if i < 45 then
              evNode694
            else
              evNode695
        else
          if i < 48 then
            if i < 47 then
              evNode696
            else
              evNode697
          else
            if i < 49 then
              evNode698
            else
              evNode699

/-- For `i < 50`, the stored values of node `650 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG13 i`. -/
theorem evShard13_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (650 + i))
      (fun v ↦ evenKernel.profStage1 v (650 + i)) (650 + i) (evNodeLitG13 i) = true := by
  interval_cases i
  · exact evNode650_check
  · exact evNode651_check
  · exact evNode652_check
  · exact evNode653_check
  · exact evNode654_check
  · exact evNode655_check
  · exact evNode656_check
  · exact evNode657_check
  · exact evNode658_check
  · exact evNode659_check
  · exact evNode660_check
  · exact evNode661_check
  · exact evNode662_check
  · exact evNode663_check
  · exact evNode664_check
  · exact evNode665_check
  · exact evNode666_check
  · exact evNode667_check
  · exact evNode668_check
  · exact evNode669_check
  · exact evNode670_check
  · exact evNode671_check
  · exact evNode672_check
  · exact evNode673_check
  · exact evNode674_check
  · exact evNode675_check
  · exact evNode676_check
  · exact evNode677_check
  · exact evNode678_check
  · exact evNode679_check
  · exact evNode680_check
  · exact evNode681_check
  · exact evNode682_check
  · exact evNode683_check
  · exact evNode684_check
  · exact evNode685_check
  · exact evNode686_check
  · exact evNode687_check
  · exact evNode688_check
  · exact evNode689_check
  · exact evNode690_check
  · exact evNode691_check
  · exact evNode692_check
  · exact evNode693_check
  · exact evNode694_check
  · exact evNode695_check
  · exact evNode696_check
  · exact evNode697_check
  · exact evNode698_check
  · exact evNode699_check

end NavierStokes.Nonuniqueness.EvenResidual
