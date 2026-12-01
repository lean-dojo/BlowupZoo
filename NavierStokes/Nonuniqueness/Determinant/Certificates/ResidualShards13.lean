/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes26
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes27
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 650 to 699

The stored packed pairings of the node `650 + i` (`resNodeLitG13 i`) and the checks of the nodes 650
to 699 (`Certificates/ResidualNodes/Nodes26` to `Nodes27`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `650 + i`. -/
def resNodeLitG13 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode650
          else
            if i < 2 then
              resNode651
            else
              resNode652
        else
          if i < 4 then
            resNode653
          else
            if i < 5 then
              resNode654
            else
              resNode655
      else
        if i < 9 then
          if i < 7 then
            resNode656
          else
            if i < 8 then
              resNode657
            else
              resNode658
        else
          if i < 10 then
            resNode659
          else
            if i < 11 then
              resNode660
            else
              resNode661
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode662
          else
            if i < 14 then
              resNode663
            else
              resNode664
        else
          if i < 16 then
            resNode665
          else
            if i < 17 then
              resNode666
            else
              resNode667
      else
        if i < 21 then
          if i < 19 then
            resNode668
          else
            if i < 20 then
              resNode669
            else
              resNode670
        else
          if i < 23 then
            if i < 22 then
              resNode671
            else
              resNode672
          else
            if i < 24 then
              resNode673
            else
              resNode674
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode675
          else
            if i < 27 then
              resNode676
            else
              resNode677
        else
          if i < 29 then
            resNode678
          else
            if i < 30 then
              resNode679
            else
              resNode680
      else
        if i < 34 then
          if i < 32 then
            resNode681
          else
            if i < 33 then
              resNode682
            else
              resNode683
        else
          if i < 35 then
            resNode684
          else
            if i < 36 then
              resNode685
            else
              resNode686
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode687
          else
            if i < 39 then
              resNode688
            else
              resNode689
        else
          if i < 41 then
            resNode690
          else
            if i < 42 then
              resNode691
            else
              resNode692
      else
        if i < 46 then
          if i < 44 then
            resNode693
          else
            if i < 45 then
              resNode694
            else
              resNode695
        else
          if i < 48 then
            if i < 47 then
              resNode696
            else
              resNode697
          else
            if i < 49 then
              resNode698
            else
              resNode699

/-- For `i < 50`, node `650 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG13 i`. -/
theorem resShard13_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (650 + i))
      (fun v ↦ residualKernel.profStage1 v (650 + i)) (650 + i) (resNodeLitG13 i) = true := by
  interval_cases i
  · exact resNode650_check
  · exact resNode651_check
  · exact resNode652_check
  · exact resNode653_check
  · exact resNode654_check
  · exact resNode655_check
  · exact resNode656_check
  · exact resNode657_check
  · exact resNode658_check
  · exact resNode659_check
  · exact resNode660_check
  · exact resNode661_check
  · exact resNode662_check
  · exact resNode663_check
  · exact resNode664_check
  · exact resNode665_check
  · exact resNode666_check
  · exact resNode667_check
  · exact resNode668_check
  · exact resNode669_check
  · exact resNode670_check
  · exact resNode671_check
  · exact resNode672_check
  · exact resNode673_check
  · exact resNode674_check
  · exact resNode675_check
  · exact resNode676_check
  · exact resNode677_check
  · exact resNode678_check
  · exact resNode679_check
  · exact resNode680_check
  · exact resNode681_check
  · exact resNode682_check
  · exact resNode683_check
  · exact resNode684_check
  · exact resNode685_check
  · exact resNode686_check
  · exact resNode687_check
  · exact resNode688_check
  · exact resNode689_check
  · exact resNode690_check
  · exact resNode691_check
  · exact resNode692_check
  · exact resNode693_check
  · exact resNode694_check
  · exact resNode695_check
  · exact resNode696_check
  · exact resNode697_check
  · exact resNode698_check
  · exact resNode699_check

end NavierStokes.Nonuniqueness.Determinant
