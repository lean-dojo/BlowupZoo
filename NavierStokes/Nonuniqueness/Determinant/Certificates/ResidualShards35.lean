/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes70
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes71
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1750 to 1799

The stored packed pairings of the node `1750 + i` (`resNodeLitG35 i`) and the checks of the nodes
1750 to 1799 (`Certificates/ResidualNodes/Nodes70` to `Nodes71`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1750 + i`. -/
def resNodeLitG35 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode1750
          else
            if i < 2 then
              resNode1751
            else
              resNode1752
        else
          if i < 4 then
            resNode1753
          else
            if i < 5 then
              resNode1754
            else
              resNode1755
      else
        if i < 9 then
          if i < 7 then
            resNode1756
          else
            if i < 8 then
              resNode1757
            else
              resNode1758
        else
          if i < 10 then
            resNode1759
          else
            if i < 11 then
              resNode1760
            else
              resNode1761
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode1762
          else
            if i < 14 then
              resNode1763
            else
              resNode1764
        else
          if i < 16 then
            resNode1765
          else
            if i < 17 then
              resNode1766
            else
              resNode1767
      else
        if i < 21 then
          if i < 19 then
            resNode1768
          else
            if i < 20 then
              resNode1769
            else
              resNode1770
        else
          if i < 23 then
            if i < 22 then
              resNode1771
            else
              resNode1772
          else
            if i < 24 then
              resNode1773
            else
              resNode1774
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode1775
          else
            if i < 27 then
              resNode1776
            else
              resNode1777
        else
          if i < 29 then
            resNode1778
          else
            if i < 30 then
              resNode1779
            else
              resNode1780
      else
        if i < 34 then
          if i < 32 then
            resNode1781
          else
            if i < 33 then
              resNode1782
            else
              resNode1783
        else
          if i < 35 then
            resNode1784
          else
            if i < 36 then
              resNode1785
            else
              resNode1786
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode1787
          else
            if i < 39 then
              resNode1788
            else
              resNode1789
        else
          if i < 41 then
            resNode1790
          else
            if i < 42 then
              resNode1791
            else
              resNode1792
      else
        if i < 46 then
          if i < 44 then
            resNode1793
          else
            if i < 45 then
              resNode1794
            else
              resNode1795
        else
          if i < 48 then
            if i < 47 then
              resNode1796
            else
              resNode1797
          else
            if i < 49 then
              resNode1798
            else
              resNode1799

/-- For `i < 50`, node `1750 + i` satisfies the residual coefficient bounds, profile-series
guards and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG35 i`. -/
theorem resShard35_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1750 + i))
      (fun v ↦ residualKernel.profStage1 v (1750 + i)) (1750 + i) (resNodeLitG35 i) = true := by
  interval_cases i
  · exact resNode1750_check
  · exact resNode1751_check
  · exact resNode1752_check
  · exact resNode1753_check
  · exact resNode1754_check
  · exact resNode1755_check
  · exact resNode1756_check
  · exact resNode1757_check
  · exact resNode1758_check
  · exact resNode1759_check
  · exact resNode1760_check
  · exact resNode1761_check
  · exact resNode1762_check
  · exact resNode1763_check
  · exact resNode1764_check
  · exact resNode1765_check
  · exact resNode1766_check
  · exact resNode1767_check
  · exact resNode1768_check
  · exact resNode1769_check
  · exact resNode1770_check
  · exact resNode1771_check
  · exact resNode1772_check
  · exact resNode1773_check
  · exact resNode1774_check
  · exact resNode1775_check
  · exact resNode1776_check
  · exact resNode1777_check
  · exact resNode1778_check
  · exact resNode1779_check
  · exact resNode1780_check
  · exact resNode1781_check
  · exact resNode1782_check
  · exact resNode1783_check
  · exact resNode1784_check
  · exact resNode1785_check
  · exact resNode1786_check
  · exact resNode1787_check
  · exact resNode1788_check
  · exact resNode1789_check
  · exact resNode1790_check
  · exact resNode1791_check
  · exact resNode1792_check
  · exact resNode1793_check
  · exact resNode1794_check
  · exact resNode1795_check
  · exact resNode1796_check
  · exact resNode1797_check
  · exact resNode1798_check
  · exact resNode1799_check

end NavierStokes.Nonuniqueness.Determinant
