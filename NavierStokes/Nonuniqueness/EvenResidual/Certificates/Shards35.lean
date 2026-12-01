/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes70
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes71
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1750 to 1799

The stored packed pairings of the node `1750 + i` (`evNodeLitG35 i`) and the checks of the nodes
1750 to 1799 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1750 + i`. -/
def evNodeLitG35 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode1750
          else
            if i < 2 then
              evNode1751
            else
              evNode1752
        else
          if i < 4 then
            evNode1753
          else
            if i < 5 then
              evNode1754
            else
              evNode1755
      else
        if i < 9 then
          if i < 7 then
            evNode1756
          else
            if i < 8 then
              evNode1757
            else
              evNode1758
        else
          if i < 10 then
            evNode1759
          else
            if i < 11 then
              evNode1760
            else
              evNode1761
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode1762
          else
            if i < 14 then
              evNode1763
            else
              evNode1764
        else
          if i < 16 then
            evNode1765
          else
            if i < 17 then
              evNode1766
            else
              evNode1767
      else
        if i < 21 then
          if i < 19 then
            evNode1768
          else
            if i < 20 then
              evNode1769
            else
              evNode1770
        else
          if i < 23 then
            if i < 22 then
              evNode1771
            else
              evNode1772
          else
            if i < 24 then
              evNode1773
            else
              evNode1774
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode1775
          else
            if i < 27 then
              evNode1776
            else
              evNode1777
        else
          if i < 29 then
            evNode1778
          else
            if i < 30 then
              evNode1779
            else
              evNode1780
      else
        if i < 34 then
          if i < 32 then
            evNode1781
          else
            if i < 33 then
              evNode1782
            else
              evNode1783
        else
          if i < 35 then
            evNode1784
          else
            if i < 36 then
              evNode1785
            else
              evNode1786
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode1787
          else
            if i < 39 then
              evNode1788
            else
              evNode1789
        else
          if i < 41 then
            evNode1790
          else
            if i < 42 then
              evNode1791
            else
              evNode1792
      else
        if i < 46 then
          if i < 44 then
            evNode1793
          else
            if i < 45 then
              evNode1794
            else
              evNode1795
        else
          if i < 48 then
            if i < 47 then
              evNode1796
            else
              evNode1797
          else
            if i < 49 then
              evNode1798
            else
              evNode1799

/-- For `i < 50`, the stored values of node `1750 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG35 i`. -/
theorem evShard35_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1750 + i))
      (fun v ↦ evenKernel.profStage1 v (1750 + i)) (1750 + i) (evNodeLitG35 i) = true := by
  interval_cases i
  · exact evNode1750_check
  · exact evNode1751_check
  · exact evNode1752_check
  · exact evNode1753_check
  · exact evNode1754_check
  · exact evNode1755_check
  · exact evNode1756_check
  · exact evNode1757_check
  · exact evNode1758_check
  · exact evNode1759_check
  · exact evNode1760_check
  · exact evNode1761_check
  · exact evNode1762_check
  · exact evNode1763_check
  · exact evNode1764_check
  · exact evNode1765_check
  · exact evNode1766_check
  · exact evNode1767_check
  · exact evNode1768_check
  · exact evNode1769_check
  · exact evNode1770_check
  · exact evNode1771_check
  · exact evNode1772_check
  · exact evNode1773_check
  · exact evNode1774_check
  · exact evNode1775_check
  · exact evNode1776_check
  · exact evNode1777_check
  · exact evNode1778_check
  · exact evNode1779_check
  · exact evNode1780_check
  · exact evNode1781_check
  · exact evNode1782_check
  · exact evNode1783_check
  · exact evNode1784_check
  · exact evNode1785_check
  · exact evNode1786_check
  · exact evNode1787_check
  · exact evNode1788_check
  · exact evNode1789_check
  · exact evNode1790_check
  · exact evNode1791_check
  · exact evNode1792_check
  · exact evNode1793_check
  · exact evNode1794_check
  · exact evNode1795_check
  · exact evNode1796_check
  · exact evNode1797_check
  · exact evNode1798_check
  · exact evNode1799_check

end NavierStokes.Nonuniqueness.EvenResidual
