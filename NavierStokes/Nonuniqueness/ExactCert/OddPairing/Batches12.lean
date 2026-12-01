/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0960
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0961
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0962
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0963
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0964
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0965
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0966
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0967
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0968
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0969
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0970
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0971
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0972
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0973
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0974
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0975
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0976
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0977
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0978
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0979
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0980
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0981
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0982
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0983
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0984
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0985
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0986
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0987
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0988
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0989
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0990
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0991
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0992
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0993
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0994
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0995
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0996
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0997
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0998
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0999
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes1000
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes1001
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes1002
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes1003
public import CAS.Cert.Shard
public meta import CAS.Cert.Shard
import Mathlib.Tactic.IntervalCases

/-!
# The nodes of the modules `960` to `1003` of the pairings of the odd residual columns

## Motivation

The modules `Nodes0960.lean` to `Nodes1003.lean` of the family for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
test 8 nodes of the mesh `2008` each. Which function gives the stored value of a node of
one of these modules, and do its 8 nodes pass with it?

## The idea

`nodeBatch<t> i` selects the stored value of the node `8 t + i` by a tree of comparisons,
and the two kernel tests of each of the 8 nodes are put together by cases on `i`. No
number is evaluated here.

## Main results

One example (the November data).

* `nodeBatch0960` to `nodeBatch1003`: the stored values of the nodes of a module.
* `nodeBatch0960_check` to `nodeBatch1003_check`: `NodeChecks (8 t + i) (nodeBatch<t> i)`
  for `i < 8`.

## Relations

`NodeChecks` (`NodeCheck.lean`); the theorems `node<a>_first`, `_second` are those of the
modules of nodes. `NodesAll.lean` joins the 13 modules of this kind.

## What stays open

That the passed tests enclose the integrals is not part of this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `7680 + i`, `i < 8`. -/
def nodeBatch0960 (i : ℕ) : ℕ :=
  (nat_tree% [node7680, node7681, node7682, node7683,
    node7684, node7685, node7686, node7687]) i

/-- The nodes `7680` to `7687` pass the two tests with their stored values. -/
theorem nodeBatch0960_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7680 + i) (nodeBatch0960 i) := by
  interval_cases i
  exacts [⟨node7680_first, node7680_second⟩, ⟨node7681_first, node7681_second⟩,
    ⟨node7682_first, node7682_second⟩, ⟨node7683_first, node7683_second⟩,
    ⟨node7684_first, node7684_second⟩, ⟨node7685_first, node7685_second⟩,
    ⟨node7686_first, node7686_second⟩, ⟨node7687_first, node7687_second⟩]

/-- The stored value of the node `7688 + i`, `i < 8`. -/
def nodeBatch0961 (i : ℕ) : ℕ :=
  (nat_tree% [node7688, node7689, node7690, node7691,
    node7692, node7693, node7694, node7695]) i

/-- The nodes `7688` to `7695` pass the two tests with their stored values. -/
theorem nodeBatch0961_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7688 + i) (nodeBatch0961 i) := by
  interval_cases i
  exacts [⟨node7688_first, node7688_second⟩, ⟨node7689_first, node7689_second⟩,
    ⟨node7690_first, node7690_second⟩, ⟨node7691_first, node7691_second⟩,
    ⟨node7692_first, node7692_second⟩, ⟨node7693_first, node7693_second⟩,
    ⟨node7694_first, node7694_second⟩, ⟨node7695_first, node7695_second⟩]

/-- The stored value of the node `7696 + i`, `i < 8`. -/
def nodeBatch0962 (i : ℕ) : ℕ :=
  (nat_tree% [node7696, node7697, node7698, node7699,
    node7700, node7701, node7702, node7703]) i

/-- The nodes `7696` to `7703` pass the two tests with their stored values. -/
theorem nodeBatch0962_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7696 + i) (nodeBatch0962 i) := by
  interval_cases i
  exacts [⟨node7696_first, node7696_second⟩, ⟨node7697_first, node7697_second⟩,
    ⟨node7698_first, node7698_second⟩, ⟨node7699_first, node7699_second⟩,
    ⟨node7700_first, node7700_second⟩, ⟨node7701_first, node7701_second⟩,
    ⟨node7702_first, node7702_second⟩, ⟨node7703_first, node7703_second⟩]

/-- The stored value of the node `7704 + i`, `i < 8`. -/
def nodeBatch0963 (i : ℕ) : ℕ :=
  (nat_tree% [node7704, node7705, node7706, node7707,
    node7708, node7709, node7710, node7711]) i

/-- The nodes `7704` to `7711` pass the two tests with their stored values. -/
theorem nodeBatch0963_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7704 + i) (nodeBatch0963 i) := by
  interval_cases i
  exacts [⟨node7704_first, node7704_second⟩, ⟨node7705_first, node7705_second⟩,
    ⟨node7706_first, node7706_second⟩, ⟨node7707_first, node7707_second⟩,
    ⟨node7708_first, node7708_second⟩, ⟨node7709_first, node7709_second⟩,
    ⟨node7710_first, node7710_second⟩, ⟨node7711_first, node7711_second⟩]

/-- The stored value of the node `7712 + i`, `i < 8`. -/
def nodeBatch0964 (i : ℕ) : ℕ :=
  (nat_tree% [node7712, node7713, node7714, node7715,
    node7716, node7717, node7718, node7719]) i

/-- The nodes `7712` to `7719` pass the two tests with their stored values. -/
theorem nodeBatch0964_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7712 + i) (nodeBatch0964 i) := by
  interval_cases i
  exacts [⟨node7712_first, node7712_second⟩, ⟨node7713_first, node7713_second⟩,
    ⟨node7714_first, node7714_second⟩, ⟨node7715_first, node7715_second⟩,
    ⟨node7716_first, node7716_second⟩, ⟨node7717_first, node7717_second⟩,
    ⟨node7718_first, node7718_second⟩, ⟨node7719_first, node7719_second⟩]

/-- The stored value of the node `7720 + i`, `i < 8`. -/
def nodeBatch0965 (i : ℕ) : ℕ :=
  (nat_tree% [node7720, node7721, node7722, node7723,
    node7724, node7725, node7726, node7727]) i

/-- The nodes `7720` to `7727` pass the two tests with their stored values. -/
theorem nodeBatch0965_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7720 + i) (nodeBatch0965 i) := by
  interval_cases i
  exacts [⟨node7720_first, node7720_second⟩, ⟨node7721_first, node7721_second⟩,
    ⟨node7722_first, node7722_second⟩, ⟨node7723_first, node7723_second⟩,
    ⟨node7724_first, node7724_second⟩, ⟨node7725_first, node7725_second⟩,
    ⟨node7726_first, node7726_second⟩, ⟨node7727_first, node7727_second⟩]

/-- The stored value of the node `7728 + i`, `i < 8`. -/
def nodeBatch0966 (i : ℕ) : ℕ :=
  (nat_tree% [node7728, node7729, node7730, node7731,
    node7732, node7733, node7734, node7735]) i

/-- The nodes `7728` to `7735` pass the two tests with their stored values. -/
theorem nodeBatch0966_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7728 + i) (nodeBatch0966 i) := by
  interval_cases i
  exacts [⟨node7728_first, node7728_second⟩, ⟨node7729_first, node7729_second⟩,
    ⟨node7730_first, node7730_second⟩, ⟨node7731_first, node7731_second⟩,
    ⟨node7732_first, node7732_second⟩, ⟨node7733_first, node7733_second⟩,
    ⟨node7734_first, node7734_second⟩, ⟨node7735_first, node7735_second⟩]

/-- The stored value of the node `7736 + i`, `i < 8`. -/
def nodeBatch0967 (i : ℕ) : ℕ :=
  (nat_tree% [node7736, node7737, node7738, node7739,
    node7740, node7741, node7742, node7743]) i

/-- The nodes `7736` to `7743` pass the two tests with their stored values. -/
theorem nodeBatch0967_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7736 + i) (nodeBatch0967 i) := by
  interval_cases i
  exacts [⟨node7736_first, node7736_second⟩, ⟨node7737_first, node7737_second⟩,
    ⟨node7738_first, node7738_second⟩, ⟨node7739_first, node7739_second⟩,
    ⟨node7740_first, node7740_second⟩, ⟨node7741_first, node7741_second⟩,
    ⟨node7742_first, node7742_second⟩, ⟨node7743_first, node7743_second⟩]

/-- The stored value of the node `7744 + i`, `i < 8`. -/
def nodeBatch0968 (i : ℕ) : ℕ :=
  (nat_tree% [node7744, node7745, node7746, node7747,
    node7748, node7749, node7750, node7751]) i

/-- The nodes `7744` to `7751` pass the two tests with their stored values. -/
theorem nodeBatch0968_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7744 + i) (nodeBatch0968 i) := by
  interval_cases i
  exacts [⟨node7744_first, node7744_second⟩, ⟨node7745_first, node7745_second⟩,
    ⟨node7746_first, node7746_second⟩, ⟨node7747_first, node7747_second⟩,
    ⟨node7748_first, node7748_second⟩, ⟨node7749_first, node7749_second⟩,
    ⟨node7750_first, node7750_second⟩, ⟨node7751_first, node7751_second⟩]

/-- The stored value of the node `7752 + i`, `i < 8`. -/
def nodeBatch0969 (i : ℕ) : ℕ :=
  (nat_tree% [node7752, node7753, node7754, node7755,
    node7756, node7757, node7758, node7759]) i

/-- The nodes `7752` to `7759` pass the two tests with their stored values. -/
theorem nodeBatch0969_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7752 + i) (nodeBatch0969 i) := by
  interval_cases i
  exacts [⟨node7752_first, node7752_second⟩, ⟨node7753_first, node7753_second⟩,
    ⟨node7754_first, node7754_second⟩, ⟨node7755_first, node7755_second⟩,
    ⟨node7756_first, node7756_second⟩, ⟨node7757_first, node7757_second⟩,
    ⟨node7758_first, node7758_second⟩, ⟨node7759_first, node7759_second⟩]

/-- The stored value of the node `7760 + i`, `i < 8`. -/
def nodeBatch0970 (i : ℕ) : ℕ :=
  (nat_tree% [node7760, node7761, node7762, node7763,
    node7764, node7765, node7766, node7767]) i

/-- The nodes `7760` to `7767` pass the two tests with their stored values. -/
theorem nodeBatch0970_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7760 + i) (nodeBatch0970 i) := by
  interval_cases i
  exacts [⟨node7760_first, node7760_second⟩, ⟨node7761_first, node7761_second⟩,
    ⟨node7762_first, node7762_second⟩, ⟨node7763_first, node7763_second⟩,
    ⟨node7764_first, node7764_second⟩, ⟨node7765_first, node7765_second⟩,
    ⟨node7766_first, node7766_second⟩, ⟨node7767_first, node7767_second⟩]

/-- The stored value of the node `7768 + i`, `i < 8`. -/
def nodeBatch0971 (i : ℕ) : ℕ :=
  (nat_tree% [node7768, node7769, node7770, node7771,
    node7772, node7773, node7774, node7775]) i

/-- The nodes `7768` to `7775` pass the two tests with their stored values. -/
theorem nodeBatch0971_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7768 + i) (nodeBatch0971 i) := by
  interval_cases i
  exacts [⟨node7768_first, node7768_second⟩, ⟨node7769_first, node7769_second⟩,
    ⟨node7770_first, node7770_second⟩, ⟨node7771_first, node7771_second⟩,
    ⟨node7772_first, node7772_second⟩, ⟨node7773_first, node7773_second⟩,
    ⟨node7774_first, node7774_second⟩, ⟨node7775_first, node7775_second⟩]

/-- The stored value of the node `7776 + i`, `i < 8`. -/
def nodeBatch0972 (i : ℕ) : ℕ :=
  (nat_tree% [node7776, node7777, node7778, node7779,
    node7780, node7781, node7782, node7783]) i

/-- The nodes `7776` to `7783` pass the two tests with their stored values. -/
theorem nodeBatch0972_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7776 + i) (nodeBatch0972 i) := by
  interval_cases i
  exacts [⟨node7776_first, node7776_second⟩, ⟨node7777_first, node7777_second⟩,
    ⟨node7778_first, node7778_second⟩, ⟨node7779_first, node7779_second⟩,
    ⟨node7780_first, node7780_second⟩, ⟨node7781_first, node7781_second⟩,
    ⟨node7782_first, node7782_second⟩, ⟨node7783_first, node7783_second⟩]

/-- The stored value of the node `7784 + i`, `i < 8`. -/
def nodeBatch0973 (i : ℕ) : ℕ :=
  (nat_tree% [node7784, node7785, node7786, node7787,
    node7788, node7789, node7790, node7791]) i

/-- The nodes `7784` to `7791` pass the two tests with their stored values. -/
theorem nodeBatch0973_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7784 + i) (nodeBatch0973 i) := by
  interval_cases i
  exacts [⟨node7784_first, node7784_second⟩, ⟨node7785_first, node7785_second⟩,
    ⟨node7786_first, node7786_second⟩, ⟨node7787_first, node7787_second⟩,
    ⟨node7788_first, node7788_second⟩, ⟨node7789_first, node7789_second⟩,
    ⟨node7790_first, node7790_second⟩, ⟨node7791_first, node7791_second⟩]

/-- The stored value of the node `7792 + i`, `i < 8`. -/
def nodeBatch0974 (i : ℕ) : ℕ :=
  (nat_tree% [node7792, node7793, node7794, node7795,
    node7796, node7797, node7798, node7799]) i

/-- The nodes `7792` to `7799` pass the two tests with their stored values. -/
theorem nodeBatch0974_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7792 + i) (nodeBatch0974 i) := by
  interval_cases i
  exacts [⟨node7792_first, node7792_second⟩, ⟨node7793_first, node7793_second⟩,
    ⟨node7794_first, node7794_second⟩, ⟨node7795_first, node7795_second⟩,
    ⟨node7796_first, node7796_second⟩, ⟨node7797_first, node7797_second⟩,
    ⟨node7798_first, node7798_second⟩, ⟨node7799_first, node7799_second⟩]

/-- The stored value of the node `7800 + i`, `i < 8`. -/
def nodeBatch0975 (i : ℕ) : ℕ :=
  (nat_tree% [node7800, node7801, node7802, node7803,
    node7804, node7805, node7806, node7807]) i

/-- The nodes `7800` to `7807` pass the two tests with their stored values. -/
theorem nodeBatch0975_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7800 + i) (nodeBatch0975 i) := by
  interval_cases i
  exacts [⟨node7800_first, node7800_second⟩, ⟨node7801_first, node7801_second⟩,
    ⟨node7802_first, node7802_second⟩, ⟨node7803_first, node7803_second⟩,
    ⟨node7804_first, node7804_second⟩, ⟨node7805_first, node7805_second⟩,
    ⟨node7806_first, node7806_second⟩, ⟨node7807_first, node7807_second⟩]

/-- The stored value of the node `7808 + i`, `i < 8`. -/
def nodeBatch0976 (i : ℕ) : ℕ :=
  (nat_tree% [node7808, node7809, node7810, node7811,
    node7812, node7813, node7814, node7815]) i

/-- The nodes `7808` to `7815` pass the two tests with their stored values. -/
theorem nodeBatch0976_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7808 + i) (nodeBatch0976 i) := by
  interval_cases i
  exacts [⟨node7808_first, node7808_second⟩, ⟨node7809_first, node7809_second⟩,
    ⟨node7810_first, node7810_second⟩, ⟨node7811_first, node7811_second⟩,
    ⟨node7812_first, node7812_second⟩, ⟨node7813_first, node7813_second⟩,
    ⟨node7814_first, node7814_second⟩, ⟨node7815_first, node7815_second⟩]

/-- The stored value of the node `7816 + i`, `i < 8`. -/
def nodeBatch0977 (i : ℕ) : ℕ :=
  (nat_tree% [node7816, node7817, node7818, node7819,
    node7820, node7821, node7822, node7823]) i

/-- The nodes `7816` to `7823` pass the two tests with their stored values. -/
theorem nodeBatch0977_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7816 + i) (nodeBatch0977 i) := by
  interval_cases i
  exacts [⟨node7816_first, node7816_second⟩, ⟨node7817_first, node7817_second⟩,
    ⟨node7818_first, node7818_second⟩, ⟨node7819_first, node7819_second⟩,
    ⟨node7820_first, node7820_second⟩, ⟨node7821_first, node7821_second⟩,
    ⟨node7822_first, node7822_second⟩, ⟨node7823_first, node7823_second⟩]

/-- The stored value of the node `7824 + i`, `i < 8`. -/
def nodeBatch0978 (i : ℕ) : ℕ :=
  (nat_tree% [node7824, node7825, node7826, node7827,
    node7828, node7829, node7830, node7831]) i

/-- The nodes `7824` to `7831` pass the two tests with their stored values. -/
theorem nodeBatch0978_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7824 + i) (nodeBatch0978 i) := by
  interval_cases i
  exacts [⟨node7824_first, node7824_second⟩, ⟨node7825_first, node7825_second⟩,
    ⟨node7826_first, node7826_second⟩, ⟨node7827_first, node7827_second⟩,
    ⟨node7828_first, node7828_second⟩, ⟨node7829_first, node7829_second⟩,
    ⟨node7830_first, node7830_second⟩, ⟨node7831_first, node7831_second⟩]

/-- The stored value of the node `7832 + i`, `i < 8`. -/
def nodeBatch0979 (i : ℕ) : ℕ :=
  (nat_tree% [node7832, node7833, node7834, node7835,
    node7836, node7837, node7838, node7839]) i

/-- The nodes `7832` to `7839` pass the two tests with their stored values. -/
theorem nodeBatch0979_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7832 + i) (nodeBatch0979 i) := by
  interval_cases i
  exacts [⟨node7832_first, node7832_second⟩, ⟨node7833_first, node7833_second⟩,
    ⟨node7834_first, node7834_second⟩, ⟨node7835_first, node7835_second⟩,
    ⟨node7836_first, node7836_second⟩, ⟨node7837_first, node7837_second⟩,
    ⟨node7838_first, node7838_second⟩, ⟨node7839_first, node7839_second⟩]

/-- The stored value of the node `7840 + i`, `i < 8`. -/
def nodeBatch0980 (i : ℕ) : ℕ :=
  (nat_tree% [node7840, node7841, node7842, node7843,
    node7844, node7845, node7846, node7847]) i

/-- The nodes `7840` to `7847` pass the two tests with their stored values. -/
theorem nodeBatch0980_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7840 + i) (nodeBatch0980 i) := by
  interval_cases i
  exacts [⟨node7840_first, node7840_second⟩, ⟨node7841_first, node7841_second⟩,
    ⟨node7842_first, node7842_second⟩, ⟨node7843_first, node7843_second⟩,
    ⟨node7844_first, node7844_second⟩, ⟨node7845_first, node7845_second⟩,
    ⟨node7846_first, node7846_second⟩, ⟨node7847_first, node7847_second⟩]

/-- The stored value of the node `7848 + i`, `i < 8`. -/
def nodeBatch0981 (i : ℕ) : ℕ :=
  (nat_tree% [node7848, node7849, node7850, node7851,
    node7852, node7853, node7854, node7855]) i

/-- The nodes `7848` to `7855` pass the two tests with their stored values. -/
theorem nodeBatch0981_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7848 + i) (nodeBatch0981 i) := by
  interval_cases i
  exacts [⟨node7848_first, node7848_second⟩, ⟨node7849_first, node7849_second⟩,
    ⟨node7850_first, node7850_second⟩, ⟨node7851_first, node7851_second⟩,
    ⟨node7852_first, node7852_second⟩, ⟨node7853_first, node7853_second⟩,
    ⟨node7854_first, node7854_second⟩, ⟨node7855_first, node7855_second⟩]

/-- The stored value of the node `7856 + i`, `i < 8`. -/
def nodeBatch0982 (i : ℕ) : ℕ :=
  (nat_tree% [node7856, node7857, node7858, node7859,
    node7860, node7861, node7862, node7863]) i

/-- The nodes `7856` to `7863` pass the two tests with their stored values. -/
theorem nodeBatch0982_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7856 + i) (nodeBatch0982 i) := by
  interval_cases i
  exacts [⟨node7856_first, node7856_second⟩, ⟨node7857_first, node7857_second⟩,
    ⟨node7858_first, node7858_second⟩, ⟨node7859_first, node7859_second⟩,
    ⟨node7860_first, node7860_second⟩, ⟨node7861_first, node7861_second⟩,
    ⟨node7862_first, node7862_second⟩, ⟨node7863_first, node7863_second⟩]

/-- The stored value of the node `7864 + i`, `i < 8`. -/
def nodeBatch0983 (i : ℕ) : ℕ :=
  (nat_tree% [node7864, node7865, node7866, node7867,
    node7868, node7869, node7870, node7871]) i

/-- The nodes `7864` to `7871` pass the two tests with their stored values. -/
theorem nodeBatch0983_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7864 + i) (nodeBatch0983 i) := by
  interval_cases i
  exacts [⟨node7864_first, node7864_second⟩, ⟨node7865_first, node7865_second⟩,
    ⟨node7866_first, node7866_second⟩, ⟨node7867_first, node7867_second⟩,
    ⟨node7868_first, node7868_second⟩, ⟨node7869_first, node7869_second⟩,
    ⟨node7870_first, node7870_second⟩, ⟨node7871_first, node7871_second⟩]

/-- The stored value of the node `7872 + i`, `i < 8`. -/
def nodeBatch0984 (i : ℕ) : ℕ :=
  (nat_tree% [node7872, node7873, node7874, node7875,
    node7876, node7877, node7878, node7879]) i

/-- The nodes `7872` to `7879` pass the two tests with their stored values. -/
theorem nodeBatch0984_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7872 + i) (nodeBatch0984 i) := by
  interval_cases i
  exacts [⟨node7872_first, node7872_second⟩, ⟨node7873_first, node7873_second⟩,
    ⟨node7874_first, node7874_second⟩, ⟨node7875_first, node7875_second⟩,
    ⟨node7876_first, node7876_second⟩, ⟨node7877_first, node7877_second⟩,
    ⟨node7878_first, node7878_second⟩, ⟨node7879_first, node7879_second⟩]

/-- The stored value of the node `7880 + i`, `i < 8`. -/
def nodeBatch0985 (i : ℕ) : ℕ :=
  (nat_tree% [node7880, node7881, node7882, node7883,
    node7884, node7885, node7886, node7887]) i

/-- The nodes `7880` to `7887` pass the two tests with their stored values. -/
theorem nodeBatch0985_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7880 + i) (nodeBatch0985 i) := by
  interval_cases i
  exacts [⟨node7880_first, node7880_second⟩, ⟨node7881_first, node7881_second⟩,
    ⟨node7882_first, node7882_second⟩, ⟨node7883_first, node7883_second⟩,
    ⟨node7884_first, node7884_second⟩, ⟨node7885_first, node7885_second⟩,
    ⟨node7886_first, node7886_second⟩, ⟨node7887_first, node7887_second⟩]

/-- The stored value of the node `7888 + i`, `i < 8`. -/
def nodeBatch0986 (i : ℕ) : ℕ :=
  (nat_tree% [node7888, node7889, node7890, node7891,
    node7892, node7893, node7894, node7895]) i

/-- The nodes `7888` to `7895` pass the two tests with their stored values. -/
theorem nodeBatch0986_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7888 + i) (nodeBatch0986 i) := by
  interval_cases i
  exacts [⟨node7888_first, node7888_second⟩, ⟨node7889_first, node7889_second⟩,
    ⟨node7890_first, node7890_second⟩, ⟨node7891_first, node7891_second⟩,
    ⟨node7892_first, node7892_second⟩, ⟨node7893_first, node7893_second⟩,
    ⟨node7894_first, node7894_second⟩, ⟨node7895_first, node7895_second⟩]

/-- The stored value of the node `7896 + i`, `i < 8`. -/
def nodeBatch0987 (i : ℕ) : ℕ :=
  (nat_tree% [node7896, node7897, node7898, node7899,
    node7900, node7901, node7902, node7903]) i

/-- The nodes `7896` to `7903` pass the two tests with their stored values. -/
theorem nodeBatch0987_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7896 + i) (nodeBatch0987 i) := by
  interval_cases i
  exacts [⟨node7896_first, node7896_second⟩, ⟨node7897_first, node7897_second⟩,
    ⟨node7898_first, node7898_second⟩, ⟨node7899_first, node7899_second⟩,
    ⟨node7900_first, node7900_second⟩, ⟨node7901_first, node7901_second⟩,
    ⟨node7902_first, node7902_second⟩, ⟨node7903_first, node7903_second⟩]

/-- The stored value of the node `7904 + i`, `i < 8`. -/
def nodeBatch0988 (i : ℕ) : ℕ :=
  (nat_tree% [node7904, node7905, node7906, node7907,
    node7908, node7909, node7910, node7911]) i

/-- The nodes `7904` to `7911` pass the two tests with their stored values. -/
theorem nodeBatch0988_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7904 + i) (nodeBatch0988 i) := by
  interval_cases i
  exacts [⟨node7904_first, node7904_second⟩, ⟨node7905_first, node7905_second⟩,
    ⟨node7906_first, node7906_second⟩, ⟨node7907_first, node7907_second⟩,
    ⟨node7908_first, node7908_second⟩, ⟨node7909_first, node7909_second⟩,
    ⟨node7910_first, node7910_second⟩, ⟨node7911_first, node7911_second⟩]

/-- The stored value of the node `7912 + i`, `i < 8`. -/
def nodeBatch0989 (i : ℕ) : ℕ :=
  (nat_tree% [node7912, node7913, node7914, node7915,
    node7916, node7917, node7918, node7919]) i

/-- The nodes `7912` to `7919` pass the two tests with their stored values. -/
theorem nodeBatch0989_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7912 + i) (nodeBatch0989 i) := by
  interval_cases i
  exacts [⟨node7912_first, node7912_second⟩, ⟨node7913_first, node7913_second⟩,
    ⟨node7914_first, node7914_second⟩, ⟨node7915_first, node7915_second⟩,
    ⟨node7916_first, node7916_second⟩, ⟨node7917_first, node7917_second⟩,
    ⟨node7918_first, node7918_second⟩, ⟨node7919_first, node7919_second⟩]

/-- The stored value of the node `7920 + i`, `i < 8`. -/
def nodeBatch0990 (i : ℕ) : ℕ :=
  (nat_tree% [node7920, node7921, node7922, node7923,
    node7924, node7925, node7926, node7927]) i

/-- The nodes `7920` to `7927` pass the two tests with their stored values. -/
theorem nodeBatch0990_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7920 + i) (nodeBatch0990 i) := by
  interval_cases i
  exacts [⟨node7920_first, node7920_second⟩, ⟨node7921_first, node7921_second⟩,
    ⟨node7922_first, node7922_second⟩, ⟨node7923_first, node7923_second⟩,
    ⟨node7924_first, node7924_second⟩, ⟨node7925_first, node7925_second⟩,
    ⟨node7926_first, node7926_second⟩, ⟨node7927_first, node7927_second⟩]

/-- The stored value of the node `7928 + i`, `i < 8`. -/
def nodeBatch0991 (i : ℕ) : ℕ :=
  (nat_tree% [node7928, node7929, node7930, node7931,
    node7932, node7933, node7934, node7935]) i

/-- The nodes `7928` to `7935` pass the two tests with their stored values. -/
theorem nodeBatch0991_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7928 + i) (nodeBatch0991 i) := by
  interval_cases i
  exacts [⟨node7928_first, node7928_second⟩, ⟨node7929_first, node7929_second⟩,
    ⟨node7930_first, node7930_second⟩, ⟨node7931_first, node7931_second⟩,
    ⟨node7932_first, node7932_second⟩, ⟨node7933_first, node7933_second⟩,
    ⟨node7934_first, node7934_second⟩, ⟨node7935_first, node7935_second⟩]

/-- The stored value of the node `7936 + i`, `i < 8`. -/
def nodeBatch0992 (i : ℕ) : ℕ :=
  (nat_tree% [node7936, node7937, node7938, node7939,
    node7940, node7941, node7942, node7943]) i

/-- The nodes `7936` to `7943` pass the two tests with their stored values. -/
theorem nodeBatch0992_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7936 + i) (nodeBatch0992 i) := by
  interval_cases i
  exacts [⟨node7936_first, node7936_second⟩, ⟨node7937_first, node7937_second⟩,
    ⟨node7938_first, node7938_second⟩, ⟨node7939_first, node7939_second⟩,
    ⟨node7940_first, node7940_second⟩, ⟨node7941_first, node7941_second⟩,
    ⟨node7942_first, node7942_second⟩, ⟨node7943_first, node7943_second⟩]

/-- The stored value of the node `7944 + i`, `i < 8`. -/
def nodeBatch0993 (i : ℕ) : ℕ :=
  (nat_tree% [node7944, node7945, node7946, node7947,
    node7948, node7949, node7950, node7951]) i

/-- The nodes `7944` to `7951` pass the two tests with their stored values. -/
theorem nodeBatch0993_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7944 + i) (nodeBatch0993 i) := by
  interval_cases i
  exacts [⟨node7944_first, node7944_second⟩, ⟨node7945_first, node7945_second⟩,
    ⟨node7946_first, node7946_second⟩, ⟨node7947_first, node7947_second⟩,
    ⟨node7948_first, node7948_second⟩, ⟨node7949_first, node7949_second⟩,
    ⟨node7950_first, node7950_second⟩, ⟨node7951_first, node7951_second⟩]

/-- The stored value of the node `7952 + i`, `i < 8`. -/
def nodeBatch0994 (i : ℕ) : ℕ :=
  (nat_tree% [node7952, node7953, node7954, node7955,
    node7956, node7957, node7958, node7959]) i

/-- The nodes `7952` to `7959` pass the two tests with their stored values. -/
theorem nodeBatch0994_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7952 + i) (nodeBatch0994 i) := by
  interval_cases i
  exacts [⟨node7952_first, node7952_second⟩, ⟨node7953_first, node7953_second⟩,
    ⟨node7954_first, node7954_second⟩, ⟨node7955_first, node7955_second⟩,
    ⟨node7956_first, node7956_second⟩, ⟨node7957_first, node7957_second⟩,
    ⟨node7958_first, node7958_second⟩, ⟨node7959_first, node7959_second⟩]

/-- The stored value of the node `7960 + i`, `i < 8`. -/
def nodeBatch0995 (i : ℕ) : ℕ :=
  (nat_tree% [node7960, node7961, node7962, node7963,
    node7964, node7965, node7966, node7967]) i

/-- The nodes `7960` to `7967` pass the two tests with their stored values. -/
theorem nodeBatch0995_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7960 + i) (nodeBatch0995 i) := by
  interval_cases i
  exacts [⟨node7960_first, node7960_second⟩, ⟨node7961_first, node7961_second⟩,
    ⟨node7962_first, node7962_second⟩, ⟨node7963_first, node7963_second⟩,
    ⟨node7964_first, node7964_second⟩, ⟨node7965_first, node7965_second⟩,
    ⟨node7966_first, node7966_second⟩, ⟨node7967_first, node7967_second⟩]

/-- The stored value of the node `7968 + i`, `i < 8`. -/
def nodeBatch0996 (i : ℕ) : ℕ :=
  (nat_tree% [node7968, node7969, node7970, node7971,
    node7972, node7973, node7974, node7975]) i

/-- The nodes `7968` to `7975` pass the two tests with their stored values. -/
theorem nodeBatch0996_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7968 + i) (nodeBatch0996 i) := by
  interval_cases i
  exacts [⟨node7968_first, node7968_second⟩, ⟨node7969_first, node7969_second⟩,
    ⟨node7970_first, node7970_second⟩, ⟨node7971_first, node7971_second⟩,
    ⟨node7972_first, node7972_second⟩, ⟨node7973_first, node7973_second⟩,
    ⟨node7974_first, node7974_second⟩, ⟨node7975_first, node7975_second⟩]

/-- The stored value of the node `7976 + i`, `i < 8`. -/
def nodeBatch0997 (i : ℕ) : ℕ :=
  (nat_tree% [node7976, node7977, node7978, node7979,
    node7980, node7981, node7982, node7983]) i

/-- The nodes `7976` to `7983` pass the two tests with their stored values. -/
theorem nodeBatch0997_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7976 + i) (nodeBatch0997 i) := by
  interval_cases i
  exacts [⟨node7976_first, node7976_second⟩, ⟨node7977_first, node7977_second⟩,
    ⟨node7978_first, node7978_second⟩, ⟨node7979_first, node7979_second⟩,
    ⟨node7980_first, node7980_second⟩, ⟨node7981_first, node7981_second⟩,
    ⟨node7982_first, node7982_second⟩, ⟨node7983_first, node7983_second⟩]

/-- The stored value of the node `7984 + i`, `i < 8`. -/
def nodeBatch0998 (i : ℕ) : ℕ :=
  (nat_tree% [node7984, node7985, node7986, node7987,
    node7988, node7989, node7990, node7991]) i

/-- The nodes `7984` to `7991` pass the two tests with their stored values. -/
theorem nodeBatch0998_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7984 + i) (nodeBatch0998 i) := by
  interval_cases i
  exacts [⟨node7984_first, node7984_second⟩, ⟨node7985_first, node7985_second⟩,
    ⟨node7986_first, node7986_second⟩, ⟨node7987_first, node7987_second⟩,
    ⟨node7988_first, node7988_second⟩, ⟨node7989_first, node7989_second⟩,
    ⟨node7990_first, node7990_second⟩, ⟨node7991_first, node7991_second⟩]

/-- The stored value of the node `7992 + i`, `i < 8`. -/
def nodeBatch0999 (i : ℕ) : ℕ :=
  (nat_tree% [node7992, node7993, node7994, node7995,
    node7996, node7997, node7998, node7999]) i

/-- The nodes `7992` to `7999` pass the two tests with their stored values. -/
theorem nodeBatch0999_check {i : ℕ} (hi : i < 8) :
    NodeChecks (7992 + i) (nodeBatch0999 i) := by
  interval_cases i
  exacts [⟨node7992_first, node7992_second⟩, ⟨node7993_first, node7993_second⟩,
    ⟨node7994_first, node7994_second⟩, ⟨node7995_first, node7995_second⟩,
    ⟨node7996_first, node7996_second⟩, ⟨node7997_first, node7997_second⟩,
    ⟨node7998_first, node7998_second⟩, ⟨node7999_first, node7999_second⟩]

/-- The stored value of the node `8000 + i`, `i < 8`. -/
def nodeBatch1000 (i : ℕ) : ℕ :=
  (nat_tree% [node8000, node8001, node8002, node8003,
    node8004, node8005, node8006, node8007]) i

/-- The nodes `8000` to `8007` pass the two tests with their stored values. -/
theorem nodeBatch1000_check {i : ℕ} (hi : i < 8) :
    NodeChecks (8000 + i) (nodeBatch1000 i) := by
  interval_cases i
  exacts [⟨node8000_first, node8000_second⟩, ⟨node8001_first, node8001_second⟩,
    ⟨node8002_first, node8002_second⟩, ⟨node8003_first, node8003_second⟩,
    ⟨node8004_first, node8004_second⟩, ⟨node8005_first, node8005_second⟩,
    ⟨node8006_first, node8006_second⟩, ⟨node8007_first, node8007_second⟩]

/-- The stored value of the node `8008 + i`, `i < 8`. -/
def nodeBatch1001 (i : ℕ) : ℕ :=
  (nat_tree% [node8008, node8009, node8010, node8011,
    node8012, node8013, node8014, node8015]) i

/-- The nodes `8008` to `8015` pass the two tests with their stored values. -/
theorem nodeBatch1001_check {i : ℕ} (hi : i < 8) :
    NodeChecks (8008 + i) (nodeBatch1001 i) := by
  interval_cases i
  exacts [⟨node8008_first, node8008_second⟩, ⟨node8009_first, node8009_second⟩,
    ⟨node8010_first, node8010_second⟩, ⟨node8011_first, node8011_second⟩,
    ⟨node8012_first, node8012_second⟩, ⟨node8013_first, node8013_second⟩,
    ⟨node8014_first, node8014_second⟩, ⟨node8015_first, node8015_second⟩]

/-- The stored value of the node `8016 + i`, `i < 8`. -/
def nodeBatch1002 (i : ℕ) : ℕ :=
  (nat_tree% [node8016, node8017, node8018, node8019,
    node8020, node8021, node8022, node8023]) i

/-- The nodes `8016` to `8023` pass the two tests with their stored values. -/
theorem nodeBatch1002_check {i : ℕ} (hi : i < 8) :
    NodeChecks (8016 + i) (nodeBatch1002 i) := by
  interval_cases i
  exacts [⟨node8016_first, node8016_second⟩, ⟨node8017_first, node8017_second⟩,
    ⟨node8018_first, node8018_second⟩, ⟨node8019_first, node8019_second⟩,
    ⟨node8020_first, node8020_second⟩, ⟨node8021_first, node8021_second⟩,
    ⟨node8022_first, node8022_second⟩, ⟨node8023_first, node8023_second⟩]

/-- The stored value of the node `8024 + i`, `i < 8`. -/
def nodeBatch1003 (i : ℕ) : ℕ :=
  (nat_tree% [node8024, node8025, node8026, node8027,
    node8028, node8029, node8030, node8031]) i

/-- The nodes `8024` to `8031` pass the two tests with their stored values. -/
theorem nodeBatch1003_check {i : ℕ} (hi : i < 8) :
    NodeChecks (8024 + i) (nodeBatch1003 i) := by
  interval_cases i
  exacts [⟨node8024_first, node8024_second⟩, ⟨node8025_first, node8025_second⟩,
    ⟨node8026_first, node8026_second⟩, ⟨node8027_first, node8027_second⟩,
    ⟨node8028_first, node8028_second⟩, ⟨node8029_first, node8029_second⟩,
    ⟨node8030_first, node8030_second⟩, ⟨node8031_first, node8031_second⟩]

end NavierStokes.Nonuniqueness.Exact.OddPairing
