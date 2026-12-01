/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0214
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1808` to `1815` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1808` to `1815`
add?

## The idea

For each of these nodes the kernel computes the rows of the 25 residual tables and of the
weighted velocity of the eigenfunction from the stored coefficients, and tests the stored
value of the node: the form `⟨V, V⟩`, and for every field the forms `⟨R_j, V⟩` and
`⟨T_j, T_j⟩`, each against a stored number with a tolerance, with the caps of the rows. The
stored numbers are floating point values written here as literals; they prove nothing. A
node is two declarations, because the kernel keeps every value that it computes until the
end of a declaration. Each is closed by `cega`, which in the default build has the kernel
evaluate the test.

## Main results

All for one example, the November data.

* `node1808` to `node1815`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1808_first`, `_second` to `node1815_first`, `_second`: the two tests of a
  node.

## Relations

`firstCheck` and `fieldsCheck` are those of `NodeCheck.lean`. The import of an earlier module of
nodes orders the build only: nothing of that module is used here.

## What stays open

That a passed test encloses the integrals in `θ` at the node is not proved in this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `1808`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1808 : ℕ :=
  consChunk 288 0x800000000000000000303fdf800000000000000000d22db57fffffffffffffffff443704 <|
  consChunk 288 0x800000000000000000276bba7fffffffffffffffffcd5eee7fffffffffffffffffbdb688 <|
  consChunk 288 0x7fffffffffffffffffe6fde480000000000000000012c2d87fffffffffffffffffdfbda2 <|
  consChunk 288 0x8000000000000000000bc8ee7ffffffffffffffffff14c22800000000000000000178e5d <|
  consChunk 288 0x7ffffffffffffffffff4faa57ffffffffffffffffff9f8578000000000000000000d34a1 <|
  consChunk 288 0x7ffffffffffffffffffabcb780000000000000000009bcd77ffffffffffffffffffdfa6c <|
  consChunk 288 0x80000000000000000000d41c8000000000000000000788a07ffffffffffffffffffc5c27 <|
  consChunk 288 0x7ffffffffffffffffffbf47280000000000000000000dff17ffffffffffffffffff9c472 <|
  consChunk 288 0x80000000000000009d561bfc80000000000000008e9261b97ffffffffffffffffffe76a9 <|
  consChunk 288 0x800000000000000059e44b6c80000000000000006e203c77800000000000000090bd4e11 <|
  consChunk 288 0x800000000000000006d3fe41800000000000000039456f9680000000000000004c11d648 <|
  consChunk 288 0x8000000000000000165eebab8000000000000000231ac3d080000000000000002e9d4300 <|
  consChunk 288 0x80000000000000000050f6fe80000000000000000ff2f2718000000000000000087d3f66 <|
  consChunk 288 0x800000000000000004876e02800000000000000001cabf0580000000000000000bd954c0 <|
  consChunk 288 0x800000000000000005b0ecc18000000000000000006db3d3800000000000000005cdd3a7 <|
  consChunk 288 0x8000000000000000016fbda98000000000000000028274ac80000000000000000155e2fe <|
  consChunk 288 0x8000000000000000001475f7800000000000000000ece3248000000000000000011a0cc6 <|
  0x800000000000020f56882ace8000000000000016c82a7c528000000000000001965eb52a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1808` pass. -/
theorem node1808_first : firstCheck 1808 node1808 = true := by
  cega

/-- The fields `13` to `24` of the node `1808` pass. -/
theorem node1808_second : fieldsCheck 13 12 1808 node1808 = true := by
  cega

/-- The stored value of the node `1809`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1809 : ℕ :=
  consChunk 288 0x8000000000000000002eaa3d800000000000000000cbabf57fffffffffffffffff4a0d6f <|
  consChunk 288 0x8000000000000000002623377fffffffffffffffffcf00347fffffffffffffffffbfd39d <|
  consChunk 288 0x7fffffffffffffffffe7d48180000000000000000012298d7fffffffffffffffffe0ca7e <|
  consChunk 288 0x8000000000000000000b640c7ffffffffffffffffff1cb1d80000000000000000016c737 <|
  consChunk 288 0x7ffffffffffffffffff5598c7ffffffffffffffffffa272c8000000000000000000cc398 <|
  consChunk 288 0x7ffffffffffffffffffaecd0800000000000000000096b9d7ffffffffffffffffffe0f1c <|
  consChunk 288 0x80000000000000000000c9768000000000000000000748357ffffffffffffffffffc783a <|
  consChunk 288 0x7ffffffffffffffffffc158980000000000000000000d56d7ffffffffffffffffff9f89b <|
  consChunk 288 0x8000000000000000825882838000000000000000752a13707ffffffffffffffffffe85de <|
  consChunk 288 0x80000000000000004ca0b68d80000000000000005cdfea5d800000000000000078b545bb <|
  consChunk 288 0x800000000000000005f75b81800000000000000031ef89c0800000000000000041919bb4 <|
  consChunk 288 0x80000000000000001402b56a80000000000000001f2d3f3d8000000000000000290629e8 <|
  consChunk 288 0x80000000000000000039dcba80000000000000000e5996da800000000000000007a1a719 <|
  consChunk 288 0x800000000000000003dbe3a1800000000000000001bbb55b80000000000000000a9b6eda <|
  consChunk 288 0x80000000000000000515c5ba8000000000000000004d7e218000000000000000055f4a08 <|
  consChunk 288 0x80000000000000000164a72b8000000000000000021191a18000000000000000014e7cdd <|
  consChunk 288 0x80000000000000000013d653800000000000000000e63898800000000000000000d847d9 <|
  0x80000000000002107c45d94780000000000000164f3fe425800000000000000198a61ff6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1809` pass. -/
theorem node1809_first : firstCheck 1809 node1809 = true := by
  cega

/-- The fields `13` to `24` of the node `1809` pass. -/
theorem node1809_second : fieldsCheck 13 12 1809 node1809 = true := by
  cega

/-- The stored value of the node `1810`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1810 : ℕ :=
  consChunk 288 0x8000000000000000002a9d0c800000000000000000c2c63f7fffffffffffffffff5220a7 <|
  consChunk 288 0x80000000000000000022e6ea7fffffffffffffffffd2af7a7fffffffffffffffffc42560 <|
  consChunk 288 0x7fffffffffffffffffea4ca380000000000000000010f4bd7fffffffffffffffffe39339 <|
  consChunk 288 0x8000000000000000000a44e07ffffffffffffffffff3740b800000000000000000148fa6 <|
  consChunk 288 0x7ffffffffffffffffff691e17ffffffffffffffffffa4aef8000000000000000000b5379 <|
  consChunk 288 0x7ffffffffffffffffffbc1f580000000000000000008a3d77ffffffffffffffffffe87f4 <|
  consChunk 288 0x80000000000000000000663a8000000000000000000672d17ffffffffffffffffffc8b79 <|
  consChunk 288 0x7ffffffffffffffffffc5cd48000000000000000000071ae7ffffffffffffffffffa7ce3 <|
  consChunk 288 0x80000000000000003f4a98228000000000000000388478ca7ffffffffffffffffffeddfc <|
  consChunk 288 0x8000000000000000270d410a80000000000000002e64b73c80000000000000003b402387 <|
  consChunk 288 0x8000000000000000031f40d680000000000000001a818725800000000000000021fb720d <|
  consChunk 288 0x80000000000000000af1308e800000000000000010c74337800000000000000015b54ab6 <|
  consChunk 288 0x800000000000000000154830800000000000000007e665308000000000000000042b57bd <|
  consChunk 288 0x800000000000000001f5d63980000000000000000108295a800000000000000005cc90a1 <|
  consChunk 288 0x800000000000000002caf3538000000000000000001b95858000000000000000030bfcbb <|
  consChunk 288 0x800000000000000000d81186800000000000000000ff4838800000000000000000c965cb <|
  consChunk 288 0x800000000000000000133ad3800000000000000000891cb28000000000000000005c85a0 <|
  0x80000000000001daa5ea52aa8000000000000015dbb8ccc980000000000000019ab2ed3c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1810` pass. -/
theorem node1810_first : firstCheck 1810 node1810 = true := by
  cega

/-- The fields `13` to `24` of the node `1810` pass. -/
theorem node1810_second : fieldsCheck 13 12 1810 node1810 = true := by
  cega

/-- The stored value of the node `1811`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1811 : ℕ :=
  consChunk 288 0x80000000000000000024d073800000000000000000b836e87fffffffffffffffff5bc193 <|
  consChunk 288 0x8000000000000000001e48787fffffffffffffffffd7d2fe7fffffffffffffffffca065f <|
  consChunk 288 0x7fffffffffffffffffedecdf8000000000000000000f51f87fffffffffffffffffe796b7 <|
  consChunk 288 0x80000000000000000008a1c17ffffffffffffffffff5f0848000000000000000001152a6 <|
  consChunk 288 0x7ffffffffffffffffff8649a7ffffffffffffffffffa6677800000000000000000092e26 <|
  consChunk 288 0x7ffffffffffffffffffd0c7080000000000000000007881e7fffffffffffffffffff47eb <|
  consChunk 288 0x7fffffffffffffffffffc40180000000000000000005339c7ffffffffffffffffffc983e <|
  consChunk 288 0x7ffffffffffffffffffcbf297fffffffffffffffffffce717ffffffffffffffffffb39f7 <|
  consChunk 288 0x80000000000000000b1cbba980000000000000000a4fcec27fffffffffffffffffff69fd <|
  consChunk 288 0x800000000000000007de7be3800000000000000008bce3f980000000000000000ab4d006 <|
  consChunk 288 0x800000000000000000a27a5c8000000000000000061215178000000000000000071cb690 <|
  consChunk 288 0x800000000000000002909a74800000000000000003b0183580000000000000000482ad49 <|
  consChunk 288 0x8000000000000000000142b4800000000000000001dd01d3800000000000000000efc279 <|
  consChunk 288 0x80000000000000000062e7568000000000000000004345e4800000000000000001597b38 <|
  consChunk 288 0x800000000000000000ae56a880000000000000000000e833800000000000000000baf884 <|
  consChunk 288 0x8000000000000000003c942b8000000000000000002c43e080000000000000000033d03b <|
  consChunk 288 0x80000000000000000012a363800000000000000000222c868000000000000000000be7f3 <|
  0x80000000000001c4e228b66680000000000000158f67d9bd800000000000000199f89c3d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1811` pass. -/
theorem node1811_first : firstCheck 1811 node1811 = true := by
  cega

/-- The fields `13` to `24` of the node `1811` pass. -/
theorem node1811_second : fieldsCheck 13 12 1811 node1811 = true := by
  cega

/-- The stored value of the node `1812`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1812 : ℕ :=
  consChunk 288 0x8000000000000000001e590f800000000000000000ad16e07fffffffffffffffff65e91f <|
  consChunk 288 0x8000000000000000001922c27fffffffffffffffffdd83a67fffffffffffffffffd07db4 <|
  consChunk 288 0x7ffffffffffffffffff1fedf8000000000000000000d85cf7fffffffffffffffffec12e1 <|
  consChunk 288 0x80000000000000000006cc327ffffffffffffffffff8bec18000000000000000000db10d <|
  consChunk 288 0x7ffffffffffffffffffa72fd7ffffffffffffffffffa7e0680000000000000000006c2b3 <|
  consChunk 288 0x7ffffffffffffffffffe8499800000000000000000064c68800000000000000000002383 <|
  consChunk 288 0x7fffffffffffffffffff092780000000000000000003cb6e7ffffffffffffffffffca20c <|
  consChunk 288 0x7ffffffffffffffffffd2bbe7fffffffffffffffffff12527ffffffffffffffffffc0cc6 <|
  consChunk 288 0x8000000000000000106fd40c80000000000000001046b22d800000000000000000000a4c <|
  consChunk 288 0x800000000000000008792a5080000000000000000aa608b480000000000000000eb8c2cd <|
  consChunk 288 0x8000000000000000008c3cd780000000000000000536ff4c800000000000000006d5f668 <|
  consChunk 288 0x800000000000000001b2221f800000000000000002970d76800000000000000003839485 <|
  consChunk 288 0x8000000000000000000e2f9e800000000000000001279c1780000000000000000092fe69 <|
  consChunk 288 0x8000000000000000006bba558000000000000000000e5590800000000000000000e1a296 <|
  consChunk 288 0x80000000000000000076cd2d800000000000000000133e0480000000000000000050bbc0 <|
  consChunk 288 0x80000000000000000010d8ca80000000000000000044d4e0800000000000000000086b92 <|
  consChunk 288 0x800000000000000000120feb80000000000000000006145380000000000000000027e772 <|
  0x80000000000001c7341ff5088000000000000015511d05b48000000000000001983d8920

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1812` pass. -/
theorem node1812_first : firstCheck 1812 node1812 = true := by
  cega

/-- The fields `13` to `24` of the node `1812` pass. -/
theorem node1812_second : fieldsCheck 13 12 1812 node1812 = true := by
  cega

/-- The stored value of the node `1813`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1813 : ℕ :=
  consChunk 288 0x800000000000000000186952800000000000000000a29de97fffffffffffffffff6f73e8 <|
  consChunk 288 0x8000000000000000001468537fffffffffffffffffe2c1557fffffffffffffffffd67763 <|
  consChunk 288 0x7ffffffffffffffffff5b8ab8000000000000000000bdc507ffffffffffffffffff0309d <|
  consChunk 288 0x800000000000000000051e687ffffffffffffffffffb4ef58000000000000000000a5d21 <|
  consChunk 288 0x7ffffffffffffffffffc54187ffffffffffffffffffa9657800000000000000000048c3f <|
  consChunk 288 0x7fffffffffffffffffffdb0b800000000000000000052a4980000000000000000000ea9d <|
  consChunk 288 0x7ffffffffffffffffffe602280000000000000000002822c7ffffffffffffffffffcacc5 <|
  consChunk 288 0x7ffffffffffffffffffd8ff27ffffffffffffffffffe68117ffffffffffffffffffcce6f <|
  consChunk 288 0x80000000000000004a8644db8000000000000000452a4eb7800000000000000000009be9 <|
  consChunk 288 0x80000000000000002812ba7780000000000000003244dde4800000000000000043a4d47c <|
  consChunk 288 0x800000000000000002ecf0af800000000000000018658ffb8000000000000000211f1518 <|
  consChunk 288 0x800000000000000008f6f92380000000000000000e48c50680000000000000001371a8f4 <|
  consChunk 288 0x80000000000000000031577a8000000000000000064c3a0c8000000000000000035b4846 <|
  consChunk 288 0x80000000000000000205b55e80000000000000000093d19b800000000000000004bc7c39 <|
  consChunk 288 0x8000000000000000024b94ac800000000000000000435a06800000000000000002204df2 <|
  consChunk 288 0x800000000000000000775bac800000000000000001333f8b8000000000000000006a3ace <|
  consChunk 288 0x8000000000000000001180568000000000000000004bb115800000000000000000989e77 <|
  0x80000000000001cbbad4d62e80000000000000150fd7417c800000000000000196c38c68

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1813` pass. -/
theorem node1813_first : firstCheck 1813 node1813 = true := by
  cega

/-- The fields `13` to `24` of the node `1813` pass. -/
theorem node1813_second : fieldsCheck 13 12 1813 node1813 = true := by
  cega

/-- The stored value of the node `1814`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1814 : ℕ :=
  consChunk 288 0x800000000000000000140e6280000000000000000099de1d7fffffffffffffffff776239 <|
  consChunk 288 0x80000000000000000010ee3d7fffffffffffffffffe6ab0d7fffffffffffffffffdb00e0 <|
  consChunk 288 0x7ffffffffffffffffff868e68000000000000000000a98547ffffffffffffffffff332e9 <|
  consChunk 288 0x80000000000000000003e78f7ffffffffffffffffffd22d680000000000000000007f384 <|
  consChunk 288 0x7ffffffffffffffffffdabb87ffffffffffffffffffab39380000000000000000002f6fa <|
  consChunk 288 0x80000000000000000000ca0a800000000000000000045454800000000000000000017304 <|
  consChunk 288 0x7ffffffffffffffffffdee338000000000000000000196fd7ffffffffffffffffffcbbd3 <|
  consChunk 288 0x7ffffffffffffffffffddb657ffffffffffffffffffdf5357ffffffffffffffffffd5ccb <|
  consChunk 288 0x8000000000000000893a7d8a80000000000000007d2371e3800000000000000000010015 <|
  consChunk 288 0x80000000000000004c65b0f380000000000000005eb90e4b80000000000000007d965479 <|
  consChunk 288 0x800000000000000005cce17780000000000000002f9de1bf8000000000000000401a0c50 <|
  consChunk 288 0x8000000000000000124fa4cc80000000000000001d0b62f780000000000000002715e96e <|
  consChunk 288 0x8000000000000000004dbd6080000000000000000d012b07800000000000000006f83ba2 <|
  consChunk 288 0x800000000000000003dc529680000000000000000164963f800000000000000009b38824 <|
  consChunk 288 0x800000000000000004a53431800000000000000000698c08800000000000000004a7a5ec <|
  consChunk 288 0x8000000000000000011a4d8580000000000000000231e2d980000000000000000107dba3 <|
  consChunk 288 0x80000000000000000010f48e800000000000000000b94355800000000000000001009e27 <|
  0x80000000000001f38b770cb38000000000000014c7c35b29800000000000000195d6e978

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1814` pass. -/
theorem node1814_first : firstCheck 1814 node1814 = true := by
  cega

/-- The fields `13` to `24` of the node `1814` pass. -/
theorem node1814_second : fieldsCheck 13 12 1814 node1814 = true := by
  cega

/-- The stored value of the node `1815`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1815 : ℕ :=
  consChunk 288 0x80000000000000000011f70e8000000000000000009389b97fffffffffffffffff7d0e53 <|
  consChunk 288 0x8000000000000000000f3ef77fffffffffffffffffe8ae9a7fffffffffffffffffdd7c71 <|
  consChunk 288 0x7ffffffffffffffffff99c6280000000000000000009e5587ffffffffffffffffff49eec <|
  consChunk 288 0x800000000000000000035aff7ffffffffffffffffffde85680000000000000000006da08 <|
  consChunk 288 0x7ffffffffffffffffffe3df57ffffffffffffffffffad87180000000000000000002493d <|
  consChunk 288 0x80000000000000000001244780000000000000000003eb6180000000000000000001a15d <|
  consChunk 288 0x7ffffffffffffffffffdcb838000000000000000000132f57ffffffffffffffffffcd16c <|
  consChunk 288 0x7ffffffffffffffffffe036f7ffffffffffffffffffdd2197ffffffffffffffffffda1a4 <|
  consChunk 288 0x800000000000000098b77706800000000000000089ee2eb58000000000000000000122d6 <|
  consChunk 288 0x800000000000000057644ddc80000000000000006b400adf80000000000000008ca57834 <|
  consChunk 288 0x800000000000000006cbe354800000000000000037a5734280000000000000004a23c2d2 <|
  consChunk 288 0x800000000000000015ff1f10800000000000000022a841a280000000000000002e324b9e <|
  consChunk 288 0x8000000000000000004bf90480000000000000000fb8edc28000000000000000086c7ae2 <|
  consChunk 288 0x8000000000000000046a4bfa800000000000000001d3e48680000000000000000baa7fe8 <|
  consChunk 288 0x800000000000000005915e9880000000000000000066591b800000000000000005cf0048 <|
  consChunk 288 0x80000000000000000172b7358000000000000000026e423d8000000000000000015ee738 <|
  consChunk 288 0x800000000000000000106c7c800000000000000000f4333980000000000000000109f51b <|
  0x80000000000002136763fdaf800000000000001476cea3e5800000000000000195a58387

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1815` pass. -/
theorem node1815_first : firstCheck 1815 node1815 = true := by
  cega

/-- The fields `13` to `24` of the node `1815` pass. -/
theorem node1815_second : fieldsCheck 13 12 1815 node1815 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
