/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0174
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1488` to `1495` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1488` to `1495`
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

* `node1488` to `node1495`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1488_first`, `_second` to `node1495_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1488`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1488 : ℕ :=
  consChunk 288 0x800000000000000052978f488000000000000001c11e57927ffffffffffffffe6fedc341 <|
  consChunk 288 0x8000000000000000433fe49f7fffffffffffffffa475dc637fffffffffffffff821b11bf <|
  consChunk 288 0x7fffffffffffffffd8ea414f8000000000000000241dae617fffffffffffffffcb1b6e1d <|
  consChunk 288 0x8000000000000000129bf6dd7fffffffffffffffebfe000a80000000000000002557db6f <|
  consChunk 288 0x7ffffffffffffffff0b27f047ffffffffffffffff1d5fd9a8000000000000000128e507e <|
  consChunk 288 0x7ffffffffffffffffb450ac1800000000000000010edf0fe7fffffffffffffffffc6884f <|
  consChunk 288 0x7ffffffffffffffffe09f80680000000000000000a49e5527ffffffffffffffff75eacd1 <|
  consChunk 288 0x7ffffffffffffffff880d6c97ffffffffffffffffdebb8c47ffffffffffffffff540f0fd <|
  consChunk 288 0x80000000000000009b33fe9e80000000000000008c2b30147fffffffffffffffff95af6b <|
  consChunk 288 0x80000000000000005aa449df80000000000000006dfa199a80000000000000008f6ab35b <|
  consChunk 288 0x800000000000000006f6a69380000000000000003aef2e4480000000000000004d5068a9 <|
  consChunk 288 0x80000000000000001761fcd080000000000000002453b3e980000000000000002fd1f7a8 <|
  consChunk 288 0x80000000000000000048cd8a800000000000000010b68b71800000000000000008d9d294 <|
  consChunk 288 0x8000000000000000048f32fe800000000000000001f716a880000000000000000c60fd56 <|
  consChunk 288 0x800000000000000005f6230780000000000000000061dc568000000000000000062e513d <|
  consChunk 288 0x80000000000000000197f924800000000000000002786d6080000000000000000179ceb1 <|
  consChunk 288 0x80000000000000002e5a7433800000000000000001049de880000000000000000109834f <|
  0x8000000000000232b5e1fb25800000000000020ba53ef8d58000000000000001a750786b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1488` pass. -/
theorem node1488_first : firstCheck 1488 node1488 = true := by
  cega

/-- The fields `13` to `24` of the node `1488` pass. -/
theorem node1488_second : fieldsCheck 13 12 1488 node1488 = true := by
  cega

/-- The stored value of the node `1489`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1489 : ℕ :=
  consChunk 288 0x80000000000000005166b7c98000000000000001ba6e53657ffffffffffffffe75e336a8 <|
  consChunk 288 0x800000000000000042477ee57fffffffffffffffa5cb024e7fffffffffffffff83f31eb9 <|
  consChunk 288 0x7fffffffffffffffd978664c800000000000000023961e277fffffffffffffffcbddb92a <|
  consChunk 288 0x80000000000000001257eccf7fffffffffffffffec45153c800000000000000024cfb686 <|
  consChunk 288 0x7ffffffffffffffff0e9099e7ffffffffffffffff20c8c1c8000000000000000124c1d56 <|
  consChunk 288 0x7ffffffffffffffffb540f88800000000000000010af3e8b7fffffffffffffffffc5a590 <|
  consChunk 288 0x7ffffffffffffffffe130dc480000000000000000a255b327ffffffffffffffff77fecbe <|
  consChunk 288 0x7ffffffffffffffff89ccab77ffffffffffffffffdf55c337ffffffffffffffff5689daa <|
  consChunk 288 0x80000000000000007229360b8000000000000000658f33e97fffffffffffffffff95ec6d <|
  consChunk 288 0x800000000000000047a36902800000000000000054aa4b0580000000000000006b5cc7d5 <|
  consChunk 288 0x800000000000000005d23fb380000000000000003117585880000000000000003eb83fc5 <|
  consChunk 288 0x80000000000000001494676d80000000000000001f7bc36f8000000000000000289ce755 <|
  consChunk 288 0x80000000000000000020f11180000000000000000ee3fcb7800000000000000007ddb77b <|
  consChunk 288 0x80000000000000000398ff3f800000000000000002022bdb80000000000000000ae9bb8b <|
  consChunk 288 0x8000000000000000053c9d8980000000000000000029fad1800000000000000005d38b7c <|
  consChunk 288 0x800000000000000001a2f2df800000000000000001cb64e380000000000000000189e19b <|
  consChunk 288 0x80000000000000002da8596d8000000000000000010ca7178000000000000000009c8d21 <|
  0x8000000000000232dc6ee8228000000000000207998e9e4b8000000000000001a76451f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1489` pass. -/
theorem node1489_first : firstCheck 1489 node1489 = true := by
  cega

/-- The fields `13` to `24` of the node `1489` pass. -/
theorem node1489_second : fieldsCheck 13 12 1489 node1489 = true := by
  cega

/-- The stored value of the node `1490`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1490 : ℕ :=
  consChunk 288 0x80000000000000004ffcad188000000000000001b3982f707ffffffffffffffe7bfd32a4 <|
  consChunk 288 0x80000000000000004121dc817fffffffffffffffa74ecd257fffffffffffffff85fbea52 <|
  consChunk 288 0x7fffffffffffffffda2d2d65800000000000000023012efa7fffffffffffffffccc88cd6 <|
  consChunk 288 0x80000000000000001202be587fffffffffffffffeca82a3f80000000000000002425a080 <|
  consChunk 288 0x7ffffffffffffffff133f71d7ffffffffffffffff2415136800000000000000011f20e25 <|
  consChunk 288 0x7ffffffffffffffffb72dddf80000000000000001065db667fffffffffffffffffce78f3 <|
  consChunk 288 0x7ffffffffffffffffe136f75800000000000000009f2da907ffffffffffffffff79fda74 <|
  consChunk 288 0x7ffffffffffffffff8bc09be7ffffffffffffffffdf63a967ffffffffffffffff5978ebf <|
  consChunk 288 0x800000000000000038c0a748800000000000000031c06bbb7fffffffffffffffff9d3fa2 <|
  consChunk 288 0x800000000000000026985acf80000000000000002c3a8ac0800000000000000036666cee <|
  consChunk 288 0x800000000000000003448f0080000000000000001c0f0735800000000000000022ac8476 <|
  consChunk 288 0x80000000000000000c3c25328000000000000000125840b9800000000000000017230f42 <|
  consChunk 288 0x800000000000000000056c3c800000000000000008ee228c800000000000000004ab3e4a <|
  consChunk 288 0x800000000000000001edacf78000000000000000014fbb128000000000000000067d076a <|
  consChunk 288 0x80000000000000000321e15a80000000000000000004a3298000000000000000039e1d63 <|
  consChunk 288 0x80000000000000000116fdd2800000000000000000e1203380000000000000000104156c <|
  consChunk 288 0x80000000000000002cf8d406800000000000000000af78b2800000000000000000395576 <|
  0x800000000000020904720ecd8000000000000203b42e3d878000000000000001a75eea86

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1490` pass. -/
theorem node1490_first : firstCheck 1490 node1490 = true := by
  cega

/-- The fields `13` to `24` of the node `1490` pass. -/
theorem node1490_second : fieldsCheck 13 12 1490 node1490 = true := by
  cega

/-- The stored value of the node `1491`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1491 : ℕ :=
  consChunk 288 0x80000000000000004e65cd148000000000000001aca811f87ffffffffffffffe82302c61 <|
  consChunk 288 0x80000000000000003fd8ca057fffffffffffffffa8f6e8aa7fffffffffffffff882a6bcf <|
  consChunk 288 0x7fffffffffffffffdb005c3f80000000000000002261eb4f7fffffffffffffffcdd3356d <|
  consChunk 288 0x800000000000000011a01cf77fffffffffffffffed215e5680000000000000002360d06a <|
  consChunk 288 0x7ffffffffffffffff18effdd7ffffffffffffffff27487988000000000000000118520e1 <|
  consChunk 288 0x7ffffffffffffffffb9e3599800000000000000010141bf07fffffffffffffffffdf0095 <|
  consChunk 288 0x7ffffffffffffffffe0ce373800000000000000009b54d9d7ffffffffffffffff7bea7e0 <|
  consChunk 288 0x7ffffffffffffffff8dddbdf7ffffffffffffffffdf019727ffffffffffffffff5cc32be <|
  consChunk 288 0x80000000000000001da7e5af80000000000000001adc681b7fffffffffffffffffaa3639 <|
  consChunk 288 0x8000000000000000124d383480000000000000001586b83880000000000000001b95f67d <|
  consChunk 288 0x80000000000000000164302080000000000000000cd5bf2e80000000000000000fe930ea <|
  consChunk 288 0x8000000000000000051c7b2280000000000000000796d147800000000000000009a3b53a <|
  consChunk 288 0x8000000000000000000cb75e800000000000000003aa3291800000000000000001dc4c9e <|
  consChunk 288 0x800000000000000000e831aa8000000000000000007187f1800000000000000002b155a7 <|
  consChunk 288 0x800000000000000001597a838000000000000000001038278000000000000000015a3a23 <|
  consChunk 288 0x80000000000000000065d4e88000000000000000007806ac80000000000000000055e2e8 <|
  consChunk 288 0x80000000000000002c4bda63800000000000000000397ba9800000000000000000301cd0 <|
  0x8000000000000209ef6943e180000000000001ffe2cf62e38000000000000001a74ec6a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1491` pass. -/
theorem node1491_first : firstCheck 1491 node1491 = true := by
  cega

/-- The fields `13` to `24` of the node `1491` pass. -/
theorem node1491_second : fieldsCheck 13 12 1491 node1491 = true := by
  cega

/-- The stored value of the node `1492`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1492 : ℕ :=
  consChunk 288 0x80000000000000004cb8f3718000000000000001a5b4e6947ffffffffffffffe88669d44 <|
  consChunk 288 0x80000000000000003e7e64c17fffffffffffffffaab0377e7fffffffffffffff8a6a1e1a <|
  consChunk 288 0x7fffffffffffffffdbe2cdfe800000000000000021bdfbba7fffffffffffffffceed9da8 <|
  consChunk 288 0x80000000000000001136cd157fffffffffffffffeda5e1fb8000000000000000228e9ad6 <|
  consChunk 288 0x7ffffffffffffffff1f2428b7ffffffffffffffff2a694298000000000000000110e8d43 <|
  consChunk 288 0x7ffffffffffffffffbd01ea580000000000000000fbe4ded7ffffffffffffffffff3972f <|
  consChunk 288 0x7ffffffffffffffffe02a2d080000000000000000972163d7ffffffffffffffff7dcaa37 <|
  consChunk 288 0x7ffffffffffffffff900e6767ffffffffffffffffde634867ffffffffffffffff603a200 <|
  consChunk 288 0x800000000000000036b8d248800000000000000033501b917fffffffffffffffffba2996 <|
  consChunk 288 0x80000000000000001b18e899800000000000000022e383bd8000000000000000308e7e09 <|
  consChunk 288 0x800000000000000001b9faf680000000000000000fa648ae8000000000000000158dddef <|
  consChunk 288 0x800000000000000004f799dc800000000000000007f0a98d80000000000000000b1bef65 <|
  consChunk 288 0x80000000000000000030c1008000000000000000035af26c800000000000000001b9112f <|
  consChunk 288 0x8000000000000000015b9ee78000000000000000001d1a5b80000000000000000298b7d6 <|
  consChunk 288 0x800000000000000001532fc3800000000000000000430729800000000000000000dfb94b <|
  consChunk 288 0x8000000000000000001f81b5800000000000000000e4b2d48000000000000000000dcb62 <|
  consChunk 288 0x80000000000000002ba1630b8000000000000000000b6c2b800000000000000000876bb7 <|
  0x800000000000020a94ccef6d80000000000001fc131e5d038000000000000001a742e1af

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1492` pass. -/
theorem node1492_first : firstCheck 1492 node1492 = true := by
  cega

/-- The fields `13` to `24` of the node `1492` pass. -/
theorem node1492_second : fieldsCheck 13 12 1492 node1492 = true := by
  cega

/-- The stored value of the node `1493`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1493 : ℕ :=
  consChunk 288 0x80000000000000004b125dd680000000000000019edb2d6e7ffffffffffffffe8e85e134 <|
  consChunk 288 0x80000000000000003d290e357fffffffffffffffac6319e37fffffffffffffff8ca1987a <|
  consChunk 288 0x7fffffffffffffffdcc1d4ef8000000000000000211c625c7fffffffffffffffd003e6ae <|
  consChunk 288 0x800000000000000010cf23407fffffffffffffffee28607b800000000000000021bf7796 <|
  consChunk 288 0x7ffffffffffffffff25406607ffffffffffffffff2d7f03880000000000000001099b60a <|
  consChunk 288 0x7ffffffffffffffffc013db680000000000000000f69c23380000000000000000007c3ea <|
  consChunk 288 0x7ffffffffffffffffdf8a1a98000000000000000092fda7a7ffffffffffffffff7fa476b <|
  consChunk 288 0x7ffffffffffffffff92379dc7ffffffffffffffffddc85817ffffffffffffffff63a44f7 <|
  consChunk 288 0x80000000000000006f12331e800000000000000066c0ace17fffffffffffffffffc9d685 <|
  consChunk 288 0x8000000000000000397e0b1880000000000000004918b16e800000000000000063ccf021 <|
  consChunk 288 0x800000000000000003fe0b0d800000000000000021f4f06e80000000000000002ebad321 <|
  consChunk 288 0x80000000000000000bd6765d80000000000000001302ae2680000000000000001a40b9ae <|
  consChunk 288 0x80000000000000000053edd9800000000000000008328c14800000000000000004589a68 <|
  consChunk 288 0x800000000000000002e630158000000000000000009694538000000000000000063c84c2 <|
  consChunk 288 0x8000000000000000030dd9f48000000000000000007349958000000000000000028ec152 <|
  consChunk 288 0x8000000000000000007c2789800000000000000001cca8748000000000000000006635d1 <|
  consChunk 288 0x80000000000000002af964a78000000000000000004aca28800000000000000000f6e4ae <|
  0x800000000000020ab6dde47a80000000000001f8406a296f8000000000000001a73f38ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1493` pass. -/
theorem node1493_first : firstCheck 1493 node1493 = true := by
  cega

/-- The fields `13` to `24` of the node `1493` pass. -/
theorem node1493_second : fieldsCheck 13 12 1493 node1493 = true := by
  cega

/-- The stored value of the node `1494`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1494 : ℕ :=
  consChunk 288 0x8000000000000000498d787380000000000000019836a8917ffffffffffffffe94741e46 <|
  consChunk 288 0x80000000000000003bee81fe7fffffffffffffffadf89e9f7fffffffffffffff8eb82547 <|
  consChunk 288 0x7fffffffffffffffdd8b539b80000000000000002083f0337fffffffffffffffd102c4c5 <|
  consChunk 288 0x80000000000000001071304d7fffffffffffffffee9bec58800000000000000021036495 <|
  consChunk 288 0x7ffffffffffffffff2aadcf37ffffffffffffffff3090f9580000000000000001031a9a6 <|
  consChunk 288 0x7ffffffffffffffffc2a70fe80000000000000000f1ba1d0800000000000000000173510 <|
  consChunk 288 0x7ffffffffffffffffdf2b1a8800000000000000008f50f327ffffffffffffffff817e03d <|
  consChunk 288 0x7ffffffffffffffff943f05c7ffffffffffffffffdd6e53a7ffffffffffffffff66c9e18 <|
  consChunk 288 0x8000000000000000983b694180000000000000008ac13da37fffffffffffffffffd6142e <|
  consChunk 288 0x80000000000000005457505080000000000000006899c1dc80000000000000008b09846b <|
  consChunk 288 0x800000000000000006527fd08000000000000000348ea83f80000000000000004697c459 <|
  consChunk 288 0x80000000000000001404682c80000000000000001fa192e980000000000000002a8fafc5 <|
  consChunk 288 0x800000000000000000595a8680000000000000000e2b74d68000000000000000078e9187 <|
  consChunk 288 0x80000000000000000441c4d780000000000000000178f3f780000000000000000a97291d <|
  consChunk 288 0x8000000000000000051947a4800000000000000000796121800000000000000005017717 <|
  consChunk 288 0x8000000000000000012e38f6800000000000000002709cb5800000000000000001159dfb <|
  consChunk 288 0x80000000000000002a53d5fe800000000000000000c31a3280000000000000000122ab09 <|
  0x8000000000000210baeb8fb980000000000001f46a207f3c8000000000000001a7446afb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1494` pass. -/
theorem node1494_first : firstCheck 1494 node1494 = true := by
  cega

/-- The fields `13` to `24` of the node `1494` pass. -/
theorem node1494_second : fieldsCheck 13 12 1494 node1494 = true := by
  cega

/-- The stored value of the node `1495`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1495 : ℕ :=
  consChunk 288 0x8000000000000000483eee96800000000000000191dc49b57ffffffffffffffe9a1deadf <|
  consChunk 288 0x80000000000000003adf21947fffffffffffffffaf5f7b257fffffffffffffff909b1d6f <|
  consChunk 288 0x7fffffffffffffffde31a7b380000000000000001ff9cab17fffffffffffffffd1dbac37 <|
  consChunk 288 0x8000000000000000102302d47fffffffffffffffeef6caa0800000000000000020667034 <|
  consChunk 288 0x7ffffffffffffffff2efac2b7ffffffffffffffff33a483d80000000000000000fdebe3d <|
  consChunk 288 0x7ffffffffffffffffc465a8d80000000000000000ed7d0138000000000000000001eaead <|
  consChunk 288 0x7ffffffffffffffffdf3af15800000000000000008c692c17ffffffffffffffff835bbcd <|
  consChunk 288 0x7ffffffffffffffff96109a37ffffffffffffffffdd837367ffffffffffffffff6980b4b <|
  consChunk 288 0x8000000000000000904d353a800000000000000081a8b83c7fffffffffffffffffdc82ae <|
  consChunk 288 0x800000000000000055845a82800000000000000067721036800000000000000085f1afc6 <|
  consChunk 288 0x800000000000000006cc2c188000000000000000381c9b628000000000000000497949dd <|
  consChunk 288 0x800000000000000016c288c280000000000000002366109180000000000000002e98cece <|
  consChunk 288 0x8000000000000000003c820080000000000000001058c251800000000000000008b557d2 <|
  consChunk 288 0x8000000000000000044ff62a80000000000000000209810980000000000000000c116dfe <|
  consChunk 288 0x800000000000000005c5afb780000000000000000050455e800000000000000006330ccc <|
  consChunk 288 0x800000000000000001a2a4108000000000000000024986848000000000000000018b534c <|
  consChunk 288 0x800000000000000029b0adf5800000000000000001113504800000000000000000e6b7c0 <|
  0x8000000000000238328c3c2780000000000001f092f13d638000000000000001a750575e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1495` pass. -/
theorem node1495_first : firstCheck 1495 node1495 = true := by
  cega

/-- The fields `13` to `24` of the node `1495` pass. -/
theorem node1495_second : fieldsCheck 13 12 1495 node1495 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
