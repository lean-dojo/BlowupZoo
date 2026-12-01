/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0459
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3768` to `3775` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3768` to `3775`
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

* `node3768` to `node3775`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3768_first`, `_second` to `node3775_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3768`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3768 : ℕ :=
  consChunk 288 0x7ffffffffffffdff4bee95d07ffffffffffffd85e71e734880000000000002939c9eac77 <|
  consChunk 288 0x7fffffffffffff3a95e1aedd80000000000001055572b7dd80000000000001680f0e240b <|
  consChunk 288 0x800000000000006e17ca3a357fffffffffffffd1572917ad800000000000008cb016c97b <|
  consChunk 288 0x7fffffffffffffe1eb54c6f0800000000000003dc3ed44b47fffffffffffffadea3c8aeb <|
  consChunk 288 0x800000000000002eae9cafea800000000000003a2894b9dd7fffffffffffffcf711eea11 <|
  consChunk 288 0x8000000000000011bede66e87fffffffffffffd5aed619d17ffffffffffffff503d5f977 <|
  consChunk 288 0x7ffffffffffffffc650cdb537fffffffffffffe48b85bc0c80000000000000122cc6b892 <|
  consChunk 288 0x8000000000000011f737d8e57ffffffffffffffa44a2e98f80000000000000175c88760e <|
  consChunk 288 0x8000000513748e2626f5320580000004f8a08f291b842bb8800000000000000432371deb <|
  consChunk 288 0x80000001ab988288b7b15691800000028da1c6db0900b5b880000004103ff0bb40f20cef <|
  consChunk 288 0x8000000011155d9efb1fde07800000009d4108e78ae89a4e800000011a6f1cbf935ea8d6 <|
  consChunk 288 0x8000000017f228f8535c19478000000031b5d24207a7a1dc800000005e18e7624b06ae00 <|
  consChunk 288 0x80000000079a0fac47355133800000000ce232d4d0e2fbd1800000000731c20a03549e83 <|
  consChunk 288 0x800000000b8d549d54366c778000000000b2f241f966a65b800000000bb192b815e7a63e <|
  consChunk 288 0x8000000005691c8e4dd1d368800000000649cb1396d7861480000000017a1ab1c3ef9d63 <|
  consChunk 288 0x8000000000259eec6f9e4f758000000006d53f4879d2eae78000000000692d01b4101be8 <|
  consChunk 288 0x80000000000000001fe767b380000000000e4633c181e0808000000003c1d63513964d27 <|
  0x80000000000935ce872e2d52800000000009352816c762c4800000000000000001f5b1db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3768` pass. -/
theorem node3768_first : firstCheck 3768 node3768 = true := by
  cega

/-- The fields `13` to `24` of the node `3768` pass. -/
theorem node3768_second : fieldsCheck 13 12 3768 node3768 = true := by
  cega

/-- The stored value of the node `3769`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3769 : ℕ :=
  consChunk 288 0x7ffffffffffffdf7d0fe08597ffffffffffffd7df240abed800000000000029b3e0ce382 <|
  consChunk 288 0x7fffffffffffff3674bef71d800000000000010a69ca180c800000000000016e39ae7196 <|
  consChunk 288 0x8000000000000070709406877fffffffffffffd056b8e152800000000000008fc0b6816e <|
  consChunk 288 0x7fffffffffffffe14974ef76800000000000003ee969a71e7fffffffffffffac38a92e12 <|
  consChunk 288 0x800000000000002f717876fd800000000000003adf9326c77fffffffffffffcea6e2c29d <|
  consChunk 288 0x8000000000000011d67658877fffffffffffffd4cbc8a95f7ffffffffffffff49d83edf8 <|
  consChunk 288 0x7ffffffffffffffc9fbc588f7fffffffffffffe41bf1e8388000000000000012f006e7ad <|
  consChunk 288 0x80000000000000124f9d426f7ffffffffffffffa4ed117a18000000000000017e36cefbc <|
  consChunk 288 0x80000005102a212567d0416e80000004f54265b0cce2aa7f80000000000000044a4fdf47 <|
  consChunk 288 0x80000001ab3c726760e3ab2c800000028c8385826bce7b66800000040de5315105f81a36 <|
  consChunk 288 0x80000000111ff2ecad864211800000009d897039ffb309cc800000011a894cd1cc24aade <|
  consChunk 288 0x800000001801324db50d400c8000000031e3e68f54d46148800000005e6416ee12c43b1b <|
  consChunk 288 0x800000000795fd2f9cc464cf800000000cde1e34ee919fc98000000007349557aba4c041 <|
  consChunk 288 0x800000000b7db98aefbb34378000000000b47e206d56b583800000000ba2d202c40269c0 <|
  consChunk 288 0x80000000055cb7219697778e800000000647beccf6f37df680000000017434769aa3fa05 <|
  consChunk 288 0x80000000002668f38083c9798000000006d261a43f58c2ed80000000006a6498b48e0eed <|
  consChunk 288 0x80000000000000001fd5086880000000000ed536c3160c718000000003c7d09672135b0d <|
  0x8000000000092ee57129024e8000000000092e3e12a9600b800000000000000001f4d699

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3769` pass. -/
theorem node3769_first : firstCheck 3769 node3769 = true := by
  cega

/-- The fields `13` to `24` of the node `3769` pass. -/
theorem node3769_second : fieldsCheck 13 12 3769 node3769 = true := by
  cega

/-- The stored value of the node `3770`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3770 : ℕ :=
  consChunk 288 0x7ffffffffffffdf06a2b0e967ffffffffffffd7615ca7d0780000000000002a2c66a2f8e <|
  consChunk 288 0x7fffffffffffff325a453613800000000000010f745d363580000000000001745635b09d <|
  consChunk 288 0x8000000000000072c6aacf5b7fffffffffffffcf578aba278000000000000092cd3fc54e <|
  consChunk 288 0x7fffffffffffffe0a833d9bf80000000000000400d8bc15c7fffffffffffffaa88d8613c <|
  consChunk 288 0x800000000000003032966e26800000000000003b941c1f287fffffffffffffcdddeecb1b <|
  consChunk 288 0x8000000000000011ecbb98607fffffffffffffd3ea955dc97ffffffffffffff437ab6541 <|
  consChunk 288 0x7ffffffffffffffcdc4ddc267fffffffffffffe3ae6dbc3b8000000000000013b33a9210 <|
  consChunk 288 0x8000000000000012a70eb13b7ffffffffffffffa5b5ab1b88000000000000018690930cc <|
  consChunk 288 0x800000050cdc7b3240b4797080000004f1e18770ff340f4e80000000000000046087740c <|
  consChunk 288 0x80000001aadc8b13caa13074800000028b6159ddff9b1cb7800000040b86a879a9419e5b <|
  consChunk 288 0x80000000112a5e849c427104800000009dd026df783bd4f8800000011aa04c618a45d368 <|
  consChunk 288 0x800000001810d80b8a06578d8000000032127435a200622b800000005eaee5f3b422d7b1 <|
  consChunk 288 0x800000000791e184c2664aca800000000cda9d63b72978df800000000737af49b00c00e5 <|
  consChunk 288 0x800000000b6e3aeff3058f918000000000b606ee6a13af78800000000b9486b144fd5ce6 <|
  consChunk 288 0x8000000005501dc20d44e64880000000064597c68822c2a480000000016e662323edfe5c <|
  consChunk 288 0x80000000002735ffc91542b48000000006ceedc2125bd26480000000006ba28fca31348c <|
  consChunk 288 0x80000000000000001fc273cf80000000000f677a01aad3ac8000000003cd68d748529be2 <|
  0x80000000000927f3d60c6683800000000009274b8ec669d7800000000000000001f3f5c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3770` pass. -/
theorem node3770_first : firstCheck 3770 node3770 = true := by
  cega

/-- The fields `13` to `24` of the node `3770` pass. -/
theorem node3770_second : fieldsCheck 13 12 3770 node3770 = true := by
  cega

/-- The stored value of the node `3771`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3771 : ℕ :=
  consChunk 288 0x7ffffffffffffde917244ba67ffffffffffffd6e5160c15f80000000000002aa3611e7b0 <|
  consChunk 288 0x7fffffffffffff2e463f972980000000000001147565914f800000000000017a64e61d28 <|
  consChunk 288 0x80000000000000751a3c8dba7fffffffffffffce598dbc1c8000000000000095d5e17817 <|
  consChunk 288 0x7fffffffffffffe00777ec118000000000000041307a4fcd7fffffffffffffa8da9e9754 <|
  consChunk 288 0x8000000000000030f21b1b0a800000000000003c462f3e0d7fffffffffffffcd161c3277 <|
  consChunk 288 0x800000000000001201ce0e4a7fffffffffffffd30b2789e97ffffffffffffff3d25fdbfc <|
  consChunk 288 0x7ffffffffffffffd1ab54e667fffffffffffffe342dd0c3b8000000000000014765ef047 <|
  consChunk 288 0x8000000000000012fd91db657ffffffffffffffa6a3cc74f8000000000000018ed6c0685 <|
  consChunk 288 0x80000005098c0d1e12213ad280000004ee7e5c745be1c71f800000000000000474d46681 <|
  consChunk 288 0x80000001aa78ff766c74d346800000028a3b8dc5487bd657800000040924be32c80ac72e <|
  consChunk 288 0x800000001134a1902238bf1b800000009e1539dd9d3444b8800000011ab43a656cf014dc <|
  consChunk 288 0x8000000018211c6e56dc37cc8000000032417d6566df454c800000005ef9590d517a3758 <|
  consChunk 288 0x80000000078dbc647f7b5720800000000cd7b386a7f8258e80000000073b1102e472635f <|
  consChunk 288 0x800000000b5ede214bcd683d8000000000b78b9186a6a28e800000000b86b5d7d1ab1b9b <|
  consChunk 288 0x80000000054357734fe86546800000000643569e74674c46800000000168b267e77cb9e0 <|
  consChunk 288 0x800000000028065df57cb3068000000006cae6ca7755cd3680000000006ce6ed3006818a <|
  consChunk 288 0x80000000000000001fafa87a80000000000ffcd28c22a88e8000000003d29c38112f2f08 <|
  0x80000000000920fa2e93208c800000000009205103d182dd800000000000000001f30f60

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3771` pass. -/
theorem node3771_first : firstCheck 3771 node3771 = true := by
  cega

/-- The fields `13` to `24` of the node `3771` pass. -/
theorem node3771_second : fieldsCheck 13 12 3771 node3771 = true := by
  cega

/-- The stored value of the node `3772`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3772 : ℕ :=
  consChunk 288 0x7ffffffffffffde1d79dbee47ffffffffffffd66a4ae5bd080000000000002b18d597964 <|
  consChunk 288 0x7fffffffffffff2a387be3f580000000000001196d195928800000000000018065fdc075 <|
  consChunk 288 0x80000000000000776b75c7c47fffffffffffffcd5cb1999e8000000000000098dac897e3 <|
  consChunk 288 0x7fffffffffffffdf6727f12d8000000000000042525b4bfe7fffffffffffffa72dd15154 <|
  consChunk 288 0x8000000000000031b02a8e6d800000000000003cf5cb55487fffffffffffffcc4f44add6 <|
  consChunk 288 0x800000000000001215ce1d797fffffffffffffd22d6b31a07ffffffffffffff36db56bc3 <|
  consChunk 288 0x7ffffffffffffffd5ae5344e7fffffffffffffe2d923607f80000000000000153970157e <|
  consChunk 288 0x8000000000000013532c23db7ffffffffffffffa7b72d578800000000000001970a40b08 <|
  consChunk 288 0x800000050639679aa2f2f0f080000004eb196a7feed020868000000000000004872e94e5 <|
  consChunk 288 0x80000001aa12120061f39de48000000289127f8a303f97518000000406bff6e952e25739 <|
  consChunk 288 0x80000000113ebe217efb90be800000009e58be0b6953a5c1800000011ac541cfabedcaf4 <|
  consChunk 288 0x800000001832036f77977392800000003271079ba8f16a2d800000005f437a47f0a271fe <|
  consChunk 288 0x8000000007898d80d22ef735800000000cd564c4a417cfdf80000000073ebc396f8f14db <|
  consChunk 288 0x800000000b4fa8e7697530dd8000000000b90aca6e44ddcb800000000b79654e38f6f7f9 <|
  consChunk 288 0x8000000005366baffa0016ed800000000640fbef0e4ff6d38000000001631c12befe8a1c <|
  consChunk 288 0x800000000028da5b41a470d48000000006c6507b79ccc0af80000000006e319dc5f1f182 <|
  consChunk 288 0x80000000000000001f9ca507800000000010951e2df652688000000003d7684ff2898379 <|
  0x80000000000919f91c9183fb800000000009194f139750b9800000000000000001f22388

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3772` pass. -/
theorem node3772_first : firstCheck 3772 node3772 = true := by
  cega

/-- The fields `13` to `24` of the node `3772` pass. -/
theorem node3772_second : fieldsCheck 13 12 3772 node3772 = true := by
  cega

/-- The stored value of the node `3773`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3773 : ℕ :=
  consChunk 288 0x7ffffffffffffddaab6a8c547ffffffffffffd5f0f7f5b9180000000000002b8cc7646d3 <|
  consChunk 288 0x7fffffffffffff2630dc1666800000000000011e5b97ea0b800000000000018659a05df4 <|
  consChunk 288 0x8000000000000079ba7458e67fffffffffffffcc60ebc437800000000000009bdc116f7e <|
  consChunk 288 0x7fffffffffffffdec73069c48000000000000043734b3c927fffffffffffffa582524718 <|
  consChunk 288 0x80000000000000326ce20f6f800000000000003da2ed37327fffffffffffffcb8949b200 <|
  consChunk 288 0x800000000000001228d8ae7e7fffffffffffffd15151746a7ffffffffffffff309bf2ace <|
  consChunk 288 0x7ffffffffffffffd9ccfd74e7fffffffffffffe271285e168000000000000015fc677a8d <|
  consChunk 288 0x8000000000000013a7e024027ffffffffffffffa8ef81f748000000000000019f2bc2daa <|
  consChunk 288 0x8000000502e51bc47af959aa80000004e7b337618a076b528000000000000004978e1e82 <|
  consChunk 288 0x80000001a9a806f6ebc8b7ca8000000287e68ee540e0ec79800000040458d7da6b8d2a07 <|
  consChunk 288 0x800000001148b6841f53c6d2800000009e9ac9f6e63bcae8800000011ad38fa3e0da29f3 <|
  consChunk 288 0x800000001843916fddd1fad18000000032a1192e5dbd5560800000005f8d550ade50fc23 <|
  consChunk 288 0x800000000785548de51ed34e800000000cd3b56c17af7db8800000000742b2c34cf81d47 <|
  consChunk 288 0x800000000b40a102211733ac8000000000ba835ba7ee369a800000000b6c9ae4adab6fb9 <|
  consChunk 288 0x80000000052961ff00d8920480000000063e8854155c1b9480000000015da5d846ada241 <|
  consChunk 288 0x800000000029b23e7181ec138000000006c12eed460a2b5b80000000006f8277c4b6a147 <|
  consChunk 288 0x80000000000000001f896821800000000011303d72a4f3748000000003dbcafbd8b0b4eb <|
  0x80000000000912f14577d5e480000000000912466380713a800000000000000001f1324a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3773` pass. -/
theorem node3773_first : firstCheck 3773 node3773 = true := by
  cega

/-- The fields `13` to `24` of the node `3773` pass. -/
theorem node3773_second : fieldsCheck 13 12 3773 node3773 = true := by
  cega

/-- The stored value of the node `3774`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3774 : ℕ :=
  consChunk 288 0x7ffffffffffffdd3928fe2767ffffffffffffd5791d4c78a80000000000002bff36a9f2c <|
  consChunk 288 0x7fffffffffffff222f637cec800000000000012340db4e2d800000000000018c3fc72bc6 <|
  consChunk 288 0x800000000000007c073d68b17fffffffffffffcb663b5269800000000000009ed9bc6e12 <|
  consChunk 288 0x7fffffffffffffde2787a91580000000000000449356877d7fffffffffffffa3d817f0ec <|
  consChunk 288 0x800000000000003328533bd2800000000000003e4d8ef6277fffffffffffffcac41a09e1 <|
  consChunk 288 0x80000000000000123b0407327fffffffffffffd076d3d6677ffffffffffffff2a68dc17a <|
  consChunk 288 0x7ffffffffffffffde06856177fffffffffffffe20adb2a6a8000000000000016bf3b1530 <|
  consChunk 288 0x8000000000000013fbabf4287ffffffffffffffaa4c8de38800000000000001a73b92c81 <|
  consChunk 288 0x80000004ff8f9b7b2457468580000004e44c2b26fc37f8d18000000000000004a5ea7342 <|
  consChunk 288 0x80000001a93b164a7ea47c958000000286b8097dfa4794268000000401efcb2a29e74445 <|
  consChunk 288 0x8000000011528c7f358f9bf8800000009edb6f62dbf4244d800000011adf48900632ef08 <|
  consChunk 288 0x800000001855c9c59aeaf4a58000000032d1b69dec51efa0800000005fd6f1a7ee6eada0 <|
  consChunk 288 0x800000000781114ad6c54b30800000000cd2a90c508839ed800000000746f619b1760287 <|
  consChunk 288 0x800000000b31cba91c1f61ad8000000000bbf431a4a6a571800000000b605b93e5e2ff88 <|
  consChunk 288 0x80000000051c4187b7aff06c80000000063bfc7071341755800000000158522065b1161f <|
  consChunk 288 0x80000000002a8e43b3fd68c28000000006bb86528f7a4703800000000070d941fcc3f68c <|
  consChunk 288 0x80000000000000001f75f086800000000011ce0e8cd55f018000000003dfc24b35616f8c <|
  0x8000000000090be32cf4380f8000000000090b3777335afe800000000000000001f03bb4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3774` pass. -/
theorem node3774_first : firstCheck 3774 node3774 = true := by
  cega

/-- The fields `13` to `24` of the node `3774` pass. -/
theorem node3774_second : fieldsCheck 13 12 3774 node3774 = true := by
  cega

/-- The stored value of the node `3775`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3775 : ℕ :=
  consChunk 288 0x7ffffffffffffdcc8d4cea057ffffffffffffd502beccbbb80000000000002c701fdec05 <|
  consChunk 288 0x7fffffffffffff1e343c9b0580000000000001281cb1e52580000000000001921839d9ae <|
  consChunk 288 0x800000000000007e51b8ba987fffffffffffffca6caacd9980000000000000a1d3a90d17 <|
  consChunk 288 0x7fffffffffffffdd882fd9dc8000000000000045b27637457fffffffffffffa22f319a4a <|
  consChunk 288 0x8000000000000033e281a993800000000000003ef5a7c3817fffffffffffffc9ffb49605 <|
  consChunk 288 0x80000000000000124c5e1d447fffffffffffffcf9df5b3287ffffffffffffff2442e832b <|
  consChunk 288 0x7ffffffffffffffe25a364797fffffffffffffe1a6341037800000000000001781dd2dc9 <|
  consChunk 288 0x80000000000000144e88926d7ffffffffffffffabce30551800000000000001af3988a0f <|
  consChunk 288 0x80000004fc39207d36f2fcae80000004e0e478ca1c6bafa98000000000000004b239bae4 <|
  consChunk 288 0x80000001a8cb6018459518268000000285871b58def70f5280000003ff8509d490ac7085 <|
  consChunk 288 0x80000000115c40b459d79623800000009f1ab5cb9d431cae800000011ae88053bb38eac1 <|
  consChunk 288 0x800000001868ad7ca7cf8edc800000003302e041e30b2380800000006020518e40a4fa83 <|
  consChunk 288 0x80000000077cc3885ec63f34800000000cd241b3dafd178980000000074b86ee3d6c3ed0 <|
  consChunk 288 0x800000000b232d249ef7378a8000000000bd5c8316f2b9f8800000000b54aad5abb53c89 <|
  consChunk 288 0x80000000050f10bb7929d9f180000000063958f30f15603b80000000015322e0cccc3cb1 <|
  consChunk 288 0x80000000002b6e9c4feea4fb8000000006b55ac262c53d1280000000007235bde95d25bf <|
  consChunk 288 0x80000000000000001f623d038000000000126e6a7b53c1128000000003e34c6f2fa77f44 <|
  0x80000000000904cf1ae9bb328000000000090422968b68b0800000000000000001ef3fd7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3775` pass. -/
theorem node3775_first : firstCheck 3775 node3775 = true := by
  cega

/-- The fields `13` to `24` of the node `3775` pass. -/
theorem node3775_second : fieldsCheck 13 12 3775 node3775 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
