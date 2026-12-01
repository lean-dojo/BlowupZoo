/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0670
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5456` to `5463` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5456` to `5463`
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

* `node5456` to `node5463`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5456_first`, `_second` to `node5463_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5456`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5456 : ℕ :=
  consChunk 288 0x8000000000000000cde83fa18000000000000002e020cfd37ffffffffffffff807261726 <|
  consChunk 288 0x80000000000000007d3378517fffffffffffffff391ed88a7fffffffffffffff1b4024af <|
  consChunk 288 0x7fffffffffffffffb9d642bf80000000000000005f9f2e327fffffffffffffff97dd63e1 <|
  consChunk 288 0x8000000000000000260a1fcf7fffffffffffffffdc31c5cb80000000000000004e05d90b <|
  consChunk 288 0x7fffffffffffffffe2f453147fffffffffffffffe34f97028000000000000000257f648c <|
  consChunk 288 0x7ffffffffffffffff7056c3d800000000000000022675e688000000000000000009946cc <|
  consChunk 288 0x7ffffffffffffffffa56099380000000000000001435420f7fffffffffffffffef9672ee <|
  consChunk 288 0x7ffffffffffffffff1a18d887ffffffffffffffffbe39d757fffffffffffffffea2f3ed9 <|
  consChunk 288 0x800000000002dc844fe3c51c80000000007ce28f73dfa8027fffffffffffffffff07190b <|
  consChunk 288 0x80000000000003c06ce15f158000000000001098002b1d5b80000000000020550354f4b2 <|
  consChunk 288 0x8000000000000a72694549c8800000000000002b3e3ed0258000000000000296f74edea1 <|
  consChunk 288 0x800000000000005719af5c228000000000000034f79fc941800000000000017f78470c35 <|
  consChunk 288 0x8000000000000002382abcf18000000000000002fa849a15800000000000000312ebd34f <|
  consChunk 288 0x8000000000000000cdca0e3180000000000000019cf84dee800000000000000bb6c64d28 <|
  consChunk 288 0x8000000000000000b33f9229800000000000000b5d7907bb800000000000000026c27faa <|
  consChunk 288 0x80000000000000022b3123838000000000000000665ac48080000000000000078b522483 <|
  consChunk 288 0x80000000000000005f2ec1d180000000000000014fbaba7880000000000000048a0ddbe4 <|
  0x8000000000008a4ea781499f80000000000027f4832a558280000000000000001f37fa2d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5456` pass. -/
theorem node5456_first : firstCheck 5456 node5456 = true := by
  cega

/-- The fields `13` to `24` of the node `5456` pass. -/
theorem node5456_second : fieldsCheck 13 12 5456 node5456 = true := by
  cega

/-- The stored value of the node `5457`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5457 : ℕ :=
  consChunk 288 0x8000000000000000ca7b45338000000000000002d47606117ffffffffffffff823a554a7 <|
  consChunk 288 0x80000000000000007af72e947fffffffffffffff3c6cd05c7fffffffffffffff1f182fb7 <|
  consChunk 288 0x7fffffffffffffffbb3232a480000000000000005e215e0f7fffffffffffffff99bcc014 <|
  consChunk 288 0x800000000000000025570c927fffffffffffffffdcf34dd780000000000000004c99a787 <|
  consChunk 288 0x7fffffffffffffffe38c10877fffffffffffffffe3b9e607800000000000000024c1162f <|
  consChunk 288 0x7ffffffffffffffff746da91800000000000000021ceb29e800000000000000000aa7506 <|
  consChunk 288 0x7ffffffffffffffffa59f743800000000000000013cc533b7fffffffffffffffefd31e0e <|
  consChunk 288 0x7ffffffffffffffff1df65877ffffffffffffffffbe261e07fffffffffffffffea9104d9 <|
  consChunk 288 0x800000000002d793367499ed80000000007c1e0775919f627fffffffffffffffff18a78d <|
  consChunk 288 0x80000000000003bc7176a20a8000000000001076a6015d6e800000000000202de98ba32f <|
  consChunk 288 0x8000000000000a62e64c45cb800000000000002ad2f6df65800000000000029143faf0a6 <|
  consChunk 288 0x800000000000005672a332b98000000000000034c9cf151d800000000000017c8ddbd073 <|
  consChunk 288 0x80000000000000022c90e9838000000000000002fe5b521f8000000000000003127762d9 <|
  consChunk 288 0x8000000000000000cda616c380000000000000019d9c24c1800000000000000ba0c49e0e <|
  consChunk 288 0x8000000000000000b3c7ec97800000000000000b3f77565a8000000000000000296ce5b1 <|
  consChunk 288 0x800000000000000225c8ab7e8000000000000000660da3f1800000000000000785558d6a <|
  consChunk 288 0x80000000000000005dc6091480000000000000014cbb72f980000000000000047e53ce6e <|
  0x8000000000008a0f76074cb180000000000027cd6a5c388b80000000000000001f1a947c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5457` pass. -/
theorem node5457_first : firstCheck 5457 node5457 = true := by
  cega

/-- The fields `13` to `24` of the node `5457` pass. -/
theorem node5457_second : fieldsCheck 13 12 5457 node5457 = true := by
  cega

/-- The stored value of the node `5458`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5458 : ℕ :=
  consChunk 288 0x8000000000000000c768998a8000000000000002c947eb3a7ffffffffffffff83f79f510 <|
  consChunk 288 0x80000000000000007901196e7fffffffffffffff3f6d49517fffffffffffffff229b7876 <|
  consChunk 288 0x7fffffffffffffffbc5564e680000000000000005cbc46ce7fffffffffffffff9b5e3fe6 <|
  consChunk 288 0x800000000000000024bd982a7fffffffffffffffdd8d233d80000000000000004b602983 <|
  consChunk 288 0x7fffffffffffffffe406bb4e7fffffffffffffffe423f53c80000000000000002424ef8a <|
  consChunk 288 0x7ffffffffffffffff7730a6480000000000000002146f109800000000000000000af0289 <|
  consChunk 288 0x7ffffffffffffffffa68c8d58000000000000000137740737ffffffffffffffff0100276 <|
  consChunk 288 0x7ffffffffffffffff217ba767ffffffffffffffffbec21bd7fffffffffffffffeae7706c <|
  consChunk 288 0x800000000002d2a4fcae4b4080000000007b5ad82b48a76a7fffffffffffffffff20ef01 <|
  consChunk 288 0x80000000000003b8a806d4a68000000000001054a68347908000000000002007d753e7f8 <|
  consChunk 288 0x8000000000000a539abd6a07800000000000002a46bb5390800000000000028b3fdacf76 <|
  consChunk 288 0x8000000000000055b64714ae80000000000000349c1095c480000000000001796e5724c4 <|
  consChunk 288 0x80000000000000022127f1988000000000000002fe417e878000000000000003108c4b0e <|
  consChunk 288 0x8000000000000000cc14201880000000000000019d3296bd800000000000000b8302b1fe <|
  consChunk 288 0x8000000000000000b1f4599d800000000000000b21ba960f80000000000000002a42aacb <|
  consChunk 288 0x8000000000000002209b85cd800000000000000064efec5d80000000000000077de497c0 <|
  consChunk 288 0x80000000000000005c62a100800000000000000149e8b9b8800000000000000471f66201 <|
  0x80000000000089d060cce96a80000000000027a678abcfb680000000000000001efd4a7e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5458` pass. -/
theorem node5458_first : firstCheck 5458 node5458 = true := by
  cega

/-- The fields `13` to `24` of the node `5458` pass. -/
theorem node5458_second : fieldsCheck 13 12 5458 node5458 = true := by
  cega

/-- The stored value of the node `5459`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5459 : ℕ :=
  consChunk 288 0x8000000000000000c4b793e28000000000000002be9dc47e7ffffffffffffff85a9e01e8 <|
  consChunk 288 0x800000000000000077570e207fffffffffffffff421a23747fffffffffffffff25c34ccc <|
  consChunk 288 0x7fffffffffffffffbd3b0b7880000000000000005b71bf387fffffffffffffff9cbcb31d <|
  consChunk 288 0x8000000000000000243fd8937fffffffffffffffddfbd5ec80000000000000004a5dae0e <|
  consChunk 288 0x7fffffffffffffffe461ce9a7fffffffffffffffe48de29f800000000000000023adee56 <|
  consChunk 288 0x7ffffffffffffffff788162d800000000000000020d17a3d800000000000000000a5d76a <|
  consChunk 288 0x7ffffffffffffffffa83771980000000000000001337c97d7ffffffffffffffff04d363e <|
  consChunk 288 0x7ffffffffffffffff24a13097ffffffffffffffffc01de707fffffffffffffffeb318fe8 <|
  consChunk 288 0x800000000002cdb7a576bc2d80000000007a9910604873c67fffffffffffffffff1f1aa3 <|
  consChunk 288 0x80000000000003b52d636d098000000000001031ba08d7d38000000000001fe3331cb337 <|
  consChunk 288 0x8000000000000a44963c311d800000000000002992dbf03d8000000000000284cf9ecea7 <|
  consChunk 288 0x8000000000000054dd8b7a19800000000000003471a085b28000000000000176077279c6 <|
  consChunk 288 0x80000000000000021621052e8000000000000002f9d8162e80000000000000030d4d47fe <|
  consChunk 288 0x8000000000000000c93d89e280000000000000019b4739b5800000000000000b5b472f44 <|
  consChunk 288 0x8000000000000000ad4e9bf3800000000000000b0491af7f800000000000000028c5882b <|
  consChunk 288 0x80000000000000021bbe5aa280000000000000006340f265800000000000000774595111 <|
  consChunk 288 0x80000000000000005b0474c080000000000000014748aad3800000000000000465126670 <|
  0x80000000000089919cb0d15b800000000000277fcbce967e80000000000000001ee00499

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5459` pass. -/
theorem node5459_first : firstCheck 5459 node5459 = true := by
  cega

/-- The fields `13` to `24` of the node `5459` pass. -/
theorem node5459_second : fieldsCheck 13 12 5459 node5459 = true := by
  cega

/-- The stored value of the node `5460`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5460 : ℕ :=
  consChunk 288 0x8000000000000000c25c9a248000000000000002b46b7cae7ffffffffffffff8751d8c0e <|
  consChunk 288 0x800000000000000075efdd3c7fffffffffffffff447d1c677fffffffffffffff289a1241 <|
  consChunk 288 0x7fffffffffffffffbdeaddbd80000000000000005a3ee8337fffffffffffffff9de03ecf <|
  consChunk 288 0x800000000000000023da52207fffffffffffffffde44e68e8000000000000000498b79d8 <|
  consChunk 288 0x7fffffffffffffffe4a14a537fffffffffffffffe4f77cca800000000000000023576ec5 <|
  consChunk 288 0x7ffffffffffffffff78904538000000000000000206c1d4e80000000000000000090d779 <|
  consChunk 288 0x7ffffffffffffffffaa857828000000000000000130b39327ffffffffffffffff08a8c09 <|
  consChunk 288 0x7ffffffffffffffff27717357ffffffffffffffffc21f1ea7fffffffffffffffeb70dbe2 <|
  consChunk 288 0x800000000002c8cb29ff2a9a800000000079d8b37823d2b67fffffffffffffffff148514 <|
  consChunk 288 0x80000000000003b217f7a5ce800000000000100ded72d0968000000000001fc02590c757 <|
  consChunk 288 0x8000000000000a35de288b1f8000000000000028c25c4c5c800000000000027dfe77f1ea <|
  consChunk 288 0x8000000000000053ec22fe92800000000000003452e924bb8000000000000172603cabe9 <|
  consChunk 288 0x80000000000000020b9ed2d28000000000000002f49cbbac80000000000000030ab46b3a <|
  consChunk 288 0x8000000000000000c6259a4c8000000000000001983673b4800000000000000b2bc5d9b0 <|
  consChunk 288 0x8000000000000000a6fe7c9b800000000000000ae836cfca8000000000000000263cf561 <|
  consChunk 288 0x80000000000000021798902f8000000000000000619a483f800000000000000768e7822c <|
  consChunk 288 0x800000000000000059ab6fd68000000000000001451a0934800000000000000457ee6df5 <|
  0x80000000000089531d21516f80000000000027595b9fadcd80000000000000001ec2c8bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5460` pass. -/
theorem node5460_first : firstCheck 5460 node5460 = true := by
  cega

/-- The fields `13` to `24` of the node `5460` pass. -/
theorem node5460_second : fieldsCheck 13 12 5460 node5460 = true := by
  cega

/-- The stored value of the node `5461`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5461 : ℕ :=
  consChunk 288 0x8000000000000000c03bdcd48000000000000002aa945f2d7ffffffffffffff88f141561 <|
  consChunk 288 0x800000000000000074b57da37fffffffffffffff46ad85937fffffffffffffff2b38d5cb <|
  consChunk 288 0x7fffffffffffffffbe7745048000000000000000591cd83b7fffffffffffffff9edc70c7 <|
  consChunk 288 0x80000000000000002384c9eb7fffffffffffffffde757860800000000000000048d95ed5 <|
  consChunk 288 0x7fffffffffffffffe4cec0447fffffffffffffffe5605010800000000000000023164547 <|
  consChunk 288 0x7ffffffffffffffff77d0ef6800000000000000020119bf9800000000000000000746f3d <|
  consChunk 288 0x7ffffffffffffffffad381d3800000000000000012eb09fb7ffffffffffffffff0c79e8c <|
  consChunk 288 0x7ffffffffffffffff2a068a07ffffffffffffffffc4873627fffffffffffffffeba8de4a <|
  consChunk 288 0x800000000002c3e152db345e80000000007919b853cf58bf7fffffffffffffffff0465cc <|
  consChunk 288 0x80000000000003af64b0d4758000000000000fe98ba26f958000000000001f9e79da586b <|
  consChunk 288 0x8000000000000a276b8e69908000000000000027e68371a08000000000000276eef89311 <|
  consChunk 288 0x8000000000000052ec32bd7780000000000000344651ae99800000000000016e8fe44d67 <|
  consChunk 288 0x8000000000000002019e88e68000000000000002f2c33b7980000000000000030adc7ec4 <|
  consChunk 288 0x8000000000000000c3b3b9a6800000000000000194da291a800000000000000af8d0aa57 <|
  consChunk 288 0x8000000000000000a0adcfbd800000000000000accad96b980000000000000002496aa86 <|
  consChunk 288 0x8000000000000002149e9a1380000000000000006060fb3080000000000000075c61e73a <|
  consChunk 288 0x800000000000000058577e1b800000000000000143a662df80000000000000044ab7f375 <|
  0x8000000000008914a7de4ecc80000000000027330923429a80000000000000001ea5aec6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5461` pass. -/
theorem node5461_first : firstCheck 5461 node5461 = true := by
  cega

/-- The fields `13` to `24` of the node `5461` pass. -/
theorem node5461_second : fieldsCheck 13 12 5461 node5461 = true := by
  cega

/-- The stored value of the node `5462`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5462 : ℕ :=
  consChunk 288 0x8000000000000000be2f8aca8000000000000002a0f162307ffffffffffffff8a8a6abb8 <|
  consChunk 288 0x80000000000000007389f7537fffffffffffffff48cb129f7fffffffffffffff2dc1b8ab <|
  consChunk 288 0x7fffffffffffffffbef93f648000000000000000580224477fffffffffffffff9fcbe1fd <|
  consChunk 288 0x800000000000000023341c287fffffffffffffffde9f60f5800000000000000048315964 <|
  consChunk 288 0x7fffffffffffffffe4f730447fffffffffffffffe5c7c1ae800000000000000022db3dfb <|
  consChunk 288 0x7ffffffffffffffff76e05b080000000000000001fbad607800000000000000000569646 <|
  consChunk 288 0x7ffffffffffffffffaffb062800000000000000012ce5b437ffffffffffffffff103e7fb <|
  consChunk 288 0x7ffffffffffffffff2c8459a7ffffffffffffffffc7017c77fffffffffffffffebde683e <|
  consChunk 288 0x800000000002befd37cf88868000000000785c0af0f182477ffffffffffffffffef31896 <|
  consChunk 288 0x80000000000003acec4a667f8000000000000fc4fe77eac18000000000001f7d99fdf7d3 <|
  consChunk 288 0x8000000000000a192bc47e3780000000000000270a94edec800000000000026fc881aa59 <|
  consChunk 288 0x8000000000000051e82c816a8000000000000034490aa869800000000000016ab0ec46ac <|
  consChunk 288 0x8000000000000001f7f9c1698000000000000002f57a9e7980000000000000030e0b39ca <|
  consChunk 288 0x8000000000000000c1e9f54b800000000000000191e83047800000000000000ac5d4272f <|
  consChunk 288 0x80000000000000009b35d34c800000000000000ab1c4e92c800000000000000024cabef4 <|
  consChunk 288 0x800000000000000212dfbea480000000000000005f6dca4380000000000000074fb237cc <|
  consChunk 288 0x800000000000000057088bbf800000000000000142f5a5c980000000000000043d6d90ab <|
  0x80000000000088d6301d0e45800000000000270ccca392e280000000000000001e88bc68

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5462` pass. -/
theorem node5462_first : firstCheck 5462 node5462 = true := by
  cega

/-- The fields `13` to `24` of the node `5462` pass. -/
theorem node5462_second : fieldsCheck 13 12 5462 node5462 = true := by
  cega

/-- The stored value of the node `5463`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5463 : ℕ :=
  consChunk 288 0x8000000000000000bc1019518000000000000002975997b57ffffffffffffff8c1fc070a <|
  consChunk 288 0x8000000000000000724df4517fffffffffffffff4af6e9d77fffffffffffffff30587a00 <|
  consChunk 288 0x7fffffffffffffffbf8ae4a4800000000000000056e4ee207fffffffffffffffa0ca625d <|
  consChunk 288 0x800000000000000022dcad307fffffffffffffffded53e508000000000000000477c63db <|
  consChunk 288 0x7fffffffffffffffe5282dff7fffffffffffffffe62d330b8000000000000000229672a3 <|
  consChunk 288 0x7ffffffffffffffff76625e680000000000000001f6058c58000000000000000003d7f93 <|
  consChunk 288 0x7ffffffffffffffffb2768d9800000000000000012abe42d7ffffffffffffffff13ee023 <|
  consChunk 288 0x7ffffffffffffffff2f10b677ffffffffffffffffc935bba7fffffffffffffffec1683ed <|
  consChunk 288 0x800000000002ba22915735aa8000000000779f906c176ba37ffffffffffffffffee5285f <|
  consChunk 288 0x80000000000003aa6cc00e668000000000000fa0b9346ac28000000000001f5cb50a82df <|
  consChunk 288 0x8000000000000a0b046997a6800000000000002630404a898000000000000268adfd5fcd <|
  consChunk 288 0x8000000000000050e75311af80000000000000344e2f3d7d8000000000000166d9bd4a85 <|
  consChunk 288 0x8000000000000001ee7fd42e8000000000000002f9bbc4f7800000000000000312252802 <|
  consChunk 288 0x8000000000000000bfee7bc180000000000000018f8368b6800000000000000a93f4ca3a <|
  consChunk 288 0x80000000000000009628114b800000000000000a9739d65780000000000000002616c3fa <|
  consChunk 288 0x800000000000000211c9e9fc80000000000000005e34cc0c8000000000000007436b127b <|
  consChunk 288 0x800000000000000055be854e800000000000000142a5d43080000000000000043004144b <|
  0x8000000000008897b0b8129880000000000026e6a354ce9580000000000000001e6bf369

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5463` pass. -/
theorem node5463_first : firstCheck 5463 node5463 = true := by
  cega

/-- The fields `13` to `24` of the node `5463` pass. -/
theorem node5463_second : fieldsCheck 13 12 5463 node5463 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
