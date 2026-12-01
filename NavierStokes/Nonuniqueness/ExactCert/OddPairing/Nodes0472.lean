/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0460
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3776` to `3783` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3776` to `3783`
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

* `node3776` to `node3783`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3776_first`, `_second` to `node3783_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3776`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3776 : ℕ :=
  consChunk 288 0x7ffffffffffffdc59c16105e7ffffffffffffd48de3d8ccb80000000000002cdf7c1bc87 <|
  consChunk 288 0x7fffffffffffff1a3fb6861b800000000000012ceec18ac78000000000000197e292618f <|
  consChunk 288 0x800000000000008099b256957fffffffffffffc9744f856f80000000000000a4c997dab5 <|
  consChunk 288 0x7fffffffffffffdce9367d368000000000000046d090e3da7fffffffffffffa087c61f22 <|
  consChunk 288 0x80000000000000349b638a58800000000000003f9b2c74967fffffffffffffc93c279f4e <|
  consChunk 288 0x80000000000000125cecbe1d7fffffffffffffcec6c38c457ffffffffffffff1e2ab3bb1 <|
  consChunk 288 0x7ffffffffffffffe6c77918a7fffffffffffffe143340d9c8000000000000018443cfc3c <|
  consChunk 288 0x8000000000000014a06a890d7ffffffffffffffad74672c0800000000000001b725136e0 <|
  consChunk 288 0x80000004f8e19fc37fa5ab8680000004dd7c1273a314eeb88000000000000004bc70b618 <|
  consChunk 288 0x80000001a858e662c8a2bb6a800000028453c69d20781ca080000003fd189056dddd08be <|
  consChunk 288 0x800000001165d23e1ddbc909800000009f58972b31c35fd3800000011aef34def991aa4a <|
  consChunk 288 0x80000000187c3a9085e92e8980000000333490d4355b5e3b8000000060696cf7b7a3c313 <|
  consChunk 288 0x8000000007786b2bd64dc7d6800000000cd27f7d6e20d1a680000000075064e9114993b8 <|
  consChunk 288 0x800000000b14c89512d80c7e8000000000bebbe21e033a6c800000000b498a49d3934061 <|
  consChunk 288 0x800000000501d526f60e54028000000006369e99bb1ee39380000000014e198cd66bb52d <|
  consChunk 288 0x80000000002c5372052983c48000000006aeb016ecc1af5f80000000007397b214a8926b <|
  consChunk 288 0x80000000000000001f4e4c76800000000013112541fd4cb48000000003e667b089953862 <|
  0x800000000008fdb50e8224cb800000000008fd07c0aa9cb7800000000000000001ee3ec2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3776` pass. -/
theorem node3776_first : firstCheck 3776 node3776 = true := by
  cega

/-- The fields `13` to `24` of the node `3776` pass. -/
theorem node3776_second : fieldsCheck 13 12 3776 node3776 = true := by
  cega

/-- The stored value of the node `3777`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3777 : ℕ :=
  consChunk 288 0x7ffffffffffffdbebf84bd1d7ffffffffffffd41a963cce280000000000002d4d4228aef <|
  consChunk 288 0x7fffffffffffff16523a58128000000000000131b6938669800000000000019d9e4ac457 <|
  consChunk 288 0x8000000000000082dee229e07fffffffffffffc87d46902980000000000000a7bb3331a3 <|
  consChunk 288 0x7fffffffffffffdc4ab181508000000000000047ed7f89817fffffffffffff9ee20d9d72 <|
  consChunk 288 0x800000000000003552e52a4580000000000000403e1090477fffffffffffffc8798ce536 <|
  consChunk 288 0x80000000000000126caf80bf7fffffffffffffcdf1505cb77ffffffffffffff1820abb4e <|
  consChunk 288 0x7ffffffffffffffeb4dd05c57fffffffffffffe0e1e2673a80000000000000190647e90d <|
  consChunk 288 0x8000000000000014f143af4d7ffffffffffffffaf3f47fb7800000000000001befd5c7e8 <|
  consChunk 288 0x80000004f588cbe7af41cc4080000004da12abec509d213f8000000000000004c483213f <|
  consChunk 288 0x80000001a7e38d6be3ecab9080000002831de48987c1dd1580000003faaa2096f134058d <|
  consChunk 288 0x80000000116f3ea4c159dfe5800000009f94ffb922bbf30b800000011af34e4341eca0e2 <|
  consChunk 288 0x8000000018906bca7f249fec800000003366bd2ee61fdd038000000060b23298382faeb5 <|
  consChunk 288 0x800000000774082df6660c46800000000cd36083eba7ba4c8000000007558e9e1644e6f2 <|
  consChunk 288 0x800000000b069ff578e568928000000000c0123a183a40b3800000000b3ef9bac5c39d57 <|
  consChunk 288 0x8000000004f493744ce87335800000000633ce31407b248f800000000149371d55099e41 <|
  consChunk 288 0x80000000002d3ced1b304aac8000000006a789e819f3066e800000000074fef2172ded42 <|
  consChunk 288 0x80000000000000001f3a1dcb800000000013b611505eef8d8000000003e9126f0197e6db <|
  0x800000000008f694b3d8b34b800000000008f5e6a1a46876800000000000000001ed3883

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3777` pass. -/
theorem node3777_first : firstCheck 3777 node3777 = true := by
  cega

/-- The fields `13` to `24` of the node `3777` pass. -/
theorem node3777_second : fieldsCheck 13 12 3777 node3777 = true := by
  cega

/-- The stored value of the node `3778`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3778 : ℕ :=
  consChunk 288 0x7ffffffffffffdb7f83f05977ffffffffffffd3a8e09308280000000000002db96808ea8 <|
  consChunk 288 0x7fffffffffffff126c3b07c1800000000000013673a6a4aa80000000000001a34ad1b029 <|
  consChunk 288 0x800000000000008520f7f4187fffffffffffffc787b01ff080000000000000aaa81cb589 <|
  consChunk 288 0x7fffffffffffffdbacba931b800000000000004909153ea47fffffffffffff9d3e477c89 <|
  consChunk 288 0x800000000000003608ee85748000000000000040de47a9c17fffffffffffffc7b8034519 <|
  consChunk 288 0x80000000000000127ba313777fffffffffffffcd1db187dc7ffffffffffffff12252025f <|
  consChunk 288 0x7ffffffffffffffefeccc8207fffffffffffffe08248c9fa8000000000000019c7eb2c3d <|
  consChunk 288 0x80000000000000154105a2f07ffffffffffffffb12ef0a92800000000000001c6c17bca9 <|
  consChunk 288 0x80000004f22e2614e0e91e6680000004d6a7cab653ddc0858000000000000004ca648473 <|
  consChunk 288 0x80000001a76b22a5ceac10a48000000281e52f6be412ffdc80000003f83950a5d554e5db <|
  consChunk 288 0x800000001178822c69440775800000009fcfd0bb510fed20800000011af4a383cfcfc561 <|
  consChunk 288 0x8000000018a5394cc4c57c08800000003399554daa598cdd8000000060fa8965f4bbb9b7 <|
  consChunk 288 0x80000000076f9a9592ea0fec800000000cd4e13fba6c162480000000075b01bbed342eef <|
  consChunk 288 0x800000000af8b457fd91adf38000000000c15fba414a72e5800000000b34f77ffae96d5b <|
  consChunk 288 0x8000000004e74f9c44b79597800000000630e892b5bf05278000000001447c2da555d1aa <|
  consChunk 288 0x80000000002e2b3b65a5713380000000069feba2bdf212ba8000000000766b61f7218da9 <|
  consChunk 288 0x80000000000000001f25affb8000000000145d0565df66d18000000003eb4b2acf8c888e <|
  0x800000000008ef6d7d232c20800000000008eebeaba6c249800000000000000001ec2d2b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3778` pass. -/
theorem node3778_first : firstCheck 3778 node3778 = true := by
  cega

/-- The fields `13` to `24` of the node `3778` pass. -/
theorem node3778_second : fieldsCheck 13 12 3778 node3778 = true := by
  cega

/-- The stored value of the node `3779`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3779 : ℕ :=
  consChunk 288 0x7ffffffffffffdb146dcaa547ffffffffffffd338cc7bfa380000000000002e23e4b3165 <|
  consChunk 288 0x7fffffffffffff0e8e232c5b800000000000013b258389d780000000000001a8e7a18f70 <|
  consChunk 288 0x80000000000000875fa8e8257fffffffffffffc693aa317380000000000000ad8ffca3d9 <|
  consChunk 288 0x7fffffffffffffdb0f69afda800000000000004a23281af67fffffffffffff9b9caef589 <|
  consChunk 288 0x8000000000000036bd69bc1b80000000000000417bc6bcbf7fffffffffffffc6f7a75c63 <|
  consChunk 288 0x800000000000001289c52c0f7fffffffffffffcc4bfa47ca7ffffffffffffff0c385cb26 <|
  consChunk 288 0x7fffffffffffffff4a3fb3437fffffffffffffe0246ed4cf800000000000001a89156f3b <|
  consChunk 288 0x80000000000000158fa470357ffffffffffffffb34372f99800000000000001ce70b1d41 <|
  consChunk 288 0x80000004eed119cbd5eafa5780000004d33ae046926c203c8000000000000004ce0944cb <|
  consChunk 288 0x80000001a6ef68bbba89d8668000000280a953709e68beb380000003f5c5a32434c2b207 <|
  consChunk 288 0x800000001181986c6e7e41c780000000a008e5cf86a00638800000011af3033d5c32d34b <|
  consChunk 288 0x8000000018ba99acf185160a8000000033cc465de3285933800000006142541b7c318cee <|
  consChunk 288 0x80000000076b226f7be15a24800000000cd6fd38f82b0168800000000760bb6a719b99be <|
  consChunk 288 0x800000000aeb064f1a73706a8000000000c2a4b19d6fa6bf800000000b2b81286814f14a <|
  consChunk 288 0x8000000004da0d3aaa38641680000000062dee9e7b77775080000000013fe926e2248991 <|
  consChunk 288 0x80000000002f1e963f2cea54800000000697d8b68be5bf14800000000077dcf3b84e0680 <|
  consChunk 288 0x80000000000000001f11020680000000001505e39b70bdd88000000003ed10968a2f44ed <|
  0x800000000008e83ec7402c01800000000008e78f3b8881d0800000000000000001eb1cc9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3779` pass. -/
theorem node3779_first : firstCheck 3779 node3779 = true := by
  cega

/-- The fields `13` to `24` of the node `3779` pass. -/
theorem node3779_second : fieldsCheck 13 12 3779 node3779 = true := by
  cega

/-- The stored value of the node `3780`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3780 : ℕ :=
  consChunk 288 0x7ffffffffffffdaaabcf3c787ffffffffffffd2ca610d3cb80000000000002e8cb193031 <|
  consChunk 288 0x7fffffffffffff0ab844a177800000000000013fcbced34a80000000000001ae7454fee0 <|
  consChunk 288 0x80000000000000899abc0bbf7fffffffffffffc5a14bbb3480000000000000b0728fa615 <|
  consChunk 288 0x7fffffffffffffda72d0242f800000000000004b3b9961797fffffffffffff99fd7099f0 <|
  consChunk 288 0x80000000000000377048fe24800000000000004216853f6a7fffffffffffffc6388cbf12 <|
  consChunk 288 0x800000000000001297183e807fffffffffffffcb7c3799a37ffffffffffffff065ac1bfb <|
  consChunk 288 0x7fffffffffffffff972d55837fffffffffffffdfc8560416800000000000001b49b81700 <|
  consChunk 288 0x8000000000000015dd18d4c17ffffffffffffffb57cbf7b8800000000000001d60a9a63a <|
  consChunk 288 0x80000004eb711d5f31751d0080000004cfcb689868e8119a8000000000000004cf67bc97 <|
  consChunk 288 0x80000001a670260f449d1e21800000027f6a0299da074cb580000003f34ea3ec397fbe87 <|
  consChunk 288 0x80000000118a7d0eed8cc4ff80000000a0401b876688c974800000011aee3e418a51d841 <|
  consChunk 288 0x8000000018d08360bd807e078000000033ff7d6aef690dd580000000618975b126dabc8d <|
  consChunk 288 0x8000000007669fc54f99910d800000000cd9afe793bce37b800000000766b8c44e267fa1 <|
  consChunk 288 0x800000000add966be4af12e98000000000c3e1641e3e273e800000000b2294474a409ba7 <|
  consChunk 288 0x8000000004cccff22d68edc380000000062ae135f693a9db80000000013b7e6f516b7e3a <|
  consChunk 288 0x8000000000301745b2629ae580000000068f54d001043f84800000000079539f5096f513 <|
  consChunk 288 0x80000000000000001efc12f4800000000015b09fe00560d38000000003ee61adc785ebb9 <|
  0x800000000008e107fbe9e8c8800000000008e057bafc27aa800000000000000001ea076b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3780` pass. -/
theorem node3780_first : firstCheck 3780 node3780 = true := by
  cega

/-- The fields `13` to `24` of the node `3780` pass. -/
theorem node3780_second : fieldsCheck 13 12 3780 node3780 = true := by
  cega

/-- The stored value of the node `3781`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3781 : ℕ :=
  consChunk 288 0x7ffffffffffffda4275294487ffffffffffffd25da1cdfba80000000000002ef3cb82fc9 <|
  consChunk 288 0x7fffffffffffff06eacd95b8800000000000014466551b7680000000000001b3f0b43d1e <|
  consChunk 288 0x800000000000008bd212a89b7fffffffffffffc4b0a1683d80000000000000b34fb0281a <|
  consChunk 288 0x7fffffffffffffd9d6f50dc7800000000000004c525b29767fffffffffffff9860a31bf3 <|
  consChunk 288 0x8000000000000038218aa5b58000000000000042ae7daeb37fffffffffffffc57ab93aab <|
  consChunk 288 0x8000000000000012a3a62b327fffffffffffffcaae6d8a837ffffffffffffff008cd8a57 <|
  consChunk 288 0x7fffffffffffffffe58afad67fffffffffffffdf6df6e246800000000000001c09c7ef07 <|
  consChunk 288 0x80000000000000162961a0447ffffffffffffffb7da946b1800000000000001dd8f4d143 <|
  consChunk 288 0x80000004e80dcffe95afc8de80000004cc59065ebf1d14038000000000000004ce791eb1 <|
  consChunk 288 0x80000001a5ed32786c522644800000027e270776b0a77c6780000003f0d402aed3944985 <|
  consChunk 288 0x8000000011932c8e75040a9680000000a07555e251b6af31800000011ae631cf55457753 <|
  consChunk 288 0x8000000018e6ee2d302868a8800000003432ea11070822728000000061cfd5d27026f925 <|
  consChunk 288 0x8000000007621295433090d0800000000cdcf59071bfb76580000000076cf7511c591979 <|
  consChunk 288 0x800000000ad065b582e32a968000000000c515e29e02ba03800000000b1a2f367e91538a <|
  consChunk 288 0x8000000004bf9bc8ea052210800000000627c1355ac8b93e8000000001373c93a1478786 <|
  consChunk 288 0x800000000031159fb5fc84c48000000006866410a6f1e4f480000000007acf569e2013d0 <|
  consChunk 288 0x80000000000000001ee6e1d28000000000165d4442fb6e1c8000000003ef3dcba132f69f <|
  0x800000000008d9c8b24251cd800000000008d917c11c0ea4800000000000000001e8ed20

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3781` pass. -/
theorem node3781_first : firstCheck 3781 node3781 = true := by
  cega

/-- The fields `13` to `24` of the node `3781` pass. -/
theorem node3781_second : fieldsCheck 13 12 3781 node3781 = true := by
  cega

/-- The stored value of the node `3782`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3782 : ℕ :=
  consChunk 288 0x7ffffffffffffd9db968ef857ffffffffffffd1f28e78cb480000000000002f593306b48 <|
  consChunk 288 0x7fffffffffffff0325c55e6a8000000000000148f50e4b7580000000000001b95cb8b0ca <|
  consChunk 288 0x800000000000008e05aafe6c7fffffffffffffc3c1ac924580000000000000b62759306f <|
  consChunk 288 0x7fffffffffffffd93bd42022800000000000004d67724eaf7fffffffffffff96c644e60c <|
  consChunk 288 0x8000000000000038d13a9dbc800000000000004343ad773b7fffffffffffffc4be232af0 <|
  consChunk 288 0x8000000000000012af814f6f7fffffffffffffc9e2967a477fffffffffffffefacf5e84e <|
  consChunk 288 0x8000000000000000354b17187fffffffffffffdf15401aa1800000000000001cc93d10c1 <|
  consChunk 288 0x80000000000000167483e71f7ffffffffffffffba5c74489800000000000001e4ff649cd <|
  consChunk 288 0x80000004e4a70eafc958ceee80000004c8e3969b424036488000000000000004cb39f464 <|
  consChunk 288 0x80000001a566813b953b6829800000027ce05275fe5d60fb80000003ee55a5a3180d2207 <|
  consChunk 288 0x80000000119ba4c7b9eaf0c580000000a0a88535467d4350800000011adacf23bc90ab5c <|
  consChunk 288 0x8000000018fdd447abaf8754800000003466809e17a9ed09800000006215645260b5c12d <|
  consChunk 288 0x80000000075d7accb11424e4800000000ce0cbef945d19e580000000077375655d1e5e30 <|
  consChunk 288 0x800000000ac375ff5dd9af038000000000c641eede4678d9800000000b1251a43e9351d1 <|
  consChunk 288 0x8000000004b27568b84093568000000006248f6ed9ed24848000000001332461645ed29a <|
  consChunk 288 0x8000000000321a035f6cb0cd80000000067d0b3869636f4480000000007c4ff8159a6b7f <|
  consChunk 288 0x80000000000000001ed16db28000000000170bf1e111b91a8000000003efa4bc340c2fe6 <|
  0x800000000008d280c73f5821800000000008d1cf2ad6b406800000000000000001e7cdf7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3782` pass. -/
theorem node3782_first : firstCheck 3782 node3782 = true := by
  cega

/-- The fields `13` to `24` of the node `3782` pass. -/
theorem node3782_second : fieldsCheck 13 12 3782 node3782 = true := by
  cega

/-- The stored value of the node `3783`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3783 : ℕ :=
  consChunk 288 0x7ffffffffffffd9761e383ba7ffffffffffffd189238f8f980000000000002fbcebbbc53 <|
  consChunk 288 0x7ffffffffffffeff6911b92c800000000000014d781789f080000000000001beb885cae2 <|
  consChunk 288 0x8000000000000090359ca54e7fffffffffffffc2d464b21980000000000000b8f9a22278 <|
  consChunk 288 0x7fffffffffffffd8a15eef03800000000000004e7af440637fffffffffffff952e3f0317 <|
  consChunk 288 0x80000000000000397f70c8708000000000000043d61440cc7fffffffffffffc402b33ac2 <|
  consChunk 288 0x8000000000000012bac3bcc67fffffffffffffc918a47c137fffffffffffffef5234368a <|
  consChunk 288 0x8000000000000000865d323b7fffffffffffffdebe17a187800000000000001d88120e1c <|
  consChunk 288 0x8000000000000016be89fd4a7ffffffffffffffbd01a638c800000000000001ec5beb491 <|
  consChunk 288 0x80000004e13cfb957e8e6d2780000004c56b374b085a9b008000000000000004c5aa1b18 <|
  consChunk 288 0x80000001a4dc24fcf0df6a76800000027b95fedf0e70e00680000003ebd3b025572bbac5 <|
  consChunk 288 0x8000000011a3e53eaf1aabf480000000a0d9a86785729001800000011acc1eb193de5882 <|
  consChunk 288 0x80000000191532e9296c36cc80000000349a3b276f8dae5580000000625a1ad953a1f0bd <|
  consChunk 288 0x800000000758d846a10c60ef800000000ce5328aac6058f580000000077a325355d02c96 <|
  consChunk 288 0x800000000ab6ca0b16400b5e8000000000c764f23495219b800000000b0afcce0a8152dd <|
  consChunk 288 0x8000000004a56234fe1eccd48000000006214ca843304acd80000000012f36edef48e64e <|
  consChunk 288 0x80000000003324d0fff41add8000000006734fb60e268b6980000000007dd5436021ad09 <|
  consChunk 288 0x80000000000000001ebbb5ab800000000017bcde130467ed8000000003ef96c53eab85d6 <|
  0x800000000008cb306eab8ed0800000000008ca7e2bef5bfb800000000000000001e6a9ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3783` pass. -/
theorem node3783_first : firstCheck 3783 node3783 = true := by
  cega

/-- The fields `13` to `24` of the node `3783` pass. -/
theorem node3783_second : fieldsCheck 13 12 3783 node3783 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
