/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0801
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6504` to `6511` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6504` to `6511`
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

* `node6504` to `node6511`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6504_first`, `_second` to `node6511_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6504`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6504 : ℕ :=
  consChunk 288 0x7ffffffffffffffb11e99f0b7ffffffffffffff6ca3fc80a800000000000000198e125dd <|
  consChunk 288 0x7ffffffffffffffd559da3388000000000000002d87ee14c800000000000000426f3229e <|
  consChunk 288 0x80000000000000019ac274c37fffffffffffffff275df4b38000000000000001ad891b0d <|
  consChunk 288 0x7fffffffffffffff99afc85e8000000000000000f7225bc57ffffffffffffffef0247550 <|
  consChunk 288 0x8000000000000000a64f9336800000000000000075fb93417fffffffffffffff699279f4 <|
  consChunk 288 0x80000000000000002f32a87d7fffffffffffffff865c5bf47fffffffffffffffebc3fb12 <|
  consChunk 288 0x800000000000000017d86a2f7fffffffffffffff9eedfa39800000000000000056dcfc6f <|
  consChunk 288 0x8000000000000000485ac93e80000000000000000c93a9818000000000000000569c8bbc <|
  consChunk 288 0x800000000011233626a854e3800000000000fec5ac988d5f7ffffffffffffffffda1da87 <|
  consChunk 288 0x8000000000018f712430ce59800000000003423c0580f9dc8000000000046b669d2d9cbb <|
  consChunk 288 0x800000000000237169aa8f4e8000000000008b7a8de3bb1280000000000150a62948b19c <|
  consChunk 288 0x8000000000002b659a056376800000000000384396b34b4c80000000000079d159f528a5 <|
  consChunk 288 0x8000000000000a5cd062b6c7800000000000114e9af8e85c800000000000081237182f68 <|
  consChunk 288 0x8000000000000b438f58a67b800000000000004899d4aea180000000000013aa3e7100b7 <|
  consChunk 288 0x80000000000006bfbc09c52e800000000000058eb1f50d6880000000000001b88ec94f50 <|
  consChunk 288 0x80000000000000204e2e800380000000000005af94447d2c800000000000006557a0e3f1 <|
  consChunk 288 0x8000000000000000191ffc678000000000000001680499ee80000000000003c8217bc0c3 <|
  0x8000000000005df6fb1cbedf8000000000000fc0710b9b5180000000000000002894eb24

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6504` pass. -/
theorem node6504_first : firstCheck 6504 node6504 = true := by
  cega

/-- The fields `13` to `24` of the node `6504` pass. -/
theorem node6504_second : fieldsCheck 13 12 6504 node6504 = true := by
  cega

/-- The stored value of the node `6505`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6505 : ℕ :=
  consChunk 288 0x7ffffffffffffffafeceb96c7ffffffffffffff6a6a8cb4e80000000000000019fe1e4d2 <|
  consChunk 288 0x7ffffffffffffffd4b2f965b8000000000000002e39225dc8000000000000004371b4e7c <|
  consChunk 288 0x8000000000000001a111e0fa7fffffffffffffff24006c3a8000000000000001b4161150 <|
  consChunk 288 0x7fffffffffffffff9812438a8000000000000000faf334f07ffffffffffffffeebf4490a <|
  consChunk 288 0x8000000000000000a8e5cef4800000000000000077bf72fe7fffffffffffffff674130dd <|
  consChunk 288 0x80000000000000002ff213167fffffffffffffff848058197fffffffffffffffeb8055b0 <|
  consChunk 288 0x8000000000000000182e38057fffffffffffffff9d683441800000000000000058282871 <|
  consChunk 288 0x80000000000000004975882780000000000000000cbbcf00800000000000000057edb629 <|
  consChunk 288 0x8000000000116522f0e8608c800000000001034f172cf4747ffffffffffffffffda02c1d <|
  consChunk 288 0x800000000001959480cae4778000000000034ef2b4e41fdc8000000000047ca76e810203 <|
  consChunk 288 0x80000000000023ff4c2f7e998000000000008da4e383506f80000000000155d4593a4ab3 <|
  consChunk 288 0x8000000000002c13fd8ddba7800000000000392677f024728000000000007bb68b43cb59 <|
  consChunk 288 0x8000000000000a8431707f5580000000000011953561b6e480000000000008339bec3c13 <|
  consChunk 288 0x8000000000000b7047176bdf800000000000004972d42fa980000000000013f9dbe568ef <|
  consChunk 288 0x80000000000006db61f6e11e80000000000005a3c1dccb8e80000000000001c013c18c1d <|
  consChunk 288 0x8000000000000020a479061780000000000005c614ec08848000000000000066a22f280f <|
  consChunk 288 0x80000000000000001984b11c800000000000000168d4df2180000000000003d6ee61a808 <|
  0x8000000000005e51ba9bda388000000000000fdeeb289a76800000000000000028977a2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6505` pass. -/
theorem node6505_first : firstCheck 6505 node6505 = true := by
  cega

/-- The fields `13` to `24` of the node `6505` pass. -/
theorem node6505_second : fieldsCheck 13 12 6505 node6505 = true := by
  cega

/-- The stored value of the node `6506`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6506 : ℕ :=
  consChunk 288 0x7ffffffffffffffaeb4fbfa87ffffffffffffff6827268788000000000000001a71d2bea <|
  consChunk 288 0x7ffffffffffffffd40823a168000000000000002eee80cd68000000000000004479a89af <|
  consChunk 288 0x8000000000000001a78da5947fffffffffffffff208e6c398000000000000001bad15172 <|
  consChunk 288 0x7fffffffffffffff96651db68000000000000000fee150597ffffffffffffffee7a1fa42 <|
  consChunk 288 0x8000000000000000ab90c4c580000000000000007988f13e7fffffffffffffff64da6ae9 <|
  consChunk 288 0x800000000000000030bcbe747fffffffffffffff82978baf7fffffffffffffffeb411726 <|
  consChunk 288 0x800000000000000018808db77fffffffffffffff9bd519c8800000000000000059775a82 <|
  consChunk 288 0x80000000000000004a962f9080000000000000000cdfc8ab80000000000000005947b104 <|
  consChunk 288 0x800000000011a86cc97a8cc98000000000010802e54c995c7ffffffffffffffffda261d8 <|
  consChunk 288 0x8000000000019beb0a8eb3e38000000000035c03fafcb5fc8000000000048e6034d85ee1 <|
  consChunk 288 0x8000000000002491bdccf45f8000000000008fe59942f6538000000000015b2e708c6b42 <|
  consChunk 288 0x8000000000002cca45b2ecbd8000000000003a143ca669008000000000007daf4ea3700a <|
  consChunk 288 0x8000000000000aac03f9199180000000000011dfc6a2fec08000000000000856ef9aa5b0 <|
  consChunk 288 0x8000000000000b9eba9b7834800000000000004a28703ca1800000000000144d42ebce89 <|
  consChunk 288 0x80000000000006f87d17b8b880000000000005b90ccca2b080000000000001c850669943 <|
  consChunk 288 0x8000000000000020e566205980000000000005dd6e72b3688000000000000067ca772ab5 <|
  consChunk 288 0x800000000000000019eae28780000000000000016636008980000000000003e62441b0e9 <|
  0x8000000000005eaca54240548000000000000ffd90520c0a8000000000000000289a20bb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6506` pass. -/
theorem node6506_first : firstCheck 6506 node6506 = true := by
  cega

/-- The fields `13` to `24` of the node `6506` pass. -/
theorem node6506_second : fieldsCheck 13 12 6506 node6506 = true := by
  cega

/-- The stored value of the node `6507`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6507 : ℕ :=
  consChunk 288 0x7ffffffffffffffad77e77417ffffffffffffff65dadfdc28000000000000001ae818e41 <|
  consChunk 288 0x7ffffffffffffffd35a3d6fb8000000000000002fa71858a80000000000000045860c621 <|
  consChunk 288 0x8000000000000001ae29bff77fffffffffffffff1d0c64f88000000000000001c1ae1380 <|
  consChunk 288 0x7fffffffffffffff94adbe72800000000000000102e418a47ffffffffffffffee3382b9d <|
  consChunk 288 0x8000000000000000ae4a2fde80000000000000007b586c597fffffffffffffff62658889 <|
  consChunk 288 0x8000000000000000318ddf0d7fffffffffffffff80a560337fffffffffffffffeb034fff <|
  consChunk 288 0x800000000000000018d203fe7fffffffffffffff9a38f7dd80000000000000005acade49 <|
  consChunk 288 0x80000000000000004bbbaadf80000000000000000d0232a480000000000000005aa82f4c <|
  consChunk 288 0x800000000011ecd5fed142e28000000000010cd1eb6925b97ffffffffffffffffda65a10 <|
  consChunk 288 0x800000000001a265034d7eb680000000000369577c214664800000000004a07160d9dee7 <|
  consChunk 288 0x80000000000025275dab7e448000000000009234d8f3846880000000000160a6c3efcdf4 <|
  consChunk 288 0x8000000000002d8586838ed78000000000003b08c43547988000000000007fb4c5968520 <|
  consChunk 288 0x8000000000000ad455dde51c800000000000122cb9940005800000000000087b68e340cd <|
  consChunk 288 0x8000000000000bce51999551800000000000004acfd1a13080000000000014a304bfa93a <|
  consChunk 288 0x80000000000007167a91485a80000000000005ce9b122e8a80000000000001d0f2e4b5a7 <|
  consChunk 288 0x80000000000000211d92df6d80000000000005f557e77d8e8000000000000068e62d29a7 <|
  consChunk 288 0x80000000000000001a52962a80000000000000016246e8d680000000000003f5a6dfd89c <|
  0x8000000000005f07b1fa9e1a800000000000101c5dc51f598000000000000000289ce649

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6507` pass. -/
theorem node6507_first : firstCheck 6507 node6507 = true := by
  cega

/-- The fields `13` to `24` of the node `6507` pass. -/
theorem node6507_second : fieldsCheck 13 12 6507 node6507 = true := by
  cega

/-- The stored value of the node `6508`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6508 : ℕ :=
  consChunk 288 0x7ffffffffffffffac37054e07ffffffffffffff63870b3768000000000000001b5fa292a <|
  consChunk 288 0x7ffffffffffffffd2aa5a6f28000000000000003061c64c18000000000000004695a9ce2 <|
  consChunk 288 0x8000000000000001b4d7b8217fffffffffffffff197fb2858000000000000001c89cf0c5 <|
  consChunk 288 0x7fffffffffffffff92f2a491800000000000000106f135b37ffffffffffffffedec3ac08 <|
  consChunk 288 0x8000000000000000b10a830b80000000000000007d2e54307fffffffffffffff5feb6bba <|
  consChunk 288 0x8000000000000000325fb00d7fffffffffffffff7eadf1e77fffffffffffffffeac379b9 <|
  consChunk 288 0x80000000000000001925b9f77fffffffffffffff9898fbf680000000000000005c230e4d <|
  consChunk 288 0x80000000000000004ce4ae1c80000000000000000d262fb580000000000000005c0c6b0c <|
  consChunk 288 0x8000000000123212eb3dc00f80000000000111aa917208877ffffffffffffffffda9836c <|
  consChunk 288 0x800000000001a8ef36b99ed780000000000376cf7ec38f86800000000004b2b476a2448f <|
  consChunk 288 0x80000000000025be7f1dfbfe80000000000094890f52e1e2800000000001662ca8c16dda <|
  consChunk 288 0x8000000000002e422e7bbe388000000000003bff03408d2b80000000000081be8e5ea5ee <|
  consChunk 288 0x8000000000000afd37a6df09800000000000127a1db75b1080000000000008a012438f3f <|
  consChunk 288 0x8000000000000bfe5236cd69800000000000004b820993a680000000000014f961c6af38 <|
  consChunk 288 0x8000000000000734a73584d880000000000005e47692e9ce80000000000001d995fd0ab5 <|
  consChunk 288 0x80000000000000215bc983bb800000000000060d78331abf800000000000006a0f063879 <|
  consChunk 288 0x80000000000000001abbd19c80000000000000015f4b8f04800000000000040553f87631 <|
  0x8000000000005f62e5f2e89c800000000000103b5545b1d48000000000000000289fc6b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6508` pass. -/
theorem node6508_first : firstCheck 6508 node6508 = true := by
  cega

/-- The fields `13` to `24` of the node `6508` pass. -/
theorem node6508_second : fieldsCheck 13 12 6508 node6508 = true := by
  cega

/-- The stored value of the node `6509`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6509 : ℕ :=
  consChunk 288 0x7ffffffffffffffaaf39a3e17ffffffffffffff612ce88fb8000000000000001bd7342a5 <|
  consChunk 288 0x7ffffffffffffffd1f97fce1800000000000000311d7724e80000000000000047a75adf8 <|
  consChunk 288 0x8000000000000001bb89d50b7fffffffffffffff15ed69898000000000000001cf8f4beb <|
  consChunk 288 0x7fffffffffffffff9139f8c080000000000000010afed5627ffffffffffffffeda50a464 <|
  consChunk 288 0x8000000000000000b3ca933c80000000000000007f0b165f7fffffffffffffff5d7484c1 <|
  consChunk 288 0x8000000000000000332cb5ab7fffffffffffffff7cb526b67fffffffffffffffea7e3a21 <|
  consChunk 288 0x8000000000000000197ea8967fffffffffffffff96fa100f80000000000000005d80438e <|
  consChunk 288 0x80000000000000004e1000f480000000000000000d4ebb6880000000000000005d71c2bb <|
  consChunk 288 0x80000000001277dae5198b9f800000000001167c9f0450a07ffffffffffffffffda96b9c <|
  consChunk 288 0x800000000001af77277529e9800000000003844f6d3cc18a800000000004c5047ad31fcd <|
  consChunk 288 0x80000000000026558743ba5b80000000000096d8fe0967d98000000000016bb015736f9c <|
  consChunk 288 0x8000000000002efccc021d6a8000000000003cf21a189b1280000000000083c4949e68d4 <|
  consChunk 288 0x8000000000000b26b93839cc80000000000012c611fa72e380000000000008c3feb2a741 <|
  consChunk 288 0x8000000000000c2e09265499800000000000004c568bd312800000000000154eaa3603d4 <|
  consChunk 288 0x8000000000000752561178ea80000000000005faa8bde43a80000000000001e1d6927443 <|
  consChunk 288 0x8000000000000021adbb3faa8000000000000625793b194c800000000000006b5d181a0b <|
  consChunk 288 0x80000000000000001b269a9380000000000000015f238a8180000000000004150a9bca76 <|
  0x8000000000005fbe4da35e14800000000000105a7bd01ead800000000000000028a2b5ee

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6509` pass. -/
theorem node6509_first : firstCheck 6509 node6509 = true := by
  cega

/-- The fields `13` to `24` of the node `6509` pass. -/
theorem node6509_second : fieldsCheck 13 12 6509 node6509 = true := by
  cega

/-- The stored value of the node `6510`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6510 : ℕ :=
  consChunk 288 0x7ffffffffffffffa9ae8dc037ffffffffffffff5ecd58ef28000000000000001c4deb8b3 <|
  consChunk 288 0x7ffffffffffffffd14868ff680000000000000031d96511d80000000000000048ba4d7bc <|
  consChunk 288 0x8000000000000001c236339e7fffffffffffffff12592f198000000000000001d67a9a2b <|
  consChunk 288 0x7fffffffffffffff8f882d7f80000000000000010f05dfba7ffffffffffffffed5e7dea3 <|
  consChunk 288 0x8000000000000000b6853300800000000000000080ef0ab47fffffffffffffff5b06f052 <|
  consChunk 288 0x800000000000000033f0f4507fffffffffffffff7abdcd707fffffffffffffffea311fe9 <|
  consChunk 288 0x800000000000000019defbe87fffffffffffffff955fc12f80000000000000005ee2c53c <|
  consChunk 288 0x80000000000000004f3cc69880000000000000000d7e021f80000000000000005ed650fb <|
  consChunk 288 0x800000000012bdf8e17a00078000000000011b3cdf5920157ffffffffffffffffda4496d <|
  consChunk 288 0x800000000001b5ef325b84c580000000000391c241e742a6800000000004d74641f439af <|
  consChunk 288 0x80000000000026eb4958ab5f800000000000991dcc666ef7800000000001712538f7d94f <|
  consChunk 288 0x8000000000002fb2d2ceff4d8000000000003dde6bdf736c80000000000085c0e0116cdb <|
  consChunk 288 0x8000000000000b50e6a782b1800000000000130f30853bc480000000000008e67ed178f4 <|
  consChunk 288 0x8000000000000c5cf1a92e0f800000000000004d5e4f2cd780000000000015a19ecaf376 <|
  consChunk 288 0x800000000000076f072d921f80000000000006113899974c80000000000001e96a2e5901 <|
  consChunk 288 0x80000000000000221d372f92800000000000063d1b04ac0d800000000000006ce1c8efc4 <|
  consChunk 288 0x80000000000000001b92f6da8000000000000001630801418000000000000424b27c1eb3 <|
  0x800000000000601a1084818c8000000000001079e0303d89800000000000000028a59016

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6510` pass. -/
theorem node6510_first : firstCheck 6510 node6510 = true := by
  cega

/-- The fields `13` to `24` of the node `6510` pass. -/
theorem node6510_second : fieldsCheck 13 12 6510 node6510 = true := by
  cega

/-- The stored value of the node `6511`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6511 : ℕ :=
  consChunk 288 0x7ffffffffffffffa86832c6f7ffffffffffffff5c68a5b8e8000000000000001cc374728 <|
  consChunk 288 0x7ffffffffffffffd0975bb9980000000000000032954657280000000000000049ce357fe <|
  consChunk 288 0x8000000000000001c8d911f57fffffffffffffff0ec45cbe8000000000000001dd5ad435 <|
  consChunk 288 0x7fffffffffffffff8ddefa0f800000000000000113039a5f7ffffffffffffffed18cbfff <|
  consChunk 288 0x8000000000000000b938644c800000000000000082da642d7fffffffffffffff58a51147 <|
  consChunk 288 0x800000000000000034aad7fe7fffffffffffffff78c8f6fa7fffffffffffffffe9db2ed4 <|
  consChunk 288 0x80000000000000001a4796da7fffffffffffffff93cb6e538000000000000000604abc1c <|
  consChunk 288 0x8000000000000000506ab29380000000000000000db4e432800000000000000060395d5c <|
  consChunk 288 0x8000000000130458219c2d248000000000011fe7d0a981c97ffffffffffffffffd9963c8 <|
  consChunk 288 0x800000000001bc51bd8c3ae18000000000039f1f72fc1696800000000004e96ece5d7b72 <|
  consChunk 288 0x800000000000277f4d1f44a08000000000009b54a09ae91c80000000000176873cf5f912 <|
  consChunk 288 0x8000000000003063348631748000000000003ec27732070a80000000000087b0f97c7787 <|
  consChunk 288 0x8000000000000b7bc5ed01da8000000000001354e2e4c7c680000000000009074a5400e5 <|
  consChunk 288 0x8000000000000c8ad4911b61800000000000004ea06b43b880000000000015f1bb9efb93 <|
  consChunk 288 0x800000000000078a85a8f2538000000000000628296a241380000000000001f03105e6b7 <|
  consChunk 288 0x8000000000000022ae4b96a1800000000000065442a987c9800000000000006ea43bdb82 <|
  consChunk 288 0x80000000000000001c00ec5780000000000000016b7f142b800000000000043441a6eecd <|
  0x80000000000060763874345480000000000010998718969a800000000000000028a84b27

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6511` pass. -/
theorem node6511_first : firstCheck 6511 node6511 = true := by
  cega

/-- The fields `13` to `24` of the node `6511` pass. -/
theorem node6511_second : fieldsCheck 13 12 6511 node6511 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
