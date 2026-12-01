/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0816
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6624` to `6631` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6624` to `6631`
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

* `node6624` to `node6631`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6624_first`, `_second` to `node6631_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6624`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6624 : ℕ :=
  consChunk 288 0x7fffffffffffffe5b9cf905c7fffffffffffffce4621637c800000000000000a059e54b4 <|
  consChunk 288 0x7ffffffffffffff190afdd99800000000000000f254e02cf80000000000000166db17070 <|
  consChunk 288 0x8000000000000008a8e1e6bc7ffffffffffffffb372e55ef8000000000000008d712a259 <|
  consChunk 288 0x7ffffffffffffffdc6d991bc800000000000000538ad036a7ffffffffffffffa5b41e322 <|
  consChunk 288 0x800000000000000391b090e38000000000000002794167b07ffffffffffffffcf3333079 <|
  consChunk 288 0x8000000000000000ebfb8c2d7ffffffffffffffd7820e3ed7fffffffffffffff99ef1409 <|
  consChunk 288 0x8000000000000000872e9f817ffffffffffffffde51c36e38000000000000001cc695ae1 <|
  consChunk 288 0x80000000000000018bc36a65800000000000000042948a868000000000000001c741c8ad <|
  consChunk 288 0x80000000005a04d4c249dd1d8000000000068503b891e9617ffffffffffffffff86fd1c3 <|
  consChunk 288 0x80000000000832c7b2f2602a800000000011260b83682fcd8000000000173c1a1e8a233e <|
  consChunk 288 0x800000000000c28e8d07bbb8800000000002d9df86486878800000000006eecb5a25b7bc <|
  consChunk 288 0x800000000000e4c3d8e66dad8000000000012786ea4ea4288000000000028120aa281dd6 <|
  consChunk 288 0x800000000000366aee6d5de18000000000005ab0f7ef14ff8000000000002b79959a6c59 <|
  consChunk 288 0x8000000000003b21b824166680000000000001831c742cdb800000000000689d4d535bd3 <|
  consChunk 288 0x8000000000002433d04fb4f98000000000001d086546ae77800000000000092320d4674f <|
  consChunk 288 0x80000000000000a79824c1498000000000001dc6b0f59148800000000000022b4901403c <|
  consChunk 288 0x80000000000000009971464e800000000000000e8089e6a2800000000000140a5b149ace <|
  0x8000000000008fa005ca7b8380000000000024cd22419ae780000000000000002b22cbb4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6624` pass. -/
theorem node6624_first : firstCheck 6624 node6624 = true := by
  cega

/-- The fields `13` to `24` of the node `6624` pass. -/
theorem node6624_second : fieldsCheck 13 12 6624 node6624 = true := by
  cega

/-- The stored value of the node `6625`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6625 : ℕ :=
  consChunk 288 0x7fffffffffffffe55fc52e4e7fffffffffffffcd99750baa800000000000000a2b39c3b9 <|
  consChunk 288 0x7ffffffffffffff15e42d9d3800000000000000f59463e908000000000000016bbbc322c <|
  consChunk 288 0x8000000000000008c71ef9b27ffffffffffffffb25d831a08000000000000008f53722f7 <|
  consChunk 288 0x7ffffffffffffffdbecbdb7c80000000000000054af8356f7ffffffffffffffa47cb4ce4 <|
  consChunk 288 0x80000000000000039e64ef25800000000000000281c1b4667ffffffffffffffce8e5f963 <|
  consChunk 288 0x8000000000000000ef0788d97ffffffffffffffd6f696dda7fffffffffffffff98bb2fad <|
  consChunk 288 0x80000000000000008905f3d97ffffffffffffffddd87334c8000000000000001d28420a2 <|
  consChunk 288 0x800000000000000191358d5d8000000000000000436876db8000000000000001cd4b870b <|
  consChunk 288 0x80000000005b3629c5da1e448000000000069e3227266e457ffffffffffffffff8765c99 <|
  consChunk 288 0x8000000000084eba5fdfeafd8000000000116075194ec1de8000000000178af42315fc15 <|
  consChunk 288 0x800000000000c53e330f8366800000000002e39f8f8da0208000000000070686ae0557a0 <|
  consChunk 288 0x800000000000e7d9e1915ec78000000000012b822cec36cf80000000000289bc2e797891 <|
  consChunk 288 0x80000000000037219d7a8c348000000000005beb9760a2e28000000000002c145b17fc95 <|
  consChunk 288 0x8000000000003bec32013a248000000000000187dae776ba8000000000006a0a27e34252 <|
  consChunk 288 0x80000000000024b38a91fef88000000000001d696957dd2080000000000009446373e436 <|
  consChunk 288 0x80000000000000a9806f6ba38000000000001e2c66de50d5800000000000023256bfc4dc <|
  consChunk 288 0x80000000000000009bc137ff800000000000000ecbada198800000000000144f07f7cc45 <|
  0x800000000000901bfc9d2c1e800000000000250cd9a8035b80000000000000002b2bf54c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6625` pass. -/
theorem node6625_first : firstCheck 6625 node6625 = true := by
  cega

/-- The fields `13` to `24` of the node `6625` pass. -/
theorem node6625_second : fieldsCheck 13 12 6625 node6625 = true := by
  cega

/-- The stored value of the node `6626`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6626 : ℕ :=
  consChunk 288 0x7fffffffffffffe504475ad07fffffffffffffccea367a3e800000000000000a51a4287f <|
  consChunk 288 0x7ffffffffffffff12aeda2b4800000000000000f8e29a72980000000000000170b136bff <|
  consChunk 288 0x8000000000000008e5f5c3bb7ffffffffffffffb1430e52c800000000000000913f42262 <|
  consChunk 288 0x7ffffffffffffffdb68a6dba80000000000000055da66f027ffffffffffffffa33e7022e <|
  consChunk 288 0x8000000000000003ab60780880000000000000028a5c94297ffffffffffffffcde588f24 <|
  consChunk 288 0x8000000000000000f2311da67ffffffffffffffd66869a167fffffffffffffff9790aaec <|
  consChunk 288 0x80000000000000008ad8829e7ffffffffffffffdd5c4e76f8000000000000001d8b15cbd <|
  consChunk 288 0x800000000000000196beed2480000000000000004433cb948000000000000001d3728f88 <|
  consChunk 288 0x80000000005c6c7689965bc5800000000006b7fb366fe1ae7ffffffffffffffff886e0e9 <|
  consChunk 288 0x8000000000086b4ec457d2f88000000000119c0a49b5fb44800000000017db5acbad2fce <|
  consChunk 288 0x800000000000c7fd2325d734800000000002eda2d6e2cfd58000000000071ecced2f2094 <|
  consChunk 288 0x800000000000eb07418c06908000000000012f9d2846064a8000000000029292cfcbe18d <|
  consChunk 288 0x80000000000037da57fcdf2b8000000000005d317ec682938000000000002cb4b34aaba0 <|
  consChunk 288 0x8000000000003cbbefc4bc7c800000000000018c4bb87f7a8000000000006b8232fd90e8 <|
  consChunk 288 0x800000000000253786d3a9298000000000001dcb7dda9df680000000000009679719580e <|
  consChunk 288 0x80000000000000ab3810c6898000000000001e94b3eeef1480000000000002391de73a6c <|
  consChunk 288 0x80000000000000009e1a3afd800000000000000f1040fc668000000000001495139fe213 <|
  0x800000000000909846212034800000000000254cf32d782d80000000000000002b35377f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6626` pass. -/
theorem node6626_first : firstCheck 6626 node6626 = true := by
  cega

/-- The fields `13` to `24` of the node `6626` pass. -/
theorem node6626_second : fieldsCheck 13 12 6626 node6626 = true := by
  cega

/-- The stored value of the node `6627`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6627 : ℕ :=
  consChunk 288 0x7fffffffffffffe4a77d10f57fffffffffffffcc3889bd74800000000000000a78b684cf <|
  consChunk 288 0x7ffffffffffffff0f6cfd420800000000000000fc3d6bf7080000000000000175b940406 <|
  consChunk 288 0x8000000000000009054b68367ffffffffffffffb02420fff8000000000000009332ce86a <|
  consChunk 288 0x7ffffffffffffffdae216419800000000000000570a468ae7ffffffffffffffa1facf27c <|
  consChunk 288 0x8000000000000003b8951de3800000000000000293130bb67ffffffffffffffcd39ba938 <|
  consChunk 288 0x8000000000000000f56d594c7ffffffffffffffd5d8009717fffffffffffffff9668d452 <|
  consChunk 288 0x80000000000000008cac443c7ffffffffffffffdcddefa4f8000000000000001def1d6f7 <|
  consChunk 288 0x80000000000000019c5d2f2c800000000000000044fc84ef8000000000000001d9b1b84f <|
  consChunk 288 0x80000000005da7337e536c14800000000006d238eddc15527ffffffffffffffff89c820a <|
  consChunk 288 0x800000000008886117710006800000000011d8941dd8ea9c8000000000182d06ab39c82f <|
  consChunk 288 0x800000000000cac8406ab170800000000002f7d776c7aa69800000000007377f0dd5aebb <|
  consChunk 288 0x800000000000ee454962972e80000000000133ce67ee04228000000000029b94e255e562 <|
  consChunk 288 0x800000000000389540fd1dbf8000000000005e7f0add17408000000000002d58d24218d0 <|
  consChunk 288 0x8000000000003d8f9644238880000000000001909ee9de2a8000000000006d022748263e <|
  consChunk 288 0x80000000000025be7487fa6f8000000000001e2eb763ffea800000000000098bfde86cd8 <|
  consChunk 288 0x80000000000000acdb56c1088000000000001efef1b482f8800000000000023fcfb6c7c2 <|
  consChunk 288 0x8000000000000000a07c74dd800000000000000f52d117ba80000000000014dc3e0e13f6 <|
  0x8000000000009114da7d6619800000000000258d6b3dbe3080000000000000002b3e9746

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6627` pass. -/
theorem node6627_first : firstCheck 6627 node6627 = true := by
  cega

/-- The fields `13` to `24` of the node `6627` pass. -/
theorem node6627_second : fieldsCheck 13 12 6627 node6627 = true := by
  cega

/-- The stored value of the node `6628`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6628 : ℕ :=
  consChunk 288 0x7fffffffffffffe4499660c57fffffffffffffcb849c42a5800000000000000aa0415d43 <|
  consChunk 288 0x7ffffffffffffff0c2105417800000000000000ffa245aab8000000000000017ad129792 <|
  consChunk 288 0x800000000000000924feee967ffffffffffffffaf017964f800000000000000952be3aad <|
  consChunk 288 0x7ffffffffffffffda59f8b3d800000000000000583da75bb7ffffffffffffffa0b3a71fc <|
  consChunk 288 0x8000000000000003c5f1a15f80000000000000029be64fd57ffffffffffffffcc8c3bed8 <|
  consChunk 288 0x8000000000000000f8aedc9d7ffffffffffffffd545f181d7fffffffffffffff953b8213 <|
  consChunk 288 0x80000000000000008e8881f37ffffffffffffffdc5e13fdd8000000000000001e54680d5 <|
  consChunk 288 0x8000000000000001a20d74ca800000000000000045c9efef8000000000000001e002aa78 <|
  consChunk 288 0x80000000005ee5b5df88f86a800000000006ecbef0889d947ffffffffffffffff8b14a3c <|
  consChunk 288 0x800000000008a5c4d2e1559080000000001215ce155d71738000000000187f9ecc3c0a19 <|
  consChunk 288 0x800000000000cd9bb0d8ad11800000000003022728da4b4c80000000000750767bbea230 <|
  consChunk 288 0x800000000000f18baaa0d130800000000001380a2be9963e800000000002a4aeee7e2ab2 <|
  consChunk 288 0x8000000000003952824fabc38000000000005fcfb3f4708b8000000000002dfe7f114d54 <|
  consChunk 288 0x8000000000003e6575cf522480000000000001950f4e40cd8000000000006e85f3b7335d <|
  consChunk 288 0x8000000000002646b2f7da778000000000001e932e95dd6180000000000009b0aa4272f3 <|
  consChunk 288 0x80000000000000ae8cb3c5dc8000000000001f6a50d6b6a58000000000000246a8216697 <|
  consChunk 288 0x8000000000000000a2e80be5800000000000000f98bdbdb7800000000000152438285674 <|
  0x8000000000009191ba1adc9880000000000025ce42948f5a80000000000000002b48149e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6628` pass. -/
theorem node6628_first : firstCheck 6628 node6628 = true := by
  cega

/-- The fields `13` to `24` of the node `6628` pass. -/
theorem node6628_second : fieldsCheck 13 12 6628 node6628 = true := by
  cega

/-- The stored value of the node `6629`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6629 : ℕ :=
  consChunk 288 0x7fffffffffffffe3eac13e4b7fffffffffffffcace995db8800000000000000ac81762b1 <|
  consChunk 288 0x7ffffffffffffff08cd46c28800000000000001030eaf9d38000000000000017ff659c4d <|
  consChunk 288 0x800000000000000944f0ae087ffffffffffffffaddbcdd52800000000000000972863c8f <|
  consChunk 288 0x7ffffffffffffffd9d13165780000000000000059731cff77ffffffffffffff9f6abb560 <|
  consChunk 288 0x8000000000000003d3656e008000000000000002a4d796af7ffffffffffffffcbde4855d <|
  consChunk 288 0x8000000000000000fbe8c38b7ffffffffffffffd4b2cc36d7fffffffffffffff9400d4db <|
  consChunk 288 0x8000000000000000907447637ffffffffffffffdbdd715148000000000000001ebb04f0a <|
  consChunk 288 0x8000000000000001a7cd0879800000000000000046a317f88000000000000001e65f4dc9 <|
  consChunk 288 0x8000000000602757256ae82a80000000000707644de1a12d7ffffffffffffffff8bf75dd <|
  consChunk 288 0x800000000008c34e830c1c91800000000012537564fef71f800000000018d2cc7f2a361b <|
  consChunk 288 0x800000000000d073b851c3608000000000030c7c245ad12a800000000007698d99711da5 <|
  consChunk 288 0x800000000000f4d247c7a2188000000000013c44f7838675800000000002adcdf3582619 <|
  consChunk 288 0x8000000000003a1244fbf57a800000000000611f09994cb78000000000002ea38f5e1b4b <|
  consChunk 288 0x8000000000003f3be8984a8b8000000000000199d5badf158000000000007009a08ae6ac <|
  consChunk 288 0x80000000000026ceabe790c48000000000001ef8fb7db36980000000000009d4b1e6638c <|
  consChunk 288 0x80000000000000b06d35b06c8000000000001fd60661d876800000000000024de0ceb68a <|
  consChunk 288 0x8000000000000000a55d2710800000000000000fe70201ea800000000000156cb53a75f8 <|
  0x800000000000920eed781b35800000000000260f7ca34b0880000000000000002b51ac5d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6629` pass. -/
theorem node6629_first : firstCheck 6629 node6629 = true := by
  cega

/-- The fields `13` to `24` of the node `6629` pass. -/
theorem node6629_second : fieldsCheck 13 12 6629 node6629 = true := by
  cega

/-- The stored value of the node `6630`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6630 : ℕ :=
  consChunk 288 0x7fffffffffffffe38b1e9e097fffffffffffffca169f18e9800000000000000af017c778 <|
  consChunk 288 0x7ffffffffffffff057371cd38000000000000010680dec4b8000000000000018526f3f7a <|
  consChunk 288 0x800000000000000965098a207ffffffffffffffacb3a191b8000000000000009926c1e72 <|
  consChunk 288 0x7ffffffffffffffd94866aa78000000000000005aa99c3e87ffffffffffffff9e21575ac <|
  consChunk 288 0x8000000000000003e0e45f118000000000000002ade7e8787ffffffffffffffcb30c8968 <|
  consChunk 288 0x8000000000000000ff117d4d7ffffffffffffffd41ef9cf07fffffffffffffff92b2f04e <|
  consChunk 288 0x80000000000000009274dc577ffffffffffffffdb5c8cca88000000000000001f23011dc <|
  consChunk 288 0x8000000000000001ad9a049e8000000000000000478d3d738000000000000001ecc32bbd <|
  consChunk 288 0x8000000000616b9c29e25917800000000007220cc47eda217ffffffffffffffff8c2b827 <|
  consChunk 288 0x800000000008e0dd886343aa800000000012915818390cbf800000000019264eff19f5f4 <|
  consChunk 288 0x800000000000d34d911ec5dc80000000000316c5fa0c4b2480000000000782a8332dc431 <|
  consChunk 288 0x800000000000f813037384fe80000000000140761fba510e800000000002b6e3a5025ac0 <|
  consChunk 288 0x8000000000003ad4a9b9794b8000000000006269af31df598000000000002f4662ce4f7c <|
  consChunk 288 0x8000000000004011b0c732c9800000000000019f1ce57e96800000000000718a31c0dcb2 <|
  consChunk 288 0x80000000000027552e0eae508000000000001f603103d2d780000000000009f7621f921b <|
  consChunk 288 0x80000000000000b295834104800000000000204178f6d2008000000000000255a4c1b6be <|
  consChunk 288 0x8000000000000000a7dbee1280000000000000104146c1f480000000000015b57c3976be <|
  0x800000000000928c84b3651780000000000026512505c19b80000000000000002b5b523c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6630` pass. -/
theorem node6630_first : firstCheck 6630 node6630 = true := by
  cega

/-- The fields `13` to `24` of the node `6630` pass. -/
theorem node6630_second : fieldsCheck 13 12 6630 node6630 = true := by
  cega

/-- The stored value of the node `6631`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6631 : ℕ :=
  consChunk 288 0x7fffffffffffffe32aba42317fffffffffffffc95cb5c0fd800000000000000b1835fc61 <|
  consChunk 288 0x7ffffffffffffff0214291e580000000000000109f8233a98000000000000018a624d902 <|
  consChunk 288 0x800000000000000985406a4d7ffffffffffffffab892435e8000000000000009b265ecc3 <|
  consChunk 288 0x7ffffffffffffffd8bfdb5008000000000000005be0b9b177ffffffffffffff9cd802127 <|
  consChunk 288 0x8000000000000003ee69995e8000000000000002b717f9b77ffffffffffffffca841d9e4 <|
  consChunk 288 0x80000000000000010224f3df7ffffffffffffffd38aa3df47fffffffffffffff914f48ba <|
  consChunk 288 0x8000000000000000948c9c497ffffffffffffffdadb9bcfd8000000000000001f8c65514 <|
  consChunk 288 0x8000000000000001b373cf318000000000000000488aaba08000000000000001f32c7bfe <|
  consChunk 288 0x800000000062b25374b2033d8000000000073caf74e4909f7ffffffffffffffff8b93252 <|
  consChunk 288 0x800000000008fe63a897700a800000000012cf60c86f63088000000000197a0aa4c70f13 <|
  consChunk 288 0x800000000000d628125f0a9580000000000320fd5cac30438000000000079bba0a410496 <|
  consChunk 288 0x800000000000fb4b287984948000000000014499c8ff923b800000000002bfe9b81a1d6d <|
  consChunk 288 0x8000000000003b99c3376d6c80000000000063ae219499368000000000002fe642f1cd99 <|
  consChunk 288 0x80000000000040e641b4453580000000000001a4f85e1763800000000000730656f2651c <|
  consChunk 288 0x80000000000027d9b3610ca58000000000001fc8d98135c58000000000000a186929aefe <|
  consChunk 288 0x80000000000000b510bb834180000000000020ac641d552e800000000000025e072b7d0f <|
  consChunk 288 0x8000000000000000aa6489518000000000000010a953efc680000000000015fe7523ae20 <|
  0x800000000000930a8f713f47800000000000269343d06e2880000000000000002b64fe38

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6631` pass. -/
theorem node6631_first : firstCheck 6631 node6631 = true := by
  cega

/-- The fields `13` to `24` of the node `6631` pass. -/
theorem node6631_second : fieldsCheck 13 12 6631 node6631 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
