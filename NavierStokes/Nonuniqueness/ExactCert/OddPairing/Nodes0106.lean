/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0094
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `848` to `855` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `848` to `855`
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

* `node0848` to `node0855`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0848_first`, `_second` to `node0855_first`, `_second`: the two tests of a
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

/-- The stored value of the node `848`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0848 : ℕ :=
  consChunk 288 0x80000000000026c722eb508680000000000080e181e455907fffffffffff62d2e7a6b6e8 <|
  consChunk 288 0x80000000000020adeeb0045f7fffffffffffe6fa2207fbe07fffffffffffd9a1c63cbc20 <|
  consChunk 288 0x7fffffffffffeb2bcc8151868000000000000c0825f154377ffffffffffffa1449017baa <|
  consChunk 288 0x800000000000069eb98816777ffffffffffffbc5504454d980000000000008ff4cd8760f <|
  consChunk 288 0x80000000000000f48fa6dd9d7ffffffffffffbbab45e170c8000000000000c1af21a85a8 <|
  consChunk 288 0x7ffffffffffffb47c5fa35b780000000000007342d180d8780000000000002e0cc4af734 <|
  consChunk 288 0x7ffffffffffffc8a22b5807b800000000000041d7fc7eb537ffffffffffffee11bf5823e <|
  consChunk 288 0x7ffffffffffffb137825bfa77ffffffffffffeb9be7f29107ffffffffffffe5042744f6d <|
  consChunk 288 0x80000000033f1824a7564ff1800000000510a7ca879f11c47ffffffffffffc9e86f87954 <|
  consChunk 288 0x800000000071ac780ac8e695800000000013a48e9c1a05298000000000ba23f60004fd2a <|
  consChunk 288 0x80000000002e4afab3c8d2ff8000000000a04c3c66f0bda38000000000cffb252b9f9f50 <|
  consChunk 288 0x8000000000196b5d3fe0a0ec8000000000103159911c84ac800000000051a6cabadd7a63 <|
  consChunk 288 0x800000000000cf124ec19bf380000000002d5f1d6ad6ca768000000000076ba7e235f528 <|
  consChunk 288 0x80000000000fbe6e8bb5b74a80000000000b93934ba8634a800000000025f35d5fa344c9 <|
  consChunk 288 0x8000000000091af3ca65f3fc80000000000ca516d19a03748000000000102f42f502631b <|
  consChunk 288 0x8000000000037aca86bba3c3800000000012f45c592a378880000000000f4c389484ade4 <|
  consChunk 288 0x8000000000000f75e6ec72608000000000139abbe23b42ff800000000011090edb2731de <|
  0x800000000000ecb9140d67088000000000024eff3edc6485800000000000000322a0b849

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `848` pass. -/
theorem node0848_first : firstCheck 848 node0848 = true := by
  cega

/-- The fields `13` to `24` of the node `848` pass. -/
theorem node0848_second : fieldsCheck 13 12 848 node0848 = true := by
  cega

/-- The stored value of the node `849`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0849 : ℕ :=
  consChunk 288 0x8000000000002813ffdf9469800000000000839e0fe6db237fffffffffff5e16b80bd79a <|
  consChunk 288 0x80000000000021a6f12cad067fffffffffffe65b0cf07b0e7fffffffffffd8c751304de9 <|
  consChunk 288 0x7fffffffffffea5b2e5ce3c48000000000000c3c0c1c76107ffffffffffffa1f64d3432d <|
  consChunk 288 0x80000000000006fd51d9b0277ffffffffffffb8d45e9b60980000000000008f611580b3b <|
  consChunk 288 0x800000000000011f25f7c0257ffffffffffffb93e0618ee08000000000000c53bec89e5f <|
  consChunk 288 0x7ffffffffffffaf0acd82f92800000000000077753647a7680000000000002ec76fd2769 <|
  consChunk 288 0x7ffffffffffffc5d41b124ec80000000000004037523a2ae7ffffffffffffecc81d4a948 <|
  consChunk 288 0x7ffffffffffffae9ba474c717ffffffffffffee7a4bc1f9c7ffffffffffffe3931a4fe5d <|
  consChunk 288 0x80000000033e4ca88aa09f2080000000050a771f316a14a27ffffffffffffc9dd55bb020 <|
  consChunk 288 0x80000000006d217f8e8cbb36800000000013c6f569ad17be8000000000bd0c75fd7fcda2 <|
  consChunk 288 0x80000000002ec24e140707f88000000000a11cc6bed5f01a8000000000cc887062c4f0e7 <|
  consChunk 288 0x800000000017e817f48d62538000000000118c3ede0ba56580000000005521c3bb3fd10a <|
  consChunk 288 0x800000000000cccbaf1b33fa80000000002b337851bf62d5800000000007fb7794e68e3f <|
  consChunk 288 0x80000000000fb664f0917dc980000000000b031deb29d710800000000027044698d7a439 <|
  consChunk 288 0x80000000000868f7e34ccf9680000000000c82795e87a86880000000001170ff3db40244 <|
  consChunk 288 0x80000000000362f56e71328c800000000012bfbad300114680000000000f62fecc58b520 <|
  consChunk 288 0x8000000000000fdb63c7ca908000000000127e96a81dabe7800000000011898a3274e903 <|
  0x800000000000ec8545a7a8b9800000000002594ae4ab0fec800000000000000334dd6d52

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `849` pass. -/
theorem node0849_first : firstCheck 849 node0849 = true := by
  cega

/-- The fields `13` to `24` of the node `849` pass. -/
theorem node0849_second : fieldsCheck 13 12 849 node0849 = true := by
  cega

/-- The stored value of the node `850`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0850 : ℕ :=
  consChunk 288 0x800000000000296af86699598000000000008674688014b67fffffffffff59384c4a5234 <|
  consChunk 288 0x80000000000022a3f4ec3fe17fffffffffffe5b2ff316b817fffffffffffd7e7f5db114d <|
  consChunk 288 0x7fffffffffffe983e55c2fe08000000000000c7166d4b4d57ffffffffffffa2848b6c5db <|
  consChunk 288 0x800000000000075fd79096847ffffffffffffb4f6f216ec380000000000008e9f7a456ac <|
  consChunk 288 0x80000000000001497fbb7a4f7ffffffffffffb6b58bf45db8000000000000c89b2269cd3 <|
  consChunk 288 0x7ffffffffffffa973bfef09580000000000007be318478f580000000000002f5e3dd1f5a <|
  consChunk 288 0x7ffffffffffffc30c286412e80000000000003e4c86bbe8e7ffffffffffffeb67d4ec627 <|
  consChunk 288 0x7ffffffffffffac139b402b87fffffffffffff18e4f7e9a17ffffffffffffe1df5485b82 <|
  consChunk 288 0x80000000033d29bf24664f8f800000000503d6698a0e53957ffffffffffffca0d7da69d9 <|
  consChunk 288 0x800000000068a405718ebd60800000000013ff7e8038544a8000000000bfdda37b62c2e4 <|
  consChunk 288 0x80000000002f356f16920aa78000000000a1b4bce1c125258000000000c8ebad4613d7e4 <|
  consChunk 288 0x8000000000166e6abebca3908000000000130e11369ccd2e8000000000588da895540398 <|
  consChunk 288 0x800000000000cb5ed45530d9800000000028fa0ea25cc83180000000000896223b2c2a9f <|
  consChunk 288 0x80000000000fb32cff24b69180000000000a6d760fcefaf6800000000027fd855c2a35b3 <|
  consChunk 288 0x800000000007d46acf1f5a6880000000000c5f2db99677bb800000000012b1271efa60f6 <|
  consChunk 288 0x8000000000035ff15e2bd6f68000000000127fe335c9268780000000000f6c7ba378e795 <|
  consChunk 288 0x80000000000010442372c8128000000000115d6c42a3c42e800000000011f953fbc9874a <|
  0x800000000000ec4389a6677380000000000263b4f8916f898000000000000003474dd359

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `850` pass. -/
theorem node0850_first : firstCheck 850 node0850 = true := by
  cega

/-- The fields `13` to `24` of the node `850` pass. -/
theorem node0850_second : fieldsCheck 13 12 850 node0850 = true := by
  cega

/-- The stored value of the node `851`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0851 : ℕ :=
  consChunk 288 0x8000000000002acc46fed1f180000000000089662b1adef87fffffffffff5436938e12e3 <|
  consChunk 288 0x80000000000023a4f6721c857fffffffffffe5017ad407697fffffffffffd70358bd4a6c <|
  consChunk 288 0x7fffffffffffe8a5f1a6acfa8000000000000ca8516c1a707ffffffffffffa2e8757116f <|
  consChunk 288 0x80000000000007c641af80497ffffffffffffb0b7fd0755f80000000000008db1ee8a1d0 <|
  consChunk 288 0x800000000000017345a0151d7ffffffffffffb4112d830c38000000000000cbc9300cfc2 <|
  consChunk 288 0x7ffffffffffffa3baffc05378000000000000808db8e5a2b80000000000002fce6167386 <|
  consChunk 288 0x7ffffffffffffc04e2a1a8e880000000000003c16f71ba2d7ffffffffffffe9f040cf742 <|
  consChunk 288 0x7ffffffffffffa9a3de2cb067fffffffffffff4d67c9a8357ffffffffffffdfe46149f24 <|
  consChunk 288 0x80000000033baf42077b13f38000000004fcc342b1ad895a7ffffffffffffca7c3958f82 <|
  consChunk 288 0x80000000006436243fe7df0b8000000000144d8dc6d456878000000000c2956052e889db <|
  consChunk 288 0x80000000002fa45baa7abe2a8000000000a213c3a29c08858000000000c526960d3848bb <|
  consChunk 288 0x8000000000150109097f98b2800000000014b4e549d7a04380000000005be6bfe383d43b <|
  consChunk 288 0x800000000000cac458699c91800000000026b6603376a69b80000000000939f1ab5adec5 <|
  consChunk 288 0x80000000000fb4e5d515035f800000000009d3b7352a562a800000000028dce6c750e680 <|
  consChunk 288 0x8000000000075ee261bc7b1280000000000c3b39c0024b7a800000000013ec5e0c14f813 <|
  consChunk 288 0x80000000000370e95988679580000000001236a662ffc1e680000000000f6832d1809504 <|
  consChunk 288 0x80000000000010b04b8b371c80000000001039a31ff9b9fb800000000012580d76f5ea6c <|
  0x800000000000ebf35870998b8000000000026e3d21e0f362800000000000000359f12823

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `851` pass. -/
theorem node0851_first : firstCheck 851 node0851 = true := by
  cega

/-- The fields `13` to `24` of the node `851` pass. -/
theorem node0851_second : fieldsCheck 13 12 851 node0851 = true := by
  cega

/-- The stored value of the node `852`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0852 : ℕ :=
  consChunk 288 0x8000000000002c382493a5988000000000008c750af405367fffffffffff4f10785d8975 <|
  consChunk 288 0x80000000000024a9f2ec33217fffffffffffe445ffce65c67fffffffffffd619178e1589 <|
  consChunk 288 0x7fffffffffffe7c156f0f8ff8000000000000ce0e794c8417ffffffffffffa31adc68cf4 <|
  consChunk 288 0x8000000000000830838c4f007ffffffffffffac12da2a49780000000000008c9acf2eddb <|
  consChunk 288 0x800000000000019c1b6007837ffffffffffffb15048018348000000000000cec2a9fea25 <|
  consChunk 288 0x7ffffffffffff9de4ac8e7728000000000000857624aa204800000000000030151f0d378 <|
  consChunk 288 0x7ffffffffffffbd9e194e58f800000000000039967a4e67e7ffffffffffffe860bfa3cc3 <|
  consChunk 288 0x7ffffffffffffa750e77abcf7fffffffffffff850f083b0a7ffffffffffffdd9df71645a <|
  consChunk 288 0x800000000339dcc4dc0329918000000004f53bc681c0615b7ffffffffffffcb2c9ded120 <|
  consChunk 288 0x80000000005fd9ccbee39747800000000014b075857fa1ff8000000000c531b2aefd3124 <|
  consChunk 288 0x8000000000300f0efa3ed7a38000000000a2399d55e292cc8000000000c13b2acc3e2b56 <|
  consChunk 288 0x800000000013a283d15de37d8000000000167e925b3ef7ec80000000005f297434a66980 <|
  consChunk 288 0x800000000000caf387d397748000000000246c04c0517afe800000000009e5262be42675 <|
  consChunk 288 0x80000000000fbb94c9fdd0738000000000093702da963420800000000029a06aca7b940c <|
  consChunk 288 0x800000000007099281f4f5e380000000000c16a34b16af218000000000151f5d783e1c28 <|
  consChunk 288 0x80000000000394c9c69f5066800000000011e5e851de0b4780000000000f55ce521bc96b <|
  consChunk 288 0x8000000000001120030b4e1b80000000000f15a96d33bf38800000000012a59920e22b7e <|
  0x800000000000eb9463739ab280000000000278e2ff4bb0cc80000000000000036cc69abd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `852` pass. -/
theorem node0852_first : firstCheck 852 node0852 = true := by
  cega

/-- The fields `13` to `24` of the node `852` pass. -/
theorem node0852_second : fieldsCheck 13 12 852 node0852 = true := by
  cega

/-- The stored value of the node `853`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0853 : ℕ :=
  consChunk 288 0x8000000000002daec68a5b588000000000008fa2cdaa27697fffffffffff49c4e2ec044f <|
  consChunk 288 0x80000000000025b2e72e27927fffffffffffe3800db05ef57fffffffffffd528ca5e3b69 <|
  consChunk 288 0x7fffffffffffe6d61d8b33618000000000000d1b44d6e7897ffffffffffffa3144b73fc4 <|
  consChunk 288 0x800000000000089e8c442b497ffffffffffffa70312f150d80000000000008b5cd853eed <|
  consChunk 288 0x80000000000001c3a09328177ffffffffffffae72404a2158000000000000d1844b470ac <|
  consChunk 288 0x7ffffffffffff97f53f4d2c880000000000008a9d2b2610d8000000000000302fd68bd27 <|
  consChunk 288 0x7ffffffffffffbb00083a057800000000000036cb6220d7c7ffffffffffffe6b8b499527 <|
  consChunk 288 0x7ffffffffffffa51f2c4c9a27fffffffffffffbfb5767b717ffffffffffffdb0804126ba <|
  consChunk 288 0x800000000337b16fb7db86238000000004ed3ed9a6243df27ffffffffffffcc217c5f292 <|
  consChunk 288 0x80000000005b90b8b2babcea8000000000152770a413f9c68000000000c7b0e2811360de <|
  consChunk 288 0x800000000030757e66c2f33b8000000000a2261d8ba0b9038000000000bd2bc037b3be5e <|
  consChunk 288 0x80000000001255425aa4198980000000001868b0a538057d80000000006252662673f085 <|
  consChunk 288 0x800000000000cbe274e73f238000000000221ea5cbaf34b780000000000a95fcbdd4c531 <|
  consChunk 288 0x80000000000fc725904a650d800000000008987d6a2b4f6580000000002a4645df522f8d <|
  consChunk 288 0x800000000006d548fd8fa4b380000000000bf170439ed1c3800000000016470083459bdd <|
  consChunk 288 0x800000000003ca45a4541edc8000000000118f97212d90a180000000000f351f4242ed98 <|
  consChunk 288 0x80000000000011937241076380000000000df3ec95ef52c9800000000012e2197cf364e6 <|
  0x800000000000eb2695b6289780000000000283a624fb97ad80000000000000037fcd4889

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `853` pass. -/
theorem node0853_first : firstCheck 853 node0853 = true := by
  cega

/-- The fields `13` to `24` of the node `853` pass. -/
theorem node0853_second : fieldsCheck 13 12 853 node0853 = true := by
  cega

/-- The stored value of the node `854`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0854 : ℕ :=
  consChunk 288 0x8000000000002f305d60667980000000000092f149ae2efe7fffffffffff4452babb97f2 <|
  consChunk 288 0x80000000000026bfcef279a17fffffffffffe2af24f9b2817fffffffffffd432049d1e84 <|
  consChunk 288 0x7fffffffffffe5e4532122128000000000000d57843693f47ffffffffffffa2cd1948bd0 <|
  consChunk 288 0x8000000000000910465b9bb47ffffffffffffa1846e60228800000000000089fb1bbd189 <|
  consChunk 288 0x80000000000001e9716e29467ffffffffffffab76833962a8000000000000d40af55be01 <|
  consChunk 288 0x7ffffffffffff91f18ac160a8000000000000900358d82928000000000000301c0b3d481 <|
  consChunk 288 0x7ffffffffffffb878195a094800000000000033b67c04adf7ffffffffffffe4f78800618 <|
  consChunk 288 0x7ffffffffffffa31314a3a267ffffffffffffffd2e920c797ffffffffffffd81eb930dbb <|
  consChunk 288 0x8000000003352bfa76338f948000000004e4cc4e985ce4587ffffffffffffcd5d5b14fff <|
  consChunk 288 0x8000000000575c66f9ad4594800000000015b19e1296e05f8000000000ca118a72991bf4 <|
  consChunk 288 0x800000000030d79817d9c05d8000000000a1d925ef00a03d8000000000b8fb015980da87 <|
  consChunk 288 0x8000000000111b7df62933a980000000001a7099f55fd6ec8000000000655e78881c16a8 <|
  consChunk 288 0x800000000000cd86062b7e6080000000001fd1f5598d682480000000000b4ab4abbe9792 <|
  consChunk 288 0x80000000000fd76ae43b2ef3800000000007f94b99897c4f80000000002acce41d721b83 <|
  consChunk 288 0x800000000006c26a5512541d80000000000bcba6ad25eee8800000000017604e32319dc5 <|
  consChunk 288 0x8000000000040fdca362c0ba80000000001135a2a510ccda80000000000f061ea7843ba9 <|
  consChunk 288 0x800000000000120ac2c2d4de80000000000cd6d036ec636e8000000000130dee85840d98 <|
  0x800000000000eaaa0b473c318000000000028e861adfe111800000000000000393043fd9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `854` pass. -/
theorem node0854_first : firstCheck 854 node0854 = true := by
  cega

/-- The fields `13` to `24` of the node `854` pass. -/
theorem node0854_second : fieldsCheck 13 12 854 node0854 = true := by
  cega

/-- The stored value of the node `855`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0855 : ℕ :=
  consChunk 288 0x80000000000030bd141a733a800000000000966264c6b6d77fffffffffff3eb8e74de5d9 <|
  consChunk 288 0x80000000000027d0a48d30f37fffffffffffe1d2c7e53e817fffffffffffd33455cf9c23 <|
  consChunk 288 0x7fffffffffffe4ec0b065f948000000000000d95c018ab887ffffffffffffa23d753b0ee <|
  consChunk 288 0x8000000000000985979d08217ffffffffffff9b92fab896f80000000000008878fa9cb25 <|
  consChunk 288 0x800000000000020d275a731c7ffffffffffffa85c860d41c8000000000000d653b28eea1 <|
  consChunk 288 0x7ffffffffffff8bdeb901a94800000000000095a8f3c1dcb80000000000002fd76a53cb2 <|
  consChunk 288 0x7ffffffffffffb60a777dec7800000000000030591288c137ffffffffffffe31ca829e0c <|
  consChunk 288 0x7ffffffffffffa130f3266c8800000000000003d468c48867ffffffffffffd4de9349252 <|
  consChunk 288 0x8000000003324aca8419a09f8000000004dbe4e2b654176c7ffffffffffffcee26fd7150 <|
  consChunk 288 0x8000000000533e20f471b1e08000000000164dff130a509d8000000000cc5298ed65f171 <|
  consChunk 288 0x80000000003135436f6db8858000000000a152ad2b8e17588000000000b4abe3a7b3376b <|
  consChunk 288 0x80000000000ff7407e1d7a5580000000001c936dce2409648000000000684ad4acd52b74 <|
  consChunk 288 0x800000000000cfd20221df2480000000001d89a20724aeae80000000000c0193d50c3043 <|
  consChunk 288 0x80000000000fec1fa52a49f68000000000075a9030889fd480000000002b32ee1334cb0a <|
  consChunk 288 0x800000000006d0eff9a1a79380000000000ba54ca6433be78000000000186881aa486029 <|
  consChunk 288 0x80000000000463e1c5d53bc3800000000010d9f4a255200c80000000000ec8ee2222e5bd <|
  consChunk 288 0x80000000000012861f617c5380000000000bc0a4e537ab8480000000001329b1d4700469 <|
  0x800000000000ea1efe417c3e80000000000299825b8a7af38000000000000003a66a7e0b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `855` pass. -/
theorem node0855_first : firstCheck 855 node0855 = true := by
  cega

/-- The fields `13` to `24` of the node `855` pass. -/
theorem node0855_second : fieldsCheck 13 12 855 node0855 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
