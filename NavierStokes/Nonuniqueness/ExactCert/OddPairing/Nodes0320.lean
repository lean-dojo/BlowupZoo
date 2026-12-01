/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0308
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2560` to `2567` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2560` to `2567`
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

* `node2560` to `node2567`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2560_first`, `_second` to `node2567_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2560`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2560 : ℕ :=
  consChunk 288 0x7ffffffffffffff220abc0957fffffffffffffe6a6025e71800000000000000841e1aa69 <|
  consChunk 288 0x7ffffffffffffff8871198bc8000000000000007fac4d5ce800000000000000b974e9e11 <|
  consChunk 288 0x80000000000000047ce2d3577ffffffffffffffd81705cce8000000000000004a7f0b9af <|
  consChunk 288 0x7ffffffffffffffedb5a20ea8000000000000002b50002587ffffffffffffffd06cc0eea <|
  consChunk 288 0x8000000000000001d6d96025800000000000000149c4fb6d7ffffffffffffffe5ff0adc0 <|
  consChunk 288 0x800000000000000080a41df47ffffffffffffffeac1d590b7fffffffffffffffc9001622 <|
  consChunk 288 0x800000000000000045083c067ffffffffffffffeeb46fa218000000000000000f09828bf <|
  consChunk 288 0x8000000000000000cbe64d2f8000000000000000220772fd8000000000000000f07d480b <|
  consChunk 288 0x80000000002eddaa03210c1c800000000078726056d4f9ea7ffffffffffffffffb473745 <|
  consChunk 288 0x8000000000046d41eb932c38800000000008e6dfcfc29d6a80000000000cc7f2060ec54e <|
  consChunk 288 0x800000000000776554eb4bf380000000000181922f360df78000000000039e38998b7bbe <|
  consChunk 288 0x800000000000778fdd11a7138000000000009e969e1d5c728000000000014e4279a59202 <|
  consChunk 288 0x8000000000001ca0c75ee17b80000000000030646cf4bdef80000000000016f1c2debe14 <|
  consChunk 288 0x8000000000001f61a1e60eb380000000000000cde6449a1380000000000036c1d3ca0641 <|
  consChunk 288 0x80000000000012fb0cf048d18000000000000f2c66060c9c80000000000004da34b138ba <|
  consChunk 288 0x80000000000000550149d5ce8000000000000fd050f085c68000000000000130316af33a <|
  consChunk 288 0x80000000000000004af5d8e0800000000000000581bd047e8000000000000a7374f37bc4 <|
  0x8000000000009284be1b70db80000000000027d9338e39e880000000000000001ba6baf9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2560` pass. -/
theorem node2560_first : firstCheck 2560 node2560 = true := by
  cega

/-- The fields `13` to `24` of the node `2560` pass. -/
theorem node2560_second : fieldsCheck 13 12 2560 node2560 = true := by
  cega

/-- The stored value of the node `2561`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2561 : ℕ :=
  consChunk 288 0x7ffffffffffffff1ef980a617fffffffffffffe64b6d2a7c8000000000000008605018bc <|
  consChunk 288 0x7ffffffffffffff86c547a44800000000000000816fdd7a1800000000000000bc0b65cd5 <|
  consChunk 288 0x80000000000000048ceb089a7ffffffffffffffd784999458000000000000004b8502918 <|
  consChunk 288 0x7ffffffffffffffed72faa658000000000000002beafbbbd7ffffffffffffffcfc4766fd <|
  consChunk 288 0x8000000000000001dd7f213480000000000000014e587dba7ffffffffffffffe5a465eb1 <|
  consChunk 288 0x8000000000000000825af3557ffffffffffffffea769e7537fffffffffffffffc8462812 <|
  consChunk 288 0x800000000000000046048a727ffffffffffffffee75803598000000000000000f3e7f0f3 <|
  consChunk 288 0x8000000000000000cec42faf8000000000000000227df03f8000000000000000f3c97595 <|
  consChunk 288 0x80000000002f7d960905594b8000000000794160e02c012c7ffffffffffffffffb3dc904 <|
  consChunk 288 0x8000000000047cc524363d5780000000000906133a52c08880000000000cf484fce05a76 <|
  consChunk 288 0x80000000000078ff17b4ab8780000000000186db16b43ca9800000000003aaf31e91473d <|
  consChunk 288 0x8000000000007935596f62ef800000000000a0c4988759be80000000000152d9dd344662 <|
  consChunk 288 0x8000000000001d04f0d722a0800000000000310edd0cf1058000000000001743f4800548 <|
  consChunk 288 0x8000000000001fcfedc3189480000000000000d0a77bd9ab80000000000037843130b9fe <|
  consChunk 288 0x800000000000133ed7c304f18000000000000f61433c1f1180000000000004eb9854c43a <|
  consChunk 288 0x80000000000000561ceeee3d8000000000001007cdc588b48000000000000134560a011f <|
  consChunk 288 0x80000000000000004c16cb63800000000000000599ed86418000000000000a98537ea87d <|
  0x80000000000092d49f981c9880000000000028035808c52580000000000000001bbeb57c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2561` pass. -/
theorem node2561_first : firstCheck 2561 node2561 = true := by
  cega

/-- The fields `13` to `24` of the node `2561` pass. -/
theorem node2561_second : fieldsCheck 13 12 2561 node2561 = true := by
  cega

/-- The stored value of the node `2562`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2562 : ℕ :=
  consChunk 288 0x7ffffffffffffff1be31efd07fffffffffffffe5eff834e680000000000000087edab2af <|
  consChunk 288 0x7ffffffffffffff8517c88f5800000000000000833514844800000000000000bea615a56 <|
  consChunk 288 0x80000000000000049cf44eec7ffffffffffffffd6f167f0a8000000000000004c8acf414 <|
  consChunk 288 0x7ffffffffffffffed30e33f18000000000000002c85a63cf7ffffffffffffffcf1ce8ab9 <|
  consChunk 288 0x8000000000000001e4202ce0800000000000000152fc955c7ffffffffffffffe54aa0bfc <|
  consChunk 288 0x8000000000000000840241cb7ffffffffffffffea2b5e6657fffffffffffffffc77d6f2b <|
  consChunk 288 0x8000000000000000470f6ea77ffffffffffffffee36e384e8000000000000000f743b641 <|
  consChunk 288 0x8000000000000000d1a70d1e800000000000000023012bf48000000000000000f7163eda <|
  consChunk 288 0x8000000000301e72f015852f80000000007a115de0a7a7187ffffffffffffffffb2b2afa <|
  consChunk 288 0x8000000000048c3311e60c18800000000009253f45ebd9ce80000000000d2116e1205ed0 <|
  consChunk 288 0x8000000000007a97ab20839e8000000000018c11e06aed93800000000003b79a10e58cf6 <|
  consChunk 288 0x8000000000007ad32cab1332800000000000a2e6fc9ac9168000000000015761a05618f6 <|
  consChunk 288 0x8000000000001d6a9481ff8580000000000031b44d74c1028000000000001793b1d66855 <|
  consChunk 288 0x800000000000203cf1a053b980000000000000d3cc9e56118000000000003842a8750858 <|
  consChunk 288 0x8000000000001380f272f4e48000000000000f96eab134b780000000000004fbbe6f0e97 <|
  consChunk 288 0x80000000000000576f821233800000000000103eb464d8988000000000000138e626ef27 <|
  consChunk 288 0x80000000000000004d3c08868000000000000005b9a4c9618000000000000abd2bb965d4 <|
  0x8000000000009324cd7865c8800000000000282dbbb58ebc80000000000000001bd6b683

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2562` pass. -/
theorem node2562_first : firstCheck 2562 node2562 = true := by
  cega

/-- The fields `13` to `24` of the node `2562` pass. -/
theorem node2562_second : fieldsCheck 13 12 2562 node2562 = true := by
  cega

/-- The stored value of the node `2563`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2563 : ℕ :=
  consChunk 288 0x7ffffffffffffff18c6abf757fffffffffffffe59392b97480000000000000089d8efc0c <|
  consChunk 288 0x7ffffffffffffff8367e9a0580000000000000084fcad70d800000000000000c145cc16d <|
  consChunk 288 0x8000000000000004ad07a87d7ffffffffffffffd65d383928000000000000004d9109186 <|
  consChunk 288 0x7ffffffffffffffecef1d2998000000000000002d2064b147ffffffffffffffce759c245 <|
  consChunk 288 0x8000000000000001eac11f4b800000000000000157b148e57ffffffffffffffe4f167987 <|
  consChunk 288 0x8000000000000000859d546d7ffffffffffffffe9dfec8197fffffffffffffffc6a7dc07 <|
  consChunk 288 0x800000000000000048273ce97ffffffffffffffedf8675928000000000000000faab79e3 <|
  consChunk 288 0x8000000000000000d48fd2e08000000000000000238f6c3e8000000000000000fa655c23 <|
  consChunk 288 0x800000000030c06fb2df394180000000007ae2604c7934a07ffffffffffffffffb10c85b <|
  consChunk 288 0x8000000000049b9674db40d48000000000094474fe4a72a780000000000d4dbddba9bed2 <|
  consChunk 288 0x8000000000007c3008421265800000000001913bc886d44b800000000003c436d0371d0b <|
  consChunk 288 0x8000000000007c6b4bf95d5f800000000000a5008a2f0fff8000000000015bde64fe02e5 <|
  consChunk 288 0x8000000000001dd1ae799cf58000000000003255c960472b80000000000017e1835c4ed8 <|
  consChunk 288 0x80000000000020a913b3ce3a80000000000000d7496d7c6780000000000038fe30a1c732 <|
  consChunk 288 0x80000000000013c1c028ca3d8000000000000fcd598f09dd800000000000050adcef882d <|
  consChunk 288 0x8000000000000058f1c2924a800000000000107535584012800000000000013dd49e0cad <|
  consChunk 288 0x80000000000000004e65a1218000000000000005e01fb2ce8000000000000ae211a0cde0 <|
  0x8000000000009375262822b180000000000028584a63ef9080000000000000001beecc59

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2563` pass. -/
theorem node2563_first : firstCheck 2563 node2563 = true := by
  cega

/-- The fields `13` to `24` of the node `2563` pass. -/
theorem node2563_second : fieldsCheck 13 12 2563 node2563 = true := by
  cega

/-- The stored value of the node `2564`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2564 : ℕ :=
  consChunk 288 0x7ffffffffffffff15a24f8497fffffffffffffe5361cbcfd8000000000000008bc8886d7 <|
  consChunk 288 0x7ffffffffffffff81b43b9f580000000000000086c829cee800000000000000c3ec3268c <|
  consChunk 288 0x8000000000000004bd37eb1b7ffffffffffffffd5c796e778000000000000004e98eea85 <|
  consChunk 288 0x7ffffffffffffffecad23e5f8000000000000002dbc0c6ce7ffffffffffffffcdcd8ae6f <|
  consChunk 288 0x8000000000000001f16bb27380000000000000015c765ee37ffffffffffffffe49806e79 <|
  consChunk 288 0x80000000000000008733547a7ffffffffffffffe993f34787fffffffffffffffc5c9b6de <|
  consChunk 288 0x80000000000000004948366d7ffffffffffffffedb9a181e8000000000000000fe1f0741 <|
  consChunk 288 0x8000000000000000d780510880000000000000002424e0508000000000000000fdba680f <|
  consChunk 288 0x80000000003163ef310483b180000000007bb48bac8d4b457ffffffffffffffffaf1c543 <|
  consChunk 288 0x800000000004ab07a532e86780000000000963da08e94f0380000000000d7aaba6990de1 <|
  consChunk 288 0x8000000000007dca6343a9828000000000019664bb3db426800000000003d0de4ad00a25 <|
  consChunk 288 0x8000000000007e02243b7531800000000000a7178ccd26bc800000000001605a968aacbd <|
  consChunk 288 0x8000000000001e3a30ec250280000000000032f5b8b6cee5800000000000182e9c95f16d <|
  consChunk 288 0x80000000000021153c908f6a80000000000000db009c34dc80000000000039b8f6ee2d9c <|
  consChunk 288 0x8000000000001402209897328000000000001004873210f780000000000005197178f912 <|
  consChunk 288 0x800000000000005a92e1414980000000000010abc0174664800000000000014302c0b609 <|
  consChunk 288 0x80000000000000004f93a64e80000000000000060b5ac5d98000000000000b0731687048 <|
  0x80000000000093c59b4fb1f68000000000002882fb6972aa80000000000000001c06fd4d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2564` pass. -/
theorem node2564_first : firstCheck 2564 node2564 = true := by
  cega

/-- The fields `13` to `24` of the node `2564` pass. -/
theorem node2564_second : fieldsCheck 13 12 2564 node2564 = true := by
  cega

/-- The stored value of the node `2565`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2565 : ℕ :=
  consChunk 288 0x7ffffffffffffff1273a1bc77fffffffffffffe4d76cfc0c8000000000000008dbeb63e8 <|
  consChunk 288 0x7ffffffffffffff7ffadc959800000000000000889984113800000000000000c69b74883 <|
  consChunk 288 0x8000000000000004cd9de8e47ffffffffffffffd52fec8e28000000000000004fa42469f <|
  consChunk 288 0x7ffffffffffffffec6a4887b8000000000000002e59b75457ffffffffffffffcd235a8b0 <|
  consChunk 288 0x8000000000000001f82cbf798000000000000001614b74707ffffffffffffffe43d909d7 <|
  consChunk 288 0x800000000000000088cdc83f7ffffffffffffffe947020d77fffffffffffffffc4e8b637 <|
  consChunk 288 0x80000000000000004a6d56de7ffffffffffffffed7a05b0b8000000000000001019e0642 <|
  consChunk 288 0x8000000000000000da7adef0800000000000000024bc70498000000000000001011a2347 <|
  consChunk 288 0x80000000003209748fc8f6a980000000007c88174aa928607ffffffffffffffffad254cf <|
  consChunk 288 0x800000000004baa783424eac80000000000983a0e5c8267780000000000da823593a7141 <|
  consChunk 288 0x8000000000007f69b6bd73f38000000000019b9cd290f6bd800000000003ddaca1d06dc3 <|
  consChunk 288 0x8000000000007f9daa3b218e800000000000a93485d86fd380000000000164e43849fe43 <|
  consChunk 288 0x8000000000001ea407dc6de080000000000033975c841d5c800000000000187c9a3c5fb3 <|
  consChunk 288 0x8000000000002182a652591580000000000000dec9907c798000000000003a75e88f9d66 <|
  consChunk 288 0x800000000000144340569467800000000000103c676d152c800000000000052825ca317c <|
  consChunk 288 0x800000000000005c3bb3e99980000000000010e2ebacbac080000000000001484680aa4c <|
  consChunk 288 0x800000000000000050c62966800000000000000638416c328000000000000b2cc665567d <|
  0x80000000000094162581db5f80000000000028adcbb9ec5580000000000000001c1f4bdd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2565` pass. -/
theorem node2565_first : firstCheck 2565 node2565 = true := by
  cega

/-- The fields `13` to `24` of the node `2565` pass. -/
theorem node2565_second : fieldsCheck 13 12 2565 node2565 = true := by
  cega

/-- The stored value of the node `2566`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2566 : ℕ :=
  consChunk 288 0x7ffffffffffffff0f3828bf37fffffffffffffe47758f4ca8000000000000008fbdca3e5 <|
  consChunk 288 0x7ffffffffffffff7e39dbbc08000000000000008a72c64f3800000000000000c955cf58b <|
  consChunk 288 0x8000000000000004de533bcd7ffffffffffffffd4959cfa380000000000000050b45c48b <|
  consChunk 288 0x7ffffffffffffffec25d6c6b8000000000000002efa888167ffffffffffffffcc75a5723 <|
  consChunk 288 0x8000000000000001ff1189d3800000000000000166301d557ffffffffffffffe3e10ec8f <|
  consChunk 288 0x80000000000000008a7688067ffffffffffffffe8f8a4a027fffffffffffffffc40ac200 <|
  consChunk 288 0x80000000000000004b916c227ffffffffffffffed39031ae8000000000000001052815c5 <|
  consChunk 288 0x8000000000000000dd81e10080000000000000002550d79c800000000000000104897533 <|
  consChunk 288 0x800000000032b1883c42ced980000000007d5d42e78180187ffffffffffffffffab6d16f <|
  consChunk 288 0x800000000004ca9874c09431800000000009a3fe3f7ee55080000000000dd66b3a98bc08 <|
  consChunk 288 0x800000000000811121f5e90f800000000001a0f4e0574dfa800000000003eabf28d2536e <|
  consChunk 288 0x8000000000008144122cc949800000000000ab605679b2c98000000000016989e2d4e27d <|
  consChunk 288 0x8000000000001f0f1e3cb64b800000000000343e1a71fea980000000000018cd28ae084a <|
  consChunk 288 0x80000000000021f2991b7c8380000000000000e278e7ab0e8000000000003b381119cefa <|
  consChunk 288 0x800000000000148657c6f2478000000000001074ed85c36a8000000000000537aa7393ef <|
  consChunk 288 0x800000000000005dd382fdd5800000000000111b5633f30f800000000000014d735ae317 <|
  consChunk 288 0x800000000000000051fd3c07800000000000000663362dbd8000000000000b530e622de5 <|
  0x8000000000009466d60c366580000000000028d8c417145d80000000000000001c37b25c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2566` pass. -/
theorem node2566_first : firstCheck 2566 node2566 = true := by
  cega

/-- The fields `13` to `24` of the node `2566` pass. -/
theorem node2566_second : fieldsCheck 13 12 2566 node2566 = true := by
  cega

/-- The stored value of the node `2567`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2567 : ℕ :=
  consChunk 288 0x7ffffffffffffff0beddc2f07fffffffffffffe415bd507e80000000000000091c7a8670 <|
  consChunk 288 0x7ffffffffffffff7c6fa1ff58000000000000008c559c2eb800000000000000cc1d19cd5 <|
  consChunk 288 0x8000000000000004ef6cd3577ffffffffffffffd3f827c9480000000000000051caf9075 <|
  consChunk 288 0x7ffffffffffffffebdf3bbcb8000000000000002f9f6e1487ffffffffffffffcbc3477c4 <|
  consChunk 288 0x80000000000000020624e9bb80000000000000016b2406cb7ffffffffffffffe381b8a37 <|
  consChunk 288 0x80000000000000008c3599c87ffffffffffffffe8a87bfec7fffffffffffffffc334a776 <|
  consChunk 288 0x80000000000000004cb03c107ffffffffffffffecf6237ee800000000000000108bce889 <|
  consChunk 288 0x8000000000000000e09749f9800000000000000025ddcd448000000000000001080c60c0 <|
  consChunk 288 0x8000000000335c9b75970f6680000000007e34497c7cae817ffffffffffffffffaa2c967 <|
  consChunk 288 0x800000000004daf6fd88d750800000000009c51da71da32480000000000e05bdbc929874 <|
  consChunk 288 0x80000000000082c33dcf50c0800000000001a67acad92c4d800000000003f82e1616800e <|
  consChunk 288 0x80000000000082fa7815b5c2800000000000ada2531e5c288000000000016e579c74f399 <|
  consChunk 288 0x8000000000001f7b63574c5280000000000034ecc03163078000000000001921a70965d4 <|
  consChunk 288 0x8000000000002266240d8cfb80000000000000e5ea1e7ad58000000000003c01f1c2fcc6 <|
  consChunk 288 0x80000000000014cc67660a4f80000000000010ae0f57688f8000000000000548909998be <|
  consChunk 288 0x800000000000005f4592b9cf8000000000001155828983c28000000000000152643e3217 <|
  consChunk 288 0x80000000000000005338f010800000000000000688f2e2538000000000000b7a3c4229fc <|
  0x80000000000094b7bd87c5338000000000002903eef4e13880000000000000001c5029ce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2567` pass. -/
theorem node2567_first : firstCheck 2567 node2567 = true := by
  cega

/-- The fields `13` to `24` of the node `2567` pass. -/
theorem node2567_second : fieldsCheck 13 12 2567 node2567 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
