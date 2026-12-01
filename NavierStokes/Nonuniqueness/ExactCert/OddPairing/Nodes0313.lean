/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0301
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2504` to `2511` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2504` to `2511`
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

* `node2504` to `node2511`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2504_first`, `_second` to `node2511_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2504`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2504 : ℕ :=
  consChunk 288 0x7ffffffffffffff9b549ca1b7ffffffffffffff4907cbffb80000000000000039d1a2b50 <|
  consChunk 288 0x7ffffffffffffffca215cee580000000000000039ed8731780000000000000053a7159b5 <|
  consChunk 288 0x80000000000000020647a9ef7ffffffffffffffee502a2f580000000000000021ee34f20 <|
  consChunk 288 0x7fffffffffffffff7d9095c58000000000000001384f007f7ffffffffffffffea6859289 <|
  consChunk 288 0x8000000000000000d2e17bc48000000000000000953112e67fffffffffffffff41782e6c <|
  consChunk 288 0x80000000000000003bb321a87fffffffffffffff65d9e3f17fffffffffffffffe678d124 <|
  consChunk 288 0x80000000000000001e9792ca7fffffffffffffff849599a080000000000000006d640263 <|
  consChunk 288 0x80000000000000005b86a46180000000000000000f8e2b7680000000000000006da1adae <|
  consChunk 288 0x800000000015fab07483d5438000000000531f8b1d97e9ef7ffffffffffffffffd5cf425 <|
  consChunk 288 0x80000000000205e932eb321e8000000000041176fcbf08de800000000005dcdc3c98b09f <|
  consChunk 288 0x8000000000003821e87ec3a9800000000000b0132d21f091800000000001a6154573f657 <|
  consChunk 288 0x800000000000367623b5825b800000000000485abe0224af800000000000987e665d6b43 <|
  consChunk 288 0x8000000000000d1121dfa7e880000000000016150275af5c8000000000000a5aa17cec51 <|
  consChunk 288 0x8000000000000e500c125166800000000000005e96c7349d80000000000018d4252397d0 <|
  consChunk 288 0x8000000000000893361a89cb80000000000006f27acf3f418000000000000233584c70e0 <|
  consChunk 288 0x8000000000000027b97f677f8000000000000738914c2e69800000000000008af2781a0a <|
  consChunk 288 0x8000000000000000202a703c80000000000000024c53be4480000000000004c06740d0ee <|
  0x800000000000822b6b227d798000000000001fb070da0d9a800000000000000016c224ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2504` pass. -/
theorem node2504_first : firstCheck 2504 node2504 = true := by
  cega

/-- The fields `13` to `24` of the node `2504` pass. -/
theorem node2504_second : fieldsCheck 13 12 2504 node2504 = true := by
  cega

/-- The stored value of the node `2505`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2505 : ℕ :=
  consChunk 288 0x7ffffffffffffff99d4060b67ffffffffffffff464f39b438000000000000003abbcbbc4 <|
  consChunk 288 0x7ffffffffffffffc950928fd8000000000000003acc81cf080000000000000054e8ae3ca <|
  consChunk 288 0x80000000000000020e32369c7ffffffffffffffee0a8a89d8000000000000002271c475d <|
  consChunk 288 0x7fffffffffffffff7b7ec87d80000000000000013d1d79bf7ffffffffffffffea1369b67 <|
  consChunk 288 0x8000000000000000d627fa6b8000000000000000976043087fffffffffffffff3e87fb4b <|
  consChunk 288 0x80000000000000003caaa56e7fffffffffffffff63830f797fffffffffffffffe62c504a <|
  consChunk 288 0x80000000000000001efdd4a57fffffffffffffff82a5386680000000000000006efbcf5b <|
  consChunk 288 0x80000000000000005ce7ff0b80000000000000000fb899ea80000000000000006f48cd94 <|
  consChunk 288 0x8000000000164a7af4fd8f7c800000000053acf9bbbabf9b7ffffffffffffffffd616ed2 <|
  consChunk 288 0x8000000000020dd254ba5e26800000000004212bc464dcea800000000005f3548a6769b1 <|
  consChunk 288 0x80000000000038f0a5698c9a800000000000b2d39280247f800000000001ac90a16d4e95 <|
  consChunk 288 0x80000000000037535b7fff1f8000000000004982180c34da8000000000009ae09110e0da <|
  consChunk 288 0x8000000000000d4196583f888000000000001671219e470e8000000000000a867fc82664 <|
  consChunk 288 0x8000000000000e89214a5454800000000000005f76bde4c0800000000000193a1b36d31b <|
  consChunk 288 0x80000000000008b7096126d3800000000000070c1fbd915b800000000000023d96c27a70 <|
  consChunk 288 0x8000000000000028024678e580000000000007553e9c873e800000000000008c7357d857 <|
  consChunk 288 0x800000000000000020a9b7c880000000000000024ad3965c80000000000004d2de6b0f32 <|
  0x800000000000827182440e678000000000001fd182b4d936800000000000000016d72bad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2505` pass. -/
theorem node2505_first : firstCheck 2505 node2505 = true := by
  cega

/-- The fields `13` to `24` of the node `2505` pass. -/
theorem node2505_second : fieldsCheck 13 12 2505 node2505 = true := by
  cega

/-- The stored value of the node `2506`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2506 : ℕ :=
  consChunk 288 0x7ffffffffffffff984fd34ca7ffffffffffffff438ec75ba8000000000000003ba7bed1e <|
  consChunk 288 0x7ffffffffffffffc87e2c7428000000000000003bad2f467800000000000000562d3de83 <|
  consChunk 288 0x80000000000000021627e21f7ffffffffffffffedc45429d80000000000000022f5ff72a <|
  consChunk 288 0x7fffffffffffffff796cf737800000000000000141f1097f7ffffffffffffffe9be3c649 <|
  consChunk 288 0x8000000000000000d9717d89800000000000000099975a157fffffffffffffff3b97c078 <|
  consChunk 288 0x80000000000000003d9ef8917fffffffffffffff6128d57c7fffffffffffffffe5daf55a <|
  consChunk 288 0x80000000000000001f68ee7a7fffffffffffffff80b3cc46800000000000000070995aa4 <|
  consChunk 288 0x80000000000000005e4ca61880000000000000000fe70a8b800000000000000070f26dd0 <|
  consChunk 288 0x8000000000169afddd01c86a8000000000543b4b5872088a7ffffffffffffffffd63353e <|
  consChunk 288 0x80000000000215c1b3b4d75c80000000000430f5f84ff3ac80000000000609ef414e774b <|
  consChunk 288 0x80000000000039c046916f17800000000000b5931fdf7afa800000000001b31031178dab <|
  consChunk 288 0x800000000000382fb8a168978000000000004aa7ff3dfc468000000000009d41e5830f77 <|
  consChunk 288 0x8000000000000d72bf11c20a80000000000016cc6d0bb0c08000000000000ab1ed75131f <|
  consChunk 288 0x8000000000000ec2323e2cd38000000000000060747bba1b800000000000199f9094ae76 <|
  consChunk 288 0x80000000000008da98343cf3800000000000072625087f4480000000000002478eb69669 <|
  consChunk 288 0x80000000000000285bdd07828000000000000771eeac7268800000000000008e157d82ad <|
  consChunk 288 0x8000000000000000212adef580000000000000024bc0180580000000000004e56f6a5c2e <|
  0x80000000000082b7b4b8d2298000000000001ff2b233ee3c800000000000000016ec41de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2506` pass. -/
theorem node2506_first : firstCheck 2506 node2506 = true := by
  cega

/-- The fields `13` to `24` of the node `2506` pass. -/
theorem node2506_second : fieldsCheck 13 12 2506 node2506 = true := by
  cega

/-- The stored value of the node `2507`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2507 : ℕ :=
  consChunk 288 0x7ffffffffffffff96c92f8d77ffffffffffffff40c7995018000000000000003c945af67 <|
  consChunk 288 0x7ffffffffffffffc7ab1c5a58000000000000003c8e9088e8000000000000005773b547b <|
  consChunk 288 0x80000000000000021e1bf06b7ffffffffffffffed7dd239b800000000000000237a0cb8b <|
  consChunk 288 0x7fffffffffffffff7760db94800000000000000146c08f247ffffffffffffffe96986290 <|
  consChunk 288 0x8000000000000000dcb75b9d80000000000000009bd6c5a17fffffffffffffff38af5a6a <|
  consChunk 288 0x80000000000000003e8afcaf7fffffffffffffff5eced3c47fffffffffffffffe5819da6 <|
  consChunk 288 0x80000000000000001fdba9787fffffffffffffff7ec5e70e8000000000000000723cfceb <|
  consChunk 288 0x80000000000000005fb37afb8000000000000000101c47e28000000000000000729c1d71 <|
  consChunk 288 0x800000000016ebf7fd1761bb800000000054ca5b001afd2c7ffffffffffffffffd5ffd3b <|
  consChunk 288 0x8000000000021da596b6bca780000000000440bafca588628000000000062088af9bbd75 <|
  consChunk 288 0x8000000000003a8f2e0d995b800000000000b849141e0a62800000000001b984e917ae0d <|
  consChunk 288 0x8000000000003907fe1e85ef8000000000004bc7c8f87bc68000000000009f9ad1485db7 <|
  consChunk 288 0x8000000000000da4ab6945d28000000000001725191ac7ce8000000000000adc08787a06 <|
  consChunk 288 0x8000000000000efa947c3ce18000000000000061a66af1548000000000001a02ed847658 <|
  consChunk 288 0x80000000000008fd3e8be517800000000000074093a8516b8000000000000250e102f1a6 <|
  consChunk 288 0x8000000000000028d2a98593800000000000078e4f805a64800000000000008ff02bcb68 <|
  consChunk 288 0x800000000000000021adeccd8000000000000002508af0da80000000000004f7fb392898 <|
  0x80000000000082fe1ff04f5a80000000000020140cdd1cf5800000000000000017015dbe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2507` pass. -/
theorem node2507_first : firstCheck 2507 node2507 = true := by
  cega

/-- The fields `13` to `24` of the node `2507` pass. -/
theorem node2507_second : fieldsCheck 13 12 2507 node2507 = true := by
  cega

/-- The stored value of the node `2508`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2508 : ℕ :=
  consChunk 288 0x7ffffffffffffff9540b35527ffffffffffffff3dfa3e4d28000000000000003d810b0ef <|
  consChunk 288 0x7ffffffffffffffc6d7dfd938000000000000003d7020edc80000000000000058bb892e9 <|
  consChunk 288 0x80000000000000022607b1217ffffffffffffffed372baa380000000000000023fd79da5 <|
  consChunk 288 0x7fffffffffffffff755d7d0480000000000000014b8737b07ffffffffffffffe915a6e36 <|
  consChunk 288 0x8000000000000000dff60f1580000000000000009e1ecf757fffffffffffffff35d2f966 <|
  consChunk 288 0x80000000000000003f6bf2307fffffffffffffff5c76f0537fffffffffffffffe51e9653 <|
  consChunk 288 0x800000000000000020578a987fffffffffffffff7cddf432800000000000000073e6f174 <|
  consChunk 288 0x8000000000000000611bee3580000000000000001059d51e80000000000000007444942f <|
  consChunk 288 0x8000000000173d46fb9c98f68000000000555a0e804a22067ffffffffffffffffd56886a <|
  consChunk 288 0x800000000002257428f498c9800000000004506c4ff176fa800000000006370d1d6d71a3 <|
  consChunk 288 0x8000000000003b5c749fb387800000000000baf09196ab9e800000000001bfe68700c7b3 <|
  consChunk 288 0x80000000000039da6171471a8000000000004cdeda225f3b800000000000a1e727cbae71 <|
  consChunk 288 0x8000000000000dd764ba75c6800000000000177a241f70088000000000000b04537b98e7 <|
  consChunk 288 0x8000000000000f31e93bdcc7800000000000006318ffc5eb8000000000001a63507f0031 <|
  consChunk 288 0x800000000000091ea18042de800000000000075b70e1b28a800000000000025957bcec36 <|
  consChunk 288 0x80000000000000296d5e05b380000000000007aa33370be98000000000000092103dcaea <|
  consChunk 288 0x80000000000000002232e878800000000000000259ec37d4800000000000050a70ca2328 <|
  0x8000000000008344e541d0eb8000000000002035a7c79023800000000000000017167071

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2508` pass. -/
theorem node2508_first : firstCheck 2508 node2508 = true := by
  cega

/-- The fields `13` to `24` of the node `2508` pass. -/
theorem node2508_second : fieldsCheck 13 12 2508 node2508 = true := by
  cega

/-- The stored value of the node `2509`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2509 : ℕ :=
  consChunk 288 0x7ffffffffffffff93b63d43f7ffffffffffffff3b26870c68000000000000003e6deb0cb <|
  consChunk 288 0x7ffffffffffffffc604610ff8000000000000003e51f736c8000000000000005a04d63b8 <|
  consChunk 288 0x80000000000000022dec21c67ffffffffffffffecf05964080000000000000024805701a <|
  consChunk 288 0x7fffffffffffffff7362772980000000000000015045a8e97ffffffffffffffe8c292484 <|
  consChunk 288 0x8000000000000000e32e10518000000000000000a06f924a7fffffffffffffff330221af <|
  consChunk 288 0x800000000000000040421d917fffffffffffffff5a20e29e7fffffffffffffffe4b20072 <|
  consChunk 288 0x800000000000000020dc79b17fffffffffffffff7afba3be800000000000000075974c88 <|
  consChunk 288 0x8000000000000000628624798000000000000000109f94c1800000000000000075ec02b0 <|
  consChunk 288 0x8000000000178ef02918e574800000000055ea5cd71688657ffffffffffffffffd46ee1e <|
  consChunk 288 0x8000000000022d2de2cf8ddb800000000004600b20e4affa8000000000064d7dab62e58e <|
  consChunk 288 0x8000000000003c282250d5b1800000000000bd89ced1604a800000000001c635980aa5a1 <|
  consChunk 288 0x8000000000003aa6fab447b78000000000004ded4a6ce18c800000000000a42727d49f5d <|
  consChunk 288 0x8000000000000e0aecbcc5e580000000000017cb95a4d6628000000000000b2ad4d23641 <|
  consChunk 288 0x8000000000000f6834a05e558000000000000064cc2f9ee58000000000001ac0c57608ad <|
  consChunk 288 0x800000000000093ec5ac28498000000000000776bd5fe7ff8000000000000260f3cfc395 <|
  consChunk 288 0x800000000000002a2bae1b1480000000000007c59b5bc305800000000000009475724f23 <|
  consChunk 288 0x800000000000000022b9d938800000000000000267e4373b800000000000051cd15a1697 <|
  0x800000000000838bdda58c2e80000000000020576c3fb5658000000000000000172b8a7f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2509` pass. -/
theorem node2509_first : firstCheck 2509 node2509 = true := by
  cega

/-- The fields `13` to `24` of the node `2509` pass. -/
theorem node2509_second : fieldsCheck 13 12 2509 node2509 = true := by
  cega

/-- The stored value of the node `2510`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2510 : ℕ :=
  consChunk 288 0x7ffffffffffffff9228f30317ffffffffffffff384b86ef18000000000000003f5bc6c57 <|
  consChunk 288 0x7ffffffffffffffc52ff73d28000000000000003f34c4f3c8000000000000005b50602f7 <|
  consChunk 288 0x800000000000000235d1e6867ffffffffffffffeca9266e080000000000000025033683d <|
  consChunk 288 0x7fffffffffffffff716bfdba80000000000000015501fd6d7ffffffffffffffe86fd034b <|
  consChunk 288 0x8000000000000000e663d28f8000000000000000a2c8f8ba7fffffffffffffff3037ae9d <|
  consChunk 288 0x80000000000000004110c5977fffffffffffffff57ca35af7fffffffffffffffe43dcfd9 <|
  consChunk 288 0x80000000000000002168c1f17fffffffffffffff791bec9c8000000000000000774dfa5d <|
  consChunk 288 0x800000000000000063f2f4cc800000000000000010ebc986800000000000000077941147 <|
  consChunk 288 0x800000000017e120b94ee4da8000000000567b50e6c667187ffffffffffffffffd329b4e <|
  consChunk 288 0x80000000000234ddb122fbb48000000000046fa877b9b6f980000000000663f0a69b4565 <|
  consChunk 288 0x8000000000003cf332990263800000000000c01a28520c88800000000001cc7b910ccabd <|
  consChunk 288 0x8000000000003b6fc9a0b3938000000000004ef5edfd5333800000000000a65f871e2372 <|
  consChunk 288 0x8000000000000e3f3d8dc6e8800000000000181a823d19ff8000000000000b5017d55a84 <|
  consChunk 288 0x8000000000000f9ddf3860d18000000000000066b33d851d8000000000001b1c483f8aa7 <|
  consChunk 288 0x800000000000095e1033c40280000000000007927555c7418000000000000267edce07a7 <|
  consChunk 288 0x800000000000002b063d348480000000000007e0b9d46df380000000000000971242edb2 <|
  consChunk 288 0x80000000000000002342c66c800000000000000279b2979f800000000000052f30cefc7c <|
  0x80000000000083d2e975472a8000000000002079496ce60a80000000000000001740b825

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2510` pass. -/
theorem node2510_first : firstCheck 2510 node2510 = true := by
  cega

/-- The fields `13` to `24` of the node `2510` pass. -/
theorem node2510_second : fieldsCheck 13 12 2510 node2510 = true := by
  cega

/-- The stored value of the node `2511`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2511 : ℕ :=
  consChunk 288 0x7ffffffffffffff90976acc97ffffffffffffff3567be2a1800000000000000404bf22bf <|
  consChunk 288 0x7ffffffffffffffc459879408000000000000004019b3eb18000000000000005c9f6c973 <|
  consChunk 288 0x80000000000000023dc794f87ffffffffffffffec613a25280000000000000025870fe04 <|
  consChunk 288 0x7fffffffffffffff6f739ff0800000000000000159c68e167ffffffffffffffe81c94afe <|
  consChunk 288 0x8000000000000000e99ee1158000000000000000a52ac6ce7fffffffffffffff2d6adb9a <|
  consChunk 288 0x800000000000000041dd88557fffffffffffffff556ec4647fffffffffffffffe3c56366 <|
  consChunk 288 0x800000000000000021f96d057fffffffffffffff7739a7fd8000000000000000790ac6c6 <|
  consChunk 288 0x80000000000000006563bf7a8000000000000000113b72948000000000000000793f8c32 <|
  consChunk 288 0x800000000018342524180a5f8000000000570d07ba76bd3d7ffffffffffffffffd1c077e <|
  consChunk 288 0x8000000000023c96c2cff9978000000000047f61d3a146418000000000067a8d20b9865e <|
  consChunk 288 0x8000000000003dbf61f7d8ee800000000000c2ab07ce6765800000000001d2c8e5c5a892 <|
  consChunk 288 0x8000000000003c384bb72d808000000000004ffdbf60256f800000000000a8987b20ae6a <|
  consChunk 288 0x8000000000000e744b5cff078000000000001868d18a2f2c8000000000000b750f904160 <|
  consChunk 288 0x8000000000000fd3a0b71ce28000000000000068b6f7edf18000000000001b7790532d43 <|
  consChunk 288 0x800000000000097d31a4f51880000000000007ae918c08f4800000000000026ea981567d <|
  consChunk 288 0x800000000000002befd54daf80000000000007fbe6ce8cf08000000000000099ce62597e <|
  consChunk 288 0x800000000000000023cdb78980000000000000028dc9b1fa8000000000000541b1d626eb <|
  0x800000000000841a01361ce8800000000000209b3b3273d580000000000000001755fc8e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2511` pass. -/
theorem node2511_first : firstCheck 2511 node2511 = true := by
  cega

/-- The fields `13` to `24` of the node `2511` pass. -/
theorem node2511_second : fieldsCheck 13 12 2511 node2511 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
