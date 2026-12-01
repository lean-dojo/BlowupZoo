/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.SinWeightBounds
public import CAS.Numerics.PackedSlots
import CAS.Numerics.Tactic

/-!
# The row bounds of the interaction program of the November even inverse fields

## Motivation

What does each of the 607 rows of the program of (4.85) have to stay below?

## The idea

The program computes, at the node `β_a = a π / 1212`, an integer `cb² V` that bounds the integral
over `θ` of the squared interaction of all pairs of fields. An exact mirror of the program in
integer arithmetic gives its value at every node; the bound of a row is that value rounded up to 30
significant bits. The guards are the bit sizes that the intermediate vectors of the program stay
within.

## Main results

* `guard`, `stageGuard`: the guard widths of the ten cosine parts and of the first-stage vectors.
* `rowBound`, `rowBoundTotal`: the bounds of the 607 rows and their trapezoid sum.
* `rowBound_sum` (one example): the doubled trapezoid sum of the row bounds is at most
  `rowBoundTotal`.

## Relations

`Rows00.lean` to `Rows50.lean` check every row against `rowBound` in the kernel. Level 8 has
`FiniteRank.EvenInteraction.evenRowBound` for its own fields.

## What stays open

The numbers prove nothing by themselves. Written by `Computation/Exact/generate-interaction.py`; do
not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Interaction

open CAS.Numerics

/-- The guard widths of the ten cosine parts. -/
def guard (v : ℕ) : ℕ := List.getD [35, 36, 34, 40, 41, 38, 39, 39, 35, 34] v 0

/-- The guard width of the first-stage vectors. -/
def stageGuard : ℕ := 175

/-- The bound of the row `a`. -/
def rowBound (a : ℕ) : ℕ :=
  List.getD
  [Nat.shiftLeft 0 0, Nat.shiftLeft 1053408550 576, Nat.shiftLeft 1029160000 580,
    Nat.shiftLeft 626679354 583, Nat.shiftLeft 938986884 584, Nat.shiftLeft 1071576301 585,
    Nat.shiftLeft 1024843679 586, Nat.shiftLeft 864805341 587, Nat.shiftLeft 664278914 588,
    Nat.shiftLeft 948220451 588, Nat.shiftLeft 637970552 589, Nat.shiftLeft 817908949 589,
    Nat.shiftLeft 1007237700 589, Nat.shiftLeft 599572455 590, Nat.shiftLeft 693646643 590,
    Nat.shiftLeft 783107885 590, Nat.shiftLeft 865755624 590, Nat.shiftLeft 939940390 590,
    Nat.shiftLeft 1004530881 590, Nat.shiftLeft 1058856650 590, Nat.shiftLeft 551322854 591,
    Nat.shiftLeft 567984203 591, Nat.shiftLeft 579595553 591, Nat.shiftLeft 586468430 591,
    Nat.shiftLeft 589024070 591, Nat.shiftLeft 587773703 591, Nat.shiftLeft 583296106 591,
    Nat.shiftLeft 576211656 591, Nat.shiftLeft 567153755 591, Nat.shiftLeft 556739712 591,
    Nat.shiftLeft 545543104 591, Nat.shiftLeft 1068139080 590, Nat.shiftLeft 1045475814 590,
    Nat.shiftLeft 1023737341 590, Nat.shiftLeft 1003359158 590, Nat.shiftLeft 984576559 590,
    Nat.shiftLeft 967442296 590, Nat.shiftLeft 951854324 590, Nat.shiftLeft 937589968 590,
    Nat.shiftLeft 924342739 590, Nat.shiftLeft 911758889 590, Nat.shiftLeft 899471278 590,
    Nat.shiftLeft 887128280 590, Nat.shiftLeft 874416343 590, Nat.shiftLeft 861075928 590,
    Nat.shiftLeft 846911106 590, Nat.shiftLeft 831793297 590, Nat.shiftLeft 815660012 590,
    Nat.shiftLeft 798509868 590, Nat.shiftLeft 780395041 590, Nat.shiftLeft 761412105 590,
    Nat.shiftLeft 741692079 590, Nat.shiftLeft 721390461 590, Nat.shiftLeft 700677742 590,
    Nat.shiftLeft 679730674 590, Nat.shiftLeft 658724477 590, Nat.shiftLeft 637826154 590,
    Nat.shiftLeft 617188954 590, Nat.shiftLeft 596947979 590, Nat.shiftLeft 577216926 590,
    Nat.shiftLeft 558086024 590, Nat.shiftLeft 539621107 590, Nat.shiftLeft 1043727530 589,
    Nat.shiftLeft 1009665021 589, Nat.shiftLeft 977049688 589, Nat.shiftLeft 945840150 589,
    Nat.shiftLeft 915965356 589, Nat.shiftLeft 887331942 589, Nat.shiftLeft 859831850 589,
    Nat.shiftLeft 833349724 589, Nat.shiftLeft 807769702 589, Nat.shiftLeft 782981283 589,
    Nat.shiftLeft 758884084 589, Nat.shiftLeft 735391352 589, Nat.shiftLeft 712432197 589,
    Nat.shiftLeft 689952607 589, Nat.shiftLeft 667915399 589, Nat.shiftLeft 646299283 589,
    Nat.shiftLeft 625097207 589, Nat.shiftLeft 604314220 589, Nat.shiftLeft 583965028 589,
    Nat.shiftLeft 564071431 589, Nat.shiftLeft 544659756 589, Nat.shiftLeft 1051516842 588,
    Nat.shiftLeft 1014791394 588, Nat.shiftLeft 979195490 588, Nat.shiftLeft 944773931 588,
    Nat.shiftLeft 911561378 588, Nat.shiftLeft 879580455 588, Nat.shiftLeft 848840595 588,
    Nat.shiftLeft 819337596 588, Nat.shiftLeft 791053876 588, Nat.shiftLeft 763959361 588,
    Nat.shiftLeft 738012918 588, Nat.shiftLeft 713164226 588, Nat.shiftLeft 689355961 588,
    Nat.shiftLeft 666526156 588, Nat.shiftLeft 644610595 588, Nat.shiftLeft 623545096 588,
    Nat.shiftLeft 603267580 588, Nat.shiftLeft 583719830 588, Nat.shiftLeft 564848871 588,
    Nat.shiftLeft 546607933 588, Nat.shiftLeft 1057913983 587, Nat.shiftLeft 1023725860 587,
    Nat.shiftLeft 990598690 587, Nat.shiftLeft 958492093 587, Nat.shiftLeft 927376662 587,
    Nat.shiftLeft 897232201 587, Nat.shiftLeft 868045766 587, Nat.shiftLeft 839809608 587,
    Nat.shiftLeft 812519146 587, Nat.shiftLeft 786171073 587, Nat.shiftLeft 760761649 587,
    Nat.shiftLeft 736285215 587, Nat.shiftLeft 712733008 587, Nat.shiftLeft 690092294 587,
    Nat.shiftLeft 668345834 587, Nat.shiftLeft 647471673 587, Nat.shiftLeft 627443240 587,
    Nat.shiftLeft 608229749 587, Nat.shiftLeft 589796837 587, Nat.shiftLeft 572107397 587,
    Nat.shiftLeft 555122527 587, Nat.shiftLeft 538802548 587, Nat.shiftLeft 1046216040 586,
    Nat.shiftLeft 1016001370 586, Nat.shiftLeft 986888588 586, Nat.shiftLeft 958810548 586,
    Nat.shiftLeft 931706429 586, Nat.shiftLeft 905522324 586, Nat.shiftLeft 880211438 586,
    Nat.shiftLeft 855733939 586, Nat.shiftLeft 832056503 586, Nat.shiftLeft 809151633 586,
    Nat.shiftLeft 786996786 586, Nat.shiftLeft 765573392 586, Nat.shiftLeft 744865850 586,
    Nat.shiftLeft 724860536 586, Nat.shiftLeft 705544873 586, Nat.shiftLeft 686906510 586,
    Nat.shiftLeft 668932662 586, Nat.shiftLeft 651609604 586, Nat.shiftLeft 634922328 586,
    Nat.shiftLeft 618854389 586, Nat.shiftLeft 603387932 586, Nat.shiftLeft 588503851 586,
    Nat.shiftLeft 574182073 586, Nat.shiftLeft 560401952 586, Nat.shiftLeft 547142736 586,
    Nat.shiftLeft 1068768069 585, Nat.shiftLeft 1044212541 585, Nat.shiftLeft 1020582235 585,
    Nat.shiftLeft 997843735 585, Nat.shiftLeft 975967383 585, Nat.shiftLeft 954927581 585,
    Nat.shiftLeft 934702961 585, Nat.shiftLeft 915276370 585, Nat.shiftLeft 896634629 585,
    Nat.shiftLeft 878768146 585, Nat.shiftLeft 861670495 585, Nat.shiftLeft 845337951 585,
    Nat.shiftLeft 829768927 585, Nat.shiftLeft 814963411 585, Nat.shiftLeft 800922506 585,
    Nat.shiftLeft 787648046 585, Nat.shiftLeft 775142210 585, Nat.shiftLeft 763407196 585,
    Nat.shiftLeft 752445067 585, Nat.shiftLeft 742257714 585, Nat.shiftLeft 732846829 585,
    Nat.shiftLeft 724213938 585, Nat.shiftLeft 716360601 585, Nat.shiftLeft 709288718 585,
    Nat.shiftLeft 703000829 585, Nat.shiftLeft 697500388 585, Nat.shiftLeft 692792164 585,
    Nat.shiftLeft 688882727 585, Nat.shiftLeft 685780860 585, Nat.shiftLeft 683497906 585,
    Nat.shiftLeft 682048175 585, Nat.shiftLeft 681449416 585, Nat.shiftLeft 681723167 585,
    Nat.shiftLeft 682895035 585, Nat.shiftLeft 684995043 585, Nat.shiftLeft 688058081 585,
    Nat.shiftLeft 692124236 585, Nat.shiftLeft 697239035 585, Nat.shiftLeft 703453797 585,
    Nat.shiftLeft 710826080 585, Nat.shiftLeft 719419989 585, Nat.shiftLeft 729306337 585,
    Nat.shiftLeft 740562918 585, Nat.shiftLeft 753274830 585, Nat.shiftLeft 767534604 585,
    Nat.shiftLeft 783442159 585, Nat.shiftLeft 801104907 585, Nat.shiftLeft 820637987 585,
    Nat.shiftLeft 842164347 585, Nat.shiftLeft 865814799 585, Nat.shiftLeft 891728501 585,
    Nat.shiftLeft 920053805 585, Nat.shiftLeft 950949185 585, Nat.shiftLeft 984584453 585,
    Nat.shiftLeft 1021142759 585, Nat.shiftLeft 1060823242 585, Nat.shiftLeft 551921973 586,
    Nat.shiftLeft 575222611 586, Nat.shiftLeft 600447105 586, Nat.shiftLeft 627745052 586,
    Nat.shiftLeft 657284909 586, Nat.shiftLeft 689257245 586, Nat.shiftLeft 723878768 586,
    Nat.shiftLeft 761397006 586, Nat.shiftLeft 802095528 586, Nat.shiftLeft 846300112 586,
    Nat.shiftLeft 894386259 586, Nat.shiftLeft 946787864 586, Nat.shiftLeft 1004006914 586,
    Nat.shiftLeft 1066624708 586, Nat.shiftLeft 567657386 587, Nat.shiftLeft 605428475 587,
    Nat.shiftLeft 647076319 587, Nat.shiftLeft 693120946 587, Nat.shiftLeft 744161384 587,
    Nat.shiftLeft 800886331 587, Nat.shiftLeft 864086396 587, Nat.shiftLeft 934669233 587,
    Nat.shiftLeft 1013678479 587, Nat.shiftLeft 551158614 588, Nat.shiftLeft 600988952 588,
    Nat.shiftLeft 657140687 588, Nat.shiftLeft 720563704 588, Nat.shiftLeft 792379100 588,
    Nat.shiftLeft 873919336 588, Nat.shiftLeft 966779877 588, Nat.shiftLeft 1072886032 588,
    Nat.shiftLeft 597290001 589, Nat.shiftLeft 667368655 589, Nat.shiftLeft 748464199 589,
    Nat.shiftLeft 842824317 589, Nat.shiftLeft 953324532 589, Nat.shiftLeft 541853485 590,
    Nat.shiftLeft 619462304 590, Nat.shiftLeft 712815738 590, Nat.shiftLeft 826431675 590,
    Nat.shiftLeft 966476579 590, Nat.shiftLeft 570679822 591, Nat.shiftLeft 681236485 591,
    Nat.shiftLeft 822533396 591, Nat.shiftLeft 1004609832 591, Nat.shiftLeft 620208810 592,
    Nat.shiftLeft 773144543 592, Nat.shiftLeft 971165712 592, Nat.shiftLeft 613182647 593,
    Nat.shiftLeft 776506597 593, Nat.shiftLeft 983893292 593, Nat.shiftLeft 622579563 594,
    Nat.shiftLeft 786112957 594, Nat.shiftLeft 990200643 594, Nat.shiftLeft 622681416 595,
    Nat.shiftLeft 783472083 595, Nat.shiftLeft 989057573 595, Nat.shiftLeft 628529801 596,
    Nat.shiftLeft 806952403 596, Nat.shiftLeft 1049054017 596, Nat.shiftLeft 690925324 597,
    Nat.shiftLeft 920780208 597, Nat.shiftLeft 618562728 598, Nat.shiftLeft 833748684 598,
    Nat.shiftLeft 560591672 599, Nat.shiftLeft 748010890 599, Nat.shiftLeft 985452209 599,
    Nat.shiftLeft 638164725 600, Nat.shiftLeft 809598850 600, Nat.shiftLeft 1002889060 600,
    Nat.shiftLeft 604850467 601, Nat.shiftLeft 708612227 601, Nat.shiftLeft 804352523 601,
    Nat.shiftLeft 882524104 601, Nat.shiftLeft 933795422 601, Nat.shiftLeft 950917071 601,
    Nat.shiftLeft 930770175 601, Nat.shiftLeft 876098767 601, Nat.shiftLeft 796298047 601,
    Nat.shiftLeft 706664752 601, Nat.shiftLeft 625803531 601, Nat.shiftLeft 571442559 601,
    Nat.shiftLeft 555621179 601, Nat.shiftLeft 580786274 601, Nat.shiftLeft 638397742 601,
    Nat.shiftLeft 710944406 601, Nat.shiftLeft 776945805 601, Nat.shiftLeft 817173389 601,
    Nat.shiftLeft 819749741 601, Nat.shiftLeft 782367478 601, Nat.shiftLeft 711263175 601,
    Nat.shiftLeft 617944830 601, Nat.shiftLeft 1030602735 600, Nat.shiftLeft 828981817 600,
    Nat.shiftLeft 646559065 600, Nat.shiftLeft 983096388 599, Nat.shiftLeft 732275274 599,
    Nat.shiftLeft 537004381 599, Nat.shiftLeft 778884132 598, Nat.shiftLeft 560830613 598,
    Nat.shiftLeft 804669068 597, Nat.shiftLeft 576804274 597, Nat.shiftLeft 828202844 596,
    Nat.shiftLeft 596562178 596, Nat.shiftLeft 863381239 595, Nat.shiftLeft 628186379 595,
    Nat.shiftLeft 919589074 594, Nat.shiftLeft 677273018 594, Nat.shiftLeft 1003878185 593,
    Nat.shiftLeft 748604311 593, Nat.shiftLeft 561615901 593, Nat.shiftLeft 847586203 592,
    Nat.shiftLeft 643172789 592, Nat.shiftLeft 981362464 591, Nat.shiftLeft 752538486 591,
    Nat.shiftLeft 579906501 591, Nat.shiftLeft 897953672 590, Nat.shiftLeft 698341763 590,
    Nat.shiftLeft 545439313 590, Nat.shiftLeft 855539405 589, Nat.shiftLeft 673618540 589,
    Nat.shiftLeft 1064775373 588, Nat.shiftLeft 844588980 588, Nat.shiftLeft 672269406 588,
    Nat.shiftLeft 536898607 588, Nat.shiftLeft 860331742 587, Nat.shiftLeft 691434680 587,
    Nat.shiftLeft 557349216 587, Nat.shiftLeft 901107651 586, Nat.shiftLeft 730455256 586,
    Nat.shiftLeft 593697535 586, Nat.shiftLeft 967566141 585, Nat.shiftLeft 790389028 585,
    Nat.shiftLeft 647200728 585, Nat.shiftLeft 1062355543 584, Nat.shiftLeft 873856508 584,
    Nat.shiftLeft 720356990 584, Nat.shiftLeft 595062594 584, Nat.shiftLeft 985113352 583,
    Nat.shiftLeft 817017037 583, Nat.shiftLeft 678892742 583, Nat.shiftLeft 565160265 583,
    Nat.shiftLeft 942647104 582, Nat.shiftLeft 787501396 582, Nat.shiftLeft 659001963 582,
    Nat.shiftLeft 552376463 582, Nat.shiftLeft 927487278 581, Nat.shiftLeft 779878762 581,
    Nat.shiftLeft 656757661 581, Nat.shiftLeft 553893075 581, Nat.shiftLeft 935630854 580,
    Nat.shiftLeft 791346223 580, Nat.shiftLeft 670236102 580, Nat.shiftLeft 568427853 580,
    Nat.shiftLeft 965444552 579, Nat.shiftLeft 820941730 579, Nat.shiftLeft 698954493 579,
    Nat.shiftLeft 595835505 579, Nat.shiftLeft 1017103013 578, Nat.shiftLeft 869149655 578,
    Nat.shiftLeft 743592193 578, Nat.shiftLeft 636907126 578, Nat.shiftLeft 546147072 578,
    Nat.shiftLeft 937682051 577, Nat.shiftLeft 805828742 577, Nat.shiftLeft 693247878 577,
    Nat.shiftLeft 597008688 577, Nat.shiftLeft 1029293055 576, Nat.shiftLeft 888168897 576,
    Nat.shiftLeft 767132698 576, Nat.shiftLeft 663209633 576, Nat.shiftLeft 573881843 576,
    Nat.shiftLeft 994039653 575, Nat.shiftLeft 861639122 575, Nat.shiftLeft 747495963 575,
    Nat.shiftLeft 648999499 575, Nat.shiftLeft 563926259 575, Nat.shiftLeft 980763288 574,
    Nat.shiftLeft 853497047 574, Nat.shiftLeft 743288378 574, Nat.shiftLeft 647771176 574,
    Nat.shiftLeft 564920155 574, Nat.shiftLeft 985998955 573, Nat.shiftLeft 861037957 573,
    Nat.shiftLeft 752396752 573, Nat.shiftLeft 657874702 573, Nat.shiftLeft 575578510 573,
    Nat.shiftLeft 1007753577 572, Nat.shiftLeft 882725289 572, Nat.shiftLeft 773644956 572,
    Nat.shiftLeft 678417086 572, Nat.shiftLeft 595229909 572, Nat.shiftLeft 1045031153 571,
    Nat.shiftLeft 917834201 571, Nat.shiftLeft 806518403 571, Nat.shiftLeft 709045089 571,
    Nat.shiftLeft 623644495 571, Nat.shiftLeft 548780159 571, Nat.shiftLeft 966234919 570,
    Nat.shiftLeft 850991102 570, Nat.shiftLeft 749807577 570, Nat.shiftLeft 660924562 570,
    Nat.shiftLeft 582809358 570, Nat.shiftLeft 1028250645 569, Nat.shiftLeft 907411378 569,
    Nat.shiftLeft 801064008 569, Nat.shiftLeft 707430124 569, Nat.shiftLeft 624955072 569,
    Nat.shiftLeft 552278469 569, Nat.shiftLeft 976420123 568, Nat.shiftLeft 863416588 568,
    Nat.shiftLeft 763721302 568, Nat.shiftLeft 675733750 568, Nat.shiftLeft 598050527 568,
    Nat.shiftLeft 1058882036 567, Nat.shiftLeft 937649790 567, Nat.shiftLeft 830505633 567,
    Nat.shiftLeft 735781368 567, Nat.shiftLeft 652011436 567, Nat.shiftLeft 577906878 567,
    Nat.shiftLeft 1024665841 566, Nat.shiftLeft 908581431 566, Nat.shiftLeft 805802471 566,
    Nat.shiftLeft 714780127 566, Nat.shiftLeft 634148550 566, Nat.shiftLeft 562703481 566,
    Nat.shiftLeft 998766859 565, Nat.shiftLeft 886503645 565, Nat.shiftLeft 786962882 565,
    Nat.shiftLeft 698683679 565, Nat.shiftLeft 620376460 565, Nat.shiftLeft 550901823 565,
    Nat.shiftLeft 978504033 564, Nat.shiftLeft 869071861 564, Nat.shiftLeft 771931862 564,
    Nat.shiftLeft 685690476 564, Nat.shiftLeft 609113567 564, Nat.shiftLeft 541108521 564,
    Nat.shiftLeft 961416887 563, Nat.shiftLeft 854113960 563, Nat.shiftLeft 758789847 563,
    Nat.shiftLeft 674098728 563, Nat.shiftLeft 598848342 563, Nat.shiftLeft 1063963454 562,
    Nat.shiftLeft 945121681 562, Nat.shiftLeft 839506949 562, Nat.shiftLeft 745643362 562,
    Nat.shiftLeft 662221306 562, Nat.shiftLeft 588077578 562, Nat.shiftLeft 1044358566 561,
    Nat.shiftLeft 927219552 561, Nat.shiftLeft 823110162 561, Nat.shiftLeft 730583368 561,
    Nat.shiftLeft 648353323 561, Nat.shiftLeft 575278118 561, Nat.shiftLeft 1020686205 560,
    Nat.shiftLeft 905291711 560, Nat.shiftLeft 802768053 560, Nat.shiftLeft 711689313 560,
    Nat.shiftLeft 630787926 560, Nat.shiftLeft 558936004 560, Nat.shiftLeft 990260580 559,
    Nat.shiftLeft 876957945 559, Nat.shiftLeft 776377960 559, Nat.shiftLeft 687108934 559,
    Nat.shiftLeft 607894797 559, Nat.shiftLeft 537618728 559, Nat.shiftLeft 950574827 558,
    Nat.shiftLeft 840033406 558, Nat.shiftLeft 742039662 558, Nat.shiftLeft 655194436 558,
    Nat.shiftLeft 578253329 558, Nat.shiftLeft 1020217562 557, Nat.shiftLeft 899550741 557,
    Nat.shiftLeft 792753952 557, Nat.shiftLeft 698269122 557, Nat.shiftLeft 614710014 557,
    Nat.shiftLeft 540843564 557, Nat.shiftLeft 951147955 556, Nat.shiftLeft 835854601 556,
    Nat.shiftLeft 734074928 556, Nat.shiftLeft 644269173 556, Nat.shiftLeft 565069769 556,
    Nat.shiftLeft 990524244 555, Nat.shiftLeft 867534082 555, Nat.shiftLeft 759252151 555,
    Nat.shiftLeft 663977385 555, Nat.shiftLeft 580200551 555, Nat.shiftLeft 1013164387 554,
    Nat.shiftLeft 883868196 554, Nat.shiftLeft 770406277 554, Nat.shiftLeft 670912370 554,
    Nat.shiftLeft 583732667 554, Nat.shiftLeft 1014804420 553, Nat.shiftLeft 881249382 553,
    Nat.shiftLeft 764506983 553, Nat.shiftLeft 662548633 553, Nat.shiftLeft 573580851 553,
    Nat.shiftLeft 992039589 552, Nat.shiftLeft 856934690 552, Nat.shiftLeft 739379085 552,
    Nat.shiftLeft 637195964 552, Nat.shiftLeft 548467534 552, Nat.shiftLeft 943010238 551,
    Nat.shiftLeft 809644687 551, Nat.shiftLeft 694223663 551, Nat.shiftLeft 594449927 551,
    Nat.shiftLeft 1016613928 550, Nat.shiftLeft 868050792 550, Nat.shiftLeft 740107933 550,
    Nat.shiftLeft 630068986 550, Nat.shiftLeft 1071115629 549, Nat.shiftLeft 908994474 549,
    Nat.shiftLeft 770146348 549, Nat.shiftLeft 651407097 549, Nat.shiftLeft 550020373 549,
    Nat.shiftLeft 927173805 548, Nat.shiftLeft 780041395 548, Nat.shiftLeft 655021734 548,
    Nat.shiftLeft 548974769 548, Nat.shiftLeft 918361975 547, Nat.shiftLeft 766575867 547,
    Nat.shiftLeft 638528691 547, Nat.shiftLeft 1061435043 546, Nat.shiftLeft 880251475 546,
    Nat.shiftLeft 728319041 546, Nat.shiftLeft 601185373 546, Nat.shiftLeft 990071344 545,
    Nat.shiftLeft 813212940 545, Nat.shiftLeft 666220937 545, Nat.shiftLeft 544344447 545,
    Nat.shiftLeft 887084943 544, Nat.shiftLeft 720767847 544, Nat.shiftLeft 583922156 544,
    Nat.shiftLeft 943263624 543, Nat.shiftLeft 759499800 543, Nat.shiftLeft 609571155 543,
    Nat.shiftLeft 975229411 542, Nat.shiftLeft 777438299 542, Nat.shiftLeft 617563186 542,
    Nat.shiftLeft 977530009 541, Nat.shiftLeft 770718676 541, Nat.shiftLeft 605270808 541,
    Nat.shiftLeft 946804520 540, Nat.shiftLeft 737399901 540, Nat.shiftLeft 571793564 540,
    Nat.shiftLeft 882727538 539, Nat.shiftLeft 678156063 539, Nat.shiftLeft 1036878842 538,
    Nat.shiftLeft 788636597 538, Nat.shiftLeft 596644806 538, Nat.shiftLeft 897800971 537,
    Nat.shiftLeft 671597347 537, Nat.shiftLeft 998745006 536, Nat.shiftLeft 737976486 536,
    Nat.shiftLeft 541727760 536, Nat.shiftLeft 789898575 535, Nat.shiftLeft 571760216 535,
    Nat.shiftLeft 821523210 534, Nat.shiftLeft 585558139 534, Nat.shiftLeft 827855634 533,
    Nat.shiftLeft 580135572 533, Nat.shiftLeft 805666839 532, Nat.shiftLeft 554063079 532,
    Nat.shiftLeft 754345747 531, Nat.shiftLeft 1016031579 530, Nat.shiftLeft 676497998 530,
    Nat.shiftLeft 890044685 529, Nat.shiftLeft 578041879 529, Nat.shiftLeft 740651431 528,
    Nat.shiftLeft 935305684 527, Nat.shiftLeft 581459658 527, Nat.shiftLeft 711048032 526,
    Nat.shiftLeft 854148306 525, Nat.shiftLeft 1006547947 524, Nat.shiftLeft 580924009 524,
    Nat.shiftLeft 655714022 523, Nat.shiftLeft 722367949 522, Nat.shiftLeft 775012216 521,
    Nat.shiftLeft 807784515 520, Nat.shiftLeft 815634960 519, Nat.shiftLeft 795226506 518,
    Nat.shiftLeft 745806253 517, Nat.shiftLeft 669852064 516, Nat.shiftLeft 573150191 515,
    Nat.shiftLeft 928578229 513, Nat.shiftLeft 706701731 512, Nat.shiftLeft 1001444249 510,
    Nat.shiftLeft 652959745 509, Nat.shiftLeft 772477706 507, Nat.shiftLeft 813427168 505,
    Nat.shiftLeft 744609595 503, Nat.shiftLeft 572255569 501, Nat.shiftLeft 707735390 498,
    Nat.shiftLeft 652655873 495, Nat.shiftLeft 827873706 491, Nat.shiftLeft 573480150 487,
    Nat.shiftLeft 912226989 481, Nat.shiftLeft 609454052 473, Nat.shiftLeft 839781600 473,
    Nat.shiftLeft 0 0] a 0

/-- The trapezoid sum of the row bounds. -/
def rowBoundTotal : ℕ := Nat.shiftLeft 651135424 607

/-- The doubled trapezoid sum of the 607 row bounds is at most `rowBoundTotal`, with endpoint
weights one and interior weights two. -/
theorem rowBound_sum :
    natSum 607 (fun a ↦ trapezoidDouble 606 a * rowBound a) ≤ rowBoundTotal := by
  cega

end NavierStokes.Nonuniqueness.Exact.Interaction
