import Series

namespace FermionOffset.Pt30s32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 101 1 2267650600228229401496703205376

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 95 1 3803736890896859025349609935,
   unpack 89 1 46734240867566545987288929,
   unpack 85 1 30512080637859255698820992,
   unpack 86 1 15398250248839737352152609,
   unpack 81 1 2004119952363499041249084,
   unpack 75 1 29913903508965394610795,
   unpack 83 1 867858457952118480958461,
   unpack 77 1 125544844705639652567604,
   unpack 72 1 4186835294829994695434,
   unpack 69 1 502564001571854465109,
   unpack 81 1 470211695610607902534515,
   unpack 69 1 36915349471039740941,
   unpack 68 1 56948585072930634283,
   unpack 64 1 1075612860327754640,
   unpack 63 1 1192768366438669319,
   unpack 78 1 65025213155138556160873,
   unpack 66 1 70300796875913911975,
   unpack 66 1 65952526361756926325,
   unpack 63 1 8402195150197109294,
   unpack 58 1 218100571946451447,
   unpack 57 1 140212372628341344,
   unpack 75 1 2475462056205311717483,
   unpack 69 1 76543144290210563376,
   unpack 65 1 8411807308875109396,
   unpack 60 1 112738568450476465,
   unpack 58 1 57384838412739625,
   unpack 50 1 977396873871969,
   unpack 52 1 863129558090155,
   unpack 70 1 29197283141242914622,
   unpack 65 1 35260592729647613818,
   unpack 60 1 1040767375312132361,
   unpack 57 1 117287208117096623,
   unpack 55 1 5548567307012036,
   unpack 51 1 1849323375822523,
   unpack 50 1 261417837326012,
   unpack 44 1 3347060266881,
   unpack 70 1 221224962751651616345,
   unpack 64 1 3469084884676533144,
   unpack 59 1 8938024343676097,
   unpack 52 1 937532028029516,
   unpack 53 1 735586195291856,
   unpack 49 1 541154984412424,
   unpack 47 1 4428461973997,
   unpack 39 1 534594781350,
   unpack 41 1 476871507640,
   unpack 65 1 1742465014089198552,
   unpack 61 1 1763267431163440380,
   unpack 56 1 16885317401818053,
   unpack 54 1 15554448583279480,
   unpack 51 1 93168594031136,
   unpack 48 1 255482944389721,
   unpack 46 1 14586805541709,
   unpack 42 1 3525657090896,
   unpack 39 1 43096410103,
   unpack 37 1 131637861537,
   unpack 65 1 8398530786996132547,
   unpack 60 1 904484622487303162,
   unpack 56 1 16629580377804816,
   unpack 53 1 8337839907721341,
   unpack 50 1 229774822396523,
   unpack 47 1 124794031709542,
   unpack 44 1 611762834905,
   unpack 40 1 888302444849,
   unpack 39 1 70997766019,
   unpack 35 1 7452179314,
   unpack 35 1 8076080673,
   unpack 64 1 3836021830056110829,
   unpack 59 1 467371065200215071,
   unpack 55 1 6592421815276986,
   unpack 52 1 3825208639715932,
   unpack 48 1 11158872900004,
   unpack 46 1 57423211757133,
   unpack 43 1 1832253520136,
   unpack 39 1 484627337489,
   unpack 38 1 67912199842,
   unpack 34 1 13270598844,
   unpack 30 1 130994484,
   unpack 33 1 6673062489,
   unpack 64 1 757621339345699790,
   unpack 57 1 133352402928634547,
   unpack 54 1 1189522978141792,
   unpack 51 1 1799844138714740,
   unpack 47 1 5203202823214,
   unpack 44 1 16246291580115,
   unpack 42 1 706036415468,
   unpack 37 1 32821785840,
   unpack 37 1 5495971935,
   unpack 34 1 2375374025,
   unpack 33 1 702720497,
   unpack 28 1 27561061,
   unpack 31 1 271920903,
   unpack 63 1 806924944570804637,
   unpack 57 1 140821861810038527,
   unpack 53 1 699182647944209,
   unpack 50 1 1026003822061122,
   unpack 46 1 12103206178657,
   unpack 44 1 14784832456977,
   unpack 40 1 223258346341,
   unpack 38 1 218166792549,
   unpack 35 1 7207490548,
   unpack 33 1 7676663810,
   unpack 30 1 983121959,
   unpack 32 1 3252609037,
   unpack 29 1 459295460,
   unpack 30 1 960298213,
   unpack 63 1 2087098772633854987,
   unpack 57 1 125981121624493129,
   unpack 53 1 1940725920567623,
   unpack 49 1 520142347403190,
   unpack 45 1 84580504906,
   unpack 43 1 7281535699628,
   unpack 40 1 244884373293,
   unpack 36 1 52842149588,
   unpack 35 1 879440387,
   unpack 32 1 316339260,
   unpack 32 1 920727113,
   unpack 29 1 105202999,
   unpack 30 1 244566011,
   unpack 24 1 2531027,
   unpack 29 1 101329205,
   unpack 62 1 781676548950892534,
   unpack 56 1 65403857441403780,
   unpack 52 1 442066426053555,
   unpack 48 1 276790823701513,
   unpack 44 1 1781701968900,
   unpack 43 1 6604569094843,
   unpack 36 1 1159196572,
   unpack 37 1 114905703502,
   unpack 30 1 917122853,
   unpack 32 1 3899568629,
   unpack 30 1 819062957,
   unpack 30 1 929351891,
   unpack 29 1 413972634,
   unpack 29 1 448127127,
   unpack 27 1 108800169,
   unpack 28 1 209588701,
   unpack 62 1 1060385950594068344,
   unpack 56 1 54147052465772396,
   unpack 51 1 22905231364341,
   unpack 47 1 138076608794578,
   unpack 44 1 1940996008214,
   unpack 41 1 1841715732047,
   unpack 38 1 11017462771,
   unpack 33 1 1550396818,
   unpack 34 1 677735976,
   unpack 32 1 383724083,
   unpack 31 1 395111427,
   unpack 29 1 53710957,
   unpack 28 1 51634132,
   unpack 22 1 377370,
   unpack 27 1 25691375,
   unpack 25 1 6490397,
   unpack 25 1 4955930,
   unpack 61 1 507746484380431720,
   unpack 55 1 32199587933857264,
   unpack 51 1 525536528039666,
   unpack 47 1 120695283695017,
   unpack 43 1 1046493483394,
   unpack 41 1 1843541370027,
   unpack 34 1 3078346681,
   unpack 35 1 33244761021,
   unpack 30 1 964986575,
   unpack 31 1 1821124743,
   unpack 30 1 821030756,
   unpack 28 1 255719644,
   unpack 27 1 133957115,
   unpack 27 1 120833448,
   unpack 25 1 33123706,
   unpack 26 1 55823815,
   unpack 24 1 15796069,
   unpack 24 1 15698693,
   unpack 60 1 54223271178830970,
   unpack 55 1 27267866078422027,
   unpack 50 1 153612376300911,
   unpack 46 1 54594195859749,
   unpack 43 1 597832659711,
   unpack 39 1 497659091842,
   unpack 37 1 27033315738,
   unpack 30 1 208439742,
   unpack 33 1 1311613216,
   unpack 31 1 446407825,
   unpack 30 1 225986072,
   unpack 29 1 117362304,
   unpack 27 1 22220462,
   unpack 20 1 222956,
   unpack 26 1 16072549,
   unpack 25 1 5342809,
   unpack 25 1 5762874,
   unpack 23 1 802159,
   unpack 25 1 8098956,
   unpack 60 1 180454139482692331,
   unpack 54 1 14772169856731552,
   unpack 49 1 7699617617800,
   unpack 43 1 7163798414880,
   unpack 42 1 749065438894,
   unpack 40 1 840640903358,
   unpack 35 1 32452835670,
   unpack 35 1 29414649156,
   unpack 31 1 1730688000,
   unpack 31 1 1724170120,
   unpack 28 1 213175119,
   unpack 27 1 124455027,
   unpack 27 1 101361900,
   unpack 23 1 7963628,
   unpack 24 1 2853916,
   unpack 22 1 3537306,
   unpack 23 1 20984,
   unpack 24 1 3565087,
   unpack 23 1 1389503,
   unpack 18 1 42316,
   unpack 60 1 233437030053872256,
   unpack 54 1 13806381916806168,
   unpack 49 1 108746695157449,
   unpack 41 1 2005661941612,
   unpack 38 1 223408740978,
   unpack 38 1 273180604280,
   unpack 35 1 3015419076,
   unpack 33 1 2044725699,
   unpack 33 1 1883595207,
   unpack 30 1 132253393,
   unpack 28 1 8029130,
   unpack 27 1 15724401,
   unpack 27 1 27098395,
   unpack 23 1 7736417,
   unpack 24 1 4092902,
   unpack 24 1 12595585,
   unpack 25 1 6311688,
   unpack 22 1 4128366,
   unpack 25 1 7045698,
   unpack 22 1 3367952,
   unpack 24 1 2543658,
   unpack 59 1 79854549439702375,
   unpack 53 1 8975833316733249,
   unpack 48 1 1178347388893,
   unpack 45 1 29234784656624,
   unpack 42 1 3687543171351,
   unpack 39 1 454016482237,
   unpack 34 1 56962887,
   unpack 33 1 1270826937,
   unpack 30 1 154213941,
   unpack 30 1 915426469,
   unpack 29 1 411816270,
   unpack 28 1 226850725,
   unpack 27 1 17813147,
   unpack 26 1 54256333,
   unpack 27 1 25791408,
   unpack 26 1 61067383,
   unpack 26 1 2318219,
   unpack 26 1 63350195,
   unpack 26 1 9832056,
   unpack 26 1 63833428,
   unpack 26 1 14647807,
   unpack 27 1 101922136,
   unpack 59 1 132537192592341759,
   unpack 53 1 8948389858347590,
   unpack 49 1 138925955955618,
   unpack 45 1 31455779618474,
   unpack 41 1 1964115802816,
   unpack 38 1 259932633415,
   unpack 36 1 2920380866,
   unpack 30 1 1020061886,
   unpack 31 1 1792621834,
   unpack 27 1 128196719,
   unpack 28 1 64870940,
   unpack 28 1 234341300,
   unpack 28 1 1229995,
   unpack 27 1 103811788,
   unpack 28 1 58637540,
   unpack 27 1 132492077,
   unpack 27 1 654154,
   unpack 27 1 111689536,
   unpack 27 1 12426931,
   unpack 27 1 119339483,
   unpack 27 1 22462051,
   unpack 26 1 64919258,
   unpack 27 1 17913569,
   unpack 59 1 134204611555973321,
   unpack 54 1 15342647163361481,
   unpack 48 1 24752122347333,
   unpack 43 1 8664699699140,
   unpack 42 1 533310576393,
   unpack 38 1 237245536277,
   unpack 35 1 6502593751,
   unpack 35 1 31989263376,
   unpack 32 1 3770220517,
   unpack 31 1 503659605,
   unpack 29 1 37371668,
   unpack 30 1 868144158,
   unpack 29 1 23263895,
   unpack 28 1 265026529,
   unpack 29 1 95138820,
   unpack 29 1 438137438,
   unpack 29 1 119532271,
   unpack 28 1 263953469,
   unpack 28 1 12234909,
   unpack 28 1 240435791,
   unpack 29 1 123805871,
   unpack 27 1 131876650,
   unpack 26 1 15048350,
   unpack 29 1 492194104,
   unpack 59 1 72791737430297366,
   unpack 54 1 17634821872986044,
   unpack 49 1 112999647051443,
   unpack 44 1 16919970191746,
   unpack 43 1 956344702014,
   unpack 39 1 501803693806,
   unpack 37 1 123990889375,
   unpack 36 1 56303998078,
   unpack 31 1 143738236,
   unpack 32 1 844147684,
   unpack 30 1 155618710,
   unpack 31 1 1801007941,
   unpack 31 1 524202747,
   unpack 30 1 867425351,
   unpack 30 1 60135912,
   unpack 30 1 1018363189,
   unpack 30 1 106976498,
   unpack 30 1 962441461,
   unpack 30 1 86549542,
   unpack 30 1 956026393,
   unpack 30 1 91076219,
   unpack 30 1 974872650,
   unpack 30 1 268262722,
   unpack 30 1 1014406107,
   unpack 32 1 946878890,
   unpack 60 1 278214522686980818,
   unpack 55 1 27888179286142531,
   unpack 50 1 281169173389391,
   unpack 46 1 60618264283284,
   unpack 43 1 1500730842956,
   unpack 41 1 1874234059969,
   unpack 32 1 68110731,
   unpack 35 1 30190369817,
   unpack 34 1 1799097662,
   unpack 32 1 491072323,
   unpack 30 1 259295555,
   unpack 32 1 4177506750,
   unpack 32 1 725364832,
   unpack 32 1 3243217238,
   unpack 32 1 877971850,
   unpack 32 1 3461738590,
   unpack 32 1 809530405,
   unpack 32 1 3343144078,
   unpack 32 1 887938987,
   unpack 32 1 3504039262,
   unpack 32 1 915587733,
   unpack 32 1 3466189607,
   unpack 32 1 1038059572,
   unpack 31 1 1613487682,
   unpack 34 1 3403280845,
   unpack 33 1 1787132949,
   unpack 60 1 701603230278727,
   unpack 55 1 32324787620793590,
   unpack 50 1 41783234211496,
   unpack 48 1 212725284186195,
   unpack 44 1 4253236716007,
   unpack 42 1 3950772391481,
   unpack 39 1 84023356599,
   unpack 37 1 110380799012,
   unpack 35 1 4918729830,
   unpack 31 1 393869405,
   unpack 31 1 1749064197,
   unpack 34 1 14392852126,
   unpack 34 1 4235062435,
   unpack 33 1 7504622963,
   unpack 33 1 570412380,
   unpack 33 1 8073881500,
   unpack 33 1 412530245,
   unpack 33 1 7978403704,
   unpack 33 1 659621795,
   unpack 33 1 7929141238,
   unpack 33 1 95891566,
   unpack 33 1 7770174288,
   unpack 33 1 340416884,
   unpack 31 1 2123986851,
   unpack 33 1 1649530150,
   unpack 37 1 114527605832,
   unpack 37 1 120735004801,
   unpack 61 1 263620652892597676,
   unpack 56 1 57942837018700416,
   unpack 52 1 1046628910283576,
   unpack 49 1 473577410902432,
   unpack 46 1 15037419433891,
   unpack 43 1 8228188119640,
   unpack 40 1 69716432602,
   unpack 39 1 453799815264,
   unpack 36 1 5648969437,
   unpack 35 1 29349180867,
   unpack 35 1 3514525607,
   unpack 36 1 61649971918,
   unpack 36 1 8841791442,
   unpack 36 1 56495648615,
   unpack 36 1 11718446420,
   unpack 36 1 57922802901,
   unpack 36 1 10297303548,
   unpack 36 1 57276349825,
   unpack 36 1 11529716082,
   unpack 36 1 57133150640,
   unpack 36 1 9037480111,
   unpack 36 1 58764208431,
   unpack 36 1 15126663305,
   unpack 33 1 8035525239,
   unpack 37 1 27419731969,
   unpack 39 1 444277531459,
   unpack 41 1 315768450390,
   unpack 42 1 3729883666301,
   unpack 62 1 732369725918444579,
   unpack 57 1 134271695814072353,
   unpack 54 1 523701485792302,
   unpack 51 1 1992276960432672,
   unpack 48 1 2463011821835,
   unpack 47 1 108544351765861,
   unpack 44 1 3164149592022,
   unpack 40 1 953587192983,
   unpack 38 1 258345211292,
   unpack 33 1 6657887407,
   unpack 37 1 8201253261,
   unpack 37 1 130918249321,
   unpack 37 1 20125267539,
   unpack 37 1 118483962971,
   unpack 37 1 15950560205,
   unpack 37 1 119106759049,
   unpack 37 1 17015399330,
   unpack 37 1 121869911302,
   unpack 37 1 17081384559,
   unpack 37 1 114378263861,
   unpack 37 1 17089687171,
   unpack 38 1 206923092856,
   unpack 37 1 961859939,
   unpack 36 1 12468570230,
   unpack 39 1 479395318404,
   unpack 40 1 902286532830,
   unpack 41 1 343739473493,
   unpack 41 1 2098934946853,
   unpack 45 1 8101984328983,
   unpack 64 1 3438258665795732632,
   unpack 60 1 988703889815164912,
   unpack 58 1 65278517954017366,
   unpack 55 1 30914860914103336,
   unpack 53 1 2145141930699501,
   unpack 51 1 1702385310255837,
   unpack 49 1 138762818548709,
   unpack 46 1 64042493193617,
   unpack 45 1 6577447054177,
   unpack 45 1 28533679752719,
   unpack 45 1 8671304147794,
   unpack 44 1 14557710065054,
   unpack 43 1 897290091696,
   unpack 43 1 6829591062035,
   unpack 42 1 81287170386,
   unpack 42 1 4229599906755,
   unpack 42 1 282605788752,
   unpack 42 1 4111300539405,
   unpack 42 1 93662331927,
   unpack 43 1 6675955950490,
   unpack 42 1 189144147015,
   unpack 42 1 3804840416868,
   unpack 42 1 39051680691,
   unpack 43 1 8646038538632,
   unpack 44 1 3871916297225,
   unpack 42 1 3753594307343,
   unpack 45 1 29158218230289,
   unpack 48 1 56630458516388,
   unpack 50 1 924376555226795,
   unpack 54 1 4402463341483380]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 32 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 32 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 32 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 32 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 32 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 32 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 32 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 32 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 32 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 32 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 32 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 32 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 32 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 32 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 32 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 32 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 32 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 32 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 32 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 32 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 32 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 32 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 32 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 32 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 32 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 32 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 32 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 32 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 32 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 32 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 32 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 32 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s32

namespace FermionOffset.Pt30s33

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 104 1 20141204801825835211973625643008

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 98 1 25513753967502415164392447301,
   unpack 93 1 1338378070429721613613196505,
   unpack 88 1 249032135428822745031660063,
   unpack 90 1 286991257692313678699488467,
   unpack 83 1 9616378903607101760862250,
   unpack 76 1 15044721635128463100871,
   unpack 86 1 2039772457688474675304008,
   unpack 80 1 1197321676141757911680172,
   unpack 72 1 4331228544945795187265,
   unpack 72 1 4170730519212245510529,
   unpack 84 1 589899570366625495802070,
   unpack 74 1 14407598937579054701523,
   unpack 73 1 1615462090032733825430,
   unpack 69 1 19429473995743764068,
   unpack 67 1 29792386298555328570,
   unpack 80 1 148377251748906375284699,
   unpack 71 1 2813270851966423009,
   unpack 67 1 16031990860393680013,
   unpack 67 1 111681814957685391136,
   unpack 63 1 1734248699155383589,
   unpack 61 1 1742687673948143184,
   unpack 79 1 90568707637292156945123,
   unpack 73 1 2272445636477877686889,
   unpack 68 1 23625618258886918308,
   unpack 64 1 1400275203828420246,
   unpack 61 1 241339235186980218,
   unpack 57 1 16523101892994595,
   unpack 54 1 4197316308947066,
   unpack 73 1 734556386796186154026,
   unpack 68 1 274951940486327783898,
   unpack 63 1 8193415507820283610,
   unpack 58 1 278910696525124629,
   unpack 57 1 20268210491494188,
   unpack 53 1 816440128188784,
   unpack 51 1 174479063610103,
   unpack 48 1 52226375570922,
   unpack 73 1 2258196288224983894628,
   unpack 66 1 11960049319300650281,
   unpack 61 1 257321441305053394,
   unpack 56 1 4155432204705733,
   unpack 55 1 6017497468007121,
   unpack 50 1 237064906188404,
   unpack 49 1 82853168416333,
   unpack 46 1 3204171663500,
   unpack 44 1 2900708830199,
   unpack 68 1 56176967832746384960,
   unpack 63 1 8465847094618644791,
   unpack 57 1 29877211214971753,
   unpack 55 1 33557174452396873,
   unpack 53 1 1725553822056379,
   unpack 50 1 865884658662491,
   unpack 48 1 61951214015606,
   unpack 42 1 3777987672813,
   unpack 42 1 848193458274,
   unpack 40 1 978311706972,
   unpack 68 1 52190224368478465290,
   unpack 63 1 7071388846313611277,
   unpack 57 1 32774287113000705,
   unpack 55 1 35377171731581224,
   unpack 51 1 324067155336904,
   unpack 49 1 555980364584628,
   unpack 47 1 20554191240789,
   unpack 40 1 256022589901,
   unpack 42 1 169609930540,
   unpack 38 1 59987194105,
   unpack 38 1 49888511949,
   unpack 68 1 41568255695425179513,
   unpack 62 1 3598949033874539800,
   unpack 57 1 21678118237903291,
   unpack 55 1 28645987961063761,
   unpack 49 1 499162006959696,
   unpack 49 1 520518970111782,
   unpack 43 1 1717009717777,
   unpack 43 1 7950866729904,
   unpack 40 1 166076603701,
   unpack 38 1 219584307244,
   unpack 34 1 16584922269,
   unpack 36 1 54791763199,
   unpack 67 1 30767797879636965946,
   unpack 62 1 3464668817428186736,
   unpack 57 1 23193757332044350,
   unpack 53 1 8161988007428013,
   unpack 44 1 2964925244110,
   unpack 48 1 267674305822635,
   unpack 43 1 1821887815721,
   unpack 41 1 1787757375991,
   unpack 40 1 69294982641,
   unpack 37 1 17402618525,
   unpack 35 1 116758493,
   unpack 34 1 14663795650,
   unpack 32 1 355669904,
   unpack 66 1 8600154477964177221,
   unpack 61 1 1859949205550227338,
   unpack 56 1 7148845027752485,
   unpack 52 1 4370103583364408,
   unpack 49 1 103391184299794,
   unpack 48 1 221182464159991,
   unpack 42 1 3342880175722,
   unpack 42 1 3586240073651,
   unpack 36 1 11698355824,
   unpack 36 1 54331783391,
   unpack 33 1 6456003395,
   unpack 34 1 13976724671,
   unpack 31 1 2082124523,
   unpack 29 1 503997781,
   unpack 66 1 13523354650208366499,
   unpack 60 1 980759355717321732,
   unpack 56 1 17918152458644616,
   unpack 52 1 3960580209705365,
   unpack 49 1 77858871693337,
   unpack 47 1 111537779182250,
   unpack 42 1 92715748118,
   unpack 40 1 858288025037,
   unpack 38 1 20606641282,
   unpack 36 1 15944734210,
   unpack 34 1 1047633759,
   unpack 30 1 228298149,
   unpack 31 1 428583081,
   unpack 30 1 68400600,
   unpack 30 1 74152792,
   unpack 65 1 6051462324785347186,
   unpack 59 1 531987229524945201,
   unpack 55 1 4998215453199974,
   unpack 52 1 3436081047945438,
   unpack 48 1 14898709326029,
   unpack 46 1 63468358756102,
   unpack 38 1 3609837672,
   unpack 40 1 990259835402,
   unpack 33 1 1883093287,
   unpack 34 1 16462384014,
   unpack 32 1 4055125627,
   unpack 33 1 6567230205,
   unpack 32 1 3654348124,
   unpack 31 1 1637106156,
   unpack 28 1 59367359,
   unpack 29 1 489532479,
   unpack 64 1 2196285745963372038,
   unpack 58 1 259677262015695508,
   unpack 55 1 7819960878413980,
   unpack 50 1 1088564360097801,
   unpack 48 1 45802684365697,
   unpack 45 1 30194091489784,
   unpack 40 1 105702829349,
   unpack 39 1 422416313871,
   unpack 37 1 33095484620,
   unpack 33 1 79517188,
   unpack 33 1 1595998119,
   unpack 32 1 953560984,
   unpack 30 1 267910140,
   unpack 29 1 103396416,
   unpack 28 1 5672677,
   unpack 21 1 2078106,
   unpack 25 1 28798762,
   unpack 63 1 222268655130630953,
   unpack 57 1 122787798127208924,
   unpack 54 1 2726133017602041,
   unpack 49 1 553112681024070,
   unpack 47 1 14777292523950,
   unpack 44 1 17030763613471,
   unpack 38 1 223915936407,
   unpack 39 1 448950288897,
   unpack 34 1 949122987,
   unpack 32 1 3896056783,
   unpack 31 1 1963654238,
   unpack 30 1 950108580,
   unpack 31 1 1656509600,
   unpack 30 1 849466560,
   unpack 21 1 12214,
   unpack 27 1 123500932,
   unpack 26 1 61578149,
   unpack 26 1 50814145,
   unpack 63 1 1477254148959955660,
   unpack 56 1 69727277670622514,
   unpack 53 1 771346176453779,
   unpack 49 1 427007044792894,
   unpack 47 1 26146651456816,
   unpack 43 1 8088954426431,
   unpack 34 1 2731925222,
   unpack 38 1 212926271161,
   unpack 35 1 5454357978,
   unpack 33 1 1996739465,
   unpack 30 1 41026166,
   unpack 31 1 171101060,
   unpack 30 1 12358700,
   unpack 29 1 127632245,
   unpack 27 1 20601846,
   unpack 22 1 668334,
   unpack 25 1 29489545,
   unpack 26 1 52975792,
   unpack 25 1 30228467,
   unpack 62 1 255013098268135825,
   unpack 56 1 66809151890022742,
   unpack 52 1 532817120184107,
   unpack 48 1 260298690545973,
   unpack 46 1 14121273634588,
   unpack 43 1 7071752929495,
   unpack 38 1 230330000460,
   unpack 38 1 231184796380,
   unpack 34 1 887919708,
   unpack 31 1 1910711096,
   unpack 30 1 991536000,
   unpack 29 1 462950281,
   unpack 30 1 848899027,
   unpack 29 1 434366186,
   unpack 27 1 122836001,
   unpack 27 1 130132859,
   unpack 27 1 112408019,
   unpack 26 1 64013824,
   unpack 27 1 102131615,
   unpack 26 1 64043663,
   unpack 62 1 498228505137334426,
   unpack 56 1 63674292524757583,
   unpack 50 1 47890454795282,
   unpack 48 1 222203273413064,
   unpack 45 1 5190584079612,
   unpack 40 1 978509411114,
   unpack 36 1 55482179601,
   unpack 37 1 107508216621,
   unpack 33 1 1525487943,
   unpack 33 1 1994279482,
   unpack 31 1 407409449,
   unpack 30 1 157201021,
   unpack 31 1 506331521,
   unpack 29 1 56688768,
   unpack 29 1 129525294,
   unpack 27 1 116370433,
   unpack 26 1 3354085,
   unpack 28 1 213107050,
   unpack 25 1 32668194,
   unpack 28 1 222953235,
   unpack 25 1 4091069,
   unpack 62 1 1118737851036797719,
   unpack 56 1 65569848334336334,
   unpack 49 1 134517760528761,
   unpack 48 1 216669387036127,
   unpack 43 1 1524811402525,
   unpack 40 1 76539892176,
   unpack 37 1 26915353630,
   unpack 36 1 67945565683,
   unpack 33 1 7392160891,
   unpack 32 1 3269193493,
   unpack 31 1 519867185,
   unpack 32 1 3415510233,
   unpack 31 1 459920050,
   unpack 31 1 1758795491,
   unpack 31 1 481113200,
   unpack 30 1 927459121,
   unpack 30 1 86962755,
   unpack 30 1 814052757,
   unpack 29 1 38543148,
   unpack 29 1 435091015,
   unpack 28 1 13409318,
   unpack 27 1 100814537,
   unpack 61 1 434390664750372056,
   unpack 56 1 67380440479983238,
   unpack 51 1 146958889854508,
   unpack 48 1 218507085856636,
   unpack 41 1 305946297725,
   unpack 41 1 141318015206,
   unpack 39 1 116274942038,
   unpack 36 1 58436101594,
   unpack 33 1 7828044628,
   unpack 33 1 6553416101,
   unpack 33 1 2117058171,
   unpack 33 1 6480588984,
   unpack 32 1 603065129,
   unpack 32 1 3378081289,
   unpack 32 1 980755154,
   unpack 31 1 1948414045,
   unpack 31 1 360631520,
   unpack 31 1 1643524193,
   unpack 30 1 116315740,
   unpack 30 1 824828566,
   unpack 30 1 262006118,
   unpack 25 1 31112820,
   unpack 27 1 7924531,
   unpack 60 1 191465025818504510,
   unpack 56 1 63477764937837155,
   unpack 52 1 151477248101278,
   unpack 48 1 225616444380978,
   unpack 44 1 16874755775490,
   unpack 39 1 44622201762,
   unpack 39 1 105161596502,
   unpack 35 1 7635630819,
   unpack 33 1 2087840097,
   unpack 32 1 3980333556,
   unpack 32 1 745423149,
   unpack 32 1 4192129721,
   unpack 32 1 698101806,
   unpack 32 1 3509428879,
   unpack 32 1 708784702,
   unpack 32 1 3351120154,
   unpack 32 1 977083504,
   unpack 32 1 3277126392,
   unpack 31 1 112079006,
   unpack 31 1 2052653296,
   unpack 31 1 190425753,
   unpack 31 1 1783456635,
   unpack 31 1 181610314,
   unpack 31 1 1753383139,
   unpack 60 1 140899823755439308,
   unpack 56 1 65917862196874728,
   unpack 53 1 2186015523601052,
   unpack 48 1 256909647557386,
   unpack 43 1 8518781934080,
   unpack 33 1 974450862,
   unpack 38 1 35504996838,
   unpack 37 1 107550208289,
   unpack 35 1 4640531133,
   unpack 34 1 3282789201,
   unpack 33 1 970174685,
   unpack 34 1 13422420558,
   unpack 33 1 1680121864,
   unpack 33 1 7446580942,
   unpack 33 1 918397318,
   unpack 33 1 7279866020,
   unpack 33 1 1036342582,
   unpack 33 1 7527074031,
   unpack 33 1 1316910775,
   unpack 33 1 7543430688,
   unpack 33 1 943020703,
   unpack 33 1 7153580838,
   unpack 33 1 1369791265,
   unpack 33 1 8368494558,
   unpack 33 1 1399661828,
   unpack 61 1 426352322086975741,
   unpack 57 1 121874969727147211,
   unpack 53 1 1373891693036512,
   unpack 49 1 460976649481306,
   unpack 43 1 129881260893,
   unpack 41 1 1705703933248,
   unpack 40 1 5365278672,
   unpack 39 1 470958123482,
   unpack 36 1 15535242961,
   unpack 35 1 2055298230,
   unpack 34 1 3524485878,
   unpack 35 1 26764527270,
   unpack 34 1 2006443074,
   unpack 34 1 15229674679,
   unpack 34 1 2030849636,
   unpack 34 1 14912070047,
   unpack 34 1 1796791213,
   unpack 34 1 15373779424,
   unpack 34 1 2581645785,
   unpack 34 1 14945591638,
   unpack 34 1 1408000301,
   unpack 34 1 14794300088,
   unpack 34 1 2881534607,
   unpack 34 1 14784722465,
   unpack 33 1 1768242825,
   unpack 36 1 59988836692,
   unpack 61 1 163520629669100849,
   unpack 57 1 137780615394891111,
   unpack 54 1 3832854181871446,
   unpack 50 1 931806488135927,
   unpack 45 1 6817193019895,
   unpack 44 1 14919838947454,
   unpack 43 1 1559042387584,
   unpack 41 1 1761939469101,
   unpack 37 1 20552710318,
   unpack 37 1 29005047018,
   unpack 34 1 2883880731,
   unpack 36 1 56195388831,
   unpack 36 1 13979123787,
   unpack 35 1 33137846876,
   unpack 35 1 3877873854,
   unpack 35 1 30522702870,
   unpack 35 1 2586636444,
   unpack 35 1 30256330786,
   unpack 35 1 7168045954,
   unpack 35 1 27450066175,
   unpack 35 1 5791869102,
   unpack 35 1 28454970686,
   unpack 34 1 1695915890,
   unpack 32 1 81967118,
   unpack 35 1 32376631712,
   unpack 38 1 232871947737,
   unpack 40 1 173803111471,
   unpack 64 1 3658790794068427598,
   unpack 59 1 439411204508068324,
   unpack 55 1 1014251794582298,
   unpack 52 1 3583226866193079,
   unpack 47 1 30859867813102,
   unpack 46 1 58830612569486,
   unpack 45 1 8600772025197,
   unpack 43 1 8040750371782,
   unpack 39 1 8351262217,
   unpack 35 1 1807141994,
   unpack 36 1 58650196889,
   unpack 37 1 134764425533,
   unpack 38 1 40764846850,
   unpack 38 1 212945534295,
   unpack 38 1 66219015509,
   unpack 37 1 134206723780,
   unpack 38 1 63595315577,
   unpack 38 1 215724259237,
   unpack 38 1 64928587585,
   unpack 37 1 126827952628,
   unpack 38 1 55450457940,
   unpack 38 1 206948378599,
   unpack 38 1 48302503563,
   unpack 38 1 211748197998,
   unpack 37 1 120494594099,
   unpack 40 1 144966776777,
   unpack 42 1 733614503308,
   unpack 43 1 7831871594334,
   unpack 67 1 25162585606767874544,
   unpack 59 1 560185339200769544,
   unpack 59 1 123135660478645446,
   unpack 54 1 14037813535200739,
   unpack 51 1 548550005376119,
   unpack 45 1 219719367372,
   unpack 47 1 3507172088876,
   unpack 46 1 55422878968071,
   unpack 44 1 3695368795413,
   unpack 42 1 3949822323108,
   unpack 39 1 4755834838,
   unpack 38 1 43068779477,
   unpack 38 1 251502595489,
   unpack 37 1 27311627480,
   unpack 32 1 580983396,
   unpack 34 1 15198277345,
   unpack 37 1 32329962294,
   unpack 37 1 114783843680,
   unpack 37 1 116709924457,
   unpack 38 1 52948851771,
   unpack 38 1 227283525278,
   unpack 38 1 234690250448,
   unpack 41 1 335786635803,
   unpack 42 1 3725172465631,
   unpack 42 1 609601927372,
   unpack 42 1 186318903971,
   unpack 44 1 13253569547368,
   unpack 46 1 13024040557509,
   unpack 49 1 481634552786822,
   unpack 71 1 196869931572900668522,
   unpack 65 1 7096676913528338371,
   unpack 62 1 244305257032177394,
   unpack 54 1 14412282417376658,
   unpack 55 1 3623357924248339,
   unpack 53 1 7154520088026695,
   unpack 51 1 117313227446539,
   unpack 48 1 267056548978799,
   unpack 46 1 683377625534,
   unpack 45 1 32064493523483,
   unpack 45 1 797839630930,
   unpack 45 1 34289247523995,
   unpack 45 1 5632465239976,
   unpack 45 1 27303873202211,
   unpack 45 1 6937074972235,
   unpack 45 1 29703894894214,
   unpack 45 1 5175461427196,
   unpack 45 1 29263904292523,
   unpack 45 1 6599964366930,
   unpack 45 1 29091449578243,
   unpack 45 1 6168323343359,
   unpack 45 1 28700608690331,
   unpack 45 1 4054644632595,
   unpack 46 1 64667170041654,
   unpack 47 1 32326508851223,
   unpack 45 1 30428435660660,
   unpack 48 1 275405093808469,
   unpack 44 1 3634597582528,
   unpack 52 1 4222611642525036,
   unpack 54 1 1904571582127588]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 33 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 33 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 33 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 33 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 33 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 33 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 33 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 33 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 33 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 33 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 33 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 33 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 33 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 33 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 33 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 33 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 33 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 33 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 33 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 33 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 33 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 33 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 33 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 33 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 33 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 33 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 33 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 33 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 33 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 33 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 33 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 33 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s33

namespace FermionOffset.Pt30s34

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 108 1 262259276829213363391578010288128

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 101 1 8654370368551053170247229528,
   unpack 96 1 2084383755695379197615596046,
   unpack 91 1 2076365889741579043831698148,
   unpack 93 1 1156266006288295977183462633,
   unpack 86 1 62613472727827693890217577,
   unpack 81 1 140791797711750628992700,
   unpack 90 1 229553933874667573592721727,
   unpack 84 1 17502939837311425558795693,
   unpack 75 1 28726947139808654604734,
   unpack 75 1 30402682895675307377257,
   unpack 88 1 68822819024021706985590208,
   unpack 76 1 16692786853939442900706,
   unpack 76 1 2581048895254309275715,
   unpack 73 1 2292999767492948798854,
   unpack 70 1 172555864642979269091,
   unpack 84 1 4575836949516945710671968,
   unpack 76 1 15533519022546099386642,
   unpack 72 1 1000193414712773095549,
   unpack 69 1 488813922815881735174,
   unpack 66 1 7540223156296653995,
   unpack 63 1 8358040850626621618,
   unpack 82 1 567398531918440522765318,
   unpack 76 1 16847430684374640611257,
   unpack 71 1 10665059298772832608,
   unpack 67 1 20100675188560681201,
   unpack 64 1 103544160015403883,
   unpack 60 1 194169166164094332,
   unpack 55 1 5569558790597615,
   unpack 76 1 5663385262721707485597,
   unpack 71 1 2281028512041118218121,
   unpack 66 1 63299487537746865495,
   unpack 61 1 1914930046576997142,
   unpack 60 1 174526630665141420,
   unpack 57 1 34262539948276375,
   unpack 54 1 2940771759978198,
   unpack 50 1 163343129039551,
   unpack 76 1 17894566271774994081075,
   unpack 68 1 58444440913097302193,
   unpack 63 1 2281246708715382583,
   unpack 56 1 69692205992117,
   unpack 58 1 68831032082456999,
   unpack 53 1 49955072479306,
   unpack 52 1 598382801127427,
   unpack 50 1 266502088919643,
   unpack 47 1 3690010180013,
   unpack 72 1 628532084402131787650,
   unpack 67 1 117689456216434177349,
   unpack 58 1 31243307752540632,
   unpack 58 1 251454908161996682,
   unpack 54 1 2566617720173139,
   unpack 52 1 3949837373571761,
   unpack 50 1 251589850718452,
   unpack 44 1 1467272881360,
   unpack 45 1 5345880402574,
   unpack 44 1 14088216629204,
   unpack 72 1 1180500109894631912320,
   unpack 66 1 58841388281985449689,
   unpack 57 1 138323284590366018,
   unpack 58 1 247927150036867855,
   unpack 53 1 1970120577379508,
   unpack 52 1 4351398297205976,
   unpack 50 1 198263428632171,
   unpack 44 1 3709768750111,
   unpack 45 1 746616169035,
   unpack 41 1 238405915726,
   unpack 42 1 1048391375532,
   unpack 71 1 434608610168163895996,
   unpack 65 1 32829494035857153679,
   unpack 61 1 494453748921903376,
   unpack 57 1 119947660880591645,
   unpack 51 1 1706367884180613,
   unpack 53 1 6784072080604288,
   unpack 46 1 14886783695043,
   unpack 46 1 63779719510107,
   unpack 43 1 1972834998570,
   unpack 41 1 2078484356308,
   unpack 38 1 212339129858,
   unpack 39 1 480348183194,
   unpack 70 1 246236832764433324302,
   unpack 65 1 32803923798904313321,
   unpack 60 1 84160190336159628,
   unpack 55 1 27625715874352048,
   unpack 53 1 2182218887150450,
   unpack 51 1 2216305069701530,
   unpack 46 1 5087709971409,
   unpack 44 1 15777149937117,
   unpack 43 1 329949053865,
   unpack 40 1 54233502211,
   unpack 39 1 65617390767,
   unpack 35 1 33822590881,
   unpack 36 1 10730492498,
   unpack 69 1 41756507036947240968,
   unpack 64 1 17363324316648570450,
   unpack 59 1 76015012303003948,
   unpack 55 1 27348860932520055,
   unpack 53 1 2077742532308710,
   unpack 51 1 1739119800219958,
   unpack 44 1 14838382007959,
   unpack 45 1 28534937282162,
   unpack 38 1 213909878843,
   unpack 39 1 495863988179,
   unpack 36 1 60568233356,
   unpack 36 1 63309844335,
   unpack 30 1 79240861,
   unpack 32 1 3669899732,
   unpack 69 1 99402476455287905740,
   unpack 63 1 7679196281386257623,
   unpack 58 1 8940185361735974,
   unpack 54 1 17661556947718165,
   unpack 52 1 79902329704237,
   unpack 50 1 868401001203555,
   unpack 46 1 17369047508057,
   unpack 42 1 4112626110146,
   unpack 41 1 184201089929,
   unpack 39 1 121965654539,
   unpack 37 1 19465495797,
   unpack 33 1 122446022,
   unpack 34 1 4287608944,
   unpack 33 1 1979601791,
   unpack 33 1 619110618,
   unpack 68 1 55544717496572057752,
   unpack 62 1 3608953374908763589,
   unpack 58 1 49848865081353695,
   unpack 54 1 16541764230334137,
   unpack 52 1 886900989371918,
   unpack 49 1 503997410871605,
   unpack 42 1 468909227723,
   unpack 43 1 7747639654763,
   unpack 38 1 247721055131,
   unpack 38 1 219320348501,
   unpack 36 1 54121909028,
   unpack 35 1 28386047324,
   unpack 34 1 13094827624,
   unpack 32 1 3737527383,
   unpack 31 1 264895383,
   unpack 31 1 1844935836,
   unpack 67 1 25576442827088544155,
   unpack 61 1 1798586575021920221,
   unpack 57 1 3121743561516841,
   unpack 53 1 8695852620460443,
   unpack 51 1 66889258295528,
   unpack 48 1 237586939461625,
   unpack 44 1 2438209710345,
   unpack 41 1 1850160825856,
   unpack 40 1 219321511372,
   unpack 37 1 16996077494,
   unpack 35 1 1500119690,
   unpack 33 1 433773451,
   unpack 31 1 254343339,
   unpack 30 1 903437040,
   unpack 32 1 850868972,
   unpack 29 1 44177863,
   unpack 29 1 104464848,
   unpack 66 1 2866233669743309286,
   unpack 60 1 880261510608911952,
   unpack 57 1 27163197749744368,
   unpack 53 1 7401451408961682,
   unpack 51 1 535301516908499,
   unpack 47 1 131217628492884,
   unpack 41 1 1726705484257,
   unpack 42 1 3619319880982,
   unpack 31 1 465045045,
   unpack 36 1 63292415843,
   unpack 35 1 25789128048,
   unpack 33 1 8261602815,
   unpack 32 1 3327053978,
   unpack 31 1 1975363076,
   unpack 31 1 529668397,
   unpack 28 1 265775927,
   unpack 27 1 22623399,
   unpack 29 1 487453288,
   unpack 66 1 9123479958569245721,
   unpack 59 1 451707213615363747,
   unpack 56 1 6583824296307683,
   unpack 52 1 4027051511381451,
   unpack 50 1 133228372684428,
   unpack 46 1 53899798201176,
   unpack 42 1 308193193050,
   unpack 40 1 1014555533204,
   unpack 39 1 132784328174,
   unpack 36 1 8963763104,
   unpack 34 1 74434224,
   unpack 33 1 752490795,
   unpack 32 1 968525345,
   unpack 30 1 824393597,
   unpack 30 1 9244190,
   unpack 30 1 255537478,
   unpack 30 1 266205009,
   unpack 28 1 46103131,
   unpack 29 1 132724377,
   unpack 65 1 4267266090651220986,
   unpack 59 1 454943151845953732,
   unpack 55 1 4106568980442812,
   unpack 52 1 3815667012490358,
   unpack 49 1 42861500732599,
   unpack 45 1 30606554240773,
   unpack 38 1 256731613724,
   unpack 41 1 1728567049952,
   unpack 35 1 34195912602,
   unpack 34 1 16287353948,
   unpack 33 1 6493106686,
   unpack 33 1 6710440351,
   unpack 29 1 535551612,
   unpack 30 1 893956310,
   unpack 30 1 230755438,
   unpack 27 1 103119688,
   unpack 29 1 102666765,
   unpack 29 1 404411163,
   unpack 24 1 16082002,
   unpack 28 1 250988500,
   unpack 65 1 8318083555910260481,
   unpack 59 1 442368629594238515,
   unpack 54 1 4287536123076231,
   unpack 51 1 2245710451135390,
   unpack 48 1 4389255518431,
   unpack 39 1 39659854857,
   unpack 41 1 423175179819,
   unpack 38 1 222126338011,
   unpack 36 1 11708722480,
   unpack 35 1 3690477890,
   unpack 35 1 7210422993,
   unpack 31 1 1766071983,
   unpack 33 1 1871941985,
   unpack 32 1 3403442044,
   unpack 32 1 1042414589,
   unpack 31 1 2145930048,
   unpack 31 1 152753030,
   unpack 31 1 1768384476,
   unpack 30 1 42599898,
   unpack 31 1 1640117915,
   unpack 30 1 146544870,
   unpack 64 1 2228201608815886090,
   unpack 58 1 255269007734667987,
   unpack 53 1 1559498008306359,
   unpack 51 1 1920198112901187,
   unpack 47 1 22403434473057,
   unpack 43 1 1803440812936,
   unpack 40 1 135805390166,
   unpack 39 1 478266217602,
   unpack 36 1 63534395066,
   unpack 35 1 29712824307,
   unpack 35 1 6864883621,
   unpack 35 1 25770862953,
   unpack 34 1 3809807983,
   unpack 34 1 13339663751,
   unpack 33 1 373486765,
   unpack 33 1 6975784742,
   unpack 33 1 1808563761,
   unpack 32 1 4026039441,
   unpack 32 1 842541769,
   unpack 32 1 3407450331,
   unpack 31 1 327430886,
   unpack 31 1 1847737950,
   unpack 64 1 4289180530280795986,
   unpack 58 1 232045227078337680,
   unpack 54 1 1278952873406652,
   unpack 51 1 1758236271561295,
   unpack 47 1 31973299467366,
   unpack 44 1 2629603418665,
   unpack 41 1 169735344729,
   unpack 39 1 445441932897,
   unpack 34 1 1358444140,
   unpack 35 1 30675508122,
   unpack 36 1 13507630044,
   unpack 35 1 31458365302,
   unpack 35 1 7404670991,
   unpack 34 1 16744102669,
   unpack 34 1 2581905268,
   unpack 34 1 13268066535,
   unpack 33 1 567736944,
   unpack 33 1 7039323726,
   unpack 33 1 1843379932,
   unpack 32 1 4172390073,
   unpack 32 1 200336555,
   unpack 32 1 3747541209,
   unpack 33 1 1864373893,
   unpack 63 1 1140806158487935558,
   unpack 58 1 261131378846713809,
   unpack 55 1 5567895189573253,
   unpack 51 1 2002060479436688,
   unpack 47 1 32330170524872,
   unpack 44 1 2356989417016,
   unpack 41 1 452937726543,
   unpack 40 1 867605138031,
   unpack 31 1 240366098,
   unpack 32 1 3281051965,
   unpack 36 1 16836967858,
   unpack 35 1 32339906051,
   unpack 35 1 7757557081,
   unpack 35 1 26045728831,
   unpack 34 1 205477082,
   unpack 34 1 15321313804,
   unpack 34 1 2250182213,
   unpack 34 1 14416837671,
   unpack 34 1 3376684548,
   unpack 34 1 13543038068,
   unpack 34 1 3687725312,
   unpack 34 1 13044956783,
   unpack 34 1 4027413926,
   unpack 34 1 14920004695,
   unpack 64 1 1710727039218736913,
   unpack 59 1 483514377443912049,
   unpack 55 1 1201642945423057,
   unpack 51 1 2083904730966742,
   unpack 45 1 8562040226797,
   unpack 42 1 3442461702765,
   unpack 42 1 873810212906,
   unpack 40 1 852603495565,
   unpack 37 1 17208522892,
   unpack 35 1 8566511979,
   unpack 36 1 12394775840,
   unpack 36 1 58019184045,
   unpack 35 1 1001593573,
   unpack 35 1 33351407323,
   unpack 35 1 2083873813,
   unpack 35 1 30892599799,
   unpack 35 1 3859831784,
   unpack 35 1 29578745944,
   unpack 35 1 5922237745,
   unpack 35 1 28243141521,
   unpack 35 1 7012951412,
   unpack 34 1 17026559430,
   unpack 35 1 8175092420,
   unpack 34 1 14533297692,
   unpack 35 1 5564935973,
   unpack 65 1 1444886666704623115,
   unpack 60 1 994905116772414657,
   unpack 56 1 2216663394983418,
   unpack 51 1 1948869036687120,
   unpack 43 1 659109889555,
   unpack 46 1 59550072368108,
   unpack 38 1 39862482270,
   unpack 41 1 1749264533821,
   unpack 39 1 2780445401,
   unpack 37 1 32976322,
   unpack 37 1 32366496248,
   unpack 37 1 112043187695,
   unpack 36 1 12520977184,
   unpack 36 1 61162969653,
   unpack 36 1 12472650779,
   unpack 35 1 34243642707,
   unpack 36 1 16865158317,
   unpack 35 1 30163094013,
   unpack 35 1 6623670536,
   unpack 35 1 25859733789,
   unpack 34 1 2568353918,
   unpack 34 1 12999259126,
   unpack 31 1 1649268911,
   unpack 32 1 327759000,
   unpack 34 1 15081645363,
   unpack 34 1 2842660729,
   unpack 66 1 2534198189335781055,
   unpack 61 1 2177768862904839360,
   unpack 57 1 657239648845882,
   unpack 53 1 7071119980212343,
   unpack 50 1 266485513731978,
   unpack 46 1 60922406332097,
   unpack 44 1 3381039406536,
   unpack 43 1 7077112488417,
   unpack 41 1 478231931484,
   unpack 39 1 97218565703,
   unpack 38 1 43563105891,
   unpack 38 1 210039903745,
   unpack 37 1 24566343063,
   unpack 37 1 117615701347,
   unpack 37 1 30856142466,
   unpack 36 1 61350897295,
   unpack 36 1 11491661561,
   unpack 35 1 32611471600,
   unpack 34 1 3395738597,
   unpack 30 1 200725358,
   unpack 35 1 26630305624,
   unpack 34 1 2806400217,
   unpack 36 1 62092440460,
   unpack 37 1 24530243549,
   unpack 35 1 7883515331,
   unpack 36 1 14459736564,
   unpack 38 1 41292658526,
   unpack 68 1 19260462894246096299,
   unpack 63 1 8501556720228161732,
   unpack 59 1 100119070514226691,
   unpack 54 1 16799511175414368,
   unpack 52 1 350137656162392,
   unpack 48 1 254449077607227,
   unpack 48 1 59739262163610,
   unpack 46 1 65200556142598,
   unpack 44 1 3950632654778,
   unpack 41 1 2083562864652,
   unpack 37 1 973767948,
   unpack 38 1 25002208301,
   unpack 38 1 49817324358,
   unpack 39 1 516383938331,
   unpack 39 1 49110878806,
   unpack 38 1 273213259212,
   unpack 38 1 30480056900,
   unpack 38 1 267203870741,
   unpack 39 1 127538290538,
   unpack 39 1 434061459443,
   unpack 38 1 48352424517,
   unpack 36 1 12806201343,
   unpack 37 1 25267039672,
   unpack 39 1 530359018031,
   unpack 41 1 393408881558,
   unpack 42 1 3573631080748,
   unpack 43 1 1371564754560,
   unpack 45 1 26765214550335,
   unpack 71 1 471565219418670392572,
   unpack 66 1 69617104495178405502,
   unpack 62 1 724478997438210449,
   unpack 52 1 33622719688611,
   unpack 56 1 17039616985030793,
   unpack 52 1 4062502922868888,
   unpack 51 1 468579104769774,
   unpack 49 1 441085835447532,
   unpack 46 1 15423109121099,
   unpack 44 1 15987878136335,
   unpack 43 1 1302958882025,
   unpack 41 1 222312261489,
   unpack 41 1 1891230729815,
   unpack 40 1 245672303987,
   unpack 39 1 16711034476,
   unpack 38 1 269636906878,
   unpack 37 1 23069148948,
   unpack 38 1 27812951128,
   unpack 31 1 44037567,
   unpack 36 1 59775324223,
   unpack 39 1 537464057767,
   unpack 36 1 7534174672,
   unpack 42 1 959972333764,
   unpack 43 1 7323552754526,
   unpack 42 1 24546785793,
   unpack 44 1 13646748812053,
   unpack 40 1 59762926854,
   unpack 48 1 217143097559509,
   unpack 48 1 249609304620500,
   unpack 74 1 1982435133319570706512,
   unpack 69 1 568572803999262748905,
   unpack 65 1 3052489255055268884,
   unpack 59 1 571430602208172870,
   unpack 59 1 139643826653440469,
   unpack 56 1 62046910474660811,
   unpack 53 1 555033765160534,
   unpack 51 1 1884639339996404,
   unpack 48 1 46364519026149,
   unpack 47 1 112287278893172,
   unpack 47 1 30450418079354,
   unpack 48 1 212878699443061,
   unpack 47 1 1009052062286,
   unpack 47 1 131101111341943,
   unpack 47 1 12709578449885,
   unpack 47 1 131752242881459,
   unpack 47 1 6769817758451,
   unpack 47 1 133320373024963,
   unpack 47 1 10509957383461,
   unpack 47 1 131635802526812,
   unpack 47 1 6577175560316,
   unpack 47 1 130666352120054,
   unpack 47 1 16064223281374,
   unpack 47 1 128881433591305,
   unpack 46 1 8660243619863,
   unpack 45 1 29897645080018,
   unpack 48 1 231000070405495,
   unpack 50 1 26898335983930,
   unpack 50 1 232882706923158,
   unpack 55 1 7906350511971616]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 34 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 34 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 34 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 34 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 34 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 34 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 34 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 34 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 34 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 34 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 34 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 34 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 34 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 34 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 34 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 34 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 34 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 34 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 34 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 34 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 34 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 34 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 34 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 34 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 34 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 34 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 34 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 34 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 34 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 34 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 34 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 34 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s34

namespace FermionOffset.Pt30s35

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 101 1 2267650600228229401496703205376

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 95 1 8859066642113116128702151303,
   unpack 90 1 242607037641748846071271739,
   unpack 84 1 16259990200938675859342392,
   unpack 87 1 26593085353679249826025394,
   unpack 79 1 467984044525942599325011,
   unpack 76 1 16234760681576233968327,
   unpack 83 1 956086073264078155008270,
   unpack 78 1 230239372692447129259273,
   unpack 67 1 30898294691896973228,
   unpack 68 1 268141679584188689217,
   unpack 81 1 276379022572403326539324,
   unpack 74 1 4711097243287958837207,
   unpack 70 1 154378089027019047567,
   unpack 66 1 12321139452874884543,
   unpack 63 1 325524390326690680,
   unpack 76 1 6318225904811546830368,
   unpack 71 1 1844769791202316173127,
   unpack 64 1 2250076370053762441,
   unpack 62 1 3479891405947178322,
   unpack 60 1 212458826659696408,
   unpack 56 1 66420874578516883,
   unpack 75 1 779279611469725672340,
   unpack 69 1 66123970930581776870,
   unpack 65 1 6990296046640434571,
   unpack 60 1 100976211610228633,
   unpack 58 1 70130582981852283,
   unpack 53 1 926415958141190,
   unpack 49 1 67408658267811,
   unpack 70 1 260255386767012332266,
   unpack 65 1 29538986653773710583,
   unpack 59 1 558134861215954649,
   unpack 52 1 4070350347374353,
   unpack 53 1 990612559894764,
   unpack 50 1 197893046944496,
   unpack 47 1 12299424178664,
   unpack 41 1 223394052357,
   unpack 68 1 1464427876141759270,
   unpack 61 1 467301578861167375,
   unpack 55 1 8013684201255365,
   unpack 50 1 955946594499881,
   unpack 50 1 243263650800740,
   unpack 46 1 14934551265059,
   unpack 45 1 5366273956218,
   unpack 42 1 798093110692,
   unpack 41 1 332010459560,
   unpack 66 1 1422843311865015450,
   unpack 60 1 964108697370850011,
   unpack 54 1 14922944633036948,
   unpack 52 1 4028624891636909,
   unpack 49 1 447861760761587,
   unpack 47 1 107979225200875,
   unpack 37 1 107135775355,
   unpack 41 1 1806099200107,
   unpack 38 1 40905955500,
   unpack 38 1 220644239637,
   unpack 65 1 8337973405973983438,
   unpack 60 1 886807600283546637,
   unpack 54 1 3344585221645581,
   unpack 50 1 1122032983029970,
   unpack 45 1 1626911640250,
   unpack 46 1 59282383609992,
   unpack 43 1 978401356843,
   unpack 33 1 7321504108,
   unpack 39 1 106982916360,
   unpack 34 1 2980776819,
   unpack 35 1 6881453238,
   unpack 64 1 3930169673000266247,
   unpack 58 1 278109680698240536,
   unpack 54 1 3682893725861324,
   unpack 50 1 860505539065813,
   unpack 45 1 8258291394473,
   unpack 45 1 34913164344802,
   unpack 41 1 283507463516,
   unpack 39 1 471380859413,
   unpack 36 1 11686946965,
   unpack 35 1 26908402843,
   unpack 31 1 405758785,
   unpack 31 1 2036633874,
   unpack 63 1 2299918726423606166,
   unpack 58 1 236860114880215837,
   unpack 53 1 1979582124957156,
   unpack 48 1 234654857697743,
   unpack 46 1 12761727194914,
   unpack 44 1 15237952487462,
   unpack 41 1 513123392983,
   unpack 36 1 58612876912,
   unpack 36 1 6803777281,
   unpack 31 1 145037845,
   unpack 32 1 713582754,
   unpack 28 1 20112356,
   unpack 29 1 47157397,
   unpack 62 1 984158462340627623,
   unpack 57 1 121955358181987874,
   unpack 52 1 865569072495453,
   unpack 48 1 229360050000495,
   unpack 46 1 14829847415105,
   unpack 43 1 8251652977967,
   unpack 39 1 114861024206,
   unpack 37 1 124817255472,
   unpack 33 1 548113472,
   unpack 32 1 3630164073,
   unpack 29 1 427474110,
   unpack 29 1 425564608,
   unpack 25 1 28624685,
   unpack 27 1 109664271,
   unpack 62 1 1115658236693378114,
   unpack 56 1 54973858917591991,
   unpack 51 1 67929598857378,
   unpack 47 1 135991786905199,
   unpack 46 1 14523289495836,
   unpack 42 1 4208585029498,
   unpack 39 1 49941289552,
   unpack 36 1 51606677752,
   unpack 34 1 3394309418,
   unpack 30 1 229079808,
   unpack 29 1 85732257,
   unpack 27 1 22569054,
   unpack 27 1 30476861,
   unpack 23 1 698939,
   unpack 26 1 13328820,
   unpack 61 1 541003958405540674,
   unpack 55 1 27951280898738724,
   unpack 50 1 71365852515962,
   unpack 47 1 140503784009049,
   unpack 45 1 5065462156326,
   unpack 42 1 3731148955972,
   unpack 38 1 14804632480,
   unpack 36 1 55587120691,
   unpack 31 1 481586539,
   unpack 30 1 1061144585,
   unpack 29 1 428978806,
   unpack 28 1 204302764,
   unpack 26 1 58077259,
   unpack 26 1 55304190,
   unpack 20 1 64982,
   unpack 24 1 15019191,
   unpack 60 1 195222677758822173,
   unpack 54 1 14611770223643692,
   unpack 50 1 255709059558499,
   unpack 47 1 117141015590331,
   unpack 44 1 95768618963,
   unpack 41 1 1752196055062,
   unpack 38 1 23426174714,
   unpack 34 1 15206292414,
   unpack 32 1 243441865,
   unpack 29 1 57966908,
   unpack 28 1 59501583,
   unpack 25 1 3966379,
   unpack 25 1 6284121,
   unpack 24 1 14362932,
   unpack 25 1 8282246,
   unpack 20 1 936994,
   unpack 23 1 1268278,
   unpack 59 1 71987403010004740,
   unpack 53 1 6840786767039827,
   unpack 49 1 19526925766386,
   unpack 47 1 106858018350249,
   unpack 44 1 3875113937523,
   unpack 40 1 931167714453,
   unpack 37 1 20419102396,
   unpack 34 1 16182307830,
   unpack 29 1 125980527,
   unpack 29 1 452144703,
   unpack 26 1 61409492,
   unpack 26 1 65915140,
   unpack 23 1 6840888,
   unpack 25 1 30132832,
   unpack 21 1 15542,
   unpack 24 1 13546257,
   unpack 21 1 374879,
   unpack 23 1 7311617,
   unpack 59 1 107129861662753631,
   unpack 51 1 1764353523389805,
   unpack 49 1 39834471122890,
   unpack 46 1 58398313941178,
   unpack 43 1 801398579034,
   unpack 38 1 259929686718,
   unpack 37 1 28262845364,
   unpack 32 1 3537345242,
   unpack 31 1 312881688,
   unpack 27 1 20460353,
   unpack 27 1 12025557,
   unpack 25 1 27754700,
   unpack 25 1 7407792,
   unpack 24 1 13203009,
   unpack 24 1 2378964,
   unpack 22 1 3537123,
   unpack 23 1 1205313,
   unpack 20 1 1036960,
   unpack 23 1 1751176,
   unpack 58 1 40245503799920218,
   unpack 50 1 929643813539714,
   unpack 49 1 132239690140369,
   unpack 45 1 33731369557753,
   unpack 42 1 200888258829,
   unpack 38 1 240042623980,
   unpack 35 1 63305328,
   unpack 32 1 3539594359,
   unpack 28 1 62994018,
   unpack 27 1 111380684,
   unpack 27 1 26543783,
   unpack 26 1 66438086,
   unpack 24 1 3018404,
   unpack 25 1 25746896,
   unpack 23 1 182950,
   unpack 24 1 14579155,
   unpack 23 1 1562448,
   unpack 23 1 6851475,
   unpack 22 1 759935,
   unpack 22 1 3904440,
   unpack 58 1 52171276286911159,
   unpack 50 1 853019171600910,
   unpack 48 1 70049418369077,
   unpack 44 1 16689775070082,
   unpack 41 1 34067248533,
   unpack 37 1 106040418775,
   unpack 35 1 366966853,
   unpack 29 1 2777721,
   unpack 29 1 110624281,
   unpack 27 1 32741881,
   unpack 28 1 55828415,
   unpack 27 1 101401574,
   unpack 26 1 16385246,
   unpack 25 1 28724336,
   unpack 25 1 5894870,
   unpack 24 1 16624892,
   unpack 24 1 2694547,
   unpack 23 1 8385321,
   unpack 23 1 1184092,
   unpack 22 1 3274361,
   unpack 21 1 190819,
   unpack 57 1 8945477214321035,
   unpack 50 1 938841487473335,
   unpack 46 1 1928552486897,
   unpack 44 1 13481059848457,
   unpack 40 1 200816364305,
   unpack 37 1 120756053562,
   unpack 35 1 6638103126,
   unpack 32 1 3345716767,
   unpack 29 1 478144019,
   unpack 27 1 125303813,
   unpack 28 1 49165401,
   unpack 28 1 202832952,
   unpack 26 1 4086646,
   unpack 26 1 59980923,
   unpack 26 1 14906732,
   unpack 25 1 32137854,
   unpack 25 1 7635096,
   unpack 24 1 14883877,
   unpack 23 1 190842,
   unpack 23 1 7444475,
   unpack 21 1 361390,
   unpack 21 1 402159,
   unpack 58 1 71702614207404314,
   unpack 51 1 1929003081377633,
   unpack 47 1 35159076038749,
   unpack 44 1 13936283647062,
   unpack 39 1 18383492996,
   unpack 38 1 215448654471,
   unpack 35 1 1297232671,
   unpack 32 1 3739701177,
   unpack 26 1 51269923,
   unpack 27 1 102029824,
   unpack 29 1 103418294,
   unpack 28 1 246755133,
   unpack 27 1 300975,
   unpack 27 1 110221811,
   unpack 26 1 5255547,
   unpack 26 1 51913622,
   unpack 25 1 6225205,
   unpack 24 1 13181392,
   unpack 23 1 1711614,
   unpack 23 1 6452896,
   unpack 23 1 1313638,
   unpack 23 1 7914293,
   unpack 23 1 50928,
   unpack 57 1 4934544511061775,
   unpack 52 1 3650032302102705,
   unpack 47 1 12996810978290,
   unpack 44 1 14389566745068,
   unpack 40 1 101342511075,
   unpack 38 1 264913645363,
   unpack 36 1 9254846440,
   unpack 33 1 7244272535,
   unpack 29 1 102188148,
   unpack 27 1 101179342,
   unpack 29 1 62547479,
   unpack 29 1 448926409,
   unpack 28 1 7418816,
   unpack 28 1 210690961,
   unpack 27 1 15253889,
   unpack 27 1 104587397,
   unpack 26 1 10910411,
   unpack 25 1 27741352,
   unpack 24 1 3492892,
   unpack 23 1 7093946,
   unpack 23 1 313393,
   unpack 24 1 12963234,
   unpack 24 1 759705,
   unpack 26 1 55390784,
   unpack 58 1 53404188520072423,
   unpack 53 1 7044804007155327,
   unpack 48 1 27519785905485,
   unpack 44 1 15498496261815,
   unpack 41 1 231181934468,
   unpack 39 1 462389533402,
   unpack 36 1 2403694012,
   unpack 34 1 13478635558,
   unpack 31 1 419599095,
   unpack 27 1 118931693,
   unpack 29 1 78403422,
   unpack 29 1 484674031,
   unpack 29 1 88891740,
   unpack 28 1 242981555,
   unpack 28 1 63656974,
   unpack 27 1 117967206,
   unpack 26 1 1421648,
   unpack 25 1 28852259,
   unpack 23 1 6732964,
   unpack 25 1 8267303,
   unpack 25 1 29905370,
   unpack 25 1 2243874,
   unpack 26 1 52722074,
   unpack 25 1 2867648,
   unpack 27 1 13506187,
   unpack 59 1 89193493229490883,
   unpack 54 1 15804666765075868,
   unpack 49 1 17267990458026,
   unpack 45 1 30147970082605,
   unpack 43 1 2151883574479,
   unpack 40 1 825561002628,
   unpack 37 1 30437845966,
   unpack 35 1 30290113677,
   unpack 32 1 380023980,
   unpack 28 1 12493087,
   unpack 29 1 33657193,
   unpack 29 1 508860635,
   unpack 29 1 90927566,
   unpack 28 1 264906348,
   unpack 28 1 45904434,
   unpack 27 1 114018597,
   unpack 26 1 16168202,
   unpack 24 1 1909156,
   unpack 26 1 61134428,
   unpack 27 1 17816601,
   unpack 27 1 125215370,
   unpack 27 1 1363019,
   unpack 28 1 220465562,
   unpack 28 1 13474371,
   unpack 28 1 241683273,
   unpack 26 1 56629849,
   unpack 60 1 28773025929212485,
   unpack 56 1 54150568431912590,
   unpack 51 1 413905913335658,
   unpack 47 1 107174204768982,
   unpack 44 1 753706298043,
   unpack 41 1 1809407053011,
   unpack 39 1 129828584546,
   unpack 37 1 131296887489,
   unpack 33 1 738759955,
   unpack 30 1 66557849,
   unpack 30 1 23071193,
   unpack 29 1 454034286,
   unpack 26 1 3845785,
   unpack 28 1 216009748,
   unpack 29 1 105922432,
   unpack 28 1 222196048,
   unpack 27 1 25009789,
   unpack 27 1 128179714,
   unpack 26 1 9275640,
   unpack 25 1 5582077,
   unpack 21 1 1611710,
   unpack 27 1 116730614,
   unpack 27 1 22904431,
   unpack 28 1 18887197,
   unpack 31 1 1671006059,
   unpack 31 1 212394851,
   unpack 30 1 984742684,
   unpack 62 1 237663010199118008,
   unpack 58 1 225687591193986603,
   unpack 53 1 1368328404740742,
   unpack 48 1 260711049839478,
   unpack 47 1 34779804990449,
   unpack 44 1 14467070562716,
   unpack 42 1 690334068636,
   unpack 40 1 907759224974,
   unpack 35 1 40758501,
   unpack 33 1 7837685025,
   unpack 30 1 37046207,
   unpack 32 1 1004983862,
   unpack 29 1 109626993,
   unpack 31 1 2032508490,
   unpack 32 1 976115334,
   unpack 31 1 1759898807,
   unpack 30 1 124615379,
   unpack 31 1 1720564327,
   unpack 31 1 94403954,
   unpack 31 1 1927886505,
   unpack 29 1 10137831,
   unpack 30 1 929084221,
   unpack 31 1 10818824,
   unpack 32 1 3860973575,
   unpack 32 1 492235788,
   unpack 32 1 807949568,
   unpack 31 1 165570201,
   unpack 35 1 5904522489,
   unpack 65 1 883408362097790174,
   unpack 61 1 1851082090937472856,
   unpack 56 1 10081560863447874,
   unpack 51 1 2243790998088445,
   unpack 49 1 69682581026815,
   unpack 47 1 117563808790360,
   unpack 45 1 6240853736064,
   unpack 42 1 3565029923066,
   unpack 37 1 2182833587,
   unpack 36 1 51858279845,
   unpack 34 1 2290466528,
   unpack 34 1 4051313864,
   unpack 34 1 13098655860,
   unpack 32 1 262882764,
   unpack 33 1 2040392133,
   unpack 33 1 6622954417,
   unpack 32 1 3240783137,
   unpack 33 1 2111796648,
   unpack 30 1 52956268,
   unpack 33 1 6999174723,
   unpack 31 1 173993113,
   unpack 33 1 725730231,
   unpack 33 1 7933629221,
   unpack 31 1 1626062825,
   unpack 34 1 4040566795,
   unpack 36 1 52645951253,
   unpack 36 1 15485195461,
   unpack 40 1 942460780114,
   unpack 38 1 239841272557,
   unpack 68 1 1568499555017867374,
   unpack 64 1 14605702756882649259,
   unpack 59 1 75347482563226034,
   unpack 55 1 29090673127226139,
   unpack 52 1 838895156787025,
   unpack 50 1 870018069987087,
   unpack 47 1 8457053141483,
   unpack 44 1 14392130972865,
   unpack 40 1 156084695865,
   unpack 38 1 268131027991,
   unpack 39 1 124168618014,
   unpack 40 1 1034244931603,
   unpack 40 1 129253784685,
   unpack 40 1 855823938625,
   unpack 40 1 255269057506,
   unpack 40 1 883171825013,
   unpack 40 1 202230278032,
   unpack 40 1 881417653253,
   unpack 40 1 223432595791,
   unpack 40 1 895794079096,
   unpack 40 1 199939964170,
   unpack 40 1 832945131294,
   unpack 39 1 74470561442,
   unpack 39 1 523815322665,
   unpack 39 1 12750872262,
   unpack 39 1 489462111565,
   unpack 40 1 172981238213,
   unpack 41 1 210153374961,
   unpack 44 1 1405637558262,
   unpack 42 1 865847815089]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 35 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 35 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 35 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 35 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 35 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 35 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 35 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 35 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 35 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 35 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 35 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 35 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 35 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 35 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 35 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 35 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 35 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 35 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 35 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 35 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 35 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 35 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 35 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 35 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 35 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 35 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 35 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 35 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 35 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 35 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 35 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 35 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s35

namespace FermionOffset.Pt30s36

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 101 1 2267650600228229401496703205376

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 95 1 8847212297948294701751917160,
   unpack 90 1 252374003322725852215840790,
   unpack 84 1 14887508028865753497494143,
   unpack 87 1 23058742859576488213853657,
   unpack 78 1 279979710544899550187430,
   unpack 76 1 11675330207978012464776,
   unpack 83 1 1015854029642174036433540,
   unpack 77 1 149374963037109202476748,
   unpack 70 1 280731389915321809610,
   unpack 68 1 267055961049704007137,
   unpack 81 1 277176131731147164034685,
   unpack 74 1 4707935177270594243426,
   unpack 70 1 68753923883362764658,
   unpack 66 1 13287437620098841086,
   unpack 63 1 661409582311447392,
   unpack 76 1 14292213222441732940887,
   unpack 71 1 2048429181156935968418,
   unpack 64 1 2295984701715712694,
   unpack 60 1 956605559261649052,
   unpack 60 1 262878339185362992,
   unpack 55 1 30791000979187741,
   unpack 75 1 2502621676464694907647,
   unpack 69 1 130467641988596273264,
   unpack 64 1 863082694634808487,
   unpack 60 1 174735451878789858,
   unpack 57 1 14252463496491458,
   unpack 53 1 1369983429445947,
   unpack 50 1 268194850153359,
   unpack 70 1 256591408491758666445,
   unpack 64 1 16490644621217868027,
   unpack 59 1 507459035936679782,
   unpack 54 1 17253091657571118,
   unpack 52 1 514791813347551,
   unpack 48 1 58805139727275,
   unpack 46 1 11798257391065,
   unpack 43 1 7692293994787,
   unpack 68 1 15384600118630475444,
   unpack 59 1 41166232670595221,
   unpack 54 1 2604080351325690,
   unpack 45 1 6302226321731,
   unpack 50 1 251743495092223,
   unpack 45 1 5255093179049,
   unpack 45 1 6414782307832,
   unpack 41 1 542461076301,
   unpack 41 1 399404761386,
   unpack 67 1 35136625444759575981,
   unpack 60 1 1109716089465304751,
   unpack 53 1 7654268732639597,
   unpack 52 1 3443339196980938,
   unpack 48 1 262435329161779,
   unpack 47 1 116353900248827,
   unpack 41 1 1677235668911,
   unpack 42 1 3401551990887,
   unpack 37 1 1057962028,
   unpack 37 1 130704245357,
   unpack 64 1 1061391323384832734,
   unpack 59 1 500044857073247514,
   unpack 54 1 2948963857147704,
   unpack 49 1 463620859227323,
   unpack 47 1 10660367281850,
   unpack 46 1 55465408405316,
   unpack 43 1 1311416473861,
   unpack 39 1 497600714575,
   unpack 38 1 30629318300,
   unpack 32 1 248039593,
   unpack 34 1 3568433957,
   unpack 63 1 1040870490895998580,
   unpack 58 1 230697153862316961,
   unpack 52 1 608065706133789,
   unpack 49 1 501588276404431,
   unpack 46 1 9604800383924,
   unpack 45 1 29173564543240,
   unpack 42 1 1017825159499,
   unpack 39 1 470246030176,
   unpack 35 1 4820939652,
   unpack 34 1 15184535890,
   unpack 28 1 53959129,
   unpack 31 1 1771356226,
   unpack 62 1 183549209860216973,
   unpack 57 1 130419822965342291,
   unpack 51 1 451683486690236,
   unpack 48 1 233044524057288,
   unpack 46 1 12511784382637,
   unpack 43 1 8147314132522,
   unpack 41 1 448258242950,
   unpack 37 1 113903326959,
   unpack 35 1 1981684846,
   unpack 27 1 14541007,
   unpack 32 1 1069356823,
   unpack 30 1 226038235,
   unpack 29 1 70020200,
   unpack 61 1 57334419259604873,
   unpack 56 1 67478234149102950,
   unpack 51 1 389283825098651,
   unpack 48 1 241972961241748,
   unpack 45 1 2085879139945,
   unpack 43 1 7168807717269,
   unpack 39 1 90711347551,
   unpack 37 1 118821174473,
   unpack 32 1 148224693,
   unpack 32 1 3510431733,
   unpack 29 1 460085537,
   unpack 28 1 251099260,
   unpack 26 1 63646719,
   unpack 27 1 118548849,
   unpack 61 1 146116994729035290,
   unpack 55 1 29544381976060201,
   unpack 51 1 366730919994937,
   unpack 47 1 134721605366761,
   unpack 45 1 1519068778154,
   unpack 42 1 3856698250743,
   unpack 39 1 69509577298,
   unpack 36 1 53125747764,
   unpack 33 1 536767291,
   unpack 30 1 187002777,
   unpack 29 1 13547808,
   unpack 27 1 19420789,
   unpack 26 1 1973287,
   unpack 24 1 14696994,
   unpack 25 1 1795405,
   unpack 60 1 132587633876650079,
   unpack 54 1 15322001055484347,
   unpack 50 1 270060765785575,
   unpack 47 1 133524718318839,
   unpack 45 1 8418894525803,
   unpack 42 1 3581352805605,
   unpack 38 1 27587244679,
   unpack 36 1 55215512789,
   unpack 29 1 508481796,
   unpack 30 1 1038260046,
   unpack 27 1 130032124,
   unpack 27 1 126422317,
   unpack 25 1 30757397,
   unpack 26 1 55239442,
   unpack 22 1 435271,
   unpack 24 1 14719537,
   unpack 60 1 279577438127997796,
   unpack 53 1 8086667109839828,
   unpack 49 1 82372006633736,
   unpack 47 1 111317236462651,
   unpack 44 1 2180944335294,
   unpack 41 1 1722719933169,
   unpack 38 1 25815772665,
   unpack 34 1 14646578812,
   unpack 32 1 910779366,
   unpack 28 1 12427244,
   unpack 28 1 13100108,
   unpack 25 1 7958938,
   unpack 25 1 1547911,
   unpack 23 1 8102198,
   unpack 25 1 7947718,
   unpack 21 1 368254,
   unpack 23 1 639932,
   unpack 59 1 125013538571593891,
   unpack 52 1 3664055518916770,
   unpack 49 1 59181773604475,
   unpack 46 1 66438163914857,
   unpack 43 1 329258452775,
   unpack 40 1 928778018202,
   unpack 37 1 15694444154,
   unpack 34 1 14816564425,
   unpack 28 1 219536034,
   unpack 29 1 407019415,
   unpack 26 1 6965831,
   unpack 27 1 102218539,
   unpack 22 1 697638,
   unpack 25 1 29271312,
   unpack 22 1 495928,
   unpack 23 1 7890407,
   unpack 20 1 225439,
   unpack 22 1 3932618,
   unpack 59 1 125594845822691047,
   unpack 48 1 278839636394929,
   unpack 49 1 58545529490755,
   unpack 46 1 55247530398029,
   unpack 43 1 1214544446058,
   unpack 39 1 419826047168,
   unpack 37 1 30066865338,
   unpack 31 1 1732030042,
   unpack 30 1 103925555,
   unpack 27 1 28625191,
   unpack 28 1 41135567,
   unpack 25 1 32438695,
   unpack 25 1 921322,
   unpack 24 1 14526007,
   unpack 24 1 1835994,
   unpack 23 1 6322903,
   unpack 23 1 1992458,
   unpack 21 1 1573713,
   unpack 22 1 725228,
   unpack 58 1 39218933673370098,
   unpack 47 1 25122531518130,
   unpack 48 1 13753994994006,
   unpack 45 1 31606778962354,
   unpack 42 1 492608867855,
   unpack 39 1 412630527747,
   unpack 35 1 6644148033,
   unpack 32 1 3224004915,
   unpack 27 1 122690908,
   unpack 28 1 240469795,
   unpack 27 1 25725182,
   unpack 27 1 108158257,
   unpack 24 1 658551,
   unpack 25 1 26196719,
   unpack 24 1 3055977,
   unpack 24 1 13497279,
   unpack 22 1 98427,
   unpack 22 1 4043774,
   unpack 20 1 13432,
   unpack 21 1 1965518,
   unpack 58 1 55606057629792662,
   unpack 48 1 236994889365526,
   unpack 47 1 27764079439734,
   unpack 44 1 16610294706687,
   unpack 41 1 378127857117,
   unpack 38 1 225496153168,
   unpack 34 1 1403904125,
   unpack 28 1 54082604,
   unpack 29 1 14663360,
   unpack 26 1 2853292,
   unpack 28 1 44031257,
   unpack 26 1 55853634,
   unpack 25 1 1183777,
   unpack 24 1 14763470,
   unpack 24 1 192363,
   unpack 24 1 12859527,
   unpack 23 1 754704,
   unpack 23 1 6468180,
   unpack 22 1 161959,
   unpack 20 1 1007005,
   unpack 20 1 789588,
   unpack 57 1 15127423321308608,
   unpack 50 1 937781856564079,
   unpack 45 1 2957672380579,
   unpack 43 1 8778718236857,
   unpack 39 1 84967048927,
   unpack 38 1 224823908425,
   unpack 34 1 3019871452,
   unpack 32 1 3246796714,
   unpack 28 1 249352551,
   unpack 27 1 107019102,
   unpack 27 1 4763163,
   unpack 27 1 109423588,
   unpack 25 1 2889116,
   unpack 25 1 26344885,
   unpack 24 1 1019870,
   unpack 24 1 13777630,
   unpack 23 1 1506726,
   unpack 22 1 3988587,
   unpack 22 1 870511,
   unpack 22 1 3726498,
   unpack 19 1 10631,
   unpack 21 1 129772,
   unpack 57 1 22761131866480999,
   unpack 51 1 1766946417294029,
   unpack 46 1 9818807074831,
   unpack 43 1 7967024713951,
   unpack 40 1 239993800267,
   unpack 38 1 245306103076,
   unpack 35 1 4517405021,
   unpack 32 1 3487529476,
   unpack 25 1 4332023,
   unpack 26 1 61364004,
   unpack 28 1 11996958,
   unpack 28 1 209777269,
   unpack 27 1 27613332,
   unpack 26 1 54441328,
   unpack 25 1 4560900,
   unpack 24 1 13781239,
   unpack 23 1 2087876,
   unpack 20 1 160148,
   unpack 19 1 429238,
   unpack 20 1 872186,
   unpack 23 1 1516339,
   unpack 23 1 7570490,
   unpack 21 1 27642,
   unpack 57 1 17368873685390551,
   unpack 51 1 1991136213497257,
   unpack 47 1 19282628206997,
   unpack 44 1 13530606611901,
   unpack 41 1 254814956710,
   unpack 39 1 469666182212,
   unpack 36 1 8592583648,
   unpack 33 1 6648789120,
   unpack 28 1 266700290,
   unpack 26 1 58069695,
   unpack 29 1 103744209,
   unpack 28 1 253217171,
   unpack 27 1 2060287,
   unpack 27 1 108287414,
   unpack 26 1 10418713,
   unpack 25 1 27825236,
   unpack 24 1 4142382,
   unpack 21 1 365457,
   unpack 23 1 7068474,
   unpack 23 1 677709,
   unpack 22 1 3503055,
   unpack 22 1 3496209,
   unpack 24 1 1973173,
   unpack 24 1 12709982,
   unpack 58 1 58920072606940256,
   unpack 52 1 4105899180831345,
   unpack 48 1 32651381520040,
   unpack 45 1 27514006297560,
   unpack 42 1 210441345864,
   unpack 40 1 914121713151,
   unpack 37 1 25632647849,
   unpack 33 1 8187769757,
   unpack 28 1 6810160,
   unpack 26 1 5360452,
   unpack 28 1 21116337,
   unpack 28 1 247590312,
   unpack 28 1 48744230,
   unpack 27 1 119021041,
   unpack 26 1 6341157,
   unpack 25 1 30456634,
   unpack 24 1 1456717,
   unpack 19 1 427227,
   unpack 24 1 15822764,
   unpack 25 1 5709216,
   unpack 24 1 16662060,
   unpack 25 1 7837335,
   unpack 25 1 32169874,
   unpack 22 1 1018542,
   unpack 26 1 13053380,
   unpack 59 1 114153848454350022,
   unpack 54 1 14612728333330125,
   unpack 49 1 22788636962129,
   unpack 46 1 60290978138289,
   unpack 44 1 4004746582766,
   unpack 41 1 1840090173426,
   unpack 38 1 46034506156,
   unpack 35 1 29733237706,
   unpack 31 1 285840012,
   unpack 26 1 62743353,
   unpack 24 1 16704962,
   unpack 21 1 2046370,
   unpack 28 1 66384402,
   unpack 27 1 113610418,
   unpack 26 1 7887546,
   unpack 25 1 26588653,
   unpack 22 1 3420709,
   unpack 23 1 8209914,
   unpack 22 1 3286793,
   unpack 25 1 6689398,
   unpack 24 1 15537669,
   unpack 22 1 4127238,
   unpack 24 1 12876716,
   unpack 27 1 25199731,
   unpack 23 1 1990285,
   unpack 29 1 406974754,
   unpack 60 1 47650319729194275,
   unpack 55 1 33269364482635475,
   unpack 51 1 301289773041207,
   unpack 48 1 216962880248931,
   unpack 45 1 3821729604056,
   unpack 42 1 4375731674667,
   unpack 40 1 193174470816,
   unpack 37 1 127080237881,
   unpack 33 1 1348733885,
   unpack 31 1 1648473853,
   unpack 29 1 39945596,
   unpack 29 1 62207550,
   unpack 28 1 218757065,
   unpack 28 1 219863127,
   unpack 29 1 127592367,
   unpack 27 1 122036877,
   unpack 21 1 1820854,
   unpack 27 1 112872905,
   unpack 28 1 52133609,
   unpack 27 1 121178143,
   unpack 22 1 3806954,
   unpack 26 1 56142727,
   unpack 29 1 130098524,
   unpack 29 1 463906737,
   unpack 29 1 431091121,
   unpack 31 1 369037866,
   unpack 32 1 4078207948,
   unpack 63 1 2095608636786270676,
   unpack 58 1 220748743062272825,
   unpack 53 1 189820424946121,
   unpack 50 1 890987085567676,
   unpack 47 1 17654386539798,
   unpack 45 1 26708957155166,
   unpack 42 1 458508842763,
   unpack 39 1 508041881268,
   unpack 35 1 5856398541,
   unpack 31 1 1633257878,
   unpack 32 1 782528689,
   unpack 30 1 263223047,
   unpack 31 1 1675232164,
   unpack 29 1 460445179,
   unpack 31 1 417131428,
   unpack 30 1 876923077,
   unpack 24 1 1466374,
   unpack 28 1 259095010,
   unpack 30 1 102394267,
   unpack 30 1 968264360,
   unpack 27 1 123696678,
   unpack 29 1 132857674,
   unpack 31 1 516967606,
   unpack 32 1 3477508575,
   unpack 31 1 7481191,
   unpack 33 1 969628240,
   unpack 35 1 26986310521,
   unpack 37 1 29170337128,
   unpack 66 1 18015511894453340662,
   unpack 61 1 1778220862436517872,
   unpack 56 1 6057103715891449,
   unpack 52 1 4248334780495016,
   unpack 49 1 36407429313559,
   unpack 47 1 113843039266913,
   unpack 44 1 756751874508,
   unpack 41 1 1846418752010,
   unpack 37 1 30703155091,
   unpack 34 1 17139033752,
   unpack 31 1 262730055,
   unpack 33 1 7263598234,
   unpack 33 1 8161627357,
   unpack 33 1 2072769796,
   unpack 32 1 512831547,
   unpack 32 1 4024415689,
   unpack 31 1 1624754622,
   unpack 32 1 476114251,
   unpack 28 1 31908975,
   unpack 33 1 6454757515,
   unpack 32 1 1069423977,
   unpack 33 1 2060868411,
   unpack 34 1 13320532471,
   unpack 34 1 4282939962,
   unpack 35 1 6260686719,
   unpack 38 1 220021031465,
   unpack 39 1 48427006026,
   unpack 40 1 1081888661234,
   unpack 42 1 907318785032,
   unpack 68 1 25044272897255018645,
   unpack 63 1 8991267877907658861,
   unpack 59 1 97041569315655914,
   unpack 55 1 30161376260571500,
   unpack 52 1 1037103709353279,
   unpack 49 1 499458990479273,
   unpack 47 1 34072072777456,
   unpack 43 1 7560932442525,
   unpack 40 1 266826722360,
   unpack 38 1 237013118281,
   unpack 38 1 10574671358,
   unpack 39 1 546669559774,
   unpack 39 1 27768075171,
   unpack 39 1 441441520510,
   unpack 39 1 116480781973,
   unpack 39 1 457805543341,
   unpack 39 1 87475988534,
   unpack 39 1 453910549571,
   unpack 39 1 94434272348,
   unpack 39 1 468117422581,
   unpack 39 1 86899861976,
   unpack 39 1 418622592713,
   unpack 38 1 34860917953,
   unpack 38 1 260718777260,
   unpack 38 1 39768360080,
   unpack 38 1 16093818745,
   unpack 39 1 528399392716,
   unpack 42 1 940183185516,
   unpack 44 1 14099921263501,
   unpack 46 1 4520888353882]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 36 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 36 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 36 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 36 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 36 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 36 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 36 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 36 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 36 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 36 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 36 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 36 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 36 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 36 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 36 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 36 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 36 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 36 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 36 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 36 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 36 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 36 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 36 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 36 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 36 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 36 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 36 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 36 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 36 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 36 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 36 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 36 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s36

namespace FermionOffset.Pt30s37

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 108 1 262259276829213363391578010288128

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 101 1 142886121788652225775898456683,
   unpack 96 1 1246904766542571190724005337,
   unpack 90 1 1124901299902272508818911328,
   unpack 94 1 4299293463487984870520440071,
   unpack 83 1 9038291895666455798510606,
   unpack 83 1 1754065161270572626932737,
   unpack 90 1 298138710576556573943564381,
   unpack 84 1 16688993341603960353469062,
   unpack 76 1 17798818851669614645628,
   unpack 75 1 29023076102274958252822,
   unpack 88 1 63114140799129917168182177,
   unpack 80 1 182759481378391922776184,
   unpack 77 1 17110966529971841473499,
   unpack 72 1 151070566300699478381,
   unpack 70 1 250740595239544566664,
   unpack 82 1 6694789526541501091457,
   unpack 78 1 239760613361592033427816,
   unpack 71 1 223391883267809015740,
   unpack 67 1 10701066661400887558,
   unpack 66 1 12295050790802675972,
   unpack 60 1 1053129514030047350,
   unpack 82 1 1003518512856798038530726,
   unpack 75 1 8823933337348136660826,
   unpack 70 1 42112731084049324434,
   unpack 66 1 3974991262663778087,
   unpack 63 1 331689594435087805,
   unpack 60 1 282495961873800884,
   unpack 56 1 5204299482784450,
   unpack 76 1 4535806658907243203047,
   unpack 70 1 1086896745188334656715,
   unpack 65 1 36446473079155415730,
   unpack 61 1 2243249178556132566,
   unpack 57 1 21487913376257675,
   unpack 54 1 17912791359685921,
   unpack 51 1 230062992038089,
   unpack 51 1 1790864145296245,
   unpack 75 1 4105365424502219423554,
   unpack 65 1 801828833950874817,
   unpack 64 1 2841588675025629942,
   unpack 60 1 159551976937282239,
   unpack 57 1 24986705514535677,
   unpack 51 1 1897293125044343,
   unpack 51 1 345672185416358,
   unpack 48 1 238724210147096,
   unpack 47 1 22019338685256,
   unpack 73 1 1334924680405611483655,
   unpack 67 1 137562892440959162651,
   unpack 60 1 166659761996332336,
   unpack 57 1 113132568657245837,
   unpack 54 1 15452547812169520,
   unpack 54 1 13712066318998348,
   unpack 46 1 56492094056387,
   unpack 48 1 266970073477699,
   unpack 44 1 1912353281543,
   unpack 43 1 6957504951311,
   unpack 71 1 279972448302633023614,
   unpack 66 1 58234286927937011746,
   unpack 60 1 1805477190668431,
   unpack 56 1 14556177771056451,
   unpack 54 1 769989864748284,
   unpack 52 1 3791899283043329,
   unpack 49 1 55441273239641,
   unpack 46 1 68097883203271,
   unpack 44 1 2515972088008,
   unpack 38 1 45673842351,
   unpack 39 1 98900731462,
   unpack 70 1 211580104031541442371,
   unpack 65 1 28584206992881587908,
   unpack 55 1 31582419929855714,
   unpack 55 1 29744576280744515,
   unpack 53 1 979213792173376,
   unpack 51 1 1942152659661510,
   unpack 48 1 31311579466563,
   unpack 46 1 54857439223874,
   unpack 40 1 132803081630,
   unpack 40 1 1033961295470,
   unpack 37 1 115773739446,
   unpack 37 1 120731532650,
   unpack 69 1 79512339571239109598,
   unpack 64 1 14399599056152040199,
   unpack 55 1 3746676525212547,
   unpack 54 1 16339213991554035,
   unpack 52 1 23731483862235,
   unpack 49 1 534161712062787,
   unpack 47 1 9462690945495,
   unpack 44 1 14420295227487,
   unpack 41 1 66121387613,
   unpack 37 1 22995936549,
   unpack 38 1 59986419296,
   unpack 36 1 12409378459,
   unpack 36 1 15648626550,
   unpack 68 1 58596481132008246545,
   unpack 62 1 4477593868575643794,
   unpack 57 1 30569255238966459,
   unpack 54 1 17756224339477076,
   unpack 52 1 967940533612522,
   unpack 49 1 491569528371908,
   unpack 46 1 14269275316092,
   unpack 44 1 13931922468575,
   unpack 37 1 11728318157,
   unpack 38 1 247333013440,
   unpack 33 1 8020196778,
   unpack 34 1 15383923848,
   unpack 32 1 855867321,
   unpack 33 1 8219322670,
   unpack 68 1 58767300819095896379,
   unpack 60 1 1121452296564150829,
   unpack 57 1 15244589721130200,
   unpack 54 1 14340726077557388,
   unpack 52 1 1074345348455087,
   unpack 48 1 262251573514092,
   unpack 46 1 16419020063715,
   unpack 42 1 3811732225306,
   unpack 39 1 9859455989,
   unpack 35 1 1522946777,
   unpack 36 1 10743888055,
   unpack 33 1 2060576782,
   unpack 33 1 7153687,
   unpack 31 1 1916359697,
   unpack 32 1 951287998,
   unpack 67 1 35576812982969115017,
   unpack 59 1 570071284218369920,
   unpack 56 1 8254043608833247,
   unpack 54 1 14851655666888925,
   unpack 51 1 435872940551282,
   unpack 48 1 268151033202548,
   unpack 45 1 6110425445196,
   unpack 42 1 4051126356314,
   unpack 37 1 110715016923,
   unpack 37 1 115724417116,
   unpack 33 1 7021565965,
   unpack 34 1 16344342383,
   unpack 29 1 513534647,
   unpack 32 1 4259260386,
   unpack 29 1 59651825,
   unpack 30 1 1000830274,
   unpack 66 1 10840704940952336366,
   unpack 59 1 472225865378064647,
   unpack 56 1 13727662685101766,
   unpack 53 1 7926071503771242,
   unpack 50 1 104532465563434,
   unpack 47 1 127658224251645,
   unpack 45 1 7775038668258,
   unpack 40 1 972057639998,
   unpack 38 1 46121699813,
   unpack 34 1 2566252569,
   unpack 35 1 3157548474,
   unpack 30 1 922502997,
   unpack 33 1 1724965197,
   unpack 30 1 1041589941,
   unpack 31 1 315883324,
   unpack 27 1 128726692,
   unpack 29 1 88914134,
   unpack 65 1 4098673168766566996,
   unpack 58 1 248581214331716216,
   unpack 56 1 16498910998798406,
   unpack 53 1 7081920730198725,
   unpack 50 1 268834037971747,
   unpack 47 1 109487835582471,
   unpack 44 1 3895551164667,
   unpack 40 1 1088956676094,
   unpack 36 1 55255439928,
   unpack 36 1 56843005869,
   unpack 33 1 1089750239,
   unpack 34 1 12901690652,
   unpack 31 1 202360855,
   unpack 32 1 3279212994,
   unpack 30 1 262170040,
   unpack 30 1 821927044,
   unpack 21 1 391469,
   unpack 28 1 248126220,
   unpack 65 1 6488094858379750948,
   unpack 57 1 122289833344975863,
   unpack 55 1 1340859240537779,
   unpack 52 1 4016756709327354,
   unpack 49 1 34268073996118,
   unpack 46 1 54982061686886,
   unpack 43 1 1000496062014,
   unpack 37 1 115402233240,
   unpack 37 1 28448370687,
   unpack 32 1 3391862182,
   unpack 35 1 8512314596,
   unpack 32 1 4054777104,
   unpack 32 1 387934429,
   unpack 31 1 1631333955,
   unpack 30 1 24436076,
   unpack 29 1 437250360,
   unpack 28 1 44979106,
   unpack 24 1 15930790,
   unpack 27 1 1455961,
   unpack 64 1 2694636203916778966,
   unpack 57 1 114048298820165114,
   unpack 55 1 8755012253949871,
   unpack 52 1 3509015981784279,
   unpack 48 1 1097446662629,
   unpack 45 1 34071372645975,
   unpack 41 1 131780178989,
   unpack 38 1 250621241021,
   unpack 35 1 27189543526,
   unpack 35 1 30397745825,
   unpack 33 1 1363421128,
   unpack 33 1 7534283413,
   unpack 31 1 519770651,
   unpack 31 1 1640120165,
   unpack 30 1 208851338,
   unpack 30 1 806641148,
   unpack 28 1 54279122,
   unpack 28 1 239713311,
   unpack 23 1 2009793,
   unpack 26 1 61139893,
   unpack 64 1 4389587073120670306,
   unpack 57 1 111148416315847121,
   unpack 54 1 4495661957649558,
   unpack 51 1 1747747107634915,
   unpack 48 1 67641148078597,
   unpack 44 1 17417082739112,
   unpack 41 1 459044492990,
   unpack 34 1 1923318999,
   unpack 35 1 2871269340,
   unpack 33 1 8235520588,
   unpack 34 1 2571126089,
   unpack 32 1 4027599760,
   unpack 31 1 356478591,
   unpack 29 1 514861807,
   unpack 30 1 218966625,
   unpack 29 1 424140116,
   unpack 28 1 19501566,
   unpack 27 1 130371244,
   unpack 27 1 4299311,
   unpack 23 1 6855842,
   unpack 26 1 65938240,
   unpack 63 1 1324374765353288965,
   unpack 57 1 115866700309588818,
   unpack 53 1 1459041240919942,
   unpack 50 1 854345680624160,
   unpack 46 1 3038136908506,
   unpack 44 1 14006698167181,
   unpack 40 1 141366653604,
   unpack 38 1 206941314143,
   unpack 31 1 365013434,
   unpack 34 1 15621531203,
   unpack 34 1 3276369728,
   unpack 33 1 7338428637,
   unpack 31 1 191022171,
   unpack 30 1 1042469506,
   unpack 29 1 56776619,
   unpack 28 1 264919646,
   unpack 26 1 12642101,
   unpack 26 1 58275132,
   unpack 26 1 16305660,
   unpack 27 1 113108925,
   unpack 27 1 26735596,
   unpack 25 1 2171782,
   unpack 63 1 942420897982448332,
   unpack 57 1 128757547239503429,
   unpack 53 1 1391921363878851,
   unpack 49 1 519103037537608,
   unpack 46 1 3727023193972,
   unpack 44 1 14650107146838,
   unpack 41 1 311068126368,
   unpack 38 1 258652731036,
   unpack 33 1 1080190745,
   unpack 34 1 14801663574,
   unpack 34 1 329092014,
   unpack 34 1 13546538182,
   unpack 33 1 1833549685,
   unpack 32 1 3301197590,
   unpack 30 1 11711990,
   unpack 29 1 451636547,
   unpack 26 1 53192730,
   unpack 28 1 39686738,
   unpack 28 1 226637505,
   unpack 25 1 3337306,
   unpack 28 1 34401702,
   unpack 29 1 446487291,
   unpack 29 1 127273830,
   unpack 63 1 265328052733277595,
   unpack 58 1 233889537279779097,
   unpack 53 1 265044160625230,
   unpack 50 1 946704588234593,
   unpack 47 1 12928367819167,
   unpack 45 1 29186881911137,
   unpack 42 1 723163272438,
   unpack 39 1 497863020795,
   unpack 35 1 30229851443,
   unpack 30 1 996678130,
   unpack 34 1 92724244,
   unpack 34 1 14493494166,
   unpack 33 1 1507486090,
   unpack 32 1 3712686421,
   unpack 31 1 212985729,
   unpack 30 1 976058361,
   unpack 28 1 29279697,
   unpack 27 1 18215100,
   unpack 28 1 267321245,
   unpack 29 1 86846762,
   unpack 28 1 241289361,
   unpack 27 1 21424895,
   unpack 29 1 86046783,
   unpack 30 1 978367746,
   unpack 64 1 1951044426635251481,
   unpack 59 1 473855772587102860,
   unpack 54 1 325742668293141,
   unpack 51 1 1980174327109531,
   unpack 49 1 136972077674828,
   unpack 46 1 59627361441510,
   unpack 43 1 1735791605114,
   unpack 40 1 927591624684,
   unpack 33 1 7215313527,
   unpack 32 1 434179354,
   unpack 33 1 420370818,
   unpack 33 1 6778346448,
   unpack 32 1 126672754,
   unpack 32 1 3690173590,
   unpack 31 1 207136876,
   unpack 30 1 910092901,
   unpack 29 1 118859161,
   unpack 29 1 427456230,
   unpack 27 1 22329514,
   unpack 29 1 69168186,
   unpack 29 1 523374773,
   unpack 30 1 250099826,
   unpack 31 1 1617577827,
   unpack 30 1 70992674,
   unpack 29 1 125544467,
   unpack 65 1 853946524430045525,
   unpack 60 1 1049329963695748010,
   unpack 56 1 11869296736255691,
   unpack 53 1 7196628883333970,
   unpack 50 1 78658213887729,
   unpack 47 1 138078915399792,
   unpack 44 1 1414668508668,
   unpack 41 1 2022683261011,
   unpack 38 1 47885244819,
   unpack 37 1 109277068125,
   unpack 30 1 101300553,
   unpack 34 1 1463687682,
   unpack 32 1 166261922,
   unpack 34 1 13550401505,
   unpack 33 1 1405929344,
   unpack 32 1 3664597959,
   unpack 32 1 1037932993,
   unpack 32 1 3929223096,
   unpack 32 1 393283721,
   unpack 32 1 3240338071,
   unpack 31 1 67849390,
   unpack 32 1 3692924968,
   unpack 32 1 904134947,
   unpack 31 1 336428589,
   unpack 32 1 8839798,
   unpack 34 1 14382476430,
   unpack 67 1 20914526720331391313,
   unpack 62 1 3926246123314813587,
   unpack 58 1 57162922590695955,
   unpack 55 1 27661542543157475,
   unpack 52 1 685104283973641,
   unpack 49 1 492184478563557,
   unpack 46 1 10891263464815,
   unpack 43 1 7145235510413,
   unpack 39 1 70030914473,
   unpack 38 1 215568928412,
   unpack 35 1 2093252893,
   unpack 35 1 1051953627,
   unpack 34 1 16607846881,
   unpack 34 1 16847560756,
   unpack 35 1 7313978478,
   unpack 33 1 8245239307,
   unpack 29 1 47210007,
   unpack 33 1 7567036541,
   unpack 34 1 1978880172,
   unpack 33 1 8233297473,
   unpack 30 1 168905893,
   unpack 32 1 4119274961,
   unpack 34 1 1771987218,
   unpack 35 1 28054434736,
   unpack 33 1 1422524264,
   unpack 35 1 8418205998,
   unpack 38 1 264087253650,
   unpack 69 1 50128022564881834016,
   unpack 64 1 18135653309056732961,
   unpack 60 1 145108503829622583,
   unpack 56 1 71449808785809083,
   unpack 54 1 3925920649425409,
   unpack 51 1 1846196961251946,
   unpack 48 1 51758167961852,
   unpack 44 1 15967952229810,
   unpack 39 1 96550169320,
   unpack 38 1 43644132889,
   unpack 38 1 64480158476,
   unpack 37 1 132374245523,
   unpack 37 1 123958604607,
   unpack 34 1 2152051127,
   unpack 36 1 6508839295,
   unpack 36 1 52870595950,
   unpack 34 1 16380959959,
   unpack 30 1 11431422,
   unpack 35 1 676421880,
   unpack 35 1 33695400407,
   unpack 34 1 14403762524,
   unpack 35 1 3569747310,
   unpack 36 1 15729545761,
   unpack 37 1 129944321684,
   unpack 36 1 5776019897,
   unpack 39 1 77529073563,
   unpack 40 1 895169599746,
   unpack 40 1 246734352880,
   unpack 72 1 78331521332051589698,
   unpack 67 1 127790031387473860312,
   unpack 63 1 2098101328317744015,
   unpack 59 1 435012617262036599,
   unpack 56 1 17030776692353114,
   unpack 53 1 7333160459161503,
   unpack 50 1 212756309882907,
   unpack 46 1 55139422652824,
   unpack 42 1 1044514928623,
   unpack 38 1 55326372813,
   unpack 38 1 22570076207,
   unpack 40 1 897236075830,
   unpack 38 1 268946020169,
   unpack 38 1 24209130071,
   unpack 37 1 22902742165,
   unpack 38 1 256582904755,
   unpack 34 1 12922977747,
   unpack 37 1 24769297610,
   unpack 33 1 6960960729,
   unpack 38 1 239572033570,
   unpack 37 1 8784695993,
   unpack 37 1 6526286237,
   unpack 38 1 240768696105,
   unpack 39 1 76650123235,
   unpack 39 1 5740832802,
   unpack 43 1 6867548427523,
   unpack 44 1 385372650594,
   unpack 46 1 55156635563034,
   unpack 45 1 2730768001650,
   unpack 75 1 2886090217504431085057,
   unpack 69 1 585131954294629469751,
   unpack 65 1 4801103414322116429,
   unpack 61 1 1862645585233790785,
   unpack 58 1 64020951036581375,
   unpack 55 1 30716426428427481,
   unpack 52 1 672052790835434,
   unpack 48 1 260271532874511,
   unpack 46 1 10280053283663,
   unpack 45 1 31439339917160,
   unpack 45 1 8426982251245,
   unpack 45 1 29607594935783,
   unpack 45 1 3329028963696,
   unpack 45 1 27540780026366,
   unpack 45 1 8453055493163,
   unpack 45 1 27099821742458,
   unpack 45 1 6631008794427,
   unpack 45 1 27165873521385,
   unpack 45 1 7832937743749,
   unpack 45 1 28157364047472,
   unpack 45 1 7183102869050,
   unpack 44 1 17122612077320,
   unpack 44 1 2419370906276,
   unpack 44 1 16461310399449,
   unpack 45 1 8303488089736,
   unpack 44 1 13484729930852,
   unpack 46 1 69656406800177,
   unpack 49 1 103836344830610,
   unpack 51 1 1862920974557712,
   unpack 53 1 438946410774040]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 37 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 37 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 37 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 37 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 37 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 37 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 37 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 37 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 37 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 37 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 37 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 37 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 37 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 37 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 37 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 37 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 37 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 37 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 37 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 37 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 37 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 37 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 37 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 37 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 37 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 37 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 37 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 37 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 37 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 37 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 37 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 37 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s37

namespace FermionOffset.Pt30s38

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 104 1 20141204801825835211973625643008

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 98 1 34632661084387226724798122840,
   unpack 93 1 1045766825802035001886062194,
   unpack 87 1 130716893745868987381745822,
   unpack 90 1 93979919829010057537523778,
   unpack 79 1 507482983025420444353089,
   unpack 80 1 299761094088014628223515,
   unpack 86 1 10873221397808003825227364,
   unpack 81 1 1887419918464324153047465,
   unpack 73 1 1100803484149760524971,
   unpack 71 1 1905724093981273602676,
   unpack 84 1 946435644969867759835040,
   unpack 76 1 2857214998986732524805,
   unpack 74 1 3784914940287479088748,
   unpack 69 1 91243782308237596846,
   unpack 66 1 10488978837693332612,
   unpack 79 1 114819436946264732203509,
   unpack 74 1 18439475803762081637390,
   unpack 68 1 35193047475817582519,
   unpack 64 1 1942986504118409182,
   unpack 62 1 315660793034845886,
   unpack 57 1 131458241652836306,
   unpack 78 1 21290852925552898064534,
   unpack 71 1 465687915872416485903,
   unpack 67 1 32650556595410794068,
   unpack 62 1 36273344502427625,
   unpack 60 1 203915697767191049,
   unpack 56 1 9611016218937661,
   unpack 53 1 897468965298701,
   unpack 74 1 4641684788869224987992,
   unpack 66 1 59829073636442920961,
   unpack 62 1 4461654571175882495,
   unpack 59 1 560271872327952104,
   unpack 55 1 34696667772168535,
   unpack 54 1 13609144495189312,
   unpack 49 1 459601293117521,
   unpack 48 1 273814356767996,
   unpack 72 1 1018407722463519855760,
   unpack 64 1 14324035948762849076,
   unpack 61 1 300011210663891875,
   unpack 57 1 12053608751990720,
   unpack 54 1 3698513357959925,
   unpack 50 1 948980848878973,
   unpack 47 1 8775041529931,
   unpack 46 1 58415229243093,
   unpack 43 1 753573197247,
   unpack 69 1 1445061750719061092,
   unpack 64 1 15538950703267579535,
   unpack 57 1 25543497405341533,
   unpack 52 1 3605374411554520,
   unpack 49 1 557757731758482,
   unpack 50 1 988539642116671,
   unpack 43 1 1611737646566,
   unpack 45 1 29708524024248,
   unpack 41 1 514625024263,
   unpack 38 1 232036080867,
   unpack 68 1 28641409651059444891,
   unpack 62 1 4450591530191760875,
   unpack 57 1 5725556786806710,
   unpack 54 1 4132406366167851,
   unpack 51 1 139882966680353,
   unpack 48 1 262542050916948,
   unpack 46 1 17404537790776,
   unpack 43 1 7792353404457,
   unpack 40 1 237352757461,
   unpack 33 1 8383187795,
   unpack 35 1 5045679113,
   unpack 67 1 19989352276226926703,
   unpack 62 1 3580448884515653618,
   unpack 55 1 30872084548389276,
   unpack 51 1 1764685921700107,
   unpack 50 1 231190518751869,
   unpack 47 1 131114151313714,
   unpack 44 1 2489708552387,
   unpack 42 1 4133551805020,
   unpack 38 1 234605498116,
   unpack 37 1 122389582510,
   unpack 34 1 16953554261,
   unpack 34 1 14403137252,
   unpack 66 1 14730949516444740793,
   unpack 60 1 1095416704191634137,
   unpack 50 1 924871425115903,
   unpack 51 1 1697937086874814,
   unpack 49 1 62768269648496,
   unpack 45 1 33362974482059,
   unpack 44 1 3490811387354,
   unpack 40 1 977543334336,
   unpack 38 1 64309868312,
   unpack 34 1 3062996039,
   unpack 34 1 2397726204,
   unpack 31 1 440364799,
   unpack 32 1 533902668,
   unpack 64 1 194768137935731718,
   unpack 59 1 455277482322109879,
   unpack 53 1 211783371040788,
   unpack 51 1 1831436544271288,
   unpack 48 1 36385192714568,
   unpack 45 1 32936141673924,
   unpack 42 1 566802658348,
   unpack 40 1 968128052867,
   unpack 34 1 14097391734,
   unpack 35 1 26064672383,
   unpack 30 1 156068287,
   unpack 31 1 2066759269,
   unpack 29 1 75543053,
   unpack 30 1 884117184,
   unpack 64 1 834063725925231279,
   unpack 55 1 29621456611878744,
   unpack 54 1 2762941708177574,
   unpack 50 1 980054087651631,
   unpack 48 1 31412207233586,
   unpack 45 1 28572828946475,
   unpack 42 1 135012959962,
   unpack 39 1 427811378734,
   unpack 36 1 13638574675,
   unpack 30 1 82034319,
   unpack 33 1 2057578217,
   unpack 29 1 408573771,
   unpack 30 1 73072860,
   unpack 27 1 132857341,
   unpack 28 1 18475392,
   unpack 63 1 866838195007358902,
   unpack 54 1 16126606411935074,
   unpack 53 1 1708540030592519,
   unpack 50 1 1015770510533335,
   unpack 47 1 21968577737291,
   unpack 45 1 27178057583756,
   unpack 41 1 200566842904,
   unpack 38 1 269130087052,
   unpack 34 1 16239078756,
   unpack 34 1 13089453595,
   unpack 24 1 15296685,
   unpack 31 1 1901933508,
   unpack 28 1 42685681,
   unpack 29 1 418712930,
   unpack 26 1 10315342,
   unpack 27 1 101552685,
   unpack 63 1 1992695412424050635,
   unpack 55 1 32543864904972956,
   unpack 52 1 59088773885474,
   unpack 50 1 857047089254898,
   unpack 47 1 33116330527837,
   unpack 44 1 13872711370175,
   unpack 41 1 262802818760,
   unpack 36 1 65476724954,
   unpack 34 1 2071632488,
   unpack 30 1 186631937,
   unpack 32 1 874176579,
   unpack 29 1 466414463,
   unpack 29 1 23703310,
   unpack 27 1 108333422,
   unpack 27 1 6280114,
   unpack 25 1 26113573,
   unpack 25 1 4931299,
   unpack 61 1 118369606085830531,
   unpack 55 1 30529623649684188,
   unpack 52 1 616436592910420,
   unpack 49 1 513376333483324,
   unpack 46 1 10714149807372,
   unpack 43 1 8090391876117,
   unpack 40 1 193491103823,
   unpack 37 1 107427798531,
   unpack 33 1 6478643855,
   unpack 32 1 4075217013,
   unpack 30 1 233138807,
   unpack 30 1 938312114,
   unpack 27 1 2667669,
   unpack 28 1 208330770,
   unpack 26 1 10887911,
   unpack 26 1 54268726,
   unpack 19 1 393216,
   unpack 24 1 14860086,
   unpack 61 1 236918504759260049,
   unpack 54 1 16066439333344472,
   unpack 52 1 1030483299501151,
   unpack 49 1 431935077450265,
   unpack 46 1 16271713810776,
   unpack 42 1 4248432256053,
   unpack 40 1 265150738431,
   unpack 33 1 6554742418,
   unpack 33 1 729548808,
   unpack 29 1 469751062,
   unpack 31 1 323855564,
   unpack 29 1 409272331,
   unpack 29 1 131354601,
   unpack 26 1 62452217,
   unpack 27 1 32562053,
   unpack 24 1 14447808,
   unpack 24 1 3513243,
   unpack 22 1 264721,
   unpack 23 1 1047421,
   unpack 60 1 101618937812748063,
   unpack 54 1 14530070323869802,
   unpack 51 1 362303062168328,
   unpack 48 1 243548457767969,
   unpack 45 1 6631994682631,
   unpack 42 1 3705235456841,
   unpack 38 1 45359037356,
   unpack 34 1 15042325831,
   unpack 32 1 3226509732,
   unpack 32 1 3323192657,
   unpack 29 1 32176677,
   unpack 29 1 535026206,
   unpack 27 1 13841511,
   unpack 27 1 104167737,
   unpack 26 1 13606578,
   unpack 25 1 32500353,
   unpack 22 1 278966,
   unpack 24 1 13048166,
   unpack 22 1 3959050,
   unpack 21 1 2003885,
   unpack 60 1 256138237387719181,
   unpack 54 1 14271797292445696,
   unpack 50 1 55540102840946,
   unpack 47 1 118987500448756,
   unpack 44 1 2875008312475,
   unpack 41 1 1799988577707,
   unpack 36 1 911589331,
   unpack 33 1 888974316,
   unpack 32 1 999922731,
   unpack 30 1 1040532127,
   unpack 30 1 117886109,
   unpack 29 1 428614506,
   unpack 27 1 7864883,
   unpack 25 1 33125570,
   unpack 26 1 15569531,
   unpack 24 1 14701629,
   unpack 23 1 1575343,
   unpack 22 1 3328643,
   unpack 23 1 52834,
   unpack 20 1 915808,
   unpack 23 1 6851153,
   unpack 60 1 267903184164711264,
   unpack 54 1 14112633889119044,
   unpack 50 1 183825810542436,
   unpack 46 1 54176671828085,
   unpack 43 1 1764987784996,
   unpack 40 1 944203591360,
   unpack 35 1 7474802977,
   unpack 34 1 13335899631,
   unpack 31 1 305011488,
   unpack 31 1 1698524387,
   unpack 30 1 149320570,
   unpack 29 1 505182975,
   unpack 28 1 65672922,
   unpack 26 1 65523003,
   unpack 25 1 5724429,
   unpack 24 1 13030283,
   unpack 19 1 426353,
   unpack 22 1 3772121,
   unpack 21 1 217501,
   unpack 22 1 3797228,
   unpack 23 1 1606518,
   unpack 22 1 521853,
   unpack 60 1 264397938743339155,
   unpack 54 1 14442302684548219,
   unpack 50 1 227990956675412,
   unpack 45 1 31589847408691,
   unpack 43 1 1762347795564,
   unpack 40 1 854287052441,
   unpack 36 1 9209269318,
   unpack 34 1 16313214253,
   unpack 31 1 431212095,
   unpack 30 1 1010964862,
   unpack 30 1 19758603,
   unpack 30 1 813643612,
   unpack 28 1 6218223,
   unpack 27 1 127045123,
   unpack 26 1 4888405,
   unpack 25 1 28016586,
   unpack 21 1 1838686,
   unpack 21 1 241140,
   unpack 22 1 3390848,
   unpack 19 1 127787,
   unpack 23 1 1847349,
   unpack 24 1 16201312,
   unpack 25 1 7888039,
   unpack 60 1 251571966855438251,
   unpack 55 1 28009168895191865,
   unpack 50 1 172684196052594,
   unpack 46 1 58051549014996,
   unpack 43 1 279003267948,
   unpack 40 1 1093424805011,
   unpack 37 1 2377437401,
   unpack 35 1 32224874035,
   unpack 31 1 2130032118,
   unpack 25 1 25960611,
   unpack 30 1 81850826,
   unpack 29 1 503775027,
   unpack 28 1 44700106,
   unpack 27 1 121792709,
   unpack 27 1 31800679,
   unpack 26 1 51871835,
   unpack 24 1 2317145,
   unpack 24 1 13320927,
   unpack 21 1 365837,
   unpack 19 1 104108,
   unpack 21 1 455537,
   unpack 22 1 3993794,
   unpack 25 1 2429547,
   unpack 27 1 100755300,
   unpack 61 1 277451620763046098,
   unpack 56 1 58905210676262624,
   unpack 51 1 475927392015173,
   unpack 47 1 132179568024733,
   unpack 45 1 7306749146945,
   unpack 42 1 3896967889579,
   unpack 39 1 116946618368,
   unpack 37 1 116847150595,
   unpack 34 1 12909368703,
   unpack 30 1 1070616036,
   unpack 29 1 13151223,
   unpack 28 1 249997629,
   unpack 28 1 63534949,
   unpack 28 1 229308716,
   unpack 28 1 62079328,
   unpack 26 1 63366199,
   unpack 24 1 3177816,
   unpack 26 1 54407812,
   unpack 25 1 5540481,
   unpack 20 1 937768,
   unpack 26 1 51370941,
   unpack 24 1 716295,
   unpack 24 1 13735011,
   unpack 27 1 19400655,
   unpack 25 1 31913181,
   unpack 62 1 982255049647817570,
   unpack 57 1 119200429068108157,
   unpack 52 1 401117882031199,
   unpack 49 1 501876655497104,
   unpack 46 1 1626877669046,
   unpack 44 1 13839898799805,
   unpack 40 1 278494477,
   unpack 38 1 255310721962,
   unpack 34 1 1235395979,
   unpack 33 1 7262894250,
   unpack 30 1 824523431,
   unpack 30 1 223678730,
   unpack 29 1 1861829,
   unpack 30 1 1039388244,
   unpack 30 1 206182105,
   unpack 29 1 489223193,
   unpack 29 1 73218685,
   unpack 29 1 522992381,
   unpack 29 1 55639727,
   unpack 29 1 449262514,
   unpack 29 1 98915603,
   unpack 29 1 455487406,
   unpack 29 1 109234403,
   unpack 28 1 253783451,
   unpack 27 1 16180334,
   unpack 30 1 946832744,
   unpack 63 1 2242627208388577270,
   unpack 59 1 436788406816601930,
   unpack 54 1 128238455456044,
   unpack 51 1 1800033529351088,
   unpack 48 1 38437947518444,
   unpack 45 1 30752485156084,
   unpack 42 1 732952802620,
   unpack 39 1 500179795834,
   unpack 36 1 9688401978,
   unpack 33 1 6448508683,
   unpack 31 1 152188012,
   unpack 31 1 169011817,
   unpack 31 1 1757218060,
   unpack 29 1 523362748,
   unpack 30 1 12856587,
   unpack 27 1 121597374,
   unpack 28 1 265249349,
   unpack 28 1 255108515,
   unpack 29 1 90282992,
   unpack 28 1 212099498,
   unpack 26 1 63402656,
   unpack 27 1 30391023,
   unpack 29 1 15106106,
   unpack 29 1 477611121,
   unpack 29 1 28937908,
   unpack 29 1 430510188,
   unpack 34 1 13855810757,
   unpack 65 1 5372841938279781899,
   unpack 61 1 1971361367357349031,
   unpack 57 1 29694551713658900,
   unpack 52 1 4040371220202872,
   unpack 50 1 235794332093839,
   unpack 47 1 105691742716250,
   unpack 44 1 4207179056046,
   unpack 40 1 945704839392,
   unpack 37 1 32779431222,
   unpack 32 1 3329769301,
   unpack 34 1 1078847482,
   unpack 32 1 4033447877,
   unpack 33 1 7798205951,
   unpack 28 1 8514150,
   unpack 32 1 155021667,
   unpack 31 1 1726106583,
   unpack 30 1 833244388,
   unpack 28 1 260350726,
   unpack 31 1 164568161,
   unpack 31 1 1852897687,
   unpack 29 1 459211032,
   unpack 30 1 105674064,
   unpack 32 1 1036487373,
   unpack 32 1 3965177816,
   unpack 32 1 203399203,
   unpack 34 1 1535614823,
   unpack 34 1 15469752600,
   unpack 37 1 8468354768,
   unpack 68 1 11340819684465019387,
   unpack 63 1 8500429556348499814,
   unpack 59 1 86463285620203170,
   unpack 54 1 16484548232044733,
   unpack 51 1 102043931615931,
   unpack 48 1 280901264130636,
   unpack 46 1 16146986122802,
   unpack 42 1 3457077003101,
   unpack 37 1 93023517,
   unpack 35 1 28497062978,
   unpack 33 1 1164649031,
   unpack 35 1 32948456677,
   unpack 34 1 4070785933,
   unpack 33 1 6936749698,
   unpack 35 1 8459694475,
   unpack 34 1 17073666444,
   unpack 34 1 1638869954,
   unpack 33 1 8446537667,
   unpack 34 1 263268077,
   unpack 34 1 15950743223,
   unpack 34 1 1338661062,
   unpack 34 1 16159877134,
   unpack 34 1 4169629781,
   unpack 29 1 420052112,
   unpack 29 1 110775700,
   unpack 37 1 118158109764,
   unpack 40 1 229563335366,
   unpack 41 1 1963748395758,
   unpack 43 1 6776082437885,
   unpack 71 1 171983508021098302100,
   unpack 65 1 33988760569184191831,
   unpack 61 1 233201992603950644,
   unpack 57 1 121269542155498185,
   unpack 54 1 4491244311480098,
   unpack 51 1 1859787983457474,
   unpack 48 1 27833731419272,
   unpack 45 1 29081087143438,
   unpack 42 1 370459377110,
   unpack 41 1 2126779495342,
   unpack 41 1 513253828422,
   unpack 41 1 2056476565298,
   unpack 41 1 304931294996,
   unpack 41 1 1677787634781,
   unpack 40 1 55039737850,
   unpack 41 1 1711389223986,
   unpack 41 1 543575839076,
   unpack 40 1 1098557503374,
   unpack 41 1 543167364878,
   unpack 41 1 1670110591149,
   unpack 41 1 549596431492,
   unpack 40 1 986201215788,
   unpack 40 1 219349840291,
   unpack 40 1 934242973036,
   unpack 41 1 544081808626,
   unpack 41 1 1701516270722,
   unpack 43 1 6693545872942,
   unpack 45 1 2540104623147,
   unpack 47 1 124763880527098,
   unpack 49 1 133510699291852]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 38 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 38 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 38 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 38 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 38 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 38 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 38 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 38 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 38 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 38 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 38 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 38 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 38 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 38 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 38 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 38 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 38 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 38 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 38 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 38 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 38 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 38 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 38 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 38 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 38 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 38 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 38 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 38 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 38 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 38 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 38 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 38 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s38

namespace FermionOffset.Pt30s39

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 108 1 262259276829213363391578010288128

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 102 1 1217468481712204978692276801221,
   unpack 97 1 39057600140654374687155073140,
   unpack 90 1 1191865944852272105669137316,
   unpack 94 1 4844587342644597756604745254,
   unpack 83 1 7909301444729901044594610,
   unpack 83 1 1976504305000876277429843,
   unpack 89 1 57426211339228050994309186,
   unpack 84 1 15967163880137206870464268,
   unpack 78 1 54775725428305149136800,
   unpack 73 1 7413650451067850780622,
   unpack 88 1 75664239746822115707539107,
   unpack 79 1 17739644967103108651702,
   unpack 77 1 25741383878699935144742,
   unpack 72 1 512014601105784474968,
   unpack 69 1 123169998104439926589,
   unpack 82 1 718218252987144661713253,
   unpack 78 1 237987526707495373774454,
   unpack 72 1 900781687193260445889,
   unpack 67 1 275631720518499093,
   unpack 65 1 2458295561568421518,
   unpack 62 1 3519429844199296672,
   unpack 81 1 59114686933937416763556,
   unpack 74 1 2316293207831567375128,
   unpack 70 1 263842551109679473888,
   unpack 65 1 2885494625436044905,
   unpack 63 1 1650255870623530708,
   unpack 59 1 94392596879192344,
   unpack 57 1 26129724022828455,
   unpack 77 1 2420426275495769280140,
   unpack 70 1 1077668382988260313252,
   unpack 66 1 64523771461979262980,
   unpack 63 1 8134156085353375380,
   unpack 60 1 929799573819777642,
   unpack 58 1 220276613166154381,
   unpack 54 1 13909550033237020,
   unpack 52 1 4207586405989029,
   unpack 75 1 3950581430204498245524,
   unpack 65 1 31149099080358605723,
   unpack 65 1 7105696746092302902,
   unpack 61 1 415342459377126398,
   unpack 57 1 21488558830844158,
   unpack 54 1 13839482053826054,
   unpack 50 1 228787637017418,
   unpack 49 1 505176993832378,
   unpack 46 1 5275032622802,
   unpack 73 1 1242740323986018645746,
   unpack 67 1 130694753830276213066,
   unpack 55 1 4522105319750924,
   unpack 57 1 138742893224183997,
   unpack 54 1 17216649877327376,
   unpack 53 1 8748868570465156,
   unpack 48 1 255619536032379,
   unpack 48 1 240664478207621,
   unpack 42 1 681059820238,
   unpack 42 1 3651467488771,
   unpack 72 1 1008054699766389077400,
   unpack 66 1 66374083015249619005,
   unpack 61 1 472968382922813610,
   unpack 58 1 70407784173556013,
   unpack 55 1 8634678881448787,
   unpack 51 1 1951283191679504,
   unpack 48 1 54700421497232,
   unpack 46 1 62060873359342,
   unpack 42 1 1004427573785,
   unpack 39 1 461688761181,
   unpack 39 1 123513695721,
   unpack 70 1 95413390633245552162,
   unpack 65 1 34993482866566055045,
   unpack 58 1 269785624209261363,
   unpack 54 1 338523663369350,
   unpack 53 1 337782431768262,
   unpack 50 1 899987449893533,
   unpack 47 1 28662072926773,
   unpack 45 1 32225812667655,
   unpack 42 1 3377212920587,
   unpack 40 1 1004780009248,
   unpack 37 1 122953866563,
   unpack 37 1 105768352827,
   unpack 69 1 20114787412548809323,
   unpack 64 1 13984406679028345482,
   unpack 55 1 34872796028116029,
   unpack 54 1 14763160285746575,
   unpack 52 1 160962131948238,
   unpack 47 1 136584430623340,
   unpack 47 1 24709851799357,
   unpack 42 1 3569974566956,
   unpack 41 1 308818392310,
   unpack 38 1 62329240300,
   unpack 37 1 16234205425,
   unpack 34 1 3517082748,
   unpack 35 1 6990346433,
   unpack 67 1 6858914833306545753,
   unpack 61 1 2221857936243313881,
   unpack 57 1 28670836357866349,
   unpack 54 1 15480338567674072,
   unpack 51 1 198855638418592,
   unpack 48 1 265607405652476,
   unpack 45 1 307265235541,
   unpack 43 1 7473152552051,
   unpack 32 1 847815828,
   unpack 37 1 121454071747,
   unpack 33 1 995674964,
   unpack 34 1 16820950157,
   unpack 32 1 685235610,
   unpack 33 1 6870049537,
   unpack 67 1 2724570295537204558,
   unpack 57 1 12238898337261698,
   unpack 57 1 16238981677186357,
   unpack 53 1 8256906283365968,
   unpack 51 1 393373175226088,
   unpack 48 1 214262935556072,
   unpack 45 1 396150413205,
   unpack 41 1 1784885420080,
   unpack 39 1 33732099832,
   unpack 35 1 3079827047,
   unpack 36 1 14098329665,
   unpack 26 1 61396509,
   unpack 33 1 363966674,
   unpack 29 1 500596382,
   unpack 31 1 277738507,
   unpack 66 1 7796209623012752118,
   unpack 57 1 130964673479687902,
   unpack 56 1 6920705625962105,
   unpack 53 1 8187923130498084,
   unpack 50 1 131009789412471,
   unpack 48 1 215727245175103,
   unpack 44 1 419314596671,
   unpack 41 1 1938308762530,
   unpack 36 1 62101423978,
   unpack 36 1 63462255266,
   unpack 23 1 6522788,
   unpack 34 1 14212732123,
   unpack 31 1 153824949,
   unpack 31 1 2073607112,
   unpack 29 1 128333758,
   unpack 29 1 437047209,
   unpack 66 1 16376623485196254727,
   unpack 58 1 272787248918700006,
   unpack 56 1 13340935954060838,
   unpack 53 1 7098501404848460,
   unpack 50 1 216191292054984,
   unpack 47 1 110059477848906,
   unpack 44 1 1592066965757,
   unpack 37 1 104377212197,
   unpack 38 1 31539720510,
   unpack 35 1 7297419948,
   unpack 35 1 6896247555,
   unpack 31 1 1916676810,
   unpack 32 1 137330014,
   unpack 28 1 250729739,
   unpack 30 1 155260577,
   unpack 21 1 79185,
   unpack 28 1 63331173,
   unpack 64 1 321630932706593719,
   unpack 58 1 264406143354739311,
   unpack 55 1 4224086048633859,
   unpack 52 1 4281067197235347,
   unpack 49 1 66077332800548,
   unpack 46 1 67443617708669,
   unpack 43 1 1244615310624,
   unpack 39 1 534416056931,
   unpack 31 1 2079828176,
   unpack 35 1 27793816777,
   unpack 32 1 131417010,
   unpack 33 1 7346690078,
   unpack 30 1 102487621,
   unpack 30 1 1015605842,
   unpack 27 1 4044311,
   unpack 28 1 213212324,
   unpack 24 1 16152843,
   unpack 25 1 31742213,
   unpack 64 1 2237675782979497057,
   unpack 58 1 237994029862472073,
   unpack 55 1 8436727253080015,
   unpack 52 1 3594857935286234,
   unpack 49 1 128774809542923,
   unpack 46 1 53901983531407,
   unpack 43 1 2101041010793,
   unpack 36 1 62916549520,
   unpack 37 1 25994482651,
   unpack 32 1 572839130,
   unpack 34 1 2840196939,
   unpack 31 1 1765244244,
   unpack 32 1 1067692405,
   unpack 28 1 256632415,
   unpack 29 1 76847055,
   unpack 23 1 7859659,
   unpack 26 1 4138762,
   unpack 25 1 3720797,
   unpack 25 1 3356465,
   unpack 63 1 1391190988212437553,
   unpack 58 1 219913148989228627,
   unpack 54 1 1616981186014082,
   unpack 51 1 2005379381431604,
   unpack 48 1 44112378976452,
   unpack 45 1 30077625671133,
   unpack 41 1 315043116476,
   unpack 36 1 57968775578,
   unpack 33 1 154465711,
   unpack 34 1 14572445921,
   unpack 32 1 549835529,
   unpack 32 1 3915863451,
   unpack 30 1 109192453,
   unpack 29 1 505919188,
   unpack 27 1 11680254,
   unpack 27 1 127012407,
   unpack 25 1 8337692,
   unpack 25 1 27271095,
   unpack 24 1 14743596,
   unpack 24 1 15644301,
   unpack 63 1 1072327480521348099,
   unpack 57 1 127985833132147614,
   unpack 54 1 2718434026887220,
   unpack 50 1 969102611447169,
   unpack 47 1 10286297176569,
   unpack 44 1 15173590769614,
   unpack 40 1 268259321264,
   unpack 37 1 17088040402,
   unpack 35 1 189680854,
   unpack 32 1 3727683024,
   unpack 33 1 877458249,
   unpack 31 1 2095576289,
   unpack 31 1 525399630,
   unpack 28 1 228376770,
   unpack 28 1 65907735,
   unpack 24 1 16334553,
   unpack 22 1 4040341,
   unpack 24 1 13405,
   unpack 26 1 8310474,
   unpack 24 1 14499952,
   unpack 24 1 13308161,
   unpack 63 1 2169112711644640872,
   unpack 57 1 122440718094190587,
   unpack 54 1 4460529737610754,
   unpack 49 1 445207962025599,
   unpack 46 1 7919157863471,
   unpack 43 1 7567650552134,
   unpack 38 1 55163394519,
   unpack 36 1 54808993597,
   unpack 35 1 3528507129,
   unpack 33 1 8437169464,
   unpack 33 1 958146262,
   unpack 32 1 3946618939,
   unpack 30 1 31722227,
   unpack 29 1 439836791,
   unpack 26 1 14514494,
   unpack 25 1 28865380,
   unpack 24 1 16625614,
   unpack 25 1 32436615,
   unpack 24 1 375512,
   unpack 24 1 14184381,
   unpack 24 1 1704018,
   unpack 25 1 3675724,
   unpack 63 1 2248898938609230077,
   unpack 57 1 133333278146728634,
   unpack 53 1 1100259718505012,
   unpack 47 1 132103119940659,
   unpack 46 1 14556667504412,
   unpack 42 1 3937077716954,
   unpack 38 1 64916101512,
   unpack 37 1 130030588847,
   unpack 34 1 3965843298,
   unpack 33 1 6547052718,
   unpack 33 1 1474430869,
   unpack 32 1 3434358518,
   unpack 31 1 490760392,
   unpack 30 1 831109593,
   unpack 28 1 8150362,
   unpack 28 1 220815053,
   unpack 27 1 28501778,
   unpack 27 1 118469557,
   unpack 27 1 22566169,
   unpack 27 1 113629512,
   unpack 27 1 19827785,
   unpack 27 1 117260681,
   unpack 28 1 45429043,
   unpack 63 1 881114374058736489,
   unpack 58 1 240803171178086684,
   unpack 53 1 1094017421079903,
   unpack 48 1 223223703316946,
   unpack 46 1 5581352111110,
   unpack 42 1 3599185120802,
   unpack 39 1 5668876174,
   unpack 38 1 247324708998,
   unpack 31 1 160159338,
   unpack 30 1 829877213,
   unpack 32 1 256981173,
   unpack 31 1 1882474455,
   unpack 30 1 53597420,
   unpack 30 1 880564856,
   unpack 29 1 46540920,
   unpack 29 1 416314823,
   unpack 28 1 30939720,
   unpack 29 1 404414730,
   unpack 28 1 45834684,
   unpack 28 1 239274212,
   unpack 28 1 31516230,
   unpack 28 1 224991701,
   unpack 28 1 46872434,
   unpack 29 1 490662913,
   unpack 64 1 2138424343806191524,
   unpack 59 1 453124912155767794,
   unpack 54 1 4309882227707871,
   unpack 50 1 849328798710451,
   unpack 47 1 13328521992736,
   unpack 43 1 8224886486172,
   unpack 42 1 1025865337863,
   unpack 40 1 833504634423,
   unpack 33 1 393440956,
   unpack 32 1 3845497193,
   unpack 30 1 247583422,
   unpack 31 1 1868987133,
   unpack 30 1 176714857,
   unpack 31 1 1748575958,
   unpack 30 1 117280473,
   unpack 29 1 496485614,
   unpack 28 1 51690595,
   unpack 29 1 432676157,
   unpack 28 1 39432006,
   unpack 27 1 115728096,
   unpack 27 1 123531051,
   unpack 26 1 51126409,
   unpack 23 1 1540795,
   unpack 29 1 32234104,
   unpack 24 1 15257521,
   unpack 65 1 8866122733347870324,
   unpack 60 1 928889878629284935,
   unpack 55 1 5155194635944600,
   unpack 52 1 3451012559081765,
   unpack 49 1 134585328019350,
   unpack 45 1 32833535590461,
   unpack 43 1 227987265112,
   unpack 41 1 1800359388604,
   unpack 36 1 1855769809,
   unpack 31 1 1996724691,
   unpack 33 1 554346713,
   unpack 31 1 1990985777,
   unpack 31 1 126649172,
   unpack 33 1 7015272830,
   unpack 33 1 1824625562,
   unpack 32 1 3808637445,
   unpack 32 1 779460400,
   unpack 32 1 3816357369,
   unpack 32 1 607366615,
   unpack 32 1 3442452300,
   unpack 32 1 1054684624,
   unpack 32 1 3389777857,
   unpack 32 1 949126872,
   unpack 31 1 2045845441,
   unpack 29 1 72911535,
   unpack 31 1 1885842008,
   unpack 66 1 13098319530779069242,
   unpack 62 1 3736557235468219365,
   unpack 57 1 16750070989609950,
   unpack 53 1 8408706817050992,
   unpack 50 1 44936732259322,
   unpack 47 1 112653282436669,
   unpack 45 1 6868339501602,
   unpack 42 1 3721330606421,
   unpack 37 1 17583516857,
   unpack 36 1 58151026879,
   unpack 35 1 6849292394,
   unpack 34 1 3027658323,
   unpack 34 1 14054406209,
   unpack 33 1 6609798973,
   unpack 33 1 1935165887,
   unpack 29 1 514594803,
   unpack 31 1 1888531583,
   unpack 30 1 1065203358,
   unpack 31 1 362843711,
   unpack 30 1 871283175,
   unpack 29 1 521572393,
   unpack 30 1 50636608,
   unpack 31 1 70337234,
   unpack 32 1 3381214634,
   unpack 31 1 199815369,
   unpack 30 1 40605318,
   unpack 35 1 33598269740,
   unpack 68 1 20084427153851178253,
   unpack 64 1 16352758324599265798,
   unpack 59 1 57492898005386302,
   unpack 55 1 28510808727833626,
   unpack 52 1 919399860894530,
   unpack 48 1 255453506752486,
   unpack 47 1 35125646549693,
   unpack 42 1 3904226797237,
   unpack 39 1 4484439047,
   unpack 38 1 226134048528,
   unpack 36 1 7660092217,
   unpack 34 1 3078926946,
   unpack 35 1 26051253758,
   unpack 35 1 29195110315,
   unpack 35 1 6127166033,
   unpack 35 1 25782415093,
   unpack 33 1 1950024181,
   unpack 34 1 16989933008,
   unpack 34 1 1033690776,
   unpack 35 1 26358472287,
   unpack 34 1 3864698552,
   unpack 33 1 6633986420,
   unpack 35 1 6790345094,
   unpack 35 1 31730251115,
   unpack 35 1 2399321736,
   unpack 33 1 1757246330,
   unpack 39 1 440309610745,
   unpack 41 1 432916143341,
   unpack 71 1 48139019488425798990,
   unpack 66 1 65637650404022520429,
   unpack 61 1 67655673682437461,
   unpack 57 1 112196797525699211,
   unpack 53 1 1709281375095857,
   unpack 51 1 1757230677137731,
   unpack 49 1 130324074885988,
   unpack 44 1 16084105683622,
   unpack 41 1 402718935978,
   unpack 37 1 4922638269,
   unpack 37 1 132327386229,
   unpack 38 1 242957250657,
   unpack 38 1 31303536481,
   unpack 38 1 227389072786,
   unpack 38 1 51532242377,
   unpack 38 1 209480470562,
   unpack 38 1 50803906028,
   unpack 38 1 224097153113,
   unpack 38 1 51896697904,
   unpack 38 1 208768815034,
   unpack 38 1 45586890520,
   unpack 38 1 235624814852,
   unpack 38 1 64036396694,
   unpack 37 1 125087040610,
   unpack 38 1 67893289524,
   unpack 38 1 228693576706,
   unpack 41 1 304891842182,
   unpack 42 1 3476654840260,
   unpack 44 1 15580188781818,
   unpack 74 1 2952844033291556952132,
   unpack 68 1 252696687932487201299,
   unpack 64 1 3832548071881237652,
   unpack 59 1 559451747675795502,
   unpack 56 1 14127916366613598,
   unpack 53 1 8592288034747548,
   unpack 51 1 249249811945274,
   unpack 48 1 246942145444378,
   unpack 45 1 3104872382503,
   unpack 44 1 16165560055465,
   unpack 44 1 2262512459594,
   unpack 44 1 14898814027021,
   unpack 43 1 165437963158,
   unpack 43 1 7562694944004,
   unpack 43 1 1353016763234,
   unpack 43 1 7481305593428,
   unpack 43 1 1209166606269,
   unpack 43 1 7598100428478,
   unpack 43 1 1173214085267,
   unpack 43 1 7593587014796,
   unpack 43 1 1317914946571,
   unpack 43 1 7083997460382,
   unpack 42 1 113552221860,
   unpack 42 1 4162084105084,
   unpack 43 1 1489582566587,
   unpack 44 1 13824330578849,
   unpack 44 1 3445335886979,
   unpack 45 1 4379785595032,
   unpack 48 1 268693143241584,
   unpack 49 1 21131968962627]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 39 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 39 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 39 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 39 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 39 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 39 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 39 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 39 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 39 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 39 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 39 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 39 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 39 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 39 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 39 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 39 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 39 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 39 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 39 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 39 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 39 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 39 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 39 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 39 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 39 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 39 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 39 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 39 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 39 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 39 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 39 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 39 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s39

namespace FermionOffset.Pt30s40

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 111 1 2298074214633706907132624082305024

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 105 1 4735572721798995611718886045755,
   unpack 100 1 258697598425193391641215504345,
   unpack 94 1 15500350327657256058418506013,
   unpack 97 1 32112768907800722219860676610,
   unpack 86 1 15058825716558459740345140,
   unpack 86 1 14842570562839589185498706,
   unpack 92 1 1050979410862132502477153598,
   unpack 87 1 126558674261488855428065169,
   unpack 82 1 927747590563303358283854,
   unpack 74 1 15459331388323471154679,
   unpack 91 1 548791291076948673931782777,
   unpack 79 1 127379103219180878609968,
   unpack 80 1 234243926127090967332054,
   unpack 75 1 4835540547546612569141,
   unpack 71 1 258687255453360679026,
   unpack 85 1 5134312674128091713934092,
   unpack 81 1 2048980960470461627392684,
   unpack 76 1 17647028446668780684627,
   unpack 71 1 180462342596761812880,
   unpack 68 1 66914842262204350493,
   unpack 66 1 56680904092832523989,
   unpack 84 1 531373845973713619242158,
   unpack 76 1 61990967651201137036384,
   unpack 72 1 269239009178064645560,
   unpack 68 1 58401980574088904318,
   unpack 66 1 13791526950028788297,
   unpack 60 1 1150313627242948280,
   unpack 61 1 461520581314102981,
   unpack 82 1 1048260545186077234896876,
   unpack 75 1 33979133418887760015078,
   unpack 70 1 949316565913884365632,
   unpack 67 1 121472503890594602733,
   unpack 64 1 16011261177758830307,
   unpack 62 1 3797611612151501371,
   unpack 58 1 267080417818093376,
   unpack 56 1 68788645895629508,
   unpack 79 1 105273835686405585940252,
   unpack 71 1 2186345480896261937924,
   unpack 69 1 147333524201317278363,
   unpack 65 1 6958316291250354427,
   unpack 61 1 493639330266385975,
   unpack 57 1 118713834203652425,
   unpack 53 1 7530103979124941,
   unpack 53 1 6759556667638890,
   unpack 47 1 27518231429788,
   unpack 77 1 21390167711498933246888,
   unpack 70 1 1127739634867990864630,
   unpack 65 1 33651591016440311522,
   unpack 62 1 3968026426155439088,
   unpack 59 1 515649946281472057,
   unpack 57 1 119707163094096001,
   unpack 54 1 14149475711701357,
   unpack 51 1 2182361469185124,
   unpack 48 1 225382843649810,
   unpack 46 1 53980831906192,
   unpack 76 1 17741206897283432869790,
   unpack 70 1 896217553047319363780,
   unpack 65 1 9061974483283299357,
   unpack 62 1 1121328665686635649,
   unpack 58 1 41755716790866335,
   unpack 52 1 4248592142419329,
   unpack 45 1 32095803162574,
   unpack 49 1 465859899884485,
   unpack 45 1 31432678939248,
   unpack 43 1 8510302880977,
   unpack 42 1 1022216434021,
   unpack 74 1 2921511511269552639878,
   unpack 68 1 293673559547758853871,
   unpack 62 1 4450448609817976112,
   unpack 52 1 407832298707980,
   unpack 56 1 16912943190389469,
   unpack 53 1 7429945255237961,
   unpack 45 1 2377159253337,
   unpack 48 1 274776423284257,
   unpack 45 1 31649082862415,
   unpack 44 1 14298093845297,
   unpack 40 1 931464239660,
   unpack 40 1 902035148414,
   unpack 73 1 1314956808473978238102,
   unpack 66 1 56085635397156489344,
   unpack 57 1 33508167712099411,
   unpack 57 1 131073978607608647,
   unpack 55 1 3010519721341786,
   unpack 47 1 115842428349341,
   unpack 50 1 60505216072432,
   unpack 42 1 3611142977166,
   unpack 45 1 4764017259245,
   unpack 39 1 66946368861,
   unpack 41 1 470288640344,
   unpack 38 1 67266018369,
   unpack 38 1 46036092603,
   unpack 71 1 255865708462772902866,
   unpack 62 1 3984672048893183827,
   unpack 60 1 59322114583391110,
   unpack 57 1 130125044722268977,
   unpack 54 1 4063907359539676,
   unpack 51 1 2178700133116513,
   unpack 49 1 109901409676674,
   unpack 46 1 64930406962658,
   unpack 42 1 389154752233,
   unpack 42 1 3540221172495,
   unpack 35 1 27652835167,
   unpack 38 1 225240847910,
   unpack 35 1 4017006523,
   unpack 36 1 52594649772,
   unpack 71 1 555529878489897889706,
   unpack 62 1 3943091671177809650,
   unpack 60 1 118454410045763421,
   unpack 56 1 68983072634169722,
   unpack 53 1 292998911407837,
   unpack 51 1 1745421192129699,
   unpack 49 1 127722178905810,
   unpack 44 1 13275737300448,
   unpack 44 1 3979745422941,
   unpack 38 1 40488317151,
   unpack 39 1 21344409658,
   unpack 35 1 7960376742,
   unpack 36 1 3129611206,
   unpack 30 1 988413087,
   unpack 34 1 2986707169,
   unpack 69 1 102539365435207542114,
   unpack 62 1 4033424943139086561,
   unpack 59 1 45438583059775429,
   unpack 56 1 64699790512897535,
   unpack 53 1 1753536753346484,
   unpack 51 1 1705841588633102,
   unpack 48 1 64019119635748,
   unpack 45 1 27468253835466,
   unpack 42 1 932851947454,
   unpack 40 1 1064074413963,
   unpack 32 1 319927126,
   unpack 37 1 112417181926,
   unpack 34 1 1845080023,
   unpack 34 1 13843380698,
   unpack 30 1 174565306,
   unpack 31 1 2014447189,
   unpack 69 1 77427442458032814140,
   unpack 61 1 2023408673422527673,
   unpack 59 1 91606569080717687,
   unpack 55 1 34585718543273083,
   unpack 53 1 1986657375981929,
   unpack 50 1 894863416100206,
   unpack 47 1 9138163270137,
   unpack 43 1 7346336231046,
   unpack 42 1 164774452795,
   unpack 36 1 10970433458,
   unpack 38 1 28377278010,
   unpack 32 1 4051595261,
   unpack 35 1 2699134142,
   unpack 30 1 22999777,
   unpack 32 1 292959492,
   unpack 31 1 482241561,
   unpack 30 1 182317040,
   unpack 67 1 8772364281144995205,
   unpack 62 1 3566971461422040760,
   unpack 58 1 24577993166941007,
   unpack 55 1 31205207117214998,
   unpack 52 1 602020274814175,
   unpack 49 1 555034738529515,
   unpack 46 1 3551762251316,
   unpack 44 1 13247433282786,
   unpack 41 1 392662264888,
   unpack 39 1 453675121014,
   unpack 35 1 5424353606,
   unpack 36 1 53701317850,
   unpack 33 1 813237358,
   unpack 32 1 3729740382,
   unpack 29 1 444300726,
   unpack 31 1 1633392885,
   unpack 28 1 214275429,
   unpack 29 1 439406792,
   unpack 67 1 12522146684079000807,
   unpack 62 1 3788798787493260366,
   unpack 58 1 58056254726075069,
   unpack 54 1 17565974574958155,
   unpack 52 1 995703473998997,
   unpack 49 1 463115225418992,
   unpack 46 1 14635057732716,
   unpack 43 1 7065159621875,
   unpack 41 1 389570320439,
   unpack 36 1 54511865627,
   unpack 37 1 23881990357,
   unpack 33 1 7635141700,
   unpack 34 1 1907736353,
   unpack 30 1 209522778,
   unpack 30 1 194200536,
   unpack 29 1 411799165,
   unpack 28 1 39839907,
   unpack 27 1 20374928,
   unpack 28 1 57833221,
   unpack 66 1 302865746766045629,
   unpack 61 1 2285945640156727570,
   unpack 57 1 8340545276578728,
   unpack 54 1 15277313372184369,
   unpack 51 1 235690037901080,
   unpack 48 1 272875874732684,
   unpack 45 1 6472836019347,
   unpack 42 1 4383075494126,
   unpack 40 1 197779226312,
   unpack 38 1 215262867185,
   unpack 35 1 5523116261,
   unpack 35 1 27864556836,
   unpack 33 1 2137927756,
   unpack 30 1 1010777477,
   unpack 30 1 954447573,
   unpack 31 1 1688621006,
   unpack 28 1 231522661,
   unpack 30 1 822647000,
   unpack 28 1 226926425,
   unpack 28 1 245177112,
   unpack 66 1 3787996306418250908,
   unpack 61 1 1768398067127765220,
   unpack 57 1 24541702950083826,
   unpack 53 1 8408622023919161,
   unpack 51 1 555564163776800,
   unpack 48 1 214349423985287,
   unpack 44 1 728753614189,
   unpack 41 1 2108960613497,
   unpack 40 1 177627487979,
   unpack 36 1 67322051545,
   unpack 36 1 12056295617,
   unpack 34 1 13552389993,
   unpack 33 1 519080046,
   unpack 25 1 3386826,
   unpack 29 1 83965385,
   unpack 29 1 494003784,
   unpack 29 1 117635660,
   unpack 28 1 229732239,
   unpack 29 1 102276086,
   unpack 25 1 29085962,
   unpack 27 1 102603060,
   unpack 66 1 10081245618024578543,
   unpack 60 1 1013667579216491097,
   unpack 56 1 2083356854596254,
   unpack 52 1 4181935901937657,
   unpack 49 1 87500925001078,
   unpack 47 1 105928627022206,
   unpack 43 1 1727424334626,
   unpack 41 1 1736266923430,
   unpack 39 1 72055888151,
   unpack 37 1 130835851346,
   unpack 36 1 17025366380,
   unpack 35 1 29436468112,
   unpack 33 1 1231274609,
   unpack 32 1 3597352710,
   unpack 22 1 3883367,
   unpack 30 1 939485209,
   unpack 29 1 75599346,
   unpack 30 1 897370319,
   unpack 30 1 218284159,
   unpack 30 1 933087330,
   unpack 29 1 81160684,
   unpack 27 1 104532896,
   unpack 66 1 9638314105283473041,
   unpack 61 1 1744280881279350872,
   unpack 56 1 6127863634364871,
   unpack 51 1 1931345763198203,
   unpack 47 1 579252489656,
   unpack 46 1 54018815642882,
   unpack 42 1 175153848531,
   unpack 40 1 839972020398,
   unpack 38 1 29415899729,
   unpack 36 1 56465783628,
   unpack 35 1 4838507841,
   unpack 34 1 15275652348,
   unpack 34 1 3593846929,
   unpack 33 1 6974725668,
   unpack 32 1 510096089,
   unpack 32 1 3384918432,
   unpack 32 1 1007057333,
   unpack 32 1 3255230035,
   unpack 31 1 104906188,
   unpack 31 1 2033497563,
   unpack 31 1 116704435,
   unpack 31 1 1655919141,
   unpack 31 1 479180663,
   unpack 66 1 9120749150447242958,
   unpack 61 1 2089566498733451749,
   unpack 56 1 1813750877182320,
   unpack 51 1 2165017450878705,
   unpack 47 1 28190885535264,
   unpack 46 1 59545634294532,
   unpack 43 1 1857349687304,
   unpack 40 1 830580428956,
   unpack 39 1 102493076226,
   unpack 32 1 284798388,
   unpack 34 1 4290808403,
   unpack 33 1 8426473354,
   unpack 33 1 2147289390,
   unpack 33 1 7956895363,
   unpack 32 1 712555913,
   unpack 31 1 2109039372,
   unpack 31 1 75572893,
   unpack 31 1 1842873649,
   unpack 31 1 280693334,
   unpack 30 1 1022394138,
   unpack 30 1 92534676,
   unpack 31 1 1856889994,
   unpack 29 1 63979045,
   unpack 31 1 1786532164,
   unpack 67 1 34098437483409204503,
   unpack 62 1 3978061930096950833,
   unpack 57 1 16788896692411110,
   unpack 53 1 7057444302264042,
   unpack 48 1 15516644784008,
   unpack 46 1 67853726830913,
   unpack 44 1 3497391221265,
   unpack 41 1 2058665791226,
   unpack 39 1 6635075615,
   unpack 36 1 60544417889,
   unpack 25 1 25861757,
   unpack 30 1 819582742,
   unpack 33 1 1447824829,
   unpack 34 1 13817424254,
   unpack 33 1 850565032,
   unpack 32 1 3721064455,
   unpack 32 1 901384650,
   unpack 32 1 3568492290,
   unpack 32 1 911068265,
   unpack 32 1 3364458956,
   unpack 31 1 472194231,
   unpack 31 1 1861559484,
   unpack 32 1 41331197,
   unpack 32 1 3698898784,
   unpack 31 1 2435455,
   unpack 68 1 33582259106642115793,
   unpack 64 1 13838057673820596099,
   unpack 58 1 35416348125019247,
   unpack 55 1 27671698433439701,
   unpack 50 1 77267936160547,
   unpack 44 1 16956338561436,
   unpack 45 1 522987950276,
   unpack 42 1 4369276651064,
   unpack 40 1 133813333406,
   unpack 36 1 59679868180,
   unpack 37 1 30695243800,
   unpack 32 1 3687566562,
   unpack 34 1 3071339428,
   unpack 36 1 52153849684,
   unpack 35 1 3138115157,
   unpack 35 1 26254067569,
   unpack 35 1 8389625991,
   unpack 35 1 25975510697,
   unpack 34 1 1422697940,
   unpack 34 1 15049886733,
   unpack 34 1 3284363282,
   unpack 33 1 7865654951,
   unpack 33 1 532462209,
   unpack 33 1 8547304947,
   unpack 30 1 993731058,
   unpack 32 1 163604140,
   unpack 70 1 58546597914913655820,
   unpack 65 1 32962589928806323305,
   unpack 59 1 47543135558716225,
   unpack 57 1 109965932328587510,
   unpack 47 1 136655859214555,
   unpack 48 1 272814251554867,
   unpack 46 1 14005053315933,
   unpack 45 1 32362343782588,
   unpack 36 1 56182624097,
   unpack 39 1 532899075218,
   unpack 36 1 9413572728,
   unpack 36 1 2471126569,
   unpack 37 1 103423920248,
   unpack 36 1 52329274121,
   unpack 35 1 7911636956,
   unpack 31 1 308770284,
   unpack 33 1 6467076875,
   unpack 31 1 2091799220,
   unpack 32 1 660796063,
   unpack 33 1 7795755743,
   unpack 33 1 7343248783,
   unpack 33 1 1605059032,
   unpack 30 1 196664848,
   unpack 35 1 28476346242,
   unpack 34 1 922603033,
   unpack 36 1 5067723901,
   unpack 38 1 226153957181,
   unpack 73 1 1861454483606445920075,
   unpack 67 1 114627661401137874177,
   unpack 61 1 202369580732846780,
   unpack 57 1 135729993823905790,
   unpack 51 1 2092179398068194,
   unpack 51 1 1780592241656911,
   unpack 48 1 62289121309671,
   unpack 46 1 60912954084567,
   unpack 40 1 252717476726,
   unpack 37 1 110432309868,
   unpack 38 1 30968869827,
   unpack 39 1 437119880878,
   unpack 38 1 34921884505,
   unpack 39 1 419023843049,
   unpack 39 1 136642263486,
   unpack 38 1 269262903433,
   unpack 38 1 6018605749,
   unpack 39 1 413056417867,
   unpack 38 1 7656119709,
   unpack 38 1 271677716141,
   unpack 38 1 1922895957,
   unpack 38 1 268372370632,
   unpack 38 1 6546980830,
   unpack 38 1 263286037341,
   unpack 38 1 6492801307,
   unpack 39 1 544693069199,
   unpack 38 1 272341801415,
   unpack 41 1 70176334864,
   unpack 75 1 8321667335923148985299,
   unpack 68 1 260617222572607924308,
   unpack 63 1 974050258556139863,
   unpack 58 1 237290111131137224,
   unpack 55 1 7084161759791380,
   unpack 52 1 3615934873369611,
   unpack 51 1 448045446041296,
   unpack 47 1 131711882332203,
   unpack 44 1 1636998868345,
   unpack 40 1 1078408411248,
   unpack 38 1 268827148814,
   unpack 41 1 1919876872941,
   unpack 39 1 16060560908,
   unpack 38 1 34973324058,
   unpack 37 1 116957496749,
   unpack 33 1 8282814668,
   unpack 37 1 31729858181,
   unpack 37 1 117557031665,
   unpack 35 1 3210025789,
   unpack 34 1 13586250013,
   unpack 35 1 4994032494,
   unpack 36 1 4062776091,
   unpack 38 1 43377358101,
   unpack 39 1 427554359408,
   unpack 39 1 111322196446,
   unpack 40 1 846560868619,
   unpack 43 1 1822427939993,
   unpack 42 1 3369957331220,
   unpack 45 1 7261130756850,
   unpack 77 1 36966831171832068703134,
   unpack 70 1 935798207515562376860,
   unpack 65 1 4025483634230532100,
   unpack 62 1 3517460879198259253,
   unpack 58 1 27554200213657076,
   unpack 55 1 34459028592449445,
   unpack 54 1 4237400229732522,
   unpack 52 1 3842962980533699,
   unpack 50 1 222313794680196,
   unpack 47 1 128807586561041,
   unpack 46 1 13273377364669,
   unpack 46 1 53738143412608,
   unpack 46 1 16711811703409,
   unpack 46 1 54715696654468,
   unpack 46 1 16700692307556,
   unpack 45 1 35098261780156,
   unpack 46 1 17252731757322,
   unpack 46 1 52906182265244,
   unpack 46 1 17038323756014,
   unpack 46 1 53659412795210,
   unpack 46 1 15823092457215,
   unpack 46 1 53350371575895,
   unpack 45 1 5106086757039,
   unpack 45 1 27610277642603,
   unpack 45 1 2132083354501,
   unpack 47 1 109940220525599,
   unpack 48 1 21380264497786,
   unpack 49 1 484366764477173,
   unpack 49 1 25818429913915,
   unpack 50 1 948217043203014]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 40 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 40 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 40 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 40 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 40 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 40 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 40 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 40 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 40 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 40 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 40 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 40 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 40 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 40 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 40 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 40 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 40 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 40 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 40 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 40 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 40 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 40 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 40 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 40 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 40 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 40 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 40 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 40 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 40 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 40 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 40 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 40 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s40

namespace FermionOffset.Pt30s41

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 1017450423704257554848585830289076,
   unpack 106 1 102029675585847376989749281227,
   unpack 100 1 1258382334668970413504402514463,
   unpack 103 1 824272244133608361218850662047,
   unpack 94 1 1441547209985456265415290298,
   unpack 92 1 125958328285209145122330229,
   unpack 99 1 142799757004832760419934091644,
   unpack 93 1 8694841637552478890132737534,
   unpack 89 1 103375753984988367023709151,
   unpack 82 1 4335851566730624111378922,
   unpack 97 1 16790694608438426100116259290,
   unpack 88 1 259460571424057008548751229,
   unpack 86 1 4883846001990837009039103,
   unpack 81 1 238634758294244153363545,
   unpack 77 1 11064156484760532149233,
   unpack 92 1 697682252934177302572912170,
   unpack 88 1 237079450244175097716625964,
   unpack 82 1 465381696943625419119360,
   unpack 77 1 12879614992595143732529,
   unpack 72 1 148626649819948988385,
   unpack 73 1 7099293455783879866469,
   unpack 91 1 411951798465092793154815353,
   unpack 84 1 15262104316841815322672387,
   unpack 79 1 64054971598744377407823,
   unpack 74 1 110671724818786807882,
   unpack 72 1 397985053395423825983,
   unpack 68 1 287307547933893081233,
   unpack 67 1 16431965663157689463,
   unpack 88 1 28782226928765274558804712,
   unpack 82 1 3804917211846699347162297,
   unpack 76 1 74457624469470752106402,
   unpack 74 1 14526204278911530308709,
   unpack 71 1 1777600612831908154877,
   unpack 68 1 284859433242295697625,
   unpack 65 1 28523935453185874288,
   unpack 63 1 7264998230451732393,
   unpack 85 1 1566652576603697313820845,
   unpack 78 1 279109082075275064599750,
   unpack 75 1 5735600008052392244660,
   unpack 71 1 262722999247894073175,
   unpack 67 1 14553160072278365997,
   unpack 64 1 15141005818287355804,
   unpack 57 1 142229424302066574,
   unpack 59 1 456448057872644771,
   unpack 55 1 7736490615735635,
   unpack 84 1 3609967150097390286329498,
   unpack 78 1 239776810761704865473591,
   unpack 72 1 3882259205567592970874,
   unpack 68 1 278850652968818672950,
   unpack 65 1 35343714955920438266,
   unpack 64 1 14049736970043496368,
   unpack 60 1 1049590848040078130,
   unpack 58 1 250010887103038721,
   unpack 55 1 27805740763842405,
   unpack 53 1 6884355223572143,
   unpack 82 1 347526621848350210588532,
   unpack 76 1 61265404581526396114661,
   unpack 71 1 453629482961397773574,
   unpack 68 1 58873416305301276652,
   unpack 64 1 70439878331507325,
   unpack 57 1 143248566281290093,
   unpack 57 1 23215469750669886,
   unpack 55 1 28369055637814996,
   unpack 48 1 38178863162483,
   unpack 49 1 493047462984705,
   unpack 49 1 70942191123695,
   unpack 80 1 100123967621524487825445,
   unpack 75 1 28914347629745874458734,
   unpack 68 1 234539468766063352101,
   unpack 61 1 109943725671716688,
   unpack 62 1 715822093723245459,
   unpack 59 1 444009245859132253,
   unpack 55 1 2419076788175953,
   unpack 55 1 27152773977666617,
   unpack 51 1 1916075461598952,
   unpack 50 1 1044367046315878,
   unpack 46 1 60976011515520,
   unpack 47 1 127704823271812,
   unpack 79 1 39368476264131280278674,
   unpack 72 1 3841946690875914846091,
   unpack 66 1 964377778462687910,
   unpack 63 1 8365375877343811806,
   unpack 61 1 179065181349785987,
   unpack 55 1 7230016199770971,
   unpack 57 1 34889514161266036,
   unpack 50 1 930669384490505,
   unpack 51 1 124988999579964,
   unpack 47 1 35080270701992,
   unpack 48 1 65517919762999,
   unpack 43 1 1154775699508,
   unpack 45 1 4350029227221,
   unpack 78 1 49535372710973035977004,
   unpack 69 1 552455634427635889564,
   unpack 66 1 6035514224850469916,
   unpack 64 1 14718503463589572645,
   unpack 59 1 77588939491076222,
   unpack 58 1 232870311591613571,
   unpack 55 1 7248882549372241,
   unpack 53 1 7660238535611195,
   unpack 48 1 31482609775064,
   unpack 48 1 265977811678847,
   unpack 43 1 1499991220936,
   unpack 45 1 30177096397964,
   unpack 42 1 933533430790,
   unpack 42 1 4295137246939,
   unpack 77 1 19769920552555580051834,
   unpack 68 1 230748439146303772066,
   unpack 67 1 32517674903300617999,
   unpack 63 1 7002934052080158848,
   unpack 60 1 233719100372169116,
   unpack 57 1 119709293414501386,
   unpack 55 1 4136946541574724,
   unpack 51 1 1715422172899770,
   unpack 50 1 149113244210196,
   unpack 44 1 3174878665613,
   unpack 46 1 9770729510068,
   unpack 41 1 2072316576856,
   unpack 43 1 1321160733429,
   unpack 39 1 445825667067,
   unpack 40 1 176525317915,
   unpack 76 1 18665938231984414888770,
   unpack 68 1 287262743106117758220,
   unpack 66 1 12303287243257415141,
   unpack 63 1 7055770515228086015,
   unpack 59 1 107184833647261568,
   unpack 57 1 123274393492367165,
   unpack 54 1 2634440218608277,
   unpack 51 1 2187167953054917,
   unpack 48 1 39692688608759,
   unpack 47 1 111934945817582,
   unpack 43 1 532987679266,
   unpack 44 1 13225052570674,
   unpack 41 1 158172221762,
   unpack 40 1 1049691227434,
   unpack 38 1 26359451287,
   unpack 37 1 115356534152,
   unpack 75 1 3572423128834270424722,
   unpack 68 1 266939674127458376860,
   unpack 66 1 16186833600765784205,
   unpack 61 1 2282147683731587688,
   unpack 59 1 96365482866248226,
   unpack 56 1 66437922355930767,
   unpack 54 1 3988308773244252,
   unpack 50 1 948665471090827,
   unpack 48 1 2339197537676,
   unpack 43 1 7974598465341,
   unpack 45 1 8622590024672,
   unpack 42 1 3519985433899,
   unpack 41 1 169885991109,
   unpack 38 1 265057945719,
   unpack 38 1 35361540438,
   unpack 35 1 31188777591,
   unpack 36 1 11598779083,
   unpack 74 1 2395370462370755480542,
   unpack 68 1 286890807470503443504,
   unpack 65 1 5274268631691056945,
   unpack 61 1 2043346148487429756,
   unpack 58 1 11342270835333853,
   unpack 56 1 59732136943734773,
   unpack 53 1 1935741288598388,
   unpack 50 1 1012237368135304,
   unpack 47 1 21144501721102,
   unpack 45 1 29680158363307,
   unpack 43 1 1533064029680,
   unpack 42 1 3534185762033,
   unpack 40 1 190833568435,
   unpack 38 1 258273731896,
   unpack 35 1 29265008675,
   unpack 37 1 112245783650,
   unpack 35 1 32141721679,
   unpack 36 1 58874582918,
   unpack 74 1 3209754995861526162129,
   unpack 68 1 291983366265494983705,
   unpack 64 1 492575441847897514,
   unpack 60 1 1053283512244605366,
   unpack 58 1 20010171588272048,
   unpack 55 1 32580538180585238,
   unpack 52 1 307971047088661,
   unpack 49 1 555890553412979,
   unpack 47 1 21699961106863,
   unpack 44 1 13829611587678,
   unpack 43 1 830834750097,
   unpack 40 1 1080825316910,
   unpack 40 1 95404595292,
   unpack 37 1 2388711328,
   unpack 37 1 81767075,
   unpack 32 1 3719925935,
   unpack 36 1 8871040992,
   unpack 34 1 3998676627,
   unpack 35 1 3417834073,
   unpack 72 1 41547563219486695171,
   unpack 68 1 265933478211643525159,
   unpack 64 1 3904176896540697820,
   unpack 60 1 991421017294056575,
   unpack 58 1 69002144058600079,
   unpack 55 1 29330937208827400,
   unpack 51 1 62080841185690,
   unpack 49 1 484930323142772,
   unpack 46 1 3602375107891,
   unpack 44 1 14022162484187,
   unpack 42 1 372787143676,
   unpack 41 1 2020393026647,
   unpack 38 1 1885198553,
   unpack 38 1 244057127683,
   unpack 36 1 57507943798,
   unpack 37 1 129737232527,
   unpack 34 1 13874512047,
   unpack 36 1 66993889574,
   unpack 33 1 294625173,
   unpack 35 1 29776130229,
   unpack 72 1 832003089925868058883,
   unpack 68 1 232968335039220537252,
   unpack 63 1 964935351439714237,
   unpack 59 1 534857232245453316,
   unpack 57 1 22646401601269744,
   unpack 54 1 14986312306809981,
   unpack 51 1 439657847847524,
   unpack 48 1 272349583407486,
   unpack 46 1 13266606785257,
   unpack 44 1 13450430252393,
   unpack 42 1 16131236083,
   unpack 41 1 1714178898799,
   unpack 39 1 950160830,
   unpack 36 1 60454488587,
   unpack 36 1 3279333722,
   unpack 35 1 33430405465,
   unpack 36 1 17162320120,
   unpack 35 1 31565377441,
   unpack 35 1 1674664809,
   unpack 35 1 26012252395,
   unpack 35 1 6753677600,
   unpack 72 1 865978091482516184610,
   unpack 68 1 228062533833006262120,
   unpack 63 1 2034377436497835258,
   unpack 59 1 446804926669866525,
   unpack 56 1 4842637611319680,
   unpack 53 1 7923839986816091,
   unpack 50 1 155655143943162,
   unpack 48 1 218078764856000,
   unpack 45 1 7137534178312,
   unpack 43 1 8764219075692,
   unpack 42 1 703079220584,
   unpack 41 1 1955372759468,
   unpack 39 1 44810455109,
   unpack 39 1 429458892185,
   unpack 35 1 2406565585,
   unpack 37 1 122938816818,
   unpack 36 1 15566818891,
   unpack 37 1 104079464427,
   unpack 36 1 13508170801,
   unpack 37 1 104413698487,
   unpack 35 1 1815471469,
   unpack 36 1 54131831906,
   unpack 72 1 603373363082219231573,
   unpack 68 1 226622936926514404695,
   unpack 63 1 1843219767117455893,
   unpack 59 1 464144809815751678,
   unpack 56 1 12759750582718497,
   unpack 52 1 4349626228127833,
   unpack 50 1 197099399695771,
   unpack 47 1 110249674935652,
   unpack 44 1 1309973285383,
   unpack 41 1 2044653371432,
   unpack 42 1 957999911836,
   unpack 40 1 1006050319059,
   unpack 40 1 199676066085,
   unpack 39 1 482100848289,
   unpack 38 1 46764842609,
   unpack 38 1 225304456288,
   unpack 37 1 5000847769,
   unpack 37 1 132981239790,
   unpack 37 1 18650393111,
   unpack 37 1 110942018946,
   unpack 37 1 19112984091,
   unpack 36 1 56479546683,
   unpack 36 1 4238254696,
   unpack 71 1 112178876981684876453,
   unpack 67 1 141572810375153289926,
   unpack 63 1 780487665045969927,
   unpack 59 1 561314215248129131,
   unpack 56 1 13875472342196532,
   unpack 53 1 6835519203912700,
   unpack 50 1 195118566661755,
   unpack 47 1 126525586710473,
   unpack 44 1 880694589051,
   unpack 42 1 3318302664209,
   unpack 40 1 201913695794,
   unpack 40 1 835424840742,
   unpack 40 1 270981938641,
   unpack 39 1 533636167819,
   unpack 38 1 25836927765,
   unpack 37 1 135145638944,
   unpack 37 1 15972496225,
   unpack 37 1 111274161424,
   unpack 36 1 5390041297,
   unpack 35 1 26347868532,
   unpack 30 1 1051527307,
   unpack 36 1 52051655518,
   unpack 34 1 16332502902,
   unpack 34 1 15482769156,
   unpack 72 1 777764203235648930232,
   unpack 68 1 261754678913089668073,
   unpack 64 1 2036604847951396132,
   unpack 60 1 1104751682029194592,
   unpack 56 1 2835084765640256,
   unpack 52 1 3965901222077232,
   unpack 50 1 16386158181829,
   unpack 48 1 266591792538434,
   unpack 46 1 14718282913215,
   unpack 41 1 2012815584712,
   unpack 41 1 192084179405,
   unpack 40 1 838629515593,
   unpack 41 1 537751297844,
   unpack 41 1 1788383826390,
   unpack 40 1 104957425553,
   unpack 40 1 831961983912,
   unpack 39 1 16751360243,
   unpack 39 1 477645242328,
   unpack 39 1 123434491197,
   unpack 38 1 250710600632,
   unpack 37 1 14739992599,
   unpack 36 1 59297705982,
   unpack 37 1 25453830070,
   unpack 36 1 2130235402,
   unpack 37 1 128384730850,
   unpack 74 1 3908251068568856389543,
   unpack 70 1 976126184429764204780,
   unpack 65 1 1840426064261021929,
   unpack 61 1 1932361996371853851,
   unpack 58 1 71532703590332769,
   unpack 50 1 102774416290644,
   unpack 51 1 51256739416717,
   unpack 50 1 915334435071725,
   unpack 46 1 6169890856668,
   unpack 44 1 15520997432768,
   unpack 41 1 44770953667,
   unpack 40 1 1021751499488,
   unpack 40 1 45985714338,
   unpack 42 1 3827053769604,
   unpack 41 1 89063206326,
   unpack 41 1 1875804323472,
   unpack 41 1 421195136012,
   unpack 41 1 1772603584069,
   unpack 41 1 528652256339,
   unpack 40 1 994322093841,
   unpack 40 1 212801201824,
   unpack 40 1 869390395570,
   unpack 39 1 22751475005,
   unpack 39 1 441022137569,
   unpack 39 1 428085853696,
   unpack 40 1 254712862950,
   unpack 77 1 28842535807946274776488,
   unpack 71 1 2270619790874936543147,
   unpack 65 1 1506384774349246864,
   unpack 63 1 7887003629837643219,
   unpack 58 1 234980114693390456,
   unpack 56 1 62479918908641556,
   unpack 49 1 534657608743880,
   unpack 51 1 2146591562199386,
   unpack 47 1 26779465602552,
   unpack 45 1 32162926667270,
   unpack 43 1 246174974902,
   unpack 43 1 1916653678989,
   unpack 41 1 2145957863800,
   unpack 41 1 1688584725016,
   unpack 41 1 145330633168,
   unpack 39 1 71781595493,
   unpack 40 1 224073305487,
   unpack 38 1 13268706,
   unpack 40 1 203252820779,
   unpack 38 1 266508069439,
   unpack 36 1 66303416881,
   unpack 37 1 19384847497,
   unpack 38 1 25404234968,
   unpack 41 1 1775874594875,
   unpack 39 1 33412659015,
   unpack 42 1 446360760638,
   unpack 39 1 465804748842,
   unpack 79 1 79931277083171413766887,
   unpack 73 1 7132518900513091681224,
   unpack 67 1 27640857471236522875,
   unpack 63 1 8671552358750416163,
   unpack 58 1 7890978242673889,
   unpack 56 1 66815669645371509,
   unpack 55 1 8999882301333386,
   unpack 51 1 2175913161703364,
   unpack 49 1 110098934375021,
   unpack 46 1 66474503632583,
   unpack 45 1 6533530348379,
   unpack 45 1 29502086380237,
   unpack 44 1 4098563379268,
   unpack 44 1 16278519380052,
   unpack 44 1 1535238360893,
   unpack 44 1 16165194676130,
   unpack 44 1 1480747965745,
   unpack 44 1 16045691970485,
   unpack 44 1 1710514945838,
   unpack 44 1 16108082962819,
   unpack 44 1 1780976448990,
   unpack 44 1 16293618578142,
   unpack 44 1 2428159207896,
   unpack 44 1 15836667978303,
   unpack 44 1 1560177482653,
   unpack 45 1 27707257976887,
   unpack 43 1 8719033612647,
   unpack 45 1 29912520064939,
   unpack 81 1 510540379525653252771169,
   unpack 74 1 15400624116929563213882,
   unpack 69 1 93058469763234960165,
   unpack 63 1 7424218597306553573,
   unpack 62 1 517839241252950739,
   unpack 58 1 252152446939857453,
   unpack 57 1 24153149910432625,
   unpack 54 1 16136928487939126,
   unpack 52 1 795207102396066,
   unpack 50 1 871198820265942,
   unpack 48 1 4900188197658,
   unpack 48 1 229678322503666,
   unpack 46 1 13796646505832,
   unpack 44 1 2077217649942,
   unpack 45 1 27351744137649,
   unpack 44 1 4104273035725,
   unpack 42 1 925493321686,
   unpack 43 1 7841492701206,
   unpack 43 1 968129835006,
   unpack 36 1 9937499107,
   unpack 43 1 8031622897737,
   unpack 44 1 2425327559577,
   unpack 42 1 3738586917934,
   unpack 45 1 32768207123849,
   unpack 47 1 34131188976313,
   unpack 48 1 270095641333383,
   unpack 49 1 41705888088821,
   unpack 49 1 440169158774698,
   unpack 49 1 124319515861881,
   unpack 82 1 133095656052863482934854,
   unpack 76 1 57999574899731985502362,
   unpack 71 1 426269508171067557732,
   unpack 68 1 238687605241416115822,
   unpack 64 1 1187462717686104760,
   unpack 62 1 4470346230749957057,
   unpack 60 1 220148019579032863,
   unpack 58 1 253454434125522371,
   unpack 56 1 10418333061493630,
   unpack 54 1 13921425572315255,
   unpack 52 1 342084190584720,
   unpack 52 1 3567202152244298,
   unpack 51 1 102419393696976,
   unpack 51 1 2107227582809446,
   unpack 51 1 116646148725250,
   unpack 51 1 2179586542774065,
   unpack 51 1 62741815827479,
   unpack 51 1 2155591958854852,
   unpack 51 1 91781029683508,
   unpack 51 1 2201511228865491,
   unpack 51 1 54052372274979,
   unpack 51 1 2088063254902814,
   unpack 51 1 242640428779940,
   unpack 51 1 2171348446742153,
   unpack 52 1 607734151973630,
   unpack 53 1 7683237963130668,
   unpack 54 1 4079193101687228,
   unpack 54 1 14181014648514747,
   unpack 53 1 2105741958990537,
   unpack 55 1 8543828319558468]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 41 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 41 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 41 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 41 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 41 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 41 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 41 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 41 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 41 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 41 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 41 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 41 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 41 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 41 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 41 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 41 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 41 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 41 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 41 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 41 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 41 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 41 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 41 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 41 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 41 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 41 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 41 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 41 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 41 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 41 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 41 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 41 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s41

namespace FermionOffset.Pt30s42

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 111 1 2298074214633706907132624082305024

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 105 1 2224202830145118626157561189213,
   unpack 100 1 239385693819651406851883012087,
   unpack 94 1 16089146084229224367623831221,
   unpack 96 1 7142232246054369551030362429,
   unpack 89 1 152903405057948727909701762,
   unpack 86 1 14881753167532615699711720,
   unpack 92 1 1232442401331659528923371932,
   unpack 87 1 120877569071479651712091701,
   unpack 82 1 553617744657831338729882,
   unpack 76 1 74987415447654865015445,
   unpack 90 1 88236867613572755570433892,
   unpack 82 1 4788453895649632956568516,
   unpack 80 1 287872637421553084869173,
   unpack 73 1 516538131597066754069,
   unpack 70 1 239758047028511324800,
   unpack 86 1 16397710490112167075970917,
   unpack 81 1 2103827174819100564469805,
   unpack 76 1 17767314080848560549438,
   unpack 67 1 1846387033520985657,
   unpack 66 1 17113785922972452418,
   unpack 66 1 63736558801309870785,
   unpack 84 1 575973089886452960104039,
   unpack 78 1 237399256474528421129465,
   unpack 72 1 616149362365746476319,
   unpack 66 1 15790925197964525888,
   unpack 65 1 4484657434374842782,
   unpack 62 1 4423806425681721835,
   unpack 60 1 161670607436130006,
   unpack 81 1 107092706910965467999669,
   unpack 75 1 31140515021738998448080,
   unpack 70 1 913163937368818775142,
   unpack 67 1 127334867814972221598,
   unpack 63 1 8660968931687773508,
   unpack 62 1 3560321715368575139,
   unpack 57 1 140961427663705956,
   unpack 56 1 56677441563105592,
   unpack 79 1 132304707923249728210404,
   unpack 71 1 2289367190465931314346,
   unpack 68 1 53440231355494167235,
   unpack 64 1 2893663982067666565,
   unpack 61 1 489641254041992765,
   unpack 57 1 136278649096012722,
   unpack 53 1 846541496740989,
   unpack 52 1 4105734583994194,
   unpack 48 1 34854351750985,
   unpack 77 1 12574720661812859999440,
   unpack 71 1 2308462464304555815412,
   unpack 64 1 16795543870030715519,
   unpack 59 1 471875477436600096,
   unpack 54 1 17123761091595672,
   unpack 57 1 109421656234464547,
   unpack 53 1 6949405218541436,
   unpack 51 1 2097091337292262,
   unpack 48 1 228675253835566,
   unpack 46 1 63855506505618,
   unpack 76 1 13202321707008830559046,
   unpack 69 1 590175573548590718287,
   unpack 63 1 269912032952917469,
   unpack 61 1 484945395099892848,
   unpack 58 1 55344273490610858,
   unpack 53 1 1823075918486031,
   unpack 51 1 107233001776309,
   unpack 46 1 53325760192122,
   unpack 46 1 16586305218156,
   unpack 43 1 6938942620687,
   unpack 43 1 867596544568,
   unpack 74 1 3004453958775513165457,
   unpack 68 1 236504226522638981744,
   unpack 61 1 1736774476047841129,
   unpack 56 1 58186191090801040,
   unpack 55 1 2884936796493661,
   unpack 52 1 3932384191721384,
   unpack 50 1 236983923810949,
   unpack 48 1 244733259694807,
   unpack 44 1 16354572317324,
   unpack 44 1 14000216824534,
   unpack 39 1 510108932460,
   unpack 41 1 1897127882116,
   unpack 73 1 1308720023191258579631,
   unpack 65 1 29400389380460070714,
   unpack 61 1 253220187604060708,
   unpack 52 1 1061714641031435,
   unpack 54 1 30546646844722,
   unpack 50 1 52242524618963,
   unpack 50 1 255304426679442,
   unpack 45 1 27211547218925,
   unpack 45 1 8453520284639,
   unpack 38 1 33067675444,
   unpack 41 1 339416114285,
   unpack 36 1 8106411239,
   unpack 38 1 4040555354,
   unpack 71 1 161536346937314028657,
   unpack 62 1 3732545731437140094,
   unpack 58 1 66040638382551730,
   unpack 57 1 122973304287352308,
   unpack 48 1 7664705080600,
   unpack 51 1 2099053252768636,
   unpack 48 1 46906848056647,
   unpack 47 1 105789209451041,
   unpack 39 1 2996680172,
   unpack 41 1 2116902016510,
   unpack 38 1 42526949883,
   unpack 38 1 273711260641,
   unpack 36 1 14006634626,
   unpack 36 1 52462020627,
   unpack 71 1 569547391663147307377,
   unpack 63 1 2234058410187542203,
   unpack 60 1 155013043532058955,
   unpack 53 1 8334775659187787,
   unpack 53 1 2206688004697699,
   unpack 49 1 431528932828469,
   unpack 48 1 53841717124190,
   unpack 44 1 14396387121263,
   unpack 43 1 1266516873999,
   unpack 35 1 5230355424,
   unpack 39 1 73565445956,
   unpack 36 1 54324480359,
   unpack 36 1 7457072192,
   unpack 34 1 13853371952,
   unpack 33 1 1398416792,
   unpack 69 1 69123680554534263268,
   unpack 60 1 141607902928703726,
   unpack 59 1 50182199139874071,
   unpack 55 1 29737922433459943,
   unpack 52 1 557814591217450,
   unpack 50 1 929271965417236,
   unpack 47 1 14877789540665,
   unpack 44 1 16928199810740,
   unpack 41 1 441370315051,
   unpack 39 1 493682620054,
   unpack 37 1 4720533632,
   unpack 36 1 65403390201,
   unpack 35 1 7696634126,
   unpack 33 1 8114541981,
   unpack 31 1 244920735,
   unpack 30 1 970447981,
   unpack 68 1 23346434294704618417,
   unpack 61 1 2114687865181015147,
   unpack 59 1 97072192867681256,
   unpack 55 1 27128076025134813,
   unpack 52 1 288865874543243,
   unpack 50 1 869303534299165,
   unpack 47 1 15365632479791,
   unpack 44 1 14453467052719,
   unpack 41 1 101169957290,
   unpack 35 1 27173596664,
   unpack 37 1 14344676006,
   unpack 35 1 28022027666,
   unpack 34 1 1880834891,
   unpack 32 1 3646568051,
   unpack 30 1 81180575,
   unpack 29 1 471365369,
   unpack 29 1 79372365,
   unpack 67 1 31302279481420652651,
   unpack 62 1 3918976952600719859,
   unpack 58 1 42299818485944118,
   unpack 54 1 15876783592545836,
   unpack 51 1 143136729604854,
   unpack 49 1 523362283448550,
   unpack 46 1 12797898750357,
   unpack 43 1 8788260670224,
   unpack 40 1 189586236206,
   unpack 37 1 111901349461,
   unpack 36 1 4090055162,
   unpack 35 1 26026627947,
   unpack 33 1 1797390137,
   unpack 32 1 3711857822,
   unpack 26 1 53055155,
   unpack 30 1 846376993,
   unpack 24 1 16478847,
   unpack 29 1 429523281,
   unpack 66 1 13364633454685292786,
   unpack 62 1 3728884320225339221,
   unpack 57 1 15595247579407250,
   unpack 53 1 7974295646920335,
   unpack 51 1 280129431635221,
   unpack 48 1 269351217675205,
   unpack 45 1 2278698464926,
   unpack 43 1 6978493727382,
   unpack 39 1 8269401399,
   unpack 35 1 33548280791,
   unpack 36 1 9681457020,
   unpack 34 1 13087817962,
   unpack 33 1 1014333419,
   unpack 25 1 5763058,
   unpack 30 1 205237187,
   unpack 28 1 257751845,
   unpack 29 1 65809452,
   unpack 27 1 118725561,
   unpack 28 1 2547523,
   unpack 65 1 4480387758651579983,
   unpack 61 1 2140925595946068805,
   unpack 57 1 28634538597613799,
   unpack 53 1 6765235575717613,
   unpack 51 1 560398230594526,
   unpack 48 1 233526192067046,
   unpack 45 1 7944213925522,
   unpack 42 1 3839523794465,
   unpack 39 1 40617528328,
   unpack 35 1 27679653124,
   unpack 36 1 17031105508,
   unpack 34 1 14638721198,
   unpack 32 1 889455671,
   unpack 31 1 1830352428,
   unpack 29 1 507256999,
   unpack 30 1 857426108,
   unpack 26 1 65740473,
   unpack 29 1 445022096,
   unpack 26 1 4796006,
   unpack 28 1 242954067,
   unpack 65 1 4562936184379665352,
   unpack 61 1 1961325226800479067,
   unpack 56 1 8322068643754953,
   unpack 52 1 4227486513209025,
   unpack 50 1 144841425498472,
   unpack 47 1 123060809919633,
   unpack 44 1 1835709432242,
   unpack 41 1 2019776996493,
   unpack 38 1 36879366895,
   unpack 36 1 56134695308,
   unpack 35 1 1939204239,
   unpack 34 1 14574815932,
   unpack 32 1 163477788,
   unpack 30 1 1051166505,
   unpack 29 1 28334744,
   unpack 25 1 31535638,
   unpack 28 1 32337234,
   unpack 28 1 218811021,
   unpack 28 1 61561016,
   unpack 27 1 109807804,
   unpack 28 1 42347730,
   unpack 65 1 999384465694662129,
   unpack 61 1 2013877805519280630,
   unpack 55 1 2856767732015694,
   unpack 52 1 3825607637442548,
   unpack 50 1 185346152194922,
   unpack 46 1 68674296956352,
   unpack 44 1 1957687690390,
   unpack 41 1 1652648457090,
   unpack 37 1 26702835419,
   unpack 35 1 31620032799,
   unpack 34 1 1040965362,
   unpack 34 1 16758372443,
   unpack 32 1 587630409,
   unpack 32 1 3715752969,
   unpack 28 1 56027578,
   unpack 31 1 1679557297,
   unpack 29 1 74766240,
   unpack 30 1 808649573,
   unpack 28 1 34932253,
   unpack 29 1 485803755,
   unpack 28 1 43031083,
   unpack 27 1 125166065,
   unpack 65 1 3376473655442221606,
   unpack 61 1 1964757735552909751,
   unpack 56 1 15163815813589359,
   unpack 52 1 3693507021996900,
   unpack 49 1 11080040792198,
   unpack 46 1 56218083398774,
   unpack 43 1 285015010528,
   unpack 40 1 1030872511484,
   unpack 36 1 9895767676,
   unpack 31 1 2101512145,
   unpack 35 1 7666885351,
   unpack 34 1 13085191324,
   unpack 33 1 1736817678,
   unpack 32 1 3815249878,
   unpack 30 1 115276154,
   unpack 30 1 1003989011,
   unpack 30 1 211651854,
   unpack 30 1 869266622,
   unpack 29 1 114610855,
   unpack 28 1 246347924,
   unpack 29 1 66859262,
   unpack 26 1 63952491,
   unpack 27 1 3364493,
   unpack 65 1 8129382985458218986,
   unpack 61 1 1851208624193615180,
   unpack 56 1 280377142427651,
   unpack 53 1 7428703760354066,
   unpack 50 1 203698502077601,
   unpack 46 1 63408623793198,
   unpack 43 1 541940151915,
   unpack 41 1 1872743507252,
   unpack 37 1 15013628870,
   unpack 33 1 687932007,
   unpack 34 1 803523850,
   unpack 33 1 8341524173,
   unpack 33 1 865491781,
   unpack 33 1 6748825095,
   unpack 31 1 133686122,
   unpack 31 1 1709100158,
   unpack 30 1 158564111,
   unpack 29 1 519837371,
   unpack 28 1 37662732,
   unpack 25 1 4638692,
   unpack 28 1 265560067,
   unpack 27 1 573085,
   unpack 29 1 485277671,
   unpack 28 1 58995993,
   unpack 65 1 2925198169280368805,
   unpack 61 1 2295665329993355203,
   unpack 58 1 66801567211015025,
   unpack 54 1 15442839435353582,
   unpack 50 1 54981714009573,
   unpack 46 1 69107828816552,
   unpack 44 1 2753763201504,
   unpack 42 1 3709113699503,
   unpack 39 1 42837545837,
   unpack 34 1 1725989435,
   unpack 35 1 8463614356,
   unpack 34 1 14785536291,
   unpack 35 1 8481674896,
   unpack 34 1 15499882867,
   unpack 34 1 4042809401,
   unpack 33 1 7384364349,
   unpack 33 1 1921607244,
   unpack 32 1 3988546241,
   unpack 31 1 24004721,
   unpack 31 1 1635342102,
   unpack 29 1 107924528,
   unpack 29 1 113651784,
   unpack 31 1 1688711646,
   unpack 31 1 91278023,
   unpack 32 1 3501223585,
   unpack 67 1 15247060327885652265,
   unpack 63 1 8717445231058446604,
   unpack 59 1 113045831943162170,
   unpack 54 1 17064517819713362,
   unpack 51 1 235754392760463,
   unpack 45 1 33319401634942,
   unpack 45 1 2515957827726,
   unpack 44 1 13588371014690,
   unpack 39 1 97969801721,
   unpack 37 1 125815778595,
   unpack 30 1 807450405,
   unpack 32 1 606866112,
   unpack 34 1 3223028518,
   unpack 35 1 26255275863,
   unpack 34 1 2467836334,
   unpack 33 1 8246136467,
   unpack 33 1 1286632476,
   unpack 33 1 8361549782,
   unpack 33 1 1739235148,
   unpack 33 1 6755235920,
   unpack 32 1 423218653,
   unpack 33 1 6442994054,
   unpack 32 1 389056667,
   unpack 32 1 3489776866,
   unpack 31 1 1861909707,
   unpack 32 1 751050521,
   unpack 69 1 63940323119322795564,
   unpack 65 1 30455772532883394431,
   unpack 59 1 87081793297895322,
   unpack 54 1 17051300584654610,
   unpack 52 1 780809784352822,
   unpack 47 1 13399860695513,
   unpack 47 1 10468682629208,
   unpack 42 1 4114161490936,
   unpack 42 1 807713999895,
   unpack 38 1 212589010347,
   unpack 36 1 65413134247,
   unpack 37 1 112113243890,
   unpack 36 1 68423490409,
   unpack 36 1 58457697519,
   unpack 35 1 26270418327,
   unpack 35 1 27302323039,
   unpack 32 1 4247007314,
   unpack 33 1 7023749766,
   unpack 32 1 918265224,
   unpack 32 1 4060582275,
   unpack 31 1 122293236,
   unpack 30 1 862663998,
   unpack 33 1 1877367968,
   unpack 34 1 13195533254,
   unpack 31 1 308660223,
   unpack 34 1 2994764921,
   unpack 36 1 15621063623,
   unpack 72 1 696871210275747185971,
   unpack 66 1 58854003208958010647,
   unpack 60 1 144288448838168689,
   unpack 56 1 66121490449357485,
   unpack 51 1 2028787295911966,
   unpack 51 1 1786089321870712,
   unpack 48 1 44568205834727,
   unpack 45 1 32669578144747,
   unpack 44 1 4057177536181,
   unpack 39 1 541455255554,
   unpack 39 1 62928889169,
   unpack 36 1 61840152412,
   unpack 36 1 7914208211,
   unpack 31 1 442045626,
   unpack 34 1 1025068523,
   unpack 36 1 56049362496,
   unpack 36 1 15541547347,
   unpack 35 1 29981424552,
   unpack 35 1 3428574852,
   unpack 35 1 32760995313,
   unpack 35 1 1438130237,
   unpack 35 1 33240055584,
   unpack 33 1 1325318382,
   unpack 36 1 53912898633,
   unpack 36 1 12539194739,
   unpack 35 1 32001452495,
   unpack 37 1 31259598414,
   unpack 38 1 227114999491,
   unpack 73 1 290604933300538410556,
   unpack 67 1 113876893678803373683,
   unpack 62 1 1053497211872153471,
   unpack 57 1 135507339396613618,
   unpack 53 1 1357400111756692,
   unpack 53 1 7116441962734928,
   unpack 50 1 247736473074448,
   unpack 48 1 243070750684128,
   unpack 46 1 5205611579175,
   unpack 44 1 14436359249438,
   unpack 43 1 2029202977660,
   unpack 41 1 1834421200249,
   unpack 40 1 273737041166,
   unpack 38 1 48685004449,
   unpack 38 1 232622717440,
   unpack 38 1 50137761643,
   unpack 37 1 31484931385,
   unpack 37 1 104636747122,
   unpack 36 1 9188680819,
   unpack 34 1 4114643769,
   unpack 37 1 109391318765,
   unpack 35 1 3578000654,
   unpack 37 1 125953207612,
   unpack 37 1 117777454028,
   unpack 40 1 213001848466,
   unpack 42 1 3381165415083,
   unpack 42 1 83724017803,
   unpack 42 1 3582944091312,
   unpack 43 1 1031275196711,
   unpack 75 1 1830003387978640947050,
   unpack 68 1 280625905777935866640,
   unpack 64 1 1570021981480642881,
   unpack 60 1 1002755686309994017,
   unpack 58 1 55377718300423800,
   unpack 55 1 35879032217963974,
   unpack 53 1 918907109902634,
   unpack 51 1 2066050688996816,
   unpack 49 1 51370227120813,
   unpack 47 1 122741419575484,
   unpack 46 1 14837790119722,
   unpack 44 1 16498783451622,
   unpack 45 1 8199022299594,
   unpack 44 1 14147233287997,
   unpack 44 1 2036167281572,
   unpack 43 1 8669030274467,
   unpack 44 1 3051243548111,
   unpack 44 1 16219994458692,
   unpack 44 1 2479892986452,
   unpack 44 1 14488136928022,
   unpack 44 1 3212760866021,
   unpack 44 1 14231395960454,
   unpack 44 1 2556775792539,
   unpack 44 1 15226384386457,
   unpack 45 1 4999715946485,
   unpack 46 1 60376162757458,
   unpack 47 1 32805561278094,
   unpack 45 1 35058178365512,
   unpack 47 1 16748851063070,
   unpack 44 1 13282179365481]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 42 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 42 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 42 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 42 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 42 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 42 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 42 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 42 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 42 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 42 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 42 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 42 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 42 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 42 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 42 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 42 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 42 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 42 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 42 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 42 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 42 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 42 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 42 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 42 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 42 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 42 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 42 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 42 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 42 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 42 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 42 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 42 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s42

namespace FermionOffset.Pt30s43

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 114 1 20384593717069655257060992658440192

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 109 1 136007615834312996819764328089427,
   unpack 103 1 1199580229379310028201316337497,
   unpack 97 1 138711849252422656116767131394,
   unpack 99 1 11830100590214781876111369790,
   unpack 92 1 715330520337437146834490102,
   unpack 89 1 42397639957644367107151696,
   unpack 94 1 946660596339088206438208985,
   unpack 90 1 1060579845396729087759332049,
   unpack 85 1 2742480072539911442465761,
   unpack 80 1 988937527724939434987524,
   unpack 94 1 4837767620217910054293200553,
   unpack 86 1 64900865660775037451557334,
   unpack 83 1 2109076220331013690080001,
   unpack 76 1 15237450108566048125653,
   unpack 73 1 1072701970608730083574,
   unpack 89 1 32492603953634327977642292,
   unpack 84 1 18673782558966473016182456,
   unpack 79 1 123505591171913194469537,
   unpack 74 1 14476912197320709142790,
   unpack 70 1 939834953998750537220,
   unpack 69 1 586264990687883713223,
   unpack 87 1 3212751564472886193712258,
   unpack 81 1 2182610522514952455642846,
   unpack 76 1 14955691463086839939152,
   unpack 70 1 242691880452596368310,
   unpack 68 1 5745873008294896979,
   unpack 66 1 64769764328047995793,
   unpack 63 1 543152154317135608,
   unpack 85 1 7443414564875299116474507,
   unpack 79 1 473633273472490857251762,
   unpack 73 1 7675173171582327382193,
   unpack 70 1 1073984013011327554175,
   unpack 66 1 68112126426328931366,
   unpack 65 1 30799549336400036831,
   unpack 61 1 1785852306324636584,
   unpack 59 1 476650566518480393,
   unpack 82 1 432562872651069835908996,
   unpack 75 1 32919854124675648787085,
   unpack 71 1 371705725988897679850,
   unpack 67 1 18883676341232627099,
   unpack 64 1 761849453943715179,
   unpack 61 1 1764204736318266097,
   unpack 58 1 67922054579939416,
   unpack 55 1 29449617545039282,
   unpack 52 1 834196724386239,
   unpack 80 1 89529100561197537281305,
   unpack 75 1 28767561760097983803442,
   unpack 68 1 247069202602617819656,
   unpack 63 1 7332727859217044828,
   unpack 61 1 454541533999922680,
   unpack 59 1 542618586966256615,
   unpack 53 1 7105307271725946,
   unpack 54 1 15563445233990548,
   unpack 51 1 1776307995180413,
   unpack 50 1 952358441947357,
   unpack 79 1 38509078312997736619532,
   unpack 72 1 4085657972457888433664,
   unpack 67 1 23384412245017362523,
   unpack 64 1 3919232310302073326,
   unpack 61 1 352747579385248656,
   unpack 56 1 17165831205694955,
   unpack 55 1 5116815085516755,
   unpack 48 1 225541274204741,
   unpack 50 1 258293730478397,
   unpack 44 1 17493172844249,
   unpack 47 1 22289677945277,
   unpack 77 1 13966473757297601692079,
   unpack 71 1 2027773518752636874220,
   unpack 64 1 14898394007115529695,
   unpack 60 1 906761621416746054,
   unpack 57 1 7915308693135569,
   unpack 55 1 34872084348594455,
   unpack 52 1 1036795296669656,
   unpack 51 1 2065623017396970,
   unpack 46 1 66683253992926,
   unpack 47 1 130330633815886,
   unpack 41 1 343095122767,
   unpack 44 1 16705977298542,
   unpack 76 1 10353356111841145750840,
   unpack 68 1 229011048503302109208,
   unpack 64 1 1273602373577965544,
   unpack 58 1 9285037256326985,
   unpack 57 1 6516109079711212,
   unpack 53 1 2234899407125392,
   unpack 53 1 2042575356176118,
   unpack 47 1 130366875283003,
   unpack 48 1 44549799508302,
   unpack 41 1 1897128762468,
   unpack 44 1 306781772781,
   unpack 40 1 1018079579392,
   unpack 42 1 991654579937,
   unpack 75 1 8084760569880057531751,
   unpack 62 1 777743708323507771,
   unpack 62 1 13088207683344926,
   unpack 60 1 867936950778936367,
   unpack 53 1 2235050094214611,
   unpack 54 1 15192195049928387,
   unpack 51 1 443014120303420,
   unpack 49 1 559891502970336,
   unpack 46 1 15983054651032,
   unpack 45 1 28139865150107,
   unpack 41 1 102080740211,
   unpack 42 1 3444025037826,
   unpack 39 1 71092324324,
   unpack 39 1 426494820975,
   unpack 74 1 4559902304695829816197,
   unpack 64 1 1171371344968022840,
   unpack 63 1 1348779694793206752,
   unpack 57 1 132237345501372340,
   unpack 56 1 14806843158742991,
   unpack 52 1 4385247267530031,
   unpack 51 1 307016277945777,
   unpack 47 1 134956687970414,
   unpack 46 1 3236475724262,
   unpack 41 1 1778564763315,
   unpack 42 1 430778884905,
   unpack 39 1 517876664067,
   unpack 39 1 59651255814,
   unpack 37 1 107553987907,
   unpack 36 1 13762715466,
   unpack 72 1 284823392310121391303,
   unpack 64 1 14088310090941219736,
   unpack 62 1 618361143556518271,
   unpack 58 1 280860688526604669,
   unpack 55 1 4636015073104894,
   unpack 53 1 8312552399020350,
   unpack 50 1 87919768909309,
   unpack 48 1 237343130823775,
   unpack 45 1 8767639278846,
   unpack 43 1 6898335671436,
   unpack 40 1 150379478942,
   unpack 40 1 845398716460,
   unpack 38 1 65489706273,
   unpack 36 1 64887520356,
   unpack 34 1 4282178778,
   unpack 33 1 8461872006,
   unpack 71 1 89912375246158293981,
   unpack 65 1 30805721359415208307,
   unpack 62 1 1005305689450959257,
   unpack 57 1 123126586263984302,
   unpack 55 1 5968847005075734,
   unpack 52 1 3986255889278924,
   unpack 50 1 241946914850740,
   unpack 47 1 105952715993375,
   unpack 44 1 239145473127,
   unpack 39 1 449496806740,
   unpack 40 1 39943851731,
   unpack 38 1 211587432221,
   unpack 38 1 60397421823,
   unpack 34 1 17155325453,
   unpack 34 1 470001725,
   unpack 31 1 302198667,
   unpack 33 1 2012480178,
   unpack 69 1 42359575921649105377,
   unpack 65 1 32348310115140539161,
   unpack 61 1 434039056130387203,
   unpack 57 1 132440897011426053,
   unpack 55 1 8145098540918187,
   unpack 52 1 4067041889226496,
   unpack 49 1 33227556923710,
   unpack 47 1 108947234342736,
   unpack 43 1 280804042212,
   unpack 40 1 1000714668632,
   unpack 39 1 87103286169,
   unpack 38 1 232337689271,
   unpack 36 1 10449349171,
   unpack 35 1 33421799088,
   unpack 30 1 1021784799,
   unpack 34 1 13237711933,
   unpack 31 1 2134032700,
   unpack 32 1 4241200676,
   unpack 69 1 144633567773944750972,
   unpack 65 1 28462226765698593308,
   unpack 60 1 124033810528707363,
   unpack 56 1 70840601912265213,
   unpack 54 1 1579234864782626,
   unpack 52 1 3447599632308597,
   unpack 49 1 118557080818609,
   unpack 46 1 62965572243204,
   unpack 43 1 1138577802314,
   unpack 39 1 519621124090,
   unpack 39 1 121283257115,
   unpack 37 1 106312505642,
   unpack 36 1 5488545480,
   unpack 33 1 7886426705,
   unpack 34 1 3775430713,
   unpack 31 1 1852497027,
   unpack 32 1 144566827,
   unpack 29 1 503584009,
   unpack 32 1 868980678,
   unpack 68 1 48729437162603083359,
   unpack 64 1 16145380433308081489,
   unpack 60 1 251032617635284957,
   unpack 56 1 59722757367712529,
   unpack 54 1 4406293792195951,
   unpack 51 1 1807997893838928,
   unpack 48 1 44702296295574,
   unpack 45 1 31721265492399,
   unpack 42 1 328659893572,
   unpack 39 1 534118537030,
   unpack 38 1 34083387790,
   unpack 37 1 122419771956,
   unpack 35 1 3283589759,
   unpack 35 1 25867452653,
   unpack 31 1 168048509,
   unpack 33 1 6970371890,
   unpack 30 1 98788552,
   unpack 32 1 3614990614,
   unpack 30 1 189079700,
   unpack 31 1 1991749046,
   unpack 68 1 62742804526224163587,
   unpack 64 1 14843347955472556486,
   unpack 59 1 34262998411896747,
   unpack 56 1 55423118402156835,
   unpack 53 1 911517345631802,
   unpack 50 1 1077394624231274,
   unpack 48 1 70245951233054,
   unpack 45 1 27162444146933,
   unpack 41 1 212652442325,
   unpack 39 1 421869420527,
   unpack 38 1 42748373105,
   unpack 37 1 108087749148,
   unpack 36 1 15049523139,
   unpack 34 1 14686407696,
   unpack 33 1 1319432565,
   unpack 32 1 3835505727,
   unpack 32 1 903310663,
   unpack 31 1 2002242054,
   unpack 31 1 249886723,
   unpack 30 1 935456673,
   unpack 31 1 486620190,
   unpack 68 1 58014757113156024031,
   unpack 64 1 14781173359725292734,
   unpack 59 1 58507058625545532,
   unpack 55 1 34586517128755200,
   unpack 53 1 2113240541792588,
   unpack 49 1 552110101934450,
   unpack 47 1 27908959739219,
   unpack 43 1 7855818630715,
   unpack 40 1 159284682330,
   unpack 38 1 226053184349,
   unpack 37 1 1296026571,
   unpack 37 1 117572819711,
   unpack 35 1 2480353675,
   unpack 35 1 27295880054,
   unpack 32 1 157901504,
   unpack 33 1 7185943157,
   unpack 32 1 699934472,
   unpack 32 1 3713348492,
   unpack 31 1 285120373,
   unpack 32 1 3251177916,
   unpack 30 1 175856150,
   unpack 30 1 952767094,
   unpack 68 1 54279338410977480107,
   unpack 64 1 15218006624973672268,
   unpack 60 1 278546335726949398,
   unpack 56 1 59298234638039828,
   unpack 53 1 1964088451286419,
   unpack 50 1 852657210172361,
   unpack 47 1 20526970676038,
   unpack 43 1 7782085956314,
   unpack 38 1 40984950509,
   unpack 35 1 29778523027,
   unpack 37 1 13727357876,
   unpack 37 1 111007770485,
   unpack 36 1 13770833933,
   unpack 35 1 27794026597,
   unpack 33 1 1082702917,
   unpack 33 1 6557908192,
   unpack 32 1 532269709,
   unpack 32 1 3390907986,
   unpack 31 1 259270275,
   unpack 30 1 990357217,
   unpack 31 1 216838801,
   unpack 30 1 961779266,
   unpack 29 1 7207413,
   unpack 68 1 35577520809734433137,
   unpack 64 1 17405729191696750095,
   unpack 60 1 91345787257693566,
   unpack 56 1 69479078755437894,
   unpack 53 1 1380471122973854,
   unpack 50 1 884548788494442,
   unpack 47 1 21718056208807,
   unpack 44 1 15180948026322,
   unpack 41 1 512158498733,
   unpack 37 1 18463349437,
   unpack 36 1 8734778152,
   unpack 37 1 105304024172,
   unpack 36 1 9549550977,
   unpack 36 1 51770498541,
   unpack 34 1 2264331014,
   unpack 34 1 12921285277,
   unpack 32 1 69663548,
   unpack 32 1 3946080180,
   unpack 30 1 74508247,
   unpack 27 1 123988348,
   unpack 30 1 884736425,
   unpack 26 1 63357282,
   unpack 30 1 1025128798,
   unpack 30 1 205362693,
   unpack 69 1 64372775701235138105,
   unpack 65 1 34178884094158318478,
   unpack 61 1 341299610130640709,
   unpack 57 1 122834301444792352,
   unpack 53 1 656879449382640,
   unpack 50 1 858564015766753,
   unpack 48 1 57708291445934,
   unpack 45 1 30084527119317,
   unpack 42 1 496866311182,
   unpack 36 1 68461136142,
   unpack 37 1 106336922869,
   unpack 37 1 114709078508,
   unpack 37 1 32430960930,
   unpack 36 1 68356337182,
   unpack 36 1 13257989331,
   unpack 35 1 29551315644,
   unpack 35 1 6173653276,
   unpack 34 1 15279849463,
   unpack 34 1 2760070662,
   unpack 32 1 3907219524,
   unpack 32 1 852510894,
   unpack 25 1 1970840,
   unpack 32 1 3567386561,
   unpack 33 1 60102911,
   unpack 34 1 13028425746,
   unpack 71 1 520873161537721175154,
   unpack 66 1 72321521925136278886,
   unpack 62 1 1125051683979005026,
   unpack 57 1 132111516265659651,
   unpack 54 1 3926375422720661,
   unpack 50 1 1099743989737786,
   unpack 49 1 103833384444429,
   unpack 46 1 60586197618122,
   unpack 43 1 101265359364,
   unpack 40 1 885338425598,
   unpack 37 1 120534403369,
   unpack 36 1 64517609945,
   unpack 36 1 7701902502,
   unpack 37 1 119045577108,
   unpack 37 1 29976804353,
   unpack 36 1 58975904602,
   unpack 36 1 15726820230,
   unpack 35 1 34093992141,
   unpack 35 1 84373242,
   unpack 35 1 28029319760,
   unpack 35 1 7602750100,
   unpack 35 1 26988503056,
   unpack 35 1 6935219685,
   unpack 35 1 29140647936,
   unpack 33 1 8057568283,
   unpack 33 1 1995059652,
   unpack 73 1 526564796624793252668,
   unpack 67 1 146593359577952296153,
   unpack 62 1 443350502396159548,
   unpack 58 1 243957023023494167,
   unpack 50 1 384814661425,
   unpack 52 1 4218814464505733,
   unpack 50 1 261271933808312,
   unpack 47 1 118661959870613,
   unpack 45 1 3691661007994,
   unpack 41 1 1741805012800,
   unpack 40 1 141523193993,
   unpack 37 1 15015460120,
   unpack 31 1 449633795,
   unpack 37 1 118350265280,
   unpack 36 1 2582453395,
   unpack 37 1 120887117690,
   unpack 35 1 3919116973,
   unpack 36 1 65824171831,
   unpack 36 1 17051478612,
   unpack 36 1 59945219403,
   unpack 35 1 4810731051,
   unpack 35 1 29510928251,
   unpack 35 1 3653107183,
   unpack 36 1 67037505526,
   unpack 35 1 742619374,
   unpack 33 1 1735286970,
   unpack 37 1 32827391139,
   unpack 75 1 6472957817665842919211,
   unpack 68 1 289593552620483683876,
   unpack 63 1 1172855111417897351,
   unpack 59 1 468052543485149400,
   unpack 55 1 3536172186460776,
   unpack 53 1 8221133639794097,
   unpack 51 1 209338515090452,
   unpack 49 1 476262969102997,
   unpack 47 1 28622737856483,
   unpack 45 1 26861374193905,
   unpack 43 1 2121386964391,
   unpack 41 1 1662289410121,
   unpack 35 1 6989654578,
   unpack 36 1 60317405963,
   unpack 36 1 62665169393,
   unpack 38 1 241614566914,
   unpack 38 1 43281272342,
   unpack 38 1 229067180408,
   unpack 37 1 9932822658,
   unpack 37 1 124818641858,
   unpack 38 1 42405105377,
   unpack 37 1 109898404938,
   unpack 37 1 8865684053,
   unpack 36 1 52605131097,
   unpack 39 1 130148527359,
   unpack 39 1 440703965897,
   unpack 38 1 6009591028,
   unpack 40 1 853081679369,
   unpack 76 1 14984414720502024263070,
   unpack 70 1 934833528827859698544,
   unpack 65 1 9025242637359375738,
   unpack 61 1 1910341515996059539,
   unpack 58 1 47243051186081016,
   unpack 55 1 35510781708968052,
   unpack 53 1 338780484922656,
   unpack 51 1 2249841006173660,
   unpack 49 1 17323320585799,
   unpack 47 1 131563802473231,
   unpack 46 1 13850118727099,
   unpack 44 1 15931253869117,
   unpack 42 1 813327001213,
   unpack 40 1 67593970764,
   unpack 41 1 2053104522660,
   unpack 40 1 93692938140,
   unpack 39 1 64754989267,
   unpack 40 1 859576358543,
   unpack 39 1 61932793472,
   unpack 39 1 30722664168,
   unpack 39 1 454546639477,
   unpack 39 1 114914725681,
   unpack 40 1 166725010355,
   unpack 40 1 996716960854,
   unpack 41 1 359699847442,
   unpack 40 1 871629281145,
   unpack 42 1 3755982224503,
   unpack 44 1 4337409246782,
   unpack 45 1 27922030325453,
   unpack 78 1 55143289987847694278832,
   unpack 72 1 3632193027465203815198,
   unpack 67 1 12081894818013515677,
   unpack 64 1 15114954474088164482,
   unpack 61 1 378943550916564766,
   unpack 58 1 277200018847561922,
   unpack 56 1 8891781817983195,
   unpack 54 1 15393409389664470,
   unpack 52 1 679205814701993,
   unpack 50 1 907188920453477,
   unpack 48 1 24732287231702,
   unpack 47 1 131414610576286,
   unpack 47 1 26825065669687,
   unpack 46 1 66157030781437,
   unpack 47 1 34234236587297,
   unpack 46 1 67190965576315,
   unpack 47 1 30207134812530,
   unpack 46 1 66501623041069,
   unpack 47 1 30844825651048,
   unpack 47 1 108234050651812,
   unpack 46 1 3377748731281,
   unpack 46 1 69405285209768,
   unpack 46 1 5194429113675,
   unpack 47 1 117642614084449,
   unpack 47 1 4220007134058,
   unpack 47 1 139425342110799,
   unpack 47 1 31551867080364,
   unpack 47 1 27970484808822,
   unpack 49 1 13286927032548,
   unpack 52 1 231305011152097]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 43 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 43 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 43 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 43 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 43 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 43 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 43 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 43 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 43 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 43 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 43 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 43 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 43 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 43 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 43 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 43 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 43 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 43 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 43 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 43 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 43 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 43 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 43 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 43 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 43 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 43 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 43 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 43 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 43 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 43 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 43 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 43 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s43

namespace FermionOffset.Pt30s44

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 652739910496029161909356056880039,
   unpack 106 1 1920656556608786142094670005354,
   unpack 100 1 1231647452010256122809750080025,
   unpack 103 1 1970125657753794660140315090675,
   unpack 95 1 4588646707894367828647808491,
   unpack 93 1 2186593099275006810016000855,
   unpack 97 1 23368695833474400525474358458,
   unpack 93 1 8487880874737843437465986942,
   unpack 89 1 147487902629064287796066262,
   unpack 83 1 8093051279653771920645265,
   unpack 97 1 36949648900552513953062325600,
   unpack 90 1 959537208581555495967976232,
   unpack 86 1 14780495081526332263122310,
   unpack 78 1 2561820009238123684205,
   unpack 76 1 14206516632008383834657,
   unpack 93 1 1815637150258526733723107516,
   unpack 88 1 248543880484814119109695457,
   unpack 82 1 730799810067756926214542,
   unpack 77 1 140828622907608766205744,
   unpack 74 1 18745118376602344797763,
   unpack 73 1 7370621959593297829738,
   unpack 91 1 552520817963379622699150203,
   unpack 84 1 18990804941849443480338686,
   unpack 79 1 28521103151911273068208,
   unpack 74 1 679820148751031451737,
   unpack 71 1 47285709733285645365,
   unpack 69 1 500528601659143740852,
   unpack 66 1 3905525239259508018,
   unpack 88 1 29712373809777997692067925,
   unpack 82 1 4580910842231768095636497,
   unpack 76 1 66690327917938077579220,
   unpack 73 1 8317273741006542461152,
   unpack 69 1 503430128353216671569,
   unpack 68 1 251365410698951015154,
   unpack 64 1 14180063904459493058,
   unpack 62 1 4065032612072333280,
   unpack 86 1 14009083927328918808094059,
   unpack 79 1 458627838021776738767684,
   unpack 74 1 4648364541119840750333,
   unpack 70 1 158034341277170521817,
   unpack 68 1 53215897201870722563,
   unpack 63 1 8083889863019678661,
   unpack 62 1 833174002408227762,
   unpack 57 1 131182350514900380,
   unpack 57 1 34311178987807543,
   unpack 84 1 4533696784477649819774731,
   unpack 78 1 227194899058869565056940,
   unpack 72 1 3556459010647128949902,
   unpack 67 1 129607735531552778625,
   unpack 64 1 2562562778644117184,
   unpack 62 1 4315502305452550934,
   unpack 57 1 23906592897726757,
   unpack 57 1 135067268611855568,
   unpack 53 1 8655246712128782,
   unpack 54 1 13710263773828030,
   unpack 83 1 2399188942700799886360693,
   unpack 74 1 14918262780668760830360,
   unpack 70 1 71364580667656141716,
   unpack 66 1 1054372349460451084,
   unpack 64 1 3725525209172731820,
   unpack 59 1 112405215153690477,
   unpack 58 1 18459825569034837,
   unpack 53 1 1643792473114299,
   unpack 54 1 4171039813452277,
   unpack 48 1 253199408824811,
   unpack 50 1 61609110165073,
   unpack 81 1 517835996794015260688731,
   unpack 73 1 9429332627353877614319,
   unpack 66 1 61425819917545584127,
   unpack 65 1 29293354626190215814,
   unpack 61 1 1854192892459551118,
   unpack 59 1 548179993935160046,
   unpack 52 1 811062763712126,
   unpack 55 1 28569926773979477,
   unpack 49 1 69879343590283,
   unpack 51 1 1705229572880499,
   unpack 45 1 15900446544,
   unpack 47 1 123292363785843,
   unpack 79 1 38321149303418743329950,
   unpack 69 1 558661389296982726933,
   unpack 68 1 43446938834319199157,
   unpack 62 1 407354526869094745,
   unpack 60 1 58081528388700848,
   unpack 52 1 3790389673866189,
   unpack 56 1 12057933064232789,
   unpack 51 1 1832891920524449,
   unpack 51 1 20198601275659,
   unpack 47 1 111109658659450,
   unpack 48 1 68619796811708,
   unpack 43 1 8762162760543,
   unpack 44 1 1541419376507,
   unpack 78 1 59567855111841589242852,
   unpack 69 1 503379788812181605811,
   unpack 66 1 11363675327222855428,
   unpack 63 1 7360221290233859482,
   unpack 57 1 111171211045929962,
   unpack 57 1 129725382128021715,
   unpack 54 1 3906097361756792,
   unpack 53 1 6784914283250692,
   unpack 49 1 67249547569917,
   unpack 48 1 241763849637434,
   unpack 45 1 7980663333867,
   unpack 44 1 17255822775167,
   unpack 42 1 1096068282376,
   unpack 41 1 1974244093511,
   unpack 77 1 36252755885713345166073,
   unpack 68 1 274713802877219148315,
   unpack 66 1 7901554521123476036,
   unpack 61 1 1918833338848354216,
   unpack 59 1 117905590708899845,
   unpack 56 1 58107842615015826,
   unpack 54 1 1142346493089157,
   unpack 51 1 1851575286895642,
   unpack 50 1 271729933035235,
   unpack 44 1 13689907841038,
   unpack 45 1 6437476100449,
   unpack 42 1 3445738420925,
   unpack 42 1 892270495570,
   unpack 38 1 235420360030,
   unpack 39 1 89440369633,
   unpack 75 1 4639555988336168890793,
   unpack 69 1 443748250254024168236,
   unpack 65 1 6659105900879689692,
   unpack 62 1 3650179485575005915,
   unpack 57 1 1280474391814831,
   unpack 56 1 64160899989995149,
   unpack 53 1 1200984006323237,
   unpack 51 1 1923181540746485,
   unpack 48 1 50971233422303,
   unpack 46 1 64212170786763,
   unpack 43 1 1166671585917,
   unpack 42 1 4184615509175,
   unpack 40 1 165414355829,
   unpack 39 1 549280389975,
   unpack 36 1 10321957466,
   unpack 37 1 105290893649,
   unpack 74 1 2183036101928426234922,
   unpack 68 1 288169576550770396960,
   unpack 65 1 8550756108993673449,
   unpack 60 1 1011161278004551530,
   unpack 58 1 55063996674782675,
   unpack 55 1 33503167344387825,
   unpack 53 1 1499193716731044,
   unpack 50 1 977682568092193,
   unpack 48 1 63113834554078,
   unpack 42 1 769291167222,
   unpack 43 1 1151564692898,
   unpack 41 1 1873273038568,
   unpack 41 1 523075565963,
   unpack 38 1 226759408139,
   unpack 37 1 20392584068,
   unpack 32 1 832784277,
   unpack 36 1 14399009212,
   unpack 72 1 878391904339106400951,
   unpack 68 1 253661996783719547391,
   unpack 64 1 4035615654982401045,
   unpack 60 1 958904749531671038,
   unpack 58 1 70696956419310995,
   unpack 55 1 31205748666103671,
   unpack 52 1 76876466161312,
   unpack 49 1 547386710064108,
   unpack 47 1 28668904738294,
   unpack 44 1 16541576956029,
   unpack 41 1 428186043033,
   unpack 40 1 898854877307,
   unpack 37 1 31090611536,
   unpack 38 1 229898056584,
   unpack 36 1 14377927867,
   unpack 37 1 110392060347,
   unpack 34 1 13697754692,
   unpack 35 1 34291136232,
   unpack 72 1 993763688342243170780,
   unpack 67 1 140197467550773106020,
   unpack 63 1 1376426437998977261,
   unpack 60 1 899626169765418904,
   unpack 57 1 20224378721637628,
   unpack 54 1 17745517771600016,
   unpack 52 1 735810550428649,
   unpack 49 1 493436424876146,
   unpack 46 1 15027599327232,
   unpack 40 1 917975416208,
   unpack 41 1 217342694448,
   unpack 40 1 912048479001,
   unpack 40 1 268189082420,
   unpack 37 1 126077240947,
   unpack 36 1 3509974839,
   unpack 35 1 30514168383,
   unpack 35 1 75701992,
   unpack 30 1 193146521,
   unpack 34 1 828738960,
   unpack 71 1 206659240209831175838,
   unpack 67 1 131916483145678802086,
   unpack 63 1 1729807555944173822,
   unpack 59 1 544966426257172122,
   unpack 57 1 31891018508925912,
   unpack 54 1 15252856503523479,
   unpack 51 1 128668388188680,
   unpack 48 1 279138191144080,
   unpack 45 1 170198311032,
   unpack 43 1 8259891135827,
   unpack 41 1 517721693695,
   unpack 40 1 919505936292,
   unpack 38 1 33239668277,
   unpack 38 1 231914890311,
   unpack 36 1 10399631366,
   unpack 36 1 67580473032,
   unpack 31 1 1918051978,
   unpack 35 1 27646440449,
   unpack 34 1 3193349433,
   unpack 33 1 8051617819,
   unpack 72 1 988199321104771598428,
   unpack 67 1 131646355412062125777,
   unpack 63 1 2183123402231125155,
   unpack 59 1 505860193455250247,
   unpack 56 1 5254631279770645,
   unpack 54 1 13872382016279316,
   unpack 51 1 392098971023836,
   unpack 47 1 130513894235332,
   unpack 45 1 6844099081174,
   unpack 38 1 227045240666,
   unpack 41 1 468039230758,
   unpack 39 1 525325322961,
   unpack 39 1 108585101241,
   unpack 37 1 124616913487,
   unpack 37 1 31756627584,
   unpack 35 1 28605524095,
   unpack 35 1 4752956423,
   unpack 34 1 15610889249,
   unpack 34 1 2671753465,
   unpack 32 1 3683034055,
   unpack 34 1 3414460427,
   unpack 71 1 269796764969099446213,
   unpack 67 1 126676973263663165718,
   unpack 63 1 1934321560397911449,
   unpack 59 1 474868006758036545,
   unpack 56 1 11602280754834211,
   unpack 53 1 7726410309864280,
   unpack 50 1 131725280211104,
   unpack 46 1 69712961169037,
   unpack 41 1 45858830719,
   unpack 41 1 2001774758910,
   unpack 40 1 237505468743,
   unpack 40 1 852679539820,
   unpack 38 1 36451359975,
   unpack 38 1 227439299935,
   unpack 36 1 15665279675,
   unpack 36 1 54581253872,
   unpack 35 1 6915362862,
   unpack 35 1 26123539490,
   unpack 33 1 1986384941,
   unpack 34 1 16795592040,
   unpack 26 1 65202744,
   unpack 33 1 8255293937,
   unpack 71 1 90869074647982189340,
   unpack 67 1 131100308464931264469,
   unpack 63 1 1134354930653482571,
   unpack 59 1 547912038622809238,
   unpack 56 1 8375486495152886,
   unpack 53 1 7170910458909836,
   unpack 50 1 216283619316107,
   unpack 46 1 70069579355593,
   unpack 42 1 221280484142,
   unpack 41 1 2187880504646,
   unpack 39 1 5876201870,
   unpack 39 1 428353148258,
   unpack 39 1 84920206919,
   unpack 38 1 209846431688,
   unpack 36 1 2048229302,
   unpack 36 1 56207871445,
   unpack 36 1 15267302851,
   unpack 31 1 1674316232,
   unpack 35 1 2210446589,
   unpack 32 1 4059621116,
   unpack 34 1 3787586412,
   unpack 34 1 14408395253,
   unpack 30 1 90576060,
   unpack 72 1 451847512060217681580,
   unpack 68 1 229807940327926818204,
   unpack 63 1 390545696695695224,
   unpack 60 1 931547362718487837,
   unpack 56 1 3748296394443611,
   unpack 53 1 7785962246693474,
   unpack 50 1 78388408213422,
   unpack 47 1 120102106923847,
   unpack 43 1 1430381760710,
   unpack 38 1 228593651434,
   unpack 40 1 838403396730,
   unpack 40 1 965391295343,
   unpack 39 1 125447226520,
   unpack 38 1 229992430819,
   unpack 37 1 7650798709,
   unpack 36 1 65415001498,
   unpack 35 1 1663931516,
   unpack 35 1 29827183225,
   unpack 35 1 3462940164,
   unpack 32 1 378934187,
   unpack 34 1 4069430473,
   unpack 34 1 15494065890,
   unpack 32 1 4085204158,
   unpack 35 1 29284535451,
   unpack 73 1 1392663780805784957633,
   unpack 68 1 254232457739568313964,
   unpack 64 1 3369836301580586315,
   unpack 60 1 932653714966792241,
   unpack 57 1 35189865742042188,
   unpack 53 1 8759708208828158,
   unpack 51 1 506328310295193,
   unpack 47 1 130148152857079,
   unpack 45 1 778926209841,
   unpack 40 1 906000040413,
   unpack 39 1 505367548725,
   unpack 39 1 535633850444,
   unpack 39 1 77677332760,
   unpack 39 1 492562144917,
   unpack 38 1 33655691118,
   unpack 38 1 211540378823,
   unpack 37 1 15155735382,
   unpack 37 1 115807441334,
   unpack 36 1 11384557575,
   unpack 36 1 52132103151,
   unpack 35 1 6874897578,
   unpack 32 1 1070202013,
   unpack 36 1 54156900287,
   unpack 35 1 5064750925,
   unpack 36 1 67315903705,
   unpack 75 1 6487393745581894281982,
   unpack 68 1 293031585395669299760,
   unpack 64 1 1034397227495595564,
   unpack 61 1 1736897569749782879,
   unpack 56 1 12428218995088591,
   unpack 54 1 17677039614435668,
   unpack 51 1 365642141579197,
   unpack 49 1 437553424483056,
   unpack 47 1 22344021593322,
   unpack 43 1 90434650192,
   unpack 43 1 1623523725161,
   unpack 41 1 440371874333,
   unpack 41 1 546228400405,
   unpack 40 1 826359522204,
   unpack 39 1 75432366568,
   unpack 39 1 543635346126,
   unpack 37 1 5668128884,
   unpack 39 1 444917752935,
   unpack 37 1 22537060093,
   unpack 38 1 247235449361,
   unpack 34 1 16819881021,
   unpack 37 1 134917249275,
   unpack 34 1 13711883281,
   unpack 33 1 297236832,
   unpack 37 1 125000393301,
   unpack 38 1 41594377923,
   unpack 76 1 6184663982321187438292,
   unpack 69 1 577931461060471268581,
   unpack 65 1 3818134227003513592,
   unpack 61 1 1895194227428169575,
   unpack 58 1 66640333239441249,
   unpack 54 1 16317083939401787,
   unpack 53 1 1695020267731423,
   unpack 50 1 919081138139141,
   unpack 48 1 55753189924248,
   unpack 45 1 33843816587157,
   unpack 41 1 431012704930,
   unpack 42 1 3781685616687,
   unpack 39 1 40427210912,
   unpack 38 1 237146702089,
   unpack 40 1 122995066166,
   unpack 39 1 537797935544,
   unpack 40 1 253849194923,
   unpack 39 1 479714510816,
   unpack 36 1 6638957512,
   unpack 38 1 262234974150,
   unpack 38 1 50834787870,
   unpack 36 1 67345854773,
   unpack 38 1 206716116049,
   unpack 37 1 108455911461,
   unpack 35 1 7152863994,
   unpack 40 1 1023263795957,
   unpack 41 1 1748218486116,
   unpack 78 1 71245349107989598625273,
   unpack 70 1 1129937451412791893294,
   unpack 66 1 16469201800306703505,
   unpack 62 1 4558431587036602580,
   unpack 59 1 40406385210430517,
   unpack 55 1 35683366423558812,
   unpack 54 1 3222984701420188,
   unpack 52 1 3786752197999635,
   unpack 50 1 257291206651835,
   unpack 47 1 137782426400858,
   unpack 46 1 14684909589317,
   unpack 44 1 15880390090576,
   unpack 42 1 3780865372843,
   unpack 41 1 1715132735617,
   unpack 41 1 1710093716020,
   unpack 40 1 256471576291,
   unpack 41 1 111623166159,
   unpack 40 1 61232621915,
   unpack 41 1 270705067928,
   unpack 40 1 12159030679,
   unpack 40 1 135757885917,
   unpack 34 1 3300365374,
   unpack 39 1 496860450645,
   unpack 41 1 1866180003079,
   unpack 42 1 3389513743915,
   unpack 42 1 4391455609284,
   unpack 42 1 4103528177870,
   unpack 45 1 1022022814893,
   unpack 78 1 30134707249497138052972,
   unpack 72 1 3777214792818428338379,
   unpack 66 1 18084817872138245779,
   unpack 61 1 1867469304374346886,
   unpack 60 1 246687450625352677,
   unpack 57 1 123454132160864224,
   unpack 55 1 4455333213237515,
   unpack 53 1 7375685310773530,
   unpack 51 1 386679557013766,
   unpack 50 1 888972377367004,
   unpack 48 1 51393701731605,
   unpack 46 1 54421569106211,
   unpack 43 1 877387490957,
   unpack 43 1 799761861011,
   unpack 41 1 1896773592684,
   unpack 38 1 27413726633,
   unpack 40 1 1086585280274,
   unpack 42 1 3416546851853,
   unpack 40 1 1002075975439,
   unpack 37 1 135920717328,
   unpack 42 1 3726975865153,
   unpack 42 1 3310254421424,
   unpack 43 1 1087341712617,
   unpack 44 1 13337109673249,
   unpack 45 1 30339238199256,
   unpack 46 1 5040367932558,
   unpack 48 1 261253762227157,
   unpack 50 1 261663250275830,
   unpack 51 1 1883101300086553,
   unpack 80 1 21271046753872726569127,
   unpack 74 1 17653055630348841164167,
   unpack 70 1 171187361160134277319,
   unpack 67 1 113138871440528405599,
   unpack 64 1 2637084084850571634,
   unpack 62 1 3558293970415662823,
   unpack 59 1 93483868449080514,
   unpack 56 1 63098704173663751,
   unpack 55 1 8912548316792601,
   unpack 53 1 7665010152196034,
   unpack 51 1 528382318215880,
   unpack 49 1 529238133482857,
   unpack 49 1 2247629199296,
   unpack 49 1 509137751454133,
   unpack 49 1 76828017143253,
   unpack 49 1 503637234645103,
   unpack 49 1 63415501158704,
   unpack 49 1 482991838153440,
   unpack 49 1 63287750113702,
   unpack 49 1 488678843138206,
   unpack 49 1 71827218843167,
   unpack 49 1 500302604023757,
   unpack 49 1 72173197687407,
   unpack 49 1 542101273292720,
   unpack 50 1 260406929845737,
   unpack 49 1 437343016497927,
   unpack 48 1 245886237598030,
   unpack 48 1 256491627941483,
   unpack 52 1 3479757047285911,
   unpack 51 1 359363811900857]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 44 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 44 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 44 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 44 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 44 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 44 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 44 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 44 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 44 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 44 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 44 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 44 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 44 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 44 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 44 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 44 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 44 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 44 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 44 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 44 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 44 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 44 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 44 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 44 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 44 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 44 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 44 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 44 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 44 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 44 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 44 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 44 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s44

namespace FermionOffset.Pt30s45

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 114 1 20384593717069655257060992658440192

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 109 1 139912333939178901412470021342301,
   unpack 103 1 1032319982229253612667816664684,
   unpack 97 1 141261583788515328282513473911,
   unpack 100 1 264061795927443360504730449606,
   unpack 92 1 1186875534720045336278688083,
   unpack 90 1 305747853545928598729615965,
   unpack 93 1 375085108741388419405481057,
   unpack 89 1 611357810456433076890076951,
   unpack 85 1 4082728677344035831660922,
   unpack 80 1 986283657073637102493569,
   unpack 93 1 549901572437764751639678374,
   unpack 86 1 64169055021963310252232619,
   unpack 82 1 131852046650549347195242,
   unpack 75 1 3612363417552923248891,
   unpack 73 1 1211879367928694066646,
   unpack 90 1 277121082153538593501377180,
   unpack 84 1 18899564768963712846269208,
   unpack 78 1 17442645814149052862034,
   unpack 75 1 28644287694638019720826,
   unpack 71 1 2347432910359702088849,
   unpack 69 1 553806546447082216781,
   unpack 87 1 23130663332447644712441316,
   unpack 81 1 2132990295340339260119924,
   unpack 76 1 3444285108098447174637,
   unpack 71 1 243049920969760243594,
   unpack 68 1 44890794950375870438,
   unpack 66 1 59242112275860222134,
   unpack 63 1 1768604209127722251,
   unpack 85 1 7830879351158263326712964,
   unpack 79 1 509590962896127491914551,
   unpack 73 1 7442483863657711796538,
   unpack 70 1 910256096626950577773,
   unpack 65 1 33764638519181444169,
   unpack 64 1 18236240778644517437,
   unpack 59 1 528170295492178187,
   unpack 59 1 440918918966787165,
   unpack 83 1 2176575244552711848968372,
   unpack 73 1 8798314233354701346269,
   unpack 70 1 99373075152945695279,
   unpack 66 1 10899448464252495844,
   unpack 64 1 626489184903434446,
   unpack 59 1 468649555525268316,
   unpack 59 1 116660192387836806,
   unpack 53 1 1608054591466106,
   unpack 54 1 4021871266079862,
   unpack 80 1 233094304932581698311203,
   unpack 74 1 15784661993616907943821,
   unpack 68 1 266444854491085307341,
   unpack 64 1 16318366335847552727,
   unpack 60 1 134296015876045793,
   unpack 59 1 469172832477517076,
   unpack 54 1 3113162006191432,
   unpack 54 1 14555779165756046,
   unpack 49 1 485302208572766,
   unpack 50 1 968324993715762,
   unpack 79 1 100367844105943107981579,
   unpack 69 1 121723976585316503619,
   unpack 67 1 27893396779438097211,
   unpack 62 1 386216280336790036,
   unpack 60 1 169987647867208488,
   unpack 55 1 2963666158834659,
   unpack 55 1 5580810943482318,
   unpack 50 1 102203745035126,
   unpack 50 1 71506109908864,
   unpack 43 1 2061785446920,
   unpack 47 1 35011812466625,
   unpack 77 1 11671514881346042773953,
   unpack 69 1 567857430642457965028,
   unpack 62 1 836758383769207271,
   unpack 62 1 3611710956195262993,
   unpack 58 1 251428958712804599,
   unpack 56 1 62960147376507917,
   unpack 50 1 990026389892475,
   unpack 51 1 1997909601782848,
   unpack 46 1 14616822774452,
   unpack 47 1 110764660397740,
   unpack 42 1 133060691220,
   unpack 43 1 7469089083682,
   unpack 76 1 13319201947723531424785,
   unpack 65 1 33896169500558878049,
   unpack 65 1 8599904576517953438,
   unpack 55 1 29307350047075593,
   unpack 57 1 35831066259588295,
   unpack 51 1 336459913849547,
   unpack 53 1 2081954615655327,
   unpack 46 1 59669630119207,
   unpack 48 1 35038499953140,
   unpack 38 1 20990969756,
   unpack 44 1 3896839394127,
   unpack 36 1 61015496039,
   unpack 40 1 142972044174,
   unpack 74 1 2399232589061005363828,
   unpack 66 1 67504628559829622828,
   unpack 62 1 546124268747779917,
   unpack 60 1 899146929047869521,
   unpack 54 1 16169430138146143,
   unpack 54 1 14403850373207854,
   unpack 50 1 187082979732821,
   unpack 49 1 508375460218899,
   unpack 46 1 15160248548122,
   unpack 44 1 15545920020995,
   unpack 40 1 4516167009,
   unpack 40 1 988180977750,
   unpack 37 1 10703377775,
   unpack 37 1 120255738632,
   unpack 73 1 1404729219107071177496,
   unpack 65 1 35863746756463780723,
   unpack 63 1 1957851221805444992,
   unpack 57 1 139577467522348950,
   unpack 55 1 4421880873892962,
   unpack 52 1 3945716677767872,
   unpack 51 1 500489521036179,
   unpack 47 1 133685142826294,
   unpack 46 1 11721090433890,
   unpack 40 1 1074544308105,
   unpack 41 1 292741318582,
   unpack 37 1 118709625880,
   unpack 38 1 48291762203,
   unpack 34 1 13212734925,
   unpack 35 1 5245896952,
   unpack 71 1 305595280748646073107,
   unpack 66 1 57569866419564844513,
   unpack 61 1 325616773154289001,
   unpack 58 1 259282595142650717,
   unpack 54 1 3681972740587561,
   unpack 52 1 4475262818979203,
   unpack 49 1 17078877737183,
   unpack 47 1 140276070131243,
   unpack 44 1 2882162157024,
   unpack 42 1 3677277284680,
   unpack 38 1 8985957891,
   unpack 38 1 240661209058,
   unpack 36 1 12636132028,
   unpack 36 1 52620335476,
   unpack 31 1 323516937,
   unpack 34 1 12985362666,
   unpack 70 1 247765854707864985533,
   unpack 65 1 34769423302581482595,
   unpack 60 1 14001441013125028,
   unpack 57 1 135453956171212176,
   unpack 54 1 1324972956581542,
   unpack 52 1 3504760377126526,
   unpack 49 1 24981180819224,
   unpack 46 1 67923229426304,
   unpack 44 1 2782663290220,
   unpack 39 1 440556049563,
   unpack 39 1 65761084479,
   unpack 35 1 29796548466,
   unpack 37 1 32470208489,
   unpack 33 1 6589038069,
   unpack 34 1 2006606999,
   unpack 30 1 205768156,
   unpack 33 1 1788497428,
   unpack 69 1 65696932028203571338,
   unpack 65 1 29022945146592286937,
   unpack 60 1 93670058463414105,
   unpack 57 1 117026697418840703,
   unpack 54 1 3320028707773947,
   unpack 51 1 2142423145479245,
   unpack 49 1 111342406916953,
   unpack 46 1 62947364497071,
   unpack 43 1 1831566953404,
   unpack 40 1 991724924603,
   unpack 36 1 1319117623,
   unpack 37 1 113823671170,
   unpack 34 1 1448999343,
   unpack 35 1 28886985994,
   unpack 28 1 14398794,
   unpack 33 1 7612826248,
   unpack 29 1 517877065,
   unpack 32 1 3754529093,
   unpack 68 1 20130709466059198576,
   unpack 64 1 16255513059621424414,
   unpack 60 1 254757028013046076,
   unpack 56 1 69033728151187221,
   unpack 54 1 4486668425631846,
   unpack 51 1 1846779566052019,
   unpack 48 1 12329378450807,
   unpack 46 1 53142054534228,
   unpack 43 1 2005834448033,
   unpack 38 1 268456744627,
   unpack 38 1 45249923473,
   unpack 33 1 6868037164,
   unpack 36 1 14104066359,
   unpack 33 1 7342408154,
   unpack 33 1 446392403,
   unpack 31 1 1702910678,
   unpack 32 1 495903880,
   unpack 30 1 885136951,
   unpack 31 1 144006502,
   unpack 68 1 71381792083909963292,
   unpack 64 1 14452063519095325952,
   unpack 59 1 15017628567842244,
   unpack 56 1 60014363775403969,
   unpack 53 1 1115371255489525,
   unpack 50 1 1053352180016967,
   unpack 48 1 46877849003981,
   unpack 45 1 28178598615484,
   unpack 42 1 757973607332,
   unpack 39 1 516446540968,
   unpack 35 1 8409894783,
   unpack 36 1 63483404568,
   unpack 34 1 3646719251,
   unpack 35 1 26016529138,
   unpack 30 1 72679136,
   unpack 33 1 6523746078,
   unpack 29 1 70027706,
   unpack 31 1 2139446382,
   unpack 29 1 132675495,
   unpack 31 1 1640883872,
   unpack 67 1 8949548897970373885,
   unpack 63 1 8659089197755472770,
   unpack 59 1 4226916678693834,
   unpack 56 1 58070877873308550,
   unpack 53 1 2159786670573703,
   unpack 50 1 910200582545320,
   unpack 47 1 15025640768275,
   unpack 44 1 15067556837511,
   unpack 41 1 467299179583,
   unpack 37 1 128190685342,
   unpack 37 1 25197062928,
   unpack 34 1 17083035519,
   unpack 35 1 1677494656,
   unpack 34 1 12940175392,
   unpack 33 1 1779763054,
   unpack 31 1 1918364839,
   unpack 32 1 1059591060,
   unpack 30 1 972774467,
   unpack 31 1 536279666,
   unpack 27 1 9238278,
   unpack 30 1 251088373,
   unpack 67 1 24790907619317250254,
   unpack 63 1 8618022562693397019,
   unpack 59 1 4148520444278107,
   unpack 56 1 59267443709656115,
   unpack 52 1 204696376374329,
   unpack 49 1 493568082256677,
   unpack 47 1 32376307623242,
   unpack 43 1 7155334735838,
   unpack 39 1 47196229656,
   unpack 37 1 120542837763,
   unpack 35 1 2862549974,
   unpack 36 1 56428116050,
   unpack 34 1 847988989,
   unpack 34 1 16860028844,
   unpack 31 1 177916921,
   unpack 32 1 4275373238,
   unpack 31 1 190264812,
   unpack 31 1 2090708683,
   unpack 30 1 224558405,
   unpack 31 1 1702793183,
   unpack 29 1 119763282,
   unpack 29 1 468108633,
   unpack 68 1 38611809521616497036,
   unpack 63 1 8981843373284191803,
   unpack 60 1 230611308294254394,
   unpack 56 1 60514181170336821,
   unpack 52 1 211207076659576,
   unpack 49 1 449836759717148,
   unpack 46 1 4867744797664,
   unpack 42 1 4227433290701,
   unpack 40 1 273957022604,
   unpack 33 1 7747955636,
   unpack 36 1 15225213679,
   unpack 35 1 27382679195,
   unpack 35 1 3724354170,
   unpack 34 1 15235874994,
   unpack 33 1 1632206884,
   unpack 32 1 3289335223,
   unpack 32 1 481376202,
   unpack 31 1 1961212518,
   unpack 31 1 274317682,
   unpack 29 1 512957094,
   unpack 31 1 333357053,
   unpack 31 1 1659192184,
   unpack 30 1 156512395,
   unpack 69 1 134900000057332926757,
   unpack 64 1 14458050830131403511,
   unpack 60 1 158345868503170294,
   unpack 56 1 64252260840846612,
   unpack 52 1 353657650874513,
   unpack 49 1 542055498254180,
   unpack 46 1 15877086648599,
   unpack 43 1 8771201942823,
   unpack 39 1 62293297681,
   unpack 37 1 128207362545,
   unpack 32 1 3626827056,
   unpack 36 1 52896614284,
   unpack 35 1 4839252191,
   unpack 35 1 28224648351,
   unpack 33 1 708542049,
   unpack 33 1 7380326215,
   unpack 32 1 247675808,
   unpack 32 1 3328972066,
   unpack 31 1 279629980,
   unpack 30 1 984822611,
   unpack 30 1 190500737,
   unpack 29 1 528007514,
   unpack 29 1 2483474,
   unpack 31 1 1843957342,
   unpack 71 1 506961484288362723073,
   unpack 64 1 16728949031617151977,
   unpack 60 1 25011728997530833,
   unpack 56 1 62711289455263394,
   unpack 53 1 2059010031077957,
   unpack 50 1 855392591700088,
   unpack 47 1 22366525089531,
   unpack 44 1 13236160196296,
   unpack 42 1 1060267752015,
   unpack 36 1 12962997743,
   unpack 37 1 28959419887,
   unpack 34 1 16656879056,
   unpack 36 1 9195602851,
   unpack 36 1 51868243705,
   unpack 35 1 5715968695,
   unpack 34 1 15640604057,
   unpack 34 1 3012065909,
   unpack 33 1 7697472206,
   unpack 33 1 2085651425,
   unpack 30 1 1033305216,
   unpack 28 1 46631069,
   unpack 31 1 182590374,
   unpack 32 1 3736821090,
   unpack 33 1 1801565207,
   unpack 32 1 3980791683,
   unpack 72 1 739830820480605545946,
   unpack 65 1 31745710713743267343,
   unpack 61 1 437276974685627839,
   unpack 57 1 111356774662276386,
   unpack 52 1 41897063599998,
   unpack 51 1 1707138402715664,
   unpack 47 1 11588265537317,
   unpack 45 1 34315689921907,
   unpack 42 1 888653752057,
   unpack 40 1 923421557584,
   unpack 34 1 1259514525,
   unpack 36 1 64385781584,
   unpack 36 1 10760539745,
   unpack 36 1 64638441797,
   unpack 36 1 13384499519,
   unpack 35 1 32626423089,
   unpack 35 1 5879222045,
   unpack 35 1 26330436779,
   unpack 34 1 1507971763,
   unpack 34 1 13648274072,
   unpack 33 1 1567823246,
   unpack 33 1 7550053853,
   unpack 32 1 166527353,
   unpack 31 1 1763348390,
   unpack 32 1 4125916267,
   unpack 33 1 456477826,
   unpack 73 1 1842972984112059414266,
   unpack 66 1 63434650051753593710,
   unpack 61 1 306348725762649586,
   unpack 58 1 218166708316696332,
   unpack 54 1 2533584937238730,
   unpack 51 1 1861145868610096,
   unpack 49 1 116292526047466,
   unpack 46 1 70326469540861,
   unpack 44 1 3785195876129,
   unpack 42 1 3428429175576,
   unpack 39 1 129882062765,
   unpack 37 1 111806554451,
   unpack 35 1 7043323827,
   unpack 36 1 54445436253,
   unpack 36 1 14251559009,
   unpack 36 1 53761347594,
   unpack 35 1 3635120084,
   unpack 35 1 26288300823,
   unpack 34 1 1714523017,
   unpack 34 1 13959324044,
   unpack 33 1 1469296274,
   unpack 30 1 1038292502,
   unpack 32 1 4049296175,
   unpack 31 1 1667457653,
   unpack 33 1 435489456,
   unpack 35 1 27732322665,
   unpack 34 1 16577047358,
   unpack 74 1 3627766084180893147595,
   unpack 67 1 131935034780895154815,
   unpack 62 1 349870540091070910,
   unpack 59 1 473351010303790021,
   unpack 56 1 14041220244322536,
   unpack 53 1 6824967927224143,
   unpack 50 1 115391558480204,
   unpack 48 1 258183330839113,
   unpack 46 1 11255427793413,
   unpack 44 1 13914751247883,
   unpack 42 1 786187002226,
   unpack 39 1 549156266479,
   unpack 37 1 13847118014,
   unpack 36 1 4134757753,
   unpack 36 1 52991282358,
   unpack 34 1 13582807038,
   unpack 36 1 10132109775,
   unpack 35 1 34125592980,
   unpack 34 1 571231248,
   unpack 34 1 12962494217,
   unpack 34 1 960105472,
   unpack 34 1 13541593595,
   unpack 34 1 2082016700,
   unpack 33 1 1141918986,
   unpack 35 1 30077746772,
   unpack 33 1 6978811161,
   unpack 38 1 26705347626,
   unpack 38 1 259651431252,
   unpack 74 1 3736432023452584467820,
   unpack 69 1 461154659635418674362,
   unpack 64 1 974935287360101539,
   unpack 61 1 1881530952025097925,
   unpack 58 1 47139940318479375,
   unpack 55 1 30981802116746798,
   unpack 52 1 170998228740094,
   unpack 50 1 1051312695661497,
   unpack 48 1 982797229415,
   unpack 46 1 68135922716588,
   unpack 44 1 1858764052563,
   unpack 43 1 6610470206066,
   unpack 41 1 447297285744,
   unpack 36 1 68368479053,
   unpack 39 1 450168044768,
   unpack 37 1 21254719900,
   unpack 38 1 21967081409,
   unpack 39 1 449802279883,
   unpack 38 1 12252329301,
   unpack 36 1 57095443087,
   unpack 36 1 53720342113,
   unpack 38 1 248832454922,
   unpack 40 1 253356814779,
   unpack 39 1 528360427039,
   unpack 39 1 443958338437,
   unpack 42 1 1081462813122,
   unpack 42 1 4323768336971,
   unpack 43 1 1435599870903,
   unpack 44 1 13883317422961,
   unpack 77 1 31551307048311389507944,
   unpack 71 1 1902428201460908317759,
   unpack 67 1 29118897700293905398,
   unpack 63 1 8682006266468336951,
   unpack 60 1 6814223767621831,
   unpack 58 1 230510473414071354,
   unpack 55 1 3287301983411915,
   unpack 53 1 7340624698828101,
   unpack 51 1 360668166271167,
   unpack 49 1 488176183179744,
   unpack 47 1 22010007821425,
   unpack 46 1 53332445328857,
   unpack 45 1 3784428143040,
   unpack 45 1 32330272039963,
   unpack 45 1 2926748941951,
   unpack 45 1 31300532957570,
   unpack 45 1 4697280985240,
   unpack 45 1 30175752100962,
   unpack 45 1 4882103676936,
   unpack 45 1 30425057482873,
   unpack 45 1 5126933493894,
   unpack 45 1 29284818971900,
   unpack 45 1 5821604635394,
   unpack 45 1 31140019614805,
   unpack 45 1 1927891755580,
   unpack 45 1 32759075907136,
   unpack 45 1 6246150503258,
   unpack 44 1 15164720826708,
   unpack 41 1 1778209096230,
   unpack 47 1 31985285377584]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 45 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 45 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 45 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 45 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 45 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 45 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 45 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 45 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 45 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 45 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 45 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 45 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 45 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 45 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 45 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 45 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 45 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 45 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 45 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 45 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 45 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 45 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 45 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 45 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 45 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 45 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 45 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 45 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 45 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 45 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 45 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 45 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s45

namespace FermionOffset.Pt30s46

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 920558807538403509561171108931932,
   unpack 107 1 36392000837129671983313669845522,
   unpack 101 1 1954486597636154286084415580237,
   unpack 103 1 450267257273168073385708231123,
   unpack 95 1 191197485001970632252157385,
   unpack 93 1 1198771005306222307183108324,
   unpack 97 1 25430154703917974092902018571,
   unpack 93 1 7965380473670742745914679681,
   unpack 88 1 16326223183771374334047511,
   unpack 83 1 8859493692478356460494314,
   unpack 97 1 39234960013340646872256656153,
   unpack 89 1 500296789849779799289991395,
   unpack 86 1 15660131473976237045960209,
   unpack 70 1 1157614282905530117129,
   unpack 76 1 3416571525968433010057,
   unpack 93 1 1863313254814220218085202802,
   unpack 88 1 242584434137860284437356218,
   unpack 82 1 854034322267899964814036,
   unpack 78 1 242883807198188151569127,
   unpack 75 1 30887883187160325286486,
   unpack 72 1 4587690813174614354190,
   unpack 90 1 57974061234588169633738302,
   unpack 84 1 16690992636310554923818915,
   unpack 80 1 210754260352238647308081,
   unpack 74 1 282451617213615068158,
   unpack 71 1 182460828975301671011,
   unpack 69 1 494451489170659792346,
   unpack 66 1 16694682589118324775,
   unpack 88 1 43458831695957309839490346,
   unpack 82 1 4092937663541297458776217,
   unpack 76 1 71122024868033156847878,
   unpack 73 1 8151278449682502708578,
   unpack 69 1 446808058201483147757,
   unpack 67 1 147454368644286956590,
   unpack 63 1 7061738836034869957,
   unpack 62 1 3577797636620328099,
   unpack 86 1 5664833150317021171262055,
   unpack 77 1 21020595202522547272202,
   unpack 74 1 4131650621338351034116,
   unpack 69 1 42364376068914943843,
   unpack 68 1 58279014076799509519,
   unpack 62 1 614369589249234787,
   unpack 62 1 644066370147521244,
   unpack 58 1 28157582030462688,
   unpack 57 1 10682730926776782,
   unpack 83 1 1222980025336384760872452,
   unpack 77 1 135165286515120779658667,
   unpack 71 1 2308610507798416538865,
   unpack 68 1 226685855020988563092,
   unpack 62 1 893531435681104273,
   unpack 62 1 3902870271571211745,
   unpack 55 1 1561201716762988,
   unpack 57 1 123479266071147588,
   unpack 52 1 3610257208595678,
   unpack 53 1 8488136325902100,
   unpack 82 1 618008307728050316493821,
   unpack 74 1 769294499222367873432,
   unpack 71 1 545268891008084033447,
   unpack 66 1 16473208554983574360,
   unpack 63 1 1272899662308526083,
   unpack 58 1 4421473658015543,
   unpack 58 1 47713867293453478,
   unpack 43 1 8354615843181,
   unpack 53 1 704839021362810,
   unpack 49 1 556667903236908,
   unpack 49 1 9895986569981,
   unpack 79 1 122652623196916555805446,
   unpack 73 1 7896729408954082402920,
   unpack 65 1 5573635020310650849,
   unpack 65 1 28503668934167098291,
   unpack 61 1 1785871699522622691,
   unpack 59 1 452780645582121299,
   unpack 54 1 2291725574090255,
   unpack 54 1 15025926490643558,
   unpack 51 1 479273278277224,
   unpack 50 1 856579620420288,
   unpack 47 1 22519424868556,
   unpack 45 1 32245415676166,
   unpack 77 1 9584435653444189417868,
   unpack 71 1 2161606969264622641460,
   unpack 67 1 23789846145880769201,
   unpack 62 1 4162169881770053270,
   unpack 58 1 11537493646645952,
   unpack 56 1 57757596118244249,
   unpack 55 1 3877617428183489,
   unpack 52 1 3807374474340988,
   unpack 51 1 480687963528767,
   unpack 47 1 120172272345055,
   unpack 46 1 5146778842303,
   unpack 43 1 7236522052130,
   unpack 41 1 10458781768,
   unpack 77 1 32792019944495766608793,
   unpack 69 1 578211015486025030923,
   unpack 66 1 11227687962178771179,
   unpack 63 1 6959716946397196985,
   unpack 56 1 54767240102884183,
   unpack 56 1 71053762536905168,
   unpack 53 1 18684838965147,
   unpack 52 1 3829847631703635,
   unpack 49 1 105414020576743,
   unpack 47 1 115380434413775,
   unpack 44 1 3657646429716,
   unpack 43 1 7029920306301,
   unpack 39 1 78318717159,
   unpack 39 1 414027915963,
   unpack 74 1 163063128998116371600,
   unpack 70 1 933129355847650740130,
   unpack 65 1 8999281408684144848,
   unpack 62 1 4099194652814649154,
   unpack 58 1 53812933800720065,
   unpack 55 1 29919987841221555,
   unpack 54 1 3626990796985240,
   unpack 50 1 1072564536331551,
   unpack 49 1 117137991398527,
   unpack 42 1 1013428770169,
   unpack 44 1 1672611318528,
   unpack 38 1 47394978316,
   unpack 40 1 95285583132,
   unpack 36 1 58632496760,
   unpack 36 1 13291832600,
   unpack 74 1 3695529763547528467124,
   unpack 69 1 453516602415439883608,
   unpack 65 1 8912062340543182211,
   unpack 61 1 2263725602415342867,
   unpack 57 1 10579861310663715,
   unpack 55 1 34215731378593754,
   unpack 53 1 1965141025239080,
   unpack 50 1 1090135442708952,
   unpack 47 1 33638954129431,
   unpack 45 1 26859779170205,
   unpack 42 1 1088290678410,
   unpack 41 1 1668448709700,
   unpack 37 1 24244875223,
   unpack 38 1 239831615430,
   unpack 34 1 1781621030,
   unpack 34 1 17053965630,
   unpack 74 1 4402366809859026526886,
   unpack 67 1 111495417849874546954,
   unpack 64 1 1118374669815923668,
   unpack 60 1 1034721576806086900,
   unpack 58 1 68020032706281679,
   unpack 55 1 27731924426967792,
   unpack 52 1 51246300557632,
   unpack 50 1 863195822464348,
   unpack 46 1 5352324907853,
   unpack 43 1 7478433145500,
   unpack 42 1 906878228794,
   unpack 38 1 231828342366,
   unpack 39 1 108252332027,
   unpack 36 1 53215334135,
   unpack 37 1 26715390603,
   unpack 32 1 361110691,
   unpack 35 1 4331830025,
   unpack 72 1 1163406784925415961696,
   unpack 67 1 118440528863428988272,
   unpack 63 1 1390594751863786209,
   unpack 60 1 1004876367236225752,
   unpack 57 1 25896502031090724,
   unpack 54 1 17685416144244824,
   unpack 52 1 801755661968043,
   unpack 49 1 505976212317045,
   unpack 45 1 1126720399377,
   unpack 43 1 7376816108384,
   unpack 40 1 60582748275,
   unpack 39 1 531421615308,
   unpack 36 1 3424451845,
   unpack 37 1 137033110117,
   unpack 35 1 2687977003,
   unpack 35 1 29446755862,
   unpack 34 1 2711888099,
   unpack 34 1 14941605473,
   unpack 71 1 290618525194054269531,
   unpack 67 1 116164904827405397351,
   unpack 63 1 2105314056211064870,
   unpack 60 1 907908089706337732,
   unpack 57 1 35594718714668408,
   unpack 54 1 14827232251249674,
   unpack 51 1 1548196723884,
   unpack 48 1 268271269631742,
   unpack 46 1 17296477616368,
   unpack 40 1 871443975882,
   unpack 41 1 306695750822,
   unpack 33 1 8135083405,
   unpack 38 1 29670824449,
   unpack 36 1 54810814329,
   unpack 36 1 12101416761,
   unpack 34 1 13117005446,
   unpack 34 1 1781572592,
   unpack 31 1 1832616672,
   unpack 33 1 1479493773,
   unpack 71 1 580241078210926606638,
   unpack 66 1 69291974770873717435,
   unpack 63 1 1943382504574879779,
   unpack 59 1 574327207687803172,
   unpack 56 1 9431412290880165,
   unpack 53 1 8797305304193949,
   unpack 51 1 400638088847557,
   unpack 48 1 229418743705460,
   unpack 44 1 1485589907785,
   unpack 42 1 3981658124311,
   unpack 37 1 16830612165,
   unpack 39 1 474924846611,
   unpack 36 1 4403683851,
   unpack 37 1 111579349694,
   unpack 35 1 7702709774,
   unpack 34 1 15392345867,
   unpack 33 1 1623650064,
   unpack 33 1 7257934028,
   unpack 32 1 3420353322,
   unpack 32 1 3927834049,
   unpack 70 1 31248941845424513738,
   unpack 66 1 65289191229968178574,
   unpack 63 1 1858357936304106278,
   unpack 59 1 535044762589930741,
   unpack 56 1 14868190597264676,
   unpack 53 1 7209190365321269,
   unpack 50 1 75533559541228,
   unpack 47 1 112918437580691,
   unpack 43 1 610467420845,
   unpack 39 1 460946107581,
   unpack 40 1 186558035928,
   unpack 38 1 216676941691,
   unpack 38 1 44790731285,
   unpack 36 1 61604407998,
   unpack 36 1 13564454537,
   unpack 34 1 14675021131,
   unpack 34 1 2520088324,
   unpack 32 1 3460720446,
   unpack 32 1 468561139,
   unpack 29 1 522465135,
   unpack 32 1 1010633867,
   unpack 70 1 111201097936622919268,
   unpack 66 1 66784403990462227109,
   unpack 63 1 1629587250648673103,
   unpack 59 1 527700726487806806,
   unpack 55 1 1789370231414118,
   unpack 52 1 4073989295908901,
   unpack 50 1 266592110093240,
   unpack 46 1 61738669958592,
   unpack 39 1 537155106942,
   unpack 39 1 444749874037,
   unpack 39 1 80904399484,
   unpack 39 1 442876928647,
   unpack 37 1 8758654959,
   unpack 37 1 120912209746,
   unpack 35 1 2061380724,
   unpack 35 1 31657504798,
   unpack 34 1 1118492313,
   unpack 34 1 13383242485,
   unpack 31 1 83416679,
   unpack 33 1 6495120571,
   unpack 31 1 462154211,
   unpack 32 1 3798484821,
   unpack 72 1 80363149295687597930,
   unpack 66 1 68672152186988063745,
   unpack 63 1 898224734441126919,
   unpack 59 1 530465165875340334,
   unpack 55 1 3418555848169098,
   unpack 51 1 2226164654325683,
   unpack 50 1 279446579116036,
   unpack 45 1 28554605817606,
   unpack 43 1 2052532674011,
   unpack 40 1 84399835635,
   unpack 40 1 210644870790,
   unpack 38 1 211595622266,
   unpack 38 1 34184430817,
   unpack 37 1 113229117725,
   unpack 36 1 6311566533,
   unpack 36 1 51633796452,
   unpack 35 1 5696262060,
   unpack 34 1 16708461925,
   unpack 34 1 4148483344,
   unpack 32 1 3906949328,
   unpack 32 1 50012578,
   unpack 30 1 957640292,
   unpack 32 1 381065838,
   unpack 73 1 1202142818671626154217,
   unpack 67 1 116582696533330050517,
   unpack 63 1 480713524309579174,
   unpack 60 1 871896675968990791,
   unpack 55 1 8658444149478558,
   unpack 52 1 4006449805055673,
   unpack 49 1 120895844647438,
   unpack 47 1 106033388811796,
   unpack 38 1 36053711968,
   unpack 41 1 2061466140844,
   unpack 38 1 248079245979,
   unpack 39 1 502959932727,
   unpack 38 1 50063308211,
   unpack 38 1 227833953028,
   unpack 37 1 29206200907,
   unpack 37 1 107874528405,
   unpack 35 1 609629051,
   unpack 35 1 33645122758,
   unpack 34 1 180509215,
   unpack 34 1 13255509942,
   unpack 32 1 732570205,
   unpack 31 1 1835418348,
   unpack 33 1 6600518142,
   unpack 30 1 25551046,
   unpack 74 1 4305093770462167084178,
   unpack 67 1 143950698630986404472,
   unpack 64 1 4499376515987835990,
   unpack 60 1 889744149835101081,
   unpack 55 1 5615473457025072,
   unpack 52 1 4467988347901408,
   unpack 50 1 273913361962704,
   unpack 47 1 126070481626611,
   unpack 44 1 4375991052686,
   unpack 42 1 3421328968097,
   unpack 39 1 111708601395,
   unpack 39 1 419057561413,
   unpack 39 1 97135217683,
   unpack 38 1 263533042068,
   unpack 38 1 51969031912,
   unpack 38 1 209922595805,
   unpack 37 1 33821580272,
   unpack 36 1 63382327735,
   unpack 36 1 16216091539,
   unpack 34 1 16474449814,
   unpack 32 1 482428988,
   unpack 34 1 1452640307,
   unpack 34 1 15268178704,
   unpack 35 1 3703425676,
   unpack 35 1 33441020918,
   unpack 75 1 6548006977371467163486,
   unpack 68 1 278761487876831589844,
   unpack 64 1 2839767087922734827,
   unpack 60 1 891488405100892517,
   unpack 56 1 11022173954185303,
   unpack 53 1 8418312574652482,
   unpack 50 1 32178345514750,
   unpack 49 1 424936339635259,
   unpack 45 1 5511147173064,
   unpack 43 1 7745709411731,
   unpack 40 1 111379022695,
   unpack 38 1 245830908040,
   unpack 39 1 122839052037,
   unpack 39 1 433091795580,
   unpack 38 1 30126089946,
   unpack 38 1 247515819580,
   unpack 37 1 20686114542,
   unpack 37 1 113911478121,
   unpack 36 1 7092975188,
   unpack 36 1 56565730000,
   unpack 35 1 3063208165,
   unpack 34 1 13634496392,
   unpack 34 1 2352840013,
   unpack 32 1 1008751990,
   unpack 33 1 6868129426,
   unpack 36 1 6289413785,
   unpack 76 1 8083570672466654127517,
   unpack 69 1 569255561322840384080,
   unpack 65 1 9082550892958529661,
   unpack 60 1 1020654368952702350,
   unpack 57 1 8563869604677886,
   unpack 54 1 16868539306887875,
   unpack 51 1 33754279645231,
   unpack 50 1 917274483359149,
   unpack 47 1 17842382407467,
   unpack 45 1 30630180563531,
   unpack 43 1 2152261640721,
   unpack 39 1 481708944431,
   unpack 32 1 3355155776,
   unpack 38 1 236418236950,
   unpack 39 1 133982862379,
   unpack 39 1 448815219428,
   unpack 38 1 51496463919,
   unpack 37 1 122323399908,
   unpack 36 1 12592895547,
   unpack 35 1 29915157840,
   unpack 35 1 7211365224,
   unpack 37 1 27855784003,
   unpack 37 1 119962907177,
   unpack 37 1 7353050496,
   unpack 33 1 8343650599,
   unpack 36 1 58147980480,
   unpack 38 1 260040711502,
   unpack 76 1 1567338656317214441820,
   unpack 71 1 1777159352435852214267,
   unpack 66 1 18393192272268648522,
   unpack 62 1 3588693190595049784,
   unpack 59 1 113144103149399301,
   unpack 56 1 58166855985426373,
   unpack 53 1 1511976635899362,
   unpack 51 1 2016207914501334,
   unpack 49 1 81764171071627,
   unpack 47 1 124754444941815,
   unpack 45 1 7503844661576,
   unpack 43 1 6955944846597,
   unpack 39 1 131873599719,
   unpack 40 1 198606888709,
   unpack 39 1 486284401349,
   unpack 39 1 427623516403,
   unpack 39 1 95553968546,
   unpack 38 1 249482340238,
   unpack 37 1 32756845927,
   unpack 36 1 58937553879,
   unpack 38 1 23492356655,
   unpack 37 1 125661269641,
   unpack 37 1 29241788233,
   unpack 38 1 64303315164,
   unpack 37 1 120176810250,
   unpack 38 1 250383277513,
   unpack 41 1 33127059014,
   unpack 41 1 2058980932707,
   unpack 76 1 12550429973093083769697,
   unpack 72 1 3843398049789304166282,
   unpack 68 1 71390759371305182591,
   unpack 64 1 14478637331738052903,
   unpack 61 1 465602374333987790,
   unpack 58 1 234868140413694356,
   unpack 55 1 4249226870711385,
   unpack 53 1 7731940844819791,
   unpack 51 1 281067681148460,
   unpack 49 1 496634799854667,
   unpack 47 1 21002613129799,
   unpack 45 1 30999428768990,
   unpack 44 1 3315581054371,
   unpack 41 1 1934715234855,
   unpack 38 1 209548962845,
   unpack 42 1 3863630548846,
   unpack 43 1 1844724451913,
   unpack 43 1 6885411671527,
   unpack 42 1 255761171782,
   unpack 42 1 3680965581144,
   unpack 42 1 572660079575,
   unpack 43 1 6730748328442,
   unpack 43 1 1233778983575,
   unpack 43 1 7137112505020,
   unpack 41 1 516794930588,
   unpack 44 1 3862959943143,
   unpack 45 1 29988310815207,
   unpack 45 1 77978179119,
   unpack 46 1 59788156474131,
   unpack 80 1 31456225133280332513525,
   unpack 74 1 15334334427612355096480,
   unpack 70 1 242516378461520897887,
   unpack 66 1 66804056052199680615,
   unpack 63 1 447939108163329696,
   unpack 60 1 1086707503912472005,
   unpack 58 1 53737551152681901,
   unpack 56 1 57086241425088675,
   unpack 53 1 218299756333631,
   unpack 51 1 2083287298646197,
   unpack 50 1 273223034811612,
   unpack 48 1 250778504532521,
   unpack 48 1 51502243402731,
   unpack 48 1 240036611792172,
   unpack 48 1 48502248939137,
   unpack 48 1 225228478148059,
   unpack 48 1 61636803741121,
   unpack 48 1 218193770722504,
   unpack 48 1 63729992825624,
   unpack 48 1 216857693497594,
   unpack 48 1 65987238811170,
   unpack 48 1 211669710471459,
   unpack 48 1 70142780408343,
   unpack 48 1 219140232228681,
   unpack 48 1 52410276351688,
   unpack 48 1 236448394182537,
   unpack 48 1 52597150518106,
   unpack 47 1 107837835750203,
   unpack 47 1 132641889891211,
   unpack 49 1 87438150087457]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 46 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 46 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 46 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 46 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 46 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 46 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 46 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 46 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 46 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 46 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 46 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 46 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 46 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 46 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 46 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 46 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 46 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 46 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 46 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 46 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 46 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 46 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 46 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 46 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 46 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 46 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 46 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 46 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 46 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 46 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 46 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 46 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s46

namespace FermionOffset.Pt30s47

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 684252844905786598379074112525669,
   unpack 106 1 3098734202835150893280657089738,
   unpack 100 1 1254375644452531691104484840422,
   unpack 103 1 1356130645374321661760227498787,
   unpack 95 1 7851220538362075408502387092,
   unpack 93 1 2289008729197882665128728080,
   unpack 97 1 30672173565214481981887644430,
   unpack 93 1 8053666930319699047045949486,
   unpack 88 1 15870346686423425993407110,
   unpack 83 1 7826209213340777375278495,
   unpack 96 1 522137788624103452001328344,
   unpack 89 1 562429101269044154618334491,
   unpack 86 1 17549510196618408275414157,
   unpack 75 1 36045208040098769599821,
   unpack 76 1 3749897635782484144371,
   unpack 93 1 1290236327347001669862028027,
   unpack 88 1 245173103870358557963785662,
   unpack 81 1 269516350204881590536214,
   unpack 78 1 276354805574894251169152,
   unpack 75 1 32652631006182284580681,
   unpack 73 1 7192756508493312077230,
   unpack 90 1 120631655385730583314867362,
   unpack 84 1 18110539196687096177852274,
   unpack 79 1 4120653324995396600321,
   unpack 74 1 2014487578298432380249,
   unpack 71 1 413063879623393472290,
   unpack 69 1 474210369207719433455,
   unpack 66 1 11271866091181637810,
   unpack 88 1 58853567356346792228851600,
   unpack 82 1 4168357039541884368612403,
   unpack 76 1 67091131579243545344271,
   unpack 73 1 7406806200794198529464,
   unpack 68 1 240399647980770627019,
   unpack 67 1 139504432695491984182,
   unpack 61 1 1909500081650098720,
   unpack 62 1 3530505191266219020,
   unpack 86 1 15381098841759665983483188,
   unpack 76 1 74589950788439189951805,
   unpack 72 1 26296451191387720857,
   unpack 68 1 20644665669826219649,
   unpack 67 1 4903330561380424412,
   unpack 59 1 486783401466714720,
   unpack 62 1 708821800347078937,
   unpack 57 1 19880863443763643,
   unpack 57 1 17727326466459062,
   unpack 83 1 1607030816549621062751385,
   unpack 77 1 125525073223727592758325,
   unpack 72 1 3671701959302570846657,
   unpack 68 1 235665890434257539064,
   unpack 61 1 550120766682905327,
   unpack 62 1 3908889931133074759,
   unpack 56 1 2061571291055419,
   unpack 57 1 124581962783532144,
   unpack 51 1 1881400333920659,
   unpack 53 1 7859620970384751,
   unpack 82 1 768291502719179666510148,
   unpack 73 1 1712396165167089618016,
   unpack 70 1 200378885427039884340,
   unpack 65 1 7854823801095916660,
   unpack 63 1 1549253758620202336,
   unpack 59 1 142795383937066038,
   unpack 58 1 36408335844602781,
   unpack 53 1 1972505462166878,
   unpack 53 1 347943440941827,
   unpack 47 1 129046344452315,
   unpack 49 1 33041323215470,
   unpack 80 1 9298686255533952123571,
   unpack 72 1 4085590261415350376054,
   unpack 66 1 3181696031479574097,
   unpack 65 1 30873026641925251444,
   unpack 61 1 2189374950016165453,
   unpack 59 1 516837339772537401,
   unpack 52 1 3654252952792823,
   unpack 54 1 16393895294733716,
   unpack 50 1 234895211512520,
   unpack 50 1 856934380617284,
   unpack 45 1 691932427955,
   unpack 46 1 53084351077978,
   unpack 79 1 68751276624191393128386,
   unpack 67 1 19963775277629680602,
   unpack 68 1 47030679496325991040,
   unpack 61 1 422665488425941256,
   unpack 60 1 224340471818843292,
   unpack 55 1 7547840748002317,
   unpack 56 1 15965810051892816,
   unpack 50 1 1041083567851130,
   unpack 51 1 377568093194308,
   unpack 37 1 21608325838,
   unpack 46 1 4671367793083,
   unpack 41 1 355360500041,
   unpack 43 1 1450843667856,
   unpack 77 1 12588632222915803056829,
   unpack 70 1 1077395969996965734746,
   unpack 65 1 4077923518469392847,
   unpack 63 1 7108445057670659631,
   unpack 57 1 138534734730318183,
   unpack 57 1 116280437231700189,
   unpack 53 1 1525007147749769,
   unpack 52 1 3957623477092244,
   unpack 48 1 14060201344587,
   unpack 47 1 111530467372763,
   unpack 42 1 754051925594,
   unpack 43 1 7239139897046,
   unpack 39 1 80152162481,
   unpack 40 1 1020473359794,
   unpack 76 1 17869737504107352134590,
   unpack 69 1 562709906578890171664,
   unpack 66 1 17701761696167607610,
   unpack 61 1 1845086191714762901,
   unpack 58 1 37088615279659694,
   unpack 55 1 31481521823056337,
   unpack 54 1 4398733905941393,
   unpack 50 1 1111062377151207,
   unpack 48 1 17351623708799,
   unpack 43 1 8384479404206,
   unpack 43 1 94179433780,
   unpack 39 1 425160859861,
   unpack 41 1 515548507722,
   unpack 36 1 53205473798,
   unpack 38 1 3886680376,
   unpack 73 1 1381562867125377160805,
   unpack 69 1 464733200024519253539,
   unpack 64 1 765612051076024960,
   unpack 61 1 1805567537469971126,
   unpack 58 1 70896927205030686,
   unpack 55 1 32104780707275753,
   unpack 53 1 2039084746709669,
   unpack 50 1 982735637804285,
   unpack 47 1 32411418288457,
   unpack 44 1 15426239409897,
   unpack 41 1 118087616065,
   unpack 40 1 1000149250246,
   unpack 39 1 128811715787,
   unpack 38 1 266869473370,
   unpack 35 1 4604613355,
   unpack 37 1 111074584010,
   unpack 72 1 320543698041267510979,
   unpack 68 1 260726672723870720929,
   unpack 63 1 144126478839512001,
   unpack 60 1 991345978017966689,
   unpack 57 1 9331770342796193,
   unpack 55 1 27644596280522512,
   unpack 52 1 472721019706324,
   unpack 49 1 526669290569627,
   unpack 46 1 8281176729298,
   unpack 42 1 3661751483538,
   unpack 41 1 65860487581,
   unpack 37 1 117182378336,
   unpack 39 1 65434718361,
   unpack 35 1 33859930563,
   unpack 37 1 17148854613,
   unpack 32 1 3952922525,
   unpack 35 1 2067503191,
   unpack 72 1 358157637517989902494,
   unpack 68 1 225047102006268466696,
   unpack 63 1 1718032337218540727,
   unpack 60 1 895761782464876102,
   unpack 57 1 29279259878318303,
   unpack 54 1 16213245730416384,
   unpack 52 1 1050248736769677,
   unpack 49 1 460478361903216,
   unpack 45 1 5072933320742,
   unpack 43 1 7449787414303,
   unpack 38 1 266084903313,
   unpack 40 1 864670695575,
   unpack 35 1 2608635266,
   unpack 38 1 225210551103,
   unpack 33 1 1166441642,
   unpack 36 1 57619123063,
   unpack 31 1 2098121687,
   unpack 34 1 17122635603,
   unpack 72 1 861718572216484475502,
   unpack 67 1 128809940493744421207,
   unpack 62 1 147532552639880003,
   unpack 59 1 524818328182877560,
   unpack 56 1 4144117940776305,
   unpack 54 1 13959364857388794,
   unpack 51 1 246210467545679,
   unpack 48 1 241131720622163,
   unpack 45 1 2434658378396,
   unpack 34 1 13014275873,
   unpack 41 1 397624946306,
   unpack 37 1 5210045681,
   unpack 38 1 2675162531,
   unpack 36 1 52663966373,
   unpack 36 1 3464955340,
   unpack 33 1 7740098675,
   unpack 35 1 7697714051,
   unpack 32 1 3907265026,
   unpack 34 1 4019684649,
   unpack 71 1 464995085131959372109,
   unpack 67 1 114000688583656301910,
   unpack 62 1 265422698944284680,
   unpack 59 1 488922618471045487,
   unpack 56 1 11604013937590027,
   unpack 53 1 7782743262020579,
   unpack 51 1 526193531874968,
   unpack 47 1 132186807784900,
   unpack 44 1 3733838896724,
   unpack 42 1 3720410425974,
   unpack 38 1 264700555048,
   unpack 39 1 476954383591,
   unpack 36 1 10015233518,
   unpack 37 1 126861588731,
   unpack 33 1 2004080300,
   unpack 35 1 31254560673,
   unpack 32 1 189937192,
   unpack 34 1 14177691051,
   unpack 30 1 150400729,
   unpack 33 1 6805276675,
   unpack 71 1 547623703558076795337,
   unpack 66 1 66730990807300436303,
   unpack 62 1 227772711878852851,
   unpack 59 1 464850737529501731,
   unpack 56 1 17927842681583093,
   unpack 53 1 6783856612631743,
   unpack 50 1 194783622493365,
   unpack 46 1 65042627013630,
   unpack 43 1 2111319377341,
   unpack 38 1 17950703839,
   unpack 39 1 14961699130,
   unpack 36 1 61904131288,
   unpack 38 1 38542058775,
   unpack 36 1 59091136167,
   unpack 36 1 15809590754,
   unpack 33 1 8062624591,
   unpack 34 1 1497862425,
   unpack 32 1 4005513500,
   unpack 33 1 919020903,
   unpack 30 1 185873724,
   unpack 32 1 254967226,
   unpack 71 1 560262592388863426461,
   unpack 66 1 65449532494206505101,
   unpack 62 1 569280888792970079,
   unpack 59 1 452181323358046029,
   unpack 55 1 6339709366021939,
   unpack 52 1 3875355376224055,
   unpack 49 1 70637605299701,
   unpack 46 1 54113618840110,
   unpack 41 1 2056746286323,
   unpack 40 1 970648443058,
   unpack 37 1 133375082855,
   unpack 39 1 453358529546,
   unpack 36 1 1548820487,
   unpack 37 1 123237543885,
   unpack 34 1 3720483107,
   unpack 35 1 32205301003,
   unpack 34 1 3060452549,
   unpack 34 1 14642199244,
   unpack 32 1 1046853550,
   unpack 33 1 7430103925,
   unpack 32 1 429682802,
   unpack 33 1 6607179622,
   unpack 72 1 1020215688599979462216,
   unpack 66 1 64075744596537400902,
   unpack 62 1 382603024468899126,
   unpack 58 1 267701156551094381,
   unpack 55 1 8958075221278152,
   unpack 51 1 2092700310725906,
   unpack 49 1 96816763273819,
   unpack 44 1 16277852473561,
   unpack 43 1 1567509477751,
   unpack 41 1 544691175485,
   unpack 40 1 250346909236,
   unpack 33 1 91338921,
   unpack 38 1 36522280358,
   unpack 37 1 103795239909,
   unpack 36 1 10215951222,
   unpack 35 1 29668598050,
   unpack 35 1 5090547791,
   unpack 34 1 15011065582,
   unpack 34 1 2321825192,
   unpack 32 1 4094316900,
   unpack 33 1 917132989,
   unpack 32 1 4176863921,
   unpack 33 1 1627169052,
   unpack 73 1 2279495874682443012637,
   unpack 66 1 66564064572097548118,
   unpack 62 1 43190475645895160,
   unpack 58 1 260129032382227754,
   unpack 54 1 4068313134969262,
   unpack 52 1 3641175273953123,
   unpack 48 1 38813097556355,
   unpack 46 1 58666847394059,
   unpack 40 1 56073379830,
   unpack 41 1 1739974491149,
   unpack 38 1 242844563957,
   unpack 39 1 441607830195,
   unpack 38 1 67142979664,
   unpack 38 1 211293277087,
   unpack 36 1 8227607257,
   unpack 36 1 61931095844,
   unpack 35 1 3109435489,
   unpack 35 1 27849103097,
   unpack 33 1 303924073,
   unpack 33 1 7803949129,
   unpack 31 1 443801194,
   unpack 28 1 46732608,
   unpack 33 1 6493757516,
   unpack 32 1 3746363201,
   unpack 74 1 3631191729193396752990,
   unpack 67 1 123524326005877627736,
   unpack 63 1 2156084728560983743,
   unpack 58 1 255435972157512608,
   unpack 54 1 1197272015050414,
   unpack 52 1 3883656001792068,
   unpack 49 1 81637501843567,
   unpack 46 1 64774430008028,
   unpack 44 1 4358861694570,
   unpack 40 1 997174758199,
   unpack 39 1 117314048937,
   unpack 38 1 224283647390,
   unpack 39 1 129454140930,
   unpack 38 1 229431188887,
   unpack 37 1 3985724697,
   unpack 37 1 113245368158,
   unpack 36 1 4934457473,
   unpack 36 1 53319727601,
   unpack 35 1 5633623087,
   unpack 33 1 7345616249,
   unpack 32 1 968909874,
   unpack 33 1 43992254,
   unpack 33 1 8246485850,
   unpack 35 1 7496008369,
   unpack 34 1 15953162967,
   unpack 75 1 8307086971097102530156,
   unpack 68 1 244211037858008327986,
   unpack 63 1 1632422943261393826,
   unpack 58 1 276473921831714988,
   unpack 55 1 229924109342513,
   unpack 53 1 7238703251502046,
   unpack 50 1 197450495087992,
   unpack 48 1 221999026247040,
   unpack 44 1 1500647562919,
   unpack 43 1 6831582971812,
   unpack 34 1 2262791827,
   unpack 38 1 258459996415,
   unpack 38 1 43613086650,
   unpack 38 1 241343107458,
   unpack 38 1 63327470799,
   unpack 37 1 130817105969,
   unpack 37 1 27639487746,
   unpack 36 1 67195596185,
   unpack 36 1 9773192094,
   unpack 36 1 52638881208,
   unpack 35 1 4067625329,
   unpack 35 1 28812052983,
   unpack 35 1 6818255506,
   unpack 34 1 16133642335,
   unpack 33 1 626192344,
   unpack 31 1 1611504967,
   unpack 75 1 3191276094604506844163,
   unpack 69 1 478539417896108077442,
   unpack 64 1 4131657627990204145,
   unpack 60 1 883541678431132422,
   unpack 57 1 28820320955649910,
   unpack 54 1 15617645586401018,
   unpack 51 1 287986101545758,
   unpack 49 1 506651179631152,
   unpack 46 1 7165203339266,
   unpack 44 1 15797464193519,
   unpack 42 1 944371833266,
   unpack 38 1 216720129607,
   unpack 29 1 404850843,
   unpack 35 1 29693582973,
   unpack 37 1 32257519543,
   unpack 37 1 117032728046,
   unpack 37 1 31362811077,
   unpack 35 1 32115166085,
   unpack 35 1 5361134909,
   unpack 35 1 27108313024,
   unpack 34 1 187597051,
   unpack 34 1 3722957929,
   unpack 34 1 16673423665,
   unpack 34 1 15807362559,
   unpack 35 1 583791993,
   unpack 33 1 7712949030,
   unpack 36 1 64312461628,
   unpack 76 1 12115472633131736430817,
   unpack 70 1 974273532070808839332,
   unpack 65 1 4657630937567638685,
   unpack 61 1 2192010512580177270,
   unpack 59 1 126085899663377929,
   unpack 56 1 56094978045691008,
   unpack 53 1 1298095710457819,
   unpack 51 1 1776971806329889,
   unpack 49 1 139831183084409,
   unpack 46 1 67701646510289,
   unpack 44 1 1045778314537,
   unpack 43 1 6704944208801,
   unpack 40 1 229943819135,
   unpack 39 1 87817264545,
   unpack 39 1 430481664861,
   unpack 38 1 214823860319,
   unpack 39 1 77211549435,
   unpack 39 1 415365484558,
   unpack 38 1 62279850149,
   unpack 37 1 130860382205,
   unpack 38 1 38465539643,
   unpack 38 1 233851164528,
   unpack 38 1 35172054298,
   unpack 38 1 221452325937,
   unpack 36 1 2745914187,
   unpack 37 1 4021903720,
   unpack 38 1 24722150453,
   unpack 40 1 965674949158,
   unpack 76 1 16018323605394219574107,
   unpack 71 1 2196024530862877122126,
   unpack 67 1 17765526858354964175,
   unpack 64 1 14108571344475738565,
   unpack 61 1 495313352397992702,
   unpack 58 1 238461684060675560,
   unpack 55 1 4236019962167022,
   unpack 53 1 7276451102442031,
   unpack 51 1 428747494854396,
   unpack 49 1 451609071882654,
   unpack 47 1 32301498804875,
   unpack 45 1 29532292366521,
   unpack 43 1 414874767206,
   unpack 41 1 1787035918045,
   unpack 40 1 89362486261,
   unpack 42 1 3720388810273,
   unpack 43 1 2163402042932,
   unpack 43 1 6609292848142,
   unpack 42 1 384878934836,
   unpack 42 1 3643193594799,
   unpack 42 1 575957529772,
   unpack 43 1 6601084786520,
   unpack 43 1 1994670024678,
   unpack 42 1 3987480265318,
   unpack 41 1 56929546166,
   unpack 40 1 147460018991,
   unpack 43 1 6741404922224,
   unpack 43 1 1205987250881,
   unpack 42 1 683088063593,
   unpack 79 1 64412468767315059880495,
   unpack 73 1 9220804908117493730013,
   unpack 69 1 43914935454216956079,
   unpack 66 1 59903231429538631247,
   unpack 63 1 1327914566146314790,
   unpack 60 1 1058488539507794089,
   unpack 58 1 70012667208283598,
   unpack 55 1 33358725080887388,
   unpack 53 1 581943676721546,
   unpack 51 1 2139815878126460,
   unpack 49 1 34288203842446,
   unpack 48 1 231052363542829,
   unpack 48 1 63202235920217,
   unpack 48 1 222540084760124,
   unpack 47 1 163817178717,
   unpack 47 1 129860210667597,
   unpack 47 1 17537501303106,
   unpack 47 1 119207353323688,
   unpack 47 1 23646716929333,
   unpack 47 1 115247962332590,
   unpack 47 1 27927685673891,
   unpack 47 1 110071929362014,
   unpack 47 1 32948428155527,
   unpack 47 1 107364843473752,
   unpack 47 1 29895905808724,
   unpack 47 1 118820154830216,
   unpack 47 1 14423308925510,
   unpack 47 1 125609905315838,
   unpack 46 1 7087375128309,
   unpack 47 1 12457569454523]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 47 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 47 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 47 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 47 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 47 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 47 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 47 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 47 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 47 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 47 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 47 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 47 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 47 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 47 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 47 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 47 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 47 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 47 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 47 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 47 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 47 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 47 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 47 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 47 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 47 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 47 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 47 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 47 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 47 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 47 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 47 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 47 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s47

namespace FermionOffset.Pt30s48

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 741598009024282538404418526891183,
   unpack 106 1 2359063672534715829564363198919,
   unpack 101 1 1925940860163657533003686286441,
   unpack 103 1 901922206335013923108826131186,
   unpack 95 1 2978801756029700059826228933,
   unpack 93 1 2329927913082185671901906875,
   unpack 97 1 22427890694831717798380829226,
   unpack 93 1 8221099274723908659085772123,
   unpack 88 1 26062338228870247684002251,
   unpack 83 1 8367188469293854177145121,
   unpack 96 1 4404735094764434615686938367,
   unpack 89 1 565125337464638444545112102,
   unpack 86 1 16740335920285491437869865,
   unpack 78 1 256033845168108906163942,
   unpack 76 1 11916433009350410460079,
   unpack 93 1 1347819895451683380878975721,
   unpack 88 1 237843413429532707021673385,
   unpack 81 1 395349963845210964940529,
   unpack 79 1 453989580069979959371728,
   unpack 75 1 34331002120950692959099,
   unpack 72 1 4597799326909095278546,
   unpack 90 1 126537595495111891216551553,
   unpack 84 1 16101722351202250107375487,
   unpack 80 1 284006383211710692811033,
   unpack 74 1 1405558021863324603370,
   unpack 70 1 38597114472601363156,
   unpack 68 1 282526134456379646402,
   unpack 66 1 16387656551303257347,
   unpack 88 1 65223100181453471297124255,
   unpack 82 1 4021617733296322566486365,
   unpack 76 1 67844469238471264381966,
   unpack 73 1 7473202908259552611618,
   unpack 68 1 256857477827716813440,
   unpack 67 1 126279811017403511333,
   unpack 59 1 482511518735980610,
   unpack 61 1 2259077700630165346,
   unpack 86 1 15755000939461857923403421,
   unpack 77 1 134252890794664502163512,
   unpack 72 1 668691994156052241412,
   unpack 67 1 551668366098264171,
   unpack 67 1 19699957853879363807,
   unpack 61 1 84314021686758769,
   unpack 62 1 645281526385993583,
   unpack 58 1 50682293942595661,
   unpack 57 1 8863588187580910,
   unpack 83 1 1214616111405385910469077,
   unpack 76 1 74269595139186765444927,
   unpack 72 1 3609298282516831844626,
   unpack 68 1 237197242481939388238,
   unpack 63 1 7639986760320739811,
   unpack 62 1 3793403840236431857,
   unpack 54 1 15924364664779449,
   unpack 57 1 121323738832618056,
   unpack 48 1 1811374291072,
   unpack 53 1 7318183238640004,
   unpack 82 1 1080269155840219413984688,
   unpack 73 1 1412882932263769995948,
   unpack 69 1 32358382918111780969,
   unpack 64 1 1943459627418264262,
   unpack 62 1 88936149874715609,
   unpack 59 1 142774492490054762,
   unpack 58 1 56171348457613155,
   unpack 53 1 1685668816142100,
   unpack 53 1 898408615675811,
   unpack 47 1 119276633850406,
   unpack 49 1 108489337484091,
   unpack 80 1 156520998384208874894866,
   unpack 72 1 4050824073308400837113,
   unpack 63 1 1066506911778709289,
   unpack 65 1 30692047187442809548,
   unpack 62 1 3478111726623005398,
   unpack 59 1 503131724860407689,
   unpack 54 1 14759159890082788,
   unpack 54 1 14779666839793263,
   unpack 50 1 219835202125445,
   unpack 49 1 456223986199780,
   unpack 46 1 14182651752379,
   unpack 44 1 17211578738990,
   unpack 79 1 127009612029941838127692,
   unpack 69 1 144075563702030653874,
   unpack 68 1 60558712459226955983,
   unpack 61 1 490046673099441471,
   unpack 59 1 20331449978424349,
   unpack 54 1 4075212806305538,
   unpack 55 1 3533739897575198,
   unpack 51 1 1807981553908951,
   unpack 50 1 76959635483271,
   unpack 44 1 16039304882894,
   unpack 46 1 16835992856909,
   unpack 41 1 423498298478,
   unpack 42 1 244506225070,
   unpack 77 1 35624927968129831806535,
   unpack 70 1 1028083187864117192589,
   unpack 65 1 8835735411616095964,
   unpack 62 1 3968577814991559078,
   unpack 56 1 61233349199944015,
   unpack 56 1 71384836545188995,
   unpack 53 1 1969345688853547,
   unpack 52 1 3516974185248835,
   unpack 48 1 31284570350320,
   unpack 46 1 58659441830419,
   unpack 42 1 511009214824,
   unpack 42 1 3914930123610,
   unpack 39 1 112649636970,
   unpack 40 1 889753037468,
   unpack 75 1 5298884108194708951065,
   unpack 69 1 529284042843941940061,
   unpack 65 1 3149199265227581911,
   unpack 60 1 1061643631126082623,
   unpack 58 1 48927399805593971,
   unpack 55 1 30398692675805461,
   unpack 53 1 1114881917762253,
   unpack 50 1 1041933609422081,
   unpack 48 1 67140642472270,
   unpack 44 1 14281369128182,
   unpack 43 1 1448881765740,
   unpack 35 1 32770788694,
   unpack 40 1 105352685182,
   unpack 35 1 5928513942,
   unpack 38 1 23554833472,
   unpack 73 1 862964670427683850712,
   unpack 69 1 443557396524085781245,
   unpack 64 1 2959023656917775546,
   unpack 61 1 1758860653529074203,
   unpack 57 1 14180340998844960,
   unpack 55 1 30378266238632871,
   unpack 52 1 310243930456542,
   unpack 50 1 897285385349818,
   unpack 46 1 12180737333416,
   unpack 44 1 15097028801552,
   unpack 41 1 377312412898,
   unpack 40 1 917139310558,
   unpack 38 1 60182036909,
   unpack 38 1 232331402375,
   unpack 32 1 1048576757,
   unpack 37 1 103296974725,
   unpack 72 1 524765299379944484720,
   unpack 68 1 248351113975454108863,
   unpack 63 1 939665707943625382,
   unpack 60 1 913816084640216938,
   unpack 57 1 16849428000744225,
   unpack 54 1 17188944761087273,
   unpack 52 1 768294983811632,
   unpack 49 1 478106073714867,
   unpack 46 1 16857011248784,
   unpack 42 1 4125618647754,
   unpack 41 1 207403795262,
   unpack 37 1 29214594233,
   unpack 39 1 92678121028,
   unpack 33 1 1236937423,
   unpack 37 1 26191856956,
   unpack 31 1 274115758,
   unpack 35 1 5779881053,
   unpack 72 1 795349468461017787468,
   unpack 67 1 141715842936964381733,
   unpack 63 1 2265116887086843788,
   unpack 59 1 559841581378541722,
   unpack 57 1 32040492783236111,
   unpack 54 1 15095447792035965,
   unpack 51 1 66142378363611,
   unpack 48 1 279900622828007,
   unpack 45 1 7827451254702,
   unpack 43 1 7433332763211,
   unpack 39 1 502351699623,
   unpack 39 1 545567834863,
   unpack 35 1 25904543420,
   unpack 37 1 135141011662,
   unpack 30 1 70707369,
   unpack 35 1 33892271183,
   unpack 30 1 1033752485,
   unpack 34 1 14365316768,
   unpack 72 1 1065654257160962663867,
   unpack 67 1 120961960016099771503,
   unpack 62 1 471234031038548664,
   unpack 59 1 503984537783138295,
   unpack 56 1 6913319908083401,
   unpack 54 1 13525691656653814,
   unpack 51 1 351308296502416,
   unpack 48 1 217901553991120,
   unpack 45 1 4201134773793,
   unpack 40 1 891354837329,
   unpack 40 1 11733276958,
   unpack 38 1 64688838781,
   unpack 38 1 40915185921,
   unpack 34 1 16836831249,
   unpack 36 1 12678772398,
   unpack 31 1 1828324059,
   unpack 34 1 2426487544,
   unpack 32 1 3283363494,
   unpack 33 1 1157807675,
   unpack 71 1 429812514610502792768,
   unpack 67 1 111111007702207569012,
   unpack 62 1 414878296785583801,
   unpack 59 1 465952108640565630,
   unpack 56 1 14200820395141243,
   unpack 53 1 7556723781135679,
   unpack 50 1 54874681497464,
   unpack 47 1 119924647950064,
   unpack 44 1 4296549919876,
   unpack 42 1 3748426966683,
   unpack 38 1 268296757314,
   unpack 39 1 433088159620,
   unpack 31 1 49291482,
   unpack 37 1 112559292175,
   unpack 31 1 1964105525,
   unpack 35 1 27056542793,
   unpack 31 1 99903464,
   unpack 33 1 8063545848,
   unpack 30 1 172959570,
   unpack 32 1 3902815857,
   unpack 71 1 314619145266048831229,
   unpack 66 1 69409044107173975360,
   unpack 62 1 520505263737303427,
   unpack 59 1 446902399702875715,
   unpack 55 1 2992781143466515,
   unpack 52 1 4265623206643535,
   unpack 50 1 247142120632298,
   unpack 45 1 35004998202038,
   unpack 43 1 1435066287964,
   unpack 39 1 44242703120,
   unpack 40 1 265606976291,
   unpack 37 1 20440691778,
   unpack 38 1 52622925715,
   unpack 35 1 27728970434,
   unpack 35 1 2529735521,
   unpack 32 1 3770744958,
   unpack 34 1 3160540121,
   unpack 32 1 3709552051,
   unpack 33 1 1520187340,
   unpack 28 1 49728282,
   unpack 32 1 611856036,
   unpack 71 1 223670173378230486127,
   unpack 66 1 69976594418565344548,
   unpack 62 1 916591873931204657,
   unpack 58 1 285097837441350752,
   unpack 54 1 431627942048162,
   unpack 52 1 3837156885290044,
   unpack 48 1 7407151874982,
   unpack 46 1 54514893849033,
   unpack 42 1 4242890894113,
   unpack 41 1 1836493904833,
   unpack 39 1 469087918095,
   unpack 39 1 437158137642,
   unpack 33 1 7592183957,
   unpack 37 1 114529823159,
   unpack 32 1 3238639320,
   unpack 35 1 29261042493,
   unpack 33 1 1368860459,
   unpack 34 1 13480367284,
   unpack 31 1 31126692,
   unpack 33 1 6943407625,
   unpack 32 1 1037663415,
   unpack 33 1 6485615132,
   unpack 72 1 777564706838282568380,
   unpack 66 1 68631547565184349639,
   unpack 62 1 682152540713463501,
   unpack 58 1 230133774147057503,
   unpack 54 1 1512304283510108,
   unpack 51 1 1945828357056503,
   unpack 49 1 138366174619206,
   unpack 44 1 13590254885395,
   unpack 43 1 1697659263063,
   unpack 41 1 476424146046,
   unpack 40 1 239205805206,
   unpack 37 1 19123081180,
   unpack 38 1 60160819302,
   unpack 36 1 56824971698,
   unpack 36 1 16086694846,
   unpack 34 1 16724576295,
   unpack 35 1 8521227400,
   unpack 34 1 13313515367,
   unpack 34 1 3960667984,
   unpack 32 1 3522589603,
   unpack 33 1 2024458966,
   unpack 32 1 3437349006,
   unpack 32 1 614580203,
   unpack 73 1 1828280509418383247614,
   unpack 66 1 69436911912313017863,
   unpack 62 1 388521269835314192,
   unpack 58 1 216711747610775161,
   unpack 53 1 862005335968608,
   unpack 51 1 2076954566711519,
   unpack 48 1 51388791591639,
   unpack 45 1 33283160260754,
   unpack 41 1 284636823740,
   unpack 40 1 1082897125487,
   unpack 38 1 244356195932,
   unpack 38 1 257954605427,
   unpack 36 1 487660310,
   unpack 37 1 126408610465,
   unpack 35 1 2944561331,
   unpack 36 1 53830201840,
   unpack 34 1 331505706,
   unpack 34 1 15747043298,
   unpack 33 1 1936211195,
   unpack 33 1 6455971228,
   unpack 29 1 91447469,
   unpack 28 1 208783747,
   unpack 32 1 3636423929,
   unpack 31 1 1657522870,
   unpack 74 1 4135483482895090111254,
   unpack 67 1 117978414053687729321,
   unpack 62 1 269066242868179927,
   unpack 58 1 218174497857444425,
   unpack 53 1 246588932464294,
   unpack 52 1 3432612478759830,
   unpack 48 1 15801586957938,
   unpack 46 1 62961496541330,
   unpack 43 1 1643872930727,
   unpack 41 1 1660567957265,
   unpack 38 1 43162723164,
   unpack 33 1 1127201504,
   unpack 38 1 37549224533,
   unpack 37 1 118905085413,
   unpack 37 1 28327682546,
   unpack 36 1 57723543122,
   unpack 35 1 456093671,
   unpack 35 1 27229368358,
   unpack 34 1 2556016797,
   unpack 30 1 222437140,
   unpack 30 1 920589406,
   unpack 33 1 164686628,
   unpack 33 1 8170382552,
   unpack 34 1 1316548486,
   unpack 34 1 15160317085,
   unpack 74 1 1833744025844426728159,
   unpack 68 1 223406141057320062249,
   unpack 63 1 2001226877598187066,
   unpack 58 1 239517043213045880,
   unpack 55 1 4482110332929569,
   unpack 52 1 3807662079640304,
   unpack 50 1 234550068002141,
   unpack 47 1 130478821160127,
   unpack 44 1 2698924565320,
   unpack 43 1 6847556106151,
   unpack 39 1 505110969349,
   unpack 38 1 218319055205,
   unpack 32 1 939653226,
   unpack 37 1 126788754532,
   unpack 36 1 5726419052,
   unpack 36 1 65638713251,
   unpack 35 1 617135196,
   unpack 35 1 33338017887,
   unpack 35 1 4323586890,
   unpack 35 1 27235628432,
   unpack 34 1 1046048568,
   unpack 34 1 16040338313,
   unpack 34 1 2469884925,
   unpack 34 1 14089929122,
   unpack 33 1 1180471949,
   unpack 32 1 224636282,
   unpack 75 1 8520485056305252305247,
   unpack 69 1 447924114542244971305,
   unpack 63 1 9321434802634689,
   unpack 59 1 546809446481069913,
   unpack 57 1 35192048627448321,
   unpack 53 1 8952199420932014,
   unpack 51 1 333901705813041,
   unpack 49 1 433419623570958,
   unpack 46 1 8087091247579,
   unpack 43 1 8498687327349,
   unpack 41 1 237495604994,
   unpack 35 1 4980723089,
   unpack 33 1 440634920,
   unpack 35 1 6777385770,
   unpack 33 1 6586552965,
   unpack 36 1 57617802283,
   unpack 36 1 14157800818,
   unpack 34 1 14202365197,
   unpack 34 1 3284929506,
   unpack 34 1 15996071145,
   unpack 35 1 7654382428,
   unpack 33 1 7815515329,
   unpack 32 1 943349714,
   unpack 35 1 27648999884,
   unpack 36 1 15707737070,
   unpack 35 1 29798985312,
   unpack 36 1 52354677405,
   unpack 75 1 1118278663600356280529,
   unpack 70 1 935478498459475122469,
   unpack 65 1 5611803482877975602,
   unpack 61 1 2058524242956158292,
   unpack 58 1 706702083101184,
   unpack 55 1 34003514342769675,
   unpack 52 1 53856056278663,
   unpack 50 1 986656569117952,
   unpack 48 1 37482948802790,
   unpack 46 1 56018376545433,
   unpack 44 1 4146912565219,
   unpack 42 1 3654837565103,
   unpack 40 1 187103793477,
   unpack 37 1 23194496040,
   unpack 37 1 121450695868,
   unpack 39 1 418816807812,
   unpack 39 1 49752973326,
   unpack 39 1 449385846023,
   unpack 38 1 13025581625,
   unpack 38 1 258917300974,
   unpack 39 1 118334949919,
   unpack 39 1 431062095736,
   unpack 39 1 120662832651,
   unpack 38 1 265286750431,
   unpack 38 1 26669012171,
   unpack 37 1 127645503149,
   unpack 38 1 1645444376,
   unpack 40 1 1072481306545,
   unpack 75 1 2739897106755762910190,
   unpack 71 1 2054055237906587279115,
   unpack 67 1 21238657590044762468,
   unpack 63 1 9017951505467808740,
   unpack 60 1 26731412979806076,
   unpack 58 1 216425127988495801,
   unpack 54 1 795575264116573,
   unpack 52 1 3736222966653415,
   unpack 50 1 97442337488940,
   unpack 48 1 258258966388680,
   unpack 46 1 13308270115766,
   unpack 44 1 15020738395930,
   unpack 42 1 3694305846,
   unpack 41 1 1780583737383,
   unpack 41 1 259762978694,
   unpack 42 1 3640442073830,
   unpack 42 1 452721550474,
   unpack 42 1 3927619998133,
   unpack 42 1 668548922872,
   unpack 42 1 3519239217490,
   unpack 42 1 797337657249,
   unpack 42 1 3944900728916,
   unpack 42 1 355597632726,
   unpack 42 1 3659966850005,
   unpack 41 1 40301335738,
   unpack 41 1 1685132649421,
   unpack 40 1 118471054993,
   unpack 43 1 7747063322360,
   unpack 46 1 16346073667657,
   unpack 79 1 148375514651609469842618,
   unpack 73 1 8475766064545702332504,
   unpack 69 1 78975409084395262637,
   unpack 66 1 56412828290584099634,
   unpack 63 1 1924684823443667168,
   unpack 60 1 949893785853957380,
   unpack 57 1 20794664338001175,
   unpack 55 1 28039289809737945,
   unpack 53 1 1578725653667718,
   unpack 51 1 1899375918514275,
   unpack 49 1 131430534811417,
   unpack 47 1 115230091933943,
   unpack 47 1 27626529575511,
   unpack 47 1 120812727650121,
   unpack 47 1 27214564915896,
   unpack 47 1 106208709124288,
   unpack 46 1 3208119979082,
   unpack 46 1 65214480433052,
   unpack 46 1 5812365099746,
   unpack 46 1 64107459466942,
   unpack 46 1 8120259434040,
   unpack 46 1 59293570984694,
   unpack 46 1 13158649080046,
   unpack 46 1 57006266815232,
   unpack 46 1 12068116617779,
   unpack 46 1 63009286775998,
   unpack 46 1 1087242764475,
   unpack 46 1 59963047354246,
   unpack 47 1 110844933671549,
   unpack 49 1 105763938418212]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 48 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 48 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 48 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 48 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 48 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 48 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 48 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 48 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 48 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 48 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 48 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 48 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 48 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 48 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 48 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 48 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 48 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 48 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 48 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 48 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 48 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 48 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 48 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 48 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 48 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 48 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 48 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 48 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 48 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 48 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 48 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 48 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s48

namespace FermionOffset.Pt30s49

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 128 1 270141183460469231731687303715884105728

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 122 1 891392727344557080376916705285888617,
   unpack 116 1 1410926229119494047841620390251868,
   unpack 111 1 2052738649775850367663137861885707,
   unpack 113 1 192697081323341096264653617771721,
   unpack 106 1 15396216685645110533305612335077,
   unpack 102 1 89131087658461644669312974642,
   unpack 107 1 24455158314096459575912991922562,
   unpack 103 1 8176861303660688605787755054598,
   unpack 98 1 38839598000603857810086428966,
   unpack 93 1 9680333797196681120746284530,
   unpack 106 1 18142585398963060353492437662466,
   unpack 99 1 631997265465442692602628630943,
   unpack 95 1 99581028090640486847044901,
   unpack 90 1 997553444946004609521465291,
   unpack 85 1 5005607587312541796327740,
   unpack 103 1 1669228960770063242899034133330,
   unpack 97 1 154693314943656172515922188590,
   unpack 91 1 326852085523526399848496715,
   unpack 89 1 500374094398176460855165595,
   unpack 85 1 34084508590760655218339514,
   unpack 82 1 4190313744310311144960314,
   unpack 100 1 14081018426567233764612392848,
   unpack 93 1 7730195144092823164310809776,
   unpack 90 1 193994394222488733480708476,
   unpack 84 1 3271354521078726274915312,
   unpack 80 1 39622795976659793802054,
   unpack 77 1 138682697249553028082915,
   unpack 76 1 16932512997683408724899,
   unpack 98 1 60842555152048119349168608506,
   unpack 92 1 3959566999146131770442392182,
   unpack 86 1 64840650438652494665556199,
   unpack 83 1 8097478557993968579107265,
   unpack 79 1 517061119102685733607342,
   unpack 77 1 114314951506605985107521,
   unpack 70 1 987285826631463682601,
   unpack 71 1 2163535542614890773156,
   unpack 96 1 10137890656636582853786154752,
   unpack 87 1 117024961269297878749326199,
   unpack 83 1 2404228782463520608140947,
   unpack 79 1 138085720613969031319754,
   unpack 77 1 30875837665110906576176,
   unpack 73 1 272421000040852050188,
   unpack 72 1 566440891457380783778,
   unpack 68 1 1524123887301052482,
   unpack 68 1 71427071677856072315,
   unpack 93 1 688766757251211302075376569,
   unpack 86 1 76195344832364666696270934,
   unpack 82 1 4372410226854592454471870,
   unpack 79 1 471149424018420349788591,
   unpack 75 1 31543919000220370010181,
   unpack 72 1 4303394252040873319267,
   unpack 68 1 230649238973241466248,
   unpack 67 1 126269506574347888147,
   unpack 60 1 65463485730296843,
   unpack 63 1 7440961747258431098,
   unpack 91 1 118769037068128920648001843,
   unpack 83 1 472481697639548456348148,
   unpack 79 1 37447088924191466593362,
   unpack 74 1 994505344347269657018,
   unpack 72 1 746169937090403948454,
   unpack 68 1 48065678885690277321,
   unpack 67 1 3367686191609056291,
   unpack 61 1 70585520028727251,
   unpack 63 1 1732931878357911084,
   unpack 58 1 235529281036593485,
   unpack 58 1 31779005218010937,
   unpack 89 1 132737593307159035706704714,
   unpack 82 1 4181163092741980350391962,
   unpack 75 1 3292303251491004207040,
   unpack 74 1 15558652371915063689798,
   unpack 71 1 1849323091297015993900,
   unpack 69 1 445784268960109318245,
   unpack 56 1 70051198775016502,
   unpack 63 1 8120884768693904866,
   unpack 60 1 117690429764529207,
   unpack 57 1 138636418968484544,
   unpack 56 1 13031738179757729,
   unpack 53 1 7245749091342251,
   unpack 86 1 11198448372225987245277237,
   unpack 80 1 929308554298928576138494,
   unpack 77 1 34740971767252705597098,
   unpack 70 1 1116661171801451491374,
   unpack 68 1 54632706448255124208,
   unpack 65 1 35145650400614259947,
   unpack 64 1 3015670957484124622,
   unpack 62 1 3587317048022174262,
   unpack 59 1 131436590699532848,
   unpack 56 1 67201836051268869,
   unpack 54 1 2930137752398920,
   unpack 49 1 454720894643198,
   unpack 51 1 174274594736149,
   unpack 84 1 1687430445686482202066057,
   unpack 79 1 579746997974484775685349,
   unpack 74 1 2205891483264429595188,
   unpack 70 1 1140603518330481915780,
   unpack 67 1 27395781687038623483,
   unpack 65 1 35151158834715129440,
   unpack 63 1 1880729607356954600,
   unpack 61 1 1799264910895035912,
   unpack 58 1 67106239002359238,
   unpack 55 1 32271661370834735,
   unpack 52 1 444567519730731,
   unpack 51 1 2051083901769110,
   unpack 48 1 15943276388878,
   unpack 49 1 452080084775166,
   unpack 84 1 311140895714382277282562,
   unpack 78 1 272285260288391808493768,
   unpack 75 1 9156903036272022304101,
   unpack 69 1 478047745569882336614,
   unpack 67 1 767498708448021910,
   unpack 65 1 27842456614838513587,
   unpack 62 1 119054947171066837,
   unpack 60 1 915422106337079088,
   unpack 57 1 35986714543412534,
   unpack 54 1 16599868367277146,
   unpack 52 1 252170666197578,
   unpack 49 1 95697953895970,
   unpack 50 1 206702900653301,
   unpack 47 1 18720302413563,
   unpack 47 1 11554269343875,
   unpack 83 1 1122800799324033097432302,
   unpack 78 1 257851300030598734989597,
   unpack 72 1 384179992835869826162,
   unpack 70 1 962577356485240390962,
   unpack 67 1 30648766111383787605,
   unpack 65 1 27760198367101098757,
   unpack 62 1 991979097260207190,
   unpack 59 1 519699169438302666,
   unpack 56 1 17149732551784873,
   unpack 54 1 15741401425562345,
   unpack 46 1 14699012365505,
   unpack 50 1 1026592318716704,
   unpack 44 1 16606284767987,
   unpack 47 1 122104471868371,
   unpack 45 1 31444361379301,
   unpack 46 1 53765522730418,
   unpack 82 1 591638994186723418761456,
   unpack 78 1 229081583374999023383389,
   unpack 72 1 884601445916661106743,
   unpack 69 1 542037280202586588469,
   unpack 67 1 33139428730806395519,
   unpack 64 1 15367504558391495277,
   unpack 62 1 1037330810533936148,
   unpack 58 1 276471420204505661,
   unpack 56 1 14587953048548377,
   unpack 52 1 4355660209548339,
   unpack 51 1 169343628653221,
   unpack 48 1 38314765613506,
   unpack 49 1 124143944431252,
   unpack 46 1 15983044301098,
   unpack 46 1 10606926199402,
   unpack 43 1 341443781025,
   unpack 43 1 610873590372,
   unpack 82 1 953694230393639879224735,
   unpack 77 1 124765081248924500226030,
   unpack 72 1 797217692542235254820,
   unpack 69 1 540826832925391899060,
   unpack 66 1 5875446069017458732,
   unpack 64 1 14487598173147930927,
   unpack 61 1 312957462658774454,
   unpack 58 1 271709073584499761,
   unpack 55 1 8731241671806594,
   unpack 53 1 7438320403594560,
   unpack 47 1 127671232699178,
   unpack 49 1 506819925759151,
   unpack 45 1 32980429634041,
   unpack 46 1 67983151668100,
   unpack 44 1 13774556524337,
   unpack 45 1 27224123788365,
   unpack 36 1 56798460499,
   unpack 43 1 6729899127386,
   unpack 82 1 993675471224427467505817,
   unpack 77 1 115730765565763047938878,
   unpack 72 1 355949192526187417109,
   unpack 69 1 488514127639305668791,
   unpack 66 1 11429888537536073008,
   unpack 63 1 8324367732384357685,
   unpack 61 1 464090065778826163,
   unpack 57 1 138799570566064451,
   unpack 55 1 6106999922562929,
   unpack 51 1 2009328627887341,
   unpack 50 1 121614486995746,
   unpack 47 1 8743452944433,
   unpack 48 1 68360256323804,
   unpack 44 1 1563641942098,
   unpack 45 1 4610889736199,
   unpack 42 1 37953586015,
   unpack 44 1 4243400042718,
   unpack 41 1 1921924678304,
   unpack 43 1 2021998051709,
   unpack 81 1 271146333892703753420684,
   unpack 77 1 117477911716503128082747,
   unpack 72 1 495582298505000856751,
   unpack 69 1 454690215767299332098,
   unpack 66 1 18332312458936170369,
   unpack 63 1 7404617862151260570,
   unpack 60 1 132209884087984468,
   unpack 57 1 127392414147831098,
   unpack 54 1 2752010214933680,
   unpack 52 1 3622282196409849,
   unpack 48 1 256726036654549,
   unpack 49 1 476199845670433,
   unpack 46 1 67897087910480,
   unpack 46 1 69798119071369,
   unpack 44 1 13554508974998,
   unpack 45 1 27670167664132,
   unpack 41 1 326231488812,
   unpack 42 1 4314888025705,
   unpack 41 1 351324874208,
   unpack 42 1 3950671480160,
   unpack 82 1 540786566320003006328950,
   unpack 76 1 72989452250642827838987,
   unpack 72 1 644391195468003659244,
   unpack 68 1 279479013350723774658,
   unpack 65 1 4338546963065217192,
   unpack 62 1 4106862656483934950,
   unpack 60 1 222882426627434111,
   unpack 56 1 61082392210339815,
   unpack 54 1 2621155556954056,
   unpack 49 1 102352649907322,
   unpack 50 1 87652219199335,
   unpack 48 1 15570477076974,
   unpack 48 1 56063245917509,
   unpack 45 1 7109962792463,
   unpack 45 1 1408237907774,
   unpack 41 1 524356927521,
   unpack 44 1 3966100272063,
   unpack 41 1 2063707527605,
   unpack 43 1 1822613587115,
   unpack 40 1 938944841811,
   unpack 42 1 24592762735,
   unpack 82 1 482037674819669580676300,
   unpack 76 1 68255171881491579690926,
   unpack 72 1 754206943521763764112,
   unpack 68 1 263518275897473284365,
   unpack 64 1 2441149905095004092,
   unpack 62 1 4086386426366365855,
   unpack 58 1 10350322596245854,
   unpack 56 1 64594839488321298,
   unpack 51 1 1738280939432511,
   unpack 51 1 1979164387036091,
   unpack 49 1 517938836961328,
   unpack 49 1 460503068582283,
   unpack 47 1 113059296758672,
   unpack 47 1 110755936177904,
   unpack 44 1 15815048124760,
   unpack 45 1 28773760767585,
   unpack 41 1 1650975110700,
   unpack 43 1 8408285953698,
   unpack 40 1 173914618280,
   unpack 43 1 7321699813671,
   unpack 41 1 1799845574625,
   unpack 43 1 6805594832141,
   unpack 82 1 181294963747572876055286,
   unpack 76 1 70752670998103942383352,
   unpack 72 1 926214394310165995357,
   unpack 67 1 131996538681011001802,
   unpack 64 1 2344340993344054971,
   unpack 61 1 2038760679757142651,
   unpack 58 1 16115851688776246,
   unpack 54 1 15916064992627702,
   unpack 52 1 442531425111917,
   unpack 49 1 97306503664561,
   unpack 49 1 30857464055772,
   unpack 48 1 69705815511792,
   unpack 48 1 65944776538575,
   unpack 40 1 271943894632,
   unpack 45 1 955262233844,
   unpack 40 1 917520148664,
   unpack 44 1 4251458427176,
   unpack 42 1 4090053676112,
   unpack 43 1 2165180046225,
   unpack 40 1 839147372210,
   unpack 42 1 1053204126681,
   unpack 41 1 1753114866761,
   unpack 41 1 246300705123,
   unpack 83 1 2277943235478174751644781,
   unpack 76 1 71597091057588904805782,
   unpack 71 1 27140418005135027153,
   unpack 66 1 68625397319192146336,
   unpack 64 1 2682319159812914545,
   unpack 60 1 1083762947755668825,
   unpack 58 1 55095879307237921,
   unpack 55 1 31155860436984006,
   unpack 51 1 278218548466750,
   unpack 50 1 1037519444444074,
   unpack 48 1 267283555856017,
   unpack 49 1 427998636175921,
   unpack 46 1 53548100418255,
   unpack 47 1 116958472007978,
   unpack 42 1 414148291939,
   unpack 45 1 30473630156022,
   unpack 43 1 1840545562936,
   unpack 43 1 7693058829742,
   unpack 42 1 812617113844,
   unpack 42 1 3460525852147,
   unpack 41 1 2011387674891,
   unpack 41 1 2137005539809,
   unpack 42 1 3654562445409,
   unpack 38 1 209987483789,
   unpack 83 1 711293488157371972989669,
   unpack 76 1 67426484290976680529417,
   unpack 72 1 1140774951296403404337,
   unpack 67 1 118099047394202034325,
   unpack 64 1 3386958274728435486,
   unpack 61 1 1816067267190630984,
   unpack 58 1 21636141813619918,
   unpack 55 1 35206829833148344,
   unpack 54 1 4229676337465723,
   unpack 48 1 5537229882808,
   unpack 50 1 239167231637511,
   unpack 48 1 1531351227623,
   unpack 47 1 1127933102087,
   unpack 45 1 27634395238972,
   unpack 46 1 14466277090985,
   unpack 44 1 14363021752195,
   unpack 44 1 1979094471162,
   unpack 44 1 13480779610493,
   unpack 43 1 921052466093,
   unpack 40 1 195441625238,
   unpack 42 1 940700226389,
   unpack 42 1 627138259206,
   unpack 42 1 3861046497152,
   unpack 44 1 3315115141237,
   unpack 43 1 8197796222362,
   unpack 84 1 4737367979992615646626769,
   unpack 77 1 119935001188256728728090,
   unpack 72 1 894305303653735935474,
   unpack 68 1 241795528186030867575,
   unpack 64 1 856977154372593379,
   unpack 62 1 3812892254565447650,
   unpack 59 1 122026628617277901,
   unpack 57 1 132621315366138691,
   unpack 54 1 3231786523425695,
   unpack 52 1 4080554845589857,
   unpack 50 1 845675216356732,
   unpack 48 1 228890340867720,
   unpack 47 1 125836514907486,
   unpack 46 1 69633167405980,
   unpack 42 1 1095046467333,
   unpack 45 1 28900956414557,
   unpack 42 1 226308660839,
   unpack 43 1 8442738609960,
   unpack 43 1 1778298417729,
   unpack 43 1 7144968495575,
   unpack 43 1 1898020394297,
   unpack 43 1 6598521764714,
   unpack 42 1 560445476580,
   unpack 43 1 8179888317383,
   unpack 43 1 43723277901,
   unpack 44 1 568955155009,
   unpack 84 1 4311039282944641825649079,
   unpack 78 1 254120265504795659383134,
   unpack 73 1 2194305171081244291286,
   unpack 69 1 489772839231166340238,
   unpack 66 1 7620201621989108852,
   unpack 63 1 7446082821919012690,
   unpack 61 1 539596021501107579,
   unpack 58 1 254722633846029673,
   unpack 56 1 16209034413803287,
   unpack 52 1 4493450994090457,
   unpack 50 1 1478351993544,
   unpack 48 1 223265300240503,
   unpack 39 1 460439343836,
   unpack 46 1 13750704226128,
   unpack 42 1 3583715530099,
   unpack 46 1 52917218722550,
   unpack 45 1 212881998258,
   unpack 45 1 26729231055158,
   unpack 43 1 607607723600,
   unpack 44 1 15855176116304,
   unpack 45 1 7916919373753,
   unpack 45 1 27885445769319,
   unpack 44 1 3740882076142,
   unpack 43 1 7072864726116,
   unpack 44 1 497849157470,
   unpack 46 1 61870468513088,
   unpack 46 1 11313660405437,
   unpack 84 1 4309046552704361164846847,
   unpack 79 1 530016353128166365923736,
   unpack 74 1 951247700509811376015,
   unpack 71 1 1786293252688975289988,
   unpack 68 1 56383481107403676480,
   unpack 65 1 29214831881578867958,
   unpack 62 1 976044758858270440,
   unpack 59 1 510679826661466274,
   unpack 57 1 26318716312751016,
   unpack 54 1 14942486123672752,
   unpack 52 1 197528792393178,
   unpack 51 1 1844583921695232,
   unpack 49 1 6886158589998,
   unpack 44 1 1405696023495,
   unpack 47 1 17505136048702,
   unpack 48 1 270623341561167,
   unpack 49 1 131909218731883,
   unpack 48 1 266351753647859,
   unpack 48 1 31287957201681,
   unpack 48 1 256815339071183,
   unpack 48 1 21063630226180,
   unpack 48 1 263694785077530,
   unpack 48 1 25624485988763,
   unpack 48 1 257513330580273,
   unpack 48 1 41502141713627,
   unpack 48 1 243864151673558,
   unpack 48 1 45716440810822,
   unpack 49 1 441759867078586,
   unpack 85 1 6143658751792799677526860,
   unpack 81 1 1919675646547667054876194,
   unpack 77 1 35322935780195536535599,
   unpack 73 1 8092491440801646118621,
   unpack 70 1 227723571595364866019,
   unpack 67 1 111118429161825718609,
   unpack 63 1 276484130937235704,
   unpack 61 1 1935061458524736872,
   unpack 59 1 116083820757582785,
   unpack 56 1 71748417428639424,
   unpack 54 1 1517045120392872,
   unpack 52 1 4361010355162661,
   unpack 52 1 846500121808559,
   unpack 51 1 2061909160665103,
   unpack 51 1 453714756672632,
   unpack 51 1 2022791800307091,
   unpack 51 1 202972809893167,
   unpack 51 1 2052392650459492,
   unpack 51 1 180210936668890,
   unpack 51 1 2025080533686578,
   unpack 51 1 285180044144728,
   unpack 51 1 2006839578408243,
   unpack 51 1 61207212107112,
   unpack 51 1 2134027242515754,
   unpack 51 1 420372185225105,
   unpack 50 1 1007788661768436,
   unpack 51 1 532400598300482,
   unpack 52 1 4029239157557870,
   unpack 53 1 2180386924213249,
   unpack 89 1 126083177923083794217775502,
   unpack 83 1 8048554448387473409789741,
   unpack 79 1 111567337770844718605698,
   unpack 75 1 36758330392789578247659,
   unpack 72 1 535296643189544159644,
   unpack 69 1 478656905997920727937,
   unpack 66 1 4612064608490818819,
   unpack 64 1 16519682940734400102,
   unpack 62 1 800410585400726815,
   unpack 60 1 887717758552971469,
   unpack 58 1 47096031688833930,
   unpack 57 1 114551711062127598,
   unpack 56 1 4631751144984012,
   unpack 56 1 63702046720958873,
   unpack 56 1 14553767395256563,
   unpack 56 1 54507596904087131,
   unpack 55 1 776773946679534,
   unpack 55 1 35811796591964902,
   unpack 56 1 17680830855720446,
   unpack 56 1 54494851615263929,
   unpack 56 1 17847648223325660,
   unpack 55 1 35698425928035596,
   unpack 55 1 1772202932360915,
   unpack 55 1 32639129865899829,
   unpack 55 1 3697590401986125,
   unpack 56 1 55202965473652230,
   unpack 56 1 7549406668357890,
   unpack 56 1 65072411481674372,
   unpack 55 1 28368090683336053,
   unpack 59 1 57011949202773994]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 49 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 49 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 49 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 49 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 49 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 49 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 49 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 49 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 49 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 49 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 49 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 49 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 49 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 49 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 49 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 49 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 49 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 49 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 49 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 49 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 49 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 49 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 49 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 49 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 49 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 49 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 49 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 49 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 49 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 49 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 49 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 49 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s49

namespace FermionOffset.Pt30s50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 121 1 2329227995784915872903807060280344576

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 115 1 2415999535631660656472362492615613,
   unpack 110 1 304011268157337367347983562287074,
   unpack 104 1 16909887708069648768664610010549,
   unpack 107 1 28905771431314358885488441422110,
   unpack 99 1 108491571978919467945221223648,
   unpack 96 1 18125059678187112454404588345,
   unpack 101 1 536249262456797436791428941502,
   unpack 96 1 72212119998014833558807868298,
   unpack 91 1 368404897975015972025270326,
   unpack 87 1 126321890394422843637158144,
   unpack 98 1 9380276544822554791484386147,
   unpack 93 1 8512895629131448350770770427,
   unpack 88 1 18665803134051771289298560,
   unpack 84 1 15090757559830992012668679,
   unpack 79 1 75661363590918717808674,
   unpack 96 1 4377172649108729779134938798,
   unpack 91 1 1885082846780742955947754289,
   unpack 82 1 204099165879775334005308,
   unpack 82 1 4621870464420058281556633,
   unpack 79 1 464974946394793148942984,
   unpack 75 1 36688785046710018009912,
   unpack 94 1 2968300209627849864976844411,
   unpack 86 1 65263435647793016909455710,
   unpack 83 1 194904024169729589636060,
   unpack 76 1 8997027097948579101099,
   unpack 72 1 107850030405650198579,
   unpack 70 1 215440228463762829803,
   unpack 69 1 68226445171682380318,
   unpack 91 1 298828064136600945332671614,
   unpack 85 1 37870374102438238414748042,
   unpack 78 1 226777968478224497794090,
   unpack 76 1 74063141622758122555836,
   unpack 73 1 8038520593682466060486,
   unpack 70 1 920609429371663740865,
   unpack 61 1 10915179929510078,
   unpack 64 1 16511772439074022356,
   unpack 89 1 67629550037387490753280892,
   unpack 81 1 2156744579552666012395684,
   unpack 76 1 5071734811231586524399,
   unpack 72 1 569075194586844065366,
   unpack 69 1 22237475008523730130,
   unpack 66 1 2529216962228036078,
   unpack 65 1 3185735290286104327,
   unpack 61 1 169383033553916874,
   unpack 61 1 483400110222182651,
   unpack 87 1 37482968350367684914693920,
   unpack 79 1 589276798936374413316032,
   unpack 75 1 37720930857010018844575,
   unpack 72 1 4425525687145362579609,
   unpack 69 1 481701327592993807854,
   unpack 66 1 60067260938349119473,
   unpack 61 1 2180825332326152511,
   unpack 60 1 1051615794588666050,
   unpack 56 1 9363280518984327,
   unpack 55 1 34389882037040103,
   unpack 85 1 7905416328855292260042542,
   unpack 78 1 12041092624982373095238,
   unpack 74 1 3707125283401488489693,
   unpack 69 1 109366417210468689346,
   unpack 65 1 5542582457196723696,
   unpack 59 1 455903557979409236,
   unpack 60 1 149584771038223888,
   unpack 57 1 116188016381880470,
   unpack 55 1 867425778756541,
   unpack 52 1 4042800038282403,
   unpack 48 1 47182399793143,
   unpack 82 1 850502404784054297073238,
   unpack 76 1 57477190051366031798433,
   unpack 70 1 997095214272220318040,
   unpack 68 1 224972210994034627775,
   unpack 64 1 16737624664552478568,
   unpack 62 1 3797140389816914598,
   unpack 56 1 60932192553040657,
   unpack 56 1 67840604741815688,
   unpack 53 1 1569952531646372,
   unpack 49 1 544011882455493,
   unpack 47 1 3732776951292,
   unpack 44 1 16450223799427,
   unpack 78 1 12927293944205212185834,
   unpack 74 1 17068662798025107861863,
   unpack 69 1 106906031856748202376,
   unpack 63 1 8339913042864431766,
   unpack 61 1 275549254883284819,
   unpack 58 1 221303377765666108,
   unpack 57 1 31340711057947457,
   unpack 55 1 27702851511733066,
   unpack 51 1 302655554703903,
   unpack 49 1 484934763530281,
   unpack 47 1 11059455081021,
   unpack 46 1 15921695855793,
   unpack 45 1 3159208080751,
   unpack 77 1 13252246235384759364659,
   unpack 73 1 8039937843489830247498,
   unpack 66 1 5172372090568793864,
   unpack 59 1 130506271141396284,
   unpack 61 1 150609550105591170,
   unpack 57 1 122622504430315565,
   unpack 56 1 12815242088865571,
   unpack 53 1 9005699957818659,
   unpack 50 1 113750216896591,
   unpack 49 1 492799744862249,
   unpack 44 1 17261786299724,
   unpack 45 1 29139327512277,
   unpack 42 1 3350228111689,
   unpack 43 1 6960726397248,
   unpack 77 1 27510701372479165849902,
   unpack 72 1 4575039282026055706386,
   unpack 66 1 6028263601902297977,
   unpack 62 1 4593217813457415050,
   unpack 61 1 532148771686286425,
   unpack 58 1 218271236852165343,
   unpack 55 1 3363322917860999,
   unpack 52 1 4243986537984186,
   unpack 50 1 66849883629279,
   unpack 48 1 211311420292414,
   unpack 46 1 14679164070484,
   unpack 43 1 1023946743400,
   unpack 43 1 1098861941682,
   unpack 41 1 514407159135,
   unpack 40 1 29131081704,
   unpack 77 1 37347123330148205329319,
   unpack 71 1 2172228698510997194182,
   unpack 65 1 8680080370829724456,
   unpack 63 1 8026572740898854749,
   unpack 60 1 213650123454277859,
   unpack 57 1 140499865916777248,
   unpack 54 1 242855321012104,
   unpack 52 1 4183725112502163,
   unpack 49 1 54805624039141,
   unpack 48 1 227314803561561,
   unpack 42 1 3981940840418,
   unpack 43 1 8137847866439,
   unpack 40 1 839673138318,
   unpack 40 1 1012327900897,
   unpack 38 1 243178812453,
   unpack 39 1 424611353881,
   unpack 76 1 18841853148311284606909,
   unpack 71 1 1843082029988857165842,
   unpack 63 1 470085658113799391,
   unpack 63 1 7181272213311915283,
   unpack 60 1 233201092911069175,
   unpack 57 1 111194523191174851,
   unpack 55 1 8507891387974102,
   unpack 51 1 2108010287621313,
   unpack 50 1 236863407906719,
   unpack 46 1 56000692310313,
   unpack 45 1 8220940181316,
   unpack 42 1 1087530613844,
   unpack 42 1 1093123111575,
   unpack 39 1 103589999488,
   unpack 39 1 107868456904,
   unpack 34 1 16984622931,
   unpack 36 1 3534588517,
   unpack 74 1 901168174266138686352,
   unpack 70 1 999220764011917854253,
   unpack 65 1 1373585695496444730,
   unpack 62 1 4407469969806203796,
   unpack 60 1 281459632599471478,
   unpack 56 1 69025265535573000,
   unpack 54 1 3254301712204267,
   unpack 52 1 3420699815697215,
   unpack 49 1 110669658189593,
   unpack 46 1 64712298395712,
   unpack 38 1 31135740550,
   unpack 42 1 3817188071000,
   unpack 39 1 498170911476,
   unpack 39 1 489332616602,
   unpack 37 1 113501634882,
   unpack 37 1 132728551069,
   unpack 34 1 3847598979,
   unpack 36 1 53011131891,
   unpack 75 1 1310195415647901611168,
   unpack 69 1 523507441306576577353,
   unpack 66 1 16578950425871090103,
   unpack 62 1 4176436285817388487,
   unpack 59 1 63572293767458782,
   unpack 56 1 57536825723590970,
   unpack 54 1 3596246962264459,
   unpack 51 1 1801335448281975,
   unpack 49 1 116343833148797,
   unpack 44 1 15424896619113,
   unpack 44 1 3872258668263,
   unpack 40 1 106759498544,
   unpack 40 1 153170859630,
   unpack 37 1 28230036776,
   unpack 38 1 61072665121,
   unpack 33 1 8054533883,
   unpack 36 1 2979555367,
   unpack 33 1 871360321,
   unpack 36 1 11993307891,
   unpack 76 1 14915316715689757601886,
   unpack 70 1 909084775021026528141,
   unpack 65 1 1891298033963046198,
   unpack 62 1 4021972977688416033,
   unpack 58 1 50621107355691747,
   unpack 56 1 61162747955657948,
   unpack 53 1 1616282994750871,
   unpack 51 1 1857111161273189,
   unpack 47 1 10751912891222,
   unpack 46 1 55230338412380,
   unpack 42 1 4280065920669,
   unpack 42 1 3669872993291,
   unpack 40 1 915156473871,
   unpack 40 1 835624321928,
   unpack 37 1 113592246289,
   unpack 38 1 213400188683,
   unpack 33 1 473498465,
   unpack 36 1 62929003241,
   unpack 33 1 602987344,
   unpack 36 1 53273912404,
   unpack 76 1 13763634146406468582664,
   unpack 70 1 996127303428544595282,
   unpack 66 1 18202639097020113143,
   unpack 61 1 2041138602047519649,
   unpack 58 1 62135767005175266,
   unpack 55 1 33790564564453686,
   unpack 53 1 1377122507371122,
   unpack 49 1 557756797519999,
   unpack 48 1 36602184835814,
   unpack 44 1 3421588604412,
   unpack 44 1 4248572365880,
   unpack 42 1 900116060826,
   unpack 41 1 520672942627,
   unpack 38 1 8822048798,
   unpack 38 1 16322562666,
   unpack 35 1 6633689509,
   unpack 36 1 3510513358,
   unpack 34 1 2831915773,
   unpack 36 1 15098163777,
   unpack 33 1 1122255096,
   unpack 35 1 4616403346,
   unpack 76 1 16665473600556824195256,
   unpack 70 1 976878105520544941371,
   unpack 65 1 2491303304497489692,
   unpack 60 1 1038357590905345610,
   unpack 57 1 9077650705093769,
   unpack 55 1 33515195944508112,
   unpack 51 1 24390949183982,
   unpack 50 1 951385084871673,
   unpack 46 1 16883340195352,
   unpack 45 1 27545882298192,
   unpack 42 1 4047774687827,
   unpack 42 1 3631915221224,
   unpack 40 1 978237725380,
   unpack 40 1 891008192915,
   unpack 38 1 206467901992,
   unpack 37 1 117491773290,
   unpack 35 1 31487142421,
   unpack 36 1 52404975835,
   unpack 34 1 15825792970,
   unpack 34 1 16740078968,
   unpack 32 1 4040178775,
   unpack 31 1 2109301654,
   unpack 76 1 15243844281474881015301,
   unpack 70 1 925872046318606544805,
   unpack 64 1 2438237757644651078,
   unpack 60 1 1058513864940216422,
   unpack 57 1 21771971378077544,
   unpack 54 1 17240446922801441,
   unpack 52 1 997453997013418,
   unpack 49 1 460046651909008,
   unpack 46 1 3324580949577,
   unpack 43 1 1420813718127,
   unpack 43 1 1165142125007,
   unpack 41 1 328971980128,
   unpack 41 1 413230717733,
   unpack 38 1 62083666696,
   unpack 38 1 26585988846,
   unpack 36 1 15874723477,
   unpack 36 1 14279582996,
   unpack 34 1 2867267286,
   unpack 34 1 127241288,
   unpack 34 1 2488969456,
   unpack 34 1 3544725099,
   unpack 32 1 3476324929,
   unpack 34 1 3542432921,
   unpack 76 1 16036448790526280604326,
   unpack 69 1 564390640441818258206,
   unpack 62 1 251342609321092715,
   unpack 60 1 1118076077113360029,
   unpack 55 1 1025682472915340,
   unpack 55 1 27060949457051418,
   unpack 50 1 153573943719920,
   unpack 49 1 555731714902029,
   unpack 44 1 16823699511204,
   unpack 45 1 27334349159084,
   unpack 43 1 7680547429729,
   unpack 42 1 3652634100967,
   unpack 40 1 1009440182933,
   unpack 40 1 831331226855,
   unpack 37 1 124042491288,
   unpack 37 1 112812567099,
   unpack 32 1 3242310369,
   unpack 35 1 34281430717,
   unpack 32 1 3635767233,
   unpack 35 1 28346704773,
   unpack 33 1 1536939028,
   unpack 34 1 13097901296,
   unpack 32 1 990166167,
   unpack 33 1 7003515468,
   unpack 76 1 14808481891125426128637,
   unpack 69 1 454568657732762038436,
   unpack 64 1 1566237726076729382,
   unpack 59 1 469495714245509075,
   unpack 57 1 17713194306636597,
   unpack 52 1 3749872358432028,
   unpack 52 1 486935022054471,
   unpack 46 1 60664886844498,
   unpack 48 1 65068569182376,
   unpack 44 1 2888310676697,
   unpack 43 1 1155704674581,
   unpack 42 1 997459598221,
   unpack 39 1 48123328133,
   unpack 33 1 6912549036,
   unpack 38 1 29149084781,
   unpack 36 1 53024207089,
   unpack 36 1 1084187517,
   unpack 34 1 17123217053,
   unpack 36 1 4280358501,
   unpack 35 1 31818879553,
   unpack 36 1 13672711441,
   unpack 35 1 29825105687,
   unpack 35 1 3366963617,
   unpack 35 1 32839524962,
   unpack 36 1 12482779892,
   unpack 76 1 11072063318636200826672,
   unpack 69 1 501773196332021545594,
   unpack 65 1 4743139228576269177,
   unpack 59 1 465752621207994893,
   unpack 58 1 54638711458553967,
   unpack 53 1 8353430949099611,
   unpack 52 1 311241552503028,
   unpack 49 1 509504455877141,
   unpack 47 1 4928439846869,
   unpack 44 1 16859251095289,
   unpack 42 1 927639277890,
   unpack 41 1 532185106363,
   unpack 33 1 8522873820,
   unpack 39 1 444466582536,
   unpack 38 1 6752195656,
   unpack 39 1 423302558282,
   unpack 38 1 43693147995,
   unpack 38 1 246412513795,
   unpack 38 1 46264182718,
   unpack 38 1 247666576470,
   unpack 38 1 34520468628,
   unpack 38 1 228321473580,
   unpack 38 1 34699791869,
   unpack 38 1 246957213629,
   unpack 38 1 31343160844,
   unpack 38 1 213913655158,
   unpack 76 1 6009320919493434270405,
   unpack 71 1 1782904128978298116532,
   unpack 66 1 15396388815173705751,
   unpack 61 1 2209791576507160763,
   unpack 59 1 88115981922584026,
   unpack 55 1 34284728647641580,
   unpack 54 1 4371982535404607,
   unpack 50 1 1062671111510531,
   unpack 48 1 38590741108381,
   unpack 44 1 14326578032609,
   unpack 43 1 1722577288751,
   unpack 42 1 4042269613151,
   unpack 35 1 32036853704,
   unpack 38 1 247337922549,
   unpack 37 1 5292597983,
   unpack 40 1 941238685996,
   unpack 40 1 223450344714,
   unpack 39 1 486156925101,
   unpack 39 1 30227884146,
   unpack 39 1 531777614390,
   unpack 39 1 17276398231,
   unpack 40 1 825111539477,
   unpack 39 1 37952657763,
   unpack 39 1 463863983307,
   unpack 40 1 258786406472,
   unpack 40 1 903702906528,
   unpack 40 1 86870768705,
   unpack 75 1 3999497225090889250671,
   unpack 71 1 2259721397201375686201,
   unpack 67 1 7470815523655324733,
   unpack 63 1 8939803251378065057,
   unpack 61 1 519624645067713413,
   unpack 58 1 239317143027775986,
   unpack 55 1 7819825151152435,
   unpack 51 1 2221356503062573,
   unpack 48 1 7620178082992,
   unpack 44 1 16323535885000,
   unpack 43 1 7844979959740,
   unpack 44 1 14593864783764,
   unpack 43 1 1364025498428,
   unpack 38 1 8685687896,
   unpack 40 1 120553879237,
   unpack 41 1 2108286636495,
   unpack 41 1 111453544871,
   unpack 41 1 1870733568299,
   unpack 41 1 351164104827,
   unpack 41 1 2009094782026,
   unpack 41 1 321741153148,
   unpack 41 1 1774930607359,
   unpack 41 1 203133228230,
   unpack 41 1 1909816724443,
   unpack 40 1 12576772366,
   unpack 41 1 2000780532466,
   unpack 41 1 249529330858,
   unpack 42 1 701663723278,
   unpack 77 1 4853595622890208334800,
   unpack 73 1 8840375601814563981570,
   unpack 69 1 9919215558164593958,
   unpack 66 1 60703089038073126113,
   unpack 63 1 1696503040910828920,
   unpack 60 1 987132085709010218,
   unpack 57 1 28860741977985269,
   unpack 53 1 6916019441849982,
   unpack 50 1 132651422525498,
   unpack 48 1 220783862558615,
   unpack 46 1 15339330953513,
   unpack 44 1 16957155739457,
   unpack 44 1 2637082495734,
   unpack 44 1 13416291862053,
   unpack 43 1 2126963401963,
   unpack 43 1 7883901625801,
   unpack 43 1 972145393490,
   unpack 43 1 7388596763714,
   unpack 43 1 1185470658668,
   unpack 43 1 7815131088025,
   unpack 43 1 1168938042758,
   unpack 43 1 7516230172452,
   unpack 43 1 794634436842,
   unpack 43 1 7879758581639,
   unpack 43 1 1980002989559,
   unpack 41 1 1868773404083,
   unpack 44 1 2364243752395,
   unpack 46 1 56412950433801,
   unpack 39 1 542769798389,
   unpack 81 1 103886082119015738561047,
   unpack 76 1 73035871598577747082807,
   unpack 72 1 671039688846662780900,
   unpack 68 1 273447378858552313424,
   unpack 65 1 446509184928879758,
   unpack 62 1 4514611418643038377,
   unpack 60 1 261495411841436065,
   unpack 56 1 55604609414258709,
   unpack 53 1 434952048603158,
   unpack 52 1 4168510278345534,
   unpack 51 1 473410512221031,
   unpack 49 1 475550133724832,
   unpack 49 1 127448565255090,
   unpack 48 1 277168636616245,
   unpack 48 1 16513118878066,
   unpack 48 1 252084037230372,
   unpack 48 1 33261712561710,
   unpack 48 1 250744376274718,
   unpack 48 1 27514643793767,
   unpack 48 1 255653057113825,
   unpack 48 1 26083945518292,
   unpack 48 1 254631939916910,
   unpack 48 1 31493239742031,
   unpack 48 1 243871053104526,
   unpack 48 1 37466521649885,
   unpack 48 1 258084799616836,
   unpack 49 1 117912442313619,
   unpack 49 1 543717317563490,
   unpack 48 1 26179341500578,
   unpack 52 1 913692345878922]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 50 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 50 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 50 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 50 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 50 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 50 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 50 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 50 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 50 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 50 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 50 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 50 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 50 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 50 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 50 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 50 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 50 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 50 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 50 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 50 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 50 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 50 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 50 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 50 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 50 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 50 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 50 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 50 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 50 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 50 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 50 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 50 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s50

namespace FermionOffset.Pt30s51

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 699342003520903811315214762457939,
   unpack 106 1 8814034453957873519411561126864,
   unpack 101 1 1955803893317572061846444984571,
   unpack 104 1 5020240063034699679242564851721,
   unpack 96 1 19457141312349690808268905631,
   unpack 92 1 611529337061146942030308078,
   unpack 98 1 71770748430319824428359042443,
   unpack 93 1 8099674458096397512494222561,
   unpack 87 1 36285442375209469293155451,
   unpack 83 1 9438045269009211272467685,
   unpack 95 1 8158869422341381777836481800,
   unpack 90 1 1011755513957954694466619618,
   unpack 84 1 1796528613018177600618032,
   unpack 81 1 1872696507671421723619116,
   unpack 73 1 1680632475266386716325,
   unpack 93 1 1686298904124535700329412187,
   unpack 87 1 139590969483083214274770714,
   unpack 77 1 2213179081352880276533,
   unpack 79 1 505804535017629365629736,
   unpack 75 1 31651050857353763775667,
   unpack 71 1 2266319750889072329204,
   unpack 91 1 540857288961216486125810459,
   unpack 83 1 7684640998554024772964776,
   unpack 80 1 121178014377114591822673,
   unpack 72 1 4635685995704452554529,
   unpack 67 1 116424327728874133813,
   unpack 68 1 72770956601268984662,
   unpack 66 1 9448153251970091527,
   unpack 88 1 52958843312073415261824722,
   unpack 82 1 4013181623969923851071666,
   unpack 75 1 6652446690548707306638,
   unpack 73 1 7812058328272799917103,
   unpack 70 1 907887934550944285762,
   unpack 66 1 63903683568126558935,
   unpack 61 1 319885967230557851,
   unpack 61 1 1867714703797734593,
   unpack 86 1 16151078079188105395832071,
   unpack 78 1 233023552797758715302198,
   unpack 73 1 414437103156386392272,
   unpack 67 1 9408784707567378866,
   unpack 66 1 16103980349281867878,
   unpack 63 1 1339572431769177291,
   unpack 62 1 689856826212741803,
   unpack 58 1 53317513020217255,
   unpack 57 1 14487061262031543,
   unpack 83 1 1096720671872476442565043,
   unpack 76 1 67888418095579113105291,
   unpack 68 1 272439593521147268060,
   unpack 68 1 294066726219988102100,
   unpack 65 1 34651844294690891731,
   unpack 62 1 4364065145380039221,
   unpack 54 1 14762676914354885,
   unpack 56 1 71330459089477086,
   unpack 53 1 528803648506543,
   unpack 51 1 2202182422382841,
   unpack 81 1 222897225106503259183934,
   unpack 75 1 9220676089645838249652,
   unpack 70 1 9462946373940757297,
   unpack 65 1 1309693539685178632,
   unpack 61 1 237702742446807712,
   unpack 58 1 223114685262018190,
   unpack 57 1 33141986513686786,
   unpack 54 1 13950012308719397,
   unpack 52 1 970513235831885,
   unpack 48 1 235563629253958,
   unpack 44 1 17187165087940,
   unpack 78 1 17282567666143730602007,
   unpack 72 1 4153087604812313833031,
   unpack 65 1 36381779780716005992,
   unpack 64 1 14934147677575105589,
   unpack 61 1 1794940678131590388,
   unpack 58 1 270880582958407960,
   unpack 51 1 2106781527943824,
   unpack 52 1 4336095350797079,
   unpack 49 1 96173993771766,
   unpack 41 1 24080786205,
   unpack 43 1 812872140586,
   unpack 42 1 3936637885120,
   unpack 75 1 7443468485845309015804,
   unpack 71 1 1820738594363037519142,
   unpack 65 1 4714030778056695589,
   unpack 59 1 102388549753097899,
   unpack 57 1 5255844072034635,
   unpack 55 1 30007480102846402,
   unpack 53 1 2052505574979862,
   unpack 50 1 1092619581608941,
   unpack 47 1 7937243839528,
   unpack 44 1 15813359796327,
   unpack 44 1 4321802603912,
   unpack 40 1 19800361985,
   unpack 41 1 266189426839,
   unpack 73 1 1165720113961372207160,
   unpack 69 1 492770206594696835956,
   unpack 63 1 1617270904849227740,
   unpack 58 1 244934452809464734,
   unpack 58 1 71537917239567494,
   unpack 54 1 13911008071665976,
   unpack 52 1 786275675546885,
   unpack 50 1 865326346500240,
   unpack 46 1 1805959763885,
   unpack 45 1 31542646475032,
   unpack 41 1 481974769053,
   unpack 41 1 1834365833782,
   unpack 36 1 564085595,
   unpack 39 1 456187724829,
   unpack 73 1 1279474102198690155812,
   unpack 69 1 443616022913549958044,
   unpack 62 1 882141790374893138,
   unpack 59 1 475192136105931611,
   unpack 57 1 26252352448068150,
   unpack 54 1 13633044156778116,
   unpack 51 1 142130431066368,
   unpack 49 1 435710612776306,
   unpack 47 1 23323425696323,
   unpack 44 1 14618656180523,
   unpack 42 1 23341567001,
   unpack 32 1 3633849515,
   unpack 39 1 62224856527,
   unpack 35 1 2663869749,
   unpack 37 1 32963251403,
   unpack 73 1 1420655243807416607568,
   unpack 68 1 235090675423868435369,
   unpack 61 1 74377099890509145,
   unpack 59 1 548841561458776228,
   unpack 56 1 12291429795016108,
   unpack 54 1 14081031057953748,
   unpack 50 1 35061877586168,
   unpack 49 1 461110646186201,
   unpack 46 1 9272779969222,
   unpack 44 1 16191418715804,
   unpack 41 1 392846576086,
   unpack 40 1 913117891042,
   unpack 35 1 4529205862,
   unpack 37 1 117106091937,
   unpack 35 1 29619339007,
   unpack 35 1 30302452412,
   unpack 72 1 89531877421013629311,
   unpack 68 1 225574757052918051418,
   unpack 59 1 58793494569762464,
   unpack 59 1 543478529130531905,
   unpack 56 1 8001925918990561,
   unpack 52 1 4462396029729189,
   unpack 51 1 322839613245207,
   unpack 48 1 223928474170720,
   unpack 47 1 34566392080923,
   unpack 42 1 3474364522890,
   unpack 42 1 836285060566,
   unpack 35 1 7476501999,
   unpack 38 1 48149326695,
   unpack 34 1 1966439260,
   unpack 35 1 5002761307,
   unpack 33 1 1831265598,
   unpack 33 1 35253434,
   unpack 72 1 600969549844396577666,
   unpack 67 1 123295560995170923069,
   unpack 62 1 1087966126377896166,
   unpack 59 1 483717931541812764,
   unpack 55 1 1579081654312259,
   unpack 53 1 7687705514880256,
   unpack 50 1 225212618334948,
   unpack 48 1 262564339261124,
   unpack 45 1 2568530834601,
   unpack 43 1 7291376633160,
   unpack 40 1 216727668033,
   unpack 39 1 445468838939,
   unpack 35 1 31578981111,
   unpack 36 1 58047225740,
   unpack 35 1 25897730615,
   unpack 34 1 15262736474,
   unpack 31 1 2070506674,
   unpack 33 1 7469626039,
   unpack 72 1 189070408818300151539,
   unpack 66 1 60905433725688153439,
   unpack 62 1 287996506257011201,
   unpack 58 1 258787998229675572,
   unpack 55 1 387735553217825,
   unpack 52 1 3507332073506699,
   unpack 50 1 122322014817227,
   unpack 47 1 140005271454149,
   unpack 45 1 3363746949067,
   unpack 41 1 1995459751967,
   unpack 41 1 479986220870,
   unpack 36 1 8788222121,
   unpack 37 1 27898393570,
   unpack 35 1 7575139353,
   unpack 35 1 7255836616,
   unpack 33 1 1362096582,
   unpack 33 1 763904575,
   unpack 31 1 166990753,
   unpack 33 1 1480691090,
   unpack 72 1 38407055108165726006,
   unpack 66 1 68627621218490643977,
   unpack 62 1 641708833879606772,
   unpack 58 1 270243145983173547,
   unpack 54 1 4355750112001070,
   unpack 52 1 4255937953350897,
   unpack 49 1 54529314972149,
   unpack 47 1 139104104932646,
   unpack 44 1 2642600685551,
   unpack 42 1 4077484094580,
   unpack 36 1 7672206917,
   unpack 38 1 268156800792,
   unpack 36 1 60863679227,
   unpack 36 1 57886573414,
   unpack 34 1 15750697347,
   unpack 34 1 14193026187,
   unpack 32 1 3342967766,
   unpack 33 1 6831618642,
   unpack 29 1 416391686,
   unpack 32 1 3358733283,
   unpack 72 1 202254520601264677221,
   unpack 67 1 114954849925661415758,
   unpack 62 1 833835897725265072,
   unpack 58 1 224766153151106043,
   unpack 54 1 3815519630841386,
   unpack 51 1 2145043150751793,
   unpack 50 1 273851612547128,
   unpack 46 1 63973788508047,
   unpack 45 1 7923821155596,
   unpack 40 1 263710357989,
   unpack 40 1 48989905884,
   unpack 38 1 65930245261,
   unpack 37 1 22629677498,
   unpack 35 1 3054105428,
   unpack 35 1 6132767877,
   unpack 33 1 902969914,
   unpack 33 1 832481180,
   unpack 32 1 728880689,
   unpack 32 1 201659543,
   unpack 31 1 22527710,
   unpack 30 1 37283995,
   unpack 72 1 508492103506148587091,
   unpack 66 1 71026212844223337101,
   unpack 62 1 1052131281172357126,
   unpack 56 1 70019787733277329,
   unpack 53 1 1514507482610917,
   unpack 52 1 3567034581781512,
   unpack 48 1 44645636984079,
   unpack 47 1 112063489374279,
   unpack 43 1 2185332377747,
   unpack 41 1 2135649058960,
   unpack 36 1 67356583091,
   unpack 38 1 253052378716,
   unpack 36 1 61844871593,
   unpack 36 1 58968640309,
   unpack 34 1 16397386827,
   unpack 34 1 13175931247,
   unpack 32 1 4189930602,
   unpack 33 1 6504653010,
   unpack 31 1 1900067989,
   unpack 31 1 1766309980,
   unpack 29 1 130475656,
   unpack 27 1 22282474,
   unpack 72 1 637555373559785741940,
   unpack 66 1 59926302249966271031,
   unpack 61 1 454094272906177512,
   unpack 55 1 33149119840616516,
   unpack 54 1 3337428277570326,
   unpack 50 1 990929854332929,
   unpack 49 1 130480838859839,
   unpack 46 1 57182173495741,
   unpack 43 1 1224732653476,
   unpack 38 1 248782767464,
   unpack 39 1 10503254430,
   unpack 37 1 18048416920,
   unpack 37 1 29852839919,
   unpack 35 1 3510735498,
   unpack 35 1 8138016665,
   unpack 33 1 672099489,
   unpack 33 1 1351145381,
   unpack 32 1 806115836,
   unpack 32 1 868163648,
   unpack 30 1 86317178,
   unpack 30 1 33141571,
   unpack 27 1 104449981,
   unpack 28 1 34190700,
   unpack 72 1 804649598797506847574,
   unpack 66 1 56501607890840489717,
   unpack 59 1 81284077311967365,
   unpack 57 1 108119182921960290,
   unpack 52 1 976334003836836,
   unpack 51 1 1904553555977296,
   unpack 47 1 7792241407730,
   unpack 46 1 58055629839311,
   unpack 40 1 18060029485,
   unpack 41 1 1786741731302,
   unpack 39 1 468815717834,
   unpack 38 1 230228659283,
   unpack 36 1 67904206757,
   unpack 36 1 52454936408,
   unpack 34 1 14749831682,
   unpack 34 1 13354986170,
   unpack 31 1 1821726108,
   unpack 33 1 6602465954,
   unpack 30 1 936885170,
   unpack 32 1 3553435918,
   unpack 30 1 83321799,
   unpack 32 1 3293188145,
   unpack 29 1 40892634,
   unpack 31 1 2031505150,
   unpack 72 1 865042783794388100409,
   unpack 65 1 35943466433992250840,
   unpack 60 1 136491553894028081,
   unpack 56 1 59315792045793494,
   unpack 53 1 1884588759313231,
   unpack 50 1 963273357618163,
   unpack 48 1 33911511366634,
   unpack 44 1 13534742845717,
   unpack 44 1 4112273058865,
   unpack 41 1 358156046217,
   unpack 40 1 264517461643,
   unpack 38 1 59752180050,
   unpack 36 1 6535948839,
   unpack 34 1 833570387,
   unpack 35 1 5897195230,
   unpack 29 1 497254256,
   unpack 34 1 3175203756,
   unpack 32 1 3604513024,
   unpack 33 1 266351489,
   unpack 33 1 6733708655,
   unpack 33 1 997221067,
   unpack 33 1 7053639427,
   unpack 33 1 1553941491,
   unpack 33 1 7488218126,
   unpack 33 1 908244960,
   unpack 72 1 660183554530393052365,
   unpack 65 1 36828548046536240040,
   unpack 61 1 125607253456541625,
   unpack 55 1 29725117375052974,
   unpack 54 1 3633861353903932,
   unpack 51 1 1737040197855268,
   unpack 47 1 4135244026532,
   unpack 46 1 54265271595951,
   unpack 42 1 473907915739,
   unpack 40 1 1023897043241,
   unpack 38 1 37006109307,
   unpack 36 1 68621048687,
   unpack 36 1 52825519294,
   unpack 35 1 30366740680,
   unpack 33 1 620141494,
   unpack 35 1 28112279000,
   unpack 34 1 3429726682,
   unpack 34 1 16667385507,
   unpack 34 1 4046156983,
   unpack 34 1 15909829543,
   unpack 34 1 2737815433,
   unpack 34 1 15125577051,
   unpack 34 1 2550810122,
   unpack 34 1 14104288039,
   unpack 34 1 3200832606,
   unpack 35 1 27488582078,
   unpack 72 1 495773004834413704153,
   unpack 66 1 72575491994274999874,
   unpack 62 1 553732214757861702,
   unpack 58 1 220199249009820742,
   unpack 55 1 4741068491977322,
   unpack 52 1 3426480321209183,
   unpack 49 1 106221968552966,
   unpack 46 1 59490028273906,
   unpack 43 1 42324423021,
   unpack 42 1 3989926636703,
   unpack 40 1 271233004903,
   unpack 36 1 61516636990,
   unpack 33 1 1217231940,
   unpack 35 1 6915644631,
   unpack 35 1 1368618720,
   unpack 36 1 54139564888,
   unpack 36 1 17131679315,
   unpack 35 1 25948538357,
   unpack 35 1 4362622710,
   unpack 35 1 30357612068,
   unpack 35 1 4676341275,
   unpack 35 1 29434857451,
   unpack 35 1 7611074763,
   unpack 35 1 27003054393,
   unpack 35 1 2100873612,
   unpack 35 1 31421653563,
   unpack 35 1 5102520723,
   unpack 71 1 454475668263931540796,
   unpack 67 1 133322570105234751698,
   unpack 63 1 51050820570871129,
   unpack 60 1 905043484651277905,
   unpack 56 1 2364854886651933,
   unpack 53 1 8942372978431596,
   unpack 50 1 160974676241091,
   unpack 46 1 55285909076025,
   unpack 45 1 6124863490199,
   unpack 43 1 7875792882644,
   unpack 39 1 39857250006,
   unpack 39 1 412535057036,
   unpack 38 1 25495051245,
   unpack 37 1 128151029510,
   unpack 37 1 6219398307,
   unpack 38 1 207384101741,
   unpack 37 1 300935594,
   unpack 37 1 129261119493,
   unpack 37 1 15961132505,
   unpack 37 1 120807959631,
   unpack 37 1 20777913803,
   unpack 37 1 110410067440,
   unpack 37 1 24844845529,
   unpack 37 1 104954394021,
   unpack 35 1 5003170850,
   unpack 36 1 59560945311,
   unpack 38 1 66839059894,
   unpack 35 1 2339864197,
   unpack 73 1 356129389600644237015,
   unpack 69 1 551618239172438194785,
   unpack 65 1 29141935039344619,
   unpack 62 1 3709918450291609409,
   unpack 59 1 139944667360462974,
   unpack 56 1 55787017310599328,
   unpack 52 1 41812057213421,
   unpack 49 1 472168516370949,
   unpack 46 1 3835081358585,
   unpack 45 1 30929462140701,
   unpack 44 1 3912741014260,
   unpack 42 1 3725118842421,
   unpack 41 1 295229914828,
   unpack 40 1 938074165174,
   unpack 39 1 128808051795,
   unpack 34 1 14246236045,
   unpack 37 1 110667941178,
   unpack 34 1 13565113812,
   unpack 37 1 11420451810,
   unpack 37 1 133260833965,
   unpack 37 1 16325484494,
   unpack 37 1 117730866309,
   unpack 36 1 11111076917,
   unpack 36 1 16047532589,
   unpack 35 1 4981683807,
   unpack 38 1 212012393752,
   unpack 40 1 252395632343,
   unpack 42 1 3452574786297,
   unpack 42 1 514460994686,
   unpack 77 1 4663574246817927587164,
   unpack 73 1 7393448902021877149278,
   unpack 68 1 45874032522978978070,
   unpack 64 1 16325276615721847413,
   unpack 61 1 193163682132037514,
   unpack 58 1 268865709561976874,
   unpack 56 1 17581936334521918,
   unpack 53 1 6802568394939592,
   unpack 49 1 68013071053461,
   unpack 49 1 436341755285935,
   unpack 47 1 19513613986801,
   unpack 46 1 58347122991048,
   unpack 45 1 6673793845736,
   unpack 44 1 16361906560972,
   unpack 44 1 1894559013680,
   unpack 44 1 15493534769999,
   unpack 44 1 1901614564850,
   unpack 44 1 16033171933233,
   unpack 44 1 1593482410802,
   unpack 44 1 15909493733673,
   unpack 44 1 1708162319794,
   unpack 44 1 15898275871141,
   unpack 44 1 1890258181830,
   unpack 44 1 15753246131908,
   unpack 44 1 1869783466034,
   unpack 44 1 15879603713607,
   unpack 45 1 8321005583550,
   unpack 45 1 33870635455152,
   unpack 46 1 10976072274175,
   unpack 46 1 62615164744006]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 51 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 51 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 51 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 51 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 51 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 51 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 51 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 51 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 51 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 51 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 51 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 51 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 51 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 51 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 51 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 51 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 51 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 51 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 51 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 51 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 51 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 51 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 51 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 51 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 51 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 51 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 51 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 51 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 51 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 51 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 51 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 51 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s51

namespace FermionOffset.Pt30s52

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 124 1 20633823966279326983230456482242756608

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 119 1 143120191038148223612046017991159631,
   unpack 113 1 1866278026183477018635702341752613,
   unpack 107 1 156875274302938489032164320085418,
   unpack 110 1 142443851560970581617510715434809,
   unpack 102 1 806049684679819153874322293169,
   unpack 99 1 140295388306647445891506729405,
   unpack 104 1 2770838011772132978914103982002,
   unpack 99 1 580954778092945523601294259830,
   unpack 93 1 929703994510989142717751859,
   unpack 90 1 1056226394172255243695363424,
   unpack 102 1 1193376945618695957178053791351,
   unpack 96 1 72051430598058949384512880631,
   unpack 91 1 526580797304072100320789920,
   unpack 87 1 148631100462059872406117475,
   unpack 81 1 531149817130693216025233,
   unpack 100 1 309977229921820065621014780390,
   unpack 94 1 16146133025495046097091167972,
   unpack 86 1 60162068715573090068426738,
   unpack 85 1 38422177860596926193880603,
   unpack 81 1 2211073933464274253776796,
   unpack 78 1 229599599156164113203447,
   unpack 97 1 11707532367438508168262851322,
   unpack 90 1 975001146288969869956469938,
   unpack 87 1 28475025433702416139400377,
   unpack 80 1 1082692139877675337200620,
   unpack 73 1 99907310595248905218,
   unpack 75 1 8260262176365598562660,
   unpack 73 1 1475922111252076827712,
   unpack 94 1 974490890833327158805234434,
   unpack 88 1 284113719629631439565460012,
   unpack 82 1 418212177564905935172439,
   unpack 79 1 563280570831518299088938,
   unpack 76 1 62547041060208577480926,
   unpack 72 1 4491817194882269397763,
   unpack 69 1 141906106928450285261,
   unpack 67 1 138489484791935261734,
   unpack 92 1 407519889153430751060602257,
   unpack 84 1 14573667663043111540072609,
   unpack 81 1 477657923621779463170173,
   unpack 73 1 8348786195626883222745,
   unpack 72 1 979973643933349087636,
   unpack 69 1 60967446201861621921,
   unpack 69 1 134628639245771499235,
   unpack 63 1 391981551575318467,
   unpack 63 1 274068437607416385,
   unpack 89 1 14690274183431887243491594,
   unpack 83 1 7852037852231630704058239,
   unpack 77 1 11199558962393187187950,
   unpack 75 1 29489389643581490830585,
   unpack 72 1 3594802099603495940564,
   unpack 69 1 479404810700144835767,
   unpack 64 1 2821323401957742568,
   unpack 63 1 7404249678806778332,
   unpack 60 1 212395509294270903,
   unpack 57 1 115824818031361789,
   unpack 88 1 51220770481983767406820186,
   unpack 81 1 169375202177826054790087,
   unpack 77 1 18314827060071494506265,
   unpack 72 1 663087745576253384520,
   unpack 68 1 26099643823791819456,
   unpack 64 1 18442300477218498713,
   unpack 63 1 646912157435944663,
   unpack 60 1 1137673803841308493,
   unpack 58 1 56640521805614093,
   unpack 53 1 7104605319545946,
   unpack 49 1 466135071285052,
   unpack 85 1 5248995568882035626174150,
   unpack 78 1 268444441826285434977335,
   unpack 73 1 8914370926344907209110,
   unpack 71 1 1817813720485659571785,
   unpack 67 1 124317829039134968085,
   unpack 65 1 30017178236953969699,
   unpack 58 1 58663863852057174,
   unpack 59 1 498549407702809249,
   unpack 54 1 999892544511942,
   unpack 50 1 211493428342530,
   unpack 49 1 68351593457019,
   unpack 49 1 556761668679307,
   unpack 81 1 491896412120548814559745,
   unpack 77 1 119153740195917527699720,
   unpack 71 1 56832773610071233109,
   unpack 65 1 5125223371730311121,
   unpack 64 1 3119555454261039354,
   unpack 62 1 3522138441366405870,
   unpack 59 1 125151950132865295,
   unpack 57 1 112573024535426961,
   unpack 54 1 4171627437582469,
   unpack 50 1 866931419898895,
   unpack 50 1 202476355383783,
   unpack 46 1 61552359556765,
   unpack 47 1 26812499121964,
   unpack 80 1 299069379338943581322527,
   unpack 75 1 37039482852512615182030,
   unpack 70 1 173267814662665262172,
   unpack 65 1 36027750730266478887,
   unpack 64 1 3169256644471111132,
   unpack 59 1 505070481237783849,
   unpack 57 1 1807594390032843,
   unpack 56 1 57954753022169361,
   unpack 52 1 214492907692784,
   unpack 51 1 1964207825829987,
   unpack 48 1 39923670130686,
   unpack 47 1 136691376995420,
   unpack 41 1 485726019308,
   unpack 45 1 32135504536166,
   unpack 80 1 201252025698142987181220,
   unpack 75 1 35768523159949508029863,
   unpack 69 1 89204209332821559024,
   unpack 66 1 67865271258319187419,
   unpack 63 1 956986961006680570,
   unpack 58 1 243190843348482945,
   unpack 58 1 64793464919034396,
   unpack 55 1 28109541167512237,
   unpack 53 1 831898028484932,
   unpack 50 1 885763954603225,
   unpack 49 1 42591530868979,
   unpack 45 1 7010464211248,
   unpack 45 1 2207820531731,
   unpack 42 1 936936787453,
   unpack 43 1 1134231750110,
   unpack 78 1 59429387284090315550381,
   unpack 74 1 16742497251041119763699,
   unpack 70 1 191073551749389489848,
   unpack 66 1 59454792103600060148,
   unpack 63 1 1846024694592706364,
   unpack 59 1 570117481629604228,
   unpack 57 1 25895401224149618,
   unpack 55 1 32360728501591069,
   unpack 53 1 1651430774252820,
   unpack 50 1 1051763993190404,
   unpack 48 1 20705677000700,
   unpack 46 1 58148178941114,
   unpack 42 1 747483070888,
   unpack 43 1 7791013614939,
   unpack 41 1 1957276550910,
   unpack 41 1 2055334054632,
   unpack 78 1 37959444387955978667139,
   unpack 74 1 14960533621520048329936,
   unpack 69 1 108581588683212174165,
   unpack 66 1 58560691298313278202,
   unpack 63 1 2275165897636140343,
   unpack 59 1 494570809564813016,
   unpack 57 1 16735095806594582,
   unpack 55 1 29213885070230038,
   unpack 53 1 1965130378465918,
   unpack 49 1 558536689251466,
   unpack 48 1 34738488653736,
   unpack 43 1 8233587284784,
   unpack 43 1 357445114075,
   unpack 37 1 26239687673,
   unpack 41 1 259324611614,
   unpack 39 1 57046009337,
   unpack 40 1 191516414764,
   unpack 79 1 110057243525980360619022,
   unpack 73 1 9310044495893737214034,
   unpack 68 1 44903206785840576369,
   unpack 66 1 57084010691221155638,
   unpack 61 1 207888755614948841,
   unpack 59 1 559098033738186265,
   unpack 56 1 10861708774834731,
   unpack 55 1 29086911361160556,
   unpack 52 1 1021940923987125,
   unpack 49 1 549582945565718,
   unpack 47 1 34836841934668,
   unpack 45 1 31396303742674,
   unpack 42 1 4185200282573,
   unpack 42 1 3834491868147,
   unpack 41 1 1770275076566,
   unpack 40 1 1088652509731,
   unpack 38 1 226028836439,
   unpack 39 1 534203551217,
   unpack 79 1 116492596593096089148442,
   unpack 73 1 7645752692029071636618,
   unpack 69 1 111912567342206899552,
   unpack 65 1 27746571396877548843,
   unpack 62 1 1105743188127712673,
   unpack 58 1 239073695437698659,
   unpack 56 1 2250358591939856,
   unpack 54 1 15045097014360755,
   unpack 51 1 42397376631670,
   unpack 48 1 248874008779354,
   unpack 47 1 15481569202552,
   unpack 43 1 299359698832,
   unpack 43 1 1676950148865,
   unpack 41 1 202317859030,
   unpack 41 1 326326052326,
   unpack 40 1 211701893730,
   unpack 40 1 184385813357,
   unpack 38 1 49349841522,
   unpack 39 1 82180972418,
   unpack 79 1 130285378786630728198705,
   unpack 73 1 7491419333250327570818,
   unpack 69 1 117142999831744497332,
   unpack 64 1 17450963505253065591,
   unpack 60 1 123528138074242342,
   unpack 58 1 274962368290630369,
   unpack 56 1 15745890361945092,
   unpack 54 1 14420559844190183,
   unpack 51 1 504683110950728,
   unpack 49 1 423968780978816,
   unpack 45 1 1126279596626,
   unpack 44 1 17049329085352,
   unpack 42 1 4055073868883,
   unpack 42 1 3659661995377,
   unpack 41 1 1761836450655,
   unpack 40 1 1085520516745,
   unpack 38 1 250489613229,
   unpack 39 1 466000063457,
   unpack 36 1 55851420724,
   unpack 38 1 218423420593,
   unpack 79 1 101656834085201413360120,
   unpack 73 1 7472989229711894884323,
   unpack 68 1 23294404568856312867,
   unpack 64 1 14744262752196687614,
   unpack 60 1 135777586033949766,
   unpack 58 1 239388268619818702,
   unpack 56 1 15837336923217358,
   unpack 53 1 8227633927877262,
   unpack 51 1 515811243640004,
   unpack 47 1 131090317837475,
   unpack 46 1 504466381879,
   unpack 43 1 134150433339,
   unpack 43 1 1164090421872,
   unpack 42 1 960799213846,
   unpack 41 1 237642262509,
   unpack 40 1 220151493557,
   unpack 40 1 251847781053,
   unpack 38 1 30500122637,
   unpack 38 1 16122231310,
   unpack 36 1 3644108076,
   unpack 37 1 23035734787,
   unpack 79 1 128195678912279594473835,
   unpack 72 1 4410865135042496640089,
   unpack 68 1 69825579703071972641,
   unpack 63 1 9060806376558368651,
   unpack 58 1 38406110445365289,
   unpack 58 1 270186125969174694,
   unpack 55 1 8259416787297437,
   unpack 53 1 8309051370345287,
   unpack 49 1 43235681403483,
   unpack 48 1 246585274675889,
   unpack 42 1 3599697182463,
   unpack 45 1 28491823405342,
   unpack 43 1 6936005572883,
   unpack 42 1 3994611186834,
   unpack 41 1 1723500536263,
   unpack 41 1 1695865926976,
   unpack 39 1 426622443505,
   unpack 39 1 481419487995,
   unpack 36 1 64827499838,
   unpack 38 1 234253733336,
   unpack 34 1 14469869401,
   unpack 37 1 112389330306,
   unpack 78 1 26129223225092004643066,
   unpack 72 1 3850730546189162058309,
   unpack 67 1 28926777095983796890,
   unpack 62 1 3528610822321341913,
   unpack 60 1 44493197054749192,
   unpack 57 1 114000293439932709,
   unpack 55 1 4943598916557566,
   unpack 52 1 4374403309640681,
   unpack 50 1 279959842857093,
   unpack 46 1 58194170845357,
   unpack 46 1 15745450850789,
   unpack 44 1 4071267798362,
   unpack 43 1 2140866167319,
   unpack 41 1 93406022409,
   unpack 41 1 232073858327,
   unpack 39 1 58056974302,
   unpack 40 1 253297174189,
   unpack 38 1 67729253880,
   unpack 38 1 17711213506,
   unpack 35 1 29899463511,
   unpack 37 1 8284948482,
   unpack 37 1 104054468661,
   unpack 37 1 31506479420,
   unpack 78 1 40662765942183362278704,
   unpack 72 1 3955890878675067248044,
   unpack 65 1 4389368938351182320,
   unpack 62 1 4217808382550746158,
   unpack 59 1 66657456905966163,
   unpack 57 1 120695572455683053,
   unpack 54 1 1868426030915128,
   unpack 52 1 3855462840168709,
   unpack 48 1 32357646222102,
   unpack 47 1 111000474043723,
   unpack 44 1 15465826665726,
   unpack 44 1 13318121468539,
   unpack 43 1 6613614217425,
   unpack 42 1 3371406122187,
   unpack 40 1 891947698738,
   unpack 41 1 1664840126494,
   unpack 38 1 212502770355,
   unpack 39 1 492679510374,
   unpack 38 1 56202856809,
   unpack 39 1 447405490509,
   unpack 38 1 55505625167,
   unpack 39 1 428506709494,
   unpack 38 1 23905057766,
   unpack 39 1 435940144624,
   unpack 79 1 150995531713814636782169,
   unpack 72 1 4039290999947634576351,
   unpack 66 1 12389098262712179616,
   unpack 61 1 1910236121632574063,
   unpack 59 1 45267373732454226,
   unpack 57 1 111610701879366250,
   unpack 53 1 296459401901827,
   unpack 51 1 2111616990194606,
   unpack 49 1 110178707531780,
   unpack 46 1 14699316057686,
   unpack 45 1 320397631122,
   unpack 44 1 2905782638462,
   unpack 43 1 1551801567078,
   unpack 41 1 158822084220,
   unpack 41 1 123443249120,
   unpack 35 1 6747294037,
   unpack 40 1 78222421031,
   unpack 38 1 251266979395,
   unpack 40 1 227042843782,
   unpack 39 1 460008045958,
   unpack 40 1 272593966709,
   unpack 39 1 460151909641,
   unpack 39 1 27462212687,
   unpack 39 1 436861268089,
   unpack 40 1 240535464879,
   unpack 79 1 126840284956930260040430,
   unpack 72 1 4184572750246365559767,
   unpack 68 1 61647281338820962600,
   unpack 61 1 2197507872432655441,
   unpack 59 1 127833719561773525,
   unpack 58 1 246093314921284644,
   unpack 52 1 4053529179745679,
   unpack 52 1 4253116730527760,
   unpack 47 1 26623384060847,
   unpack 47 1 125809256298283,
   unpack 42 1 950466980771,
   unpack 44 1 15595572212902,
   unpack 42 1 4120649701874,
   unpack 42 1 3340059704773,
   unpack 39 1 69541832535,
   unpack 42 1 3313565683488,
   unpack 40 1 254309669436,
   unpack 41 1 1680489970391,
   unpack 40 1 197504899577,
   unpack 40 1 998757142284,
   unpack 39 1 9971307957,
   unpack 40 1 929383929982,
   unpack 39 1 18810436318,
   unpack 39 1 497137148328,
   unpack 38 1 32582887745,
   unpack 40 1 1041216710114,
   unpack 78 1 6378071332543325379673,
   unpack 73 1 7612040478885278051705,
   unpack 69 1 126280527590374697470,
   unpack 63 1 9189351230966150234,
   unpack 61 1 116312207397615009,
   unpack 58 1 286149326127909486,
   unpack 54 1 771507897705839,
   unpack 52 1 4016356180850392,
   unpack 50 1 64023223382230,
   unpack 49 1 424088450917349,
   unpack 46 1 10711566995283,
   unpack 39 1 68862630271,
   unpack 35 1 27553926354,
   unpack 39 1 489111363959,
   unpack 42 1 7634261891,
   unpack 42 1 3773845277362,
   unpack 42 1 647102453051,
   unpack 41 1 2077543324333,
   unpack 42 1 1037716441539,
   unpack 42 1 3320823242903,
   unpack 41 1 81844314458,
   unpack 41 1 2010628316329,
   unpack 40 1 60198204885,
   unpack 41 1 2079127509850,
   unpack 41 1 196733926783,
   unpack 40 1 1064648185128,
   unpack 38 1 243754881290,
   unpack 77 1 30665356408165916347777,
   unpack 73 1 8898516824913530677742,
   unpack 70 1 227128953592414647679,
   unpack 66 1 62118516556179532272,
   unpack 63 1 2301224810098569908,
   unpack 60 1 963426841453000385,
   unpack 57 1 30964680514644643,
   unpack 52 1 3907424862428603,
   unpack 51 1 45561642161865,
   unpack 50 1 921945707035805,
   unpack 47 1 7424937745884,
   unpack 44 1 17113157356751,
   unpack 43 1 1679806518180,
   unpack 44 1 14304949049598,
   unpack 43 1 622265511225,
   unpack 43 1 8387183709254,
   unpack 43 1 528786498480,
   unpack 43 1 7726539166178,
   unpack 43 1 1431427335393,
   unpack 43 1 6988146545138,
   unpack 43 1 1756737688484,
   unpack 43 1 6966208015837,
   unpack 43 1 2058198107174,
   unpack 42 1 3595089162832,
   unpack 38 1 23245702757,
   unpack 42 1 3344805041948,
   unpack 43 1 1525736293436,
   unpack 43 1 6968896848690,
   unpack 80 1 231839941490583036653602,
   unpack 76 1 57615976427414866519119,
   unpack 72 1 864519003716113571178,
   unpack 68 1 250535264358778860394,
   unpack 65 1 9103179619898513783,
   unpack 62 1 3774364456687595361,
   unpack 59 1 74588038347877305,
   unpack 56 1 61825536918844371,
   unpack 54 1 4257784224840840,
   unpack 52 1 4103250172858315,
   unpack 51 1 447570289074058,
   unpack 49 1 506535400816675,
   unpack 48 1 55950999328079,
   unpack 46 1 63255904612645,
   unpack 44 1 1975352063630,
   unpack 43 1 341040620316,
   unpack 44 1 15582594685232,
   unpack 42 1 733848405937,
   unpack 43 1 1859781758757,
   unpack 43 1 6609704330755,
   unpack 40 1 262223409757,
   unpack 40 1 69257232135,
   unpack 41 1 2133459764740,
   unpack 39 1 471949976575,
   unpack 41 1 44635053601,
   unpack 44 1 14136293023071,
   unpack 45 1 1132995242257,
   unpack 45 1 35078749190938,
   unpack 45 1 2167079235833,
   unpack 84 1 1525742764717225347385274,
   unpack 79 1 504225098550131041783886,
   unpack 74 1 2335143983541122070211,
   unpack 70 1 1085053988803273484809,
   unpack 67 1 12822790313713591420,
   unpack 64 1 17882924137566187876,
   unpack 62 1 899817842767704778,
   unpack 59 1 568304811615652778,
   unpack 57 1 15684853847145553,
   unpack 55 1 35508976720577595,
   unpack 54 1 2956113417281402,
   unpack 53 1 6848729389053189,
   unpack 51 1 263445338095295,
   unpack 50 1 1009069744574739,
   unpack 50 1 226451664821135,
   unpack 50 1 932576571830847,
   unpack 50 1 109098867569761,
   unpack 50 1 1059337597059511,
   unpack 50 1 98789332877670,
   unpack 50 1 991873935039429,
   unpack 50 1 133302273953691,
   unpack 50 1 1020746596619795,
   unpack 50 1 89271803183608,
   unpack 50 1 1029551115381371,
   unpack 50 1 155405201047864,
   unpack 50 1 910504825908095,
   unpack 50 1 95449908211403,
   unpack 51 1 2011292916026083,
   unpack 52 1 716287024322511,
   unpack 53 1 6898099453527846]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 52 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 52 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 52 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 52 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 52 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 52 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 52 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 52 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 52 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 52 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 52 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 52 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 52 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 52 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 52 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 52 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 52 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 52 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 52 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 52 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 52 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 52 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 52 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 52 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 52 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 52 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 52 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 52 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 52 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 52 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 52 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 52 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s52

namespace FermionOffset.Pt30s53

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 124 1 20633823966279326983230456482242756608

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 119 1 138353375080382291441962167894236981,
   unpack 113 1 1707449906227719745781369082328666,
   unpack 108 1 247204888258073553705802750100733,
   unpack 110 1 183777681578698038980507317800038,
   unpack 101 1 487893991461904888890266101722,
   unpack 98 1 9996045913138006599297333193,
   unpack 104 1 4884762365404539693332687568829,
   unpack 99 1 490691161852932318970733808510,
   unpack 93 1 1423587009490781080002086114,
   unpack 90 1 1027793037875108951254140453,
   unpack 102 1 992478589034062868509145961016,
   unpack 96 1 61503517392005016737320169039,
   unpack 91 1 582028240837857924631737854,
   unpack 87 1 146414299767294868834186390,
   unpack 82 1 893029393750326583817989,
   unpack 99 1 12136961580208795400421807697,
   unpack 94 1 16396552519534604155211756044,
   unpack 83 1 752839252609576141302562,
   unpack 85 1 37838474833765425471436882,
   unpack 81 1 1832801026038234058395214,
   unpack 77 1 128674007292416488556715,
   unpack 97 1 11805784206335527957803208720,
   unpack 90 1 982901729829407423621866124,
   unpack 87 1 32065762018978289448652514,
   unpack 81 1 2005459688468131772872629,
   unpack 76 1 2583247599023263816255,
   unpack 75 1 8262284994364709771407,
   unpack 73 1 1506987354218282966915,
   unpack 94 1 2260053348144260784054260410,
   unpack 88 1 293045488259194210625850018,
   unpack 83 1 2123190373453987501253264,
   unpack 79 1 582915155463303020272147,
   unpack 75 1 36696271624743519050995,
   unpack 72 1 4355391560592948582614,
   unpack 69 1 62519358630649181593,
   unpack 67 1 143769444867235931323,
   unpack 92 1 5890450852784481743103075,
   unpack 82 1 284376365224780377204952,
   unpack 81 1 207795345304838933496999,
   unpack 70 1 1087637694647880890469,
   unpack 72 1 622035033696356189418,
   unpack 69 1 87472129881961413625,
   unpack 69 1 135264736168764101446,
   unpack 63 1 1357554074849929123,
   unpack 63 1 902349097510519592,
   unpack 89 1 24558429029688873773568614,
   unpack 82 1 4211939018462391661711668,
   unpack 78 1 67583412650589335287594,
   unpack 74 1 16655546499727263056835,
   unpack 71 1 2050876403224350742470,
   unpack 69 1 445210816204309191887,
   unpack 64 1 1260178553745758789,
   unpack 63 1 7060395685918757283,
   unpack 60 1 218561316748924588,
   unpack 55 1 33546321354657435,
   unpack 88 1 71029607245963473088015016,
   unpack 81 1 321608020761296861897497,
   unpack 77 1 32515763852976944302687,
   unpack 72 1 1155063230185085469647,
   unpack 68 1 36678580668377604623,
   unpack 64 1 16121656801081876800,
   unpack 63 1 1494858962092922303,
   unpack 60 1 1029710448001877109,
   unpack 57 1 18651648928730852,
   unpack 51 1 1694493693768168,
   unpack 50 1 179613799383195,
   unpack 84 1 378768383981817816658178,
   unpack 78 1 256873747208523419184455,
   unpack 72 1 4236912084271031712564,
   unpack 70 1 1006142803922616847309,
   unpack 66 1 62845785359139257587,
   unpack 64 1 17295824643733264080,
   unpack 60 1 253952384044527096,
   unpack 59 1 452701576018900325,
   unpack 54 1 1760543294386447,
   unpack 42 1 996448961416,
   unpack 48 1 59033324106561,
   unpack 50 1 850212498718119,
   unpack 81 1 80593749408489431053004,
   unpack 77 1 127770750124560977068731,
   unpack 71 1 508715953492365886299,
   unpack 66 1 62476648275547617214,
   unpack 64 1 1212883181664045760,
   unpack 61 1 1913350696325553035,
   unpack 59 1 55386575543174412,
   unpack 56 1 67102203913525165,
   unpack 54 1 1191958313047810,
   unpack 48 1 25347299193644,
   unpack 50 1 177821353235867,
   unpack 42 1 3594699853487,
   unpack 47 1 32924178447236,
   unpack 80 1 278949454386320760996211,
   unpack 76 1 58570222275016315647262,
   unpack 71 1 478772087767219433814,
   unpack 66 1 73461789901088562928,
   unpack 64 1 2837827491398152156,
   unpack 58 1 278290173469106010,
   unpack 57 1 8511362923760922,
   unpack 56 1 60549216253224468,
   unpack 53 1 1912182686298086,
   unpack 51 1 1976520113484812,
   unpack 48 1 40921125129711,
   unpack 47 1 121612122523445,
   unpack 44 1 14765704543260,
   unpack 45 1 30500675422659,
   unpack 80 1 55302927494698379769613,
   unpack 76 1 60604522530636321318224,
   unpack 70 1 274769653988265322957,
   unpack 67 1 117668285851073919643,
   unpack 63 1 1328490118510244042,
   unpack 58 1 17961662054987622,
   unpack 58 1 61000918700885389,
   unpack 54 1 15116185512367865,
   unpack 53 1 330299802959170,
   unpack 49 1 472758221172649,
   unpack 49 1 37974035211391,
   unpack 46 1 16356492045352,
   unpack 45 1 2818525978439,
   unpack 42 1 758744296808,
   unpack 43 1 1527594291627,
   unpack 80 1 165347053536373270718447,
   unpack 75 1 28747994851655935091669,
   unpack 69 1 62866209848771733966,
   unpack 67 1 115886776194716645707,
   unpack 59 1 515618118834195272,
   unpack 60 1 900153496578769357,
   unpack 54 1 2011456343892784,
   unpack 55 1 31991186844805666,
   unpack 52 1 485613245096566,
   unpack 50 1 1087642865055002,
   unpack 48 1 64204649791592,
   unpack 45 1 34194283153857,
   unpack 41 1 1741251997748,
   unpack 43 1 7496639034168,
   unpack 41 1 1924739083058,
   unpack 41 1 2050321637880,
   unpack 79 1 104038511648504342421851,
   unpack 73 1 7845010103096170984968,
   unpack 69 1 34055087672486872759,
   unpack 65 1 34434728941221364639,
   unpack 62 1 818959182836387334,
   unpack 58 1 243557540823234515,
   unpack 57 1 30773010919455291,
   unpack 54 1 17891183785718501,
   unpack 52 1 290849041229707,
   unpack 49 1 558899946995704,
   unpack 48 1 66804732927099,
   unpack 40 1 1090998487892,
   unpack 43 1 1582486452713,
   unpack 39 1 75137727348,
   unpack 41 1 530166756749,
   unpack 38 1 7242209384,
   unpack 40 1 216267090271,
   unpack 77 1 29537317667531567556585,
   unpack 73 1 8147773971080630242335,
   unpack 69 1 116019323689227601592,
   unpack 65 1 29889685746950454887,
   unpack 62 1 1001472765718376748,
   unpack 58 1 268573100119791818,
   unpack 56 1 2244128580839560,
   unpack 54 1 17378836606512638,
   unpack 52 1 937239170174631,
   unpack 49 1 512557201234449,
   unpack 46 1 6404990634928,
   unpack 44 1 15814866420420,
   unpack 42 1 3479111748530,
   unpack 41 1 2122590146908,
   unpack 40 1 936196607920,
   unpack 40 1 992041772154,
   unpack 34 1 13553229445,
   unpack 38 1 241984478817,
   unpack 79 1 139631147266337117151383,
   unpack 73 1 7726367992532519614007,
   unpack 68 1 8319837774844228925,
   unpack 65 1 28997078622681897966,
   unpack 61 1 472373251147739988,
   unpack 58 1 234047998216435199,
   unpack 56 1 2865681120268446,
   unpack 54 1 14055859367943902,
   unpack 52 1 1103413100051828,
   unpack 48 1 231114400173098,
   unpack 47 1 30312620251764,
   unpack 43 1 1436440899050,
   unpack 42 1 479791720511,
   unpack 40 1 95983402468,
   unpack 40 1 72780382405,
   unpack 38 1 10354866398,
   unpack 40 1 242890689942,
   unpack 37 1 29776200347,
   unpack 38 1 23805562240,
   unpack 79 1 137273118648697486103671,
   unpack 72 1 4234199569858480305519,
   unpack 68 1 36125059714518032316,
   unpack 64 1 17781994239680323976,
   unpack 57 1 21682567349965994,
   unpack 58 1 268004395905634850,
   unpack 55 1 2256746598684297,
   unpack 54 1 14041976178976957,
   unpack 50 1 73414698162280,
   unpack 48 1 279722377828490,
   unpack 44 1 1377836424480,
   unpack 44 1 13554657074508,
   unpack 42 1 3369085097681,
   unpack 41 1 1946359210968,
   unpack 39 1 528705925415,
   unpack 40 1 1007535240201,
   unpack 36 1 54761698050,
   unpack 38 1 249041074620,
   unpack 35 1 3453503228,
   unpack 38 1 217720424456,
   unpack 78 1 4339802799588843550210,
   unpack 72 1 3608600290959037650127,
   unpack 68 1 50285009802685170001,
   unpack 63 1 7467412097226165163,
   unpack 60 1 245914303105108115,
   unpack 57 1 138519398009215773,
   unpack 55 1 1754311510956219,
   unpack 53 1 7764640498114030,
   unpack 50 1 87022049735040,
   unpack 47 1 140593027489948,
   unpack 46 1 13287562654206,
   unpack 42 1 182480864339,
   unpack 42 1 87099308391,
   unpack 41 1 480099562561,
   unpack 41 1 529368148824,
   unpack 38 1 37756053628,
   unpack 39 1 56087629278,
   unpack 36 1 6096388471,
   unpack 38 1 65480405479,
   unpack 35 1 27517213796,
   unpack 37 1 20505561505,
   unpack 78 1 50439590985525740172848,
   unpack 72 1 3602201662060868931587,
   unpack 67 1 11710271497717821360,
   unpack 62 1 3880355895757051931,
   unpack 60 1 286596862172384629,
   unpack 58 1 216200950044515500,
   unpack 55 1 4999464841762986,
   unpack 53 1 7240498525410334,
   unpack 50 1 262610638425461,
   unpack 48 1 223485195837779,
   unpack 36 1 58612694325,
   unpack 44 1 15427918047771,
   unpack 42 1 3814305879242,
   unpack 42 1 3379488478081,
   unpack 39 1 469626705149,
   unpack 40 1 999534813604,
   unpack 37 1 132068853071,
   unpack 38 1 231208309310,
   unpack 35 1 6627026887,
   unpack 38 1 215163157140,
   unpack 35 1 28968900364,
   unpack 37 1 108184802515,
   unpack 78 1 19664049191636183754743,
   unpack 71 1 2310321177989461213179,
   unpack 66 1 7760544472369772008,
   unpack 61 1 2285985007942159589,
   unpack 59 1 1683409256781815,
   unpack 57 1 129464927304866532,
   unpack 55 1 6193769315833709,
   unpack 52 1 3904063569730806,
   unpack 50 1 234969209014255,
   unpack 39 1 15628630628,
   unpack 45 1 3134644721748,
   unpack 43 1 426137301224,
   unpack 42 1 407275752121,
   unpack 40 1 34031664044,
   unpack 41 1 416162761324,
   unpack 35 1 3420211207,
   unpack 39 1 65389874574,
   unpack 34 1 15237011939,
   unpack 38 1 28345306406,
   unpack 36 1 67273177828,
   unpack 38 1 49057072566,
   unpack 36 1 67102740899,
   unpack 37 1 2532321144,
   unpack 78 1 29368492345994929267527,
   unpack 71 1 2022099381485026849164,
   unpack 65 1 5719274261943902713,
   unpack 62 1 3876971843122750922,
   unpack 58 1 36621061372404106,
   unpack 57 1 133019234818942389,
   unpack 54 1 3314425610978710,
   unpack 52 1 3967206305493363,
   unpack 48 1 37004133077872,
   unpack 46 1 69884722404930,
   unpack 44 1 13903071518862,
   unpack 43 1 7462455039253,
   unpack 42 1 3756203898121,
   unpack 41 1 1969166835883,
   unpack 36 1 10457512155,
   unpack 40 1 1019898584326,
   unpack 31 1 375770566,
   unpack 39 1 445089280279,
   unpack 38 1 12231473550,
   unpack 39 1 446191309238,
   unpack 38 1 67490562861,
   unpack 38 1 250261347299,
   unpack 38 1 27562362401,
   unpack 38 1 267108884235,
   unpack 78 1 38597734756603248422864,
   unpack 71 1 2032022853364422469861,
   unpack 66 1 15943546162256568732,
   unpack 61 1 1988536698964703109,
   unpack 59 1 62665697833706231,
   unpack 57 1 112424234895983790,
   unpack 54 1 3347307068632643,
   unpack 52 1 3476244243218010,
   unpack 49 1 112868558909825,
   unpack 46 1 57012896554854,
   unpack 44 1 976430506512,
   unpack 43 1 1500756494669,
   unpack 42 1 851789896218,
   unpack 40 1 264404770443,
   unpack 41 1 272579060212,
   unpack 39 1 474799895244,
   unpack 40 1 207618813319,
   unpack 39 1 446873189223,
   unpack 39 1 42609079529,
   unpack 39 1 430296984448,
   unpack 39 1 105327524828,
   unpack 38 1 245739375176,
   unpack 38 1 45409850000,
   unpack 36 1 66303586159,
   unpack 38 1 28948473002,
   unpack 78 1 40488060887037107075380,
   unpack 72 1 3951717254555716963194,
   unpack 67 1 30557807316640262365,
   unpack 62 1 4516221295824744372,
   unpack 60 1 222036877204434249,
   unpack 57 1 128844657270512500,
   unpack 54 1 2058146367552848,
   unpack 52 1 3665264946858961,
   unpack 50 1 272670058736686,
   unpack 47 1 135292390415926,
   unpack 41 1 346972912896,
   unpack 43 1 7773594388924,
   unpack 41 1 1961580974777,
   unpack 41 1 1846835954543,
   unpack 41 1 196912713322,
   unpack 41 1 2082742343074,
   unpack 40 1 162449121277,
   unpack 40 1 1022470225190,
   unpack 40 1 145109908349,
   unpack 40 1 915044103334,
   unpack 39 1 94800058644,
   unpack 39 1 470102578333,
   unpack 39 1 131890918352,
   unpack 38 1 232355648724,
   unpack 37 1 121719343086,
   unpack 37 1 3628266287,
   unpack 78 1 64428106704021723956286,
   unpack 73 1 7267274375041189423349,
   unpack 68 1 36189315205091489935,
   unpack 64 1 16923506907586302404,
   unpack 61 1 369979765871464219,
   unpack 58 1 253785021500409554,
   unpack 55 1 6693288558577911,
   unpack 52 1 3663883301677877,
   unpack 51 1 397662834170135,
   unpack 48 1 243979975423197,
   unpack 45 1 6991680244491,
   unpack 43 1 7058788924398,
   unpack 40 1 81097889470,
   unpack 41 1 2113339126810,
   unpack 42 1 354660516340,
   unpack 42 1 3567301931599,
   unpack 42 1 977342406799,
   unpack 41 1 1991326767970,
   unpack 41 1 209828437307,
   unpack 41 1 1818154174083,
   unpack 41 1 432335937688,
   unpack 40 1 1009554924869,
   unpack 40 1 243374126390,
   unpack 40 1 847374066480,
   unpack 39 1 21549625722,
   unpack 40 1 859404688218,
   unpack 39 1 434387356630,
   unpack 77 1 13130606551579070069658,
   unpack 73 1 9375018559845892756296,
   unpack 70 1 244901092549426848957,
   unpack 66 1 59729757349954348180,
   unpack 62 1 136280241293858383,
   unpack 60 1 884049484604321288,
   unpack 56 1 3646444581208819,
   unpack 53 1 8490858914250999,
   unpack 52 1 469583871389742,
   unpack 50 1 945901806600682,
   unpack 46 1 6324119583248,
   unpack 44 1 17073946731308,
   unpack 44 1 4378209681829,
   unpack 43 1 6644105601575,
   unpack 42 1 473494038579,
   unpack 42 1 3454564835136,
   unpack 41 1 409377712098,
   unpack 40 1 1015934746331,
   unpack 40 1 2080953223,
   unpack 40 1 934297836890,
   unpack 38 1 62407537766,
   unpack 40 1 847561633608,
   unpack 39 1 71581850122,
   unpack 41 1 143102303199,
   unpack 42 1 3549573699349,
   unpack 39 1 58090681097,
   unpack 40 1 111432122345,
   unpack 41 1 135246067987,
   unpack 81 1 226692727203548832302769,
   unpack 76 1 64719516949470635141897,
   unpack 72 1 972888566431879601205,
   unpack 67 1 131750485343931001085,
   unpack 64 1 42614553329551947,
   unpack 62 1 3507984355781495546,
   unpack 59 1 106889692554456561,
   unpack 56 1 71543095880466335,
   unpack 54 1 97672271740856,
   unpack 53 1 6813950163354362,
   unpack 51 1 416715881696570,
   unpack 49 1 468090354989702,
   unpack 48 1 62986651315407,
   unpack 46 1 69054030953646,
   unpack 44 1 476053406258,
   unpack 44 1 4212773360650,
   unpack 44 1 15828591936480,
   unpack 43 1 1913897684568,
   unpack 43 1 2166134089142,
   unpack 43 1 7002604454648,
   unpack 40 1 81133815942,
   unpack 42 1 171133007059,
   unpack 41 1 2193847450036,
   unpack 43 1 6616998469497,
   unpack 41 1 356294007050,
   unpack 42 1 230843552310,
   unpack 43 1 1305288708963,
   unpack 44 1 16388126626791,
   unpack 47 1 111695039500819,
   unpack 85 1 8697938376564674062272965,
   unpack 79 1 470554687275979732703501,
   unpack 74 1 3156297303652105415857,
   unpack 69 1 516177170796512785402,
   unpack 67 1 14469625271445887044,
   unpack 64 1 16110074431466682637,
   unpack 62 1 1134866871935883633,
   unpack 59 1 524211741464974251,
   unpack 57 1 17594217869148620,
   unpack 55 1 29748826492087304,
   unpack 54 1 4356440607542711,
   unpack 52 1 3543495275765769,
   unpack 51 1 553221401262178,
   unpack 50 1 920514956015837,
   unpack 49 1 2689191059466,
   unpack 49 1 536152783622329,
   unpack 49 1 22526711184992,
   unpack 50 1 851472893424099,
   unpack 50 1 254548635400972,
   unpack 50 1 859615573154715,
   unpack 49 1 8273026337185,
   unpack 49 1 554364557908485,
   unpack 50 1 264330089339279,
   unpack 50 1 867086181413342,
   unpack 49 1 3999029432598,
   unpack 49 1 543166016410583,
   unpack 50 1 247455450943829,
   unpack 50 1 932009913952261,
   unpack 50 1 56312484642175,
   unpack 49 1 521372140722470]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 53 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 53 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 53 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 53 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 53 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 53 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 53 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 53 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 53 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 53 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 53 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 53 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 53 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 53 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 53 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 53 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 53 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 53 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 53 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 53 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 53 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 53 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 53 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 53 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 53 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 53 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 53 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 53 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 53 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 53 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 53 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 53 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s53

namespace FermionOffset.Pt30s54

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 121 1 2329227995784915872903807060280344576

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 115 1 1681608297902041122275057058471253,
   unpack 110 1 263247636552367112392413246522163,
   unpack 104 1 19900449214826341805416936170862,
   unpack 107 1 35973049682204372094676481782144,
   unpack 97 1 28594401036816523772603125950,
   unpack 95 1 6444711556525465858678936410,
   unpack 100 1 232569288055283914759291038236,
   unpack 95 1 33086293029556468343520993985,
   unpack 90 1 135558715326482916273356231,
   unpack 87 1 123456282800588900649972694,
   unpack 99 1 132066762677629289512002162422,
   unpack 91 1 2060955389360930108317197476,
   unpack 87 1 752229959127813398405771,
   unpack 84 1 15855578915114917217533614,
   unpack 79 1 48719335691637481665186,
   unpack 96 1 10195609560404750199951934879,
   unpack 91 1 1866468915255129524125773832,
   unpack 80 1 1114939019409940792798564,
   unpack 82 1 4220885725909710634666105,
   unpack 77 1 120151131821171775804484,
   unpack 73 1 8974224635150803328855,
   unpack 94 1 3484532049894429632081145856,
   unpack 86 1 72864882572861574825704279,
   unpack 83 1 569166197257124518191610,
   unpack 78 1 236734844337673411610599,
   unpack 73 1 510947957807699589173,
   unpack 71 1 83866193391103759988,
   unpack 70 1 247938429917408671488,
   unpack 91 1 544001342869443400483663614,
   unpack 85 1 30170302296387428059461431,
   unpack 80 1 195475086067491637944760,
   unpack 76 1 63249879135765201353515,
   unpack 71 1 2322942064308761884897,
   unpack 68 1 293491696410071216427,
   unpack 66 1 11621263763037090165,
   unpack 64 1 15499436076546062062,
   unpack 89 1 92104158426506898974404530,
   unpack 79 1 56091381128279850572995,
   unpack 78 1 39864417136771489997660,
   unpack 70 1 951892388319295693585,
   unpack 68 1 9062592166325526262,
   unpack 65 1 7688926248220023523,
   unpack 65 1 5139355145187671570,
   unpack 57 1 27436532837355153,
   unpack 59 1 39563404411963918,
   unpack 85 1 2433424147325969064587456,
   unpack 79 1 493467642893830830298027,
   unpack 75 1 8002970336860096512471,
   unpack 70 1 1154497070119511109723,
   unpack 67 1 126411000852285855392,
   unpack 65 1 29589175478250099038,
   unpack 61 1 148324321434179934,
   unpack 59 1 452794062270340707,
   unpack 56 1 12135656635847615,
   unpack 48 1 221244746257317,
   unpack 84 1 364575809880207789990575,
   unpack 78 1 59752735182389882382127,
   unpack 74 1 4463372888878542872689,
   unpack 68 1 25277938044500771567,
   unpack 65 1 7486699827769001145,
   unpack 61 1 1898341653665742774,
   unpack 59 1 1287652938580460,
   unpack 56 1 69226166204819166,
   unpack 53 1 641666783124937,
   unpack 47 1 34400702808401,
   unpack 47 1 18000195343207,
   unpack 82 1 1068497054790379131112777,
   unpack 74 1 17501337617347785142101,
   unpack 69 1 522096497711847259906,
   unpack 67 1 117881304984005658453,
   unpack 62 1 4359805611460253599,
   unpack 60 1 1148267597965879646,
   unpack 55 1 1257353149336177,
   unpack 55 1 32908808193607733,
   unpack 49 1 431721914171391,
   unpack 49 1 546659640197979,
   unpack 46 1 62428098054722,
   unpack 46 1 59357155949294,
   unpack 79 1 73348342513908102138916,
   unpack 74 1 18024977125223299254898,
   unpack 64 1 16988789471987240732,
   unpack 64 1 17035993059788803147,
   unpack 61 1 300588869084471064,
   unpack 57 1 17819768308381214,
   unpack 56 1 2514781829399888,
   unpack 51 1 357018853555282,
   unpack 52 1 912269539205235,
   unpack 48 1 43608752494615,
   unpack 47 1 26060949430747,
   unpack 42 1 804395239001,
   unpack 43 1 898817746799,
   unpack 76 1 4342199644341536808517,
   unpack 72 1 4665684923869931991891,
   unpack 68 1 58366960788032183297,
   unpack 63 1 7712107717844901220,
   unpack 60 1 107294248944289259,
   unpack 54 1 15627390545728452,
   unpack 53 1 2064268889514631,
   unpack 52 1 4318873253418941,
   unpack 50 1 235443750749435,
   unpack 47 1 134877258736817,
   unpack 44 1 232628687406,
   unpack 44 1 13685566156965,
   unpack 41 1 1765117775951,
   unpack 41 1 2197864714022,
   unpack 75 1 4850759665981678671308,
   unpack 72 1 3664763479272227229531,
   unpack 68 1 61265427561976939174,
   unpack 63 1 8541878057986374421,
   unpack 59 1 79860533879681307,
   unpack 53 1 8059347093488057,
   unpack 51 1 84205954364532,
   unpack 52 1 3787069940857942,
   unpack 49 1 69745857062832,
   unpack 47 1 123009966503574,
   unpack 45 1 3132232086747,
   unpack 39 1 467325268244,
   unpack 41 1 252133326633,
   unpack 36 1 14667813503,
   unpack 39 1 34741651671,
   unpack 75 1 8435752530750162608665,
   unpack 71 1 2060569955769566362728,
   unpack 67 1 17534245301917205184,
   unpack 63 1 7788377187728088420,
   unpack 59 1 123664427035718224,
   unpack 49 1 533039874989847,
   unpack 53 1 1692394558515102,
   unpack 51 1 2161508251247004,
   unpack 49 1 109432587039028,
   unpack 47 1 112944459232112,
   unpack 44 1 1495909456428,
   unpack 42 1 3753416212335,
   unpack 36 1 59737319364,
   unpack 39 1 539404580621,
   unpack 36 1 53674404813,
   unpack 37 1 125841251757,
   unpack 75 1 4875664203040868664663,
   unpack 70 1 1072979420328210436802,
   unpack 66 1 10855409395954849113,
   unpack 62 1 4177133737942256963,
   unpack 58 1 19277066013088328,
   unpack 54 1 14764999030365047,
   unpack 53 1 911188045682413,
   unpack 51 1 1825851806746594,
   unpack 49 1 110753081244241,
   unpack 46 1 54411777529435,
   unpack 44 1 1998334989375,
   unpack 37 1 124424301283,
   unpack 39 1 8894413165,
   unpack 35 1 33774845813,
   unpack 37 1 9873182213,
   unpack 33 1 1328931511,
   unpack 36 1 7866995130,
   unpack 74 1 497919451005271016061,
   unpack 70 1 889388113954930414469,
   unpack 65 1 6231048803066460393,
   unpack 62 1 3576985154868235373,
   unpack 57 1 15297674343357740,
   unpack 55 1 30889295850100095,
   unpack 52 1 95739208270302,
   unpack 51 1 1839143564917753,
   unpack 48 1 37287138985768,
   unpack 46 1 54212674325134,
   unpack 42 1 41229425200,
   unpack 41 1 1750430278675,
   unpack 38 1 218876515484,
   unpack 38 1 233322536197,
   unpack 35 1 28101309004,
   unpack 36 1 61373043282,
   unpack 33 1 1237693420,
   unpack 35 1 28903275974,
   unpack 75 1 4384580766005015045272,
   unpack 69 1 460484320235775432828,
   unpack 65 1 3767511597856877004,
   unpack 61 1 1772088578075779516,
   unpack 57 1 20290188437375718,
   unpack 54 1 16845687262216147,
   unpack 53 1 2041622813233715,
   unpack 50 1 1014661420151007,
   unpack 48 1 47938692797148,
   unpack 45 1 28463019206564,
   unpack 43 1 1489061354769,
   unpack 38 1 65283281553,
   unpack 38 1 13334232387,
   unpack 36 1 16408125444,
   unpack 36 1 1402853335,
   unpack 31 1 315993446,
   unpack 36 1 14251291001,
   unpack 31 1 420933748,
   unpack 34 1 644744065,
   unpack 75 1 6421357142924766439251,
   unpack 68 1 261101816503996329013,
   unpack 65 1 7293320909972821639,
   unpack 60 1 1031941317351985684,
   unpack 56 1 1232053242561137,
   unpack 54 1 15999032195937329,
   unpack 52 1 481447664474561,
   unpack 50 1 964769070107544,
   unpack 47 1 19851921262516,
   unpack 45 1 30921352652089,
   unpack 41 1 185180403600,
   unpack 40 1 1018880772555,
   unpack 37 1 104634870430,
   unpack 37 1 127235332193,
   unpack 35 1 26692263223,
   unpack 36 1 65379622910,
   unpack 33 1 1737195146,
   unpack 35 1 32363359152,
   unpack 31 1 247579660,
   unpack 35 1 25923472427,
   unpack 75 1 7718947329571187920026,
   unpack 68 1 240893523190792731983,
   unpack 64 1 3197545555588924387,
   unpack 59 1 533729202268683788,
   unpack 56 1 9182791048689466,
   unpack 54 1 15518856019942465,
   unpack 52 1 833280497731807,
   unpack 49 1 533547739607763,
   unpack 47 1 20117513405516,
   unpack 44 1 14608008110592,
   unpack 42 1 155175649659,
   unpack 36 1 9366888866,
   unpack 39 1 136600953649,
   unpack 36 1 16583990001,
   unpack 37 1 29639835365,
   unpack 33 1 8030853155,
   unpack 36 1 16845428583,
   unpack 31 1 1904755337,
   unpack 35 1 8504251428,
   unpack 32 1 3594230021,
   unpack 34 1 1314985881,
   unpack 74 1 1208108770696080282786,
   unpack 68 1 223772785842468171026,
   unpack 62 1 25224456044362870,
   unpack 59 1 480132204147588435,
   unpack 56 1 17790407114580695,
   unpack 54 1 15726718367060125,
   unpack 51 1 321564838519957,
   unpack 49 1 532809594789724,
   unpack 46 1 14404042551612,
   unpack 44 1 15489794990935,
   unpack 39 1 135948058619,
   unpack 40 1 906062190399,
   unpack 37 1 127135500495,
   unpack 38 1 215959893149,
   unpack 34 1 13362240624,
   unpack 37 1 104617006938,
   unpack 32 1 192203298,
   unpack 35 1 31300644835,
   unpack 32 1 95215677,
   unpack 34 1 16419167828,
   unpack 31 1 133761010,
   unpack 34 1 13199986704,
   unpack 75 1 9042999280869198374249,
   unpack 67 1 131753671966691911786,
   unpack 62 1 981705116388356688,
   unpack 58 1 250182389004678165,
   unpack 56 1 11493616753529549,
   unpack 54 1 13592018783176540,
   unpack 51 1 121661500505340,
   unpack 48 1 270030434133132,
   unpack 46 1 4836138208501,
   unpack 40 1 858459567955,
   unpack 41 1 90053617210,
   unpack 39 1 109365648152,
   unpack 38 1 50734582129,
   unpack 35 1 5511953026,
   unpack 37 1 20236404653,
   unpack 35 1 28323107548,
   unpack 35 1 222717472,
   unpack 34 1 14089725748,
   unpack 35 1 6514849021,
   unpack 33 1 8468643544,
   unpack 34 1 1381412352,
   unpack 33 1 7565715587,
   unpack 33 1 1223652013,
   unpack 74 1 267573839161752234570,
   unpack 67 1 141955330415436855350,
   unpack 60 1 208494401089101435,
   unpack 58 1 285040606880670370,
   unpack 56 1 14587296101409575,
   unpack 53 1 8534191825254839,
   unpack 51 1 348449198157224,
   unpack 48 1 278362705457831,
   unpack 45 1 1640983935744,
   unpack 43 1 7312407005550,
   unpack 39 1 531449275690,
   unpack 39 1 490528257261,
   unpack 37 1 123536258072,
   unpack 38 1 211376679476,
   unpack 35 1 6466865810,
   unpack 37 1 107402688807,
   unpack 34 1 169849387,
   unpack 36 1 52303827091,
   unpack 35 1 5967162182,
   unpack 35 1 30655927438,
   unpack 34 1 1226746582,
   unpack 34 1 16084132736,
   unpack 34 1 2696356717,
   unpack 34 1 13942342033,
   unpack 75 1 7605112643194152120445,
   unpack 68 1 271537341105914298136,
   unpack 61 1 289666584105938088,
   unpack 58 1 240927353456383599,
   unpack 56 1 8574578617027880,
   unpack 53 1 7794194971377669,
   unpack 51 1 446919533904305,
   unpack 48 1 228124867505542,
   unpack 46 1 7994992242312,
   unpack 42 1 3533635757801,
   unpack 41 1 157858965156,
   unpack 39 1 108591391953,
   unpack 38 1 49525707604,
   unpack 35 1 30140044550,
   unpack 37 1 452247365,
   unpack 36 1 66207130947,
   unpack 36 1 3710105965,
   unpack 35 1 33190436811,
   unpack 36 1 14966852607,
   unpack 35 1 27889262907,
   unpack 35 1 5332491595,
   unpack 34 1 13614459311,
   unpack 32 1 417618584,
   unpack 32 1 463003175,
   unpack 31 1 276738657,
   unpack 75 1 4405244838607112671325,
   unpack 69 1 506121875154262437511,
   unpack 64 1 4408506459918949800,
   unpack 59 1 456347575421148157,
   unpack 57 1 25512721313018319,
   unpack 54 1 14953022952879457,
   unpack 50 1 170578480123000,
   unpack 49 1 434142936229976,
   unpack 46 1 16717606774372,
   unpack 44 1 17304952221914,
   unpack 38 1 229496708044,
   unpack 40 1 876942599438,
   unpack 34 1 15188884355,
   unpack 38 1 225095971661,
   unpack 38 1 64084529368,
   unpack 38 1 227397162272,
   unpack 37 1 26024853580,
   unpack 37 1 109618453001,
   unpack 36 1 2520967140,
   unpack 36 1 60555356373,
   unpack 35 1 2425301260,
   unpack 35 1 27480319815,
   unpack 34 1 1435271426,
   unpack 32 1 917995103,
   unpack 30 1 934167836,
   unpack 36 1 15494097661,
   unpack 75 1 7735651900742661205091,
   unpack 69 1 551635281026188542082,
   unpack 65 1 5895721115193741610,
   unpack 61 1 1819971072465124507,
   unpack 58 1 47242560209207855,
   unpack 55 1 31176720378899473,
   unpack 52 1 1106760518824067,
   unpack 49 1 446691315057224,
   unpack 47 1 5427441208941,
   unpack 45 1 30540018745614,
   unpack 42 1 110490472221,
   unpack 40 1 910359119527,
   unpack 37 1 965251440,
   unpack 36 1 64649685042,
   unpack 38 1 52018342873,
   unpack 38 1 230686377306,
   unpack 38 1 52978189763,
   unpack 37 1 119275302814,
   unpack 37 1 23117130215,
   unpack 37 1 108168366613,
   unpack 37 1 33479431730,
   unpack 36 1 57583326664,
   unpack 35 1 8041604089,
   unpack 34 1 15982939341,
   unpack 32 1 3953602902,
   unpack 36 1 65774537433,
   unpack 35 1 31094372948,
   unpack 73 1 64745407685014369749,
   unpack 70 1 963985470435741282445,
   unpack 66 1 6833917569149131410,
   unpack 62 1 4370757660490556605,
   unpack 59 1 94499807580035670,
   unpack 56 1 67153917218516096,
   unpack 53 1 228514049023597,
   unpack 51 1 1810409915271510,
   unpack 49 1 97375810390790,
   unpack 47 1 111082222989553,
   unpack 45 1 7304256824649,
   unpack 43 1 7189107653691,
   unpack 40 1 3867530233,
   unpack 38 1 219698316958,
   unpack 36 1 52786035871,
   unpack 35 1 29751424798,
   unpack 37 1 23856281075,
   unpack 37 1 110749713710,
   unpack 34 1 798262985,
   unpack 34 1 457473245,
   unpack 35 1 5392425016,
   unpack 36 1 64022083245,
   unpack 35 1 30585801958,
   unpack 38 1 63747324741,
   unpack 38 1 226402734076,
   unpack 35 1 29227449528,
   unpack 39 1 98400482612,
   unpack 36 1 10524675278,
   unpack 78 1 72659561508001378536757,
   unpack 72 1 4659832691162334451076,
   unpack 68 1 35185280128615456962,
   unpack 64 1 15366936406025155015,
   unpack 61 1 474222069303362522,
   unpack 58 1 241313721240597958,
   unpack 56 1 16341212029729313,
   unpack 53 1 8124860549429418,
   unpack 51 1 265567907488781,
   unpack 49 1 457285759181893,
   unpack 47 1 5278320112344,
   unpack 46 1 53025304848682,
   unpack 44 1 3321774633065,
   unpack 42 1 4043659852130,
   unpack 39 1 45500994724,
   unpack 40 1 39677046986,
   unpack 40 1 962027062738,
   unpack 33 1 7481133559,
   unpack 39 1 98777546837,
   unpack 38 1 237105995953,
   unpack 37 1 106911968751,
   unpack 38 1 19388127267,
   unpack 34 1 3526484320,
   unpack 39 1 439109671773,
   unpack 37 1 2454385087,
   unpack 40 1 234196043989,
   unpack 40 1 189532127035,
   unpack 41 1 1964905721938,
   unpack 43 1 6907794715241,
   unpack 81 1 219497619424042838185007,
   unpack 75 1 33221921504903797797843,
   unpack 70 1 114962290315180602999,
   unpack 66 1 63980692029601965494,
   unpack 63 1 989277730147831558,
   unpack 60 1 1085577992115559554,
   unpack 58 1 41588740386322997,
   unpack 55 1 34430887733505200,
   unpack 53 1 48323660783027,
   unpack 51 1 2029479510067204,
   unpack 50 1 268402913437531,
   unpack 48 1 225903692805579,
   unpack 46 1 461219658657,
   unpack 46 1 56724812472878,
   unpack 46 1 17365959859476,
   unpack 45 1 34750038868889,
   unpack 46 1 17587173459826,
   unpack 46 1 53727552160929,
   unpack 46 1 16472622718386,
   unpack 46 1 53981413756228,
   unpack 46 1 16557564753951,
   unpack 46 1 53450098467856,
   unpack 46 1 17483176191854,
   unpack 46 1 53810806963134,
   unpack 46 1 15648900689651,
   unpack 46 1 53692172333560,
   unpack 46 1 16694787320902,
   unpack 46 1 59155767902934,
   unpack 46 1 2150406582323,
   unpack 44 1 16085316447156]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 54 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 54 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 54 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 54 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 54 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 54 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 54 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 54 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 54 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 54 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 54 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 54 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 54 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 54 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 54 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 54 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 54 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 54 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 54 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 54 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 54 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 54 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 54 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 54 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 54 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 54 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 54 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 54 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 54 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 54 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 54 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 54 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s54

namespace FermionOffset.Pt30s55

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 124 1 20633823966279326983230456482242756608

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 119 1 139147853120791995302136113994675540,
   unpack 113 1 1385109797493764068353075160362341,
   unpack 108 1 262134001676789873759067781246844,
   unpack 110 1 205607976630770047892067672534760,
   unpack 97 1 12316083449975086257813320407,
   unpack 98 1 40850945045740047078449228572,
   unpack 103 1 605856870090824633047271311388,
   unpack 98 1 258944036856336774293743347169,
   unpack 93 1 2288656149670089951251336596,
   unpack 90 1 1139549617166541804751285831,
   unpack 102 1 800967824047488936239143454758,
   unpack 93 1 9779287571420421995283421564,
   unpack 91 1 486378191089064912073578341,
   unpack 87 1 138299383956902971961608757,
   unpack 83 1 1779027825955823595467096,
   unpack 99 1 31566148321084321530136732906,
   unpack 94 1 16034331490323573983024919987,
   unpack 84 1 15380750496570791400517182,
   unpack 85 1 37132387618269194184981535,
   unpack 80 1 936956196637538399235896,
   unpack 77 1 119295535094863335327075,
   unpack 97 1 11880348015660853992563990314,
   unpack 89 1 582732741840732087041869079,
   unpack 87 1 36569271148591880646844992,
   unpack 81 1 2102369303847705180847521,
   unpack 77 1 5402333085846105208920,
   unpack 75 1 8508989219981229075356,
   unpack 73 1 1446352007847829556072,
   unpack 94 1 4848427796505369595771674712,
   unpack 88 1 258048320369652428553557220,
   unpack 83 1 668310280862092604645815,
   unpack 79 1 579445035719858269119134,
   unpack 74 1 17717628218884761250241,
   unpack 72 1 3702799035673307476325,
   unpack 69 1 23000880798799914695,
   unpack 67 1 132602473295967582882,
   unpack 92 1 194409015396792831313776537,
   unpack 84 1 3697201865726849151756736,
   unpack 82 1 1104145869962054177444158,
   unpack 70 1 1096159334375596193484,
   unpack 72 1 906089244137640340131,
   unpack 67 1 9116290660771806804,
   unpack 68 1 40174017732385083133,
   unpack 62 1 3696266829694431080,
   unpack 62 1 793107665230902062,
   unpack 89 1 150250180820207259399146380,
   unpack 82 1 4656813036431120396614874,
   unpack 78 1 30777118686895028255545,
   unpack 74 1 14515453576502853788109,
   unpack 70 1 982039383226402030852,
   unpack 68 1 232900232624856005526,
   unpack 65 1 8862589951416935614,
   unpack 62 1 3676899369046300977,
   unpack 58 1 15992552392439925,
   unpack 56 1 54669246143268105,
   unpack 88 1 68770380655585651918259770,
   unpack 81 1 515178892803946794690511,
   unpack 77 1 24819544644254721470195,
   unpack 71 1 288066021164671762400,
   unpack 68 1 58287679346379641319,
   unpack 64 1 14741708087189667792,
   unpack 63 1 2276445329863657449,
   unpack 59 1 564415797568810194,
   unpack 56 1 7248631770720619,
   unpack 52 1 3566031658614642,
   unpack 52 1 564503646915992,
   unpack 84 1 2399752185799813213546386,
   unpack 78 1 295513275922855948126939,
   unpack 71 1 131366957137974079096,
   unpack 70 1 941617433542418634220,
   unpack 65 1 27825702598041296790,
   unpack 63 1 7803599349955817644,
   unpack 59 1 8523335715360449,
   unpack 58 1 263675550569604654,
   unpack 50 1 1003522451232389,
   unpack 53 1 8129893565393425,
   unpack 48 1 253747831762459,
   unpack 49 1 530412694796100,
   unpack 82 1 349221857629180128609124,
   unpack 78 1 242851477179813497842265,
   unpack 72 1 858734287111504517031,
   unpack 68 1 264475390689516136644,
   unpack 64 1 3560092606013816604,
   unpack 61 1 532820885874851908,
   unpack 59 1 4264759147776135,
   unpack 52 1 673472903393558,
   unpack 55 1 6544741841543127,
   unpack 50 1 114250017837509,
   unpack 50 1 187886909166224,
   unpack 43 1 7410131761185,
   unpack 46 1 3045426043680,
   unpack 80 1 247179197246421872407927,
   unpack 76 1 63223377456810444169547,
   unpack 71 1 80018229238950492777,
   unpack 66 1 72175022418719725581,
   unpack 63 1 1306000217631083855,
   unpack 57 1 30283158339338751,
   unpack 56 1 2728696856725357,
   unpack 56 1 54930365072510864,
   unpack 53 1 1889354756419472,
   unpack 51 1 1833859876701714,
   unpack 48 1 64365170673422,
   unpack 47 1 116963259825345,
   unpack 44 1 14546654693966,
   unpack 45 1 26487505286059,
   unpack 78 1 10461736782025950458402,
   unpack 75 1 31952783268655938837238,
   unpack 71 1 327644063158313934784,
   unpack 66 1 70615969279764922864,
   unpack 62 1 1104538898973375891,
   unpack 54 1 1191207567028872,
   unpack 55 1 7258180693414737,
   unpack 55 1 32313852621097354,
   unpack 52 1 409821793031455,
   unpack 50 1 1005391833460779,
   unpack 48 1 5371651194232,
   unpack 43 1 8133373297062,
   unpack 44 1 126753028050,
   unpack 39 1 463936127781,
   unpack 42 1 135011799085,
   unpack 79 1 39316733467871857661047,
   unpack 75 1 29578341786957417827202,
   unpack 70 1 108527347119552749231,
   unpack 66 1 70800651487089586032,
   unpack 58 1 41819557466534408,
   unpack 57 1 121341902342154378,
   unpack 55 1 4979046796062642,
   unpack 55 1 27566840484662684,
   unpack 52 1 1027030292439956,
   unpack 50 1 956263262717203,
   unpack 47 1 8249142181240,
   unpack 45 1 32325287298099,
   unpack 41 1 1764998021036,
   unpack 43 1 7419976181228,
   unpack 39 1 509333796374,
   unpack 41 1 1780387228817,
   unpack 78 1 32518840561695011649608,
   unpack 74 1 15884314722242557599944,
   unpack 69 1 50642586031430034399,
   unpack 65 1 34652354928858287331,
   unpack 61 1 392883344296152799,
   unpack 56 1 62623148264846295,
   unpack 56 1 5133313124213855,
   unpack 54 1 13877423162031334,
   unpack 52 1 812595444785395,
   unpack 49 1 426420783980166,
   unpack 47 1 7437295959254,
   unpack 41 1 1924487947262,
   unpack 43 1 1332372188456,
   unpack 38 1 258571245630,
   unpack 41 1 508627498785,
   unpack 38 1 63008891477,
   unpack 40 1 206395033456,
   unpack 77 1 25444797050177443226759,
   unpack 73 1 7510611418849290179665,
   unpack 68 1 11582513676545268786,
   unpack 64 1 17769786435063263721,
   unpack 61 1 531518397168800638,
   unpack 58 1 230664937036009651,
   unpack 56 1 13902463696724213,
   unpack 54 1 14452626875965373,
   unpack 51 1 288469110968574,
   unpack 49 1 456658413065410,
   unpack 46 1 14668938712896,
   unpack 44 1 15578926889862,
   unpack 39 1 433994770412,
   unpack 41 1 2135369585586,
   unpack 37 1 103821361096,
   unpack 39 1 489759374202,
   unpack 37 1 30187708229,
   unpack 38 1 243571536236,
   unpack 78 1 18898294989639147293558,
   unpack 71 1 2141791676086167998959,
   unpack 68 1 20079317023268307940,
   unpack 64 1 13845254886742599971,
   unpack 60 1 155485803357026537,
   unpack 57 1 138877828631129347,
   unpack 56 1 14078194604040609,
   unpack 53 1 8309847706250052,
   unpack 51 1 353224115318255,
   unpack 48 1 249361991577161,
   unpack 46 1 9233059696001,
   unpack 42 1 3446016488362,
   unpack 42 1 643465496323,
   unpack 38 1 268580243523,
   unpack 40 1 210241875017,
   unpack 37 1 105422036044,
   unpack 39 1 100600937914,
   unpack 36 1 54869463323,
   unpack 37 1 5255770644,
   unpack 78 1 23845517997193988057438,
   unpack 71 1 2078152441989473767241,
   unpack 67 1 884882111104043343,
   unpack 63 1 8615703897252152008,
   unpack 59 1 122555845812309345,
   unpack 57 1 142777705843673958,
   unpack 55 1 5087500326176175,
   unpack 53 1 8018324935210219,
   unpack 50 1 133147313943406,
   unpack 48 1 264711657732331,
   unpack 44 1 310391733113,
   unpack 44 1 13390602740165,
   unpack 36 1 3988229900,
   unpack 41 1 1886080344614,
   unpack 36 1 12402983751,
   unpack 39 1 538919586557,
   unpack 37 1 10894492268,
   unpack 39 1 423200127076,
   unpack 36 1 16305427988,
   unpack 37 1 129898668875,
   unpack 78 1 53275144928183765009694,
   unpack 71 1 2062914526185398638231,
   unpack 66 1 1355915585881037716,
   unpack 62 1 4135265232450816427,
   unpack 59 1 75431176922634564,
   unpack 57 1 122389674831464792,
   unpack 55 1 5573587704245700,
   unpack 52 1 4096895322968037,
   unpack 50 1 65276547720267,
   unpack 47 1 110554442666121,
   unpack 46 1 16791114396822,
   unpack 35 1 3029323155,
   unpack 42 1 753145429731,
   unpack 36 1 63395604353,
   unpack 40 1 179647599534,
   unpack 38 1 211301687367,
   unpack 39 1 93091364118,
   unpack 36 1 66030362126,
   unpack 38 1 60316133071,
   unpack 36 1 52640231801,
   unpack 37 1 14000743498,
   unpack 77 1 3045149095020844846419,
   unpack 70 1 1067441059192063223899,
   unpack 65 1 1431831009157052684,
   unpack 62 1 3694107823327557086,
   unpack 59 1 91446889133529332,
   unpack 57 1 124291175649584292,
   unpack 54 1 1867596019957421,
   unpack 52 1 4314930181801763,
   unpack 49 1 90995352128791,
   unpack 47 1 131981188993175,
   unpack 42 1 317760254954,
   unpack 43 1 7888631428661,
   unpack 39 1 467788836797,
   unpack 41 1 1890991027756,
   unpack 37 1 27327388327,
   unpack 39 1 542408474426,
   unpack 36 1 4594420744,
   unpack 38 1 252370454074,
   unpack 36 1 8845200177,
   unpack 37 1 124851956749,
   unpack 35 1 2314918409,
   unpack 36 1 60412601615,
   unpack 78 1 56602900914944351782832,
   unpack 67 1 134988262976472845934,
   unpack 65 1 1143857845605191742,
   unpack 61 1 2199672144646290898,
   unpack 59 1 89002574581121286,
   unpack 57 1 112345307918088685,
   unpack 54 1 348120884852556,
   unpack 51 1 2220211016357492,
   unpack 49 1 6897514905296,
   unpack 43 1 8524540252655,
   unpack 45 1 6721819514794,
   unpack 41 1 405162505787,
   unpack 42 1 907020329661,
   unpack 38 1 262345086792,
   unpack 40 1 95820430171,
   unpack 39 1 415253604098,
   unpack 39 1 116224677424,
   unpack 38 1 206255199519,
   unpack 38 1 58505597182,
   unpack 36 1 63648301839,
   unpack 36 1 503153901,
   unpack 35 1 31858177692,
   unpack 35 1 2254528437,
   unpack 78 1 70976080765071916102709,
   unpack 69 1 465898313360314283155,
   unpack 65 1 2186114853662679760,
   unpack 62 1 3570935792796802102,
   unpack 58 1 15041763732860255,
   unpack 57 1 116469463176004212,
   unpack 54 1 4194691265755282,
   unpack 52 1 3749355045470075,
   unpack 48 1 66333310829303,
   unpack 47 1 113325106403220,
   unpack 44 1 13470082916356,
   unpack 43 1 7416550926908,
   unpack 40 1 1051497402527,
   unpack 41 1 2024929356960,
   unpack 38 1 17116824537,
   unpack 40 1 891138158923,
   unpack 38 1 47196753251,
   unpack 39 1 440030974988,
   unpack 38 1 60641226529,
   unpack 38 1 227077629926,
   unpack 37 1 22530622111,
   unpack 37 1 106247602429,
   unpack 35 1 182503707,
   unpack 36 1 58183448938,
   unpack 77 1 12651537459594769191184,
   unpack 71 1 2138577837618048419830,
   unpack 65 1 189138171468357549,
   unpack 61 1 2216453997349893003,
   unpack 59 1 57585726136986445,
   unpack 56 1 66727531885719692,
   unpack 54 1 2486281674537051,
   unpack 51 1 1845109188483454,
   unpack 49 1 39472686335450,
   unpack 44 1 13584098653342,
   unpack 44 1 908022759727,
   unpack 41 1 116155793675,
   unpack 41 1 35150511117,
   unpack 39 1 530090316800,
   unpack 41 1 533553878481,
   unpack 39 1 544232226979,
   unpack 39 1 38853931115,
   unpack 39 1 412983836452,
   unpack 38 1 9053353812,
   unpack 37 1 133828875463,
   unpack 37 1 12268117286,
   unpack 36 1 55534137638,
   unpack 33 1 7287770544,
   unpack 36 1 12617016913,
   unpack 36 1 51719157874,
   unpack 77 1 10274075087964760390871,
   unpack 72 1 4410931518481910146451,
   unpack 67 1 31430895052706565135,
   unpack 63 1 6940712527450385275,
   unpack 60 1 159826987268571758,
   unpack 57 1 121660915941193897,
   unpack 54 1 3370770004130884,
   unpack 52 1 3498824573585051,
   unpack 49 1 67237550218353,
   unpack 47 1 120595791524649,
   unpack 42 1 869102136761,
   unpack 43 1 6703808221417,
   unpack 40 1 243159470712,
   unpack 41 1 1954684372645,
   unpack 40 1 33942571151,
   unpack 41 1 1650923978539,
   unpack 40 1 244445371757,
   unpack 40 1 827668631352,
   unpack 39 1 89250642246,
   unpack 39 1 423635487036,
   unpack 38 1 39015077740,
   unpack 37 1 131360383348,
   unpack 37 1 16719732355,
   unpack 36 1 57979690566,
   unpack 36 1 8935304910,
   unpack 37 1 17182192015,
   unpack 78 1 69010003888267958116214,
   unpack 73 1 7173712399812862701614,
   unpack 68 1 42958868418357123317,
   unpack 64 1 16443579652093732864,
   unpack 61 1 355578920306252888,
   unpack 58 1 251038626081852263,
   unpack 55 1 3668102944738881,
   unpack 52 1 4090989691585521,
   unpack 51 1 419577981531934,
   unpack 48 1 229824020739550,
   unpack 46 1 10565986410701,
   unpack 43 1 7483040135838,
   unpack 42 1 1012341198659,
   unpack 40 1 1049578566733,
   unpack 41 1 530909517620,
   unpack 40 1 1082862887965,
   unpack 40 1 93435623922,
   unpack 40 1 901712654676,
   unpack 39 1 35099031792,
   unpack 39 1 422847430327,
   unpack 38 1 19477234742,
   unpack 37 1 125482474888,
   unpack 37 1 103557014136,
   unpack 38 1 14938156682,
   unpack 38 1 230406685722,
   unpack 36 1 61929327838,
   unpack 38 1 245931480610,
   unpack 77 1 34447989515061068626852,
   unpack 73 1 8075799646484748427403,
   unpack 69 1 19322142262705211801,
   unpack 66 1 56444777405313763631,
   unpack 62 1 528366643025333521,
   unpack 59 1 572532535451842024,
   unpack 57 1 25135194320879705,
   unpack 54 1 17640076014296776,
   unpack 52 1 237567718327910,
   unpack 50 1 1015003948640924,
   unpack 48 1 32324416288646,
   unpack 46 1 61067221514344,
   unpack 44 1 2573197270025,
   unpack 41 1 2195797568293,
   unpack 40 1 887924504352,
   unpack 40 1 162891417265,
   unpack 39 1 419129805418,
   unpack 39 1 513149882009,
   unpack 39 1 17997034580,
   unpack 37 1 134505938559,
   unpack 37 1 104464862819,
   unpack 36 1 58158090178,
   unpack 37 1 3781486808,
   unpack 38 1 35575978092,
   unpack 40 1 921926724066,
   unpack 35 1 5619796625,
   unpack 41 1 266387751582,
   unpack 41 1 1840918433383,
   unpack 81 1 196938546172415600092066,
   unpack 76 1 60407656964461790912238,
   unpack 71 1 226555698127854256947,
   unpack 67 1 132333756528727378437,
   unpack 64 1 2456918776241403458,
   unpack 61 1 2116372061781977842,
   unpack 59 1 96955831782858684,
   unpack 57 1 109387553162334877,
   unpack 54 1 852955595350482,
   unpack 52 1 4067132212630063,
   unpack 50 1 63067721271080,
   unpack 48 1 270427085233633,
   unpack 47 1 35114961998577,
   unpack 45 1 29900380742627,
   unpack 42 1 397387954107,
   unpack 43 1 1222297482339,
   unpack 43 1 7908017276112,
   unpack 38 1 53371054045,
   unpack 42 1 516610971083,
   unpack 41 1 1992473083558,
   unpack 41 1 1704918133386,
   unpack 41 1 259188821393,
   unpack 37 1 11237074124,
   unpack 42 1 3320751058892,
   unpack 41 1 461748175544,
   unpack 41 1 537390295150,
   unpack 42 1 927059135968,
   unpack 43 1 1540056057653,
   unpack 47 1 106926388117485,
   unpack 85 1 8415872775225076952080507,
   unpack 78 1 290467087086640948389886,
   unpack 73 1 770878658885038616694,
   unpack 69 1 524678425807094783191,
   unpack 66 1 4329613589818472765,
   unpack 63 1 9187590140664426502,
   unpack 61 1 406905813848135301,
   unpack 59 1 440008098696831324,
   unpack 56 1 5573981864264739,
   unpack 54 1 16407248656144256,
   unpack 52 1 212661643533460,
   unpack 51 1 1744692728374027,
   unpack 49 1 19124695513806,
   unpack 49 1 432692356899432,
   unpack 48 1 17221942027430,
   unpack 48 1 258494358085631,
   unpack 48 1 30442759911461,
   unpack 48 1 254346765828310,
   unpack 48 1 18751848994013,
   unpack 48 1 266721111686153,
   unpack 48 1 20199836064070,
   unpack 48 1 256555677989201,
   unpack 48 1 26639445438881,
   unpack 48 1 261817642494458,
   unpack 48 1 17970936831445,
   unpack 48 1 262159272150962,
   unpack 48 1 4743468342036,
   unpack 49 1 489688455948996,
   unpack 50 1 189279828845073,
   unpack 49 1 460942507710287]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 55 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 55 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 55 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 55 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 55 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 55 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 55 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 55 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 55 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 55 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 55 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 55 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 55 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 55 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 55 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 55 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 55 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 55 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 55 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 55 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 55 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 55 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 55 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 55 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 55 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 55 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 55 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 55 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 55 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 55 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 55 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 55 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s55

namespace FermionOffset.Pt30s56

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 128 1 270141183460469231731687303715884105728

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 122 1 657481901424020644046800351420619189,
   unpack 116 1 4453272693402537385892437317632121,
   unpack 111 1 2313793639151837278143031920334867,
   unpack 113 1 1143319961558733705048569507110945,
   unpack 104 1 15422270671199082534236571679859,
   unpack 101 1 394679731271386233209488631920,
   unpack 107 1 27679204661613263135267638748346,
   unpack 101 1 2235177233997650276848447150082,
   unpack 95 1 8722604763504774093478027238,
   unpack 94 1 15683313365225917106094072654,
   unpack 105 1 4836158871440288535311696843966,
   unpack 94 1 2098739460813078758142827782,
   unpack 94 1 1146450060196728248412627334,
   unpack 90 1 1191069313651451488886411001,
   unpack 86 1 6817193058094384630688384,
   unpack 103 1 2419983561552664583877763463168,
   unpack 97 1 135846881143907042834249878899,
   unpack 86 1 70623685361725227415987501,
   unpack 89 1 479483753322428416646412473,
   unpack 83 1 7661468581589346207156442,
   unpack 80 1 1062288952880095205795626,
   unpack 101 1 564670742967856033343269741983,
   unpack 92 1 4950269795765883094356125516,
   unpack 90 1 248743727932324801243986378,
   unpack 84 1 18325227838460157864398075,
   unpack 81 1 338500968006898111884177,
   unpack 78 1 43381099667808314080570,
   unpack 76 1 8097134244521409905426,
   unpack 97 1 26199445323249263433250600436,
   unpack 91 1 2175171321319386652276709180,
   unpack 87 1 36906395013609345277106187,
   unpack 83 1 7856413510050223903368561,
   unpack 78 1 241649853565580212466971,
   unpack 75 1 30322802104940993933722,
   unpack 72 1 181787928444802457900,
   unpack 70 1 1114756376733543803262,
   unpack 96 1 17420982583295608432984240992,
   unpack 87 1 18673690700507897601194128,
   unpack 85 1 5720246614576839111007611,
   unpack 75 1 1807862132415689653821,
   unpack 75 1 3902667979684756992595,
   unpack 70 1 93137992953839616004,
   unpack 71 1 374815221546418850098,
   unpack 66 1 71348193130994583443,
   unpack 64 1 343741285514042894,
   unpack 92 1 912019281215101580936412688,
   unpack 86 1 70881072199507719988699812,
   unpack 82 1 1206556477607546694955026,
   unpack 77 1 117607810001666078678471,
   unpack 73 1 7348968079407986823502,
   unpack 70 1 1165437012505623271256,
   unpack 68 1 69008847009735387225,
   unpack 65 1 33416546103518293972,
   unpack 60 1 205070792311355050,
   unpack 60 1 1123850711718062327,
   unpack 91 1 398370455471407125227506074,
   unpack 83 1 1115586573369570137417089,
   unpack 80 1 86211212197518776546336,
   unpack 74 1 2992172849342520168010,
   unpack 71 1 496559313529257872634,
   unpack 65 1 28333547719457296044,
   unpack 66 1 14834373277374477128,
   unpack 62 1 4475770017874254717,
   unpack 60 1 170945043774111341,
   unpack 57 1 118600720248493018,
   unpack 57 1 34462178373385109,
   unpack 87 1 23283029256044061847149448,
   unpack 82 1 4249696572089270555230295,
   unpack 77 1 34754742852306127664140,
   unpack 73 1 7791519288404264022419,
   unpack 67 1 122223520660163726864,
   unpack 65 1 29408533494771939163,
   unpack 63 1 2117510139833864073,
   unpack 61 1 2259037122309047595,
   unpack 55 1 578065566806855,
   unpack 57 1 121892833865629793,
   unpack 53 1 1968047369896491,
   unpack 53 1 7560611036324363,
   unpack 85 1 4016537245919016635465036,
   unpack 81 1 1967401951786081211726684,
   unpack 76 1 7681449780883497211552,
   unpack 72 1 3544392012338431416301,
   unpack 65 1 3839439542332062335,
   unpack 63 1 1205093660016521625,
   unpack 62 1 515444902316422503,
   unpack 58 1 282645885241146065,
   unpack 58 1 61901614930212467,
   unpack 54 1 13717336668052419,
   unpack 53 1 1119054298535667,
   unpack 50 1 1001607302329781,
   unpack 50 1 250262080332298,
   unpack 83 1 1567327420360741752983239,
   unpack 79 1 556673771796055661003923,
   unpack 75 1 5841914659584254304565,
   unpack 70 1 1054509276594282883183,
   unpack 66 1 15886580674421095983,
   unpack 62 1 1009060418847739657,
   unpack 60 1 274146225223573304,
   unpack 59 1 456770911296808331,
   unpack 56 1 14967889196195187,
   unpack 54 1 14933120985950560,
   unpack 51 1 61876792661372,
   unpack 50 1 1024347529868074,
   unpack 45 1 34021373748963,
   unpack 48 1 221920931298736,
   unpack 83 1 1864232518309629724143908,
   unpack 79 1 482324638715334551974718,
   unpack 74 1 2048456310942084014949,
   unpack 70 1 935041214466438893417,
   unpack 65 1 7528605577395376245,
   unpack 61 1 45817805059017179,
   unpack 60 1 266350555509371594,
   unpack 58 1 230477672405065763,
   unpack 56 1 14013823713492021,
   unpack 53 1 6803153343664066,
   unpack 52 1 849060140153343,
   unpack 46 1 62485436488927,
   unpack 48 1 36972013940655,
   unpack 43 1 7617966707101,
   unpack 46 1 16781470040014,
   unpack 83 1 1982170220624038968191736,
   unpack 78 1 268167640169987973641664,
   unpack 73 1 245431848560252439419,
   unpack 69 1 555968271531864106825,
   unpack 62 1 3611629514084283750,
   unpack 61 1 1781067449598492566,
   unpack 58 1 59397000187213233,
   unpack 58 1 223884206881416354,
   unpack 55 1 8751635417464503,
   unpack 53 1 7680641770923930,
   unpack 50 1 74981255886482,
   unpack 49 1 448220882007654,
   unpack 45 1 31273745752151,
   unpack 46 1 66785546793096,
   unpack 43 1 8352804533844,
   unpack 44 1 17035419436273,
   unpack 81 1 91422695228969721758317,
   unpack 77 1 138665250242168861780022,
   unpack 72 1 108285601974797976678,
   unpack 68 1 254816087931330558308,
   unpack 64 1 3616807745356676222,
   unpack 60 1 1043996455084731219,
   unpack 59 1 16618030587290721,
   unpack 57 1 116864456428714799,
   unpack 55 1 5347826546508653,
   unpack 52 1 3724924062103679,
   unpack 51 1 541724052789888,
   unpack 46 1 58297466694164,
   unpack 47 1 34955518326283,
   unpack 40 1 17758062659,
   unpack 44 1 2357257781973,
   unpack 41 1 529668338798,
   unpack 43 1 905160946138,
   unpack 81 1 527786039897745031214135,
   unpack 76 1 67218815160583158766915,
   unpack 71 1 73365362021241635889,
   unpack 67 1 135005545419957847957,
   unpack 63 1 600611660370061796,
   unpack 61 1 1884978004046119362,
   unpack 59 1 124345080233127365,
   unpack 57 1 112990724471906901,
   unpack 54 1 3491168276672444,
   unpack 52 1 3806057193607892,
   unpack 49 1 110649127942667,
   unpack 48 1 222664850910888,
   unpack 41 1 208825460295,
   unpack 45 1 27957922624801,
   unpack 39 1 543882552878,
   unpack 43 1 7101737732119,
   unpack 40 1 184062958395,
   unpack 42 1 3486585789052,
   unpack 82 1 1138317931075567134536790,
   unpack 75 1 28688300451018723572657,
   unpack 71 1 294662472682160137196,
   unpack 66 1 67122696105651609396,
   unpack 63 1 1167380949872071870,
   unpack 60 1 1133122959103945155,
   unpack 59 1 84610423332034118,
   unpack 56 1 66989476755570412,
   unpack 54 1 1265941384010347,
   unpack 51 1 2134795613467740,
   unpack 49 1 32780350406733,
   unpack 45 1 28182079763678,
   unpack 46 1 16646242820800,
   unpack 42 1 3700244784216,
   unpack 43 1 569723393107,
   unpack 41 1 1824849526274,
   unpack 42 1 495402860578,
   unpack 40 1 850355774482,
   unpack 41 1 495617831145,
   unpack 81 1 64855856402029707314918,
   unpack 74 1 15007527368327569790553,
   unpack 70 1 187909814287098100428,
   unpack 66 1 61685533944244420105,
   unpack 62 1 811374122653604431,
   unpack 61 1 1794268355943623691,
   unpack 58 1 67792915528049678,
   unpack 56 1 60857708588709841,
   unpack 53 1 1527715741729870,
   unpack 51 1 1942222350518705,
   unpack 48 1 60255364166465,
   unpack 47 1 121629909356775,
   unpack 41 1 107443144245,
   unpack 44 1 15802631551473,
   unpack 41 1 453457427562,
   unpack 43 1 6805285543671,
   unpack 41 1 543387704462,
   unpack 41 1 2148572529919,
   unpack 39 1 112146674917,
   unpack 40 1 1036419912888,
   unpack 81 1 376044036166030154467548,
   unpack 74 1 14432662756891860310795,
   unpack 69 1 134095516137774442504,
   unpack 65 1 32713975300528304322,
   unpack 62 1 144769808572446714,
   unpack 60 1 1040626121186760965,
   unpack 58 1 24541034837567025,
   unpack 56 1 55590386907351438,
   unpack 54 1 3974546654890400,
   unpack 50 1 1096277211518175,
   unpack 49 1 129248925556739,
   unpack 42 1 4125889061010,
   unpack 45 1 4725993125592,
   unpack 41 1 1917324883773,
   unpack 43 1 1121606920653,
   unpack 41 1 1760998887252,
   unpack 42 1 813549318018,
   unpack 40 1 888831608270,
   unpack 40 1 18906286782,
   unpack 38 1 261189177048,
   unpack 39 1 4117316399,
   unpack 80 1 46207242654328642833235,
   unpack 73 1 7745790799863413578516,
   unpack 68 1 42259599637927913689,
   unpack 65 1 32200965758890053460,
   unpack 62 1 630618941692278574,
   unpack 60 1 1004176995614330703,
   unpack 57 1 21246768827397950,
   unpack 55 1 32879873549272356,
   unpack 52 1 912187002619103,
   unpack 50 1 1016978716649283,
   unpack 47 1 34382951871187,
   unpack 47 1 105663144787467,
   unpack 41 1 201799131500,
   unpack 44 1 14580879696771,
   unpack 41 1 391838237189,
   unpack 42 1 4036199630199,
   unpack 40 1 243554467608,
   unpack 41 1 1799374474805,
   unpack 38 1 353965435,
   unpack 40 1 844819956891,
   unpack 37 1 18046675622,
   unpack 38 1 233045795931,
   unpack 81 1 583173949589326592944227,
   unpack 71 1 2249246207019615325142,
   unpack 69 1 138303751821228772767,
   unpack 64 1 18075980375661242110,
   unpack 62 1 528956896254583407,
   unpack 60 1 897742310353769972,
   unpack 58 1 62912629938082343,
   unpack 55 1 29043603907439302,
   unpack 53 1 1696420073883571,
   unpack 49 1 465360748557128,
   unpack 48 1 58716518076361,
   unpack 42 1 317912550579,
   unpack 45 1 5905421427607,
   unpack 42 1 4133736482985,
   unpack 43 1 1001066026240,
   unpack 42 1 3351317506257,
   unpack 42 1 944997141255,
   unpack 40 1 1032020425327,
   unpack 40 1 96911105460,
   unpack 39 1 442532758779,
   unpack 39 1 79426577741,
   unpack 35 1 27480806353,
   unpack 37 1 5140376843,
   unpack 80 1 94439029499750782809602,
   unpack 73 1 7685996722739141682497,
   unpack 68 1 7629458455534500603,
   unpack 65 1 29041963950976136489,
   unpack 61 1 86903642282453980,
   unpack 60 1 900299857875847644,
   unpack 56 1 4612050410789223,
   unpack 55 1 27812382919219713,
   unpack 50 1 185469165951193,
   unpack 49 1 511433309427806,
   unpack 45 1 33259085328309,
   unpack 46 1 58944469140104,
   unpack 42 1 3674956258239,
   unpack 44 1 15650498188298,
   unpack 42 1 976218387618,
   unpack 43 1 7011090543066,
   unpack 41 1 466868198302,
   unpack 41 1 2196696131677,
   unpack 40 1 191188993343,
   unpack 40 1 996109448343,
   unpack 39 1 103738569197,
   unpack 38 1 262390694495,
   unpack 37 1 14715976824,
   unpack 38 1 234301623917,
   unpack 80 1 229610179535166962510984,
   unpack 74 1 18468785883158439708286,
   unpack 69 1 95372181373201205004,
   unpack 65 1 30268452044637043660,
   unpack 62 1 412195054232140708,
   unpack 59 1 557935601889604473,
   unpack 57 1 18120146919089566,
   unpack 54 1 16938549790551104,
   unpack 52 1 398242603605984,
   unpack 47 1 122833646701179,
   unpack 47 1 21474301020218,
   unpack 43 1 952704283242,
   unpack 44 1 474180723304,
   unpack 42 1 4145127930175,
   unpack 43 1 989350027639,
   unpack 42 1 3679057574438,
   unpack 42 1 782465393548,
   unpack 41 1 1756405754888,
   unpack 41 1 529927273940,
   unpack 39 1 546487722992,
   unpack 39 1 52728912249,
   unpack 36 1 63595520789,
   unpack 33 1 7289811570,
   unpack 38 1 61033937992,
   unpack 35 1 8401993466,
   unpack 80 1 240208381587642466148821,
   unpack 75 1 35310248204227364411496,
   unpack 70 1 88349827088036608895,
   unpack 66 1 60479775326952549115,
   unpack 63 1 1250313960987182351,
   unpack 60 1 943890722141184600,
   unpack 57 1 22082169199032808,
   unpack 55 1 28349640035495952,
   unpack 52 1 797811834593746,
   unpack 49 1 542498245026096,
   unpack 47 1 31417362994850,
   unpack 46 1 54305301457679,
   unpack 44 1 3678991339975,
   unpack 44 1 13860547170716,
   unpack 43 1 1410098578597,
   unpack 43 1 7433405030381,
   unpack 42 1 663994840469,
   unpack 42 1 3746384340012,
   unpack 40 1 109502468115,
   unpack 41 1 1918483057950,
   unpack 37 1 13281692209,
   unpack 40 1 1002943899502,
   unpack 37 1 115956429927,
   unpack 40 1 1028727887689,
   unpack 36 1 64723797789,
   unpack 40 1 1044945145713,
   unpack 80 1 107085801786045041853094,
   unpack 76 1 59897437539320483615695,
   unpack 71 1 46757595117566177467,
   unpack 67 1 130742537399075109127,
   unpack 64 1 2642181192859938631,
   unpack 61 1 2081830858630779026,
   unpack 58 1 23900190292565991,
   unpack 56 1 57107798802565602,
   unpack 54 1 3573676926393235,
   unpack 51 1 2045113327426937,
   unpack 49 1 101882101343182,
   unpack 46 1 68043167983776,
   unpack 44 1 2351412763088,
   unpack 43 1 8560079669283,
   unpack 42 1 133267599545,
   unpack 42 1 4241054247449,
   unpack 43 1 1859232041652,
   unpack 42 1 3830582758841,
   unpack 42 1 853225186297,
   unpack 37 1 115087961591,
   unpack 40 1 122755667237,
   unpack 39 1 65912011357,
   unpack 40 1 1008469301172,
   unpack 41 1 232684525914,
   unpack 41 1 2081191626166,
   unpack 41 1 535909308376,
   unpack 42 1 3922511824648,
   unpack 80 1 54125606221557135521631,
   unpack 77 1 117458948753586592961269,
   unpack 73 1 1860391906455431756718,
   unpack 69 1 457152039209633933332,
   unpack 65 1 485687920021467465,
   unpack 63 1 7810153984810365658,
   unpack 60 1 165194009238099694,
   unpack 57 1 133715927075124335,
   unpack 55 1 368390400172589,
   unpack 53 1 8475107265881367,
   unpack 51 1 517915455620293,
   unpack 49 1 431543875137800,
   unpack 46 1 9196262311139,
   unpack 43 1 8105393700026,
   unpack 38 1 40511343961,
   unpack 41 1 353124767388,
   unpack 42 1 4365628618743,
   unpack 42 1 4258771879179,
   unpack 43 1 1363736089469,
   unpack 41 1 256160689485,
   unpack 42 1 204316532343,
   unpack 43 1 2193805122003,
   unpack 43 1 631322733014,
   unpack 42 1 669665618660,
   unpack 39 1 520977583721,
   unpack 42 1 839824063240,
   unpack 38 1 265469596894,
   unpack 45 1 31937741237946,
   unpack 84 1 182006811600282751515382,
   unpack 79 1 506466147337964020611256,
   unpack 75 1 9417645583360931284443,
   unpack 71 1 1779160321637535948491,
   unpack 67 1 3575917400009894747,
   unpack 65 1 29157809578046455197,
   unpack 62 1 682598749461245972,
   unpack 59 1 547668775430118062,
   unpack 57 1 13069033692008690,
   unpack 55 1 33274770068336506,
   unpack 53 1 1147262068918078,
   unpack 51 1 1798044700868454,
   unpack 49 1 121717979441928,
   unpack 47 1 135138196728641,
   unpack 45 1 8713817937068,
   unpack 45 1 3636351796781,
   unpack 45 1 33492833315261,
   unpack 41 1 270655166413,
   unpack 44 1 816287491619,
   unpack 43 1 7820864500035,
   unpack 42 1 832313838361,
   unpack 44 1 498284778158,
   unpack 43 1 42028065650,
   unpack 42 1 91889473318,
   unpack 45 1 1566909609697,
   unpack 40 1 269484964865,
   unpack 41 1 1774817161126,
   unpack 48 1 56788279570797,
   unpack 49 1 475642211444050,
   unpack 88 1 57465854053735752093730802,
   unpack 81 1 2268587078670472403420462,
   unpack 76 1 2532318394608882708507,
   unpack 72 1 4642318815439297816543,
   unpack 69 1 16733312465726654267,
   unpack 67 1 110903877757405750023,
   unpack 64 1 3459391030401610455,
   unpack 61 1 2116313537799057366,
   unpack 59 1 103636301093585930,
   unpack 57 1 123932335857869344,
   unpack 55 1 1782067347891769,
   unpack 53 1 8910297574069899,
   unpack 52 1 464116554941369,
   unpack 51 1 2192098127023294,
   unpack 51 1 358945628461396,
   unpack 51 1 1897971238341704,
   unpack 51 1 430646438934595,
   unpack 51 1 1950221695111494,
   unpack 51 1 403851597076125,
   unpack 51 1 2011577511411384,
   unpack 51 1 464938897658213,
   unpack 51 1 2026197021289033,
   unpack 51 1 472648120558652,
   unpack 51 1 2008889419743410,
   unpack 51 1 511987986522395,
   unpack 51 1 1974365767462844,
   unpack 51 1 209297843185070,
   unpack 52 1 3965247831378040,
   unpack 53 1 1422177191569219,
   unpack 54 1 17571454890841620]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 56 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 56 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 56 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 56 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 56 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 56 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 56 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 56 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 56 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 56 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 56 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 56 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 56 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 56 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 56 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 56 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 56 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 56 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 56 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 56 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 56 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 56 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 56 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 56 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 56 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 56 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 56 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 56 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 56 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 56 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 56 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 56 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s56

namespace FermionOffset.Pt30s57

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 128 1 270141183460469231731687303715884105728

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 122 1 642971926324669122215287232957099717,
   unpack 116 1 3129171007771757387832702700463204,
   unpack 111 1 2371560950523621658869180006519832,
   unpack 113 1 1405437810595130818611956896187102,
   unpack 104 1 16884451160510132552854140889043,
   unpack 101 1 558963914202997795663839497508,
   unpack 107 1 17862710184658598796701094828486,
   unpack 101 1 2251614392273077777668780375554,
   unpack 93 1 8623535925981870634332982888,
   unpack 94 1 16331804498268330042237915312,
   unpack 105 1 5377159042849317725145877316059,
   unpack 97 1 2752351324993699560732029181,
   unpack 95 1 9157276978016072663535768294,
   unpack 90 1 1093821646444139618344442485,
   unpack 86 1 7036507076980608619919036,
   unpack 102 1 104256197593800907851256651140,
   unpack 97 1 131751579674517214838919412125,
   unpack 86 1 1086513447800031582116250,
   unpack 89 1 467493026846935680767447837,
   unpack 83 1 7386794707950436448344821,
   unpack 80 1 1068381977369993314217533,
   unpack 101 1 525439520814969129271798110739,
   unpack 91 1 2348601411630030976731142190,
   unpack 90 1 265151648995707883310902952,
   unpack 84 1 16574216764786480373263466,
   unpack 81 1 185982934923502274442652,
   unpack 78 1 46121064544329463432501,
   unpack 76 1 11222987823019318956511,
   unpack 97 1 34524378848022374497300015407,
   unpack 91 1 2186548990965538948785966600,
   unpack 87 1 37028858962020093096785140,
   unpack 83 1 7934018798028394447940526,
   unpack 78 1 232421446109333414810615,
   unpack 74 1 17978097922221415238821,
   unpack 72 1 848639813237755949671,
   unpack 70 1 1047741993605520603728,
   unpack 96 1 19496348231636421300539098987,
   unpack 86 1 11344573069899543875135260,
   unpack 85 1 5170902991253980527277914,
   unpack 72 1 599889117027042982339,
   unpack 75 1 8881293178899020838076,
   unpack 69 1 128834206006458250143,
   unpack 70 1 14272187827843900802,
   unpack 67 1 117137672310150496422,
   unpack 64 1 3951178814791780717,
   unpack 91 1 218418823320073229805948718,
   unpack 86 1 76298561378549631586084254,
   unpack 82 1 1180574448576175012577035,
   unpack 76 1 65903369605196810789201,
   unpack 70 1 1145028687805335812011,
   unpack 70 1 911854063845830815628,
   unpack 67 1 8279513059475114203,
   unpack 65 1 33059877161115621929,
   unpack 58 1 257809303752454093,
   unpack 61 1 1785718294159174938,
   unpack 91 1 288394873310102286952911946,
   unpack 83 1 1397840312720205049505922,
   unpack 80 1 38767138168811097750717,
   unpack 74 1 2634438996073459279629,
   unpack 70 1 30484181909132127754,
   unpack 66 1 4502976831374623689,
   unpack 66 1 16277790441205386459,
   unpack 62 1 3789066459945919517,
   unpack 60 1 60229962305507179,
   unpack 57 1 137014913057799980,
   unpack 57 1 28194304263560804,
   unpack 87 1 11573989446858285306282077,
   unpack 82 1 4620360264542897828901122,
   unpack 77 1 19861565797512477516876,
   unpack 73 1 7920180356795296661575,
   unpack 68 1 290587983590740033126,
   unpack 65 1 29761920808996970058,
   unpack 62 1 302424283680168450,
   unpack 61 1 2172362368939100146,
   unpack 57 1 31459734436962146,
   unpack 57 1 130856110772072664,
   unpack 53 1 605517372635691,
   unpack 53 1 7740927725721000,
   unpack 85 1 4855545422052080542912600,
   unpack 81 1 1995296007890229822922242,
   unpack 76 1 11402723855447223991599,
   unpack 72 1 3554330013830585781115,
   unpack 57 1 121498389995834613,
   unpack 64 1 3519468687039193661,
   unpack 62 1 143375945663836462,
   unpack 57 1 138797851917962420,
   unpack 58 1 59754948492307431,
   unpack 54 1 16470663020889280,
   unpack 53 1 652545768614675,
   unpack 50 1 1033598380154927,
   unpack 50 1 278729169694151,
   unpack 82 1 139845804472292317669750,
   unpack 79 1 516941626415206240165710,
   unpack 75 1 4135947948364841043460,
   unpack 71 1 1812224774406254065989,
   unpack 64 1 4539047689570350603,
   unpack 62 1 1044967135768673674,
   unpack 60 1 177406680547696210,
   unpack 59 1 432635277971342603,
   unpack 56 1 12128040221865273,
   unpack 54 1 14396422130574657,
   unpack 52 1 936565741076098,
   unpack 50 1 905246009326343,
   unpack 47 1 31585401242003,
   unpack 47 1 122111698517722,
   unpack 81 1 17576009552705313518333,
   unpack 78 1 272719982997288952749135,
   unpack 74 1 841676471560524282274,
   unpack 70 1 931936461687845584550,
   unpack 63 1 140958552996905759,
   unpack 58 1 21291134257574025,
   unpack 59 1 109136517028053650,
   unpack 58 1 250785661149898111,
   unpack 55 1 1981327449861911,
   unpack 53 1 8369584696326946,
   unpack 51 1 84809047547317,
   unpack 48 1 240865845942779,
   unpack 48 1 50381006052202,
   unpack 44 1 15166921192699,
   unpack 45 1 7723836483324,
   unpack 81 1 44131005828916717376782,
   unpack 78 1 244508612937104333006124,
   unpack 73 1 8000852846260801571,
   unpack 68 1 270166310808725536328,
   unpack 63 1 485749845400683760,
   unpack 59 1 540351410860624898,
   unpack 59 1 135308849804808933,
   unpack 57 1 119156455256564364,
   unpack 55 1 8842232906929198,
   unpack 53 1 7089469520644101,
   unpack 50 1 175738167970408,
   unpack 49 1 451597445586458,
   unpack 43 1 199342503479,
   unpack 46 1 61622030465713,
   unpack 42 1 3554295367836,
   unpack 44 1 14405094089888,
   unpack 81 1 64583870650956526504676,
   unpack 77 1 136393295474494397508938,
   unpack 72 1 648033625190264796787,
   unpack 67 1 131832368822642216767,
   unpack 63 1 1705628451592623608,
   unpack 60 1 1058322391252991726,
   unpack 59 1 32369597380179063,
   unpack 56 1 63434089550029618,
   unpack 55 1 6784635803925088,
   unpack 52 1 3711868624215972,
   unpack 50 1 35099924284748,
   unpack 46 1 63640534751356,
   unpack 47 1 29829006213771,
   unpack 38 1 221293522073,
   unpack 44 1 2774153355453,
   unpack 41 1 322949322921,
   unpack 43 1 1446039170422,
   unpack 81 1 215481765369461115043364,
   unpack 76 1 64349603468533604779586,
   unpack 70 1 92784036464780553644,
   unpack 67 1 129718661363102559066,
   unpack 61 1 129647318591339477,
   unpack 61 1 1957806243352633299,
   unpack 58 1 31789243530086928,
   unpack 56 1 69899064626299882,
   unpack 53 1 501148663887443,
   unpack 52 1 3793915070373435,
   unpack 48 1 41026940033642,
   unpack 48 1 224393056483075,
   unpack 44 1 3928059915436,
   unpack 45 1 27063088880969,
   unpack 40 1 60270947016,
   unpack 42 1 4390885459734,
   unpack 40 1 186017964990,
   unpack 41 1 2175986244836,
   unpack 82 1 1164193994738239875743082,
   unpack 74 1 14703804968225704608158,
   unpack 71 1 535703939102514944569,
   unpack 66 1 55340301823606991330,
   unpack 63 1 1623302150892140114,
   unpack 60 1 1101387164769413868,
   unpack 59 1 130987213261305680,
   unpack 56 1 61712065340365196,
   unpack 54 1 2381481496085124,
   unpack 51 1 2065028194607384,
   unpack 49 1 44777125854763,
   unpack 46 1 57104837728359,
   unpack 46 1 16889924284453,
   unpack 43 1 6714718541090,
   unpack 43 1 1122745595947,
   unpack 41 1 2049194109562,
   unpack 42 1 781977703788,
   unpack 40 1 898584902712,
   unpack 40 1 109113034861,
   unpack 81 1 339789815662554199295317,
   unpack 73 1 7623610813023216410821,
   unpack 70 1 206550030877928629284,
   unpack 65 1 28891340747858526546,
   unpack 63 1 1976600989946067312,
   unpack 60 1 1045732781069190077,
   unpack 58 1 66338893456000182,
   unpack 56 1 55570303797646561,
   unpack 53 1 1621160603150259,
   unpack 51 1 1842946373811331,
   unpack 47 1 8004031027354,
   unpack 47 1 117135692033216,
   unpack 43 1 465144435923,
   unpack 44 1 15415064036420,
   unpack 42 1 880237234745,
   unpack 43 1 6605583382176,
   unpack 41 1 399424988412,
   unpack 41 1 1976354925628,
   unpack 39 1 124830278187,
   unpack 40 1 827714750236,
   unpack 81 1 395032726192930901941003,
   unpack 73 1 9148282522021992387045,
   unpack 68 1 43847793464795819457,
   unpack 65 1 29708309388215248839,
   unpack 62 1 241300829218206779,
   unpack 60 1 973440597917217321,
   unpack 58 1 50249901624970560,
   unpack 55 1 32428093491846453,
   unpack 53 1 93293213944565,
   unpack 50 1 1018594624755769,
   unpack 49 1 134074292568456,
   unpack 44 1 15345711695309,
   unpack 45 1 6074639188003,
   unpack 41 1 1716570935355,
   unpack 43 1 1424298555305,
   unpack 41 1 1832340926927,
   unpack 42 1 1076502618446,
   unpack 40 1 846630132570,
   unpack 40 1 180588707816,
   unpack 38 1 217786351948,
   unpack 39 1 107424430352,
   unpack 80 1 219843436619187407484168,
   unpack 73 1 8162691319890607985131,
   unpack 65 1 2956847193374807532,
   unpack 66 1 55518696508985528241,
   unpack 61 1 77914553310853131,
   unpack 60 1 949175989932912486,
   unpack 57 1 32371556584395141,
   unpack 55 1 30420714212086643,
   unpack 52 1 1092156491565706,
   unpack 50 1 997110913464485,
   unpack 46 1 14087817061439,
   unpack 46 1 63645435150065,
   unpack 43 1 1962684061325,
   unpack 43 1 8495187597878,
   unpack 41 1 252086602452,
   unpack 42 1 3697932482134,
   unpack 40 1 84399055181,
   unpack 40 1 1008014520728,
   unpack 38 1 51390009549,
   unpack 38 1 259875955187,
   unpack 36 1 63119438997,
   unpack 36 1 67110504145,
   unpack 80 1 238053061278189610209250,
   unpack 72 1 4285915830810322778671,
   unpack 68 1 9790560444263455320,
   unpack 65 1 29261575898337279981,
   unpack 62 1 822749762231326629,
   unpack 59 1 538189146860361926,
   unpack 57 1 11860631650638203,
   unpack 55 1 27154744089601563,
   unpack 53 1 2034806153162750,
   unpack 49 1 461982677334772,
   unpack 47 1 3385477313768,
   unpack 44 1 14540501385053,
   unpack 44 1 1370322441802,
   unpack 42 1 3937583205417,
   unpack 43 1 1966487677105,
   unpack 42 1 3312011648116,
   unpack 41 1 196447636791,
   unpack 40 1 864767699205,
   unpack 39 1 3574974236,
   unpack 38 1 235630866008,
   unpack 38 1 550176179,
   unpack 36 1 68528394868,
   unpack 32 1 266375813,
   unpack 79 1 143704436485748019240349,
   unpack 73 1 8165593137626865256917,
   unpack 69 1 105780774341935580616,
   unpack 65 1 28557049107606171200,
   unpack 62 1 1059850760005576553,
   unpack 59 1 497782167957504760,
   unpack 57 1 33763057149757248,
   unpack 54 1 16370630342666413,
   unpack 51 1 261292105392093,
   unpack 49 1 442331768055001,
   unpack 44 1 2895188240721,
   unpack 45 1 34143723789131,
   unpack 42 1 3190701020,
   unpack 44 1 13458041934531,
   unpack 42 1 498459947125,
   unpack 42 1 4286700223756,
   unpack 41 1 353246061513,
   unpack 41 1 1782302096270,
   unpack 40 1 263739652624,
   unpack 39 1 548437126970,
   unpack 38 1 46432827712,
   unpack 38 1 226272767350,
   unpack 38 1 47296384067,
   unpack 38 1 264539690177,
   unpack 79 1 25589188729462494718470,
   unpack 74 1 17556803606285980494563,
   unpack 69 1 2327722845741219138,
   unpack 65 1 29612137091408614757,
   unpack 62 1 803893915948034137,
   unpack 59 1 489869510969956438,
   unpack 56 1 3479979240907746,
   unpack 54 1 15126443570876921,
   unpack 52 1 936968857031231,
   unpack 48 1 230631800386471,
   unpack 47 1 32515034140104,
   unpack 43 1 7715281159113,
   unpack 44 1 2953529602543,
   unpack 41 1 2107480100752,
   unpack 43 1 1795873344588,
   unpack 42 1 3404672834379,
   unpack 42 1 1076661200803,
   unpack 40 1 929662152025,
   unpack 40 1 216960370208,
   unpack 39 1 423514480145,
   unpack 39 1 106006285554,
   unpack 34 1 3493985978,
   unpack 37 1 111575367178,
   unpack 37 1 31502944770,
   unpack 38 1 1013814427,
   unpack 79 1 14786223550762091066079,
   unpack 75 1 33430608301239963017813,
   unpack 71 1 548702641803714318725,
   unpack 66 1 58107285149010746779,
   unpack 62 1 323566385982885442,
   unpack 60 1 903140158230373023,
   unpack 57 1 32260304389384884,
   unpack 54 1 16109753716521829,
   unpack 51 1 97358038714354,
   unpack 49 1 560503276910625,
   unpack 47 1 20057945464398,
   unpack 45 1 28527137584028,
   unpack 44 1 4357066142703,
   unpack 43 1 7362704449872,
   unpack 42 1 483814066805,
   unpack 42 1 4087809447819,
   unpack 42 1 1048534282650,
   unpack 41 1 1955581502351,
   unpack 40 1 203050049811,
   unpack 40 1 949329277934,
   unpack 38 1 12450092295,
   unpack 40 1 907508977717,
   unpack 38 1 68157327902,
   unpack 40 1 919539402816,
   unpack 38 1 22259184386,
   unpack 40 1 1041936110979,
   unpack 80 1 124780957203086664346522,
   unpack 76 1 59438366935526613430501,
   unpack 72 1 1179811436335178373886,
   unpack 67 1 118732292848719543659,
   unpack 64 1 4069725559069083174,
   unpack 61 1 1935650179124411719,
   unpack 58 1 36108451747480479,
   unpack 56 1 54950529757297642,
   unpack 53 1 550729981784894,
   unpack 51 1 1771544139932095,
   unpack 49 1 114588763454044,
   unpack 46 1 57293871439249,
   unpack 43 1 975073929835,
   unpack 41 1 2102171682098,
   unpack 41 1 442991426429,
   unpack 41 1 2022326761122,
   unpack 42 1 822172255155,
   unpack 41 1 2018784727864,
   unpack 41 1 519790999765,
   unpack 38 1 235449227876,
   unpack 39 1 131561030881,
   unpack 38 1 253972392206,
   unpack 38 1 268595636116,
   unpack 39 1 25121319750,
   unpack 40 1 1018001360872,
   unpack 37 1 120357209235,
   unpack 40 1 66318589481,
   unpack 81 1 567194259873412732130473,
   unpack 77 1 115048692512547133185190,
   unpack 72 1 296642116997642739,
   unpack 69 1 446006609827904946465,
   unpack 65 1 3771346301015918975,
   unpack 63 1 6967160416968390447,
   unpack 60 1 167776822048004320,
   unpack 58 1 218333766694121815,
   unpack 55 1 5622512452798463,
   unpack 53 1 7300888061856440,
   unpack 51 1 553652595901240,
   unpack 47 1 121923517714680,
   unpack 42 1 852676374262,
   unpack 44 1 14380346483225,
   unpack 42 1 825183593350,
   unpack 41 1 402124343623,
   unpack 41 1 231052126708,
   unpack 42 1 3740391234020,
   unpack 42 1 135955108697,
   unpack 38 1 215881971795,
   unpack 42 1 375704620053,
   unpack 38 1 10688975283,
   unpack 43 1 1905324710680,
   unpack 40 1 28845742766,
   unpack 37 1 26527800877,
   unpack 41 1 1942372323962,
   unpack 43 1 326888304023,
   unpack 42 1 134926382187,
   unpack 85 1 9571061042500933192200937,
   unpack 78 1 293814807978665819490567,
   unpack 74 1 1501418650063776670063,
   unpack 70 1 1112414129360574293556,
   unpack 67 1 20682588136673903110,
   unpack 64 1 16221994728594051940,
   unpack 62 1 1048112797752998352,
   unpack 59 1 530079170715710148,
   unpack 57 1 34605565015250808,
   unpack 55 1 27566969102743585,
   unpack 53 1 2251006524148749,
   unpack 50 1 918086979734228,
   unpack 48 1 69591151238246,
   unpack 46 1 60502513525262,
   unpack 45 1 2837855288937,
   unpack 43 1 306383099677,
   unpack 44 1 14259801951048,
   unpack 43 1 929689445941,
   unpack 43 1 147833617744,
   unpack 40 1 914909623612,
   unpack 43 1 811782483566,
   unpack 44 1 3505297788286,
   unpack 43 1 1095250439609,
   unpack 43 1 2028746120656,
   unpack 45 1 8546579311594,
   unpack 42 1 1054749053264,
   unpack 41 1 154715889267,
   unpack 46 1 6347511247775,
   unpack 49 1 450763073398371,
   unpack 88 1 61746852602913916381793554,
   unpack 81 1 1861482300649449342537298,
   unpack 76 1 4813428990287801864061,
   unpack 72 1 3995945348280673862129,
   unpack 69 1 92706505468935943880,
   unpack 66 1 57890278589792200523,
   unpack 63 1 461385860623801587,
   unpack 61 1 1812752322862263296,
   unpack 59 1 133829803955535011,
   unpack 56 1 66473763624330981,
   unpack 55 1 7968892475354153,
   unpack 53 1 7812410257149359,
   unpack 52 1 787025777003520,
   unpack 51 1 1856949774114681,
   unpack 50 1 32883978168930,
   unpack 51 1 1707647822392081,
   unpack 50 1 128670299332009,
   unpack 50 1 1108183559018287,
   unpack 50 1 105649835241444,
   unpack 51 1 1714900964460658,
   unpack 50 1 111124486397054,
   unpack 51 1 1702001114967808,
   unpack 50 1 141278693208924,
   unpack 50 1 1115576740015472,
   unpack 50 1 122644416881794,
   unpack 50 1 1044617670240792,
   unpack 50 1 2787508614764,
   unpack 52 1 3552517783892765,
   unpack 52 1 33992585699384,
   unpack 50 1 101045189812852]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 57 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 57 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 57 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 57 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 57 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 57 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 57 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 57 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 57 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 57 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 57 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 57 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 57 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 57 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 57 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 57 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 57 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 57 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 57 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 57 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 57 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 57 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 57 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 57 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 57 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 57 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 57 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 57 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 57 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 57 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 57 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 57 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s57

namespace FermionOffset.Pt30s58

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 134 1 20889035741470030830827987437816582766592

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 129 1 138372718917046165995527170130284473003,
   unpack 123 1 1244754485221468055040539884932967039,
   unpack 118 1 283040048695314656201145676915411186,
   unpack 120 1 323384466052672551493555815828789423,
   unpack 110 1 1233860056388900353591600306926634,
   unpack 107 1 22851769329668617646290035038067,
   unpack 114 1 3171244399900559217385306499510523,
   unpack 108 1 258462564237463366543914100167568,
   unpack 102 1 4942041309925627782149504478414,
   unpack 100 1 1265970625140726155560792657040,
   unpack 112 1 648749891662174762957031234835684,
   unpack 105 1 7070101918846414380592876111724,
   unpack 101 1 67909379268593622209498292111,
   unpack 97 1 120976643000108978709080819087,
   unpack 93 1 1607975117348390919694002628,
   unpack 109 1 140362937888478118816743481481840,
   unpack 103 1 9288926188353804920900100637550,
   unpack 96 1 7054785050365010512818134798,
   unpack 95 1 32792200734952343394507423803,
   unpack 89 1 477873717439691206067565226,
   unpack 86 1 75699190464772521228645056,
   unpack 107 1 14923144390532473112807817895874,
   unpack 97 1 153625841336512382439072734419,
   unpack 96 1 6275942957135550389493900253,
   unpack 90 1 1162593485757033814110962866,
   unpack 88 1 60899221363052279745600363,
   unpack 84 1 1334040251024934421865522,
   unpack 82 1 625663590557758484636928,
   unpack 103 1 450484060745158441271560507890,
   unpack 98 1 257999730541077019999954412107,
   unpack 93 1 195709218118049044124421396,
   unpack 90 1 933588929383715339294286992,
   unpack 84 1 15979544560945428796824580,
   unpack 81 1 1876975701280356381131198,
   unpack 78 1 65128162600419605474261,
   unpack 76 1 73222436980224178270388,
   unpack 102 1 301037316674654057227761846748,
   unpack 93 1 623145996629075142249776611,
   unpack 92 1 954445584711871658692728285,
   unpack 84 1 1424629770327234111879197,
   unpack 81 1 71782513881758090497722,
   unpack 74 1 16258627019968126177918,
   unpack 77 1 36349943166472575549731,
   unpack 73 1 8506915667462631266278,
   unpack 70 1 162646352080455680790,
   unpack 98 1 61223837040486229705679358979,
   unpack 93 1 9327983763577834835224252656,
   unpack 88 1 20522968774939318126987976,
   unpack 83 1 7655670427527736533021422,
   unpack 76 1 73562949455410876566231,
   unpack 75 1 31490278311001166470732,
   unpack 73 1 868196782710348408529,
   unpack 72 1 3790380053731807427448,
   unpack 66 1 64382051498618031569,
   unpack 68 1 224216663248945983161,
   unpack 97 1 5928630105126188831974565321,
   unpack 88 1 32183337859217783308660407,
   unpack 87 1 32603618237168637075329494,
   unpack 81 1 401413649587394409253319,
   unpack 76 1 2326562830509429462162,
   unpack 70 1 1026816308272905759955,
   unpack 72 1 1054797432027982771125,
   unpack 68 1 291265533087064732083,
   unpack 67 1 13932498156360312870,
   unpack 64 1 18191823546997543124,
   unpack 63 1 245830582713794678,
   unpack 93 1 464893588812632526113258465,
   unpack 89 1 501401654599478999794626755,
   unpack 84 1 2860961655605867995366730,
   unpack 79 1 524807588688434878479849,
   unpack 74 1 18860588825033868716135,
   unpack 71 1 1806575215535248714209,
   unpack 69 1 79545782806998362590,
   unpack 68 1 230884103181331818345,
   unpack 65 1 9020439850861985031,
   unpack 64 1 14761914422139291545,
   unpack 61 1 509950443365619684,
   unpack 60 1 869026857961693099,
   unpack 92 1 1123331567439895077628252064,
   unpack 88 1 234204383980012750555620649,
   unpack 83 1 1749206799711241644110233,
   unpack 78 1 277247898704584491494953,
   unpack 68 1 277527723236783738408,
   unpack 70 1 101073627319909371715,
   unpack 69 1 104506867456135842564,
   unpack 65 1 33369276784599328021,
   unpack 64 1 22181056502214484,
   unpack 61 1 2225839664830234586,
   unpack 60 1 158196905981448965,
   unpack 57 1 121242260330548776,
   unpack 56 1 11425039135626257,
   unpack 90 1 162739362739097237029806746,
   unpack 86 1 61516450524458896468891992,
   unpack 82 1 1089603763153469462347392,
   unpack 78 1 232632835572357628671308,
   unpack 71 1 1906996929187013475752,
   unpack 67 1 28723904514154866559,
   unpack 67 1 34696114313969942338,
   unpack 65 1 35186496773450539725,
   unpack 63 1 1909101029077286762,
   unpack 61 1 1979333305788271253,
   unpack 59 1 138409253543572381,
   unpack 57 1 111467160166312013,
   unpack 54 1 3209648292740830,
   unpack 53 1 8067028899897221,
   unpack 88 1 75489423809194207017985442,
   unpack 84 1 18246214967993543895688438,
   unpack 81 1 554847947778326899337304,
   unpack 76 1 65030393883331307251451,
   unpack 66 1 7676248853327876015,
   unpack 64 1 17482914012328969390,
   unpack 66 1 11611049976838942988,
   unpack 64 1 17782114115667659405,
   unpack 62 1 520222687620189146,
   unpack 60 1 986437062564811618,
   unpack 58 1 56102099250060185,
   unpack 55 1 35100483791348757,
   unpack 54 1 1638471843113686,
   unpack 52 1 4120672755402677,
   unpack 51 1 437326503215096,
   unpack 88 1 46038250508011279894114271,
   unpack 84 1 18163936015840365061287796,
   unpack 80 1 223618644519383733194188,
   unpack 73 1 8657289217281729228581,
   unpack 68 1 42186815701890780999,
   unpack 67 1 136114805729197597436,
   unpack 65 1 3326487167199747369,
   unpack 63 1 8895611411057990993,
   unpack 61 1 103203431158048956,
   unpack 59 1 551379865806993235,
   unpack 57 1 32995866296910537,
   unpack 55 1 34254452568932188,
   unpack 51 1 428004584582122,
   unpack 53 1 7047799153888037,
   unpack 48 1 259310542934041,
   unpack 51 1 1747573062574902,
   unpack 88 1 31722816753115800959645049,
   unpack 84 1 16218084282501482815909839,
   unpack 79 1 139534367372566779485893,
   unpack 72 1 4674024540947450536701,
   unpack 68 1 8827501454450244233,
   unpack 67 1 121565307194153032606,
   unpack 66 1 16181916342622440865,
   unpack 62 1 3764237355798117805,
   unpack 61 1 215992984923551330,
   unpack 58 1 252877572532198548,
   unpack 57 1 29650315880214361,
   unpack 50 1 958997299796097,
   unpack 53 1 860480145426452,
   unpack 46 1 57076257023861,
   unpack 51 1 468608875417394,
   unpack 49 1 99929030362384,
   unpack 50 1 252067280481086,
   unpack 87 1 28139656279439461689488615,
   unpack 82 1 4432468465459880564859317,
   unpack 77 1 14796735651313808012600,
   unpack 73 1 7333362776680997177685,
   unpack 68 1 30925608649316406649,
   unpack 67 1 136486644695609967354,
   unpack 65 1 7809499940234110011,
   unpack 63 1 7267661135021314843,
   unpack 60 1 68385767258830946,
   unpack 58 1 268864388583144023,
   unpack 55 1 285434628532496,
   unpack 54 1 14626121990149665,
   unpack 50 1 77692765379546,
   unpack 51 1 1902188514826140,
   unpack 47 1 9090617644938,
   unpack 49 1 458469911419898,
   unpack 45 1 536351308706,
   unpack 48 1 240974987815821,
   unpack 88 1 76017861782441497128818751,
   unpack 75 1 2925116870906519527711,
   unpack 77 1 33067225520452023592893,
   unpack 71 1 2112524322832754349929,
   unpack 69 1 56871430748806181782,
   unpack 67 1 115516146109697506449,
   unpack 65 1 7055603941736365153,
   unpack 62 1 4149274084370599169,
   unpack 60 1 79811546918543629,
   unpack 58 1 226675073565455877,
   unpack 55 1 844597337911990,
   unpack 53 1 6810337284106902,
   unpack 52 1 883903687704527,
   unpack 50 1 1030593091331300,
   unpack 49 1 40840247887280,
   unpack 48 1 225535597148424,
   unpack 48 1 48856169349548,
   unpack 47 1 106910470277123,
   unpack 46 1 15103805574927,
   unpack 86 1 13137725530435369917576196,
   unpack 81 1 1874650317963228163682331,
   unpack 74 1 376717345241453115039,
   unpack 72 1 4106971697870725606308,
   unpack 68 1 18844408267349444653,
   unpack 67 1 121367179014904452639,
   unpack 64 1 3399101938624427803,
   unpack 62 1 4110076151772658007,
   unpack 60 1 246677750589200681,
   unpack 57 1 140106567180143837,
   unpack 55 1 8678132756902940,
   unpack 53 1 7588044833662200,
   unpack 50 1 186734219493725,
   unpack 51 1 1709398359257175,
   unpack 49 1 80819204025743,
   unpack 49 1 443905702178209,
   unpack 47 1 13527391921583,
   unpack 48 1 221763429390263,
   unpack 45 1 499909303080,
   unpack 45 1 28209741651968,
   unpack 87 1 24635379538100632139533674,
   unpack 81 1 2122018301818854084816365,
   unpack 72 1 3683618528092379518080,
   unpack 72 1 3910570009462327829519,
   unpack 68 1 17110877347820791817,
   unpack 66 1 70163508198399467525,
   unpack 64 1 2717801189994511284,
   unpack 61 1 2048228926389219084,
   unpack 60 1 236425380185511099,
   unpack 56 1 65155330781863411,
   unpack 55 1 7218872459842519,
   unpack 47 1 7402494058941,
   unpack 51 1 210004330342652,
   unpack 48 1 216336382247989,
   unpack 49 1 33704905719404,
   unpack 47 1 108956635742919,
   unpack 48 1 69962612253504,
   unpack 46 1 53357283963005,
   unpack 46 1 7792028544816,
   unpack 44 1 14320421387307,
   unpack 45 1 5614818377856,
   unpack 85 1 8843094249773439226069546,
   unpack 79 1 564244882890825135300984,
   unpack 74 1 1962432764010966731961,
   unpack 72 1 3624068727988497226337,
   unpack 68 1 48257717042513880594,
   unpack 66 1 66782373920286601400,
   unpack 63 1 797945358530436667,
   unpack 61 1 2240973568196316541,
   unpack 59 1 102936696282518027,
   unpack 56 1 67885921850463265,
   unpack 54 1 3744186328007897,
   unpack 51 1 2044569976107611,
   unpack 49 1 46164631945587,
   unpack 50 1 851732736436601,
   unpack 48 1 57207754433591,
   unpack 48 1 214679793123817,
   unpack 45 1 3876233326507,
   unpack 46 1 65146163664154,
   unpack 38 1 26656889430,
   unpack 42 1 3511655472661,
   unpack 42 1 3699332337233,
   unpack 44 1 13396911263837,
   unpack 87 1 32070091969938768548686500,
   unpack 78 1 6963372346888947248295,
   unpack 76 1 12674652521531170810411,
   unpack 71 1 1900175593002392586211,
   unpack 68 1 13382385226534359673,
   unpack 66 1 55381737820078231108,
   unpack 63 1 238660739124521706,
   unpack 61 1 1785227860758986614,
   unpack 59 1 94774576572644018,
   unpack 55 1 34313487825448567,
   unpack 53 1 299386077850237,
   unpack 52 1 3412561964002811,
   unpack 50 1 169488878655334,
   unpack 49 1 526175898934378,
   unpack 49 1 81670561959933,
   unpack 48 1 214428005385668,
   unpack 47 1 14278184009459,
   unpack 43 1 8677282096320,
   unpack 46 1 17549794031558,
   unpack 44 1 4002053457651,
   unpack 44 1 3892958836500,
   unpack 41 1 2063266950110,
   unpack 43 1 1218130701453,
   unpack 84 1 2048660596338954764891597,
   unpack 80 1 956943644956111592565480,
   unpack 76 1 14301258982149503957257,
   unpack 71 1 2349842929314513549716,
   unpack 68 1 57239521524139204039,
   unpack 66 1 56162856401841379798,
   unpack 63 1 1434300849845509380,
   unpack 61 1 1818694294657770553,
   unpack 58 1 22685644020599091,
   unpack 55 1 30704248210940152,
   unpack 53 1 917106223583863,
   unpack 51 1 1711584094458753,
   unpack 50 1 186947830794546,
   unpack 50 1 980176987316888,
   unpack 49 1 88364304508343,
   unpack 49 1 446257747256832,
   unpack 47 1 23025247994828,
   unpack 47 1 118406952929792,
   unpack 45 1 7164307068097,
   unpack 45 1 28121553653007,
   unpack 43 1 6761275284832,
   unpack 43 1 1148378008492,
   unpack 44 1 13358061143080,
   unpack 44 1 15002886871129,
   unpack 87 1 32091575914773334179837955,
   unpack 81 1 2299566543007525832300301,
   unpack 76 1 5759636798886823005303,
   unpack 71 1 2157826514287697224158,
   unpack 68 1 35321471032146811157,
   unpack 66 1 56702335226817531786,
   unpack 63 1 2173508128923044624,
   unpack 60 1 1000207510329335710,
   unpack 58 1 18259900597158013,
   unpack 55 1 27386027104280035,
   unpack 53 1 633549737350424,
   unpack 50 1 970850379040857,
   unpack 50 1 180998717496328,
   unpack 48 1 234067387864117,
   unpack 49 1 51787659836066,
   unpack 47 1 137555695299860,
   unpack 47 1 3478497526287,
   unpack 46 1 53454294189670,
   unpack 46 1 10196124427636,
   unpack 45 1 26392791989242,
   unpack 45 1 2408034276685,
   unpack 44 1 16472326192122,
   unpack 44 1 3999917423641,
   unpack 43 1 216408260498,
   unpack 43 1 1732596242044,
   unpack 86 1 8985771055613517304708635,
   unpack 82 1 3892987175801210944798337,
   unpack 77 1 11490132626660652115882,
   unpack 72 1 3654041649022144263947,
   unpack 69 1 143631865482589636869,
   unpack 66 1 69157227617456671909,
   unpack 63 1 1141568458013822526,
   unpack 61 1 1836637991987173068,
   unpack 58 1 32758989135936802,
   unpack 56 1 64574091093194603,
   unpack 53 1 237635996162924,
   unpack 47 1 139968908222337,
   unpack 50 1 264520844363824,
   unpack 48 1 279096875319874,
   unpack 48 1 44305391424139,
   unpack 48 1 224605728584243,
   unpack 47 1 14449835280883,
   unpack 47 1 124075606480809,
   unpack 46 1 14503234040158,
   unpack 46 1 59867437157163,
   unpack 46 1 13260425136879,
   unpack 46 1 65589571935799,
   unpack 46 1 16252446447106,
   unpack 46 1 64516463491278,
   unpack 47 1 33325345442914,
   unpack 46 1 55134579763466,
   unpack 87 1 3859271446816794222043711,
   unpack 82 1 4325983323166113040410477,
   unpack 78 1 33121782798245004281103,
   unpack 73 1 8322741078044980649778,
   unpack 70 1 194555900203949304018,
   unpack 67 1 144393320190522555427,
   unpack 64 1 951842927830780587,
   unpack 62 1 3646959852375129144,
   unpack 60 1 238448171221448467,
   unpack 57 1 136531103627914858,
   unpack 54 1 2947375698979380,
   unpack 52 1 4327204413594823,
   unpack 48 1 47078819864990,
   unpack 46 1 63910380770045,
   unpack 48 1 54444630131225,
   unpack 44 1 16605959871973,
   unpack 47 1 10176573328571,
   unpack 47 1 112850217635238,
   unpack 47 1 30414623627024,
   unpack 44 1 4085948732900,
   unpack 45 1 7570714201142,
   unpack 45 1 31425156417409,
   unpack 42 1 3901902514951,
   unpack 45 1 2732098648724,
   unpack 46 1 55523909165343,
   unpack 46 1 59359736858040,
   unpack 47 1 10190910608565,
   unpack 88 1 59249068273363111477184484,
   unpack 83 1 9078918843020758370289858,
   unpack 79 1 108130997831630447746235,
   unpack 75 1 31018810857556468727089,
   unpack 72 1 1092400917841519653455,
   unpack 69 1 483636572732039584919,
   unpack 66 1 8977695788925122739,
   unpack 63 1 8885992447456319905,
   unpack 61 1 283873628489372121,
   unpack 59 1 463470906321904935,
   unpack 56 1 11194159691764213,
   unpack 51 1 1718007489959977,
   unpack 51 1 408377900108818,
   unpack 51 1 1723677383059770,
   unpack 48 1 15575448205360,
   unpack 46 1 3013641455852,
   unpack 47 1 127999805060700,
   unpack 47 1 128670478641728,
   unpack 46 1 8072806858700,
   unpack 47 1 115508653037233,
   unpack 45 1 981048415831,
   unpack 45 1 33049312985306,
   unpack 42 1 1071572188042,
   unpack 45 1 28458925450530,
   unpack 45 1 31321148193063,
   unpack 46 1 63287976964830,
   unpack 47 1 15247382349656,
   unpack 50 1 173970816311908,
   unpack 91 1 130829860888214515117426296,
   unpack 85 1 34013989166437543284934769,
   unpack 80 1 46445462727957481374453,
   unpack 77 1 118753711558816414597657,
   unpack 73 1 193880356684975882012,
   unpack 70 1 1105310485630526697790,
   unpack 68 1 66675193643389025407,
   unpack 65 1 32884645244869108300,
   unpack 63 1 2189612652655782188,
   unpack 61 1 1760536179944053313,
   unpack 58 1 45907288847548561,
   unpack 56 1 56286018385609129,
   unpack 53 1 1450840403025838,
   unpack 53 1 7860124533450874,
   unpack 52 1 969291392300400,
   unpack 49 1 513127723053406,
   unpack 50 1 1107694501093142,
   unpack 46 1 65319701649198,
   unpack 45 1 3858613400813,
   unpack 47 1 106578365680996,
   unpack 47 1 129529986378790,
   unpack 48 1 250292416290547,
   unpack 47 1 19259629046678,
   unpack 47 1 108436934815580,
   unpack 49 1 73843884872450,
   unpack 50 1 209657827699848,
   unpack 50 1 1124083237411441,
   unpack 52 1 688160551726736,
   unpack 53 1 6908101705232124,
   unpack 94 1 2156589495825846290493174240,
   unpack 87 1 135944558942653650924842670,
   unpack 82 1 143521062608519354161605,
   unpack 79 1 491748329180124007056812,
   unpack 75 1 4282054013654321702470,
   unpack 72 1 3778795755573794067126,
   unpack 69 1 40472864426115790864,
   unpack 67 1 120602300592564408605,
   unpack 64 1 22742762808307481,
   unpack 63 1 7199098938807505055,
   unpack 60 1 4242923004123211,
   unpack 59 1 518895429401112015,
   unpack 58 1 64019776349075490,
   unpack 57 1 124922872797587741,
   unpack 57 1 27682429723965637,
   unpack 57 1 114854647381973358,
   unpack 57 1 35599417171341146,
   unpack 56 1 69005786676506585,
   unpack 56 1 2280872180494186,
   unpack 56 1 71310339212017109,
   unpack 56 1 2404998302183212,
   unpack 56 1 68199914130734494,
   unpack 56 1 4470877055431404,
   unpack 56 1 67965295070355988,
   unpack 56 1 4045267463627754,
   unpack 56 1 65520961455795348,
   unpack 57 1 32810493560066919,
   unpack 57 1 131354821825233798,
   unpack 57 1 7456867542507889,
   unpack 57 1 141681156049024335]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 58 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 58 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 58 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 58 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 58 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 58 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 58 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 58 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 58 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 58 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 58 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 58 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 58 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 58 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 58 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 58 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 58 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 58 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 58 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 58 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 58 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 58 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 58 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 58 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 58 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 58 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 58 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 58 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 58 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 58 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 58 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 58 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s58

namespace FermionOffset.Pt30s59

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 131 1 2361129467683753853853498429727072845824

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 126 1 20743087507804129560986041084130902669,
   unpack 119 1 76500551525433540149525681697436709,
   unpack 114 1 18325687317392812715512068753892577,
   unpack 116 1 4879618972030062233227433637782929,
   unpack 109 1 510625872566694980301846533560151,
   unpack 102 1 828156272079564364802192651181,
   unpack 111 1 86073494178865412784922228078386,
   unpack 105 1 37164571171065106062957684945781,
   unpack 100 1 1089007985580504135305590144000,
   unpack 98 1 258670069017673527522690044944,
   unpack 109 1 157518854635523290213604966727698,
   unpack 99 1 131565505423337057621511205094,
   unpack 97 1 7354172257341036571822388613,
   unpack 93 1 8995133785299495649555008356,
   unpack 90 1 81410484677324573004736059,
   unpack 106 1 17572730486367189864057586472093,
   unpack 100 1 1093859081266651574755554322747,
   unpack 92 1 141445209784026464664653360,
   unpack 92 1 4209718061545852182296122516,
   unpack 85 1 38115056065006121513951290,
   unpack 84 1 16437171996844700476263787,
   unpack 103 1 291740983501784960774512933427,
   unpack 95 1 38764459360794819643407036249,
   unpack 92 1 125754662684142094419497123,
   unpack 87 1 144294376921813843556341116,
   unpack 85 1 8374266452056519253227747,
   unpack 80 1 84087957856137133008043,
   unpack 79 1 149939071254978413215541,
   unpack 100 1 108887625208697672570202039101,
   unpack 94 1 17605409393071680301900635547,
   unpack 90 1 164456569716441139953824784,
   unpack 86 1 72939506074675468185436457,
   unpack 79 1 576459603832424587993739,
   unpack 78 1 262052023864945773968702,
   unpack 75 1 6407655109985204316595,
   unpack 73 1 7861712399885333093096,
   unpack 98 1 49252991190484653091064133530,
   unpack 90 1 1169172949320118840952974245,
   unpack 88 1 49750834357558420316327974,
   unpack 81 1 2163374303441133847686307,
   unpack 78 1 49792720870151088427023,
   unpack 74 1 17555318808712105177448,
   unpack 73 1 2107496487965779656894,
   unpack 70 1 885899591143787476023,
   unpack 66 1 6467979086823659383,
   unpack 95 1 6408843373174973541777229401,
   unpack 90 1 1032998858915734764138953835,
   unpack 84 1 1047226798765194380206939,
   unpack 80 1 1175360087674892597348273,
   unpack 74 1 15327031199688133828357,
   unpack 72 1 4613886287495318413484,
   unpack 69 1 117909096352418032095,
   unpack 69 1 455091037171320156871,
   unpack 64 1 16258306937475160119,
   unpack 64 1 16064212219999405175,
   unpack 94 1 1154860429066275436242877454,
   unpack 83 1 7930554558377758097944711,
   unpack 83 1 1018416097149813559439398,
   unpack 78 1 58519044099732858701934,
   unpack 74 1 1364368559211048702669,
   unpack 70 1 213778383700650988832,
   unpack 69 1 91994616848404187789,
   unpack 63 1 8623137688867126507,
   unpack 64 1 3069986458702383176,
   unpack 59 1 127422505213262982,
   unpack 60 1 159603189502462632,
   unpack 92 1 1104266372755803382209191295,
   unpack 86 1 71331033836352143919689111,
   unpack 77 1 12599176964746861683423,
   unpack 77 1 131550282083121752168074,
   unpack 73 1 7684023575943749844947,
   unpack 69 1 561998847048446419923,
   unpack 65 1 29505769547515034348,
   unpack 65 1 33335351169843113341,
   unpack 59 1 482696093666596945,
   unpack 61 1 1950537639146968556,
   unpack 56 1 10037832151493132,
   unpack 57 1 119390863282702963,
   unpack 90 1 22902789796763313716320742,
   unpack 83 1 8008225634838923178711110,
   unpack 79 1 20308855011592992836879,
   unpack 69 1 526841075522396335434,
   unpack 70 1 104801008787887642805,
   unpack 68 1 54984875221148497672,
   unpack 66 1 11990647565290972540,
   unpack 61 1 318057811519534967,
   unpack 61 1 190877775771040724,
   unpack 57 1 140843657376284594,
   unpack 57 1 24546720750190157,
   unpack 54 1 13660582153361022,
   unpack 53 1 1379132640276785,
   unpack 88 1 73585723576516610991103515,
   unpack 82 1 4771034297572309345840544,
   unpack 78 1 74226490006826400780322,
   unpack 74 1 16559091591510986834301,
   unpack 70 1 894196970069538898103,
   unpack 65 1 36420963547145949783,
   unpack 61 1 511397248558061861,
   unpack 61 1 2253427948498968074,
   unpack 58 1 39680925191414906,
   unpack 57 1 114327157940764812,
   unpack 54 1 1439931376837379,
   unpack 53 1 8339225151268805,
   unpack 51 1 380461903271910,
   unpack 50 1 1096111823897811,
   unpack 86 1 8009715898842256955964271,
   unpack 82 1 3764282284609467304273273,
   unpack 76 1 17279684105247325960971,
   unpack 72 1 4142820720602378536295,
   unpack 68 1 50574349451321268712,
   unpack 65 1 7185878244546936534,
   unpack 64 1 4559381638619920659,
   unpack 59 1 489337851756486628,
   unpack 59 1 62391742729289292,
   unpack 55 1 33351675783643507,
   unpack 55 1 8558522756685888,
   unpack 51 1 2165842549875381,
   unpack 51 1 312070637769000,
   unpack 47 1 139093457719019,
   unpack 48 1 52293481690033,
   unpack 85 1 8882281422647725861732321,
   unpack 81 1 1888865201932828056047213,
   unpack 75 1 1617047811194337757528,
   unpack 70 1 153733457017067392333,
   unpack 67 1 26315322820644575189,
   unpack 64 1 14327563617613244168,
   unpack 62 1 456984697292613584,
   unpack 60 1 966490744158077095,
   unpack 57 1 21258631680690576,
   unpack 56 1 64372223418691049,
   unpack 50 1 991384517123798,
   unpack 52 1 3519773447767133,
   unpack 47 1 33961281983726,
   unpack 49 1 454980860953115,
   unpack 43 1 1291721185710,
   unpack 47 1 114561393281015,
   unpack 86 1 7880895381796051760931306,
   unpack 79 1 499272243239497337843073,
   unpack 75 1 6558471341794208342832,
   unpack 64 1 15554602723634124421,
   unpack 66 1 4447666816932129454,
   unpack 62 1 4594718880319656476,
   unpack 63 1 2259124685451491241,
   unpack 58 1 264827001425533191,
   unpack 58 1 51916746783988319,
   unpack 54 1 16312245918904087,
   unpack 53 1 1580019334481896,
   unpack 49 1 487654663421855,
   unpack 49 1 9807188527558,
   unpack 46 1 69187264949103,
   unpack 47 1 29230855075372,
   unpack 45 1 7301670807005,
   unpack 45 1 470006868022,
   unpack 85 1 6026520463952766612385154,
   unpack 77 1 134929318858197560923243,
   unpack 73 1 1186866560452310682207,
   unpack 70 1 987329735907573324405,
   unpack 65 1 27921049693553061382,
   unpack 64 1 15667815567548527297,
   unpack 61 1 557930374519012309,
   unpack 59 1 499167495747550100,
   unpack 57 1 34240040402552180,
   unpack 55 1 30126058880511185,
   unpack 52 1 335225036352025,
   unpack 50 1 1067713220904919,
   unpack 48 1 39140823352070,
   unpack 47 1 131340768186668,
   unpack 45 1 7892655982887,
   unpack 45 1 30028615475493,
   unpack 43 1 2120002203142,
   unpack 44 1 14877806159221,
   unpack 85 1 5373481172217639631068512,
   unpack 77 1 120661671588364486928779,
   unpack 72 1 287924459111423175034,
   unpack 65 1 29464039576103654028,
   unpack 67 1 36640453731758213945,
   unpack 62 1 4463280377055036078,
   unpack 62 1 989204843679396436,
   unpack 58 1 271014523729189747,
   unpack 57 1 15839368370762180,
   unpack 54 1 15282800657987808,
   unpack 53 1 2098537010710921,
   unpack 49 1 471231732204143,
   unpack 48 1 2869522252261,
   unpack 46 1 58038880582015,
   unpack 46 1 9438286790096,
   unpack 44 1 15937207408766,
   unpack 44 1 2801659771660,
   unpack 42 1 3658964249074,
   unpack 41 1 40050051508,
   unpack 80 1 143587671694410769440502,
   unpack 76 1 63713979633229725591429,
   unpack 70 1 109226488949714975386,
   unpack 67 1 118217681602201164176,
   unpack 65 1 1203671186364914978,
   unpack 62 1 4274719186752579256,
   unpack 60 1 200624270526825203,
   unpack 57 1 141693594606827907,
   unpack 54 1 1585099240264434,
   unpack 50 1 1029980015116163,
   unpack 51 1 1772183334010557,
   unpack 41 1 315168265116,
   unpack 45 1 6170322647275,
   unpack 46 1 64221639337123,
   unpack 44 1 958045139419,
   unpack 43 1 7769838299729,
   unpack 42 1 280556072415,
   unpack 43 1 8340822218730,
   unpack 42 1 702393066692,
   unpack 38 1 273873784973,
   unpack 84 1 1437755082368460615198734,
   unpack 74 1 18403747055680737993940,
   unpack 68 1 58294310279680570678,
   unpack 68 1 293702130098307817820,
   unpack 66 1 18244202393276460430,
   unpack 63 1 7348509301043361767,
   unpack 61 1 313164625710305535,
   unpack 58 1 240051744592360905,
   unpack 56 1 1640298887196180,
   unpack 53 1 7504642313524117,
   unpack 52 1 1081251333729188,
   unpack 47 1 136256436924112,
   unpack 48 1 68121997952657,
   unpack 45 1 29199682942996,
   unpack 45 1 1689321140958,
   unpack 44 1 14531885247138,
   unpack 42 1 549415862685,
   unpack 41 1 1827631170120,
   unpack 42 1 1072982956980,
   unpack 37 1 130987515695,
   unpack 39 1 77837984752,
   unpack 81 1 391147882860588327077022,
   unpack 75 1 30953777779025892833404,
   unpack 69 1 35548510655700499704,
   unpack 68 1 285590955203579123262,
   unpack 65 1 8349728641205999871,
   unpack 63 1 6931297899255436016,
   unpack 59 1 25214398552038724,
   unpack 58 1 230157406333506413,
   unpack 56 1 17095030732543833,
   unpack 53 1 8719280359957908,
   unpack 51 1 356775726347377,
   unpack 49 1 486148321441672,
   unpack 47 1 32214076138207,
   unpack 45 1 32168087891178,
   unpack 44 1 2045244332809,
   unpack 43 1 7791309942583,
   unpack 40 1 54716645335,
   unpack 41 1 1894426243184,
   unpack 39 1 29488050886,
   unpack 39 1 535354379969,
   unpack 39 1 94319797829,
   unpack 40 1 882385531480,
   unpack 83 1 1891249157966980092705288,
   unpack 73 1 7970415842828689010723,
   unpack 72 1 1053308272923732453684,
   unpack 68 1 241813863184884825650,
   unpack 65 1 1994202120352059742,
   unpack 63 1 7230191494236480763,
   unpack 60 1 88890354608969221,
   unpack 57 1 133687502420463941,
   unpack 55 1 1102704532958347,
   unpack 52 1 4090218183561380,
   unpack 50 1 170129935468760,
   unpack 42 1 4223922518002,
   unpack 47 1 30391655923392,
   unpack 45 1 27388476035900,
   unpack 45 1 4934048000860,
   unpack 44 1 14568331555853,
   unpack 41 1 44864682046,
   unpack 41 1 1767252797296,
   unpack 40 1 102390663708,
   unpack 38 1 25551021617,
   unpack 41 1 1861129022216,
   unpack 39 1 434888532579,
   unpack 41 1 540716794122,
   unpack 81 1 263225449284438415484361,
   unpack 74 1 17391320459937808300238,
   unpack 72 1 1013592284824482148949,
   unpack 68 1 268372353215501551534,
   unpack 65 1 4206174311079858383,
   unpack 62 1 4554041369507278825,
   unpack 60 1 202559257628883943,
   unpack 57 1 128141479787730010,
   unpack 55 1 8582439651052065,
   unpack 52 1 4183860166513569,
   unpack 49 1 74583987491849,
   unpack 44 1 14172498010963,
   unpack 46 1 16496765938220,
   unpack 45 1 34200236552329,
   unpack 45 1 7110794901415,
   unpack 44 1 16046559639095,
   unpack 42 1 1016175964032,
   unpack 42 1 4383455393505,
   unpack 41 1 166823238787,
   unpack 35 1 32999155846,
   unpack 41 1 540876902294,
   unpack 41 1 499490778250,
   unpack 40 1 976748089139,
   unpack 40 1 940906990944,
   unpack 82 1 416008597445475898045624,
   unpack 76 1 72232388067263565339879,
   unpack 72 1 503918545857618269277,
   unpack 68 1 285355375128888241749,
   unpack 65 1 1013608665691285097,
   unpack 61 1 2215510502555051846,
   unpack 60 1 269983111958614271,
   unpack 57 1 111343450558112281,
   unpack 55 1 7780830600657571,
   unpack 51 1 2073777360292334,
   unpack 50 1 168277519868531,
   unpack 46 1 57289026253142,
   unpack 47 1 34751094413987,
   unpack 43 1 769436534415,
   unpack 45 1 8115228063029,
   unpack 43 1 8418347993279,
   unpack 43 1 1919307886368,
   unpack 43 1 6749527826730,
   unpack 42 1 1083459548196,
   unpack 40 1 931335012407,
   unpack 43 1 1847299066551,
   unpack 39 1 427414038968,
   unpack 40 1 241187446279,
   unpack 38 1 219136566767,
   unpack 38 1 247717341210,
   unpack 83 1 278498718295242942292099,
   unpack 78 1 243863716376896739671986,
   unpack 73 1 161937999843176897389,
   unpack 69 1 485819219273231298841,
   unpack 66 1 16665803161512034010,
   unpack 63 1 7793471644932731311,
   unpack 61 1 318713279512664659,
   unpack 57 1 136306029519295040,
   unpack 54 1 1876529034530744,
   unpack 53 1 6850334697203002,
   unpack 51 1 561976296101222,
   unpack 48 1 41619971942747,
   unpack 45 1 8094333846683,
   unpack 46 1 62870161612564,
   unpack 44 1 15301971317856,
   unpack 44 1 15421708113297,
   unpack 41 1 168025493193,
   unpack 42 1 496854575590,
   unpack 43 1 2063069268545,
   unpack 41 1 2119884598985,
   unpack 41 1 1853142535018,
   unpack 41 1 1818703909627,
   unpack 35 1 32031103782,
   unpack 41 1 1890964304379,
   unpack 42 1 122434208553,
   unpack 42 1 816128605758,
   unpack 83 1 1457133777317917713245483,
   unpack 79 1 496190941888444003262013,
   unpack 74 1 40495073456295286994,
   unpack 71 1 1784400605208005913408,
   unpack 67 1 10053142485631295906,
   unpack 64 1 16443886033334887408,
   unpack 62 1 1003874215325799116,
   unpack 59 1 468610085850377210,
   unpack 56 1 9591538563377654,
   unpack 54 1 14303953486239371,
   unpack 49 1 91586617202924,
   unpack 50 1 907425834593743,
   unpack 46 1 56400413338180,
   unpack 44 1 4305397789943,
   unpack 46 1 17576260495540,
   unpack 44 1 4390127828860,
   unpack 42 1 4243652182304,
   unpack 42 1 3816694238805,
   unpack 43 1 2159755841832,
   unpack 42 1 3873809263186,
   unpack 41 1 2157956463875,
   unpack 41 1 395686747746,
   unpack 37 1 127924390038,
   unpack 43 1 6747612356034,
   unpack 43 1 6934544689180,
   unpack 39 1 53512323743,
   unpack 43 1 2102960894380,
   unpack 84 1 4076133908924050613127789,
   unpack 79 1 474637604867210006198180,
   unpack 74 1 1802388771334779795043,
   unpack 71 1 2307600142685367731933,
   unpack 68 1 16602264985904445994,
   unpack 66 1 55480443858292443852,
   unpack 63 1 1347137558347583921,
   unpack 60 1 1037183497684279427,
   unpack 58 1 52912267962409189,
   unpack 52 1 411815232218422,
   unpack 53 1 1484964830187496,
   unpack 51 1 1725143338222131,
   unpack 47 1 15061238597062,
   unpack 46 1 53077494543066,
   unpack 47 1 24887247308149,
   unpack 44 1 4080002580017,
   unpack 43 1 7937464427304,
   unpack 43 1 7861058840234,
   unpack 45 1 6965748845732,
   unpack 44 1 15003207060615,
   unpack 43 1 914508065900,
   unpack 44 1 14468614508945,
   unpack 45 1 8763697806066,
   unpack 41 1 1710833809147,
   unpack 43 1 8771011595869,
   unpack 44 1 13283647528061,
   unpack 47 1 7032307887294,
   unpack 48 1 47526587678211,
   unpack 79 1 33371392704516376184732,
   unpack 76 1 75509329439088681435927,
   unpack 74 1 431158297928252394420,
   unpack 72 1 4165193541839362822848,
   unpack 69 1 16677965428401126885,
   unpack 66 1 66862015059163264836,
   unpack 63 1 1600066207996180883,
   unpack 61 1 2156422136632613556,
   unpack 60 1 265955867961807651,
   unpack 56 1 60806631892195981,
   unpack 53 1 8604870665626011,
   unpack 53 1 8101854768051356,
   unpack 52 1 971711129585326,
   unpack 50 1 129913118449011,
   unpack 47 1 136050789098548,
   unpack 48 1 222045986158718,
   unpack 48 1 65975630806577,
   unpack 47 1 135570004550309,
   unpack 47 1 137305664734136,
   unpack 45 1 499860286889,
   unpack 49 1 122994907664551,
   unpack 46 1 69713965953732,
   unpack 48 1 249560470373391,
   unpack 48 1 233277851277881,
   unpack 47 1 27518961979210,
   unpack 47 1 17215088528796,
   unpack 50 1 97828329393367,
   unpack 51 1 421638805096543,
   unpack 53 1 1985088966150676,
   unpack 89 1 23043532608004975076759832,
   unpack 84 1 16639808065585499871030064,
   unpack 79 1 76559393781144805061653,
   unpack 75 1 32306621953134627493339,
   unpack 72 1 1026186319069790463357,
   unpack 69 1 444209842112277308064,
   unpack 66 1 13572843957584453388,
   unpack 63 1 8463964312973368841,
   unpack 62 1 997127105085344836,
   unpack 54 1 17077773606481125,
   unpack 58 1 14242617661687692,
   unpack 53 1 8595928002905133,
   unpack 53 1 118258302081011,
   unpack 54 1 16325010779754309,
   unpack 53 1 2112685672142434,
   unpack 53 1 7445530290875070,
   unpack 53 1 2100470064020615,
   unpack 53 1 6963236360299620,
   unpack 53 1 2239382962057762,
   unpack 53 1 7256359479390269,
   unpack 51 1 321093644845812,
   unpack 53 1 7265543684625391,
   unpack 53 1 2240064932886600,
   unpack 53 1 7139775587833223,
   unpack 53 1 2028521702195233,
   unpack 52 1 4307746760364302,
   unpack 54 1 4064868047349987,
   unpack 53 1 7002903995981083,
   unpack 56 1 13777086427246043,
   unpack 54 1 3483643536731458]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 59 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 59 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 59 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 59 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 59 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 59 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 59 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 59 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 59 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 59 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 59 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 59 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 59 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 59 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 59 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 59 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 59 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 59 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 59 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 59 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 59 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 59 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 59 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 59 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 59 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 59 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 59 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 59 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 59 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 59 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 59 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 59 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s59

namespace FermionOffset.Pt30s60

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 134 1 20889035741470030830827987437816582766592

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 129 1 128747618994297491491415341638294234471,
   unpack 123 1 2343786628008500892637057615127513722,
   unpack 118 1 255310918234134345396475613275321505,
   unpack 120 1 285951513703251074227803280698194859,
   unpack 112 1 4303861184366122726273158812525022,
   unpack 106 1 15164985579792892430289666734408,
   unpack 115 1 9427702761090075570386541085482577,
   unpack 108 1 319563030543946089463353480110811,
   unpack 103 1 8602925909499127296756221245837,
   unpack 101 1 2309823819064269572462238202290,
   unpack 112 1 884334990997361610009457798532395,
   unpack 104 1 2844305301831619634735075594319,
   unpack 101 1 264712695888993207125291976265,
   unpack 97 1 124291414457303005658686790601,
   unpack 93 1 1019528628424469285461783209,
   unpack 109 1 150616043870337760367278308234103,
   unpack 103 1 8472628297975288280071886525085,
   unpack 95 1 3105496928677397082155911949,
   unpack 95 1 33895057453918942763516019524,
   unpack 87 1 143917255807405356992957327,
   unpack 87 1 121988121489931334336849536,
   unpack 107 1 22903500737330689552817493141136,
   unpack 97 1 128510644795414083581727047678,
   unpack 96 1 12313672426006428844184246453,
   unpack 90 1 1133893519689401760056344758,
   unpack 88 1 46359914524819526992405391,
   unpack 84 1 4789735741738406435991778,
   unpack 82 1 946608241203475063862850,
   unpack 103 1 1584842169200959499307857510432,
   unpack 97 1 156399949975423204170766270820,
   unpack 93 1 2208951211865814906943922199,
   unpack 90 1 955423271736784199556828634,
   unpack 83 1 8863754458186818349107380,
   unpack 81 1 2021858740624059876644236,
   unpack 77 1 30598610048725320727374,
   unpack 76 1 64961664789206802636309,
   unpack 101 1 32311454101342920538559493827,
   unpack 93 1 8827031032963620568140429774,
   unpack 91 1 56172208184285305921370779,
   unpack 85 1 35029594387677986561422820,
   unpack 81 1 408606988100974146434745,
   unpack 75 1 5574292118533489777285,
   unpack 75 1 1455191644410663900018,
   unpack 73 1 7967283866397185159385,
   unpack 69 1 125336610769834169422,
   unpack 98 1 33459750423015412581343901014,
   unpack 93 1 9338550398836099927369169848,
   unpack 88 1 57863185822806955377217147,
   unpack 84 1 14595843298058738072059980,
   unpack 76 1 61052231965625617378354,
   unpack 74 1 15702896868684729630902,
   unpack 69 1 529131200971045186904,
   unpack 72 1 3828739035148497208912,
   unpack 68 1 248125096506879155519,
   unpack 67 1 134323299244284933741,
   unpack 97 1 19676873706819168473092816030,
   unpack 90 1 1069830311876677528440621866,
   unpack 86 1 1108667855810176969423329,
   unpack 78 1 227167595063804187777707,
   unpack 77 1 27896850000298568748338,
   unpack 74 1 1629787641027226249180,
   unpack 72 1 661196888672885972721,
   unpack 67 1 114157854591448946178,
   unpack 67 1 22941976353268515513,
   unpack 62 1 3878084525837754665,
   unpack 64 1 4271012747228491863,
   unpack 95 1 8169250400075397480853366693,
   unpack 89 1 612648543824620047538551972,
   unpack 84 1 4828011959265476747214797,
   unpack 80 1 974070228928613574526635,
   unpack 76 1 63309188173078102012272,
   unpack 72 1 4721893177845846510892,
   unpack 67 1 141265903193526641434,
   unpack 68 1 242527872421414299745,
   unpack 59 1 72143385764263804,
   unpack 64 1 14191868734369172158,
   unpack 59 1 58407941432548313,
   unpack 60 1 995611701933074508,
   unpack 93 1 1651737132998271621373636957,
   unpack 88 1 250861221717552767009417610,
   unpack 82 1 69291465784057561999369,
   unpack 76 1 66467363114571465585272,
   unpack 73 1 801892476523085227475,
   unpack 71 1 435296122130787619091,
   unpack 69 1 94644331291206787761,
   unpack 62 1 3906519785516305665,
   unpack 64 1 1467758297554890442,
   unpack 58 1 262652905368839293,
   unpack 60 1 40973025306175845,
   unpack 55 1 7416073515883518,
   unpack 57 1 21254490797256267,
   unpack 91 1 197235008928633850155118809,
   unpack 86 1 72818789676615154966874628,
   unpack 81 1 408359762339383487863765,
   unpack 77 1 132478088083924279273344,
   unpack 73 1 7352893171747341918238,
   unpack 69 1 516559679615311152933,
   unpack 64 1 4515304616180064695,
   unpack 65 1 30815406601887800595,
   unpack 61 1 461090669787592623,
   unpack 61 1 1829702860802375892,
   unpack 57 1 29877764373524158,
   unpack 57 1 121120689043022538,
   unpack 53 1 951096426944303,
   unpack 54 1 15494574604727642,
   unpack 88 1 30821028571488394039407968,
   unpack 85 1 30589074428519108546490768,
   unpack 80 1 15184257512850712879142,
   unpack 73 1 9172859196941300359996,
   unpack 68 1 292732871932199484054,
   unpack 68 1 256614227850092665184,
   unpack 63 1 685028449939423532,
   unpack 64 1 15523687392507733259,
   unpack 61 1 325270791984562517,
   unpack 59 1 493984346366873084,
   unpack 58 1 69791019229462588,
   unpack 49 1 545234651139876,
   unpack 55 1 8052340329617184,
   unpack 50 1 1063919746821375,
   unpack 52 1 810413946201947,
   unpack 88 1 55952157774428116019615464,
   unpack 84 1 16250551809896800833793085,
   unpack 79 1 126420101306571534978775,
   unpack 74 1 4582688329042445453074,
   unpack 70 1 201742202854074504793,
   unpack 67 1 126780674703476381953,
   unpack 65 1 8090384437100183874,
   unpack 63 1 7215308613571048444,
   unpack 60 1 131865397224931320,
   unpack 59 1 528832203886642149,
   unpack 55 1 6378469189708351,
   unpack 55 1 33616038016344028,
   unpack 51 1 59249611714689,
   unpack 52 1 4214049975876070,
   unpack 46 1 16269301802387,
   unpack 50 1 1026233812456889,
   unpack 89 1 20122556402046025300264227,
   unpack 82 1 4806351737208543950537030,
   unpack 77 1 458305173518736290778,
   unpack 71 1 77957008836642193361,
   unpack 70 1 179182366112527289649,
   unpack 65 1 33375182003244051000,
   unpack 65 1 2784121319179032687,
   unpack 60 1 930952227808345941,
   unpack 61 1 468344722695471176,
   unpack 57 1 120829883122896162,
   unpack 56 1 2153047699529502,
   unpack 52 1 3893164128965648,
   unpack 53 1 1374590527473039,
   unpack 49 1 459499089008067,
   unpack 50 1 22014761941133,
   unpack 45 1 6913275961374,
   unpack 49 1 125775381347934,
   unpack 88 1 1087379278258338083255452,
   unpack 81 1 2111959539452090455600748,
   unpack 75 1 8659266441713607939800,
   unpack 73 1 7243227323419795005554,
   unpack 68 1 47258597976508289132,
   unpack 67 1 134235613901869435863,
   unpack 64 1 3914231409627030297,
   unpack 62 1 4253795191474409385,
   unpack 59 1 125617957930395682,
   unpack 58 1 241226388499820622,
   unpack 54 1 4086499876703426,
   unpack 54 1 14787846957762719,
   unpack 51 1 510084742464168,
   unpack 51 1 1843248564090637,
   unpack 48 1 30696607436746,
   unpack 48 1 273429668350737,
   unpack 45 1 1778774519707,
   unpack 47 1 111393294874958,
   unpack 88 1 73813547133851582020672600,
   unpack 80 1 1172657069134117663226221,
   unpack 74 1 1405715368177544067263,
   unpack 71 1 2337152416950018630982,
   unpack 70 1 267555246193184267938,
   unpack 66 1 65420800713245447664,
   unpack 65 1 8934927769979069772,
   unpack 62 1 3480518659154632125,
   unpack 60 1 153941764087474750,
   unpack 57 1 135218254319643051,
   unpack 56 1 17469383337934794,
   unpack 53 1 6761290661962806,
   unpack 52 1 1028331924304639,
   unpack 49 1 497113740902056,
   unpack 49 1 89587806085980,
   unpack 48 1 212856279465850,
   unpack 47 1 27966802818774,
   unpack 45 1 27330021143588,
   unpack 45 1 8219887249513,
   unpack 86 1 12077996963066163289088778,
   unpack 80 1 913079903333078566586047,
   unpack 74 1 4177889993003404203955,
   unpack 72 1 3854074720009373802411,
   unpack 69 1 75907974113436822225,
   unpack 66 1 70487925751177006417,
   unpack 63 1 587328331534718356,
   unpack 61 1 2146538588588929542,
   unpack 59 1 143073296202319033,
   unpack 57 1 113991485958980826,
   unpack 53 1 697093517402222,
   unpack 53 1 7189392654350256,
   unpack 50 1 141166999969379,
   unpack 50 1 928130765173830,
   unpack 48 1 24941929180548,
   unpack 47 1 135814194244966,
   unpack 45 1 6457588993923,
   unpack 46 1 54564896537193,
   unpack 44 1 3677206402379,
   unpack 42 1 3398137586031,
   unpack 87 1 26552672140336304538715677,
   unpack 77 1 136055284102814804496616,
   unpack 74 1 1644561860111666328129,
   unpack 72 1 3589333486606289790861,
   unpack 69 1 79659896089128994958,
   unpack 66 1 56927219627302174660,
   unpack 64 1 4083749304861298628,
   unpack 61 1 1807174391040231745,
   unpack 59 1 50635714009428065,
   unpack 56 1 68300453836383464,
   unpack 55 1 8045883682851121,
   unpack 51 1 1960729188797451,
   unpack 51 1 486171356845843,
   unpack 48 1 216642748741688,
   unpack 48 1 32533201672002,
   unpack 46 1 63565643094394,
   unpack 45 1 2588192680020,
   unpack 38 1 247863831539,
   unpack 44 1 3387989325953,
   unpack 42 1 1031700172928,
   unpack 42 1 95394656620,
   unpack 86 1 10794854340729810747989638,
   unpack 77 1 134867681067189880582799,
   unpack 74 1 2330195829278785256520,
   unpack 72 1 3673150916691488880144,
   unpack 68 1 6736889542553961707,
   unpack 66 1 61976275475081074477,
   unpack 63 1 1916202258239278354,
   unpack 61 1 1826494362761221524,
   unpack 58 1 43984083227183781,
   unpack 56 1 67110639330230851,
   unpack 53 1 1473695750445256,
   unpack 52 1 3776617633353484,
   unpack 49 1 69630005787095,
   unpack 49 1 458724325472528,
   unpack 47 1 16255200592026,
   unpack 47 1 106637476005420,
   unpack 43 1 8277402044208,
   unpack 44 1 16557890683257,
   unpack 40 1 46759410273,
   unpack 43 1 6738508456376,
   unpack 43 1 1970627835174,
   unpack 42 1 4259227724646,
   unpack 85 1 8038927501002636611685563,
   unpack 78 1 283391125637882940555057,
   unpack 75 1 8494385036191621882867,
   unpack 72 1 3556910000903285671448,
   unpack 68 1 6648199762033128650,
   unpack 65 1 34779142408540723696,
   unpack 63 1 1196819720779979247,
   unpack 60 1 1068305810924139903,
   unpack 58 1 22932723320386237,
   unpack 55 1 34475517934386644,
   unpack 53 1 201120741950329,
   unpack 51 1 1898063162559557,
   unpack 50 1 144746996912242,
   unpack 48 1 255124003870587,
   unpack 48 1 36199135815908,
   unpack 46 1 70029082162323,
   unpack 45 1 3832413219083,
   unpack 39 1 474324843439,
   unpack 43 1 955579225481,
   unpack 42 1 64627525917,
   unpack 39 1 83013051308,
   unpack 41 1 2073151712764,
   unpack 43 1 1283284995185,
   unpack 83 1 763579144410539574717393,
   unpack 79 1 538595864380673837700286,
   unpack 75 1 3071305530336322308714,
   unpack 71 1 2320427899032107279901,
   unpack 68 1 44926453516711626272,
   unpack 65 1 33750692129510142910,
   unpack 63 1 2247071350092546584,
   unpack 60 1 951415669727609085,
   unpack 58 1 58277046600873068,
   unpack 55 1 32155456017438097,
   unpack 53 1 1388845020296771,
   unpack 51 1 1887047073334670,
   unpack 49 1 115069253997639,
   unpack 49 1 436518299048220,
   unpack 47 1 3096460342585,
   unpack 47 1 125969508180773,
   unpack 45 1 7104148082851,
   unpack 45 1 29741136715804,
   unpack 43 1 1696238516813,
   unpack 43 1 6754426494072,
   unpack 40 1 1009065899743,
   unpack 43 1 1266975886857,
   unpack 43 1 7733557105720,
   unpack 42 1 3781015073554,
   unpack 84 1 626838153983156366342187,
   unpack 80 1 1081906485703950951714295,
   unpack 76 1 14037687421587324084120,
   unpack 72 1 3558212893196721292698,
   unpack 68 1 34271823047029802458,
   unpack 65 1 33514651783634006505,
   unpack 62 1 255174037027288524,
   unpack 60 1 996861681244573191,
   unpack 57 1 18941621487314529,
   unpack 55 1 28115936752192613,
   unpack 53 1 1899622966670045,
   unpack 50 1 908688270666503,
   unpack 49 1 41849082888853,
   unpack 47 1 111917378731546,
   unpack 47 1 6521845648864,
   unpack 46 1 69297250865570,
   unpack 45 1 5159911830977,
   unpack 44 1 16108633807813,
   unpack 45 1 7426338958469,
   unpack 41 1 1854606925253,
   unpack 44 1 3224946411494,
   unpack 43 1 6858605301651,
   unpack 43 1 968353757293,
   unpack 38 1 5451246174,
   unpack 42 1 692435733363,
   unpack 87 1 34856758629434621527771354,
   unpack 81 1 2059100330260851641184152,
   unpack 76 1 3243201593971541061791,
   unpack 72 1 4370651122965749485539,
   unpack 69 1 74218461819544106457,
   unpack 66 1 60515505090477377502,
   unpack 63 1 157941578839363197,
   unpack 60 1 1114190677005395103,
   unpack 58 1 26325581169846549,
   unpack 55 1 34450086614054502,
   unpack 53 1 1634534379785536,
   unpack 51 1 1768302935691478,
   unpack 48 1 17043887526249,
   unpack 46 1 52799802508188,
   unpack 47 1 28895568271580,
   unpack 46 1 67006170440348,
   unpack 46 1 9933036678734,
   unpack 46 1 53592404495355,
   unpack 44 1 1054039246601,
   unpack 45 1 33948356475451,
   unpack 44 1 4061550437818,
   unpack 45 1 29038173425028,
   unpack 45 1 7223531147119,
   unpack 45 1 27669868675189,
   unpack 45 1 7383494360972,
   unpack 45 1 27140572270741,
   unpack 86 1 8192564377590152551685357,
   unpack 82 1 3739594893077325725137293,
   unpack 77 1 17839394308472767566816,
   unpack 74 1 14580615259904675762175,
   unpack 70 1 73953130642030091332,
   unpack 67 1 133926769980581632137,
   unpack 65 1 9040288956857925027,
   unpack 62 1 3554150000196356783,
   unpack 59 1 80673672731220919,
   unpack 56 1 65650473927706742,
   unpack 53 1 224466867257937,
   unpack 51 1 2104997512395193,
   unpack 49 1 52725679907181,
   unpack 48 1 219875191311102,
   unpack 47 1 26250788383497,
   unpack 45 1 971729327918,
   unpack 46 1 13833683557417,
   unpack 46 1 54325418751711,
   unpack 45 1 2429473816517,
   unpack 45 1 31217334716112,
   unpack 45 1 28630078006016,
   unpack 45 1 28193057076948,
   unpack 44 1 4351145210869,
   unpack 44 1 316916416989,
   unpack 42 1 332394744612,
   unpack 44 1 2235287350487,
   unpack 46 1 8405377472472,
   unpack 89 1 144220059834977903239884770,
   unpack 83 1 7770906070312920634989083,
   unpack 78 1 20288711224438263506397,
   unpack 75 1 32262729065597830834982,
   unpack 71 1 76897383060302332811,
   unpack 68 1 290622148180979989731,
   unpack 66 1 16385295549649875632,
   unpack 63 1 8014592976610110434,
   unpack 61 1 549636256329399447,
   unpack 57 1 126560600631951425,
   unpack 55 1 5009528165618758,
   unpack 52 1 3792330380052823,
   unpack 51 1 204189579121471,
   unpack 50 1 1042594941024150,
   unpack 49 1 38563017620793,
   unpack 48 1 246033630989213,
   unpack 48 1 57017997224809,
   unpack 48 1 265429870201955,
   unpack 49 1 86709410616757,
   unpack 48 1 235830580395081,
   unpack 49 1 108946130468356,
   unpack 48 1 230756380086910,
   unpack 49 1 131330914575751,
   unpack 48 1 264369795311842,
   unpack 48 1 31589052245207,
   unpack 48 1 267847852439253,
   unpack 48 1 47079136310143,
   unpack 47 1 113307758274730,
   unpack 91 1 582036913289639663272817777,
   unpack 84 1 19124086262396901099613753,
   unpack 80 1 142767966588415154888328,
   unpack 76 1 72930122920214401150388,
   unpack 73 1 2110931363755119230777,
   unpack 70 1 925337721961979299697,
   unpack 67 1 34538171813289858086,
   unpack 65 1 27922491099057002704,
   unpack 61 1 81845101844824951,
   unpack 59 1 539992092724462974,
   unpack 56 1 4601542318878717,
   unpack 55 1 30322472017794297,
   unpack 53 1 1395463062829327,
   unpack 52 1 3388767283907174,
   unpack 50 1 206445251001974,
   unpack 50 1 1101858574214948,
   unpack 50 1 847704042155884,
   unpack 45 1 4610182380486,
   unpack 49 1 51482141078135,
   unpack 47 1 22303806920468,
   unpack 49 1 19057027533508,
   unpack 48 1 42637438831618,
   unpack 48 1 10780826039618,
   unpack 49 1 461559270928533,
   unpack 44 1 16044814276855,
   unpack 49 1 486434790869641,
   unpack 48 1 212033468113502,
   unpack 47 1 126516183266376,
   unpack 50 1 904904835266478,
   unpack 93 1 1995052744075843671709197935,
   unpack 86 1 70474358674047615405821324,
   unpack 82 1 614069227633177033446805,
   unpack 78 1 247456729367189457472826,
   unpack 74 1 1134818324179149895116,
   unpack 71 1 2068127475331505917290,
   unpack 69 1 138857886132177383280,
   unpack 66 1 61842413952031882406,
   unpack 64 1 3888766807516919459,
   unpack 61 1 2028430711878483070,
   unpack 60 1 242813393163103065,
   unpack 58 1 241328563076775381,
   unpack 57 1 29114350505775146,
   unpack 56 1 68150418002319645,
   unpack 56 1 17636828031848448,
   unpack 55 1 33620273149379586,
   unpack 55 1 2157134948637929,
   unpack 55 1 32003123013109235,
   unpack 55 1 4736836551471642,
   unpack 56 1 54381662209413551,
   unpack 55 1 5591431993954341,
   unpack 55 1 33895685892362853,
   unpack 55 1 4262305684206152,
   unpack 55 1 33216459560049295,
   unpack 55 1 4205468168318868,
   unpack 55 1 31777293909898555,
   unpack 56 1 15038683906873259,
   unpack 56 1 64886717866886607,
   unpack 56 1 13211300603133390,
   unpack 55 1 28444115266582778]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 60 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 60 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 60 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 60 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 60 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 60 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 60 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 60 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 60 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 60 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 60 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 60 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 60 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 60 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 60 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 60 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 60 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 60 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 60 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 60 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 60 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 60 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 60 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 60 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 60 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 60 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 60 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 60 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 60 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 60 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 60 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 60 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s60

namespace FermionOffset.Pt30s61

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 134 1 20889035741470030830827987437816582766592

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 129 1 128433175728035860258815813722949502485,
   unpack 123 1 1769029504282556301249528308916146633,
   unpack 118 1 262958764119007589865031945103021534,
   unpack 120 1 331887598283298913504560997257278773,
   unpack 112 1 4151616315911957534783599201112233,
   unpack 106 1 4623282568370945015157747217071,
   unpack 114 1 960305775162672173699603322425959,
   unpack 108 1 300274544926492776734218244210185,
   unpack 102 1 5050008490911670656977427335113,
   unpack 101 1 2139784007390837241004542185809,
   unpack 112 1 1100837577845899057660973947430583,
   unpack 104 1 2113896791405056011244747409187,
   unpack 101 1 373889168639660490217864519670,
   unpack 96 1 76526082608163417666075296289,
   unpack 93 1 1653260745046982542391735744,
   unpack 108 1 20407460791777881068148344332534,
   unpack 102 1 5057668951951809937342540339387,
   unpack 97 1 37854092484119741446093689422,
   unpack 95 1 31260190864599429268142318668,
   unpack 88 1 288865629296168265640637493,
   unpack 86 1 72431118409299059373360087,
   unpack 107 1 14784951097766029279196216403810,
   unpack 97 1 4001503756536831086307229829,
   unpack 96 1 10068186029525666914049112597,
   unpack 89 1 593171154007892571679354210,
   unpack 88 1 52637677723050822043905374,
   unpack 84 1 4087122884771532850803387,
   unpack 81 1 336630034837817056463763,
   unpack 103 1 85894779645673428126289427455,
   unpack 98 1 259807875575144962301268433773,
   unpack 93 1 2321987957699754524165303554,
   unpack 90 1 954357108970135568698264264,
   unpack 84 1 16699420198533905450481397,
   unpack 81 1 2078007638868938708208062,
   unpack 77 1 114828232120828851395003,
   unpack 76 1 62335097760756440479033,
   unpack 102 1 843841229931593382293968347646,
   unpack 94 1 17145706592228854087226586935,
   unpack 91 1 17444141266357681705277613,
   unpack 82 1 1161979160875271856405440,
   unpack 82 1 845244277956276823045522,
   unpack 76 1 4983423016957561672049,
   unpack 73 1 977941219229552082493,
   unpack 73 1 8227257531579452641738,
   unpack 70 1 33005634679747628993,
   unpack 98 1 25623494048540012809064928845,
   unpack 93 1 9810109058847732161586977973,
   unpack 88 1 48663024459059987371262033,
   unpack 83 1 9486510966181228197239895,
   unpack 77 1 148733382304124218033065,
   unpack 74 1 15181112925738772567470,
   unpack 71 1 1931269571198917068681,
   unpack 72 1 3893855025000233535661,
   unpack 67 1 129821893670954019675,
   unpack 67 1 147081949497896125994,
   unpack 96 1 7186453570229001649192389499,
   unpack 91 1 1861834907418915462049460375,
   unpack 86 1 380813772553446299506123,
   unpack 80 1 1127653453703824108822558,
   unpack 74 1 3369683827129972481919,
   unpack 73 1 1085778863328268472943,
   unpack 71 1 12180018719019470,
   unpack 68 1 287372016816718053052,
   unpack 67 1 16895120448703657507,
   unpack 64 1 16814931100762078896,
   unpack 63 1 246722826003974621,
   unpack 93 1 618691808358765283410149957,
   unpack 89 1 494125800906573078221732846,
   unpack 84 1 2666758570081910507181146,
   unpack 79 1 555214362957064345732176,
   unpack 75 1 34232047785121342574026,
   unpack 71 1 1979690571508056205332,
   unpack 69 1 86785474645987036701,
   unpack 67 1 142158698540647712535,
   unpack 65 1 7789123887697246961,
   unpack 64 1 14061053863382335329,
   unpack 61 1 450377080418288689,
   unpack 59 1 528873957404870720,
   unpack 91 1 425537557838268488079846719,
   unpack 87 1 128430024567692374352880767,
   unpack 82 1 9855339308716284317624,
   unpack 77 1 149986509183590625124992,
   unpack 72 1 3853966286272730909766,
   unpack 68 1 2269953816550137775,
   unpack 68 1 22200485805878355038,
   unpack 65 1 34758252836032981993,
   unpack 64 1 3262093184820912757,
   unpack 62 1 3500492881325383416,
   unpack 60 1 230828606656875127,
   unpack 57 1 114930682398094579,
   unpack 56 1 17387939306873371,
   unpack 88 1 13843263502258239328160686,
   unpack 85 1 32207504840939381087904018,
   unpack 81 1 412894212863346087392139,
   unpack 76 1 61838583852881327867213,
   unpack 69 1 588102461412375593391,
   unpack 67 1 117582641916265311985,
   unpack 67 1 35514066519081203710,
   unpack 64 1 17657746799009591090,
   unpack 62 1 188841845530961998,
   unpack 61 1 1784895142059136062,
   unpack 58 1 30928751784172385,
   unpack 56 1 65522396068825722,
   unpack 54 1 3797255113189919,
   unpack 53 1 6834230382794724,
   unpack 80 1 209102908932564077749104,
   unpack 78 1 243897375235068425071249,
   unpack 76 1 17659191741690190785511,
   unpack 73 1 8381251931434797396901,
   unpack 70 1 51918077483017954306,
   unpack 67 1 143004310954913497570,
   unpack 65 1 5556878233193912767,
   unpack 63 1 8737308057431243178,
   unpack 62 1 1100091985999445673,
   unpack 59 1 558848467370184453,
   unpack 57 1 13367368264454737,
   unpack 55 1 33608130894297426,
   unpack 53 1 110436561345121,
   unpack 52 1 3622028602910700,
   unpack 50 1 220546443137651,
   unpack 80 1 55252265401840969562943,
   unpack 78 1 246145682297537312595436,
   unpack 75 1 4034891147427152872325,
   unpack 72 1 4447263570908881822718,
   unpack 70 1 294219654179959661694,
   unpack 67 1 121976633697885556289,
   unpack 64 1 170153901379759768,
   unpack 62 1 4419466128267471512,
   unpack 61 1 544855313101409192,
   unpack 59 1 442340645505545914,
   unpack 56 1 4581000310859429,
   unpack 54 1 17558346310569484,
   unpack 53 1 1649459988651318,
   unpack 51 1 1928950277379201,
   unpack 50 1 262768590999078,
   unpack 47 1 116187018138442,
   unpack 89 1 78159120812198859408876361,
   unpack 79 1 471817047107495537639311,
   unpack 78 1 60849126764520363195918,
   unpack 68 1 238270003649621512515,
   unpack 70 1 199733933085501982703,
   unpack 65 1 28801123265267615502,
   unpack 65 1 6046835637909096226,
   unpack 60 1 1134977246907313268,
   unpack 60 1 31335368399013953,
   unpack 57 1 135830523212077180,
   unpack 56 1 11565161062656115,
   unpack 53 1 8883635897820590,
   unpack 52 1 438436422319648,
   unpack 50 1 872467876854047,
   unpack 49 1 35444382989893,
   unpack 48 1 65697174449609,
   unpack 47 1 18124416139929,
   unpack 88 1 45240593123057792317055851,
   unpack 81 1 1884470462672493305329906,
   unpack 76 1 7195046835068244714528,
   unpack 71 1 2260509641943894092895,
   unpack 69 1 134727949127117708288,
   unpack 67 1 118087810478676922785,
   unpack 64 1 3541763602312072529,
   unpack 62 1 3824572710247486647,
   unpack 59 1 45133722649970208,
   unpack 58 1 223085107272626823,
   unpack 55 1 7677205138888566,
   unpack 54 1 14002181380125543,
   unpack 51 1 530973316189166,
   unpack 50 1 1077096118513173,
   unpack 45 1 3289920742123,
   unpack 47 1 110012900554587,
   unpack 47 1 110946063849395,
   unpack 46 1 59121840742683,
   unpack 86 1 604085976449421013885070,
   unpack 80 1 1093999374839006967855154,
   unpack 74 1 2589767037094024499394,
   unpack 72 1 3564416870690733164178,
   unpack 69 1 106314854189681683199,
   unpack 66 1 62946066024936358609,
   unpack 64 1 3183788926622622921,
   unpack 61 1 2128363028202883582,
   unpack 60 1 281083770477136027,
   unpack 57 1 111897739831655012,
   unpack 55 1 5361931126671583,
   unpack 53 1 6786371522024547,
   unpack 51 1 214143986290113,
   unpack 49 1 490040574277998,
   unpack 48 1 20378037116995,
   unpack 46 1 15310956626563,
   unpack 45 1 3963391865737,
   unpack 41 1 2125214547012,
   unpack 43 1 2086914792364,
   unpack 84 1 2518432284723672462964798,
   unpack 79 1 456145478637930322349862,
   unpack 74 1 2610461178355920894115,
   unpack 72 1 3737005287379606305279,
   unpack 69 1 145773580519799883958,
   unpack 66 1 63094935959706847190,
   unpack 63 1 875369317263627857,
   unpack 61 1 2059983283998850332,
   unpack 59 1 98775598229338392,
   unpack 57 1 111422341982100752,
   unpack 54 1 1797375035207229,
   unpack 52 1 4341904323131523,
   unpack 50 1 98603571880807,
   unpack 49 1 485923635688511,
   unpack 47 1 3849884328842,
   unpack 44 1 14382535010432,
   unpack 43 1 7855239513483,
   unpack 45 1 31908297258190,
   unpack 44 1 3369133164590,
   unpack 40 1 1057054046115,
   unpack 86 1 6549968061674578872991770,
   unpack 76 1 62163473473151575523154,
   unpack 75 1 7440244502852078489277,
   unpack 71 1 2293911803695969683597,
   unpack 69 1 124968428841480411709,
   unpack 65 1 32910715675375936051,
   unpack 63 1 775252792765702630,
   unpack 60 1 1063895274841783027,
   unpack 59 1 111920886286105131,
   unpack 56 1 57650228003099152,
   unpack 54 1 2712576342923168,
   unpack 52 1 3409243475949450,
   unpack 50 1 168078654305619,
   unpack 48 1 230158584705347,
   unpack 47 1 11772298361193,
   unpack 44 1 2024563496423,
   unpack 44 1 4213105929823,
   unpack 42 1 4365000859986,
   unpack 44 1 3915180453715,
   unpack 43 1 7237909647051,
   unpack 43 1 1400078094269,
   unpack 86 1 19273662815008195588090788,
   unpack 78 1 243381799745757244658992,
   unpack 74 1 3151945137993686737358,
   unpack 71 1 2312439834787478654638,
   unpack 68 1 32960945645675888029,
   unpack 66 1 56038576779777253396,
   unpack 62 1 157802513848359026,
   unpack 61 1 1748362482906537891,
   unpack 58 1 50525459421867442,
   unpack 56 1 60376527226065541,
   unpack 53 1 1371035613243055,
   unpack 52 1 3516905066833527,
   unpack 49 1 139055922852836,
   unpack 49 1 425385103885456,
   unpack 46 1 13754119547918,
   unpack 44 1 15823702565015,
   unpack 44 1 15047077973558,
   unpack 44 1 15007832246978,
   unpack 40 1 155499873860,
   unpack 35 1 4517335600,
   unpack 39 1 90775180487,
   unpack 43 1 7772749036783,
   unpack 83 1 1660469808827178049514947,
   unpack 78 1 268569723321156483547752,
   unpack 74 1 2857185759093804043868,
   unpack 71 1 2097602136848191215653,
   unpack 68 1 48233362617243508636,
   unpack 65 1 30997672755164749240,
   unpack 62 1 93428632162651395,
   unpack 60 1 998069618856667937,
   unpack 58 1 50389680133994483,
   unpack 55 1 33844859336984979,
   unpack 53 1 867668812088470,
   unpack 51 1 1892749417716888,
   unpack 49 1 18417386457769,
   unpack 48 1 217739372595298,
   unpack 47 1 21135649342395,
   unpack 43 1 7344996658243,
   unpack 43 1 1267737408286,
   unpack 40 1 111106020684,
   unpack 42 1 696240503856,
   unpack 38 1 6883539087,
   unpack 41 1 2020360544843,
   unpack 41 1 397144650414,
   unpack 42 1 682443379663,
   unpack 82 1 343471142945840172285081,
   unpack 78 1 288710710681988037474256,
   unpack 75 1 8026111947198516427040,
   unpack 71 1 2026355813102895012604,
   unpack 67 1 1088440170664923011,
   unpack 65 1 28875382266557031900,
   unpack 62 1 488800861986860529,
   unpack 60 1 897343544362023061,
   unpack 58 1 68754021141488329,
   unpack 55 1 31597103280254851,
   unpack 53 1 1900773371758733,
   unpack 51 1 1932493323245446,
   unpack 49 1 108451707555894,
   unpack 48 1 237607290318657,
   unpack 47 1 23525056511987,
   unpack 45 1 31386029463626,
   unpack 44 1 3124777213729,
   unpack 45 1 29453238380711,
   unpack 43 1 1037693490593,
   unpack 43 1 8573513451782,
   unpack 42 1 287425809505,
   unpack 42 1 3697273656352,
   unpack 41 1 2183552082585,
   unpack 39 1 21478639,
   unpack 84 1 3704039753961082896591086,
   unpack 79 1 571127893352187792404812,
   unpack 75 1 5177779623065259215065,
   unpack 71 1 2080256489664322572472,
   unpack 68 1 58062361227594864974,
   unpack 65 1 28324740659226990438,
   unpack 62 1 820490052525073462,
   unpack 60 1 885448566465468640,
   unpack 57 1 6780217946746922,
   unpack 55 1 29317988983312422,
   unpack 52 1 429030444133635,
   unpack 50 1 963956826273442,
   unpack 48 1 1452615808560,
   unpack 46 1 55341289015081,
   unpack 47 1 33310928950907,
   unpack 46 1 56941116350450,
   unpack 45 1 2219432949054,
   unpack 45 1 27537650392720,
   unpack 45 1 8013912014590,
   unpack 44 1 15177087747072,
   unpack 44 1 189421463090,
   unpack 44 1 15331301533331,
   unpack 44 1 3184235204421,
   unpack 43 1 7934160963423,
   unpack 44 1 3621815877640,
   unpack 86 1 10406853584608139790702796,
   unpack 80 1 1105616107481410803908592,
   unpack 75 1 5559891186765671259199,
   unpack 72 1 3642540899043667440412,
   unpack 68 1 20061144915377499709,
   unpack 65 1 35122264734021629729,
   unpack 62 1 150870233762160099,
   unpack 60 1 1007181963732423235,
   unpack 58 1 69640773810309193,
   unpack 55 1 32037487753632570,
   unpack 52 1 550472430069318,
   unpack 49 1 551992987953689,
   unpack 47 1 33799137830503,
   unpack 47 1 109447871616978,
   unpack 45 1 3059153731845,
   unpack 44 1 14632213365285,
   unpack 45 1 4014758909173,
   unpack 44 1 14909562783302,
   unpack 43 1 746150161568,
   unpack 41 1 1834944324368,
   unpack 41 1 198090416063,
   unpack 43 1 7433095208548,
   unpack 43 1 1456931354681,
   unpack 42 1 3592127069897,
   unpack 43 1 1796523526934,
   unpack 44 1 13943169468099,
   unpack 86 1 18785674666315103287273868,
   unpack 81 1 2096458233456649325087193,
   unpack 76 1 4898472424238272591105,
   unpack 73 1 7299647136448191049415,
   unpack 70 1 273932622501540488631,
   unpack 66 1 72554695038430763063,
   unpack 64 1 4469032532546259302,
   unpack 61 1 1901939830585557152,
   unpack 58 1 33009458573490023,
   unpack 56 1 56388693631847763,
   unpack 52 1 694751616443100,
   unpack 51 1 1790397051214932,
   unpack 48 1 63835098765184,
   unpack 48 1 249035904249765,
   unpack 46 1 6045417442763,
   unpack 45 1 7716666113837,
   unpack 41 1 2014522997593,
   unpack 46 1 54878061670699,
   unpack 45 1 3935451448540,
   unpack 41 1 68029018213,
   unpack 42 1 527657063610,
   unpack 44 1 14661825253528,
   unpack 43 1 1588654269558,
   unpack 41 1 274683907914,
   unpack 41 1 381359309169,
   unpack 44 1 15855647174769,
   unpack 44 1 2358276443576,
   unpack 89 1 88873390820817248485001164,
   unpack 83 1 7337486232690648264423426,
   unpack 78 1 34434334599494155345956,
   unpack 74 1 18568703169263567829865,
   unpack 71 1 263979690049019276645,
   unpack 68 1 234993203215848372667,
   unpack 65 1 5344166387286408857,
   unpack 62 1 3536456869787737535,
   unpack 59 1 58769200997012428,
   unpack 56 1 63637997099689891,
   unpack 54 1 2808751553700273,
   unpack 52 1 4122334218837896,
   unpack 51 1 560338303104462,
   unpack 50 1 885938760236966,
   unpack 48 1 43192462289565,
   unpack 48 1 249385263232870,
   unpack 48 1 69223962112141,
   unpack 48 1 242077214670150,
   unpack 48 1 26968588067077,
   unpack 48 1 243803397402755,
   unpack 48 1 47185455729346,
   unpack 48 1 230330840437334,
   unpack 48 1 39607257961811,
   unpack 48 1 229441362773863,
   unpack 48 1 41043779503163,
   unpack 47 1 136926667556654,
   unpack 47 1 11807127137143,
   unpack 48 1 263115279630712,
   unpack 91 1 555968886219595013464242772,
   unpack 84 1 18369548275221291781665530,
   unpack 80 1 261806099401885217873639,
   unpack 76 1 72741174281469855164442,
   unpack 73 1 1757752869060108354358,
   unpack 69 1 564945837550150415419,
   unpack 66 1 8007907108240681705,
   unpack 63 1 8946808690676225438,
   unpack 61 1 445672977037403148,
   unpack 58 1 264228092129390843,
   unpack 56 1 1502278520334858,
   unpack 54 1 16013027664981203,
   unpack 53 1 1266524121521588,
   unpack 51 1 1771424870403901,
   unpack 50 1 29373217951032,
   unpack 45 1 27886113066923,
   unpack 46 1 67470025199225,
   unpack 48 1 43497715096917,
   unpack 48 1 64828435259022,
   unpack 43 1 8644005086288,
   unpack 45 1 27363420578833,
   unpack 46 1 56624096136647,
   unpack 47 1 4634751867155,
   unpack 44 1 3023345804114,
   unpack 48 1 220038616110681,
   unpack 46 1 56430550350516,
   unpack 49 1 32026202822214,
   unpack 50 1 911050989818481,
   unpack 50 1 172655937632172,
   unpack 93 1 2250269374710737549456489158,
   unpack 86 1 67409738621052345464747621,
   unpack 81 1 390219816185305843043397,
   unpack 78 1 268049612921005814440713,
   unpack 74 1 81609294605807479076,
   unpack 71 1 2007025426069411691185,
   unpack 67 1 3987768399183309876,
   unpack 65 1 35918372440697543657,
   unpack 63 1 788138423466943047,
   unpack 61 1 1994961017232996232,
   unpack 59 1 69603893464641151,
   unpack 58 1 217648298877497578,
   unpack 56 1 1182089028273779,
   unpack 55 1 35639002067581900,
   unpack 55 1 2843392022501468,
   unpack 55 1 31256467392483327,
   unpack 55 1 6753099238409808,
   unpack 55 1 28279004528579638,
   unpack 55 1 7828241482642167,
   unpack 55 1 28537200583854718,
   unpack 55 1 7965351359448324,
   unpack 55 1 27355046836275131,
   unpack 55 1 8704071173901491,
   unpack 55 1 27491611165431791,
   unpack 55 1 8774502049698679,
   unpack 55 1 27138143073973039,
   unpack 55 1 6665795998733028,
   unpack 55 1 30421473681843983,
   unpack 55 1 4946953831447007,
   unpack 56 1 58172173265282988]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 61 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 61 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 61 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 61 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 61 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 61 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 61 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 61 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 61 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 61 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 61 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 61 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 61 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 61 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 61 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 61 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 61 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 61 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 61 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 61 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 61 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 61 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 61 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 61 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 61 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 61 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 61 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 61 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 61 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 61 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 61 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 61 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s61

namespace FermionOffset.Pt30s62

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 138 1 274224571863520493293247799005065324265472

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 132 1 675791480731981169096116288668967255347,
   unpack 126 1 815764173498605234143285057671506427,
   unpack 121 1 2179498550067031314198471670253260042,
   unpack 123 1 2246987993006816988728854793990319900,
   unpack 115 1 40792357168138452301312192353059670,
   unpack 109 1 55767400804974626594485876570899,
   unpack 118 1 56324931476480051385289109005400980,
   unpack 112 1 4260472863393765167415312135339199,
   unpack 106 1 77398519037271944249736588553266,
   unpack 104 1 19169188912891631147124906581159,
   unpack 115 1 3249691681212456274222751901931839,
   unpack 108 1 51893028875317323448060537775420,
   unpack 104 1 653007745380267536967820612600,
   unpack 100 1 981496734824905235105650613999,
   unpack 96 1 4933267251334064241234545565,
   unpack 111 1 57263305423958469107087467607698,
   unpack 105 1 37722555426003316839962341607615,
   unpack 100 1 123599755758017228456941917004,
   unpack 98 1 259345318334040632064029031446,
   unpack 89 1 611915706476001923973579343,
   unpack 89 1 604231565850994082276823643,
   unpack 110 1 54813686741891709158455868184267,
   unpack 102 1 1100016212883406501216011800758,
   unpack 99 1 54417191110226450254112385411,
   unpack 93 1 7889592400849771300813728574,
   unpack 91 1 313184041702335304052767984,
   unpack 87 1 33540030478709143577537212,
   unpack 84 1 4396078790806188432897307,
   unpack 107 1 31766137090936137888515669556997,
   unpack 101 1 2221854398787306919488210788650,
   unpack 96 1 14059680744489524184542126550,
   unpack 93 1 7959208218629224720115355557,
   unpack 86 1 65622891175724436540256685,
   unpack 84 1 16532264393767867544720875,
   unpack 81 1 1907145117162987615572859,
   unpack 79 1 532617113785225593425466,
   unpack 105 1 7023375519961287489486115556605,
   unpack 98 1 263196989008580579543521243688,
   unpack 95 1 8044360884528167769062030305,
   unpack 88 1 246873046395562645570177335,
   unpack 85 1 7252619043641716818370078,
   unpack 79 1 25139828869071614822940,
   unpack 77 1 17934073732129282012929,
   unpack 75 1 34117661353418055104855,
   unpack 74 1 3879881159363077639273,
   unpack 102 1 1146826543617955446427295376430,
   unpack 97 1 126739185465243505899519382767,
   unpack 91 1 333581135974513574824893709,
   unpack 87 1 133235381390706796625740046,
   unpack 80 1 1171235333217391464128709,
   unpack 78 1 277421710978921386440810,
   unpack 76 1 66992975599482206321184,
   unpack 75 1 33300847582975674971699,
   unpack 69 1 578976617584548050626,
   unpack 70 1 1057719707457595159547,
   unpack 99 1 35580696690326173942525486553,
   unpack 95 1 31371551768132251506886632792,
   unpack 89 1 55650355651633967089222153,
   unpack 83 1 7286352260043892806065779,
   unpack 80 1 257157847767098797156437,
   unpack 77 1 11330383422951739692804,
   unpack 75 1 4031973416936650858533,
   unpack 70 1 76434341935578880623,
   unpack 71 1 503281754102398571115,
   unpack 64 1 16528440776427426924,
   unpack 67 1 27185286194621462752,
   unpack 97 1 29599877174362506064271450494,
   unpack 92 1 4529746482566953510690056829,
   unpack 87 1 15759967019583548935931447,
   unpack 82 1 4380840962537718805805453,
   unpack 78 1 266920043285222405793160,
   unpack 74 1 18504274836213948874760,
   unpack 71 1 223554835149304586468,
   unpack 71 1 1899719829931078164779,
   unpack 68 1 46267734659509405580,
   unpack 67 1 124580721763540157894,
   unpack 64 1 1082434537257638964,
   unpack 63 1 8124685073176397232,
   unpack 94 1 4649527848125749000843309967,
   unpack 90 1 991245985146426561873255006,
   unpack 86 1 15309130093410937087875504,
   unpack 81 1 2040576013463908574188002,
   unpack 71 1 454115209328357993113,
   unpack 71 1 279951866397468502529,
   unpack 70 1 52605286663691233354,
   unpack 69 1 501519508412725751087,
   unpack 67 1 22262419273271120965,
   unpack 65 1 30879419732987341618,
   unpack 63 1 395685529386519549,
   unpack 61 1 1867789662409949972,
   unpack 59 1 74589694271316542,
   unpack 91 1 125598830004813974994571342,
   unpack 88 1 270338125867229438509030265,
   unpack 84 1 921569381493541064741676,
   unpack 79 1 570358222812076862073174,
   unpack 75 1 33910921583203937736095,
   unpack 72 1 3627547061489429104729,
   unpack 70 1 205720311728153912687,
   unpack 66 1 65235819180471296794,
   unpack 66 1 16027465657597816380,
   unpack 64 1 15400147455070163686,
   unpack 62 1 1060679010776509708,
   unpack 60 1 877410433495216405,
   unpack 58 1 50475956196523492,
   unpack 55 1 29217870663425108,
   unpack 88 1 16187192641195433596409061,
   unpack 85 1 37473853485273537847019844,
   unpack 82 1 782348673783227694213727,
   unpack 77 1 144705259805754084160744,
   unpack 68 1 294935621818650014127,
   unpack 71 1 2035844868653344798594,
   unpack 69 1 114111641634629104624,
   unpack 65 1 36754044517246709988,
   unpack 65 1 6722071267677976911,
   unpack 63 1 7468095642429535983,
   unpack 60 1 209895203672451063,
   unpack 59 1 492599240005167818,
   unpack 56 1 1582067075867696,
   unpack 55 1 29225785261147492,
   unpack 54 1 2713167802065505,
   unpack 90 1 129424707314164082833016828,
   unpack 86 1 67406487848729940042303658,
   unpack 80 1 102092890055708549227767,
   unpack 73 1 1989560358807963041339,
   unpack 74 1 3166741939023126153766,
   unpack 67 1 143358276100415319761,
   unpack 68 1 63951172121709473501,
   unpack 66 1 60572914252220550438,
   unpack 62 1 377342423478266092,
   unpack 62 1 4419421872806217944,
   unpack 58 1 56947625115295565,
   unpack 58 1 247730127399026494,
   unpack 55 1 161903985731894,
   unpack 54 1 16023253816977192,
   unpack 53 1 508873732488717,
   unpack 52 1 4124391926686229,
   unpack 92 1 1073535317520544354396002379,
   unpack 85 1 34194558971168693869090379,
   unpack 80 1 61705250061121241964662,
   unpack 75 1 8965230758175782400350,
   unpack 73 1 1396445095544640982576,
   unpack 69 1 449805906614587111995,
   unpack 68 1 68463006983298225609,
   unpack 63 1 7100840891311040707,
   unpack 63 1 55836057338576711,
   unpack 60 1 1027479940922314814,
   unpack 59 1 92104878859761872,
   unpack 56 1 57669539746678452,
   unpack 55 1 406095564108140,
   unpack 51 1 2108142735163330,
   unpack 53 1 1387356990085921,
   unpack 49 1 20728406121557,
   unpack 51 1 385931949550199,
   unpack 90 1 39518114066717627572991022,
   unpack 84 1 16055508404880311268812335,
   unpack 79 1 72421002257787271599310,
   unpack 75 1 29126378389933347779400,
   unpack 72 1 1086246208239546084939,
   unpack 70 1 1008657176383197348973,
   unpack 67 1 32910143345125288264,
   unpack 65 1 28772973993386540067,
   unpack 63 1 2213652779971517784,
   unpack 61 1 1806156088977213943,
   unpack 58 1 37918327751940877,
   unpack 57 1 109153182643913920,
   unpack 54 1 4290543075434726,
   unpack 53 1 8075198168253612,
   unpack 50 1 202413743216054,
   unpack 50 1 1100403574451282,
   unpack 49 1 555676648207273,
   unpack 49 1 462339082373059,
   unpack 90 1 280870655921621768346529776,
   unpack 81 1 2366659999638847795227156,
   unpack 78 1 60603984596482338061811,
   unpack 75 1 30875347972234514310199,
   unpack 72 1 696470330893016206109,
   unpack 69 1 568880272994880306490,
   unpack 67 1 29736008310731310457,
   unpack 64 1 16875483164813565818,
   unpack 62 1 14061483580085465,
   unpack 60 1 992038043640507853,
   unpack 58 1 42545049381138159,
   unpack 56 1 58494359242089574,
   unpack 54 1 3358051481176241,
   unpack 52 1 4143758937809728,
   unpack 51 1 192943824689772,
   unpack 46 1 59958584068042,
   unpack 48 1 41816108612004,
   unpack 44 1 15556494506681,
   unpack 44 1 1267701920423,
   unpack 84 1 3750912532338370565933251,
   unpack 81 1 1817483767757308650159408,
   unpack 77 1 8413521751103550097273,
   unpack 75 1 28464809430955470592734,
   unpack 72 1 921616602742324221828,
   unpack 69 1 494876696739026793720,
   unpack 66 1 4864599854507610979,
   unpack 64 1 15784239160133244147,
   unpack 62 1 824402396117958414,
   unpack 60 1 895216133538097448,
   unpack 57 1 13944634785817761,
   unpack 55 1 30923222356146536,
   unpack 53 1 564254183772336,
   unpack 52 1 3782446324299847,
   unpack 50 1 121984383622967,
   unpack 48 1 278002967616797,
   unpack 47 1 4315951079137,
   unpack 47 1 132163302294013,
   unpack 46 1 9879981155518,
   unpack 44 1 15870735903846,
   unpack 89 1 113539375443578221508990045,
   unpack 82 1 3805401617251838334246989,
   unpack 78 1 62615195490801965386301,
   unpack 74 1 15531257196548017216965,
   unpack 72 1 895488999578960015932,
   unpack 69 1 443415228827459090585,
   unpack 66 1 7468521857176767085,
   unpack 63 1 8098306051077119449,
   unpack 62 1 947535654022254160,
   unpack 59 1 477408723624113835,
   unpack 57 1 21443562541411863,
   unpack 54 1 15425380311504568,
   unpack 53 1 1360191490837395,
   unpack 50 1 1052889892262719,
   unpack 50 1 24994702134966,
   unpack 47 1 26353397276463,
   unpack 48 1 47174074592027,
   unpack 45 1 541160360277,
   unpack 46 1 4069860145342,
   unpack 45 1 27737714236558,
   unpack 45 1 2401302988175,
   unpack 86 1 9529468474635562849806517,
   unpack 82 1 4385901676705480682155619,
   unpack 78 1 71087885339275432219246,
   unpack 74 1 15821100325268887976774,
   unpack 72 1 1058919385795527207641,
   unpack 68 1 289233710545196327866,
   unpack 66 1 15509586831783774287,
   unpack 64 1 14463006071239915787,
   unpack 61 1 23135807623671348,
   unpack 59 1 549501386850393670,
   unpack 57 1 31085734057870783,
   unpack 55 1 27938620255428666,
   unpack 51 1 507403659859502,
   unpack 52 1 3573959519315484,
   unpack 46 1 68263006736568,
   unpack 48 1 235915000534598,
   unpack 46 1 58183179967109,
   unpack 47 1 106873528995456,
   unpack 39 1 21525605037,
   unpack 44 1 16513396807136,
   unpack 45 1 29887045231457,
   unpack 46 1 59399482450895,
   unpack 86 1 1373023397330521643461753,
   unpack 82 1 3898192517956667219463824,
   unpack 78 1 67372531112369868310184,
   unpack 74 1 16091737478214358662412,
   unpack 71 1 259310530230273762896,
   unpack 68 1 256436483267881645518,
   unpack 65 1 76264604971720333,
   unpack 63 1 8478442800225697254,
   unpack 61 1 387837238021034669,
   unpack 59 1 442393140240312287,
   unpack 56 1 103625867905032,
   unpack 54 1 15500504377503021,
   unpack 52 1 206367637727847,
   unpack 51 1 1896215124174168,
   unpack 49 1 25250979393251,
   unpack 47 1 136013469220896,
   unpack 47 1 21546750130250,
   unpack 44 1 3465670405601,
   unpack 41 1 1902493725605,
   unpack 44 1 3569156339157,
   unpack 44 1 3006996971763,
   unpack 43 1 6878979327049,
   unpack 43 1 757304447783,
   unpack 85 1 4196859887191804925173287,
   unpack 81 1 2335183498516454741563966,
   unpack 78 1 61501018422890228264217,
   unpack 74 1 15909035250228432497416,
   unpack 70 1 38610502137784348055,
   unpack 68 1 244588040062362887337,
   unpack 65 1 2027233297443410268,
   unpack 63 1 7076471047762641666,
   unpack 61 1 566817438396274327,
   unpack 58 1 278282382136038306,
   unpack 56 1 17249531734723256,
   unpack 54 1 13757133244615403,
   unpack 52 1 446499066981363,
   unpack 51 1 1765477884963234,
   unpack 50 1 157681107297958,
   unpack 48 1 225210586702092,
   unpack 47 1 22619262709776,
   unpack 48 1 225637644264402,
   unpack 46 1 8252599044551,
   unpack 44 1 14074952851392,
   unpack 44 1 588767282627,
   unpack 45 1 30510233050693,
   unpack 43 1 7912369837023,
   unpack 44 1 1147623483265,
   unpack 88 1 70520548065511056577900664,
   unpack 82 1 4051920188067542922225356,
   unpack 78 1 58961014057825964963111,
   unpack 74 1 16829130401888574734168,
   unpack 71 1 526242817456364872511,
   unpack 68 1 252372849782247636220,
   unpack 65 1 2931119339438635705,
   unpack 63 1 7443780991122941593,
   unpack 61 1 509041652718714609,
   unpack 58 1 226518370072804850,
   unpack 55 1 3248962511862980,
   unpack 53 1 7638089501250761,
   unpack 50 1 123827219246150,
   unpack 50 1 877579231127673,
   unpack 50 1 194667163534570,
   unpack 49 1 429410984857518,
   unpack 48 1 11627499010337,
   unpack 47 1 130062788917280,
   unpack 48 1 59656789095337,
   unpack 47 1 116882324952290,
   unpack 47 1 33489385614200,
   unpack 47 1 111389063346710,
   unpack 47 1 32592320609043,
   unpack 45 1 34966934332840,
   unpack 46 1 4827617575319,
   unpack 89 1 32752012151311834441792047,
   unpack 83 1 8138378139607443688148921,
   unpack 78 1 59963091192772283215970,
   unpack 75 1 31751637435567212594213,
   unpack 71 1 79258102906154930776,
   unpack 69 1 446616534172437584281,
   unpack 66 1 14111009649484933129,
   unpack 63 1 9183041891793879711,
   unpack 61 1 419986212585074450,
   unpack 59 1 435607420570986646,
   unpack 55 1 4650825018117506,
   unpack 53 1 7942919833296725,
   unpack 48 1 252275943254672,
   unpack 51 1 1806351768736968,
   unpack 45 1 33071642363574,
   unpack 48 1 231927045492744,
   unpack 49 1 135394608156844,
   unpack 48 1 239619003949572,
   unpack 47 1 21928433829548,
   unpack 46 1 58196648867423,
   unpack 45 1 6436317332756,
   unpack 47 1 110505612337749,
   unpack 47 1 23619452091605,
   unpack 37 1 108079947955,
   unpack 46 1 11463991350404,
   unpack 47 1 132980328219813,
   unpack 90 1 154025460359596218285642332,
   unpack 84 1 19115566229436290604111518,
   unpack 79 1 114681287895051631384882,
   unpack 76 1 68618271974418261682824,
   unpack 72 1 534156921788888551033,
   unpack 70 1 917901145875360800133,
   unpack 66 1 2344513504593034279,
   unpack 64 1 15076050042916795819,
   unpack 61 1 35870482803180944,
   unpack 59 1 438480762591133702,
   unpack 56 1 11742464842165598,
   unpack 48 1 251270321285584,
   unpack 52 1 872018959276145,
   unpack 51 1 1870200365336099,
   unpack 50 1 213939047754314,
   unpack 48 1 235043531880271,
   unpack 44 1 3019066817244,
   unpack 48 1 249049531705058,
   unpack 49 1 72453123919668,
   unpack 48 1 220764010580133,
   unpack 44 1 3522733061871,
   unpack 47 1 130638114932996,
   unpack 48 1 41921002619479,
   unpack 46 1 69559433015070,
   unpack 45 1 34439108155770,
   unpack 44 1 746766340328,
   unpack 49 1 42795749024986,
   unpack 92 1 699437876638346955309956295,
   unpack 86 1 66014247224475991979452711,
   unpack 81 1 485607313899343498328933,
   unpack 78 1 236020374933283133649923,
   unpack 74 1 4282752363122198743028,
   unpack 71 1 2024764273705729309748,
   unpack 67 1 2358031092452137193,
   unpack 62 1 3477161836273105755,
   unpack 62 1 1141237594071048353,
   unpack 60 1 905497457035421611,
   unpack 58 1 65191477636333730,
   unpack 55 1 30144588013614173,
   unpack 52 1 623666301596472,
   unpack 52 1 3403291358611482,
   unpack 52 1 975758973604924,
   unpack 50 1 918718513755995,
   unpack 51 1 559057934000404,
   unpack 49 1 557899190866329,
   unpack 50 1 33140620900540,
   unpack 51 1 1752421975621919,
   unpack 50 1 125785947718063,
   unpack 50 1 1020590460905004,
   unpack 50 1 231403384750602,
   unpack 51 1 1736932237336934,
   unpack 50 1 67615153113671,
   unpack 48 1 279577039472768,
   unpack 50 1 97770261797185,
   unpack 49 1 458575123415193,
   unpack 94 1 4766195947648715416367472681,
   unpack 87 1 141211210786428967112251152,
   unpack 83 1 2069340228540575446436363,
   unpack 79 1 551383813786879370999690,
   unpack 75 1 1709866601010448174943,
   unpack 72 1 4378846500365815277496,
   unpack 69 1 99401341223032708221,
   unpack 65 1 34308263859198052575,
   unpack 63 1 456721300845984230,
   unpack 61 1 2062988789110480104,
   unpack 60 1 254381381518769106,
   unpack 58 1 227215518057484746,
   unpack 55 1 1910101747487140,
   unpack 54 1 14367411120368943,
   unpack 53 1 1363698461234660,
   unpack 52 1 3787313375909081,
   unpack 51 1 2238175163085979,
   unpack 46 1 66403527217896,
   unpack 49 1 445078698297394,
   unpack 49 1 63098905770352,
   unpack 50 1 156931018914330,
   unpack 50 1 1105444693932690,
   unpack 50 1 897079386607860,
   unpack 49 1 51198770622888,
   unpack 49 1 554001461240164,
   unpack 51 1 2091616996845787,
   unpack 51 1 4549591040392,
   unpack 52 1 3974910061677018,
   unpack 54 1 4194641166177633,
   unpack 95 1 4840459532002725669518814823,
   unpack 89 1 468362066557365325744075626,
   unpack 84 1 639764318110811503182301,
   unpack 81 1 1943668723808063487910343,
   unpack 77 1 34901714949640133508619,
   unpack 73 1 8913070392978941944367,
   unpack 71 1 511103228264954814932,
   unpack 69 1 476490794431970360781,
   unpack 66 1 8637569951876493449,
   unpack 64 1 14940812802218987648,
   unpack 61 1 179038076613139564,
   unpack 60 1 1000248460452066724,
   unpack 60 1 213954071122196312,
   unpack 58 1 260644883043059284,
   unpack 58 1 65915761926317670,
   unpack 58 1 243239957640502216,
   unpack 58 1 63048380680450747,
   unpack 57 1 132870265118737515,
   unpack 57 1 1431276629549663,
   unpack 57 1 143593949810313417,
   unpack 57 1 9229271324244013,
   unpack 57 1 130634569617066521,
   unpack 58 1 69794928367097845,
   unpack 57 1 138493695660578545,
   unpack 57 1 11345003832488593,
   unpack 57 1 140661292651678627,
   unpack 58 1 52712583375192052,
   unpack 58 1 241452000477645996,
   unpack 58 1 35461522405677869,
   unpack 58 1 239310052264315643]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 62 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 62 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 62 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 62 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 62 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 62 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 62 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 62 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 62 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 62 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 62 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 62 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 62 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 62 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 62 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 62 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 62 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 62 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 62 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 62 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 62 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 62 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 62 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 62 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 62 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 62 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 62 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 62 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 62 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 62 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 62 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 62 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s62

namespace FermionOffset.Pt30s63

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 124 1 20633823966279326983230456482242756608

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 119 1 117825645995574415772065872983287328,
   unpack 113 1 2307599757877077149475639619226141,
   unpack 108 1 247606643256986671398929510438795,
   unpack 110 1 288576123869728484994215110459984,
   unpack 102 1 4402077668731548526640733910600,
   unpack 97 1 36228735548947153943936508795,
   unpack 105 1 6765446645723606762549236082155,
   unpack 99 1 526600697893627111392069415710,
   unpack 94 1 14877494489124911340851973631,
   unpack 91 1 2258216006059705155147030745,
   unpack 102 1 502964367223200052485544897730,
   unpack 95 1 6431158289110965005922090255,
   unpack 91 1 158307766063138168007455791,
   unpack 86 1 75970147403638541224848719,
   unpack 83 1 1129395075852068093135531,
   unpack 98 1 70369261507399835112513349767,
   unpack 92 1 4199607484819660621368982282,
   unpack 86 1 3803202030061487339213472,
   unpack 84 1 18882727928380293755874529,
   unpack 78 1 32608453215602486720370,
   unpack 76 1 68016350253859872543605,
   unpack 97 1 31555061503580007674864195059,
   unpack 86 1 58454592655540506152210709,
   unpack 86 1 16902437910775481083926704,
   unpack 79 1 564780513630816215762155,
   unpack 78 1 63212566243069940764336,
   unpack 72 1 51632198415857663875,
   unpack 71 1 589157799742553602427,
   unpack 93 1 1808469325391626073945455278,
   unpack 88 1 241160166699860248395546664,
   unpack 82 1 245992628533426663602361,
   unpack 79 1 569342989241911210710956,
   unpack 69 1 511350331417603608369,
   unpack 70 1 1056154324718532398443,
   unpack 67 1 130701717340382895879,
   unpack 66 1 58204715092390389510,
   unpack 91 1 404679290343233078664633249,
   unpack 84 1 17341448646635011121776625,
   unpack 81 1 227373589062487514686630,
   unpack 76 1 63720006172351468915636,
   unpack 71 1 103762481268479114600,
   unpack 67 1 12436560536298393454,
   unpack 62 1 823639092706023417,
   unpack 63 1 6937585204252442330,
   unpack 60 1 135146053887633824,
   unpack 88 1 29833007742147896244362387,
   unpack 83 1 9223166338316104334467609,
   unpack 78 1 50736172581924811422857,
   unpack 74 1 15266246887973347880150,
   unpack 67 1 114018944717525153090,
   unpack 65 1 27849287186494606476,
   unpack 62 1 4331339540397461434,
   unpack 62 1 3564072032317226196,
   unpack 56 1 71428825187296015,
   unpack 57 1 111402504542251225,
   unpack 86 1 1126986110061142826538671,
   unpack 81 1 2045087611541720354503762,
   unpack 76 1 17989359219416853049176,
   unpack 69 1 585271366504410527115,
   unpack 68 1 73500897268520988942,
   unpack 64 1 265324532827044962,
   unpack 62 1 602087022952067810,
   unpack 55 1 29891262829585468,
   unpack 57 1 12326931229885106,
   unpack 52 1 772787213438839,
   unpack 53 1 164680509785217,
   unpack 85 1 8266061554323053166617355,
   unpack 79 1 583389330043128731759314,
   unpack 73 1 2157727864382948363962,
   unpack 70 1 1001309339199528955328,
   unpack 66 1 60294134240611312339,
   unpack 63 1 7203943120455665410,
   unpack 58 1 243142996638344952,
   unpack 58 1 239032126371024600,
   unpack 53 1 947075540714476,
   unpack 53 1 8552738665646162,
   unpack 50 1 258510009795277,
   unpack 50 1 922443259532501,
   unpack 83 1 173622617355348786693355,
   unpack 77 1 135345556966165852214657,
   unpack 73 1 2269070374623631143127,
   unpack 65 1 2249754969954912917,
   unpack 64 1 3126796481731398780,
   unpack 61 1 533901368706434365,
   unpack 58 1 11909579818447122,
   unpack 54 1 15366840313687139,
   unpack 54 1 2626416040989205,
   unpack 48 1 253147301942848,
   unpack 50 1 63837627282741,
   unpack 45 1 642716470646,
   unpack 47 1 30918400553434,
   unpack 81 1 488152023254279397617471,
   unpack 76 1 61940123205719927486507,
   unpack 70 1 23080637487271190363,
   unpack 66 1 55721540229375397499,
   unpack 62 1 4054570113689503769,
   unpack 59 1 491715151978929896,
   unpack 55 1 7838731230970347,
   unpack 54 1 15580027530523177,
   unpack 51 1 418599655167497,
   unpack 50 1 1107356555536543,
   unpack 46 1 2529034596678,
   unpack 46 1 68325933642718,
   unpack 43 1 1506963645253,
   unpack 43 1 8706266197837,
   unpack 78 1 69238356209805522672088,
   unpack 74 1 16605115582288532877856,
   unpack 70 1 250738842550274510090,
   unpack 63 1 2188755015969372990,
   unpack 59 1 479828136740908647,
   unpack 58 1 261281687071400531,
   unpack 43 1 401300362066,
   unpack 53 1 7280159498005735,
   unpack 51 1 537110219584979,
   unpack 48 1 279257432128296,
   unpack 47 1 17714286088316,
   unpack 43 1 7062087035804,
   unpack 44 1 3085596307053,
   unpack 38 1 253331873116,
   unpack 41 1 122039934303,
   unpack 79 1 52694493727361353709750,
   unpack 72 1 4635481582276053695874,
   unpack 68 1 57027205886142316601,
   unpack 62 1 3755449252308592236,
   unpack 58 1 39299286496612873,
   unpack 57 1 131465617576951466,
   unpack 53 1 2118492359724086,
   unpack 52 1 3859768662272149,
   unpack 49 1 32355719285066,
   unpack 48 1 275983066756744,
   unpack 45 1 7033347465097,
   unpack 44 1 16427146219043,
   unpack 41 1 441594368279,
   unpack 41 1 2136214504659,
   unpack 38 1 16808536456,
   unpack 39 1 499422335599,
   unpack 79 1 53522742729386529380573,
   unpack 71 1 1884018907668721546097,
   unpack 67 1 26710450061326590812,
   unpack 61 1 549805978830558959,
   unpack 60 1 161594795618375804,
   unpack 55 1 31620375668251849,
   unpack 54 1 1267945375958361,
   unpack 49 1 490867037115569,
   unpack 50 1 172006855634647,
   unpack 46 1 70277724704627,
   unpack 46 1 13794895161873,
   unpack 42 1 3457318399084,
   unpack 42 1 490837775141,
   unpack 38 1 247955919875,
   unpack 40 1 249560188925,
   unpack 35 1 33657895325,
   unpack 37 1 15813452445,
   unpack 78 1 46059273567968868649707,
   unpack 71 1 1865762618205473274149,
   unpack 62 1 919929325418193783,
   unpack 62 1 4550877382552728743,
   unpack 59 1 112182486298267550,
   unpack 57 1 115957935307931190,
   unpack 52 1 436320358664380,
   unpack 51 1 2130159652998888,
   unpack 49 1 133439460087161,
   unpack 47 1 139348323374552,
   unpack 44 1 2555651097462,
   unpack 43 1 7778755253536,
   unpack 40 1 212713627919,
   unpack 40 1 930817708315,
   unpack 36 1 2294724112,
   unpack 37 1 127859381518,
   unpack 29 1 79151451,
   unpack 35 1 28814724089,
   unpack 76 1 1679397863355395521061,
   unpack 70 1 998388997451655400856,
   unpack 63 1 831551412219246974,
   unpack 62 1 3596744056807806289,
   unpack 59 1 52899149992075241,
   unpack 55 1 34386807862298092,
   unpack 53 1 37360376292121,
   unpack 50 1 988521927331622,
   unpack 49 1 76108409534955,
   unpack 46 1 64579453390825,
   unpack 45 1 7409409830294,
   unpack 42 1 3392833360323,
   unpack 41 1 508699215684,
   unpack 38 1 264301858650,
   unpack 38 1 41097745437,
   unpack 35 1 28679347359,
   unpack 35 1 5707762578,
   unpack 27 1 26070543,
   unpack 29 1 65244768,
   unpack 74 1 2829580252858863403833,
   unpack 69 1 471765093964593804657,
   unpack 64 1 4543109562077379134,
   unpack 61 1 2130091847618289726,
   unpack 58 1 9500598433842983,
   unpack 56 1 57435707605354733,
   unpack 53 1 1963978786102273,
   unpack 50 1 1083257893043151,
   unpack 48 1 23332156874993,
   unpack 46 1 70055545299088,
   unpack 44 1 3483596948483,
   unpack 42 1 3421031199211,
   unpack 40 1 231377637898,
   unpack 39 1 425966204124,
   unpack 36 1 13514645222,
   unpack 36 1 53638702834,
   unpack 33 1 227550338,
   unpack 33 1 7134826252,
   unpack 32 1 680842476,
   unpack 32 1 3539904603,
   unpack 75 1 4254147862783569423234,
   unpack 68 1 276808157495437479758,
   unpack 64 1 472325563703182410,
   unpack 61 1 2178704130170349879,
   unpack 58 1 10931705332921783,
   unpack 55 1 30281591462054291,
   unpack 53 1 2040548267801428,
   unpack 50 1 916976277336849,
   unpack 48 1 30007595715575,
   unpack 46 1 55546964560390,
   unpack 44 1 3684324205292,
   unpack 41 1 1697005953655,
   unpack 40 1 257302098586,
   unpack 37 1 124246553181,
   unpack 36 1 920159487,
   unpack 33 1 6564497586,
   unpack 34 1 3050027798,
   unpack 32 1 3467854335,
   unpack 32 1 951114443,
   unpack 30 1 886661782,
   unpack 32 1 154577434,
   unpack 75 1 5784993937955141299413,
   unpack 69 1 481501249464931951883,
   unpack 64 1 919184982204605652,
   unpack 61 1 2242653906048459985,
   unpack 58 1 22870408973681138,
   unpack 55 1 33769708146646945,
   unpack 52 1 840208480902318,
   unpack 50 1 941067729513449,
   unpack 48 1 67709474907172,
   unpack 46 1 57163711805368,
   unpack 43 1 2065708868285,
   unpack 41 1 2042967728440,
   unpack 38 1 61662564521,
   unpack 38 1 236788700337,
   unpack 34 1 86790180,
   unpack 35 1 29969902986,
   unpack 28 1 251915487,
   unpack 33 1 7055771094,
   unpack 32 1 3686411924,
   unpack 33 1 7109350635,
   unpack 31 1 1771808303,
   unpack 32 1 4259378907,
   unpack 75 1 8205667972595886689436,
   unpack 69 1 502400755575403187468,
   unpack 65 1 8699329559327183005,
   unpack 61 1 1828448297453249769,
   unpack 58 1 52964874519242506,
   unpack 54 1 17203020639818465,
   unpack 52 1 409110990448267,
   unpack 49 1 556736082484136,
   unpack 47 1 5006090381963,
   unpack 45 1 31568107564242,
   unpack 43 1 863190075178,
   unpack 39 1 469829490856,
   unpack 40 1 273159920832,
   unpack 36 1 68450554497,
   unpack 36 1 11001432014,
   unpack 32 1 3873549492,
   unpack 34 1 2866537268,
   unpack 30 1 102051597,
   unpack 32 1 937808029,
   unpack 31 1 480719142,
   unpack 32 1 757960373,
   unpack 30 1 175068814,
   unpack 32 1 846211480,
   unpack 73 1 689804888144910825216,
   unpack 69 1 509462981314201136883,
   unpack 65 1 8412617311336601808,
   unpack 60 1 1128960413096895469,
   unpack 57 1 7623717515580600,
   unpack 55 1 30224581691230109,
   unpack 52 1 754002227716163,
   unpack 49 1 423812590768328,
   unpack 47 1 4648077130694,
   unpack 45 1 31026752161199,
   unpack 41 1 19064755826,
   unpack 40 1 1091767962075,
   unpack 35 1 1307776186,
   unpack 37 1 134841002022,
   unpack 34 1 1926483394,
   unpack 35 1 31465701492,
   unpack 33 1 1283321679,
   unpack 33 1 7710775623,
   unpack 33 1 1803837413,
   unpack 30 1 964185551,
   unpack 27 1 120341477,
   unpack 32 1 3854511896,
   unpack 31 1 1993382287,
   unpack 31 1 2063219700,
   unpack 74 1 1570549926344036160790,
   unpack 69 1 569983948771176286912,
   unpack 65 1 6106590656039033558,
   unpack 61 1 1772574377799173078,
   unpack 58 1 70996191263093477,
   unpack 54 1 17707659963207194,
   unpack 52 1 1094975166556219,
   unpack 49 1 547829480632692,
   unpack 47 1 24034486028338,
   unpack 44 1 15366309388748,
   unpack 42 1 343726756640,
   unpack 39 1 500425702018,
   unpack 38 1 62574762258,
   unpack 34 1 15309805097,
   unpack 36 1 3677795385,
   unpack 33 1 8105464805,
   unpack 35 1 4723220819,
   unpack 34 1 16598987535,
   unpack 34 1 3883711772,
   unpack 33 1 7925495146,
   unpack 33 1 374112302,
   unpack 32 1 3540578940,
   unpack 33 1 2025539625,
   unpack 32 1 3411592877,
   unpack 32 1 316432306,
   unpack 76 1 3232659420525850083362,
   unpack 70 1 1008099810280881450604,
   unpack 65 1 1324310717332854811,
   unpack 61 1 2083743802643894606,
   unpack 58 1 53997882344864578,
   unpack 56 1 54217789309897563,
   unpack 53 1 1681485600147350,
   unpack 50 1 869522792715608,
   unpack 46 1 5665597712919,
   unpack 45 1 31630088797992,
   unpack 42 1 429663125130,
   unpack 38 1 7800892208,
   unpack 38 1 12539336996,
   unpack 37 1 133050257261,
   unpack 36 1 54306363686,
   unpack 36 1 54811963472,
   unpack 35 1 7025276515,
   unpack 34 1 15306458659,
   unpack 35 1 7893423951,
   unpack 31 1 1769612263,
   unpack 33 1 510381668,
   unpack 33 1 7544680662,
   unpack 33 1 1450561690,
   unpack 25 1 28943115,
   unpack 33 1 1030153433,
   unpack 31 1 1940926651,
   unpack 77 1 5372090717813919448067,
   unpack 71 1 1873227697452839799219,
   unpack 66 1 2975015066295465303,
   unpack 63 1 7345068801463438467,
   unpack 60 1 277823953217039821,
   unpack 56 1 63114655026765642,
   unpack 54 1 4450836321175758,
   unpack 50 1 1097830761049560,
   unpack 48 1 44804147987149,
   unpack 44 1 15180990122597,
   unpack 42 1 682473624622,
   unpack 41 1 1975221010464,
   unpack 39 1 108706438450,
   unpack 35 1 562627155,
   unpack 37 1 30544715805,
   unpack 34 1 15912092299,
   unpack 33 1 736066519,
   unpack 35 1 31427006331,
   unpack 35 1 4645587777,
   unpack 34 1 13891304612,
   unpack 34 1 2413121931,
   unpack 34 1 13438642220,
   unpack 34 1 2009603409,
   unpack 32 1 3465842277,
   unpack 34 1 1539016770,
   unpack 32 1 3247497120,
   unpack 34 1 277607802,
   unpack 78 1 9075713459646266461409,
   unpack 72 1 4009494498921322782854,
   unpack 68 1 66769340059933269524,
   unpack 64 1 15414477032966809455,
   unpack 60 1 139228684170903718,
   unpack 57 1 115413761839771948,
   unpack 54 1 1622164276765445,
   unpack 51 1 2024033567695826,
   unpack 49 1 140073384766983,
   unpack 46 1 53706188118302,
   unpack 44 1 2705177586148,
   unpack 43 1 6795030535833,
   unpack 40 1 171986012350,
   unpack 39 1 419827031277,
   unpack 37 1 11928468189,
   unpack 36 1 51877350299,
   unpack 36 1 4961665592,
   unpack 37 1 110361675736,
   unpack 37 1 30056313350,
   unpack 36 1 65109393521,
   unpack 37 1 33764308279,
   unpack 36 1 61837962534,
   unpack 36 1 616774928,
   unpack 36 1 64351800470,
   unpack 36 1 9803162175,
   unpack 35 1 30802851212,
   unpack 36 1 10862464504,
   unpack 36 1 65630054468,
   unpack 79 1 8152551140842495723227,
   unpack 74 1 14531317922958780756607,
   unpack 69 1 77821243558357784832,
   unpack 65 1 33348518123886975918,
   unpack 61 1 75523569862790570,
   unpack 58 1 232903776881284819,
   unpack 55 1 6550410699029452,
   unpack 53 1 7193790532121695,
   unpack 50 1 259713817767535,
   unpack 48 1 222515963452526,
   unpack 46 1 16172668906669,
   unpack 44 1 16096119215760,
   unpack 43 1 2025393092185,
   unpack 41 1 1950269467211,
   unpack 38 1 53712591056,
   unpack 31 1 381895986,
   unpack 36 1 55190135395,
   unpack 35 1 8390419679,
   unpack 36 1 15419000616,
   unpack 34 1 16041394745,
   unpack 32 1 3331260087,
   unpack 34 1 16138980178,
   unpack 36 1 9676736999,
   unpack 36 1 10132768791,
   unpack 36 1 9275751719,
   unpack 36 1 62039449086,
   unpack 38 1 35845732646,
   unpack 37 1 19435261044,
   unpack 35 1 28389818188,
   unpack 81 1 275826883518332171574900,
   unpack 75 1 34887323923034827009443,
   unpack 71 1 509808309262209420930,
   unpack 67 1 119609579522716633538,
   unpack 63 1 516289018999518523,
   unpack 60 1 969347223737898450,
   unpack 57 1 11884053642307966,
   unpack 55 1 28008667213704436,
   unpack 52 1 267022002052217,
   unpack 50 1 1048133342659289,
   unpack 49 1 134452550365637,
   unpack 47 1 121209642149855,
   unpack 46 1 9707572542657,
   unpack 45 1 30167980847250,
   unpack 44 1 1662387790577,
   unpack 44 1 14298841954398,
   unpack 44 1 3851696112676,
   unpack 44 1 13473932178440,
   unpack 44 1 4037710013369,
   unpack 44 1 13441854152216,
   unpack 44 1 4260948856196,
   unpack 43 1 8701569029751,
   unpack 44 1 4376990484384,
   unpack 44 1 13229298747190,
   unpack 44 1 4357930645281,
   unpack 43 1 8665206864784,
   unpack 44 1 3154723975043,
   unpack 44 1 14636217741923,
   unpack 44 1 3357151251188,
   unpack 44 1 13946159902988]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 63 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 63 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 63 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 63 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 63 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 63 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 63 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 63 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 63 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 63 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 63 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 63 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 63 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 63 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 63 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 63 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 63 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 63 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 63 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 63 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 63 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 63 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 63 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 63 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 63 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 63 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 63 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 63 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 63 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 63 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 63 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 63 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s63

namespace FermionOffset.Pt30s64

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 138 1 274224571863520493293247799005065324265472

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 132 1 565140879859792091925888742680131275280,
   unpack 126 1 13886728475248504636032892767138740429,
   unpack 121 1 2171799826984124001500143541922051914,
   unpack 123 1 1803661578855749285372190451619105423,
   unpack 115 1 38170354915949780811065853540583681,
   unpack 110 1 134055458861437984105801853904146,
   unpack 118 1 24175645373807022876541602534443797,
   unpack 112 1 4919229327654377339446062138112086,
   unpack 107 1 136094833069447654197089568649293,
   unpack 104 1 19757556054355710093013435173838,
   unpack 116 1 20551540965105529548810065499269526,
   unpack 108 1 16494278030544971147248263180779,
   unpack 104 1 139957211464229392883351746637,
   unpack 100 1 951035823356085485691530848305,
   unpack 96 1 1902230650516707753750457033,
   unpack 111 1 633191045215452804266828618159065,
   unpack 105 1 34977975935191669387291299870716,
   unpack 100 1 146415985779982773987746901322,
   unpack 98 1 239379790966463076367474798240,
   unpack 92 1 891956925321627080358194304,
   unpack 89 1 551700394112001884954648349,
   unpack 110 1 193102350010767751059214044961250,
   unpack 99 1 524741201364290535305661222546,
   unpack 99 1 106923209779226009630794111758,
   unpack 92 1 4519730918184940468099733623,
   unpack 91 1 407324616262516539284811284,
   unpack 85 1 2109462924365659193266383,
   unpack 83 1 1172211463511642431562324,
   unpack 106 1 10648935727378619242923777231696,
   unpack 101 1 2149998004418144770047901136647,
   unpack 96 1 17845673763920533527598633835,
   unpack 92 1 4817356783505015915874999766,
   unpack 85 1 2167360109331020820869524,
   unpack 83 1 9234376951519411595778675,
   unpack 81 1 1873424140591834043565897,
   unpack 79 1 511249922651621540026521,
   unpack 104 1 2626853332514806766682663407588,
   unpack 98 1 243725877451519413674875709708,
   unpack 94 1 968521652795625920923089821,
   unpack 89 1 568119316694130343340762412,
   unpack 85 1 6802800880402744386463933,
   unpack 80 1 109723298648436730598777,
   unpack 75 1 2252471840284326673169,
   unpack 76 1 61075494907621251114609,
   unpack 74 1 3761275884514419946726,
   unpack 101 1 41302971668586495675888179858,
   unpack 97 1 122075094599023588777800247112,
   unpack 91 1 268594776707474879961325143,
   unpack 87 1 136874262191999325909982212,
   unpack 80 1 996307912240710137020573,
   unpack 78 1 279826034630415736565188,
   unpack 75 1 37594849093501341575376,
   unpack 75 1 31104191772228284288607,
   unpack 68 1 229751326582395578163,
   unpack 70 1 959772475570835983931,
   unpack 100 1 273739131924961746596297234149,
   unpack 94 1 18184492012122564715990287898,
   unpack 89 1 126439187066105924690566906,
   unpack 83 1 7645922742687981048666547,
   unpack 81 1 408519925957228456915827,
   unpack 78 1 64653340469151952977846,
   unpack 75 1 3161590377308125662134,
   unpack 69 1 576782617926483872654,
   unpack 71 1 585937994322280279977,
   unpack 65 1 1695721948282024208,
   unpack 67 1 32241294547834812856,
   unpack 98 1 51454143156377138401315883773,
   unpack 93 1 7580562851490325801451370892,
   unpack 85 1 3981819378693617583706789,
   unpack 83 1 8370629754030458112352136,
   unpack 79 1 503859327031266899162364,
   unpack 76 1 62439016532270904328844,
   unpack 71 1 2233168549609904621347,
   unpack 71 1 2077345622951604299950,
   unpack 66 1 6242365606510958585,
   unpack 67 1 113501375264446488717,
   unpack 63 1 2134850493189987985,
   unpack 63 1 7899674433971162310,
   unpack 97 1 32185421407128461576738391132,
   unpack 90 1 1040149450058374613866038500,
   unpack 86 1 16066496495652943914629371,
   unpack 79 1 48526720342103054193531,
   unpack 77 1 14621470738883664885891,
   unpack 74 1 4408897287451494071504,
   unpack 71 1 69324530775830720189,
   unpack 68 1 228107965428751263330,
   unpack 67 1 17227308816609797160,
   unpack 62 1 3703927061560748850,
   unpack 63 1 132138747495505547,
   unpack 58 1 3220538597687979,
   unpack 60 1 252899717532426612,
   unpack 94 1 3496628323239561799544359753,
   unpack 89 1 517947568542645600873855889,
   unpack 83 1 1738402486682419405503515,
   unpack 79 1 476315185125026943771314,
   unpack 75 1 32494686748751276641356,
   unpack 72 1 4335970532092507233537,
   unpack 68 1 60390880844207358616,
   unpack 67 1 142731081323233206490,
   unpack 64 1 3441682862208862724,
   unpack 64 1 14464202804583775066,
   unpack 59 1 13779335311648318,
   unpack 59 1 560750151734680872,
   unpack 56 1 9133325222862983,
   unpack 56 1 66986442788422280,
   unpack 92 1 1121482331902381479948849621,
   unpack 88 1 233686107147141412759292982,
   unpack 82 1 300900083947574854663321,
   unpack 75 1 8990150165871066959110,
   unpack 72 1 852395845925436011615,
   unpack 70 1 1054275305321311929483,
   unpack 68 1 51159669590808042017,
   unpack 65 1 31789729419491359833,
   unpack 64 1 1877913675212695887,
   unpack 61 1 2207287649618433757,
   unpack 60 1 62159937953239505,
   unpack 55 1 34279650568581455,
   unpack 57 1 28501624580874840,
   unpack 47 1 107139367361529,
   unpack 54 1 1760469586543035,
   unpack 93 1 2199091938455955892464922659,
   unpack 85 1 32976627276642818894322026,
   unpack 81 1 322427130179066967225004,
   unpack 76 1 69593950495115467225286,
   unpack 71 1 448848263076563624665,
   unpack 70 1 1111330110498772155415,
   unpack 65 1 2881078789215120019,
   unpack 65 1 32906754562706797166,
   unpack 62 1 41933951670213029,
   unpack 61 1 2264145947217061744,
   unpack 58 1 32806153890013388,
   unpack 57 1 136076892383946884,
   unpack 54 1 2588137364678219,
   unpack 54 1 16490034840472288,
   unpack 51 1 502247979436557,
   unpack 52 1 3783157187335137,
   unpack 92 1 373946122066653560299817684,
   unpack 81 1 2411462545251036265708717,
   unpack 80 1 73123920998079892803813,
   unpack 74 1 605820347134909963250,
   unpack 73 1 1129094793402063522053,
   unpack 68 1 236036690579116749235,
   unpack 67 1 8286706236039447693,
   unpack 62 1 3665269215601141858,
   unpack 63 1 1494051459956100332,
   unpack 60 1 946558011896480137,
   unpack 59 1 115193477512939424,
   unpack 55 1 30952916650648412,
   unpack 55 1 5508450122535706,
   unpack 52 1 3389133296870272,
   unpack 52 1 94647438307192,
   unpack 49 1 484342256239542,
   unpack 50 1 172010291471909,
   unpack 91 1 332489741811997075101328244,
   unpack 84 1 15587683894583923700047256,
   unpack 77 1 37015861824404162458298,
   unpack 76 1 61165785563823328958780,
   unpack 71 1 109410821764763762634,
   unpack 70 1 951426079619339222118,
   unpack 65 1 3064959874193619886,
   unpack 64 1 17819208929943409215,
   unpack 62 1 1069175078622564165,
   unpack 60 1 1100181308280956204,
   unpack 57 1 12280835118015734,
   unpack 56 1 63408859046285550,
   unpack 53 1 1847870802934803,
   unpack 53 1 7200793025979154,
   unpack 49 1 80317064811947,
   unpack 50 1 1013912690121150,
   unpack 42 1 3769590802690,
   unpack 48 1 222302635586471,
   unpack 89 1 49919890674878925302556285,
   unpack 83 1 8668130310834527710290926,
   unpack 77 1 26238478579947576125871,
   unpack 75 1 31280284311128158851102,
   unpack 72 1 423052628477626491990,
   unpack 68 1 269038098040634668319,
   unpack 66 1 800516105542117929,
   unpack 63 1 8090061296795088934,
   unpack 62 1 613884992442843223,
   unpack 59 1 548033843490839961,
   unpack 58 1 61352171331108368,
   unpack 55 1 28026716032949604,
   unpack 54 1 4399537004536466,
   unpack 51 1 2044985934272856,
   unpack 50 1 39354811861130,
   unpack 47 1 109834680579686,
   unpack 48 1 51550654741699,
   unpack 45 1 30806346945087,
   unpack 46 1 16317377447997,
   unpack 87 1 23121791887306219377588797,
   unpack 82 1 3977734605487244776432557,
   unpack 77 1 25258881663195635326403,
   unpack 74 1 17593568071661585746363,
   unpack 71 1 116284386556630763285,
   unpack 69 1 468956997442731760437,
   unpack 66 1 14272643362403437940,
   unpack 63 1 9079689606936973912,
   unpack 61 1 214684061869290965,
   unpack 59 1 570401733854660761,
   unpack 57 1 24298734003079513,
   unpack 55 1 27904553304838196,
   unpack 52 1 160147255938647,
   unpack 51 1 2206595502017206,
   unpack 48 1 7817727574491,
   unpack 49 1 426824299518180,
   unpack 47 1 26961429309444,
   unpack 46 1 55136151755392,
   unpack 44 1 3067819045353,
   unpack 45 1 33705453334475,
   unpack 87 1 11493488155464395425353404,
   unpack 82 1 4366969545129444569070199,
   unpack 78 1 72078591536965738290951,
   unpack 75 1 28361723316409627056724,
   unpack 71 1 139241237855394687179,
   unpack 68 1 249775580580135701245,
   unpack 66 1 16707921924771353429,
   unpack 63 1 7701311278156426286,
   unpack 61 1 220871357331017995,
   unpack 59 1 470475137330127550,
   unpack 57 1 28248726840733557,
   unpack 54 1 14204034777087345,
   unpack 53 1 2226754970613299,
   unpack 50 1 954665041964807,
   unpack 49 1 38682755939288,
   unpack 44 1 13754774009792,
   unpack 47 1 18239718493834,
   unpack 43 1 8416723096987,
   unpack 45 1 2252468774163,
   unpack 41 1 2005011218865,
   unpack 45 1 3272178082696,
   unpack 88 1 51060465728611321782481947,
   unpack 83 1 7794820304402371722640943,
   unpack 78 1 66182801185910643384068,
   unpack 74 1 16773651900508928138613,
   unpack 71 1 347357137466999406246,
   unpack 68 1 287564884298781264192,
   unpack 65 1 3938348396743854962,
   unpack 63 1 7134777628876480710,
   unpack 61 1 457835778577231161,
   unpack 59 1 478380787222730647,
   unpack 55 1 996206889411032,
   unpack 54 1 17934269180494416,
   unpack 50 1 112291816837190,
   unpack 51 1 1898337690936884,
   unpack 48 1 219317156355215,
   unpack 48 1 276249205214191,
   unpack 43 1 878452545188,
   unpack 46 1 54056775663757,
   unpack 41 1 2176036435522,
   unpack 45 1 30447806088367,
   unpack 42 1 3960407308482,
   unpack 45 1 30555971586590,
   unpack 88 1 69336720944408053207223325,
   unpack 83 1 7272878205149321951133563,
   unpack 78 1 62363046422508552981073,
   unpack 73 1 8791287567791683168899,
   unpack 71 1 581810511779957939077,
   unpack 67 1 130533722218447897203,
   unpack 65 1 2428037735263400403,
   unpack 63 1 7314271171776990541,
   unpack 60 1 128109653411460847,
   unpack 58 1 262153971876025996,
   unpack 56 1 3971593556851890,
   unpack 51 1 2000246229320152,
   unpack 52 1 352152203332671,
   unpack 49 1 454854494731743,
   unpack 50 1 270824162001149,
   unpack 47 1 17262737543560,
   unpack 48 1 69902582116635,
   unpack 45 1 6868608235696,
   unpack 45 1 5589884991958,
   unpack 42 1 3650308168135,
   unpack 45 1 4892306178237,
   unpack 42 1 21406117020,
   unpack 45 1 2360709290123,
   unpack 86 1 12306939365990718098052995,
   unpack 82 1 3988717037542420087456247,
   unpack 78 1 62870830062344824207048,
   unpack 74 1 14937884058069751462287,
   unpack 71 1 505064933873601091386,
   unpack 68 1 250817977528121213026,
   unpack 65 1 8090419142059531353,
   unpack 62 1 3820064580298714350,
   unpack 61 1 544560588329141202,
   unpack 58 1 243917524509921316,
   unpack 54 1 310453710896915,
   unpack 53 1 8712804097715504,
   unpack 49 1 64291813554671,
   unpack 50 1 988806892065199,
   unpack 45 1 33049112652726,
   unpack 48 1 261521897312679,
   unpack 47 1 28704059327251,
   unpack 46 1 64109152713573,
   unpack 44 1 1142092668465,
   unpack 46 1 53181217472426,
   unpack 43 1 7094618361597,
   unpack 45 1 29921551836895,
   unpack 43 1 525269068512,
   unpack 44 1 15667999275189,
   unpack 88 1 76335587471873647546467223,
   unpack 82 1 4502749063004004008188053,
   unpack 78 1 45813802751990738319472,
   unpack 74 1 15250666432327409831164,
   unpack 71 1 548412875569453852685,
   unpack 67 1 146115797745743027627,
   unpack 65 1 5662692335317529325,
   unpack 62 1 4411518518299686880,
   unpack 60 1 139220038410002962,
   unpack 57 1 140245923669665249,
   unpack 55 1 5284204436623988,
   unpack 52 1 3668634348085893,
   unpack 51 1 462060187523027,
   unpack 47 1 138598442151015,
   unpack 49 1 93611914531120,
   unpack 48 1 224197964743216,
   unpack 48 1 61450535339683,
   unpack 47 1 134407650102838,
   unpack 47 1 32022014388628,
   unpack 46 1 63581879527499,
   unpack 46 1 6837537045451,
   unpack 44 1 17032603442097,
   unpack 46 1 17176625709686,
   unpack 44 1 13428264900521,
   unpack 44 1 2945275167426,
   unpack 90 1 304591797481507706877930676,
   unpack 83 1 8784489432080052503117480,
   unpack 79 1 149033402537171986618434,
   unpack 75 1 29624211455081021308366,
   unpack 71 1 468246276313125671772,
   unpack 68 1 285882216915878752014,
   unpack 66 1 16449699445378970459,
   unpack 63 1 8000742236424062655,
   unpack 59 1 63215912617736338,
   unpack 58 1 235788890245899267,
   unpack 55 1 3659400310830706,
   unpack 51 1 2169754101856414,
   unpack 49 1 40532402760015,
   unpack 50 1 1079550593412164,
   unpack 47 1 118532116189415,
   unpack 47 1 134654436018114,
   unpack 48 1 50008475107443,
   unpack 47 1 130760388823762,
   unpack 47 1 29075047779060,
   unpack 46 1 63078499023985,
   unpack 46 1 8546091634746,
   unpack 46 1 57445015993010,
   unpack 46 1 4065348626258,
   unpack 44 1 13896531434680,
   unpack 46 1 13054825115859,
   unpack 44 1 14357747165295,
   unpack 91 1 503074731992645396684328387,
   unpack 84 1 16014930276995470818893110,
   unpack 80 1 300261205110076030107201,
   unpack 76 1 62102037065137871505492,
   unpack 72 1 72320075953408531593,
   unpack 69 1 492027449906016766139,
   unpack 66 1 5296581790222696789,
   unpack 63 1 7942511648439827378,
   unpack 61 1 502142332183839549,
   unpack 58 1 235718094864695172,
   unpack 56 1 14258778931600495,
   unpack 54 1 13645294578300824,
   unpack 52 1 770776631832284,
   unpack 48 1 242414316077966,
   unpack 49 1 53391784625083,
   unpack 48 1 269368010242468,
   unpack 48 1 53669577644080,
   unpack 48 1 262562093844884,
   unpack 48 1 35049875089997,
   unpack 47 1 140488742852452,
   unpack 47 1 6161847177047,
   unpack 46 1 61109132732785,
   unpack 48 1 69014834384710,
   unpack 44 1 3662103415625,
   unpack 47 1 30815430261736,
   unpack 45 1 34645006215315,
   unpack 46 1 16720844284394,
   unpack 92 1 1194973331989911782277185029,
   unpack 85 1 32723543938437312442425646,
   unpack 81 1 604423768279629742124211,
   unpack 77 1 119305549616831484453875,
   unpack 73 1 1777833614326768093715,
   unpack 70 1 889172643949196930093,
   unpack 67 1 36583993689559342782,
   unpack 64 1 16467018724498804634,
   unpack 62 1 1035464515635946632,
   unpack 59 1 489110076359883297,
   unpack 57 1 24510242606886179,
   unpack 56 1 57610632045541464,
   unpack 53 1 902119820608089,
   unpack 49 1 539833217169876,
   unpack 51 1 472706572424069,
   unpack 48 1 278154320518707,
   unpack 49 1 68868267689401,
   unpack 49 1 474770673612409,
   unpack 49 1 25234320714088,
   unpack 49 1 481799851305636,
   unpack 49 1 91331405752810,
   unpack 48 1 264597601522776,
   unpack 49 1 63445419738295,
   unpack 48 1 280132165827620,
   unpack 48 1 34188786497090,
   unpack 46 1 63036576181530,
   unpack 48 1 52184348274251,
   unpack 49 1 475194280922947,
   unpack 93 1 2436361958667199282534684915,
   unpack 87 1 119737062643302727450885557,
   unpack 82 1 1065263190628168023832631,
   unpack 78 1 272008720025314148251821,
   unpack 74 1 3041077413610953721224,
   unpack 71 1 1899811342332313502593,
   unpack 68 1 67010429629630928380,
   unpack 65 1 33268951184102760497,
   unpack 63 1 1656075674926242694,
   unpack 61 1 1996950492692282537,
   unpack 59 1 94633908525247230,
   unpack 57 1 133857930060737353,
   unpack 56 1 15785722070683514,
   unpack 54 1 16994656443442809,
   unpack 51 1 178224527011655,
   unpack 50 1 856280573502071,
   unpack 48 1 214371016872688,
   unpack 45 1 30612397550272,
   unpack 49 1 36054117134725,
   unpack 48 1 262443550645274,
   unpack 49 1 56523315992459,
   unpack 47 1 110435370617208,
   unpack 49 1 50239844166243,
   unpack 48 1 69881002698362,
   unpack 50 1 127187019789723,
   unpack 50 1 1094520011738711,
   unpack 50 1 58821490393700,
   unpack 50 1 105593822710505,
   unpack 52 1 4134696171015555,
   unpack 94 1 1360685328303095355740483464,
   unpack 88 1 294760676932052564751063268,
   unpack 83 1 431029367943030646017477,
   unpack 80 1 927179716219910783707158,
   unpack 76 1 7181353432225177265767,
   unpack 73 1 7625003273467797712971,
   unpack 70 1 93086340644164654529,
   unpack 68 1 229139104921507499875,
   unpack 65 1 2107060829761321927,
   unpack 64 1 13868673739446914146,
   unpack 62 1 911610344190029814,
   unpack 60 1 1010390400194205480,
   unpack 59 1 94696150349762551,
   unpack 58 1 244196384495306529,
   unpack 57 1 15105727093104921,
   unpack 57 1 113466332361292481,
   unpack 56 1 665061391134666,
   unpack 56 1 68355923818786352,
   unpack 56 1 3731019151118758,
   unpack 56 1 67684482868545920,
   unpack 56 1 5344923493204039,
   unpack 56 1 65715972978298892,
   unpack 56 1 5868470149187426,
   unpack 56 1 65158964329953185,
   unpack 56 1 6081592347987533,
   unpack 56 1 66404707588172679,
   unpack 56 1 1141324700318195,
   unpack 57 1 109541487136283992,
   unpack 56 1 771040772501000,
   unpack 56 1 61767329074878078]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 64 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 64 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 64 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 64 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 64 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 64 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 64 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 64 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 64 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 64 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 64 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 64 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 64 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 64 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 64 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 64 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 64 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 64 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 64 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 64 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 64 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 64 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 64 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 64 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 64 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 64 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 64 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 64 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 64 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 64 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 64 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 64 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s64

namespace FermionOffset.Pt30s65

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 138 1 274224571863520493293247799005065324265472

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 132 1 510234664683136320303559658085682413265,
   unpack 126 1 11864131969204342129508313608946430309,
   unpack 121 1 2239905002273114099561423713677907615,
   unpack 123 1 2411396352577633905309817928649210877,
   unpack 115 1 37611177567521528360786193356191264,
   unpack 110 1 196021819828953577542241001364846,
   unpack 118 1 34045091949239861075685524735561716,
   unpack 112 1 4908315362712342607364384082266413,
   unpack 107 1 131102530219297599162502863905784,
   unpack 104 1 18083094419111186531640503151064,
   unpack 116 1 19468766944803970443539740582464877,
   unpack 109 1 150668562115807989162139816225215,
   unpack 105 1 10057606447168000092065253632594,
   unpack 99 1 583096309832497892798484648604,
   unpack 96 1 7499190716325224998684076441,
   unpack 111 1 481120676248597768384436338414780,
   unpack 104 1 19797831168790409287990949247872,
   unpack 100 1 64507388214091314382629822242,
   unpack 97 1 147864559059957095074134814250,
   unpack 92 1 590037514801344168000857532,
   unpack 89 1 520377523853616184917409778,
   unpack 110 1 209210598922440544397224581169647,
   unpack 98 1 307655025624208001331458050423,
   unpack 99 1 113915512363323421873732995910,
   unpack 92 1 3800624146530950372640718201,
   unpack 91 1 517918867061594825649391964,
   unpack 85 1 3376824884486095880131633,
   unpack 83 1 2387990438476153075214449,
   unpack 106 1 14764817752930769218330888844480,
   unpack 101 1 2161429107485299460992104977563,
   unpack 96 1 14593739395247298229868833466,
   unpack 92 1 4295541634168615743221330204,
   unpack 86 1 8355564757604863403242755,
   unpack 83 1 8060376077793445714084514,
   unpack 81 1 1831236920306991839759225,
   unpack 79 1 503428599835211582959712,
   unpack 104 1 1540789226322128978582640349386,
   unpack 98 1 257032766200956946777022726370,
   unpack 94 1 940858242103953498520883591,
   unpack 89 1 514361323932278531810940997,
   unpack 85 1 5224537160646558910902314,
   unpack 80 1 20730632324914407240902,
   unpack 76 1 11745363371072129723425,
   unpack 75 1 37509273249104530401193,
   unpack 74 1 2706290815796152968657,
   unpack 102 1 1226094568034948622503536027097,
   unpack 97 1 125195060907637111525090887546,
   unpack 91 1 157917089842412405093817783,
   unpack 87 1 142002828530380345820904658,
   unpack 80 1 1031900502371083898086269,
   unpack 78 1 276450477888002138910526,
   unpack 76 1 59914937458913278450427,
   unpack 75 1 31335573997223686421520,
   unpack 67 1 16221645999535112649,
   unpack 70 1 984981602863485751823,
   unpack 100 1 163435693970020745955896343968,
   unpack 94 1 18315091301387935297054523938,
   unpack 89 1 90891638318891796847626935,
   unpack 80 1 1172860939108769071073611,
   unpack 81 1 367567872198121734702468,
   unpack 78 1 62350129184518540715141,
   unpack 75 1 2532855591325465826414,
   unpack 64 1 2020139084587893875,
   unpack 71 1 536684882917877448286,
   unpack 65 1 3623165182274188592,
   unpack 67 1 31227564892202106571,
   unpack 98 1 51665074221334363308148955763,
   unpack 93 1 7582739653779804615843585499,
   unpack 85 1 8527513800085190858655623,
   unpack 83 1 7785162932382389569354540,
   unpack 79 1 473983500837076334029356,
   unpack 76 1 60773538737623104680250,
   unpack 72 1 3563222056321038674042,
   unpack 71 1 2089436673333539673056,
   unpack 66 1 6008705700992173382,
   unpack 67 1 116483523700409911352,
   unpack 63 1 2284840543199435787,
   unpack 63 1 7813594736373241585,
   unpack 97 1 36664042164838945690438094426,
   unpack 90 1 1030481345130226921604059547,
   unpack 85 1 85543824309223137590326,
   unpack 80 1 205317608973271129420549,
   unpack 77 1 25177035943056391992145,
   unpack 73 1 1291691395108372445183,
   unpack 71 1 189627876491774022457,
   unpack 67 1 131942532376526014844,
   unpack 67 1 18272263256792944426,
   unpack 63 1 7446574609716879932,
   unpack 63 1 197560568825570588,
   unpack 56 1 54706980106418323,
   unpack 60 1 269740878378742078,
   unpack 94 1 4118172413059432893620634677,
   unpack 89 1 502247129507700155762419277,
   unpack 83 1 2248036372341562941121290,
   unpack 78 1 275868790906987404751342,
   unpack 74 1 16690848717615125348311,
   unpack 72 1 4303751674402460448594,
   unpack 67 1 20094506357576293456,
   unpack 67 1 143468013277702890162,
   unpack 64 1 1687152213252927178,
   unpack 64 1 14295929274758349915,
   unpack 60 1 211999383054551258,
   unpack 59 1 574030453355291927,
   unpack 56 1 15949124791168612,
   unpack 56 1 66160750357200196,
   unpack 91 1 173869296520039249952727474,
   unpack 87 1 138809360565598942425609892,
   unpack 82 1 753248740065295373682998,
   unpack 74 1 14600423044144165386380,
   unpack 73 1 1960312789839844878493,
   unpack 70 1 1104744752722284415616,
   unpack 68 1 50306225629542803328,
   unpack 65 1 31026192985677798509,
   unpack 64 1 1827168645125730590,
   unpack 62 1 3534668702332928131,
   unpack 60 1 117640733857491183,
   unpack 57 1 110014985693102080,
   unpack 56 1 247585611986508,
   unpack 51 1 2080879838613828,
   unpack 54 1 3358526164432205,
   unpack 92 1 362021437167777336887076536,
   unpack 84 1 15273515696994338971663822,
   unpack 81 1 531007006459412093995217,
   unpack 76 1 59698533020502092550495,
   unpack 72 1 1140628657363611445976,
   unpack 70 1 1077688174606823615112,
   unpack 66 1 16217393154851005883,
   unpack 65 1 29524740737321598002,
   unpack 63 1 1976675697290470531,
   unpack 61 1 2118360580531519683,
   unpack 59 1 136115050667101478,
   unpack 57 1 128529395643159616,
   unpack 54 1 1861377547931184,
   unpack 54 1 15213148888664918,
   unpack 51 1 430807931110651,
   unpack 51 1 2193445126932466,
   unpack 92 1 1105872004198275259235431623,
   unpack 83 1 8601484245095256316828541,
   unpack 80 1 276013927887876681121966,
   unpack 73 1 7813195163874618572183,
   unpack 73 1 1340669967262938536674,
   unpack 68 1 221633676235720912207,
   unpack 67 1 21269012399356577885,
   unpack 62 1 3948710768138803349,
   unpack 63 1 1875057399079770755,
   unpack 60 1 955891485861670992,
   unpack 59 1 129752040224756098,
   unpack 56 1 55089771197088866,
   unpack 55 1 8294596813171747,
   unpack 51 1 1997096305451353,
   unpack 52 1 827993502500632,
   unpack 49 1 441181389815168,
   unpack 49 1 59314929763222,
   unpack 90 1 94848247027995312275599341,
   unpack 84 1 19281741736463151084954998,
   unpack 78 1 298361897536359717392850,
   unpack 76 1 64244547147053536493881,
   unpack 68 1 227228156508698684240,
   unpack 70 1 946318133574793376100,
   unpack 64 1 1220294444039577435,
   unpack 64 1 16996325697465252499,
   unpack 61 1 184290581116088655,
   unpack 60 1 1018873619958359118,
   unpack 57 1 10773374888772803,
   unpack 56 1 60424253301589331,
   unpack 52 1 523191841538232,
   unpack 52 1 4489533573372238,
   unpack 47 1 15710183501303,
   unpack 50 1 846022305559109,
   unpack 46 1 55279222227321,
   unpack 47 1 115926942316176,
   unpack 89 1 116931059988768897071783236,
   unpack 83 1 9564273697947377960207659,
   unpack 76 1 67213498532507561537,
   unpack 75 1 28526984068163315063800,
   unpack 72 1 621134102551465866032,
   unpack 68 1 245814912054619854811,
   unpack 66 1 5996624935186404498,
   unpack 63 1 7354512026135480382,
   unpack 62 1 873402679690961932,
   unpack 59 1 519846131975041461,
   unpack 58 1 63769447949244077,
   unpack 54 1 15931533574205500,
   unpack 53 1 656460491231892,
   unpack 50 1 988374786717350,
   unpack 50 1 183653331208778,
   unpack 44 1 17124103059064,
   unpack 47 1 22841055930870,
   unpack 43 1 1066112799244,
   unpack 46 1 15382584172550,
   unpack 87 1 38090632429610680477476240,
   unpack 81 1 2404298298952839667883828,
   unpack 77 1 15563371088713426308876,
   unpack 74 1 16060328232977176004817,
   unpack 71 1 342275500837271168962,
   unpack 68 1 281333486388396134608,
   unpack 66 1 16168378939991846492,
   unpack 63 1 8331286268532483291,
   unpack 61 1 334086336551859936,
   unpack 59 1 514019512429168646,
   unpack 57 1 25580081406568752,
   unpack 54 1 17977207488839474,
   unpack 52 1 507328080874306,
   unpack 51 1 1835122394336514,
   unpack 48 1 63221249088121,
   unpack 48 1 227263705069310,
   unpack 46 1 13733252430315,
   unpack 46 1 53006383837409,
   unpack 44 1 3474679768563,
   unpack 45 1 32097262353664,
   unpack 86 1 5303852093957183873475975,
   unpack 82 1 3910887831849451870961799,
   unpack 77 1 10691136911529712832178,
   unpack 74 1 16207531975187119090594,
   unpack 71 1 395090489054005512544,
   unpack 68 1 233625477607006253689,
   unpack 65 1 3651918880291169525,
   unpack 63 1 7195321548839360518,
   unpack 61 1 392990244964370961,
   unpack 59 1 447637598247201450,
   unpack 57 1 33694497235104284,
   unpack 54 1 14226522732526897,
   unpack 52 1 879909201702787,
   unpack 49 1 501068267298386,
   unpack 49 1 92534546010642,
   unpack 40 1 1073333341616,
   unpack 46 1 379786903684,
   unpack 43 1 7382270596676,
   unpack 45 1 743527228934,
   unpack 41 1 1895952030282,
   unpack 45 1 1148576201270,
   unpack 87 1 11056872493352075469405466,
   unpack 83 1 7259351548229487146462066,
   unpack 77 1 11948647848280583955570,
   unpack 73 1 8545881162538337705295,
   unpack 70 1 43504937828326612098,
   unpack 68 1 246499618566287734633,
   unpack 65 1 5591820249867777798,
   unpack 62 1 4383949944639410965,
   unpack 60 1 99553378678725660,
   unpack 59 1 452976220992232551,
   unpack 56 1 17345179529960463,
   unpack 54 1 15740952328956759,
   unpack 50 1 142907175435896,
   unpack 50 1 1109345673729472,
   unpack 48 1 233089419743020,
   unpack 48 1 243254965177850,
   unpack 45 1 31298762203692,
   unpack 46 1 60551237158682,
   unpack 42 1 3787927262845,
   unpack 45 1 31272857939168,
   unpack 43 1 8199387960984,
   unpack 45 1 31756429240115,
   unpack 87 1 4860696566422511853168989,
   unpack 82 1 4222591606237377441404331,
   unpack 77 1 8222266390354160945024,
   unpack 73 1 8341308169404942311749,
   unpack 70 1 160120050227816479173,
   unpack 67 1 121993720368807138242,
   unpack 65 1 5996295372371541189,
   unpack 62 1 3982599096406265741,
   unpack 60 1 120534984015443929,
   unpack 58 1 226334433709063112,
   unpack 56 1 9644054213840279,
   unpack 51 1 2140608268202684,
   unpack 52 1 886552429569273,
   unpack 47 1 9438401549115,
   unpack 49 1 19710200822734,
   unpack 46 1 6878883174598,
   unpack 47 1 20382037668329,
   unpack 44 1 1697507234735,
   unpack 45 1 8238336307662,
   unpack 44 1 654737249996,
   unpack 45 1 3073424577590,
   unpack 44 1 2720781171546,
   unpack 45 1 7114657013330,
   unpack 85 1 4149770507845966460441877,
   unpack 81 1 2098883994142768282482391,
   unpack 77 1 19214425298300225310647,
   unpack 74 1 14299967361920053783070,
   unpack 71 1 563134162780910180178,
   unpack 67 1 146885008933260873216,
   unpack 64 1 2038470035981886706,
   unpack 62 1 3633981500699878103,
   unpack 60 1 139010732619775237,
   unpack 58 1 221691504384764600,
   unpack 55 1 7587546267431150,
   unpack 53 1 6857823218769454,
   unpack 50 1 217315260990012,
   unpack 49 1 513505527170162,
   unpack 46 1 6048483165805,
   unpack 48 1 226590381290396,
   unpack 46 1 12059778897223,
   unpack 47 1 107986355268341,
   unpack 41 1 341489022117,
   unpack 46 1 54402745378706,
   unpack 44 1 16052569896858,
   unpack 45 1 26898165984065,
   unpack 41 1 1897234818172,
   unpack 43 1 279992351227,
   unpack 88 1 75177085439428071402991782,
   unpack 81 1 2377287126009334834410838,
   unpack 77 1 12696248792340961125248,
   unpack 73 1 7901031337846462117552,
   unpack 69 1 92231393354104753137,
   unpack 67 1 124147944596891445166,
   unpack 65 1 4635890509249047905,
   unpack 62 1 4345245974893887369,
   unpack 58 1 500502122343164,
   unpack 57 1 137099500851401261,
   unpack 55 1 2481976305542509,
   unpack 51 1 173383462164701,
   unpack 51 1 480097858149274,
   unpack 48 1 273522692329757,
   unpack 48 1 50038617796724,
   unpack 48 1 249566569450244,
   unpack 48 1 67655510446238,
   unpack 47 1 118486607754540,
   unpack 46 1 1913398204699,
   unpack 46 1 53704796666587,
   unpack 46 1 13076970197553,
   unpack 39 1 459998278197,
   unpack 45 1 8276636040188,
   unpack 45 1 7098168552291,
   unpack 45 1 26853870936929,
   unpack 89 1 23465476477574525134658094,
   unpack 83 1 7563892095616774641141110,
   unpack 78 1 59622174320990197518715,
   unpack 74 1 17670485476982916343230,
   unpack 71 1 573864526476615765122,
   unpack 68 1 294604939284296015737,
   unpack 65 1 3006978774642091576,
   unpack 61 1 1992105245089997452,
   unpack 60 1 72298250146773832,
   unpack 57 1 133260452862361729,
   unpack 54 1 14550420694227347,
   unpack 54 1 17123813245389116,
   unpack 52 1 3892313395466031,
   unpack 51 1 1713295079455758,
   unpack 42 1 924127018834,
   unpack 47 1 109293888446377,
   unpack 47 1 17264224537443,
   unpack 47 1 136060317047187,
   unpack 45 1 1855487800193,
   unpack 46 1 67937864636996,
   unpack 44 1 785410484608,
   unpack 46 1 58054999370353,
   unpack 45 1 4219369651331,
   unpack 42 1 9360958900,
   unpack 45 1 356859957925,
   unpack 46 1 13947790881164,
   unpack 90 1 17088188685861709477516613,
   unpack 84 1 15338177001812086577763383,
   unpack 79 1 63561240042142145828679,
   unpack 75 1 36899866454564474183914,
   unpack 72 1 1041442783410868618033,
   unpack 68 1 240177353472705862411,
   unpack 66 1 13130288758978025219,
   unpack 63 1 7675674957199105099,
   unpack 59 1 28036146379343959,
   unpack 57 1 115529899157573846,
   unpack 56 1 3518653673148647,
   unpack 49 1 445727984671897,
   unpack 53 1 1987045879958953,
   unpack 50 1 34601273028961,
   unpack 50 1 140339300810007,
   unpack 48 1 275505116825872,
   unpack 48 1 38078421700723,
   unpack 48 1 277158841757873,
   unpack 48 1 44435560914879,
   unpack 48 1 216134805403866,
   unpack 47 1 1464407510265,
   unpack 46 1 58780301942969,
   unpack 47 1 10091450247710,
   unpack 45 1 1286840788095,
   unpack 46 1 16027023652237,
   unpack 43 1 20170532167,
   unpack 45 1 34514573594569,
   unpack 91 1 274939748164654733733171186,
   unpack 85 1 32874924956730509147909619,
   unpack 80 1 182838233015874637609312,
   unpack 76 1 69915263661613103742291,
   unpack 72 1 518704855709660016230,
   unpack 69 1 540970575712296349366,
   unpack 66 1 15450846215361790686,
   unpack 63 1 8877717152710196814,
   unpack 61 1 446253846385140475,
   unpack 59 1 493248871651217200,
   unpack 57 1 27018062033397569,
   unpack 54 1 16319797148081735,
   unpack 54 1 3909760721147389,
   unpack 45 1 31222924752951,
   unpack 48 1 4386292221640,
   unpack 49 1 424689519528570,
   unpack 48 1 35897931202811,
   unpack 47 1 113950510898409,
   unpack 48 1 10858480085699,
   unpack 47 1 129282908816970,
   unpack 48 1 39076445979506,
   unpack 46 1 52845671728804,
   unpack 48 1 50093087455314,
   unpack 46 1 57763068743899,
   unpack 47 1 16381271097844,
   unpack 47 1 26768219747772,
   unpack 46 1 5731184819504,
   unpack 44 1 4334537502,
   unpack 92 1 200975361791588766043943385,
   unpack 86 1 76085710555744529349962242,
   unpack 81 1 448698230824390739553117,
   unpack 78 1 236111800734993553745655,
   unpack 73 1 913706095522554727919,
   unpack 70 1 1112877518564889137860,
   unpack 67 1 12916269219099687835,
   unpack 65 1 29352447965176992411,
   unpack 63 1 2154181886874169514,
   unpack 61 1 1874047068291781116,
   unpack 58 1 2711651734150247,
   unpack 57 1 130452150366937397,
   unpack 55 1 2797130181247329,
   unpack 54 1 15259951483764803,
   unpack 51 1 174398776580448,
   unpack 50 1 1059111189620551,
   unpack 49 1 484517369507302,
   unpack 48 1 23866140759994,
   unpack 46 1 8515111781352,
   unpack 48 1 275030807461116,
   unpack 49 1 131358880958604,
   unpack 46 1 2938854126857,
   unpack 46 1 15951204275820,
   unpack 48 1 64372781723620,
   unpack 49 1 27191678911811,
   unpack 50 1 1012226475977897,
   unpack 50 1 274233367622098,
   unpack 50 1 273924824686924,
   unpack 52 1 4338713964329040,
   unpack 94 1 1009764107538435896871320464,
   unpack 88 1 261792140437078991670017914,
   unpack 83 1 2296117642102443598726848,
   unpack 79 1 566935447294197901255407,
   unpack 76 1 17824257295453798962494,
   unpack 72 1 4691230780066484498749,
   unpack 70 1 196656673631260597057,
   unpack 67 1 125678640623966908451,
   unpack 65 1 1425192450104333473,
   unpack 63 1 8139841271180616231,
   unpack 62 1 1086521799123722456,
   unpack 60 1 941929623285422661,
   unpack 59 1 129498103561737665,
   unpack 58 1 229338069373309432,
   unpack 57 1 21210923915693052,
   unpack 57 1 108479913448344566,
   unpack 56 1 7242838406540675,
   unpack 56 1 61024801508362984,
   unpack 56 1 13052138979945306,
   unpack 56 1 58510515361914483,
   unpack 56 1 14495870021300691,
   unpack 56 1 56053103540596786,
   unpack 56 1 16450634673809214,
   unpack 56 1 54273927950383184,
   unpack 56 1 17801454934272449,
   unpack 56 1 54317036318934135,
   unpack 56 1 15278562819290144,
   unpack 56 1 56546845436335022,
   unpack 56 1 15837895321992537,
   unpack 55 1 30264323338333640]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 65 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 65 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 65 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 65 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 65 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 65 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 65 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 65 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 65 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 65 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 65 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 65 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 65 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 65 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 65 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 65 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 65 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 65 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 65 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 65 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 65 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 65 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 65 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 65 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 65 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 65 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 65 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 65 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 65 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 65 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 65 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 65 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s65

namespace FermionOffset.Pt30s66

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 141 1 2393796574908163946345982392040522594123776

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 135 1 300829068675963551492997229215866459402,
   unpack 130 1 250746334652401031071986787323646731441,
   unpack 124 1 20645813314517835196187017915243140946,
   unpack 126 1 18949739382211064884617868648582623406,
   unpack 118 1 323124733510548154658304742360453167,
   unpack 113 1 49997318027943505829406026212128,
   unpack 121 1 479716215739140612181889033985949167,
   unpack 115 1 36089714936108492472163511608681412,
   unpack 109 1 536889134035893091490155894713852,
   unpack 107 1 143018607592735124201919932803698,
   unpack 119 1 155452756214503616333359374448527447,
   unpack 112 1 1116497145227441767715269463614983,
   unpack 107 1 621117430538441581957627229795,
   unpack 102 1 4083630924067624314338799157099,
   unpack 99 1 130686949129012385938281033456,
   unpack 115 1 5528877483050564335182582912597446,
   unpack 106 1 63691032152724483113243126836398,
   unpack 104 1 2094103466588940912797002357455,
   unpack 100 1 1086459055452819020688856450768,
   unpack 93 1 689499405536958507090414029,
   unpack 92 1 3863111900940220339319408260,
   unpack 114 1 4865917972672428004502779436688435,
   unpack 105 1 5859870614887686250067678826112,
   unpack 102 1 33715758433512484124606718687,
   unpack 93 1 7513238394906585648168124503,
   unpack 94 1 3921610794904831413096824516,
   unpack 89 1 98156054964475348069739718,
   unpack 84 1 2272330558375235751311887,
   unpack 110 1 282237711462522493733914816449460,
   unpack 105 1 30703956482849406412345748731067,
   unpack 99 1 85975194083562207949733987208,
   unpack 95 1 36854875988340186765922865405,
   unpack 88 1 279078009443811920723497367,
   unpack 87 1 118669929284239885225416446,
   unpack 84 1 18179147670470949714736035,
   unpack 82 1 4472818278488390048489037,
   unpack 108 1 55698800710158547700560324476092,
   unpack 101 1 2469166060427523731935195874810,
   unpack 98 1 58757441552377992124931548975,
   unpack 92 1 3872456215589276081184478924,
   unpack 88 1 46269844464405192190709432,
   unpack 84 1 1916810868378871129135530,
   unpack 81 1 592222779553230765760587,
   unpack 78 1 242355649007410851079527,
   unpack 77 1 784359250981454625418,
   unpack 105 1 9028386157107148210193626665480,
   unpack 100 1 1060932965836636077857903038832,
   unpack 95 1 8763170860219995045459461225,
   unpack 90 1 1213032978737378126433599181,
   unpack 84 1 16952461058782136079634609,
   unpack 81 1 2323542626799999460042255,
   unpack 79 1 475029911878706962860706,
   unpack 78 1 254156193305475553386799,
   unpack 73 1 1291537015704284555475,
   unpack 73 1 8597449729686370761074,
   unpack 102 1 449365809277848392593617297297,
   unpack 98 1 254223278213027526108572351873,
   unpack 92 1 273749574585039445872481456,
   unpack 87 1 121050275082071879138286819,
   unpack 83 1 896658021492526823596883,
   unpack 80 1 57414953959967026621836,
   unpack 78 1 12525115963644366173936,
   unpack 73 1 8274183243210574202574,
   unpack 74 1 3536162337888823576995,
   unpack 69 1 518087999115949839865,
   unpack 70 1 264317752326809353906,
   unpack 100 1 97035280370594250890136799536,
   unpack 95 1 37573032378779332585005414787,
   unpack 90 1 307443220911243972586139112,
   unpack 85 1 37683359772247233110789931,
   unpack 82 1 3653571171230253134369310,
   unpack 79 1 459812954198905890671472,
   unpack 75 1 8550322817889385368638,
   unpack 74 1 16518637650323762111218,
   unpack 71 1 266458556608677255814,
   unpack 70 1 959597680148340140870,
   unpack 67 1 35060593377447491102,
   unpack 66 1 58506472670089361362,
   unpack 98 1 78465006717960020997026617814,
   unpack 93 1 9214188066364517058280877299,
   unpack 88 1 58710471870426314244492503,
   unpack 81 1 1920135351386211438837536,
   unpack 78 1 46148223661321156849621,
   unpack 72 1 3735247249154503999970,
   unpack 75 1 8998209248456741473660,
   unpack 72 1 3608907235429285088939,
   unpack 70 1 45754444965072488922,
   unpack 68 1 231191509350911748278,
   unpack 66 1 5517867221633159007,
   unpack 63 1 7257851181214444324,
   unpack 62 1 533471646485845774,
   unpack 95 1 1131176417759201987296205000,
   unpack 92 1 3782364679441720912242588308,
   unpack 87 1 35116219268556894269183468,
   unpack 80 1 151308654749844498528665,
   unpack 77 1 14973380189153581712391,
   unpack 74 1 17070962785955371700679,
   unpack 72 1 11587080380494505237,
   unpack 71 1 1918403593153408228309,
   unpack 68 1 39891145724395967128,
   unpack 67 1 130030030499549039918,
   unpack 64 1 3345374940394549773,
   unpack 63 1 7231137063265424659,
   unpack 60 1 268315731106596117,
   unpack 59 1 491227743654890419,
   unpack 95 1 9346434827806738894699898844,
   unpack 90 1 1171821913075059910375153329,
   unpack 85 1 7025977788980887903402687,
   unpack 78 1 300879824613300892004790,
   unpack 76 1 3832758169393779574127,
   unpack 73 1 8871948314722242159413,
   unpack 72 1 948337773015646065597,
   unpack 68 1 251855864087337049276,
   unpack 68 1 62465190625734760313,
   unpack 65 1 34169426574684505437,
   unpack 63 1 49418613252974705,
   unpack 61 1 1768243558707918813,
   unpack 60 1 274993796576621736,
   unpack 54 1 15756891809570014,
   unpack 57 1 29528245357496584,
   unpack 94 1 825809750445996062554527339,
   unpack 89 1 584385829503620135113686384,
   unpack 82 1 178530178931339402710801,
   unpack 79 1 571225968020597437734641,
   unpack 75 1 2720178081894841319246,
   unpack 74 1 14360050101211426868457,
   unpack 69 1 126423018026151944812,
   unpack 69 1 444161694913628367535,
   unpack 66 1 14619858828300074376,
   unpack 65 1 29991946800646270661,
   unpack 61 1 17478160451894689,
   unpack 61 1 1780377730628054289,
   unpack 57 1 2834220793617220,
   unpack 57 1 121400148069428389,
   unpack 53 1 699860333113417,
   unpack 55 1 28872816420308930,
   unpack 94 1 2649612928528813522198705780,
   unpack 88 1 253191435522558276016264043,
   unpack 82 1 631180686844767628567632,
   unpack 78 1 246351245450503726825205,
   unpack 76 1 9065784087942309603554,
   unpack 70 1 1173080520605331561474,
   unpack 70 1 64810903866518185476,
   unpack 66 1 58577715175910556689,
   unpack 66 1 9337993797362658418,
   unpack 63 1 8878782408476918962,
   unpack 62 1 779183406320421919,
   unpack 59 1 475873968618456950,
   unpack 58 1 67456470438659825,
   unpack 54 1 17313733591954706,
   unpack 55 1 7163093073965283,
   unpack 49 1 550461093384175,
   unpack 52 1 575700277733707,
   unpack 93 1 1235779851775690486305429338,
   unpack 87 1 118761860571939875467040690,
   unpack 79 1 50342658289572659323223,
   unpack 78 1 298702872044079377184857,
   unpack 74 1 2125395232708576493629,
   unpack 72 1 4404815888596072007965,
   unpack 69 1 146097595787638650590,
   unpack 67 1 138611330899637175126,
   unpack 65 1 6932243531857421659,
   unpack 63 1 8738842733369233667,
   unpack 61 1 524516531209839642,
   unpack 59 1 502154856655718939,
   unpack 56 1 7826258291950556,
   unpack 55 1 30124289138538398,
   unpack 52 1 481868535579487,
   unpack 52 1 4093925960116066,
   unpack 42 1 109447009759,
   unpack 50 1 984947590740203,
   unpack 92 1 1019814684155349395509511922,
   unpack 86 1 68574419084174990484507244,
   unpack 81 1 542598434252515973979146,
   unpack 78 1 247095438424436188403394,
   unpack 75 1 6311070825505526169630,
   unpack 71 1 1924248652151941489644,
   unpack 69 1 81573341861914971727,
   unpack 66 1 66589793445074227751,
   unpack 65 1 6645902371371173033,
   unpack 62 1 4513625794070772171,
   unpack 61 1 504081921018452713,
   unpack 58 1 218729745881836373,
   unpack 56 1 11046396247471324,
   unpack 53 1 7474658265035140,
   unpack 53 1 2165659187025525,
   unpack 50 1 971915369504109,
   unpack 50 1 73876990321231,
   unpack 45 1 473456245950,
   unpack 49 1 106595999597025,
   unpack 91 1 561507279777299660573476088,
   unpack 86 1 66274259464551200352602296,
   unpack 81 1 342372701347046301958162,
   unpack 78 1 231470020010263315359054,
   unpack 74 1 1223844480365129789379,
   unpack 71 1 1936443494522391086161,
   unpack 68 1 25445823114504506755,
   unpack 66 1 71682275024656301717,
   unpack 64 1 2939889910593693387,
   unpack 62 1 4272833431889441423,
   unpack 60 1 260920790444003873,
   unpack 58 1 233580122526246114,
   unpack 54 1 1379603107995840,
   unpack 54 1 14658913106657939,
   unpack 49 1 500146684766607,
   unpack 51 1 1690904381210567,
   unpack 49 1 524700251134157,
   unpack 49 1 517872386584355,
   unpack 46 1 60696392573797,
   unpack 48 1 270141458254089,
   unpack 90 1 114885661491924781326342166,
   unpack 85 1 38509134839821017364441149,
   unpack 81 1 246331877307871636455571,
   unpack 77 1 129416233242490575340581,
   unpack 74 1 3264052524189710943942,
   unpack 71 1 1826927367420339481694,
   unpack 68 1 45691243527809936394,
   unpack 66 1 57918534380632929425,
   unpack 64 1 3242971941431669983,
   unpack 62 1 3585659389987311670,
   unpack 59 1 4458065198101262,
   unpack 57 1 117853465992616050,
   unpack 55 1 6168893914892226,
   unpack 51 1 281667532393461,
   unpack 52 1 319613282338356,
   unpack 50 1 257940555786130,
   unpack 50 1 123118669977537,
   unpack 47 1 14618854100594,
   unpack 48 1 23999577257552,
   unpack 46 1 2902827269516,
   unpack 48 1 58359340924500,
   unpack 89 1 77644377050825983251006869,
   unpack 85 1 31444501202538081348685620,
   unpack 81 1 521056489139379813306203,
   unpack 77 1 122381016003754327050009,
   unpack 73 1 1533510516651521453721,
   unpack 70 1 1029451676639989672245,
   unpack 68 1 47499799265703538037,
   unpack 66 1 56626436922197145433,
   unpack 63 1 1107455448089922308,
   unpack 61 1 2223291549613482782,
   unpack 59 1 43363813057331574,
   unpack 56 1 66737809271632980,
   unpack 54 1 3469879568206036,
   unpack 53 1 8828347780018948,
   unpack 51 1 1759105098428851,
   unpack 51 1 1795071524861124,
   unpack 47 1 7253012288462,
   unpack 49 1 456160033595279,
   unpack 46 1 56215855386023,
   unpack 48 1 255783985524513,
   unpack 45 1 30319990788874,
   unpack 47 1 124823797742167,
   unpack 88 1 41966228607467946834408543,
   unpack 84 1 17908778470624679039427608,
   unpack 81 1 604257884508285622402277,
   unpack 77 1 116134200734361985322831,
   unpack 73 1 1521969763496886797566,
   unpack 70 1 973101424789795928875,
   unpack 67 1 12486853102801698673,
   unpack 65 1 32226272644965433493,
   unpack 63 1 885185184250998087,
   unpack 61 1 1952387647172895308,
   unpack 58 1 17610895339451651,
   unpack 56 1 71280774397119796,
   unpack 53 1 67035260617246,
   unpack 50 1 227888964235526,
   unpack 52 1 1048320055233108,
   unpack 47 1 126762112240165,
   unpack 50 1 223923570874764,
   unpack 45 1 1743668737533,
   unpack 48 1 40228227989905,
   unpack 44 1 14048982033933,
   unpack 47 1 19576324421409,
   unpack 45 1 33594431084417,
   unpack 47 1 17883932078832,
   unpack 88 1 42811574954848949319949668,
   unpack 84 1 17410767294123582285309112,
   unpack 80 1 55852782484066882456033,
   unpack 77 1 114209463050428368225363,
   unpack 73 1 1979399904969842505069,
   unpack 69 1 518844143256329435040,
   unpack 67 1 23964878077993825882,
   unpack 65 1 29055015503159335817,
   unpack 62 1 92560206664211582,
   unpack 60 1 1128535684886487052,
   unpack 58 1 46403007111253113,
   unpack 55 1 32007913537519774,
   unpack 52 1 586556910749690,
   unpack 50 1 992038560212467,
   unpack 45 1 34012054575469,
   unpack 51 1 1926247209650200,
   unpack 48 1 5341845033349,
   unpack 50 1 861549571551582,
   unpack 44 1 14953754724300,
   unpack 49 1 428311079523541,
   unpack 47 1 26968031834875,
   unpack 47 1 110041588660668,
   unpack 47 1 30594394032913,
   unpack 47 1 119657136249942,
   unpack 90 1 192549801967154901892837086,
   unpack 85 1 29133975416300883597846984,
   unpack 80 1 188803131669783807595479,
   unpack 76 1 70437764283079744385530,
   unpack 72 1 478634606835291972213,
   unpack 69 1 503945555229036807067,
   unpack 67 1 15005107354472580510,
   unpack 65 1 28374467907551718630,
   unpack 61 1 263865557670226923,
   unpack 59 1 514423823152991826,
   unpack 58 1 37473176090624101,
   unpack 52 1 4269629555178030,
   unpack 50 1 1082371753460682,
   unpack 52 1 3565302404416756,
   unpack 52 1 937709968217351,
   unpack 50 1 1020602140707640,
   unpack 51 1 371206449181610,
   unpack 50 1 964894011772459,
   unpack 49 1 27652763940697,
   unpack 49 1 504861159134883,
   unpack 49 1 95863577234635,
   unpack 48 1 224609267003745,
   unpack 48 1 23935633674229,
   unpack 45 1 28370057076491,
   unpack 46 1 3263441149545,
   unpack 91 1 133792298022961166252968342,
   unpack 85 1 38664494431926143822606244,
   unpack 79 1 111887451698179589384349,
   unpack 77 1 123852780476450667150874,
   unpack 74 1 4511019202211941453203,
   unpack 71 1 1866876749628885991247,
   unpack 67 1 25671356485192015722,
   unpack 60 1 1144373553980715189,
   unpack 62 1 700767090477915587,
   unpack 60 1 1033516008041639194,
   unpack 56 1 57871732964341321,
   unpack 56 1 66370735254873867,
   unpack 50 1 1096873593000836,
   unpack 52 1 4360015595154736,
   unpack 50 1 1052486185514543,
   unpack 52 1 3551523133309636,
   unpack 50 1 224856209359956,
   unpack 51 1 1766777284197698,
   unpack 49 1 133961383553854,
   unpack 50 1 1058396152987354,
   unpack 49 1 113146796847122,
   unpack 49 1 558956798795985,
   unpack 49 1 26714793396321,
   unpack 49 1 500868484808287,
   unpack 49 1 43806076143787,
   unpack 49 1 467424021303287,
   unpack 93 1 1519763750134233309233054374,
   unpack 87 1 128749641140269225516743105,
   unpack 81 1 213363001151345853601227,
   unpack 78 1 249581979165845380505665,
   unpack 74 1 754530067450776488548,
   unpack 70 1 1005839242636355115691,
   unpack 68 1 49144042759242885219,
   unpack 65 1 28230552161905968353,
   unpack 62 1 959160894113337780,
   unpack 59 1 478422168822514136,
   unpack 59 1 118384986081015086,
   unpack 55 1 27672916643083433,
   unpack 55 1 4553073067704987,
   unpack 53 1 1988806314692634,
   unpack 52 1 148661745120787,
   unpack 49 1 469607357695003,
   unpack 51 1 249647500240592,
   unpack 50 1 1055863965760117,
   unpack 51 1 539793347045568,
   unpack 50 1 967378559307696,
   unpack 50 1 12891926748398,
   unpack 50 1 929417899705545,
   unpack 50 1 116206850173358,
   unpack 49 1 551594498105935,
   unpack 50 1 147546879027665,
   unpack 50 1 888370562581974,
   unpack 51 1 526163078128441,
   unpack 94 1 12780739289064474292945740,
   unpack 88 1 292498616773555508765520049,
   unpack 83 1 301151212287029023580216,
   unpack 79 1 587907388062152729419814,
   unpack 76 1 14473963545070583175181,
   unpack 72 1 3968185815736366446127,
   unpack 67 1 17527790901942515473,
   unpack 66 1 57674851315948281265,
   unpack 63 1 1036342076970893910,
   unpack 62 1 3572597461565050133,
   unpack 59 1 63222459918654152,
   unpack 58 1 218307249280482006,
   unpack 56 1 708611323874464,
   unpack 53 1 8166034530968884,
   unpack 52 1 627858570744387,
   unpack 50 1 1027050802206971,
   unpack 51 1 267106021896627,
   unpack 50 1 998268982146345,
   unpack 51 1 539426699307633,
   unpack 50 1 1089321764197368,
   unpack 51 1 531145782170205,
   unpack 50 1 938471607324264,
   unpack 51 1 423455218291063,
   unpack 49 1 469747767900863,
   unpack 45 1 31242348712854,
   unpack 49 1 533458989533958,
   unpack 50 1 56319972754188,
   unpack 51 1 2169028785919620,
   unpack 96 1 14185965627324397811846525937,
   unpack 90 1 954085248178521997752703681,
   unpack 85 1 4926305527166767006730003,
   unpack 81 1 1966703846534581094303440,
   unpack 77 1 18173433148145856115226,
   unpack 73 1 9227450003326600079424,
   unpack 70 1 151916938016743482788,
   unpack 67 1 143687821919928574905,
   unpack 65 1 588257532280574691,
   unpack 64 1 13862311981293961522,
   unpack 62 1 908169705644163883,
   unpack 60 1 959242938463746630,
   unpack 59 1 116495011764360199,
   unpack 57 1 135569604589126490,
   unpack 55 1 3807669666129638,
   unpack 54 1 15080623714631620,
   unpack 51 1 1759993668425563,
   unpack 52 1 601768884153710,
   unpack 51 1 1890454573351060,
   unpack 51 1 1750448101360873,
   unpack 51 1 160111458376558,
   unpack 51 1 1815962007022038,
   unpack 48 1 12969417051504,
   unpack 46 1 63786188779828,
   unpack 51 1 354605780960457,
   unpack 52 1 4343002719331141,
   unpack 49 1 28362939417946,
   unpack 53 1 1398584040810665,
   unpack 55 1 27769599327033108,
   unpack 97 1 20796278636192079508651383634,
   unpack 91 1 1978410580647724334193957683,
   unpack 86 1 3485252983798737136663946,
   unpack 82 1 4374785972377443925327409,
   unpack 79 1 101556837460302668964838,
   unpack 76 1 63773014831474702890499,
   unpack 73 1 1647158189639631203938,
   unpack 70 1 1047129966507722551539,
   unpack 68 1 23276814663362702752,
   unpack 66 1 69389175714039346910,
   unpack 65 1 8266593277593641190,
   unpack 63 1 8651422575642764319,
   unpack 62 1 481031291715991477,
   unpack 61 1 2244479665461476902,
   unpack 61 1 501497805077574066,
   unpack 60 1 998061378491438608,
   unpack 59 1 5089496373171376,
   unpack 59 1 514235666403349907,
   unpack 59 1 98953823279763265,
   unpack 59 1 451108469142246265,
   unpack 58 1 1566366293891402,
   unpack 58 1 274102078137271468,
   unpack 58 1 20195427145297761,
   unpack 58 1 259460029293761530,
   unpack 58 1 50928502569177762,
   unpack 57 1 141418272890325466,
   unpack 57 1 14616916832298727,
   unpack 57 1 125246072408684748,
   unpack 58 1 70531576210935636,
   unpack 58 1 268352988127661704]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 66 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 66 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 66 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 66 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 66 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 66 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 66 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 66 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 66 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 66 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 66 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 66 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 66 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 66 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 66 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 66 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 66 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 66 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 66 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 66 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 66 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 66 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 66 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 66 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 66 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 66 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 66 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 66 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 66 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 66 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 66 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 66 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s66

namespace FermionOffset.Pt30s67

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 131 1 2361129467683753853853498429727072845824

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 126 1 20890079624905169831637787722453608122,
   unpack 120 1 321889370022951672580597818485870108,
   unpack 114 1 19942561030187876604686604771954550,
   unpack 116 1 11119177054672425616472491029888792,
   unpack 109 1 491203367005107511363197878549721,
   unpack 104 1 1453087025923952332090178926573,
   unpack 111 1 230370908377060324022451865792184,
   unpack 105 1 39008848657181294071944481906711,
   unpack 100 1 983938727689323630142748498536,
   unpack 97 1 152059561540705681361300447582,
   unpack 109 1 90799389014213422758247580919737,
   unpack 102 1 366654480746726071590421705131,
   unpack 98 1 69429555730798801059328888064,
   unpack 91 1 2215044397155504724566611003,
   unpack 89 1 87401190893726548549613707,
   unpack 104 1 2553730406122238731760693618534,
   unpack 97 1 142414504274565696972893228625,
   unpack 94 1 2851719786932598656436568347,
   unpack 90 1 1023628949787585300302067068,
   unpack 85 1 6837594912466989943518412,
   unpack 82 1 3708120523564284904302138,
   unpack 103 1 1092292844459735891513489731677,
   unpack 92 1 11349386120994838705628518,
   unpack 92 1 628762070634568236498623138,
   unpack 84 1 18950935395029268394156265,
   unpack 84 1 4202010487281881024243716,
   unpack 78 1 11358017841534025316889,
   unpack 74 1 2790487581943041960779,
   unpack 99 1 71058192704382486406657581677,
   unpack 94 1 19081059252819162745913969157,
   unpack 89 1 63660337406187681170117161,
   unpack 85 1 34664197604978082938579441,
   unpack 79 1 136735363218604661855821,
   unpack 76 1 65969375794829984381847,
   unpack 74 1 16002182634810079479340,
   unpack 72 1 4084744845178871389531,
   unpack 97 1 33885620979275121972327052207,
   unpack 91 1 2474563213934297804336603804,
   unpack 87 1 567418358143741365169068,
   unpack 83 1 7546052665180358982029465,
   unpack 78 1 44310141987224289367790,
   unpack 74 1 3447711893413494440850,
   unpack 70 1 44960237509505651853,
   unpack 68 1 247463378677704764241,
   unpack 67 1 10962199692715231811,
   unpack 95 1 7641540699047388246063446361,
   unpack 90 1 1008284274913695599335531078,
   unpack 84 1 918518858301668913005676,
   unpack 81 1 1996267615723533989456674,
   unpack 75 1 31627145039799623074715,
   unpack 72 1 3742129318025867553785,
   unpack 69 1 462014649011249500428,
   unpack 68 1 244077262835976898503,
   unpack 63 1 627700361079346113,
   unpack 63 1 7367911068925290426,
   unpack 94 1 4317076898877610685738519355,
   unpack 87 1 135381718783790828052898145,
   unpack 83 1 2150453913351896827637674,
   unpack 75 1 28781409267713571189991,
   unpack 74 1 2608369667729882969874,
   unpack 71 1 323648559158714311199,
   unpack 69 1 128480730010897235503,
   unpack 62 1 1110903475163083720,
   unpack 64 1 3915706675718560675,
   unpack 50 1 142073977192825,
   unpack 59 1 19784017604442219,
   unpack 91 1 78017359275096602441457637,
   unpack 86 1 64284259531068868234504826,
   unpack 79 1 472539876753379064285100,
   unpack 77 1 118413549136898706851940,
   unpack 73 1 7448302887414307289734,
   unpack 69 1 584990379434529438151,
   unpack 65 1 31080301073119533656,
   unpack 64 1 17293182348968205338,
   unpack 60 1 237655546122765252,
   unpack 60 1 914007988749012452,
   unpack 55 1 2514182359848309,
   unpack 56 1 58057147918655679,
   unpack 89 1 145665845929436372757481324,
   unpack 84 1 17186569876511151418502378,
   unpack 77 1 11479162408192295851581,
   unpack 72 1 1018179236374701865263,
   unpack 70 1 190882371646713675783,
   unpack 67 1 33984278124784920168,
   unpack 65 1 5632056224471709975,
   unpack 57 1 118400127932271115,
   unpack 61 1 569272710625874071,
   unpack 56 1 64217259456535881,
   unpack 56 1 4309870992937783,
   unpack 49 1 494514544703390,
   unpack 52 1 45411227728765,
   unpack 86 1 18708446157803644765476877,
   unpack 82 1 3821713336450764142775225,
   unpack 77 1 30681266144122531388413,
   unpack 71 1 457031005749856419490,
   unpack 67 1 21460879956970125626,
   unpack 64 1 17403725454733954559,
   unpack 62 1 1036876291354649653,
   unpack 60 1 1115445436962829436,
   unpack 58 1 67804847589818943,
   unpack 57 1 113090072189359229,
   unpack 53 1 1085658079598893,
   unpack 53 1 6912546658906828,
   unpack 49 1 97096545988425,
   unpack 49 1 536773109733133,
   unpack 84 1 4612095424389434248662963,
   unpack 79 1 603609354262333019884411,
   unpack 75 1 7831572955115882491882,
   unpack 70 1 1025985822584862832094,
   unpack 66 1 3423234844912125272,
   unpack 63 1 8464008930622821355,
   unpack 61 1 281757535468153827,
   unpack 58 1 233528455227116777,
   unpack 57 1 11047122085006750,
   unpack 55 1 30882606154337339,
   unpack 53 1 1748955826916235,
   unpack 51 1 1750228008206196,
   unpack 49 1 52806564234866,
   unpack 47 1 108015759464213,
   unpack 47 1 32109617246775,
   unpack 85 1 9630846044135704062464120,
   unpack 78 1 244744993743214325007755,
   unpack 72 1 1104208667248317232510,
   unpack 70 1 1019374257637886101208,
   unpack 64 1 449495599193184671,
   unpack 63 1 8967046384672919247,
   unpack 59 1 116520724769677634,
   unpack 58 1 245156548728744701,
   unpack 56 1 12173907512661812,
   unpack 54 1 17206484538700971,
   unpack 52 1 733195415871824,
   unpack 50 1 981420261563760,
   unpack 47 1 2723488329349,
   unpack 46 1 68641794542057,
   unpack 44 1 2749562232982,
   unpack 44 1 13914114307542,
   unpack 85 1 8625748917117378860763459,
   unpack 75 1 30233422338351510951161,
   unpack 73 1 1797231374194808660857,
   unpack 68 1 273379434983773984138,
   unpack 66 1 2980986068986306037,
   unpack 57 1 27740977233947415,
   unpack 60 1 138283954072474142,
   unpack 55 1 35533933358867721,
   unpack 56 1 12773435105218848,
   unpack 53 1 8419710352731915,
   unpack 52 1 1115446055262848,
   unpack 49 1 496407365206485,
   unpack 47 1 8222780825398,
   unpack 45 1 29049731446029,
   unpack 44 1 1848617944417,
   unpack 40 1 897318481691,
   unpack 41 1 539021507301,
   unpack 84 1 4547371262485171641552382,
   unpack 76 1 71111903430247764869987,
   unpack 68 1 237435245263158497130,
   unpack 69 1 513993980147870773004,
   unpack 64 1 4188183490711066770,
   unpack 62 1 4341096892319682148,
   unpack 58 1 71210420033629659,
   unpack 57 1 123738457536642526,
   unpack 55 1 8081089749334856,
   unpack 53 1 8009488110833765,
   unpack 51 1 479462528836853,
   unpack 49 1 458777223950391,
   unpack 46 1 14327184276972,
   unpack 45 1 28565595028806,
   unpack 42 1 307154517924,
   unpack 42 1 3314454910561,
   unpack 36 1 61866184507,
   unpack 39 1 464042341565,
   unpack 82 1 705606245709181487304348,
   unpack 76 1 71649570863848362150801,
   unpack 71 1 461043522525881320339,
   unpack 68 1 257428956263566202151,
   unpack 65 1 7247971674021967630,
   unpack 60 1 895870816628496189,
   unpack 59 1 100017557312263977,
   unpack 56 1 57301799773125120,
   unpack 55 1 8089117791206618,
   unpack 52 1 3998495403115321,
   unpack 51 1 556855768432595,
   unpack 47 1 134124996477765,
   unpack 46 1 13658849309558,
   unpack 43 1 8189337512422,
   unpack 42 1 563975942949,
   unpack 36 1 54518980836,
   unpack 40 1 204951118661,
   unpack 37 1 5936853478,
   unpack 39 1 54667433679,
   unpack 80 1 49361976839358462277299,
   unpack 76 1 60624389944432788874435,
   unpack 71 1 310469082751193316923,
   unpack 67 1 144783293547131085924,
   unpack 64 1 1284467089898765399,
   unpack 61 1 1887252479313705793,
   unpack 58 1 31336942547563701,
   unpack 56 1 60656230845676936,
   unpack 54 1 3780640446041276,
   unpack 52 1 4091364600424488,
   unpack 50 1 281436778233966,
   unpack 47 1 140715740192283,
   unpack 44 1 1258460092385,
   unpack 43 1 7961670506750,
   unpack 39 1 119442408586,
   unpack 41 1 1715652416856,
   unpack 38 1 221440694280,
   unpack 39 1 460888214364,
   unpack 37 1 110013992968,
   unpack 39 1 431689552061,
   unpack 80 1 79212707775019368841463,
   unpack 75 1 32530217643812124270130,
   unpack 71 1 178109675174661279781,
   unpack 67 1 139791685877434128786,
   unpack 64 1 3194000610384359837,
   unpack 60 1 1122578775720728391,
   unpack 58 1 42097758369226619,
   unpack 55 1 35231718406806159,
   unpack 54 1 4138575687623550,
   unpack 52 1 3437684479009001,
   unpack 49 1 22001925437464,
   unpack 47 1 105633487934709,
   unpack 45 1 8147191992932,
   unpack 42 1 3303790737788,
   unpack 41 1 10064870299,
   unpack 39 1 112849759113,
   unpack 40 1 184563446460,
   unpack 31 1 1881366657,
   unpack 39 1 109507084499,
   unpack 35 1 888771739,
   unpack 38 1 36553000343,
   unpack 79 1 84755285389893311215815,
   unpack 75 1 29865439000546539911055,
   unpack 71 1 463522562724189899111,
   unpack 67 1 136444993666598073819,
   unpack 63 1 499467814663118261,
   unpack 60 1 1001630590059941552,
   unpack 57 1 2941382925741401,
   unpack 55 1 33763372826570023,
   unpack 53 1 634955871341159,
   unpack 51 1 2123315372005404,
   unpack 49 1 82309381044577,
   unpack 46 1 64271589597446,
   unpack 44 1 3229785130634,
   unpack 42 1 4112610482703,
   unpack 35 1 5909535550,
   unpack 41 1 1826971178038,
   unpack 37 1 135746984028,
   unpack 39 1 461064589425,
   unpack 36 1 58943503064,
   unpack 38 1 253360690022,
   unpack 37 1 18283570036,
   unpack 37 1 110252064961,
   unpack 80 1 273250542658925071551057,
   unpack 75 1 30109914705224715450463,
   unpack 70 1 125154536676147192593,
   unpack 66 1 71656164355467797673,
   unpack 63 1 1597859441762402109,
   unpack 59 1 566611411749907743,
   unpack 57 1 11605458305240826,
   unpack 55 1 27252241185143287,
   unpack 53 1 1433621699210192,
   unpack 51 1 1822942791865976,
   unpack 48 1 5939739749218,
   unpack 46 1 54340435912605,
   unpack 44 1 3741285092843,
   unpack 39 1 476717660838,
   unpack 41 1 91608362381,
   unpack 38 1 68525012592,
   unpack 40 1 198751858840,
   unpack 37 1 106457008684,
   unpack 38 1 51587288922,
   unpack 35 1 4652812652,
   unpack 37 1 2259321825,
   unpack 35 1 31582762435,
   unpack 36 1 3831060364,
   unpack 81 1 493196990655828982655864,
   unpack 75 1 33700399828353476789853,
   unpack 70 1 139515834922738157859,
   unpack 66 1 71731390887447558251,
   unpack 63 1 1376180464725199701,
   unpack 58 1 267400585120365422,
   unpack 57 1 28530957842372530,
   unpack 55 1 27359539693030332,
   unpack 52 1 673420084533308,
   unpack 50 1 1096092720879520,
   unpack 47 1 8806873472502,
   unpack 45 1 34179815706375,
   unpack 42 1 4128885707501,
   unpack 42 1 4344106782480,
   unpack 39 1 537752733384,
   unpack 42 1 3319866286476,
   unpack 38 1 54188446834,
   unpack 40 1 891159520792,
   unpack 37 1 26379756614,
   unpack 39 1 439618769314,
   unpack 38 1 50528926273,
   unpack 37 1 114955131751,
   unpack 36 1 11632585135,
   unpack 37 1 125143527045,
   unpack 82 1 739439760226963585980158,
   unpack 76 1 60072126295954952366349,
   unpack 71 1 318825377141372621295,
   unpack 67 1 132180796656357618948,
   unpack 63 1 1348809170120390282,
   unpack 60 1 892455269236022019,
   unpack 57 1 11935620088177439,
   unpack 54 1 13696512423979059,
   unpack 52 1 794394040119587,
   unpack 50 1 923266239305398,
   unpack 48 1 67141643710475,
   unpack 43 1 1898799812740,
   unpack 43 1 480925866141,
   unpack 38 1 241054356891,
   unpack 41 1 246184372753,
   unpack 40 1 918942167473,
   unpack 41 1 418762584636,
   unpack 39 1 542764673169,
   unpack 40 1 249114289583,
   unpack 39 1 414493773588,
   unpack 39 1 69662278880,
   unpack 38 1 237842728827,
   unpack 38 1 16766757847,
   unpack 37 1 107087968689,
   unpack 38 1 25640094888,
   unpack 83 1 2386048180148874651533180,
   unpack 76 1 72035927013960572883223,
   unpack 72 1 1177645690852757895656,
   unpack 68 1 245069418363872158651,
   unpack 63 1 1128586285152506012,
   unpack 61 1 1792641568914911324,
   unpack 57 1 12467672566097026,
   unpack 54 1 17169576314793370,
   unpack 51 1 245281288586253,
   unpack 50 1 940803347223542,
   unpack 47 1 15481848040138,
   unpack 45 1 26648023719867,
   unpack 43 1 1571830210734,
   unpack 41 1 451540609708,
   unpack 41 1 139447849141,
   unpack 40 1 1031466178205,
   unpack 40 1 163625415660,
   unpack 40 1 945296911014,
   unpack 39 1 38432659933,
   unpack 40 1 832194909024,
   unpack 40 1 265816995965,
   unpack 39 1 454645843821,
   unpack 39 1 29268252063,
   unpack 39 1 492558059912,
   unpack 39 1 50157212142,
   unpack 39 1 530789403000,
   unpack 83 1 1368510645619658640984711,
   unpack 77 1 129694081122345504688454,
   unpack 72 1 1173698445792589636832,
   unpack 68 1 255943966730886227933,
   unpack 64 1 524077428286635174,
   unpack 61 1 1766295430254872885,
   unpack 58 1 54004102990514759,
   unpack 54 1 15285479644564949,
   unpack 52 1 14708408914947,
   unpack 50 1 1120779010494663,
   unpack 48 1 58227585823993,
   unpack 47 1 106916520529612,
   unpack 43 1 495520735004,
   unpack 40 1 950083367272,
   unpack 39 1 28701023757,
   unpack 41 1 1875134047128,
   unpack 40 1 36981932738,
   unpack 40 1 1019673784738,
   unpack 40 1 121411587173,
   unpack 39 1 528961191720,
   unpack 40 1 119299331493,
   unpack 40 1 853895147039,
   unpack 40 1 273058343196,
   unpack 39 1 465215326291,
   unpack 40 1 246619119127,
   unpack 39 1 514887795383,
   unpack 40 1 100346281016,
   unpack 84 1 3657877087348900074270715,
   unpack 78 1 257862491900915699859592,
   unpack 72 1 848069215309647394667,
   unpack 68 1 263864654824325783795,
   unpack 65 1 8645035714643534726,
   unpack 61 1 2212387737205649220,
   unpack 58 1 54579061060906823,
   unpack 55 1 35743079080817759,
   unpack 54 1 4303584835049442,
   unpack 52 1 3407700457971854,
   unpack 49 1 21098189653605,
   unpack 48 1 226229417759168,
   unpack 46 1 16099072123018,
   unpack 44 1 14487480312647,
   unpack 38 1 226540501234,
   unpack 41 1 1992768606205,
   unpack 38 1 59879914919,
   unpack 39 1 530566354901,
   unpack 39 1 53872199377,
   unpack 39 1 425016558987,
   unpack 40 1 270205729250,
   unpack 39 1 453773326398,
   unpack 39 1 109816668993,
   unpack 36 1 57450841421,
   unpack 38 1 251678240547,
   unpack 39 1 430769604666,
   unpack 38 1 223496260098,
   unpack 31 1 2090019278,
   unpack 85 1 7262133242688863924675524,
   unpack 79 1 562662678984566688505480,
   unpack 74 1 3568313479519162396932,
   unpack 70 1 905418490453315855195,
   unpack 66 1 14588615698993661884,
   unpack 62 1 4401833915834367676,
   unpack 60 1 279895418144736103,
   unpack 57 1 126505956874780192,
   unpack 55 1 2093838983805398,
   unpack 53 1 8496842270983350,
   unpack 52 1 971171243751654,
   unpack 50 1 921614077061766,
   unpack 48 1 18717087837667,
   unpack 47 1 111383806824486,
   unpack 45 1 3946832490951,
   unpack 44 1 14211870879582,
   unpack 42 1 866041809529,
   unpack 41 1 410422122594,
   unpack 41 1 1873922203754,
   unpack 39 1 417220552971,
   unpack 41 1 33547788201,
   unpack 41 1 2122098630244,
   unpack 40 1 116591831518,
   unpack 38 1 25872447912,
   unpack 41 1 74557745884,
   unpack 42 1 3744955219242,
   unpack 41 1 104035001096,
   unpack 43 1 417405794654,
   unpack 44 1 17317524182485,
   unpack 86 1 10231710076575552167323615,
   unpack 81 1 1877355392218121479760278,
   unpack 76 1 10019184515120547098897,
   unpack 72 1 3855540055650285959908,
   unpack 68 1 30967233142422958302,
   unpack 65 1 33868632953961345436,
   unpack 62 1 164146028050340143,
   unpack 60 1 983786822933210466,
   unpack 58 1 51213678498137639,
   unpack 56 1 61124614559917106,
   unpack 54 1 1332649523740614,
   unpack 53 1 7332130509716386,
   unpack 52 1 1093900810184143,
   unpack 51 1 1750204806664433,
   unpack 50 1 199249714836087,
   unpack 49 1 534525635073912,
   unpack 49 1 86636459195253,
   unpack 49 1 440174108741209,
   unpack 48 1 6390536352176,
   unpack 48 1 251047489814631,
   unpack 48 1 40808991277166,
   unpack 48 1 233639512197404,
   unpack 48 1 49953982617377,
   unpack 48 1 218054108794388,
   unpack 47 1 9525392610716,
   unpack 47 1 127321574372223,
   unpack 47 1 14516304725930,
   unpack 47 1 132069163876257,
   unpack 47 1 6245814931452,
   unpack 48 1 229611703453581]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 67 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 67 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 67 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 67 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 67 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 67 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 67 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 67 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 67 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 67 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 67 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 67 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 67 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 67 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 67 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 67 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 67 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 67 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 67 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 67 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 67 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 67 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 67 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 67 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 67 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 67 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 67 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 67 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 67 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 67 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 67 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 67 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s67

namespace FermionOffset.Pt30s68

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 134 1 20889035741470030830827987437816582766592

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 129 1 114734910510880942537630687188158608641,
   unpack 123 1 2035165341784087161904617253450989406,
   unpack 118 1 259985165635534996544021460454008075,
   unpack 119 1 82765986054148811277756887055768078,
   unpack 112 1 4232317174012661741182414542078994,
   unpack 107 1 8896108513410137690481697958663,
   unpack 115 1 9700663533903441037664642516860181,
   unpack 109 1 542402198718819327531690221865338,
   unpack 103 1 8645965391565378935622460204297,
   unpack 100 1 1213641940015454300761725483677,
   unpack 112 1 373390322640830080557309028178499,
   unpack 105 1 416642285890483711907247075819,
   unpack 101 1 413551704647836101087537352033,
   unpack 95 1 31734176459172607972805408684,
   unpack 92 1 197673953668521542984098186,
   unpack 108 1 50405474820967700692450955688993,
   unpack 98 1 291371075413708338647486643609,
   unpack 97 1 1354052285804165545751627263,
   unpack 93 1 8562714448361483494242538403,
   unpack 88 1 17569217798434532801558825,
   unpack 84 1 19237240869634135944049918,
   unpack 106 1 3672803416393424266112558985737,
   unpack 97 1 143177719880047855669574026843,
   unpack 95 1 3259683623034498659229441034,
   unpack 87 1 144324575258368718555457276,
   unpack 87 1 16232003990370424293400830,
   unpack 81 1 123351204008656905054338,
   unpack 78 1 72601063403873502858765,
   unpack 102 1 148345735208259188916442641867,
   unpack 98 1 253773421547848845236086114749,
   unpack 92 1 58871186337612824805223277,
   unpack 88 1 276897870518499676345505050,
   unpack 83 1 796994873014769436265287,
   unpack 80 1 913577769727012557293833,
   unpack 77 1 150214508294929623564429,
   unpack 76 1 57912351335924711422169,
   unpack 100 1 17656509645562591145194963132,
   unpack 95 1 31595146259980298796083145854,
   unpack 91 1 514119335313668061052612452,
   unpack 86 1 60659305862575071032565113,
   unpack 82 1 1061104847866428280082912,
   unpack 77 1 7105483841105173390654,
   unpack 74 1 2497914680534938107228,
   unpack 71 1 2356391870836888277685,
   unpack 71 1 376658851494364927247,
   unpack 98 1 30642238127405217072005769059,
   unpack 93 1 9074381862313416914819108405,
   unpack 88 1 68997584816914466826139907,
   unpack 84 1 16700680658500002091750388,
   unpack 78 1 244859678281919023126982,
   unpack 75 1 35501467586007957389086,
   unpack 72 1 4229928782332875391058,
   unpack 71 1 2238694858785567892423,
   unpack 67 1 20820174087901188498,
   unpack 66 1 70307826299204386447,
   unpack 97 1 14336288845867296137427675845,
   unpack 90 1 1083852040520820222348064993,
   unpack 86 1 10628368347757194702638073,
   unpack 78 1 46176712100399729117052,
   unpack 77 1 355577114729592729109,
   unpack 74 1 1473550006864127328483,
   unpack 72 1 853065874085368919815,
   unpack 65 1 31421427108409801904,
   unpack 67 1 17098648559990962920,
   unpack 61 1 1806231145001453915,
   unpack 63 1 1625777999538482604,
   unpack 94 1 500845184184792055792494778,
   unpack 89 1 534141615704878522425079945,
   unpack 81 1 1991484452131137539308157,
   unpack 79 1 597283764387357434422736,
   unpack 76 1 58014349206684515309587,
   unpack 73 1 7208765865134672256148,
   unpack 67 1 144019078850067638462,
   unpack 67 1 145681805786430898089,
   unpack 64 1 4446326693664858306,
   unpack 63 1 7885931946916948080,
   unpack 59 1 81327046791216264,
   unpack 59 1 505244581126339190,
   unpack 92 1 945431742642185370488158379,
   unpack 87 1 145308755538002727509818325,
   unpack 80 1 288021498183029810603893,
   unpack 76 1 17829459880596075396257,
   unpack 74 1 4592175886773958016330,
   unpack 70 1 216490504178849961382,
   unpack 68 1 36578055174856218422,
   unpack 61 1 2290364466105039153,
   unpack 64 1 3783367717189960109,
   unpack 59 1 518598066870732818,
   unpack 60 1 271024029867668074,
   unpack 50 1 1089014005312558,
   unpack 56 1 17653542418414080,
   unpack 90 1 87047343080911424127105637,
   unpack 85 1 32456790444989520038651473,
   unpack 77 1 25564187480988156057396,
   unpack 75 1 33447011105565065485879,
   unpack 70 1 1139064999659953573577,
   unpack 69 1 460956908936289437687,
   unpack 63 1 1614205840599629680,
   unpack 64 1 14986684195338309397,
   unpack 61 1 558290781272706578,
   unpack 60 1 938159536426426035,
   unpack 56 1 549747179328608,
   unpack 56 1 56049561759161190,
   unpack 53 1 2242628420242270,
   unpack 52 1 3943776545647747,
   unpack 87 1 20572232139327963562894789,
   unpack 83 1 7365668805122189147188349,
   unpack 76 1 4651136950964663806905,
   unpack 73 1 7882839203132984208029,
   unpack 70 1 68690970627199697779,
   unpack 66 1 61981681764558881570,
   unpack 64 1 162328337604233312,
   unpack 60 1 890443295218180588,
   unpack 60 1 34178102361985565,
   unpack 58 1 250842329907247102,
   unpack 56 1 11211751720486516,
   unpack 54 1 14756792398549917,
   unpack 52 1 482573483440991,
   unpack 49 1 531796171726361,
   unpack 49 1 48489816632945,
   unpack 84 1 3178325508853850008449305,
   unpack 80 1 1100050348282180536715893,
   unpack 76 1 9645692234286158464809,
   unpack 72 1 4157833776602563419107,
   unpack 69 1 62366186863528926166,
   unpack 66 1 58893026239374146880,
   unpack 62 1 175980602885451823,
   unpack 61 1 1775598585161684448,
   unpack 59 1 80292739725235935,
   unpack 57 1 135547552055142715,
   unpack 55 1 4674622921739392,
   unpack 53 1 7807681735781666,
   unpack 51 1 538203169725088,
   unpack 49 1 493909801735537,
   unpack 47 1 30453053330610,
   unpack 46 1 61607562341126,
   unpack 88 1 59686840741129083096371237,
   unpack 77 1 24336818652547736634940,
   unpack 76 1 12175202075094426219134,
   unpack 71 1 2240375255044298188055,
   unpack 69 1 24112025909848520005,
   unpack 63 1 8017402046163484737,
   unpack 63 1 1499973441515986614,
   unpack 59 1 480028342216377117,
   unpack 59 1 108701506559141983,
   unpack 56 1 68577528563533936,
   unpack 55 1 8422563094311223,
   unpack 52 1 4139337334754885,
   unpack 50 1 109304703844863,
   unpack 47 1 127620163382119,
   unpack 47 1 25316652399200,
   unpack 42 1 78899985162,
   unpack 43 1 2082604170506,
   unpack 86 1 4924031069270279437961997,
   unpack 79 1 578729503154529442674364,
   unpack 73 1 7626338963784602003876,
   unpack 72 1 4255203531757507905890,
   unpack 66 1 4988104322430721025,
   unpack 66 1 55589200970029719086,
   unpack 61 1 184634179024308469,
   unpack 60 1 1013182093181122109,
   unpack 58 1 65022926162541542,
   unpack 56 1 64443383078592869,
   unpack 54 1 2990748264390080,
   unpack 52 1 3594331772990692,
   unpack 49 1 132674465217468,
   unpack 48 1 216125162380989,
   unpack 44 1 855319799822,
   unpack 43 1 7989339968125,
   unpack 40 1 1031429225054,
   unpack 41 1 1949134874831,
   unpack 84 1 1588847381397009438748151,
   unpack 79 1 557428197659773128189213,
   unpack 73 1 54625144344362650773,
   unpack 71 1 1928934904374769179844,
   unpack 68 1 68226150274430191968,
   unpack 64 1 14099237769542423380,
   unpack 62 1 448664753534492641,
   unpack 59 1 494200490942413124,
   unpack 58 1 61802901105601620,
   unpack 55 1 34469021126474074,
   unpack 53 1 55805368695547,
   unpack 51 1 1758147314033702,
   unpack 49 1 138491550051436,
   unpack 46 1 57165204149232,
   unpack 45 1 5971634292769,
   unpack 42 1 499267257809,
   unpack 42 1 867103223066,
   unpack 41 1 439744379421,
   unpack 42 1 847892973164,
   unpack 83 1 743529777488299380660137,
   unpack 78 1 288933236172700311688167,
   unpack 73 1 794126503514772057444,
   unpack 70 1 1042511953502482608057,
   unpack 67 1 20487641930475245793,
   unpack 64 1 16218492833961826544,
   unpack 61 1 186688657330251797,
   unpack 59 1 510035157355045381,
   unpack 57 1 24438923096338022,
   unpack 55 1 32686617569031591,
   unpack 53 1 1976762123569219,
   unpack 50 1 1082641563449507,
   unpack 47 1 28575981513858,
   unpack 46 1 63091882824432,
   unpack 40 1 207275958460,
   unpack 43 1 7078808161257,
   unpack 38 1 216268324988,
   unpack 42 1 3362387280969,
   unpack 38 1 57518298762,
   unpack 41 1 1890836202267,
   unpack 84 1 2226965665859991651859799,
   unpack 78 1 228259844075025099938398,
   unpack 73 1 275271489737704571794,
   unpack 69 1 547124032512415448248,
   unpack 67 1 30517309151383313299,
   unpack 64 1 13895133969847668858,
   unpack 61 1 317357706828983997,
   unpack 59 1 434285870301481218,
   unpack 57 1 28371703322356218,
   unpack 55 1 27626587148923482,
   unpack 53 1 2217060219574257,
   unpack 50 1 847971802002564,
   unpack 48 1 68524426097918,
   unpack 43 1 6693636480606,
   unpack 45 1 8265868736119,
   unpack 42 1 632501621060,
   unpack 42 1 149539123417,
   unpack 39 1 529784174604,
   unpack 41 1 120979750158,
   unpack 40 1 961091266664,
   unpack 40 1 197922127408,
   unpack 81 1 33556579473814960144637,
   unpack 77 1 143653586398568710928001,
   unpack 73 1 659193834292971169663,
   unpack 70 1 900733258752102329096,
   unpack 66 1 7897649132679446350,
   unpack 63 1 7974583726683071723,
   unpack 61 1 511618269548062805,
   unpack 58 1 271726745431835226,
   unpack 56 1 4848951080930019,
   unpack 54 1 17376449469710623,
   unpack 52 1 692465301749209,
   unpack 49 1 516414041379297,
   unpack 47 1 30913069549560,
   unpack 45 1 30708041211519,
   unpack 41 1 509529630956,
   unpack 44 1 13382571216543,
   unpack 39 1 461468576571,
   unpack 42 1 3427024185268,
   unpack 37 1 133616432035,
   unpack 40 1 993588850553,
   unpack 39 1 127878378579,
   unpack 38 1 260211171249,
   unpack 82 1 1088473408825643014423344,
   unpack 77 1 136849852882045799783344,
   unpack 73 1 1117339741999865277629,
   unpack 69 1 530248713166585232865,
   unpack 66 1 12933373722167545973,
   unpack 63 1 7612900525105644133,
   unpack 60 1 80582143157323659,
   unpack 58 1 239292756948417397,
   unpack 56 1 11684217730594881,
   unpack 54 1 15182110912467557,
   unpack 51 1 104612363956292,
   unpack 48 1 275723771043792,
   unpack 46 1 2410418147919,
   unpack 42 1 3885642760277,
   unpack 44 1 1806114099272,
   unpack 40 1 934926315084,
   unpack 43 1 2132910142135,
   unpack 40 1 864812970564,
   unpack 41 1 412978309174,
   unpack 39 1 512016085095,
   unpack 39 1 99790567112,
   unpack 38 1 224047711433,
   unpack 39 1 69151667061,
   unpack 81 1 99260119356633497154303,
   unpack 78 1 227411132339301561144921,
   unpack 73 1 2050254117071236660362,
   unpack 68 1 239908424400650633234,
   unpack 66 1 8353816294874716525,
   unpack 63 1 7606722728294502397,
   unpack 59 1 28558835447748750,
   unpack 58 1 228768982421700732,
   unpack 56 1 17661694362469915,
   unpack 53 1 7772500250540488,
   unpack 50 1 111767309226161,
   unpack 49 1 449057714102981,
   unpack 47 1 112332252572958,
   unpack 46 1 56777238257081,
   unpack 42 1 3969005599703,
   unpack 44 1 16203518338174,
   unpack 42 1 477011553149,
   unpack 42 1 4341113918027,
   unpack 41 1 294400931039,
   unpack 42 1 3320423427697,
   unpack 41 1 308735989040,
   unpack 40 1 1077548727026,
   unpack 39 1 39473781974,
   unpack 41 1 1843275096020,
   unpack 85 1 2615679035317315146127371,
   unpack 78 1 280836047760700861885518,
   unpack 73 1 365790694570760037012,
   unpack 70 1 931692107872165366114,
   unpack 65 1 3493147353557199813,
   unpack 62 1 3753305743754158346,
   unpack 60 1 26400001491768257,
   unpack 57 1 127604412292948950,
   unpack 55 1 5508752439211196,
   unpack 52 1 3623025323812199,
   unpack 51 1 492890523549038,
   unpack 46 1 14088205680323,
   unpack 46 1 7169305543869,
   unpack 43 1 1896827497746,
   unpack 45 1 8282568987148,
   unpack 43 1 7759196792883,
   unpack 43 1 180822935213,
   unpack 42 1 4264035889299,
   unpack 43 1 2034999926432,
   unpack 42 1 3608068453561,
   unpack 42 1 980692724520,
   unpack 41 1 2131616835859,
   unpack 41 1 108984974318,
   unpack 41 1 1696596746993,
   unpack 42 1 818223964081,
   unpack 85 1 3691784933879507782002282,
   unpack 79 1 500915793055895749802098,
   unpack 74 1 3722803880904986166975,
   unpack 71 1 1858466603828223470267,
   unpack 65 1 6687001289193995920,
   unpack 64 1 14266446928569003434,
   unpack 60 1 115926536914806389,
   unpack 57 1 116459475114331403,
   unpack 53 1 653462155755004,
   unpack 53 1 8914670515020731,
   unpack 50 1 119823215698828,
   unpack 47 1 7694951192010,
   unpack 47 1 2269022234394,
   unpack 45 1 8100957408775,
   unpack 43 1 158275315581,
   unpack 44 1 15224350912422,
   unpack 43 1 1458246458724,
   unpack 43 1 7160376019677,
   unpack 43 1 1799629565865,
   unpack 42 1 4290596202420,
   unpack 43 1 2079452061985,
   unpack 42 1 3959170753597,
   unpack 42 1 541230821174,
   unpack 42 1 4382079977425,
   unpack 42 1 719056106159,
   unpack 43 1 6947008012694,
   unpack 85 1 3491682874796900515626382,
   unpack 79 1 575809050360656222331118,
   unpack 74 1 3423589521526813667809,
   unpack 70 1 1105715843410464914233,
   unpack 67 1 9731930484144913193,
   unpack 64 1 13924460847846887040,
   unpack 59 1 11237428556121692,
   unpack 58 1 236867723702531000,
   unpack 56 1 17197343711831889,
   unpack 53 1 8578106728744755,
   unpack 51 1 542990119898269,
   unpack 49 1 561789762947560,
   unpack 47 1 26648350108372,
   unpack 43 1 6966223595272,
   unpack 44 1 446285622020,
   unpack 44 1 14144755222713,
   unpack 43 1 116473083049,
   unpack 43 1 8080483957297,
   unpack 44 1 4157957467645,
   unpack 43 1 7465233136696,
   unpack 43 1 1630927994408,
   unpack 43 1 7127980905118,
   unpack 42 1 96171774022,
   unpack 42 1 3781103697177,
   unpack 43 1 1886201480262,
   unpack 39 1 508611135994,
   unpack 43 1 921173969847,
   unpack 86 1 6370741287979964383262572,
   unpack 80 1 1192075700926336801846432,
   unpack 74 1 2097258073399163403400,
   unpack 71 1 1812522839241759573582,
   unpack 68 1 56935711372914271103,
   unpack 64 1 15443155679943293148,
   unpack 61 1 312507498800081377,
   unpack 59 1 467037585925227132,
   unpack 57 1 28979392003332637,
   unpack 55 1 27921848982801280,
   unpack 52 1 270301399743632,
   unpack 51 1 2016406052931849,
   unpack 48 1 56776456252510,
   unpack 47 1 134395701461686,
   unpack 43 1 122385228105,
   unpack 44 1 14134085543585,
   unpack 43 1 7572914094281,
   unpack 39 1 116958002605,
   unpack 42 1 997707044003,
   unpack 42 1 3863277720879,
   unpack 42 1 549150996440,
   unpack 41 1 1737396264831,
   unpack 40 1 258622917010,
   unpack 41 1 1858463037357,
   unpack 37 1 14849087365,
   unpack 43 1 6922341267904,
   unpack 42 1 4378307121297,
   unpack 42 1 1070259042081,
   unpack 87 1 3462476853289183119554901,
   unpack 82 1 4280001137210569707249976,
   unpack 76 1 3628747033939417926232,
   unpack 73 1 7284492587322506052209,
   unpack 69 1 111335466023717486148,
   unpack 65 1 33812279983477884825,
   unpack 63 1 642712067518336615,
   unpack 61 1 1738542225078178831,
   unpack 59 1 123686540104383240,
   unpack 57 1 116253506521966832,
   unpack 55 1 6009836558258711,
   unpack 53 1 8086654428081314,
   unpack 51 1 52505724261555,
   unpack 50 1 985097628377466,
   unpack 48 1 13534052539544,
   unpack 47 1 112284492173591,
   unpack 44 1 3393753441931,
   unpack 43 1 437643103521,
   unpack 45 1 8733457458717,
   unpack 45 1 34681225904402,
   unpack 46 1 15723521571091,
   unpack 45 1 31330534608498,
   unpack 45 1 7558530914725,
   unpack 45 1 29813293031292,
   unpack 46 1 12175038059820,
   unpack 46 1 54273912072843,
   unpack 44 1 257326403810,
   unpack 46 1 15869932257389,
   unpack 47 1 140059779304262,
   unpack 89 1 8231184035574114561051400,
   unpack 84 1 15450420360557139253837529,
   unpack 79 1 117815698109384465553397,
   unpack 75 1 32862527257599101313880,
   unpack 71 1 245934631768257096754,
   unpack 69 1 459765994616438136437,
   unpack 66 1 15296280044685189845,
   unpack 63 1 9138738709117999815,
   unpack 61 1 160304952881003734,
   unpack 59 1 550626446373379830,
   unpack 58 1 69632644090601085,
   unpack 56 1 62305770952359567,
   unpack 55 1 8254515760338921,
   unpack 54 1 14135045447634610,
   unpack 53 1 1648365028026586,
   unpack 52 1 4095322575664160,
   unpack 52 1 930405066996682,
   unpack 51 1 2230108801455375,
   unpack 51 1 176700936883615,
   unpack 51 1 1937151383742286,
   unpack 51 1 420716808475695,
   unpack 51 1 1777015779361649,
   unpack 51 1 515674004698544,
   unpack 50 1 1106388755554531,
   unpack 50 1 131476035896932,
   unpack 50 1 921264500222670,
   unpack 50 1 209148867336075,
   unpack 50 1 999166915071376,
   unpack 51 1 482404525438833,
   unpack 51 1 2014566195321481]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 68 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 68 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 68 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 68 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 68 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 68 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 68 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 68 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 68 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 68 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 68 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 68 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 68 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 68 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 68 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 68 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 68 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 68 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 68 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 68 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 68 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 68 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 68 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 68 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 68 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 68 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 68 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 68 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 68 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 68 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 68 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 68 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s68

namespace FermionOffset.Pt30s69

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 227 1 207839786668602559178668060348078522694548577690162289924414440996864

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 222 1 1159083387071230422948193175536384878065012640396828779887040270009,
   unpack 216 1 20285176973125102366327452470871167824453401864642690094354049478,
   unpack 211 1 2529798347786765112306718624742771249801113152979145848550973249,
   unpack 212 1 348991136262777438373331681755260676962890552332537107259190178,
   unpack 205 1 42362967327707737099805415954720383332922122976638719540862853,
   unpack 201 1 516535042102463994837842462002380929092738418921534432305352,
   unpack 208 1 97283918040404784655189538198806659482136267026006293935476410,
   unpack 202 1 5381994721818889761103854595246015595587273493637054610566870,
   unpack 196 1 79712373506530075194275892553216665666152565974473980652041,
   unpack 193 1 12328560108243713636052259425865322100669810688392133124540,
   unpack 205 1 3727269446997005943422715246344078812465815680864168681975006,
   unpack 198 1 935501215448999398136986812822271803912273504968735705224,
   unpack 194 1 4886733000644097059781697399407076491236059598046383817267,
   unpack 186 1 96316711146293124186559237500345460946701725839386580957,
   unpack 185 1 5400374072035832019192885722765369532691849183946039054,
   unpack 201 1 388339013556369121059142608982276109202231451879367036495754,
   unpack 191 1 759892185937336195800818458428528941664945524750026983736,
   unpack 191 1 669147663704204631562247439368446080510319975497938308406,
   unpack 185 1 44848709966960640385005773997262793068818590517756060240,
   unpack 182 1 1527709624884762090254289911726586603583302974453893377,
   unpack 177 1 159974481367938207137417861481589880730454828035008661,
   unpack 199 1 129825098118629963335066111857698288859059817258826532113279,
   unpack 192 1 4965457165805154036294312981273623992610768859265489408437,
   unpack 188 1 73631622395740317245469206885296391090548182252076718118,
   unpack 179 1 660565526705865395991180164715780847498538644627522794,
   unpack 180 1 205200368569729481556764947369065741099187932853892935,
   unpack 175 1 10409525274410424314029864670258253193779499743935498,
   unpack 169 1 583865442994703797730210357557140100987852821356713,
   unpack 195 1 2068349047890228034821526415082895144548165819424353544394,
   unpack 190 1 1557119094289002071666382416328912977177429446231661462423,
   unpack 185 1 8363601365163503105900688352621787854395488083625737891,
   unpack 181 1 2930163474103707042370196551575372001139230246452939622,
   unpack 176 1 14592582960693732996751768890544789640607411757226781,
   unpack 172 1 5510505203093900337518366153440123801964741984253985,
   unpack 170 1 1273939638174612999508782275576076021880803294555846,
   unpack 169 1 567068209940563364880179712103326894409379068254487,
   unpack 192 1 484634379479435009637832936817562589174664626066785485506,
   unpack 188 1 306060325717534345976061849915018006479318780364243012354,
   unpack 183 1 350482630007590921566322956001809061684858454607129364,
   unpack 179 1 637571751490577009362630977909708655663037254722303094,
   unpack 175 1 10480889379666758627806668908171130969823625490011429,
   unpack 169 1 18840873955951343202787586579679109462242062793987,
   unpack 166 1 11123795777433041731251505387572919916546103466043,
   unpack 165 1 43550696437556114079693089067542451518794394988884,
   unpack 164 1 5787934438928165750975638816144865443011244196057,
   unpack 192 1 1531654940804842346734505100574928266796713871387746070167,
   unpack 186 1 93777721118860221923178540031474250364238747464545798972,
   unpack 180 1 214472316556888394970978470235422720918092589424529391,
   unpack 177 1 190495652566054519186554800520703790682673110440972689,
   unpack 171 1 2708169007106020081048145268311638394062579581470039,
   unpack 169 1 595895325162021974984090821612375862644069127205554,
   unpack 165 1 43231002722475675498578216795364051627475513465544,
   unpack 165 1 36084179914967974208471192381390193182535023648382,
   unpack 159 1 81114967010866063315578525873793094075964631546,
   unpack 160 1 1114627365537001474768598260223173177376631815610,
   unpack 190 1 167504294848232311875824662857222383533646509985911456885,
   unpack 182 1 5311989095312931948137108254620332531477276813046851744,
   unpack 179 1 92416730607806238607094766582296231923148509362864923,
   unpack 170 1 1134568948806315138908011341278988690552733693083526,
   unpack 170 1 27808694453772627025703307376620956062854108913841,
   unpack 167 1 35235540977115986682723138147895335208026582635938,
   unpack 164 1 3285749518619374962450975674171340688579087035506,
   unpack 160 1 1139053298595319255754951143642770172135369851148,
   unpack 160 1 315007862950414489263865912736689461518852541495,
   unpack 153 1 212570813968930267482842823754956155797715072,
   unpack 156 1 21419817286075276417542613462562921075121553440,
   unpack 188 1 89962537541956594227611834170817333878648246879598539081,
   unpack 182 1 5587153354580012967726635571363957282165260306105388824,
   unpack 173 1 10812269509445974918291784120033665726327521962254229,
   unpack 173 1 9864169209813062019400044798160509194418238747491674,
   unpack 169 1 627184751781484196201706588717142496622723692405113,
   unpack 165 1 44567640990685386146669236417538721510157034194763,
   unpack 161 1 2581942029829332321794718796520774656764157165126,
   unpack 160 1 1336903252681033810163754139325244370582853076481,
   unpack 153 1 9693994785469764464692066741615058977246907063,
   unpack 156 1 73368970134179726048595422181590694386551029515,
   unpack 151 1 554881738221432129580029500495646877171723501,
   unpack 152 1 4578074649542905393081237627907709558045686731,
   unpack 185 1 11141666378375550586998886123467534409640445831249704033,
   unpack 180 1 1372457134353439965965226761962666018014727625168923529,
   unpack 173 1 843231528188862686819360380271715373601918175127012,
   unpack 167 1 172480180621322042737191591061521528203733232932132,
   unpack 167 1 41485481163473119349277699107544240363982097312269,
   unpack 163 1 1211516354376945394928649281622706225043804088651,
   unpack 161 1 697559303247892077611050666554852519625600740241,
   unpack 156 1 9796167709066987872792076859949444216260951655,
   unpack 156 1 15352800358693830412729372179705225113990751354,
   unpack 152 1 978908150055096594907999212447820187812696802,
   unpack 152 1 933198557435099869479937458847942212146103485,
   unpack 145 1 9592445291422637549284916871852930092772796,
   unpack 148 1 29313846750620907056462055346724746950440296,
   unpack 180 1 314940454792291574306134416189587498984367330932712067,
   unpack 176 1 84210777120269099687594137381514405589660633394446742,
   unpack 172 1 1088133305952475308559539026956778540700369470879213,
   unpack 167 1 156791537774646398912338852191272690204541890415135,
   unpack 163 1 1470877952556929521489976962966639365035728093079,
   unpack 160 1 1112877918490087477734565297691024208226127576635,
   unpack 157 1 38689694406354062237444339642944166454629188518,
   unpack 155 1 45201938881839345747477835040971181673448544954,
   unpack 154 1 5468997009832791489429718492694671789183509952,
   unpack 152 1 4431775915569334482502806529334138744150124915,
   unpack 149 1 64362721536152392851018908804604607884786170,
   unpack 148 1 299517753177861824446857779669743617776187462,
   unpack 146 1 19185325837063277243500856870825331969310226,
   unpack 144 1 21240764702000378861265554912662646399500768,
   unpack 181 1 578876166956879276330077201502743986736589197074507510,
   unpack 176 1 91852311289908072332840838150952331874979610507157752,
   unpack 170 1 374037583661967388433300446681620411073925956326092,
   unpack 162 1 5299551845783551274088213430214127905619465274890,
   unpack 164 1 5652896127698121028680540121636666192579620263173,
   unpack 157 1 157903963990928272448502808796453921572572511687,
   unpack 157 1 34932989117240876511612350215466958641970358288,
   unpack 153 1 9236552400182853245206783198058941574633324581,
   unpack 153 1 1418206940193122798738647983873554703386257454,
   unpack 150 1 1185485482838183463263577933778896298126521240,
   unpack 150 1 350465679274559280289139628846223918938030159,
   unpack 146 1 74186698868338659002713729464248165870510411,
   unpack 146 1 20631259977343351531428891901813275412832610,
   unpack 141 1 2426583047081006119806297015834619582338048,
   unpack 141 1 682642376823242178066441404369269747646110,
   unpack 178 1 95027094154638836429138967431042788937132318383658021,
   unpack 174 1 19087837401572947025411930078649943203946626747251198,
   unpack 169 1 62704948263107538866566331433380623983190523584405,
   unpack 165 1 37585187597470164257611339737331734847974091877686,
   unpack 162 1 183898740859352346027559682030560852338094849858,
   unpack 159 1 684598093023687766016961161521608270269604582974,
   unpack 156 1 15783359726349506451276442034908449950735368667,
   unpack 153 1 9972254719022095072304357431513542718867865090,
   unpack 152 1 1416487743358519251261955200321451177850576526,
   unpack 151 1 2167064680612792079860974552517934153018614571,
   unpack 148 1 47175184133338702025460107319992818249454800,
   unpack 146 1 74271876797432752255436392893723670555902131,
   unpack 144 1 4012597810242674823930778227253308564334107,
   unpack 142 1 5115293839169073483048037931424913318097299,
   unpack 137 1 16163486375721121168342186849446735167258,
   unpack 139 1 567162631517183926696499155907984752706303,
   unpack 181 1 652683705937432553912766264186904180987590057296429361,
   unpack 174 1 3809036778690317023794206005422205613374674172291733,
   unpack 170 1 332653447475905059435324247687702354410409135919164,
   unpack 163 1 10170453376377730286092929730730433183837406064003,
   unpack 162 1 1169097865811927558100796330815413913136341426519,
   unpack 158 1 323167369613700027295265289217795316300258950127,
   unpack 156 1 19001428809525251164540184477487127684828634390,
   unpack 152 1 5371919220162739304469113003611336878004648373,
   unpack 151 1 351349878608763772794381997142318149702448574,
   unpack 149 1 712884241804218835157328935745354221644293731,
   unpack 147 1 16469317191408091518885418194894406205805194,
   unpack 145 1 37889058874747222565573876139492641201694637,
   unpack 143 1 895234964540098739032234742867962356254036,
   unpack 141 1 2267170596867840131869785487704305994672553,
   unpack 139 1 146047097271931618857430290961811736889086,
   unpack 137 1 151663434180684573466276888044807984275444,
   unpack 137 1 19847817628058479798225974216856874024020,
   unpack 179 1 61435406977520867829415499512193989510481092053948964,
   unpack 171 1 2751304479874440067743001400411808782329809039628917,
   unpack 168 1 88751074916937289909601605827437287592321722520096,
   unpack 165 1 41189580101894096219165238113751568636962092417675,
   unpack 159 1 156229796455704346043026835609635030136674853344,
   unpack 157 1 164367389246406962225927418181929237041777682957,
   unpack 153 1 54490987229712754842053913692283422015606324,
   unpack 153 1 9511168100716088000448848442570121760974670149,
   unpack 151 1 619360693724952807414349273776686270056062196,
   unpack 149 1 541750344573362050184479663671556317192216191,
   unpack 146 1 4143005488642185270624358240412292048095415,
   unpack 144 1 21982340951627953164549971095371685343697560,
   unpack 142 1 521036084845272205626323303668180403422826,
   unpack 140 1 1351550789957401892379590857126425217482949,
   unpack 137 1 34989118012286349831001119067100817199187,
   unpack 136 1 77372272207430981972421567780515068202259,
   unpack 129 1 617660169282413448897386899770442488818,
   unpack 136 1 66074907818923634254503012540025223305089,
   unpack 179 1 114369135478854221897816258616827845703449570770518074,
   unpack 173 1 9666415694384136879357246891141246379503251343213217,
   unpack 168 1 58578976935960751270425476945511879061050847825921,
   unpack 164 1 23348629457642977401674074640958363697800141861916,
   unpack 161 1 163691853774284984261395173966363695134243591177,
   unpack 156 1 74369379288895893830516738117339330861327575924,
   unpack 155 1 9500478032520102934399992524180423824854865233,
   unpack 152 1 4673615372186494646490485216874992904330926233,
   unpack 151 1 663915275401137825543356169507313705783656433,
   unpack 148 1 310408449110812342228395813536864251023778521,
   unpack 147 1 31627867721392616648339908713540647072285568,
   unpack 143 1 8933612234424573285324477111930660716311882,
   unpack 142 1 619555161077202984672787663282089360434490,
   unpack 139 1 546645155511106030639675910105685952223347,
   unpack 138 1 34528350961518519687410165379682411391324,
   unpack 132 1 487082715988416448470201581976020663728,
   unpack 134 1 4626952823077201150266262952984548919616,
   unpack 135 1 8565179935198249520625633988991448289995,
   unpack 135 1 2825337766764572908785709796050771502553,
   unpack 178 1 90039524768357749714285404465500253878333978622781534,
   unpack 171 1 2620472159190819880419284614488337877539643034508938,
   unpack 168 1 90016361708213626541901392937136000867179716831977,
   unpack 163 1 10826488718614186188104228894222141382106137046282,
   unpack 160 1 110070258468805443235403860924177470910357395511,
   unpack 157 1 166264008884822895609964861681476630409439687336,
   unpack 154 1 1970009219487759610149524867984474172628033409,
   unpack 152 1 4581137936426130182266862347298049600819931450,
   unpack 150 1 301675616636706255976495926510007832875171249,
   unpack 148 1 338873203403219864454337230108753614388345994,
   unpack 146 1 13269902772151091214796987816504423517668366,
   unpack 144 1 17963113569830614641814050555313012738802155,
   unpack 140 1 13707153573582766567263141135125454142812,
   unpack 139 1 612918372081565821136388103606211270314296,
   unpack 138 1 284275066713451287104627663721804938303416,
   unpack 136 1 81907325728185087792433393562952428368042,
   unpack 134 1 998575670925339182734457875713240661464,
   unpack 135 1 33410785238417793939237137023564467901500,
   unpack 132 1 4189926286702171900308862455519454364070,
   unpack 135 1 34634475403560004199038370788788970103805,
   unpack 175 1 2351848608829742230857667837096823521672767791896489,
   unpack 169 1 634426372872458275062183640721382449553091675817375,
   unpack 166 1 5735218815616329417088270833054442470774342092311,
   unpack 162 1 4865241733906915645832771455734956824910661197480,
   unpack 157 1 19985082835847822856628467987309102128789751793,
   unpack 154 1 18510486384682765678854194107482860220919817200,
   unpack 153 1 2374154183810256215834577018994826509545739845,
   unpack 151 1 2364742429779038151973423109722420088201301964,
   unpack 149 1 141629088176262361503576530579380792118760598,
   unpack 146 1 81370197606469035357122948361335301495433721,
   unpack 144 1 2725501846254037044107868216191739341854119,
   unpack 142 1 4530452147319241008128722020718454565717394,
   unpack 138 1 59885750361550905863706660297919540677158,
   unpack 139 1 669163524420603950442515761678108717434314,
   unpack 139 1 161604939034150310889825056155711354084957,
   unpack 135 1 9948248424194148339884822767147642362388,
   unpack 133 1 10730804110303377301244234613236286630160,
   unpack 135 1 9505135859994398765983427798724134251216,
   unpack 135 1 3830589618911952975067324447118989964107,
   unpack 135 1 37291323073287183547878015609439061620402,
   unpack 134 1 2722314716382930288130397515727178015560,
   unpack 175 1 5251865386188409851785453954055622760263594867539513,
   unpack 171 1 2702401538669542116582377661093053176531245147451568,
   unpack 167 1 38270811483739625293318455646882062415521623861679,
   unpack 162 1 5764194743085127092986807774906481664429108205680,
   unpack 159 1 60031052288894430957979720777669163133458105162,
   unpack 156 1 75221346694805156561795696935348218216349868634,
   unpack 153 1 485172008465402523130787891480122877700533079,
   unpack 151 1 2376443850455671226800867728530692602372240962,
   unpack 149 1 89118834022371043649191107601034598245331667,
   unpack 147 1 172776789623265766102607653437165488587121394,
   unpack 145 1 9574515423139699901867880049487034447366054,
   unpack 143 1 9051984096400256568553451327073946901096152,
   unpack 140 1 323431342067096289669877733615495552028616,
   unpack 138 1 289376362122961423288829666372082585925341,
   unpack 137 1 138078025122997133482632230495889132934059,
   unpack 136 1 81340300659330380596344206680120613494392,
   unpack 133 1 1746878208774936356634655661556744434339,
   unpack 135 1 36415073463747061454354725823382313553684,
   unpack 132 1 1334314185018270442557310951255055293713,
   unpack 134 1 18624874471307084266594906554161079764859,
   unpack 133 1 2157423922955305354116044362481323755757,
   unpack 133 1 9109144450364168035721514892218397412038,
   unpack 176 1 12900421165899473748717166449449110780711577182535756,
   unpack 171 1 2952760501734815727343666927617331061381571102710204,
   unpack 167 1 43684665235371225175002110007991569372479973764104,
   unpack 163 1 9588737365865337893591781062993840267164985763185,
   unpack 159 1 20407555882396788573343043134790690488057343529,
   unpack 155 1 36027515996513583654880108669927230017266126504,
   unpack 153 1 158424486143214695973089227666349546763175748,
   unpack 151 1 2235514609966616225798823336822502513479886874,
   unpack 149 1 118361282958461926228887734072013349625283110,
   unpack 147 1 134505982402509465166978799137617391149987806,
   unpack 145 1 5537501114183744056194205747230995548720567,
   unpack 140 1 1228843325700719373022319811176635802543280,
   unpack 140 1 84228492235915947662673240829929164428749,
   unpack 135 1 38541248189963783366579341413282018702017,
   unpack 138 1 77972509296897298771369569360113457153501,
   unpack 134 1 21752382416731466457060799670255112267711,
   unpack 135 1 9551129035535894344209590221289400076599,
   unpack 134 1 5342020077812565867292680499424020595596,
   unpack 135 1 2784924620322708856403313000432688594418,
   unpack 134 1 17439887454141189793814377117215159232078,
   unpack 133 1 2306709106454981701779957400387644119914,
   unpack 135 1 9502957429268091941486876109090348115251,
   unpack 133 1 1728121561649939440897086996444379384183,
   unpack 177 1 25253368563236633057884867595287758632192788332503682,
   unpack 171 1 2282227720985004437396495275835246091109663539745611,
   unpack 165 1 2471759632991377904846286466215003158052892820578,
   unpack 163 1 9285216402384189480153706371209566231566583020073,
   unpack 157 1 4742176277543864727928968148213239246698276339,
   unpack 156 1 69329006540693962358941290549400220221312362884,
   unpack 152 1 1209917769895379170132533873521478836480626639,
   unpack 150 1 1329710726878438406777090705509082370519690473,
   unpack 148 1 84530364017001698590890230564544771346657720,
   unpack 147 1 134351580283797883498969540379448004925447736,
   unpack 143 1 117029065937649991821317671961112078881995,
   unpack 141 1 2468701128679750207122240735383978183598103,
   unpack 137 1 163382182010777752197805830011167768096076,
   unpack 138 1 332634794802801968523060034329672542989800,
   unpack 136 1 66203141487535198638492544995820616235379,
   unpack 136 1 69479076037864389359947846273700567816944,
   unpack 135 1 6753661094835797334790986353717956482110,
   unpack 135 1 40179481093045293330897409796453805602391,
   unpack 133 1 2249772388704312652029075927456449587627,
   unpack 135 1 37254107170578774303628912822215240647338,
   unpack 132 1 572131383557377759227319545022706897541,
   unpack 134 1 20342710268561483204868483160878780298716,
   unpack 132 1 530126806189295849728858145227563953768,
   unpack 134 1 16774746927339484932003259238007617466058,
   unpack 178 1 43841742323959230260146966679343116647937427930039025,
   unpack 170 1 1436193750894930694222067842778274221528275963927206,
   unpack 167 1 45172803341957999033226419314764409004175194516369,
   unpack 163 1 9174808517254834127539913058882841824259647412492,
   unpack 158 1 19963501011771455085546610940448632700023696225,
   unpack 153 1 2686440016236798544690711070928696888069509709,
   unpack 153 1 2575008686884094056788545839635864508846403939,
   unpack 149 1 678546385145017150353694898441439600211288010,
   unpack 148 1 80791883322988842896589923538220986552848401,
   unpack 142 1 97146959897511378658391704615478056815436,
   unpack 144 1 4253222943255238348470966231655178222206730,
   unpack 139 1 691818418550848564657316921769009326162655,
   unpack 136 1 9053199881038705724907075175784591888428,
   unpack 137 1 158556086876617643088104593116039485757652,
   unpack 138 1 71988246561496618201602345804091781090773,
   unpack 132 1 1250217697626431366886343990002711113912,
   unpack 136 1 3116022802894972413818646473858236842619,
   unpack 134 1 19807074805537989028246751688794856126843,
   unpack 135 1 6271863531550228298630551064424391220224,
   unpack 135 1 34857897094121089844371953328531230279139,
   unpack 132 1 231426257507368840594477953134379395845,
   unpack 133 1 8558388572043587135318902857416507099581,
   unpack 133 1 2312309495606078699765220850623819834020,
   unpack 130 1 1222188974793388345517333648535334474165,
   unpack 133 1 1912897361525794728677873381177337143212,
   unpack 178 1 6827301359906514834952177436467817985344953423077506,
   unpack 172 1 4684017630997200652699714257775982183553100682030069,
   unpack 167 1 28256852866914480292197883462068849906633756158322,
   unpack 163 1 11539219628830578805018424075128644266885163009300,
   unpack 160 1 321291868690100568922109000394493193718252474994,
   unpack 156 1 85012369872460146832016070535457953401797444775,
   unpack 153 1 540017389824684373758365829678789212298910550,
   unpack 149 1 167251646464239431643617632910108809983107385,
   unpack 148 1 60072639815036117296396298232463841154768946,
   unpack 147 1 145322855490636100778116275029791042884346652,
   unpack 140 1 136287245093677534626779064972032005274306,
   unpack 142 1 5162506150905224279023741272111114586422642,
   unpack 139 1 143689223392347227799050995432528073962341,
   unpack 138 1 280150793028221807881696823880689094470204,
   unpack 138 1 311536682321035998870652629179521739993374,
   unpack 138 1 272530437216191193102820807220756469664998,
   unpack 136 1 15655720889145483903000729298743537890577,
   unpack 136 1 70435264484868532840513851001436289559427,
   unpack 133 1 9086603305681281497572966765877987211824,
   unpack 135 1 38751566594738567497893035816602861723120,
   unpack 135 1 3345796203591251334099702822318526222969,
   unpack 133 1 71175231897459076062207415394063804276,
   unpack 135 1 10170925828280205759327318571068123012219,
   unpack 134 1 20477193070578362476026514512517341847503,
   unpack 133 1 124706403307911643272565451309207614377,
   unpack 133 1 8446206859448681541610174546411659860838,
   unpack 177 1 723490894806447162650744641965743116431607443023786,
   unpack 172 1 5375021423603372416278164116807164086844300294978506,
   unpack 166 1 20163904167887822139524138360406962317533476295590,
   unpack 164 1 20747318666437618250551402615065449362155200415281,
   unpack 160 1 182076975739227081403734093853200024584845512302,
   unpack 157 1 140916909361507175117885585707466391379636528339,
   unpack 149 1 48091598826805812253334706742875687022961281,
   unpack 151 1 2188886236393293955187670555509137759911514652,
   unpack 146 1 8937094119672929666544555661971456973520801,
   unpack 147 1 149232762842504337771522651399069276178686154,
   unpack 142 1 285308881611057801967479169482671417903918,
   unpack 142 1 4451140480585572913508872537824566709514781,
   unpack 140 1 1140250795345195960061456986788791619445538,
   unpack 139 1 592730103974152803166567359816577085043467,
   unpack 139 1 146369249866377473525218460919205092079232,
   unpack 137 1 136978480538354896135952554134187285412879,
   unpack 136 1 17175196594149222280337666529072807129056,
   unpack 136 1 87015457215099935068114682010989578008351,
   unpack 136 1 17624913983826030337245585932267453913687,
   unpack 135 1 37162100964991260870946472491855766126214,
   unpack 136 1 20250101647170533247222879851051493429106,
   unpack 135 1 5899873628275481447730530872434901618927,
   unpack 135 1 5106912640738910142101563838704284231415,
   unpack 133 1 1057462582713986155191093488146013655036,
   unpack 131 1 214610022635827299462286933300107167049,
   unpack 135 1 9845419552429516714429493002448417564639,
   unpack 136 1 9069419648942502128945661814891980581766,
   unpack 179 1 9822483622624477579622515925995714010010503190451267,
   unpack 172 1 4780907097613084166961328346402768060928849303482554,
   unpack 166 1 12347586264479007282273391667360305892378358422381,
   unpack 164 1 22369963453158597176205449347201480337392748273745,
   unpack 157 1 42234504559452541928265453327038086838470276498,
   unpack 156 1 82119045161453365430346737909683582832993847482,
   unpack 153 1 182455269664375667534904129188727588556351978,
   unpack 151 1 2728979922340125940213110511089384061458372409,
   unpack 149 1 162634922181189314562303735512039923728795602,
   unpack 146 1 71761015960892019356369049476420033512323196,
   unpack 146 1 15508660625670968172379623535262113916144446,
   unpack 142 1 847773976923292829631742792914148700653501,
   unpack 142 1 713575051075938216717860787278473146131648,
   unpack 139 1 604414085007761847083945193761620544142035,
   unpack 139 1 163319355731015811307640731137943891645775,
   unpack 138 1 42220312086071682592539358241741031619582,
   unpack 136 1 11178605281782382051122478410785064021507,
   unpack 135 1 41303647600723359378843592333639438372142,
   unpack 135 1 6160144512675604825934320178176421855742,
   unpack 132 1 4583802285903418767007707573468143706092,
   unpack 136 1 71084811016399366140883389576087531361079,
   unpack 137 1 134039444320519109955122257126380095550677,
   unpack 134 1 21760283997316017715717399901598976431847,
   unpack 135 1 32892436314926529478776029779835840368657,
   unpack 135 1 41299223407310719327199812828832425502223,
   unpack 135 1 32755037466714604554924851851134783662926,
   unpack 134 1 3009494031240990352256989827063720818086,
   unpack 134 1 21396282602719422669573789873877042145063,
   unpack 82 1 207159643201707714725844,
   unpack 73 1 8003526809605682664526,
   unpack 68 1 13004535183116009891,
   unpack 67 1 120855596275423537203,
   unpack 65 1 8482458645840148170,
   unpack 62 1 3743697019306230078,
   unpack 59 1 139256001909193721,
   unpack 51 1 425634153893661,
   unpack 51 1 263397985539203,
   unpack 52 1 3459060837577578,
   unpack 50 1 102728839640074,
   unpack 48 1 254230798253267,
   unpack 47 1 5717405334129,
   unpack 47 1 125560422652719,
   unpack 47 1 15723184435602,
   unpack 47 1 127639753245710,
   unpack 47 1 12222069258143,
   unpack 47 1 127908263607643,
   unpack 47 1 13105118449522,
   unpack 47 1 127940173226122,
   unpack 47 1 12675009064460,
   unpack 47 1 127645412628209,
   unpack 47 1 12907512232727,
   unpack 47 1 128373923998658,
   unpack 47 1 13452149873512,
   unpack 47 1 127467953144153,
   unpack 47 1 10690153287783,
   unpack 47 1 124492165511528,
   unpack 48 1 70018959669972,
   unpack 181 1 192602656843200066182862933563088595041903440953510768,
   unpack 174 1 18031284684988382818137957210151324995677591023967748,
   unpack 172 1 741210264176884307285630305326468906375502122798598,
   unpack 168 1 347121355732938677382705308577199767311605693533540,
   unpack 165 1 10294303956326072368128669595745303619257546323682,
   unpack 161 1 2898798842890674711861616948638596533259356973957,
   unpack 159 1 59728350311462288091563285265257584199707232309,
   unpack 157 1 141125210173820271251828870729559480365125209143,
   unpack 154 1 3711831966726357774787574177632109172893379655,
   unpack 152 1 4745566060196009340063219957362468382127961111,
   unpack 150 1 354934431328253345318613255970457613108418429,
   unpack 147 1 158509577220898220580328678489421356486164722,
   unpack 147 1 33540469061232969924012545927914393433172622,
   unpack 146 1 75130387080908876669159813412607305166758846,
   unpack 145 1 4753553640967586216371998204873572147726834,
   unpack 145 1 35682334549467186705284207753793294412619742,
   unpack 144 1 288520573555188371623246396770029684447715,
   unpack 144 1 19469116740456015539402415859044846489746584,
   unpack 144 1 4828250676701553303793258864561517927858124,
   unpack 144 1 17620165956157826020218723823730589198100814,
   unpack 144 1 5067206520325805469705923066739645462822038,
   unpack 142 1 5296391437320907300720495224209450033355279,
   unpack 143 1 1007563232868154495112615925337647275904365,
   unpack 143 1 9955080104174317373896157094047753081412287,
   unpack 143 1 2568754893810862472847095544213873092765578,
   unpack 142 1 4631201500885113795623247328632736209627604,
   unpack 143 1 1413193907804517177536931574023918835984803,
   unpack 143 1 8935693503974058114636027902871388673906135,
   unpack 144 1 3374160653977064995020949538237086519707484,
   unpack 48 1 54021426212753]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 69 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 69 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 69 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 69 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 69 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 69 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 69 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 69 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 69 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 69 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 69 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 69 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 69 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 69 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 69 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 69 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 69 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 69 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 69 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 69 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 69 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 69 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 69 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 69 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 69 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 69 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 69 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 69 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 69 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 69 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 69 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 69 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s69

namespace FermionOffset.Pt30s70

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 141 1 2393796574908163946345982392040522594123776

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 136 1 21447871519867805265680275380939901693605,
   unpack 130 1 222074250306397704529600133551049574986,
   unpack 124 1 19751771717512458742188846035451730211,
   unpack 125 1 5581737995267458497800002645716666528,
   unpack 118 1 299796853789582369749824398830944961,
   unpack 114 1 2117653041769564393905580357910704,
   unpack 121 1 452277833059783743495390701457293421,
   unpack 116 1 64241787378052582364685834584516586,
   unpack 108 1 288621481857746841978120485863131,
   unpack 106 1 63189608958207316443307695850978,
   unpack 119 1 137567158928602512880794036377492687,
   unpack 112 1 787359763785879254878518140269224,
   unpack 107 1 15042125984989825524887699397197,
   unpack 100 1 1034702724159326805994607207362,
   unpack 98 1 15911188451895315514501431586,
   unpack 115 1 4780363930094530908659269168429092,
   unpack 107 1 23169612879988003796710549262033,
   unpack 104 1 1043497653371492902488824645524,
   unpack 98 1 259975658456339415805504112077,
   unpack 95 1 6892643688291856211353771084,
   unpack 91 1 2153374259832310362348787410,
   unpack 113 1 790526715844829974057805723080812,
   unpack 105 1 34378077054527133274391878763631,
   unpack 102 1 708863056671964299098947822128,
   unpack 96 1 15087403178167951743850409801,
   unpack 94 1 3670246343555103063906090719,
   unpack 88 1 61733834218966122147690356,
   unpack 84 1 16984160023621934002291450,
   unpack 109 1 80388303389109131380731654227416,
   unpack 104 1 19634447041996681327230368525471,
   unpack 99 1 116892328865091906017789074527,
   unpack 94 1 18733390525835514974191220944,
   unpack 90 1 1402098672540919949228924,
   unpack 86 1 72695500917283373845964165,
   unpack 85 1 30223327407085106506259652,
   unpack 82 1 4537194204310454776261744,
   unpack 108 1 60085319577341594808290329234895,
   unpack 100 1 1161715631206463413266932852070,
   unpack 97 1 10855872354546172210117820786,
   unpack 92 1 4232730894319456197250655669,
   unpack 89 1 124293586909041177432263528,
   unpack 85 1 9317493674477024657962028,
   unpack 80 1 17102945499665336932071,
   unpack 78 1 249924674354284223081119,
   unpack 78 1 69906935345144124726516,
   unpack 105 1 9036305870449006697379505607624,
   unpack 100 1 959834795691594066729473936137,
   unpack 93 1 230036168690741532195852254,
   unpack 91 1 1912309396093630656140407476,
   unpack 84 1 15697062890062653658226971,
   unpack 82 1 4000119842226355707528581,
   unpack 79 1 501857933219500124338584,
   unpack 78 1 242908333776684650399255,
   unpack 74 1 2239178401504311473781,
   unpack 73 1 7297308608057289226470,
   unpack 102 1 621789434743704851328655135245,
   unpack 97 1 150788746279810541039438177068,
   unpack 92 1 882250098304616751046671287,
   unpack 87 1 135315653931087415051016863,
   unpack 84 1 2082910654220542439268251,
   unpack 80 1 62970471020481781257959,
   unpack 78 1 63506185115658663836423,
   unpack 74 1 15637022652403150697642,
   unpack 74 1 4183959934336013937590,
   unpack 68 1 250075485805151300702,
   unpack 69 1 90574451797021173103,
   unpack 100 1 169852766229241871465123366687,
   unpack 95 1 34116294558717366685058353951,
   unpack 89 1 71668461675218540426536187,
   unpack 86 1 61395590555941324466019813,
   unpack 81 1 1991508882197918398847632,
   unpack 78 1 274696608049845311378751,
   unpack 74 1 3529892401448172346176,
   unpack 74 1 15177447231211584279329,
   unpack 71 1 396978019303001788855,
   unpack 69 1 492479001598993097175,
   unpack 65 1 2109045274536922738,
   unpack 65 1 32587736186548720328,
   unpack 97 1 4258903437513858145029961953,
   unpack 93 1 9037230345656893548003190787,
   unpack 88 1 73639758009938688644113166,
   unpack 82 1 686185300076706872056811,
   unpack 78 1 10160359721013397764700,
   unpack 75 1 32194530018563177298378,
   unpack 73 1 463980214952054845795,
   unpack 71 1 2084375800982598569044,
   unpack 70 1 227142062313805679986,
   unpack 65 1 35552540978275814125,
   unpack 66 1 17488145271251617478,
   unpack 60 1 130100335245088148,
   unpack 62 1 939954509828860079,
   unpack 95 1 6399644879998203723549466450,
   unpack 91 1 2162456090114501082918300845,
   unpack 86 1 10289264430009715522143872,
   unpack 79 1 37965581600829631429371,
   unpack 78 1 70507574641021046507761,
   unpack 73 1 8567280066763102623421,
   unpack 70 1 112184434995622098205,
   unpack 70 1 1017724155666171667138,
   unpack 66 1 4974504889904309678,
   unpack 66 1 58574730909254066457,
   unpack 61 1 61764553406615218,
   unpack 62 1 3636128620375179499,
   unpack 58 1 55084413433332933,
   unpack 58 1 255812049397064889,
   unpack 91 1 489194617455580895714408288,
   unpack 88 1 234004189680606603512665447,
   unpack 84 1 3925463042188120579935398,
   unpack 79 1 531390427406416981699910,
   unpack 75 1 8340833038723657798765,
   unpack 73 1 7444759341759683515678,
   unpack 70 1 259955912579421527813,
   unpack 67 1 123590904839354151309,
   unpack 66 1 15261893781429400480,
   unpack 64 1 15617247882969097294,
   unpack 62 1 1071259182218377956,
   unpack 60 1 891831014662301597,
   unpack 58 1 27852499420795577,
   unpack 56 1 61833853658501469,
   unpack 55 1 3364490869951034,
   unpack 86 1 14627103258513439875748524,
   unpack 83 1 7802563322864282528976554,
   unpack 81 1 529649912398361399314571,
   unpack 78 1 275089242458523110026813,
   unpack 75 1 1097909649168001760413,
   unpack 72 1 4079562460621550567037,
   unpack 68 1 57674805727018375028,
   unpack 66 1 57212903730002446103,
   unpack 65 1 6045555736805982789,
   unpack 63 1 8249186192990555918,
   unpack 61 1 483846490905108547,
   unpack 59 1 436502194596509763,
   unpack 57 1 22460226072106674,
   unpack 55 1 29761976274243116,
   unpack 53 1 1692559627362572,
   unpack 52 1 3502632152963063,
   unpack 91 1 602513621953320675502242690,
   unpack 86 1 62439845808973205436820240,
   unpack 82 1 1098275376678938847286699,
   unpack 78 1 281215936952312024338420,
   unpack 75 1 5269976472361428682549,
   unpack 71 1 1806656626651400835284,
   unpack 67 1 10987648554141245181,
   unpack 66 1 59085064303652309812,
   unpack 65 1 8503754339680749312,
   unpack 63 1 6923684281402143733,
   unpack 61 1 548116924111606996,
   unpack 58 1 252955918890132519,
   unpack 56 1 7749473298758420,
   unpack 53 1 8416262412885524,
   unpack 52 1 525726694347681,
   unpack 50 1 850334397310411,
   unpack 47 1 777785964882,
   unpack 89 1 114836677539690155647136394,
   unpack 85 1 35050164156638291921678133,
   unpack 81 1 36080513774633121554214,
   unpack 78 1 229284977183679622482419,
   unpack 73 1 260766039967211157381,
   unpack 70 1 949752982303236452096,
   unpack 68 1 59518902533492992574,
   unpack 66 1 62672092638537435656,
   unpack 64 1 2423557200200251691,
   unpack 62 1 4214264253969618916,
   unpack 60 1 175865715639056419,
   unpack 58 1 236578028811478611,
   unpack 56 1 17135605258767795,
   unpack 53 1 8392200333937439,
   unpack 51 1 394175930036842,
   unpack 50 1 994735674558716,
   unpack 50 1 930751197582731,
   unpack 48 1 231179005909338,
   unpack 87 1 22446133126057619428244102,
   unpack 84 1 16095939329237465130343700,
   unpack 80 1 49922262908504907858800,
   unpack 76 1 70124199837322204357732,
   unpack 72 1 287181462645162072632,
   unpack 70 1 1021573703788662872370,
   unpack 68 1 60037669890316693904,
   unpack 66 1 55342117762785697435,
   unpack 64 1 3604903019794931824,
   unpack 62 1 3767708361777863076,
   unpack 59 1 6129256475946574,
   unpack 57 1 131804980309522104,
   unpack 55 1 6466772414151718,
   unpack 52 1 4450351103678962,
   unpack 51 1 93678312530950,
   unpack 48 1 26135210768051,
   unpack 49 1 92152124939177,
   unpack 45 1 8049673613921,
   unpack 48 1 63642225525995,
   unpack 89 1 85712687991503937780111816,
   unpack 85 1 29900678023850902269914669,
   unpack 80 1 189811566911132410441153,
   unpack 76 1 60581261974389722493934,
   unpack 72 1 391196749511931353294,
   unpack 70 1 973130073855786248341,
   unpack 67 1 14171468838034972651,
   unpack 65 1 34175528866967876816,
   unpack 63 1 597280868559569768,
   unpack 61 1 2228375424385963050,
   unpack 59 1 113716455256731920,
   unpack 57 1 117402593216162921,
   unpack 54 1 1966385762172888,
   unpack 52 1 3986983093514313,
   unpack 47 1 25875866962374,
   unpack 50 1 932687840031667,
   unpack 49 1 505747031399188,
   unpack 48 1 256303059263362,
   unpack 47 1 15105145760757,
   unpack 47 1 115652829957253,
   unpack 89 1 3052308488924101594542298,
   unpack 85 1 33705215208944833904537069,
   unpack 80 1 3426504564685670091561,
   unpack 75 1 33221221548552137802262,
   unpack 72 1 905971327028107190336,
   unpack 69 1 483064848407517310716,
   unpack 67 1 24215289357806778385,
   unpack 65 1 30816544704543838878,
   unpack 63 1 1445368105166412906,
   unpack 61 1 1850040265113804668,
   unpack 59 1 120413086072634430,
   unpack 56 1 61690809279826596,
   unpack 55 1 8755179102286838,
   unpack 50 1 176903366625939,
   unpack 51 1 253403611032227,
   unpack 49 1 36270924457395,
   unpack 49 1 79825795792544,
   unpack 45 1 29000245640186,
   unpack 47 1 10495540066767,
   unpack 46 1 11486231394545,
   unpack 47 1 34173208763808,
   unpack 88 1 3217769194676399992806537,
   unpack 85 1 30036098881957249522378308,
   unpack 80 1 111419855965949921240846,
   unpack 74 1 18658529724314600854251,
   unpack 70 1 115600157409339807069,
   unpack 69 1 460115427069862947390,
   unpack 67 1 29817276432617229927,
   unpack 64 1 18274401229448455756,
   unpack 63 1 2212366962693248463,
   unpack 61 1 1803568437634422533,
   unpack 58 1 69034842771532059,
   unpack 56 1 70146312967791508,
   unpack 52 1 75866094569869,
   unpack 52 1 3441131748466039,
   unpack 49 1 129338375401962,
   unpack 49 1 528153192224554,
   unpack 47 1 136890039688913,
   unpack 48 1 261183351878694,
   unpack 46 1 6295449289083,
   unpack 47 1 108275869352825,
   unpack 43 1 7812001973115,
   unpack 46 1 59054035614990,
   unpack 87 1 34119817329687459187308789,
   unpack 83 1 8444418898676187074037637,
   unpack 79 1 77046395039928545102622,
   unpack 74 1 16583468335468271848801,
   unpack 70 1 152210175337126819102,
   unpack 69 1 472052340433801396742,
   unpack 66 1 5670050922452210780,
   unpack 64 1 15064947531445884305,
   unpack 62 1 576379627174330579,
   unpack 60 1 963696152623470440,
   unpack 57 1 1432889103631481,
   unpack 55 1 32030693655906451,
   unpack 52 1 833223934210955,
   unpack 50 1 946289184540934,
   unpack 49 1 38704504305029,
   unpack 45 1 33129469041140,
   unpack 49 1 119793771933550,
   unpack 46 1 67072092500434,
   unpack 47 1 28574596958497,
   unpack 43 1 1615094651977,
   unpack 46 1 14836385141658,
   unpack 45 1 34431334930743,
   unpack 44 1 254900405795,
   unpack 84 1 2287572128902496516715516,
   unpack 81 1 2028990939647822766891617,
   unpack 77 1 10014945465396270948891,
   unpack 73 1 9381423421500679081672,
   unpack 71 1 435314002402103884888,
   unpack 68 1 282650892223089335242,
   unpack 65 1 2822105908301537235,
   unpack 63 1 8400097526359642518,
   unpack 62 1 1127334135778262197,
   unpack 59 1 465492762391573203,
   unpack 56 1 6033892397682325,
   unpack 54 1 16547179186698275,
   unpack 51 1 201061278706734,
   unpack 49 1 473316857273684,
   unpack 48 1 38133675281074,
   unpack 49 1 545826826252551,
   unpack 49 1 138759170239419,
   unpack 49 1 436060170505976,
   unpack 48 1 56948888368027,
   unpack 47 1 133246496992159,
   unpack 47 1 22708740173369,
   unpack 46 1 63101251407303,
   unpack 46 1 10534744419361,
   unpack 46 1 53880415907940,
   unpack 88 1 3910394216264936823327926,
   unpack 83 1 8122318925184957702137056,
   unpack 78 1 53670395419420225584167,
   unpack 73 1 7685067935362669493871,
   unpack 70 1 25136270396507736903,
   unpack 67 1 128998635781465141821,
   unpack 65 1 3060434430196451812,
   unpack 63 1 7412093737010341764,
   unpack 60 1 29324018487456164,
   unpack 58 1 238885957417575715,
   unpack 57 1 24828829247679089,
   unpack 54 1 13691611343610575,
   unpack 46 1 10686688503265,
   unpack 46 1 68434111968225,
   unpack 50 1 114884950646166,
   unpack 47 1 106138297391198,
   unpack 49 1 88888469989450,
   unpack 48 1 256376137946151,
   unpack 48 1 69467578997932,
   unpack 46 1 67213393293594,
   unpack 46 1 390298470189,
   unpack 44 1 15714921669832,
   unpack 43 1 8043024206210,
   unpack 36 1 2921060144,
   unpack 45 1 27487119703717,
   unpack 90 1 54580461144601944555207426,
   unpack 84 1 17109770855589457273253957,
   unpack 78 1 63256511226214533229323,
   unpack 75 1 33199234741709811907832,
   unpack 70 1 95438419918025539364,
   unpack 69 1 447161882025949541618,
   unpack 65 1 408106379453508879,
   unpack 61 1 2106397731792110520,
   unpack 59 1 6815701234821053,
   unpack 59 1 574770168676240870,
   unpack 55 1 33697629469664979,
   unpack 55 1 32896079888347810,
   unpack 51 1 158905238285044,
   unpack 46 1 61623380287716,
   unpack 48 1 213290394015526,
   unpack 49 1 504577833620209,
   unpack 47 1 18400135507848,
   unpack 49 1 432641651658383,
   unpack 47 1 25325682656835,
   unpack 48 1 219144527651906,
   unpack 47 1 15802102823782,
   unpack 47 1 128858256477083,
   unpack 47 1 26737883913876,
   unpack 48 1 219257263514528,
   unpack 46 1 13060899753880,
   unpack 47 1 117413870399290,
   unpack 92 1 553781878490527615489144201,
   unpack 85 1 30024119526241999041118223,
   unpack 79 1 132495982397455009714945,
   unpack 76 1 74574864614535991029504,
   unpack 72 1 645689774151936797633,
   unpack 70 1 897978790075187556249,
   unpack 64 1 528949329900676707,
   unpack 62 1 3484493737824337906,
   unpack 61 1 4911424025188291,
   unpack 59 1 495922711274191627,
   unpack 57 1 22340325228685884,
   unpack 51 1 1770151883016696,
   unpack 55 1 8834344588756338,
   unpack 52 1 1035194765111299,
   unpack 51 1 416920619814048,
   unpack 48 1 265118756147120,
   unpack 49 1 54618085004003,
   unpack 47 1 123897109812010,
   unpack 48 1 46221603390982,
   unpack 45 1 2491570316031,
   unpack 47 1 18370895927107,
   unpack 46 1 53145394460866,
   unpack 46 1 61848541448584,
   unpack 43 1 778893705252,
   unpack 38 1 57837979705,
   unpack 47 1 132069113479829,
   unpack 48 1 31625595626747,
   unpack 94 1 4606896903807917422721865354,
   unpack 86 1 59890815993472765323848067,
   unpack 81 1 102006801137329579472741,
   unpack 77 1 139676564254337917050272,
   unpack 73 1 266808767320871344116,
   unpack 70 1 1002353094779740596219,
   unpack 66 1 10303233616934395679,
   unpack 65 1 28971256411681860544,
   unpack 62 1 97466529236528794,
   unpack 60 1 912599636759429842,
   unpack 58 1 4655687919304779,
   unpack 56 1 64245572402290698,
   unpack 55 1 2752928266294128,
   unpack 53 1 7099766912240092,
   unpack 52 1 913217820253542,
   unpack 49 1 548178360604583,
   unpack 48 1 42260841365008,
   unpack 49 1 120790050744293,
   unpack 48 1 221244858868694,
   unpack 46 1 58634799932309,
   unpack 46 1 1631372727351,
   unpack 46 1 54004590409589,
   unpack 46 1 10568030395222,
   unpack 43 1 7911857942062,
   unpack 47 1 113650458391973,
   unpack 45 1 5559004960862,
   unpack 44 1 1507563232029,
   unpack 47 1 140093625825622,
   unpack 95 1 7216146797495519937125800357,
   unpack 87 1 142698359324937211477024284,
   unpack 83 1 408956670682447657803746,
   unpack 79 1 485493562013461341572284,
   unpack 75 1 5117193840761875388600,
   unpack 72 1 4110462642578610033621,
   unpack 69 1 16981993876637031316,
   unpack 67 1 120129775216427127389,
   unpack 64 1 535761089274558780,
   unpack 63 1 7677539793318026686,
   unpack 60 1 24472470915297197,
   unpack 60 1 870572650259164128,
   unpack 58 1 29710828216898040,
   unpack 57 1 121851767346636370,
   unpack 54 1 544291208423889,
   unpack 51 1 2017186737943686,
   unpack 51 1 1738517418249152,
   unpack 50 1 211507406055688,
   unpack 48 1 266833066705717,
   unpack 50 1 977850530988025,
   unpack 51 1 488987803836711,
   unpack 49 1 518632401342621,
   unpack 49 1 120508125757130,
   unpack 50 1 1036070017167952,
   unpack 51 1 416614985359239,
   unpack 48 1 262433639726349,
   unpack 49 1 457510807623749,
   unpack 51 1 434365161703319,
   unpack 52 1 4480568039403851,
   unpack 96 1 13272765975010399055561818767,
   unpack 89 1 505640668838938422051108161,
   unpack 85 1 7668409135103214996657074,
   unpack 81 1 2065454853902626829944769,
   unpack 77 1 7381449286695495544049,
   unpack 75 1 30378523691351624444315,
   unpack 72 1 967566772690974348620,
   unpack 69 1 565915940492500927916,
   unpack 67 1 9997381348622095844,
   unpack 65 1 35912101314724424481,
   unpack 64 1 3492527722509415827,
   unpack 62 1 4453049847770581799,
   unpack 61 1 59108680427656020,
   unpack 60 1 1049268910976169737,
   unpack 59 1 107159713264929515,
   unpack 58 1 229745745511496849,
   unpack 57 1 13147343905225442,
   unpack 57 1 124512150284837116,
   unpack 57 1 23659700980983989,
   unpack 57 1 115140967910935079,
   unpack 57 1 35025918651031113,
   unpack 56 1 69548725489375143,
   unpack 56 1 5141712088564934,
   unpack 56 1 60822129204513864,
   unpack 55 1 1388466607583171,
   unpack 55 1 31225138572059884,
   unpack 55 1 4098562917198690,
   unpack 56 1 57510843737253509,
   unpack 57 1 23197925358806998,
   unpack 59 1 469643033046823621]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 30 70 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 30 70 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 30 70 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 30 70 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 30 70 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 30 70 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 30 70 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 30 70 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 30 70 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 30 70 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 30 70 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 30 70 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 30 70 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 30 70 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 30 70 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 30 70 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 30 70 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 30 70 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 30 70 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 30 70 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 30 70 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 30 70 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 30 70 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 30 70 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 30 70 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 30 70 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 30 70 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 30 70 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 30 70 d t 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line29 : Series.rowCheck 30 70 d t 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line30 : Series.rowCheck 30 70 d t 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 30 70 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30

end FermionOffset.Pt30s70

