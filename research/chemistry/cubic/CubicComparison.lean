import RemoteBound

-- Credit: @bigdog69-lab
/- Comparison witnesses for Prizmic's cubic Question 7.1, arXiv 2612.04745.
   The Omega Institute's trureturing previously proved the 40 and 42 comparisons.
   Project note by @mrcoven94 reports matching numerical values at 40, 42 and 44.
   We regenerated the graphs by degree-preserving edge swaps and encoded
   shortest-path first hops. The proof uses only the certificate values.
   Each nine-bit entry stores the first hop in its low six bits,
   with the remaining three bits giving the route budget minus one
   away from the diagonal. -/
namespace CubicRouteBound

def tot : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => tot n f + f n

abbrev Table := Nat → Nat → Nat
def deg (n : Nat) (g : Table) (x : Nat) := tot n (fun y => if g x y = 1 then 1 else 0)
def total (n : Nat) (g : Table) := tot n (fun x => tot n (g x))

/-- All rows have exactly three edges. Every target is reachable by repeatedly
taking a unit edge on which the remaining length bound strictly decreases. -/
structure Route (n : Nat) (g : Table) : Prop where
  zero : ∀ x, x < n → ∀ y, y < n → (g x y = 0 ↔ x = y)
  symm : ∀ x, x < n → ∀ y, y < n → g x y = g y x
  cap : ∀ x, x < n → deg n g x = 3
  step : ∀ x, x < n → ∀ y, y < n → x ≠ y →
    ∃ z, z < n ∧ g x z = 1 ∧ g z y < g x y

def every : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => every n p && p n

theorem checked {n : Nat} {f : Nat → Bool} (h : every n f = true) :
    ∀ x, x < n → f x = true := by
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    intro x hx
    by_cases e : x = n
    · exact e.symm ▸ h.2
    · exact ih h.1 x (by omega)

/-- Each matrix entry is nine bits, the low six bits store the first hop,
and the top three bits store the distance for distinct vertices (1–8). -/
def entry (n code i j : Nat) := (code >>> (9 * (n * i + j))) % 512
def tab (n code : Nat) : Table := fun i j =>
  if i = j then 0 else entry n code i j / 64 + 1
def hop (n code : Nat) : Table := fun i j => entry n code i j % 64

def validWith (n code b : Nat) : Bool :=
  let g := tab n code
  let k := hop n code
  decide (total n g ≤ b) &&
    every n (fun i => decide (deg n g i = 3) &&
      every n (fun j => decide (g i j = g j i) &&
        decide (i = j ∨ (k i j < n ∧ g i (k i j) = 1 ∧ g (k i j) j < g i j))))

def Below (n b : Nat) := ∃ g : Table, Route n g ∧ total n g ≤ b

theorem unpack {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem ofBound {n code b : Nat} (h : validWith n code b = true) : Below n b := by
  simp only [validWith, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨tab n code, ⟨?_,?_,?_,?_⟩, h.1⟩
  · intro x hx y hy
    simp [tab]
  · intro x hx y hy
    exact of_decide_eq_true (unpack
      (checked (unpack (checked h.2 x hx)).2 y hy)).1
  · intro x hx
    exact of_decide_eq_true (unpack (checked h.2 x hx)).1
  · intro x hx y hy ne
    have z := of_decide_eq_true (unpack
      (checked (unpack (checked h.2 x hx)).2 y hy)).2
    exact ⟨hop n code x y, z.resolve_left ne⟩

open scoped BigOperators

theorem sumFin {n : ℕ} (f : Nat → Nat) : (∑ i : Fin n, f i.val) = tot n f := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [Finset.sum_range_succ, ih, tot]

set_option maxHeartbeats 12000000 in
theorem witness40 : Below 40 4948 :=
  ofBound (code := 0x991ed168b99a2a653245a2cf68b454c9173244cca66793c22e607a3d1ed167b449e513333d9ee648945cc8f13801ced56aa1d8e472ab9daac74aa1caae74ab9c2a476aa9cce9533b9dced56ab1d4ea703b1daa8773a9d2a8744b2400d364b4ca68949b4d264522a150a9329b15a6c509a2592c524a1592c962b4c12c564a240a9342b4da6496c341b00028134b0d8682411acd48360a0186c261208d4c135301046a341ad866b619ad866a41a0986816230d06f3418c5000279a0866f078bd1048318a0904f21920de6f3413c10634412046633790c5e63019a0c64f3790c466a251ba4d4e8019a944e9743a948a1519a8d2ea51a8144e935ba8d46a341ad466c519a9d2a375a8d46eb51bad46c310a6586c360004449b4d26d362361b01829a61a6c409b61309869b1130d84211126c44231126044216188844391d00c44021c880063b018ec76221d8e846231d0e47423018ec0403118e804211080c40390180044231180004a9552ed56aa5d2ed50025caec14ab04aad70ba042ad52bb05aa956aa05ae4120a05aed74aa05aac16ab0402c144321baa311975bae34e8003b1d4437546c82eb21ba9d4eb749063644753aa364221c6086e98d90c824221baa36f3892ea22f0892ee22b87800e26f289bce20bb892e622ba893c9e71388c4de6bb79ae5e51279aed74f3792ede673688ace8d2698ada67469b400228690ada629698a5a42939b4c5470391c9a272390ac54d3680ace42a691cc56ca648a994cc158ac34ca0d86450021432d962b14b2c542b15065962a15b3054190d0a436cb640a8301b0db2c56a25138d46b151ac946b351281c4e001b8966a059a8146e2712d146e17128564e371b8d62a258b8d46e1592cd44a955365028341a0d52aa41aa9b0db6c00904ac542ad56ab41aa106ab6d20d56aa6db69b4aa40b6db2db412ad04130942245229042a170b09c8c272209480050909c8c230a90846461390c88270a85c28270b09c2616100984e16fa7ca6dd4e974a6d30f9743ad36fb753e930037cbe9d09b75badd69b7d3a9f4fb7d269d6eb7526936eb4cbed341309b4824626904da46309b45a6d06a044266001985a6136884c261269840c4633198824d13134c261008988c33099b2994cb99bea60fb653ed92cb9832d92fb7c00a64fb994c595337db29f4fb65cce63336532e64cb98bee64391db4a2710898e4771288c45a6d0698ee2511690e0071289b4e271268c49a6d31d8ee203b69348791269b48772b5c4aa16ba5c42a12ba5caea552b95ae610bb852ed700395c2e152b95c2d770a84cad770b94ca6170a852ea527a3d1e4d669359acf673351a4e672399a8d66b399e8d678011e8d078381ace272389ecf66b3d1cce673351c8f1399dce824432104e77392110c2442099042641094ee76129c00c833b9dce82642214e0853b2190c82400984e76ca65b22411a9148e34c98d46d92cc8c326471b8cb2e472291c60072390c8a391b65c6a36c98d32e44ca91c6a31399c929264a49928973b9da49264b49ced264b9d4ed244848ced200148a4c94934812a753a2512c973a9da4494934938928924996cb45c49a41c4e171b8d265a71969c6e049a4d229000a48b0592d24cb6e32cb88b45b7096d249349a4245208948e271288c49272289486451391c86272049c8642914801244934924e251391a4e492291a4d26b3058cd623359ac8620a1982968b159829640859029660b052c86632062c0020a050cd66b019acc1609580246673059cce60b39148a20b29824e4523982ca40a0502ce609399501470391c41000299c8a652051c4a2530402c161b1186c461c0c884445a0d868b21b2d06846232d86c44222d06c36592d968b05801884342311060401b0c968427a3c4acf4033d4a4072b01caa552b95cae552b019ec03293d1ec007a3d1e8067b0000cf40100ca8072b3d800028a4586de2f27986c36f078bcc321b4506914f24586de6f344229e48b0dbcde4190da20068a7906830194586de33099c0d4701514020533512894731514ce073250cc14703994ce65335128d47028140e600281a86070399cc606030100a311b8d80404618d46cc71a3146cc6613198cc60301986340331c60c4633080a340001808071a30980072b6c4adb6db714ae56db6dca1c0d970b6e552a71369c32a71b69b52971b8dc4e26cca9b6e39400db2db71b8a57028142a170380422070b29c2ca45381946150b85c0a030b29c2e170229c2ca25029408a30281c2002528514604436d36db44321148a6d921109b0db6cb6ca64321371b6db28909b6422a36ca25029b60865320b64a0022114ca28a45b0586b358b0d86b245a29668959b0186c059a2964c344229848b5930566b345a2516b259ac98488012cd66fa7dbf0c4637d96cc0fb313e8b65a313ecc2f930becc4fa2d98cc6592d960c0592d98cb6f931968b45a30008c44a8092c6233814020632198cc964b198ce064a19c0a044a25928624b2592466328012c6300191260703190c00) (by decide +kernel)

set_option maxHeartbeats 12000000 in
theorem witness42 : Below 42 5566 :=
  ofBound (code := 0x341a06268091202271341a0e27238944646814144a44839148e288041205051389a0d051389c89032290c4e252389aa006635118d46633198942ab5098546625198554a2302a142a231a8956a356280c6ab5498954a25598d4463512ad567b480080603011ed24013d00d269401a4d22934980c06033d1e1267a3c1e4f202499ed229302009240249248f20000c4d7468011aa2668889b0d6695d9a5751389aee20bb5e1a976bb359aa266b881ae24ba3544e24bb359a97313891a4d71a75c6a10037446e110b8dc6a30eb75c72370b8dc65d6eb7646dd50a8d466330974c6614ea8d3aa14eb8dbae16ea8452da62aa58a00749a60a9a42a690ac57486934a96d1158a9a2d3698a696d2a58ac56d415d2c542b680a5a54b688a85473951ce512b3800ce32a39164b32b2d16cb65a3916a5674399cce729389c0e52a9416a57292dcace72a2d96ce65b3852c373099cc69748014cc361a9986a621aa586a9333a5d2e674a0d866974aa4cc83733988683733a552e901a0dd2a666b951a4d12c94ca8d003299ae532b35950a452291aa56549614cd25395caa506a954a0a72b95144a72b299a8a469359e9327c3d9e9347b0984006134e1e932114d9ecf69b09a65309a3c848f0793d9ed367a099e8241309a693410099e8f6a95502c16420510c860b2000886ab5490c16a95590810aa55aac16425582d540a5490d56a821829520b21108800905aed76215d168425a5d96c44580196574591088c40bb5d969742211aecb65a2d2f0b05b11884b4ba11880465b2d96d76b13198e512a58cacc32c59ace50025998d666331ac1646231988c4b395caa5528314aa526394ace52b45918d64b359ae548b95d8ed46ba5dae946a15d0e0063a51aed40b91d28142a45c8f176a45d2e944ba1da8d703b1d0e976ba1d8ed741b2184836430d104361108908861b0800c261b2190c24430904832130d04c261a0c90822182104c264320060244320c89362312082462292085372111c8936980088c442291a65309a11a6a449b9208d34231188c472210c8047224d48e463318a4c46321188d2433118c4469311a4440011909064331108124321924c6632490846293118c066201124c669248a055633418c90482410cd02ab19aad56ab188c008ac542a956aa190c10481418c956a919aa9563019aa86683192ad553271cc266f3793c6653371bc1e6e071bc9e4f478009c6e17138de4e39a3cde33370bce673278b8de6e1794cdc732990a9d62b1cba454eb153ac742b1c3a4763a160b05438018a8762b748ec582b758a5d6ea1d3ac503b1c0ac56ea1c8a854c0a1bf1f7437dbed86c3a03edf542a13ee84c061d0df001a150e86c161b0986f9a13e985417dd0584fb61bedf2fa7da62869a71d09394372505354271501c6994da6a82e270d00009ba138e849b4db8686e37150e82e3a1a6937424dd1284d15140d490169c0da90081a89a6a151401a4d35128d44a05000e050380c0a090251b4e06a38128da4d169c0606d381928913b9d92d973a25b2a773a65131944a6432996cb25b2c96c801b2d933a9d4e496ca6412c98c965ce5924b9d4e678131d84ca4531d94c22510984c74391c84c2452290e476521d04ca0032904c24531d840a612080e4a43b29040263b285298472a51c69271a59c8e4c3399d2974aa5301874ba4b0d874b39b00027039d2d847261d2ce9496152e954b39d2ce473804ee7473389cce67081cece6738140a053a3a1d0e67280c06750138000e53b9d1ce053b39c0ce73b9dce605399ca0d027b40c69011a41464f6828d470f67b3d9e5071b8d20cf47a3d9e10078019ee331b419ea387a41a0e36823d9e8f53498802630b99426610b0100a650a99cd2660384ccc06039a4c8050b9900c000385cc6173301cca1403994ce120001922844b24badd4ea253ae8544743aa844ba112a874174d06854125bae864b75ba006eb7412e84eba13ac924b25bac971b21c69e31b7846c851b8c901e51a78909e4f38cbce344379bcde6428d466371b8c00e364021bcde641791088443218cc663284c31150b84429163319429148b188c4668a450cd168a18228668b18c2e1708018cd128819a28668945c2a141930a4834630d98436630d98d22633086d229331868c46231981261b0d24d26183186d20020d989266248068369249b69f6fb2d16df25a6d969b0f92d96cb0db2d969f45b7cbedf6db6d36cb65a2dbedf05b6d36006db7d3e8b2d96cbe9f6b272229c4b259acdc48a45ac9c2b07122dc68b44b8166e171391108c45a3116e259b8516b34400912b371a2514b35930984cb2914d96536094ca4c26594ca6526432186cb28b0d86c96494586ca6114d96c82932d84500214596ca29b0ca3235902c14b091aca46b39082e42b259826472305ac1640b5948c14b29182e440a5982d66b204ad1600291c8d60090534da4ca79bc5a4f379b29a6f07a3c9e6f06832992f369b29a2d165b2d96cb79bcd92f265329e6f16534006cb69b4d931225126264a89b6227126d36db44b8836e244b8944c96db25b6494da89b6e25112536db0496db6c971324005b6db25b6e05036da2e06da6d22204db6da2910da81a2d168a45b6a03036c22e030281a2db4d945365b28a45a2e02d801b6e042a7c808060115bec0403003edf42b153e856027d80452fb7d8a8062b1500c0203153ec06017d0adf02b15bedf000019ac1139351a8166a349aa720b359acd60b054ec146a05030d7399d9ae733a9c1ae760a354e8160b3482e766b9c0200) (by decide +kernel)

set_option maxHeartbeats 12000000 in
theorem witness44 : Below 44 6204 :=
  ofBound (code := 0x399a6a6218994cc361b0d27136990ccc937320dcce629b994ce60994da6d341a0da71369a99a6d33330d26e601a0d86936a800529540a5582696ab54d2954aba5aae96a904aa8154ba42a8174b0482d580aa582e960b05d2a92ab0502a960b0402d5708a800ea753a948245238442ea75291c8a170aa954ea30a84d4ea50b8554e172191c2a170b85486155485d46472390d4e443a1d8e004d91d8f076db41b6c763b410e500db6d0ed04836c8e9063c1da0104846d205b4db1d369b03941b6db6396d8edb21a69b4820020d84c261b0e34da6110db4da2106a345a61b69b4da41b0934c241a0d34826126884c26130db48201808b48215a1d8e4755800badd83b75d6c763aac3ac743b750e9d55a748e9d35aadba8775badbac783975badd03b75d69d35b1d8eeb4eb1108d4621740044623518904623103ad462352089d82275ba146eb10a8944a211bb046a17488dd4e95128046ea112884671a4532967310880027338d28e6213908e9623a59d0e54ba5528474b11d30e470399cce4731088a974b399c04472115284673811ccb674819c4e003819c205013a40a045b80c0a07032d40cb65a2d16e047038c04b05b819c8b70338968e4732d96e067b7daccf67b59accf678012c9f0f93d2ccf6b358be966b0593e8f6fa7d9e8f07a3dac966b1593e566f93dbedf47b7e2c5f4b9a452d78bb5dd2696422000d7643a59057443a5d2d70b92153172ba5dd297642a52e4844221d20874b5daea96bb2152d786a65c6cd66b661aa311a659a002ca8d9a4d71a34324d46b34b30d66b8dc68d7198c1aa331a35b2e34cb3546e371c359a9960265b2d96036580c04c889c45900289c4d96046432d960188b2e24010180e23136532e26ca8880a24ca89008071201b20021b391ccf21a0d9c4e2713d9c8e4780186cf61a0d9cc361a3e068f41b0d9e8f078399cce4733d86cf6193d9c8e01a0d86cf33399caa6730984aa592a2994ca6539800ca73229cc4a731294c65533994ae572b9514ca928294a8a33295ca6553395cae54bb5d2e5066b5da0d746b40ae4d66b419a00482351a4d0bb5d9a902ba5da010483341ad766a362e9748141af176bb419ad7613a19828212a184c24633118cc61309d0a800209d0c26623150e881309986874331d00c26330844c342a118824100984825390502e713b9d82c16c361829893a9d30985380182186c261028173b0482d873b9cb0e7609614ed860b0502e73399c02e76a9552a958aa562ad53017daa200fb7daaa06ab5400a07027c2b156fa7daad54fa80c0e05037d3edf2ab7dbedf8ab7d2a5f6d269b4cd2d229151a46a299a4d66b68944d6d0691a0046929b4da66c69348d653341aca66829b48a65335b4ca4d268b51a29a84c29c69a4e42a16e384429c69b4da61c70b71b89c00285c2dc0994da65c6e384b8a170b85a66169a7126e149c85c2936532110c86522914c86408890ca3128894ca44229444a44001c4ca6438a14e231389144844029c4086528990ca7132194a2438a8d4477511d8eaa4ca6554592cc650ed943aa832d97536400ea63b6554876cb6532c76cb1db2ea03b1dd4ea63b1cd49972a45ca8668a944aa568a1a4b0663218ca86632460ce563395a20068a442246233958cd148a954b2572818a26563394a2e515b5d2ed7559add6d769348aed7492ad56578bbada4d70bb5dd6d200049249775bad2ed7493ad249755b5ca4d235bada45229b15a70569a4d8ac042a0126c52034da69362b15010529b018085098008ad360315a68522c4c80c569b140a8049a010a006290502d440b50a8c142b5182c562b5128d462905828162c0502144291400944a315828522b05a8c5609500a9460b0402856e3a1b828742a10d066e219389c632198c1c34371b89c2e31950464e3710c0023318b8a874371d0dc340198cc6632a18d064f419bc864f3790c9e4f089c4e2310798c866337944e263189c4466f3890c46001798ce26f289c4a2630198cc62f3798ca24f290c9234f379482411a79486371879c8e371b7946e372379c6e46f38dc6de2f00146a331c8d48e391a7946642f391c8e46e361b89c4c361b0e030361382050381301c6e160c0182e26140dc4e371b05c6e28000e05016230d870271c1186c36130e084321105b4db6e10c825a20908b6432d90c80db6d96c844121b6cb6422d169b6422d960005a2136084db6c96db6d96d96db62b15c68c664318aa311b31186371a8e18e32631546e366231c685429148acc7198d460c00331984c663140ae371a310a854eb61acdd4c174badd6c1592c984b3583a986b161b0186c059ba9d6ec59b0d84b460b0966b001ba564eb5a309d6c36130d66031108822131088446220188c02031109002120900c26030180844010180c26021200826031000c261311000441009840070a84c28c66359aca14615842cc4b3592ca126359ac9630859c31650b8598e14b385ac0c2615998006635918e18b231c2d6331552a28740994cd56ab55aa954ab98cca834354aae6743982ae853399aa6874499d0a874299d0e8002a250e6532a12ad567b52285067b50a8d46793da0d04793d2850483519ed04823da01468350a81007a3d20d06a351a8cf48001289447b4128cf49245a2cb68b4922cb25b49a48b4932da2d245a45a4d14932da2512904822d168a2d964b05c45248b88a4400d169348a25272a90c8c944a944a245232548e444a90cb2544b2592e572395c86564a254ae5729924ac97229412e472a95920064925ca4915b9dbce7139add69e4f279d6de6f07956eb5399e3ca755b79d6de35aadcede2f179cee76f39d4f1e55a79d6de0019d4ee753b9d925b13b6d12896db25b71b44a9d92db0d99d92a78db6db6c973a25ce9b73b9dce5b4db9c129b4db6db649338014e496d0a8d4ea2d3a922aa68c4554da75369a2da6d069545a75368d45168a4422d168ba934d148a69b4ea55244a2d14d26800d14937d92c944b4912896f97da49f0fb7d92d244b24bf1f4927d3ec929049251f4fb25bec94937c12df6fb7ca44964925a400) (by decide +kernel)

end CubicRouteBound

/- A route table only needs to dominate the actual distances. Its entries of
value one define the edges. Every remaining positive entry admits a first hop
that strictly lowers the remaining budget. -/
namespace CubicRouteBridge

open RemoteCubic
open scoped BigOperators
open Classical

variable {n : ℕ} {g : CubicRouteBound.Table}

private theorem pathBound (r : CubicRouteBound.Route n g) (H : SimpleGraph (Fin n))
    (ha : ∀ u v, H.Adj u v ↔ g u.val v.val = 1) (x y : Fin n) :
    H.Reachable x y ∧ H.dist x y ≤ g x.val y.val := by
  by_cases e : x = y
  · subst y
    exact ⟨SimpleGraph.Reachable.rfl, by rw [SimpleGraph.dist_self]; exact Nat.zero_le _⟩
  have hne : x.val ≠ y.val := fun h => e (Fin.ext h)
  obtain ⟨z, hz, hstep, hlt⟩ := r.step _ x.isLt _ y.isLt hne
  let t : Fin n := ⟨z, hz⟩
  have adj : H.Adj x t := (ha x t).mpr hstep
  have small : g t.val y.val < g x.val y.val := hlt
  obtain ⟨reach, bd⟩ := pathBound r H ha t y
  refine ⟨adj.reachable.trans reach, ?_⟩
  have tri := adj.reachable.dist_triangle_left y
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr adj] at tri
  omega
termination_by g x.val y.val
decreasing_by exact small

private theorem degreeBound (r : CubicRouteBound.Route n g) (H : SimpleGraph (Fin n))
    (ha : ∀ u v, H.Adj u v ↔ g u.val v.val = 1)
    (x : Fin n) [Fintype (H.neighborSet x)] : H.degree x = 3 := by
  have hf : H.neighborFinset x = Finset.univ.filter (fun y : Fin n => g x.val y.val = 1) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, ha, and_iff_right (Finset.mem_univ y)]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hf, Finset.card_eq_sum_ones, Finset.sum_filter]
  have h := CubicRouteBound.sumFin (n := n) (fun j => if g x.val j = 1 then 1 else 0)
  exact h.trans (r.cap x.val x.isLt)

/-- A route upper bound gives a Wiener upper bound in the unordered convention. -/
theorem below {b : ℕ} (hn : 0 < n) (h : CubicRouteBound.Below n b) :
    ∃ H : SimpleGraph (Fin n), ConnCubic H ∧ wiener H ≤ b / 2 := by
  obtain ⟨g, r, cost⟩ := h
  let H : SimpleGraph (Fin n) := {
    Adj := fun x y => g x.val y.val = 1
    symm := ⟨fun x y hxy => (r.symm _ y.isLt _ x.isLt).trans hxy⟩
    loopless := ⟨fun x hxx => by
      have h0 := (r.zero _ x.isLt _ x.isLt).mpr rfl
      exact Nat.zero_ne_one (h0.symm.trans hxx)⟩ }
  have ha : ∀ u v, H.Adj u v ↔ g u.val v.val = 1 := fun _ _ => Iff.rfl
  clear_value H
  have paths := pathBound r H ha
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨H, ⟨⟨fun x y => (paths x y).1⟩, ?_⟩, ?_⟩
  · intro x
    exact degreeBound r H ha x
  · have bound : (∑ x, ∑ y, H.dist x y) ≤ CubicRouteBound.total n g := by
      calc
        _ ≤ ∑ x : Fin n, ∑ y : Fin n, g x.val y.val :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => (paths x y).2
        _ = ∑ x : Fin n, CubicRouteBound.tot n (g x.val) :=
          Finset.sum_congr rfl fun x _ => CubicRouteBound.sumFin (n := n) (g x.val)
        _ = CubicRouteBound.total n g := CubicRouteBound.sumFin (n := n) (fun i => CubicRouteBound.tot n (g i))
    unfold wiener
    omega

end CubicRouteBridge


namespace RemoteCubic

def ceilingAt (n : ℕ) : ℕ :=
  if n = 40 then 2474 else if n = 42 then 2783 else 3102

theorem witness {n : ℕ} (hn : n = 40 ∨ n = 42 ∨ n = 44) :
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧ wiener G ≤ ceilingAt n := by
  rcases hn with rfl|rfl|rfl
  · exact CubicRouteBridge.below (by decide : 0 < 40) CubicRouteBound.witness40
  · exact CubicRouteBridge.below (by decide : 0 < 42) CubicRouteBound.witness42
  · exact CubicRouteBridge.below (by decide : 0 < 44) CubicRouteBound.witness44

theorem smallDiameter {n : ℕ} (hn : n = 40 ∨ n = 42 ∨ n = 44) (G : SimpleGraph (Fin n))
    (hc : ConnCubic G) (hw : wiener G ≤ ceilingAt n) : G.diam ≤ 6 := by
  by_contra! hd
  have b := lower hc (by omega)
  have k : 2 * ceilingAt n + 37*n + 80 < 4*n*n + 4*n := by
    rcases hn with rfl|rfl|rfl <;> decide
  omega

theorem allMinimizers {n : ℕ} (hn : n = 40 ∨ n = 42 ∨ n = 44) (G : SimpleGraph (Fin n))
    (hc : ConnCubic G) (hw : ∀ H : SimpleGraph (Fin n), ConnCubic H → wiener G ≤ wiener H) :
    G.diam ≤ 6 := by
  obtain ⟨H,hH,h⟩ := witness hn
  exact smallDiameter hn G hc ((hw H hH).trans h)

theorem existsMinimizer {n : ℕ} (hn : n = 40 ∨ n = 42 ∨ n = 44) :
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧
      (∀ H : SimpleGraph (Fin n), ConnCubic H → wiener G ≤ wiener H) ∧ G.diam ≤ 6 := by
  classical
  have good : ∃ w : ℕ, ∃ G : SimpleGraph (Fin n), ConnCubic G ∧ wiener G = w := by
    obtain ⟨H,hH,_⟩ := witness hn
    exact ⟨_,H,hH,rfl⟩
  obtain ⟨G,hG,eq⟩ := Nat.find_spec good
  have best (H : SimpleGraph (Fin n)) (h : ConnCubic H) : wiener G ≤ wiener H := by
    rw [eq]
    exact Nat.find_min' good ⟨H,h,rfl⟩
  exact ⟨G,hG,best,allMinimizers hn G hG best⟩

end RemoteCubic
