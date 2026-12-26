import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- Credit: @bigdog69-lab
/-! The comparison graphs at orders 47 and 49 are due to Wangchaohong Ke,
10.5281/zenodo.25626203, kst_hits_45_60.json, entries extend47 and extend49.
Here a kernel-checked routing table proves the required Wiener upper bounds.
The definitions Chemical and wiener are those of Left to Solve. -/

namespace CarbonComparison

/-- The Wiener index: the sum of the distances over all unordered pairs of vertices (half the sum over
ordered pairs). -/
noncomputable def wiener {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := (∑ u, ∑ v, G.dist u v) / 2

/-- A chemical graph: finite, connected, simple, with maximum degree at most 4. -/
def Chemical {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact G.Connected ∧ ∀ v, G.degree v ≤ 4
end CarbonComparison

namespace CarbonRoute

def tot : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => tot n f + f n

abbrev Table := Nat → Nat → Nat
def deg (n : Nat) (g : Table) (x : Nat) := tot n (fun y => if g x y = 1 then 1 else 0)
def total (n : Nat) (g : Table) := tot n (fun x => tot n (g x))
end CarbonRoute
namespace CarbonRoute

/-- All rows have at most four edges. Every target is reachable by repeatedly
taking a unit edge on which the remaining length bound strictly decreases. -/
structure Route (n : Nat) (g : Table) : Prop where
  zero : ∀ x, x < n → ∀ y, y < n → (g x y = 0 ↔ x = y)
  symm : ∀ x, x < n → ∀ y, y < n → g x y = g y x
  cap : ∀ x, x < n → deg n g x ≤ 4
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

/-- Each matrix entry is one byte, the low six bits store the first hop,
and the top two bits store the distance for distinct vertices (1–4). -/
def byteAt (n code i j : Nat) := (code >>> (8 * (n * i + j))) % 256
def tab (n code : Nat) : Table := fun i j =>
  if i = j then 0 else byteAt n code i j / 64 + 1
def hop (n code : Nat) : Table := fun i j => byteAt n code i j % 64

def validWith (n code b : Nat) : Bool :=
  let g := tab n code
  let k := hop n code
  decide (total n g + 2 ≤ b) &&
    every n (fun i => decide (deg n g i ≤ 4) &&
      every n (fun j => decide (g i j = g j i) &&
        decide (i = j ∨ (k i j < n ∧ g i (k i j) = 1 ∧ g (k i j) j < g i j))))

def Below (n b : Nat) := ∃ g : Table, Route n g ∧ total n g + 2 ≤ b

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

end CarbonRoute
namespace CarbonRoute
open scoped BigOperators

theorem sumFin {n : ℕ} (f : Nat → Nat) : (∑ i : Fin n, f i.val) = tot n f := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [Finset.sum_range_succ, ih, tot]

end CarbonRoute

/- A route table only needs to dominate the actual distances. Its entries of
value one define the edges. Every remaining positive entry admits a first hop
that strictly lowers the remaining budget. -/
namespace KeComparisonBridge

open CarbonComparison
open scoped BigOperators
open Classical

variable {n : ℕ} {g : CarbonRoute.Table}

private theorem pathBound (r : CarbonRoute.Route n g) (H : SimpleGraph (Fin n))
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

private theorem degreeBound (r : CarbonRoute.Route n g) (H : SimpleGraph (Fin n))
    (ha : ∀ u v, H.Adj u v ↔ g u.val v.val = 1)
    (x : Fin n) [Fintype (H.neighborSet x)] : H.degree x ≤ 4 := by
  have hf : H.neighborFinset x = Finset.univ.filter (fun y : Fin n => g x.val y.val = 1) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, ha, and_iff_right (Finset.mem_univ y)]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hf, Finset.card_eq_sum_ones, Finset.sum_filter]
  have h := CarbonRoute.sumFin (n := n) (fun j => if g x.val j = 1 then 1 else 0)
  exact Nat.le_trans (Nat.le_of_eq h) (r.cap x.val x.isLt)

/-- A valid table with two units of slack in the ordered sum supplies a
strict Wiener comparison in the project's unordered convention. -/
theorem below {b : ℕ} (hn : 0 < n) (h : CarbonRoute.Below n b) :
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < b / 2 := by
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
  · have bound : (∑ x, ∑ y, H.dist x y) ≤ CarbonRoute.total n g := by
      calc
        _ ≤ ∑ x : Fin n, ∑ y : Fin n, g x.val y.val :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => (paths x y).2
        _ = ∑ x : Fin n, CarbonRoute.tot n (g x.val) :=
          Finset.sum_congr rfl fun x _ => CarbonRoute.sumFin (n := n) (g x.val)
        _ = CarbonRoute.total n g := CarbonRoute.sumFin (n := n) (fun i => CarbonRoute.tot n (g i))
    unfold wiener
    omega

end KeComparisonBridge

namespace CarbonComparison
open CarbonRoute

set_option maxHeartbeats 14000000 in
theorem upper47 : ∃ H : SimpleGraph (Fin 47), Chemical H ∧ wiener H < 2806 := by
  have h : Below 47 5612 := ofBound (code := 0x53522bd2ab93616b93abab932192a153929392ab539292ab93611312a1aba192615292526b93ab9293aba16bab925300a2935ca59362a5259c652293a59c53651c9ca253a59ca2936513935ca59c9c93a5d3d3a2939c93935ca29c6262528000929886988080989886409292984692c0469898184040585886128646809286528052988058068680868680002eaeae00894989ae26a66666896e8282aec2828942ae89826682ae6e6ea642a6a6aeaea6ae098949828942820249a6c75c87870087479c8e9c4ec79c8f4f8e8e8e1c9c8f87478e4f87879c8e5cc70f0e4f4e878f478f07c74e5c879c878f89a39b498900889b63639b2389889bc888a39b1b89488948a388a3889b5b6388c848889b5b0908495b8988a389498899998787478700438b8399838383834b9943878b991947994b5987598b8343878799830b4b475907838b8b0383878b6162a2a19191430091835183222183a1a1435151a283a1a2a29161a1a11143a19161838391a2a18383a291038362626ba3962b966396a40063242396ab9696d6a3a4a3a4a4a4961664a3abab6463566496a456966ba3aba3a4aba36bab56942d94a3ad639d946300a3236d545d54ad1d6da39dad549da394146d9dad639d9d945d949da3a394a394945da3adada69195664e91955126a600669191958e8e8e51515555558e661595958e11a68e0ece4ea691a6958e914e9191958ea6a6659066e529909026256600a5a5a5a59065a56990a9a5a966a665a5d0a610a6a6a9a5a6a96969a950d0905050a9a6a72d4081ad81a727806da7ad0067818181a76da741ad80404081a76d8067a78081a78080c0418081804180678101002e94946e8d8da727ae54a79467008d544d94a7a7cd8d548d8d94146e6e67a74dcd0dae94aeae4d948d8d9467aea7a78a9d8a9a4f8a8a9d8f5d9a9d9a8f008a8f1d8f4a1a9a9a9d4f5a9dca4a8a9a0f8f4f5d4a0a9a8f8f8a9a9a5d5a5a8f9484948484c44b948b54859485548b004594448b848b54444b9414858b84848b4585840b4b85848b8505048b444584535346938586938dc5938586854d8d4500c593468553868d8d9385138686464d450d858586854dc5060585868645868c658cc38ca54343a5258c65838320a5c300a5a06083a54ca0a065a54c8343604ca00c8360c38c83838c8c0383a08cad2dc4842a91aa51916d51ad6d91aa44adad005184adaa44aa91846dc411846a6aaa848491aa846a9184049144ad848a9146a991298a5191a9516991914a8a468a51008aa986a98a91c6864a11468a91868a4a0a6969a90686918686a98682819542a081958182a0558241c12081816082a000555582a0159595a095426081a0a0a0604195818241428202018153539593a84828a895935588938895a853a8938855005548a81595139395a88895488868a88808689393886895958894942c874787479495545594ac549554ac9487ac555500acac1514956c95ac878794ac87ac4795076c94948795876c8c80408484488880808c8c8840888c44884c448884488000408884884c8484804c480c808c8808c08084048c448000a68040664fa64b8026a66666408f4f4b8f8f8f8b8f8b804000a68bc080a6a60f8f4f800b4ba6808b808b808ba680009999589a989959a4649824a49a985a98999aa4a41a191899a400585998649a9a6499a4999a985958989a9a995a5a98616558a198a59861a5259865a121a51f9f659fd89898189f9f5800a198a1a5a19f61a55f9f98a158985f5fa19f9f982e2d9e6ead9959adae6d99ad6d6ed99e1ead6d9e99199999d959ad006ead9e9e9e5eae99aeae59995e5ead99ae9ead2eae2c6e8c8a8aaeae8c8ccaac6e4a8aac4cca4a8aae6c4c8aacac6e008aac8a4cae0c4a0aae8cac6c8c8c8caeca6ca75c9ba45c5ba727649c249b67679b9c9ba71c1ba4a4a49ca464a79c9b009b9c64a7a49b5b9b9b9c5ba45c679ca7a782a34642c26343436363a323838382824643824642838682a382a386868300c2c38683838682a383068642030282868daa96962a8d968d56a09696964d20964d606aa0608daa8d16a08d8da0aacd006a0da05660aa4d6a8d8daaa0a0a0568caa8ca42ac5aaa4648c24a485c58c45454c6aa485a4a44ca46485854c64c56a00850c858c858c6a8505858cc5458c619e9ea14f4888618fa1c888a1214f9e1e8f8f888f48a1484f88615ea1a19e0f8f00888f8f88088f5e5e88a1c89e88529d52924e979d9d8e5d4e9d97925d8e8e1d8e929d979217978e9d92128e9d8e0e97009252ce578e924e575d978e578ad68a96968a28a8569f9696969f4a1f9f8a9f4a8a689f9616a85fa84a8aa8569f968a000aa8a8688a5f5f689f9f5652d25292a05b4b9b8ba09b9bcb92204b9b609b1b608b92924ba08b92125b9b6092a0520b009b9b8b5b8b8b8ba0a08b6b81872b472947816ba9ab6941ab818181c18769418747a9ab8187ababa9a98781a9c187a9006907a941ab876b01818d9997a98d29598da9a99969974d8d974d979769991999178d598d5997a9a94d970d5799a96900998d8d579997a95789aa58492a4928a8899898898998aa98c9a86a89896818c9a85858a898aaa86a6aaaaa68a80989009889aa688949989e9e2c90db5b909090909b50ac9e9b9e1e909b1b909e6cacacacac5e6c5b109e9e5eac9b5b9b9bac005e9050509e6c9e819e814e819f818e9f4ec1419e811f1e8e8e9e419e9f8e9f815f5e8e8e9e8e0e5e4e5f9f419e815e005fc1810181825c97425c979f9c829c9c82979f821f9f971c9c42979f1797825f9c975c429c9797575f9f82579c825f0082028257a79d9090a8902827905da75067675da8901da7909068a89da8a89da89d67109d9da75d689da8a86850d0900050a7a76b84902b849090906b909a509aab5a44909044901a9a9a44ab5a84abab84109ac4c484849a6b84ab50840450005a848962a2498549896289a2858922a25a45459aa2891a9a89a2a25a8585c5a29a9a458585859a098949850585a25a0062ac622c969697966256a2969622a29696ac9797aca2976c1716acaca26ca2ac569796575696a257ac6ca257a2976200) (by decide +kernel)
  exact KeComparisonBridge.below (by decide) h

set_option maxHeartbeats 14000000 in
theorem upper49 : ∃ H : SimpleGraph (Fin 49), Chemical H ∧ wiener H < 3079 := by
  have h : Below 49 6158 := ofBound (code := 0x2f55ab952ba3a3aba395af5523af95ab5595636b956f95af6f6315956395aba3aba36b6fa3afaf6bafaba3ab95afaba33000b0979770974c8c9a9757b0704c8c9ab0cc8cb08c1a9a5a17b07097b0cc97979a8c8c0ccc5757b05a9a8c4c8c5a8c9a55950043959494999443838355954394c355955983959919599494151483955999949954838399549994998394038383549ca54300655c9c9c5c4383258b8b438b4ba5a5a51c4bc3838b654b8383839cc365a5a59c830ba5a58ba55c838b0383838b9f879f6500c78e9f878ec7259f8e875f9f1f87a5a58e478e8765875f874e5f4e659f0e8e8ea58e9f87079f9f4ea587474730708d5cc8009c9c5cc89c9cb070888848b088b01c8db0889cb0b0704db08d488d4d880d8d88888d08885cc84d9c88488d9389898693860089865393895e539e4989861e93468686864649939e491346935e865389c9c689099e9e06869393935e898c4c9da8a1a8a10028a8689da85d4c2161619d1d688c8c5d9d8c9da1a19da19d5d9d8c8c0ca1a861a1a8a88c4c8ca18c689ca9805c805c9c290066269c6680a969a9a9a6691ca680a99ca640a640a69ca6a9c0c080698066809c405c80a99ca680009382434393c253a6660026836653438242c2939383a6428382a693838313829382425382838266938282938393030283a6a48aa4a7caa8a4682827008a24a78aa8a7a464a86864a78aa44a8a64a8678a4aa4a78ae4a8a40a8a8aa8a84aa46767a4689757ad2d2cad9090adad97009090ad97ad6c50506dad9790d017adac97ac909710506c90976d5757d06cad97ac6d9090ac5595559b95955ea66666269e00959e959b551e9ea61b9b955ba69b15959e95a65e9e9b9b9b5b669e9e9e9ba65b95a65ea630709d969370535d9653939db000969d96b0931db096b05d9db01670961396935d9d53b09d569693b0969356939393d3568c4c43438181814c8c4383838185008c8185418c838c8183c18545838383458181858c8c0c8345c1414185054c038301819f8989a05fa0492969a0a9899fa9a900201f8969a9a0a0a9c949a05f49895fa0a99f9f8969608909609f899fa9c960a0898882c24ba148a161a142828b8b8b8821006188a1884b428882a14ba1a182824882428882a10b88610882c28b8b8202488b559555ac2c959261a1d2956c55959221610095a19295ac9592a1921595ac12ac92526c92a1a19261a16c5252ac9592acaca4c1a49081812a90a4a46450249041aa81a40050aa648190a490c164aa6a90811050aa9081a4a46a41416a81a48190018163a3599090a3902969a3a9509023a969a9a95000a999991959906399996390591050999069a399a999d099a3a9999090a36babad2dad2b466828a8686da8abada8ab8686a80086868646ada8aba88646abad86c66ba86da8866ba80686ab6dc6ab68a484984b84849884a4a4648b248b848b4ba464988b00585818c44b6484849884a4844444440ba4c48b98588b048b8ba48b6f2f98c247af98af8742828798af87824287879898580058186f87af87828298824287826f82afaf820758c298820247479d982eae9191985d9dae919d985dae9d91ae9d1d9858580018919d6e6e9198115d9d51ae9d9851ae51985891916e9891ae9a5a59869a864699869a9bc65b99c6c69a868659461b1a19009a9b99998646599986999b9a5b9986995a06865b995a9a9a6f2f896565af49898a8a4a258aaf8a49898989a5a5ca6f8aaf008aaf49898a4a65a58a896fa50a098aa5894aafa5afc98963a3804b80a3a38040a3808b8b23458b4b85c063804b80a38b8500a340634585a385a380850b45808b4085058b858b800030702eae5f70a49fa4a4649f2470ae5f9f1f64aeb064b06ea4b0b0006eb05faea49f9faeb0a4a49fb09f9f9fa46edfa4ae8d892eae804d498040ae8089ae80ae49898989ae808d806eae49406e00898dae8d4d8d0d8d8089098d4089804d6e8d800063a3a7a74ea32aa3a727678ea723a7aaa78e6a63aa8ea78eaaaa63a3aa00aa4ea3a70e8e8ea38e6a8e8e6aa34e6767aaa39fc59f865f86469f868f858f9f85455f8f1f868f468686864685455f8f8600854f0f9f4f85854586c59f06058f854f8585888a59c84e488e998a8a4a8a8a8e8888488e8859888e9919594a8a99994e8a0099c80e888e880a8a0888994a4e998848c89da59d65658f5e5d9d8f9e255e5d9e9d8f8f1e1da59e8f5d9d659d9e8f9d4f9d000fa54f9da5a59e9e9e8f8f8fa54f5ecf8d828d90904d9090c242825090909282425250508d8d4290829092924d8212c210008d0d8d82928d828252524d8202908d938491ac2c845384c453916c845384ac916c9391c444ac51849193ac8413ac11ac84004444845193516c939104939391ac6b8454ab842b9484948fc48f84ab84948f8f8f8f6b448f948494949414844f844f0f44004484c4546b948f8f04944fab546f2fa2a28484c42969a2a9af84a92269a9a9a269a9446fa9846fa2af8484a284a98444440084a2a9a2a2c4620462af62a996d6ad2dada0d6a096a09b6d5b56966020a09b966d1b9b9b5bad169b969696a0ada09b9b9b0096a060969b565b6d60a05697579197919197a666662657668545979185a691a6a69751911745a697914511978551c58585005751c585059185a685859757549797942a6194aa9757aaaad42161616aa1aad49794aa179494146aa1979794aa5497a15700a1946a979494a1aa546bab91a0812b81a0aba091c181ab416020a041916ba081519191a0abab91c11181a0516b816051a00041ab8191816001819a5a80ac2c818180409a806c818041ac816c41c0809a1a9a5a9a40ac40acac81819a6c808180c08041009a80ac815a01009c98985c925c2a9c5caa9c9c98aa9292d2526a981c58585818aa9292aa6a12989252aa92d298926a9c980052989c92aa9c968aa29692ca92a28a8a4a8a8a5622929652a2969296ca8a924a16929696124a92528a9262560a8a8a965200a2629262568c4c8d9b4e4d8e4c8c8e9b8e5b8e4c8c9b8e9b8c8d1b8c8e5b8c9b9b4d4e8d4e8d4d0e0d0c5b8e8d8d8e9b8c008c8d8c8daea22e2dadada7a2a727676da7a722e2a7aea2ae6dada76eaeada26e6e67a2aeada7a7ae626da2aea2a2ad62a2006762ae9a5aa7a09a8fa7a0a727678fa7a7a760208f8f8fcf9a1a9a5a9aa0cf8f674fa04f0fa74f9a60a7a0605a8f8f8f67009a9a8887a2a247485ea287a29e875ec7228848871e9e889e478887c7879e879ea2485e9e87886288889e08079e62a262870047968754964794946828a86887a8568794968787966896479487941694149696c7c7948754a85696548707a8569494874700) (by decide +kernel)
  exact KeComparisonBridge.below (by decide) h

end CarbonComparison
