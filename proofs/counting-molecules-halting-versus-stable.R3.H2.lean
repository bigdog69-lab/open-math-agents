import OMAReductions.R_counting_molecules_halting_versus_stable_R3

-- Proof by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Original statement by @nlhoahiep, after Luchsinger, Doty and Soloveichik.
/-
A linear-size serialization for stable integer generation.

Keep all simulated counters, including a private copy of the original
output. Separately store a visible count. Each instruction has six
reversible reads, a commit, and six forward writes. Blank positions
are control jumps. Account for the visible count by the net change
only. Any debit is last among the reads, so an interrupted read can
never visibly disturb a stable output. A committed credit is safe
because its enabling original step has already been taken.

The list has 19 instructions per rule and six for initialization.
The single control token starts at the beginning of the initialization
write. Decoding is invariant except at commit, where it advances by
one original reaction. These assertions are proved below, including
recovery from every intermediate configuration.
-/

open OMA.S_counting_molecules_halting_versus_stable
open scoped Classical
noncomputable section

namespace CounterProgram

/- The control is always represented by a single token. A move uses
a disjoint vector of counters and an untouched frame. -/
structure Instr (C A : Type) where
  src : C
  dst : C
  need : A → ℕ
  send : A → ℕ

abbrev Config (C A : Type) := C × (A → ℕ)

section Encoding
variable {C A : Type}

def Move (L : List (Instr C A)) (p q : Config C A) : Prop :=
  ∃ u ∈ L, ∃ z : A → ℕ, p = (u.src,z + u.need) ∧ q = (u.dst,z + u.send)

def Path (L : List (Instr C A)) : Config C A → Config C A → Prop :=
  Relation.ReflTransGen (Move L)

variable {n : ℕ} (E : C ⊕ A ≃ Fin n)

def pack (p : Config C A) : Fin n → ℕ :=
  fun j => Sum.elim (fun i => if i = p.1 then 1 else 0) p.2 (E.symm j)

def op (u : Instr C A) : Reaction n :=
  ⟨pack E (u.src,u.need),pack E (u.dst,u.send)⟩

def build (L : List (Instr C A)) (q : C) (y : A) : CRN n :=
  ⟨L.map (op E), E (.inl q), E (.inr y)⟩

lemma pack_left (p : Config C A) (c : C) :
    pack E p (E (.inl c)) = if c = p.1 then 1 else 0 := by
  simp [pack]

lemma pack_right (p : Config C A) (a : A) :
    pack E p (E (.inr a)) = p.2 a := by
  simp [pack]

lemma build_start (L : List (Instr C A)) (q : C) (y : A) :
    (build E L q y).start = pack E (q,0) := by
  funext j
  obtain ⟨c,rfl⟩ := E.surjective j
  cases c <;> simp [CRN.start,build,pack_left,pack_right,E.injective.eq_iff]

lemma build_step (L : List (Instr C A)) (q : C) (y : A) (p : Config C A) (d : Fin n → ℕ) :
    (build E L q y).Step (pack E p) d ↔
      ∃ w : Config C A, Move L p w ∧ d = pack E w := by
  constructor
  · rintro ⟨ρ,hρ,hle,rfl⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hρ
    let z := p.2 - u.need
    have hs : u.src = p.1 := by
      have h := hle (E (.inl u.src))
      by_contra hn
      simp [op,pack_left,hn] at h
    have ht : u.need ≤ p.2 := by
      intro a
      simpa [op,pack_right] using hle (E (.inr a))
    refine ⟨(u.dst, z + u.send), ⟨u,hu,z,?_,rfl⟩,?_⟩
    · exact Prod.ext hs.symm (tsub_add_cancel_of_le ht).symm
    · funext j
      obtain ⟨v,rfl⟩ := E.surjective j
      cases v <;> simp [op,pack_left,pack_right,hs,z]
  · rintro ⟨w,⟨u,hu,z,rfl,rfl⟩,rfl⟩
    refine ⟨op E u,List.mem_map_of_mem hu,?_,?_⟩
    · intro j
      obtain ⟨v,rfl⟩ := E.surjective j
      cases v <;> simp [op,pack_left,pack_right]
    · funext j
      obtain ⟨v,rfl⟩ := E.surjective j
      cases v <;> simp [op,pack_left,pack_right]

lemma path_pack {L : List (Instr C A)} {p w : Config C A} (q : C) (y : A)
    (hp : Path L p w) : (build E L q y).Reach (pack E p) (pack E w) := by
  induction hp with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih ((build_step E L q y _ _).mpr ⟨_,h,rfl⟩)

lemma reach_unpack {L : List (Instr C A)} {p : Config C A} {q : C} {y : A}
    {d : Fin n → ℕ} (hd : (build E L q y).Reach (pack E p) d) :
    ∃ w : Config C A, Path L p w ∧ d = pack E w := by
  induction hd with
  | refl => exact ⟨p,.refl,rfl⟩
  | tail _ h ih =>
    obtain ⟨v,hv,rfl⟩ := ih
    obtain ⟨w,hw,rfl⟩ := (build_step E L q y v _).mp h
    exact ⟨w,.tail hv hw,rfl⟩

end Encoding

section Size
variable {C A : Type} [Fintype C] [Fintype A] {n : ℕ} (E : C ⊕ A ≃ Fin n)

def UnitOp (u : Instr C A) : Prop :=
  (∑ a, u.need a) + (∑ a, u.send a) ≤ 1

def controls : Set (Fin n) :=
  Set.range (fun c : C => E (.inl c))

omit [Fintype C] [Fintype A] in
lemma control_in (c : C) : E (.inl c) ∈ controls E :=
  ⟨c,rfl⟩

omit [Fintype C] [Fintype A] in
lemma data_out (a : A) : E (.inr a) ∉ controls E := by
  rintro ⟨c,hc⟩
  cases E.injective hc

lemma pack_size (q : C) (d : A → ℕ) :
    (∑ j, pack E (q,d) j) = 1 + ∑ a, d a := by
  rw [← Equiv.sum_comp E (pack E (q,d)), Fintype.sum_sum_type]
  simp [pack_left,pack_right]

lemma pack_controls (q : C) (d : A → ℕ) :
    (∑ j, if j ∈ controls E then pack E (q,d) j else 0) = 1 := by
  rw [← Equiv.sum_comp E (fun j => if j ∈ controls E then pack E (q,d) j else 0),
    Fintype.sum_sum_type]
  simp [control_in,data_out,pack_left]

lemma built_normal {L : List (Instr C A)} (q : C) (y : A)
    (h : ∀ u ∈ L, UnitOp u) :
    let N := build E L q y
    ∃ Q : Set (Fin n), N.leader ∈ Q ∧ N.Y ∉ Q ∧
      ∀ ρ ∈ N.reactions,
        (∑ i, if i ∈ Q then ρ.reac i else 0) = 1 ∧
        (∑ i, if i ∈ Q then ρ.prod i else 0) = 1 ∧
        (∑ i, ρ.reac i) + (∑ i, ρ.prod i) ≤ 3 := by
  intro N
  refine ⟨controls E, control_in E q, data_out E y,?_⟩
  intro ρ hρ
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hρ
  refine ⟨pack_controls E u.src u.need,pack_controls E u.dst u.send,?_⟩
  have hh := h u hu
  unfold UnitOp at hh
  simp only [op,pack_size]
  omega

end Size

section Semantics
variable {C A : Type} {n : ℕ} (E : C ⊕ A ≃ Fin n)

lemma built_stable {L : List (Instr C A)} {q : C} {y : A} {x : ℕ}
    (hs : ∀ p, Path L (q,0) p → ∃ d, Path L p d ∧ ∀ e, Path L d e → e.2 y = x) :
    (build E L q y).StablyGenerates x := by
  intro c hc
  rw [build_start] at hc
  obtain ⟨p,hp,rfl⟩ := reach_unpack E hc
  obtain ⟨d,hd,hfix⟩ := hs p hp
  refine ⟨pack E d,path_pack E q y hd,?_⟩
  intro e he
  obtain ⟨w,hw,rfl⟩ := reach_unpack E he
  exact (pack_right E w y).trans (hfix w hw)

end Semantics

/- A bounded register vector can be assembled one unit at a time. The
visible counter is stored at none and is updated last in a read leg. -/
section Stages
variable {r : ℕ}
abbrev Data (r : ℕ) := Fin r → ℕ
abbrev Tape (r : ℕ) := Option (Fin r) → ℕ

def display (v : Data r) (t : ℕ) : Tape r
  | none => t
  | some j => v j

lemma sum_display (v : Data r) (t : ℕ) :
    (∑ a, display v t a) = t + ∑ i, v i := by
  simp [Fintype.sum_option,display]

lemma assemble {m : ℕ} (v : Data r) (h : (∑ i, v i) ≤ m) :
    ∃ f : ℕ → Data r, f 0 = 0 ∧ (∀ k, m ≤ k → f k = v) ∧
      ∀ k, ∃ z : Data r, (∑ i, z i) ≤ 1 ∧ f (k+1) = f k + z := by
  induction m generalizing v with
  | zero =>
    have hv : v = 0 := by
      funext i
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum
        (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h)
    subst v
    exact ⟨fun _ => 0, rfl, fun _ _ => rfl, fun _ => ⟨0,by simp,by simp⟩⟩
  | succ m ih =>
    by_cases hz : v = 0
    · subst v
      exact ⟨fun _ => 0, rfl, fun _ _ => rfl, fun _ => ⟨0,by simp,by simp⟩⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    let e : Data r := fun j => if j = i then 1 else 0
    have he : (∑ j, e j) = 1 := by simp [e]
    have le : e ≤ v := by
      intro j
      by_cases hj : j = i
      · subst j
        exact (if_pos rfl : (if i = i then 1 else (0:ℕ)) = 1).le.trans
          (Nat.one_le_iff_ne_zero.mpr hi)
      · simp [e,hj]
    have eq : v - e + e = v := tsub_add_cancel_of_le le
    have hs : (∑ j, (v-e) j) + 1 = ∑ j, v j := by
      calc
        _ = ∑ j, (v-e+e) j := by simp only [Pi.add_apply,Finset.sum_add_distrib,he]
        _ = _ := by rw [eq]
    obtain ⟨f,h0,hfin,hadd⟩ := ih (v-e) (by omega)
    let g : ℕ → Data r := fun k => if k ≤ m then f k else v
    refine ⟨g,by simp [g,h0],fun k hk => if_neg (by omega),?_⟩
    intro k
    rcases lt_trichotomy k m with hlt|rfl|hgt
    · simpa [g,Nat.le_of_lt hlt,Nat.succ_le_of_lt hlt] using hadd k
    · exact ⟨e,he.le,by simp [g,hfin _ le_rfl,eq]⟩
    · exact ⟨0,by simp,by simp [g,not_le.mpr hgt,show ¬ k+1 ≤ m by omega]⟩

structure Leg (v : Data r) (d : ℕ) where
  loc : ℕ → Tape r
  delta : ℕ → Tape r
  zero : loc 0 = 0
  final : loc 6 = display v d
  jump : ∀ k, loc (k+1) = loc k + delta k
  unit : ∀ k, (∑ a, delta k a) ≤ 1
  late : ∀ k, loc k none ≠ 0 → d ≠ 0 ∧ ∀ j, loc k (some j) = v j

def form {v : Data r} {d : ℕ} (h : (∑ i, v i) ≤ 3) (hd : d ≤ 3) : Leg v d :=
  let f := (assemble v h).choose
  have a := (assemble v h).choose_spec
  have a0 : f 0 = 0 := a.1
  have a3 : ∀ k, 3 ≤ k → f k = v := a.2.1
  let z := fun k => (a.2.2 k).choose
  have az : ∀ k, (∑ i, z k i) ≤ 1 ∧ f (k+1) = f k + z k :=
    fun k => (a.2.2 k).choose_spec
  let w := fun k : ℕ => min (k - 3) d
  { loc := fun k => display (f k) (w k)
    delta := fun k => display (z k) (w (k+1)-w k)
    zero := by funext i; cases i <;> simp [display,w,a0]
    final := by rw [a3 6 (by decide),show w 6 = d by unfold w; omega]
    jump := by
      intro k
      funext i
      cases i with
      | none => simp only [display,Pi.add_apply,w]; omega
      | some i => simp only [display,Pi.add_apply,(az k).2]
    unit := by
      intro k
      rw [sum_display]
      by_cases hlo : k < 3
      · have hz := (az k).1
        unfold w
        omega
      · have ht := (az k).2
        rw [a3 k (by omega),a3 (k+1) (by omega)] at ht
        have hz : z k = 0 := add_left_cancel (ht.symm.trans (add_zero v).symm)
        rw [hz]
        simp only [Pi.zero_apply,Finset.sum_const_zero,w]
        omega
    late := by
      intro k hk
      change min (k-3) d ≠ 0 at hk
      refine ⟨by omega,fun j => ?_⟩
      change f k j = v j
      rw [a3 k (by omega)] }

end Stages

/- The two legs use the same frame. The input mask contains the
internal reactants and only the net decrease in the visible count.
The output mask contains products and only its net increase. -/
section Masks
variable {r : ℕ} {P : CRN r}

abbrev Ix (P : CRN r) := Fin P.reactions.length

def rule (i : Ix P) : Reaction r := P.reactions.get i

lemma in_list (i : Ix P) : rule i ∈ P.reactions := List.get_mem _ _

lemma arity (h : P.Small) (i : Ix P) :
    (∑ j, (rule i).reac j) ≤ 3 ∧ (∑ j, (rule i).prod j) ≤ 3 :=
  h _ (in_list i)

lemma one_entry {v : Data r} (h : (∑ j, v j) ≤ 3) (i : Fin r) : v i ≤ 3 :=
  (Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h

def debit (i : Ix P) := (rule i).reac P.Y - (rule i).prod P.Y

def produce : Option (Ix P) → Data r
  | none => P.start
  | some i => (rule i).prod

def credit : Option (Ix P) → ℕ
  | none => P.start P.Y
  | some i => (rule i).prod P.Y - (rule i).reac P.Y

def readLeg (h : P.Small) (i : Ix P) : Leg (rule i).reac (debit i) :=
  form (arity h i).1 ((Nat.sub_le _ _).trans (one_entry (arity h i).1 P.Y))

def writeLeg (h : P.Small) (j : Option (Ix P)) : Leg (produce j) (credit j) := by
  have h3 : (∑ i, produce j i) ≤ 3 := by
    cases j with
    | none => simp [produce,CRN.start]
    | some i => exact (arity h i).2
  have hc : credit j ≤ produce j P.Y := by
    cases j with
    | none => exact le_rfl
    | some i => exact Nat.sub_le _ _
  exact form h3 (hc.trans (one_entry h3 P.Y))

def imageOf (P : CRN r) (c : Data r) := display c (c P.Y)

lemma boot_mask (h : P.Small) :
    (writeLeg h none).loc 6 = imageOf P P.start := (writeLeg h none).final

lemma commit_ok (h : P.Small) (i : Ix P) (w : Tape r) (c : Data r)
    (he : w + (readLeg h i).loc 6 = imageOf P c) :
    ∃ d, P.Step c d ∧ w + (writeLeg h (some i)).loc 6 = imageOf P d := by
  rw [Leg.final] at he
  let z : Data r := fun k => w (some k)
  have eq : c = z + (rule i).reac := by
    funext k
    exact (congrFun he (some k)).symm
  have hy : w none + debit i = c P.Y := congrFun he none
  rw [eq] at hy ⊢
  refine ⟨z + (rule i).prod, ⟨rule i,in_list i,?_,?_⟩,?_⟩
  · exact le_add_self
  · rw [add_tsub_cancel_right]
  · rw [Leg.final]
    funext k
    cases k with
    | some k => rfl
    | none =>
      change w none + credit (some i) = (z + (rule i).prod) P.Y
      simp only [Pi.add_apply,credit,debit] at hy ⊢
      omega

lemma frame_exists (h : P.Small) (i : Ix P) (z : Data r) :
    ∃ w : Tape r, w + (readLeg h i).loc 6 = imageOf P (z + (rule i).reac) ∧
      w + (writeLeg h (some i)).loc 6 = imageOf P (z + (rule i).prod) := by
  refine ⟨display z (z P.Y + min ((rule i).reac P.Y) ((rule i).prod P.Y)),?_,?_⟩
  · rw [Leg.final]
    funext k
    cases k with
    | some k => rfl
    | none => simp only [Pi.add_apply,imageOf,display,debit]; omega
  · rw [Leg.final]
    funext k
    cases k with
    | some k => rfl
    | none => simp only [Pi.add_apply,imageOf,display,credit]; omega

end Masks

/- A control state is idle, partway through a read, or partway
through a write. A write with no rule index starts the simulation.
Every read instruction has an inverse until the commit point. -/
section Graph
variable {r : ℕ} {P : CRN r}

abbrev Ctrl (P : CRN r) :=
  Option ((Ix P × Fin 7) ⊕ (Option (Ix P) × Fin 7))
abbrev Cmd (P : CRN r) := Instr (Ctrl P) (Option (Fin r))
abbrev St (P : CRN r) := Config (Ctrl P) (Option (Fin r))

def getQ (i : Ix P) (k : Fin 7) : Ctrl P :=
  if k = 0 then none else some (.inl (i,k))
def putQ (j : Option (Ix P)) (k : Fin 7) : Ctrl P :=
  if k = 0 then none else some (.inr (j,k))

def takeOne (h : P.Small) (i : Ix P) (k : Fin 6) : Cmd P :=
  ⟨getQ i k.castSucc,getQ i k.succ,(readLeg h i).delta k,0⟩
def undoOne (h : P.Small) (i : Ix P) (k : Fin 6) : Cmd P :=
  ⟨getQ i k.succ,getQ i k.castSucc,0,(readLeg h i).delta k⟩
def commit (i : Ix P) : Cmd P := ⟨getQ i 6,putQ (some i) 6,0,0⟩
def putOne (h : P.Small) (j : Option (Ix P)) (k : Fin 6) : Cmd P :=
  ⟨putQ j k.succ,putQ j k.castSucc,0,(writeLeg h j).delta k⟩

def readBlock (h : P.Small) (i : Ix P) : List (Cmd P) :=
  commit i ::
    ((List.finRange 6).map (takeOne h i) ++ (List.finRange 6).map (undoOne h i))

def writeBlock (h : P.Small) (j : Option (Ix P)) : List (Cmd P) :=
  (List.finRange 6).map (putOne h j)

def script (h : P.Small) : List (Cmd P) :=
  (List.finRange P.reactions.length).flatMap (readBlock h) ++
    (none :: (List.finRange P.reactions.length).map some).flatMap (writeBlock h)

lemma mem_read (h : P.Small) (i : Ix P) (u : Cmd P) :
    u ∈ readBlock h i ↔
      u = commit i ∨ (∃ k, u = takeOne h i k) ∨ ∃ k, u = undoOne h i k := by
  simp only [readBlock,List.mem_cons,List.mem_append,List.mem_map,List.mem_finRange,true_and]
  simp only [eq_comm]

lemma mem_write (h : P.Small) (j : Option (Ix P)) (u : Cmd P) :
    u ∈ writeBlock h j ↔ ∃ k, u = putOne h j k := by
  simp only [writeBlock,List.mem_map,List.mem_finRange,true_and]
  simp only [eq_comm]

lemma mem_script (h : P.Small) (u : Cmd P) :
    u ∈ script h ↔ (∃ i, u ∈ readBlock h i) ∨ ∃ j, u ∈ writeBlock h j := by
  have all : ∀ j : Option (Ix P),
      j ∈ none :: (List.finRange P.reactions.length).map some := by
    intro j
    cases j <;> simp [List.mem_finRange]
  simp only [script,List.mem_append,List.mem_flatMap,List.mem_finRange,all,true_and]

lemma fixed_length {α β : Type} (f : α → List β) (n : ℕ) (hf : ∀ a, (f a).length = n)
    (l : List α) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [hf,ih,Nat.mul_add,Nat.add_comm]

lemma script_length (h : P.Small) :
    (script h).length = 19 * P.reactions.length + 6 := by
  rw [script,List.length_append,
    fixed_length (readBlock h) 13 (fun _ => by simp [readBlock]),
    fixed_length (writeBlock h) 6 (fun _ => by simp [writeBlock])]
  simp only [List.length_finRange,List.length_cons,List.length_map]
  omega

lemma script_unit (h : P.Small) (u : Cmd P) (hu : u ∈ script h) : UnitOp u := by
  rcases (mem_script h u).mp hu with ⟨i,hi⟩|⟨j,hj⟩
  · rcases (mem_read h i u).mp hi with rfl|⟨k,rfl⟩|⟨k,rfl⟩
    · simp [UnitOp,commit]
    · simpa [UnitOp,takeOne] using (readLeg h i).unit k
    · simpa [UnitOp,undoOne] using (readLeg h i).unit k
  · obtain ⟨k,rfl⟩ := (mem_write h j u).mp hj
    simpa [UnitOp,putOne] using (writeLeg h j).unit k

end Graph

/- Decoding adds back all the tokens on the current leg. A read
is accounted for at its source, a write at its destination. Only
the separating control jump changes the decoded configuration. -/
section Projection
variable {r : ℕ} {P : CRN r}

def held (h : P.Small) : Ctrl P → Tape r
  | none => 0
  | some (.inl (i,k)) => (readLeg h i).loc k
  | some (.inr (j,k)) => (writeLeg h j).loc k

def pending : Ctrl P → ℕ
  | some (.inr (j,_)) => credit j
  | _ => 0

lemma held_get (h : P.Small) (i : Ix P) (k : Fin 7) :
    held h (getQ i k) = (readLeg h i).loc k := by
  by_cases hk : k = 0
  · subst k
    exact (readLeg h i).zero.symm
  · simp [getQ,hk,held]

lemma held_put (h : P.Small) (j : Option (Ix P)) (k : Fin 7) :
    held h (putQ j k) = (writeLeg h j).loc k := by
  by_cases hk : k = 0
  · subst k
    exact (writeLeg h j).zero.symm
  · simp [putQ,hk,held]

lemma pend_get (i : Ix P) (k : Fin 7) : pending (getQ i k) = 0 := by
  unfold getQ
  split <;> rfl

lemma pend_put {j : Option (Ix P)} (h : credit j = 0) (k : Fin 7) :
    pending (putQ j k) = 0 := by
  unfold putQ
  split
  · rfl
  · exact h

def value (h : P.Small) (p : St P) : Tape r := p.2 + held h p.1

def resting (P : CRN r) (c : Data r) : St P := (none,imageOf P c)
def opening (P : CRN r) : St P := (putQ none 6,0)

lemma val_rest (h : P.Small) (c : Data r) :
    value h (resting P c) = imageOf P c := by
  simp [value,resting,held]

lemma val_open (h : P.Small) : value h (opening P) = imageOf P P.start := by
  change 0 + held h (putQ none 6) = _
  rw [zero_add,held_put]
  exact boot_mask h

lemma add_delta {v : Data r} {d : ℕ} (l : Leg v d) (z : Tape r) (k : Fin 6) :
    z + l.delta k + l.loc k.castSucc = z + l.loc k.succ := by
  rw [Fin.val_succ,Fin.val_castSucc,l.jump]
  ac_rfl

lemma same_value (h : P.Small) (p q : St P) (c : Data r)
    (hp : value h p = imageOf P c)
    (he : value h p = value h q)
    (hz : pending p.1 = 0 → pending q.1 = 0) :
    ∃ d, P.Reach c d ∧ value h q = imageOf P d ∧
      (d P.Y = c P.Y → pending p.1 = 0 → pending q.1 = 0) :=
  ⟨c,.refl, he.symm.trans hp,fun _ => hz⟩

lemma decode_step (h : P.Small) {p q : St P} {c : Data r}
    (hp : value h p = imageOf P c) (hm : Move (script h) p q) :
    ∃ d, P.Reach c d ∧ value h q = imageOf P d ∧
      (d P.Y = c P.Y → pending p.1 = 0 → pending q.1 = 0) := by
  obtain ⟨u,hu,z,rfl,rfl⟩ := hm
  rcases (mem_script h u).mp hu with ⟨i,hi⟩|⟨j,hj⟩
  · rcases (mem_read h i u).mp hi with rfl|⟨k,rfl⟩|⟨k,rfl⟩
    · simp only [value,commit,add_zero,held_get] at hp
      obtain ⟨d,hs,he⟩ := commit_ok h i z c hp
      refine ⟨d,.single hs,?_,?_⟩
      · simp only [value,commit,add_zero,held_put]
        exact he
      · intro hy _
        refine pend_put (j := some i) ?_ 6
        have hcy : z none + debit i = c P.Y := by
          change z + (readLeg h i).loc 6 = _ at hp
          rw [Leg.final] at hp
          exact congrFun hp none
        have hdy : z none + credit (some i) = d P.Y := by
          rw [Leg.final] at he
          exact congrFun he none
        simp only [debit,credit] at hcy hdy ⊢
        omega
    · refine same_value h _ _ c hp ?_ (fun _ => pend_get i k.succ)
      simp only [value,takeOne,add_zero,held_get]
      exact add_delta (readLeg h i) z k
    · refine same_value h _ _ c hp ?_ (fun _ => pend_get i k.castSucc)
      simp only [value,undoOne,add_zero,held_get]
      exact (add_delta (readLeg h i) z k).symm
  · obtain ⟨k,rfl⟩ := (mem_write h j u).mp hj
    refine same_value h _ _ c hp ?_ ?_
    · simp only [value,putOne,add_zero,held_put]
      exact (add_delta (writeLeg h j) z k).symm
    · intro hz
      have hc : credit j = 0 := by
        simpa [putOne,putQ,Fin.succ_ne_zero,pending] using hz
      exact pend_put hc k.castSucc

end Projection

/- Interruption is harmless. The partial read can be undone even if
the next required counter is empty. Once a write begins, every step
adds a unit (or is a control jump), hence can always be finished. -/
section Paths
variable {r : ℕ} {P : CRN r}

lemma can_take (h : P.Small) (i : Ix P) (k : Fin 6) (z : Tape r) :
    Move (script h) (getQ i k.castSucc,z + (readLeg h i).delta k) (getQ i k.succ,z) := by
  have hu := (mem_read h i _).mpr (Or.inr (Or.inl ⟨k,rfl⟩))
  exact ⟨takeOne h i k,(mem_script h _).mpr (.inl ⟨i,hu⟩),z,rfl,by simp [takeOne]⟩

lemma can_undo (h : P.Small) (i : Ix P) (k : Fin 6) (z : Tape r) :
    Move (script h) (getQ i k.succ,z) (getQ i k.castSucc,z + (readLeg h i).delta k) := by
  have hu := (mem_read h i _).mpr (Or.inr (Or.inr ⟨k,rfl⟩))
  exact ⟨undoOne h i k,(mem_script h _).mpr (.inl ⟨i,hu⟩),z,by simp [undoOne],rfl⟩

lemma can_put (h : P.Small) (j : Option (Ix P)) (k : Fin 6) (z : Tape r) :
    Move (script h) (putQ j k.succ,z) (putQ j k.castSucc,z + (writeLeg h j).delta k) := by
  have hu := (mem_write h j _).mpr ⟨k,rfl⟩
  exact ⟨putOne h j k,(mem_script h _).mpr (.inr ⟨j,hu⟩),z,by simp [putOne],rfl⟩

lemma can_commit (h : P.Small) (i : Ix P) (z : Tape r) :
    Move (script h) (getQ i 6,z) (putQ (some i) 6,z) := by
  have hu := (mem_read h i _).mpr (Or.inl rfl)
  exact ⟨commit i,(mem_script h _).mpr (.inl ⟨i,hu⟩),z,by simp [commit],by simp [commit]⟩

lemma collect (h : P.Small) (i : Ix P) (k : Fin 7) (z : Tape r) :
    Path (script h) (none,z + (readLeg h i).loc k) (getQ i k,z) := by
  induction k using Fin.induction generalizing z with
  | zero =>
    change Path _ (none,z + (readLeg h i).loc 0) (none,z)
    rw [Leg.zero,add_zero]
    exact .refl
  | succ k ih =>
    have hi := ih (z + (readLeg h i).delta k)
    rw [add_delta] at hi
    exact .tail hi (can_take h i k z)

lemma rollback (h : P.Small) (i : Ix P) (k : Fin 7) (z : Tape r) :
    Path (script h) (getQ i k,z) (none,value h (getQ i k,z)) := by
  simp only [value,held_get]
  induction k using Fin.induction generalizing z with
  | zero =>
    change Path _ (none,z) (none,z + (readLeg h i).loc 0)
    rw [Leg.zero,add_zero]
    exact .refl
  | succ k ih =>
    have hi := ih (z + (readLeg h i).delta k)
    rw [add_delta] at hi
    exact .head (can_undo h i k z) hi

lemma release_all (h : P.Small) (j : Option (Ix P)) (k : Fin 7) (z : Tape r) :
    Path (script h) (putQ j k,z) (none,z + (writeLeg h j).loc k) := by
  induction k using Fin.induction generalizing z with
  | zero =>
    change Path _ (none,z) (none,z + (writeLeg h j).loc 0)
    rw [Leg.zero,add_zero]
    exact .refl
  | succ k ih =>
    have hi := ih (z + (writeLeg h j).delta k)
    rw [add_delta] at hi
    exact .head (can_put h j k z) hi

lemma finish_writes (h : P.Small) (j : Option (Ix P)) (k : Fin 7) (z : Tape r) :
    Path (script h) (putQ j k,z) (none,value h (putQ j k,z)) := by
  simp only [value,held_put]
  exact release_all h j k z

lemma recover (h : P.Small) {p : St P} (hp : Path (script h) (opening P) p) :
    Path (script h) p (none,value h p) := by
  induction hp with
  | refl => exact finish_writes h none 6 0
  | tail _ hm _ =>
    obtain ⟨u,hu,z,_,rfl⟩ := hm
    rcases (mem_script h u).mp hu with ⟨i,hi⟩|⟨j,hj⟩
    · rcases (mem_read h i u).mp hi with rfl|⟨k,rfl⟩|⟨k,rfl⟩
      · exact finish_writes h (some i) 6 _
      · exact rollback h i k.succ _
      · exact rollback h i k.castSucc _
    · obtain ⟨k,rfl⟩ := (mem_write h j u).mp hj
      exact finish_writes h j k.castSucc _

end Paths

/- Both inclusions are needed. Every original step can be simulated
from rest. Every script path projects to an original run. -/
section Simulation
variable {r : ℕ} {P : CRN r}

lemma realize (h : P.Small) {a b : Data r} (hs : P.Step a b) :
    Path (script h) (resting P a) (resting P b) := by
  obtain ⟨ρ,hρ,hle,rfl⟩ := hs
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hρ
  let z := a - (rule (P := P) i).reac
  have ha : z + (rule (P := P) i).reac = a := tsub_add_cancel_of_le hle
  obtain ⟨w,h1,h2⟩ := frame_exists h i z
  rw [ha] at h1
  have h3 : Path (script h) (none,w + (readLeg h i).loc 6)
      (none,w + (writeLeg h (some i)).loc 6) :=
    Relation.ReflTransGen.trans (collect h i 6 w)
      (.head (can_commit h i w) (release_all h (some i) 6 w))
  rw [h1,h2] at h3
  exact h3

lemma simulate (h : P.Small) {a b : Data r} (hs : P.Reach a b) :
    Path (script h) (resting P a) (resting P b) := by
  induction hs with
  | refl => exact .refl
  | tail _ hs ih => exact Relation.ReflTransGen.trans ih (realize h hs)

lemma represents (h : P.Small) {p : St P} (hp : Path (script h) (opening P) p) :
    ∃ c, P.Reach P.start c ∧ value h p = imageOf P c := by
  induction hp with
  | refl => exact ⟨_,.refl,val_open h⟩
  | tail _ hs ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hv,_⟩ := decode_step h he hs
    exact ⟨b,Relation.ReflTransGen.trans ha hb,hv⟩

/-- The visible counter in a read can only be debited after all
internal reactants have been removed. If this has happened, the
original reaction was actually enabled and changed the output. -/
lemma no_false_debit (h : P.Small) {x : ℕ} {c : Data r} (hf : P.YFixed x c)
    (i : Ix P) (k : Fin 7) (z : Tape r)
    (ht : z + (readLeg h i).loc k = imageOf P c) :
    (readLeg h i).loc k none = 0 := by
  by_contra hn
  obtain ⟨hd,hu⟩ := (readLeg h i).late k hn
  have hle : (rule i).reac ≤ c := by
    intro j
    have he : z (some j) + (readLeg h i).loc k (some j) = c j := congrFun ht (some j)
    rw [hu] at he
    exact le_add_self.trans he.le
  have hs : P.Step c (c - (rule i).reac + (rule i).prod) :=
    ⟨_,in_list i,hle,rfl⟩
  have ha := hf c .refl
  have hb := hf _ (.single hs)
  have hy := hle P.Y
  simp only [Pi.add_apply,Pi.sub_apply] at hb
  have he : (rule i).prod P.Y = (rule i).reac P.Y :=
    Nat.add_left_cancel (hb.trans (ha.symm.trans (Nat.sub_add_cancel hy).symm))
  exact hd (Nat.sub_eq_zero_of_le he.ge)

lemma visible (h : P.Small) {p : St P} {c : Data r} {x : ℕ}
    (hf : P.YFixed x c) (he : value h p = imageOf P c) (hz : pending p.1 = 0) :
    p.2 none = x := by
  have clean : held h p.1 none = 0 := by
    rcases p with ⟨_|(⟨i,k⟩|⟨j,k⟩),z⟩
    · rfl
    · exact no_false_debit h hf i k z he
    · by_contra hn
      exact ((writeLeg h j).late k hn).1 hz
  have hu : p.2 none + held h p.1 none = c P.Y := congrFun he none
  rw [clean,add_zero] at hu
  exact hu.trans (hf _ .refl)

lemma lockstep (h : P.Small) {p : St P} {c : Data r} {x : ℕ} (hf : P.YFixed x c)
    (hp : Path (script h) (resting P c) p) :
    ∃ d, P.YFixed x d ∧ value h p = imageOf P d ∧ pending p.1 = 0 := by
  induction hp with
  | refl => exact ⟨c,hf,val_rest h c,rfl⟩
  | tail _ hs ih =>
    obtain ⟨a,ha,he,hz⟩ := ih
    obtain ⟨b,hb,hv,hp⟩ := decode_step h he hs
    have hy : b P.Y = a P.Y := (ha b hb).trans (ha a .refl).symm
    exact ⟨b,fun e hbe => ha e (Relation.ReflTransGen.trans hb hbe),hv,hp hy hz⟩

theorem stable_script (h : P.Small) {x : ℕ} (hs : P.StablyGenerates x) :
    ∀ p, Path (script h) (opening P) p →
      ∃ q, Path (script h) p q ∧ ∀ t, Path (script h) q t → t.2 none = x := by
  intro p hp
  obtain ⟨a,ha,he⟩ := represents h hp
  obtain ⟨d,hd,hf⟩ := hs a ha
  have hr := recover h hp
  rw [he] at hr
  refine ⟨resting P d,Relation.ReflTransGen.trans hr (simulate h hd),?_⟩
  intro t ht
  obtain ⟨b,hb,hv,hz⟩ := lockstep h hf ht
  exact visible h hb hv hz

end Simulation

theorem compile_stable : OMA.R_counting_molecules_halting_versus_stable_R3.H2 := by
  intro x r P h hs
  let E := Fintype.equivFin (Ctrl P ⊕ Option (Fin r))
  let q : Ctrl P := putQ none 6
  let B := build E (script h) q none
  refine ⟨_,B,?_,?_,?_⟩
  · exact built_stable E (q := q) (y := none) (stable_script h hs)
  · simp only [B,build,List.length_map,script_length,le_refl]
  · exact built_normal E q none (script_unit h)

end CounterProgram

end

theorem OMA.solution : OMA.R_counting_molecules_halting_versus_stable_R3.H2 :=
  CounterProgram.compile_stable
