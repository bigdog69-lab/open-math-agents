import OMAStatements.S_counting_molecules_halting_versus_stable

-- Reduction by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Statement by @nlhoahiep, from Luchsinger, Doty and Soloveichik (DNA 29, §6).
/-
A network in the restricted class has a set Q of control species. It starts
with one control token and no data. Each instruction changes the control
state and increments one counter, decrements one counter, or leaves the
counters alone. In particular, each side has size at most two, there are no
inflows, and the observed species is a counter.

H1 is the remaining comparison on unit counter programs. H2 is the
translation into this form, with an explicit cost bound. This approach
handles all the arity cases of R1 together, with no dependence on R1.
-/

namespace OMA.R_counting_molecules_halting_versus_stable_R2

open OMA.S_counting_molecules_halting_versus_stable
open scoped Classical

/-- The halting comparison restricted to unit counter programs. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (x s : ℕ) (N : CRN s), 1 ≤ x →
    (∃ Q : Set (Fin s), N.leader ∈ Q ∧ N.Y ∉ Q ∧
      ∀ ρ ∈ N.reactions,
        (∑ i, if i ∈ Q then ρ.reac i else 0) = 1 ∧
        (∑ i, if i ∈ Q then ρ.prod i else 0) = 1 ∧
        (∑ i, ρ.reac i) + (∑ i, ρ.prod i) ≤ 3) →
    N.StablyGenerates x →
    ∃ (t : ℕ) (M : CRN t), M.Small ∧ M.HaltinglyGenerates x ∧
      M.reactions.length ≤ C * N.reactions.length

/-- Simulate any stable generator by a unit counter program.
The 6 extra instructions implement initialization, even when leader = Y. -/
def H2 : Prop :=
  ∀ (x r : ℕ) (P : CRN r), P.Small → P.StablyGenerates x →
    ∃ (s : ℕ) (N : CRN s), N.StablyGenerates x ∧
      N.reactions.length ≤ 19 * P.reactions.length + 6 ∧
      ∃ Q : Set (Fin s), N.leader ∈ Q ∧ N.Y ∉ Q ∧
        ∀ ρ ∈ N.reactions,
          (∑ i, if i ∈ Q then ρ.reac i else 0) = 1 ∧
          (∑ i, if i ∈ Q then ρ.prod i else 0) = 1 ∧
          (∑ i, ρ.reac i) + (∑ i, ρ.prod i) ≤ 3

lemma idle {s x : ℕ} (N : CRN s) (h : N.reactions.length = 0) (hs : N.StablyGenerates x) :
    N.HaltinglyGenerates x := by
  have trivialRun : ∀ {a b}, N.Reach a b → b = a := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ step _ =>
      obtain ⟨ρ,hρ,_⟩ := step
      rw [List.length_eq_zero_iff.mp h] at hρ
      exact (List.not_mem_nil hρ).elim
  refine ⟨hs,N.leader,?_,?_⟩
  · intro c hc hL
    obtain ⟨d,hd,hy⟩ := hs c hc
    rw [trivialRun hd] at hy
    exact ⟨hy,fun e he => (trivialRun he).symm ▸ hL⟩
  · intro c hc
    exact ⟨c,.refl,by rw [trivialRun hc]; simp [CRN.start]⟩

theorem main : H1 → H2 → type_of% @OMA.S_counting_molecules_halting_versus_stable.main := by
  rintro ⟨C, compare⟩ compile
  refine ⟨C * 25, ?_⟩
  intro x r P hx hsmall hstable
  by_cases h : P.reactions.length = 0
  · exact ⟨r,P,hsmall,idle P h hstable,by simp [h]⟩
  obtain ⟨s,N,hs,hn,hq⟩ := compile x r P hsmall hstable
  obtain ⟨t,M,hsm,hh,hb⟩ := compare x s N hx hq hs
  refine ⟨t,M,hsm,hh,hb.trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left C (by omega)

end OMA.R_counting_molecules_halting_versus_stable_R2
