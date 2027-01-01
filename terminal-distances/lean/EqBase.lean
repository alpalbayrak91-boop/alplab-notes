import Tree
/-! An averaged law, with a fixed compatible list. A deviation from the
    fixed step count costs a half-integer and rules out tightness. -/
namespace Terminals.Tight
open SimpleGraph TerminalLaw Finset Stability Terminals.Tree
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe u
variable {V : Type u} {G : SimpleGraph V}

def Record (G : SimpleGraph V) (A : Set V) (l : ℕ) :=
  ∀ (S : Finset V) (p : V → V), (∀ x, p x ∈ A) →
    ∃ (L : List (V → Bool)) (P : Mix V), L.length = l ∧ laminar S L ∧ Follow p L ∧
     P.mass = 3*l ∧
     ∀ x y, (G.dist (p x) (p y):ℝ) ≤ 1 + P.val x y ∧
       (P.val x y = 3*steps L x y ∨ ∃ n : ℕ, P.val x y = n + 3/2)

lemma Record.start {A : Set V} (h : ∀ x ∈ A, ∀ y ∈ A, G.dist x y ≤ 1) :
    Record G A 0 := by
  intro S p hp
  refine ⟨[],Mix.atom 0 (fun _ => false),rfl,by simp [laminar],by simp [Follow],by simp,?_⟩
  intro x y
  simp [steps, h _ (hp x) _ (hp y)]

lemma Record.extend {A B : Set V} {l : ℕ}
    (cert : Record G A l) (conn : G.Connected)
    (small : ∀ x ∈ B, ∀ y ∈ B, G.dist x y ≤ 1)
    {z : V} (hz : z ∈ A) (near : ∀ x ∈ B, G.dist x z ≤ 3) :
    Record G (A ∪ B) (l+1) := by
  classical
  intro S p hp
  let f (x : V) := if p x ∈ A then p x else z
  let c (x : V) := decide (p x ∉ A)
  have fA (x : V) : f x ∈ A := by unfold f;split <;> assumption
  obtain ⟨L,P,hl,lam,follow,mass,up⟩ := cert S f fA
  have one (g : V → Bool) (hg : g ∈ L) : ∃ w, ∀ x, c x = true → g x = w := by
    by_cases H : ∃ x, c x=true
    · obtain ⟨y,hy⟩ := H
      refine ⟨g y,fun x hx => follow g hg x y ?_⟩
      simp only [c,decide_eq_true_eq] at hy hx
      simp [f,hx,hy]
    exact ⟨false,fun x hx => (H ⟨x,hx⟩).elim⟩
  have follows : Follow p (c::L) := by
    intro g hg x y e
    rcases List.mem_cons.mp hg with rfl|hm
    · simp [c,e]
    exact follow _ hm x y (by simp [f,e])
  have d0 (x y : V) : (G.dist (p x) (p y) : ℝ) ≤
      (G.dist (f x) (f y) : ℝ) + 3*sep c x y ∨
      (G.dist (p x) (p y) : ℝ) ≤ 1 := by
    by_cases hx : p x ∈ A <;> by_cases hy : p y ∈ A
    · left; simp [f,c,sep,hx,hy]
    · left
      have h := near _ ((hp y).resolve_left hy)
      rw [G.dist_comm] at h
      have := conn.dist_triangle (u:=p x) (v:=z) (w:=p y)
      simp [f,c,sep,hx,hy]
      exact_mod_cast this.trans (Nat.add_le_add_left h _)
    · left
      have h := near _ ((hp x).resolve_left hx)
      have := conn.dist_triangle (u:=p x) (v:=z) (w:=p y)
      simp [f,c,sep,hx,hy]
      rw [add_comm]
      exact_mod_cast this.trans (Nat.add_le_add_right h _)
    · right; exact_mod_cast small _ ((hp x).resolve_left hx) _ ((hp y).resolve_left hy)

  refine ⟨c::L,P.add (Mix.atom 3 c),by simp [hl],cons_lam lam one,follows,?_,?_⟩
  · simp [mass];ring
  intro x y
  rw [Mix.add_val,Mix.atom_val]
  norm_num
  have step : steps (c::L) x y = sep c x y + steps L x y := rfl
  constructor
  · have hb : 0 ≤ sep c x y := by unfold sep;split <;>norm_num
    rcases d0 x y with h|h
    · linarith [(up x y).1]
    · linarith [P.nonneg x y]
  · rcases (up x y).2 with e|⟨n,e⟩
    · left;rw [e,step];ring
    · right
      unfold sep
      split
      · exact ⟨n,by linarith⟩
      · exact ⟨n+3,by push_cast;linarith⟩
end
end Terminals.Tight
