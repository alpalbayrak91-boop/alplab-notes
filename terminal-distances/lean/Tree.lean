import Budget
/-! Compatible cuts carried by the private-bag construction. We fix a set
of terminal labels S and allow arbitrary repeated images under p. -/
namespace Terminals.Tree
open SimpleGraph TerminalLaw Finset Stability STBudget
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe u
variable {V : Type u} {G : SimpleGraph V} {S : Finset V} {p : V → V}

def total (a : ℕ) (G : SimpleGraph V) (S : Finset V) (p : V → V) : ℝ :=
  ∑ e ∈ S.offDiag, max (a:ℝ) (G.dist (p e.1) (p e.2) : ℝ)

def Follow (p : V → V) (L : List (V → Bool)) :=
  ∀ c ∈ L, ∀ x y, p x = p y → c x = c y

def Cert (G : SimpleGraph V) (A : Set V) (a u b l : ℕ) :=
  ∀ (S : Finset V) (p : V → V), (∀ x, p x ∈ A) →
    ∃ L : List (V → Bool), L.length = l ∧ laminar S L ∧ Follow p L ∧
     (∀ x y, (G.dist (p x) (p y):ℝ) ≤ u+3*steps L x y) ∧
     total a G S p ≤ a*(S.offDiag.card:ℝ) + ((b:ℝ)-2*l)*(2*K S.card) + 2*(L.map (cutscore S)).sum

lemma total_le (a : ℕ) {p : V → V} (h : ∀ x y, G.dist (p x) (p y) ≤ a) (S : Finset V) :
    total a G S p ≤ a*(S.offDiag.card:ℝ) := by
  calc
    _ ≤ ∑ _e ∈ S.offDiag, (a : ℝ) :=
      sum_le_sum (fun i _ => max_le le_rfl (by exact_mod_cast h i.1 i.2))
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

lemma Cert.start {A : Set V} {a : ℕ} (h : ∀ x ∈ A, ∀ y ∈ A, G.dist x y ≤ a) :
    Cert G A a a 0 0 := by
  intro S p hp
  refine ⟨[], rfl, by simp [laminar],by simp [Follow],?_,?_⟩
  · intro x y
    simpa [steps] using (h _ (hp x) _ (hp y))
  · simpa using total_le a (G:=G) (p:=p) (fun x y => h _ (hp x) _ (hp y)) S

lemma Cert.relax {A : Set V} {a u v b l : ℕ}
    (c : Cert G A a u b l) (h : u ≤ v) : Cert G A a v b l := by
  intro S p hp
  obtain ⟨L,hl,lam,fo,up,tot⟩ := c S p hp
  exact ⟨L,hl,lam,fo,fun x y => (up x y).trans
    (add_le_add (by exact_mod_cast h) le_rfl),tot⟩

lemma cons_lam {L : List (V → Bool)} (lam : laminar S L)
    {c : V → Bool} (one : ∀ f ∈ L, ∃ b, ∀ x, c x = true → f x = b) :
    laminar S (c::L) := by
  intro f hf g hg
  rcases List.mem_cons.mp hf with rfl|u <;> rcases List.mem_cons.mp hg with rfl|v
  · exact ⟨true,true,fun _ _ h => h⟩
  · obtain ⟨b,hb⟩ := one _ v
    exact ⟨true,b,fun x _ => hb x⟩
  · obtain ⟨b,hb⟩ := one _ u
    refine ⟨!b,false,?_⟩
    intro x _ e
    cases t : g x with
    | false => rfl
    | true =>
      have s := hb x t
      rw [s] at e
      cases b <;> simp at e
  · exact lam _ u _ v

lemma Cert.extend {A B : Set V} {a u b l k : ℕ}
    (cert : Cert G A a u b l) (conn : G.Connected) (lo : 2 ≤ k) (hi : k ≤ 3)
    (hu : a ≤ u) (small : ∀ x ∈ B, ∀ y ∈ B, G.dist x y ≤ a)
    {z : V} (hz : z ∈ A) (near : ∀ x ∈ B, G.dist x z ≤ k) :
    Cert G (A ∪ B) a u (b+k) (l+1) := by
  classical
  intro S p hp
  let f (x : V) := if p x ∈ A then p x else z
  let c (x : V) := decide (p x ∉ A)
  have fA (x : V) : f x ∈ A := by unfold f;split <;> assumption
  obtain ⟨L,hl,lam,follow,up,total0⟩ := cert S f fA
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
      (G.dist (f x) (f y) : ℝ) + k*sep c x y ∨
      (G.dist (p x) (p y) : ℝ) ≤ a := by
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
  refine ⟨c::L,by simp [hl],cons_lam lam one,follows,?_,?_⟩
  · intro x y
    have hu' : (a:ℝ) ≤ u := by exact_mod_cast hu
    have hi' : (k:ℝ) ≤ 3 := by exact_mod_cast hi
    have hb : 0 ≤ sep c x y := by unfold sep;split <;>norm_num
    have hp0 : 0 ≤ steps L x y := by
      apply List.sum_nonneg
      intro r hr
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hr
      unfold sep;split <;> norm_num
    have step : steps (c::L) x y = sep c x y + steps L x y := rfl
    rw [step]
    rcases d0 x y with h|h
    · linarith [up x y,mul_le_mul_of_nonneg_right hi' hb]
    · linarith
  · have d1 (x y : V) : max (a:ℝ) (G.dist (p x) (p y) : ℝ) ≤
          max (a:ℝ) (G.dist (f x) (f y) : ℝ) + k*sep c x y := by
      have hb : 0 ≤ sep c x y := by unfold sep;split <;>norm_num
      have ha := le_add_of_le_of_nonneg (le_max_left (a:ℝ) (G.dist (f x) (f y):ℝ))
        (mul_nonneg (show (0:ℝ) ≤ k by exact Nat.cast_nonneg _) hb)
      refine max_le ha ?_
      rcases d0 x y with h|h
      · exact h.trans (add_le_add (le_max_right _ _) le_rfl)
      · exact h.trans ha
    have H : total a G S p ≤ total a G S f + k*cutscore S c := by
      unfold total cutscore
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => d1 i.1 i.2
    have hc : cutscore S c ≤ 2*K S.card := sep_offDiag_le S c
    have hk : (2:ℝ) ≤ k := by exact_mod_cast lo
    simp only [Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
    linarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hc)]
end
end Terminals.Tree
