/- Numeric part of the local-peak inequality. The functions record guaranteed counts
in prefix balls of radius strictly smaller than their argument. -/
namespace AlpPeak
set_option autoImplicit false
set_option maxHeartbeats 5600000
def Cap (f : Nat → Nat) : Prop :=
  (∀ n, n ≠ 1 → n ≤ 3 * f n) ∧ (f 1 = 0 → 2 ≤ f 2)

private theorem ready {g i j k e : Nat} {F G H : Nat → Nat}
    (_hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (he : e ≤ 1)
    (big : 6*g ≤ 2*(i+j+k) + 3*e + 2)
    (tight : j+k+e+2 ≤ 3*g)
    (clean : j+k+e+2 = 3*g → 0 < G 1 ∧ 0 < H 1)
    (cf : Cap F) (cg : Cap G) (ch : Cap H)
    (cut : F 2 + G (j-1) + H (k-1) ≤ g) :
    i ≤ 3 * F i := by
  by_cases a : i = 1
  · by_cases b : F 1 = 0
    · obtain ⟨cl,cr⟩ := clean (by omega)
      have ag : j-1 ≤ 3 * G (j-1) := by
        by_cases c : j-1=1
        · rw [c]; omega
        exact cg.1 _ c
      have ah : k-1 ≤ 3 * H (k-1) := by
        by_cases c : k-1=1
        · rw [c]; omega
        exact ch.1 _ c
      have := cf.2 b
      omega
    rw [a]; omega
  exact cf.1 _ a

private theorem shrink {g i j k e : Nat} {F G H : Nat → Nat}
    (he : e ≤ 1) (big : 6*g ≤ 2*(i+j+k)+3*e+2)
    (cf : Cap F) (fj : j ≤ 3 * G j) (fk : k ≤ 3 * H k)
    (cut : F i + G j + H k ≤ g) :
    i-1 ≤ 3 * F (i-1) := by
  by_cases h : i-1=1
  · rw [h]
    by_cases b : F 1 = 0
    · have := cf.2 b
      rw [show i = 2 by omega] at cut
      omega
    omega
  exact cf.1 _ h

theorem perimeter {g a b c : Nat} {F G H : Nat → Nat}
    (ca : a+2 ≤ 3*g) (cb : b+2 ≤ 3*g) (cc : c+2 ≤ 3*g)
    (qa : a+2 = 3*g → 0 < F 1 ∧ 0 < G 1)
    (qb : b+2 = 3*g → 0 < F 1 ∧ 0 < H 1)
    (qc : c+2 = 3*g → 0 < G 1 ∧ 0 < H 1)
    (cf : Cap F) (cg : Cap G) (ch : Cap H)
    (pack : ∀ i j k, i+j ≤ a → i+k ≤ b → j+k ≤ c → F i + G j + H k ≤ g) :
    a + b + c + 3 ≤ 6*g := by
  by_cases hb : a+b+c+3 ≤ 6*g
  · exact hb
  let i := (a+b-c)/2
  let j := (a+c-b)/2
  let k := (b+c-a)/2
  let e := (a+b+c)%2
  have he : e ≤ 1 := by unfold e; omega
  have hi : 1 ≤ i := by unfold i; omega
  have hj : 1 ≤ j := by unfold j; omega
  have hk : 1 ≤ k := by unfold k; omega
  have ae : i+j+e=a := by unfold i j e; omega
  have be : i+k+e=b := by unfold i k e; omega
  have ce : j+k+e=c := by unfold j k e; omega
  have big : 6*g ≤ 2*(i+j+k)+3*e+2 := by omega
  have fi := ready hi hj hk he big (by omega) (by rw [ce]; exact qc) cf cg ch
    (pack 2 (j-1) (k-1) (by omega) (by omega) (by omega))
  have gj := ready hj hi hk he (g:=g) (by omega) (by omega) (by rw [be]; exact qb) cg cf ch
    (by have := pack (i-1) 2 (k-1) (by omega) (by omega) (by omega); omega)
  have hk' := ready hk hi hj he (g:=g) (by omega) (by omega) (by rw [ae]; exact qa) ch cf cg
    (by have := pack (i-1) (j-1) 2 (by omega) (by omega) (by omega); omega)
  have base := pack i j k (by omega) (by omega) (by omega)
  have fi' := shrink he big cf gj hk' base
  have gj' := shrink (i:=j) (g:=g) he (by omega) cg fi hk' (by omega)
  have hk'' := shrink (i:=k) (g:=g) he (by omega) ch fi gj (by omega)
  have fa := cf.1 (i+1) (by omega)
  have ga := cg.1 (j+1) (by omega)
  have ha := ch.1 (k+1) (by omega)
  by_cases p : e=0
  · have f := pack (i+1) (j-1) (k-1) (by omega) (by omega) (by omega)
    have m := pack (i-1) (j+1) (k-1) (by omega) (by omega) (by omega)
    have n := pack (i-1) (j-1) (k+1) (by omega) (by omega) (by omega)
    omega
  have f := pack (i+1) j k (by omega) (by omega) (by omega)
  have m := pack i (j+1) k (by omega) (by omega) (by omega)
  have n := pack i j (k+1) (by omega) (by omega) (by omega)
  omega
#print axioms perimeter
end AlpPeak
