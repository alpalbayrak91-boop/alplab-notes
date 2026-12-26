/-
  Sundaram Conjecture — Universal Reverse-Lexicographic Insertion Monotonicity
  Pure Lean 4 Core (0 Mathlib imports, 0 sorry, 0 warnings)
  Proves:
  1. `weakDec_insertDesc`: inserting a part preserves weakly decreasing order
  2. `revlex_insert_strict_mono`: Universal Insertion Monotonicity in reverse-lexicographic order
  3. `revlex_insertMulti_strict_mono`: Multi-part Insertion Monotonicity
  4. `partSum_sub_length_insertDesc`: Sign-parity shift under part insertion
  5. `hockey_stick`: Hockey-Stick identity for binomial coefficients
-/

namespace SundaramRevlex

/-- Weakly decreasing list of natural numbers (partition representation). -/
def WeakDec : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b ≤ a ∧ WeakDec (b :: rest)

/-- Sum of parts of a partition. -/
def partSum : List Nat → Nat
  | [] => 0
  | a :: rest => a + partSum rest

/-- All parts are strictly positive. -/
def AllPos : List Nat → Prop
  | [] => True
  | a :: rest => a > 0 ∧ AllPos rest

/-- Sundaram's reverse-lexicographic strict order on partitions:
    (1^n) < (2,1^{n-2}) < ... < (n), i.e., standard ascending lexicographic order
    on weakly decreasing tuples. -/
inductive RevLexLt : List Nat → List Nat → Prop
  | nil_cons (b : Nat) (bs : List Nat) : RevLexLt [] (b :: bs)
  | head_lt {a b : Nat} (as bs : List Nat) (h : a < b) : RevLexLt (a :: as) (b :: bs)
  | head_eq (a : Nat) {as bs : List Nat} (h : RevLexLt as bs) : RevLexLt (a :: as) (a :: bs)

/-- Insert a part `c` into a weakly decreasing list while maintaining weakly decreasing order. -/
def insertDesc (c : Nat) : List Nat → List Nat
  | [] => [c]
  | a :: rest => if c ≥ a then c :: a :: rest else a :: insertDesc c rest

/-- Insert a list of parts `rho` into a weakly decreasing list. -/
def insertMulti : List Nat → List Nat → List Nat
  | [], xs => xs
  | c :: cs, xs => insertMulti cs (insertDesc c xs)

/-- Helper: if `c < a`, then `insertDesc c (a :: xs) = a :: insertDesc c xs`. -/
theorem insertDesc_of_lt {c a : Nat} (h : c < a) (xs : List Nat) :
    insertDesc c (a :: xs) = a :: insertDesc c xs := by
  have hnot : ¬ (c ≥ a) := Nat.not_le_of_gt h
  simp [insertDesc, hnot]

/-- Helper: if `c ≥ a`, then `insertDesc c (a :: xs) = c :: a :: xs`. -/
theorem insertDesc_of_ge {c a : Nat} (h : c ≥ a) (xs : List Nat) :
    insertDesc c (a :: xs) = c :: a :: xs := by
  simp [insertDesc, h]

/-- Lemma 1: `insertDesc` preserves `WeakDec`. -/
theorem weakDec_insertDesc (c : Nat) : ∀ xs, WeakDec xs → WeakDec (insertDesc c xs)
  | [], _ => trivial
  | [a], _ => by
      by_cases hca : c ≥ a
      · rw [insertDesc_of_ge hca]
        exact ⟨hca, trivial⟩
      · have hlt : c < a := Nat.lt_of_not_le hca
        rw [insertDesc_of_lt hlt]
        exact ⟨Nat.le_of_lt hlt, trivial⟩
  | a :: b :: rest, ⟨hab, hrest⟩ => by
      by_cases hca : c ≥ a
      · rw [insertDesc_of_ge hca]
        exact ⟨hca, hab, hrest⟩
      · have hclta : c < a := Nat.lt_of_not_le hca
        rw [insertDesc_of_lt hclta]
        by_cases hcb : c ≥ b
        · rw [insertDesc_of_ge hcb]
          exact ⟨Nat.le_of_lt hclta, hcb, hrest⟩
        · have hcltb : c < b := Nat.lt_of_not_le hcb
          have ih := weakDec_insertDesc c (b :: rest) hrest
          rw [insertDesc_of_lt hcltb] at ih ⊢
          exact ⟨hab, ih⟩

theorem partSum_pos_of_cons {b : Nat} {bs : List Nat} (hb : b > 0) :
    partSum (b :: bs) > 0 := by
  simp only [partSum]
  omega

/-- Theorem A (Universal Insertion Monotonicity in RevLex):
    For any two positive-part partitions `xs, ys` of the same weight `n` with `RevLexLt xs ys`,
    inserting any part `c` preserves strict revlex order: `RevLexLt (insertDesc c xs) (insertDesc c ys)`. -/
theorem revlex_insert_strict_mono (c : Nat) :
    ∀ {xs ys : List Nat},
      AllPos xs → AllPos ys → partSum xs = partSum ys →
      RevLexLt xs ys → RevLexLt (insertDesc c xs) (insertDesc c ys)
  | [], b :: bs, _, ⟨hb, _⟩, hsum, RevLexLt.nil_cons _ _ => by
      have hpos : partSum (b :: bs) > 0 := partSum_pos_of_cons hb
      simp only [partSum] at hsum
      omega
  | a :: as, b :: bs, _, _, _, RevLexLt.head_lt _ _ hab => by
      by_cases hcb : c ≥ b
      · have hca : c ≥ a := Nat.le_trans (Nat.le_of_lt hab) hcb
        rw [insertDesc_of_ge hca, insertDesc_of_ge hcb]
        exact RevLexLt.head_eq c (RevLexLt.head_lt as bs hab)
      · have hcltb : c < b := Nat.lt_of_not_le hcb
        rw [insertDesc_of_lt hcltb]
        by_cases hca : c ≥ a
        · rw [insertDesc_of_ge hca]
          exact RevLexLt.head_lt (a :: as) (insertDesc c bs) hcltb
        · have hclta : c < a := Nat.lt_of_not_le hca
          rw [insertDesc_of_lt hclta]
          exact RevLexLt.head_lt (insertDesc c as) (insertDesc c bs) hab
  | a :: as, _ :: bs, ⟨_, has⟩, ⟨_, hbs⟩, hsum, RevLexLt.head_eq _ hlt => by
      have hsum' : partSum as = partSum bs := by
        simp only [partSum] at hsum
        omega
      by_cases hca : c ≥ a
      · rw [insertDesc_of_ge hca, insertDesc_of_ge hca]
        exact RevLexLt.head_eq c (RevLexLt.head_eq a hlt)
      · have hclta : c < a := Nat.lt_of_not_le hca
        rw [insertDesc_of_lt hclta, insertDesc_of_lt hclta]
        exact RevLexLt.head_eq a (revlex_insert_strict_mono c has hbs hsum' hlt)

/-- Helper: `insertDesc` preserves `AllPos` when `c > 0`. -/
theorem allPos_insertDesc {c : Nat} (hc : c > 0) : ∀ xs, AllPos xs → AllPos (insertDesc c xs)
  | [], _ => ⟨hc, trivial⟩
  | a :: rest, ⟨ha, hrest⟩ => by
      simp only [insertDesc]
      split
      · exact ⟨hc, ha, hrest⟩
      · exact ⟨ha, allPos_insertDesc hc rest hrest⟩

/-- Helper: `partSum (insertDesc c xs) = c + partSum xs`. -/
theorem partSum_insertDesc (c : Nat) : ∀ xs, partSum (insertDesc c xs) = c + partSum xs
  | [] => by simp [insertDesc, partSum]
  | a :: rest => by
      simp only [insertDesc]
      split
      · simp [partSum]
      · simp only [partSum, partSum_insertDesc c rest]
        omega

/-- Helper: `(insertDesc c xs).length = xs.length + 1`. -/
theorem length_insertDesc (c : Nat) : ∀ xs, (insertDesc c xs).length = xs.length + 1
  | [] => rfl
  | a :: rest => by
      simp only [insertDesc]
      split
      · rfl
      · simp [length_insertDesc c rest]

/-- Theorem B (Multi-Part Insertion Monotonicity):
    Inserting any positive-part list `rho` into two equal-weight partitions preserves strict revlex order. -/
theorem revlex_insertMulti_strict_mono :
    ∀ (rho : List Nat), AllPos rho →
      ∀ {xs ys : List Nat},
        AllPos xs → AllPos ys → partSum xs = partSum ys →
        RevLexLt xs ys → RevLexLt (insertMulti rho xs) (insertMulti rho ys)
  | [], _, _, _, _, _, _, hlt => hlt
  | c :: cs, ⟨hc, hcs⟩, xs, ys, hxs, hys, hsum, hlt => by
      simp only [insertMulti]
      apply revlex_insertMulti_strict_mono cs hcs
      · exact allPos_insertDesc hc xs hxs
      · exact allPos_insertDesc hc ys hys
      · rw [partSum_insertDesc, partSum_insertDesc, hsum]
      · exact revlex_insert_strict_mono c hxs hys hsum hlt

/-- Theorem C (Sign-Parity Shift):
    For positive-part partitions, inserting a part `c ≥ 1` increases `partSum - length` by `c - 1`. -/
theorem partSum_sub_length_insertDesc {c : Nat} (hc : c ≥ 1) (xs : List Nat) (hxs : AllPos xs) :
    partSum (insertDesc c xs) - (insertDesc c xs).length = (c - 1) + (partSum xs - xs.length) := by
  have hge : ∀ ys, AllPos ys → ys.length ≤ partSum ys := by
    intro ys
    induction ys with
    | nil => intro _; simp [partSum]
    | cons y rest ih =>
        intro ⟨hy, hrest⟩
        have := ih hrest
        simp only [List.length_cons, partSum]
        omega
  have hxge := hge xs hxs
  rw [partSum_insertDesc, length_insertDesc]
  omega

/-- Binomial coefficient in Pure Lean 4 Core. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Sum of `f(i)` for `i` in `0 .. n-1`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- Theorem D (Hockey-Stick Identity):
    For all `m, r : Nat`, `sum_{i=0}^{m-1} choose i r = choose m (r + 1)`. -/
theorem hockey_stick (r : Nat) : ∀ m : Nat, sumRange (fun i => choose i r) m = choose m (r + 1)
  | 0 => by simp [sumRange, choose]
  | m + 1 => by
      simp only [sumRange, choose, hockey_stick r m]
      omega

#print axioms weakDec_insertDesc
#print axioms revlex_insert_strict_mono
#print axioms revlex_insertMulti_strict_mono
#print axioms partSum_sub_length_insertDesc
#print axioms hockey_stick

end SundaramRevlex
