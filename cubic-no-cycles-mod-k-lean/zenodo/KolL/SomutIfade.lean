/-
  KolL/SomutIfade.lean — Sonuç 3.9'un olumsuz yarısının (m = 0) açık çizge kuramı üzerindeki
  tam somut karşı örnek ifadesi (`M0 + LA05a + LA05b + LA05c`; Mathlib'siz çekirdek Lean 4).
  Önermelerin kendisi `Atom`, `Kapak`, `Uzunluk` ya da `zincirKur` soyutlamalarına başvurmaz;
  yalnız `CizgeTanim.lean` içindeki temel `Cizge`, `Basit`, `Kubik`, `IkiBaglantili` ve
  `BasitCevrim` tanımlarını kullanır.
-/
import KolL.CizgeIfade

namespace KolL

/-- Her `k ≥ 5` ve her `N : Nat` için en az `N + 8` köşeli, basit, kübik, 2-köşe-bağlantılı
    ve hiçbir basit çevriminin uzunluğu `k`'ye bölünmeyen somut bir sonlu çizge vardır. -/
def Hedef_SomutM0 : Prop :=
  ∀ k N : Nat, 5 ≤ k →
    ∃ G : Cizge,
      Basit G ∧ Kubik G ∧ IkiBaglantili G ∧ N + 8 ≤ G.n ∧
      ∀ l : Nat, (∃ vs : List Nat, BasitCevrim G vs ∧ vs.length = l) → l % k ≠ 0

/-- Doğrudan `N ≤ G.n` ve çevrim düğüm listesi biçimindeki eşdeğer somut karşı örnek önermesi. -/
def Hedef_SomutM0_N : Prop :=
  ∀ k N : Nat, 5 ≤ k →
    ∃ G : Cizge,
      Basit G ∧ Kubik G ∧ IkiBaglantili G ∧ N ≤ G.n ∧
      ∀ vs : List Nat, BasitCevrim G vs → vs.length % k ≠ 0

end KolL
