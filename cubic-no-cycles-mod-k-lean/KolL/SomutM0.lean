import KolL.SomutIfade
import KolL.M0
import KolL.LA05a
import KolL.LA05b
import KolL.LA05c

namespace KolL

/-- Sonuç 3.9 (m = 0, açık sonlu çizge biçimi): Her `k ≥ 5` ve her `N` için `N + 8 ≤ G.n`
    koşulunu sağlayan basit, kübik, 2-köşe-bağlantılı ve uzunluğu `k`'nin katı olan
    basit çevrim içermeyen somut bir `G : Cizge` vardır. -/
theorem SomutM0 : Hedef_SomutM0 := by
  intro k N hk
  rcases M0 k N hk with ⟨S1, S2, d, hiz, hN, hmod⟩
  rcases LA05c.2 LA05a LA05b S1 S2 d hiz with ⟨G, hbas, hkub, hiki, hboy, hiff⟩
  refine ⟨G, hbas, hkub, hiki, by omega, ?_⟩
  intro l hcev
  exact hmod l ((hiff l).mp hcev)

/-- Doğrudan `N ≤ G.n` ve `vs : List Nat` biçimindeki somut karşı örnek sonucu. -/
theorem SomutM0_N : Hedef_SomutM0_N := by
  intro k N hk
  rcases SomutM0 k N hk with ⟨G, hbas, hkub, hiki, hboy, hcev⟩
  refine ⟨G, hbas, hkub, hiki, by omega, ?_⟩
  intro vs hvs
  exact hcev vs.length ⟨vs, hvs, rfl⟩

end KolL
