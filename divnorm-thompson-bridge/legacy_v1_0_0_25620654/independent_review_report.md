> **Arşiv Notu (Revizyon Öncesi Anlık Görüntü):** Bu bağımsız hakem raporu, teknik notun 24 Aralık 2026 tarihli ilk taslağı üzerine hazırlanmıştır. Aşağıda listelenen ilk taslak Lean satır sayıları (`554`, `415`, `659`) yorum ve biçim genişletmeleri öncesindeki anlık görüntüye aittir; nihai dondurulmuş arşivde üç Lean dosyası (`divnorm_thompson_core.lean`, `divnorm_real_banach.lean`, `divnorm_p_gt_1_spectral.lean`) sırasıyla `795`, `661` ve `1163` satırdır ve altı çekirdekli doğrulamadan (`lean_gate_stdout.txt`) geçmiştir. Bu raporda istenen 6 düzeltmenin tamamı `divnorm_thompson_technical_note.md` içine işlenmiştir.

# Bağımsız Hakem Raporu — Bölücü Normalizasyon–Thompson Köprüsü (Revizyon Öncesi Taslak)

- **Hakemlik Türü:** Bağımsız (çıkar çatışmasız) matematiksel ve biçimsel doğrulama denetimi (25 Aralık 2026)
- **Denetlenen İlk Taslak:** `divnorm_thompson_technical_note.md` (24 Aralık 2026 tarihli revizyon öncesi sürüm)
- **Denetlenen Kod ve Sertifikalar:**
  1. `divnorm_thompson_core.lean` (554 satır, 12 teorem)
  2. `divnorm_real_banach.lean` (415 satır, 5 teorem)
  3. `divnorm_p_gt_1_spectral.lean` (659 satır, 9 teorem)
  4. `divnorm_thompson_repro.py` (6 görevli saf Python stdlib betiği)
- **Kapsam:** Salt okunur bağımsız doğrulama ve düzeltme şartnamesi (revizyon öncesi sürüm).

---

## 1. Hakem Değerlendirmesi Özeti (Revizyon Öncesi)

- **Genel Karar:** **Matematiksel çekirdek sağlam; aşağıda sıralanan 6 düzeltme ve altı çekirdekli tam Lean 4 doğrulaması tamamlandıktan sonra teknik not arşivi olarak yayımlanmaya uygundur.**
  1. **Matematiksel Çekirdek:** `0 < p <= 1` Thompson parça metriği daralması (`p * q_{W,p} < 1`), kapalı kutu değişmezliği, `R_{>0}^n` üzerinde tek pozitif sabit nokta ve 1/2/3-adımlı hız sınırları, `x = U` noktasındaki kalkülüssüz çift-taraflı keskinlik, `p > 1` sabit nokta Jacobian benzerliği `DF(x*) = -p D_{x*} A* D_{x*}^{-1}`, `n = 1` hiperbolik `Phi_p(w)` indirgemesiyle tam global 2-döngü gerek-yeter eşiği ve tekliği ile `n = 2, 3` tanıkları **cebirsel ve analitik olarak doğrudur**. Üç Lean dosyasındaki 26 teoremin kaynak kodunda `sorry`, özel `axiom`, `admit` veya boş hipotez yoktur.
  2. **Zorunlu Ön-Düzeltmeler (Olgu ve Kapsam Hataları):** Teknik not yayımlanmadan önce Bölüm 3'te belgelenen **2 matematiksel olgu/varsayım hatası** (Bölüm 1'deki yanlış Öklid dışbükeyliği iddiası; Bölüm 2D.1'deki eksik indirgenemezlik/`h=2` koşulu ve sürekli-zaman vs. ayrık-zaman çatallanma farkı), **2 Lean-ifade kapsam abartısı** (karmaşık spektrum/yerel asimptotik kararlılığın Lean'de kanıtlanmamış olması; saf Core dosyasındaki `Nat` `decide` ve soyut `duality_n1_n2` kapsamı) ve **Bölüm 6 Açık Soru #1'in bu hakemlikte kesin rasyonel karşı örnekle çürütülmüş olması** düzeltilmelidir.
  3. **Bağımsız Lean Kapısı Şartı:** Bulut Lean kapısı (ilk manifest-eksik kapı koşusu) teorem hatasından değil, düz teslim klasöründe `SIRA.txt` ve `ANA_TEOREMLER.txt` bulunmadığı için derleme başlamadan `derleme öncesi eksik manifest reddi` ile durmuştur. Bu sonuç **bağımsız Lean derleme başarısı sayılamaz**; 3 Lean dosyası ayrık bir alt klasörde manifest dosyalarıyla 6-çekirdekli kapıdan (`6/6 çekirdek KABUL`) geçirilmelidir.
  4. **Yayın ve Yazılım Modülü Yönlendirmesi Özeti:**
     - **Yazılım Modülü (`O(n^2)` kararlılık denetleyicisi): `KOŞULLU HAK EDİLDİ`.** Ancak ilk taslakta önerilen `p * rho(A*) < 1` ölçütü tek başına **global yakınsama vermez** (bu hakemlikte `V > 0` ve **tek** sabit nokta altında bile 2-döngü çıkabildiği kanıtlandı). Modül mutlaka Bölüm 5.2'deki **monoton `F^2` uç-yörünge sandviçi (`F^{2k}(L)` vs `F^{2k}(U)`)** ve **Collatz–Wielandt iki-taraflı spektral sınır** şartnamesiyle yazılmalıdır.
     - **Bağımsız dergi/arXiv makalesi: `ŞU AŞAMADA DURDUR / ERTELE`.** Mevcut çerçeveyle bağımsız matematik makalesi olarak yazılırsa Herzog–Kunstmann (2017) / Lawson–Lim vektör ötelemesi daralması, Marshall–Olkin (1968) log-bariyer ölçeklemesi, Gardner vd. / Cherry–Adler (2000) genetik toggle switch eşiği ve Singer (1978) / Liz–Röst (2010) negatif Schwarzian türevli 1B S-haritası literatürüyle doğrudan çakışma riski taşır. Yalnız tüm düzeltmeler, literatür konumlandırması, `V > 0` tek-sabit-nokta karşı örneği + monoton `F^2` tam ölçütü ve 6-çekirdekli Lean kapısı tamamlandıktan sonra **unrolled/ayrık-zamanlı bölücü normalizasyon katmanlarının sürekli-zamanlı ORGaNICs'ten yapısal farkına** odaklanan kısa bir hesaplamalı sinirbilim/ML notu yeniden değerlendirilebilir.

---

## 2. Bağımsız Bulut Koşularının Denetimi (Python Tam Eşleşme vs. Lean Biçim Engeli)

### 2.1 Bağımsız Python Yeniden Üretimi
- **Çalışma Kaydı:** Bağımsız bulut doğrulama ortamı (4 vCPU, 15 GB RAM), tamamlanma `2026-12-24T21:09:52Z`, süre `14 sn`, `cikis.kod = 0`, `stderr.txt` boş (`0` bayt).
- **Ham Çıktı Karşılaştırması:** `python_repro_stdout.txt` dosyasının tamamı (40 satır) `divnorm_thompson_technical_note.md` Bölüm 4.4'teki ham çıktı bloğuyla programatik olarak karşılaştırıldı ve **40/40 satırda karakteri karakterine tam eşleşme (`0` fark)** doğrulandı:
  - Görev 1 (`p = 1`): `cases=5346, pairs=32076, alg_viol=0, max_alg=0.999999999661, log_viol=0, max_log=0.999999999894`; `p in {0.1, 0.25, 0.5, 0.75, 0.9, 0.99}` için 3.000 vakada `viol=0`, en yüksek oran `0.999999999987`.
  - Görev 2 (kesin tanıklar): `sigma=0, p=1` (`2 <-> 1/2`), `sigma>0, p=2` (`1 <-> 2`, `36 > 32`), `q_L` tek-adım karşı örneği (`110/131 < 9/10 < 10/11`).
  - Görev 3 (kısmi `sigma_i = 0` ikili topoloji sayımı, toplam `16 + 512 + 512 = 1.040` matris): üç dağılım satırı birebir eşleşti.
  - Görev 4 (`0 < p <= 1` 1/2/3-adımlı global hız sınırları ve `x = U` keskinliği): `trials=473, v_rate1=0, v_rate2=0, v_rate3=0`; `p in {0.25, 0.5, 0.75, 1.0}` keskinlik oranları `0.999999968836 .. 0.999999996143`.
  - Görev 5 (`p > 1` Jacobian ve spektral sınamalar): `systems=450, max_fd_err=9.295e-10`; `n=1` altı `p` değerinde `Phi_p` eşik altı boşluğu ve eşik üstü 2-döngü artığı (`<= 4.44e-16`); `n=3` ilkel (`p*qU=294/211 > 1`, `p*rho=6/7 < 1`) ve nilpotent (`p*qU=8/5 > 1`, 3 adımda tam yakınsama) tanıklar.
  - Görev 6 (`n = 2` iki-kararlı havza haritası): `x_sym = 1.456164246136`, `Q2 -> (1,2)` `108/108`, `Q4 -> (2,1)` `108/108`, `Q1 U Q3 -> (1,1)<->(2,2)` `360/360`, `max_err = 3.1086244689504383e-15`.
- **Betik Kapsam Şerhi (Hakem Notu):** `divnorm_thompson_repro.py` satır 110–131'deki `0 < p < 1` daralma testi rastgele `(x, y) in (0, U]^2` çiftlerini değil, yalnızca `x = U` ve `y = U * exp(-1e-4)` orantılı ışın tedirgemesini sınamaktadır (yani yerel keskinliği ölçmektedir). Genel `(x, y)` çiftleri Görev 4'teki 473 tam yörüngede dolaylı olarak sınanmakta ve `divnorm_real_banach.lean` içindeki `dT_contraction_general` teoreminde analitik olarak tam kanıtlanmaktadır; ancak betik açıklaması "3.000 rastgele çift" izlenimi vermeyecek şekilde netleştirilmelidir.

### 2.2 İlk Taslakta Eksik Manifest Nedeniyle Tamamlanamayan Lean Derleme Kaydı
- **Çalışma Kaydı:** Bağımsız bulut doğrulama ortamı, tamamlanma `2026-12-24T21:09:25Z`, süre `17 sn`, `cikis.kod = 1`, çıktı:
  ```text
  kapi 2026-12-24T21:09:10+00:00 (ilk taslak dizininde manifest eksikliği nedeniyle derleme başlamadan durdu)
  toolchain leanprover/lean4:v4.37.0-rc1 mathlib 6ebcce37335bcb6bca64596e5d57bb3035648030
  SIRA.txt yok
  ANA_TEOREMLER.txt yok
  derleme öncesi eksik manifest reddi
  ```
- **Açık Durum Notu:** Bu koşuda Lean derleyicisi ve 6 bağımsız doğrulama çekirdeği (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) **hiç çalışmamıştır**. Neden teorem veya tip hatası değil, ilk taslak dizininde doğrulama kapısının beklediği `SIRA.txt` (derleme sırası) ile `ANA_TEOREMLER.txt` (aksiyom/ihraç denetimi yapılacak teorem adları) manifest dosyalarının bulunmamasıdır.
- **Hakem Değerlendirmesi:** Bu çıktı **kesinlikle bağımsız Lean derleme onayı olarak sunulamaz**. Kaynak kod düzeyinde 3 dosyanın tamamını satır satır okudum; Mathlib API kullanımları (`Real.add_one_le_exp`, `cauchySeq_of_le_geometric`, `Real.hasDerivAt_rpow_const`, `exists_hasDerivAt_eq_slope`, `intermediate_value_Icc`) tutarlıdır ve sıfır `sorry` içerir. Ancak resmi mekanik mühür için 3 `.lean` dosyası `divnorm_thompson_lean/` gibi temiz bir alt klasöre kopyalanıp 3 satırlık `SIRA.txt` ve 26 satırlık `ANA_TEOREMLER.txt` eklenerek 6 çekirdekli bağımsız Lean doğrulayıcısı üzerinden tek temiz koşuyla `6/6 çekirdek KABUL` alınmalıdır.

---

## 3. Matematiksel Denetim: Önce Düzeltilmesi Gereken Olgu Hataları, Eksik Varsayımlar ve Çürütülen Açık Sanı

### 3.1 [OLGU HATASI #1] Bölüm 1 Tablo Satır 3 — Yanlış Öklid Dışbükeyliği İddiası
- **Rapordaki İfade:** `V = V^T, p = 1` satırında sabit nokta denkleminin
  $$\Phi(x) = \frac{1}{2} x^\top V x + \sigma^\top x - \sum_{i=1}^n b_i \ln x_i$$
  *"dışbükey fonksiyonunun tam KKT durağanlık koşulu"* olduğu ileri sürülmektedir.
- **Hata ve Somut Karşı Örnek:** $\mathbb{R}_{>0}^n$ üzerinde $\nabla^2 \Phi(x) = V + \operatorname{diag}(b_1/x_1^2, \dots, b_n/x_n^2)$ olup $\lim_{t\to\infty} \nabla^2 \Phi(t\mathbf{1}) = V$'dir. Dolayısıyla $\Phi(x)$'in $\mathbb{R}_{>0}^n$ üzerinde dışbükey olması için $V = V^\top \ge 0$ (negatif-olmayan simetrik) olması **yetersizdir**; **$V \succeq 0$ (pozitif yarı-kesin / PSD)** olması gerek ve yeterdir. Raporun kendi karşılıklı ketleme matrisi $V = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ simetrik ve negatif-olmayan bir matristir ama özdeğerleri $\{+1, -1\}$ olup belirsizdir; $b=(1,1), x=(2,2)$ noktasında
  $$\nabla^2 \Phi(2,2) = \begin{pmatrix} 1/4 & 1 \\ 1 & 1/4 \end{pmatrix}, \qquad \det \nabla^2 \Phi(2,2) = -\frac{15}{16} < 0$$
  olduğundan $\Phi(x)$ **dışbükey değildir**.
- **Doğru Matematiksel Düzeltme:** Öklid koordinatlarında $\Phi(x)$ yalnızca $V \succeq 0$ altında dışbükeydir; **buna karşılık Thompson / log-koni koordinatlarında** ($u_i = \ln x_i \in \mathbb{R}^n$, Marshall & Olkin 1968 üstel dönüşümü)
  $$\Psi(u) := \Phi(e^u) = \frac{1}{2}\sum_{i,j=1}^n V_{ij} e^{u_i + u_j} + \sum_{i=1}^n \sigma_i e^{u_i} - \sum_{i=1}^n b_i u_i$$
  fonksiyonu **$V \succeq 0$ şartı aranmaksızın her $V = V^\top \ge 0$ ve $\sigma > 0$ için $\mathbb{R}^n$ üzerinde kesin dışbükeydir (jeodezik / log-dışbükey)**. Ayrıca sabit noktada $D_{x^*} \nabla^2 \Phi(x^*) D_{x^*} = \operatorname{diag}(\sigma_i x^*_i) + \frac{1}{2}\sum_{i,j} V_{ij} x^*_i x^*_j (e_i + e_j)(e_i + e_j)^\top \succ 0$ olduğundan durağan nokta Öklid uzayında da kesin yerel minimumdur.

### 3.2 [OLGU / VARSAYIM HATASI #2] Bölüm 2D.1 — Perron–Frobenius İfadesi ve Ayrık vs. Sürekli Zaman Farkı
- **Eksik İndirgenemezlik ve `h = 2` Koşulu:** Raporda *"$A^*$ çift-periyotlu ilkel-olmayan ise $\lambda = -1$ ile $\lambda = +1$ eşzamanlı birim çembere değer"* denmektedir. Frobenius teoremine göre birim çemberdeki özdeğer kümesinin tam olarak $\{\pm 1\}$ olması için $A^*$'ın **indirgenemez (irreducible)** ve **imprimitivite periyodunun tam $h = 2$** (iki-parçalı çizge) olması gerekir. Eğer $A^*$ indirgenemez ve çift periyodu $h = 2m \ge 4$ ise (ör. $n=4$ yönlü döngü, $h=4$), $p\rho(A^*)=1$ anında birim çembere yalnızca $\pm 1$ değil **tüm $-e^{2\pi i r / h}$ kökleri** (ör. $h=4$ için $\{\pm 1, \pm i\}$) aynı anda değer. İndirgenebilir $A^*$ matrislerinde ise spektral yarıçapı gerçekleştiren kuvvetli bağlı bileşenin (SCC) periyodu geçerlidir.
- **Sinirbilim Yorumu İçin Kritik Ayrım (Ayrık Zaman vs. Sürekli Zaman):** Sürekli zamanlı $\tau \dot{x} = -x + F(x)$ (veya ORGaNICs) dinamiğinde sabit nokta Jacobian'ı $-I + DF(x^*)$ olduğundan özdeğerler $-1 - p\mu_k$ biçimindedir. İlkel $A^*$'ın pozitif Perron özdeğeri $\mu_1 = +\rho(A^*) > 0$, sürekli zamanda $-1 - p\rho(A^*) < -1 < 0$ vererek **hiçbir zaman kararsızlık üretmez**! Dolayısıyla $p\rho(A^*) = 1 \implies \lambda = -1$ periyot-ikileme çatallanması **yalnızca senkron ayrık-zaman iterasyonuna** (veya büyük adım boylu ileri-Euler ayrıklaştırmasına) özgüdür; sürekli-zamanlı kortikal devreyle ortak olan fiziksel çatallanma yalnızca negatif gerçel $\mu = -1/p \implies \lambda = +1$ (`-1 - p\mu = 0`, uzamsal simetri-kıran / winner-take-all) ve $\operatorname{Re}(-p\mu) > 1$ (karmaşık döngüsel Hopf) rejimleridir. Bu ayrım rapora açıkça eklenmelidir.

### 3.3 [TANIM–LEAN KAPSAM AYRIMI #1] Bölüm 2 Başlığı ("Tümü Lean 4'te Kanıtlı") Altındaki Kanıtlanmamış Halkalar
1. **Gerçel vs. Karmaşık Özdeğerler:** `divnorm_p_gt_1_spectral.lean` içindeki `similarity_eigenvalue_iff`, `witness_n3_qU_not_necessary` ve `witness_n2_local_not_global` yalnızca **gerçel** özdeğer ve özvektörler (`μ : ℝ`, `v : Fin n → ℝ`) üzerinde tanımlıdır; genel asimetrik $A^* \ge 0$ için karmaşık spektrum $\operatorname{spec}_{\mathbb{C}}(DF(x^*))$ ve Perron–Frobenius teoremi Lean'de kanıtlanmamıştır. (`n=3` $J_3$ simetrik ve `n=2` $ 2\times 2$ izi sıfır pozitif çarpımlı olduğundan o iki özel tanığın karmaşık özdeğerleri zaten gerçeldir, fakat genel teorem başlığı buna göre daraltılmalıdır.)
2. **Yerel Asimptotik Kararlılık ve 4-Çeyrek Havza Haritası:** `witness_n2_local_not_global` teoremi Lean'de $(1,2)$ ve $(2,1)$ sabit noktalarının **yerel çekiciliğini** ($\rho(DF(x^*)) < 1 \implies$ açık komşulukta yakınsama) ve **4-çeyrek havza ayrımını** kanıtlamaz; `hno_glob` kanıtı yalnızca $x_0=(1,2)$ ve $x_0=(2,1)$ sabit dizilerinin farklı limitlere gitmesinden ibarettir (sabit noktalar kararsız eyer olsaydı da aynı Lean kanıtı geçerdi). 4-çeyrek havza yapısı $F^2(x_1,x_2)=(f^2(x_1), f^2(x_2))$ ayrışmasından analitik olarak doğrudur ve 576 noktalı Python ızgarasında doğrulanmıştır, ancak "Lean 4'te kanıtlı" başlığı dışına ayrılmalıdır.

### 3.4 [TANIM–LEAN KAPSAM AYRIMI #2] `divnorm_thompson_core.lean` İnce Ayrıntıları
- `witness_sigma0_period2`, `witness_p2_bifurcation_and_wta` ve `witness_qL_fails_on_LU` doğrudan `Nat` çarpım eşitsizlikleridir (`by decide`); `DivNormSys.F` tanımına bağlanmamıştır.
- `duality_n1_n2` herhangi bir `f : K → K` fonksiyonu için genel `f(x_2)=x_1 ∧ f(x_1)=x_2 ↔ f(f(x_1))=x_1 ∧ f(x_1)=x_2` mantıksal denkliğidir; 2-boyutlu `DivNormSys` örneklemesine bağlanmamıştır.
- `partial_sigma_n3_bits78_contraction` yalnızca $\frac{1}{\frac{1}{1+x_2}+\frac{1}{1+x_2}} = \frac{1+x_2}{1+1}$ cebirsel adımını kanıtlar; ağırlık değişince kaçış doğduğunu veya limitin $ 1$ olduğunu Lean içinde kurmaz.
- `kmax` tanımındaki `classical` yüzünden `ratio_contraction_general` ve `fixed_point_unique` `Classical.choice` aksiyomuna dayanır (seçim aksiyomsuz saf-Init kanıt standardından farklıdır).

### 3.5 [KRİTİK YÖN DÜZELTMESİ] Bölüm 6 Açık Soru #1'in Kesin Rasyonel Çürütülmesi ve Tam Global Ölçüt
İlk taslak Bölüm 6'da bir sonraki çalışmanın ilk açık hedefi olarak şu soruyu önermiştir:
> *"(1) İlkel ($V > 0$) matrislerde $n \ge 2, p > 1$ için yerel spektral koşulun ($p \cdot \rho(A^*) < 1$) tek sabit nokta altında global yakınsamayı garanti edip etmediği."*

**Hakemlik denetimimizde bu sanı kesin rasyonel aritmetik ve tam Sturm kök sayımıyla ÇÜRÜTÜLMÜŞTÜR (bu sanı üzerinde daha fazla ispat denemesi yapılmamalıdır):**
- **Kesin Rasyonel Karşı Örnek ($n = 2, p = 2, V > 0$ kesin pozitif / ilkel):**
  $$\sigma = (1, 1), \qquad V = \begin{pmatrix} 1/50 & 2/5 \\ 8 & 16/25 \end{pmatrix} > 0, \qquad b = \left(\frac{23}{8},\; \frac{319}{25}\right).$$
- **Tüm $\mathbb{R}_{>0}^2$ Üzerinde Tek Sabit Nokta:** $x^* = \left(\frac{5}{2}, \frac{1}{4}\right)$ kesin sabit noktadır:
  $$F_1\!\left(\frac{5}{2}, \frac{1}{4}\right) = \frac{23/8}{1 + \frac{25}{200} + \frac{2}{80}} = \frac{23/8}{23/20} = \frac{5}{2}, \qquad F_2\!\left(\frac{5}{2}, \frac{1}{4}\right) = \frac{319/25}{1 + 50 + \frac{1}{25}} = \frac{319/25}{1276/25} = \frac{1}{4}.$$
  Birinci sabit nokta denkleminden $x_2^2 = \frac{23/8 - x_1 - x_1^3/50}{(2/5)x_1}$ ikinci denkleme yerleştirilerek elde edilen 9. dereceden kesin kesirli tek-değişkenli polinomun Cauchy üst kök sınırına kadar tüm $(0, \infty)$ üzerindeki **tam Sturm işaret-değişimi kök sayısı = 1**'dir; yani $\mathbb{R}_{>0}^2$'de başka hiçbir pozitif sabit nokta yoktur.
- **Güçlü Yerel Spektral Kararlılık ($p \cdot \rho(A^*(x^*)) < 1$):**
  $$A^*(x^*) = \begin{pmatrix} 5/46 & 1/46 \\ 625/638 & 1/1276 \end{pmatrix} > 0, \qquad 2 \cdot \rho(A^*(x^*)) \approx 0.42065401 < 1.$$
- **Global Yakınsamanın Çöküşü (Kesin Rasyonel Tuzak Kutusu + 2-Döngü):** $x^* = (5/2, 1/4)$ noktasından tamamen ayrık kompakt kutu $B_- := \left[\frac{1}{25}, \frac{1}{20}\right] \times \left[\frac{1}{15}, \frac{1}{10}\right]$ uçlarında sıra-koruyan $F^2 = F \circ F$ operatörü kesin kesirli aritmetikle
  $$u = \left(\frac{1}{25}, \frac{1}{15}\right) < F^2(u) \approx (0.044712, 0.075996), \qquad F^2(v) \approx (0.045647, 0.077098) < v = \left(\frac{1}{20}, \frac{1}{10}\right)$$
  eşitsizliklerini sağlar. Dolayısıyla $F^2(B_-) \subset \operatorname{int}(B_-)$ olup her $x_0 \in B_-$ için çift adımlar $F^{2k}(x_0) \in B_-$ içinde hapsolur ve tek sabit nokta $x^*$'a **asla yakınsayamaz**; sistem $x_- \approx (0.045089, 0.076422) \longleftrightarrow x_+ \approx (2.868183, 12.509778)$ kararlı 2-döngüsüne gider.
- **Doğru Genel Global Yakınsama Karakterizasyonu (Monoton $F^2$ Sandviçi):** Her $p > 0, \sigma > 0, V \ge 0$ için $F$ antiton olduğundan $F^2$ operatörü $[L, U]$ üzerinde sıra-koruyandır ve $L \le F^2(L) \le \dots \le x_- \le x_+ \le \dots \le F^2(U) \le U$ zinciriyle her $x_0 \in \mathbb{R}_{>0}^n$ yörüngesini $F^{2k}(L) \le F^{2k+2}(x_0) \le F^{2k}(U)$ aralığına sıkıştırır. Dolayısıyla **global yakınsama için tam gerek ve yeter koşul $x_- = x_+$, yani tek uç yörüngenin $\lim_{k\to\infty} (F^{2k}(U) - F^{2k+1}(U)) = 0$ sağlamasıdır.**

---

## 4. Literatür ve Özgünlük Değerlendirmesi

| Katman | Mevcut Literatürde Bilinen Karşılık (Raporda Eksik Atıflar) | Bu Çalışmanın Gerçek Katkısı / Ayrımı |
| :--- | :--- | :--- |
| **`0 < p <= 1` Thompson daralması (`p * q_{W,p}`)** | $F = I_b \circ T_\sigma \circ L_V \circ P_p$ ayrışımında $I_b(u)=b\oslash u$ bir $d_T$-izometrisi, $P_p(x)=x^p$ bir $p$-ölçeklemesi, $L_V(z)=Vz$ genişletmeyen koni operatörüdür (Lemmens & Nussbaum 2012, *Nonlinear Perron–Frobenius Theory*, Cor. 2.1.5 / Lem. 2.1.7). Katı daralmayı üreten $T_\sigma(s)=\sigma+s$ pozitif vektör ötelemesinin sıra aralıkları üzerinde $d_T$-daraltıcılığı ve $d_T$-Lipschitz (sıra-koruyan veya sıra-tersleyen) operatörlerle bileşimi **Nussbaum (1994, Lemma 3.9)**, **Lawson & Lim** ve **Herzog & Kunstmann (2017, *Numer. Funct. Anal. Optim.* 38(8):1008–1013, Thm. 2–3)** tarafından kurulmuştur; kablosuz güç kontrolünde **standart girişim fonksiyonları** (Yates 1995; Krause 2001) yakın çerçevedir. | Genel koni teoremini Carandini–Heeger operatörüne açık üst kutu dizisiyle ($U \to [L,U] \to [L, F(L)]$) somutlaştırıp **1/2/3-adımlı kapalı hız sınırlarını** (`q_U` vs iyileştirilmiş `q_{F(L)}`), `q_L`'nin `[L,U]` üzerinde tek adımda yetmediğini ve **$x=U$'da kalkülüssüz çift-taraflı keskinlik sandviçini** Lean 4'te sıfır `sorry` ile sertifikalaması. |
| **Sinkhorn ve varyasyonel bağlantı (`p = 1`)** | $\sigma=0, p=1$ sabit nokta operatörü $T(x)=b\oslash(Vx)$ **Brualdi, Parter & Schneider (1966)** ve **Sinkhorn–Knopp (1967)** simetrik ölçeklemesidir; logaritmik bariyer potansiyeli ($x=e^u$ altında dışbükey) **Marshall & Olkin (1968, *Numer. Math.* 12:83–90)** klasik sonucudur (derleme: Idel 2016, `arXiv:1609.06349`). | $\sigma > 0$ yarı-doygunluk terimini $(n+1)\times(n+1)$ blok üst-üçgensel sınır-sabitli $(x,1)$ dilimi olarak yorumlayıp standart çift-stokastik Sinkhorn'daki ilkellik/pozitiflik önşartının neden kalktığını ($V=0$, indirgenebilir veya döngüsel $V \ge 0$ dahil) açıkça göstermesi. |
| **`n = 1, p > 1` global 2-döngü IFF + teklik ve `n = 2` iki-kararlılık** | $F_i(x) = b_i / (\sigma_i + \sum_j V_{ij} x_j^p)$ sentetik biyolojide **Hill-tipi karşılıklı baskılama** ağıdır; $n=2, V=[[0,1],[1,0]]$ simetrik **genetik toggle switch** olup (`Gardner, Cantor & Collins 2000, Nature 403:339–342`; `Cherry & Adler 2000, J. Theor. Biol. 203:117–133`) çift-kararlılık eşiği klasik nullcline teğetliğidir. 1B azalan $f(x)=b/(\sigma+vx^p)$ ($p>1$) haritasının **Schwarzian türevi tüm $x>0$'da kesin negatiftir** ($ 2x^2(1+x^p)^2(Sf)(x) = -(p^2-1) - 2(p^2+2p-1)x^p - (p^2+4p-1)x^{2p} < 0$); **Singer (1978)** ve **Liz & Röst (2010, *Nonlinear Anal. RWA* 11:1422–1430, Theorem 1)** uyarınca negatif Schwarzian S-haritalarında $|f'(x^*)|\le 1$ ise global yakınsama, $|f'(x^*)|>1$ ise **tek ve global çekici 2-döngü** ikiliği genel olarak bilinmektedir. | Schwarzian türevine başvurmadan (Mathlib'de S-haritası kütüphanesi bulunmadığı halde) $x_2/x_1 = e^{2w}$ üzerinden $\Phi_p(w) = \frac{\sinh w (\sinh(pw))^p}{(\sinh((p-1)w))^{p+1}}$ kapalı oran fonksiyonunun kesin artanlığıyla **yapıcı (constructive) 2-döngü parametrizasyonu** kurması ve tüm gerçel $p > 1$ için Lean 4'te eksiksiz kanıtlaması. |
| **Sinirbilim / RNN kararlılığı (`ORGaNICs` / `SSN`)** | **Rawat, Heeger & Martiniani (NeurIPS 2024, *Adv. Neural Inf. Process. Syst.* 2024:14712–14750)** ve **Morone, Rawat, Heeger & Martiniani (2025, `bioRxiv 2025.05.16.654567`)** sürekli-zamanlı ORGaNICs devrelerinde Lyapunov dolaylı yöntemiyle yerel kararlılığı ($W_r = I$, 2B veya tedirgemeli GOE); **Rubin, Van Hooser & Miller (2015, *Neuron*)** sürekli-zamanlı SSN ağlarını inceler. | **Ayrık-zamanlı (unrolled) Carandini–Heeger bölücü normalizasyon iterasyonunun** Thompson metriğiyle `0 < p <= 1` koşulsuz global daralma rejimini ve `p > 1` ayrık-zaman periyot-ikileme vs. uzamsal WTA rejimlerini tek çatıda toplaması. |

---

## 5. Yayın ve Yazılım Modülü İçin Somut Hakem Yönlendirmesi

### 5.1 Bağımsız Dergi / Ön-Baskı Makalesi: **`ŞU AŞAMADA DURDUR / ERTELE` (Hak Edilmedi)**
1. **Gerekçe:** Eser bu haliyle saf matematik veya genel dinamik sistemler makalesi olarak sunulursa, Herzog–Kunstmann (2017) / Lawson–Lim koni öteleme teoremleri, Marshall–Olkin (1968) bariyer ölçeklemesi ve Singer (1978) / Liz–Röst (2010) negatif Schwarzian 1B ikiliği karşısında özgünlük itirazıyla karşılaşacaktır.
2. **Yeniden Açma Kapısı (Ancak Şu 4 Şart Tamamlanırsa Kısa `q-bio.NC` / `cs.LG` Notu Olabilir):**
   - Bölüm 3.1–3.5'teki tüm olgu/kapsam düzeltmeleri ve eksik literatür atıfları (`Herzog & Kunstmann 2017`, `Marshall & Olkin 1968`, `Gardner vd. 2000`, `Cherry & Adler 2000`, `Liz & Röst 2010`) metne işlenmeli;
   - Sürekli-zamanlı ORGaNICs (`Rawat vd. 2024`, `Morone vd. 2025`) ile ayrık-zamanlı unrolled DN katmanları arasındaki **periyot-ikileme (`lambda = -1`) ayrımı** ana motivasyon yapılmalı;
   - Bu hakemlikte bulunan **`V > 0` + tek sabit nokta + `p * rho(A*) < 1` altında 2-döngü karşı örneği** ile **monoton `F^2` uç-yörünge tam global yakınsama ölçütü** eklenmeli;
   - Üç Lean dosyası `SIRA.txt` ve `ANA_TEOREMLER.txt` ile 6-çekirdekli bağımsız Lean doğrulayıcısından `6/6 çekirdek KABUL` almalı.

### 5.2 Kararlılık Denetleyici Yazılım Modülü: **`KOŞULLU HAK EDİLDİ` (Düzeltilmiş Şartnameyle)**
Derin öğrenme ve hesaplamalı sinirbilimde ayrık-zamanlı (unrolled) bölücü normalizasyon katmanlarının verilen `(b, sigma, V, p)` parametrelerinde tek sabit noktaya mı yakınsadığını yoksa 2-döngü/çoklu-kararlılığa mı düştüğünü sertifikalayan küçük, sıfır-bağımlılıklı bir Python modülü **gerçek bir mühendislik değerine sahiptir**; ancak ilk taslakta önerilen ham 3-sayılı (`p*q_U`, `p*q_L`, `p*rho(A*)`) tasarım doğrudan uygulanırsa **yanlış global kararlılık onayı** üretir. Bu modül yalnızca aşağıdaki düzeltilmiş şartnameyle uygulanmalıdır:

1. **Katman 1 — Analitik Global Daralma Sertifikası (`O(n^2)` veya `O(nnz(V))`):**
   - `sigma > 0` ve `p * q_{F(L), p} < 1` (tüm `0 < p <= 1` için otomatik, ayrıca `p > 1` ve zayıf yanal ketleme için de geçerli!) sağlandığında kesin Thompson daralma katsayısını ve hedef `eps` için üst adım sınırını döndür (`GLOBAL_CONTRACTIVE_CERTIFIED`).
2. **Katman 2 — Monoton `F^2` Uç-Yörünge Sandviç Sertifikası (Adım Başına `O(n^2)`, Tüm `p > 0` İçin Tam Global Ölçüt):**
   - `p * q_{F(L), p} >= 1` olduğunda `u^{(0)} = L`, `v^{(0)} = U` başlatıp `u^{(k+1)} = F^2(u^{(k)})`, `v^{(k+1)} = F^2(v^{(k)})` yürüt. `d_T(u^{(k)}, v^{(k)}) <= tol` kapanırsa tüm `x_0 > 0` yörüngelerinin `[u^{(k)}, v^{(k)}]` kutusuna girdiği kesin sıra-koruyanlıkla garanti edilir (`GLOBAL_SANDWICH_CONVERGED`); `u^{(k)}` ve `v^{(k)}` ayrı sabit noktalara oturursa `{x_-, x_+}` **somut 2-döngü / çoklu-çekici tanığı** olarak döndürülür (`NONGLOBAL_PERIOD2_BRACKET`).
3. **Katman 3 — Yerel Spektral Yarıçap (`LOCAL_ONLY`, Asla Global Etiketlenmez):**
   - Bulunan bir sabit nokta `x*` çevresinde `p * rho(A*(x*))` değerini dış `numpy` gerektirmeyen `O(n^2)`/adım **Collatz–Wielandt alt/üst oran sınırlarıyla** (`min_i ((A* + delta I) w)_i / w_i <= rho + delta <= max_i ((A* + delta I) w)_i / w_i`) hesapla ve açıkça `LOCAL_ASYMPTOTIC_ONLY` (Bölüm 3.5'teki `V > 0` karşı örneği uyarınca global garanti vermez) olarak raporla.
