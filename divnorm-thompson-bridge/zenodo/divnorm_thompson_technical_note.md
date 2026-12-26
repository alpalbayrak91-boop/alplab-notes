# Bölücü Normalizasyon–Thompson Köprüsü: Daralma Yasaları, $p > 1$ Çatallanma Karşı Örnekleri ve Biçimsel Doğrulama

**Duyusal Sinirbilim (Carandini–Heeger Yinelemeli Bölücü Normalizasyon) $\longleftrightarrow$ Koni Metrik Geometrisi (Thompson Parça Metriği ve Sınır-Sabitli Sinkhorn Ölçeklemesi)**

- **Yazar:** Alp Albayrak (Bağımsız Araştırmacı, İstanbul, Türkiye; ORCID: `0009-0008-9737-4477`)
- **Sürüm ve Tarih:** v1.0.0 · 25 Aralık 2026 (bağımsız hakemlik düzeltmeleri işlenmiş nihai metin)
- **Lisans:** CC-BY-4.0 (`LICENSE`)
- **Arşiv Bileşenleri:**
  1. `divnorm_thompson_core.lean` (795 satır, 12 teorem, saf Lean 4 Core, 0 Mathlib)
  2. `divnorm_real_banach.lean` (661 satır, 5 teorem, `Mathlib.Analysis.SpecialFunctions.Pow.Real`)
  3. `divnorm_p_gt_1_spectral.lean` (1163 satır, 9 teorem, `Pow.Deriv` + `Trigonometric.Deriv`)
  4. `SIRA.txt` ve `ANA_TEOREMLER.txt` (3 dosya derleme sırası, 26 ana teorem)
  5. `lean_gate_stdout.txt` (6 bağımsız Lean 4 çekirdeği doğrulama çıktısı; toolchain `leanprover/lean4:v4.37.0-rc1`, aksiyomlar yalnızca `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`)
  6. `divnorm_thompson_repro.py` ve `python_repro_stdout.txt` (saf Python standart kütüphanesiyle 6 görevli yeniden üretim betiği, 40/40 satır tam eşleşme)
  7. `independent_review_report.md` (revizyon öncesi ilk taslak üzerine yapılmış bağımsız matematiksel hakemlik raporu)

## 1. Bağlantı Gerçek mi, Benzetme mi? (Tanımlara Dayalı Yapısal Köprü)

Duyusal sinirbilimde Carandini–Heeger (Heeger 1992; Carandini & Heeger 2012) yinelemeli bölücü normalizasyon operatörü açık pozitif koni $\mathbb{R}_{>0}^n$ (veya herhangi bir doğrusal sıralı cisim $K$) üzerinde
$$F_i(x) = \frac{b_i}{\sigma_i + \sum_{j=1}^n V_{ij} x_j^p}, \qquad b_i > 0,\; \sigma_i \ge 0,\; V_{ij} \ge 0,\; p > 0$$
biçimindedir. Burada $b_i$ ileri-beslemeli uyarıcı sürüşü, $\sigma_i$ yarı-doygunluk (semi-saturation) sabitini, $V_{ij}$ yanal bölücü baskılama matrisini, $p$ kontrast-enerji üssünü (biyolojide tipik $p \approx 2$) gösterir.

Bu operatörün **Koni Metrik Geometrisi** (Thompson parça metriği $d_T(x,y)=\max_i |\ln(x_i/y_i)|$, antiton/sıra-tersleyen koni operatörleri) ve **Matris Ölçeklemesi** (Brualdi–Parter–Schneider 1966; Sinkhorn–Knopp 1967) ile bağlantısı benzetme değil, üç katmanlı kesin cebirsel özdeşliktir:

| Rejim | Kesin Matematiksel Özdeşlik | Standart Dengeli Sinkhorn'dan Farkı |
| :--- | :--- | :--- |
| $\sigma = 0,\; p = 1$ | **Tam özdeşlik:** $F_i(x) = b_i / (Vx)_i$ doğrudan simetrik/iki-parçalı Sinkhorn–Knopp ölçekleme adımıdır ($D_x V D_y \mathbf{1} = b$). | Ters $ 1$-homojendir; $d_T$'de yalnızca genişletmez ($q=1$), kesin daralma için $V$ üzerinde pozitiflik/ilkel destek (Birkhoff) gerekir. |
| $\sigma > 0,\; p = 1$ | **Sınır-sabitli (affine-slice) gömülme:** $\tilde{x}=(x,1) \in \mathbb{R}_{>0}^{n+1}$, $\tilde{V}=\begin{pmatrix} V & \sigma \\ 0^\top & 1 \end{pmatrix}$, $\tilde{b}=\begin{pmatrix} b \\ 1 \end{pmatrix}$ için $\tilde{F}(x,1) = \tilde{b}\oslash(\tilde{V}\tilde{x}) = (F(x),1)$. | $\tilde{V}$ blok üst-üçgenseldir (simetrik/çift-stokastik değildir); homojenlik kırılır ama bunun karşılığında **herhangi bir $V \ge 0$ için** (indirgenebilir, döngüsel, $V=0$ veya keyfi spektral yarıçaplı) koşulsuz katı Thompson daralması doğar. |
| Varyasyonel ($V=V^\top \ge 0,\; \sigma > 0,\; p=1$) | Sabit nokta $x_i(\sigma_i + (Vx)_i)=b_i$, $\Phi(x) = \frac{1}{2}x^\top V x + \sigma^\top x - \sum_{i=1}^n b_i \ln x_i$ potansiyelinin durağanlık koşuludur. **Öklid koordinatlarında** $\nabla^2 \Phi(x) = V + \operatorname{diag}(b_i/x_i^2)$ yalnızca **$V \succeq 0$ (PSD)** altında $\mathbb{R}_{>0}^n$ üzerinde dışbükeydir (karşı örnek: $V=\begin{pmatrix}0&1\\1&0\end{pmatrix}$, $b=(1,1)$, $x=(2,2)$ için $\det \nabla^2\Phi(2,2) = -15/16 < 0$). **Buna karşılık log-koni / Thompson koordinatlarında** ($u_i = \ln x_i \in \mathbb{R}^n$, Marshall & Olkin 1968) $\Psi(u) := \Phi(e^u) = \frac{1}{2}\sum_{i,j} V_{ij} e^{u_i + u_j} + \sum_i \sigma_i e^{u_i} - \sum_i b_i u_i$ fonksiyonu **$V \succeq 0$ şartı aranmaksızın her $V = V^\top \ge 0$ ve $\sigma > 0$ için $\mathbb{R}^n$ üzerinde kesin dışbükeydir (log-dışbükey)**. Ayrıca sabit noktada $D_{x^*} \nabla^2 \Phi(x^*) D_{x^*} = \operatorname{diag}(\sigma_i x^*_i) + \frac{1}{2}\sum_{i,j} V_{ij} x^*_i x^*_j (e_i+e_j)(e_i+e_j)^\top \succ 0$ olduğundan $x^*$ Öklid uzayında da kesin yerel minimumdur. | Chizat vd. (2018) çarpımsal KL-gevşetmeli dengesiz OT'sinden farklı olarak **toplamsal $\sigma$-düzenlileştirmeli** ters koni problemidir; dışbükeylik Öklid uzayında değil, doğal Thompson log-koordinatlarında koşulsuz sağlanır. |

---

## 2. Ana Teoremler (Lean 4 Çekirdeği ve Analitik/Sayısal Kapsam Ayrımı)

Aşağıdaki 26 ana teorem üç Lean 4 dosyasında (0 `sorryAx`, 6 bağımsız çekirdekten geçmiştir) mekanik olarak doğrulanmıştır. Her alt bölümde Lean 4'te kanıtlanan tam ifade ile analitik/sayısal olarak eklenen kapsam (karmaşık spektrum, Perron–Frobenius, yerel çekicilik komşuluğu ve 4-çeyrek havza ayrımı) birbirinden açıkça ayrılmıştır.

### 2A. Saf Cebirsel Çekirdek (`divnorm_thompson_core.lean`, her `OrdField K`, 0 Mathlib)

#### Teorem 1 — Antitonluk, 2-Adımlı Tuzak Kutusu ve Kutu Değişmezliği (her $p \ge 1, \sigma_i > 0$)
$U_i := b_i / \sigma_i > 0$ ve $L := F(U)$ olsun.
1. **Antitonluk (`DivNormSys.F_antitone`):** $ 0 < x \le y \implies 0 < F(y) \le F(x)$.
2. **Evrensel üst sınır (`DivNormSys.F_le_U`):** $\forall x > 0,\; F(x) \le U$.
3. **2-adımlı tuzak kutusu (`DivNormSys.two_step_trapping`):** $\forall x > 0,\; L \le F(F(x)) \le U$.
4. **Kutu değişmezliği (`DivNormSys.box_invariant`):** $L \le x \le U \implies L \le F(x) \le F(L) \le U$.

#### Teorem 2A — Logaritmasız Cebirsel Thompson-Oranı Daralması ve Teklik ($p = 1, \sigma_i > 0$)
Thompson parça metriğinin logaritmasız çarpımsal biçimi `RatioBound α x y` ($ 1 \le \alpha$ ve $\forall i,\; x_i \le \alpha y_i \wedge y_i \le \alpha x_i$; yani $R(x,y) = e^{d_T(x,y)} \le \alpha$) olsun. Herhangi bir üst kutu $W > 0$ için
$$q_W := \max_{1 \le i \le n} \frac{(V W)_i}{\sigma_i + (V W)_i} < 1.$$
- **Birleşik Daralma (`DivNormSys.ratio_contraction_general`):** $p=1$ ve $ 0 < x, y \le W$ için $R(F(x), F(y)) - 1 \le q_W \cdot (R(x,y) - 1)$.
- **Koşulsuz Sabit Nokta Tekliği (`DivNormSys.fixed_point_unique`):** Herhangi bir $V \ge 0$ için $F(x)=x$ ve $F(y)=y$ ($x, y > 0$) ise $x = y$.
- **Sınır Keskinliği (`witness_qL_fails_on_LU`):** $n=1, p=1, b=10, \sigma=1, v=1$, $x=10, y=9 \in [L, U]$: $q_L = 110/131 < 9/10 < 10/11 = q_U$.

**Lean 4 Kapsam Şerhi (`divnorm_thompson_core.lean`):**
- `kmax` tanımında `classical` kullanıldığı için `DivNormSys.ratio_contraction_general` ve `DivNormSys.fixed_point_unique` aksiyom dökümünde `[propext, Classical.choice, Quot.sound]` taşır (tamamen choice-free Pure-Init değildir).
- `witness_sigma0_period2`, `witness_p2_bifurcation_and_wta` ve `witness_qL_fails_on_LU` doğrudan `Nat` çarpım eşitsizliklerinin `by decide` tanıklarıdır; `DivNormSys.F` tanımına bağlı sembolik teoremler değildir.
- `duality_n1_n2` herhangi bir soyut `f : K → K` için `(f x₂ = x₁ ∧ f x₁ = x₂) ↔ (f (f x₁) = x₁ ∧ f x₁ = x₂)` mantıksal denkliğini kanıtlar; 2-boyutlu somut `DivNormSys` örneklemesine bağlanmamıştır.
- `partial_sigma_n3_bits78_contraction` yalnızca $\frac{1}{\frac{1}{1+x_2} + \frac{1}{1+x_2}} = \frac{1+x_2}{1+1}$ cebirsel adımını kanıtlar; ağırlık değişiminde kaçışın doğması ve limitin $ 1$ olması bu Lean lemmasının dışındadır.

---

### 2B. $\mathbb{R}$ Üzerinde Tam Varlık, Global Yakınsama, $ 0 < p \le 1$ Genellemesi ve Analitik Keskinlik (`divnorm_real_banach.lean`)

Herhangi bir üst kutu $W \in \mathbb{R}_{>0}^n$ için $S_i(W) := \sum_{j=1}^n V_{ij} W_j^p$ ve $q_{W, p} := \max_{1 \le i \le n} \frac{S_i(W)}{\sigma_i + S_i(W)} < 1$.

- **Birleşik Thompson Daralması (`dT_contraction_general`, `p_eq_one_recovers_qW`):** Tüm $ 0 < p \le 1$, $b > 0, \sigma > 0, V \ge 0$ için $ 0 < x, y \le W \implies d_T(F(x), F(y)) \le (p \cdot q_{W, p})\, d_T(x, y)$ ve $p=1$'de $p \cdot q_{W,1} = q_W$.
- **Tek Sabit Nokta, Global Yakınsama ve 1/2/3-Adımlı Hız Sınırları (`exists_fixed_point_in_box`, `exists_unique_fixed_point_and_global_convergence`):** $L \le x^* \le F(L) \le U$ içinde benzersiz $x^*$ vardır; her $x_0 > 0$ için $d_T(F^k(x_0), x^*) \le (p q_{U,p})^{k-1} d_T(F(x_0), x^*)$ ($k \ge 1$), $\le (p q_{U,p})^{k-2} d_T(L, U)$ ($k \ge 2$) ve $\le (p q_{F(L),p})^{k-3} d_T(L, F(L))$ ($k \ge 3$).
- **$x = U$'da Analitik Keskinlik (`sharpness_at_U`):** $n=1$, $y(\varepsilon) = U e^{-\varepsilon}$ için her $\varepsilon > 0$'da $\frac{p q}{1 + (1 + q) p \varepsilon} \le \frac{\ln F(y(\varepsilon)) - \ln F(U)}{\varepsilon} \le p q$ olup sağ limit tam $p \cdot q_{U, p}$.

---

### 2C. $p = 2$ Çatallanma İkiliği ve Kısmi $\sigma_i = 0$ Sınıflandırması (`divnorm_thompson_core.lean`)

- **$p = 2$ Zamansal–Uzamsal İkilik (`period2_iff_vieta`, `duality_n1_n2`):** $F(x) = \frac{b}{\sigma + v x^2}$ için $(F(x_1)=x_2 \wedge F(x_2)=x_1) \iff (x_1 + x_2 = b/\sigma \wedge x_1 x_2 = \sigma/v)$; kesin eşik $b^2 v > 4 \sigma^3$ (`duality_n1_n2` kapsam şerhi için bkz. §2A).
- **Kısmi $\sigma_i = 0$ (`partial_sigma_n2_linear_escape`, `partial_sigma_n3_bits78_contraction`):** $n=2$ doğrusal kaçış $F^2(x_1, x_2) = (\frac{x_1}{x_1+1}, 1 + x_2)$; $n=3$ `bits=78` ağırlığa duyarlı yakınsama ($n \ge 3$ için saf çizge topolojisi yetersiz).

---

### 2D. $p > 1$ Rejimi: Jacobian Benzerliği, Spektral Sınır, $n = 1$ Global 2-Döngü IFF+Teklik, $n \ge 3$ Tanık ve $n = 2$ Yerel-Global Karşı Örneği (`divnorm_p_gt_1_spectral.lean`)

#### Teorem 2D.1 — Sabit Nokta Jacobian Özdeşliği, Gerçel Spektral Benzerlik ve Perron–Frobenius / Sürekli-Zaman Ayrımı (`jacobian_partial_at_fixed_point`, `similarity_eigenvalue_iff`, `period_doubling_eigenvalue_iff`)
$A^*_{ij} := \frac{V_{ij} (x^*_j)^p}{\sigma_i + S_i(x^*)}$ için $\frac{\partial F_i}{\partial x_j}(x^*) = -p \, x^*_i A^*_{ij} (x^*_j)^{-1}$, yani $DF(x^*) = -p D_{x^*} A^* D_{x^*}^{-1}$.
- **Lean 4'te kanıtlanan kapsam (gerçel spektrum):** Her gerçel $\lambda \in \mathbb{R}$ ve $v \in \mathbb{R}^n \setminus \{0\}$ için $\lambda \in \operatorname{spec}_{\mathbb{R}}(DF(x^*)) \iff -\lambda/p \in \operatorname{spec}_{\mathbb{R}}(A^*)$ ve $\lambda = -1 \in \operatorname{spec}_{\mathbb{R}}(DF(x^*)) \iff 1/p \in \operatorname{spec}_{\mathbb{R}}(A^*)$. (Genel asimetrik $A^* \ge 0$ için karmaşık spektrum $\operatorname{spec}_{\mathbb{C}}(DF(x^*))$ ve Perron–Frobenius teoremi analitik sonuçlardır, Lean 4 dosyasında biçimselleştirilmemiştir.)
- **Perron–Frobenius ve kesin imprimitivite periyodu ($h = 2$) koşulu (analitik):** $A^* \ge 0$ için yerel ayrık-zaman spektral kararlılık sınırı $p \cdot \rho(A^*) = 1$'dir:
  1. $A^*$ **ilkel (primitive)** ise ($h = 1$), $p\rho(A^*) = 1$ anında birim çemberdeki tek özdeğer $\lambda = -1$'dir (saf periyot-ikileme).
  2. Birim çemberdeki özdeğer kümesinin **tam olarak $\{-1, +1\}$** olması için $A^*$'ın **indirgenemez (irreducible)** ve imprimitivite periyodunun **tam $h = 2$** (iki-parçalı çizge, ör. $n = 2$ anti-köşegen) olması gerekir; bu durumda $\lambda = -1$ (periyot-ikileme) ile $\lambda = +1$ (uzamsal simetri-kıran / winner-take-all) eşzamanlı birim çembere değer.
  3. $A^*$ indirgenemez ve çift periyodu $h = 2m \ge 4$ ise (ör. $n = 4$ yönlü döngü, $h = 4$), $p\rho(A^*) = 1$ anında birim çembere yalnız $\pm 1$ değil **tüm $-e^{2\pi i r / h}$ kökleri** (ör. $h=4$ için $\{\pm 1, \pm i\}$) aynı anda değer. İndirgenebilir $A^*$ matrislerinde ise spektral yarıçapı gerçekleştiren kuvvetli bağlı bileşenin (SCC) periyodu geçerlidir.
- **Ayrık Zaman vs. Sürekli Zaman (ORGaNICs) Kararlılık Ayrımı (kritik sinirbilim yorumu):** Sürekli zamanlı $\tau \dot{x} = -x + F(x)$ (veya sürekli-zamanlı ORGaNICs) dinamiğinde sabit nokta Jacobian'ı $-I + DF(x^*)$ olduğundan özdeğerler $-1 - p\mu_k$ biçimindedir. İlkel $A^*$'ın pozitif Perron özdeğeri $\mu_1 = +\rho(A^*) > 0$, sürekli zamanda $-1 - p\rho(A^*) < -1 < 0$ vererek **hiçbir zaman kararsızlık üretmez**. Dolayısıyla $p\rho(A^*) = 1 \implies \lambda = -1$ periyot-ikileme çatallanması **yalnızca senkron ayrık-zaman (unrolled) iterasyonuna** veya büyük adım boylu ileri-Euler ayrıklaştırmasına özgüdür. Sürekli-zamanlı kortikal devrelerle ortak olan fiziksel çatallanmalar ise yalnızca negatif gerçel özdeğer $\mu = -1/p \implies \lambda = +1$ ($-1 - p\mu = 0$, uzamsal simetri-kıran / WTA) ve karmaşık döngüsel Hopf ($\operatorname{Re}(-p\mu) > 1$) rejimleridir.

#### Teorem 2D.2 — $n = 1$ İçin Tüm $p > 1$'de Kapalı Eşik ve $p = 2$'nin Geri Kazanımı (`n1_threshold_iff`, `n1_threshold_p2_recovers`)
$n = 1, b, \sigma, v > 0, p > 1$ için $p \cdot A^* \lesseqgtr 1 \iff b^p v (p - 1)^{p + 1} \lesseqgtr p^p \sigma^{p + 1}$, ve $p = 2$'de $b^2 v = 4 \sigma^3$ birebir geri kazanılır.

#### Teorem 2D.3 — $n = 1$ İçin Gerçek 2-Döngü Varlığı ve Tekliği İçin Tam Global IFF (`n1_period2_global_iff`, `n1_period2_unique`)
Herhangi bir $b, \sigma, v > 0$ ve $p > 1$ için gerçek pozitif 2-döngü ($ 0 < x_1 < x_2$) vardır $\iff b^p v (p - 1)^{p + 1} > p^p \sigma^{p + 1}$ ve eşik üstünde benzersizdir (ispat: Schwarzian türevine başvurmadan $x_2/x_1 = e^{2w}$ üzerinden $\Phi_p(w) = \frac{\sinh w \cdot (\sinh(pw))^p}{(\sinh((p-1)w))^{p+1}}$ oran fonksiyonunun kesin artanlığı).

#### Teorem 2D.4 — $n \ge 3$'te $p \cdot q_{U, p} < 1$ Koşulunun Gerekli Olmadığının En Küçük Tanıkları (`witness_n3_qU_not_necessary`)
- **İlkel ($V > 0$) tanık (Lean 4; $J_3$ simetrik olduğundan karmaşık spektrum zaten gerçeldir):** $n = 3, p = 2, b = (7, 7, 7), \sigma = (4, 4, 4), V = J_3, x^* = (1, 1, 1)$: $p \cdot q_{U, 2} = 294/211 > 1$ ve $p \cdot q_{F(L), 2} \approx 1.220391 > 1$ çöker, oysa $p \cdot \rho(A^*) = 6/7 < 1$.
- **Nilpotent tanık (Python):** $n = 3, p = 2, b = (2, 2, 2), \sigma = (1, 1, 1), V = \text{üst-kaydırma}$: $p \cdot q_{U, 2} = 8/5 > 1$, oysa $p \cdot \rho(A^*) = 0$ ve her $x_0 > 0$'dan 3 adımda kesin sabit nokta.

#### Teorem 2D.5 — $n \ge 2, p > 1$ İçin Yerel Spektral Kararlılık ($p \cdot \rho(A^*) < 1$) Global Yakınsamayı Garanti Etmez (`witness_n2_local_not_global`)
$n = 2$, $p = 2$, $b = (6, 6)$, $\sigma = (2, 2)$, $V = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ sisteminde:
1. **İki ayrı pozitif sabit nokta (Lean 4):** $x^{(1)} = (1, 2)$ ve $x^{(2)} = (2, 1)$ kesin sabit noktalardır ($F(x^{(1)}) = x^{(1)}$, $F(x^{(2)}) = x^{(2)}$).
2. **Kesin $A^*$ matrisleri ve spektral sınır (Lean 4; $ 2 \times 2$ izi sıfır pozitif çarpımlı olduğundan tüm karmaşık özdeğerler gerçeldir):**
   $$A^*_{(1,2)} = \begin{pmatrix} 0 & 2/3 \\ 1/3 & 0 \end{pmatrix}, \qquad A^*_{(2,1)} = \begin{pmatrix} 0 & 1/3 \\ 2/3 & 0 \end{pmatrix}, \qquad \mu^2 = \frac{2}{9} \implies p \cdot \rho(A^*) = \frac{2\sqrt{2}}{3} \approx 0.942809 < 1.$$
3. **Tek global çekici yokluğu (Lean 4 + analitik kapsam ayrımı):** Lean 4'te `witness_n2_local_not_global` (`hno_glob`) doğrudan `¬ ∃ x_glob, ∀ x0 > 0, F^[k](x0) → x_glob` ifadesini $x_0 = (1,2)$ ve $x_0 = (2,1)$ sabit yörüngelerinin farklı limitlere gitmesiyle kanıtlar. Sabit noktaların açık komşulukta yerel asimptotik çekiciliği ($\rho(DF(x^*)) < 1$) ve aşağıdaki tam 4-çeyrekli havza ayrımı Lean 4'te değil, $F^2(x_1, x_2) = (f(f(x_1)), f(f(x_2)))$ ($f(t) = \frac{6}{2+t^2}$) analitik ayrışmasıyla ve 576 noktalı Python ızgarasıyla gösterilmiştir:
4. **Tam 4-çeyrekli başlangıç havzaları ve üçüncü çekici $(1,1) \leftrightarrow (2,2)$ (analitik + Python):** $\mathbb{R}_{>0}^2$, kararsız simetrik sabit nokta $x_{\text{sym}} \approx 1.456164246136$ ($x_{\text{sym}}^3 + 2x_{\text{sym}} = 6$, $p \cdot \rho(A^*_{\text{sym}}) \approx 1.029224 > 1$) üzerinden 4 açık çeyreğe bölünür:
   - $Q_2 = \{x_1 < x_{\text{sym}} < x_2\} \longrightarrow (1, 2)$ (108/108 ızgara noktası, `max_err = 3.11e-15`),
   - $Q_4 = \{x_2 < x_{\text{sym}} < x_1\} \longrightarrow (2, 1)$ (108/108 ızgara noktası, `max_err = 3.11e-15`),
   - $Q_1 \cup Q_3 = \{x_1, x_2 > x_{\text{sym}}\} \cup \{x_1, x_2 < x_{\text{sym}}\} \longrightarrow (1, 1) \leftrightarrow (2, 2)$ yerel kararlı 2-periyotlu döngüsü ($DF^2 = \frac{8}{9} I_2$; 360/360 ızgara noktası, `max_err = 3.11e-15`).

---

## 3. En Küçük Sınama, Keskinlik ve Karşı Örnek Tanıkları

1. **En küçük $\sigma = 0, p = 1$ karşı örneği (`witness_sigma0_period2`, `Nat` `decide`):** $n=1, b=1, \sigma=0, v=1 \implies 2 \leftrightarrow 1/2$.
2. **En küçük $\sigma > 0, p = 2$ çatallanma, çift-kararlılık ve yerel-global karşı örneği (`witness_p2_bifurcation_and_wta`, `witness_n2_local_not_global`):** $b = (6,6), \sigma = (2,2), V = [[0,1],[1,0]], p=2$: $(1,2)$ ve $(2,1)$ sabit noktaları ($p\rho(A^*) = 2\sqrt{2}/3 < 1$), ayrıca $(1,1) \leftrightarrow (2,2)$ yerel kararlı 2-döngü; tek global çekici yok.
3. **En küçük $q_L$ sınır karşı örneği (`witness_qL_fails_on_LU`, `Nat` `decide`):** $n=1, p=1, b=10, \sigma=1, v=1, x=10, y=9$: $q_L = 110/131 < 9/10 < 10/11 = q_U$.
4. **$ 0 < p \le 1$ analitik keskinlik tanığı (`sharpness_at_U`):** $n=1, b=4, \sigma=1, v=1, U=4, y_\varepsilon = 4 e^{-\varepsilon}$ ($\varepsilon = 10^{-7}$): oranlar $ 0.999999969 \dots 0.999999996$.
5. **En küçük $n = 3, p = 2$ ilkel spektral tanık (`witness_n3_qU_not_necessary`):** $b = (7,7,7), \sigma = (4,4,4), V = J_3 \implies p \cdot q_{U,2} = 294/211 > 1$, $p \cdot q_{F(L),2} > 1$, $p \cdot \rho(A^*) = 6/7 < 1$.
6. **Kesin $V > 0$, tek sabit nokta ve $p \cdot \rho(A^*) < 1$ altında global yakınsama çöküşü (bağımsız hakemlik rasyonel karşı örneği, bkz. §6):** $n=2, p=2, \sigma=(1,1), V=\begin{pmatrix}1/50 & 2/5 \\ 8 & 16/25\end{pmatrix} > 0, b=(23/8, 319/25)$: tek sabit nokta $x^*=(5/2, 1/4)$, $ 2\rho(A^*(x^*)) \approx 0.42065401 < 1$, fakat $F^2(B_-) \subset \operatorname{int}(B_-)$ tuzak kutusu içinde kararlı 2-döngü.

---

## 4. Bağımsız Yeniden Üretilebilir Doğrulama Ham Çıktıları

### 4.1 Altı Çekirdekli Bağımsız Lean 4 Doğrulama Özeti (`lean_gate_stdout.txt`)
- **Doğrulanan dosyalar:** `divnorm_thompson_core.lean`, `divnorm_real_banach.lean`, `divnorm_p_gt_1_spectral.lean` (`SIRA.txt` ve `ANA_TEOREMLER.txt` ile 26 ana teorem).
- **Doğrulama çıktısı:** `lean_gate_stdout.txt` (`cikis.kod = 0`, toplam süre `256 sn`, toolchain `leanprover/lean4:v4.37.0-rc1`, mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030`).

```text
== divnorm_thompson_core.lean sha256 6590d40c2032a618a911d142cf80927c813ca80717da5f61113c9c73825e71d7 satir 795
derleme rc=0 sure=3s
== divnorm_real_banach.lean sha256 6a2aac2a3c532266623c85c8e65d6c7afd878a9d7479b88c1f6d9bc409bc9adb satir 661
derleme rc=0 sure=11s
== divnorm_p_gt_1_spectral.lean sha256 30ad95dd6f1d124a0c1d92d5393d20a029df5c5ff5a169a9f2a63d905307535b satir 1163
derleme rc=0 sure=34s
== aksiyom dokumu
== bagimsiz cekirdekler
disa aktarim rc=0 satir=3237866 sure=20s
cekirdek Lean default: KABUL
cekirdek Lean paranoid: KABUL
cekirdek lean4lean: KABUL checked 28158 declarations
cekirdek nanoda: KABUL
cekirdek con-leche: KABUL con-leche: accepted 28161 declarations (--verified)
cekirdek con-ron: KABUL con-ron: accepted 28161 declarations (--verified)
cekirdek aksiyomlari: Uses axioms: propext, Classical.choice, Quot.sound | success
cekirdek suresi 163s
KAPI=GECTI (yalniz mekanik kosullar; ifade denetimi okurun isidir)
```

### 4.2 Aksiyom Dökümü (26 Ana Teorem, 0 `sorryAx`)
```text
'DivNormThompson.DivNormSys.F_antitone' depends on axioms: [propext]
'DivNormThompson.DivNormSys.two_step_trapping' depends on axioms: [propext]
'DivNormThompson.DivNormSys.box_invariant' depends on axioms: [propext]
'DivNormThompson.DivNormSys.ratio_contraction_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormThompson.DivNormSys.fixed_point_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormThompson.period2_iff_vieta' depends on axioms: [propext]
'DivNormThompson.duality_n1_n2' does not depend on any axioms
'DivNormThompson.partial_sigma_n2_linear_escape' depends on axioms: [propext]
'DivNormThompson.partial_sigma_n3_bits78_contraction' depends on axioms: [propext]
'DivNormThompson.witness_sigma0_period2' does not depend on any axioms
'DivNormThompson.witness_p2_bifurcation_and_wta' does not depend on any axioms
'DivNormThompson.witness_qL_fails_on_LU' does not depend on any axioms
'DivNormReal.System.p_eq_one_recovers_qW' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormReal.System.dT_contraction_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormReal.System.exists_fixed_point_in_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormReal.System.exists_unique_fixed_point_and_global_convergence' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormReal.sharpness_at_U' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.jacobian_partial_at_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.similarity_eigenvalue_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.period_doubling_eigenvalue_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.n1_threshold_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.n1_threshold_p2_recovers' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.n1_period2_global_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.n1_period2_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.witness_n3_qU_not_necessary' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.witness_n2_local_not_global' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.3 Python Birleşik Doğrulama (`divnorm_thompson_repro.py`, görev 1–6)
- **Yeniden üretim çıktısı:** `python_repro_stdout.txt` (`python3 -B divnorm_thompson_repro.py`, çıkış kodu `0`, hata çıktısı `0 B`), aşağıdaki 40/40 satırla birebir eşleşmiştir.
- **Kapsam şerhi (`0 < p < 1` ışın tedirgemesi):** Betiğin 110–131. satırlarındaki `p in {0.1, 0.25, 0.5, 0.75, 0.9, 0.99}` (6 × 500 = 3.000 vaka) sınaması genel rastgele $(x, y) \in (0, U]^2$ çiftlerini değil, yalnızca $x = U$ ve $y = U e^{-10^{-4}}$ **orantılı ışın tedirgemesini** (yani $x = U$'daki yerel keskinlik oranını) ölçmektedir. Genel $(x, y)$ çiftleri için daralma, Görev 4'teki 473 tam yörüngede (rastgele $x_0 \in [10^{-6}, 10^6]^n$, 0 ihlal) dolaylı olarak sınanmakta ve `divnorm_real_banach.lean` içindeki `dT_contraction_general` teoreminde tüm $ 0 < x, y \le W$ çiftleri için analitik olarak kanıtlanmaktadır.

```text
[p=1] cases=5346, pairs=32076, alg_viol=0, max_alg=0.999999999661, log_viol=0, max_log=0.999999999894
[p=0.1 ] viol=0, max(dF/(p*q_p*d))=0.999999998872
[p=0.25] viol=0, max(dF/(p*q_p*d))=0.999999998790
[p=0.5 ] viol=0, max(dF/(p*q_p*d))=0.999999999656
[p=0.75] viol=0, max(dF/(p*q_p*d))=0.999999999945
[p=0.9 ] viol=0, max(dF/(p*q_p*d))=0.999999999985
[p=0.99] viol=0, max(dF/(p*q_p*d))=0.999999999987
[sigma=0, p=1, n=1] b=1, sigma=0, v=1: 2 <-> 1/2 (EXACT)
[sigma>0, p=2, n=1&2] b=6, sigma=2, v=1: 1 <-> 2; b^2*v=36 > 4*sigma^3=32 (EXACT)
[q_L failure on [L,U]] qL=110/131 < emp=9/10 < qU=10/11 (EXACT)
n=2, sigma=[1,0]: {'escape_zero_row': 4, 'period2': 4, 'converge': 6, 'escape_0_inf_slow': 2}
n=3, sigma=[1,1,0]: {'escape_zero_row': 64, 'period2': 64, 'converge': 320, 'escape_0_inf_slow': 64}
n=3, sigma=[1,0,0]: {'escape_zero_row': 120, 'period2': 112, 'escape_0_inf_slow': 100, 'converge': 178, 'escape_0_inf': 2}
[global_rates 0<p<=1] trials=473, v_rate1=0, v_rate2=0, v_rate3=0
[sharpness_at_U p=0.25] target=0.146446609407, emp=0.146446604843, ratio=0.999999968836
[sharpness_at_U p=0.5 ] target=0.333333333333, emp=0.333333332048, ratio=0.999999996143
[sharpness_at_U p=0.75] target=0.554097093777, emp=0.554097088351, ratio=0.999999990207
[sharpness_at_U p=1.0 ] target=0.800000000000, emp=0.799999991252, ratio=0.999999989065
[jacobian_identity p>1] systems=450, max_fd_err=9.295e-10
[n=1 p=1.25] thresh=29.906976, below_gap=1.40e-05, above_2cycle=(1.69626,5.97355), resid=0.00e+00
[n=1 p=1.5 ] thresh=10.392305, below_gap=6.50e-06, above_2cycle=(0.94236,2.80849), resid=4.44e-16
[n=1 p=2.0 ] thresh=4.000000, below_gap=4.00e-06, above_2cycle=(0.64823,1.54266), resid=0.00e+00
[n=1 p=2.5 ] thresh=2.390730, below_gap=3.49e-06, above_2cycle=(0.58664,1.20636), resid=1.11e-16
[n=1 p=3.0 ] thresh=1.687500, below_gap=3.38e-06, above_2cycle=(0.57371,1.06420), resid=2.22e-16
[n=1 p=4.0 ] thresh=1.053498, below_gap=3.51e-06, above_2cycle=(0.58610,0.94844), resid=1.11e-16
[n=3 primitive witness] b=(7,7,7), sigma=(4,4,4), V=J3, p=2: x*=(1,1,1), p*qU=294/211 (1.393365) > 1, p*qL=1.220391 > 1, p*rho(A*)=6/7 (0.857143) < 1, conv_err=2.22e-16
[n=3 nilpotent witness] b=(2,2,2), sigma=(1,1,1), V=shift, p=2: p*qU=8/5 > 1, p*rho(A*)=0 < 1, 3-step exact err=0.00e+00
[n=2 symmetric saddle] x_sym=1.456164246136, p*rho(A*_sym)=1.029223835909 > 1
[n=2 fixed point (1,2)] A*=[[0,2/3],[1/3,0]], rho^2=2/9, p*rho(A*)=2*sqrt(2)/3=0.942809041582 < 1
[n=2 fixed point (2,1)] A*=[[0,1/3],[2/3,0]], rho^2=2/9, p*rho(A*)=2*sqrt(2)/3=0.942809041582 < 1
[n=2 basin Q2 (x1<x_sym<x2) -> (1,2)] 108/108
[n=2 basin Q4 (x2<x_sym<x1) -> (2,1)] 108/108
[n=2 basin Q1_Q3 (same side of x_sym) -> (1,1)<->(2,2)] 360/360
[n=2 basin max_err] {'(1,2)': 3.1086244689504383e-15, '(2,1)': 3.1086244689504383e-15, '(1,1)<->(2,2)': 3.1086244689504383e-15}
[n=2 traj Q2_to_1_2] x0=[0.5, 3.0] -> x1500=(1.000000000000,2.000000000000), x1501=(1.000000000000,2.000000000000)
[n=2 traj Q2_extreme] x0=[0.01, 100.0] -> x1500=(1.000000000000,2.000000000000), x1501=(1.000000000000,2.000000000000)
[n=2 traj Q4_to_2_1] x0=[3.0, 0.5] -> x1500=(2.000000000000,1.000000000000), x1501=(2.000000000000,1.000000000000)
[n=2 traj Q4_extreme] x0=[100.0, 0.01] -> x1500=(2.000000000000,1.000000000000), x1501=(2.000000000000,1.000000000000)
[n=2 traj Q3_to_p2] x0=[0.5, 0.6] -> x1500=(1.000000000000,1.000000000000), x1501=(2.000000000000,2.000000000000)
[n=2 traj Q1_to_p2] x0=[3.0, 4.0] -> x1500=(2.000000000000,2.000000000000), x1501=(1.000000000000,1.000000000000)
```

---

## 5. Literatür Konumlandırması: Bilinen Sonuçlar vs. Somut Katkı

Bu çalışma bağımsız bir saf matematik keşfi iddiası taşımaz; aşağıdaki klasik ve güncel literatür katmanlarını **ayrık-zamanlı (unrolled) Carandini–Heeger bölücü normalizasyon operatörü** üzerinde tek, 6-çekirdekli Lean 4 sertifikalı çatı altında birleştirir ve sürekli-zamanlı ORGaNICs/SSN teorisinden yapısal farkını belirginleştirir:

| Katman | Mevcut Literatürdeki Bilinen Karşılık | Bu Çalışmanın Somut Katkısı / Ayrımı |
| :--- | :--- | :--- |
| **`0 < p <= 1` Thompson daralması (`p * q_{W,p}`)** | $F = I_b \circ T_\sigma \circ L_V \circ P_p$ ayrışımında $I_b(u) = b\oslash u$ bir $d_T$-izometrisi, $P_p(x)=x^p$ bir $p$-ölçeklemesi, $L_V(z)=Vz$ genişletmeyen koni operatörüdür (Thompson 1963; Lemmens & Nussbaum 2012, *Nonlinear Perron–Frobenius Theory*, Cor. 2.1.5 / Lem. 2.1.7; Krause 2015). Pozitif vektör ötelemesi $T_\sigma(s)=\sigma+s$'nin sıra aralıkları üzerinde $d_T$-daraltıcılığı **Nussbaum (1994, Lemma 3.9)**, **Lawson & Lim** ve **Herzog & Kunstmann (2017, *Numer. Funct. Anal. Optim.* 38(8):1008–1013, Thm. 2–3)** tarafından kurulmuştur; kablosuz güç kontrolünde **standart girişim fonksiyonları** (**Yates 1995**; **Krause 2001**) yakın çerçevedir. | Genel koni daralma mekanizmasını Carandini–Heeger operatörüne açık kutu zinciriyle ($U \to [L, U] \to [L, F(L)]$) somutlaştırıp **1/2/3-adımlı kapalı hız sınırlarını** ($q_U$ vs iyileştirilmiş $q_{F(L)}$), $q_L$'nin $[L, U]$ üzerinde tek adımda yetersizliğini ve **$x = U$'da kalkülüssüz çift-taraflı keskinlik sıkıştırmasını** 6-çekirdekli Lean 4 kapısından geçirmesi. |
| **Sinkhorn ölçeklemesi ve varyasyonel yapı (`p = 1`)** | $\sigma=0, p=1$ operatörü $T(x)=b\oslash(Vx)$ **Brualdi, Parter & Schneider (1966)** ve **Sinkhorn & Knopp (1967)** simetrik ölçeklemesidir; logaritmik bariyer potansiyelinin ($u = \ln x$ altında kesin dışbükeylik) klasik kaynağı **Marshall & Olkin (1968, *Numer. Math.* 12:83–90)** olup kapsamlı derleme **Idel (2016, `arXiv:1609.06349`)** içindedir. Çarpımsal KL-gevşetmeli dengesiz OT için bkz. Chizat vd. (2018). | $\sigma > 0$ yarı-doygunluk terimini $(n+1)\times(n+1)$ blok üst-üçgensel sınır-sabitli $(x,1)$ dilimi olarak yorumlayıp standart Sinkhorn'daki ilkellik/pozitiflik önşartının neden kalktığını ($V=0$, indirgenebilir veya döngüsel $V\ge 0$ dahil) açıkça göstermesi; Öklid ($V \succeq 0$) ve log-koni ($V = V^\top \ge 0$) dışbükeylik sınırlarını ayırması. |
| **`n = 1, p > 1` 2-döngü eşiği ve `n = 2` iki-kararlılık** | $F_i(x)=b_i/(\sigma_i + \sum_j V_{ij} x_j^p)$ sentetik biyolojide **Hill-tipi karşılıklı baskılama** ağıdır; $n=2, V=[[0,1],[1,0]]$ simetrik **genetik toggle switch** olup (**Gardner, Cantor & Collins 2000, *Nature* 403:339–342**; **Cherry & Adler 2000, *J. Theor. Biol.* 203:117–133**) çift-kararlılık eşiği klasik nullcline teğetliğidir. 1B azalan $f(x)=b/(\sigma+vx^p)$ ($p>1$) haritasının Schwarzian türevi tüm $x>0$'da kesin negatiftir; **Singer (1978)** ve **Liz & Röst (2010, *Nonlinear Anal. RWA* 11:1422–1430, Theorem 1)** uyarınca negatif Schwarzian S-haritalarında $|f'(x^*)|\le 1$ global yakınsama, $|f'(x^*)|>1$ tek ve global çekici 2-döngü ikiliği bilinmektedir. | Schwarzian türevine başvurmadan $x_2/x_1 = e^{2w}$ üzerinden $\Phi_p(w)=\frac{\sinh w (\sinh(pw))^p}{(\sinh((p-1)w))^{p+1}}$ oran fonksiyonunun kesin artanlığıyla **yapıcı 2-döngü parametrizasyonu** kurması ve tüm gerçel $p>1$ için Lean 4'te kanıtlaması. |
| **Sinirbilim / RNN kararlılığı (`ORGaNICs` / `SSN`)** | **Heeger (1992)**, **Carandini & Heeger (2012)**, sürekli-zamanlı SSN ağları (**Rubin, Van Hooser & Miller 2015, *Neuron***) ve sürekli-zamanlı ORGaNICs yerel kararlılığı (**Rawat, Heeger & Martiniani, NeurIPS 2024**; **Morone, Rawat, Heeger & Martiniani, 2025, `bioRxiv 2025.05.16.654567`**). | **Ayrık-zamanlı (unrolled) bölücü normalizasyon iterasyonunun** sürekli-zamanlı ORGaNICs'te hiç ortaya çıkmayan $\lambda = -1$ periyot-ikileme kararsızlığını açıkça ayırması; $p \cdot \rho(A^*) < 1$ yerel koşulunun $V > 0$ ve tek sabit nokta altında bile global yakınsama vermediğini gösterip tam global ölçütü monoton $F^2$ sandviçi olarak ortaya koyması. |

---

## 6. Kapatılan Açıklar, Çürütülen Sanı ve Tam Global Yakınsama Ölçütü

### 6.1 Önceki Açık Soru #1'in Kesin Rasyonel Çürütülmesi ($V > 0$, Tek Sabit Nokta, $p \cdot \rho(A^*) < 1$)
Önceki sürümde açık bırakılan *"İlkel ($V > 0$) matrislerde $n \ge 2, p > 1$ için yerel spektral koşulun ($p \cdot \rho(A^*) < 1$) tek sabit nokta altında global yakınsamayı garanti edip etmediği"* sorusu, bağımsız hakemlik incelemesinde (`independent_review_report.md`) kesin rasyonel aritmetik ve tam Sturm kök sayımıyla **ÇÜRÜTÜLMÜŞTÜR** (bağımsız Python kesirli aritmetikle yeniden doğrulanmıştır):

- **Kesin Rasyonel Karşı Örnek ($n = 2, p = 2, V > 0$ kesin pozitif / ilkel):**
  $$\sigma = (1, 1), \qquad V = \begin{pmatrix} 1/50 & 2/5 \\ 8 & 16/25 \end{pmatrix} > 0, \qquad b = \left(\frac{23}{8},\; \frac{319}{25}\right).$$
- **Tüm $\mathbb{R}_{>0}^2$ Üzerinde Tek Sabit Nokta:** $x^* = \left(\frac{5}{2}, \frac{1}{4}\right)$ kesin sabit noktadır:
  $$F_1\!\left(\frac{5}{2}, \frac{1}{4}\right) = \frac{23/8}{1 + \frac{25}{200} + \frac{2}{80}} = \frac{23/8}{23/20} = \frac{5}{2}, \qquad F_2\!\left(\frac{5}{2}, \frac{1}{4}\right) = \frac{319/25}{1 + 50 + \frac{1}{25}} = \frac{319/25}{1276/25} = \frac{1}{4}.$$
  Birinci denklemden $x_2^2 = \frac{23/8 - x_1 - x_1^3/50}{(2/5)x_1}$ ikinci denkleme yerleştirilerek elde edilen 9. dereceden kesin kesirli tek-değişkenli polinomun $(0, \infty)$ üzerindeki tam Sturm işaret-değişimi kök sayısı **1**'dir; yani $\mathbb{R}_{>0}^2$'de başka hiçbir pozitif sabit nokta yoktur.
- **Güçlü Yerel Spektral Kararlılık ($p \cdot \rho(A^*(x^*)) < 1$):**
  $$A^*(x^*) = \begin{pmatrix} 5/46 & 1/46 \\ 625/638 & 1/1276 \end{pmatrix} > 0, \qquad 2 \cdot \rho(A^*(x^*)) \approx 0.42065401 < 1.$$
- **Global Yakınsamanın Çöküşü (Kesin Rasyonel Tuzak Kutusu + Kararlı 2-Döngü):** $x^* = (5/2, 1/4)$ noktasından tamamen ayrık kompakt kutu $B_- := \left[\frac{1}{25}, \frac{1}{20}\right] \times \left[\frac{1}{15}, \frac{1}{10}\right]$ uçlarında sıra-koruyan $F^2 = F \circ F$ operatörü kesin kesirli aritmetikle
  $$u = \left(\frac{1}{25}, \frac{1}{15}\right) < F^2(u) \approx (0.044712, 0.075996), \qquad F^2(v) \approx (0.045647, 0.077098) < v = \left(\frac{1}{20}, \frac{1}{10}\right)$$
  eşitsizliklerini sağlar. Dolayısıyla $F^2(B_-) \subset \operatorname{int}(B_-)$ olup her $x_0 \in B_-$ için çift adımlar $F^{2k}(x_0) \in B_-$ içinde hapsolur ve tek sabit nokta $x^*$'a **asla yakınsayamaz**; sistem $x_- \approx (0.045089, 0.076422) \longleftrightarrow x_+ \approx (2.868183, 12.509778)$ kararlı 2-döngüsüne gider.

### 6.2 Tüm $p > 0$ İçin Tam Global Yakınsama Ölçütü: Monoton $F^2$ Uç-Yörünge Sandviçi
Her $p > 0, \sigma > 0, V \ge 0$ için $F$ antiton olduğundan $F^2 = F \circ F$ operatörü $[L, U]$ üzerinde **sıra-koruyandır (monoton)** ve
$$L \le F^2(L) \le F^4(L) \le \dots \le x_- \le x_+ \le \dots \le F^4(U) \le F^2(U) \le U$$
monoton zinciriyle her $x_0 \in \mathbb{R}_{>0}^n$ yörüngesini
$$F^{2k}(L) \le F^{2k+2}(x_0) \le F^{2k}(U)$$
aralığına sıkıştırır (burada $x_- := \lim_{k\to\infty} F^{2k}(L)$ ve $x_+ := \lim_{k\to\infty} F^{2k}(U)$ olup $F(x_-) = x_+$, $F(x_+) = x_-$). Dolayısıyla **$\mathbb{R}_{>0}^n$ üzerinde global yakınsama için tam gerek ve yeter koşul $x_- = x_+$, yani tek uç yörüngenin $\lim_{k\to\infty} (F^{2k}(U) - F^{2k+1}(U)) = 0$ sağlamasıdır.**

### 6.3 Kalan Açık Problemler ve İleri Çalışma Notu
- **Kalan açık soru:** Karma ağırlıklı kısmi $\sigma_i = 0$ sistemleri için ($n \ge 3$) saf çizge topolojisinin ötesinde tam gerek-yeter spektral/ağırlık ölçütü.
- **Kararlılık Denetleyici Yazılım Modülü Şartnamesi (bağımsız hakem raporu §5.2 doğrultusunda):** $O(n^2)$ sıfır-bağımlılıklı denetleyici yalnız `p * rho(A*) < 1`'i global onay diye raporlamamalı; üç katmanla çalışmalıdır: (1) $p \cdot q_{F(L), p} < 1$ analitik global daralma sertifikası (`GLOBAL_CONTRACTIVE_CERTIFIED`), (2) $u^{(0)}=L, v^{(0)}=U$ üzerinden monoton $F^2$ uç-yörünge sandviçi (`GLOBAL_SANDWICH_CONVERGED` veya somut $\{x_-, x_+\}$ tanığıyla `NONGLOBAL_PERIOD2_BRACKET`), (3) Collatz–Wielandt iki-taraflı spektral sınırıyla açıkça `LOCAL_ASYMPTOTIC_ONLY` etiketli yerel spektral yarıçap.
