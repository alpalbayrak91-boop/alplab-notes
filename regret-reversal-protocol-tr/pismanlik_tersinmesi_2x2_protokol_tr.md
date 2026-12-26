# Pişmanlık Tersinmesi İçin 2×2 (Varsayılan-Eşleme × Belirsizlik + Atanmış Kontrol) Deney Protokolü, Tobit Model Geri-Kazanımı ve Kısa Makale Taslağı

**Sürüm:** 1.0.0 (Önceden Dondurulmuş / Pre-Frozen) · **Tarih:** 2026-12-25  
**Yazar:** Alp Albayrak (Bağımsız Araştırmacı, İstanbul, Türkiye)  
**Epistemik Durum:** **ÖNCEDEN DONDURULMUŞ (PRE-FROZEN) / İNSAN KATILIMCI VERİSİ YOKTUR** — Bu paket yalnızca analitik/sentetik yeterlilik bulgularını, önceden dondurulmuş 2×2 + atanmış kontrollü deney protokolünü, yerel tarayıcı uygulamasını ve çalıştırılabilir Tobit model geri-kazanım/analiz hattını içerir. Etik kurul (IRB) onayı alınmadan insan katılımcı toplanmamış ve hiçbir insan verisi üretilmemiştir.  
**Yapay Zekâ Kullanım Beyanı:** Kuramsal türetmeler, simülasyon/analiz kodu, yerel tarayıcı dry-run aracı ve protokol/taslak metni büyük dil modellerinin desteğiyle hazırlanmış; kapsam, denetim ve editoryal sorumluluk Alp Albayrak tarafından üstlenilmiştir.  
**Paket Dosyaları:** `pismanlik_tersinmesi_2x2_protokol_tr.md`, `katilimci_materyalleri_tr.md`, `pismanlik_2x2_analiz.py`, `deney_dry_run.html`, `run_dry_run_check.py`, `zenodo_metadata.json`, `SHA256SUMS.txt`

## 1. Kuramsal Dayanak ve Literatür (Doğrulanmış DOI'ler)

Eylem/eylemsizlik pişmanlık tersinmesi (Gilovich & Medvec, 1994, DOI: `10.1037/0022-3514.67.3.357`; 1995, DOI: `10.1037/0033-295X.102.2.379`), güncel büyük ölçekli çoğaltmalarda küçük veya bağlama duyarlı etkiler göstermektedir (Yeung & Feldman, 2022, DOI: `10.1525/collabra.37122`, $N=988$, S4 $V=0.17$; Richardson & Gilovich, 2023, DOI: `10.1098/rsos.221574`, $N=2.600$, $w=0.065$). İlgili temel çalışmalar: Kahneman & Tversky (1982, DOI: `10.1038/scientificamerican0182-160`), Ritov & Baron (1990, DOI: `10.1002/bdm.3960030404`; 1992, DOI: `10.1007/bf00208786`; 1995, DOI: `10.1006/obhd.1995.1094`), Ordóñez & Connolly (2000, DOI: `10.1006/obhd.1999.2834`), Byrne & McEleney (2000, DOI: `10.1037/0278-7393.26.5.1318`), Morrison & Roese (2011, DOI: `10.1177/1948550611401756`), Feldman & Albarracín (2017, DOI: `10.1016/j.jesp.2016.07.009`), Yeung, Yay & Feldman (2022, $g=0.45$ $[0.14, 0.77]$) ve JPSP (2026, DOI: `10.1037/pspa0000476`).

K1 yeterlilik modeli ($\mu=0, \kappa=2.25, \sigma_A=1.2, \sigma_S=0.4$ altında analitik anlık beklentiler $E[R_A(0^+)]=1.0771$, $E[R_O(0^+)]=0.3590$), tersinmenin yalnızca epistemik belirsizlik asimetrisinden ($\sigma_S < \sigma_A$) doğabileceğini gösterir. Ancak gerçekçi Poisson varış süreci altında retrospektif yaşam boyu verilerle yapılan kalibrasyon, karar-anı ağırlığı ($q$), geri döndürülemez eylem kuyruğu ($p_{\text{irrev}}$) ve karşı-olgusal Boltzmann ağırlığı ($\beta$) arasında gözlemsel tanımlanabilirlik sınırı bulunduğunu ortaya koyar. Bu protokol, belirsizlik asimetrisini varsayılan-eylem eşlemesinden ve seçime koşullanma yanlılığından ayıran 2×2 + sıfır-failiyetli atanmış kontrollü deney tasarımını dondurur.

## 2. Nedensel Etiket Denetimi ve Test Ailesi (`P1–P4` Birincil, `S1–S6` İkincil)

Serbest seçimlere (`SWITCH`/`STAY`) veya kayıp sonuçlarına ($X_c < 0$) koşullanan karşılaştırmalar kendi-seçim ve çarpıştırıcı yanlılığı taşır. Bu nedenle doğrulayıcı aile, yalnızca rastgele atamaya dayanan ve seçime koşullanmayan 4 testle (`P1–P4`, Holm-Bonferroni $m=4$, $\alpha_{\min}=0.0125$) sınırlandırılmıştır:

| Test (Sınıf) | Rastgele Atanan Faktör | Seçime Koşullanma | Estimand | İzinli Yorum |
| :--- | :--- | :---: | :--- | :--- |
| **`P1`** (`T1_choice_EQ`, **Birincil**) | Varsayılan fon (`STD_EQ`/`REV_EQ`, $\sigma_1=\sigma_2=0.80$) | **Hayır** ($N_{\text{EQ}}=488$) | $P(\text{SWITCH}\mid\text{EQ})-0.50$ | **Nedensel:** Eşit belirsizlikte saf varsayılan/eylemsizlik seçim eğilimi ($t=0$). |
| **`P2`** (`T2_choice_REV_ASYM`, **Birincil — Darboğaz**) | `REV_ASYM` hücresi (Varsayılan = 1.20, Alternatif = 0.40) | **Hayır** ($n=244$) | $P(\text{SWITCH}\mid\text{REV\_ASYM})-0.50$ | **Nedensel:** Çelişen öngörülerde ($t=0$) belirsizlikten kaçınma ($>0.50$) vs. ihmal yanlılığı ($<0.50$). |
| **`P3`** (`T3_mapping_x_unc_ITT`, **Birincil**) | 2×2 hücre (`STD/REV` × `EQ/ASYM`) | **Hayır** ($N=976$) | 2×2 ITT etkileşimi ($\Delta R$) | **Nedensel (ITT):** Varsayılan-varyans eşlemesi × belirsizlik etkileşimi (*saf failiyet değil*). |
| **`P4`** (`T4_assigned_unc`, **Birincil**) | `BONUS_ASSIGNED` ($\sigma=0.40$ vs 1.20) | **Hayır** ($N=976$, 50/50) | $E[\Delta R\mid 0.40]-E[\Delta R\mid 1.20]$ | **Nedensel:** Sıfır failiyet altında saf karşı-olgusal belirsizlik etkisi. |
| *`S1–S4`* (**İkincil**) | Koşullu alt-grup kesitleri | **Evet** (`SW`/`ST` veya $X_c<0$) | Koşullu farklar ve TOST | **Nedensel değil / Güçsüz / Çarpıştırıcı yanlılıklı** (birincil test değil). |
| *`S5 / H5`* (**İkincil**) | `PRIMARY_FREE` + `BONUS_ASSIGNED` | `H5a`: Evet / `H5b,c`: Hayır | `resp_t0p`, `resp_t1`, $\Delta\text{Resp}$ | `H5a` **nedensel değil**; `H5b` 2×2 $\Delta\text{Resp}$ TOST ($\pm 0.20$ SD) güçsüz (`0.000`); `H5c` TOST $d=0.20$ güç `0.852`. |
| *`S6`* (**İkincil — Model Karşılaştırması**) | `BONUS_ASSIGNED` ($\sigma=0.40$ vs 1.20) | **Hayır** ($N=976$) | Tobit BIC + 80/20 held-out log-loss (`Boltzmann` vs `top-1` vs `top-2`) + $\hat{\beta}_{\text{lab}}$ | **Görev-içi ikincil model karşılaştırması ve dışsal kısıt:** `top-1 = lim_{β→∞} Boltzmann` sınırı nedeniyle cezasız held-out log-loss tek başına `top-1` ile yüksek-$\beta$ Boltzmann'ı ayıramaz (`%50–55`); BIC + sınır kontrolü birlikte okunur. |

## 3. Örneklem Güç Kilidi ve `S6` Üretici-Model Geri-Kazanımı

### 3.1. Birincil Aile Güç Kilidi ($m=4$, Holm $\alpha_{\min}=0.0125$)
Monte Carlo güç analizi (`pismanlik_2x2_analiz.py --power-only --mc-reps 4000 --seed 20261224`), darboğaz test `P2` için hücre başına **$n_{\text{cell}}=244$** ($N_{\text{analiz}}=976$; %20 dışlama payıyla $N_{\text{toplanacak}}=1.220$) örneklem kilidini verir: `P1` ($p=0.41$): `0.922`; `P2` ($p=0.62$): `0.901`; `P3` ($f=0.15$): `0.986`; `P4` ($d=0.25$): `0.919`.

### 3.2. `S6` Tobit Üretici-Model Geri-Kazanımı (`Boltzmann` vs. `top-1` vs. `top-2`)
Deterministik `top-1` (en yüksek kaçırılan çekim) ve `top-2` (en yüksek iki çekimin ortalaması) nokta tahmini olarak değerlendirildiğinde veya $[0,100]$ VAS sınır sansürlemesi ihmal edildiğinde held-out log-loss $+\infty$'a patlar. Analiz betiği (`pismanlik_2x2_analiz.py`, `--model-recovery --seed 20261224`) üç aday modelin tamamını eğitim kümesinde tahmin edilen ortak gözlem gürültüsü ($\sigma_\varepsilon \ge 1.0$) ile **$[0,100]$ sansürlü Gauss (Tobit) olabilirliği** altında değerlendirir (`top-1`/`top-2`: $k=4$; `Boltzmann`: $k=5$).

$N=976$, $N_{\text{cf}}=12$, aynı 80/20 eğitim/test bölünmeleri, `reps=40` sonuçları:

| Gürültü SD | Gerçek Üretici Model | BIC Kazanma % (`B` / `T1` / `T2`) | 80/20 Held-Out Log-Loss Kazanma % (`B` / `T1` / `T2`) | Ortalama Held-Out Tobit Log-Loss (`B` / `T1` / `T2`) | $\hat{\beta}_{\text{Tobit}}$ Medyan `[%5, %95]` |
| :---: | :--- | :---: | :---: | :---: | :---: |
| `12.0` | `Boltzmann(β=0.30)` | **`100.0` / `0.0` / `0.0`** | **`100.0` / `0.0` / `0.0`** | **`3.0351`** / `3.0696` / `3.0636` | **`0.29`** `[0.24, 0.36]` |
| `12.0` | `Boltzmann(β=1.00)` | **`100.0` / `0.0` / `0.0`** | **`90.0` / `5.0` / `5.0`** | **`3.3269`** / `3.3546` / `3.3580` | **`1.00`** `[0.84, 1.33]` |
| `12.0` | `Boltzmann(β=1.50)` | **`100.0` / `0.0` / `0.0`** | **`95.0` / `2.5` / `2.5`** | **`3.3847`** / `3.4124` / `3.4315` | **`1.47`** `[1.22, 2.04]` |
| `12.0` | `top-1` | **`0.0` / `100.0` / `0.0`** | `42.5` / **`55.0`** / `2.5` | `3.5721` / **`3.5709`** / `3.6034` | `6.00` `[5.18, 6.00]` *(sınır)* |
| `12.0` | `top-2` | **`0.0` / `0.0` / `100.0`** | `0.0` / `5.0` / **`95.0`** | `3.5510` / `3.5434` / **`3.5201`** | `5.59` `[0.79, 6.00]` |
| `18.0` | `Boltzmann(β=0.30)` | **`90.0` / `0.0` / `10.0`** | **`90.0` / `2.5` / `7.5`** | **`3.1914`** / `3.2052` / `3.2033` | **`0.31`** `[0.19, 0.46]` |
| `18.0` | `Boltzmann(β=1.00)` | **`97.5` / `2.5` / `0.0`** | **`95.0` / `2.5` / `2.5`** | **`3.4962`** / `3.5121` / `3.5134` | **`1.02`** `[0.70, 1.34]` |
| `18.0` | `Boltzmann(β=1.50)` | **`95.0` / `5.0` / `0.0`** | **`72.5` / `25.0` / `2.5`** | **`3.5902`** / `3.5979` / `3.6085` | **`1.43`** `[1.15, 2.04]` |
| `18.0` | `top-1` | **`0.0` / `100.0` / `0.0`** | `40.0` / **`50.0`** / `10.0` | `3.7940` / **`3.7926`** / `3.8107` | `6.00` `[3.16, 6.00]` *(sınır)* |
| `18.0` | `top-2` | **`0.0` / `0.0` / `100.0`** | `15.0` / `10.0` / **`75.0`** | `3.7535` / `3.7514` / **`3.7402`** | `2.50` `[0.74, 6.00]` |

**İkincil `S6` Önceden Dondurulmuş Karar Kuralı:** `Boltzmann` ailesinin üstün sayılması için (i) tam örneklem BIC'de en düşük skoru alması, (ii) 80/20 held-out Tobit log-loss'ta `top-1` ve `top-2`'den daha düşük olması ve (iii) $\hat{\beta}_{\text{lab}} < 5.0$ iç-nokta sınırının sağlanması birlikte aranır. İç içe sınır ($\text{top-1} = \lim_{\beta\to\infty}\text{Boltzmann}$) nedeniyle `S6` yaşam boyu $\beta$'nın doğrudan ölçümü değil, retrospektif model ailelerini daraltan bir **dışsal model karşılaştırma kısıtıdır**.

## 4. Kısa Makale Taslağı (Önceden Dondurulmuş Protokol — İnsan Verisi Yoktur)

### *Yetim Keşif Bonusu, Sorumluluk Ayrışması ve Pişmanlık Tersinmesi: Belirsizlik Asimetrisini Varsayılan Eşlemeden Ayıran Bir 2×2 Deney Protokolü*

Eylem/eylemsizlik pişmanlık tersinmesinin (Gilovich & Medvec, 1994, 1995) ne ölçüde kişisel failiyetten, ne ölçüde karşı-olgusal belirsizlik asimetrisinden kaynaklandığı serbest seçimli tasarımlarda kendi-seçim nedeniyle ayrıştırılamamaktadır. Bu çalışma, belirsizlik asimetrisini ($\sigma_S=0.40$ vs. $\sigma_A=1.20$) varsayılan-eylem eşlemesinden (`STD` vs. `REV`) ayıran 2×2 + sıfır-failiyetli atanmış kontrollü (`BONUS_ASSIGNED`) bir deney protokolü, eksiksiz katılımcı materyalleri, yerel tarayıcı aracı ve çalıştırılabilir analiz/geri-kazanım betiği sunar. Birincil doğrulayıcı aile, seçime koşullanmayan 4 nedensel testten (`P1–P4`, Holm $m=4$, $n=244$/hücre, $N=976$ geçerli / 1.220 toplama) oluşur; ikincil `H5` modülü sorumluluk–pişmanlık ayrışmasını, ikincil `S6` modülü ise `[0,100]` Tobit olabilirliği altında `Boltzmann` vs. `top-1`/`top-2` karşı-olgusal ağırlıklandırma stratejilerini karşılaştırır. Sentetik doğrulamalar, Tobit MLE'nin $\hat{\beta}$'yı yansız geri kazandığını ve BIC'nin üç aileyi `%90–100` ayırdığını, ancak `top-1`'in $\beta \to \infty$ sınırı olması nedeniyle cezasız held-out log-loss'un `top-1` ile yüksek-$\beta$ Boltzmann arasında tek başına ayrıcı olmadığını (`%50–55`) göstermektedir. Çalışma henüz insan verisi içermemektedir; kısa laboratuvar ufku ($N_{\text{cf}}=12$) çok yıllık otobiyografik pişmanlık tersinmesiyle özdeşleştirilmez ve veri toplama etik kurul (IRB) onayına tabidir.

## 5. Yeniden Üretilebilirlik Komutları

```bash
python3 pismanlik_2x2_analiz.py --power-only --mc-reps 4000 --seed 20261224
python3 pismanlik_2x2_analiz.py --model-recovery --seed 20261224
python3 pismanlik_2x2_analiz.py --demo --n-per-cell 244 --seed 20261224
python3 run_dry_run_check.py
```
