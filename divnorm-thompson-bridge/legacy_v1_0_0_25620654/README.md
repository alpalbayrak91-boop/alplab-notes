# Bölücü Normalizasyon–Thompson Köprüsü (v1.0.0)

- **Yazar:** Alp Albayrak (Bağımsız Araştırmacı, İstanbul, Türkiye; ORCID: `0009-0008-9737-4477`)
- **Tarih:** 2026-12-25
- **Lisans:** CC-BY-4.0 (`LICENSE`)
- **Dil:** Türkçe (`tur`)

## Özet

Bu tekrarlanabilir teknik not ve biçimsel doğrulama arşivi, pozitif ortantta ayrık-zamanlı bölücü normalizasyon haritası

$$F_i(x) = \frac{b_i}{\sigma_i + \sum_{j=1}^n V_{ij} x_j^p}, \qquad b > 0, \; \sigma > 0, \; V \ge 0, \; p > 0$$

için Thompson metriği daralma yasalarını, $ 0 < p \le 1$ rejiminde genel Banach daralmasını, $p > 1$ rejiminde yerel spektral kararlılık ($p \cdot \rho(A^*) < 1$) ile küresel periyot-ikileme/çoklu-kararlılık arasındaki ayrımı (kesin pozitif $V > 0$ ve tek sabit nokta altında 2-döngü karşı örneği ile monoton $F^2$ uç-yörünge sandviç ölçütü dâhil) ve 26 adet Lean 4 teoreminin altı bağımsız çekirdekle doğrulanan biçimsel kanıtlarını sunar.

## Arşiv Dosyaları

| Dosya | Açıklama |
|---|---|
| `divnorm_thompson_technical_note.md` | Düzeltilmiş ana teknik not (Türkçe) |
| `divnorm_thompson_core.lean` | Çekirdek Thompson / üst-sınır / kısmi-sigma Lean 4 dosyası (12 teorem) |
| `divnorm_real_banach.lean` | Gerçel Banach daralması ve $ 0 < p \le 1$ genel sınırı (5 teorem) |
| `divnorm_p_gt_1_spectral.lean` | $p > 1$ gerçel spektral benzerlik ve tanık teoremleri (9 teorem) |
| `SIRA.txt` | Üç Lean 4 dosyasının derleme sırası |
| `ANA_TEOREMLER.txt` | Doğrulanan 26 teoremin tam ad listesi |
| `lean_gate_stdout.txt` | Altı bağımsız Lean 4 çekirdeği (`default`, `paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) tam doğrulama çıktısı |
| `divnorm_thompson_repro.py` | Saf Python standart kütüphanesiyle 6 görevli yeniden üretim betiği |
| `python_repro_stdout.txt` | Yeniden üretim betiğinin 40 satırlık ham çıktısı |
| `independent_review_report.md` | Revizyon öncesi sürüm üzerine yapılmış bağımsız hakemlik raporu (Türkçe) |
| `zenodo_metadata.json` | Zenodo üstveri kaydı (`language: tur`, `cc-by-4.0`) |
| `LICENSE` | Creative Commons Attribution 4.0 International lisans metni |
| `SHA256SUMS.txt` | Tüm 13 dosyanın SHA-256 doğrulama özetleri |

## Doğrulama ve Yeniden Üretim

```bash
sha256sum -c SHA256SUMS.txt
python3 -B divnorm_thompson_repro.py | diff -u python_repro_stdout.txt -
```

## Yapay Zekâ Kullanım Beyanı

Bu çalışmada matematiksel kanıt taslakları, Lean 4 biçimselleştirmesi, bağımsız hakemlik incelemesi ve yeniden üretim betikleri büyük dil modelleri yardımıyla hazırlanmış; tüm biçimsel teoremler altı bağımsız Lean 4 çekirdeğiyle, sayısal ve kesin kesirli hesaplamalar ise bağımsız Python çalıştırmalarıyla doğrulanmıştır. Nihai bilimsel sorumluluk yazara aittir.

## Kullanım Koşulları ve Yeni Kayıt Gerekçesi

Bu çalışma Zenodo Terms of Use v1.3 uyarınca yalnızca sivil, askeri-olmayan açık bilim amaçlarıyla yayımlanmaktadır. Bu çalışma için Zenodo üzerinde daha önce yayımlanmış bir kayıt bulunmadığından v1.0.0 yeni kayıt olarak oluşturulmuştur.
