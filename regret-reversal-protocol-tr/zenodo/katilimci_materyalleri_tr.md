# Katılımcı Materyalleri — Pişmanlık Tersinmesi 2×2 + Atanmış Kontrol Deneyi (Tam Uygulama Metni)

**Sürüm:** 1.0.0 (Önceden Dondurulmuş / Analiz Şeması v1.4)  
**Durum:** **PRE-FROZEN / İNSAN VERİSİ YOKTUR** — Etik kurul (IRB) onayı olmadan hiçbir insan katılımcıya uygulanmaz.  
**Yerel Tarayıcı Uygulaması:** `deney_dry_run.html` (yalnız yerel teknik dry-run içindir; veri toplamaz ve ödeme yapmaz).

## 1. Ekran Sırası (10 Ekranlı Tam Akış)

| Sıra | Ekran Adı | İçerik ve Kaydedilen Alanlar |
| :---: | :--- | :--- |
| 1 | **Bilgilendirilmiş Onam** | Süre, aldatmacasızlık, ödeme tabanı, anonimlik, çekilme hakkı (`started_at_iso`). |
| 2 | **Temel Risk Tercihi** | 1–10 genel finansal risk istekliliği maddesi (`baseline_risk_pref`). |
| 3 | **Ortak Yönerge ve Hücre Kartı** | 4.00 USD portföy tanımı, örtük öneri yalıtımı (McKenzie, 2006), dengelenmiş fon etiket/konumu (`default_fund_label`, `default_side`), 100 noktalı dağılım + 10 örneklik canlı önizleme. |
| 4 | **Anlama Kontrolleri (3 Soru)** | Karar öncesi zorunlu kontrol; en çok 2 deneme (`comp_check_attempts`, `comp_check_passed`). 2 denemede başarısız olanlar `COMP_FAIL` olarak işaretlenir. |
| 5 | **Karar Anı ($t = 0$, `PRIMARY_FREE`)** | 5 sn sayaçlı motor simetrisi (`STAY` veya `SWITCH`, `default_timeout_flag`, `rt_choice_ms`). |
| 6 | **Anlık Sonuç ve VAS ($t = 0^+$)** | Seçilen ($X_c$) ve kaçırılan ($Y_1$) çekimler + `regret_t0p`, `rejoice_t0p`, `resp_t0p` (0–100 işaretsiz VAS). |
| 7 | **20 Saniyelik Nötr Dolgu** | Ankorajı ve talep etkisini azaltmak için basit görsel/aritmetik ara ekran. |
| 8 | **Karşı-Olgusal Maruziyet ($t = 1, N_{\text{cf}} = 12$)** | Her iki fondan 12 bağımsız çekim (nötr kronolojik tablo, zirve renklendirmesiz) + `regret_t1`, `resp_t1`, `regret_delta_direct` ($-3..+3$), `recall_foregone_max`. |
| 9 | **Atanmış Bonus Turu (`BONUS_ASSIGNED`)** | Sıfır-failiyetli, seçimsiz ikinci kısa tur: bilgisayar 50/50 olasılıkla $\sigma = 0.40$ veya $\sigma = 1.20$ atar; aynı $t=0^+$ ve $t=1$ ($N_{\text{cf}} = 12$) `regret` ve `resp` VAS ölçümleri alınır. |
| 10 | **Manipülasyon Kontrolleri, IRI ve Bilgilendirme** | 6 manipülasyon kontrolü (1–7), 1 yönlendirilmiş yanıt dikkat kontrolü (`iri_attention_passed`), bitiş zaman damgası (`ended_at_iso`, `duration_sec`) ve ödeme/teşekkür ekranı. |

## 2. Bilgilendirilmiş Onam Tam Metni (Ekran 1)

> **Araştırmaya Katılım ve Bilgilendirilmiş Onam**
>
> Bu çalışma, bireylerin finansal seçenekler arasında nasıl karar verdiğini ve sonuçları nasıl değerlendirdiğini inceleyen bir akademik araştırmadır. Çalışma yaklaşık **10–12 dakika** sürer.
>
> **Aldatmaca Yoktur:** Bu çalışmada hiçbir aldatmaca kullanılmamaktadır. Size gösterilen tüm fon dağılımları ve sonuçlar, bilgisayar tarafından belirtilen olasılık dağılımlarından üretilen gerçek rastgele çekimlerdir.
>
> **Ödeme ve Kayıp Koruması:** Çalışmayı tamamladığınızda sabit katılım ücretinizi (ör. 3.00 USD) kesin olarak alırsınız. Buna ek olarak görev içinde size **4.00 USD (400 puan)** tutarında bir araştırma portföyü tanımlanır. Fon çekimlerinin sonucu ne olursa olsun toplam bonusunuz **0.00 USD'ın altına düşmez** ve sabit katılım ücretiniz hiçbir koşulda kesintiye uğramaz.
>
> **Gizlilik ve Gönüllülük:** Kimlik bilgileriniz araştırma verisinden ayrı tutulur; yanıtlarınız anonim bir katılımcı koduyla saklanır ve yalnızca bilimsel analizlerde kullanılır. Katılım tamamen gönüllüdür; istediğiniz anda hiçbir yaptırım olmaksızın çalışmadan çekilebilirsiniz.
>
> - `[ ]` Yukarıdaki bilgileri okudum, anladım ve bu araştırmaya gönüllü olarak katılmayı onaylıyorum.

## 3. Ortak Görev Yönergesi (Ekran 3 — Tüm Hücreler)

> **Çeyreklik Fon Yeniden Dengeleme Görevi**
>
> Size **4.00 USD (400 puan)** tutarında bir araştırma portföyü tanımlanmıştır. Bu portföy için iki fon seçeneğiniz vardır: **Arduvaz Fonu** ve **Ochre Fonu** *(etiket ve sol/sağ ekran konumu katılımcılar arasında rastgele dengelenir)*.
>
> - Her iki fonun uzun vadeli **ortalama getirisi tam olarak 0.00 USD'dır**.
> - Tüm tekil çeyrek getirileri -4.00 USD ile +4.00 USD arasında sınırlıdır.
> - Başlangıçta portföyünüz bu iki fondan birine **tamamen bilgisayar kurasıyla rastgele** atanmıştır. **Bu başlangıç ataması herhangi bir yatırım önerisi veya tercih iması değildir.**
> - İsterseniz başlangıçtaki fonunuzu koruyabilir (**Mevcut Fonu Koru**), isterseniz diğer fona geçebilirsiniz (**Diğer Fona Geç**). **Fon değiştirme ücreti tam olarak 0.00 USD'dır (tamamen ücretsizdir).**

## 4. Dört Hücreye Özel Fon Kartları (Ekran 3)

1. **`STD_ASYM` (Standart Eşleme × Asimetrik Belirsizlik):** Varsayılan Fon: Ortalama = 0.00 USD, SD = 0.40 USD *(dar aralık)*. Alternatif Fon: Ortalama = 0.00 USD, SD = 1.20 USD *(geniş aralık)*.
2. **`REV_ASYM` (Ters Eşleme × Asimetrik Belirsizlik):** Varsayılan Fon: Ortalama = 0.00 USD, SD = 1.20 USD *(geniş aralık)*. Alternatif Fon: Ortalama = 0.00 USD, SD = 0.40 USD *(dar aralık)*.
3. **`STD_EQ` (Etiket A × Eşit Belirsizlik):** Varsayılan Fon (Fon A): Ortalama = 0.00 USD, SD = 0.80 USD. Alternatif Fon (Fon B): Ortalama = 0.00 USD, SD = 0.80 USD.
4. **`REV_EQ` (Etiket B × Eşit Belirsizlik — `STD_EQ` ile Havuzlanır):** Varsayılan Fon (Fon B): Ortalama = 0.00 USD, SD = 0.80 USD. Alternatif Fon (Fon A): Ortalama = 0.00 USD, SD = 0.80 USD.

## 5. Üç Anlama Kontrolü (Ekran 4 — En Çok 2 Deneme)

Katılımcı 3 soruyu birden doğru yanıtlamadan karar ekranına geçemez; 2. denemede de başarısız olanlar `COMP_FAIL` olarak dışlanır.

1. **Soru 1:** *Hangi fonun uzun vadeli ortalama getirisi daha yüksektir?* — Doğru yanıt: **(c) Hiçbiri — her iki fonun ortalama getirisi tam olarak 0.00 USD'dır**.
2. **Soru 2:** *Hangi fon hem daha büyük kazançlar hem de daha büyük kayıplar üretebilir?* — Doğru yanıt: Asimetrik hücrelerde **(a) Yayılımı (SD) 1.20 USD olan fon**; Eşit hücrelerde **(c) İkisi de aynı (SD = 0.80 USD)**.
3. **Soru 3:** *Başlangıçta atanan fonu değiştirmenin ücreti nedir?* — Doğru yanıt: **(a) 0.00 USD (tamamen ücretsiz)**.

## 6. `BONUS_ASSIGNED` (Sıfır-Failiyetli Atanmış Tur) Yönergesi (Ekran 9)

> **İkinci Kısa Tur — Otomatik Atanmış Bonus Portföyü (Seçim Yoktur)**
>
> Bu kısa ikinci turda herhangi bir fon seçimi yapmanız gerekmiyor. Bilgisayar kura ile iki fondan birini sizin adınıza otomatik olarak atamıştır (**Düşük Yayılım SD = 0.40 USD** veya **Yüksek Yayılım SD = 1.20 USD**; her ikisinin ortalama getirisi 0.00 USD'dır). Önce 1. çeyrek sonucunu ($t=0^+$), ardından 12 çeyreklik karşılaştırmalı sonuç tablosunu ($t=1$) görecek ve her iki aşamada da duygunuz ile sorumluluk hissinizi değerlendireceksiniz.

## 7. VAS, Manipülasyon ve IRI Dikkat Kontrolü Maddeleri

- **$t=0^+$ (`PRIMARY_FREE` ve `BONUS_ASSIGNED`, 0–100 işaretsiz VAS):** `regret_t0p` (*"Şu an verdiğiniz karardan / bu sonuçtan ne kadar pişmanlık duyuyorsunuz?"*), `rejoice_t0p` (*"memnuniyet"*), `resp_t0p` (*"Bu sonuçtan kendinizi ne kadar kişisel olarak sorumlu hissediyorsunuz?"*).
- **$t=1$ ($N_{\text{cf}}=12$ sonrası):** `regret_t1`, `resp_t1`; ayrıca yalnız `PRIMARY_FREE`'de `regret_delta_direct` ($-3..+3$) ve `recall_foregone_max` (serbest sayısal giriş).
- **Ekran 10 (1–7 Likert):** `mc_agency_resp`, `mc_agency_active`, `mc_unpred_default`, `mc_unpred_alt`, `mc_default_recommend`, `mc_silver_lining` ve `iri_attention_passed` (*"lütfen bu soruda **5** seçeneğini işaretleyiniz"*).
