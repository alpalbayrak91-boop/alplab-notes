#!/usr/bin/env python3
"""
Yerel Sentetik Bot Dry-Run Doğrulayıcısı (Sürüm 1.0.0)
NOT: İnsan katılımcı toplamaz, dış ağ çağrısı yapmaz, İNSAN PİLOTU DEĞİLDİR.
- deney_dry_run.html içindeki gerçek JS motorunu Node.js VM ile ?autorun_bots=1 modunda koşar.
- Üretilen dry_run_participants.csv ve dry_run_trials.csv dosyalarını
  pismanlik_2x2_analiz.py v1.3 --participants/--trials hattından geçirir.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent

NODE_HARNESS = r"""
const fs = require("fs");
const vm = require("vm");
const html = fs.readFileSync(process.argv[1], "utf8");
const m = html.match(/<script>([\s\S]*?)<\/script>/);
if (!m) throw new Error("deney_dry_run.html icinde <script> bulunamadi");
const elems = {};
const sandbox = {
  console, Math, Date, JSON, String, Number, Array, Object, Error, URLSearchParams,
  window: { location: { search: "?autorun_bots=1" } },
  document: {
    getElementById: (id) => (elems[id] = elems[id] || { style: {}, textContent: "", innerHTML: "" })
  },
  URL: { createObjectURL: () => "" },
  Blob: function() {}
};
vm.runInNewContext(m[1], sandbox);
fs.writeFileSync(process.argv[2], elems["csv-participants"].textContent + "\n", "utf8");
fs.writeFileSync(process.argv[3], elems["csv-trials"].textContent + "\n", "utf8");
console.log("DRY-RUN OK:", elems["bot-summary"].textContent);
"""


def main() -> int:
    html_path = BASE / "deney_dry_run.html"
    p_path = BASE / "dry_run_participants.csv"
    t_path = BASE / "dry_run_trials.csv"
    out_json = BASE / "dry_run_sonuc.json"

    proc_js = subprocess.run(
        ["node", "-e", NODE_HARNESS, str(html_path), str(p_path), str(t_path)],
        capture_output=True,
        text=True,
        check=True,
    )
    print(proc_js.stdout.strip())

    proc_py = subprocess.run(
        [sys.executable, str(BASE / "pismanlik_2x2_analiz.py"), "--participants", str(p_path), "--trials", str(t_path), "--out-json", str(out_json)],
        capture_output=True,
        text=True,
        check=True,
    )
    print(proc_py.stdout.strip())

    data = json.loads(out_json.read_text(encoding="utf-8"))
    excl = data["meta"]["exclusions"]
    print("Exclusions:", json.dumps(excl, ensure_ascii=False))
    assert excl["total_raw"] == 14, f"Expected 14, got {excl}"
    assert excl["COMP_FAIL"] == 1, f"Expected 1 COMP_FAIL, got {excl}"
    assert excl["INCOMPLETE"] == 1, f"Expected 1 INCOMPLETE, got {excl}"
    assert excl["KEPT"] == 12, f"Expected 12 KEPT, got {excl}"
    print("TUM SENTETIK BOT DRY-RUN KONTROLLERI BASARIYLA GECTI (INSAN PILOTU DEGILDIR).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
