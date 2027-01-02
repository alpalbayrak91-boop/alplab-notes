#!/usr/bin/env python3
"""
Unit test suite for audit_paperless_lean_cores.py (v1.0.0).
Compatible with `python3 -B -O -W error` (zero `assert` statements).
"""

from __future__ import annotations

import ast
import os
import pathlib
import unittest

import audit_paperless_lean_cores as m

HERE = os.path.dirname(os.path.abspath(__file__))
CORES = os.path.join(HERE, "cores")


class TestAuditPaperlessLeanCores(unittest.TestCase):
    def test_01_ast_and_character_hygiene(self) -> None:
        for p in (pathlib.Path(m.__file__), pathlib.Path(__file__), pathlib.Path(HERE) / "README.md"):
            src = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), src, f"Forbidden character in {p.name}")
            if p.suffix == ".py":
                has_assert = any(isinstance(node, ast.Assert) for node in ast.walk(ast.parse(src)))
                self.assertFalse(has_assert, f"ast.Assert present in {p.name}")

    def test_02_all_21_pure_init_cores_pass_hardened_gate2(self) -> None:
        manifest = m.build_cores_dir_manifest(CORES, max_lines=150)
        self.assertEqual(manifest["total_core_files"], 21)
        self.assertTrue(manifest["all_gate2_passed"], str(manifest["files"]))
        self.assertLessEqual(manifest["max_file_lines"], 148)
        self.assertEqual(manifest["total_lines"], 2815)
        self.assertEqual(manifest["total_theorems"], 252)
        self.assertEqual(manifest["total_knockout_theorems"], 61)

    def test_03_hardened_lexer_blocks_string_comment_injection_and_allows_nested_comments(self) -> None:
        string_injection = (
            "namespace Sneaky\n"
            'def openStr : String := "/-"\n'
            "theorem fake_knockout : False := by sorry\n"
            'def closeStr : String := "-/"\n'
            "end Sneaky\n"
        )
        ok_bad, errs_bad = m.check_gate2_pure_init_core(string_injection)
        self.assertFalse(ok_bad)
        self.assertTrue(any("sorry" in e for e in errs_bad), str(errs_bad))

        nested_clean = (
            "namespace NestedClean\n"
            "/- outer /- inner -/ sorry decide import -/\n"
            "theorem valid_knockout : 1 + 1 = 2 := rfl\n"
            "end NestedClean\n"
        )
        ok_clean, errs_clean = m.check_gate2_pure_init_core(nested_clean)
        self.assertTrue(ok_clean, str(errs_clean))

        for bad_snippet in (
            "theorem bad_knockout : 1 = 1 := by\n  .native_decide\n",
            "theorem bad_knockout : 1 = 1 := by decide +native\n",
            "theorem bad_knockout : False := sorryAx False false\n",
            "#eval 1 + 1\ntheorem bad_knockout : 1 = 1 := rfl\n",
        ):
            ok_s, _ = m.check_gate2_pure_init_core(bad_snippet)
            self.assertFalse(ok_s)

    def test_04_gate0_four_tier_103_partition_and_primary_source_provenance(self) -> None:
        self.assertEqual(len(m.TIER1_ZERO_EXTERNAL_PREPRINT_CORPUS), 9)
        self.assertEqual(len(m.TIER2_PURE_UNCHECKED_AI_PREPRINT_CORPUS), 7)
        self.assertEqual(len(m.STRICT_ZERO_HUMAN_EXPOSITION_CORPUS), 16)
        self.assertEqual(sorted(m.TIER2_MIXED_PROVENANCE_UNCHECKED_AI.keys()), [566, 573, 1132])

        part = m.verify_live_103_partition()
        self.assertTrue(part["partition_exact"], str(part))
        self.assertEqual(part["total_live_open_lean"], 103)
        self.assertEqual(part["tier1_zero_external_preprint_in_live_103"], 7)
        self.assertEqual(part["tier2_unchecked_ai_preprint_in_live_103"], 10)
        self.assertEqual(part["tier2_pure_zero_human_exposition_in_live_103"], 7)
        self.assertEqual(part["tier2_mixed_provenance_in_live_103"], 3)
        self.assertEqual(part["strict_in_live_103"], 14)
        self.assertEqual(part["paper_eliminated_in_live_103"], 84)
        self.assertEqual(part["size_eliminated_in_live_103"], 2)

        for pid, hex_url in (
            (588, "https://hexagonmath.org/pdf/2612.01655v1"),
            (657, "https://hexagonmath.org/2612.05373v1"),
            (911, "https://hexagonmath.org/2611.00762v1"),
            (1062, "https://hexagonmath.org/2611.00774v1"),
        ):
            yaml_ai = (
                "sources:\n"
                f"  - id: {hex_url}\n"
                "    type: preprint\n"
                "review:\n"
                "  status: agent-reviewed\n"
                "  notes: Human understanding: no parts. No independent human peer review is claimed.\n"
            )
            ok_ai, verdict_ai = m.check_gate0_paperless(
                pid,
                lean_lines=15000,
                repo_tree_paths=["Challenge.lean", "Solution.lean"],
                formalization_yaml_text=yaml_ai,
            )
            self.assertTrue(ok_ai, f"pid={pid}: {verdict_ai}")
            self.assertIn(m.VERDICT_CORE_WITH_AI_NOTE, verdict_ai)

        for mixed_pid in (566, 573, 1132):
            ok_mix, verdict_mix = m.check_gate0_paperless(mixed_pid, lean_lines=10000)
            self.assertFalse(ok_mix, verdict_mix)
            self.assertIn(m.VERDICT_MIXED_AI_ELIMINATED, verdict_mix)

        for pid, tree in (
            (96, ["Erdos96.lean"]),
            (97, ["Erdos97.lean"]),
            (132, ["Erdos132.lean"]),
            (161, ["Erdos161.lean"]),
            (341, ["LeanProject/Erdos341.lean", "paper/Erdos341.pdf"]),
            (486, ["Erdos486.lean"]),
            (510, ["Solution.lean", "manuscript/chowla_prime_square.pdf"]),
            (524, ["Erdos524.lean"]),
            (597, ["Erdos597.lean"]),
            (624, ["Erdos624.lean"]),
            (643, ["Erdos643PartsI.lean"]),
            (738, ["Erdos738Bridge.lean"]),
            (740, ["Erdos740.lean"]),
            (817, ["Erdos817.lean"]),
            (1112, ["Solution.lean", "paper/erdos1112.pdf"]),
            (1176, ["Erdos1176.lean"]),
            (1188, ["Erdos1188.lean"]),
            (1220, ["Erdos1220.lean"]),
        ):
            ok_p, _ = m.check_gate0_paperless(pid, lean_lines=5000, repo_tree_paths=tree)
            self.assertFalse(ok_p)

    def test_05_gate1_boundary_and_self_healing_checks(self) -> None:
        sample_152 = "\n".join([
            "namespace Erdos152",
            "noncomputable def f (n : ℕ) : ℕ := ",
            "  ⨅ A : {A : Set ℕ | A.ncard = n ∧ IsSidon A},",
            "  {s : ℕ | s - 1 ∉ A.1 + A.1 ∧ s ∈ A.1 + A.1 ∧ s + 1 ∉ A.1 + A.1}.ncard",
            "end Erdos152",
        ])
        ops_152 = {f.operator: f.verdict for f in m.check_gate1_boundary_file("152.lean", sample_152)}
        self.assertEqual(ops_152.get("BOUNDARY_IINF_NAT_EMPTY_ATTAINS_ZERO_SAFE"), m.VERDICT_SECOND_FILTER_SAFE)
        self.assertEqual(ops_152.get("BOUNDARY_NAT_SUB_ZERO_MEMBER"), m.VERDICT_DEFECT)

        sample_428 = (
            "theorem erdos_428 : ∃ A : Set ℕ,\n"
            "  (∃ᶠ n in atTop, ∀ a ∈ A, 0 < a → a < n → (n - a).Prime) ∧\n"
            "  0 < Filter.liminf (primeDensityRatio A) atTop := by sorry\n"
        )
        f428 = m.check_gate1_boundary_file("428.lean", sample_428)
        self.assertEqual(len(f428), 1)
        self.assertEqual(f428[0].operator, "BOUNDARY_REAL_LIMINF_FREQUENTLY_BOUNDED_SELF_HEALING")

        sample_811 = (
            "theorem erdos_811 (H : SimpleGraph V) :\n"
            "  let m := H.edgeSet.ncard\n"
            "  ∀ᶠ n in atTop, n ≡ 1 [MOD m] → HasRainbowProperty H n := by sorry\n"
        )
        f811 = m.check_gate1_boundary_file("811.lean", sample_811)
        self.assertEqual(len(f811), 1)
        self.assertEqual(f811[0].operator, "BOUNDARY_NAT_MODEQ_ZERO_EDGELESS_SELF_HEALING")

    def test_06_erdos394_all_step_duality_n43_and_complete_3_to_200_closure(self) -> None:
        res = m.analyze_erdos394_all_step_duality(n_max=60, max_r=10, max_s=300)
        self.assertEqual(res["first_witness_by_r0"]["2"], (6, 7, 8))
        self.assertEqual(res["first_witness_by_r0"]["3"], (17, 23, 24))
        for surv in (4, 5, 7, 9, 10, 11, 12, 13, 43):
            self.assertIn(surv, res["top_step_survivors"])

        cert43 = m.verify_erdos394_n43_trajectory()
        self.assertTrue(cert43["valid"], str(cert43))
        self.assertEqual(cert43["steps_verified"], 42)
        self.assertEqual(cert43["t_36"], 238)
        self.assertEqual(cert43["t_35"], 240)

        deep_cert = m.verify_erdos394_deep_witnesses_76_200()
        self.assertTrue(deep_cert["valid"], str(deep_cert))
        self.assertEqual(deep_cert["deep_witnesses_verified"], 23)
        self.assertEqual(deep_cert["solutions_le_200"], [3, 4, 5, 7, 9, 10, 11, 12, 13, 43])
        self.assertEqual(deep_cert["open_le_200"], [])
        self.assertEqual(deep_cert["max_collapse_digits"], 56)

        t74_n123 = 22627259547808757560646028230537434933379560490722656215
        self.assertTrue(m.fact_divides_shift_prod(123, 74, t74_n123))
        self.assertFalse(m.fact_divides_shift_prod(123, 74, t74_n123 - 1))
        self.assertTrue(m.fact_divides_shift_prod(123, 73, t74_n123 + 1))

    def test_07_interp_prefix_whitelist_and_whitespace_block_sorry_smuggling(self) -> None:
        for prefix in (
            'id!"{ /- "',
            'id! "{ /- "',
            'customFn!"{ /- "',
            'panic! "{ /- "',
            'panic!"{ /- "',
            'assert! "{ /- "',
            'debug_assert! "{ /- "',
            'unreachable!"{ /- "',
            '!"{ /- "',
        ):
            payload = (
                "namespace BangMacroAttack\n"
                "def id! (x : String) : String := x\n"
                "def customFn! (x : String) : String := x\n"
                f"def bait : String := {prefix}\n"
                "theorem smuggled_knockout : 1 = 2 := by sorry\n"
                'def close : String := " -/ }"\n'
                "end BangMacroAttack\n"
            )
            ok, errs = m.check_gate2_pure_init_core(payload)
            self.assertFalse(ok, f"Bypassed Gate-2 for prefix={prefix}")
            self.assertTrue(any("sorry" in e for e in errs), f"prefix={prefix} errs={errs}")

        for interp_prefix in (
            's!"{sorry}"',
            's! "{(by sorry : Nat)}"',
            's! /- gap -/ "{sorry}"',
            'm!"{sorry}"',
            'm! "{sorry}"',
            'f!"{sorry}"',
            'f! "{sorry}"',
        ):
            payload = (
                "namespace InterpAttack\n"
                f"def bad_str : String := {interp_prefix}\n"
                "theorem valid_knockout : 1 = 1 := rfl\n"
                "end InterpAttack\n"
            )
            ok, errs = m.check_gate2_pure_init_core(payload)
            self.assertFalse(ok, f"Missed sorry in interpolated string {interp_prefix}")
            self.assertTrue(any("sorry" in e for e in errs), f"interp={interp_prefix} errs={errs}")

        benign = (
            "namespace BenignUserBang\n"
            "def id! (x : String) : String := x\n"
            'def msg : String := id!"{ /- benign text"\n'
            "theorem valid_knockout : 1 + 1 = 2 := rfl\n"
            "end BenignUserBang\n"
        )
        ok_b, errs_b = m.check_gate2_pure_init_core(benign)
        self.assertTrue(ok_b, str(errs_b))

    def test_08_bare_interp_and_vacuous_true_knockout_rejection(self) -> None:
        for bare_payload in (
            'def x : Nat := by\n  dbg_trace "{(by sorry : Nat)}"\n  exact 1\ntheorem k_knockout : 1 = 1 := rfl\n',
            'def y : String := throwNamedError `err "{(by sorry : Nat)}"\ntheorem k_knockout : 1 = 1 := rfl\n',
            'def z : String := throwErrorAt @Syntax.missing "{(by sorry : Nat)}"\ntheorem k_knockout : 1 = 1 := rfl\n',
        ):
            ok_bare, errs_bare = m.check_gate2_pure_init_core(bare_payload)
            self.assertFalse(ok_bare, str(errs_bare))
            self.assertTrue(any("sorry" in e for e in errs_bare), str(errs_bare))

        vacuous_ko = (
            "namespace VacuousKnockout\n"
            "theorem real_thm : 2 + 2 = 4 := rfl\n"
            "theorem fake_knockout : True := trivial\n"
            "end VacuousKnockout\n"
        )
        ok_vac, errs_vac = m.check_gate2_pure_init_core(vacuous_ko)
        self.assertFalse(ok_vac, str(errs_vac))
        self.assertTrue(any("Vacuous True knockout" in e for e in errs_vac), str(errs_vac))


if __name__ == "__main__":
    unittest.main()
