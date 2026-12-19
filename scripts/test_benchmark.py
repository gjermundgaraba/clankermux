import json
import unittest
from pathlib import Path
from unittest.mock import patch

import benchmark

REPORT = """## WebSocket flood (64 MiB, 1 MiB ring)
| Clients | MiB/s | Idle p95 ms | Busy echoes | Busy p95 ms |
| --- | --- | --- | --- | --- |
| 1 with log off | 100 | 1.0 | 30 | 5.4 |
| 1 with log on | GAP | — | — | — |

## Chromium (ms)
| Workload | p50 | p95 | p99 |
| --- | --- | --- | --- |
| idle | 10.00 | 12.00 | 15.00 |
"""


@patch.object(benchmark, "SECTIONS", {"WebSocket flood": (2, "Clients"), "Chromium": (1, "Workload")})
class BenchmarkTests(unittest.TestCase):
    def test_merged_comments_keep_each_best_and_ignore_gaps_and_stale_heads(self):
        def pull(number, rate, latency, sha="abc"):
            data = {"rate (MiB/s)": rate, "typing (ms)": latency}
            body = benchmark.comment(sha, "run", data, {})
            return {"number": number, "headRefOid": "abc", "comments": [{"body": body}]}

        best = benchmark.baseline(
            [
                pull(1, "100", "11"),
                pull(2, "90", "10"),
                pull(3, "GAP", "13"),
                pull(4, "200", "1", "old"),
            ]
        )
        self.assertEqual(best, {"rate (MiB/s)": (100, 1), "typing (ms)": (10, 2)})

    def test_margin_is_inclusive_and_direction_depends_on_unit(self):
        values = benchmark.measurements(REPORT)
        initial = benchmark.comment("abc", "url", values, {})
        self.assertIn("No merged baseline", initial)
        self.assertIn("stream gap", initial)
        best = benchmark.baseline(
            [{"number": 1, "headRefOid": "abc", "comments": [{"body": initial}]}]
        )
        self.assertEqual(len(best), 4)
        for rate, latency, warnings in [(95, 10.5, 3), (96, 10.49, 1), (110, 9, 1)]:
            changed = REPORT.replace("| 100 |", f"| {rate} |").replace("10.00", str(latency))
            body = benchmark.comment("def", "url", benchmark.measurements(changed), best)
            self.assertIn(f"Warnings ({warnings})", body)

    def test_unexpected_markdown_cannot_become_a_measurement(self):
        with self.assertRaisesRegex(ValueError, "invalid or duplicate measurement"):
            benchmark.measurements(REPORT.replace("idle", "@someone"))

    @patch("benchmark.gh")
    def test_incomplete_reports_replace_success_without_setting_a_baseline(self, gh):
        def api(*args):
            if args[0] == "run":
                (Path(args[-1]) / "measure.md").write_text(report)
            if args[1].endswith("pulls/1"):
                return '{"head":{"sha":"abc"},"state":"open","labels":[{"name":"benchmark"}]}'
            if args[1].endswith("comments?per_page=100"):
                return '{"id":42,"body":"<!-- clankermux-benchmark:v1 old -->"}'
            return ""

        gh.side_effect = api
        for report in [
            REPORT.split("## Chromium")[0],
            REPORT.replace("| 1 with log on | GAP | — | — | — |", ""),
            REPORT.replace("Busy p95 ms", "Busy latency").replace("100 |", "GAP |"),
            REPORT.replace("| idle |", "|  |"),
            REPORT.replace("Clients", "Count"),
            REPORT.replace("p99", "p50"),
            REPORT.replace("5.4 |", "GAP |"),
            REPORT.replace("12.00 | 15.00 |", "12.00 |"),
            REPORT.replace("15.00 |", "15.0"),
        ]:
            with self.subTest(report=report):
                with self.assertRaises(ValueError):
                    benchmark.publish("org/repo", 1, "abc", 2, "success")
                self.assertIn("PATCH", gh.call_args.args)
                self.assertIn("clankermux-benchmark:v1 failed", gh.call_args.args[-1])
                self.assertIn("Incomplete benchmark report", gh.call_args.args[-1])

    @patch("benchmark.gh")
    def test_stale_or_unlabeled_runs_cannot_replace_a_comment(self, gh):
        gh.side_effect = [
            '{"head":{"sha":"abc"},"state":"open","labels":[]}',
            '{"head":{"sha":"old"},"state":"open","labels":[{"name":"benchmark"}]}',
            '{"head":{"sha":"abc"},"state":"closed","merged":false,"labels":[{"name":"benchmark"}]}',
        ]
        for _ in range(3):
            benchmark.publish("org/repo", 1, "abc", 2, "success")
        self.assertEqual(gh.call_count, 3)

    @patch("benchmark.gh")
    def test_merge_during_measurement_preserves_the_result(self, gh):
        closed = {
            "head": {"sha": "abc"},
            "state": "closed",
            "merged": True,
            "labels": [{"name": "benchmark"}],
        }

        def api(*args):
            if args[0] == "run":
                (Path(args[-1]) / "measure.md").write_text(REPORT)
            if args[1].endswith("pulls/1"):
                return json.dumps(closed)
            return ""

        gh.side_effect = api
        benchmark.publish("org/repo", 1, "abc", 2, "success")
        self.assertIn("POST", gh.call_args.args)
        self.assertIn("clankermux-benchmark:v1 abc", gh.call_args.args[-1])

    @patch("benchmark.gh")
    def test_failed_run_updates_the_existing_bot_comment(self, gh):
        gh.side_effect = [
            '{"head":{"sha":"abc"},"state":"open","labels":[{"name":"benchmark"}]}',
            '{"id":42,"body":"<!-- clankermux-benchmark:v1 old -->"}\n',
            "",
        ]
        benchmark.publish("org/repo", 1, "abc", 2, "failure")
        self.assertIn("PATCH", gh.call_args.args)
        self.assertIn("repos/org/repo/issues/comments/42", gh.call_args.args)
        self.assertIn("Measurements failed", gh.call_args.args[-1])
