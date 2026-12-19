import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

MARKER = "<!-- clankermux-benchmark:v1 "
MARGIN = 5

SECTIONS = {
    "Idle cost": (4, "Idle sessions"),
    "Control": (2, "Operation"),
    "Stream throughput": (3, "Carrier"),
    "Marker lookup": (4,),
    "plain log, 10,000 lines": (16, "Operation"),
    "ANSI + UTF-8 log, 10,000 lines": (16, "Operation"),
    "Read latency": (4, "Session", "Scope"),
    "Restored plain log": (2, "Operation"),
    "Restored ANSI + UTF-8 log": (2, "Operation"),
    "Carrier latency": (8, "Operation"),
    "WebSocket control": (3, "Build", "Operation"),
    "WebSocket flood": (3, "Clients"),
    "WASM write and pack": (9, "Size", "Style"),
    "Chromium": (6, "Workload"),
}


def measurements(report):
    values = {}
    counts = dict.fromkeys(SECTIONS, 0)

    def add(key, value):
        if not re.fullmatch(r"[\w +,./()×-]{1,120}", key) or key in values:
            raise ValueError(f"{section}: invalid or duplicate measurement")
        if not (key.endswith("(MiB/s)") and value == "GAP") and not re.fullmatch(
            r"\d{1,9}(?:\.\d{1,6})?", value
        ):
            raise ValueError(f"{section}: invalid measurement value")
        values[key] = value

    section = ""
    for line in report.splitlines():
        if line.startswith("## "):
            section = line[3:].split(" (")[0].removesuffix(" over Unix")
            columns = []
        elif section not in SECTIONS:
            continue
        elif section == "Marker lookup":
            if match := re.fullmatch(r"- (\d+) markers: (\d+\.\d+) ns", line):
                add(f"Marker lookup / {match[1]} (ns)", match[2])
                counts[section] += 1
        elif line.startswith("| "):
            if not line.endswith("|"):
                raise ValueError(f"{section}: truncated table")
            cells = [cell.strip() for cell in line[1:-1].split("|")]
            if not columns:
                columns = cells
                if len(set(columns)) != len(columns):
                    raise ValueError(f"{section}: duplicate column")
                if section == "WebSocket flood" and "Busy p95 ms" not in columns:
                    raise ValueError(f"{section}: missing busy latency column")
                continue
            if cells[0] == "---":
                continue
            canvas = section == "Chromium" and cells[0].startswith(("pack ", "draw "))
            if len(cells) != (4 if canvas else len(columns)):
                raise ValueError(f"{section}: incomplete row")
            row = dict(zip(columns, cells))
            workload = [row.get(field) for field in SECTIONS[section][1:]]
            if not all(workload):
                raise ValueError(f"{section}: missing workload")
            label = f"{section} / {' '.join(workload)}"
            if section in ("Stream throughput", "WebSocket flood"):
                rate = row.get("MiB/s", "")
                add(f"{label} (MiB/s)", rate)
                if section == "WebSocket flood" and rate != "GAP":
                    add(f"{label} busy p95 (ms)", row["Busy p95 ms"])
            elif section == "Idle cost":
                add(f"{label} (MiB)", row.get("RSS", "").removesuffix(" MiB"))
            elif section == "WASM write and pack":
                add(f"{label} (ms/frame)", row.get("Median ms/frame", ""))
            else:
                unit = "µs" if section == "WebSocket control" else "ms"
                add(f"{label} ({unit})", row.get("p50", ""))
                if section == "Chromium":
                    add(f"{label} p95 (ms)", row.get("p95", ""))
            counts[section] += 1
    for name, (expected, *_) in SECTIONS.items():
        if counts[name] != expected:
            raise ValueError(f"{name}: expected {expected} rows, got {counts[name]}")
    return values


def better(key, current, previous):
    if key.endswith("(MiB/s)"):
        return current > previous
    return current < previous


def baseline(pulls):
    best = {}
    for pull in pulls:
        prefix = f"{MARKER}{pull['headRefOid']} -->"
        for comment in pull["comments"]:
            if not comment["body"].startswith(prefix):
                continue
            for key, text in re.findall(
                r"^\| ([^|\n]+) \| ([0-9.]+) \|", comment["body"], re.MULTILINE
            ):
                value = float(text)
                if value > 0 and (key not in best or better(key, value, best[key][0])):
                    best[key] = value, pull["number"]
    return best


def comment(sha, url, values, best, *, incomplete=False):
    title = f"### Benchmarks for `{sha[:8]}` · [Actions summary]({url})"
    if not values:
        failure = "Incomplete benchmark report" if incomplete else "Measurements failed"
        return f"{MARKER}failed -->\n{title}\n\n⚠️ {failure}. See the run log for details."
    warnings = []
    rows = []
    records = 0
    for key, text in values.items():
        previous = change = "—"
        if key in best:
            target, number = best[key]
            previous = f"{target:g} (#{number})"
        if text == "GAP":
            warnings.append((float("inf"), f"{key} had a stream gap"))
            change = "⚠️ Incomplete"
        elif key in best:
            value = float(text)
            delta = round((value / target - 1) * 100, 8)
            change = f"{delta:+.1f}%"
            if better(key, value, target):
                records += 1
                change += " better"
            elif abs(delta) >= MARGIN:
                warnings.append((abs(delta), f"{key} {change}"))
                change = f"⚠️ {change}"
        rows.append(f"| {key} | {text} | {previous} | {change} |")
    lines = [f"{MARKER}{sha} -->", title, ""]
    if warnings:
        worst = sorted(warnings, reverse=True)[:3]
        lines.append(f"⚠️ **Warnings ({len(warnings)})** · " + " · ".join(text for _, text in worst))
    elif best:
        lines.append("No regressions at the warning threshold.")
    if best:
        lines.extend(["", f"Improvements over merged results · {records}"])
    else:
        lines.extend(["", "No merged baseline yet. This run can establish it on merge."])
    lines.extend(
        [
            "",
            (
                "Each best comes from a labeled PR merged into main. Latencies are medians unless marked p95. "
                f"A drop in MiB/s or a rise in latency or memory of at least {MARGIN}% triggers a warning. "
                "Rerun to confirm on shared runners."
            ),
            "",
            "<details><summary>Latency, throughput and idle memory</summary>",
            "",
            "| Workload | Current | Best | Change |",
            "| --- | ---: | ---: | ---: |",
            *rows,
            "",
            "</details>",
        ]
    )
    return "\n".join(lines)


def gh(*args):
    return subprocess.check_output(["gh", *args], text=True)


def pages(endpoint, query, *args):
    result = gh("api", endpoint, "--paginate", "--jq", query, *args)
    return [json.loads(line) for line in result.split("\n") if line]


def comments(repo, number):
    return pages(
        f"repos/{repo}/issues/{number}/comments?per_page=100",
        '.[] | select(.user.login == "github-actions[bot]") | {id,body}',
    )


def merged(repo):
    owner, name = repo.split("/")
    query = """
    query($owner:String!, $name:String!, $endCursor:String) {
      repository(owner:$owner, name:$name) {
        pullRequests(states:MERGED, baseRefName:"main", labels:["benchmark"], first:25, after:$endCursor) {
          pageInfo { hasNextPage endCursor }
          nodes {
            headRefOid number
            comments(first:30) {
              pageInfo { hasNextPage }
              nodes { author { login } body }
            }
          }
        }
      }
    }
    """
    pulls = pages(
        "graphql",
        ".data.repository.pullRequests.nodes[]",
        "-f",
        f"query={query}",
        "-f",
        f"owner={owner}",
        "-f",
        f"name={name}",
    )
    for pull in pulls:
        page = pull["comments"]
        if page["pageInfo"]["hasNextPage"]:
            reports = comments(repo, pull["number"])
        else:
            reports = [
                item
                for item in page["nodes"]
                if (item["author"] or {}).get("login") == "github-actions"
            ]
        yield {**pull, "comments": reports}


def publish(repo, number, sha, run_id, result):
    root = f"repos/{repo}"
    pull = json.loads(gh("api", f"{root}/pulls/{number}"))
    if pull["head"]["sha"] != sha or (pull["state"] != "open" and not pull["merged"]):
        return
    if not any(label["name"] == "benchmark" for label in pull["labels"]):
        return
    existing = next(
        (item for item in comments(repo, number) if item["body"].startswith(MARKER)), None
    )
    if pull["state"] == "closed" and existing and existing["body"].startswith(f"{MARKER}{sha} -->"):
        return
    values = {}
    invalid = None
    if result == "success":
        with tempfile.TemporaryDirectory() as directory:
            gh("run", "download", str(run_id), "-R", repo, "-n", "measurements", "-D", directory)
            try:
                values = measurements((Path(directory) / "measure.md").read_text())
            except (ValueError, FileNotFoundError) as error:
                invalid = error
    url = f"https://github.com/{repo}/actions/runs/{run_id}"
    best = baseline(merged(repo)) if values else {}
    body = comment(sha, url, values, best, incomplete=invalid is not None)
    if existing:
        gh("api", "-X", "PATCH", f"{root}/issues/comments/{existing['id']}", "-f", f"body={body}")
    else:
        gh("api", "-X", "POST", f"{root}/issues/{number}/comments", "-f", f"body={body}")
    if invalid:
        raise invalid


def main():
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    repo = os.environ["GITHUB_REPOSITORY"]
    if "pull_request" in event:
        publish(
            repo,
            event["number"],
            event["pull_request"]["head"]["sha"],
            os.environ["GITHUB_RUN_ID"],
            os.environ["RESULT"],
        )
        return
    run = event["workflow_run"]
    jobs = json.loads(gh("api", f"repos/{repo}/actions/runs/{run['id']}/jobs"))["jobs"]
    result = next(job["conclusion"] for job in jobs if job["name"] == "measure")
    if result in ("skipped", "cancelled"):
        return
    sha = run["head_sha"]
    for pull in json.loads(gh("api", f"repos/{repo}/commits/{sha}/pulls")):
        if pull["head"]["repo"] and pull["head"]["repo"]["id"] == run["head_repository"]["id"]:
            publish(repo, pull["number"], sha, run["id"], result)


if __name__ == "__main__":
    main()
