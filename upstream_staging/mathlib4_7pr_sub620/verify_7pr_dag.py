#!/usr/bin/env python3
"""End-to-End Compiler & Style Verifier for the 7-PR Sub-620-LOC `mathlib4` Staging DAG.

Compiles all 8 staged `.lean` files in dependency order via `lake env` + `lean` (`v4.36.0`)
using an isolated temporary `/tmp` `.olean` symlink overlay (`0` mutations to `.lake/`),
enforcing:
  - Every `Mathlib/` library module is `<= 620` LOC (`MAX_MATHLIB_LOC = 620`),
  - `0` lines exceed `100` Unicode codepoints (`MAX_LINE_CODEPOINTS = 100`),
  - `0` trailing-whitespace lines,
  - `0` `sorry` / `admit` / `sorryAx` / `native_decide` / `ofReduceBool`,
  - `0` compiler warnings (`-E warning`) and `autoImplicit = false`,
  - `0` `MeasureTheory` imports across the Master Theorem 3-PR DAG (`PR_M1..PR_M3`),
  - `0` `AkraBazzi` imports in `PR_M1` (`LogPowerSum.lean`),
  - Writes `results/mathlib4_7pr_sub620_audit.json`.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
from typing import Any

STAGING_DIR = Path(__file__).resolve().parent
PROJECT_ROOT = STAGING_DIR.parents[1]
RESULTS_PATH = PROJECT_ROOT / "results" / "mathlib4_7pr_sub620_audit.json"

MAX_MATHLIB_LOC = 620
MAX_LINE_CODEPOINTS = 100
FORBIDDEN_RE = re.compile(r"\b(?:sorry|admit|sorryAx|native_decide|ofReduceBool)\b")

DAG_SPECS: tuple[dict[str, Any], ...] = (
    {
        "pr_id": "PR_M1",
        "track": "master_theorem_3pr_dag",
        "pr_dir": "pr_m1_log_power_sum",
        "rel_module_path": "Mathlib/Analysis/Asymptotics/LogPowerSum.lean",
        "module_name": "Mathlib.Analysis.Asymptotics.LogPowerSum",
        "depends_on": [],
        "is_mathlib_library": True,
        "forbid_measure_theory": True,
        "forbid_akrabazzi": True,
    },
    {
        "pr_id": "PR_M2",
        "track": "master_theorem_3pr_dag",
        "pr_dir": "pr_m2_akra_bazzi_perturbations",
        "rel_module_path": "Mathlib/Computability/AkraBazzi/AkraBazziPerturbations.lean",
        "module_name": "Mathlib.Computability.AkraBazzi.AkraBazziPerturbations",
        "depends_on": [],
        "is_mathlib_library": True,
        "forbid_measure_theory": True,
        "forbid_akrabazzi": False,
    },
    {
        "pr_id": "PR_M3",
        "track": "master_theorem_3pr_dag",
        "pr_dir": "pr_m3_master_theorem",
        "rel_module_path": "Mathlib/Computability/AkraBazzi/MasterTheorem.lean",
        "module_name": "Mathlib.Computability.AkraBazzi.MasterTheorem",
        "depends_on": ["PR_M1", "PR_M2"],
        "is_mathlib_library": True,
        "forbid_measure_theory": True,
        "forbid_akrabazzi": False,
    },
    {
        "pr_id": "PR_R1",
        "track": "ramanujan_carlson_4pr_dag",
        "pr_dir": "pr_r1_sine_and_phragmen_lindelof",
        "rel_module_path": "Mathlib/Analysis/Complex/SineAndPhragmenLindelof.lean",
        "module_name": "Mathlib.Analysis.Complex.SineAndPhragmenLindelof",
        "depends_on": [],
        "is_mathlib_library": True,
        "forbid_measure_theory": False,
        "forbid_akrabazzi": True,
    },
    {
        "pr_id": "PR_R2",
        "track": "ramanujan_carlson_4pr_dag",
        "pr_dir": "pr_r2_carlson_uniqueness",
        "rel_module_path": "Mathlib/Analysis/Complex/Carlson.lean",
        "module_name": "Mathlib.Analysis.Complex.Carlson",
        "depends_on": ["PR_R1"],
        "is_mathlib_library": True,
        "forbid_measure_theory": False,
        "forbid_akrabazzi": True,
    },
    {
        "pr_id": "PR_R3",
        "track": "ramanujan_carlson_4pr_dag",
        "pr_dir": "pr_r3_hardy_strip_master",
        "rel_module_path": "Mathlib/Analysis/MellinTransform/RamanujanMaster.lean",
        "module_name": "Mathlib.Analysis.MellinTransform.RamanujanMaster",
        "depends_on": ["PR_R1"],
        "is_mathlib_library": True,
        "forbid_measure_theory": False,
        "forbid_akrabazzi": True,
    },
    {
        "pr_id": "PR_R4",
        "track": "ramanujan_carlson_4pr_dag",
        "pr_dir": "pr_r4_borel_ramanujan_master",
        "rel_module_path": "Mathlib/Analysis/MellinTransform/BorelRamanujan.lean",
        "module_name": "Mathlib.Analysis.MellinTransform.BorelRamanujan",
        "depends_on": ["PR_R2", "PR_R3"],
        "is_mathlib_library": True,
        "forbid_measure_theory": False,
        "forbid_akrabazzi": True,
    },
    {
        "pr_id": "PR_R4_TEST",
        "track": "ramanujan_carlson_4pr_dag",
        "pr_dir": "pr_r4_borel_ramanujan_master",
        "rel_module_path": "MathlibTest/RamanujanMasterTest.lean",
        "module_name": "MathlibTest.RamanujanMasterTest",
        "depends_on": ["PR_R4"],
        "is_mathlib_library": False,
        "forbid_measure_theory": False,
        "forbid_akrabazzi": True,
    },
)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i, n, depth, in_str = 0, len(src), 0, False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth == 0 and not in_str and ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if not in_str and ch == "/" and nxt == "-":
            depth += 1
            i += 2
            continue
        if depth > 0 and ch == "-" and nxt == "/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            if ch == '"' and (i == 0 or src[i - 1] != "\\"):
                in_str = not in_str
            out.append(ch)
        i += 1
    return "".join(out)


def _build_mathlib_olean_overlay(mathlib_lib: Path, tmp_lib: Path, writable_rel_dirs: list[str]) -> None:
    real_dirs: set[Path] = set()
    for rd in writable_rel_dirs:
        p = Path(rd)
        for anc in (p, *p.parents):
            if str(anc) != ".":
                real_dirs.add(anc)

    def _populate(rel: Path) -> None:
        src = mathlib_lib / rel
        dst = tmp_lib / rel
        dst.mkdir(parents=True, exist_ok=True)
        if not src.is_dir():
            return
        for child in src.iterdir():
            crel = rel / child.name
            if crel in real_dirs:
                _populate(crel)
            else:
                (tmp_lib / crel).symlink_to(child)

    _populate(Path("Mathlib"))
    for rd in writable_rel_dirs:
        (tmp_lib / rd).mkdir(parents=True, exist_ok=True)


def _static_audit_file(spec: dict[str, Any], file_path: Path) -> dict[str, Any]:
    raw_bytes = file_path.read_bytes()
    text = raw_bytes.decode("utf-8")
    lines = text.splitlines()
    loc = len(lines)
    max_line_len = max((len(ln) for ln in lines), default=0)
    over_100 = [
        {"line": idx + 1, "codepoints": len(ln)}
        for idx, ln in enumerate(lines)
        if len(ln) > MAX_LINE_CODEPOINTS
    ]
    trailing_ws = [idx + 1 for idx, ln in enumerate(lines) if ln.endswith((" ", "\t", "\r"))]
    stripped = _strip_lean_comments(text)
    forbidden = sorted(set(FORBIDDEN_RE.findall(stripped)))
    has_module = bool(re.search(r"(?m)^module\s*$", stripped))
    has_algotheorems = "AlgoTheorems" in stripped
    has_measure_theory = bool(re.search(r"\bMeasureTheory\b", stripped))
    has_akrabazzi = bool(re.search(r"\bAkraBazzi", stripped))

    loc_ok = (loc <= MAX_MATHLIB_LOC) if spec["is_mathlib_library"] else True
    mt_violation = bool(spec["forbid_measure_theory"] and has_measure_theory)
    ab_violation = bool(spec["forbid_akrabazzi"] and has_akrabazzi)

    static_ok = (
        loc_ok
        and len(over_100) == 0
        and len(trailing_ws) == 0
        and len(forbidden) == 0
        and has_module
        and not has_algotheorems
        and not mt_violation
        and not ab_violation
    )
    return {
        "pr_id": spec["pr_id"],
        "track": spec["track"],
        "pr_dir": spec["pr_dir"],
        "module_name": spec["module_name"],
        "is_mathlib_library": spec["is_mathlib_library"],
        "depends_on": list(spec["depends_on"]),
        "file": str(file_path.relative_to(PROJECT_ROOT)),
        "lines": loc,
        "loc_cap": MAX_MATHLIB_LOC if spec["is_mathlib_library"] else None,
        "loc_within_cap": loc_ok,
        "max_line_codepoints": max_line_len,
        "lines_over_100_codepoints": over_100,
        "trailing_whitespace_lines": trailing_ws,
        "forbidden_tokens": forbidden,
        "has_module_header": has_module,
        "contains_local_algotheorems_ref": has_algotheorems,
        "measure_theory_free": not has_measure_theory,
        "unexpected_measure_theory_import": mt_violation,
        "unexpected_akrabazzi_import": ab_violation,
        "sha256": _sha256_bytes(raw_bytes),
        "static_style_ok": static_ok,
    }


def main() -> int:
    t_start = time.perf_counter()
    base_lp = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=PROJECT_ROOT,
        text=True,
    ).strip()
    lean_bin = subprocess.check_output(
        ["lake", "env", "which", "lean"],
        cwd=PROJECT_ROOT,
        text=True,
    ).strip()
    lean_ver = subprocess.check_output([lean_bin, "--version"], text=True).strip().splitlines()[0]

    mathlib_lib = PROJECT_ROOT / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean"
    if not mathlib_lib.is_dir():
        raise RuntimeError("Mathlib build cache `.lake/packages/mathlib/.lake/build/lib/lean` not found.")

    writable_rel_dirs = sorted(
        {str(Path(sp["rel_module_path"]).parent) for sp in DAG_SPECS}
    )

    tmp_base = Path("/tmp") if Path("/tmp").is_dir() else None
    records: list[dict[str, Any]] = []
    all_ok = True

    with tempfile.TemporaryDirectory(prefix="mathlib4_7pr_dag_", dir=tmp_base) as td:
        tmp_lib = Path(td) / "lib"
        _build_mathlib_olean_overlay(mathlib_lib, tmp_lib, writable_rel_dirs)
        compile_env = dict(os.environ)
        compile_env["LEAN_PATH"] = f"{tmp_lib}:{base_lp}"
        compile_env.setdefault("LEAN_NUM_THREADS", "2")

        for spec in DAG_SPECS:
            pr_root = STAGING_DIR / spec["pr_dir"]
            src_file = pr_root / spec["rel_module_path"]
            if not src_file.is_file():
                raise FileNotFoundError(f"Missing staged Lean file: {src_file.relative_to(PROJECT_ROOT)}")

            rec = _static_audit_file(spec, src_file)
            out_olean = (tmp_lib / spec["rel_module_path"]).with_suffix(".olean")
            out_olean.parent.mkdir(parents=True, exist_ok=True)

            t0 = time.perf_counter()
            proc = subprocess.run(
                [
                    lean_bin,
                    "-j",
                    "2",
                    "-DautoImplicit=false",
                    "-E",
                    "warning",
                    "-R",
                    str(pr_root),
                    str(src_file),
                    "-o",
                    str(out_olean),
                ],
                cwd=PROJECT_ROOT,
                env=compile_env,
                capture_output=True,
                text=True,
                check=False,
            )
            elapsed_s = round(time.perf_counter() - t0, 3)
            diag_raw = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
            diag = diag_raw.replace(str(PROJECT_ROOT) + "/", "")
            compile_ok = proc.returncode == 0 and out_olean.is_file() and diag_raw == ""

            rec["compile_ok"] = compile_ok
            rec["compile_exit_code"] = proc.returncode
            rec["compile_seconds"] = elapsed_s
            rec["compiler_diagnostics"] = diag[:600] if diag else ""
            rec["olean_bytes"] = out_olean.stat().st_size if out_olean.is_file() else 0

            step_ok = bool(rec["static_style_ok"] and compile_ok)
            rec["verified"] = step_ok
            if not step_ok:
                all_ok = False
            records.append(rec)
            status_str = "PASS" if step_ok else "FAIL"
            print(
                f"[{status_str}] {rec['pr_id']:10s} | {rec['lines']:3d} LOC | "
                f"max_col={rec['max_line_codepoints']:3d} | {elapsed_s:5.2f}s | {rec['module_name']}"
            )
            if diag:
                print(diag, file=sys.stderr)

    mathlib_modules = [r for r in records if r["is_mathlib_library"]]
    test_modules = [r for r in records if not r["is_mathlib_library"]]
    total_s = round(time.perf_counter() - t_start, 3)

    summary = {
        "schema": "mathlib4_7pr_sub620_audit_v1",
        "git_push_executed": False,
        "gh_pr_created": False,
        "lean_version": lean_ver,
        "all_checks_passed": all_ok,
        "total_prs_staged": 7,
        "total_files_compiled": len(records),
        "mathlib_library_modules_count": len(mathlib_modules),
        "mathlib_test_modules_count": len(test_modules),
        "max_mathlib_loc_cap": MAX_MATHLIB_LOC,
        "observed_max_mathlib_loc": max((r["lines"] for r in mathlib_modules), default=0),
        "max_line_codepoints_cap": MAX_LINE_CODEPOINTS,
        "observed_max_line_codepoints": max((r["max_line_codepoints"] for r in records), default=0),
        "total_sorry_or_forbidden_tokens": sum(len(r["forbidden_tokens"]) for r in records),
        "total_compiler_warnings": sum(1 for r in records if r["compiler_diagnostics"]),
        "master_theorem_dag_zero_measure_theory": all(
            r["measure_theory_free"] for r in records if r["track"] == "master_theorem_3pr_dag"
        ),
        "total_verification_seconds": total_s,
        "modules": records,
    }

    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\nAudit receipt written to {RESULTS_PATH.relative_to(PROJECT_ROOT)} (all_checks_passed={all_ok}).")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
