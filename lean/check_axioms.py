import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Quot.sound"}
EXPECTED_THEOREMS = [
    "DruryPermanent.drury_n2_exact",
    "DruryPermanent.drury_n3_schur_identity",
    "DruryPermanent.drury_n3_inequality",
    "DruryPermanent.direct_sum_preserves_violation",
    "DruryPermanent.factorial_log_convexity",
    "DruryPermanent.christoffel_darboux_m2",
    "DruryPermanent.christoffel_darboux_m3_q1",
    "DruryPermanent.m2_charpoly_factor",
    "DruryPermanent.m_inf_tail_ratio_bound",
    "DruryPermanent.complex_n15_per_eq",
    "DruryPermanent.complex_n15_L_eq",
    "DruryPermanent.complex_n15_violation",
    "DruryPermanent.complex_n15_exact_ratio",
    "DruryPermanent.complex_rank2_all_n_ge_15",
    "DruryPermanent.complex_gaussian_int_n132_violation",
    "DruryPermanent.real_rank3_all_n_ge_73",
    "DruryPermanent.fallingNat_le_pow",
    "DruryPermanent.finite_to_bf_falling_factorial",
]

# 1. Source scan for forbidden keywords
forbidden = re.compile(r"\b(sorry|admit|native_decide|axiom)\b")
lean_files = list((ROOT / "DruryPermanent").glob("*.lean")) + [ROOT / "DruryPermanent.lean"]
for lf in lean_files:
    text = lf.read_text(encoding="utf-8")
    # Strip line and block comments before scanning
    text_nc = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text_nc = re.sub(r"--[^\n]*", "", text_nc)
    m = forbidden.search(text_nc)
    if m:
        print(f"ERROR: Forbidden token '{m.group(0)}' in {lf}")
        sys.exit(1)

# 2. Run lake env lean AuditAxioms.lean and audit every theorem
res = subprocess.run(
    ["lake", "env", "lean", "AuditAxioms.lean"],
    cwd=ROOT,
    capture_output=True,
    text=True,
    check=False,
)
print(res.stdout)
if res.stderr:
    print(res.stderr, file=sys.stderr)
if res.returncode != 0:
    print(f"ERROR: AuditAxioms.lean exited with {res.returncode}")
    sys.exit(res.returncode)

seen = set()
for line in res.stdout.splitlines():
    line = line.strip()
    if not line:
        continue
    m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
    if m_none:
        seen.add(m_none.group(1))
        continue
    m_ax = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
    if m_ax:
        name = m_ax.group(1)
        axioms = {a.strip() for a in m_ax.group(2).split(",") if a.strip()}
        extra = axioms - ALLOWED_AXIOMS
        if extra:
            print(f"ERROR: {name} uses disallowed axioms: {sorted(extra)}")
            sys.exit(1)
        seen.add(name)
        continue
    print(f"ERROR: Unexpected output line: {line}")
    sys.exit(1)

missing = [t for t in EXPECTED_THEOREMS if t not in seen]
if missing:
    print(f"ERROR: Missing audited theorems: {missing}")
    sys.exit(1)

print(f"LEAN_AXIOM_AUDIT_PASS ({len(seen)} theorems, axioms <= {{propext, Quot.sound}})")
