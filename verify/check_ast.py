#!/usr/bin/env python3
"""Strict AST (0, 0, 0) verifier for verify_zero_float.py."""
import ast
import sys
from pathlib import Path

FORBIDDEN_IMPORTS = {
    "numpy", "scipy", "mpmath", "decimal", "cmath", "statistics", "random",
}
FORBIDDEN_MATH_ATTRS = {
    "sqrt", "exp", "log", "log2", "log10", "sin", "cos", "tan",
    "pi", "e", "inf", "nan", "pow", "ldexp", "frexp", "fabs",
    "lgamma", "gamma", "erf", "erfc", "hypot", "fsum", "prod",
}

def check_file(path: Path) -> tuple[int, int, int]:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    float_literals = 0
    float_calls = 0
    forbidden_imports = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_MATH_ATTRS:
                if isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    forbidden_imports += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    forbidden_imports += 1
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in FORBIDDEN_IMPORTS:
                forbidden_imports += 1
            elif mod == "math":
                for alias in node.names:
                    if alias.name in FORBIDDEN_MATH_ATTRS:
                        forbidden_imports += 1

    return float_literals, float_calls, forbidden_imports

if __name__ == "__main__":
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / "verify_zero_float.py"
    counts = check_file(target)
    print(f"AST check ({target.name}): float_literals={counts[0]}, float_calls={counts[1]}, forbidden_imports={counts[2]}")
    assert counts == (0, 0, 0), f"AST zero-float gate FAILED: {counts}"
    print("AST_ZERO_FLOAT_PASS")