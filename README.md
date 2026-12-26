# A zero-capacity qubit channel raises the quantum capacity of the four-dimensional platypus channel

John Tripodo · December 2026

One joint use invokes M4 once and the qubit half-damping channel once. The formal result gives a strict gain greater than 0.007312 qubits per joint use. The exact M4 capacity remains undetermined by this argument.

## Replay from the extracted root

Use Elan with Lean 4.36.0 and Python 3. The manifest pins Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842. First-time dependency downloads require network access. SymPy is needed only for the physical check. These commands assume a Linux shell with sha256sum.

```sh
sha256sum -c SHA256SUMS
python3 audit.py
lake exe cache get
lake build
lake build Challenge
lake env lean -j1 --trust=0 -DwarningAsError=true Verify.lean
lake env lean -j1 --trust=0 -DwarningAsError=true BellBridge.lean
python3 verify_numeric.py
python3 -m venv .venv
.venv/bin/python -m pip install sympy==1.14.0
.venv/bin/python verify_physical.py
lake comparator
```

Use a machine with sufficient disk for Mathlib. The final command requires a working bubblewrap sandbox. The eight intentional proof placeholders in Challenge are problem statements. No solution imports Challenge. Verify prints 17 axiom reports, including supporting results. BellBridge prints four more. The permitted axioms are propext, Classical.choice and Quot.sound.

## Scope

The [theorem map](THEOREMS.md) and [JSON version](theorem-map.json) connect the manuscript to 17 declarations. The protected Lake Comparator accepted exports for the eight configured targets with the default kernel. The four supplementary declarations are checked separately with Lean. This package preserves the exact protected solution, challenge, dependencies and configuration. It does not claim a protected comparison of the supplement, a venue decision or human review.

AI systems assisted mathematical development, proof formalization, checking and writing under the author's direction.
