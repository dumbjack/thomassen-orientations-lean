# `thomassen-orientations-lean`

> To the best of our knowledge as of December 18, 2026, this is the **first publicly available Lean 4 formalization** of Theorem 1.2 of Garamvölgyi, Jordán, Király and Villányi on k-strong orientations of 320k²-connected graphs.

Unconditional Lean 4 formalization of **Theorem 1.2** (and **Theorem 1.6** for all $d \ge 3, t \ge 2$) of:

> Dániel Garamvölgyi, Tibor Jordán, Csaba Király, and Soma Villányi, *Highly connected orientations from edge-disjoint rigid subgraphs*, Forum of Mathematics, Pi, 13 (2025), e11. DOI: `10.1017/fmp.2025.4`, arXiv: [`2401.12670v3`](https://arxiv.org/abs/2401.12670v3).

**Human-directed project · AI-generated Lean proofs**

Hong Haomiao (洪浩淼, [@dumbjack](https://github.com/dumbjack)) selected the problem, defined the criteria for ranking research problems, and organized the multi-agent workflow. He maintains this repository and provided the computing resources and model budget.

AI agents generated the Lean proofs for Theorems 1.2 and 1.6 of Garamvölgyi, Jordán, Király and Villányi in the ranges stated above. The maintainer relies on the reported mechanical checks. He has not independently reviewed the mathematical argument and does not claim to understand the full proof.

Licensed under **Apache-2.0**.

## Main Declarations

All declarations live in `namespace Thomassen`.

Frozen target statement in [`src/Targets.lean`](src/Targets.lean) (SHA-256 `721128bcb5533a2ec33eb81268fbc874114a199f91d3acdd43125eea68f66cc5`):

```lean
def Theorem1_2 (G : SimpleGraph V) (k : ℕ) : Prop :=
  0 < k → IsVertexKConnected G (320*k^2) →
    ∃ A : V → V → Prop, IsOrientation G A ∧ IsVertexKStronglyConnected A k
```

Public declarations proved in [`src/Theorem1_2_Final.lean`](src/Theorem1_2_Final.lean):

```lean
noncomputable def rigidityPackingSystem (d t : ℕ) (hd : 3 ≤ d) (ht : 2 ≤ t) :
    MatroidUnionPackingSystem.{u} d t

theorem theorem16_rigidity_packing {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d t : ℕ) (hd : 3 ≤ d) (ht : 2 ≤ t)
    (hG : IsVertexKConnected G (10 * t * d * (d + 1))) :
    ∃ H : Fin t → SimpleGraph V,
      (∀ i, H i ≤ G) ∧
      (∀ i j, i ≠ j → ∀ u v, (H i).Adj u v → ¬ (H j).Adj u v) ∧
      (∀ i [Fintype (H i).edgeSet],
        IsGenericRigidityIndep d (H i).edgeFinset ∧ HasSparseRankSize (H i) d)

theorem sparsePacking_of_connected {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (hd : 3 ≤ d)
    (hG : IsVertexKConnected G (20 * d * (d + 1))) : SparsePacking G d

theorem theorem1_2_unconditional {V : Type u} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) : Theorem1_2 G k
```

## Core Definitions

- [`src/Orientation.lean`](src/Orientation.lean):
  - `IsOrientation G A`: every arc is an edge of `G`, and every undirected edge of `G` is oriented in exactly one direction.
  - `IsVertexKStronglyConnected A k`: `k < Fintype.card V`, and deleting any `S : Finset V` with `S.card < k` leaves the induced digraph strongly connected (`Relation.ReflTransGen`).
  - `IsVertexKConnected G k`: defined as `IsVertexKStronglyConnected G.Adj k`.
- [`src/MainReduction.lean`](src/MainReduction.lean):
  - `rigidityDeficit d := (d + 1).choose 2`.
  - `HasSparseRankSize G d`: total edge count `Fintype.card G.edgeSet + rigidityDeficit d = d * Fintype.card V`, and for every `X : Finset V` with `d ≤ X.card`, `edgeCount G X + rigidityDeficit d ≤ d * X.card`.
  - `SparsePacking G d`: two edge-disjoint spanning subgraphs `G₁, G₂ ≤ G` each satisfying `HasSparseRankSize · d`.
- [`src/RigidityBase.lean`](src/RigidityBase.lean):
  - `IsGenericRigidityIndep d F`: existence of a configuration `p : V → Fin d → ℝ` at which the edge set `F` is independent in the rigidity matrix (`IsRigidityIndepAt p F`).

## Scope & Exclusions

- **Included**: `src/` contains the exact **35-file** transitive import closure of `Theorem1_2_Final.lean` (**11,620** lines total), keeping flat top-level module names without altering any Lean source file or `Targets.lean`.
- **Not included**:
  - Standalone boundary cases of Theorem 1.6 (`d ∈ {1, 2}` and `t = 1`), which are not required for Theorem 1.2 (the reduction uses `RobbinsTheorem` for `k = 1` and `d = 4k - 4 ≥ 4, t = 2` for `k ≥ 2`).
  - Phase-2 Theorem 1.8 (edge-disjoint `d`-rigid spanning subgraph plus spanning tree; Kriesell's conjecture).
  - Five auxiliary files from the working workspace outside the `Theorem1_2_Final` closure (316 lines total: `Audit.lean`, `IntegrationAudit.lean`, `ConnectivityMinDeg.lean`, `DeterministicWitness.lean`, `PermExpectation.lean`).
  - Local build artifacts, upstream reference checkouts, and seed archives.

## Toolchain & Verification Status

- **Lean**: `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Mathlib**: [`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) (pinned with transitive dependencies in `lake-manifest.json`)
- **Compilation**: `Theorem1_2_Final.lean` compiled with exit code `0`, `0` errors, and `22` deprecation/linter warnings (recorded in [`evidence/final_theorem1_2_audit.json`](evidence/final_theorem1_2_audit.json), which preserves the verbatim pre-packaging workspace audit covering all 40 `.lean` files).
- **Axioms**: `#print axioms` returns strictly `[propext, Classical.choice, Quot.sound]` for all four public declarations (`rigidityPackingSystem`, `theorem16_rigidity_packing`, `sparsePacking_of_connected`, `theorem1_2_unconditional`).
- **Type match**: Independent `lean --stdin` check confirms universe-polymorphic equality of `@Thomassen.theorem1_2_unconditional.{u}` with `Thomassen.Theorem1_2` from the frozen `src/Targets.lean`.
- **Forbidden-token scan**: `scripts/audit_forbidden.py` reports `0` hits across all 35 `src/*.lean` files after stripping comments and string literals.
- **External kernel checker**: `leanchecker` was **not** run (`DISABLED_BY_USER_INSTRUCTION`). Packaging verification reused the workspace's prebuilt `.olean` files after confirming byte-identity and up-to-date timestamps for all 35 files.

## Reproducing

### Option 1: Standard Lake build

```bash
lake exe cache get
lake build
```

(Note: `lakefile.toml` registers each of the 35 flat modules under `src/` with `defaultTargets = ["Theorem1_2_Final"]`.)

### Option 2: Direct build and audit against a prebuilt Mathlib 4.36.0 cache

```bash
export LEAN_BIN=/path/to/lean-4.36.0/bin/lean
export MATHLIB_PKGS=/path/to/.lake/packages
./scripts/verify.sh
```

To also skip recompiling `src/*.lean` when you already have matching `.olean` files for all 35 modules, additionally set `PREBUILT_OLEAN_DIR=/path/to/oleans`.

### Checksums

```bash
shasum -a 256 -c SHA256SUMS.txt
```

## License

Apache License 2.0 — see [`LICENSE`](LICENSE).
