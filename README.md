# Prices, spillovers and the last blocking coalition

Read [the paper](main.pdf) for the economic models, proofs, figures and a declaration-by-declaration assumption record on pages 12–13. [Scope and related work](OVERLAP.md) describes the comparison with earlier projects.

## Results

- The first welfare theorem uses local nonsatiation, continuous expenditure, market clearing, profit maximization and the aggregate income identity. The second constructs a nonzero continuous linear price and balanced transfers by separation, with open strict upper contours in the ambient space.
- One-good examples isolate different thresholds for consumption and production spillovers. The public-service model proves strict-block exclusion by demand alone under the funding conditions. Continuity and local nonsatiation also exclude weak improvements with at least one strict gain.
- With transferable utility, linear damages and quadratic private returns, the exact loss from a rate error is the square of the error divided by four times curvature. This is also the maximum fee compatible with voluntary correction.
- A signed service pool with r members on each side has core payoffs t and −t with |t| ≤ k/(2r−1). All labelled core profiles obey equal treatment. The intersection is competitive. When the premium enters a marginal charge as an additive error and curvature is shared, the exact loss ceiling is k/[4(2r−1)²].

## Proofs and reproducibility

| File | Contents |
| --- | --- |
| [Prices.lean](Prices.lean) | Demand, expenditure, production, separation, Lindahl core and efficiency |
| [Spillovers.lean](Spillovers.lean) | One-good examples, personalized charges, welfare loss and compensation |
| [Replicas.lean](Replicas.lean) | Coalition technology, labelled core, competitive equilibrium and intersection |
| [Welfare.lean](Welfare.lean) | Represented demand, service construction, physical exchange, transfers and sharp bounds |
| [Audit.lean](Audit.lean) and [axioms.txt](axioms.txt) | Dependency report for all 40 theorem declarations |
| [verify.py](verify.py) and [verification.txt](verification.txt) | Independent exact rational checks and deterministic TikZ data |
| [main.tex](main.tex) | Article source including all theorem assumptions |

The project pins Lean and Mathlib 4.33.1. It uses Mathlib directly. The demand interface formalizes the represented-preference condition from [Formal Economics](https://formal-economics.github.io/e/V65Y/) and permits ties. The project does not import an external economics package or derive utility representation.

Run the arithmetic checks with Python 3 alone.

```sh
python3 verify.py
```

To reproduce the whole package, use the pinned Lean toolchain, Mathlib dependencies from the Lake manifest, Python 3, Tectonic 0.17.0 with its cached bundle, Poppler utilities and GNU coreutils. On a fresh installation first obtain the Mathlib cache with `lake exe cache get` and populate Tectonic's cache with `tectonic main.tex`. The build uses the cached bundle in deterministic mode.

```sh
bash build.sh
```

The script runs Lake, checks proof dependencies and assumption-table coverage, regenerates the figures and verification transcript, typesets the article, checks the page count and verifies every listed digest. Byte identity was tested with the same toolchain and font resources. The manifest covers every distributed file except itself. The local Lake cache and compiled intermediates are outside the distribution.

The arithmetic tests exercise examples independently of the formal proofs. Plot coordinates are rounded only at rendering time. The public-good result is an inclusion. Exact core equivalence concerns the signed service pool. The bargaining result concerns feasible agreements under unrestricted transfers.
