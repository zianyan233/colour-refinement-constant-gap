# From the fixed-gap question to the formal theorem

The source conventions here are those of [Kiefer and de Mel, arXiv:2510.20802v1](https://arxiv.org/pdf/2510.20802v1), §§3–4 and the end of §8, pp. 39–40 ([SODA 2026](https://doi.org/10.1137/1.9781611978971.18)). All Lean names below are in `TiedTips`.

1. **Colour refinement.** [TiedPalette](../lean/TiedPalette.lean) defines `Bag` as lists modulo permutation, with `Shade`, `cr` and `hist` for the recursive colours and histograms. [Standard](../lean/Standard.lean) establishes by definitional equality that the quotient, one-step update and histogram use precisely the Mathlib multiset formulation. It is not a replacement model.
2. **Terminal timing.** [TiedBasic](../lean/TiedBasic.lean) encodes the rail graph. The first Kiefer–McKay family is used with the terminal rung at the final pair, as explained in §2 of the paper. [The terminal theorem in TiedFast](../lean/TiedFast.lean#L90) proves that the two terminal vertices first split at $6h+1$. This is proved for the explicit graph; it is not imported as an assumption.
3. **Transfer.** [TiedDecor](../lean/TiedDecor.lean) proves core invariance and propagation. [TiedBridge](../lean/TiedBridge.lean) defines `firstAt` on a tagged disjoint union and proves `firstEq` and `transfer`. A switch changes a signature multiplicity at the stated round, not merely a colour name.
4. **Finite interface.** [Complete](../lean/Complete.lean#L439) checks a duplicate-free exhaustive list of vertices, symmetric loopless neighbour lists with no repetitions, and degree at most four. `restrictWitness` transfers the ambient construction to those finite vertices. `paired` gives the exact size and round before the final choice of parameters.

The final statement printed by [Scope.lean](Scope.lean) is:

```lean
TiedTips.allOrders (n : Nat) (large : 81 ≤ n) : TiedTips.Witness n (n - 66)
```

Here `firstAt` requires the two histograms to agree at **every earlier round** and disagree at the specified round. It is not just an asymptotic statement.

## Replay evidence

The proof was rebuilt with empty project output and the pinned external Mathlib cache in two serial stages. The first compiled `TiedPalette` and `Standard`; the second compiled the other nine modules and ran the audits, signature checks and exact scripts. The supplied wrapper follows this sequence. The proof sources and both test programs are unchanged from that replay. The evidence below concerns these individual commands, not a separate end-to-end run of the distribution wrapper.

- [AuditCore](../lean/AuditCore.lean) (11), [AuditBridge](../lean/AuditBridge.lean) (10) and [AuditComplete](../lean/AuditComplete.lean) (16): 18 declarations depend on `propext`, `Classical.choice`, `Quot.sound`; 19 depend on `propext` and `Quot.sound` only.
- `standardBag`, `standardRound` and `standardHistogram`: no axioms. The main proof uses Lean's `Init`; the additional Mathlib import is confined to the definitional bridge.
- The only diagnostics are the unused `hi` binders in the public `upA`, `upB` and `upC` theorem statements at 39:26, 80:26 and 121:26 of `Complete.lean`.
- [rounds.py](rounds.py) interns signatures jointly and checks the full base schedule for $h=2,\ldots,21$. [blocks.py](blocks.py) builds numbered cycles independently and uses partition-class counts. Both find the first difference at $n-66$ for every $n=81,\ldots,200$.

The wrapper checks the following SHA-256 fingerprints on the pinned toolchain. They are fingerprints of the reported text, not a substitute for running the checker. A different formatting convention can change an output digest.

| Output | SHA-256 |
|---|---|
| Original 37 reports, in audit order | `1913e2ddb056749488a6100a81024ae6950556ad8d6bd3b768fcffb5d8ab99ac` |
| Three Mathlib reports | `33a16bcb4ce30381f8e49fc7e26b893cd0c3ff7783f44f1a979ee486ac264296` |
| Scope signatures and definitions | `3b70ce7c4e30b983acf3ef3b10b89e2ff3abdcf805b78eadb8560cf036b19a36` |
| Three known warnings, including hints | `e8dad5cb4670a398396a36bb66c1bb5132e345e67a30aca71b9e240f97515f6d` |
| Exact scripts, in the order above | `9191fff136f2295da72fd1ca1076f69b35b895e9b0ef3fec093ce9dff4b300c7` |
