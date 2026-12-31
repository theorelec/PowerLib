# powerlib

powerlib is a theorem library for power systems and power electronics, built on Lean 4.

Development takes place first in the private repository with the maintainer and coding agents, and is periodically synchronized to the public repository.

## Directions

- **ATP (Automated Theorem Proving):** prove given propositions, with certificate synthesis as the default target.
- **ATD (Automated Theorem Discovery):** generate conjectures, prove or refute them, and admit the verified results.

PowerLib follows the direct-reuse principles of [Mathlib](https://github.com/leanprover-community/mathlib4) and [ControlLib](https://github.com/AnandGokhale/ControlLib) (formerly LeanForControl).

## Structure

Lean 4 is the theorem layer, and every admitted result ends in a kernel-checked Lean theorem. Formal sources live in `PowerLib/` (Lean library `PowerLib`, umbrella module `PowerLib.lean`), with the upstream import interfaces in `PowerLib/Upstream/`; necessary verification consumers live in `PowerLibTest/`, public consumers in `PowerLibExample/`, and integration profiles in `integrations/`. Declarations live in the namespace `PowerLib`. The formalization, classification, provenance, and admission requirements are defined in [Rules.md](Rules.md).

The project pins Lean 4.34.1 and Mathlib v4.34.1.

## License

PowerLib is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for attribution and prior licensing information. Third-party material retains its own licensing terms.

## Dependencies

Every dependency is pinned to an exact revision: `lean-toolchain` fixes Lean, `lakefile.lean` requires Mathlib and LeanForControl at full commit hashes, and the committed `lake-manifest.json` records every resolved package. Lake fetches them into `.lake/packages`.

LeanForControl is required from the fork [theorelec/ControlLib](https://github.com/theorelec/ControlLib), branch `powerlib-v4.34.1`: one commit on top of upstream `7507ed0` that makes it build with Lean and Mathlib v4.34.1 (proof-local changes, no statement changes). It is replaced by an upstream revision once one builds unchanged with the pinned versions (Rules §16).

The import interfaces are in `PowerLib/Upstream/`; first-party proofs remain in `PowerLib/`. From the repository root:

```sh
lake exe cache get
lake build admission
(cd integrations/leanforcontrol && lake build admission)
```

`lake build admission` builds every library of the package (`PowerLib`, `PowerLibTest`,
`PowerLibExample`) and runs the whole-package admission audit; it is the required check. Plain
`lake build` compiles only the library `PowerLib` (in the integration profile, its libraries),
without the audit.

### Upgrading

Upgrades are manual (Rules §16). LeanForControl sets the versions:

1. Choose the new LeanForControl revision and read its `lean-toolchain` and Mathlib revision.
2. Set `lean-toolchain` to that Lean version, set the `require` lines in `lakefile.lean` to the full commit hashes, and run `lake update` to rewrite `lake-manifest.json`. Do the same in `integrations/leanforcontrol/`, whose pins must stay identical.
3. Run `lake exe cache get`, rebuild, and adapt `PowerLib/Upstream/` and its users to upstream renames and statement changes.
4. Commit the upgrade only after `lake build admission` passes in the root package and in the integration profile.
