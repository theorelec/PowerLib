# powerlib

powerlib is a theorem library for power systems and power electronics, built on Lean 4 and Agda.

Development takes place first in the private repository with the maintainer and coding agents, and is periodically synchronized to the public repository.

## Directions

- **ATP (Automated Theorem Proving):** prove given propositions, with certificate synthesis as the default target.
- **ATD (Automated Theorem Discovery):** generate conjectures, prove or refute them, and admit the verified results.

PowerLib follows the direct-reuse principles of [Mathlib](https://github.com/leanprover-community/mathlib4) and [LeanForControl](https://github.com/AnandGokhale/LeanForControl).

## Structure

Agda provides foundational scaffolds for structures and connections. Lean 4 is the public theorem layer, and every admitted result ends in a kernel-checked Lean theorem. Formal sources live in `PowerLib/` (Lean library `PowerLib`, umbrella module `PowerLib.lean`), with the upstream import interfaces in `PowerLib/Upstream/`; necessary verification consumers live in `PowerLibTest/`, public consumers in `PowerLibExample/`, and integration profiles in `integrations/`. Declarations live in the namespace `PowerLib`. The formalization, classification, provenance, and admission requirements are defined in [Rules.md](Rules.md).

The project pins Lean 4.34.1, Mathlib v4.34.1, Agda 2.8.0, and Cubical 0.9.

## License

PowerLib is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for attribution and prior licensing information. Third-party material retains its own licensing terms.

## Dependencies

Every dependency is pinned to an exact revision: `lean-toolchain` fixes Lean, `lakefile.lean` requires Mathlib and LeanForControl at full commit hashes, and the committed `lake-manifest.json` records every resolved package. Lake resolves the pinned Mathlib and LeanForControl checkouts as repository siblings:

```text
<parent>/
  powerlib/
  mathlib/
  LeanForControl/
```

The import interfaces are in `PowerLib/Upstream/`; first-party proofs remain in `PowerLib/`. The LeanForControl compatibility patch is in `dependencies/`. Upstream sources and caches remain outside this repository. From the repository root, prepare the pinned clean LeanForControl checkout, download Mathlib's precompiled cache, and build serially:

```sh
patch="$PWD/dependencies/LeanForControl-4.34.1.patch"
git -C ../LeanForControl apply --check "$patch"
git -C ../LeanForControl apply "$patch"
lake exe cache get
lake build
(cd integrations/leanforcontrol && lake build)
```

The patch is a recorded transition (Rules §16): the pinned LeanForControl revision targets an older Lean and Mathlib, and the patch is its compatibility diff. It is removed once PowerLib pins a revision that builds unchanged.

### Upgrading

Upgrades are manual (Rules §16). LeanForControl sets the versions:

1. Choose the new LeanForControl revision and read its `lean-toolchain` and Mathlib revision.
2. Set `lean-toolchain` to that Lean version, set the `require` lines in `lakefile.lean` to the full commit hashes, and run `lake update` to rewrite `lake-manifest.json`. Do the same in `integrations/leanforcontrol/`, whose pins must stay identical.
3. Run `lake exe cache get`, rebuild, and adapt `PowerLib/Upstream/` and its users to upstream renames and statement changes.
4. Commit the upgrade only after the full default `lake build` and the integration profile pass.
