# Release procedure

This fork releases the reviewed workspace from `next` into `master`. Published
crate versions and immutable tags are the release authority. Do not publish
from a feature branch or directly from an untagged worktree. The older tag
examples below are historical, not authorization or the current tag plan.

## Release preparation

1. Fetch `origin` and create a clean `release/<release-id>` branch from the
   exact reviewed `origin/next` commit.
2. Choose an independent version for every affected crate according to the
   [current versioning policy](docs/development/release.md#versioning-and-promotion).
   In the 0.x series, backward-compatible additions and fixes use patch releases;
   intentional contract breaks use minor releases. The Bot API 10.4 candidate
   versions (`teloxide 0.21.0-rc.1`, `teloxide-core 0.17.0-rc.1`,
   `teloxide-macros 0.11.2-rc.1`) are historical examples under the previous
   policy, not a rule for subsequent releases.
3. Update each affected manifest, path dependency version, lockfile, changelog,
   `MIGRATION_GUIDE.md`, README install examples and release notes.
   After updating the root README and changelog, run
   `cp README.md CHANGELOG.md crates/teloxide/`. These checked-in copies
   ship in the teloxide package; CI compares them with the root files.
4. Run formatting, the complete workspace test/lint matrix, documentation
   builds and `cargo package --list` for every publishable crate. Run
   `cargo publish --dry-run` for packages whose candidate dependencies are
   already available on crates.io. A downstream RC cannot resolve unpublished
   candidate dependencies from the registry; validate it with workspace checks
   and package-list inspection, then dry-run it after publishing its dependencies.
5. Open a versioned release pull request against `master` with the target
   versions, Bot API version, package impact and exact tag plan. Wait for every
   required status check before merging.

## Release admission before tags or publication

Follow the [required release platform checks](docs/development/release.md#required-release-platform-checks).
Check the release PR before merging, then require a fresh pass for the exact
approved merge commit at `master`. Run the following in a clean checkout of
that commit before creating tags or publishing:

```sh
python3 scripts/release-tier2-admission.py VERSION APPROVED_COMMIT RUN_ID
```

Use the facade package version, full commit SHA, and successful release
platform run ID. A synthetic PR merge, smoke run or run for another commit is
not admissible. Preserve separate semantic-reference, Formal and package
checks. A successful verifier only satisfies the platform gate; explicit tag
and publication authorization remain separate.

## Release candidate tags

After the release pull request has merged, create immutable annotated tags on
the exact merge commit. For RC1, the tag plan is:

```bash
GIT_EDITOR=true git tag -a v0.21.0-rc.1 <release-commit> -m "Release teloxide 0.21.0-rc.1"
GIT_EDITOR=true git tag -a core-v0.17.0-rc.1 <release-commit> -m "Release teloxide-core 0.17.0-rc.1"
GIT_EDITOR=true git tag -a macros-v0.11.2-rc.1 <release-commit> -m "Release teloxide-macros 0.11.2-rc.1"
git push origin v0.21.0-rc.1 core-v0.17.0-rc.1 macros-v0.11.2-rc.1
```

Never move or reuse a published tag. Each later RC increments the prerelease
number and points to its own reviewed release merge commit.

## Historical Bot API 10.5 candidates

The legacy-name facade `v0.21.0-rc.2` and `core-v0.17.0-rc.2` are already
tagged. The core-only follow-up `core-v0.17.0-rc.3` is also tagged; it added
checked UTF-16 offsets and strict parsing alongside the existing best-effort
parser. The legacy facade `teloxide 0.21.0-rc.3` was prepared on `master`, but
no facade tag was created. See the [archived preparation notes](docs/releases/0.21.0-rc.3.md).
These records do not authorize any tag or imply crates.io publication.

## Telorite source release candidates

A source RC distributes the reviewed repository at immutable tags. A source
RC does not publish any main-workspace crate or imply that Cargo can resolve
unpublished sibling versions from crates.io. The facade for 0.21.1 uses the published `telorite-dptree` `=0.6.1`
registry package as `dptree` (0.21.0 used `=0.6.0`); do not substitute
the old Git-only fork or the upstream crate identity.

Before promoting the source RC, resolve the PRs targeting `next` and the
release bug issues under the agreed scope. Performance- or RSS-only items
are not in this gate. Record exact package versions, tagged packages, the
prior release revision, and the reviewed `next`/resulting `master` commits.
Version strings, a successful package-list preflight, or a platform bootstrap
run are not permission to promote, tag, or publish. Keep package preflight,
native CI, Formal, semantic references, and the exact `master` Tier 2 result
as distinct evidence; retest changed content when reconciling divergent refs.

Run the package-list preflight for all nine workspace packages. It checks
package scope and lock versions, not the contents of a built archive or
registry dependency availability. Rehearse normalized archives and representative
downstream default, no-default, and supported optional feature combinations
using the isolated source described in the
[Telorite package transition](docs/releases/telorite-packaging.md). Optional
features such as macros, storage dialogue/backends, and native versus WASM
require separate evidence. A temporarily vendored sibling is not published
and a rehearsal does not clear a registry publication gate.

## Separately authorized registry publication

Confirm package-name ownership, the approved immutable source and version for
each package, and actual registry availability of every relevant dependency.
Run each registry dry-run only after its sibling dependencies resolve from
the registry. See the [package transition](docs/releases/telorite-packaging.md)
for dependency order. Do not publish crates merely to unblock a source RC
or overwrite versions or tags.

## Rollback

Record the previous known-good immutable revision, dependency lock and required
runtime settings before rollout. Revert consumers to that revision and lock
rather than moving RC tags. Do not imply that storage schemas or persisted
data are downgrade-compatible: retain a tested backup/restore point before any
migration and handle rollback of data separately from the binary. Adoption of
`Bot::outbound` remains an explicit application rollout decision.
