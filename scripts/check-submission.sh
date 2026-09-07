#!/usr/bin/env bash
set -euo pipefail

repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"

if [ -n "$(git status --porcelain --untracked-files=all)" ]; then
  echo "error: Palomar submission checks require a clean worktree" >&2
  git status --short >&2
  exit 1
fi

head_commit=$(git rev-parse HEAD)
submission_commit=${PALOMAR_SUBMISSION_COMMIT:-$head_commit}
submission_repository=${PALOMAR_SUBMISSION_REPOSITORY:-shaikidris/CollatzEndpointTransport-Palomar}

if [ "$submission_repository" != "shaikidris/CollatzEndpointTransport-Palomar" ]; then
  echo "error: unexpected Palomar submission repository: $submission_repository" >&2
  exit 1
fi

origin_url=$(git remote get-url origin)
case "$origin_url" in
  git@github.com:shaikidris/CollatzEndpointTransport-Palomar.git|https://github.com/shaikidris/CollatzEndpointTransport-Palomar.git)
    ;;
  *)
    echo "error: origin does not name the canonical Palomar repository: $origin_url" >&2
    exit 1
    ;;
esac

if [ "${PALOMAR_REQUIRE_PUSHED:-0}" = "1" ]; then
  remote_commit=$(git rev-parse origin/main)
  if [ "$remote_commit" != "$head_commit" ]; then
    echo "error: HEAD $head_commit is not the pushed origin/main commit $remote_commit" >&2
    exit 1
  fi
fi

PALOMAR_SUBMISSION_COMMIT="$submission_commit" \
  ruby scripts/validate-formalization.rb \
    formalization.yaml SOURCE_PROVENANCE.md comparator.json LICENSE lake-manifest.json

unexpected=$(rg -n --glob '*.lean' \
  '(^|[^[:alnum:]_])(sorry|admit)\b|^[[:space:]]*axiom\b' \
  --glob '!Challenge.lean' . || true)
if [ -n "$unexpected" ]; then
  echo "error: proof development contains an admitted obligation or axiom:" >&2
  echo "$unexpected" >&2
  exit 1
fi

challenge_sorries=$(rg -o '\bsorry\b' Challenge.lean | wc -l | tr -d ' ')
if [ "$challenge_sorries" != "1" ]; then
  echo "error: Challenge.lean must contain exactly one deliberate sorry" >&2
  exit 1
fi

lake build CollatzEndpointTransport Challenge Solution Audit
git diff --check

echo "Palomar submission preflight passed"
