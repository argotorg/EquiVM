#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/.."

# Registrations live outside the source directory so a missing test is an error.
shopt -s nullglob
registrations=(.github/reasoning-tests/*.txt)
if [[ ! -e ${registrations[0]-} ]]; then
  printf 'No reasoning regression targets registered\n' >&2
  exit 1
fi

targets=()
for registration in "${registrations[@]}"; do
  if [[ ! -s $registration ]]; then
    printf 'Empty reasoning regression registration: %s\n' "$registration" >&2
    exit 1
  fi
  while IFS= read -r module || [[ -n $module ]]; do
    if [[ ! $module =~ ^Tests\.Reasoning(\.[A-Za-z_][A-Za-z0-9_]*)+$ ]]; then
      printf 'Invalid reasoning regression target in %s: %s\n' "$registration" "$module" >&2
      exit 1
    fi
    source=${module//.//}.lean
    if [[ ! -f $source ]]; then
      printf 'Required reasoning regression is missing: %s (%s)\n' "$module" "$source" >&2
      exit 1
    fi
    targets+=("$module")
  done < "$registration"
done

printf 'Reasoning module: %s\n' "${targets[@]}"
exec lake build "${targets[@]}"
