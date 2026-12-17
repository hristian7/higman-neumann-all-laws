#!/usr/bin/env bash
set -euo pipefail

case_dir=$(cd "$(dirname "$0")" && pwd)

work_dir=${HN_WORK_DIR:-$(dirname "$case_dir")/hn-all-laws-work}
mkdir -p "$work_dir"
work_dir=$(cd "$work_dir" && pwd)
etp=${ETP_DIR:-$work_dir/etp}
upstream=6f6814bdea928079dafad061ee84ca65c7746791
branch=codex/hn-all-laws

if [[ -x "$work_dir/elan/bin/lake" ]]; then
  export ELAN_HOME=${ELAN_HOME:-$work_dir/elan}
  export PATH="$ELAN_HOME/bin:$PATH"
fi
export XDG_CACHE_HOME=${XDG_CACHE_HOME:-$work_dir/cache}
export LEAN_ABORT_ON_PANIC=1
export PYTHONPYCACHEPREFIX=$work_dir/pycache

if [[ ! -e "$etp/.git" ]]; then
  mkdir -p "$(dirname "$etp")"
  git init -q -b "$branch" "$etp"
  git -C "$etp" remote add origin https://github.com/teorth/equational_theories.git
  git -C "$etp" fetch -q --depth=1 origin "$upstream"
  git -C "$etp" checkout -q -B "$branch" FETCH_HEAD
fi

cd "$etp"
[[ $(git rev-parse HEAD) == "$upstream" ]] || { echo "ETP must be at $upstream" >&2; exit 1; }
[[ $(git branch --show-current) == "$branch" ]] || { echo "ETP must be on $branch" >&2; exit 1; }
git diff HEAD --exit-code --quiet || { echo 'ETP has tracked changes' >&2; exit 1; }

if [[ ${1:-} == --cache ]]; then
  lake exe cache get
fi

python3 "$case_dir/source_policy.py" "$case_dir"
python3 "$case_dir/generate_laws.py" . --check --verify-ids

vampire_dir="$work_dir/vampire-v5.1.2"
vampire="$vampire_dir/vampire"
if [[ ! -x "$vampire" ]]; then
  mkdir -p "$vampire_dir"
  archive="$vampire_dir/vampire-Linux-X64.zip"
  curl -fsSL --retry 2 -o "$archive" \
    https://github.com/vprover/vampire/releases/download/v5.1.2/vampire-Linux-X64.zip
  printf '%s  %s\n' 133311fd46ec79e43bb36e8d6376e955094f0d7587f83053dc3e364eb269009e "$archive" \
    | sha256sum -c
  unzip -o "$archive" -d "$vampire_dir"
fi
printf '%s  %s\n' b9bd7e666a2037920edab3ad3d5a8aeb6e290adf7410ef1ea2edafa056a9e3b1 "$vampire" \
  | sha256sum -c
check_dir=$(mktemp -d "$work_dir/hn-check.XXXXXXXX")
replay="$check_dir/Replay.lean"
python3 "$case_dir/replay_vampire.py" . "$vampire" "$replay"
diff -u "$case_dir/lean/Replay.lean" "$replay"

python3 "$case_dir/audit.py" --clean "$case_dir" "$check_dir"
export LEAN_PATH="$check_dir/olean:$(lake env printenv LEAN_PATH)"
python3 "$case_dir/verify_statements.py" . "$check_dir" --source-root "$check_dir/source"
python3 "$case_dir/kernel_replay.py" "$check_dir/source"
git diff HEAD --exit-code --quiet
