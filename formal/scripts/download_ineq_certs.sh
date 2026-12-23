#!/usr/bin/env bash
# download_ineq_certs.sh OUTPUT
#
# Downloads kepler-ineq-certs.tar.xz from the ineq-certs release of schlafly1/kepler.
#
# It first tries the public download URL. If that fails (for example behind a proxy that
# blocks release downloads, or for a private fork), it downloads the same release asset
# through the GitHub API with a login that can read the repository, tried in this order:
#   1. the environment variable GH_TOKEN or GITHUB_TOKEN;
#   2. the GitHub CLI, `gh auth token`, if gh is installed and logged in;
#   3. a stored git credential for https://github.com (`git credential fill`); a clone made
#      over SSH usually has none, since an SSH key cannot download release assets;
#   4. under WSL, Windows's `git.exe credential fill` or `git-credential-manager.exe get`.
# The token is passed to curl on its standard input, so it does not appear in the process list
# or in any file.
set -euo pipefail

out=${1:?usage: download_ineq_certs.sh OUTPUT}
repo=schlafly1/kepler
tag=ineq-certs
name=kepler-ineq-certs.tar.xz
url=https://github.com/$repo/releases/download/$tag/$name

if curl -fsSL -o "$out" "$url"; then
  exit 0
fi
rm -f "$out"
echo "The public download of $name failed. Trying the GitHub API with a login that can read $repo." >&2

token=${GH_TOKEN:-${GITHUB_TOKEN:-}}
if [ -z "$token" ] && command -v gh >/dev/null 2>&1; then
  token=$(gh auth token 2>/dev/null || true)
fi
if [ -z "$token" ]; then
  token=$(printf 'protocol=https\nhost=github.com\n\n' |
    GIT_TERMINAL_PROMPT=0 git credential fill 2>/dev/null |
    tr -d '\r' | sed -n 's/^password=//p' | head -n 1 || true)
fi
if [ -z "$token" ]; then
  win_git=$(command -v git.exe 2>/dev/null || true)
  if [ -z "$win_git" ] && [ -x "/mnt/c/Program Files/Git/cmd/git.exe" ]; then
    win_git="/mnt/c/Program Files/Git/cmd/git.exe"
  fi
  if [ -n "$win_git" ]; then
    token=$(printf 'protocol=https\nhost=github.com\n\n' |
      WSLENV="${WSLENV:+${WSLENV}:}GIT_TERMINAL_PROMPT:GCM_INTERACTIVE" \
      GIT_TERMINAL_PROMPT=0 GCM_INTERACTIVE=never \
      "$win_git" credential fill 2>/dev/null |
      tr -d '\r' | sed -n 's/^password=//p' | head -n 1 || true)
  fi
fi
if [ -z "$token" ]; then
  win_gcm=$(command -v git-credential-manager.exe 2>/dev/null || true)
  for p in \
    "/mnt/c/Program Files/Git/mingw64/bin/git-credential-manager.exe" \
    "/mnt/c/Program Files/Git/mingw64/libexec/git-core/git-credential-manager.exe"; do
    if [ -z "$win_gcm" ] && [ -x "$p" ]; then
      win_gcm=$p
    fi
  done
  if [ -n "$win_gcm" ]; then
    token=$(printf 'protocol=https\nhost=github.com\n\n' |
      WSLENV="${WSLENV:+${WSLENV}:}GCM_INTERACTIVE" \
      GCM_INTERACTIVE=never \
      "$win_gcm" get 2>/dev/null |
      tr -d '\r' | sed -n 's/^password=//p' | head -n 1 || true)
  fi
fi
if [ -z "$token" ]; then
  echo "No GitHub login was found. Download $name with a login that can read $repo," >&2
  echo "then give its path: bash scripts/verify_fast.sh /path/$name" >&2
  exit 1
fi

api=https://api.github.com/repos/$repo/releases
asset=$(printf 'header = "Authorization: Bearer %s"\n' "$token" |
  curl -fsSL --config - -H 'Accept: application/vnd.github+json' "$api/tags/$tag" |
  python3 -c 'import json, sys
name = sys.argv[1]
for a in json.load(sys.stdin).get("assets", []):
    if a["name"] == name:
        print(a["url"])
        break' "$name")
if [ -z "$asset" ]; then
  echo "Could not find $name on the $tag release of $repo with the available login." >&2
  exit 1
fi

printf 'header = "Authorization: Bearer %s"\n' "$token" |
  curl -fsSL --config - -H 'Accept: application/octet-stream' -o "$out" "$asset"
