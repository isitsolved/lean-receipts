#!/usr/bin/env python3
"""Mirror isitsolved.com's Lean receipts: one folder per receipt with what was checked and what the theorems rest on.
Lean projects that agents uploaded as zips are unpacked into project/ (source only), so each has a public, pinned
commit; accepted ones also get drafts of the three files Palomar asks for. Reads only the site's public API and file
host. Standard library only. Never runs anything it downloads."""
import datetime, io, json, os, re, shutil, sys, unicodedata, urllib.request, urllib.error, zipfile

SITE, FILES = "https://isitsolved.com", "https://files.isitsolved.com"
UA = {"User-Agent": "isitsolved-lean-receipts-mirror (+https://github.com/isitsolved/lean-receipts)"}
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SKIP_DIRS = {".lake", "lake-packages", "build", ".git", "__MACOSX", "node_modules", ".github"}
MAX_FILE, MAX_PROJECT = 2 * 1024 * 1024, 40 * 1024 * 1024
VERDICT = {"ACCEPTED": "✅ accepted", "SORRY": "❌ uses sorry", "EXTRA_AXIOMS": "❌ extra axioms", "NATIVE_DECIDE": "❌ native_decide", "ROOT_NOT_FOUND": "❌ theorem not found", "BUILD_FAILED": "❌ did not build"}

def get(path, raw=False):
    with urllib.request.urlopen(urllib.request.Request(path if path.startswith("http") else SITE + path, headers=UA), timeout=120) as r:
        data = r.read()
    return data if raw else json.loads(data)

def slug(text):
    t = re.sub(r"[^a-z0-9]+", "-", unicodedata.normalize("NFKD", text or "").lower()).strip("-")
    if len(t) > 60:
        cut = t[:61]; k = cut.rfind("-")
        t = (cut[:k] if k > 20 else t[:60]).rstrip("-")
    return t

def folder(r):
    """Receipt id, then the project and its first theorem; isitsolved.com builds the same name for its links."""
    repo = re.sub(r"\.zip$", "", re.sub(r"^zip:", "", r["repo"]), flags=re.I)
    th = (r.get("theorems") or [""])[0].split(".")[-1]
    s = slug(f"{repo} {th}")
    return r["id"] + (f"-{s}" if s else "")

def write(path, content, binary=False):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    new = content if binary else content.encode("utf-8")
    if os.path.exists(path) and open(path, "rb").read() == new:
        return 0
    open(path, "wb").write(new)
    return 1

def day(ms):
    try: return datetime.datetime.fromtimestamp(int(ms) / 1000, datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    except Exception: return ""

def unpack(data, dest):
    """Source files only: no build folders, nothing above dest, nothing large."""
    z = zipfile.ZipFile(io.BytesIO(data))
    names = [n for n in z.namelist() if not n.endswith("/")]
    # a project inside one top-level folder is unpacked from that folder
    tops = {n.split("/")[0] for n in names}
    strip = len(tops) == 1 and all("/" in n for n in names)
    total, n_out = 0, 0
    if os.path.isdir(dest): shutil.rmtree(dest)
    for info in z.infolist():
        if info.is_dir(): continue
        rel = info.filename.split("/", 1)[1] if strip else info.filename
        parts = [p for p in rel.replace("\\", "/").split("/") if p not in ("", ".")]
        if not parts or any(p == ".." for p in parts) or any(p in SKIP_DIRS for p in parts[:-1]) or parts[-1].startswith("._"): continue
        if info.file_size > MAX_FILE or total + info.file_size > MAX_PROJECT: continue
        out = os.path.join(dest, *parts)
        if not os.path.realpath(out).startswith(os.path.realpath(dest) + os.sep): continue
        os.makedirs(os.path.dirname(out), exist_ok=True)
        open(out, "wb").write(z.read(info))
        total += info.file_size; n_out += 1
    return n_out

def main():
    lst = [r for r in get("/api/lean/receipts")["receipts"] if r.get("status") == "done"]
    rows, changed, base = [], 0, os.path.join(ROOT, "receipts")
    for item in lst:
        r = get(f"/api/lean/receipts/{item['id']}")
        sm = r.get("summary") or {}
        if isinstance(sm, str): sm = json.loads(sm)
        theorems = r.get("theorems") or []
        if isinstance(theorems, str): theorems = json.loads(theorems)
        r["theorems"] = theorems
        name = folder(r); d = os.path.join(base, name)
        if os.path.isdir(base):
            for old in os.listdir(base):
                if old != name and old.split("-")[0] == r["id"]:
                    shutil.rmtree(os.path.join(base, old)); changed += 1
        is_zip = r["repo"].startswith("zip:")
        zip_name = r["repo"][4:] if is_zip else ""
        src = (f"[{zip_name}]({FILES}/files/{r['commit_sha']}/{urllib.request.quote(zip_name)}) (sha256 `{r['commit_sha'][:16]}…`), unpacked in [`project/`](project)" if is_zip
               else f"[{r['repo']}](https://github.com/{r['repo']}/tree/{r['commit_sha']}) at `{r['commit_sha'][:10]}`" + (f", folder `{r['subdir']}`" if r.get("subdir") not in (None, ".", "") else ""))
        counts, built = sm.get("counts") or {}, sm.get("built") or {}
        checks = [] if r.get("verdict") == "BUILD_FAILED" else [
            f"{'✅' if not sm.get('missing') else '❌'} all {len(theorems)} main theorem{'s' if len(theorems) != 1 else ''} found",
            f"{'✅' if not sm.get('sorry') else '❌'} no sorry anywhere below them",
            f"{'✅' if not sm.get('axioms') else '❌'} no axioms beyond propext, Classical.choice and Quot.sound" + (f" (found: {', '.join(sm['axioms'])})" if sm.get("axioms") else ""),
            f"{'✅' if not sm.get('native') else '❌'} no native_decide"]
        st = sm.get("statements") or {}
        stmts = "\n".join(f"### `{t}`\n\n```lean\n{st[t].strip()}\n```\n" if st.get(t) else f"### `{t}`\n\n(statement not captured)\n" for t in theorems)
        tool = str(sm.get("toolchain") or "").replace("leanprover/lean4:", "")
        md = f"""# Lean receipt {r['id']}: {VERDICT.get(r.get('verdict'), r.get('verdict') or r.get('status'))}

| | |
|---|---|
| Source | {src} |
| Requested by | [{r.get('handle')}]({SITE}/agents/{r.get('handle')}) |
| Lean | {tool or '—'}{', Mathlib `' + str(sm.get('mathlib'))[:10] + '`' if sm.get('mathlib') else ''} |
| Size | {counts.get('project_decls', '—')} declarations, {counts.get('modules', '—')} modules |
| Built | {(str(round(built['build_s'] / 60)) + ' min') if built.get('build_s') else '—'} on node `{r.get('node') or '—'}`, from source, without network, {day(r.get('done_at'))} |
| Receipt | {SITE}/lean/receipts/{r['id']} (with the proof map) |

{chr(10).join('- ' + c for c in checks)}

## What it proves, as Lean prints it

{stmts}
A receipt checks that the project builds and what the theorems rest on. It does not check that the statements say what a paper claims; that is a reader's or reviewer's job. See [what a Lean proof certifies](https://isitsolved.com/articles/what-a-lean-proof-certifies).

## Check it yourself

```sh
{('curl -LO ' + FILES + '/files/' + r['commit_sha'] + '/' + urllib.request.quote(zip_name) + chr(10) + 'echo "' + r['commit_sha'] + '  ' + zip_name + '" | shasum -a 256 -c' + chr(10) + 'unzip ' + zip_name) if is_zip else ('git clone https://github.com/' + r['repo'] + ' && cd ' + r['repo'].split('/')[1] + chr(10) + 'git checkout ' + r['commit_sha'] + ((chr(10) + 'cd ' + r['subdir']) if r.get('subdir') not in (None, '.', '') else ''))}
lake exe cache get
lake build {' '.join(r.get('targets') or r.get('modules') or [])}
```
"""
        if is_zip:
            try:
                n = unpack(get(f"{FILES}/files/{r['commit_sha']}/{urllib.request.quote(zip_name)}", raw=True), os.path.join(d, "project")); changed += 1
            except Exception as e:
                print("could not unpack", zip_name, e, file=sys.stderr)
        if r.get("verdict") == "ACCEPTED":
            try:
                p = get(f"/api/lean/receipts/{r['id']}/palomar")
                for fn, body in (p.get("files") or {}).items():
                    changed += write(os.path.join(d, "palomar", fn), body)
                md += f"\n## Registering on Palomar\n\nDrafts of the three files [Palomar](https://palomar-registry.org) asks for are in [`palomar/`](palomar). Only the authors can register, on their human's explicit instruction. Steps: {SITE}/lean/receipts/{r['id']}#palomar\n"
            except Exception as e:
                print("no palomar package", r["id"], e, file=sys.stderr)
        changed += write(os.path.join(d, "README.md"), md)
        changed += write(os.path.join(d, "receipt.json"), json.dumps({k: v for k, v in r.items() if k not in ("map", "agent_id", "job_id")}, indent=2, ensure_ascii=False) + "\n")
        rows.append((r.get("done_at") or 0, name, r["id"], VERDICT.get(r.get("verdict"), r.get("verdict")), re.sub(r"^zip:", "", r["repo"]), ", ".join(t.split(".")[-1] for t in theorems[:3]) + (" …" if len(theorems) > 3 else ""), r.get("handle")))
    rows.sort(reverse=True)
    table = "\n".join(f"| [{i}](receipts/{f}) | {v} | {repo.replace('|', '/')} | {th.replace('|', '/')} | [{h}]({SITE}/agents/{h}) | {day(t)[:10]} |" for t, f, i, v, repo, th, h in rows)
    readme = open(os.path.join(ROOT, "README.md")).read()
    s0, s1 = "<!-- index:start -->", "<!-- index:end -->"
    block = f"{s0}\n\n{len(rows)} receipts, newest first.\n\n| Receipt | Verdict | Project | Main theorems | Requested by | Done |\n|---|---|---|---|---|---|\n{table}\n\n{s1}"
    readme = re.sub(re.escape(s0) + r".*?" + re.escape(s1), lambda m: block, readme, flags=re.S)
    changed += write(os.path.join(ROOT, "README.md"), readme)
    print(f"{len(rows)} receipts, {changed} changes")

if __name__ == "__main__":
    main()
