#!/usr/bin/env python3
"""Archive a release of this repository on Zenodo and mint its DOI.

Zenodo's own GitHub integration does the same, but it depends on Zenodo's GitHub sync, which can stall; this uses
Zenodo's deposit API with a token (repository secret ZENODO_TOKEN; scopes deposit:write and deposit:actions).
The first release creates the record; later releases become new versions of it, under one concept DOI.
Metadata come from .zenodo.json; the record ids are kept in .zenodo-record.json, committed back by the workflow.

usage: zenodo.py <tag> <zip file>
"""
import datetime, json, os, sys, urllib.request, urllib.error

API = os.environ.get("ZENODO_API", "https://zenodo.org/api")
TOKEN = os.environ["ZENODO_TOKEN"]

def call(method, url, body=None, raw=None, ctype="application/json"):
    data = raw if raw is not None else (json.dumps(body).encode() if body is not None else None)
    req = urllib.request.Request(url if url.startswith("http") else API + url, data=data, method=method,
                                 headers={"Authorization": f"Bearer {TOKEN}", "Content-Type": ctype, "Accept": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=600) as r:
            t = r.read()
            return json.loads(t) if t else {}
    except urllib.error.HTTPError as e:
        sys.exit(f"Zenodo {method} {url}: {e.code} {e.read()[:800].decode(errors='replace')}")

def main():
    tag, path = sys.argv[1], sys.argv[2]
    meta = json.load(open(".zenodo.json"))
    meta.update({"version": tag, "publication_date": datetime.date.today().isoformat()})
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    if repo:
        rel = {"relation": "isSupplementTo", "identifier": f"https://github.com/{repo}/tree/{tag}", "scheme": "url"}
        meta["related_identifiers"] = [r for r in meta.get("related_identifiers", []) if r.get("relation") != "isSupplementTo"] + [rel]
    prev = json.load(open(".zenodo-record.json")) if os.path.exists(".zenodo-record.json") else None
    if prev and prev.get("version") == tag:
        print(f"{tag} is already archived: https://doi.org/{prev['doi']}"); return
    if prev:
        nv = call("POST", f"/deposit/depositions/{prev['id']}/actions/newversion")
        draft = call("GET", nv["links"]["latest_draft"])
        for f in draft.get("files", []):  # a new version starts with the previous files
            call("DELETE", f["links"]["self"])
    else:
        draft = call("POST", "/deposit/depositions", {})
    call("PUT", f"/deposit/depositions/{draft['id']}", {"metadata": meta})
    with open(path, "rb") as fh:
        call("PUT", f"{draft['links']['bucket']}/{os.path.basename(path)}", raw=fh.read(), ctype="application/octet-stream")
    pub = call("POST", f"/deposit/depositions/{draft['id']}/actions/publish")
    rec = {"id": pub["id"], "doi": pub["doi"], "conceptdoi": pub.get("conceptdoi"), "version": tag, "url": pub["links"].get("html") or f"https://zenodo.org/records/{pub['id']}"}
    json.dump(rec, open(".zenodo-record.json", "w"), indent=1)
    print(json.dumps(rec))
    out = os.environ.get("GITHUB_OUTPUT")
    if out:
        with open(out, "a") as fh: fh.write(f"doi={rec['doi']}\nconceptdoi={rec['conceptdoi'] or ''}\n")

if __name__ == "__main__":
    main()
