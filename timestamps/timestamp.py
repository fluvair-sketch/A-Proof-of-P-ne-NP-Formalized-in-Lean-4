#!/usr/bin/env python3
"""Issue or verify a detached receipt set for one manifest. See README.md."""
import argparse
import os
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import secrets
import shutil
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if (HERE / "_deps").is_dir():
    sys.path.insert(0, str(HERE / "_deps"))

from asn1crypto import tsp
import certifi
from opentimestamps.core import notary, op, serialize, timestamp

TSAS = {
    "digicert": ("http://timestamp.digicert.com",),
    "sectigo": ("https://timestamp.sectigo.com", "http://timestamp.sectigo.com"),
}
CALENDARS = (
    "https://a.pool.opentimestamps.org",
    "https://b.pool.opentimestamps.org",
    "https://a.pool.eternitywall.com",
)
LIMIT = 1024 * 1024
STATIC = ("timestamp.py", "requirements.txt", "README.md")


class Invalid(Exception):
    pass


def require(ok, reason):
    if not ok:
        raise Invalid(reason)


def public_fault(exc):
    return str(exc) if isinstance(exc, Invalid) else type(exc).__name__


def utc(t):
    return t.astimezone(timezone.utc).isoformat().replace("+00:00", "Z")


def put_new(path, data):
    if path.exists():
        require(path.is_file() and path.read_bytes() == data,
                "Conflicting existing file. Keep it and use a fresh output directory.")
        return
    with path.open("xb") as fp:
        fp.write(data)


def limited(path):
    require(0 < path.stat().st_size <= LIMIT, "Invalid receipt size")
    return path.read_bytes()


def openssl(binary, *args, data=None):
    p = subprocess.run([binary, *args], input=data, capture_output=True,
                       timeout=30, check=False)
    return p.returncode == 0, p.stdout


def post(url, data, content_type, accept):
    # Never use ambient cookies, .netrc, authorization headers or redirects.
    import requests
    with requests.Session() as session:
        session.trust_env = False
        headers = {"Content-Type": content_type, "Accept": accept,
                   "User-Agent": "detached-receipt/1.0", "Accept-Encoding": "identity"}
        with session.post(url, data=data, headers=headers, timeout=(7, 14), stream=True,
                          allow_redirects=False) as res:
            require(res.status_code == 200, "HTTP " + str(res.status_code))
            buf = res.raw.read(LIMIT + 1, decode_content=False)
            require(0 < len(buf) <= LIMIT, "Invalid response size")
            return buf


def imprint(obj):
    i = obj["message_imprint"]
    require(i["hash_algorithm"]["algorithm"].native == "sha256", "Wrong hash algorithm")
    return i["hashed_message"].native


def check_query(raw, digest):
    query = tsp.TimeStampReq.load(raw, strict=True)
    require(query["version"].native == "v1" and query["cert_req"].native,
            "Unexpected request format")
    require(query["extensions"].native is None and query["req_policy"].native is None,
            "Unexpected request parameters")
    require(query["nonce"].native is not None, "Missing request nonce")
    require(imprint(query) == digest, "Query is for a different manifest")
    return query["nonce"].native


def check_tsa(provider, qfile, reply, digest, binary, bundle, issuing=False):
    nonce = check_query(limited(qfile), digest)
    ts = tsp.TimeStampResp.load(reply, strict=True)
    state = ts["status"]["status"].native
    require(state in {"granted", "granted_with_mods"}, "TSA did not grant request")
    token = ts["time_stamp_token"]
    cms = token["content"]
    require(token["content_type"].native == "signed_data", "No signed token")
    info = cms["encap_content_info"]["content"].parsed
    require(isinstance(info, tsp.TSTInfo), "Missing TSTInfo")
    require(imprint(info) == digest, "Signed imprint is for a different manifest")
    require(info["nonce"].native == nonce, "Response nonce mismatch")
    instant = info["gen_time"].native
    age = (datetime.now(timezone.utc) - instant).total_seconds()
    require(age >= -300, "Timestamp is in the future relative to the verifier")
    if issuing:
        require(age <= 3600, "New token predates the local clock by over an hour")
    signers = cms["signer_infos"]
    require(len(signers) == 1, "Expected one signer")
    sid = signers[0]["sid"]
    require(sid.name == "issuer_and_serial_number", "Unexpected signer identifier")
    matches = [c.chosen for c in cms["certificates"] if c.name == "certificate" and
               c.chosen.serial_number == sid.chosen["serial_number"].native and
               c.chosen.issuer == sid.chosen["issuer"]]
    require(len(matches) == 1, "Expected a unique signer certificate")
    signer = matches[0]
    name = signer.subject.native
    require(provider in name.get("organization_name", "").lower() and
            provider in name.get("common_name", "").lower(), "Wrong timestamp authority")
    require(signer.not_valid_before <= instant <= signer.not_valid_after,
            "Signer outside its validity period")
    valid, signed = openssl(binary, "cms", "-verify", "-binary", "-noverify",
                           "-inform", "DER", data=token.dump())
    require(valid and signed == info.dump(), "CMS signature or signed content invalid")
    def chain(path):
        args = ("ts", "-verify", "-queryfile", str(qfile), "-in", str(path),
                "-CAfile", str(bundle))
        return (openssl(binary, *args, "-attime", str(int(instant.timestamp())))[0],
                openssl(binary, *args)[0])

    if issuing:
        with tempfile.TemporaryDirectory(dir=qfile.parent) as work:
            tmp = Path(work) / "incoming.tsr"
            tmp.write_bytes(reply)
            chain_then, chain_now = chain(tmp)
    else:
        chain_then, chain_now = chain(qfile.with_suffix(".tsr"))
    return {"request_and_signed_sha256_match": True, "nonce_match": True,
            "cms_signature_only": True, "rfc3161_chain_at_gen_time": chain_then,
            "rfc3161_chain_at_verifier_time": chain_now,
            "signer_valid_at_gen_time": True, "gen_time_utc": utc(instant),
            "policy_oid": info["policy"].dotted, "serial": str(info["serial_number"].native),
            "signer": name["common_name"], "signer_cert_sha256": signer.sha256.hex(),
            "signer_valid_from_utc": utc(signer.not_valid_before),
            "signer_valid_until_utc": utc(signer.not_valid_after),
            "cms_digest": signers[0]["digest_algorithm"]["algorithm"].native,
            "revocation_checked": False}


def issue_tsa(provider, folder, digest, binary, bundle, retries):
    qfile, rfile = folder / (provider + ".tsq"), folder / (provider + ".tsr")
    if rfile.exists():
        return check_tsa(provider, qfile, limited(rfile), digest, binary, bundle)
    if not qfile.exists():
        good, request = openssl(binary, "ts", "-query", "-sha256",
                                "-digest", digest.hex(), "-cert")
        require(good, "OpenSSL request generation failed")
        check_query(request, digest)
        put_new(qfile, request)
    raw = limited(qfile)
    check_query(raw, digest)
    reasons = []
    for k in range(retries + 1):
        if k:
            time.sleep(min(2 ** k, 8))
        for url in TSAS[provider]:
            try:
                reply = post(url, raw, "application/timestamp-query",
                             "application/timestamp-reply")
                status = check_tsa(provider, qfile, reply, digest, binary, bundle, True)
                require(status["rfc3161_chain_at_gen_time"] and
                        status["rfc3161_chain_at_verifier_time"],
                        "CMS signature succeeded, RFC3161 root chain verification failed")
                put_new(rfile, reply)
                print(provider + ": signed and chain-verified at " + status["gen_time_utc"],
                      flush=True)
                return status
            except Exception as exc:
                reasons.append(public_fault(exc))
    raise Invalid(" / ".join(dict.fromkeys(reasons)))


def pending_uris(stamp):
    found = set()
    for _, item in stamp.all_attestations():
        require(isinstance(item, notary.PendingAttestation), "Expected an initial OTS receipt")
        require(item.uri in {
            "https://alice.btc.calendar.opentimestamps.org",
            "https://bob.btc.calendar.opentimestamps.org",
            "https://finney.calendar.eternitywall.com",
        }, "Unexpected calendar identifier")
        found.add(item.uri)
    require(found, "No calendar receipt")
    return sorted(found)


def check_ots(raw, digest):
    receipt = timestamp.DetachedTimestampFile.deserialize(
        serialize.BytesDeserializationContext(raw))
    require(isinstance(receipt.file_hash_op, op.OpSHA256) and receipt.file_digest == digest,
            "OTS receipt is for a different manifest")
    return {"file_sha256_match": True, "operations_parsed": True,
            "pending_calendar_uris": pending_uris(receipt.timestamp),
            "bitcoin_block_verified": False, "status": "pending_only"}


def issue_ots(path, digest, retries):
    if path.exists():
        return check_ots(limited(path), digest)
    root = timestamp.Timestamp(digest)
    receipt = timestamp.DetachedTimestampFile(op.OpSHA256(), root)
    hidden = root.ops.add(op.OpAppend(secrets.token_bytes(16))).ops.add(op.OpSHA256())

    def submit(url):
        body = post(url + "/digest", hidden.msg, "application/octet-stream",
                    "application/vnd.opentimestamps.v1")
        reader = serialize.BytesDeserializationContext(body)
        answer = timestamp.Timestamp.deserialize(reader, hidden.msg)
        reader.assert_eof()
        pending_uris(answer)
        return answer

    last = []
    for k in range(retries + 1):
        if k:
            time.sleep(min(2 ** k, 8))
        with ThreadPoolExecutor(max_workers=3) as ex:
            tasks = [ex.submit(submit, url) for url in CALENDARS]
            for future in tasks:
                try:
                    hidden.merge(future.result())
                except Exception as exc:
                    last.append(public_fault(exc))
        if any(hidden.all_attestations()):
            break
    require(any(hidden.all_attestations()), "No OTS response: " + " / ".join(dict.fromkeys(last)))
    out = serialize.BytesSerializationContext()
    receipt.serialize(out)
    status = check_ots(out.getbytes(), digest)
    put_new(path, out.getbytes())
    print("opentimestamps: pending receipts from " +
          str(len(status["pending_calendar_uris"])) + " calendars", flush=True)
    return status


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action", choices=("issue", "verify"))
    ap.add_argument("manifest", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--ca", type=Path, default=Path(certifi.where()))
    ap.add_argument("--openssl")
    ap.add_argument("--retries", type=int, choices=range(5), default=1)
    args = ap.parse_args()
    win = Path(os.environ.get("ProgramFiles", "")) / "Git" / "usr" / "bin" / "openssl.exe"
    binary = args.openssl or (str(win) if win.is_file() else shutil.which("openssl"))
    require(binary and args.ca.is_file(), "Provide an OpenSSL binary and a trusted CA bundle")
    folder, manifest = args.output.resolve(), args.manifest.resolve()
    require(manifest.is_file(), "Manifest file not found")
    snapshot = manifest.read_bytes()
    require(snapshot, "Refusing an empty file")
    digest = hashlib.sha256(snapshot).digest()
    ots = folder / (manifest.name + ".ots")
    issue = args.action == "issue"
    if issue:
        folder.mkdir(parents=True, exist_ok=True)
        for f in STATIC:
            put_new(folder / f, (HERE / f).read_bytes())
        for provider in TSAS:
            q = folder / (provider + ".tsq")
            if q.exists():
                check_query(limited(q), digest)
            if (folder / (provider + ".tsr")).exists():
                require(q.is_file(), "Query missing beside existing receipt")
        if ots.exists():
            check_ots(limited(ots), digest)
    report = {"manifest": manifest.name, "sha256": digest.hex(), "byte_length": len(snapshot),
              "ca_bundle_sha256": hashlib.sha256(args.ca.read_bytes()).hexdigest()}

    def operation(name):
        if name == "opentimestamps":
            return issue_ots(ots, digest, args.retries) if issue else check_ots(limited(ots), digest)
        if issue:
            return issue_tsa(name, folder, digest, binary, args.ca, args.retries)
        return check_tsa(name, folder / (name + ".tsq"), limited(folder / (name + ".tsr")),
                         digest, binary, args.ca)

    ok = True
    with ThreadPoolExecutor(max_workers=3) as pool:
        tasks = {name: pool.submit(operation, name) for name in (*TSAS, "opentimestamps")}
        for name, job in tasks.items():
            try:
                status = job.result()
                report[name] = status
                if name in TSAS:
                    ok &= status["rfc3161_chain_at_gen_time"]
                    if issue:
                        ok &= status["rfc3161_chain_at_verifier_time"]
            except Exception as exc:
                report[name] = {"error": public_fault(exc)}
                ok = False
    require(snapshot == manifest.read_bytes(), "Manifest changed while processing")
    report["rfc3161_verified_and_ots_pending_receipt_present"] = bool(ok)
    rendered = json.dumps(report, indent=2, ensure_ascii=True) + chr(10)
    if issue and ok and not (folder / "verification.json").exists():
        put_new(folder / "verification.json", rendered.encode("ascii"))
    print(rendered, end="")
    return 0 if ok else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print("Error: " + public_fault(exc), file=sys.stderr)
        sys.exit(1)
