# Detached evidence for SHA256SUMS.txt

The two RFC 3161 tokens and the OpenTimestamps calendar receipt refer to the same SHA-256 digest of the **exact bytes** of the adjacent manifest. Preserve its encoding, line endings, whitespace and final newline. To check individual release files, first recompute the entries in that manifest. Files omitted from the manifest are outside this commitment. The receipts establish no authorship, publication, mathematical validity or precedence over independent work.

## Offline checks

Use a trusted installation of Python 3.11 or later and OpenSSL 3 with its own trusted root bundle. The additional Python packages are listed in `requirements.txt`. Install them in a separate environment before going offline. Once available, run the following inside this receipt directory, adjusting the relative path to the original manifest if necessary.

~~~sh
python -B timestamp.py verify ../SHA256SUMS.txt .
~~~

`verify` does not submit a request or modify the evidence. Optional flags are `--openssl PATH` and `--ca ROOTS.pem`. By default it uses the Mozilla roots shipped by the local installation of certifi. The script compares the file against both requests and the signed imprints, verifies each request nonce, verifies the CMS signature independently of trust, and asks OpenSSL to validate the RFC 3161 tokens against the verifier's CA roots. It checks the signer validity period and runs the chain check at the signed UTC instant and again at the verifier's present time. A signer may later expire. Verify the archive against an independently trusted CA policy appropriate to the signed instant. The code does not fetch CRLs or perform OCSP checks. It does not assert archival revocation status.

The JSON printed by a fresh verification is authoritative for those checks. `verification.json` is a record of the original local run, not separately timestamped. It records the CA bundle digest so a change of trust material is visible. A successful verification requires both trusted chains at their signed instants and the local parse and imprint checks for the pending OTS file. An issuing run additionally requires current certificate validity.

For an independent RFC 3161 check, set `ROOTS.pem` to an independently sourced CA bundle. The following commands are independent of the Python verifier. The `-data` form checks the manifest bytes and the `-queryfile` form checks the request including its nonce.

~~~sh
openssl dgst -sha256 ../SHA256SUMS.txt
openssl ts -reply -in digicert.tsr -text
openssl ts -verify -in digicert.tsr -data ../SHA256SUMS.txt -CAfile ROOTS.pem
openssl ts -verify -in digicert.tsr -queryfile digicert.tsq -CAfile ROOTS.pem
openssl ts -reply -in sectigo.tsr -text
openssl ts -verify -in sectigo.tsr -data ../SHA256SUMS.txt -CAfile ROOTS.pem
openssl ts -verify -in sectigo.tsr -queryfile sectigo.tsq -CAfile ROOTS.pem
~~~

Add `-attime UNIX_SECONDS` to the verification calls for a check at each token's own signed time. The time authorities are DigiCert and Sectigo. One token from each covers the whole manifest. The public endpoints are `http://timestamp.digicert.com` and `https://timestamp.sectigo.com` (with its public HTTP endpoint as fallback). These are unsigned requests over a public network. Trust derives from the signed reply, the nonce, the imprint and the independent root chain. The request body sends the digest and protocol parameters, including an independent nonce, without file names or file contents.

## OpenTimestamps

`SHA256SUMS.txt.ots` is the initial receipt. Its file hash is SHA-256. An additional random 16-byte suffix and SHA-256 operation blind the uploaded commitment independently of the RFC 3161 requests. Public calendar submissions use HTTPS at the `/digest` paths of a.pool.opentimestamps.org, b.pool.opentimestamps.org and a.pool.eternitywall.com. Accepted calendar identifiers are listed in the verification output.

Local receipt parsing and a matching file digest alone **do not establish a Bitcoin timestamp or a trusted signing time**. There is no block wait during issuance. Keep the initial receipt unchanged. For a later upgrade, copy the manifest and the identically named sidecar into a separate directory. With the official OpenTimestamps client installed, the following illustrate the later workflow from that directory. The last two steps can require network access, calendar availability and a synchronized Bitcoin node.

~~~sh
ots info SHA256SUMS.txt.ots
ots upgrade SHA256SUMS.txt.ots
ots verify SHA256SUMS.txt.ots
~~~

## Issuing a new receipt set

Only the `issue` subcommand transmits requests. Run it only for an authorized manifest, using an empty, dedicated directory. A rerun reuses saved matching queries and validated replies and retries missing replies. It refuses to replace conflicting files. Each service is attempted independently, with one retry by default and a configurable `--retries 0` through `--retries 4`. At least one pending OTS calendar response is required. No proof upgrade is attempted.

~~~sh
python -B timestamp.py issue PATH_TO_MANIFEST NEW_RECEIPT_DIR
~~~

---

## 中文核验说明

两份 RFC 3161 时间戳和一份 OTS 初始回执共同绑定清单原字节的 SHA-256。请先复算清单列出的文件，再按上面的命令核验清单本身。请勿改变换行或编码。签名、摘要、随机数和独立根链都需核对。脚本分别给出签发时刻与核验时刻的证书链结果，未核验历史吊销状态。OTS 回执仍待上链核验。初始回执不能用作比特币出块证明。时间戳不能证明论文结论、作者身份或首创性。
