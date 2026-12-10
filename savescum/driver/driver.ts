import { Client } from "pg";
import * as sdk from "./savescum.ts";

const PGHOST = process.env.PGHOST ?? "turso";
const PGPORT = Number(process.env.PGPORT ?? "5432");
const PGUSER = process.env.PGUSER ?? "postgres";
const PGDATABASE = process.env.PGDATABASE ?? "postgres";

const NUM_ACCOUNTS = 6;
const INITIAL_BALANCE = 1000n;
const TOTAL_BALANCE = BigInt(NUM_ACCOUNTS) * INITIAL_BALANCE;
const KV_KEYS = ["k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7"] as const;
const KV_TAGS = ["t0", "t1", "t2", "t3"] as const;

interface LedgerEntry {
  seq: bigint;
  grp: number;
  amount: bigint;
  payloadLen: number;
  payloadHead: string;
}

const model = {
  nextLedgerSeq: 1n,
  nextTokenId: 1,
  nextKvVer: 1,
  ackedLedger: new Map<bigint, LedgerEntry>(),
  committedSeqVals: new Set<bigint>(),
  maxCommittedSeqVal: 0n,
  minAccountVer: Array<bigint>(NUM_ACCOUNTS).fill(0n),
  supportsIntegrityCheck: false,
  stepsSinceHeal: 0,
  consecutiveConnErrors: 0,
};

interface PgErrLike {
  code?: string;
  message?: string;
  errno?: number | string;
}

function errSummary(err: unknown): { code: string; message: string } {
  const e = err as PgErrLike | undefined;
  return {
    code: String(e?.code ?? e?.errno ?? "UNKNOWN"),
    message: String(e?.message ?? err),
  };
}

function isCorruptionError(err: unknown): boolean {
  const msg = errSummary(err).message.toLowerCase();
  return (
    msg.includes("corrupt") ||
    msg.includes("malformed") ||
    msg.includes("panic") ||
    msg.includes("unreachable") ||
    msg.includes("assertion failed")
  );
}

async function isExpectedTransientOrConflict(err: unknown): Promise<boolean> {
  const { code, message } = errSummary(err);
  const msg = message.toLowerCase();
  if (isCorruptionError(err)) return false;

  // Network / transport / timeout / restart
  if (
    code === "ECONNREFUSED" ||
    code === "ECONNRESET" ||
    code === "EPIPE" ||
    code === "ETIMEDOUT" ||
    code === "EHOSTUNREACH" ||
    code === "ENETUNREACH" ||
    code === "EAI_AGAIN" ||
    code === "57P01" ||
    code === "57P02" ||
    code === "57P03" ||
    code === "08000" ||
    code === "08003" ||
    code === "08006" ||
    msg.includes("connection terminated") ||
    msg.includes("connection closed") ||
    msg.includes("query read timeout") ||
    msg.includes("timeout expired") ||
    msg.includes("socket") ||
    msg.includes("eof") ||
    msg.includes("broken pipe")
  ) {
    return true;
  }

  // MVCC serialization / write-write conflict / lock contention
  if (
    code === "40001" ||
    code === "40P01" ||
    code === "55P03" ||
    msg.includes("conflict") ||
    msg.includes("serializ") ||
    msg.includes("busy") ||
    msg.includes("locked") ||
    msg.includes("concurrent")
  ) {
    return true;
  }

  // Disk / IO / memory faults injected by Savescum
  if (
    code === "53100" ||
    code === "53200" ||
    code === "53300" ||
    code === "58030" ||
    msg.includes("disk") ||
    msg.includes("no space") ||
    msg.includes("enospc") ||
    msg.includes("i/o error") ||
    msg.includes("io error") ||
    msg.includes("out of memory") ||
    msg.includes("cannot allocate") ||
    msg.includes("read-only") ||
    msg.includes("readonly")
  ) {
    return true;
  }

  // Under active disk/memory/pids faults, Turso may surface an internal SQLSTATE XX000
  const fs = await sdk.faultState();
  if (
    code === "XX000" &&
    (fs.isActive("turso", "disk_io_error") ||
      fs.isActive("turso", "disk_full") ||
      fs.isActive("turso", "memory_pressure") ||
      fs.isActive("turso", "pids_exhaust") ||
      fs.isActive("turso", "power_loss"))
  ) {
    return true;
  }

  return false;
}

function makePayload(seq: bigint, grp: number, amount: bigint, large: boolean): string {
  const head = `seq_${seq}_g${grp}_a${amount}`;
  if (!large) return head;
  const targetLen = 4500 + Number(seq % 5n) * 1200;
  const repeatUnit = `:${head}`;
  const reps = Math.max(1, Math.ceil((targetLen - head.length) / repeatUnit.length));
  return (head + repeatUnit.repeat(reps)).slice(0, targetLen);
}

async function withClient<T>(
  fn: (client: Client) => Promise<T>,
  timeoutMs = 2500
): Promise<{ ok: true; value: T } | { ok: false; err: unknown }> {
  const client = new Client({
    host: PGHOST,
    port: PGPORT,
    user: PGUSER,
    database: PGDATABASE,
    connectionTimeoutMillis: Math.min(1500, timeoutMs),
    query_timeout: timeoutMs,
  });
  client.on("error", () => {
    // Prevent unhandled EventEmitter errors on abrupt TCP RST / crash.
  });

  try {
    await client.connect();
    const value = await fn(client);
    model.consecutiveConnErrors = 0;
    return { ok: true, value };
  } catch (err) {
    model.consecutiveConnErrors += 1;
    if (isCorruptionError(err)) {
      sdk.always("no_corruption_or_panic_error", false, errSummary(err), "corruption_error");
    }
    return { ok: false, err };
  } finally {
    await client.end().catch(() => {});
  }
}

async function waitForServer(timeoutMs = 15_000): Promise<boolean> {
  const deadline = Date.now() + timeoutMs;
  while (Date.now() < deadline) {
    const res = await withClient(async (c) => {
      const r = await c.query("SELECT 1 AS ok");
      return r.rows[0]?.ok;
    }, 1000);
    if (res.ok && String(res.value) === "1") {
      return true;
    }
    await new Promise((r) => setTimeout(r, 100));
  }
  return false;
}

async function bootstrap(): Promise<void> {
  const ready = await waitForServer(20_000);
  sdk.always("bootstrap_server_ready", ready);
  if (!ready) {
    throw new Error("tursopg server never became ready during bootstrap");
  }

  const res = await withClient(async (c) => {
    await c.query(`
      CREATE TABLE accounts (
        id INT PRIMARY KEY,
        balance BIGINT NOT NULL CHECK (balance >= 0),
        ver BIGINT NOT NULL DEFAULT 0
      )
    `);
    for (let i = 0; i < NUM_ACCOUNTS; i++) {
      await c.query("INSERT INTO accounts (id, balance, ver) VALUES ($1, $2, 0)", [
        i,
        INITIAL_BALANCE.toString(),
      ]);
    }

    await c.query(`
      CREATE TABLE ledger (
        seq BIGINT PRIMARY KEY,
        grp INT NOT NULL,
        amount BIGINT NOT NULL,
        payload TEXT NOT NULL
      )
    `);
    await c.query(
      "INSERT INTO ledger (seq, grp, amount, payload) VALUES (0, 0, 0, 'bootstrap')"
    );

    await c.query(`
      CREATE TABLE rolled_back (
        token TEXT PRIMARY KEY,
        kind TEXT NOT NULL
      )
    `);

    await c.query(`
      CREATE TABLE kv (
        k TEXT PRIMARY KEY,
        v INT NOT NULL,
        tag TEXT NOT NULL
      )
    `);
    await c.query("CREATE INDEX idx_kv_tag ON kv (tag)");
    await c.query("CREATE UNIQUE INDEX idx_kv_unique_v ON kv (v)");
    await c.query("CREATE INDEX idx_kv_high ON kv (tag) WHERE v >= 10");

    await c.query("CREATE SEQUENCE tx_seq START 1 INCREMENT 1");
    await c.query(`
      CREATE TABLE seq_log (
        val BIGINT PRIMARY KEY,
        writer TEXT NOT NULL
      )
    `);

    // Row-Level Security fixture
    await c.query("CREATE ROLE rls_reader NOLOGIN");
    await c.query(`
      CREATE TABLE secrets (
        id INT PRIMARY KEY,
        owner TEXT NOT NULL,
        val TEXT NOT NULL
      )
    `);
    await c.query(`
      INSERT INTO secrets (id, owner, val) VALUES
        (1, 'alice', 'a1'),
        (2, 'bob', 'b1'),
        (3, 'alice', 'a2'),
        (4, 'bob', 'b2')
    `);
    await c.query("GRANT SELECT ON secrets TO rls_reader");
    await c.query("ALTER TABLE secrets ENABLE ROW LEVEL SECURITY");
    await c.query(
      "CREATE POLICY p_alice ON secrets FOR SELECT TO rls_reader USING (owner = 'alice')"
    );

    // Probe table-valued pragma_integrity_check
    try {
      const ic = await c.query("SELECT * FROM pragma_integrity_check");
      if (ic.rows.length === 1 && Object.values(ic.rows[0])[0] === "ok") {
        model.supportsIntegrityCheck = true;
      }
    } catch {
      model.supportsIntegrityCheck = false;
    }
  }, 10_000);

  sdk.always("bootstrap_schema_created", res.ok, res.ok ? undefined : errSummary(res.err));
  if (!res.ok) {
    throw new Error(`bootstrap DDL failed: ${JSON.stringify(errSummary(res.err))}`);
  }

  model.ackedLedger.set(0n, {
    seq: 0n,
    grp: 0,
    amount: 0n,
    payloadLen: "bootstrap".length,
    payloadHead: "bootstrap",
  });
  console.log(`[bootstrap] done (integrity_check=${model.supportsIntegrityCheck})`);
}

async function runBankTransfer(useSavepoint: boolean): Promise<void> {
  const from = sdk.drawInt(0, NUM_ACCOUNTS - 1);
  let to = sdk.drawInt(0, NUM_ACCOUNTS - 2);
  if (to >= from) to += 1;
  const delta = BigInt(sdk.drawInt(1, 250));
  const spToken = `sp_bank_${model.nextTokenId++}`;

  const res = await withClient(async (c) => {
    await c.query("BEGIN");
    try {
      const r = await c.query("SELECT balance FROM accounts WHERE id = $1", [from]);
      if (r.rows.length !== 1) {
        await c.query("ROLLBACK").catch(() => {});
        return { committed: false as const };
      }
      const bal = BigInt(r.rows[0].balance);
      if (bal < delta) {
        await c.query("ROLLBACK");
        return { committed: false as const };
      }

      if (useSavepoint) {
        await c.query("SAVEPOINT sp_bad");
        await c.query("INSERT INTO rolled_back (token, kind) VALUES ($1, 'sp_bank')", [spToken]);
        await c.query("UPDATE accounts SET balance = balance + 77777 WHERE id = $1", [to]);
        await c.query("ROLLBACK TO SAVEPOINT sp_bad");
        await c.query("RELEASE SAVEPOINT sp_bad");
      }

      const d1 = await c.query(
        "UPDATE accounts SET balance = balance - $1, ver = ver + 1 WHERE id = $2 RETURNING balance, ver",
        [delta.toString(), from]
      );
      const d2 = await c.query(
        "UPDATE accounts SET balance = balance + $1, ver = ver + 1 WHERE id = $2 RETURNING balance, ver",
        [delta.toString(), to]
      );
      await c.query("COMMIT");

      const fromVer = BigInt(d1.rows[0].ver);
      const toVer = BigInt(d2.rows[0].ver);
      return { committed: true as const, fromVer, toVer };
    } catch (err) {
      await c.query("ROLLBACK").catch(() => {});
      throw err;
    }
  });

  if (res.ok && res.value.committed) {
    if (res.value.fromVer > model.minAccountVer[from]) {
      model.minAccountVer[from] = res.value.fromVer;
    }
    if (res.value.toVer > model.minAccountVer[to]) {
      model.minAccountVer[to] = res.value.toVer;
    }
    sdk.sometimes("bank_transfer_committed", true);
    if (useSavepoint) {
      sdk.sometimes("bank_transfer_with_savepoint_committed", true);
    }
  } else if (!res.ok && !(await isExpectedTransientOrConflict(res.err))) {
    sdk.always("bank_transfer_no_unexpected_error", false, errSummary(res.err), "bank_transfer_err");
  }
}

async function runLedgerWrite(
  withSavepoint: boolean,
  largePayload: boolean,
  withErrorRecovery: boolean
): Promise<void> {
  const batchCount = largePayload ? sdk.drawInt(2, 5) : 1;
  const entries: Array<{ entry: LedgerEntry; payload: string }> = [];
  for (let i = 0; i < batchCount; i++) {
    const seq = model.nextLedgerSeq++;
    const grp = sdk.drawInt(0, 3);
    const amount = BigInt(sdk.drawInt(1, 500));
    const payload = makePayload(seq, grp, amount, largePayload);
    entries.push({
      entry: {
        seq,
        grp,
        amount,
        payloadLen: payload.length,
        payloadHead: payload.slice(0, 32),
      },
      payload,
    });
  }
  const spToken = `sp_ledger_${model.nextTokenId++}`;

  const res = await withClient(async (c) => {
    await c.query("BEGIN");
    try {
      if (withSavepoint) {
        await c.query("SAVEPOINT sp_l");
        await c.query("INSERT INTO rolled_back (token, kind) VALUES ($1, 'sp_ledger')", [spToken]);
        await c.query("ROLLBACK TO SAVEPOINT sp_l");
        await c.query("RELEASE SAVEPOINT sp_l");
      }

      for (const item of entries) {
        await c.query(
          "INSERT INTO ledger (seq, grp, amount, payload) VALUES ($1, $2, $3, $4)",
          [item.entry.seq.toString(), item.entry.grp, item.entry.amount.toString(), item.payload]
        );
      }

      if (withErrorRecovery) {
        // Test savepoint recovery from a CHECK constraint violation inside a transaction block
        await c.query("SAVEPOINT sp_err");
        await c.query("INSERT INTO rolled_back (token, kind) VALUES ($1, 'sp_err_pre')", [
          `${spToken}_e`,
        ]);
        let gotCheckViolation = false;
        try {
          await c.query("UPDATE accounts SET balance = -1 WHERE id = 0");
        } catch (err) {
          if (errSummary(err).code === "23514") {
            gotCheckViolation = true;
          } else {
            throw err;
          }
        }
        sdk.always("check_constraint_rejects_negative_balance", gotCheckViolation);
        await c.query("ROLLBACK TO SAVEPOINT sp_err");
        await c.query("RELEASE SAVEPOINT sp_err");
      }

      await c.query("COMMIT");
      return true;
    } catch (err) {
      await c.query("ROLLBACK").catch(() => {});
      throw err;
    }
  });

  if (res.ok && res.value) {
    for (const item of entries) {
      model.ackedLedger.set(item.entry.seq, item.entry);
    }
    sdk.sometimes("ledger_write_committed", true);
    if (largePayload) {
      sdk.sometimes("large_payload_batch_committed", true);
    }
    if (withErrorRecovery) {
      sdk.sometimes("savepoint_error_recovery_committed", true);
    }
  } else if (!res.ok && !(await isExpectedTransientOrConflict(res.err))) {
    sdk.always("ledger_write_no_unexpected_error", false, errSummary(res.err), "ledger_write_err");
  }
}

async function runSequenceStep(): Promise<void> {
  const writer = `w_${model.nextTokenId++}`;
  const res = await withClient(async (c) => {
    await c.query("BEGIN");
    try {
      const r = await c.query("SELECT nextval('tx_seq') AS v");
      const val = BigInt(r.rows[0].v);
      await c.query("INSERT INTO seq_log (val, writer) VALUES ($1, $2)", [val.toString(), writer]);
      await c.query("COMMIT");
      return val;
    } catch (err) {
      await c.query("ROLLBACK").catch(() => {});
      throw err;
    }
  });

  if (res.ok) {
    const val = res.value;
    const isDuplicate = model.committedSeqVals.has(val);
    sdk.always("sequence_no_duplicate_committed_values", !isDuplicate, {
      val: val.toString(),
      maxSeen: model.maxCommittedSeqVal.toString(),
      totalCommitted: model.committedSeqVals.size,
    });
    model.committedSeqVals.add(val);
    if (val > model.maxCommittedSeqVal) {
      model.maxCommittedSeqVal = val;
    }
    sdk.sometimes("sequence_step_committed", true);
  } else if (!(await isExpectedTransientOrConflict(res.err))) {
    sdk.always("sequence_no_unexpected_error", false, errSummary(res.err), "seq_err");
  }
}

async function runExplicitRollback(): Promise<void> {
  const token = `abort_${model.nextTokenId++}`;
  const res = await withClient(async (c) => {
    await c.query("BEGIN");
    try {
      await c.query("INSERT INTO rolled_back (token, kind) VALUES ($1, 'full_abort')", [token]);
      // Temporarily break conservation inside the uncommitted transaction.
      await c.query("UPDATE accounts SET balance = balance + 50000 WHERE id = 0");
      await c.query("ROLLBACK");
      return true;
    } catch (err) {
      await c.query("ROLLBACK").catch(() => {});
      throw err;
    }
  });

  if (res.ok) {
    sdk.sometimes("explicit_rollback_completed", true);
  } else if (!(await isExpectedTransientOrConflict(res.err))) {
    sdk.always("explicit_rollback_no_unexpected_error", false, errSummary(res.err), "rollback_err");
  }
}

async function runKvIndexOp(): Promise<void> {
  const key = KV_KEYS[sdk.drawInt(0, KV_KEYS.length - 1)];
  const tag = KV_TAGS[sdk.drawInt(0, KV_TAGS.length - 1)];
  const doDelete = sdk.drawBool(0.3);
  const ver = model.nextKvVer++;

  const res = await withClient(async (c) => {
    await c.query("BEGIN");
    try {
      if (doDelete) {
        await c.query("DELETE FROM kv WHERE k = $1", [key]);
      } else {
        const up = await c.query(
          `INSERT INTO kv (k, v, tag) VALUES ($1, $2, $3)
           ON CONFLICT (k) DO UPDATE SET v = EXCLUDED.v, tag = EXCLUDED.tag
           RETURNING v`,
          [key, ver, tag]
        );
        sdk.always(
          "upsert_returning_matches_written_value",
          up.rows.length === 1 && Number(up.rows[0].v) === ver,
          { key, expected: ver, got: up.rows }
        );
      }
      await c.query("COMMIT");
      return true;
    } catch (err) {
      await c.query("ROLLBACK").catch(() => {});
      throw err;
    }
  });

  if (res.ok) {
    sdk.sometimes(doDelete ? "kv_delete_committed" : "kv_upsert_committed", true);
  } else {
    const code = errSummary(res.err).code;
    const isExpectedRace = code === "23505";
    if (!isExpectedRace && !(await isExpectedTransientOrConflict(res.err))) {
      sdk.always("kv_op_no_unexpected_error", false, errSummary(res.err), "kv_op_err");
    }
  }
}

async function runSnapshotIsolationCheck(): Promise<void> {
  const res = await withClient(async (reader) => {
    await reader.query("BEGIN");
    try {
      const snap1 = await reader.query("SELECT id, balance, ver FROM accounts ORDER BY id");
      // Concurrently perform a bank transfer on a separate connection.
      await runBankTransfer(false);
      const snap2 = await reader.query("SELECT id, balance, ver FROM accounts ORDER BY id");
      await reader.query("COMMIT");

      const s1 = JSON.stringify(snap1.rows);
      const s2 = JSON.stringify(snap2.rows);
      sdk.always("snapshot_isolation_repeatable_read", s1 === s2, {
        snap1: snap1.rows,
        snap2: snap2.rows,
      });
      sdk.sometimes("snapshot_isolation_checked", true);
      return true;
    } catch (err) {
      await reader.query("ROLLBACK").catch(() => {});
      throw err;
    }
  });

  if (!res.ok && !(await isExpectedTransientOrConflict(res.err))) {
    sdk.always("snapshot_check_no_unexpected_error", false, errSummary(res.err), "snapshot_err");
  }
}

async function runRlsAndDdlRollbackCheck(): Promise<void> {
  const rlsRes = await withClient(async (c) => {
    await c.query("BEGIN");
    try {
      await c.query("SET LOCAL ROLE rls_reader");
      const rows = await c.query("SELECT id, owner FROM secrets ORDER BY id");
      await c.query("COMMIT");

      const leaked = rows.rows.filter((r) => r.owner !== "alice");
      sdk.always("rls_never_leaks_unauthorized_rows", leaked.length === 0 && rows.rows.length === 2, {
        count: rows.rows.length,
        leaked,
      });
      sdk.sometimes("rls_policy_verified", true);
    } catch (err) {
      await c.query("ROLLBACK").catch(() => {});
      throw err;
    }
  });
  if (!rlsRes.ok && !(await isExpectedTransientOrConflict(rlsRes.err))) {
    sdk.always("rls_check_no_unexpected_error", false, errSummary(rlsRes.err), "rls_err");
  }

  const tmpName = `tmp_ddl_${model.nextTokenId++}`;
  const ddlRes = await withClient(async (c) => {
    await c.query("BEGIN");
    try {
      await c.query(`CREATE TABLE ${tmpName} (id INT PRIMARY KEY, v TEXT)`);
      await c.query(`INSERT INTO ${tmpName} VALUES (1, 'ghost')`);
      await c.query("ROLLBACK");

      const check = await c.query("SELECT relname FROM pg_class WHERE relname = $1", [tmpName]);
      sdk.always("ddl_rollback_leaves_no_ghost_table", check.rows.length === 0, {
        tmpName,
        found: check.rows,
      });
      sdk.sometimes("ddl_rollback_verified", true);
    } catch (err) {
      await c.query("ROLLBACK").catch(() => {});
      throw err;
    }
  });
  if (!ddlRes.ok && !(await isExpectedTransientOrConflict(ddlRes.err))) {
    sdk.always("ddl_rollback_no_unexpected_error", false, errSummary(ddlRes.err), "ddl_rollback_err");
  }
}

async function auditAllInvariants(phase: string): Promise<boolean> {
  const res = await withClient(async (c) => {
    await c.query("BEGIN");
    try {
      // 1. Bank conservation + version monotonicity
      const accts = await c.query("SELECT id, balance, ver FROM accounts ORDER BY id");
      let sumBal = 0n;
      let minBal = 0n;
      const verRegressions: Array<{ id: number; expectedMin: string; actual: string }> = [];

      for (let i = 0; i < accts.rows.length; i++) {
        const row = accts.rows[i];
        const id = Number(row.id);
        const bal = BigInt(row.balance);
        const ver = BigInt(row.ver);
        sumBal += bal;
        if (i === 0 || bal < minBal) minBal = bal;
        if (id >= 0 && id < NUM_ACCOUNTS && ver < model.minAccountVer[id]) {
          verRegressions.push({
            id,
            expectedMin: model.minAccountVer[id].toString(),
            actual: ver.toString(),
          });
        }
      }

      sdk.always(
        "bank_conservation_invariant",
        accts.rows.length === NUM_ACCOUNTS && sumBal === TOTAL_BALANCE && minBal >= 0n,
        {
          phase,
          accountCount: accts.rows.length,
          sumBal: sumBal.toString(),
          expectedSum: TOTAL_BALANCE.toString(),
          minBal: minBal.toString(),
          rows: accts.rows,
        }
      );

      sdk.always("account_version_monotonic", verRegressions.length === 0, {
        phase,
        verRegressions,
      });

      // 2. Durable ledger: every acknowledged commit must still exist with intact payload
      const ledgerRows = await c.query(
        "SELECT seq, grp, amount, length(payload) AS plen, substr(payload, 1, 32) AS phead FROM ledger ORDER BY seq"
      );
      const observedLedger = new Map<bigint, LedgerEntry>();
      for (const r of ledgerRows.rows) {
        const seq = BigInt(r.seq);
        observedLedger.set(seq, {
          seq,
          grp: Number(r.grp),
          amount: BigInt(r.amount),
          payloadLen: Number(r.plen),
          payloadHead: String(r.phead),
        });
      }

      const missingSeqs: string[] = [];
      const corruptedSeqs: Array<Record<string, unknown>> = [];
      for (const [seq, expected] of model.ackedLedger.entries()) {
        const got = observedLedger.get(seq);
        if (!got) {
          missingSeqs.push(seq.toString());
        } else if (
          got.grp !== expected.grp ||
          got.amount !== expected.amount ||
          got.payloadLen !== expected.payloadLen ||
          got.payloadHead !== expected.payloadHead
        ) {
          corruptedSeqs.push({
            seq: seq.toString(),
            expected: { ...expected, seq: expected.seq.toString(), amount: expected.amount.toString() },
            got: { ...got, seq: got.seq.toString(), amount: got.amount.toString() },
          });
        }
      }

      sdk.always(
        "durable_ledger_no_lost_commits",
        missingSeqs.length === 0 && corruptedSeqs.length === 0,
        {
          phase,
          ackedCount: model.ackedLedger.size,
          observedCount: observedLedger.size,
          missingSample: missingSeqs.slice(0, 10),
          corruptedSample: corruptedSeqs.slice(0, 5),
        }
      );

      // 3. Committed sequence rows must all survive durably
      const seqRows = await c.query("SELECT val FROM seq_log");
      const observedSeqs = new Set<bigint>(seqRows.rows.map((r) => BigInt(r.val)));
      const missingSeqVals: string[] = [];
      for (const v of model.committedSeqVals) {
        if (!observedSeqs.has(v)) missingSeqVals.push(v.toString());
      }
      sdk.always("durable_seq_log_no_lost_commits", missingSeqVals.length === 0, {
        phase,
        expectedCount: model.committedSeqVals.size,
        observedCount: observedSeqs.size,
        missingSample: missingSeqVals.slice(0, 10),
      });

      // 4. Rolled-back rows must never leak
      const rb = await c.query("SELECT token, kind FROM rolled_back LIMIT 5");
      sdk.always("rollback_never_leaks", rb.rows.length === 0, {
        phase,
        leakedRows: rb.rows,
      });

      // 5. Secondary, unique, and partial index consistency vs full table scan
      const allKv = await c.query("SELECT k, v, tag FROM kv");
      const scanTagCounts = new Map<string, number>();
      const scanHighTagCounts = new Map<string, number>();
      const seenVals = new Set<number>();
      let dupV = false;
      for (const r of allKv.rows) {
        const t = String(r.tag);
        const v = Number(r.v);
        if (seenVals.has(v)) dupV = true;
        seenVals.add(v);
        scanTagCounts.set(t, (scanTagCounts.get(t) ?? 0) + 1);
        if (v >= 10) {
          scanHighTagCounts.set(t, (scanHighTagCounts.get(t) ?? 0) + 1);
        }
      }
      sdk.always("unique_index_no_duplicate_values", !dupV, {
        phase,
        rowCount: allKv.rows.length,
      });

      for (const tag of KV_TAGS) {
        const idxRes = await c.query("SELECT COUNT(*) AS cnt FROM kv WHERE tag = $1", [tag]);
        const idxCnt = Number(idxRes.rows[0].cnt);
        const scanCnt = scanTagCounts.get(tag) ?? 0;
        sdk.always("secondary_index_matches_scan", idxCnt === scanCnt, {
          phase,
          tag,
          idxCnt,
          scanCnt,
        });

        const partRes = await c.query(
          "SELECT COUNT(*) AS cnt FROM kv WHERE tag = $1 AND v >= 10",
          [tag]
        );
        const partCnt = Number(partRes.rows[0].cnt);
        const scanHighCnt = scanHighTagCounts.get(tag) ?? 0;
        sdk.always("partial_index_matches_scan", partCnt === scanHighCnt, {
          phase,
          tag,
          partCnt,
          scanHighCnt,
        });
      }

      // 6. B-tree integrity check
      if (model.supportsIntegrityCheck) {
        const ic = await c.query("SELECT * FROM pragma_integrity_check");
        const icVals = ic.rows.map((r) => String(Object.values(r)[0]));
        sdk.always("btree_integrity_check_ok", icVals.length === 1 && icVals[0] === "ok", {
          phase,
          integrityResult: icVals.slice(0, 5),
        });
      }

      await c.query("COMMIT");
      sdk.sometimes("full_audit_passed", true);
      return true;
    } catch (err) {
      await c.query("ROLLBACK").catch(() => {});
      throw err;
    }
  }, 4000);

  if (!res.ok && !(await isExpectedTransientOrConflict(res.err))) {
    sdk.always("audit_no_unexpected_error", false, errSummary(res.err), "audit_err");
  }
  return res.ok;
}

async function healAndVerify(): Promise<void> {
  const fs = await sdk.faultState();
  if (fs.globalActive.length > 0) {
    await auditAllInvariants("during_fault");
    return;
  }

  const ok = await sdk.eventuallyWithin(
    "server_recovers_after_faults",
    10_000,
    async () => {
      if ((await sdk.faultState()).globalActive.length > 0) return true;
      return await auditAllInvariants("post_heal");
    },
    { pollIntervalMs: 150 }
  );
  if (ok) {
    sdk.sometimes("recovered_and_audited_clean", true);
  }
}

async function main(): Promise<void> {
  const prepared = await sdk.prepareWorkload({ defaultEngine: "libhegel" });
  await bootstrap();
  await auditAllInvariants("bootstrap");

  sdk.setupComplete();
  await sdk.flush();

  const features = sdk.swarmFeatures(
    [
      "bank_transfers",
      "ledger_durability",
      "large_payload_checkpoint",
      "savepoint_rollbacks",
      "sequence_monotonicity",
      "kv_indexes",
      "snapshot_isolation",
      "rls_and_ddl",
      "concurrent_bursts",
    ] as const,
    { minActive: 3, allOnProbability: 0.35 }
  );

  interface EpisodeState {
    step: number;
  }

  await sdk.runWorkload<EpisodeState>({
    prepared,
    initialState: () => ({ step: 0 }),
    stepCount: 40,
    maxEpisodes: 100,
    rules: {
      bank_transfer: {
        when: () => features.bank_transfers,
        weight: 4,
        apply: async (_ctx, state) => {
          state.step += 1;
          model.stepsSinceHeal += 1;
          await runBankTransfer(features.savepoint_rollbacks && sdk.drawBool(0.4));
        },
      },
      bank_concurrent_burst: {
        when: () => features.bank_transfers && features.concurrent_bursts,
        weight: 3,
        apply: async (_ctx, state) => {
          state.step += 1;
          model.stepsSinceHeal += 1;
          const n = sdk.buggify("bank_triple_burst", 0.35) ? 3 : 2;
          await Promise.all(
            Array.from({ length: n }, () =>
              runBankTransfer(features.savepoint_rollbacks && sdk.drawBool(0.35))
            )
          );
        },
      },
      ledger_write: {
        when: () => features.ledger_durability,
        weight: 4,
        apply: async (_ctx, state) => {
          state.step += 1;
          model.stepsSinceHeal += 1;
          const large = features.large_payload_checkpoint && sdk.drawBool(0.35);
          const withErrRec = features.savepoint_rollbacks && sdk.drawBool(0.25);
          await runLedgerWrite(
            features.savepoint_rollbacks && sdk.drawBool(0.35),
            large,
            withErrRec
          );
        },
      },
      sequence_step: {
        when: () => features.sequence_monotonicity,
        weight: 3,
        apply: async (_ctx, state) => {
          state.step += 1;
          model.stepsSinceHeal += 1;
          if (features.concurrent_bursts && sdk.drawBool(0.45)) {
            await Promise.all([runSequenceStep(), runSequenceStep()]);
          } else {
            await runSequenceStep();
          }
        },
      },
      explicit_rollback: {
        when: () => features.savepoint_rollbacks,
        weight: 2,
        apply: async (_ctx, state) => {
          state.step += 1;
          model.stepsSinceHeal += 1;
          await runExplicitRollback();
        },
      },
      kv_index_op: {
        when: () => features.kv_indexes,
        weight: 3,
        apply: async (_ctx, state) => {
          state.step += 1;
          model.stepsSinceHeal += 1;
          if (features.concurrent_bursts && sdk.drawBool(0.45)) {
            await Promise.all([runKvIndexOp(), runKvIndexOp()]);
          } else {
            await runKvIndexOp();
          }
        },
      },
      snapshot_isolation: {
        when: () => features.snapshot_isolation && features.bank_transfers,
        weight: 2,
        apply: async (_ctx, state) => {
          state.step += 1;
          model.stepsSinceHeal += 1;
          await runSnapshotIsolationCheck();
        },
      },
      rls_and_ddl: {
        when: () => features.rls_and_ddl,
        weight: 2,
        apply: async (_ctx, state) => {
          state.step += 1;
          model.stepsSinceHeal += 1;
          await runRlsAndDdlRollbackCheck();
        },
      },
      audit_invariants: {
        weight: 3,
        apply: async (_ctx, state) => {
          state.step += 1;
          model.stepsSinceHeal += 1;
          await auditAllInvariants("periodic");
        },
      },
      heal_check: {
        when: () => model.stepsSinceHeal >= 20,
        weight: 2,
        apply: async (_ctx, state) => {
          state.step += 1;
          model.stepsSinceHeal = 0;
          await healAndVerify();
        },
      },
    },
    invariants: {
      periodic_full_audit: {
        alwaysCheck: false,
        check: async () => {
          await auditAllInvariants("invariant_hook");
        },
      },
    },
  });

  await healAndVerify();
  await sdk.flush();
}

main().catch((err) => {
  sdk.always("driver_no_uncaught_error", false, err instanceof Error ? err.message : String(err));
  console.error("[driver] fatal:", err);
  process.exit(1);
});
