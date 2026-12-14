-- The SQLite smoke query (PLAN.md, Testing 9), run by tests/realcode/run.sh
-- through the shell built from the --emit=c output and through the shell
-- built from the original sources; the outputs must be identical.
.headers on
.mode list
SELECT sqlite_version(), 1 + 1, 7 / 2, 7 % 3, 7.0 / 2, -9223372036854775807 - 1;
SELECT printf('%5.2f|%-6s|%x|%e|%q', 3.14159, 'ab', 255, 12345.678, 'it''s');
CREATE TABLE t(id INTEGER PRIMARY KEY, name TEXT NOT NULL, score REAL, tag BLOB);
CREATE INDEX t_name ON t(name);
BEGIN;
WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT i + 1 FROM n WHERE i < 2000)
INSERT INTO t(name, score, tag)
  SELECT 'name' || (i % 97), (i * 37 % 1000) / 7.0, zeroblob(i % 5) || x'00ff' FROM n;
COMMIT;
SELECT count(*), sum(score), round(avg(score), 6), min(name), max(name), total(length(tag)), hex(max(tag)) FROM t;
SELECT name, count(*) AS c, round(sum(score), 3) FROM t GROUP BY name ORDER BY c DESC, name LIMIT 5;
SELECT id, name, score, rank() OVER (PARTITION BY name ORDER BY score DESC) AS r
  FROM t WHERE name IN ('name1', 'name2') ORDER BY name, r, id LIMIT 8;
CREATE TABLE u(k TEXT PRIMARY KEY, v INTEGER) WITHOUT ROWID;
INSERT INTO u VALUES ('name1', 10), ('name5', 50), ('zzz', 0);
SELECT u.k, u.v, count(t.id) FROM u LEFT JOIN t ON t.name = u.k GROUP BY u.k ORDER BY u.k;
CREATE VIEW top AS SELECT name, max(score) AS m FROM t GROUP BY name;
CREATE TRIGGER t_del AFTER DELETE ON t BEGIN UPDATE u SET v = v + 1 WHERE k = old.name; END;
DELETE FROM t WHERE name = 'name5' AND score > 100;
SELECT * FROM u ORDER BY k;
SELECT count(*), round(sum(m), 4) FROM top;
UPDATE t SET score = score * 2 WHERE id % 100 = 0;
SELECT group_concat(id, ',') FROM (SELECT id FROM t WHERE id % 100 = 0 ORDER BY id);
SELECT json_object('a', 1, 'b', json_array(1, 2.5, 'x', NULL)), json_extract('{"p":{"q":[3,4]}}', '$.p.q[1]');
SELECT upper('abc'), lower('ÀBC'), substr('hello world', 7), replace('aaa', 'a', 'bc'), hex(zeroblob(3)), quote(x'0102');
SELECT CAST('12abc' AS INTEGER), CAST(3.99 AS INTEGER), typeof(1), typeof(1.0), typeof('1'), typeof(x'01'), typeof(NULL);
SELECT 1e308 * 10, -1e308 * 10, 0.1 + 0.2, 1.0 / 3, 2.5e-310, round(2.5), round(-2.5);
SELECT date('2024-02-28', '+1 day'), datetime(0, 'unixepoch'), strftime('%j %W', '2024-12-31');
SELECT a, b FROM (SELECT 1 AS a, 2 AS b UNION SELECT 3, 4 EXCEPT SELECT 3, 4) ORDER BY a;
PRAGMA integrity_check;
EXPLAIN QUERY PLAN SELECT * FROM t WHERE name = 'name3';
SAVEPOINT s1; DELETE FROM t; ROLLBACK TO s1; RELEASE s1;
SELECT count(*) FROM t;
SELECT total_changes() > 0;
