// Fastest Top-10 Word Frequency Sprint in Node.
// One byte pass over the input: no per-word strings, no regex, no Map.
// Distinct words live as (offset, length) pairs pointing straight into the
// input buffer; an open-addressing table counts them, then the ten best
// (count desc, byte-lexicographic asc on ties) are written out.
//
// Run as: node main.ts
// Reads every *.in file in MAKEFUN_INPUT_DIR (or /input) and writes the
// matching *.out file to MAKEFUN_OUTPUT_DIR (or /output).
// Deterministic: no clock, no randomness, no environment-dependent output.

const { readdirSync, readFileSync, writeFileSync } = require('node:fs');

const IS_LETTER_LO = 97; // 'a'
const IS_LETTER_HI = 122; // 'z'

// True when the len bytes at a and at b inside buf are identical.
// Compares from the end first, so words that share a long prefix are
// rejected on their differing tail byte; equal words cost one cheap
// indexed load per byte and no method call at all (a DataView call per
// 4-byte chunk costs far more than the loads it saves at these sizes).
function wordsEqual(buf, a, b, len) {
  let k = len;
  while (k > 0) {
    k--;
    if (buf[a + k] !== buf[b + k]) return false;
  }
  return true;
}

// Byte-lexicographic order of two words in buf: negative when the first
// word sorts first, positive when it sorts later, 0 when identical.
// A shorter word that is a prefix of the other sorts first ('ab' < 'aba').
// Plain indexed loads: this runs only over distinct words in the top-10
// pass, so no wide-load trickery is worth a method call here.
function wordsCompare(buf, aOff, aLen, bOff, bLen) {
  const shared = aLen < bLen ? aLen : bLen;
  for (let k = 0; k < shared; k++) {
    const d = buf[aOff + k] - buf[bOff + k];
    if (d !== 0) return d;
  }
  return aLen - bLen;
}

// Count the words in one input buffer and return the top-10 report text:
// one 'word count\n' line per word, count descending, ties in ascending
// byte-lexicographic order. At most ten lines; fewer when fewer words exist.
function topTen(buf) {
  const n = buf.length;

  // Table capacity follows the input size: tiny examples must not pay to
  // zero-fill a huge table, large inputs must not resize mid-scan.
  let cap = n < 4096 ? 512 : (n < 262144 ? 16384 : 65536);
  let mask = cap - 1;
  let growAt = cap >> 1; // rehash once the load passes one half

  let counts = new Int32Array(cap); // 0 marks an empty slot; counts reach 131074
  let hashes = new Int32Array(cap); // full 32-bit hash, for fast probe rejection
  let offs = new Int32Array(cap); // word start inside buf
  let lens = new Int32Array(cap); // word length in bytes
  let used = new Int32Array(growAt + 1); // occupied slot ids, in first-seen order
  let distinct = 0;

  let i = 0;
  while (i < n) {
    // Skip separators (anything outside 'a'..'z').
    while (i < n) {
      const c = buf[i];
      if (c >= IS_LETTER_LO && c <= IS_LETTER_HI) break;
      i++;
    }
    if (i >= n) break;

    // Scan one word and fold its bytes into the hash as they pass.
    const start = i;
    let h = 0x27d4eb2d;
    do {
      const c = buf[i];
      if (c < IS_LETTER_LO || c > IS_LETTER_HI) break;
      h = (Math.imul(h ^ c, -1640531527) ^ (h >>> 15)) | 0;
      i++;
    } while (i < n);
    const len = i - start;

    // Mix the length in so same-prefix words of different lengths spread out.
    h = Math.imul((h ^ len) ^ (h >>> 16), -2048144789);
    h = (h ^ (h >>> 13)) | 0;

    // Open addressing with linear probing. A slot matches only when hash,
    // length and every byte agree, so planted hash collisions stay correct.
    let slot = h & mask;
    for (;;) {
      const cnt = counts[slot];
      if (cnt === 0) {
        counts[slot] = 1;
        hashes[slot] = h;
        offs[slot] = start;
        lens[slot] = len;
        used[distinct] = slot;
        distinct++;
        if (distinct >= growAt) {
          cap <<= 1;
          mask = cap - 1;
          growAt = cap >> 1;
          const nextCounts = new Int32Array(cap);
          const nextHashes = new Int32Array(cap);
          const nextOffs = new Int32Array(cap);
          const nextLens = new Int32Array(cap);
          const nextUsed = new Int32Array(growAt + 1);
          for (let u = 0; u < distinct; u++) {
            const old = used[u];
            const oldHash = hashes[old];
            let s = oldHash & mask;
            while (nextCounts[s] !== 0) s = (s + 1) & mask;
            nextCounts[s] = counts[old];
            nextHashes[s] = oldHash;
            nextOffs[s] = offs[old];
            nextLens[s] = lens[old];
            nextUsed[u] = s;
          }
          counts = nextCounts;
          hashes = nextHashes;
          offs = nextOffs;
          lens = nextLens;
          used = nextUsed;
        }
        break;
      }
      if (hashes[slot] === h && lens[slot] === len && wordsEqual(buf, start, offs[slot], len)) {
        counts[slot] = cnt + 1;
        break;
      }
      slot = (slot + 1) & mask;
    }
  }

  // Pick the ten best distinct words. The list stays sorted best-first;
  // the 10th entry is the gatekeeper: anything worse than it is skipped
  // without a single byte compare, and a tie must beat it lexicographically.
  const top = new Int32Array(10);
  let topLen = 0;
  for (let u = 0; u < distinct; u++) {
    const slot = used[u];
    const cnt = counts[slot];
    if (topLen === 10) {
      const worst = top[9];
      const worstCnt = counts[worst];
      if (cnt < worstCnt) continue;
      if (cnt === worstCnt && wordsCompare(buf, offs[slot], lens[slot], offs[worst], lens[worst]) >= 0) continue;
    }
    let pos = topLen < 10 ? topLen : 9;
    if (topLen < 10) topLen++;
    while (pos > 0) {
      const prev = top[pos - 1];
      const prevCnt = counts[prev];
      if (cnt < prevCnt) break;
      if (cnt === prevCnt && wordsCompare(buf, offs[slot], lens[slot], offs[prev], lens[prev]) >= 0) break;
      top[pos] = prev;
      pos--;
    }
    top[pos] = slot;
  }

  // Materialise only the winners as text; every line ends with '\n'.
  let out = '';
  for (let r = 0; r < topLen; r++) {
    const s = top[r];
    const o = offs[s];
    out += buf.toString('latin1', o, o + lens[s]) + ' ' + counts[s] + '\n';
  }
  return out;
}

const inDir = (process.env.MAKEFUN_INPUT_DIR || '/input').replace(/\/+$/, '');
const outDir = (process.env.MAKEFUN_OUTPUT_DIR || '/output').replace(/\/+$/, '');
const files = readdirSync(inDir);
if (files.length > 1) files.sort();
for (const name of files) {
  if (name.length > 3 && name.endsWith('.in')) {
    const id = name.slice(0, -3);
    const input = readFileSync(inDir + '/' + name);
    writeFileSync(outDir + '/' + id + '.out', topTen(input));
  }
}
