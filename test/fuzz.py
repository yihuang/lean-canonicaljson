#!/usr/bin/env python3
"""Differential test of lean-json's canonical form against an independent
Python implementation of the JSON Canonical Form specification
(https://gibson042.github.io/canonicaljson-spec/).

Two checks are run:

1. random *canonical* texts are fed to the verified strict parser, which must
   accept them and reproduce them exactly;
2. random *RFC 8259* texts (whitespace, arbitrary number and escape spellings,
   unsorted/duplicate names) are fed to the canonicaliser, which must match the
   reference canonical form.

Usage (from the repository root):  python3 test/fuzz.py [count] [seed]
"""
import random
import subprocess
import sys
from decimal import Decimal

# ---------------------------------------------------------------- reference
def code_points(s):
    """Code points of a Python str, combining valid UTF-16 surrogate pairs."""
    out, i = [], 0
    while i < len(s):
        c = ord(s[i])
        if 0xD800 <= c <= 0xDBFF and i + 1 < len(s) and 0xDC00 <= ord(s[i + 1]) <= 0xDFFF:
            out.append(0x10000 + ((c - 0xD800) << 10) + (ord(s[i + 1]) - 0xDC00))
            i += 2
        else:
            out.append(c)
            i += 1
    return out


def escape(s):
    out = ['"']
    for c in code_points(s):
        if c == 0x22:    out.append('\\"')
        elif c == 0x5C:  out.append('\\\\')
        elif c == 0x08:  out.append('\\b')
        elif c == 0x09:  out.append('\\t')
        elif c == 0x0A:  out.append('\\n')
        elif c == 0x0C:  out.append('\\f')
        elif c == 0x0D:  out.append('\\r')
        elif c < 0x20:
            out.append('\\u%04X' % c)
        else:
            out.append(chr(c))
    out.append('"')
    return ''.join(out)


def canon_number(d):
    if d == 0:
        return '0'
    sign, digits, exp = d.as_tuple()
    D = int(''.join(map(str, digits)))
    if D == 0:
        return '0'
    z = 0
    while D % 10 == 0:
        D //= 10
        z += 1
    k = exp + z
    ds = str(D)
    prefix = '-' if sign else ''
    if k >= 0:
        return prefix + ds + '0' * k
    f = -k
    if f >= len(ds):
        return prefix + '0.' + '0' * (f - len(ds)) + ds
    return prefix + ds[:len(ds) - f] + '.' + ds[len(ds) - f:]


def canon(v):
    if v is None:               return 'null'
    if isinstance(v, bool):     return 'true' if v else 'false'
    if isinstance(v, Decimal):  return canon_number(v)
    if isinstance(v, str):      return escape(v)
    if isinstance(v, list):     return '[' + ','.join(canon(x) for x in v) + ']'
    if isinstance(v, dict):
        items = sorted(v.items(), key=lambda kv: code_points(kv[0]))
        return '{' + ','.join(escape(k) + ':' + canon(x) for k, x in items) + '}'
    raise TypeError(v)


# ------------------------------------------------- random JSON text and value
WS = ['', '', ' ', '\n', '\t', '\r\n', '  ', ' \n ']
CHARS = ['a', 'Z', '"', '\\', '/', '\n', '\t', '\r', '\x00', '\x1b', 'é', 'ж',
         '😃', '𝄞', '\u007f', '0', ' ']


def gen_number():
    neg = '-' if random.random() < 0.3 else ''
    ip = '0' if random.random() < 0.2 else str(random.randint(1, 10 ** random.randint(1, 6)))
    fp = ''
    if random.random() < 0.6:
        fp = '.' + ''.join(random.choice('0123456789') for _ in range(random.randint(1, 5)))
    ex = ''
    if random.random() < 0.5:
        ex = random.choice('eE') + random.choice(['', '+', '-']) + str(random.randint(0, 7))
    lit = neg + ip + fp + ex
    return lit, Decimal(lit)


def gen_escape(c):
    cp = ord(c)
    opts = []
    if cp > 0xFFFF:
        v = cp - 0x10000
        opts.append('\\u%04X\\u%04X' % (0xD800 + (v >> 10), 0xDC00 + (v & 0x3FF)))
        opts.append(chr(cp))
    elif c in '"\\':
        opts.append('\\"' if c == '"' else '\\\\')
    elif cp < 0x20:
        table = {'\b': '\\b', '\f': '\\f', '\n': '\\n', '\r': '\\r', '\t': '\\t'}
        opts.append(table.get(c, '\\u%04x' % cp))
        opts.append('\\u%04X' % cp)
    elif c == '/':
        opts.extend(['/', '\\/'])
    else:
        opts.append(c)
    return random.choice(opts)


def gen_string():
    s = ''.join(random.choice(CHARS) for _ in range(random.randint(0, 5)))
    return '"' + ''.join(gen_escape(c) for c in s) + '"', s


def gen(depth=0):
    t = random.randint(0, 6 if depth < 3 else 3)
    if t == 0: return 'null', None
    if t == 1:
        b = random.choice([True, False])
        return ('true' if b else 'false'), b
    if t == 2: return gen_number()
    if t == 3: return gen_string()
    if t == 4:
        parts, vals = [], []
        for _ in range(random.randint(0, 4)):
            a, b = gen(depth + 1)
            parts.append(a); vals.append(b)
        return '[' + random.choice(WS) + (',' + random.choice(WS)).join(parts) + \
               random.choice(WS) + ']', vals
    entries = []
    for _ in range(random.randint(0, 4)):
        ktxt, k = gen_string()
        vtxt, v = gen(depth + 1)
        entries.append((k, ktxt, vtxt, v))
    random.shuffle(entries)
    value = {}
    for k, _, _, v in entries:          # last occurrence wins
        value[k] = v
    body = (',' + random.choice(WS)).join(
        ktxt + random.choice(WS) + ':' + random.choice(WS) + vtxt
        for _, ktxt, vtxt, _ in entries)
    return '{' + random.choice(WS) + body + random.choice(WS) + '}', value


# ---------------------------------------------------------------------- main
def run_driver(docs, strict=False, fast=False, fastu=False, fastc=False):
    args = ['lake', 'env', 'lean', '--run', 'test/Driver.lean']
    if strict:
        args.append('strict')
    if fast:
        args.append('fast')
    if fastu:
        args.append('fastu')
    if fastc:
        args.append('fastc')
    proc = subprocess.run(
        args, input='\x1e'.join(docs).encode('utf-8'), capture_output=True)
    if proc.returncode != 0:
        sys.exit('driver failed:\n' + proc.stderr.decode('utf-8', 'replace'))
    out = proc.stdout.decode('utf-8', 'surrogatepass').splitlines()
    # One line per document keeps every zip below aligned.
    if len(out) != len(docs):
        sys.exit('driver returned %d lines for %d documents' % (len(out), len(docs)))
    return out


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    random.seed(seed)
    cases = [gen() for _ in range(count)]
    inputs = [t for t, _ in cases]
    expected = [canon(v) for _, v in cases]
    got = run_driver(inputs)
    bad = 0
    for (text, exp), out in zip(zip(inputs, expected), got):
        if exp != out:
            bad += 1
            if bad <= 10:
                print('MISMATCH\n  input: %r\n  want : %r\n  got  : %r' % (text, exp, out))
    print('canonicaliser: %d documents, %d mismatches' % (len(cases), bad))
    # The strict parser must accept each canonical text and reproduce it.
    strict = run_driver(expected, strict=True)
    bad2 = sum(1 for want, out in zip(expected, strict) if want != out)
    print('strict parser: %d canonical texts, %d mismatches' % (len(expected), bad2))
    # The byte-level scanner must agree with the reference parser, both on the
    # canonical texts and on the raw (mostly non-canonical) inputs.
    fast_canon = run_driver(expected, fast=True)
    bad3 = sum(1 for want, out in zip(strict, fast_canon) if want != out)
    print('byte scanner (canonical texts): %d, %d mismatches' % (len(fast_canon), bad3))
    # The unchecked scanner must accept every canonical text on its own; the
    # checked entry point's fallback would otherwise hide incompleteness.
    fastu_canon = run_driver(expected, fastu=True)
    bad5 = sum(1 for want, out in zip(strict, fastu_canon) if want != out)
    print('unchecked scanner (canonical texts): %d, %d mismatches' % (len(fastu_canon), bad5))
    # The fallback-free checked path must accept the same canonical texts; it is
    # the fast path minus the reference fallback.
    fastc_canon = run_driver(expected, fastc=True)
    bad6 = sum(1 for want, out in zip(strict, fastc_canon) if want != out)
    print('checked scanner, no fallback (canonical texts): %d, %d mismatches' % (len(fastc_canon), bad6))
    strict_raw = run_driver(inputs, strict=True)
    fast_raw = run_driver(inputs, fast=True)
    bad4 = sum(1 for want, out in zip(strict_raw, fast_raw) if want != out)
    print('byte scanner (raw inputs): %d, %d mismatches' % (len(fast_raw), bad4))
    fastc_raw = run_driver(inputs, fastc=True)
    bad7 = sum(1 for want, out in zip(strict_raw, fastc_raw) if want != out)
    print('checked scanner, no fallback (raw inputs): %d, %d mismatches' % (len(fastc_raw), bad7))
    sys.exit(1 if bad or bad2 or bad3 or bad4 or bad5 or bad6 or bad7 or len(got) != len(cases)
             or len(strict) != len(cases) else 0)


if __name__ == '__main__':
    main()
