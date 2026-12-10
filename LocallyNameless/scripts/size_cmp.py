#!/usr/bin/env python3
"""Size comparison, Rocq ln/ vs Lean LocallyNameless, per family.
Code lines = lines with at least one character outside comments and whitespace.
Rocq comments: (* ... *) nested; strings "..." ("" escape). Lean comments: -- to EOL,
/- ... -/ nested (includes /-- and /-!); strings "..." with backslash escapes."""
import glob, os, re, sys

ROCQ = '/home/milnes/projects/StochasticLambdaCalculus/RocqDevelopments/formalmetacoq/ln'
LEAN = '/home/milnes/projects/StochasticLambdaCalculus/LocallyNameless/LocallyNameless'
FAMS = ['Lambda', 'ISK', 'BigStep', 'STLC_Core', 'STLC_Exn', 'STLC_Ref', 'STLC_Data', 'CPS', 'Fsub', 'ML', 'CoC']
EXCL = re.compile(r'Omni|JAR_paper|Tutorial|Light')


def code_lines_rocq(src):
    out, depth, i, n, line_has = 0, 0, 0, len(src), False
    instr = False
    while i < n:
        c = src[i]
        if c == '\n':
            out += line_has; line_has = False; i += 1; continue
        if instr:
            line_has = True
            if c == '"':
                if i + 1 < n and src[i + 1] == '"': i += 2; continue
                instr = False
            i += 1; continue
        if src.startswith('(*', i): depth += 1; i += 2; continue
        if depth and src.startswith('*)', i): depth -= 1; i += 2; continue
        if depth: i += 1; continue
        if c == '"': instr = True; line_has = True; i += 1; continue
        if not c.isspace(): line_has = True; CH[0] += 1
        i += 1
    return out + line_has


def code_lines_lean(src):
    out, depth, i, n, line_has = 0, 0, 0, len(src), False
    instr = False
    while i < n:
        c = src[i]
        if c == '\n':
            out += line_has; line_has = False; i += 1; continue
        if instr:
            line_has = True
            if c == '\\': i += 2; continue
            if c == '"': instr = False
            i += 1; continue
        if src.startswith('/-', i): depth += 1; i += 2; continue
        if depth and src.startswith('-/', i): depth -= 1; i += 2; continue
        if depth: i += 1; continue
        if src.startswith('--', i):
            while i < n and src[i] != '\n': i += 1
            continue
        if c == '"': instr = True; line_has = True; i += 1; continue
        if not c.isspace(): line_has = True; CH[0] += 1
        i += 1
    return out + line_has


def stats(files, code_fn, thm_re):
    tot = code = thm = 0
    CH[0] = 0
    for f in files:
        s = open(f).read()
        tot += s.count('\n') + (0 if s.endswith('\n') or not s else 1)
        code += code_fn(s)
        thm += len(re.findall(thm_re, s, re.M))
    return len(files), tot, code, thm, CH[0]


ROCQ_THM = r'^(?:Lemma|Theorem|Corollary)\s'
LEAN_THM = r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\s'
CH=[0]
rows = []
for fam in FAMS:
    rf = sorted(f for f in glob.glob(f'{ROCQ}/{fam}_*.v') if not EXCL.search(f))
    lf = sorted(glob.glob(f'{LEAN}/Models/{fam}/*.lean'))
    rows.append((fam, stats(rf, code_lines_rocq, ROCQ_THM), stats(lf, code_lines_lean, LEAN_THM)))
libs = sorted(glob.glob(f'{LEAN}/Lib*.lean'))
lib = stats(libs, code_lines_lean, LEAN_THM)
for fam, r, l in rows:
    print(fam, *r, *l, sep='\t')
print('LEANLIBS', *lib, sep='\t')
R = [sum(r[i] for _, r, _ in rows) for i in range(5)]
L = [sum(l[i] for _, _, l in rows) for i in range(5)]
print('TOTAL', *R, *L, sep='\t')
