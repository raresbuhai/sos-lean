#!/usr/bin/env python3
"""Write the provenance line of every Fact of the toolkit's writeup from the Lean docstrings.

    python3 scripts/writeup/sources.py           # rewrite the \\source lines of toolkit.tex
    python3 scripts/writeup/sources.py --check   # fail if toolkit.tex is not up to date

Each headline theorem of the toolkit ends its docstring with a provenance paragraph that starts
with `Known;`, `Extends` or `No SoS source found;`, for example
`Known; SoS proof in [OZ13, Theorem 5.1].`. For every Fact of `toolkit.tex`, this script reads the
provenance of the theorems named in the Fact's `\\lean` or `\\leanmany` line, joins the distinct
ones (known first, then extensions, then the others, each opening written once), converts them to
LaTeX (code and formulas in backquotes, citations `[KEY, loc]` to `\\cite[loc]{KEY}`) and writes
them as the Fact's `\\source{...}` line, just after its Lean line.
The Lean docstrings are the only place to edit the provenance; `--check` also fails if a key cited
in `toolkit.tex` is not in `docs/references.bib`.
"""
from __future__ import annotations

import os
import re
import sys
import textwrap
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
# SOS_WRITEUP points the script at a copy of toolkit.tex; references.tex is written next to it.
WRITEUP = Path(os.environ.get("SOS_WRITEUP", REPO / "docs/toolkit.tex"))
REFERENCES = WRITEUP.with_name("references.tex")
TOOLKIT = REPO / "SumOfSquares/Toolkit"
BIB = REPO / "docs/references.bib"
STATUS = ("Known;", "Extends", "No SoS source found;")


def bib_entries() -> dict[str, tuple[str, dict[str, str]]]:
    """The entries of `docs/references.bib`: key -> (type, fields)."""
    s = BIB.read_text()
    out = {}
    for m in re.finditer(r"^@(\w+)\{\s*([A-Za-z0-9]+),", s, re.M):
        body, _ = group(s, s.index("{", m.start()))
        fields, pos = {}, body.index(",") + 1
        while (fm := re.compile(r"\s*(\w+)\s*=\s*\{").match(body, pos)):
            value, pos = group(body, fm.end() - 1)
            fields[fm.group(1).lower()] = " ".join(value.split())
            pos = re.compile(r"\s*,?").match(body, pos).end()
        out[m.group(2)] = (m.group(1).lower(), fields)
    return out


def bib_keys() -> set[str]:
    return set(bib_entries())


def people(names: str) -> str:
    out = []
    for n in re.split(r"\s+and\s+", names):
        last, _, first = n.partition(",")
        out.append(f"{first.strip()} {last.strip()}".strip())
    return out[0] if len(out) == 1 else ", ".join(out[:-1]) + " and " + out[-1]


def doi_links(text: str) -> str:
    """Links the URLs and the `doi:` identifiers in a note."""
    text = re.sub(r"(https?://\S+)", lambda u: r"\url{" + u.group(1) + "}", text)
    return re.sub(r"doi:(10\.[^\s,;]+)", lambda d: r"\href{https://doi.org/" + d.group(1)
                  + "}{doi:" + d.group(1).replace("_", r"\_") + "}", text)


def bibitem(key: str, typ: str, f: dict[str, str]) -> str:
    """One `\\bibitem` of the bibliography, labeled by its key."""
    who = people(f["author"]) + ". " if "author" in f else ""
    title, year = f.get("title", ""), f.get("year", "")
    year = f" {year}." if year else ""
    if typ == "article":
        where = r"\emph{" + f.get("journal", "") + "}"
        where += (" " + f["volume"]) if "volume" in f else ""
        where += f"({f['number']})" if "number" in f else ""
        where += (":" + f["pages"]) if "pages" in f else ""
        text = f"{who}{title}. {where},{year}"
    elif typ in ("inproceedings", "incollection"):
        where = "In " + r"\emph{" + f.get("booktitle", "") + "}"
        where += f", edited by {people(f['editor'])}" if "editor" in f else ""
        where += f", {f['series']}" if "series" in f else ""
        where += f" {f['volume']}" if "volume" in f and "series" in f else ""
        where += f", pages {f['pages']}" if "pages" in f else ""
        where += f", {f['publisher']}" if "publisher" in f else ""
        text = f"{who}{title}. {where},{year}"
    elif typ == "book":
        series = f" {f['series']}." if "series" in f else ""
        e = f.get("edition", "")
        edition = f" {e}{ {'1': 'st', '2': 'nd', '3': 'rd'}.get(e, 'th') } edition." if e else ""
        text = (f"{who}" + r"\emph{" + title + "}." + edition + series
                + f" {f.get('publisher', '')},{year}")
    else:
        how = f" {f['howpublished']}." if "howpublished" in f else ""
        text = f"{who}{title}.{how}{year}"
    if "doi" in f:
        text += r" \href{https://doi.org/" + f["doi"] + "}{doi:" + f["doi"].replace("_", r"\_") + "}."
    if "eprint" in f:
        text += r" \href{https://arxiv.org/abs/" + f["eprint"] + "}{arXiv:" + f["eprint"] + "}."
    if "url" in f and "doi" not in f and "eprint" not in f:
        text += r" \url{" + f["url"].replace("%", r"\%") + "}."
    if "note" in f:
        text += " " + doi_links(f["note"]) + "."
    text = text.replace("?.", "?").replace("..", ".")
    return r"\bibitem[" + key + "]{" + key + "} " + text


def bibliography(tex: str, entries: dict) -> str:
    cited = sorted({k.strip() for c in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}", tex)
                    for k in c.group(1).split(",")},
                   key=lambda k: (re.sub(r"\d.*", "", k).lower(),
                                  int(entries[k][1].get("year", "0")), k.lower()))
    widest = max(cited, key=len)
    items = "\n\n".join(textwrap.fill(bibitem(k, *entries[k]), width=100,
                                       subsequent_indent="  ", break_long_words=False,
                                       break_on_hyphens=False) for k in cited)
    return ("% Written by scripts/writeup/sources.py from docs/references.bib; do not edit.\n"
            r"\begin{thebibliography}{" + widest + "}\n\n" + items + "\n\n"
            r"\end{thebibliography}" + "\n")


def group(s: str, i: int) -> tuple[str, int]:
    """The balanced `{...}` group starting at `s[i] == '{'`, and the index after it."""
    assert s[i] == "{", s[i:i + 30]
    depth = 0
    for j in range(i, len(s)):
        if s[j] == "{":
            depth += 1
        elif s[j] == "}":
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
    raise ValueError("unbalanced braces")


def lean_names(lean_arg: str) -> list[str]:
    """The theorem names (without namespace) in the names argument of `\\lean` or `\\leanin`."""
    names = [n.replace("\\_", "_") for n in re.findall(r"\\nm\{([^{}]*)\}", lean_arg)]
    names += [n.replace("\\_", "_").split(".")[-1]
              for n in re.findall(r"\\texttt\{SoS\.([^{}]*)\}", lean_arg)]
    return names


def fact_targets(fact: str) -> tuple[list[tuple[str, str]], int, int]:
    """The (name, file) pairs of a Fact's Lean line, and the span of that line."""
    m = re.search(r"^[ \t]*\\(lean|leanmany)\{", fact, re.M)
    if not m:
        return [], -1, -1
    start = m.start()
    arg, k = group(fact, m.end() - 1)
    pairs = []
    if m.group(1) == "lean":
        file, k = group(fact, k)
        pairs = [(n, file) for n in lean_names(arg)]
    else:
        for lm in re.finditer(r"\\leanin\{", arg):
            names, k2 = group(arg, lm.end() - 1)
            file, _ = group(arg, k2)
            pairs += [(n, file) for n in lean_names(names)]
    return pairs, start, k


def provenance(name: str, file: str) -> str | None:
    """The provenance paragraph of the docstring of the theorem `name` in `Toolkit/file.lean`."""
    src = (TOOLKIT / f"{file}.lean").read_text()
    pat = (rf"/--((?:(?!-/).)*?)-/\s*\n(?:@\[[^\]]*\]\s*\n)?(?:protected |private )?theorem "
           rf"(?:SoS\.)?(?:Derives\.|DerivesEq\.)?{re.escape(name)}(?=[\s(\[{{:])")
    m = re.search(pat, src, re.S)
    if not m:
        raise SystemExit(f"error: no docstring for {name} in Toolkit/{file}.lean")
    last = re.split(r"\n\s*\n", m.group(1).strip())[-1]
    last = " ".join(last.split())
    return last if last.startswith(STATUS) else None


SUP = dict(zip("⁰¹²³⁴⁵⁶⁷⁸⁹⁻", "0123456789-"))
SUB = dict(zip("ᵢⱼₛₜ₀₁₂", "ijst012"))
SYM = {"≥": r"\ge ", "≤": r"\le ", "≠": r"\ne ", "∑": r"\sum", "∏": r"\prod", "∅": r"\emptyset ",
       "·": r"\cdot ", "⌈": r"\lceil ", "⌉": r"\rceil ", "⌊": r"\lfloor ", "⌋": r"\rfloor ", "‖": r"\|", "𝔼": r"\mathbb{E}",
       "ᵀ": r"^\top ", "⋯": r"\cdots ", "±": r"\pm ", "×": r"\times ", "−": "-",
       "α": r"\alpha ", "β": r"\beta ",
       "γ": r"\gamma ", "δ": r"\delta ", "ε": r"\varepsilon ", "θ": r"\theta ", "κ": r"\kappa ",
       "λ": r"\lambda ", "μ": r"\mu ", "ρ": r"\rho ", "σ": r"\sigma ", "τ": r"\tau ",
       "ℓ": r"\ell ", "Λ": r"\Lambda ", "Ω": r"\Omega ", "π": r"\pi ", "ϑ": r"\vartheta ", "⟨": r"\langle ", "⟩": r"\rangle "}


def math(s: str) -> str:
    # A name followed by a superscript or subscript (`log²`, `Infᵢ`) is still a name.
    s = re.sub(r"\b(min|max|log|exp|deg|det)(?![A-Za-z])", r"\\\1 ", s)
    s = re.sub(r"\bInf(?![A-Za-z])", "\0", s)  # a placeholder: its braces are not set braces
    out, i, braces = [], 0, []
    while i < len(s):
        c = s[i]
        if c in SUP or c in SUB:
            table = SUP if c in SUP else SUB
            j = i
            while j < len(s) and s[j] in table:
                j += 1
            out.append(("^{" if table is SUP else "_{") + "".join(table[x] for x in s[i:j]) + "}")
            i = j
        elif c == "√":
            j = i + 1
            if j < len(s) and s[j].isdigit():
                while j < len(s) and s[j].isdigit():
                    j += 1
            else:
                j += 1
            out.append(r"\sqrt{" + "".join(SYM.get(x, x) for x in s[i + 1:j]).strip() + "}")
            i = j
        elif c in "{}":
            # A brace right after `^` or `_` groups; any other brace is a set brace.
            if c == "{":
                literal = not (out and out[-1].endswith(("^", "_")))
                braces.append(literal)
            else:
                literal = braces.pop() if braces else True
            out.append(("\\" + c) if literal else c)
            i += 1
        else:
            out.append(SYM.get(c, c))
            i += 1
    return "$" + "".join(out).strip().replace("\0", r"\mathrm{Inf}") + "$"


def text(s: str, keys: set[str]) -> str:
    def cite(m: re.Match) -> str:
        parts = [p.strip() for p in m.group(1).split(",")]
        if parts[0] not in keys:
            return m.group(0)
        if all(p in keys for p in parts):
            return r"\cite{" + ",".join(parts) + "}"
        loc = m.group(1).split(",", 1)[1].strip()
        # A tie between a word and its number (`Lemma~9.3`, `p.~342`), so a line never ends there.
        loc = re.sub(r"(?<=[A-Za-z.]) (?=(?:[A-Z]\.)?\d|\()", "~", loc)
        return r"\cite[" + loc + "]{" + parts[0] + "}"
    s = re.sub(r"\[([^\[\]]+)\]", cite, s)
    return (s.replace("§", r"\S").replace("–", "--").replace("…", r"\dots").replace("&", r"\&")
            .replace("⇒", r"$\Rightarrow$"))


def to_latex(line: str, keys: set[str]) -> str:
    pieces = line.split("`")
    out = []
    for k, piece in enumerate(pieces):
        if k % 2 == 0:
            out.append(text(piece, keys))
        elif re.fullmatch(r"[A-Za-z][\w.']*", piece) and ("." in piece or (
                "_" in piece and max(map(len, piece.split("_"))) >= 3)):
            # A Lean name (`SoS.Derives.quad_form`, `sum_X_sq`), not a subscript (`p_k`).
            out.append(r"\texttt{" + piece.replace("_", r"\_") + "}")
        else:
            out.append(math(piece))
    return "".join(out)


def status(line: str) -> int:
    """0 for known, 1 for an extension, 2 for no SoS source."""
    return next(i for i, w in enumerate(STATUS) if line.startswith(w))


def joined(lines: list[str]) -> list[str]:
    """The distinct lines, those with the opening of the first one (the Fact's main theorem) first,
    then the others by opening (known, extensions, no source), each opening once: `Known; A.` and
    `Known; B.` give `Known; A. B.`, and a second extension `Also extends …`. A line that is the
    beginning of another one is dropped."""
    distinct = list(dict.fromkeys(lines))
    main = status(distinct[0])
    distinct = sorted(distinct, key=lambda x: (status(x) != main, status(x)))
    # A line that is the beginning of another one says nothing more: keep the longer one.
    distinct = [x for x in distinct
                if not any(y != x and y.startswith(x.rstrip(".")) for y in distinct)]
    out = []
    for k, x in enumerate(distinct):
        if k == 0 or status(distinct[k - 1]) != status(x):
            out.append(x)
        elif status(x) == 1:
            out.append("Also extends" + x[len("Extends"):])
        else:
            rest = x[len(next(w for w in STATUS if x.startswith(w))):].lstrip()
            out.append(rest[:1].upper() + rest[1:])
    return out


def source_line(lines: list[str], keys: set[str]) -> str:
    body = " ".join(to_latex(x, keys) for x in joined(lines))
    return textwrap.fill(r"\source{" + body + "}", width=100, initial_indent="  ",
                         subsequent_indent="    ", break_long_words=False,
                         break_on_hyphens=False)


def rewrite(tex: str, keys: set[str]) -> tuple[str, list[str]]:
    problems = []
    out, pos = [], 0
    for m in re.finditer(r"\\begin\{fact\}.*?\\end\{fact\}", tex, re.S):
        fact = m.group(0)
        label = re.search(r"\\label\{(f:[^}]*)\}", fact)
        # Drop an existing \source line (it may span several lines).
        sm = re.search(r"^[ \t]*\\source\{", fact, re.M)
        if sm:
            _, end = group(fact, sm.end() - 1)
            end = fact.index("\n", end) + 1 if "\n" in fact[end:] else end
            fact = fact[:sm.start()] + fact[end:]
        pairs, _, end = fact_targets(fact)
        lines = [p for p in (provenance(n, f) for n, f in pairs) if p]
        if not lines:
            problems.append(f"{label.group(1) if label else '?'}: no provenance in its Lean line")
        else:
            end = fact.index("\n", end) + 1
            fact = fact[:end] + source_line(lines, keys) + "\n" + fact[end:]
        out.append(tex[pos:m.start()])
        out.append(fact)
        pos = m.end()
    out.append(tex[pos:])
    new = "".join(out)
    for c in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}", new):
        for k in c.group(1).split(","):
            if k.strip() not in keys:
                problems.append(f"\\cite of unknown key {k.strip()}")
    return new, problems


def main() -> None:
    check = "--check" in sys.argv[1:]
    tex = WRITEUP.read_text()
    entries = bib_entries()
    new, problems = rewrite(tex, set(entries))
    for p in problems:
        print("error:", p, file=sys.stderr)
    if problems:
        sys.exit(1)
    refs = bibliography(new, entries)
    old_refs = REFERENCES.read_text() if REFERENCES.exists() else ""
    if check:
        if new != tex or refs != old_refs:
            print("error: toolkit.tex or references.tex is not up to date with the Lean docstrings"
                  " and docs/references.bib; run python3 scripts/writeup/sources.py",
                  file=sys.stderr)
            sys.exit(1)
        print("[writeup] check passed: the \\source lines and the bibliography are up to date")
    else:
        WRITEUP.write_text(new)
        REFERENCES.write_text(refs)
        n = len(re.findall(r"^ *\\source\{", new, re.M))
        print(f"[writeup] wrote {n} \\source lines and"
              f" {refs.count(chr(92) + 'bibitem')} references")


if __name__ == "__main__":
    main()
