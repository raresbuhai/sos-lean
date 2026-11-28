#!/usr/bin/env python3
"""Write the provenance line of every Fact of the toolkit's writeup from the Lean docstrings, and
the bibliographies of the writeup and of the paper.

    python3 scripts/writeup/sources.py           # rewrite the \\source lines and the bibliographies
    python3 scripts/writeup/sources.py --check   # fail if one of them is not up to date

Each headline theorem of the toolkit ends its docstring with a provenance paragraph that starts
with `Known;`, `Extends`, or `No SoS source found;`, for example
`Known; SoS proof in [OZ13, Theorem 5.1].`. For every Fact of `reference.tex`, this script reads the
provenance of the theorems named in the Fact's `\\lean` or `\\leanmany` line, joins the distinct
ones (known first, then extensions, then the others, each opening written once), converts them to
LaTeX (code and formulas in backquotes, citations `[KEY, loc]` to `\\cite[loc]{KEY}`), and writes
them as the Fact's `\\source{...}` line, just after its Lean line.
The Lean docstrings are the only place to edit the provenance; `--check` also fails if a key cited
in `reference.tex` is not in `docs/references.bib`.

The bibliography of `reference.tex`, `references.tex`, lists the entries of `docs/references.bib` that
it cites. The paper, `paper.tex` and the sections in `paper/`, has `reference.tex` as its appendix,
and its bibliography, `paper-references.tex`, lists the entries of `docs/references.bib` and
`docs/paper.bib` (the works only the paper cites) that the paper or `reference.tex` cites, in the same
format and order. It is an error if a key cited in the paper is in neither file, or if a key is in
both.
"""
from __future__ import annotations

import os
import re
import sys
import textwrap
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
# SOS_WRITEUP points the script at a copy of reference.tex; references.tex is written next to it, and
# so are the paper's files, which are skipped if there is no paper.tex there.
WRITEUP = Path(os.environ.get("SOS_WRITEUP", REPO / "docs/reference.tex"))
REFERENCES = WRITEUP.with_name("references.tex")
PAPER = WRITEUP.with_name("paper.tex")
PAPER_SECTIONS = WRITEUP.with_name("paper")
PAPER_REFERENCES = WRITEUP.with_name("paper-references.tex")
CORE = REPO / "SumOfSquares"
BIB = REPO / "docs/references.bib"
PAPER_BIB = REPO / "docs/paper.bib"
STATUS = ("Known;", "Extends", "No SoS source found;")


def bib_entries(bib: Path = BIB) -> dict[str, tuple[str, dict[str, str]]]:
    """The entries of a bib file (by default `docs/references.bib`): key -> (type, fields)."""
    s = bib.read_text()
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
    """The names of a bib field, as "First Last"; a name in braces, such as an organization, is
    kept as it is."""
    out = []
    for n in re.split(r"\s+and\s+", names):
        n = n.strip()
        if n.startswith("{") and n.endswith("}"):
            out.append(n[1:-1])
            continue
        last, _, first = n.partition(",")
        out.append(f"{first.strip()} {last.strip()}".strip())
    if len(out) <= 2:
        return " and ".join(out)
    return ", ".join(out[:-1]) + ", and " + out[-1]


def doi_links(text: str) -> str:
    """Links the URLs and the `doi:` identifiers in a note."""
    text = re.sub(r"(https?://\S+)", lambda u: r"\url{" + u.group(1) + "}", text)
    return re.sub(r"doi:(10\.[^\s,;]+)", lambda d: r"\href{https://doi.org/" + d.group(1)
                  + "}{doi:" + d.group(1).replace("_", r"\_") + "}", text)


def bibitem(key: str, typ: str, f: dict[str, str]) -> str:
    """One `\\bibitem` of the bibliography, labeled by its key."""
    if "author" in f:
        who = people(f["author"]) + ". "
    elif "editor" in f and typ == "book":
        who = people(f["editor"]) + ", editors. "
    else:
        who = ""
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
    elif typ == "phdthesis":
        text = f"{who}{title}. PhD thesis, {f.get('school', '')},{year}"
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


def cited_keys(tex: str) -> set[str]:
    """The keys cited in a LaTeX text, with or without a locator (`\\cite[loc]{A,B}`), outside
    comments."""
    tex = "\n".join(re.sub(r"(?<!\\)%.*", "", line) for line in tex.split("\n"))
    return {k.strip() for c in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}", tex)
            for k in c.group(1).split(",")}


def bibliography(tex: str, entries: dict, bibs: str = "docs/references.bib") -> str:
    """The `thebibliography` of the entries cited in `tex`, written from the bib files `bibs`."""
    cited = sorted(cited_keys(tex),
                   key=lambda k: (re.sub(r"\d.*", "", k).lower(),
                                  int(entries[k][1].get("year", "0")), k.lower()))
    widest = max(cited, key=len)
    items = "\n\n".join(textwrap.fill(bibitem(k, *entries[k]), width=100,
                                       subsequent_indent="  ", break_long_words=False,
                                       break_on_hyphens=False) for k in cited)
    return (f"% Written by scripts/writeup/sources.py from {bibs}; do not edit.\n"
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
    """The theorem names, after `SoS.`, in the names argument of a Lean line: `\\nm{name}` is
    `Derives.name`, and `\\texttt{SoS.A.name}` is `A.name`."""
    names = ["Derives." + n.replace("\\_", "_")
             for n in re.findall(r"\\nm\{([^{}]*)\}", lean_arg)]
    names += [n.replace("\\_", "_") for n in re.findall(r"\\texttt\{SoS\.([^{}]*)\}", lean_arg)]
    return names


# The Lean-line macros of a Fact, with the folder under SumOfSquares/ of their files: \lean and
# \leanin for the toolkit, \leancore and \leaninc for the rest of the core.
LEAN_LINE = {"lean": "Toolkit/", "leancore": ""}
LEAN_IN = {"leanin": "Toolkit/", "leaninc": ""}


def fact_targets(fact: str) -> tuple[list[tuple[str, str]], int, int]:
    """The (name, file) pairs of a Fact's Lean line, the file relative to `SumOfSquares/` without
    `.lean`, and the span of that line."""
    m = re.search(r"^[ \t]*\\(lean|leancore|leanmany)\{", fact, re.M)
    if not m:
        return [], -1, -1
    start = m.start()
    arg, k = group(fact, m.end() - 1)
    pairs = []
    if m.group(1) in LEAN_LINE:
        file, k = group(fact, k)
        pairs = [(n, LEAN_LINE[m.group(1)] + file) for n in lean_names(arg)]
    else:
        for lm in re.finditer(r"\\(leanin|leaninc)\{", arg):
            names, k2 = group(arg, lm.end() - 1)
            file, _ = group(arg, k2)
            pairs += [(n, LEAN_IN[lm.group(1)] + file) for n in lean_names(names)]
    return pairs, start, k


def provenance(name: str, file: str) -> str | None:
    """The provenance paragraph of the docstring of the theorem `SoS.name` in
    `SumOfSquares/file.lean`. The theorem may be declared by any final part of its name, `SoS.A.b`,
    `A.b`, or `b`, in the namespaces of the file: the longest part that is declared, if only
    once."""
    src = (CORE / f"{file}.lean").read_text()
    parts = ("SoS." + name).split(".")
    for i in range(len(parts)):
        decl = ".".join(parts[i:])
        pat = (rf"/--((?:(?!-/).)*?)-/\s*\n(?:@\[[^\]]*\]\s*\n)?(?:protected |private )?"
               rf"theorem {re.escape(decl)}(?=[\s(\[{{:])")
        ms = list(re.finditer(pat, src, re.S))
        if len(ms) > 1:
            raise SystemExit(f"error: {decl} is declared {len(ms)} times in {file}.lean;"
                             f" cite SoS.{name} by a longer name")
        if ms:
            m = ms[0]
            break
    else:
        raise SystemExit(f"error: no docstring for SoS.{name} in {file}.lean")
    last = re.split(r"\n\s*\n", m.group(1).strip())[-1]
    last = " ".join(last.split())
    return last if last.startswith(STATUS) else None


SUP = dict(zip("⁰¹²³⁴⁵⁶⁷⁸⁹⁻ⁿ", "0123456789-n"))
SUB = dict(zip("ᵢⱼₛₜ₀₁₂₃₄", "ijst01234"))
SYM = {"≥": r"\ge ", "≤": r"\le ", "≠": r"\ne ", "∑": r"\sum", "∏": r"\prod", "∅": r"\emptyset ",
       "·": r"\cdot ", "⪯": r"\preceq ", "⪰": r"\succeq ", "↦": r"\mapsto ", "∈": r"\in ", "∪": r"\cup ", "Φ": r"\Phi ", "∼": r"\sim ", "…": r"\dots ", "⊆": r"\subseteq ", "𝒜": r"\cA ", "ℬ": r"\cB ", "⊨": r"\models ", "⊢": r"\vdash ", "∩": r"\cap ", "ℝ": r"\mathbb{R}",
       "ξ": r"\xi ", "φ": r"\varphi ", "ψ": r"\psi ", "ζ": r"\zeta ", "ν": r"\nu ", "ω": r"\omega ", "⌈": r"\lceil ", "⌉": r"\rceil ", "⌊": r"\lfloor ", "⌋": r"\rfloor ", "‖": r"\|", "𝔼": r"\mathbb{E}",
       "ᵀ": r"^\top ", "⋯": r"\cdots ", "±": r"\pm ", "×": r"\times ", "−": "-",
       "α": r"\alpha ", "β": r"\beta ",
       "γ": r"\gamma ", "δ": r"\delta ", "η": r"\eta ", "Ẽ": r"\tilde{\mathbb{E}}", "ε": r"\varepsilon ", "θ": r"\theta ", "κ": r"\kappa ",
       "λ": r"\lambda ", "μ": r"\mu ", "ρ": r"\rho ", "σ": r"\sigma ", "τ": r"\tau ",
       "ℓ": r"\ell ", "Λ": r"\Lambda ", "Ω": r"\Omega ", "π": r"\pi ", "ϑ": r"\vartheta ", "⟨": r"\langle ", "⟩": r"\rangle "}


def math(s: str) -> str:
    # A name followed by a superscript or subscript (`log²`, `Infᵢ`) is still a name.
    s = re.sub(r"\b(min|max|log|exp|deg|det)(?![A-Za-z])", r"\\\1 ", s)
    s = re.sub(r"\bInf(?![A-Za-z])", "\0", s)  # a placeholder: its braces are not set braces
    s = re.sub(r"\bVar(?![A-Za-z])", "\1", s)
    s = re.sub(r"\bCov(?![A-Za-z])", "\2", s)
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
    return ("$" + "".join(out).strip().replace("\0", r"\operatorname{Inf}")
            .replace("\1", r"\operatorname{Var}").replace("\2", r"\operatorname{Cov}") + "$")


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


def paper_texts() -> list[str]:
    """The paper's own files: `paper.tex` and its sections in `paper/`."""
    return [PAPER.read_text()] + [f.read_text() for f in sorted(PAPER_SECTIONS.glob("*.tex"))]


def main() -> None:
    check = "--check" in sys.argv[1:]
    tex = WRITEUP.read_text()
    entries = bib_entries()
    new, problems = rewrite(tex, set(entries))
    paper = PAPER.exists()
    if paper:
        paper_entries = bib_entries(PAPER_BIB)
        problems += [f"key {k} is in both docs/references.bib and docs/paper.bib"
                     for k in sorted(set(entries) & set(paper_entries))]
        both = {**entries, **paper_entries}
        own = "\n".join(paper_texts())
        problems += [f"\\cite of unknown key {k} in the paper"
                     for k in sorted(cited_keys(own) - set(both))]
    for p in problems:
        print("error:", p, file=sys.stderr)
    if problems:
        sys.exit(1)
    refs = bibliography(new, entries)
    old_refs = REFERENCES.read_text() if REFERENCES.exists() else ""
    if paper:
        # The paper's appendix is reference.tex, so its bibliography has the works both cite.
        paper_refs = bibliography(new + "\n" + own, both, "docs/references.bib and docs/paper.bib")
        old_paper_refs = PAPER_REFERENCES.read_text() if PAPER_REFERENCES.exists() else ""
    if check:
        if new != tex or refs != old_refs:
            print("error: reference.tex or references.tex is not up to date with the Lean docstrings"
                  " and docs/references.bib; run python3 scripts/writeup/sources.py",
                  file=sys.stderr)
            sys.exit(1)
        if paper and paper_refs != old_paper_refs:
            print("error: paper-references.tex is not up to date with the citations of the paper"
                  " and of reference.tex and with docs/references.bib and docs/paper.bib; run"
                  " python3 scripts/writeup/sources.py", file=sys.stderr)
            sys.exit(1)
        print("[writeup] check passed: the \\source lines and the bibliography are up to date"
              + (", and so is the bibliography of the paper" if paper else ""))
    else:
        WRITEUP.write_text(new)
        REFERENCES.write_text(refs)
        n = len(re.findall(r"^ *\\source\{", new, re.M))
        message = (f"[writeup] wrote {n} \\source lines and"
                   f" {refs.count(chr(92) + 'bibitem')} references")
        if paper:
            PAPER_REFERENCES.write_text(paper_refs)
            message += f", and {paper_refs.count(chr(92) + 'bibitem')} references of the paper"
        print(message)


if __name__ == "__main__":
    main()
