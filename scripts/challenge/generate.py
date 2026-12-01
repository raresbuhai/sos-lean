#!/usr/bin/env python3
"""Generate the comparator challenges `Challenge/SoSChallenge.lean` (root) and
`solver/Challenge/SolverChallenge.lean` (solver).

A challenge restates every definition of the repository that a list of theorem statements uses,
over Mathlib (and, for the solver, one CSLib module) alone, and then states the theorems with
`sorry`. `lake comparator` checks that the library proves exactly these statements.

    python3 scripts/challenge/generate.py root      # the theorems reference.tex cites
    python3 scripts/challenge/generate.py solver    # the solver's theorems
    python3 scripts/challenge/generate.py all
    python3 scripts/challenge/generate.py root --check   # only check the existing files

The declarations to restate are computed by `Closure.lean` from the built library. Each is copied
from its source with the namespaces, sections, `open`s, and `variable`s in scope there, so that it
elaborates to the same constant; the statements are copied the same way, with `sorry` for the
proof. Also written: `SoSSolution.lean` (`SolverSolution.lean`), `comparator.json`, and
`generated.json`, a report (cited names that do not resolve, theorem targets, CSLib constants).

The root challenge states the names cited in `docs/reference.tex` and, with `--paper`, also in the
paper's main text (`docs/paper.tex` with its sections in `docs/paper/`; its appendix is
`reference.tex`), except the solver's (`SoS.Solver.…`): the solver challenge states its own
theorems, and the check of the root challenge fails if a cited solver name is neither a theorem of
`solver/Challenge/comparator.json` nor a declaration of its challenge. Without `--paper`, the paper
is not read, even if it is there.

Run it after building the library, from any directory. It ends with the check of `--check`: every
cited theorem is declared in the challenge and listed in `comparator.json`. Then run the quick
statement check, `scripts/challenge/check.sh root|solver`; the full check, with the kernel replay,
is `scripts/challenge/run-comparator.sh root|solver`. None of these rebuilds a library module,
except the full check, which builds the solution as `lake comparator` does.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
import unicodedata
from dataclasses import dataclass, field
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
WRITEUP = REPO / "docs/reference.tex"
PAPER = REPO / "docs/paper.tex"
# Whether the paper's main text is read too (`--paper`).
WITH_PAPER = False
CLOSURE = REPO / "scripts/challenge/Closure.lean"
PERMITTED_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]


@dataclass
class Config:
    key: str
    package_dir: Path
    module: str
    out_dir: Path
    # Modules a reader trusts besides Lean and Mathlib, with what they import: the challenge
    # imports them, and the closure stops at their constants.
    allow: list[str]
    title: str
    intro: str
    src_dirs: list[Path] = field(default_factory=list)
    challenge_module: str = "SoSChallenge"
    solution_module: str = "SoSSolution"
    # Instances that a library file does not see, because it imports less than the challenge: they
    # are erased in that file's block, so that its definitions find the instances the library
    # found. `Compare.lean` names the instance and the file when one is missing from this table.
    erased_instances: dict[str, list[str]] = field(default_factory=dict)


CONFIGS = {
    "root": Config(
        key="root",
        package_dir=REPO,
        module="SumOfSquares",
        out_dir=REPO / "Challenge",
        allow=[],
        title="The statements of the sum-of-squares library",
        intro=(
            "Every theorem of the core library that the reference, `docs/reference.tex`, cites, with the\n"
            "definitions it uses restated from the library. `lake comparator` checks that the library\n"
            "(`SoSSolution.lean`, which imports `SumOfSquares`) proves these statements, with these\n"
            "definitions, using only the standard axioms."
        ),
        # A theorem of a dependency used by a definition is restated from its source, as ours are.
        src_dirs=[REPO, REPO / ".lake/packages/TauCeti"],
        erased_instances={
            # It imports Bochner integration but not inner product spaces: the integral's
            # `NormedSpace ℝ ℝ` is `NormedField.toNormedSpace` there.
            "SumOfSquares.Toolkit.Distributions.Integral": ["InnerProductSpace.toNormedSpace"],
            # They do not import star-ordered rings: `ExistsAddOfLE ℝ` is the additive group's.
            "SumOfSquares.PseudoExpectation": ["StarOrderedRing.toExistsAddOfLE"],
            "SumOfSquares.GaussianComparison.Basic": ["StarOrderedRing.toExistsAddOfLE"],
            # It imports Bochner integration but not inner product spaces, as Integral above.
            "SumOfSquares.Expectation": ["InnerProductSpace.toNormedSpace"],
        },
    ),
    "solver": Config(
        key="solver",
        package_dir=REPO / "solver",
        module="SumOfSquaresSolver",
        out_dir=REPO / "solver/Challenge",
        allow=["Cslib.Computability.Machines.Turing.MultiTape.Deterministic"],
        title="The specification of the sum-of-squares algorithm",
        intro=(
            "The theorems `SoS.Solver.exists_solver` and `SoS.Solver.exists_solver_quadratic`, the\n"
            "application of sum-of-squares proofs to the output, `SoS.Solver.Correct.neg_le_of_derives` and\n"
            "`SoS.Solver.Correct.abs_le_of_derivesEq`, the prover `SoS.Solver.exists_prover`, its proof data\n"
            "as proofs, `SoS.Solver.ProofData.IsProof.derives` and\n"
            "`SoS.Solver.ProofData.IsProof.derives_neg_one`, and two consequences for refutations, with the\n"
            "definitions they use restated from `SumOfSquaresSolver/Spec.lean`,\n"
            "`SumOfSquaresSolver/ProverSpec.lean`, `SumOfSquaresSolver/ProverDecode.lean`,\n"
            "`SumOfSquaresSolver/Encoding.lean`, and the core library. Machines, time, and space are CSLib's\n"
            "(`Turing.MultiTapeTM.ComputableInTimeAndSpace`). `lake comparator` checks that the solver\n"
            "(`SolverSolution.lean`, which imports `SumOfSquaresSolver`) proves these statements, with these\n"
            "definitions, using only the standard axioms."
        ),
        src_dirs=[REPO / "solver", REPO],
        # Not `SoSChallenge` and `SoSSolution`, nor below them: the solver's workspace contains the
        # root package, whose challenge has those names, and Lean looks for a module in the first
        # directory of the search path that has its first component.
        challenge_module="SolverChallenge",
        solution_module="SolverSolution",
    ),
}

# The solver's theorems: the algorithm (`Main.lean`), sum-of-squares proofs applied to its output
# (`Soundness.lean`), the prover (`ProverMain.lean`), and its proof data as proofs
# (`ProverDecode.lean`).
SOLVER_THEOREMS = ["SoS.Solver.exists_solver", "SoS.Solver.exists_solver_quadratic",
                   "SoS.Solver.Correct.neg_le_of_derives",
                   "SoS.Solver.Correct.abs_le_of_derivesEq",
                   "SoS.Solver.exists_prover",
                   "SoS.Solver.ProofData.IsProof.derives",
                   "SoS.Solver.ProofData.IsProof.derives_neg_one",
                   "SoS.Solver.ProverCorrect.not_derives_neg_one",
                   "SoS.Solver.Correct.eq_none_of_derives_neg_one"]

# --------------------------------------------------------------------------------------------
# The writeup


@dataclass
class Cited:
    name: str
    section: str  # "4 The hypercube"
    subsection: str | None
    fact: str | None  # "Fact 4.7 (Hypercontractivity)", or a Rule or Theorem
    label: str | None
    paper: bool = False  # cited in the paper's main text (its sections are the paper's)


# TeX accents and the combining characters they stand for.
TEX_ACCENTS = {"'": "\u0301", '"': "\u0308", "`": "\u0300", "^": "\u0302"}


def tex_to_text(s: str) -> str:
    s = re.sub(r"\\(['\"`^])\{?([A-Za-z])\}?",
               lambda m: unicodedata.normalize("NFC", m.group(2) + TEX_ACCENTS[m.group(1)]), s)
    s = s.replace("\\_", "_").replace("~", " ").replace("--", "–")
    s = s.replace("\\ell", "ℓ").replace("\\pi", "π").replace("$", "")
    s = re.sub(r"\\[a-zA-Z]+\{([^{}]*)\}", r"\1", s)
    s = re.sub(r"\\[a-zA-Z]+", "", s)
    return s.replace("{", "").replace("}", "").strip()


def drop_comments(text: str) -> str:
    """The text without its comments (an unescaped `%` to the end of the line)."""
    return "\n".join(re.sub(r"(?<!\\)%.*", "", line) for line in text.split("\n"))


def paper_text() -> str:
    """The paper's main text: `paper.tex` with its `\\input{paper/…}` sections in place, then any
    file of `docs/paper/` that it does not input. Its appendix, `reference.tex`, is read apart."""
    used: list[Path] = []

    def section(m: re.Match) -> str:
        path = (PAPER.parent / m.group(1)).with_suffix(".tex")
        used.append(path)
        return drop_comments(path.read_text())

    text = re.sub(r"\\input\{(paper/[^{}]*?)(?:\.tex)?\}", section,
                  drop_comments(PAPER.read_text()))
    rest = [f for f in sorted((PAPER.parent / "paper").glob("*.tex")) if f not in used]
    return "\n".join([text] + [drop_comments(f.read_text()) for f in rest])


# The numbered environments of the writeup that cite Lean names, with their printed names; they
# share the counter of the Facts, as definitions do.
ENV_NAMES = {"fact": "Fact", "sosrule": "Rule", "theorem": "Theorem"}


def tex_names(text: str, paper: bool) -> list[Cited]:
    """The Lean names cited in a LaTeX text (`reference.tex`, or the paper's main text with `paper`),
    in order, with the section and Fact citing them."""
    text = drop_comments(text)
    token = re.compile(
        r"\\(?P<sec>section|subsection)(?P<star>\*)?\{(?P<title>(?:[^{}]|\{[^{}]*\})*)\}"
        r"|\\appendix"
        r"|\\begin\{abstract\}"
        r"|\\begin\{(?P<env>fact|sosrule|theorem)\}(?:\[(?P<fact>(?:[^\[\]]|\{[^{}]*\})*)\])?"
        r"(?:\s*\\label\{(?P<label>[^}]*)\})?"
        r"|\\end\{(?:fact|sosrule|theorem)\}"
        r"|\\begin\{definition\}"
        r"|\\nm\{(?P<nm>[^{}]*)\}"
        r"|\\texttt\{(?P<tt>SoS\.[^{}]*)\}"
        r"|\\lname\{(?P<ln>[^{}]*)\}"
    )
    out: list[Cited] = []
    sec_no, fact_no, appendix = 0, 0, False
    section, subsection, fact, label = "", None, None, None
    for m in token.finditer(text):
        g = m.group(0)
        if m.group("sec") == "section" and m.group("star"):
            # An unnumbered section (the preface): no number, and Facts keep their numbering.
            section, subsection = tex_to_text(m.group("title")), None
        elif m.group("sec") == "section":
            sec_no += 1
            fact_no = 0
            num = chr(ord("A") + sec_no - 1) if appendix else str(sec_no)
            section, subsection = f"{num} {tex_to_text(m.group('title'))}", None
        elif m.group("sec") == "subsection":
            subsection = tex_to_text(m.group("title"))
        elif g == "\\appendix":
            appendix, sec_no = True, 0
        elif g == "\\begin{abstract}":
            section, subsection = "Abstract", None
        elif m.group("env"):
            fact_no += 1
            num = chr(ord("A") + sec_no - 1) if appendix else str(sec_no)
            title = tex_to_text(m.group("fact") or "")
            kind = ENV_NAMES[m.group("env")]
            fact = f"{kind} {num}.{fact_no}" + (f" ({title})" if title else "")
            label = m.group("label")
        elif g.startswith("\\end{"):
            fact, label = None, None
        elif g == "\\begin{definition}":
            # Definitions share the Fact counter (`\newtheorem{definition}[fact]`).
            fact_no += 1
        else:
            raw = m.group("nm")
            name = ("SoS.Derives." + raw) if raw is not None else (m.group("tt") or m.group("ln"))
            name = name.replace("\\_", "_")
            if "#" in name or " " in name:
                continue
            out.append(Cited(name, section, subsection, fact, label, paper))
    return out


def cited_everywhere() -> list[Cited]:
    """The Lean names cited in `reference.tex`, then, with `--paper`, in the paper's main text, in
    order."""
    out = tex_names(WRITEUP.read_text(), False)
    if WITH_PAPER:
        out += tex_names(paper_text(), True)
    return out


def writeup_names() -> list[Cited]:
    """The Lean names that the root challenge states: those of `cited_everywhere`, each where it
    is first cited, except the solver's (`SoS.Solver.…`)."""
    out: list[Cited] = []
    seen: set[str] = set()
    for c in cited_everywhere():
        if c.name in seen or c.name.startswith("SoS.Solver."):
            continue
        seen.add(c.name)
        out.append(c)
    return out


def solver_names() -> list[str]:
    """The solver's names (`SoS.Solver.…`) of `cited_everywhere`, each once."""
    return list(dict.fromkeys(c.name for c in cited_everywhere()
                              if c.name.startswith("SoS.Solver.")))


# --------------------------------------------------------------------------------------------
# Lean sources


class Source:
    """A Lean source file, with the block-comment state at the start of every line."""

    def __init__(self, path: Path):
        self.path = path
        self.lines = path.read_text().split("\n")
        self.in_comment = self._scan()

    def _scan(self) -> list[bool]:
        depth, in_string = 0, False
        state = []
        for line in self.lines:
            state.append(depth > 0 or in_string)
            i = 0
            while i < len(line):
                c, two = line[i], line[i : i + 2]
                if in_string:
                    if c == "\\":
                        i += 2
                        continue
                    if c == '"':
                        in_string = False
                elif depth > 0:
                    if two == "/-":
                        depth += 1
                        i += 2
                        continue
                    if two == "-/":
                        depth -= 1
                        i += 2
                        continue
                else:
                    if two == "--":
                        break
                    if two == "/-":
                        depth += 1
                        i += 2
                        continue
                    if c == '"':
                        in_string = True
                i += 1
        return state

    def is_command_line(self, i: int) -> bool:
        line = self.lines[i]
        return (not self.in_comment[i]) and line != "" and not line[0].isspace() \
            and not line.startswith("--")

    def command_end(self, i: int) -> int:
        """The last line of the command starting at line `i`: following indented lines."""
        j = i
        while j + 1 < len(self.lines) and self.lines[j + 1].strip() != "" \
                and self.lines[j + 1][0].isspace() and not self.in_comment[j + 1]:
            j += 1
        return j

    def text(self, line: int, col: int, end_line: int, end_col: int) -> str:
        """The text of a range with 1-based lines and 0-based columns (code points)."""
        if line == end_line:
            return self.lines[line - 1][col:end_col]
        parts = [self.lines[line - 1][col:]]
        parts += self.lines[line : end_line - 1]
        parts.append(self.lines[end_line - 1][:end_col])
        return "\n".join(parts)


SCOPE_RE = re.compile(
    r"^(?P<ns>namespace\s+(?P<nsname>\S+))\s*$"
    r"|^(?P<sec>(?:@\[expose\]\s+)?(?:public\s+)?(?:noncomputable\s+)?section(?:\s+(?P<secname>\S+))?)\s*$"
    r"|^end(?:\s+(?P<endname>\S+))?\s*$"
)
CMD_RE = re.compile(
    r"^(open|variable|universe|set_option|include|omit|export|"
    r"(?:local\s+|scoped\s+)?(?:notation|infix|infixl|infixr|prefix|postfix)|"
    r"attribute\s+\[local)\b"
)
PREFIX_RE = re.compile(r"^(open|omit|include|set_option|variable)\b.*\bin\s*$")
OPEN_RE = re.compile(r"^(open\s+(?:scoped\s+)?)(.*?)(\s+in)?\s*$", re.S)

# Namespaces that exist in the challenge: those of trusted modules and the prefixes of the
# constants it declares. Filled in by `generate`.
NAMESPACES: set[str] = set()


def ns_candidates(token: str, cur: list[str]) -> list[str]:
    if token.startswith("_root_."):
        return [token[len("_root_."):]]
    return [".".join(cur[:k] + [token]) for k in range(len(cur), -1, -1)]


def fix_open(text: str, cur: list[str]) -> str | None:
    """`text` without the namespaces of an `open` that do not exist in the challenge (the library
    opens namespaces of declarations the challenge does not copy); `None` if none is left."""
    m = OPEN_RE.match(text)
    if not text.startswith("open") or not m:
        return text
    # `open N (a b)`, `open N hiding a`, `open N renaming a → b`: one namespace `N`.
    sel = re.match(r"(\S+)\s*(?:\(|\bhiding\b|\brenaming\b)", m.group(2))
    if sel:
        return text if any(c in NAMESPACES for c in ns_candidates(sel.group(1), cur)) else None
    if re.search(r"[()→]", m.group(2)):
        return text
    toks = m.group(2).split()
    keep = [t for t in toks if any(c in NAMESPACES for c in ns_candidates(t, cur))]
    if keep == toks:
        return text
    if not keep:
        return None
    return m.group(1) + " ".join(keep) + (m.group(3) or "")


def open_tokens(text: str) -> list[str]:
    m = OPEN_RE.match(text)
    if not text.startswith("open") or not m or re.search(r"[()→]|\bhiding\b|\brenaming\b", m.group(2)):
        return []
    return m.group(2).split()


@dataclass
class Decl:
    name: str
    kind: str
    module: str
    line: int  # 1-based
    col: int
    end_line: int
    end_col: int
    members: list[str] = field(default_factory=list)  # constants it declares that are used


@dataclass
class Scope:
    kind: str  # "namespace" | "section" | "root"
    name: str | None
    header: str
    children: list = field(default_factory=list)  # Scope | ("cmd", text) | ("decl", Decl, prefix)
    closed: bool = False


def module_path(cfg: Config, module: str) -> Path:
    rel = Path(*module.split(".")).with_suffix(".lean")
    for d in cfg.src_dirs:
        if (d / rel).exists():
            return d / rel
    raise FileNotFoundError(f"no source for {module}")


def joined(src: Source, i: int, j: int) -> str:
    return " ".join(l.strip() for l in src.lines[i : j + 1])


def prefix_lines(src: Source, start: int, cur: list[str] | None = None) -> list[str]:
    """The `omit … in`, `open … in`, … commands just above line `start` (0-based). With `cur`,
    the current namespace, the `open`s keep only namespaces that exist in the challenge."""
    out: list[str] = []
    i = start - 1
    while i >= 0 and src.lines[i].rstrip().endswith(" in"):
        j = i
        while j > 0 and src.lines[j][:1].isspace():
            j -= 1
        if not (src.is_command_line(j) and PREFIX_RE.match(joined(src, j, i))):
            break
        cmd = "\n".join(src.lines[j : i + 1])
        if cur is not None:
            cmd = fix_open(cmd, cur)
        if cmd is not None:
            out = [cmd] + out
        i = j - 1
    return out


def scope_events(src: Source, stop: int, skip: set[int]):
    """The scope commands of lines `[0, stop)` outside `skip`: `("open", Scope)`, `("end",)`,
    `("cmd", text)`, with the line of each."""
    i = 0
    while i < stop:
        if i in skip or not src.is_command_line(i):
            i += 1
            continue
        line = src.lines[i]
        m = SCOPE_RE.match(line)
        if m and m.group("ns"):
            yield i, ("open", Scope("namespace", m.group("nsname"), line.strip()))
        elif m and m.group("sec"):
            yield i, ("open", Scope("section", m.group("secname"), line.strip()))
        elif m:
            yield i, ("end",)
        elif CMD_RE.match(line):
            j = src.command_end(i)
            if not PREFIX_RE.match(joined(src, i, j)):
                yield i, ("cmd", "\n".join(src.lines[i : j + 1]))
            i = j
        i += 1


def scope_tree(src: Source, decls: list[Decl]) -> Scope:
    """The namespaces, sections, and scoped commands of a file, with the declarations to copy."""
    by_line = {d.line - 1: d for d in decls}
    skip: set[int] = set()
    for d in decls:
        skip.update(range(d.line - 1 - len(prefix_lines(src, d.line - 1)), d.end_line))
    events = list(scope_events(src, len(src.lines), skip))
    events += [(d.line - 1, ("decl", d)) for d in decls]
    events.sort(key=lambda e: e[0])
    root = Scope("root", None, "")
    stack = [root]
    cur = lambda: [p for sc in stack if sc.kind == "namespace" for p in sc.name.split(".")]
    for i, ev in events:
        if ev[0] == "open":
            stack[-1].children.append(ev[1])
            stack.append(ev[1])
        elif ev[0] == "end":
            if len(stack) > 1:
                stack.pop().closed = True
        elif ev[0] == "cmd":
            cmd = fix_open(ev[1], cur())
            if cmd is not None:
                stack[-1].children.append(("cmd", cmd))
        else:
            d = ev[1]
            stack[-1].children.append(("decl", d, prefix_lines(src, d.line - 1, cur())))
    # An unclosed `public section` wraps the rest of the file; the challenge has its own.
    def unwrap(sc: Scope) -> list:
        out = []
        for c in sc.children:
            if isinstance(c, Scope) and c.kind == "section" and "public" in c.header \
                    and not c.closed:
                out.extend(unwrap(c))
            else:
                out.append(c)
        return out
    root.children = unwrap(root)
    return root


def has_decl(sc: Scope) -> bool:
    return any((isinstance(c, Scope) and has_decl(c)) or (isinstance(c, tuple) and c[0] == "decl")
               for c in sc.children)


def strip_proof(text: str) -> str:
    """The statement of a theorem: its text up to the `:=` or the `where` that starts the proof."""
    depth, i = 0, 0
    in_comment = 0
    while i < len(text):
        two = text[i : i + 2]
        if in_comment:
            if two == "/-":
                in_comment += 1
                i += 2
                continue
            if two == "-/":
                in_comment -= 1
                i += 2
                continue
            i += 1
            continue
        if two == "/-":
            in_comment += 1
            i += 2
            continue
        if two == "--":
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
            continue
        c = text[i]
        if c in "([{⟨⦃":
            depth += 1
        elif c in ")]}⟩⦄":
            depth -= 1
        elif depth == 0 and (two == ":=" or is_where(text, i)):
            return text[:i].rstrip()
        i += 1
    raise ValueError("no `:=` in theorem:\n" + text)


def is_where(text: str, i: int) -> bool:
    """Whether the keyword `where` starts at `i`: a Prop-valued instance written with `where`, such
    as `instance : LinearMapClass … where`, has its statement before it."""
    return (text.startswith("where", i) and (i == 0 or text[i - 1].isspace())
            and (i + 5 == len(text) or text[i + 5].isspace()))


def strip_attributes(text: str) -> str:
    """Drops the attributes of a theorem (`@[simp]`), which a statement does not need."""
    m = re.match(r"(?s)(/--.*?-/\s*)?(@\[[^\]]*\]\s*)", text)
    if m and m.group(2):
        return text[: m.start(2)] + text[m.end(2) :]
    return text


def emit_scope(sc: Scope, out: list[str]) -> None:
    """Writes a scope, keeping only what precedes its last declaration."""
    last = max((k for k, c in enumerate(sc.children)
                if (isinstance(c, Scope) and has_decl(c)) or (isinstance(c, tuple) and c[0] == "decl")),
               default=-1)
    for k, c in enumerate(sc.children[: last + 1]):
        if isinstance(c, Scope):
            if not has_decl(c):
                continue
            out.append("")
            out.append(c.header)
            emit_scope(c, out)
            out.append("")
            out.append(f"end {c.name}" if c.name else "end")
        elif c[0] == "cmd":
            if k and isinstance(sc.children[k - 1], tuple) and sc.children[k - 1][0] == "decl":
                out.append("")
            out.append(c[1])
        else:
            _, d, pre = c
            out.append("")
            out.extend(pre)
            out.append(DECL_TEXT[d.name])


DECL_TEXT: dict[str, str] = {}

# --------------------------------------------------------------------------------------------
# Generation


PROJECT_SOURCES = ["SumOfSquares", "solver/SumOfSquaresSolver"]


def candidate_namespaces() -> set[str]:
    """Every namespace that an `open` in a project file may refer to."""
    out: set[str] = set()
    for d in PROJECT_SOURCES:
        for path in (REPO / d).rglob("*.lean"):
            src = Source(path)
            stack: list[str] = []
            for i in range(len(src.lines)):
                if not src.is_command_line(i):
                    continue
                line = src.lines[i]
                m = SCOPE_RE.match(line)
                if m and m.group("ns"):
                    stack.append(m.group("nsname"))
                elif m and m.group("sec"):
                    stack.append("")
                elif m:
                    if stack:
                        stack.pop()
                elif line.startswith("open"):
                    cur = [p for n in stack if n for p in n.split(".")]
                    for t in open_tokens(joined(src, i, src.command_end(i))):
                        out.update(ns_candidates(t, cur))
    return out


def run_closure(cfg: Config, names: list[str]) -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        names_file = Path(tmp) / "names.txt"
        out_file = Path(tmp) / "closure.json"
        ns_file = Path(tmp) / "namespaces.txt"
        names_file.write_text("\n".join(names) + "\n")
        ns_file.write_text("\n".join(sorted(candidate_namespaces())) + "\n")
        cmd = ["lake", "env", "lean", "--run", str(CLOSURE), cfg.module, str(names_file),
               str(out_file), "--namespaces", str(ns_file)]
        for a in cfg.allow:
            cmd += ["--allow", a]
        if cfg.key == "root":
            cmd.append("--footprint-with-theorems")
        print(f"[{cfg.key}] resolving {len(names)} names in {cfg.module} ...", file=sys.stderr)
        subprocess.run(cmd, cwd=cfg.package_dir, check=True)
        return json.loads(out_file.read_text())


def group_decls(cfg: Config, data: dict) -> tuple[dict[str, list[Decl]], list[str]]:
    """The source declarations to copy, by module: each closure constant goes to the declaration
    whose range contains it; auxiliary constants without a range go with their origin."""
    problems: list[str] = []
    ranged = [c for c in data["closure"] + data["origins"] if c["range"] is not None]
    by_module: dict[str, list[Decl]] = {}
    for c in sorted(ranged, key=lambda c: (c["module"], c["range"]["line"], -c["range"]["endLine"])):
        r = c["range"]
        decls = by_module.setdefault(c["module"], [])
        outer = next((d for d in decls if d.line <= r["line"] and r["endLine"] <= d.end_line), None)
        if outer:
            outer.members.append(c["name"])
        else:
            decls.append(Decl(c["name"], c["kind"], c["module"], r["line"], r["col"],
                              r["endLine"], r["endCol"], [c["name"]]))
    for c in data["closure"]:
        if c["range"] is None and c["auxParent"] is None:
            problems.append(f"{c['name']}: no declaration range and no parent")
    # Check that the sources are the ones the library was built from.
    for mod, decls in by_module.items():
        src = Source(module_path(cfg, mod))
        for d in decls:
            c = next(x for x in data["closure"] + data["origins"] if x["name"] == d.name)
            r = c["range"]
            sel = src.lines[r["selLine"] - 1][r["selCol"] : r["selEndCol"]]
            last = d.name.split(".")[-1]
            if sel != last and not last.startswith("inst") and not sel.endswith(last):
                raise SystemExit(
                    f"{mod}: the source of {d.name} is not where the build says ({sel!r} at line "
                    f"{r['selLine']}); rebuild the library (`lake build`) and rerun.")
    return by_module, problems


def flat_context(src: Source, line: int) -> tuple[str | None, list[str]]:
    """The namespace and the scoped commands in effect at `line` (0-based)."""
    stack: list[tuple[Scope, list[str]]] = [(Scope("root", None, ""), [])]
    cur = lambda: [p for sc, _ in stack if sc.kind == "namespace" for p in sc.name.split(".")]
    for _, ev in scope_events(src, line, set()):
        if ev[0] == "open":
            stack.append((ev[1], []))
        elif ev[0] == "end":
            if len(stack) > 1:
                stack.pop()
        else:
            cmd = fix_open(ev[1], cur())
            if cmd is not None:
                stack[-1][1].append(cmd)
    ns = ".".join(sc.name for sc, _ in stack if sc.kind == "namespace" and sc.name)
    return (ns or None), [c for _, cs in stack for c in cs]


IDENT_RE = re.compile(r"[\w'!?]+")
OPEN_BR, CLOSE_BR = "([{⦃⟨", ")]}⦄⟩"


def binder_groups(text: str) -> list[str]:
    """The bracketed binder groups of a `variable` command."""
    body = text.strip()[len("variable"):]
    groups, depth, start = [], 0, None
    for i, ch in enumerate(body):
        if ch in OPEN_BR:
            if depth == 0:
                start = i
            depth += 1
        elif ch in CLOSE_BR:
            depth -= 1
            if depth == 0 and start is not None:
                groups.append(body[start : i + 1])
                start = None
    return groups


def split_binder(group: str) -> tuple[list[str], str]:
    """The names a binder group binds and the text of its type."""
    inner = group[1:-1]
    depth = 0
    for i, ch in enumerate(inner):
        if ch in OPEN_BR:
            depth += 1
        elif ch in CLOSE_BR:
            depth -= 1
        elif ch == ":" and depth == 0 and inner[i : i + 2] != ":=":
            return inner[:i].split(), inner[i + 1 :]
    return [], inner


def prune_variables(cmds: list[str], used_text: str,
                    binders: set[str] = frozenset()) -> list[str]:
    """The scoped commands with only the `variable` binders a theorem with this statement
    includes: Lean includes the variables the statement mentions, those their types mention, and
    the instance binders all of whose variables are included. `binders` are the names of the
    binders of the elaborated statements, which include every variable Lean included, also those
    only instance resolution uses (`{mΩ : MeasurableSpace Ω}`)."""
    groups = []  # (command index, group, is instance, names, mentioned)
    for k, c in enumerate(cmds):
        if c.startswith("variable"):
            for g in binder_groups(c):
                names, typ = split_binder(g)
                groups.append((k, g, g.startswith("["), names, set(IDENT_RE.findall(typ))))
    bound = {n for _, _, _, names, _ in groups for n in names}
    needed = set(IDENT_RE.findall(used_text)) | set(binders)
    for c in cmds:
        if c.startswith("include"):
            needed.update(IDENT_RE.findall(c[len("include"):]))
    kept: set[int] = set()
    changed = True
    while changed:
        changed = False
        kept_names = {n for j in kept for n in groups[j][3]}
        for j, (_, g, inst, names, mentioned) in enumerate(groups):
            if j in kept:
                continue
            if inst:
                ok = (mentioned & bound) <= kept_names or bool(set(names) & needed)
            else:
                ok = bool(set(names) & needed)
            if ok:
                kept.add(j)
                needed |= mentioned
                changed = True
    # `Type*` names its universe `u_n` after the `Type*`s before it in scope, variables included:
    # keep the earlier ones (all of them when the statement has its own `Type*`), so that the
    # statement's universe parameters keep their names.
    star = [j for j, (_, g, *_) in enumerate(groups) if re.search(r"\b(Type|Sort)\*", g)]
    last = max((j for j in star if j in kept), default=-1)
    if re.search(r"\b(Type|Sort)\*", used_text):
        last = len(groups)
    kept |= {j for j in star if j < last}
    kept_groups = {groups[j][1] for j in kept}
    out = []
    for k, c in enumerate(cmds):
        if c.startswith("variable"):
            gs = [g for kk, g, *_ in groups if kk == k and g in kept_groups]
            if not gs:
                continue
            line, lines = "variable", []
            for g in gs:
                if len(line) + 1 + len(g) > 100 and line.strip() != "variable":
                    lines.append(line)
                    line = "  " + g
                else:
                    line = line + " " + g
            lines.append(line)
            out.append("\n".join(lines))
        else:
            out.append(c)
    return out


def prune_omits(prefix: list[str], cmds: list[str]) -> list[str]:
    """`omit … in` lines without the binders that pruning dropped."""
    present = {g for c in cmds if c.startswith("variable") for g in binder_groups(c)}
    out = []
    for p in prefix:
        if p.startswith("omit"):
            items = binder_groups("variable" + p[len("omit") : p.rstrip().rfind(" in")])
            keep = [g for g in items if g in present]
            if not keep:
                continue
            p = "omit " + " ".join(keep) + " in"
        out.append(p)
    return out


def theorem_block(cfg: Config, mod: str, items: list[tuple[str, dict]]) -> list[str]:
    src = Source(module_path(cfg, mod))
    first = items[0][1]["range"]
    ns, cmds = flat_context(src, first["line"] - 1)
    stmts = []
    for name, c in items:
        r = c["range"]
        text = src.text(r["line"], r["col"], r["endLine"], r["endCol"])
        pre = prefix_lines(src, r["line"] - 1, ns.split(".") if ns else [])
        stmts.append((pre, strip_attributes(strip_proof(text))))
    # The statement without its docstring, and any `include … in`, decide the variables.
    used = "\n".join(re.sub(r"(?s)^/--.*?-/", "", st) + "\n" + "\n".join(
        p for p in pre if p.startswith("include")) for pre, st in stmts)
    cmds = prune_variables(cmds, used, {b for _, c in items for b in c.get("binders", [])})
    # As in the definitions' blocks: instances that the library file does not see are erased, in
    # the scope of the statements.
    erased = cfg.erased_instances.get(mod, [])
    if erased:
        cmds = ["-- Not imported by this library file:\n"
                + "\n".join(f"attribute [-instance] {i}" for i in erased)] + cmds
    out: list[str] = []
    if ns:
        out.append(f"namespace {ns}")
    elif cmds:
        out.append("section")
    out.extend(cmds)
    for pre, st in stmts:
        out.append("")
        out.extend(prune_omits(pre, cmds))
        out.append(st + " := by\n  sorry")
    out.append("")
    if ns:
        out.append(f"end {ns}")
    elif cmds:
        out.append("end")
    return out


def generate(cfg: Config) -> None:
    if cfg.key == "root":
        cited = writeup_names()
    else:
        cited = [Cited(n, "Theorems", None, None, None) for n in SOLVER_THEOREMS]
    data = run_closure(cfg, [c.name for c in cited])
    info = {c["name"]: c for c in data["cited"]}
    missing = [c.name for c in cited if not info[c.name]["found"]]
    not_thm = [c.name for c in cited if info[c.name]["found"] and info[c.name]["kind"] != "theorem"]
    theorems = [c for c in cited if info[c.name]["found"] and info[c.name]["kind"] == "theorem"]
    by_module, problems = group_decls(cfg, data)
    target_names = [c["name"] for c in data["targets"]]
    NAMESPACES.clear()
    NAMESPACES.update(data["trustedNamespaces"])
    for c in data["closure"] + data["origins"] + data["cited"]:
        parts = c["name"].split(".")
        NAMESPACES.update(".".join(parts[:k]) for k in range(1, len(parts)))

    # Declarations, by module in import order.
    out: list[str] = []
    out.append("module")
    out.append("")
    for imp in sorted(data["imports"]):
        out.append(f"public import {imp}")
    out.append("")
    gen_cmd = "python3 scripts/challenge/generate.py " + cfg.key
    out.append("/-!")
    out.append(f"# {cfg.title}")
    out.append("")
    out.append(cfg.intro)
    if any(c.paper for c in theorems):
        out.append("It also states the theorems that the paper, `docs/paper.tex`, cites in its main")
        out.append("text.")
    out.append("")
    out.append(f"Generated by `{gen_cmd}`; do not edit by hand.")
    out.append("")
    out.append("Each definition is copied from the library file named above it, in the namespaces,")
    out.append("sections, `open`s, and `variable`s in effect there, so that it elaborates to the same")
    out.append("constant. Where a library file's definitions contain proofs, a `run_cmd` first clears")
    out.append("Lean's cache of auxiliary proofs, as at the start of a file: Lean names each such")
    out.append("proof after the first definition of the file that needs it (`foo._proof_1`), and the")
    out.append("names must agree with the library's. The statements follow, each copied with its")
    out.append("context and with `sorry` for its proof" + (", by section of the writeup." if cfg.key == "root" else "."))
    out.append("-/")
    out.append("")
    out.append("@[expose] public section")
    out.append("")
    out.append("/-! ## Definitions -/")
    aux_modules = {c["module"] for c in data["closure"] if c["auxParent"] is not None
                   and c["kind"] == "theorem"}
    n_defs = 0
    for mod in data["modules"]:
        if mod not in by_module:
            continue
        decls = by_module[mod]
        src = Source(module_path(cfg, mod))
        for d in decls:
            text = src.text(d.line, d.col, d.end_line, d.end_col)
            if d.name in target_names:
                # A theorem the definitions use: the comparator checks its statement.
                text = strip_proof(text) + " := by\n  sorry"
            DECL_TEXT[d.name] = text
        n_defs += len(decls)
        tree = scope_tree(src, decls)
        rel = module_path(cfg, mod).relative_to(REPO)
        out.append("")
        out.append(f"/-! ### `{rel}` -/")
        if mod in aux_modules:
            out.append("")
            out.append("run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})")
        erased = cfg.erased_instances.get(mod, [])
        if erased:
            tree.children.insert(0, ("cmd", "-- Not imported by this library file:\n"
                                     + "\n".join(f"attribute [-instance] {i}" for i in erased)))
        body: list[str] = []
        emit_scope(tree, body)
        # `open`s, `variable`s, and erased instances outside any namespace end with the library
        # file: scope them.
        if any(isinstance(c, tuple) and c[0] == "cmd" for c in tree.children):
            body = ["", "section"] + body + ["", "end"]
        # collapse multiple blank lines
        for line in body:
            if line == "" and out and out[-1] == "":
                continue
            out.append(line)

    # Statements, by section of the writeup.
    out.append("")
    out.append("/-! ## Statements -/")
    by_name = {c["name"]: c for c in data["cited"]}
    last_section, last_sub = None, None
    groups: list[tuple[Cited, list[tuple[str, dict]]]] = []
    for c in theorems:
        ci = by_name[c.name]
        if groups and groups[-1][0].fact == c.fact and groups[-1][0].section == c.section \
                and groups[-1][0].paper == c.paper \
                and groups[-1][1][-1][1]["module"] == ci["module"] \
                and (c.fact is not None or cfg.key != "root"):
            groups[-1][1].append((c.name, ci))
        else:
            groups.append((c, [(c.name, ci)]))
    for c, items in groups:
        if (c.paper, c.section) != last_section and cfg.key == "root":
            out.append("")
            out.append(f"/-! ### {'The paper: ' if c.paper else ''}{c.section} -/")
            last_section, last_sub = (c.paper, c.section), None
        out.append("")
        if cfg.key == "root":
            if c.paper:
                where = f"cited in the paper, {c.section or 'before its first section'}"
            else:
                where = c.fact or f"cited in the text of §{c.section.split()[0]}"
            label = f" `{c.label}`" if c.label else ""
            out.append(f"-- {where}{label}")
        # Consecutive names of one Fact share a context only if it is the same.
        mods: list[list[tuple[str, dict]]] = []
        for it in items:
            src = Source(module_path(cfg, it[1]["module"]))
            ctx = flat_context(src, it[1]["range"]["line"] - 1)
            if mods and mods[-1][0][1]["module"] == it[1]["module"] and \
                    flat_context(src, mods[-1][0][1]["range"]["line"] - 1) == ctx:
                mods[-1].append(it)
            else:
                mods.append([it])
        for k, group in enumerate(mods):
            if k:
                out.append("")
            # A named theorem that a definition uses is stated above, before that definition.
            for name, _ in group:
                if name in target_names:
                    out.append(f"-- `{name}` is stated above, before the definitions that use it.")
            group = [it for it in group if it[0] not in target_names]
            if group:
                out.extend(theorem_block(cfg, group[0][1]["module"], group))
    out.append("")
    out.append("end")
    out.append("")
    text = "\n".join(out)
    text = re.sub(r"\n{3,}", "\n\n", text)

    cfg.out_dir.mkdir(parents=True, exist_ok=True)
    (cfg.out_dir / f"{cfg.challenge_module}.lean").write_text(text)
    (cfg.out_dir / f"{cfg.solution_module}.lean").write_text(
        f"module\n\npublic import {cfg.module}\n")
    comparator = {
        "challenge_module": cfg.challenge_module,
        "solution_module": cfg.solution_module,
        "theorem_names": list(dict.fromkeys([c.name for c in theorems] + target_names)),
        "permitted_axioms": PERMITTED_AXIOMS,
    }
    (cfg.out_dir / "comparator.json").write_text(json.dumps(comparator, indent=2) + "\n")

    report = {
        "theorems": len(theorems),
        "declarations": n_defs,
        "missing": missing,
        "not_theorems": not_thm,
        "private": [c["name"] for c in data["closure"] if c["private"]],
        "theorem_targets_in_definitions": target_names,
        "theorems_in_definitions": [c["name"] for c in data["closure"] if c["kind"] == "theorem"],
        "aux_origins": [c["name"] for c in data["origins"]],
        "external": [c["name"] for c in data["external"]],
        "allowed_module_constants": [f"{c['name']} ({c['kind']}, {c['module']})"
                                     for c in data["allowedUsed"]],
        "problems": problems,
    }
    (cfg.out_dir / "generated.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    check(cfg)


def declared_names(challenge: str, kinds: str = "theorem") -> set[str]:
    """The full names of the declarations of a challenge file whose keyword matches `kinds`."""
    declared = set()
    ns_stack: list[str] = []
    decl = re.compile(rf"^(?:@\[[^\]]*\] *)?(?:(?:noncomputable|protected) )*(?:{kinds}) (\S+)")
    for line in challenge.split("\n"):
        m = re.match(r"^namespace (\S+)", line)
        if m:
            ns_stack.append(m.group(1))
            continue
        m = re.match(r"^end (\S+)", line)
        if m and ns_stack and ns_stack[-1] == m.group(1):
            ns_stack.pop()
            continue
        m = decl.match(line)
        if m:
            declared.add(".".join(ns_stack + [m.group(1)]))
    return declared


def check(cfg: Config) -> None:
    """Fails if a cited theorem is missing from the challenge or `comparator.json`; for the root
    challenge, also if a cited name of the solver is missing from the solver's challenge."""
    if cfg.key == "root":
        cited = [c.name for c in writeup_names()]
    else:
        cited = SOLVER_THEOREMS
    report = json.loads((cfg.out_dir / "generated.json").read_text())
    # A cited name that resolves to no constant (a renamed or deleted theorem) fails the check; a
    # cited definition is not a theorem target.
    bad = [f"{n} does not resolve to a declaration" for n in report["missing"]]
    skipped = set(report["not_theorems"])
    challenge = (cfg.out_dir / f"{cfg.challenge_module}.lean").read_text()
    names = set(json.loads((cfg.out_dir / "comparator.json").read_text())["theorem_names"])
    declared = declared_names(challenge)
    for n in cited:
        if n in skipped or n in report["missing"]:
            continue
        if n not in names:
            bad.append(f"{n} is not in comparator.json")
        if n not in declared:
            bad.append(f"{n} is not declared in {cfg.challenge_module}.lean")
    solver = solver_names() if cfg.key == "root" else []
    if solver:
        # The solver challenge states a fixed list of theorems: a cited solver name must be one of
        # its theorems or one of the definitions it restates.
        sc = CONFIGS["solver"]
        sc_names = set(json.loads((sc.out_dir / "comparator.json").read_text())["theorem_names"])
        sc_text = (sc.out_dir / f"{sc.challenge_module}.lean").read_text()
        sc_declared = declared_names(
            sc_text, "theorem|def|abbrev|structure|inductive|class|instance|opaque")
        for n in solver:
            if n not in sc_names and n not in sc_declared:
                bad.append(f"{n} is neither a theorem of solver/Challenge/comparator.json nor"
                           f" declared in {sc.challenge_module}.lean")
    if bad:
        raise SystemExit(f"[{cfg.key}] check failed:\n  " + "\n  ".join(bad))
    print(f"[{cfg.key}] check passed: {len(cited) - len(skipped)} cited theorems in "
          f"{cfg.challenge_module}.lean and comparator.json; skipped {sorted(skipped)}"
          + (f"; {len(solver)} cited names of the solver in solver/Challenge" if solver else ""),
          file=sys.stderr)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("target", choices=["root", "solver", "all"])
    ap.add_argument("--check", action="store_true", help="only check the existing files")
    ap.add_argument("--paper", action="store_true",
                    help="also state (or check) the names that the paper's main text cites")
    args = ap.parse_args()
    global WITH_PAPER
    WITH_PAPER = args.paper
    keys = ["root", "solver"] if args.target == "all" else [args.target]
    for k in keys:
        if args.check:
            check(CONFIGS[k])
        else:
            generate(CONFIGS[k])


if __name__ == "__main__":
    main()
