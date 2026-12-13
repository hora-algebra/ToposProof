"""Lexer and recursive descent parser for ToposProof source."""
from dataclasses import dataclass
from pathlib import Path
import re


class SourceError(ValueError):
    """A diagnostic whose first line starts with path:line:column."""


@dataclass(frozen=True)
class Token:
    path: Path
    line: int
    column: int
    text: str

    def fail(self, message):
        raise SourceError(f"{self.path}:{self.line}:{self.column}: {message}")


@dataclass(frozen=True)
class Node:
    token: Token
    kind: str
    args: tuple = ()


@dataclass(frozen=True)
class Module:
    name: Token
    imports: tuple
    opened: tuple
    declarations: tuple


UNICODE = {"∀": "forall", "∃": "exists", "λ": "fun", "→": "->", "⇒": "=>",
           "∧": "&", "∨": "|", "×": "*", "⊤": "true", "⊥": "false"}
IDENT = re.compile("[A-Za-z_][A-Za-z_0-9]*")
TOKEN = re.compile(r"\s+|--.*|[A-Za-z_][A-Za-z_0-9]*|:=|->|=>|[.,:(){}\[\]*=&|]|[∀∃λ→⇒∧∨×⊤⊥]")
BIND = {"fun": "lam", "forall": "all", "exists": "ex"}
INFIX = {"=>": (1, "imp"), "|": (2, "disj"), "&": (3, "conj"), "=": (4, "eq")}
BASE = {"unit": "unit", "true": "top", "false": "bot"}
PROOF_NAMES = {"refl", "beta", "proj", "eta", "unique", "truth"}
PREFIX = {"first", "second", "left", "right", "absurd", "both", "iff", "symm", "trans"}
COMMANDS = {"intro", "ext", "have", "apply", "obtain", "exact", "cases"}
RESERVED = (set(BASE) | set(BIND) | PROOF_NAMES | PREFIX | COMMANDS |
            {"module", "import", "open", "sort", "op", "type", "def", "axiom", "lemma", "theorem",
             "by", "end", "One", "Prop", "fst", "snd", "witness", "congr", "rewrite",
             "from", "with", "or", "_"})


def tokens(path, text):
    lines = text.split("\n")
    for n, line in enumerate(lines, 1):
        i = 0
        while i < len(line):
            match = TOKEN.match(line, i)
            if not match:
                Token(path, n, i+1, line[i]).fail(f"unexpected character {line[i]!r}")
            word = match.group()
            if not word.isspace() and not word.startswith("--"):
                yield Token(path, n, i+1, UNICODE.get(word, word))
            i = match.end()
    yield Token(path, len(lines), len(lines[-1])+1, "<eof>")


class Parser:
    def __init__(self, path, text):
        self.rest = iter(tokens(path, text))
        self.t = next(self.rest)

    def take(self, expected=None):
        t = self.t
        if expected and t.text != expected:
            t.fail(f"expected '{expected}', found '{t.text}'")
        if t.text == "<eof>":
            t.fail("unexpected end of source")
        self.t = next(self.rest)
        return t

    def eat(self, word):
        return self.take() if self.t.text == word else None

    def ident(self):
        if not IDENT.fullmatch(self.t.text) or self.t.text in RESERVED:
            self.t.fail(f"expected a name, found '{self.t.text}'")
        return self.take()

    def reference(self):
        name = self.ident()
        if not self.eat("."):
            return name
        key = self.ident()
        return Token(name.path, name.line, name.column, name.text + "." + key.text)

    def names(self):
        result = [self.ident()]
        while IDENT.fullmatch(self.t.text) and self.t.text not in RESERVED:
            result.append(self.ident())
        return tuple(result)

    def parse(self, *, expectations=False):
        self.take("module")
        name = self.ident()
        imports, opened, declarations = [], [], []
        while self.t.text in ("import", "open"):
            (imports if self.take().text == "import" else opened).append(self.ident())
        while self.t.text != "<eof>":
            keyword = self.take()
            kind = keyword.text
            permitted = ("expect",) if expectations else ("lemma", "theorem")
            if kind not in ("sort", "type", "op", "def", "axiom", *permitted):
                keyword.fail(f"expected a declaration, found '{kind}'")
            args = [self.ident()]
            if kind == "expect":
                self.take("using")
                self.take("[")
                refs = []
                if not self.eat("]"):
                    refs.append(self.reference())
                    while self.eat(","):
                        refs.append(self.reference())
                    self.take("]")
                self.take(":")
                args.extend((tuple(refs), self.term()))
            elif kind == "def":
                params = []
                while self.eat("("):
                    params.extend(self.parameters())
                    self.take(")")
                self.take(":")
                result = self.ty()
                self.take(":=")
                args.extend((params, result, self.term()))
            elif kind != "sort":
                self.take(":=" if kind == "type" else ":")
                args.append(self.ty() if kind in ("op", "type") else self.term())
            if kind in ("lemma", "theorem"):
                self.take("by")
                args.append(self.block())
                self.take("end")
            declarations.append(Node(keyword, kind, tuple(args)))
        return Module(name, tuple(imports), tuple(opened), tuple(declarations))

    def ty(self, min_prec=0):
        if self.eat("("):
            t = self.ty()
            self.take(")")
        elif self.t.text in ("One", "Prop"):
            t = Node(self.take(), "builtin")
        else:
            t = Node(self.reference(), "ref")
        while self.t.text in ("*", "->"):
            prec = 2 if self.t.text == "*" else 1
            if prec < min_prec:
                break
            op = self.take()
            t = Node(op, "prod" if prec == 2 else "arr", (t, self.ty(prec)))
        return t

    def parameters(self):
        names = self.names()
        ty = self.ty() if self.eat(":") else None
        return [(n, ty) for n in names]

    def binder(self):
        op = self.take()
        params = []
        if self.t.text == "(":
            while self.eat("("):
                params.extend(self.parameters())
                self.take(")")
        else:
            params = self.parameters()
        self.take("=>" if op.text == "fun" else ",")
        body = self.term()
        for name, ty in reversed(params):
            body = Node(op, BIND[op.text], (name, ty, body))
        return body

    def term(self, min_prec=0):
        t = self.t
        if t.text in BIND:
            return self.binder()
        if t.text in BASE:
            out = Node(self.take(), BASE[t.text])
        elif t.text in ("fst", "snd"):
            self.take()
            self.take("(")
            out = Node(t, t.text, (self.term(),))
            self.take(")")
        elif self.eat("("):
            out = self.term()
            if self.eat(","):
                out = Node(t, "pair", (out, self.term()))
            self.take(")")
        else:
            out = Node(self.reference(), "ref")
        while (op := self.eat("(")):
            for arg in self.comma(self.term, ")"):
                out = Node(op, "app", (out, arg))
        while self.t.text in INFIX:
            prec, kind = INFIX[self.t.text]
            if prec < min_prec:
                break
            op = self.take()
            out = Node(op, kind, (out, self.term(prec + (kind == "eq"))))
            if kind == "eq" and self.t.text == "=":
                self.t.fail("parenthesize nested equality")
        return out

    def comma(self, parse, close):
        items = [parse()]
        while self.eat(","):
            items.append(parse())
        self.take(close)
        return tuple(items)

    def braced(self):
        self.take("{")
        body = self.block()
        self.take("}")
        return body

    def block(self):
        steps = []
        while True:
            cmd = self.t
            if cmd.text not in COMMANDS:
                cmd.fail(f"expected a proof command, found '{cmd.text}'")
            kind = self.take().text
            if kind == "exact":
                result = self.proof()
                break
            if kind == "cases":
                arg = self.proof()
                self.take("with")
                left, l = self.ident(), self.braced()
                self.take("or")
                result = Node(cmd, kind, (arg, left, l, self.ident(), self.braced()))
                break
            if kind == "intro":
                for name in self.names():
                    steps.append((cmd, (name,)))
                continue
            if kind == "ext":
                args = (self.ident(),)
            elif kind == "have":
                name = self.ident()
                claim = self.term() if self.eat(":") else None
                self.take(":=")
                args = (name, claim, self.proof())
            elif kind == "obtain":
                x, h = self.ident(), self.ident()
                self.take("from")
                args = (x, h, self.proof())
            elif kind == "apply":
                args = (self.proof(),)
            steps.append((cmd, args))
        for cmd, args in reversed(steps):
            result = Node(cmd, cmd.text, (*args, result))
        return result

    def proof(self):
        t = self.t
        if t.text == "{":
            out = self.braced()
        elif t.text in PROOF_NAMES:
            out = Node(self.take(), t.text)
        elif t.text in PREFIX:
            self.take()
            self.take("(")
            args = self.comma(self.proof, ")")
            if t.text == "trans":
                if len(args) < 2:
                    t.fail("trans needs at least two equalities")
            elif len(args) != (2 if t.text in ("both", "iff") else 1):
                t.fail(f"wrong number of arguments to {t.text}")
            out = Node(t, t.text, args)
        elif t.text in ("rewrite", "congr"):
            self.take()
            self.take("(")
            key = self.ident()
            self.take("=>")
            body = self.term()
            self.take(",")
            args = [key, body, self.proof()]
            if t.text == "rewrite":
                self.take(",")
                args.append(self.proof())
            self.take(")")
            out = Node(t, t.text, tuple(args))
        elif self.eat("witness"):
            self.take("(")
            val = self.term()
            self.take(",")
            out = Node(t, "witness", (val, self.proof()))
            self.take(")")
        elif self.eat("("):
            out = self.proof()
            self.take(")")
        else:
            out = Node(self.reference(), "ref")
        while self.t.text in ("[", "("):
            op = self.take()
            inst = op.text == "["
            for arg in self.comma(self.term if inst else self.proof, "]" if inst else ")"):
                out = Node(op, "inst" if inst else "mp", (out, arg))
        return out
