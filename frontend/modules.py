"""Local module graphs. An import is a sibling .tp file with a matching header."""
from dataclasses import dataclass
from pathlib import Path

from .syntax import Parser, Token


@dataclass(frozen=True)
class Symbol:
    module: str
    name: Token
    kind: str

    @property
    def key(self):
        # A length prefix makes (A_B, C) distinct from (A, B_C).
        return f"m{len(self.module)}_{self.module}_{self.name.text}"

    @property
    def label(self):
        return self.module + "." + self.name.text


class Scope:
    def __init__(self, module, earlier):
        self.module = module
        self.local = {}
        self.available = {module.name.text: self.local}
        self.visible = {}
        for token in module.imports:
            if token.text in self.available:
                token.fail(f"duplicate import '{token.text}'")
            self.available[token.text] = earlier[token.text].local
        for decl in module.declarations:
            name = decl.args[0]
            if name.text in self.local:
                name.fail(f"duplicate declaration '{name.text}'")
            self.local[name.text] = Symbol(module.name.text, name, decl.kind)
        self.open(module.name)
        opened = {module.name.text}
        for token in module.opened:
            if token.text in opened:
                token.fail(f"already open '{token.text}'")
            self.open(token)
            opened.add(token.text)

    def open(self, token):
        if token.text not in self.available:
            token.fail(f"module '{token.text}' must be imported before opening")
        for key, symbol in self.available[token.text].items():
            self.visible.setdefault(key, []).append(symbol)

    def resolve(self, token, kinds):
        if "." in token.text:
            module, key = token.text.split(".", 1)
            if module not in self.available:
                token.fail(f"module '{module}' is not imported")
            symbol = self.available[module].get(key)
        else:
            options = self.visible.get(token.text, ())
            if len(options) > 1:
                labels = ", ".join(s.label for s in options)
                token.fail(f"ambiguous '{token.text}', use one of {labels}")
            symbol = options[0] if options else None
        if not symbol:
            token.fail(f"undeclared name '{token.text}'")
        if symbol.kind not in kinds:
            token.fail(f"expected {' or '.join(kinds)}, found {symbol.kind} '{symbol.label}'")
        return symbol


def load(entry, *, expectations=False):
    """Read files only. No Python module import or execution is performed."""
    entry = Path(entry).absolute()
    root = entry.parent.resolve()
    scopes, active = {}, []

    def visit(path, via):
        key = path.stem
        if key in active:
            via.fail("import cycle " + " -> ".join(active + [key]))
        if key in scopes:
            return
        if path.suffix != ".tp" or path.is_symlink() or not path.is_file():
            via.fail(f"expected a regular .tp source file '{path.name}'")
        try:
            text = path.read_text(encoding="utf8")
        except (OSError, UnicodeError) as error:
            via.fail(f"could not read '{path.name}' ({error})")
        module = Parser(path, text).parse(expectations=expectations)
        if module.name.text != key:
            module.name.fail(f"expected module '{key}' to match the file name")
        active.append(key)
        for token in module.imports:
            visit(root / (token.text + ".tp"), token)
        active.pop()
        scopes[key] = Scope(module, scopes)

    visit(root / entry.name, Token(entry, 1, 1, entry.stem))
    return scopes
