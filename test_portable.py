from pathlib import Path
import unittest

from portable import Renderer
from test_wire import invalid_wires
import wire

ROOT = Path(__file__).resolve().parent


class Portable(unittest.TestCase):
    hosts = {"agda": "agda", "rocq": "v"}

    def test_generated_sources(self):
        for host, extension in self.hosts.items():
            for module in ("Image", "KL", "Split"):
                data = (ROOT / "certificates" / (module.lower() + ".tpw")).read_bytes()
                source = ROOT / "hosts" / host / ("Wire" + module + "." + extension)
                actual = Renderer(host).render(data, "Wire" + module)
                self.assertEqual(source.read_bytes(), actual.encode())

    def test_rejection(self):
        for host in self.hosts:
            for data in invalid_wires():
                with self.subTest(host=host, data=data), self.assertRaises(ValueError):
                    Renderer(host).render(bytes(data), "Example")
            with self.assertRaises(ValueError):
                Renderer(host).render((ROOT / "certificates/image.tpw").read_bytes(), "A\nB")

    def test_fragment_boundary(self):
        z = ["var", 0]
        lam = ["lam", "One", z]
        for expr in (["eq", lam, lam], ["all", "Prop", ["eq", z, z]]):
            d = ["refl"] if expr[0] == "eq" else ["gen", ["refl"]]
            data = wire.encode(wire.Packet([], [], expr, d), [])
            wire.decode(data)
            for host in self.hosts:
                with self.assertRaises(ValueError):
                    Renderer(host).render(data, "Outside")
