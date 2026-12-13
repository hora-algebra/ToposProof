"""A frame, geometry for every perfect metric and source balance for every solution."""
import argparse
import json

from prooflib import Book, assumptions, exists, hyp, witness
from . import four, metric_source
from .four import finite, system
from .metric import SUM
from .metric_source import MATTER, NAMES, assumptions_for
from .realization import CHART, STAGES
from .sections import signature
from .trace import BASIS


def prove_chart(b):
    s, e, g = NAMES[:3]
    laws = assumptions_for(*NAMES)
    variable = b["source_response"].at(*NAMES).apply(*assumptions(laws[:8]))
    conserved = b["metric_conservation"].at(*NAMES).apply(
        *assumptions(laws[:8]))  # The stability conditions remain implications.
    every = variable.both(conserved).intro(*laws[2:8]).generalize(*STAGES, *MATTER)
    geometry = b["fields_from_metric"].at(s, e, g).apply(*assumptions(laws[:2]))
    result = geometry.both(every).intro(laws[1]).generalize(CHART[2])
    chart = b.add("every_perfect_metric", result.intro(laws[0]).generalize(*CHART[:2]))
    data = system(s, e)
    full = hyp(0, data).both(chart.at(s, e).apply(hyp(0, data)))
    goal = exists(s, SUM, exists(e, BASIS, full.goal))
    some = b["frame_from_four"].apply(hyp(0, finite()))
    proof = witness(goal, s, witness(goal[3], e, full))
    answer = some.unpack(s, hyp(0, some.goal[3]).unpack(e, proof))
    b.add("chart_from_four", answer.intro(finite()))


def develop(b):
    b.include(four.book())
    b.include(metric_source.book())
    prove_chart(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
