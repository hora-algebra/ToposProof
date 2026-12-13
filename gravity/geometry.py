"""Link the internal geometry packets, then specialize the results to smooth sheaves."""
import argparse
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from check import dependency_paths
from developments import adjoint, balance, bianchi, carried, chart, compatibility, connection, conservation, contracted, contraction, differential, directions, einstein, equation, extension, families, flat_family, four, gram, holonomy, identities, jets, levi, lorentz, metric_field, metric_source, moving, observed, overlap, parallel, partial, patch, preservation, rates, realization, ricci, second, sections, spacetime, stress, tensorial, trace, trace_field, transport, vacuum, variation
from gravity.replay import NAMES, TRACKS
import link
from metatheory.replay import run
import theory as th
import wire
from verify_lean import verify

BOOKS = {
    "Overlap": (
        overlap,
        ("curvature_change", "overlap_residual"),
        "a397d8bb45f0d1ebeae520756ebd313e404efbf764f692bc959b6fa344cc47e1",
    ),
    "FlatFamily": (
        flat_family,
        ("coordinate_system", "observed_vacuum"),
        "ba7a4f4221c7e8e6f0ba1a9ecf9f16cb3307885a4785bb5444a2bb14cad1acd8",
    ),
    "Families": (
        families,
        ("determined_auxiliary",),
        "7a6ab37623653452fe150181cab1a5f7702f51ff1c3f5e525281a35a19249da8",
    ),
    "Patch": (
        patch,
        ("coordinate_system", "patch_symbols", "patch_extension", "patch_curvature", "patch_ricci", "patch_scalar"),
        "6a573c02bb7fad61610c2f08b1a2a6c0a06de1aa870f6e0b8e52e6b38cbbc335",
    ),
    "Spacetime": (
        spacetime,
        ("every_perfect_metric", "chart_from_four"),
        "897189bf010c2c85daf9e47f264ac5ccf4ced756b580fd7a8af87fa56e322f09",
    ),
    "Vacuum": (
        vacuum,
        ("flat_edge", "constant_connection", "flat_curvature", "flat_ricci", "constant_scalar", "constant_vacuum", "flat_spacetime", "vacuum_from_four"),
        "5402f4f7a831d74d7eca2299adab51880bb5adc885bdabd1e0d4f8fe57f0f002",
    ),
    "MetricSource": (
        metric_source,
        ("fields_from_metric", "metric_dual_basis", "metric_variable", "metric_balance", "metric_conservation", "source_response", "lc_conservation", "lc_response"),
        "618b8c8b069b93146d6c94201f9641d4aad82d00b96ccbb6e140d3375e8890c9",
    ),
    "Realization": (
        realization,
        ("metric_connection_unique", "metric_curvature_unique", "metric_ricci_unique", "metric_scalar_unique", "fields_from_metric"),
        "bf7a170036134cd1382129c3c82536245ae09bf3c8753b24225b6c17183c1a18",
    ),
    "Sections": (
        sections,
        ("unique_ricci_field", "bilinear_ricci", "unique_scalar_value", "scalar_pointwise", "unique_scalar_field"),
        "2b286d706144b6dd2ac0cd990b00f5809d21aeb1ac80bc5211e769d8d76035d8",
    ),
    "Lorentz": (
        lorentz,
        ("reflection_lower", "reflection_involutive", "reflection_perfect", "lorentz_standard_frame", "minkowski_metric", "lorentz_from_four"),
        "9bb6aca96dd3dc68e06fe2cf45c2ab51f614dccf521c2754a8563d11d9e0e35f",
    ),
    "Four": (
        four,
        ("four_kronecker", "four_reconstruction", "four_standard", "coordinate_system", "standard_basis", "frame_from_four"),
        "740b32069627015b047b033e0e42a4e97f439a475065c19449bdbda650ba8897",
    ),
    "MetricField": (
        metric_field,
        ("lc_parallel", "lc_compatible", "parallel_lc", "intrinsic_levi_civita", "metric_levi_civita"),
        "b680f2e35eeb0659b01f37a41f8d48712692fff82193d57b0add387a295c7c35",
    ),
    "Preservation": (
        preservation,
        ("preserve_pair", "basis_parallel", "extend_differential", "coordinate_parallel"),
        "c51e9072f32c93c2da987952dd017378ba8d2f60467a1e41980b529eb49eb8e5",
    ),
    "Gram": (
        gram,
        ("gram_bilinear", "gram_symmetric", "gram_entry", "gram_dual", "gram_dual_unique", "gram_scalar", "gram_scalar_coordinates"),
        "f878679b5ef0fda2d948c591f0c9065c4b0719c3017f658bff7eee7d3075d8a4",
    ),
    "Compatibility": (
        compatibility,
        ("compatible_parallel", "parallel_compatible"),
        "7ab8f0729293c4aa21e5d4b218308e3728ff78e4b582eff8e9def8a153d91963",
    ),
    "Equation": (
        equation,
        ("variable_source", "constant_source", "conserved_source"),
        "d89e494cacece00d96da79b1a15a83822e0fa9f4a518f490a49ad7427ee926fb",
    ),
    "Conservation": (
        conservation,
        ("variable_coupling", "field_balance", "energy_momentum", "conservation_of_regular", "stationary_from_conservation", "regular_nilpotent"),
        "6c9cb85a9c9324b7248939dd2e79c4969b53fe4b530ec52fba2fc2263c8907c6",
    ),
    "Einstein": (
        einstein,
        ("divergence_offset", "divergence_einstein"),
        "a897273dba6bd89253e870235d8e589155cbb68465a5016310656b9fd4ee17a6",
    ),
    "Stress": (
        stress,
        ("covariant_pair_exists", "linear_scalar_jet", "covariant_product", "divergence_product"),
        "794c1525fa6f16de2f5c42eb6621094c09aaecb01db229112406e68008d90ea8",
    ),
    "Balance": (
        balance,
        ("trilinear_field", "unique_covariant_ricci", "contracted_field"),
        "d9ded5f896f17ff5a73c11508d730ee0144cbb480134dc304fcc0c29fcf261ef",
    ),
    "TraceField": (
        trace_field,
        ("ricci_jet_exists", "ricci_jet_is_trace", "differentiate_scalar", "scalar_from_divergence"),
        "e81775fa2ab0cce71b21c6c5fb9eca3a9b3632108cd61a472a99b2b17eae858e",
    ),
    "Rates": (
        rates,
        ("ricci_variation", "scalar_dual_frame", "scalar_variation"),
        "31698d0a42625c17555791cd566e02defe489a8f4448b4ea6f610b2aa2b4dc1c",
    ),
    "Moving": (
        moving,
        ("frame_transport", "dual_transport", "edge_change", "edge_lift", "trace_variation"),
        "a2d639daa4d182c21c67086d17820ffdaa995f739b9f212bd63cedc79d62028b",
    ),
    "Contracted": (
        contracted,
        ("contracted_bianchi", "contracted_pair", "count_twice"),
        "b7cee2701c6a60aace2dcdd3b0c6d6193c4a5f0b27ea7b511b7943f3cdee61db",
    ),
    "Adjoint": (
        adjoint,
        ("edge_isometry", "transported_derivative", "first_order_skew", "derivative_skew_adjoint"),
        "0ec93a942e67a9019d62b45ebecd16a16894f04d89104b6deeb6bad6bdf2689e",
    ),
    "Carried": (
        carried,
        ("carried_curvature",),
        "a51a2d051a0b6ba59c06825e666cf3d2c26415f7f76a45da19fbae51f1f2ef79",
    ),
    "Parallel": (
        parallel,
        ("outward_linear", "inward_linear", "outward_inward", "inward_outward"),
        "27bacc450459919817ff06b1ceff29a3a74f8de01f73cba7c79b845002edfe33",
    ),
    "Holonomy": (
        holonomy,
        ("skew_from_square", "isometries_agree", "route_displacement", "curvature_skew_adjoint"),
        "1e74e607766f7fed39d646f13e3fe960c668c26f5a692e778edb833ddec55ba2",
    ),
    "Identities": (
        identities,
        ("unique_curvature_field", "unique_covariant_field", "chart_second_bianchi"),
        "b299269c54c96b27f821addf7aa729bf0fbf63f9f5aed212730e46493e78ab63",
    ),
    "Variation": (
        variation,
        ("connection_derivative_exists", "connection_derivative_unique", "tensor_derivative_exists", "tensor_derivative_unique", "hessian_symmetric", "curvature_coefficients", "curvature_derivative"),
        "27826c4969cc2bb6ce790f05d9311e43f93e0d301d9fe653bba98c8a50842a69",
    ),
    "Second": (
        second,
        ("second_bianchi", "covariant_skew"),
        "07d02904d4c91cafbae382b671b057833df099405f78a9d77aadefd729efe4eb",
    ),
    "Bianchi": (
        bianchi,
        ("curvature_skew", "first_bianchi", "chart_first_bianchi"),
        "6029cb06d5450638b45cabcc13d57eee761828e0bdce0afe437f33b26b1d1243",
    ),
    "Chart": (
        chart,
        ("levi_civita_field", "field_linearity", "field_torsion"),
        "be46d53a7caaa49aabf981967f7738f3570f9a2f9af00fd7ce6a00596548e81f",
    ),
    "Levi": (
        levi,
        ("lc_from_paths", "lc_torsion_free"),
        "8b507e41376e300f542793d425b2ecf2315b38c74f532d101ed4ff5a62e5e93d",
    ),
    "Extension": (
        extension,
        ("unique_extension", "bilinear_determined"),
        "af3b834b7edf5a1ece84439b93328a2467a3b6ceb73c27621e1ec55aa6126a08",
    ),
    "Ricci": (
        ricci,
        ("ricci_bilinear", "both_contractions"),
        "615ace81e96b51ecbe4698cc1d02b1b2de6b4b5f54de5cfa8a8e55c9781b2196",
    ),
    "Observed": (
        observed,
        ("transport_tensor", "chart_curvature"),
        "639cd9f2426e74cfb51c4cc905d896965e1e9b8e534a5a79850480036ad46d7a",
    ),
    "Tensor": (
        tensorial,
        ("computed_tensor",),
        "e3b6fc0f7fd8d6148ae12eaf3aed4a322decc729ef35ba87fda5d6496bea1ca2",
    ),
    "Connection": (
        connection,
        ("field_based", "field_bilinear", "field_joint", "base_bilinear", "rate_trilinear"),
        "8ace05d0b48e65969997a89062e54a7c12545c883b27f729e4c8280e6d4940b4",
    ),
    "Partial": (
        partial,
        ("coordinate_operator", "partial_linear", "partial_sum", "partial_product", "partial_commutes"),
        "27606a723727076d7c694aa4f146408d1991f403546939b79da881a7a44299e7",
    ),
    "Differential": (
        differential,
        ("linear_differential", "diagonal_sum", "unique_differential"),
        "faa4bea067e4481d7551ad825f01d94c592e41935dda4ea2726eadb93c6581df",
    ),
    "Directions": (
        directions,
        ("connection_jet", "rate_torsion_free", "curvature_from_paths"),
        "4fe7833b69ce035113be3e79236a6ca5b731e8167ee3dfa40405daa8c52d3546",
    ),
    "Contraction": (
        contraction,
        ("unique_ricci", "unique_scalar", "ricci_components", "scalar_components"),
        "82c7ebf3356d737d29480f2cd9c10593a32a20551220708afa3f423d353b848d",
    ),
    "Trace": (
        trace,
        ("trace_in_four", "traced", "trace_in_frame", "sum_scale"),
        "eb276c241eebf9252c3ed72ecdd3e9f5740069955c306ba85bb1b0f525b5f69f",
    ),
    "Transport": (
        transport,
        ("square_transport", "unique_curvature", "freeze_square"),
        "6d96ac156a38103ca069f21d4f91ca3a03b92d1fe65d02a1ca0741768bd37926",
    ),
    "Metric": (
        jets,
        ("levi_civita_from_paths", "spacetime_separates", "christoffel_law", "koszul_forced"),
        "d5b09593480c7364e2f10a206e2de7b31a190135aa6ebd69b17c6885fb560fa7",
    ),
}


# Extra readouts consume the exact implication exported by a book.
SPECIALIZATIONS = {
    "Spacetime": ("SpacetimeSyntax", "perfect_chart", "Four.perfectChart",
                  "Four.realize (chart_from_four Four.I)"),
    "Vacuum": ("VacuumSyntax", "flat_vacuum", "Four.hasVacuum",
               "Four.realize (vacuum_from_four Four.I)"),
    "Lorentz": ("LorentzSyntax", "lorentz_metric", "Four.hasLorentz",
                "Four.realize (lorentz_from_four Four.I)"),
    "Four": ("Four", "standard_frame", "Four.hasSystem",
             "Four.system (frame_from_four Four.I)"),
}


def checked(name):
    author, targets, digest = BOOKS[name]
    theory = th.Theory(author.signature())
    bundle = link.plan(theory, author.book(), targets)
    if bundle.digest() != digest:
        raise ValueError(f"{name} hash mismatch: {bundle.digest()}")
    return bundle


def bridge(name, bundle):
    module = name + "Book"

    def input_proof(key):
        if key in ("describe", "two_halves"):
            return f"({key}_valid I)"
        if key.startswith("describe_"):
            row = next(step for step in bundle.steps if key in step.inputs)
            premise = wire.decode(row.data).premises[row.inputs.index(key)]
            hints = wire.matching_descriptions([premise])
            if len(hints) != 1:
                raise ValueError("not a unique-description instance " + key)
            x, y = hints[0]
            return f"(description_valid {wire.lean_ty(x)} {wire.lean_ty(y)} (ops I))"
        return "Scalar." + NAMES.get(key, key) + "_valid"

    laws = "\n".join(f"    refine Satisfies.cons ?_ {input_proof(k)}" for k in bundle.axioms)
    goals = "\n".join(f"""
theorem {k} : Koszul.Law I {module}.goal_{k} :=
  {module}.interpreted_{k} (inputs I)

#print axioms {k}""" for k in bundle.targets)
    header = ""
    if name in SPECIALIZATIONS:
        support, theorem, formula, proof = SPECIALIZATIONS[name]
        header = f"import gravity.{support}\n"
        goals += f"""
theorem {theorem} : Koszul.Law Four.I {formula} :=
  {proof}

#print axioms {theorem}
"""
    return f"""import gravity.Koszul
{header}import {module}

namespace ToposProof.Gravity.{name}Replay
open Base Model Koszul
noncomputable section
variable (I : Sheaf)
set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

def inputs : (model I).TheoryModel {module}.laws where
  ops := ops I
  laws := by
{laws}
    intro _ h
    cases h
{goals}
end
end ToposProof.Gravity.{name}Replay
"""


def replay(tmp, paths, names, *, packed=False, budget=48000, share=False, consumers=None):
    if packed:
        from backend.graph import build
        build(tmp)
    previous = []
    for name in names:
        bundle = checked(name)
        print(name, bundle.digest(), len(bundle.steps), "packets",
              sum(len(s.data) for s in bundle.steps), "bytes", bundle.axioms, flush=True)
        module = name + "Book"
        files = link.modules(bundle, module, packed=packed, budget=budget, predecessors=previous)
        if share:
            index = link.packet_sources(previous, module)
            reused = [s for s in bundle.steps if s.data in index]
            print("Shared", len(reused), "packets", sum(len(s.data) for s in reused),
                  "bytes", flush=True)
        for index, (part, src) in enumerate(files, 1):
            print(f"{part} ({index}/{len(files)})", flush=True)
            generic = run(tmp, part, src, save=True)
        smooth = run(tmp, name + "Smooth", bridge(name, bundle), paths)
        for goal in bundle.targets:
            if (f"{module}.interpreted_{goal}" not in generic or
                    f"ToposProof.Gravity.{name}Replay.{goal}" not in smooth):
                raise ValueError("missing audit " + goal)
            print("PASS", goal, flush=True)
        if name in SPECIALIZATIONS:
            extra = SPECIALIZATIONS[name][1]
            if f"ToposProof.Gravity.{name}Replay.{extra}" not in smooth:
                raise ValueError("missing concrete audit " + extra)
            print("PASS", extra, flush=True)
        if consumers is not None:
            consumers[name](tmp, paths)
        if share:
            previous.append((module, bundle))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("books", nargs="*", help=", ".join(BOOKS))
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--packed", action="store_true", help="share typed constructor graphs")
    parser.add_argument("--share", action="store_true",
                        help="import identical witnesses already checked in this packed run")
    parser.add_argument("--module-bytes", type=int, default=48000,
                        help="group whole packets by wire bytes per Lean module (0 for one file)")
    args = parser.parse_args()
    if set(args.books) - BOOKS.keys():
        parser.error("unknown book")
    if args.share and not args.packed:
        parser.error("--share requires --packed")
    if args.share and len(set(args.books)) != len(args.books):
        parser.error("each book can only be built once per run")
    if args.module_bytes < 0:
        parser.error("negative module size")
    with tempfile.TemporaryDirectory(prefix="toposproof-geometry-") as dest:
        tmp = Path(dest)
        verify(TRACKS, tmp, args.jobs)
        replay(tmp, dependency_paths(ROOT / ".lake/packages"), args.books or BOOKS,
               packed=args.packed, budget=args.module_bytes or None, share=args.share)


if __name__ == "__main__":
    main()
