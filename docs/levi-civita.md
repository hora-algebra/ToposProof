# The Levi-Civita law in a moving frame

[Coordinate construction](geometry.md) · [Source balance](bianchi.md) · [Model](smooth-model.md)

The coordinate construction determines a field $\Gamma_x$ from the values of a metric along the coordinate rays. The [balance theorem](bianchi.md) uses the condition that parallel transport preserves the pairing. The two characterizations agree in the internal logic.

Let $s$ be a linear sum on $V=R^J$ and let $e$ be a [standard frame](../developments/extension.py). This includes $e_i\cdot v=v_i$ and the resolution of linear forms by the $e_i$ and coordinate projections. The dot here uses $s$. Let $g_x$ be symmetric, with a symmetric inverse under matrix multiplication defined using $s$, at every point. Write

$$
B_x(v,w)=v\cdot(g_x w).
$$

[Gram](../developments/gram.py) proves bilinearity, symmetry and $B_x(e_i,e_j)=(g_x)_{ij}$. It gives a unique family $f_i$ with $B_x(f_i,v)=v_i=B_x(v,f_i)$. The proof uses the inverse locally, inside existential elimination. Equality on the basis determines equality of linear forms by the resolution law. In particular, if $A$ is bilinear, $B_x(v,Lw)=A(v,w)$ for all $v,w$ is equivalent to the coordinate relation $g_x Lw=(A(e_i,w))_i$. This identifies the two [scalar trace definitions](../developments/rates.py).

Put $y=x+dk$ and $P=1-d\Gamma_x(k,-)$. For a bilinear $B$, [Compatibility](../developments/compatibility.py) proves both implications between

$$
B_y(Pv,Pw)=B_x(v,w)
$$

and

$$
B_y(v,w)=B_x(v,w)+d\bigl(B_x(\Gamma_x(k,v),w)+B_x(v,\Gamma_x(k,w))\bigr).
$$

The terms with two copies of $d$ vanish. Terms already multiplied by $d$ can be evaluated at the initial point by KL. This calculation keeps the connection and the two evaluation points distinct.

The [coordinate law](../developments/chart.py) gives the expansion only on basis inputs. [Preservation](../developments/preservation.py) uses the directional derivative of the scalar function $x\mapsto B_x(v,w)$, proved linear by the diagonal argument in [Differential](../developments/differential.py). Applying the resolution successively in the three slots extends the equality to all directions and all vectors. The reverse construction evaluates the expansion on the three basis inputs to obtain the required jet.

[MetricField](../developments/metric_field.py) proves that a field satisfies the coordinate law if and only if it is bilinear at each point, symmetric in its two vector arguments and preserves $B$ along the infinitesimal edges. Its theorem `metric_levi_civita` gives existence and uniqueness of such a field. There is no summation interchange or signature assumption for this step. The proof works for a perfect metric in a fixed coordinate chart. Descent of fields across changes of charts is a separate comparison.

## Reproduction

At [38d83f9](https://github.com/hora-algebra/ToposProof/tree/38d83f9f4c2c0bdf770480396e3573f69411093e) use Lean 4.37.0-rc1 and the pinned manifest. Run

```sh
lake exe cache get
python3 -B -m unittest -q test_gram test_parallel
python3 -I -S -B gravity/geometry.py Compatibility Gram Preservation MetricField \
  --packed --share --module-bytes 34000 --jobs 1
```

| Book | Packets | Bytes | Targets |
|---|---:|---:|---:|
| Compatibility | 23 | 36,367 | 2 |
| Gram | 17 | 90,688 | 7 |
| Preservation | 54 | 156,509 | 4 |
| MetricField | 129 | 739,763 | 5 |

[Sharing](link.md#sharing-witnesses-across-books) checks identical bytes against previously compiled witnesses. Counts overlap. The [tests](../test_gram.py) include collisions between names of free parameters and the bound coordinate variables. This exposed capture in earlier source constructors. Fresh binders now preserve the parameters.

At that revision the linked checks passed for all 18 targets in arbitrary models and in the smooth interpretation. The last book reuses 66 packets totalling 212,404 bytes. The fresh build audited 181 modules, 5,344 declarations including 1,761 public theorems and nine compiler tag readers. The unused additional axiom and unsafe declaration were rejected. The host audit reported only `propext`, `Classical.choice` and `Quot.sound`. As for the [earlier links](link.md), the Lean kernel and the compiled dependencies are trusted.

The `Gram` plan needs distributivity, associativity and commutativity of multiplication. The full `MetricField` plan uses the eight ring laws, square-zero, coverage, KL, `two_halves` and the unique-description instances for the slope and the connection field. Both instances are [proved in every elementary topos](../metatheory/Description.lean). The concrete interpretation of these axioms does not by itself establish the frame or the existence of metrics.
