# Additive IsoMix and the empty table

Work on object generators alone, with finite coproducts preserved by
tensor, and write I for the tensor unit, D for negation, and T for D 0.
The chosen IsoMix isomorphism identifies D I with I. In particular a
command can be tensored alongside an arbitrary result. Write ∥ for
this operation, suppressing the unitors and the shuffle of inputs.

For the Haskell implementation see [intrinsic IsoMix arrows](#intrinsic-isomix-arrows).

## What survives from Dialogue

The expansion in [Additives](Additives.md) is unchanged. For example

    K(X ⊗ (A+B), D C) ≅ K(X ⊗ A, D C) × K(X ⊗ B, D C).

This uses Dialogue and coproducts alone. With distributivity we can
also split inputs to arbitrary results. In the table model of that
note the chosen maps between D I and I lift componentwise since both
objects have one row. The same restriction argument therefore works
with IsoMix. This does not imply that tensor preserves coproducts in
every IsoMix category.

Share the enumeration of exposed rows, output tags, partitions and
selection of a row on application. Inside one row, try the grammar

    result   = output tag, ordered values, multiset of calls
    value    = atomic wire | box with one family of calls per argument row
    call     = input consumer applied to a tag and ordered values

A box owns a fixed block of captures. Each entry consumes that block
and the ports of its own argument row. No port is shared between
siblings. Retain the block even when the box has no entries. For this
description one can retain D I as a port, expanding its identity as
a one-entry box with an empty argument, or transport through the
chosen isomorphism as in [multiplicative IsoMix](IsoMixComposition.md).
In particular D (I+I) has **two** entries with empty arguments.

## The common factor law

For p : P → I and a box b : X → D A with entries bᵢ on X ⊗ Aᵢ,

    p ∥ box [bᵢ] = box [p ∥ bᵢ].

Both sides have source P ⊗ X. Uncurry and restrict to each argument
row. Naturality in the captured context gives the same map on each
restriction, so the bijection above proves equality. This equation
also holds inside an argument of a call, since p can pass through
application by tensor interchange and the unitors. Copies across
alternatives consume the same block in mutually exclusive rows.

For **nonempty tables throughout**, this equation alone has a simple
canonical orientation on cut-free expressions. Normalise children
first. Compare calls using the same capture names and locally bound
indices. Extract the multiset intersection of all entries, excluding
calls mentioning any argument port. Move it to the containing scope.
A singleton table gives exactly multiplicative extrusion.

Here is the uniqueness argument for this equation modulo permutation
and renaming. Each extraction decreases total call depth and never
increases the number of occurrences. Inserting a disjoint family P
into all entries adds P to their intersection, including multiplicity.
It leaves the residual entries unchanged. The same holds after
normalising inside P, since the free names of P avoid all local
binders. Thus the bottom-up answer is invariant under either direction
of the equation at any depth. Every expression reaches that answer.
This establishes uniqueness for factoring, leaving compatibility with
substitution as a separate question.

## Application and factoring for binary sums

Here is a joint normalisation argument for the structural fragment
with **binary** coproducts preserved by tensor and **no 0**. It uses
the grammar above with unit blocks reduced. Reduce D A to I only
when A has one row with no ports. This is transport along an
isomorphism, recursively using the tensor unitors and D I ≅ I.
In particular a row without ports is allowed. A table without rows
is excluded.

Use the [row substitution](Additives.md#selecting-an-entry) convention.
An input to a consumer specifies a row tag and a tuple for that row.
Allow a box temporarily as the head of a call. A family is a multiset,
with no syntactic node for concatenation or for the empty family.
Work modulo permutations of that multiset and renaming of bound ports.
Each free port belongs to one component of the result. A captured
port belongs to one component **in each entry** of the capturing box.

There are two reductions, allowed in all subexpressions.

* Apply a box to a tagged tuple by replacing the call with the selected
  family, substituting the tuple for its formal ports without capture.
* Extract one identical call from every entry of a box when it is
  independent of the bound ports. Place it in the immediately enclosing
  family, beside the parent call if the box occurs in a head or payload.
  The box loses the captures of the extracted call.

The first is evaluation after currying and restriction to an injection.
The second is the common factor law above. Both preserve the free
context. A supplied result's own pending calls are placed once at the
outer scope, including when its value tuple is empty.

### Termination

Give wires and head variables weight 1. Write W for the sum of the
weights of the members of a family. Tags are fixed labels on calls
and tuples. Set

    w(call(h,i,vs)) = 1 + w(h) + Σᵥ w(v)
    w(box [Pᵢ])     = 1 + maxᵢ W(Pᵢ).

Use the multiset of the weights of **all** call, box and variable
occurrences, including every alternative. Do not count the family
itself as a node.

For substitution of values σ on ports U, the increase of weight is
at most Σᵤ∈U (w(σu) − 1). Disjoint children split this budget. Each
alternative can use the whole budget, so their maximum satisfies
the same bound. Thus the sum of the replacement family's weights
is strictly less than the weight of the applied call. Every new
node is smaller than the removed root. Ancestors never gain weight,
even if the redex occurs in a smaller alternative.

Extracting c decreases the box weight by exactly w(c), since every
entry loses c. This pays for the copy put beside the containing
expression. No ancestor gains weight, one copy of c can be retained
unchanged, and the others disappear. The box itself strictly
decreases even for a singleton table. Hence both rules decrease the
well-founded multiset order.

### Local confluence

Two applications commute by the residual argument in
[Additives](Additives.md#confluence-and-the-substitution-algorithm).
An unselected entry disappears, substitution commutes in the selected
entry, and a reduction inside a supplied value is repeated in every
surviving copy. Two extractions join by the bottom-up intersection
argument above, treating temporary box heads just like arguments.

For a mixed peak, disjoint steps commute. The nested cases are as
follows.

1. An application inside the common call can be performed identically
   in every copy. If the common call itself contracts, extract each
   member of the resulting family, possibly none. If only a subterm
   contracts, extract the updated common call. No bound port has
   been introduced. Applications elsewhere in the entries leave the
   common copies alone.
2. When applying the very box being factored, the selected entry has
   exactly one copy of the chosen factor. Its arguments do not mention
   the formal ports. Applying first therefore already puts that copy
   in the enclosing family.
3. An extraction wholly within an entry of the applied box is either
   discarded or retained by selection. In the retained case all
   copies of the factor undergo the same substitution, with the
   crossed binder fresh. They can still be extracted before any
   newly exposed applications are reduced.
4. An extraction inside a supplied value is repeated in every
   residual copy of the value. If it moved a call out of the supplied
   value altogether, the application-first route must also bring
   those copies to the application site. Follow the use of the
   corresponding formal port. At a linear partition it lies in one
   child. At a capturing box it lies in every entry. By induction
   each entry can therefore expose the same copied call, independent
   of the fresh local ports. Extract it once. At the application
   site exactly one copy remains, as on the extraction-first route.

The last step is where nonemptiness matters. It also explains why
duplicating an effect at the outer scope would be wrong. Termination
and local confluence give a unique normal result. Substitution of
values preserves the equations by freshening and simultaneous
substitution. Replacing a supplied result by a factored one is safe
by the same port-use induction as in case 4. Thus intermediate
normalisation can be postponed.

### From cells to arrows

Compose tables by selecting the second row using the first result's
tag, substituting its values and adjoining its pending calls once.
Raw substitutions compose by induction through the tuples and
entries, and pending families combine by multiset union. The preceding
compatibility gives associativity after normalisation.

Expand identity on an atom as its wire. On a consumer k use the box
whose entry i calls k with tag i and the expanded ports of row i.
At a tensor expand both parts, and at a sum retain the chosen tag.
Induction on types gives both unit equations. As a head the expansion
forwards the selected tag and expanded arguments. As an argument it
rebuilds each entry of the supplied box. Pending calls inserted into
all entries factor back out once. With several portless entries the
distinct tags on k prevent spurious extraction.

Tensor concatenates disjoint results and pairs the row choices.
Interchange is disjoint substitution and commutativity of the pending
families. The structural maps reindex ports. Copairing concatenates
tables and the binary distributivities permute their indices. Currying
groups the entries indexed by the final argument into one box and
factors it. Evaluation selects an entry. The common factor law and
identity expansion show that these operations are inverse, including
pending calls. At a unit argument this is exactly removal of the
unit port, giving the unit law and the chosen mix isomorphism.

Read back by copairing input rows using binary distributivity,
inserting the output tags, tensoring disjoint components, interpreting
calls by evaluation and boxes by currying their tables. Induction on
a normal cell recovers it under this interpretation into the table
category. Conversely the two reductions and row expansion preserve
interpretation, so readback of a normalised structural arrow agrees
with the original. This argument concerns the distributive theory.
For the weaker FREE signature with binary coproducts alone, use the
restriction comparison only at negative results, including I via mix.

### Executable experiment

[IsoMix.hs](IsoMix.hs) uses the same evaluator for both fragments.
Reflection enumerates a nonempty family of inputs and threads the
next slot separately through each tensor row. Quotation records tags
in prefix order at fixed types. For a consumer it runs the closure
once per argument row, extracts the multiset intersection independent
of the binder, then binds the remaining slots. Sorting is repeated
after binding because conversion to indices can change the order.
The multiplicative proof-net tests still inspect the single row.

To relate this evaluation to substitution, extend the
[quotation argument](IsoMixComposition.md#2-why-evaluation-may-bypass-quotation)
row by row. Relate a semantic sum to the same tag and related payload,
and quantify the consumer condition over every argument row. Reflection
of a consumer calls its port with the selected tag and quoted tuple.
Quoting a closure tests it on every reflected row. Reassembling the
entries reconstructs its box by the identity calculation above, with
any pending calls factored once. Injections preserve the relation by
tagging and copairing uses the corresponding branch hypothesis.
Composition uses substitution compatibility. These are the new cases
for structural arrows. Arbitrary Haskell closures are outside the claim.

The tests cover the standard category, monoidal, symmetry, Dialogue,
IsoMix and binary coproduct laws. The library's Distributive class also
requires an initial object, so both binary distributions are checked
directly on sample objects. Additional checks include FREE structural
factoring, unequal row widths, repeated bound slots, all 81 pairs of
bags with up to two copies each of p and q, and restriction of a
three-entry box exposing a previously unavailable common factor.
The named calls exercise multiplicities in the evaluator only.

## Why zero changes the problem

T is terminal since K(X,D 0) ≅ K(0,D X). Write !X : X → T. The
zero-entry instance of the same law reads

    p ∥ !X = !(P ⊗ X)                    for every p : P → I.

Hence a box with no entries can absorb a whole computation. In the
reverse direction one can expose **any** computation on **any**
subblock of its captures admitting a map to I. An arbitrary single
wire need not admit such a map. Nor does terminality say that
T ⊗ T is terminal.

### Generating arrows make equality depend on reachability

This observation concerns extending the signature beyond the current
object-only implementation. Let Q be a quiver of generating arrows
between atoms, with no equations. For atoms A and B put P = D B ⊗ A.
Consider the two structural arrows P → T ⊗ T

    l = (!P ⊗ !I) ∘ ρ⁻¹
    r = (!I ⊗ !P) ∘ λ⁻¹.

Neither expression mentions an edge. In free additive IsoMix on Q,

    l = r    iff    there is a directed path A → B in Q.

Include paths of length zero. Given a path f, the evaluation of
D B ⊗ B after id ⊗ f, followed by D I ≅ I, yields p : P → I.
By terminality !P = !I ∘ p. Naturality of the unitors and agreement
of the two unitors at I now give

    l = (!I ⊗ !I) ∘ ρ⁻¹_I ∘ p = r.

Conversely, suppose B is unreachable from A. Use the
[graded-set model](Additives.md#empty-tables-and-local-exhaustivity)
with answer I. It is IsoMix since [I,I] ≅ I. Interpret every vertex
reachable from A as T and every other vertex as I. Edges within each
class can be interpreted by identities, and edges from I to T by
termination. There are no edges from T to I by closure of reachability.
Then P is isomorphic to I ⊗ T. At grade one l sends the single token
to the left and r sends it to the right. Thus the equations cannot
identify them. The argument already works in the multiplicative
signature extended with an initial object.

The existing matching and different-colour tests in
[TypedMix.hs](TypedMix.hs) are the discrete-quiver cases. A normalizer
cannot in general restrict attention to edges encountered by folding
the two input terms. A bare Haskell quiver with equality on parallel
edges need not provide decidable reachability.

There is a second issue even for a finite graph. Looping paths can
give infinitely many payloads during reverse search at an empty box.
One possible reduction is to keep every path label occurring in the
two compared cut-free cells and one representative per reachable pair
of endpoint colours for all other labels. This needs a proof that
relabeling whole paths preserves every cut-free move and fixes the
two endpoints. It would be unsound to identify parallel paths in
general or to perform this compression before substitution.

### Visible intersection is insufficient

Here is a counterexample to visible intersection. Take

    B = I + I
    h : D (B ⊗ (T + I))
    k : D A,  x : A
    p = k(x) : I

Use L and R for the two tags of B. Make a box of type D B capturing
h, k and x. Its entries are

    L ↦ h(L, inl(!(k,x)))
    R ↦ h(R, inr(())) ∥ k(x).

The common visible family is empty. Expose k(x) from the terminal
in the first entry. The common factor law now gives

    k(x) ∥ box [ L ↦ h(L, inl(!()))
                , R ↦ h(R, inr(())) ].

All heads here are input ports. No opaque generators are needed.
The tag passed to h keeps the two calls of h different.

With a terminal in **both** entries and two pairs of inputs we can
even change the matching. Push k₁(x₁) ∥ k₂(x₂) into both entries and
absorb both calls into each terminal. Expose k₁(x₂) ∥ k₂(x₁) in both
and pull them out. This equality depends on the surrounding boxes.
It gives no equation between the two matchings in isolation.

There is an obstruction even without binary sums. Consider the arrow

    D A ⊗ A ⊗ A → T ⊗ T
    (k,x,y) ↦ (!(k,x,y), !()).

Transfer k(x) from the left terminal to the right, or transfer k(y).
This gives two equal representatives

    (!y, !(k,x))     and     (!x, !(k,y)).

Neither permits another left-to-right transfer in the atomic fragment.
So directing all transfers to one preferred terminal is insufficient.

## A finite decision procedure with zero

Keep the cut-free grammar and compute a connected component under
the common factor law in both directions. Work modulo renaming and
permutation. For a terminal, enumerate subblocks and their cut-free
commands when exposing a factor. For a nonempty box, push an outside
call into all entries or pull a common call out. Include moves inside
subexpressions. Choose the least member in a fixed structural order.

The search space at a fixed boundary is finite for this grammar.
Count formula nodes on the available ports and the requested outputs
along **one path** of a derivation. Selecting a summand or descending
a tensor removes a connective. Opening a box replaces D A by one row
of A. Building a call consumes a head D A and requests one row of A
as payload, again removing a connective. Partitioning the remaining
ports cannot increase the measure. Empty tables stop immediately.
Each choice has finite branching. Require every call to have a head,
so there is no rule inserting arbitrarily many empty families. This
argument would need revision for arbitrary named operations.

### Why the quotient respects substitution

Here is an informal proof for object generators alone. Keep D I as a
port, so even the unit isomorphism can be checked in the quotient.
Expand all tensor and sum boundaries into ordered rows. A cell from
one row to another consists of a typed value tuple and a family of
calls. Give each box an explicit capture set. The same set is used
linearly in each entry, together with the local argument ports. At
zero entries the set itself is the entire box. Let ≈ be connectivity
between **cut-free** cells generated by pushing a sibling call into
a box. The box can be an output or a value in another call's payload.
Include these moves inside entries. Pushing a family abbreviates
pushing its members one at a time.

First normalise applications alone, without any pushing. The weight
and residual proofs above still work with max ∅ = 0. An empty box
has weight 1 irrespective of its captures. Substitution replaces a
captured port by the support of the supplied value even when there
is no entry to visit. This update composes by union of disjoint
supports. In particular if a redex in a supplied value disappears
at an empty box, doing the reduction first gives the same capture
set because application preserves support. An empty box itself can
never be applied since there is no argument tag. Write H for this
unique application normalisation.

**Claim.** Substitute a result (v,P) for one port x in a cut-free
cell C, putting P at the root and computing H on C[v/x]. The
component of the answer depends only on the two input components.
Here v is a single value and P is a disjoint pending family.

Prove this simultaneously for changes on either side by induction
on the size of the type of x. Substituting a tuple of strictly
smaller ports is then available by successive substitutions, keeping
the other ports fixed and inserting any pending family once. This
agrees with simultaneous substitution by uniqueness of H and
freshening. At a fixed type descend through C to the use of x.
In a linear partition only one child owns it. In a capturing box
each entry uses it, or the empty box’s capture annotation records its
use. The following cases detail the descent.

* **Change the supplied result.** Outside a capturing box push P
  into it before descending. This puts a copy in every entry and
  gives the box the additional captures supp(P). For an empty box
  the resulting annotation uses exactly supp(v) ∪ supp(P), the same
  for both representatives. Otherwise use induction in every entry.
  A box in a payload admits the same push. At an atomic wire the
  assertion is immediate. At a head x select the entry of v given
  by the tag. A move within an entry of v survives in that entry
  or is discarded. A move among pending calls is unchanged. Pushing
  a pending call into v puts it in the selected entry, where it
  previously sat as a sibling of the application. In all cases the
  selected families with pending calls agree up to ≈ before supplying
  the arguments. These arguments have strictly smaller port types,
  so the outer induction applies.
* **Change the receiving cell.** A move strictly within a box entry
  follows by descent if x is captured there, and otherwise remains
  a move. For a push at the current scope write c for the moved call
  and b for the target box. If x belongs to c, first compute the
  family H(c[v/x]). It is independent of the fresh ports of b.
  Push that entire family into b. This is the same as substituting
  in every copy of c. At zero entries both routes add exactly the
  support of the family. If x is captured by b, substitution changes
  its entries and captures independently of c, hence the same push
  works. A disjoint use is unchanged except for one case. The head
  of the call **receiving** b as an argument may itself be x.
  Then application removes that call. The two payloads, with c
  outside or pushed into b, are related as supplied results for
  the corresponding formal port of the selected entry. Its type
  is strictly smaller than the type of x. Apply the first half of
  the outer induction there, including when that entry stores the
  argument in another empty box. The other formal substitutions
  preserve the relation by the same rank bound. These cases exhaust
  a single generating edge. A root family P from the substitution
  can be adjoined unchanged to both results.

At an atom there is no head case. This closes the induction. In the
tuple version a push from the pending family to a tuple component
can be checked by supplying that component with the moved call,
leaving the others fixed. Changes inside the pending family alone
are already edges at the root. Consequently replacing either operand
of composition by *any* representative is safe.

### Why these are exactly the equations

Form a category of tables with one output tag and one cell component
per source row. There is one empty table on a source with no rows.
Composition selects the intermediate row and uses the substitution
above. Associativity follows from the application-only substitution
calculation. Expand identity as before. In particular a port k of
type D 0 expands to the empty box capturing k. Substitution into this
box restores the captures of the supplied empty box. There is no
head case for k. Pending calls can always be pushed into the box.
This proves the additional identity case.

Tensor uses disjoint union of contexts and families and preserves
moves in each operand. Its coherence maps permute ports and rows.
Interchange is disjoint substitution. Coproduct concatenates rows,
including the empty list for 0. Binary distribution and absorption
are just the corresponding index bijections. These equations already
hold before taking components.

For a fixed source row X and argument rows Aᵢ, the key bijection is

    cells(X, D A)/≈  ≅  ∏ᵢ cells(X ⊗ Aᵢ, I)/≈ .

Send a box with pending family P to its entries with P adjoined to
each. A push into that box has identical images. A push inside an
entry or among pending calls induces componentwise moves. Conversely
put the chosen representatives in a box capturing all of X. Changing
one representative changes only that entry by moves. One composite
is literally identity. The other pushes P into the box. **The empty
product works too** since the reverse map makes the unique box
capturing X and the push absorbs P. Naturality in X follows by
substitution, with pending calls added to each restriction. At zero
both maps into the product are unique.

Evaluation implements the forward direction by applying a consumer
to the expanded identity tuple. At I this bijection identifies D I
with I. In particular a port k expands to the box with entry k(),
which is equivalent to k() beside the empty computation in a
one-entry box. This checks the inverse mix equation. Transport the
bijection along I ≅ D I to obtain Dialogue currying. At the unit
argument the two transports cancel, giving the required right
unitor. Thus the quotient is itself a distributive IsoMix model.

Finally interpret each representative by the row readback above,
using the unique map to D 0 for an empty box **on its recorded
captures**. This is well-defined by the common factor law.
Application is evaluation after currying on the selected row, hence
readback respects composition. The descriptions of tensor, tags,
evaluation and currying show that it preserves the generating
structure. Evaluating a readback in the quotient recovers the cell
by induction on its construction, using the bijection for boxes.
Reading back a structural expression evaluated in the quotient
recovers its original arrow by induction on the free syntax.
Consequently component equality is both sound and complete for
the structural distributive presentation. No orientation of the
empty-box equation or uniqueness of maximal visible factors is
needed. This is a mathematical argument, not a mechanised proof.

### Executable reference model

[ZeroMix.hs](ZeroMix.hs) implements the finite quotient on rows with
labelled atoms. The exhaustive oracle generates every cut-free cell at the given endpoints
and adds an undirected edge for each **inward** push. Reversing
those edges implements exposure without guessing a preferred matching.
Substitution is an independent traversal, with capture annotations
updated even in an empty table. This is a reference calculation on
expanded rows, not a new public FREE evaluator. Enumerating entire
hom-sets can become very expensive.

The checks use 14 boundaries, including higher-order consumers and
empty boxes inside alternatives. They check closure of the moves,
identities, all 7,884 composable pairs against their representatives,
and associativity on all composable triples in the sample. Another
check computes the uncurrying map on components for 98 combinations
of source row and argument table and checks that it is bijective.
For example with T = D 0 the following are component counts.

| Source | Target | Classes |
| --- | --- | ---: |
| A | T ⊗ T | 2 |
| D A ⊗ A ⊗ A | T ⊗ T | 4 |
| D A ⊗ D A ⊗ A ⊗ A | I | 2 |
| D A ⊗ D A ⊗ A ⊗ A | T | 1 |

[AdditiveIsoMix.hs](AdditiveIsoMix.hs) explores the exact moves for
the displayed atomic matchings and terminal partitions. The two
Booleans specify which rows have an inl terminal. The test with one
terminal checks non-reachability only in that restricted graph. These
are tests of the proposed equations, not a general equality oracle.

### Computing one component directly

[ZeroMix.hs](ZeroMix.hs) also implements a search from a single
well-typed cut-free cell at fixed row boundaries. The old quotient
is now the small-example oracle. No other input rows or output tags
need to be considered since every move preserves them.

The forward neighbours are the original pushes. To generate reverse
neighbours, visit each box at the current scope, including boxes in
call arguments, then recurse inside each entry. Recover the argument
types from the head and the selected row. Extend the context with
the local ports of that entry and keep precisely the box's captures.

* At a **nonempty box**, try each call in its first entry. It must
  occur in every other entry and admit removal of the local binder.
  Use partial renaming for this test. Any reference to a local port
  fails, even a reference appearing only in the capture annotation
  of a nested empty box. Remove one copy per entry.
* At an **empty box**, choose one of its captured consumers and a
  row of that consumer. Construct a payload using any subset of the
  remaining captures. An atomic argument chooses a matching wire.
  A higher-order argument chooses a subblock and builds one box on
  it using the finite subformula enumeration. Unused captures stay
  in the original empty box. There is no need to guess a family of
  calls, since a single push moved only one call.

In both cases remove the exposed call's support from the capture
annotation and put the call beside the result or containing call.
Pushing it back reconstructs the original cell. Conversely, after any
push the moved call is either visible in every entry with no local
dependencies, or its entire support is recorded in the empty box.
In the latter case the old head, tag and payload occur among the
choices above by induction on payload construction. Thus these are
exactly the inverse edges. Applying the same argument under binders
covers moves at arbitrary depth.

The lazy traversal `component` emits each vertex on first visit.
Finiteness at fixed boundaries implies termination. Since the traversal
follows precisely the two directions of every generating edge, its
output is exactly the desired class. This traversal is retained as a
reference. The tests compare incoming edges and whole components at
every cell of the 14 × 14 boundary pairs and ten additional pairs.
The current `representative` takes the least **factored** member, and
`equivalent` stops at the first occurrence of its factored target.

For a concrete size comparison, consider

    D A ⊗ A ⊗ Aⁿ → T ⊗ T ⊗ Aⁿ

with the final n wires passed straight through and the first pair
captured by the left terminal. Its component has three cells. The
pair can belong to either terminal or form a visible call. None of
the moves changes an output wire. In contrast, the whole boundary
admits (n+1)! ordered choices of output wires. For each there are
four assignments of the two remaining ports to terminals and one
visible call, hence 5(n+1)! cells **before** quotienting.

| Passed wires | All cut-free cells | Cells visited |
| ---: | ---: | ---: |
| 4 | 600 (enumerated) | 3 |
| 10 | 199,584,000 (by counting) | 3 |

This counts vertices, not elapsed time. The ten-wire case was
computed with no whole-boundary enumeration. Costs can still be high
when exposing higher-order calls from empty boxes or when a single
component already fills the boundary, as happens at a terminal result.

There is a related search problem for units in classical linear logic
in [Heijltjes and Houston](https://arxiv.org/abs/1510.06178). Their
complexity result is for a different theory and gives no complexity
bound here.

## Searching only at empty boxes

The intrinsic category now uses a smaller graph. Call a push into
a nonempty box **ordinary**. Call a push into an empty box
**absorption**, and its inverse **exposure**. A box with one entry
whose argument is I is nonempty. Only the number of entries matters.

First compute F by normalising all ordinary movements. Work from
the leaves up, leaving empty boxes and their capture sets intact.
At every nonempty box pull out the calls common to all entries
which use no local ports. A local port captured in a nested empty
box still counts as a use. Sort the residual families. This is the
same intersection proof as above, with empty boxes treated as
opaque values. Each expression is ordinarily equivalent to its F,
and an ordinary move preserves F.

There is an immediate fast path. Without an empty box, no first
absorption or exposure is possible. Ordinary moves can copy a call
but cannot introduce an empty box from nowhere or remove its last
occurrence. Absorption and exposure themselves retain their target
empty box. Consequently two cells without empty boxes are equal
exactly when their F results agree. If only one contains an empty
box, they differ. This is a test of the actual cells. It works even
when zero occurs in the type of an unselected alternative.

### Restoring calls along a path

Considering only empty boxes with their *visible* sibling calls in F
would miss moves. For example, an outer call p may be pushed into a
two-entry box and absorbed by a terminal in just the left entry.
The right entry must still contain p. Pulling out common calls before
looking for absorptions hides this possibility.

To generate a neighbour, choose a path of boxes. On entering a
nonempty box temporarily push **all** sibling calls into all of its
entries. If the box is a payload, exclude its own enclosing call.
Continue down just one entry. At an empty box absorb one sibling or
expose one possible call. Reassemble the expression and apply F
again. Only these factored endpoints enter the visited set. Intermediate
placements are temporary, and the algorithm never chooses subsets
of siblings to push on the way down. Every descent goes to a proper
argument subformula or consumes a surrounding head. Equivalently,
along the selected path the number of box occurrences in the current
cell decreases, since only one copy of each sibling continues there.

### Why these edges suffice

Every generated edge is a sequence of ordinary pushes, one empty-box
move and ordinary extractions. For the converse consider an absorption
of a raw call c. First factor c internally. This gives a family of
already factored calls with the same combined support. Absorbing them
one by one gives precisely the old empty-box annotation. Exposure
reverses this argument. It therefore suffices to simulate either
direction for a single already factored call.

Induct on the number of enclosing nonempty boxes above the move.
At depth zero F leaves the target empty box untouched. The factored
call is available beside it on the exposed side, and the enumeration
of hidden calls includes that call on the absorbed side. Factoring
unrelated values just adds the same independent siblings.

For the induction step choose the immediately enclosing box at the
current scope on the path to the move. Factor its entries. If their
common family is P, F has removed P from each entry and placed it
beside the box or its enclosing call. Pushing all siblings back in
restores each factored entry exactly, plus the same additional family
Q from outside the box. Q includes factors from other arguments of
the enclosing call, but never the enclosing call itself. This
description holds on both sides even when P differs between them.
Q is unchanged because the original move was inside the chosen
entry. Apply the induction hypothesis to that entry with Q adjoined.
All other entries agree. Factoring on return therefore gives the
required endpoint, since inserting Q throughout was an ordinary
move. This proves reachability in both directions. No assumption
that a chosen factorisation of a terminal is unique is needed.

### Checks and costs

For every starting cell on 206 sample boundary pairs, the tests
compare the reduced component with the image under F of the entire
exhaustive component. They also check idempotence, membership in
the original class and the new least representative. A nested test
changes only one of four leaves, under two successive two-entry
boxes, and checks return by exposure.

With n independent calls and two one-entry output boxes there are
3ⁿ ordinary placements. The test enumerates 243 for n = 5, all
represented by one factored state. It also compares two placements
at n = 20 directly. No graph traversal is required in either case.

The remaining costs include expanding rows, comparing nested calls
during intersection, and, for cells with empty boxes, enumerating
paths, possible hidden payloads and distinct factored states. Multiple
paths can yield the same neighbour. The algorithm removes ordinary
placements from the visited set, but does not establish a polynomial
bound on neighbour generation or equality.

## Intrinsic IsoMix arrows

[TypedMix.hs](TypedMix.hs) implements both the multiplicative and
full additive fragments in a single test category. A structural FREE
arrow over symbols can be interpreted by `normalize`, which is just
`retract` at the chosen object interpretation. For example these two
expressions produce arrows of the same type in the experiment.

    normalize @Multiplicative (dualityCounit @(Syntax Multiplicative) @M)
    normalize @Additive       (dualityCounit @(Syntax Additive) @A)

Here M and A embed the same symbol in their respective signatures.
Multiplicative inputs have exactly one row. No additive tags or empty
tables can arise in any subformula on those boundaries, so no extra
moves become possible. The full signature includes finite coproducts,
tensor distributivity and absorption. Binary sums alone are a useful
intermediate argument above. There is no separate target for them.

### What the types enforce

The shared [value grammar](Rows.hs) has a parameter for the body of
an entry. The existing Dialogue category uses `Call sig`. IsoMix uses
`Result Unit`. With object constraints omitted, the new part is

    type V = Value (Result Unit) NoName

    data Call x where
      Call :: Split x (Dual a) r -> V r a -> Call x

    data Result a x where
      Done :: V x a -> Result a x
      Run  :: Split x l r -> Call l -> Result a r -> Result a x

    data NF a b where
      NF :: (forall x. Ob x => Row a x -> Result b x) -> NF (Fm a) (Fm b)

A call must address a consumer of the payload's type. Its split assigns
every input to that consumer or to its argument. Each Run removes the
inputs of one such call and leaves the rest to the continuation. Done
returns a value on exactly the remaining context. In particular a unit
result with no calls can only use a context with no ports. A box still
has an outer split when its argument has zero rows. The caller cannot
infer its captures by looking at a first entry that may not exist.

Row selection, identity expansion, value substitution and reindexing
are shared with Dialogue. On composition, `bind` retains pending calls
once, then selects the receiving row using the returned value. When a
head becomes a box, `apply` substitutes into the selected entry and
`append` reconnects its calls to the remaining computation. The
partition witnesses carry the context through this operation. No
conversion to a graph is involved in composition.

### What equality does

These are **cut-free representatives**. Run order and the placement
of independent calls are not canonical. NF hides its constructor.
Equality compares the output tags and factors ordinary scopes per
input row. It uses [the reduced search](#searching-only-at-empty-boxes)
only when needed. It retains the symbol of each atomic port. For instance
D X ⊗ X can move together between two terminal outputs, whereas
D X ⊗ Y cannot do so when X and Y are distinct atoms. Treating every
atom as the same colour in the search would give a false equality.

The search works on erased cells. No conversion from an erased cell
back into a typed arrow is needed. Diagnostic printing also uses the
erased representation and can display different representatives of
the same arrow. The typed category has tests for the category,
monoidal, symmetry, Dialogue, IsoMix, initial, terminal, binary
coproduct and Distributive laws. The [NORM prototype](../Duploid.md#structural-normal-forms-and-free)
wraps this implementation and reconstructs FREE representatives.
