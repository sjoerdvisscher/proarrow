# Additives at the command boundary

Let K be a symmetric monoidal dialogue category, write D for its
negation and R = D I for its pole. Assume finite coproducts + and 0.
We make no assumption about tensor preserving them.

The main result below is an informal argument about two **free**
presentations. Adding distributivity preserves and reflects equality
of arrows into D C and supplies no new arrows there, up to equality.
This covers every hom of the induced duploid. The corresponding claim
for arbitrary value results is false.

## Which case analyses are invertible?

With X as the rest of the context, symmetry and linDist give

    K(X ⊗ (A+B), D C)
      ≅ K(A+B, D(X ⊗ C))
      ≅ K(A, D(X ⊗ C)) × K(B, D(X ⊗ C))
      ≅ K(X ⊗ A, D C) × K(X ⊗ B, D C).

The forward map restricts along the two injections tensored with X.
This follows from naturality of transposition in the argument outside
the binder. The inverse moves X into the answer, copairs, then moves
X back. [Additives.hs](Additives.hs) implements this as caseDual.
Replacing A+B by 0 gives the singleton K(0,D(X ⊗ C)), hence absurdDual.
Taking C = I gives both rules for commands.

There is also a product in K itself. For every X,

    K(X, D(A+B)) ≅ K(A+B, D X)
                 ≅ K(X, D A) × K(X, D B).

Its projections are D applied to the two injections. Similarly D 0 is
terminal. This gives products of negated objects. Independently, the
negative category K opposite has all finite products from K's coproducts.

[Additives.hs](Additives.hs) implements the pairing as

    pairDual f g = transpose (transpose f ||| transpose g)

Transposing either projection equation gives the corresponding
coproduct injection equation. Conversely those two restrictions
determine the copairing uniquely, and transposition is a bijection.
[Norm.hs](Norm.hs) checks both projections of a swap, pairing the
projections back to identity, and readback in both additive signatures.

### Can we derive a product for arbitrary objects?

The tempting D(D A + D B) represents the product of D D A and D D B.
Even IsoMix does not supply the missing projections to A and B.
In finite sets with cartesian tensor and singleton answer, D sends
every set to a singleton. For empty A there is no map from that
singleton to A.

In fact no formula P(A,B) built from atoms, I, tensor, D, 0 and +
can give the product in every model. Compare two distributive IsoMix
models, both with disjoint union for coproduct and cartesian product
of underlying sets for tensor.

* In finite sets with singleton answer, replace every outermost D
  subformula by 1. The cardinality of P becomes a polynomial in
  a = |A| and b = |B| with natural coefficients. To be a product
  for all a and b it must be exactly the monomial ab.
* In finite relations D preserves cardinality. Expand the same
  polynomial expression, now retaining each outermost D subformula
  as a separate factor. Setting all these factors to 1 gave ab.
  Since coefficients are nonnegative, the only surviving term must
  still contain both a and b as factors. Thus for a = b = 3 its
  cardinality is a multiple of 9. But the product in finite relations
  is disjoint union, of cardinality 6. Indeed a relation into a
  disjoint union is exactly a pair of relations into its summands.
  Isomorphic finite relation objects have equal cardinalities, as
  can also be seen by counting relations from a singleton.

This rules out a uniform product formula preserved by interpretation.
It does not exclude accidental products within a particular free
category. To interpret arbitrary bicartesian syntax uniformly while
keeping these Dialogue laws, we would need to ask for products
separately. Tensor distributivity over sums gives no reason to impose
distributivity of those products over sums.

## Why arbitrary values are different

Take sets with **disjoint union as tensor**. Its unit and initial
object are both the empty set. Choose D constant at a singleton.
Both sides of the dialogue bijection are singletons and evaluation
at the unit is the right unitor.

* For a nonempty X, both restrictions of a function on X ⊗ (A+B)
  agree on the X summand. A pair of functions on X ⊗ A and X ⊗ B
  can disagree there. Thus arbitrary branch data need not glue.
* Put Y = X ⊗ 0. The two injections Y → Y+Y differ in this model.
  They are arrows of the free syntax, so they differ in the weak
  theory too. Making tensor preserve 0 makes Y initial and identifies
  them. A table with zero rows would erase this distinction.

The second witness uses no arrow generators. It rules out a normalizer
that eagerly splits every tensor input for every result type.

## Expanding the exposed inputs

Index rows by occurrences of choices, retaining duplicate summands.
Each row has an object Aᵢ and a map ιᵢ : Aᵢ → A.

| A | Rows | Map into A |
|---|---|---|
| atom, I or D B | one row A | identity |
| 0 | none | |
| B+C | rows of B followed by rows of C | compose with the appropriate injection |
| B ⊗ C | pairs of rows | tensor their two maps |

Expansion stops at D, even for D 0. A consumer is a single port.
No input tag of its future argument has been supplied yet.

By induction on A, restriction is a bijection

    K(X ⊗ A, D C) ≅ ∏ᵢ K(X ⊗ Aᵢ, D C).                 (1)

For tensors reassociate and use the theorem twice, moving the other
factor into X each time. For sums and zero use the two rules above.
Take X = I to remove the spectator. The empty product is a singleton.

In particular two independent input cases commute. For inputs
(A+B) ⊗ (C+E), either case order reconstructs the unique arrow with
the same AC, AE, BC and BE restrictions. This is a uniqueness argument,
so it holds even with opaque commands. It says nothing about commuting
the commands *inside* a cell. In particular a mixed PN rotation can
still change a cell. To see the old distinction persists in a model
with sums, use sets with cartesian tensor and D X = X → Bool, with
the same Boolean effects as in Generated.

## A conservativity argument for the free presentations

Let W be free on object colours and command generators e : B → R,
with Dialogue and finite coproducts. Let S be the same presentation
with the canonical comparisons

    (X ⊗ A) + (X ⊗ B) → X ⊗ (A+B)        and        0 → X ⊗ 0

made invertible. This adds arrows as well as equations. Both syntaxes
have the same objects. Write J : W → S for the canonical interpretation.
The following argument is specific to these generators. An arbitrary
primitive arrow into a sum need not choose a tag on each input row.

**Claim.** J : W(A,D B) → S(A,D B) is bijective.

### A model of S built from W

Use the same object expressions. Define a category T by

    T(A,B) = ∏ᵢ ∐ⱼ W(Aᵢ,Bⱼ).

An arrow chooses an output row j(i) and a W arrow tᵢ : Aᵢ → Bⱼ₍ᵢ₎
for each input row. Compose by following the chosen indices and
composing the two arrows. Identities preserve indices. Tensor pairs
indices and tensors the arrows. The associators, unitors and symmetry
reindex the rows and apply the corresponding W maps. Their equations
hold on indices and components separately. Copairing concatenates
tables. The two distributivity comparisons are bijections on indices
with identity components, including the empty case.

Use the original object expression D B for the dual of B. It has one
row. Define evaluation in T at (the sole D B row, j) by

    evᴡ_B ∘ (id ⊗ ιⱼ) : D B ⊗ Bⱼ → R.

Indeed

    T(A,D B) = ∏ᵢ W(Aᵢ,D B)
             ≅ ∏ᵢ W(Aᵢ ⊗ B,R)
             ≅ ∏ᵢ ∏ⱼ W(Aᵢ ⊗ Bⱼ,R)
             = T(A ⊗ B,R).

The second bijection is (1). Uncurrying is evaluation after tensoring
with identity, by the displayed formula for evaluation. This also
gives naturality in A by composition. At I the sole restriction is
the identity, so evaluation is the right unitor. Thus T is a Dialogue
model with distributive finite coproducts. Interpret e on row i by
e ∘ ιᵢ. Freeness now gives E : S → T.

### The two restriction checks

For f : A → B in W, write E(J f) = (j,t). Then in W

    f ∘ ιᵢ = ιⱼ₍ᵢ₎ ∘ tᵢ.                                (2)

For g : A → B in S, write E g = (j,t). Then in S

    g ∘ J ιᵢ = J (ιⱼ₍ᵢ₎ ∘ tᵢ).                          (3)

Prove each by induction on the respective syntax. Identities,
structural permutations, injections, evaluation and generators satisfy
the equations by construction. Composition follows the intermediate
row. Tensor pairs two equations. Copairing selects the corresponding
premise, and initiation has no rows. The extra inverse comparisons in
(3) just undo the row permutation of the forward map. Equivalently,
postcompose with the forward isomorphism to check this case.

The important step is currying p : A ⊗ B → R. Uncurry the proposed
equality on row i, then restrict the B input along every ιⱼ. On the
left, naturality gives p ∘ (ιᵢ ⊗ ιⱼ). On the right, the definition of
currying in T gives precisely the (i,j) component of E's interpretation
of p, transported by J for (3). These agree by induction. Equation
(1) and the dialogue bijection reflect equality, finishing the step.
All other derived dialogue operations expand into these primitives.

### Consequences

For faithfulness at D B, equal images under J have equal tables under
E. The result has one row, so (2) gives equal restrictions in W and
(1) gives equal arrows. For fullness take g : A → D B in S. Glue the
components of E g in W using (1). By (3) the J image of the resulting
arrow has the same restrictions as g, hence equals g in S.

Every induced duploid arrow is a pole on a boundary object, with
result D I. J preserves both biased cuts and the shifts by their
dialogue definitions. Consequently the comparison is bijective on all
four kinds of duploid hom. This does **not** make J faithful on all of W,
as the two injections above show.

## Normal forms on rows

In fact E is bijective on all hom-sets of S. In S the maps J ιᵢ
exhibit A as the coproduct of its rows, by induction using both
distributivity isomorphisms. Hence (3) determines g. Conversely glue
any table of J (ιⱼ₍ᵢ₎ ∘ tᵢ) using this coproduct. Applying E recovers
the original table since E takes each row inclusion to its index
injection and (2) fixes every W arrow between row objects. A row object
has a single row with identity inclusion, including when it contains
sums under D.

This reduces the problem to arrows between row objects. Use the
following syntax with Γ a tensor of atoms and consumers.
Keep the existing typed splits for partitions of Γ.

    value Γ atom      = one matching variable
    value Γ I         = trivial, with no ports
    value Γ (A ⊗ B)   = split Γ and construct both values
    value Γ (A+B)     = choose a tag and construct its payload
    value Γ 0         = no constructors
    value Γ (D A)     = one call on Γ ⊗ Aᵢ for every row i of A
    call Δ            = select a consumer or a named command,
                        then construct its argument on the remaining ports

For example, a consumer of (A+B) ⊗ (C+E) has four calls when A, B,
C and E are atoms. They may choose different heads and different
partitions of the argument ports. A consumer of 0 has an empty table,
even with a nonempty captured context. That context still matters to
the enclosing split. No table is generated underneath an input D A
until that consumer receives an argument.

The interesting change to Typed.MuTilde is a **family of calls**.
It can be encoded as a tree following the argument type in a fixed
order. A free-standing Case constructor at arbitrary positions would
reintroduce the independent case permutations eliminated by (1).
The number of rows can be exponential. An implementation need not
materialise all rows eagerly.

## Hereditary substitution and canonicity

Here is an informal proof for the cell grammar above. It concerns S
and, by the comparison, W arrows into D B. It assumes finite types,
finite terms, fixed object colours and the command signature of W.
There are no equations on the named heads. Equality of normal forms
is structural, with fixed row order and port positions, up to renaming
bound variables. In particular, repeated summands retain separate tags.

### Keep the context even with no alternatives

Flatten a row to its ordered atomic and consumer ports, suppressing
the canonical tensor shuffles. Retain the type to recover units and
bracketing. A value of type A is a row index i and a tuple supplying
Aᵢ. Thus a pair of injections in different parts of a tensor already
determines a single row. The components of the tuple are atomic wires
and consumer tables. An entry of a consumer of B binds the ports of
one Bⱼ and contains a call. A call has a head of argument type B and
a value of B. A head is a consumer wire or a named command. The latter
uses no wire. R = D I has one entry binding no ports.

Each subterm is typed in a specified domain of input occurrences.
Simultaneous children partition it. Alternative entries all inherit
the same captured domain, each extended by its own fresh payload.
A zero-entry table is valid on **any** captured domain. In particular,
counting textual occurrences cannot reconstruct its inputs.

For example, consider the two routings

    x : A ⊢ (empty[x], empty[]) : D 0 ⊗ D 0
    x : A ⊢ (empty[], empty[x]) : D 0 ⊗ D 0.

Each component is the unique map to D 0 on its own domain. The two
outer partitions differ. The model below distinguishes them. There
is no assumption that tensor preserves terminal objects. Store this
choice once in the enclosing split. A standalone empty table gets
its domain from its judgement.

### Empty tables and local exhaustivity

Consider atom-free Dialogue with no named heads. Clairambault's
[A Tale of Additives and Concurrency in Game Semantics, §§4.2–4.4](https://pageperso.lis-lab.fr/pierre.clairambault/papers/mall.pdf#page=23)
interprets D A as ↓(A⊥). A positive opening is a choice of row.
A sum keeps the alternatives disjoint, tensor pairs their openings,
and a consumer has one opening under which its argument rows become
Opponent choices. Thus T = D 0 = ↓⊤ has one opening and no replies.

There are two distinct questions about unused inputs.

**Is there a valid partition?** Consider
[Figure 9 and Example 39](https://pageperso.lis-lab.fr/pierre.clairambault/papers/mall.pdf#page=45).
Moving the negative formula ↑1 to the input gives

    k : D I ⊢ D (I + D I) ⊗ T.

The first component must capture the same block for both entries.
On I it has to call k. On D I it receives a fresh consumer j.
Calling either j or k consumes just one port, since the argument I
can use none. So the second entry needs the block to be empty.
Each entry separately can be accommodated by giving the remaining
inputs to T, but there is no single partition. The erased linearity
check in [AdditiveCuts.hs](AdditiveCuts.hs) tries both allocations.
This is the obstruction detected by local exhaustivity in this example.

**Which valid partition was used?** Take T ⊗ T → T ⊗ T. Each input
goes to either output, independently. Identity, swap, collecting both
inputs on the left and collecting both on the right are four distinct
row forms. In LocExAr the tensor has a single paired opening and no
subsequent moves. A morphism waits for the input and must give the
sole output. Its strategy is forced. The local payoffs constrain which
strategies are legal and supply no label for the chosen partition.
Indeed the completed opening has payoff +1 ⊗ +1 = +1, just as for T.
The proof of [Theorem 41](https://pageperso.lis-lab.fr/pierre.clairambault/papers/mall.pdf#page=48)
can assign unexplored context to a suitable factor without recovering
a unique assignment. This is compatible with full completeness.

More generally, on the flat fragment built from I, T, tensor, 0 and
sum, each object is a finite family of rows T^n, with T^0 = I. An
arrow chooses for every source row a target row and a function from
the source ports to the target ports. There are exactly m^n maps
T^n → T^m, including one when n = 0 and none when n > 0 and m = 0.
Every assignment is realised by shuffling, then terminating each
block. The grammar gives the converse, and substitution composes the
functions. The arena remembers the row choice. It cannot observe the
function because none of the ports offers a reply.

**Independent separation.** Take sets graded by natural numbers, with
grade-preserving maps, pointwise coproducts and convolution

    (A ⊗ B)ₙ = ∐ᵢ₊ⱼ₌ₙ Aᵢ × Bⱼ
    (D A)ₙ   = ∏ⱼ Set(Aⱼ, Iₙ₊ⱼ).

Here I is a singleton at grade zero and empty elsewhere. Symmetry and
associativity permute and regroup grades. Tensor distributes over sums
and currying each pair of grades gives Hom(X ⊗ A,I) ≅ Hom(X,D A).
Thus this is a Dialogue model. T is a singleton at every grade.
At grade one, T^n has n elements, distinguished by which factor holds
the single unit of grade. The map induced by a partition sends that
unit to its assigned output. At grade zero each row has a single
element, so row choices are visible as well. This separates all
flat arrows independently of the syntactic equality algorithm.

[RowLaws.hs](RowLaws.hs) compares all four endomorphisms of T ⊗ T
and their sixteen composites with functions on two positions. A
second check reads the opening after either injection into a sum of
two copies. It distinguishes the tags and forgets the partition.
This check covers flat openings only. No general translation of
higher-order strategies is assumed.

### Selecting an entry

In intermediate expressions also allow a table in head position.
There is just one contraction, compatible with all subexpressions.

    (λ{j : yⱼ. cⱼ}) (i, v)   →   cᵢ[v/yᵢ]

Here v is the tuple for row i, so its arity matches that entry even
if the other entries have different arities. There is no value of 0,
hence no well-typed redex that requires indexing an empty table.

A simultaneous substitution σ assigns a port value to each input
occurrence, on pairwise disjoint source blocks. For every domain U
the new domain is the union of the blocks for u in U. This operation
preserves disjoint partitions and composes by associativity of union.
At the level of ordered contexts use the stable restriction of the
source order to each union. This is exactly the occurrence assignment
computed by regrouping Split witnesses. Two regroupings with the same
assignment agree by uniqueness of the witnesses. The formula applies
unchanged to an empty table.

Substitute under every entry with σ extended by identity wires on
its fresh ports. Inside a call, pull the head/argument partition back
through σ, then substitute in the argument. A wire or named head
finishes the call. A table head selects one entry and resumes with
its captured inputs unchanged and v supplying the bound ports.
The tags of a value never depend on a substitution for a row port.
Only atoms and consumers are row ports. This is why the selection is
possible before normalizing the payload. No second choice of case
ordering or of evaluation bias is involved.

### Termination even for reductions under alternatives

Ordinary node count fails. Substituting a thunk into two alternatives
can leave two copies of every cut inside the thunk. Instead give a
wire or named head weight 1, and set

    w(call(h,i,vs)) = 1 + w(h) + Σᵥ w(v)
    w(table)        = 1 + max({0} ∪ {w(cⱼ) | j an entry}).

Treat the tuple and tag as part of the call. Ignore domain annotations
in this measure. Every proper child has strictly smaller weight.

For simultaneous substitution on a domain U, structural induction gives

    w(t[σ]) ≤ w(t) + Σᵤ∈U (w(σu) − 1).

At a wire this is equality. For a call, the disjoint child domains
partition the budget. At a table every entry gets the same budget,
and taking their maximum charges it at most once. Fresh wires cost
zero extra. An empty table uses none of the budget.

Consequently a contraction strictly decreases weight at its root:
the selected entry costs at most the old maximum plus the weight of
the payloads, and the old call also paid for the table and application.
The root weight of the entire expression might stay constant if the
redex lies in a smaller alternative. Take the **multiset of weights
of all nodes**, ordered by the well-founded multiset extension of > on
natural numbers. Ancestor weights never increase. The old redex root
dominates every new node in the replaced subtree. Thus every compatible
step decreases this multiset, including reductions in discarded rows.

### Confluence and the substitution algorithm

Disjoint steps commute. For steps nested in an outer redex:

* A step in an unselected entry disappears on contraction.
* A step in the selected entry commutes with substitution. The local
  tag is unchanged, and the two capture-avoiding substitutions compose
  on both syntax and domains.
* A step inside an argument may have zero, one or several residuals.
  After contracting the outer redex reduce all its surviving copies.
  They occupy disjoint positions. The result agrees with contracting
  the argument first. An occurrence remembered only by an empty
  table's domain needs no reduction, since reduction preserves domains.

There are no competing root rules. Local confluence and termination
give a unique normal form. Recursive substitution on normal inputs
performs these same contractions as soon as the head becomes a table.
The recursion without a contraction descends a finite tree. Each
restart contracts a redex in the expanded substitution, so termination
above applies. This proves agreement with normalization after raw
substitution and allows intermediate normalization to be postponed.

### Identity expansion and the category of cells

For an input row, copy atomic wires, pair component expansions and
return the same tag. Expand a wire k : D B to the table

    η(k) = λ{j : yⱼ. k(j, η(yⱼ))}.

Two simultaneous inductions on the type give the identity laws.
Replacing a wire by its expansion in a normal term leaves it unchanged
after normalization. Conversely supplying a normal value to the
corresponding expansion returns that value. At a head the first
statement uses the second on the selected row's payload. For a table
the second statement opens each entry on the expanded bound wires,
then uses the first on those wires. The row port types are strictly
smaller than D B. With no entries, both statements preserve the
assigned domain by the union formula. For a whole sum the identity
chooses the supplied tag. There is no identity row to supply at 0.

Take arrows A → B to be one normal value of B on each row of A.
Compose by selecting the intermediate row and hereditarily substituting
its payloads. Raw substitution is associative up to fresh names by
induction, including the domain formula and lifting under each entry.
Postponing normalization gives associativity. The expansions are units.

Tensor pairs rows and partitions the inputs. Interchange follows by
substitution on disjoint domains. The structural isomorphisms are
expansions of the corresponding permutations, so coherence reduces
to composition of permutations. Copairing concatenates tables and
injections tag rows. Initiality and both distributivity comparisons
follow on the row indices, with identity expansions on payloads.

An arrow X ⊗ B → R has one call for each pair (i,j) of input rows.
Currying groups them by i and binds the Bⱼ ports in entry j. Evaluation
sends the selected row with its expanded payload to the consumer.
The identity laws just proved make uncurrying the inverse regrouping.
This includes the empty table. At B = I evaluation sends the unique
empty payload, exactly the expansion of the R wire after the right
unitor. A named generator sends each input row with its expanded payload
to that name. This defines a model of S and a normalization map N into
it. In particular a derivable equation has equal normal forms.

### Reading cells back

Interpret a value by tensoring its components after the indicated
shuffle, then inserting the tag. Interpret a table by gluing its calls
along (1) and currying. A wire head uses evaluation and a named head
uses the supplied generator. Interpret a whole arrow by copairing
the input rows using distributivity in S.

Interpretation of substitution is precomposition with the tuple
of replacements. At simultaneous children this is interchange and
naturality of the shuffle. At a table restrict to each argument row:
the lifted tuple is the original replacement tensored with identity
on the new block. Use naturality of currying and uniqueness in (1),
also for zero entries. Thus a redex denotes evaluation of a curried
map on a tagged payload. Uncurrying cancels currying, restriction
selects entry i, and the substitution equation gives the interpretation
of the contractum.

Expansion denotes identity by induction, using the same restrictions
and the other curry equation. Consequently reading back N(f) gives f
by induction on S expressions. Composition uses the substitution
equation, the tensor and symmetry cases use the shuffles, and the
additive constructors and inverse comparisons agree on every input
row. Evaluation, currying and generators use the entry formulas above.
Conversely normalizing a readback fixes each cell by induction on its
construction. Restriction undoes gluing, evaluation on expanded wires
restores the same head and payload, and the shuffle restores the
specified partition even for empty tables. This establishes canonicity
at fixed types for S.

For W arrows to D B, read back directly by (1) at the outer boundary.
Inside a cell only row inputs, tensoring, tagging and gluing at consumer
types are needed. Alternatively use faithfulness of J above. This
conclusion still excludes arbitrary W value arrows.

### Executable checks and consequences for the typed representation

[AdditiveCuts.hs](AdditiveCuts.hs) compares hereditary substitution
with every compatible reduction order on small examples. It checks
linearity after each step and strict decrease of the sorted weight
multiset. The examples include duplication, erasure, a reducible
unselected entry, different payload arities, repeated summands and
opposite routings into empty tables. The experiment erases types.
The argument above is informal, not a machine-checked proof.

[Rows.hs](Rows.hs) implements S alongside the multiplicative forms.
An arrow is a finite table represented by a lazy lookup function.
Its key `Row a x` records the tags chosen in a and the resulting
multiplicative context x. For example, A+A has two keys even when
both yield the same context. Zero has none. Enumeration stops at
a consumer and resumes on its argument when comparing its entries.

Each call splits one row between its head and payload. The split
**inside** a consumer can differ across entries. The split **outside**
assigns the captured block once, before inspecting any entry.
Hence `Box` carries a pruning witness `Split x z Unit` even for an
empty table. This lets the shared substitution machinery move a
consumer as a whole without looking up a first branch.

The positive category K has finite coproducts and terminal object D 0.
For `DUPLOID (Pole @K)`, the positive side supplies finite coproducts
and the negative side (K opposite) supplies finite products. In
particular the duploid's initial and terminal objects are P 0 and
N (op 0). [RowLaws.hs](RowLaws.hs) checks the four universal
properties at mixed polarities. It also checks that projections
and injections recover the two distinct orders of a mixed cut.

## Relation to the literature and checks

* [Melliès and Tabareau, Resource modalities in tensor logic, §3](https://www.irif.fr/~mellies/papers/resource-modalities-apal.pdf)
  require both comparisons to be invertible for their additive
  tensor logic. This motivates S. The comparison with W above is
  our argument for the restricted generator signature.
* [Chaudhuri and Pfenning, Focusing the Inverse Method for Linear Logic, §4](https://www.cs.cmu.edu/~fp/papers/csl05.pdf#page=6)
  explain the role of eager invertible rules. Here (1) gives a
  specific bijection of arrows, stronger than preservation of provability.
* [van Glabbeek and Hughes, MALL proof nets identify proofs modulo rule commutation](https://arxiv.org/abs/1609.04693)
  give a canonicity result for unit-free multiplicative-additive
  linear logic. Our syntax includes units, a potentially non-involutive
  D and opaque command heads. We cannot simply import that theorem.

The Haskell experiment implements the two elimination rules with only
the stated class constraints. In FinRel it checks both reconstruction
orders and all four restrictions for every two-by-two table of cells
from a singleton to a two-point answer, plus the zero case. FinRel
itself is distributive. These tests check the implementation, while
the argument for W is algebraic.

[Additive IsoMix](AdditiveIsoMix.md) examines which parts of this construction survive when commands return the tensor unit.
